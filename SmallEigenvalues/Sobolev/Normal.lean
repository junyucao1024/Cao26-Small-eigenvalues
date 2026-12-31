module

public import SmallEigenvalues.Sobolev.Gradient
import CalabiYau.Geometry.Complex.DDBar.ScalarPotential.HodgeRiemann.PrimitiveDiagonal

/-!
# An optimal bound for the trace of a rank-one energy form

Tracing an inequality of forms directly would introduce an unwanted
factor of the complex dimension. We use a unit frame and the real
Riesz representative of the differential to keep the sharp constant.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f h u v : M → ℝ} {L α A b : ℝ}

open ContinuousAlternatingMap InnerProductSpace
open scoped InnerProductSpace

variable {ω₀ : Space n [⋀^Fin 2]→L[ℝ] ℝ}

theorem unit_frame (h : ω₀.IsPositive) :
    ∃ A : Space n ≃L[ℂ] Space n,
      (ω₀.compContinuousLinearMap (A.toContinuousLinearMap.restrictScalars ℝ)).coeffMatrix = 1 := by
  obtain ⟨A, _, ha, _⟩ := exists_normalFrame_diagonal_equiv _ _ h h.1
  exact ⟨A, ha⟩

theorem unit_length (h : ω₀.IsOneOne) (ha : ω₀.coeffMatrix = 1) (v : Space n) :
    ω₀ ![v, Complex.I • v] = 2 * ‖v‖ ^ 2 := by
  rw [h.apply_I_smul, ha, EuclideanSpace.norm_sq_eq]
  simp [Matrix.one_apply, Complex.re_sum, Complex.sq_norm,
    Complex.mul_conj]

theorem unit_trace (ha : ω₀.coeffMatrix = 1) (L : Space n →L[ℝ] ℝ) :
    relTrace ω₀ (dWedgeDBar L) = ‖(toDual ℝ (Space n)).symm L‖ ^ 2 / 4 := by
  let v := (toDual ℝ (Space n)).symm L
  have he (w : Space n) : L w = (⟪v, w⟫_ℂ).re := by
    rw [show L w = ⟪v, w⟫_ℝ from toDual_symm_apply.symm]
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact real_inner_eq_re_inner ℂ (v i) (w i)
  change (ω₀.coeffMatrix⁻¹ * (dWedgeDBar L).coeffMatrix).trace.re = ‖v‖ ^ 2 / 4
  rw [ha, inv_one, one_mul, coeffMatrix_dWedgeDBar, Matrix.trace, Complex.re_sum,
    EuclideanSpace.norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, he, inner_smul_right,
    EuclideanSpace.inner_single_right, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem trace_bound (h : ω₀.IsPositive) {L : Space n →L[ℝ] ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w, L w ^ 2 ≤ 2 * B * ω₀ ![w, Complex.I • w]) :
    relTrace ω₀ (dWedgeDBar L) ≤ B := by
  obtain ⟨A, ha⟩ := unit_frame h
  let D := A.toContinuousLinearMap.restrictScalars ℝ
  let T := L.comp D
  let v := (toDual ℝ (Space n)).symm T
  rw [← relTrace_compContinuousLinearMap h.1 (isNonneg_dWedgeDBar L).1 A, ← wedge_comp,
    unit_trace ha]
  change ‖v‖ ^ 2 / 4 ≤ B
  have h₁ : ω₀ ![A v, Complex.I • A v] = 2 * ‖v‖ ^ 2 := by
    have he : D ∘ ![v, Complex.I • v] = ![A v, Complex.I • A v] := by
      funext i
      fin_cases i
      · rfl
      · exact map_smul A Complex.I v
    have ht := unit_length (h.1.compContinuousLinearMap A.toContinuousLinearMap) ha v
    rwa [compContinuousLinearMap_apply, he] at ht
  have h₂ : L (A v) = ‖v‖ ^ 2 := by
    change T v = _
    rw [← toDual_symm_apply, show (toDual ℝ (Space n)).symm T = v by rfl,
      real_inner_self_eq_norm_sq]
  have hh := hb (A v)
  rw [h₁, h₂] at hh
  by_cases hv : v = 0
  · simpa [hv]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  linarith only [hh]

theorem grad_bound (g : KahlerForm n M) (u : M → ℝ) (x : M) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ w, differential n u x w ^ 2 ≤ 2 * B * g x ![w, Complex.I • w]) :
    g.gradNormSq u x ≤ B :=
  trace_bound (g.isPositive x) hB hb

end SmallEigenvalues.Sobolev
