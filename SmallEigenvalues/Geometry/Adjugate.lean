module

public import SmallEigenvalues.Geometry.Determinant

/-!
# Energy densities through a loss of rank

The determinant multiplying the relative trace removes the pole of
the inverse matrix. The resulting expression is polynomial in the metric
coefficients and quadratic in the differential. We bound it on compact
sets, allowing the limiting matrix to be singular.
-/

public section
noncomputable section

open Set Filter Metric ContinuousAlternatingMap Matrix
open scoped Topology ContDiff ComplexOrder

namespace SmallEigenvalues.Fibre

variable {n : ℕ}

/-- Naturality of i∂u ∧ ∂̄u under a complex linear map. -/
theorem wedge_comp (L : Space n →L[ℝ] ℝ) (A : Space n →L[ℂ] Space n) :
    dWedgeDBar (L.comp (A.restrictScalars ℝ)) =
      (dWedgeDBar L).compContinuousLinearMap (A.restrictScalars ℝ) := by
  apply form_ext (isNonneg_dWedgeDBar _).1 ((isNonneg_dWedgeDBar _).1.compContinuousLinearMap A)
  intro v
  have he : A.restrictScalars ℝ ∘ ![v, Complex.I • v] = ![A v, Complex.I • A v] := by
    funext i
    fin_cases i
    · rfl
    · exact map_smul A Complex.I v
  rw [wedge_eval, ContinuousAlternatingMap.compContinuousLinearMap_apply, he, wedge_eval]
  simp

theorem wedge_smul (L : Space n →L[ℝ] ℝ) (c : ℝ) :
    dWedgeDBar (c • L) = c ^ 2 • dWedgeDBar L := by
  apply form_ext (isNonneg_dWedgeDBar _).1 ((isNonneg_dWedgeDBar _).1.smul _)
  intro v
  rw [wedge_eval, smul_apply (dWedgeDBar L), wedge_eval]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The real Dirichlet density as an expression regular up to rank drop. -/
@[expose] def dirichlet (A : Matrix (Fin n) (Fin n) ℂ) (L : Space n →L[ℝ] ℝ) : ℝ :=
  2 ^ n * (A.adjugate * (dWedgeDBar L).coeffMatrix).trace.re

theorem dirichlet_eq {α : Space n [⋀^Fin 2]→L[ℝ] ℝ} (ha : α.IsPositive) (L : Space n →L[ℝ] ℝ) :
    dirichlet α.coeffMatrix L =
      (2 ^ n * α.coeffMatrix.det.re) * relTrace α (dWedgeDBar L) := by
  let A := α.coeffMatrix
  have hp : 0 < A.det := (isPositive_iff.mp ha).2.det_pos
  have he : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  unfold dirichlet
  rw [he, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re,
    ← (Complex.pos_iff.mp hp).2, zero_mul, sub_zero, ← mul_assoc]
  rfl

theorem dirichlet_smul (A : Matrix (Fin n) (Fin n) ℂ) (L : Space n →L[ℝ] ℝ) (c : ℝ) :
    dirichlet A (c • L) = c ^ 2 * dirichlet A L := by
  unfold dirichlet
  rw [wedge_smul, coeffMatrix_smul, Matrix.mul_smul, trace_smul, Complex.smul_re,
    smul_eq_mul, mul_left_comm]

open scoped Matrix.Norms.Elementwise

@[local fun_prop] private theorem smooth_ofReal : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

theorem smooth_dirichlet :
    ContDiff ℝ ∞ (fun p : Matrix (Fin n) (Fin n) ℂ × (Space n →L[ℝ] ℝ) =>
      dirichlet p.1 p.2) := by
  have hc : ContDiff ℝ ∞ fun L : Space n →L[ℝ] ℝ => (dWedgeDBar L).coeffMatrix := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    simp only [coeffMatrix_dWedgeDBar, vecMulVec_apply]
    fun_prop
  have ha : ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℂ => A.adjugate) := smooth_adjugate
  refine contDiff_const.mul (Complex.reCLM.contDiff.comp ?_)
  simp only [trace, diag_apply, Matrix.mul_apply]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((contDiff_pi.mp (contDiff_pi.mp ha i) j).comp contDiff_fst).mul
      ((contDiff_pi.mp (contDiff_pi.mp hc j) i).comp contDiff_snd)

theorem continuous_dirichlet :
    Continuous fun p : Matrix (Fin n) (Fin n) ℂ × (Space n →L[ℝ] ℝ) => dirichlet p.1 p.2 :=
  smooth_dirichlet.continuous

theorem dirichlet_bound {K : Set (Matrix (Fin n) (Fin n) ℂ)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ A ∈ K, ∀ L : Space n →L[ℝ] ℝ, dirichlet A L ≤ C * ‖L‖ ^ 2 := by
  obtain ⟨B, hB⟩ :=
    (hk.prod (isCompact_closedBall (0 : Space n →L[ℝ] ℝ) 1)).exists_bound_of_continuousOn
      continuous_dirichlet.continuousOn
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun A ha L => ?_⟩
  have h : ‖L‖⁻¹ • L ∈ closedBall (0 : Space n →L[ℝ] ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_le_one
  have hb : dirichlet A (‖L‖⁻¹ • L) ≤ max B 1 := by
    exact (le_abs_self _).trans ((hB (A, _) ⟨ha, h⟩).trans (le_max_left _ _))
  have he : ‖L‖ • ‖L‖⁻¹ • L = L := by
    by_cases hl : L = 0
    · simp [hl]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hl) L
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖L‖)
  rwa [← dirichlet_smul, he, mul_comm] at hm

end SmallEigenvalues.Fibre
