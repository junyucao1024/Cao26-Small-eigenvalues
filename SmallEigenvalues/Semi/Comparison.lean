module

public import SmallEigenvalues.Spectral.Pairing
public import CalabiYau.Geometry.Complex.Forms.Positive

/-!
# Comparing the energy and the volume of two Kähler forms

An upper bound on the metric suffices for an upper bound on the
Dirichlet integral, even if its inverse has no uniform upper bound.
The determinant in the volume cancels the inverse metric in one
direction. This is the pointwise monotonicity of the adjugate.
-/

public section
noncomputable section

open Set MeasureTheory Filter ContinuousAlternatingMap
open scoped Manifold ContDiff ENNReal

namespace SmallEigenvalues.Semi

open Spectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] (g b : KahlerForm n M) {C : ℝ}

/-- An upper bound on the vertical form, expressed on real two-forms. -/
@[expose] def Dominated (C : ℝ) : Prop := ∀ x, (C • g x - b x).IsNonneg

theorem ratio_le (h : Dominated g b C) (x : M) :
    relDet (g x) (b x) ≤ C ^ n := by
  have hg := g.isPositive x
  have hb := b.isPositive x
  have hd := pow_le_relDet_of_isNonneg_sub_smul hb (hg.1.smul C) zero_le_one
    (by simpa using h x)
  rw [one_pow] at hd
  have ht := mul_le_mul_of_nonneg_left hd (relDet_pos hg hb).le
  rw [mul_one, relDet_mul_relDet hg hb, relDet_smul, relDet_self hg, mul_one] at ht
  exact ht

theorem energy_pointwise (hC : 0 < C) (h : Dominated g b C) (u : M → ℝ) (x : M) :
    relDet (g x) (b x) * b.gradNormSq u x ≤ (C ^ n / C) * g.gradNormSq u x := by
  have hg := g.isPositive x
  have hb := b.isPositive x
  have ht := relTrace_le_relDet_mul_relTrace hb (h x) (isNonneg_mdWedgeDBar u x)
  have hd := mul_le_mul_of_nonneg_left ht (relDet_pos hg hb).le
  rw [← mul_assoc, relDet_mul_relDet hg hb, relDet_smul, relDet_self hg, mul_one,
    relTrace_smul_left hg hC, ← mul_assoc, ← div_eq_mul_inv] at hd
  exact hd

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem change_integral (f : M → ℝ) :
    (∫ x, f x ∂b.volume) = ∫ x, relDet (g x) (b x) * f x ∂g.volume := by
  have hr := (g.continuous_relDet b).measurable.ennreal_ofReal
  rw [g.volume_eq_withDensity_relDet b, integral_withDensity_eq_integral_toReal_smul hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (relDet_pos (g.isPositive x) (b.isPositive x)).le, smul_eq_mul]

theorem energy_le (hC : 0 < C) (h : Dominated g b C) {u : M → ℝ} (hu : Smooth n u) :
    (∫ x, b.gradNormSq u x ∂b.volume) ≤ (C ^ n / C) * ∫ x, g.gradNormSq u x ∂g.volume := by
  rw [change_integral g b, ← integral_const_mul]
  have hl := (g.continuous_relDet b).mul (b.contMDiff_gradNormSq hu).continuous
  have hr := continuous_const (y := C ^ n / C) |>.mul (g.contMDiff_gradNormSq hu).continuous
  exact integral_mono (hl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (energy_pointwise g b hC h u)

/-- A lower bound is needed only on the subset where the trial function
equals one. The version for the constant function controls total mass. -/
theorem mass_le_pair {c : ℝ} (hc : 0 < c) {V : Set M} (hv : MeasurableSet V)
    (h : ∀ x ∈ V, (b x - c • g x).IsNonneg)
    {u : M → ℝ} (hu : Continuous u) (he : ∀ x ∈ V, u x = 1) :
    c ^ n * g.volume.real V ≤ pair b u u := by
  rw [pair, change_integral g b]
  have hi := ((g.continuous_relDet b).mul (hu.mul hu)).integrable_of_hasCompactSupport
    (μ := g.volume) (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ _ in V, c ^ n ∂g.volume := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in V, relDet (g x) (b x) * (u x * u x) ∂g.volume := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn hv
      intro x hx
      change c ^ n ≤ relDet (g x) (b x) * (u x * u x)
      rw [he x hx, one_mul, mul_one]
      exact pow_le_relDet_of_isNonneg_sub_smul (g.isPositive x) (b.isPositive x).1 hc.le (h x hx)
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun x =>
      mul_nonneg (relDet_pos (g.isPositive x) (b.isPositive x)).le (mul_self_nonneg _))

end SmallEigenvalues.Semi
