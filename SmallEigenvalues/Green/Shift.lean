module

public import SmallEigenvalues.Poisson.Row

/-!
# Shifting the Green kernel by a constant

For data of integral zero the shift preserves the represented solution.
The shifted row is nonnegative and its mass is prescribed.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Green

theorem extend_lower {Y : Type*} {K : Y → Y → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h₀ : ∀ x, K x x = 0) (h : ∀ x y, x ≠ y → -R ≤ K x y) (x y : Y) : -R ≤ K x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact (neg_nonpos.mpr hR).trans_eq (h₀ _).symm
  exact h x y hxy

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [CompactSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {r f : M → ℝ} {R b : ℝ}

theorem shifted_lower (hr : Integrable r μ) (hm : (∫ y, r y ∂μ) = 0)
    (hR : ∀ y, -R ≤ r y) (hf : Continuous f) (hz : (∫ y, f y ∂μ) = 0)
    (hb : ∀ y, -b ≤ f y) :
    -(R * μ.real univ * b) ≤ ∫ y, r y * f y ∂μ := by
  have hi := hr.add (integrable_const R)
  have he := integral_mono (hi.mul_const (-b)) (Poisson.mul_integrable hi hf)
    (fun y => mul_le_mul_of_nonneg_left (hb y) (neg_le_iff_add_nonneg.mp (hR y)))
  have hif := hf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  simp only [Pi.add_apply] at he
  rw [integral_mul_const, integral_add hr (integrable_const R), hm, integral_const,
    smul_eq_mul, zero_add, mul_neg] at he
  simp only [add_mul, integral_add (Poisson.mul_integrable hr hf)
      (hif.const_mul R), integral_const_mul, hz, mul_zero, add_zero] at he
  rwa [mul_comm R]

theorem shifted_abs (hr : Integrable r μ) (hm : (∫ y, r y ∂μ) = 0)
    (hR : ∀ y, -R ≤ r y) (hf : Continuous f) (hz : (∫ y, f y ∂μ) = 0)
    (hb : ∀ y, |f y| ≤ b) :
    |∫ y, r y * f y ∂μ| ≤ R * μ.real univ * b := by
  refine abs_le.mpr ⟨shifted_lower hr hm hR hf hz (fun y => (abs_le.mp (hb y)).1), ?_⟩
  have h := shifted_lower hr hm hR hf.neg (by simp only [Pi.neg_apply, integral_neg, hz, neg_zero])
    (fun y => neg_le_neg (abs_le.mp (hb y)).2)
  simpa only [Pi.neg_apply, mul_neg, integral_neg, neg_le_neg_iff] using h

end SmallEigenvalues.Green
