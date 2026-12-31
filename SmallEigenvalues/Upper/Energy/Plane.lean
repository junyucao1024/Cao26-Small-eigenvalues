module

public import SmallEigenvalues.Upper.Radial
public import TauCeti.MeasureTheory.Integral.Radial.Plane
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Energy of the radial majorant on a complex disc

For τ = |z|², the part up to ε² contributes a constant while the
part from ε² to one contributes twice the logarithmic length.
-/

public section
noncomputable section

open MeasureTheory Set Filter Metric Real
open scoped Topology Interval ENNReal

namespace SmallEigenvalues.Upper

variable {ε : ℝ}

theorem continuous_majorant (hε : 0 < ε) (h₁ : ε < 1) : Continuous (majorant ε) := by
  have hL := neg_pos.mpr (log_neg hε h₁)
  exact continuous_const.div (continuous_const.mul (continuous_const.max continuous_norm))
    (fun _ => (mul_pos hL (lt_max_of_lt_left hε)).ne')

theorem capped_inv (ha : 0 < ε) (hb : ε ≤ 1) :
    (∫ τ in (0:ℝ)..1, (max ε τ)⁻¹) = 1 - log ε := by
  have hc : Continuous (fun τ => (max ε τ)⁻¹) :=
    (continuous_const.max continuous_id).inv₀ fun _ => (lt_max_of_lt_left ha).ne'
  have hl : (∫ τ in (0:ℝ)..ε, (max ε τ)⁻¹) = ∫ _ in (0:ℝ)..ε, ε⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.le]
    exact fun _ ht => congrArg Inv.inv (max_eq_left ht.2)
  have hr : (∫ τ in ε..1, (max ε τ)⁻¹) = ∫ τ in ε..1, τ⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb]
    exact fun _ ht => congrArg Inv.inv (max_eq_right ht.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 ε) (hc.intervalIntegrable ε 1), hl, hr, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_inv_cancel₀ ha.ne', integral_inv_of_pos ha zero_lt_one,
    one_div, log_inv, sub_eq_add_neg]

theorem disc_majorant_sq (hε : 0 < ε) (h₁ : ε < 1) :
    (∫ z in closedBall (0:ℂ) 1, majorant ε z ^ 2) =
      π * (1 + 2 * (-log ε)) / (-log ε) ^ 2 := by
  let V := fun τ : ℝ => ((-log ε) ^ 2)⁻¹ * (max (ε ^ 2) τ)⁻¹
  have hv : Continuous V := continuous_const.mul
    ((continuous_const.max continuous_id).inv₀ fun _ => (lt_max_of_lt_left (sq_pos_of_pos hε)).ne')
  have he (z : ℂ) : majorant ε z ^ 2 = V (‖z‖ ^ 2) := by
    rw [majorant, one_div, inv_pow, mul_pow, max_pow_of_nonneg hε.le (norm_nonneg _), mul_inv]
  simp_rw [he]
  rw [TauCeti.setIntegral_closedBall_comp_norm_sq_of_finrank_eq_two Complex.finrank_real_complex
    hv zero_le_one, one_pow]
  unfold V
  rw [intervalIntegral.integral_const_mul, capped_inv (sq_pos_of_pos hε)
    (pow_le_one₀ hε.le h₁.le), log_pow]
  push_cast
  ring

theorem disc_majorant_estimate (hε : 0 < ε) (h₁ : ε < 1) (hL : 1 ≤ -log ε) :
    (∫ z in closedBall (0:ℂ) 1, majorant ε z ^ 2) ≤ 3 * π / (-log ε) := by
  have h := neg_pos.mpr (log_neg hε h₁)
  rw [disc_majorant_sq hε h₁, div_le_div_iff₀ (by positivity) h]
  calc
    _ ≤ π * (3 * (-log ε)) * (-log ε) := by
      gcongr
      linarith
    _ = _ := by ring

end SmallEigenvalues.Upper
