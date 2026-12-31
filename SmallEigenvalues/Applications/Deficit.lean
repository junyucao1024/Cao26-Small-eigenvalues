module

public import UniformSkoda.Skoda.Statement
public import SmallEigenvalues.PSH.Majorant
import Mathlib.Tactic

/-!
# Control of the deficit by one exponential moment

We first exclude the set where the weight is infinite. The estimate
then applies to the real-valued representative almost everywhere.
-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace SmallEigenvalues
namespace RelativePsh

variable {α B A m : ℝ}

theorem deficit {a : EReal} (h : a ≤ m) (ha : 0 < α) (hb : 0 < B)
    (hw : Skoda.exponentialWeight α (((1 / B : ℝ) : EReal) * (a + ((-m : ℝ) : EReal))) < ∞) :
    a ≠ ⊥ ∧ 0 ≤ m - a.toReal ∧ m - a.toReal ≤ B / α *
      (Skoda.exponentialWeight α (((1 / B : ℝ) : EReal) * (a + ((-m : ℝ) : EReal)))).toReal := by
  cases a with
  | bot =>
    rw [EReal.bot_add, EReal.coe_mul_bot_of_pos (one_div_pos.mpr hb),
      Skoda.exponentialWeight_bot ha] at hw
    exact (lt_irrefl _ hw).elim
  | top => exact (EReal.coe_ne_top m (top_le_iff.mp h)).elim
  | coe t =>
    rw [← EReal.coe_add, ← EReal.coe_mul, Skoda.exponentialWeight_coe,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, EReal.toReal_coe]
    refine ⟨EReal.coe_ne_bot _, sub_nonneg.mpr (EReal.coe_le_coe_iff.mp h), ?_⟩
    apply (div_le_iff₀' (div_pos hb ha)).mp
    rw [show (m - t) / (B / α) = -α * (1 / B * (t + -m)) by field_simp; ring]
    exact (le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {u : Y → EReal} {w : Y → ℝ≥0∞}

theorem estimate (hu : Measurable u) (hm : ∀ x, u x ≤ m)
    (ha : 0 < α) (hb : 0 < B) (hA : 0 < A)
    (he : ∀ x, w x = Skoda.exponentialWeight α
      (((1 / B : ℝ) : EReal) * (u x + ((-m : ℝ) : EReal))))
    (hw : Measurable w) (hs : ∫⁻ x, w x ∂ν ≤ ENNReal.ofReal A) :
    (∀ᵐ x ∂ν, u x ≠ ⊥) ∧ Integrable (fun x => (u x).toReal) ν ∧
      -(B / α * A) ≤ (∫ x, (u x).toReal ∂ν) - m ∧ (∫ x, (u x).toReal ∂ν) - m ≤ 0 := by
  have hf := (hs.trans_lt ENNReal.ofReal_lt_top).ne
  have hw' := ae_lt_top hw hf
  have hi := integrable_toReal_of_lintegral_ne_top hw.aemeasurable hf
  have hl : ∀ᵐ x ∂ν, u x ≠ ⊥ ∧ 0 ≤ m - (u x).toReal ∧
      m - (u x).toReal ≤ B / α * (w x).toReal := by
    filter_upwards [hw'] with x hx
    rw [he x] at hx ⊢
    exact deficit (hm x) ha hb hx
  refine PSH.of_majorant hu (hi.const_mul (B / α)) hl ?_
  rw [integral_const_mul, integral_toReal hw.aemeasurable hw']
  exact mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hA.le))
    (div_pos hb ha).le

end RelativePsh
end SmallEigenvalues
