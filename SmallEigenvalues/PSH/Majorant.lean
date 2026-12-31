module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-!
# Estimating the mean of an extended-real potential

An integrable majorant on a set of full measure suffices. We keep
the almost everywhere finiteness conclusion in the statement.
-/

public section
noncomputable section

open MeasureTheory Filter

namespace SmallEigenvalues.PSH

theorem of_majorant {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {u : Y → EReal} {m A : ℝ} {F : Y → ℝ}
    (hu : Measurable u) (hi : Integrable F ν)
    (hl : ∀ᵐ x ∂ν, u x ≠ ⊥ ∧ 0 ≤ m - (u x).toReal ∧ m - (u x).toReal ≤ F x)
    (ha : (∫ x, F x ∂ν) ≤ A) :
    (∀ᵐ x ∂ν, u x ≠ ⊥) ∧ Integrable (fun x => (u x).toReal) ν ∧
      -A ≤ (∫ x, (u x).toReal ∂ν) - m ∧ (∫ x, (u x).toReal ∂ν) - m ≤ 0 := by
  let f := fun x => m - (u x).toReal
  have hfi : Integrable f ν := by
    refine hi.mono'
      (measurable_const.sub hu.ereal_toReal).aestronglyMeasurable ?_
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.2.1]
    exact hx.2.2
  have h₀ : 0 ≤ ∫ x, f x ∂ν := integral_nonneg_of_ae (hl.mono fun _ hx => hx.2.1)
  have h₁ : (∫ x, f x ∂ν) ≤ A :=
    (integral_mono_ae hfi hi (hl.mono fun _ hx => hx.2.2)).trans ha
  have he' : (fun x => (u x).toReal) = fun x => m - f x := by ext; exact (sub_sub_cancel _ _).symm
  have hi' : Integrable (fun x => (u x).toReal) ν := he'.symm ▸ (integrable_const m).sub hfi
  refine ⟨hl.mono fun _ hx => hx.1, hi', ?_⟩
  rw [he', integral_sub (integrable_const m) hfi, integral_const]
  simp only [probReal_univ, one_smul]

  constructor <;> linarith

end SmallEigenvalues.PSH
