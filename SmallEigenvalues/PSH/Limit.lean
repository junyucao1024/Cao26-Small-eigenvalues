module

public import SmallEigenvalues.PSH.Majorant
public import SmallEigenvalues.PSH.Truncation

/-!
# Monotone removal of the truncation

An L¹ bound on the nonnegative deficits is uniform in their ceilings.
Their monotone limit is finite almost everywhere, which also excludes
a positive measure set of poles.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace SmallEigenvalues.PSH

variable {Y : Type*} {u : Y → EReal} {x : Y} {m : ℝ}

variable {v : Y → EReal} {w : ℝ≥0∞}

/-- At a point where the upper bound is finite, choose the truncation
level above it. The truncated alternative is then impossible. -/
theorem remove_cut (hu : u x ≤ m) (hv : v x ≤ 0)
    (he : v x = u x + ((-m : ℝ) : EReal)) (hw : w < ∞)
    (hb : ∀ k, ENNReal.ofReal (-cut v k x) ≤ w) :
    u x ≠ ⊥ ∧ 0 ≤ m - (u x).toReal ∧ m - (u x).toReal ≤ w.toReal := by
  obtain ⟨k, hk⟩ := exists_nat_gt w.toReal
  have hl : -cut v k x ≤ w.toReal := by
    simpa only [ENNReal.toReal_ofReal (neg_nonneg.mpr (cut_nonpos hv k))] using
      ENNReal.toReal_mono hw.ne (hb k)
  have ht := EReal.coe_le_coe_iff.mpr (show -w.toReal ≤ cut v k x by linarith)
  rw [cut_coe hv k, le_max_iff] at ht
  have h₀ : ((-w.toReal : ℝ) : EReal) ≤ v x := ht.resolve_right
    (EReal.coe_lt_coe_iff.mpr (neg_lt_neg hk)).not_ge
  rw [he] at h₀
  have h₁ : u x ≠ ⊥ := by
    intro hh
    rw [hh, EReal.bot_add] at h₀
    exact (EReal.bot_lt_coe _).not_ge h₀
  have h₂ := EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hu) h₁
  refine ⟨h₁, sub_nonneg.mpr (EReal.coe_le_coe_iff.mp (h₂.le.trans hu)), ?_⟩
  rw [← h₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at h₀
  linarith

variable [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {A : ℝ}

theorem limit (hu : Measurable u) (hm : ∀ x, u x ≤ m)
    (hv : UpperSemicontinuous v) (hn : ∀ x, v x ≤ 0)
    (he : ∀ x, v x = u x + ((-m : ℝ) : EReal)) (ha : 0 ≤ A)
    (h : ∀ k, -(∫ x, cut v k x ∂ν) ≤ A) :
    (∀ᵐ x ∂ν, u x ≠ ⊥) ∧ Integrable (fun x => (u x).toReal) ν ∧
      -A ≤ (∫ x, (u x).toReal ∂ν) - m ∧ (∫ x, (u x).toReal ∂ν) - m ≤ 0 := by
  let F (k : ℕ) (x : Y) := ENNReal.ofReal (-cut v k x)
  let W (x : Y) := ⨆ k, F k x
  have hf (k) : Measurable (F k) := (cut_upper hv hn k).measurable.neg.ennreal_ofReal
  have hw : Measurable W := Measurable.iSup hf
  have hmono : Monotone F := fun _ _ hij x =>
    ENNReal.ofReal_le_ofReal (neg_le_neg (cut_antitone (hn x) hij))
  have hbound : (∫⁻ x, W x ∂ν) ≤ ENNReal.ofReal A := by
    unfold W
    rw [lintegral_iSup hf hmono]
    refine iSup_le fun k => ?_
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => -cut v k x) (cut_integrable hv hn k ν).neg
      (Eventually.of_forall fun x => neg_nonneg.mpr (cut_nonpos (hn x) k)), integral_neg]
    exact ENNReal.ofReal_le_ofReal (h k)
  have hfin := (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hh := ae_lt_top hw hfin
  refine of_majorant hu (integrable_toReal_of_lintegral_ne_top hw.aemeasurable hfin)
    (hh.mono fun x hx => remove_cut (hm x) (hn x) (he x) hx (fun k => le_iSup (F · x) k)) ?_
  rw [integral_toReal hw.aemeasurable hh]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal ha)

end SmallEigenvalues.PSH
