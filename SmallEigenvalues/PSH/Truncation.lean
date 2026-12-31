module

public import PshLines.FirstPass.ContinuousUscMajorants
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Bounded truncations at the poles

The real truncation is the floor from PshLines, with top level zero.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

namespace SmallEigenvalues.PSH

variable {Y : Type*} {u : Y → EReal} {x : Y} {m : ℝ}

open PshLines.FirstPass

@[expose] def cut (u : Y → EReal) (k : ℕ) (x : Y) := uscFloor 0 k (u x)

theorem cut_coe (hx : u x ≤ 0) (k : ℕ) :
    (cut u k x : EReal) = max (u x) ((-(k : ℝ)) : EReal) := by
  rw [cut, coe_uscFloor (ne_top_of_le_ne_top (by simp) hx), zero_sub, EReal.coe_neg]

theorem cut_nonpos (hx : u x ≤ 0) (k : ℕ) : cut u k x ≤ 0 := by
  rw [← EReal.coe_le_coe_iff, cut_coe hx, EReal.coe_zero]
  exact max_le hx (by simp)

theorem cut_bound (hx : u x ≤ 0) (k : ℕ) : ‖cut u k x‖ ≤ k := by
  rw [Real.norm_eq_abs, abs_of_nonpos (cut_nonpos hx k), neg_le]
  rw [← EReal.coe_le_coe_iff, cut_coe hx]
  exact le_max_right _ _

theorem cut_zero (hx : u x = 0) (k : ℕ) : cut u k x = 0 := by
  refine (cut_nonpos hx.le k).antisymm ?_
  rw [← EReal.coe_le_coe_iff, cut_coe hx.le, EReal.coe_zero, hx]
  exact le_max_left _ _

theorem cut_antitone (hx : u x ≤ 0) : Antitone fun k => cut u k x := by
  exact uscFloor_antitone (ne_top_of_le_ne_top (by simp) hx)

variable [TopologicalSpace Y]

theorem cut_upper (hu : UpperSemicontinuous u) (h : ∀ x, u x ≤ 0) (k : ℕ) :
    UpperSemicontinuous (cut u k) := by
  intro x a ha
  change cut u k x < a at ha
  rw [← EReal.coe_lt_coe_iff, cut_coe (h x), max_lt_iff] at ha
  filter_upwards [hu x _ ha.1] with y hy
  change cut u k y < a
  rw [← EReal.coe_lt_coe_iff, cut_coe (h y)]
  exact max_lt hy ha.2

variable [MeasurableSpace Y] [BorelSpace Y]

theorem cut_integrable (hu : UpperSemicontinuous u) (h : ∀ x, u x ≤ 0) (k : ℕ)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (cut u k) μ :=
  (integrable_const (k : ℝ)).mono' (cut_upper hu h k).measurable.aestronglyMeasurable
    (Eventually.of_forall fun y => cut_bound (h y) k)

end SmallEigenvalues.PSH
