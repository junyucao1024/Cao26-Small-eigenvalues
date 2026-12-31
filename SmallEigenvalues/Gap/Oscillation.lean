module

public import SmallEigenvalues.Fibre.Box
import Mathlib.Tactic

/-!
# Small oscillation propagates vanishing across a unit ball
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

variable {n : ℕ}

local notation "U" => ball (0 : Space n) 1
local notation "V" => closedBall (0 : Space n) 2

private theorem int_sq {f : Space n → ℝ} (hf : ContinuousOn f V)
    {K : Set (Space n)} (hs : K ⊆ V) : IntegrableOn (fun z => f z ^ 2) K volume :=
  ((hf.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set hs

private theorem mean_le {K : Set (Space n)} (hs : K ⊆ U)
    {f : Space n → ℝ} (hf : ContinuousOn f V) (a : ℝ) :
    volume.real K * a ^ 2 ≤ 2 * (∫ z in K, f z ^ 2) + 2 * ∫ z in U, (f z - a) ^ 2 := by
  have hs' : U ⊆ V := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hi := int_sq hf (hs.trans hs')
  have hj := int_sq (hf.sub continuousOn_const) (hs.trans hs') (K := K) (f := fun z => f z - a)
  have hk : volume K ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono (hs.trans hs'))
  have ha := setIntegral_mono_set (int_sq (f := fun z => f z - a) (hf.sub continuousOn_const) hs')
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ h => hs h)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hj.const_mul _),
    ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono (integrableOn_const hk) ((hi.const_mul _).add (hj.const_mul _))
    fun z => by nlinarith [sq_nonneg (2 * f z - a)]

private theorem total_le {f : Space n → ℝ} (hf : ContinuousOn f V) (a : ℝ) :
    (∫ z in U, f z ^ 2) ≤ 2 * (∫ z in U, (f z - a) ^ 2) + 2 * (volume.real U * a ^ 2) := by
  have hs : U ⊆ V := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hi := int_sq (f := fun z => f z - a) (hf.sub continuousOn_const) hs
  have hj : IntegrableOn (fun _ : Space n => a^2) U volume :=
    integrableOn_const measure_ball_lt_top.ne
  rw [← smul_eq_mul (volume.real U), ← setIntegral_const, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) (hj.const_mul _)]
  exact integral_mono (int_sq hf hs) ((hi.const_mul _).add (hj.const_mul _))
    fun z => by nlinarith [sq_nonneg (f z - 2 * a)]

theorem propagate_mean {K : Set (Space n)} (ho : IsOpen K) (hne : K.Nonempty) (hs : K ⊆ U)
    {f : ℕ → Space n → ℝ} {a : ℕ → ℝ}
    (hf : ∀ᶠ j in atTop, ContinuousOn (f j) V)
    (h₁ : Tendsto (fun j => ∫ z in K, (f j z)^2) atTop (𝓝 0))
    (h₂ : Tendsto (fun j => ∫ z in U, (f j z - a j)^2) atTop (𝓝 0)) :
    Tendsto (fun j => (a j)^2) atTop (𝓝 0) := by
  have hK : 0 < volume.real K := ENNReal.toReal_pos (ho.measure_pos volume hne).ne'
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hs))
  have ht := ((h₁.const_mul 2).add (h₂.const_mul 2)).div_const (volume.real K)
  simp only [mul_zero, add_zero, zero_div] at ht
  apply squeeze_zero' (.of_forall fun _ => sq_nonneg _) _ ht
  exact hf.mono fun j hj => (le_div_iff₀' hK).mpr (mean_le hs hj (a j))

theorem propagate_ball {f : ℕ → Space n → ℝ} {a : ℕ → ℝ}
    (hf : ∀ᶠ j in atTop, ContinuousOn (f j) V)
    (h₁ : Tendsto (fun j => (a j)^2) atTop (𝓝 0))
    (h₂ : Tendsto (fun j => ∫ z in U, (f j z - a j)^2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z in U, (f j z)^2) atTop (𝓝 0) := by
  have ht := (h₂.const_mul 2).add ((h₁.const_mul (volume.real U)).const_mul 2)
  simp only [mul_zero, add_zero] at ht
  exact squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (hf.mono fun j hj => total_le hj (a j)) ht

end SmallEigenvalues.Gap
