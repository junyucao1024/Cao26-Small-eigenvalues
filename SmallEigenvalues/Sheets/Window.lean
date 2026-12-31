module

public import SmallEigenvalues.Sheets.Weight
import Mathlib.Analysis.Complex.AbsMax

/-!
# Uniform bounds on vertical discs

The quotient by a moving power is analytic across its centre. We bound
it on a larger circle, independently of the root and its power chart.
This gives local boundedness even over collisions.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

open Vertical

namespace Axis

variable (C : Axis E X n) {u : Space n → ℂ} {a b : ℂ} {y : Space n × ℂ}

variable {T : Set (Point E π m)}
open scoped Classical

variable {k : ℕ} {r R M : ℝ}

private theorem quotient {f g : ℂ → ℂ} (hr : 0 < r) (hs : r < R)
    (ha : ∀ v ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f v)
    (hm : ∀ v ∈ closedBall (0 : ℂ) R, ‖f v‖ ≤ M)
    (hb : b ∈ closedBall (0 : ℂ) r) (hg : AnalyticAt ℂ g b) (hz : g b = 0)
    (he : ∀ᶠ v in 𝓝 b, f v = g v ^ d) (hv : a ∈ closedBall (0 : ℂ) r) (hne : a ≠ b) :
    ‖f a / (a - b) ^ d‖ ≤ M / (R - r) ^ d := by
  let H := fun v => if v = b then (dslope g b v) ^ d else f v / (v - b) ^ d
  have hR := hr.trans hs
  have hd : DifferentiableOn ℂ H (closure (ball 0 R)) := by
    rw [closure_ball _ hR.ne']
    intro v h
    by_cases h' : v = b
    · subst v
      apply DifferentiableAt.differentiableWithinAt
      apply ((hg.dslope b).differentiableAt.fun_pow d).congr_of_eventuallyEq
      filter_upwards [he] with w hw
      unfold H
      split_ifs with hh
      · rfl
      rw [dslope_of_ne _ hh, slope_def_field, hz, sub_zero, hw, div_pow]
    apply DifferentiableAt.differentiableWithinAt
    apply ((ha _ h).differentiableAt.fun_div
      ((differentiableAt_id.sub_const b).fun_pow d) (pow_ne_zero d (sub_ne_zero.mpr h'))).congr_of_eventuallyEq
    exact (eventually_ne_nhds h').mono fun w hw => ite_eq_right hw
  obtain ⟨w, hw, hh⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0, mem_ball_self hR⟩ hd.diffContOnCl
  rw [frontier_ball _ hR.ne'] at hw
  have h₁ : R - r ≤ ‖w - b‖ := by
    rw [mem_sphere_zero_iff_norm] at hw
    rw [mem_closedBall_zero_iff] at hb
    exact (sub_le_sub hw.ge hb).trans (norm_sub_norm_le _ _)
  have h₂ : w ≠ b := sub_ne_zero.mp (norm_pos_iff.mp ((sub_pos.mpr hs).trans_le h₁))
  have h₃ : ‖H a‖ ≤ ‖H w‖ := hh (subset_closure (closedBall_subset_ball hs hv))
  simp only [H, ite_eq_right hne, ite_eq_right h₂] at h₃
  apply h₃.trans
  rw [norm_div, norm_pow]
  have hm' := hm _ (sphere_subset_closedBall hw)
  exact div_le_div₀ ((norm_nonneg _).trans hm') hm' (pow_pos (sub_pos.mpr hs) _)
    (pow_le_pow_left₀ (sub_pos.mpr hs).le h₁ _)

/-- The estimates in a fixed vertical disc over one horizontal coordinate. -/
structure Window (π : X → ℂ) (d k : ℕ) (r M : ℝ) (z : Space n) : Prop where
  pos : 0 < r
  disc : Disc (C.cut π d) r k z
  source : ∀ b ∈ closedBall (0 : ℂ) r, (z, b) ∈ C.chart.source
  hol : ∀ b ∈ closedBall (0 : ℂ) r, AnalyticAt ℂ (π ∘ C.chart) (z, b)
  cap : ∀ b ∈ closedBall (0 : ℂ) r, ‖vertical d (π ∘ C.chart) (z, b)‖ ≤ M
  ratio : ∀ b ∈ closedBall (0 : ℂ) r, C.Eligible π d (z, b) →
    ∀ v ∈ closedBall (0 : ℂ) r, v ≠ b → ‖π (C.chart (z, v)) / (v - b) ^ d‖ ≤ M

theorem window (hc : 0 ∈ C.chart.source) (hf : AnalyticAt ℂ (π ∘ C.chart) 0)
    (hn : ¬∀ᶠ w in 𝓝 (0 : ℂ), C.cut π d (0, w) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ (k : ℕ) (M : ℝ), 1 ≤ M ∧
      ∀ᶠ z in 𝓝 (0 : Space n), C.Window π d k r M z := by
  let F := π ∘ C.chart
  let D := max (‖F 0‖ + 1) (‖vertical d F 0‖ + 1)
  have h₁ : ∀ᶠ y in 𝓝 (0 : Space n × ℂ), y ∈ C.chart.source ∧ AnalyticAt ℂ F y ∧
      ‖F y‖ ≤ D ∧ ‖vertical d F y‖ ≤ D := by
    apply (C.chart.open_source.eventually_mem hc).and (hf.eventually_analyticAt.and _)
    exact (hf.continuousAt.norm.eventually_le_const ((lt_add_one _).trans_le (le_max_left _ _))).and
      ((analytic_vertical d hf).continuousAt.norm.eventually_le_const
        ((lt_add_one _).trans_le (le_max_right _ _)))
  obtain ⟨R, hR, hb⟩ := nhds_basis_closedBall.mem_iff.mp h₁
  obtain ⟨r, hr, k, he⟩ := disc (cart n) (analytic_vertical (d-1) hf) hn (ball_mem_nhds 0 hR)
  have hs : r < R := by
    have := he.self_of_nhds.2 r (by simpa only [mem_closedBall_zero_iff,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using le_rfl)
    simpa only [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, norm_zero, max_eq_right hr.le] using this
  let M := max D (D / (R-r)^d)
  have hm : 1 ≤ M := (le_add_of_nonneg_left (norm_nonneg _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨r, hr, k, M, hm, ?_⟩
  filter_upwards [he, closedBall_mem_nhds (0 : Space n) hR] with z hz hz'
  have hh (b : ℂ) (h : b ∈ closedBall (0 : ℂ) R) := hb (show (z, b) ∈ closedBall 0 R by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.mp hz') (mem_closedBall_zero_iff.mp h))
  have hh' (b : ℂ) (h : b ∈ closedBall (0 : ℂ) r) := hh b (closedBall_subset_closedBall hs.le h)
  refine ⟨hr, hz.1, fun b h => (hh' b h).1, fun b h => (hh' b h).2.1,
    fun b h => (hh' b h).2.2.2.trans (le_max_left _ _), ?_⟩
  intro b h he' a ha hn'
  obtain ⟨g, hg⟩ := he'.2.2
  have ht : ContinuousAt (fun v => C.chart (z, v)) b :=
    (C.chart.continuousAt he'.1).comp (continuousAt_const.prodMk continuousAt_id)
  exact (quotient (f := fun v => F (z, v)) hr hs (fun v hv => analytic_slice (hh v hv).2.1)
    (fun v hv => (hh v hv).2.2.1) h (analytic_slice (C.analytic he'.1 hg.holomorphic))
    hg.2.1 (ht.eventually hg.equation) ha hn').trans (le_max_right _ _)

end Axis
end SmallEigenvalues
