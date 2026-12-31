module

public import SmallEigenvalues.Fibre.Induced
public import SmallEigenvalues.Lower.Comparison
import CalabiYau.Geometry.Complex.Forms.Positive

/-!
# Restricting Levi form estimates to an arbitrary fibre chart

A logarithm of a defining function is smooth away from the divisor.
Even at a point where the preferred fibre chart differs from the chart
giving a Levi estimate, the chain rule involves only the first derivative
of a holomorphic map. No bound for that derivative is needed.
-/

public section
noncomputable section

open Set Filter Metric ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues.Fibre

variable {n : ℕ}

theorem abs_trace_le {ω₀ α : Space n [⋀^Fin 2]→L[ℝ] ℝ} {C : ℝ}
    (hω : ω₀.IsPositive) (hα : α.IsOneOne)
    (hb : ∀ v, |α ![v, Complex.I • v]| ≤ C * ω₀ ![v, Complex.I • v]) :
    |relTrace ω₀ α| ≤ n * C := by
  have h₁ : (C • ω₀ - α).IsNonneg := by
    refine ⟨(hω.1.smul C).sub hα, fun v => ?_⟩
    exact sub_nonneg.mpr (le_trans (le_abs_self _) (hb v))
  have h₂ : (C • ω₀ - -α).IsNonneg := by
    refine ⟨(hω.1.smul C).sub hα.neg, fun v => ?_⟩
    exact sub_nonneg.mpr (le_trans (neg_le_abs _) (hb v))
  refine abs_le.mpr ⟨?_, relTrace_le_of_isNonneg_smul_sub hω hα h₁⟩
  have hm := relTrace_le_of_isNonneg_smul_sub hω hα.neg h₂
  rw [relTrace_neg] at hm
  exact neg_le.mp hm

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {S : Family E X I (n + 1)}
    {t : ℂ} [Nearby S t] {P : S.Polydisc} {x : S.fibre t}
    {z : Ambient P.p P.q} {f : X → ℝ}

/-- The preferred graph followed by a possibly different ambient chart. -/
@[expose] def toAmbient (P : S.Polydisc) (x : S.fibre t) : Space n → Ambient P.p P.q :=
  P.map.symm ∘ (patch x).graphParam t ∘ cart n

theorem toAmbient_self (hz : z ∈ ball 0 1) (hx : P.map z = x.val) :
    toAmbient P x (ec x x) = z := by
  simp only [toAmbient, Function.comp_apply, graph_at_centre, ← hx]
  exact P.map.left_inv (P.source (ball_subset_closedBall hz))

theorem analytic_toAmbient (hz : z ∈ ball 0 1) (hx : P.map z = x.val) :
    AnalyticAt ℂ (toAmbient P x) (ec x x) := by
  have hm := mem_graph (x := x) (mem_extChartAt_target x)
  have h := Family.Polydisc.analyticAt_transition ((patch x).graph_mem hm) hz
    ((graph_at_centre x).trans hx.symm)
  exact (h.comp ((patch x).analyticAt_graph hm)).comp ((cart n).analyticAt _)

theorem pull_chart {Y : Type*} (hz : z ∈ ball 0 1) (hx : P.map z = x.val) (f : X → Y) :
    ((fun y : S.fibre t => f y.val) ∘ (ec x).symm) =ᶠ[𝓝 (ec x x)]
      (f ∘ P.map) ∘ toAmbient P x := by
  have ht : x.val ∈ P.map.target :=
    hx ▸ P.map.map_source (P.source (ball_subset_closedBall hz))
  have hc : ContinuousAt (fun w => ((ec x).symm w).val) (ec x x) :=
    continuous_subtypeVal.continuousAt.comp
      ((continuousOn_extChartAt_symm x).continuousAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))
  have ht' : ((ec x).symm (ec x x)).val ∈ P.map.target := by
    rwa [(ec x).left_inv (mem_extChartAt_source x)]
  filter_upwards [(isOpen_extChartAt_target x).eventually_mem (mem_extChartAt_target x),
    hc.eventually (P.map.open_target.eventually_mem ht')] with w hw htw
  change f ((ec x).symm w).val =
    f (P.map (P.map.symm ((patch x).graphParam t (cart n w))))
  rw [← ec_symm_val hw, P.map.right_inv htw]

theorem smooth_pull_at (hz : z ∈ ball 0 1) (hx : P.map z = x.val)
    (hf : ContDiffAt ℝ ∞ (f ∘ P.map) z) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (fun y : S.fibre t => f y.val) x := by
  have ht : ContDiffAt ℂ ∞ (toAmbient P x) (ec x x) := (analytic_toAmbient hz hx).contDiffAt
  rw [← toAmbient_self hz hx] at hf
  have h := hf.comp _ (ht.restrict_scalars ℝ)
  apply contMDiffAt_iff_source.mpr
  exact (h.contMDiffAt.congr_of_eventuallyEq (pull_chart hz hx f)).contMDiffWithinAt

theorem mddbar_pull (hz : z ∈ ball 0 1) (hx : P.map z = x.val)
    (hf : ContDiffAt ℝ 2 (f ∘ P.map) z) (v : Space n) :
    mddbar n (fun y : S.fibre t => f y.val) x ![v, Complex.I • v] =
      levi (f ∘ P.map) z (fderiv ℂ (toAmbient P x) (ec x x) v) / 2 := by
  have ht : ContDiffAt ℂ 2 (toAmbient P x) (ec x x) := (analytic_toAmbient hz hx).contDiffAt
  rw [← toAmbient_self hz hx] at hf
  unfold mddbar
  rw [ddbar_congr (pull_chart hz hx f), ddbar_eval (hf.comp _ (ht.restrict_scalars ℝ)),
    levi_comp hf ht, toAmbient_self hz hx]

theorem laplacian_bound (h : S.KahlerPotentials) (hz : z ∈ ball 0 1) (hx : P.map z = x.val)
    (hf : ContDiffAt ℝ 2 (f ∘ P.map) z)
    (hs : Smooth n (fun y : S.fibre t => f y.val)) {C : ℝ}
    (hb : ∀ v, |levi (f ∘ P.map) z v| ≤ C * h.metric.lengthSq P z v) :
    |(induced h t).laplacian (fun y : S.fibre t => f y.val) x| ≤ n * (C / 4) := by
  obtain ⟨V, hv, hm⟩ := h.cover (P.map z)
  have hz' := ball_subset_closedBall hz
  have hV : ContDiffAt ℝ 2 (V.pot ∘ P.map) z := (h.smooth _ _ hv _ hz' hm).of_le (by simp)
  refine abs_trace_le ((induced h t).isPositive x) (isOneOne_mddbar hs x) ?_
  intro v
  change _ ≤ C / 4 * form h t x _
  rw [form_eq h hv (hx ▸ hm), mddbar_pull hz hx hf]
  change _ ≤ C / 4 * mddbar n (fun y : S.fibre t => V.pot y.val) x _
  rw [mddbar_pull hz hx hV, h.length_eq P hz' hv hm, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  set u := fderiv ℂ (toAmbient P x) (ec x x) v
  change |levi (f ∘ P.map) z u| / 2 ≤ C / 4 * (4 * h.metric.lengthSq P z u / 2)
  linarith [hb u]

end SmallEigenvalues.Fibre
