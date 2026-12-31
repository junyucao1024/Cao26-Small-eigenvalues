-- Adapted from Li24 for SmallEigenvalues. See vendor-licenses/li24/SOURCE.txt.
module

public import UniformSkoda.TestFunction.DivisorData
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# Holomorphic coordinate changes for the SNC volume charts

Only the initial coordinate change lemmas are needed here.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace UniformSkoda.Snc.Family

variable {p q : ℕ}

/-- A continuous identity off a coordinate hyperplane extends to the
centre by varying just the corresponding coordinate. -/
theorem eq_of_coord_ne {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {z : Ambient p q} (k : Option (Fin p)) {f g : Ambient p q → Y}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (he : ∀ᶠ w in 𝓝 z, w.1 k ≠ 0 → f w = g w) : f z = g z := by
  by_cases hz : z.1 k = 0
  · let L := fun t : ℂ => (Function.update z.1 k t, z.2)
    have hL : L 0 = z := Prod.ext (Function.update_eq_self_iff.mpr hz.symm) rfl
    have hc : Continuous L := by
      exact ((continuous_update (A := fun _ => ℂ) k).comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const
    have ht : Tendsto L (𝓝[≠] 0) (𝓝 z) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa only [hL] using hc.tendsto 0)
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht) ?_
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t ht' hne
    exact ht' (by simpa only [L, Function.update_self] using (show t ≠ 0 from hne))
  · exact he.self_of_nhds hz

namespace Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {P Q : S.Polydisc} {z : Ambient P.p P.q} {w : Ambient Q.p Q.q}
    {k : Option (Fin P.p)} {l : Option (Fin Q.p)}

theorem mem_component_iff (P : S.Polydisc) (k : Option (Fin P.p))
    {v : Ambient P.p P.q} (hv : v ∈ closedBall 0 1) :
    P.map v ∈ S.component (P.label k) ↔ v.1 k = 0 := by
  rw [P.branches v hv]
  exact ⟨fun ⟨j, he, hj⟩ => P.label.injective he ▸ hj, fun hk => ⟨k, rfl, hk⟩⟩

/-- Coordinate transition on an overlap, without any manifold
assumption outside the two adapted charts. -/
theorem analyticAt_transition (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) :
    AnalyticAt ℂ (Q.map.symm ∘ P.map) z :=
  ((Q.inverse w (ball_subset_closedBall hw)).comp_of_eq
    (P.analytic z (ball_subset_closedBall hz)) he).contDiffAt.analyticAt

theorem transition_tendsto (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) :
    Tendsto (Q.map.symm ∘ P.map) (𝓝 z) (𝓝 w) := by
  have ht := (analyticAt_transition hz hw he).continuousAt.tendsto
  simpa only [Function.comp_apply, he, Q.map.left_inv (Q.source (ball_subset_closedBall hw))]
    using ht

theorem transition_inverse (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : P.map z = Q.map w) :
    ∀ᶠ y in 𝓝 z, Q.map (Q.map.symm (P.map y)) = P.map y := by
  have hc := (P.analytic _ (ball_subset_closedBall hz)).continuousAt
  have ht : P.map z ∈ Q.map.target := he ▸ Q.map.map_source
    (Q.source (ball_subset_closedBall hw))
  exact (hc.eventually (Q.map.open_target.eventually_mem ht)).mono
    fun _ hy => Q.map.right_inv hy

end Polydisc
end UniformSkoda.Snc.Family
