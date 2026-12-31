module

public import SmallEigenvalues.Normalization.Extension
public import SmallEigenvalues.Normalization.Rotation
import UniformSkoda.Coordinates

/-!
# The continuous central lift to the joint graph

A point of the model gives an approaching filter on the punctured base
change. Each defined section has a limit along that same filter. These
limits vary continuously, also across intersections of the components.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Resolved

open Central Central.Cover

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n m : ℕ} {D : Degeneration E X n} {c : Chart Y}
    (R : Resolved D Y) (hm : 0 < m)

open scoped Classical

/-- One common approaching filter is used for all local sections. -/
@[expose] def graphPoint (y : R.model.fibre 0) : Point E D.π m where
  x := R.μ y
  central := by
    rw [R.equation, show R.model.π y = 0 from y.property, zero_pow R.pos.ne']
  value s := if (R.μ y, 0) ∈ s.domain then
      limUnder (𝓝[punctured R.model.π m] (y.val, 0)) (s.f ∘ R.liftPair) else 0
  off _ h := ite_eq_right h
  graph := by
    let l := 𝓝[punctured R.model.π m] (y.val, 0)
    have hl : l.NeBot := R.approach_neBot hm y.property
    refine ⟨l.map R.liftPair, inferInstance, ?_, mem_map.mpr
      (mem_of_superset self_mem_nhdsWithin R.liftPair_punctured), ?_⟩
    · rw [← R.liftPair_zero y]
      exact (R.continuous_liftPair.tendsto _).mono_left nhdsWithin_le_nhds
    intro s hs
    obtain ⟨a, ha⟩ := R.section_limit hm y.property s hs
    rw [ite_eq_left hs, ha.limUnder_eq]
    exact tendsto_map'_iff.mpr ha

theorem value_limit (y : R.model.fibre 0) {s : Section E D.π m}
    (hs : (R.μ y, 0) ∈ s.domain) :
    Tendsto (s.f ∘ R.liftPair) (𝓝[punctured R.model.π m] (y.val, 0))
      (𝓝 ((R.graphPoint hm y).value s)) := by
  have := R.approach_neBot hm (show R.model.π y = 0 from y.property)
  obtain ⟨a, ha⟩ := R.section_limit hm y.property s hs
  simp only [graphPoint, ite_eq_left hs, ha.limUnder_eq]
  exact ha

private theorem limits_near {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {S : Set B} {q : Z → B} (hq : Continuous q) (hn : ∀ z, (𝓝[S] (q z)).NeBot)
    {f : B → ℂ} {v : Z → ℂ} {z : Z} (hf : ∀ᶠ y in 𝓝 z, Tendsto f (𝓝[S] (q y)) (𝓝 (v y))) :
    ContinuousAt v z := by
  intro U hU
  obtain ⟨K, hk, hc, hs⟩ := exists_mem_nhds_isClosed_subset hU
  have he : ∀ᶠ b in 𝓝[S] (q z), f b ∈ K := hf.self_of_nhds.eventually hk
  have h' : ∀ᶠ b in 𝓝 (q z), ∀ᶠ a in 𝓝[S] b, f a ∈ K := by
    simp only [eventually_nhdsWithin_iff] at he ⊢
    exact eventually_eventually_nhds.mpr he
  apply mem_map.mpr
  filter_upwards [hf, (hq.tendsto z).eventually h'] with y hy ht
  have := hn y
  exact hs (hc.mem_of_tendsto hy ht)

theorem continuous_graphPoint : Continuous (R.graphPoint hm) := by
  have hp : Continuous (fun y : R.model.fibre 0 => R.μ y) :=
    R.continuous.comp continuous_subtypeVal
  refine continuous_into hp fun s U ho => isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have hd : ∀ᶠ w : R.model.fibre 0 in 𝓝 y, (R.μ w, 0) ∈ s.domain :=
    (hp.prodMk continuous_const).continuousAt.eventually (s.isOpen.eventually_mem hy.1)
  have hav : ContinuousAt (fun w => (R.graphPoint hm w).value s) y :=
    limits_near (q := fun w : R.model.fibre 0 => (w.val, (0 : ℂ)))
      (continuous_subtypeVal.prodMk continuous_const) (fun w => R.approach_neBot hm w.property)
      (hd.mono fun w hw => R.value_limit hm w hw)
  filter_upwards [hd, hav.eventually (ho.eventually_mem hy.2)] with w hw hv
  exact ⟨hw, hv⟩

theorem compact_graph_image : IsCompact (Set.range (R.graphPoint hm)) := by
  let : CompactSpace (R.model.fibre 0) := isCompact_iff_compactSpace.mp R.model.isCompact_central
  exact isCompact_range (R.continuous_graphPoint hm)

end SmallEigenvalues.Resolved
