module

public import SmallEigenvalues.Normalization.Lift
public import SmallEigenvalues.Normalization.Orbit
public import SmallEigenvalues.Central.Dense

/-!
# Properness and surjectivity of the central lift

For an arbitrary approaching filter choose one N-th root of each base
coordinate, and lift to the unique point of that smooth model fibre.
Compactness gives a cluster point. Passing to a finer filter preserves
*all* limiting values of the defining sections of a graph point.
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

variable [T2Space X]

include hm in
private theorem approach_lifts {x : X} {l : Filter (X × ℂ)} [l.NeBot]
    (hn : l ≤ 𝓝 (x, 0)) (hp : punctured D.π m ∈ l) :
    ∃ y : R.model.fibre 0, R.μ y = x ∧
      (Filter.map R.liftPair (𝓝[punctured R.model.π m] (y.val, 0)) ⊓ l).NeBot := by
  classical
  let u (v : X × ℂ) := root R.pos v.2
  have hu (v : X × ℂ) : u v ^ R.N = v.2 := root_pow _ _
  have hne (v : X × ℂ) (hv : v ∈ punctured D.π m) : u v ≠ 0 :=
    fun h => hv.2 ((hu v).symm.trans (by rw [h, zero_pow R.pos.ne']))
  have hv (v : X × ℂ) (hv : v ∈ punctured D.π m) :
      ∃ y : Y, R.model.π y = u v ^ m ∧ R.μ y = v.1 := by
    apply (R.bij _ (pow_ne_zero m (hne v hv))).surjOn
    change D.π v.1 = (u v ^ m) ^ R.N
    rw [← pow_mul, mul_comm, pow_mul, hu, hv.1]
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hp
  have : Nonempty Y := (hv a ha).nonempty
  choose! f hf hμ using hv
  have ht : Tendsto u l (𝓝 0) :=
    tendsto_root R.pos ((continuous_snd.tendsto (x, 0)).mono_left hn)
  have hπ : Tendsto (R.model.π ∘ f) l (𝓝 0) := by
    have h' : Tendsto (fun v => u v ^ m) l (𝓝 0) := by
      simpa only [zero_pow hm.ne'] using ht.pow m
    exact h'.congr' (eventually_of_mem hp fun v h => (hf v h).symm)
  have hμ' : Tendsto (R.μ ∘ f) l (𝓝 x) :=
    ((continuous_fst.tendsto (x, 0)).mono_left hn).congr'
      (eventually_of_mem hp fun v h => (hμ v h).symm)
  obtain ⟨ρ, hρ, hk⟩ := R.model.proper
  obtain ⟨y, _, hy⟩ := hk.exists_mapClusterPt (u := f) (f := l)
    (le_principal_iff.mpr (hπ (closedBall_mem_nhds 0 hρ)))
  let l' := comap f (𝓝 y) ⊓ l
  have hnb : l'.NeBot := neBot_inf_comap_iff_map'.mpr hy
  have hle : l' ≤ l := inf_le_right
  have hfy : Tendsto f l' (𝓝 y) := tendsto_iff_comap.mpr inf_le_left
  have hy0 : R.model.π y = 0 :=
    tendsto_nhds_unique ((R.model.continuous.tendsto _).comp hfy) (hπ.mono_left hle)
  have hyx : R.μ y = x :=
    tendsto_nhds_unique ((R.continuous.tendsto _).comp hfy) (hμ'.mono_left hle)
  refine ⟨⟨y, hy0⟩, hyx, ?_⟩
  let g (v : X × ℂ) := (f v, u v)
  have hg : Tendsto g l' (𝓝[punctured R.model.π m] (y, 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hfy.prodMk_nhds (ht.mono_left hle),
      eventually_of_mem (hle hp) fun v h => ⟨hf v h, hne v h⟩⟩
  have he : R.liftPair ∘ g =ᶠ[l'] id :=
    eventually_of_mem (hle hp) fun v h => Prod.ext (hμ v h) (hu _)
  apply hnb.mono
  refine le_inf ?_ hle
  have hmap := Filter.map_mono (m := R.liftPair) hg
  rwa [Filter.map_map, Filter.map_congr he, Filter.map_id] at hmap

theorem graph_surjective : Function.Surjective (R.graphPoint hm) := by
  intro p
  obtain ⟨l, hl, hn, hp, hv⟩ := p.graph
  obtain ⟨y, hy, hb⟩ := R.approach_lifts hm hn hp
  refine ⟨y, Point.ext hy (funext fun s => ?_)⟩
  by_cases hs : (p.x, 0) ∈ s.domain
  · have hd : (R.μ y, 0) ∈ s.domain := by rwa [hy]
    have ht := tendsto_map'_iff.mpr (R.value_limit hm y hd)
    exact tendsto_nhds_unique (ht.mono_left inf_le_left) ((hv s hs).mono_left inf_le_right)
  exact ((R.graphPoint hm y).off s (by change (R.μ y, 0) ∉ s.domain; rwa [hy])).trans
    (p.off s hs).symm

include R hm in
theorem compact_graph : IsCompact (univ : Set (Point E D.π m)) := by
  rw [← (R.graph_surjective hm).range_eq]
  exact R.compact_graph_image hm

variable [IsManifold 𝓘(ℂ, E) ω X]

include R hm in
theorem projection_range :
    Set.range (Point.x (E := E) (π := D.π) (m := m)) = level D.π 0 := by
  refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨p, rfl⟩
    exact p.central
  let l := 𝓝[{y | D.π y ≠ 0}] x
  have hl : l.NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [mem_closure_iff_frequently]
    exact fun hn => D.not_zero_germ hx (hn.mono fun _ h => not_not.mp h)
  let g (y : X) := (y, root hm (D.π y))
  have ht : Tendsto g l (𝓝 (x, 0)) := by
    have hπ : Tendsto D.π (𝓝 x) (𝓝 0) := by
      rw [← show D.π x = 0 from hx]
      exact D.continuous.tendsto _
    exact (tendsto_id.prodMk_nhds (tendsto_root hm hπ)).mono_left nhdsWithin_le_nhds
  have hp : punctured D.π m ∈ l.map g := by
    apply mem_map.mpr
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine ⟨(root_pow hm _).symm, ?_⟩
    intro h
    change root hm (D.π y) = 0 at h
    exact hy ((root_pow hm _).symm.trans (by rw [h, zero_pow hm.ne']))
  obtain ⟨y, hy, _⟩ := R.approach_lifts hm ht hp
  exact ⟨R.graphPoint hm y, hy⟩

include R hm in
theorem projection_open {U : Set (Point E D.π m)} (ho : IsOpen U)
    {p : Point E D.π m} (hp : p ∈ U) :
    Point.x '' U ∈ 𝓝[level D.π 0] p.x := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  rw [mem_nhdsWithin_iff_eventually, ← R.projection_range hm]
  exact Rotation.projection_near hm D.holomorphic (R.compact_graph hm) ho hp

end SmallEigenvalues.Resolved
