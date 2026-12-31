module

public import SmallEigenvalues.Normalization.Norm
public import SmallEigenvalues.Normalization.Separation
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Tactic

/-!
# Fibres of the projection are root-of-unity orbits

A product over all translates descends and extends on the original
manifold. Its value is constant on the fibre. If two orbits differed,
a separating section would give a product zero on one and nonzero on
the other. Compactness then gives relative openness of the projection.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

namespace Rotation

section

variable [Fintype (rootsOfUnity m ℂ)] (s : Section E π m)

private theorem product_limit {p : Point E π m} (hs : s.Defined p)
    {x : X} (he : p.x = x) {v : X → ℂ} (hv : ContinuousAt v x)
    (hf : ∀ᶠ y in 𝓝 x, ∀ w : ℂ, (y, w) ∈ punctured π m → orbitProduct s (y, w) = v y) :
    (∏ ζ : rootsOfUnity m ℂ, (pointMap ζ p).value s) = v x := by
  subst x
  obtain ⟨l, hl, hn, hp, ha⟩ := p.graph
  have ht : Tendsto Prod.fst l (𝓝 p.x) := (continuous_fst.tendsto (p.x, 0)).mono_left hn
  have hu : Tendsto (orbitProduct s) l
      (𝓝 (∏ ζ : rootsOfUnity m ℂ, (pointMap ζ p).value s)) :=
    tendsto_finsetProd (f := fun ζ y => s.f (act ζ y)) _ fun ζ _ =>
      ha (sectionMap ζ s) ((mem_domain ζ).mpr hs)
  refine tendsto_nhds_unique hu ((hv.tendsto.comp ht).congr' ?_)
  filter_upwards [hp, ht.eventually hf] with y hy hy'
  exact (hy' _ hy).symm

variable [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E]

/-- The product over all rotations is the restriction of a holomorphic
germ on the total space. Its values on *every* nearby branch are fixed. -/
theorem product_germ (hm : 0 < m) (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π)
    {p : Point E π m} (hs : s.Defined p) :
    ∃ v : X → ℂ, ∀ᶠ x in 𝓝 p.x, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω v x ∧
      ∀ q : Point E π m, q.x = x → (∏ ζ : rootsOfUnity m ℂ, (pointMap ζ q).value s) = v x := by
  let c := chartAt E p.x
  have hx : p.x ∈ c.source := mem_chart_source _ _
  have hy : c p.x ∈ c.target := c.map_source hx
  have hc (z : E) (hz : z ∈ c.target) :
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
  have hg : AnalyticAt ℂ (π ∘ c.symm) (c p.x) :=
    (hπ.contMDiffAt.comp _ (hc _ hy)).contDiffAt.analyticAt
  have hd : (c.symm (c p.x), (0 : ℂ)) ∈ s.domain := by rw [c.left_inv hx]; exact hs
  have h0 : (π ∘ c.symm) (c p.x) = 0 := by rw [Function.comp_apply, c.left_inv hx, p.central]
  obtain ⟨f, hf, h⟩ := extend_product s hm
    (eventually_of_mem (c.open_target.mem_nhds hy) hc) hg (.of_forall fun _ => rfl) h0 hd
  have ht := c.continuousAt hx
  have h' : ∀ᶠ y in 𝓝 p.x, ∀ w : ℂ,
      (y, w) ∈ punctured π m → orbitProduct s (y, w) = (f ∘ c) y := by
    filter_upwards [c.open_source.eventually_mem hx, ht.eventually h] with y hy' he'
    rwa [c.left_inv hy'] at he'
  refine ⟨f ∘ c, ?_⟩
  have hs' : ∀ᶠ y in 𝓝 p.x, (y, (0 : ℂ)) ∈ s.domain :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (s.isOpen.eventually_mem hs)
  filter_upwards [c.open_source.eventually_mem hx, ht.eventually hf.eventually_analyticAt,
    hs', eventually_eventually_nhds.mpr h'] with y hy' hf' hd' he'
  have hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω (f ∘ c) y :=
    (hf'.contDiffAt.contMDiffAt (n := ω)).comp y
      (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy'))
  refine ⟨hv, fun q hq => product_limit s ?_ hq hv.continuousAt he'⟩
  rwa [Section.Defined, hq]

theorem product_constant (hm : 0 < m) (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π)
    {p q : Point E π m} (he : p.x = q.x) (hs : s.Defined p) :
    (∏ ζ : rootsOfUnity m ℂ, (pointMap ζ p).value s) =
      ∏ ζ : rootsOfUnity m ℂ, (pointMap ζ q).value s := by
  obtain ⟨_, h⟩ := product_germ s hm hπ hs
  have hv := h.self_of_nhds.2
  exact (hv p rfl).trans (hv q he.symm).symm

end

theorem pointMap_one (p : Point E π m) : pointMap 1 p = p := by
  refine Point.ext rfl (funext fun s => ?_)
  by_cases hs : (p.x, 0) ∈ s.domain
  · obtain ⟨l, hl, _, _, h⟩ := p.graph
    refine tendsto_nhds_unique (h (sectionMap 1 s) ((mem_domain _).mpr hs))
      ((h s hs).congr' (.of_forall fun v => ?_))
    change s.f v = s.f (act 1 v)
    simp [act, scalar]
  exact ((pointMap 1 p).off s hs).trans (p.off s hs).symm

variable [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E]

theorem transitive (hm : 0 < m) (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π)
    {p q : Point E π m} (he : p.x = q.x) :
    ∃ ζ : rootsOfUnity m ℂ, pointMap ζ q = p := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let := Fintype.ofFinite (rootsOfUnity m ℂ)
  by_contra hn
  obtain ⟨s, hs, hz, hne⟩ := p.separate
    (finite_range fun ζ : rootsOfUnity m ℂ => pointMap ζ q) hn (by rintro _ ⟨_, rfl⟩; exact he.symm)
  have hp : (pointMap 1 p).value s = p.value s := by rw [pointMap_one]
  have hp' := Finset.prod_eq_zero (Finset.mem_univ (1 : rootsOfUnity m ℂ)) (hp.trans hz)
    (s := Finset.univ) (f := fun ζ => (pointMap ζ p).value s)
  exact (Finset.prod_ne_zero_iff.mpr fun ζ _ => hne _ (mem_range_self ζ))
    ((product_constant s hm hπ he hs).symm.trans hp')

/-- Near the projection of any point of an open set, every nonempty fibre
meets that set. Surjectivity is independent of this statement. -/
theorem projection_near [T2Space X] (hm : 0 < m)
    (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π) (hk : IsCompact (univ : Set (Point E π m)))
    {U : Set (Point E π m)} (ho : IsOpen U) {p : Point E π m} (hp : p ∈ U) :
    ∀ᶠ x in 𝓝 p.x, x ∈ Set.range (Point.x (E := E) (π := π) (m := m)) →
      x ∈ Point.x '' U := by
  let V := ⋃ ζ : rootsOfUnity m ℂ, pointMap ζ ⁻¹' U
  have hv : IsOpen V := isOpen_iUnion fun ζ => ho.preimage (point_continuous ζ)
  have hc := ((hk.of_isClosed_subset hv.isClosed_compl (subset_univ _)).image
    continuous_projection).isClosed
  have hn : p.x ∉ Point.x '' Vᶜ := by
    rintro ⟨q, hq, he⟩
    obtain ⟨ζ, hζ⟩ := transitive hm hπ he.symm
    exact hq (mem_iUnion.mpr ⟨ζ, show pointMap ζ q ∈ U by rwa [hζ]⟩)
  filter_upwards [hc.isOpen_compl.eventually_mem hn] with x hx hx'
  obtain ⟨q, rfl⟩ := hx'
  have hq : q ∈ V := Classical.byContradiction fun h => hx ⟨q, h, rfl⟩
  obtain ⟨ζ, hζ⟩ := mem_iUnion.mp hq
  exact ⟨pointMap ζ q, hζ, rfl⟩

end Rotation
end SmallEigenvalues.Central
