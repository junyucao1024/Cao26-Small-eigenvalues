module

public import SmallEigenvalues.Normalization.Decomposition

/-!
# Pulling analytic sets back to the graph

The projection to the original central fibre and the deck rotations
both pull local equations back to local equations. In particular a
single irreducible component upstairs cannot dominate parts of two
different irreducible components downstairs.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

open SmallEigenvalues.Analytic

theorem Section.of_base {U : Set X} {x : X} (ho : IsOpen U) (hx : x ∈ U)
    {f : X → ℂ} (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω f U) :
    ∃ s : Section E π m, ∀ᶠ y in 𝓝 x,
      ∀ q : Point E π m, q.x = y → s.Defined q ∧ q.value s = f y := by
  let C := ‖f x‖ + 1
  let V := U ∩ f ⁻¹' ball 0 C
  have hv : IsOpen V := hf.continuousOn.isOpen_inter_preimage ho isOpen_ball
  have hm : x ∈ V := ⟨hx, mem_ball_zero_iff.mpr (lt_add_one _)⟩
  let s : Section E π m := {
    domain := Prod.fst ⁻¹' V
    isOpen := hv.preimage continuous_fst
    f := f ∘ Prod.fst
    bounded := ⟨C, fun _ h => (mem_ball_zero_iff.mp h.1.2).le⟩
    holomorphic := fun v h => ⟨Prod.fst ⁻¹' V, hv.preimage continuous_fst, h.1,
      f ∘ Prod.fst, hf.comp contMDiff_fst.contMDiffOn (fun _ h => h.1), fun _ _ => rfl⟩ }
  refine ⟨s, ?_⟩
  filter_upwards [hv.eventually_mem hm] with y hy q hq
  subst y
  obtain ⟨l, hl, hn, _, he⟩ := q.graph
  have ht : Tendsto Prod.fst l (𝓝 q.x) := (continuous_fst.tendsto (q.x, 0)).mono_left hn
  exact ⟨hy, tendsto_nhds_unique (he s hy)
    ((hf.continuousOn.continuousAt (ho.mem_nhds hy.1)).tendsto.comp ht)⟩

theorem analytic.preimage {A : Set X} (ha : analytic E π A) :
    upstairsAnalytic (Point.x (E := E) (π := π) (m := m) ⁻¹' A) := by
  refine ⟨ha.2.1.preimage continuous_projection, fun p hp => ?_⟩
  obtain ⟨U, ho, hu, r, f, hf, he⟩ := ha.2.2 p.x hp
  choose s hs using fun i => Section.of_base (π := π) (m := m) ho hu (hf i)
  obtain ⟨V, hv, hv', hm⟩ := eventually_nhds_iff.mp
    ((ho.eventually_mem hu).and (eventually_all.mpr hs))
  refine ⟨Point.x ⁻¹' V, hv'.preimage continuous_projection, hm, r, s, fun q hq => ?_⟩
  obtain ⟨hu', he'⟩ := hv q.x hq
  exact ⟨fun i => (he' i q rfl).1,
    (he q.x hu').trans (forall_congr' fun i => by rw [(he' i q rfl).2])⟩

namespace Rotation

variable {A : Set (Point E π m)}

theorem pointMap_mul (ζ η : rootsOfUnity m ℂ) (p : Point E π m) :
    pointMap ζ (pointMap η p) = pointMap (ζ * η) p := by
  refine Point.ext rfl (funext fun s => ?_)
  by_cases hs : (p.x, 0) ∈ s.domain
  · obtain ⟨l, hl, _, _, h⟩ := p.graph
    refine tendsto_nhds_unique (h (sectionMap η (sectionMap ζ s))
      ((mem_domain η).mpr ((mem_domain ζ).mpr hs)))
      ((h (sectionMap (ζ * η) s) ((mem_domain _).mpr hs)).congr' (.of_forall fun v => ?_))
    change s.f (act (ζ * η) v) = s.f (act ζ (act η v))
    rw [act, scalar_mul, mul_assoc]
    rfl
  exact ((pointMap ζ (pointMap η p)).off s hs).trans ((pointMap (ζ * η) p).off s hs).symm

theorem preimage (ζ : rootsOfUnity m ℂ) (ha : upstairsAnalytic A) :
    upstairsAnalytic (pointMap ζ ⁻¹' A) := by
  refine ⟨ha.1.preimage (point_continuous ζ), fun p hp => ?_⟩
  obtain ⟨U, ho, hu, r, f, h⟩ := ha.2 (pointMap ζ p) hp
  refine ⟨pointMap ζ ⁻¹' U, ho.preimage (point_continuous ζ), hu,
    r, sectionMap ζ ∘ f, fun q hq => ?_⟩
  exact ⟨fun i => (mem_domain ζ).mpr ((h _ hq).1 i), (h _ hq).2⟩

theorem preimage_cancel (ζ : rootsOfUnity m ℂ) (A : Set (Point E π m)) :
    pointMap ζ ⁻¹' (pointMap ζ⁻¹ ⁻¹' A) = A := by
  ext p
  rw [mem_preimage, mem_preimage, pointMap_mul, inv_mul_cancel, pointMap_one]

theorem irred (ζ : rootsOfUnity m ℂ) (h : Irred upstairsAnalytic A) :
    Irred upstairsAnalytic (pointMap ζ ⁻¹' A) := by
  obtain ⟨p, hp⟩ := h.2.1
  refine ⟨preimage _ h.1, ⟨pointMap ζ⁻¹ p, ?_⟩, fun B C hb hc he => ?_⟩
  · rwa [mem_preimage, pointMap_mul, mul_inv_cancel, pointMap_one]
  have he' := congrArg (fun U => pointMap ζ⁻¹ ⁻¹' U) he
  have hk : pointMap ζ⁻¹ ⁻¹' (pointMap ζ ⁻¹' A) = A := by
    simpa only [inv_inv] using preimage_cancel ζ⁻¹ A
  change pointMap ζ⁻¹ ⁻¹' (pointMap ζ ⁻¹' A) = pointMap ζ⁻¹ ⁻¹' (B ∪ C) at he'
  rw [hk, preimage_union] at he'
  rcases h.2.2 _ _ (preimage _ hb) (preimage _ hc) he' with h' | h'
  · exact Or.inl (by rw [h', preimage_cancel])
  exact Or.inr (by rw [h', preimage_cancel])

end Rotation
end SmallEigenvalues.Central

namespace SmallEigenvalues.Resolved

open Central SmallEigenvalues.Analytic

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n m : ℕ} {D : Degeneration E X n}
    (R : Resolved D Y) (hm : 0 < m) [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]

include R hm in
theorem lies_over {A : Set (Point E D.π m)} (ha : Irred upstairsAnalytic A) :
    ∃ B ∈ components (Central.analytic E D.π), Point.x '' A ⊆ B := by
  let p := Point.x (E := E) (π := D.π) (m := m)
  let L := fun B : Set X => p ⁻¹' B
  have hs : A ⊆ ⋃₀ (L '' components (Central.analytic E D.π)) := by
    intro q _
    obtain ⟨B, hB, hq⟩ := mem_sUnion.mp
      (D.cover_components.symm ▸ (show q.x ∈ level D.π 0 from q.central))
    exact mem_sUnion.mpr ⟨L B, mem_image_of_mem _ hB, hq⟩
  have hc : ∀ B ∈ L '' components (Central.analytic E D.π), upstairsAnalytic B := by
    rintro _ ⟨B, hb, rfl⟩
    exact (mem_components_iff.mp hb).1.1.preimage
  obtain ⟨_, ⟨B, hb, rfl⟩, he⟩ :=
    (R.graph_noetherian hm).subset_sUnion ha (D.finite_components.image L) hc hs
  exact ⟨B, hb, image_subset_iff.mpr he⟩

end SmallEigenvalues.Resolved
