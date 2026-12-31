module

public import SmallEigenvalues.Normalization.Regular
public import UniformSkoda.Orbifold.Atlas

/-!
# Centred regular patches of full rank

A chart centred on the regular locus has a single vertical coordinate.
In an analytic transition to it, any map from a central hyperplane
factors through its transverse coordinates. Surjectivity of the
differential is preserved in the target chart by the chain rule.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Resolved

open Central Fibre Face UniformSkoda.Kummer

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n m : ℕ} {D : Degeneration E X n} {c : Chart Y}
    (R : Resolved D Y) (hm : 0 < m)

/-- A full-rank patch with centre y in a one-branch chart. -/
@[expose] def PositiveAt (y : Y) : Prop :=
  ∃ (c : Chart Y) (hc : c ∈ R.model.atlas), c.map 0 = y ∧ c.p = 0 ∧ R.FullRank hc none 0

variable {R} {d : Chart Y} {i : Option (Fin c.p)} {z : Space n} {y : Y}
    {e : ∀ c ∈ R.model.atlas, Exponents c.p}

theorem centre_regular (hd : d ∈ R.model.atlas) (hp : d.p = 0) :
    d.map 0 ∈ R.model.regular := by
  refine R.model.patch_regular hd none ⟨0, ⟨mem_ball_self one_pos, rfl, ?_⟩, rfl⟩
  rintro (_ | j) h
  · exact (h rfl).elim
  have := j.isLt
  omega

theorem PositiveAt.regular (h : R.PositiveAt y) : y ∈ R.model.regular := by
  obtain ⟨d, hd, rfl, hp, _⟩ := h
  exact centre_regular hd hp

theorem single_zero (hd : d ∈ R.model.atlas) (hp : d.p = 0) {w : Ambient d.p d.q}
    (hw : w ∈ ball 0 1) (hy : d.map w ∈ R.model.fibre 0) : w.1 none = 0 := by
  rw [R.model.mem_fibre, R.model.equation _ hd _ hw, Fintype.prod_option] at hy
  have : IsEmpty (Fin d.p) := by rw [hp]; infer_instance
  simpa using (mul_eq_zero.mp hy).resolve_left d.a_ne

theorem factor_face (hq : Orbifold.IsQuotientAtlas R.model.atlas e)
    (hc : c ∈ R.model.atlas) (hz : insert (R.dim c hc) i 0 z ∈ ball 0 1)
    (hd : d ∈ R.model.atlas) (hp : d.p = 0) (he : d.map 0 = faceMap c (R.dim c hc) i z) :
    ∃ G : Space n → Space n, AnalyticAt ℂ G z ∧ G z = 0 ∧
      faceMap c (R.dim c hc) i =ᶠ[𝓝 z] faceMap d (R.dim d hd) none ∘ G := by
  let u := insert (R.dim c hc) i 0
  obtain ⟨T, _, ht, _⟩ := hq.transition c hc d hd ⟨u z, hz⟩ ⟨0, mem_ball_self one_pos⟩ he.symm
  have hs : u z ∈ T.source := ht.source
  have ht0 : T (u z) = 0 := ht.center
  have hu : AnalyticAt ℂ u z := analytic_insert _ _ _ _
  refine ⟨drop (R.dim d hd) none ∘ T ∘ u,
    (analytic_drop _ _ _).comp ((ht.analytic _ hs).comp hu), ?_, ?_⟩
  · simp only [Function.comp_apply, ht0, drop_zero]
  filter_upwards [hu.continuousAt.eventually (T.open_source.eventually_mem hs)] with w hw
  have hy : d.map (T (u w)) ∈ R.model.fibre 0 := by
    rw [← ht.commutes _ hw]
    exact faceMap_central hc (ht.subset_source hw)
  have h0 := single_zero hd hp (ht.subset_target (T.map_source hw)) hy
  change c.map (u w) = d.map (insert _ none 0 (drop _ none (T (u w))))
  rw [← h0, insert_drop, ht.commutes _ hw]

theorem FullRank.centre (hq : Orbifold.IsQuotientAtlas R.model.atlas e)
    {hc : c ∈ R.model.atlas} (h : R.FullRank hc i z)
    (hz : insert (R.dim c hc) i 0 z ∈ c.face i) :
    R.PositiveAt (faceMap c (R.dim c hc) i z) := by
  have hr : faceMap c (R.dim c hc) i z ∈ R.model.regular :=
    R.model.patch_regular hc i ⟨_, hz, rfl⟩
  obtain ⟨d, hd, he, hp⟩ := R.model.regular_chart hr
  obtain ⟨G, hG, h0, hfac⟩ := factor_face hq hc hz.1 hd hp he
  obtain ⟨g, hg, hs⟩ := h
  let f := g ∘ R.μ ∘ faceMap d (R.dim d hd) none
  have hg' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω g
      (R.μ (faceMap d (R.dim d hd) none 0)) := by
    rwa [faceMap, Function.comp_apply, insert_zero, he]
  refine ⟨d, hd, he, hp, g, hg', ?_⟩
  have hf : DifferentiableAt ℂ f (G z) := by
    rw [h0]
    have hm : insert (R.dim d hd) none 0 0 ∈ ball 0 1 := by rw [insert_zero]; exact mem_ball_self one_pos
    exact (hg'.comp 0 (face_analytic hd hm)).contDiffAt.analyticAt.differentiableAt
  have hcomp : g ∘ R.μ ∘ faceMap c (R.dim c hc) i =ᶠ[𝓝 z] f ∘ G :=
    hfac.mono fun _ hy => congrArg (g ∘ R.μ) hy
  rw [hcomp.fderiv_eq, fderiv_comp _ hf hG.differentiableAt, h0] at hs
  intro v
  obtain ⟨w, hw⟩ := hs v
  exact ⟨fderiv ℂ G z w, hw⟩

variable [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]

theorem positive_in_open (hq : Orbifold.IsQuotientAtlas R.model.atlas e)
    {U : Set (Point E D.π m)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ y ∈ R.graphSet hm U, R.PositiveAt y := by
  obtain ⟨c, hc, i, z, hz, hy, hr⟩ := R.rank_in_open hm ho hu
  exact ⟨_, hy, hr.centre hq hz⟩

end SmallEigenvalues.Resolved
