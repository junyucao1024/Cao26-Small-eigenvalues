module

public import SmallEigenvalues.Normalization.Face
public import SmallEigenvalues.Normalization.Rank
public import SmallEigenvalues.Normalization.Decomposition
import SmallEigenvalues.Regular.Box
import UniformSkoda.Coordinates

/-!
# Full rank over an open part of the normalized divisor

In an ordinary chart of the original divisor the tangential coordinates
of the projected open set have positive measure. The finitely many
central hyperplanes of the model cover that image. One has full rank
somewhere by Sard, hence also off the crossings by density.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Resolved

open Central Fibre Face

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n m : ℕ} {D : Degeneration E X n} {c : Chart Y}
    (R : Resolved D Y) (hm : 0 < m)

open MeasureTheory

/-- A smooth tangential coordinate map into the original space detects
the full complex rank of the restriction of μ to a central face. -/
@[expose] def FullRank {c : Chart Y} (hc : c ∈ R.model.atlas) (i : Option (Fin c.p))
    (z : Space n) : Prop :=
  ∃ g : X → Space n,
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω g (R.μ (faceMap c (R.dim c hc) i z)) ∧
    Function.Surjective (fderiv ℂ (g ∘ R.μ ∘ faceMap c (R.dim c hc) i) z)

variable {R}

theorem face_analytic (hc : c ∈ R.model.atlas) {i : Option (Fin c.p)} {z : Space n}
    (hz : insert (R.dim c hc) i 0 z ∈ ball 0 1) :
    ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω (R.μ ∘ faceMap c (R.dim c hc) i) z :=
  (R.analytic c hc _ hz).comp z (analytic_insert _ _ _ _).contDiffAt.contMDiffAt

private def portion (A : Set Y) (hc : c ∈ R.model.atlas) (i : Option (Fin c.p)) : Set (Space n) :=
  {z | insert (R.dim c hc) i 0 z ∈ ball 0 1 ∧ faceMap c (R.dim c hc) i z ∈ A}

private theorem portion_open {A : Set Y}
    (ha : ∀ y ∈ A, A ∈ 𝓝[R.model.fibre 0] y) (hc : c ∈ R.model.atlas)
    (i : Option (Fin c.p)) : IsOpen (portion A hc i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz, hy⟩
  have ht := (faceMap_continuous hz).eventually (mem_nhdsWithin_iff_eventually.mp (ha _ hy))
  filter_upwards [ht, (analytic_insert _ _ _ _).continuousAt.eventually
    (isOpen_ball.eventually_mem hz)] with w hw hw'
  exact ⟨hw', hw (faceMap_central hc hw')⟩

private theorem some_face {A : Set Y} (ha : A ⊆ R.model.fibre 0)
    {g : Y → Space n} (hv : volume (g '' A) ≠ 0) :
    ∃ (c : Chart Y) (hc : c ∈ R.model.atlas) (i : Option (Fin c.p)),
      volume ((g ∘ faceMap c (R.dim c hc) i) '' portion A hc i) ≠ 0 := by
  obtain ⟨s, hs, hcov⟩ := R.model.finite_atlas
  let F (a : ↥s) (i : Option (Fin a.val.p)) :=
    (g ∘ faceMap a.val (R.dim _ (hs _ a.property)) i) '' portion A (hs _ a.property) i
  have hsub : g '' A ⊆ ⋃ a : ↥s, ⋃ i, F a i := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.mp (hcov (ha hy))
    obtain ⟨i, z, hz, hz'⟩ := faceMap_cover (hs _ hc) (R.dim _ (hs _ hc)) (ha hy)
      (c.core_subset_region (c.small_subset_core h))
    exact mem_iUnion₂.mpr ⟨⟨c, hc⟩, i, z, ⟨hz, hz'.symm ▸ hy⟩, congrArg g hz'⟩
  by_contra! he
  apply hv
  exact measure_mono_null hsub (measure_iUnion_null_iff.mpr fun a =>
    measure_iUnion_null_iff.mpr fun i => he a.val (hs _ a.property) i)

theorem exists_rank_on_face {A : Set Y} (ha : A ⊆ R.model.fibre 0)
    (ho : ∀ y ∈ A, A ∈ 𝓝[R.model.fibre 0] y) {g : X → Space n}
    (hg : ∀ y ∈ A, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω g (R.μ y))
    (hv : volume ((g ∘ R.μ) '' A) ≠ 0) :
    ∃ (c : Chart Y) (hc : c ∈ R.model.atlas) (i : Option (Fin c.p)) (z : Space n),
      insert (R.dim c hc) i 0 z ∈ c.face i ∧ faceMap c (R.dim c hc) i z ∈ A ∧
      R.FullRank hc i z := by
  obtain ⟨c, hc, i, hi⟩ := some_face ha hv
  let f := g ∘ R.μ ∘ faceMap c (R.dim c hc) i
  have hf : ∀ z ∈ portion A hc i, AnalyticAt ℂ f z :=
    fun z hz => ((hg _ hz.2).comp z (face_analytic hc hz.1)).contDiffAt.analyticAt
  obtain ⟨z, hz, hs⟩ := exists_full_rank hf hi
  obtain ⟨w, ⟨hw, hw'⟩, hn⟩ := regular_near _ _ hz.1
    (((portion_open ho hc i).eventually_mem hz).and (full_rank_near (hf z hz) hs))
  exact ⟨c, hc, i, w, ⟨hw.1, insert_index _ _ _ _, hn⟩, hw.2, g, hg _ hw.2, hw'⟩

variable [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] (R)

theorem rank_in_open {U : Set (Point E D.π m)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ (c : Chart Y) (hc : c ∈ R.model.atlas) (i : Option (Fin c.p)) (z : Space n),
      insert (R.dim c hc) i 0 z ∈ c.face i ∧ faceMap c (R.dim c hc) i z ∈ R.graphSet hm U ∧
      R.FullRank hc i z := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨V, hv, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (R.projection_open hm ho hp)
  obtain ⟨x, hx, d, a, hr⟩ := D.ordinary_in p.central (interior_mem_nhds.mpr hv)
  obtain ⟨hd, ha, B, hb, he⟩ := hr
  let A := R.graphSet hm U ∩ R.μ ⁻¹' (B.chart.source ∩ interior V)
  have hA : A ⊆ R.model.fibre 0 := fun _ h => h.1.choose
  have hO : ∀ y ∈ A, A ∈ 𝓝[R.model.fibre 0] y := by
    intro y hy
    have h := R.near_graphPoint hm (hA hy) (ho.eventually_mem
      ((R.mem_graphSet hm (hA hy)).mp hy.1))
    apply mem_nhdsWithin_iff_eventually.mpr
    filter_upwards [h, ((B.chart.open_source.inter isOpen_interior).preimage R.continuous).eventually_mem
      hy.2] with v hv hv' hv0
    exact ⟨⟨hv0, hv hv0⟩, hv'⟩
  have hpos : volume ((B.coord ∘ R.μ) '' A) ≠ 0 := by
    have hz := B.coord_mem hb ha
    have hmem : (B.coord ∘ R.μ) '' A ∈ 𝓝 (B.coord x) := by
      have hx' : B.point 0 (B.coord x) ∈ interior V := by rwa [B.recover hb ha]
      filter_upwards [(B.isOpen_domain 0).eventually_mem hz,
        (B.analytic_point hz).continuousAt.eventually (isOpen_interior.eventually_mem hx')]
        with w hw hw'
      have hlev : B.point 0 w ∈ level D.π 0 := by
        change D.π _ = 0
        rw [he _ (B.point_mem hw), show a (B.point 0 w) = 0 from B.point_level hw, zero_pow hd.ne']
      obtain ⟨q, hq, heq⟩ := hsub ⟨interior_subset hw', hlev⟩
      obtain ⟨y, rfl⟩ := R.graph_surjective hm q
      change R.μ y = _ at heq
      refine ⟨y, ⟨⟨y.property, hq⟩, ?_⟩, ?_⟩
      · rw [mem_preimage, heq]
        exact ⟨B.point_mem hw, hw'⟩
      · exact (congrArg B.coord heq).trans (congrArg Prod.snd (B.coordinate hw))
    exact (Measure.measure_pos_of_mem_nhds _ hmem).ne'
  obtain ⟨c, hc, i, z, hz, hy, hr⟩ := exists_rank_on_face hA hO
    (g := B.coord) (fun _ hy => B.analytic_coord hy.2.1) hpos
  exact ⟨c, hc, i, z, hz, hy.1, hr⟩

end SmallEigenvalues.Resolved
