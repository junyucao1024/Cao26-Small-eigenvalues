module

public import SmallEigenvalues.Normalization.Lift

/-!
# Analytic equations pulled back to a product chart

Local extension of a section on the auxiliary cover gives its value at
every nearby central point by uniqueness of limits. Thus an upstairs
analytic set pulls back to the common zeros of the product parameter
and those local extensions in the full ambient vector space.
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

open SmallEigenvalues.Analytic

/-- The preimage in Y, confined to its central fibre. -/
@[expose] def graphSet (A : Set (Point E D.π m)) : Set Y :=
  {y | ∃ h : y ∈ R.model.fibre 0, R.graphPoint hm ⟨y, h⟩ ∈ A}

theorem graphSet_mono {A B : Set (Point E D.π m)} (h : A ⊆ B) :
    R.graphSet hm A ⊆ R.graphSet hm B :=
  fun _ ⟨hy, hA⟩ => ⟨hy, h hA⟩

theorem mem_graphSet {y : Y} (hy : y ∈ R.model.fibre 0) {A : Set (Point E D.π m)} :
    y ∈ R.graphSet hm A ↔ R.graphPoint hm ⟨y, hy⟩ ∈ A :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩

theorem near_graphPoint {y : Y} (hy : y ∈ R.model.fibre 0) {P : Point E D.π m → Prop}
    (hp : ∀ᶠ p in 𝓝 (R.graphPoint hm ⟨y, hy⟩), P p) :
    ∀ᶠ v in 𝓝 y, ∀ hv : v ∈ R.model.fibre 0, P (R.graphPoint hm ⟨v, hv⟩) := by
  let Q (v : Y) := ∀ hv : v ∈ R.model.fibre 0, P (R.graphPoint hm ⟨v, hv⟩)
  have h : ∀ᶠ u : R.model.fibre 0 in 𝓝 (⟨y, hy⟩ : R.model.fibre 0), Q u :=
    ((R.continuous_graphPoint hm).continuousAt.eventually hp).mono fun v he (_ : v.val ∈ R.model.fibre 0) => he
  have ht := (eventually_nhds_subtype_iff _ _ Q).mp h
  exact (eventually_nhdsWithin_iff.mp ht).mono fun _ hv hmem => hv hmem hmem

/-- The powered coordinate map to the model. -/
@[expose] def powered (c : Chart Y) (m : ℕ) : Ambient c.p c.q → Y := c.map ∘ power m

variable {R} {z : Ambient c.p c.q}

theorem powered_continuous (m : ℕ) (hz : z ∈ ball 0 1) (h : 0 < m) :
    ContinuousAt (powered c m) z :=
  (c.continuous.continuousAt (isOpen_ball.mem_nhds (power_ball h hz))).comp
    (power_analytic m z).continuousAt

theorem powered_central (hc : c ∈ R.model.atlas) (hz : z ∈ ball 0 1) :
    powered c m z ∈ R.model.fibre 0 ↔ productMap (root hm c.a) z = 0 := by
  change R.model.π (c.map (power m z)) = 0 ↔ _
  rw [Cover.equation hc hm hz, pow_eq_zero_iff hm.ne']

theorem value_extension (hc : c ∈ R.model.atlas) (hz : z ∈ ball 0 1)
    (hy : powered c m z ∈ R.model.fibre 0) {s : Section E D.π m}
    (hs : s.Defined (R.graphPoint hm ⟨_, hy⟩)) :
    ∃ f : Ambient c.p c.q → ℂ, AnalyticAt ℂ f z ∧
      ∀ᶠ w in 𝓝 z, ∀ hw : powered c m w ∈ R.model.fibre 0,
        (R.graphPoint hm ⟨_, hw⟩).value s = f w := by
  have hd : R.liftPair (pair c hm z) ∈ s.domain := by
    rw [pair, (powered_central hm hc hz).mp hy, liftPair_zero]
    exact hs
  obtain ⟨f, hf, he⟩ := extend_section hm hc hz s hd
  refine ⟨f, hf, ?_⟩
  have hs' := R.near_graphPoint hm hy (P := s.Defined) (s.isOpen_defined.eventually_mem hs)
  filter_upwards [isOpen_ball.eventually_mem hz, hf.eventually_analyticAt,
    (powered_continuous _ hz hm).eventually hs', eventually_eventually_nhds.mpr he]
    with w hw ha hs'' hnear hw'
  have := neBot hw
  have ht := pair_tendsto hc hm hw
  have hew : pair c hm w = (powered c m w, 0) :=
    Prod.ext rfl ((powered_central hm hc hw).mp hw')
  rw [hew] at ht
  have h := (R.value_limit hm ⟨_, hw'⟩ (s := s) (hs'' hw')).comp ht
  refine tendsto_nhds_unique h ((ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnear] with u hu he'
  exact (he' (pair_punctured hc hm hu).2).symm

theorem graph_equations (hc : c ∈ R.model.atlas) (hz : z ∈ ball 0 1)
    {A : Set (Point E D.π m)} (ha : upstairsAnalytic A) :
    Equations (powered c m ⁻¹' R.graphSet hm A) z := by
  by_cases hy : powered c m z ∈ R.model.fibre 0
  · obtain ⟨r, s, hs⟩ := (upstairsAnalytic_iff.mp ha).2 (R.graphPoint hm ⟨_, hy⟩)
    choose f hf he using fun i => value_extension hm hc hz hy
      (s := s i) (hs.self_of_nhds.1 i)
    let F : Option (Fin r) → Ambient c.p c.q → ℂ :=
      fun j => Option.elim j (productMap (root hm c.a)) f
    let e := (Fintype.equivFin (Option (Fin r))).symm
    refine ⟨_, F ∘ e, fun i => ?_, ?_⟩
    · change AnalyticAt ℂ (F (e i)) z
      cases e i with
      | none => exact product_analytic _ _
      | some j => exact hf j
    filter_upwards [isOpen_ball.eventually_mem hz, eventually_all.mpr he,
      (powered_continuous _ hz hm).eventually (R.near_graphPoint hm hy hs)]
      with w hw hw' h
    change powered c m w ∈ R.graphSet hm A ↔ ∀ i, F (e i) w = 0
    rw [← e.surjective.forall (p := fun j => F j w = 0)]
    constructor
    · rintro ⟨hwc, hwA⟩ (_ | j)
      · exact (powered_central hm hc hw).mp hwc
      · exact (hw' j hwc).symm.trans (((h hwc).2.mp hwA) j)
    intro he'
    have hwc := (powered_central hm hc hw).mpr (he' none)
    exact ⟨hwc, (h hwc).2.mpr fun j => (hw' j hwc).trans (he' (some j))⟩
  apply Equations.outside
  have hn := mt (powered_central hm hc hz).mpr hy
  filter_upwards [isOpen_ball.eventually_mem hz, (product_analytic _ z).continuousAt.eventually_ne hn]
    with w hw hn'
  exact fun h => hn' ((powered_central hm hc hw).mp h.choose)

end SmallEigenvalues.Resolved
