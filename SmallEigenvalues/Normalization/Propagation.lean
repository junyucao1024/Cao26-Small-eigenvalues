module

public import SmallEigenvalues.Normalization.Positive

/-!
# Analytic continuation along the regular central locus

In a chart centered at a regular point there is just one branch.
Retraction to that hyperplane turns the pulled-back equations into an
analytic system on a ball. If they vanish on a relative neighbourhood
they vanish on the entire central slice of the chart, and the same
property propagates to the connected component.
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

open SmallEigenvalues.Analytic

variable {R} {A : Set (Point E D.π m)} {y : Y} {p q : ℕ}

/-- Retraction onto the transverse variables of a one-branch chart. -/
private def basePlane (w : Ambient p q) : Ambient p q := (0, w.2)

private theorem plane_analytic (w : Ambient p q) : AnalyticAt ℂ basePlane w :=
  analyticAt_const.prod analyticAt_snd

private theorem plane_ball {w : Ambient p q} (hw : w ∈ ball 0 1) : basePlane w ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw ⊢
  exact ⟨by simp [basePlane], hw.2⟩

private theorem plane_fixed (hc : c ∈ R.model.atlas) (hp : c.p = 0)
    {w : Ambient c.p c.q} (hw : w ∈ ball 0 1) (hy : c.map w ∈ R.model.fibre 0) :
    basePlane w = w := by
  refine Prod.ext (funext fun j => ?_) rfl
  cases j with
  | none => exact (single_zero hc hp hw hy).symm
  | some j => have := j.isLt; omega

include hm in
private theorem powered_plane (c : Chart Y) (w : Ambient c.p c.q) :
    powered c m (basePlane w) = c.map (basePlane w) := by
  have he : Cover.power m (basePlane w) = basePlane w :=
    Prod.ext (funext fun _ => zero_pow hm.ne') rfl
  rw [powered, Function.comp_apply, he]

/-- Points at which the lifted set contains a relative neighbourhood. -/
@[expose] def containsNear (R : Resolved D Y) (hm : 0 < m) (A : Set (Point E D.π m)) : Set Y :=
  {y | ∀ᶠ v in 𝓝 y, v ∈ R.model.fibre 0 → v ∈ R.graphSet hm A}

theorem isOpen_containsNear : IsOpen (R.containsNear hm A) :=
  isOpen_setOfPred_eventually_nhds

theorem containsNear.of_open {U : Set (Point E D.π m)} (ho : IsOpen U)
    (hy : y ∈ R.graphSet hm U) (hs : U ⊆ A) : y ∈ R.containsNear hm A := by
  obtain ⟨hy, hu⟩ := hy
  have h := R.near_graphPoint hm hy (ho.eventually_mem hu)
  exact h.mono fun _ hv hv' => ⟨hv', hs (hv hv')⟩

theorem containsNear.mem (hy : y ∈ R.containsNear hm A) (h : y ∈ R.model.fibre 0) :
    y ∈ R.graphSet hm A := Filter.Eventually.self_of_nhds hy h

private theorem propagate_chart (hc : c ∈ R.model.atlas) (hp : c.p = 0)
    (ha : upstairsAnalytic A) (hy : y ∈ R.model.fibre 0)
    (hreg : y ∈ c.region) (hu : y ∈ R.containsNear hm A) :
    c.region ⊆ R.containsNear hm A := by
  obtain ⟨z, hz, rfl⟩ := hreg
  let f : Ambient c.p c.q → Y := c.map ∘ basePlane
  let B := f ⁻¹' R.graphSet hm A
  have he (w : Ambient c.p c.q) (hw : w ∈ ball 0 1) : Equations B w := by
    have h := (graph_equations hm hc (plane_ball hw) ha).preimage (plane_analytic w)
    have h' : powered c m ∘ basePlane = f := funext (powered_plane hm c)
    rwa [← Set.preimage_comp, h'] at h
  have hB : B ∈ 𝓝 z := by
    have ht : ContinuousAt f z :=
      (c.continuousAt_map (plane_ball hz)).comp (plane_analytic z).continuousAt
    have h' : ∀ᶠ v in 𝓝 (f z), v ∈ R.model.fibre 0 → v ∈ R.graphSet hm A := by
      rw [show f z = c.map z by change c.map (basePlane z) = _; rw [plane_fixed hc hp hz hy]]
      exact hu
    filter_upwards [ht.eventually h', isOpen_ball.eventually_mem hz] with w hw hw'
    apply hw
    rw [R.model.mem_fibre, show f w = c.map (basePlane w) from rfl,
      R.model.equation _ hc _ (plane_ball hw'), Fintype.prod_option]
    simp [basePlane]
  have hfull := Equations.full (convex_ball (0 : Ambient c.p c.q) 1).isPreconnected he hz hB
  intro v hv
  filter_upwards [c.isOpen_region.eventually_mem hv] with v' hv' hv0
  obtain ⟨w, hw, rfl⟩ := hv'
  have hm' : c.map (basePlane w) ∈ R.graphSet hm A := hfull hw
  rwa [plane_fixed hc hp hw hv0] at hm'

theorem propagate (ha : upstairsAnalytic A) (hy : y ∈ R.model.regular)
    (hu : y ∈ R.containsNear hm A) :
    connectedComponentIn R.model.regular y ⊆ R.graphSet hm A := by
  let G := R.containsNear hm A
  let C := R.model.regular ∩ G
  have he (v : Y) (hv : v ∈ R.model.regular) (h : v ∈ closure C) : v ∈ G := by
    obtain ⟨c, hc, rfl, hp⟩ := R.model.regular_chart hv
    obtain ⟨w, hw, hw', hw''⟩ := mem_closure_iff.mp h c.region c.isOpen_region c.centre_mem
    exact propagate_chart hm hc hp ha hw'.1 hw hw'' c.centre_mem
  let S := connectedComponentIn R.model.regular y
  have hs : S ⊆ R.model.regular := connectedComponentIn_subset _ _
  have hcov : S ⊆ G ∪ (closure C)ᶜ :=
    fun v hv => or_iff_not_imp_right.mpr fun hn => he v (hs hv) (not_not.mp hn)
  intro v hv
  refine containsNear.mem hm ?_ (hs hv).1
  by_contra hn
  have hv' : v ∉ closure C := fun h => hn (he _ (hs hv) h)
  obtain ⟨w, hw, hw', hn'⟩ := isPreconnected_connectedComponentIn G (closure C)ᶜ
    (isOpen_containsNear hm) isClosed_closure.isOpen_compl hcov
    ⟨_, mem_connectedComponentIn hy, hu⟩ ⟨_, hv, hv'⟩
  exact hn' (subset_closure ⟨hs hw, hw'⟩)

end SmallEigenvalues.Resolved
