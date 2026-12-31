module

public import UniformSkoda.TestFunction.Volume
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complex charts on the nearby smooth fibres

All charts use the same Euclidean model. Dropping the dependent coordinate
in an adapted polydisc gives the chart, and solving the product equation
gives the inverse. The topology on the level set is the subspace topology.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues.Fibre

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Forget the Euclidean norm when using ordered Cartesian coordinates. -/
@[expose] def cart (n : ℕ) : Space n ≃L[ℂ] (Fin n → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ}
    {S : Family E X I (n + 1)} {t : ℂ}

/-- Geometric facts about an individual covered, nonzero fibre.
They hold on a punctured neighbourhood by the following theorem. -/
class Nearby (S : Family E X I (n + 1)) (t : ℂ) : Prop where
  ne : t ≠ 0
  compact : IsCompact (S.fibre t)
  connected : IsConnected (S.fibre t)
  cover : ∀ x : S.fibre t, ∃ P : S.Polydisc, x.val ∈ P.map '' ball 0 1

theorem eventually_nearby (G : S.AmbientMetric) (hne : (S.fibre 0).Nonempty) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Nearby S t := by
  have hm := S.model.eventually_meets isOpen_univ (by rw [inter_univ]; exact hne)
  filter_upwards [self_mem_nhdsWithin, S.model.eventually_isCompact_fibre, S.connected,
    hm, G.eventually_volumeAtlas] with t ht hc hcon hex ha
  refine ⟨ht, hc, ⟨hex.mono inter_subset_left, hcon⟩, fun x => ?_⟩
  obtain ⟨_, ⟨P, rfl⟩, z, hz, he⟩ := ha.cover x x.property
  exact ⟨P, _, P.graph_mem hz, he⟩

variable [ht : Nearby S t]

scoped instance : CompactSpace (S.fibre t) := isCompact_iff_compactSpace.mp ht.compact
scoped instance : ConnectedSpace (S.fibre t) := isConnected_iff_connectedSpace.mp ht.connected

variable (P : S.Polydisc)

/-- The fibre coordinates before changing norms. -/
@[expose] def project (x : S.fibre t) : Fin n → ℂ := P.graphProjection (P.map.symm x)

omit [Nearby S t] in
theorem project_mem {x : S.fibre t} (ht' : t ≠ 0) (hx : x.val ∈ P.map '' ball 0 1) :
    project P x ∈ P.graphDomain t ∧ P.graphParam t (project P x) = x.val := by
  obtain ⟨w, hw, he⟩ := hx
  have hp := P.graph_recover ht' hw (he.symm ▸ x.property)
  unfold project
  rw [← he, P.map.left_inv (P.source (ball_subset_closedBall hw))]
  exact ⟨hp.1, congrArg P.map hp.2⟩

omit [Nearby S t] in
theorem project_graph {z : Fin n → ℂ} (hz : z ∈ P.graphDomain t)
    {x : S.fibre t} (he : x.val = P.graphParam t z) : project P x = z := by
  unfold project
  rw [he, Family.Polydisc.graphParam, Function.comp_apply,
    P.map.left_inv (P.source (ball_subset_closedBall (P.graph_mem hz))), P.graphProjection_graph]

variable (t) in
/-- Outside the chart domain use an arbitrary point of the same fibre. -/
@[expose] def lift (z : Space n) : S.fibre t := by
  classical
  exact if hz : cart n z ∈ P.graphDomain t then
    ⟨P.graphParam t (cart n z), P.graphParam_mem hz⟩
  else Classical.arbitrary _

theorem lift_val {z : Space n} (hz : cart n z ∈ P.graphDomain t) :
    (lift t P z).val = P.graphParam t (cart n z) := by
  rw [lift, dite_eq_left hz]

variable (t) in
/-- Chart of a nonzero fibre in an adapted polydisc. -/
@[expose] def chart (P : S.Polydisc) : OpenPartialHomeomorph (S.fibre t) (Space n) where
  toFun x := (cart n).symm (project P x)
  invFun := lift t P
  source := Subtype.val ⁻¹' (P.map '' ball 0 1)
  target := cart n ⁻¹' P.graphDomain t
  map_source' x hx := by
    rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact (project_mem P (x := x) ht.ne hx).1
  map_target' z hz := by
    rw [mem_preimage, lift_val P hz]
    exact ⟨_, P.graph_mem hz, rfl⟩
  left_inv' x hx := by
    obtain ⟨hm, he⟩ := project_mem P (x := x) ht.ne hx
    have hz : cart n ((cart n).symm (project P x)) ∈ P.graphDomain t := by simpa using hm
    apply Subtype.ext
    rw [lift_val P hz, ContinuousLinearEquiv.apply_symm_apply, he]
  right_inv' z hz := by
    rw [project_graph P hz (lift_val P hz), ContinuousLinearEquiv.symm_apply_apply]
  open_source := (P.map.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans P.source)).preimage continuous_subtypeVal
  open_target := (P.isOpen_graphDomain t).preimage (cart n).continuous
  continuousOn_toFun := by
    apply (cart n).symm.continuous.comp_continuousOn
    apply P.graphProjection.continuous.comp_continuousOn
    refine P.map.symm.continuousOn.comp continuous_subtypeVal.continuousOn ?_
    rintro x ⟨z, hz, he⟩
    rw [← he]
    exact P.map.map_source (P.source (ball_subset_closedBall hz))
  continuousOn_invFun := by
    intro z hz
    rw [ContinuousWithinAt, tendsto_subtype_rng, lift_val P hz]
    have hc := (P.continuousOn_graphParam t).comp (cart n).continuous.continuousOn
      (mapsTo_preimage _ _)
    exact (hc z hz).tendsto.congr' (eventuallyEq_of_mem self_mem_nhdsWithin
      fun _ hw => (lift_val P hw).symm)

theorem chart_symm_val {z : Space n} (hz : z ∈ (chart t P).target) :
    ((chart t P).symm z).val = P.graphParam t (cart n z) := lift_val P hz

theorem chart_apply (x : S.fibre t) :
    chart t P x = (cart n).symm (P.graphProjection (P.map.symm x)) := rfl

theorem transition_analyticAt (Q : S.Polydisc) {z : Space n}
    (hz : z ∈ (chart t P).target) (hw : (chart t P).symm z ∈ (chart t Q).source) :
    AnalyticAt ℂ (chart t Q ∘ (chart t P).symm) z := by
  obtain ⟨hm, he⟩ := project_mem Q (x := (chart t P).symm z) ht.ne hw
  have hf := P.analyticAt_graphTransition Q hz hm (he.trans (chart_symm_val P hz))
  apply ((cart n).symm.analyticAt _ |>.comp (hf.comp ((cart n).analyticAt z))).congr
  filter_upwards [(chart t P).open_target.eventually_mem hz] with w hw'
  change _ = chart t Q ((chart t P).symm w)
  rw [chart_apply, chart_symm_val P hw']
  rfl

/-- The chart containing the point that will be used in the definition
of the intrinsic differential operators. -/
@[expose] def patch (x : S.fibre t) : S.Polydisc := (ht.cover x).choose

theorem mem_patch (x : S.fibre t) : x.val ∈ (patch x).map '' ball 0 1 :=
  (ht.cover x).choose_spec

scoped instance chartedSpace : ChartedSpace (Space n) (S.fibre t) where
  atlas := range (chart (S := S) t)
  chartAt x := chart t (patch x)
  mem_chart_source := mem_patch
  chart_mem_atlas _ := mem_range_self _

scoped instance manifold : IsManifold 𝓘(ℂ, Space n) ω (S.fibre t) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩ z hz
  exact (transition_analyticAt P Q (z := z) hz.1.1 hz.1.2).contDiffAt.contDiffWithinAt

end SmallEigenvalues.Fibre
