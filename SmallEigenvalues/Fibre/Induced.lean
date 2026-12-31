module

public import SmallEigenvalues.Fibre.GraphMetric
public import SmallEigenvalues.Fibre.Local

/-!
# The Kähler form on a nearby fibre

In the preferred chart the real two-form is computed from any local
potential by the graph formula. Equality of Levi forms makes the result
independent of that potential. Local smooth extensions prove smoothness
and closedness, and identify the coefficients throughout the chart.
-/

public section
noncomputable section

open Set Filter Metric Matrix ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues.Fibre

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {V W : Frame X} {t : ℂ} [Nearby S t] {x : S.fibre t} {z : Space n}

/-- A function on the total space restricted to the fibre. -/
@[expose] def restrict (t : ℂ) (V : Frame X) (x : S.fibre t) : ℝ := V.pot x.val

/-- Preferred extended chart of the real manifold. -/
abbrev ec (x : S.fibre t) := extChartAt 𝓘(ℝ, Space n) x

theorem ec_target (x : S.fibre t) :
    (ec x).target = cart n ⁻¹' (patch x).graphDomain t := by
  rw [ec, extChartAt_target]
  ext w
  exact ⟨fun hw => hw.1, fun hw => ⟨hw, w, rfl⟩⟩

theorem mem_graph (hz : z ∈ (ec x).target) : cart n z ∈ (patch x).graphDomain t :=
  (ec_target x ▸ hz : z ∈ cart n ⁻¹' (patch x).graphDomain t)

theorem ec_symm_val (hz : z ∈ (ec x).target) :
    ((ec x).symm z).val = (patch x).graphParam t (cart n z) :=
  chart_symm_val (patch x) (mem_graph hz)

theorem graph_at_centre (x : S.fibre t) :
    (patch x).graphParam t (cart n (ec x x)) = x.val := by
  rw [← ec_symm_val (mem_extChartAt_target x), (ec x).left_inv (mem_extChartAt_source x)]

theorem restrict_chart (V : Frame X) (hz : z ∈ (ec x).target) :
    restrict (S := S) t V ∘ (ec x).symm =ᶠ[𝓝 z] graphPotential (patch x) t V := by
  filter_upwards [(isOpen_extChartAt_target x).eventually_mem hz] with w hw
  exact congrArg V.pot (ec_symm_val hw)

variable (h : S.KahlerPotentials)

include h in
theorem smooth_restrict (hv : V ∈ S.frames) (hm : x.val ∈ V.domain) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (restrict (S := S) t V) x := by
  have hz : ec x x ∈ (ec x).target := mem_extChartAt_target x
  have hs := smooth_graphPotential h (patch x) (mem_graph hz) hv (by rwa [graph_at_centre])
  apply contMDiffAt_iff_source.mpr
  exact (hs.contMDiffAt.congr_of_eventuallyEq (restrict_chart V hz)).contMDiffWithinAt

include h in
theorem mddbar_restrict (hv : V ∈ S.frames) (hm : x.val ∈ V.domain) :
    (mddbar n (restrict (S := S) t V) x).coeffMatrixᵀ =
      h.metric.graphGram (patch x) t (cart n (ec x x)) := by
  have hz : ec x x ∈ (ec x).target := mem_extChartAt_target x
  unfold mddbar
  rw [ddbar_congr (restrict_chart V hz)]
  exact graphPotential_coeff h (patch x) (mem_graph hz) hv (by rwa [graph_at_centre])

/-- Choose a local frame only to define the value at a point. -/
@[expose] def form (h : S.KahlerPotentials) (t : ℂ) [Nearby S t] :
    FormField (Space n) (S.fibre t) 2 := fun x =>
  mddbar n (restrict (S := S) t (h.cover x.val).choose) x

theorem form_positive (x : S.fibre t) : (form h t x).IsPositive := by
  obtain ⟨hv, hm⟩ := (h.cover x.val).choose_spec
  have hz : ec x x ∈ (ec x).target := mem_extChartAt_target x
  unfold form mddbar
  rw [ddbar_congr (restrict_chart _ hz)]
  exact graphPotential_positive h (patch x) (mem_graph hz) hv (by rwa [graph_at_centre])

theorem form_eq (hv : V ∈ S.frames) (hm : x.val ∈ V.domain) :
    form h t x = mddbar n (restrict (S := S) t V) x := by
  have hz : ec x x ∈ (ec x).target := mem_extChartAt_target x
  have h11 : (mddbar n (restrict (S := S) t V) x).IsOneOne := by
    unfold mddbar
    rw [ddbar_congr (restrict_chart V hz)]
    exact (graphPotential_positive h (patch x) (mem_graph hz) hv
      (by rwa [graph_at_centre])).1
  apply (form_positive h x).1.ext h11
  apply Matrix.transpose_injective
  obtain ⟨hw, hy⟩ := (h.cover x.val).choose_spec
  exact (mddbar_restrict h hw hy).trans (mddbar_restrict h hv hm).symm

theorem exists_local_potential (hv : V ∈ S.frames) (hm : x.val ∈ V.domain) :
    ∃ f : S.fibre t → ℝ, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ f ∧
      f =ᶠ[𝓝 x] restrict (S := S) t V ∧ form h t =ᶠ[𝓝 x] mddbar n f := by
  have hx : ∀ᶠ y in 𝓝 x, y.val ∈ V.domain :=
    continuous_subtypeVal.continuousAt.eventually (V.isOpen.eventually_mem hm)
  obtain ⟨f, hf, he⟩ := extend_smooth_germ (hx.mono fun _ hy => smooth_restrict h hv hy)
  refine ⟨f, hf, he, ?_⟩
  filter_upwards [hx, he.eventuallyEq_nhds] with y hy hye
  exact (form_eq h hv hy).trans (mddbar_congr hye).symm

theorem form_local : LocallyPotential (form h t) := by
  intro x
  obtain ⟨V, hv, hm⟩ := h.cover x.val
  obtain ⟨f, hf, -, he⟩ := exists_local_potential h hv hm
  exact ⟨f, hf, he⟩

/-- Restriction of the original Kähler form to the actual fibre. -/
@[expose] def induced (h : S.KahlerPotentials) (t : ℂ) [Nearby S t] :
    KahlerForm n (S.fibre t) where
  toFormField := form h t
  isSmooth' := (form_local h).smooth
  isClosed' := (form_local h).closed
  isPositive' := form_positive h

theorem induced_chart (hz : z ∈ (ec x).target) (hv : V ∈ S.frames)
    (hm : ((ec x).symm z).val ∈ V.domain) :
    (induced h t).toFormField.chartRep x z = ddbar (graphPotential (patch x) t V) z := by
  obtain ⟨f, hf, he, he'⟩ := exists_local_potential h hv hm
  exact chartRep_of_local hz hf he'
    ((he.comp_tendsto (continuousAt_extChartAt_symm'' hz).tendsto).trans (restrict_chart V hz))

/-- The matrices agree after transposing, at every point of the chart. -/
theorem induced_matrix (hz : z ∈ (ec x).target) :
    ((induced h t).metricInChart x z)ᵀ = h.metric.graphGram (patch x) t (cart n z) := by
  obtain ⟨V, hv, hm⟩ := h.cover ((ec x).symm z).val
  rw [KahlerForm.metricInChart, induced_chart h hz hv hm]
  exact graphPotential_coeff h (patch x) (mem_graph hz) hv (by rwa [← ec_symm_val hz])

end SmallEigenvalues.Fibre
