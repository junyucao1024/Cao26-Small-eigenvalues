module

public import SmallEigenvalues.Fibre.Induced
public import SmallEigenvalues.Fibre.Cartesian
public import CalabiYau.Geometry.Kahler.Volume
public import SmallEigenvalues.Lower.Transport
import Mathlib.Tactic

/-!
# The fibre probability is normalized Kähler volume

The volume used for integration by parts in the Kähler library is
ωⁿ/n!. The graph construction uses ωⁿ. We identify the measures before
normalizing, including the factor n! and the change of model space.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory Matrix
open UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ENNReal

namespace SmallEigenvalues.Fibre

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {t : ℂ} [ht : Nearby S t] {x : S.fibre t} {z : Space n}
    (h : S.KahlerPotentials)

theorem density_eq (hz : z ∈ (ec x).target) :
    h.metric.graphDensity (patch x) t (cart n z) =
      n.factorial * (induced h t).volumeDensityInChart x z := by
  change (2 : ℝ)^n * n.factorial * (h.metric.graphGram (patch x) t (cart n z)).det.re =
    n.factorial * (2^n * ((induced h t).metricInChart x z).det.re)
  rw [← induced_matrix h hz, Matrix.det_transpose]
  ring

theorem graph_image {A : Set (S.fibre t)} (ha : A ⊆ (ec x).source) :
    (patch x).graphParam t '' (cart n '' (ec x '' A)) = Subtype.val '' A := by
  rw [image_image, image_image]
  apply Set.EqOn.image_eq
  intro y hy
  dsimp only
  rw [← ec_symm_val ((ec x).map_source (ha hy)), (ec x).left_inv (ha hy)]

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_image {A : Set (S.fibre t)} (hm : MeasurableSet A)
    (ha : A ⊆ (ec x).source) : MeasurableSet (ec x '' A) := by
  have ho := (isOpen_extChartAt_target (I := 𝓘(ℝ, Space n)) x).measurableSet
  have he := MeasurableEmbedding.subtypeVal ho
  rw [(ec x).image_eq_target_inter_inv_preimage ha, ← Subtype.image_preimage_coe]
  exact he.measurableSet_image' (hm.preimage (continuousOn_extChartAt_symm x).domRestrict.measurable)

theorem isVolumeAt (G : S.AmbientMetric) (t : ℂ) [h' : Nearby S t] :
    G.IsVolumeAt t (G.volume t) := by
  apply G.isVolumeAt_volume h'.ne h'.compact
  apply G.volumeAtlas h'.ne
  intro x hx
  exact mem_iUnion.mpr (h'.cover ⟨x, hx⟩)

theorem volume_on_chart {A : Set (S.fibre t)} (hm : MeasurableSet A)
    (ha : A ⊆ (ec x).source) :
    h.metric.volume t (Subtype.val '' A) = n.factorial * (induced h t).volume A := by
  have hm' := measurable_image hm ha
  have hb := (cart n).toHomeomorph.measurableEmbedding
  have hs : cart n '' (ec x '' A) ⊆ (patch x).graphDomain t := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact mem_graph ((ec x).map_source (ha hy))
  let c := h.metric.volumeChart (patch x) t
  have he := VolumeChart.IsVolume.measure_image (isVolumeAt h.metric t)
    (h.metric.volumeChart_mem (patch x) t) (hb.measurableSet_image' hm') hs
  change h.metric.volume t ((patch x).graphParam t '' (cart n '' (ec x '' A))) =
    ∫⁻ z in cart n '' (ec x '' A), c.density z at he
  rw [graph_image ha, ← (volume_preserving_cart n).setLIntegral_comp_emb hb] at he
  have ha' : A ⊆ (chartAt (Space n) x).source := by
    rwa [ec, extChartAt_source] at ha
  rw [he, (induced h t).volume_apply_of_subset_source x hm ha',
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_congr_fun hm' ?_
  rintro _ ⟨y, hy, rfl⟩
  have hz := (ec x).map_source (ha hy)
  change ENNReal.ofReal (‖(h.metric.volumeChart (patch x) t).g (cart n (ec x y))‖ ^ 2) = _
  rw [ h.metric.volumeChart_norm_sq (patch x) (mem_graph hz),
    density_eq h hz, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-- Equality before probability normalization. -/
theorem top_wedge_eq :
    h.metric.volume t =
      (n.factorial : ℝ≥0∞) • (induced h t).volume.map Subtype.val := by
  let U := fun x : S.fibre t => (ec x).source
  have ho : ∀ x, IsOpen (U x) := fun x => isOpen_extChartAt_source x
  have hc : univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have he := S.measurableEmbedding_fibre t
  have hv : (h.metric.volume t).comap Subtype.val =
      (n.factorial : ℝ≥0∞) • (induced h t).volume := by
    refine Measure.ext_of_biUnion_eq_univ s.countable_toSet (eq_univ_of_univ_subset hs) ?_
    intro x _
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, smul_apply, smul_eq_mul,
      Measure.comap_apply _ he.injective (fun _ h' => he.measurableSet_image' h') _
        (hA.inter (ho x).measurableSet)]
    exact volume_on_chart h (hA.inter (ho x).measurableSet) inter_subset_right
  rw [← Measure.map_smul _ he.measurable.aemeasurable, ← hv, he.map_comap, Subtype.range_val,
    (isVolumeAt h.metric t).restrict_fibre]

theorem probability_eq :
    fibreProbability h.metric t = normalizedMeasure (induced h t).volume :=
  fibreProbability_eq_of_top_wedge (c := n.factorial) (by positivity) (by finiteness)
    (top_wedge_eq h)

end SmallEigenvalues.Fibre
