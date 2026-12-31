module

public import SmallEigenvalues.Semi.Density
public import SmallEigenvalues.Upper.Central.Partition
import UniformSkoda.TestFunction.NeighbourGeometry

/-!
# The positive-volume components

Integrate the central top wedge using a finite partition of unity.
Prove the positivity criterion for every such cover, so the count
does not depend on the choices made in the integration.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory Function
open UniformSkoda UniformSkoda.Snc
open scoped Topology

namespace SmallEigenvalues.Semipositive

open Upper

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    (b : Semipositive S) {i : I} (A : Cover S i) (D : Sheet S i)
    {z : Fin n → ℂ}

@[expose] def integrand (z : Fin n → ℂ) : ℝ := A.part D (D.param z) * b.density D z

theorem integrand_nonneg (hz : z ∈ D.domain) : 0 ≤ b.integrand A D z :=
  mul_nonneg (A.part_nonneg D _) (b.density_nonneg D (D.domain_sub hz))

theorem continuous_integrand : ContinuousOn (b.integrand A D) D.full := by
  apply ContinuousOn.mul _ (b.continuous_density D)
  intro z hz
  have hc : ContinuousAt D.param z :=
    (D.P.map.continuousAt (D.P.source hz)).comp D.slice.continuous.continuousAt
  exact ((D.patch.continuous_cutoff.continuousAt.div A.total_continuous.continuousAt
    (A.total_pos (D.param_mem_full hz)).ne').comp hc).continuousWithinAt

theorem integrable_integrand : IntegrableOn (b.integrand A D) D.domain :=
  ((b.continuous_integrand A D).integrableOn_compact D.compact_full).mono_set D.domain_sub

theorem chart_integral_pos (hz : z ∈ D.domain) (hp : 0 < b.integrand A D z) :
    0 < ∫ w in D.domain, b.integrand A D w := by
  have h := D.isOpen_domain.mem_nhds hz
  have hc := (b.continuous_integrand A D).continuousAt (mem_of_superset h D.domain_sub)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (b.integrable_integrand A D)).mpr ?_

  · exact (ae_restrict_mem D.isOpen_domain.measurableSet).mono
      fun _ hw => b.integrand_nonneg A D hw
  · exact Measure.measure_pos_of_mem_nhds _ (inter_mem (hc.eventually_ne hp.ne') h)

/-- Integral over one component via the chosen coordinate partition. -/
@[expose] def integralOn (A : Cover S i) : ℝ :=
  ∑ D ∈ A.charts, ∫ z in D.domain, b.integrand A D z

/-- The point may initially lie on a crossing. Openness of strict
positivity and density of the one-branch locus move it off the crossing. -/
theorem regular_of_density (hz : z ∈ D.domain) (hp : 0 < b.density D z) :
    ∃ x, (∀ j, x ∈ S.component j ↔ j = i) ∧ b.PositiveAt x := by
  let x := D.param z
  let F := D.P.graphProjection ∘ D.P.map.symm
  have hs := D.P.source (ball_subset_closedBall hz)
  have he : F x = z := by
    change D.P.graphProjection (D.P.map.symm (D.P.map (D.slice z))) = z
    rw [D.P.map.left_inv hs, D.projection_slice]
  have hc : ContinuousAt F x :=
    D.P.graphProjection.continuous.continuousAt.comp
      (D.P.map.symm.continuousAt (D.P.map.map_source hs))
  have hg := (b.continuous_density D).continuousAt
    (mem_of_superset (D.isOpen_domain.mem_nhds hz) D.domain_sub)
  have h₁ : ∀ᶠ y in 𝓝 x, 0 < b.density D (F y) :=
    (hg.comp_of_eq hc he).eventually (lt_mem_nhds (by rwa [comp_apply, he]))
  have h₂ : D.P.map '' ball 0 1 ∈ 𝓝 x :=
    D.P.map.image_mem_nhds hs (isOpen_ball.mem_nhds hz)
  obtain ⟨U, hu, ho, hm⟩ := _root_.mem_nhds_iff.mp (inter_mem h₂ h₁)
  obtain ⟨y, hy, hy'⟩ := S.exists_exact_in_open (j := i) ho ⟨x, D.param_mem hz, hm⟩
  obtain ⟨hw, hm'⟩ := D.param_recover ((hy' i).mpr rfl) (hu hy).1
  refine ⟨y, hy', ?_⟩
  rw [← hm']
  exact b.positive_of_density D hw (by rwa [hm']) (hu hy).2

theorem integral_pos_iff :
    0 < b.integralOn A ↔ ∃ x, (∀ j, x ∈ S.component j ↔ j = i) ∧ b.PositiveAt x := by
  constructor
  · intro hp
    by_contra h
    apply hp.not_ge
    apply Finset.sum_nonpos
    intro D _
    apply setIntegral_nonpos D.isOpen_domain.measurableSet
    intro z hz
    have hn : b.density D z ≤ 0 :=
      le_of_not_gt fun h' => h (b.regular_of_density D hz h')
    exact mul_nonpos_of_nonneg_of_nonpos (A.part_nonneg D _) hn
  · rintro ⟨x, hx, hp⟩
    have hi := (hx i).mpr rfl
    obtain ⟨D, hd, hm⟩ := mem_iUnion₂.mp (A.covers hi)
    have ha : 0 < A.part D x := by
      rw [Cover.part, D.patch.cutoff_one hm]
      exact div_pos one_pos (A.total_pos hi)
    have hmem : x ∈ D.patch.outer := by
      by_contra h
      exact ha.ne' (A.part_zero D h)
    obtain ⟨hz, he⟩ := D.param_recover hi (D.patch.outer_subset hmem)
    refine Finset.sum_pos' (fun R _ => setIntegral_nonneg R.isOpen_domain.measurableSet
      (fun _ h => b.integrand_nonneg A R h)) ⟨D, hd, b.chart_integral_pos A D hz ?_⟩
    exact mul_pos (he.symm ▸ ha) (b.density_pos D hz (by rwa [he]))

@[expose] def componentVolume (i : I) : ℝ :=
  b.integralOn (Classical.choice (Upper.exists_cover S i))

theorem componentVolume_pos_iff (i : I) :
    0 < b.componentVolume i ↔ ∃ x, (∀ j, x ∈ S.component j ↔ j = i) ∧ b.PositiveAt x :=
  b.integral_pos_iff _

/-- The number of central components with strictly positive top wedge integral. -/
@[expose] def count : ℕ := Nat.card {i : I // 0 < b.componentVolume i}

end SmallEigenvalues.Semipositive
