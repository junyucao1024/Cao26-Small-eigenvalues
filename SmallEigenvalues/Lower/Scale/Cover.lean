module

public import SmallEigenvalues.Lower.Scale.Summation
public import SmallEigenvalues.Lower.Scale.Substitution
public import UniformSkoda.TestFunction.Volume
import UniformSkoda.Skoda.MeasurableWeight

/-!
# Rescaled Skoda from local averages on a fixed finite atlas

The normalization is retained throughout the argument. Each chart
contributes a constant times its enlarged mass, bounded in turn by
the total mass. Compactness and properness allow the same finite
number of charts for every sufficiently small nonzero parameter.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology ENNReal

namespace SmallEigenvalues.Scale

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X] [BorelSpace X] (G : S.AmbientMetric)

/-- The local average bound in the original geometric coordinates. -/
theorem chart_estimate {c : Chart X} (hc : c ∈ S.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ μ, G.IsVolumeAt t μ →
      ∀ u, S.model.Normalized t u → ∀ β ≤ α,
        (∫⁻ x in S.model.fibre t ∩ c.core, Skoda.exponentialWeight β (u x) ∂μ) ≤
          ENNReal.ofReal A * μ univ := by
  obtain ⟨P, V, hv, hm, rfl⟩ := hc
  have hc := P.mem_atlas hv hm
  obtain ⟨α, A, hα, hA, h⟩ := induced_inner G P hc
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with t h' ht
  intro μ hμ u hu β hβ
  let f := fun x => Skoda.exponentialWeight β (u x)
  let U := S.model.fibre t
  let B := (P.toChart V hm).core
  have hU : MeasurableSet U := S.model.continuous.measurable (measurableSet_singleton _)
  have hf : Measurable (U.indicator f) := Skoda.measurable_indicator_exponentialWeight hU hu.1 β
  have he : (∫⁻ x in U ∩ B, f x ∂μ) = ∫⁻ x in U ∩ B, U.indicator f x ∂μ := by
    have hae : ∀ᵐ x ∂μ.restrict (U ∩ B), x ∈ U :=
      (ae_restrict_mem (μ := μ) hU).filter_mono
        (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))
    exact lintegral_congr_ae (hae.mono fun x hx => (Set.indicator_of_mem hx f).symm)
  let T := logLength (t / P.a)
  let W := fun z => ENNReal.ofReal (weight G P t z)
  let C := ENNReal.ofReal (2 ^ (d - 1))
  have him : U ∩ B = P.param t '' independentBox P.p P.q T :=
    S.model.core_eq_cartesian_image hc ht
  rw [he, him, inner_integral P hμ ht _ hf]
  calc
    _ ≤ C * (∫⁻ z in innerBox P.p P.q T, W z * f (P.map (logParam (t / P.a) z))) :=
      mul_le_mul_right (lintegral_mono fun _ =>
        mul_le_mul_right (indicator_le_self U f _) _) _
    _ ≤ C * (ENNReal.ofReal A *
        ∫⁻ z in marginBox P.p P.q T (-Real.log (1/2)) (1/2), W z) :=
      mul_le_mul_right (h' u hu β hβ) _
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_right (margin_mass P hμ ht) _

theorem union_estimate (s : Finset (Chart X)) (hs : ∀ c ∈ s, c ∈ S.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ μ, G.IsVolumeAt t μ →
      ∀ u, S.model.Normalized t u → ∀ β ≤ α,
        (∫⁻ x in S.model.fibre t ∩ ⋃ c ∈ s, c.core, Skoda.exponentialWeight β (u x) ∂μ) ≤
          ENNReal.ofReal A * μ univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, .of_forall fun t μ _ u _ β _ => ?_⟩
    simp
  | @insert c s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨α, A, hα, hA, h⟩ := chart_estimate G hs.1
    obtain ⟨γ, B, hγ, hB, h'⟩ := ih hs.2
    refine ⟨min α γ, A + B, lt_min hα hγ, add_pos hA hB, ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro μ hμ u hu β hβ
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, ENNReal.ofReal_add hA.le hB.le,
      add_mul]
    exact (lintegral_union_le _ _ _).trans (add_le_add
      (ht μ hμ u hu β (le_min_iff.mp hβ).1) (ht' μ hμ u hu β (le_min_iff.mp hβ).2))

/-- The integral is bounded by a uniform constant times the fibre mass. -/
theorem relative_estimate :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ μ, G.IsVolumeAt t μ →
      ∀ u, S.model.Normalized t u →
        (∫⁻ x in S.model.fibre t, Skoda.exponentialWeight α (u x) ∂μ) ≤
          ENNReal.ofReal A * μ univ := by
  obtain ⟨s, hs, hcov⟩ := S.model.finite_cover
  obtain ⟨α, A, hα, hA, h⟩ := union_estimate G s hs
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [h, hcov] with t ht hc
  intro μ hμ u hu
  simpa only [inter_eq_self_of_subset_left hc] using ht μ hμ u hu α le_rfl

end SmallEigenvalues.Scale
