module

public import SmallEigenvalues.Lower.Scale.Cover
public import UniformSkoda.Snc.FibrePotential
public import UniformSkoda.WeightedNormalize
public import UniformSkoda.Kahler

/-!
# Cao, rescaled Skoda estimate in the reduced SNC case

On every logarithmic scale we compare the density of the top wedge
at two points and apply the local Skoda estimate. Summing the induced
averages gives an integral bound proportional to the actual fibre mass.
The argument includes extended-real potentials with poles.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology ENNReal

namespace SmallEigenvalues

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X] [BorelSpace X]

/-- The normalized top wedge, as a measure on the actual fibre. -/
@[expose] def fibreProbability (G : S.AmbientMetric) (t : ℂ) : Measure (S.fibre t) :=
  (normalizedMeasure (G.volume t)).comap Subtype.val

theorem map_fibreProbability {G : S.AmbientMetric} {t : ℂ}
    (hμ : G.IsVolumeAt t (G.volume t)) :
    (fibreProbability G t).map Subtype.val = normalizedMeasure (G.volume t) := by
  rw [fibreProbability, (S.measurableEmbedding_fibre t).map_comap, Subtype.range_val,
    normalizedMeasure, Measure.restrict_smul, hμ.restrict_fibre]

theorem eventually_probability (G : S.AmbientMetric) (hne : (S.fibre 0).Nonempty) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsProbabilityMeasure (fibreProbability G t) := by
  filter_upwards [G.eventually_isVolumeAt, G.eventually_mass hne] with t hμ hm
  apply (Measure.isProbabilityMeasure_map_iff
    (S.measurableEmbedding_fibre t).measurable.aemeasurable).mp
  rw [map_fibreProbability hμ]
  exact normalizedMeasure_probability hm.1 hm.2

/-- A uniform bound on the fibre, for a continuous Hermitian metric whose
top wedge need not be the top power of the potential used in the disc tests. -/
theorem skoda_hermitian_snc (G : S.AmbientMetric) (hne : (S.fibre 0).Nonempty) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂fibreProbability G t) ≤ ENNReal.ofReal C := by
  obtain ⟨α, A, hα, hA, h⟩ := Scale.relative_estimate G
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [h, G.eventually_isVolumeAt, G.eventually_mass hne, self_mem_nhdsWithin]
    with t ht hμ hm h0
  apply (Family.fibre_estimate_iff (fibreProbability G t) α A).mpr
  intro v hv
  rw [map_fibreProbability hμ, normalizedMeasure, setLIntegral_smul_measure, smul_eq_mul]
  apply (mul_le_mul_right (ht _ hμ v (hv.model h0)) _).trans_eq
  rw [mul_left_comm, ENNReal.inv_mul_cancel hm.1.ne' hm.2.ne, mul_one]

/-- Cao, Proposition on the rescaled Skoda estimate for a Kähler
semistable family. The potential and the measure come from the same
local Kähler potentials. Both constants work on every punctured fibre
of one fixed small disc. -/
theorem rescaled_skoda_snc (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      IsProbabilityMeasure (fibreProbability h.metric t) ∧
      ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂fibreProbability h.metric t) ≤
          ENNReal.ofReal C := by
  obtain ⟨α, C, hα, hC, hs⟩ := skoda_hermitian_snc h.metric hne
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((eventually_probability h.metric hne).and hs))
  exact ⟨δ, α, C, hδ, hα, hC, fun t ht ht' =>
    hd (y := t) (by rwa [dist_zero_right]) (norm_pos_iff.mp ht)⟩

end SmallEigenvalues
