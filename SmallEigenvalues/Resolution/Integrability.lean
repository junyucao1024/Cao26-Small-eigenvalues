module

public import SmallEigenvalues.Resolution.Mass
public import SmallEigenvalues.Resolution.Existence
public import SmallEigenvalues.Regular.TopPower

/-!
# Normalized exponential moments on a singular degeneration

Normalization divides the unnormalized estimate by a uniform lower
bound for the mass. The chart definition of the top power makes the
conclusion independent of the chosen realization of the smooth fibre.
-/

public section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)
    [MeasurableSpace X] [BorelSpace X] {F : Set (Frame X)}

theorem Degeneration.integrability_of_mass (b : RelativeForm E n D.π F)
    (hm : ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D s F,
      ENNReal.ofReal m ≤ G.volume univ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∃! μ, TopPower E n D.π F s μ) ∧
        ∀ μ, TopPower E n D.π F s μ → IsProbabilityMeasure (normalizedMeasure μ) ∧
          ∀ u, NormalizedPotential E D.π F s |Real.log ‖s‖| u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂normalizedMeasure μ) ≤ ENNReal.ofReal C := by
  obtain ⟨Y, _, _, R, _⟩ := D.resolveFor b.toLocalPotentials
  obtain ⟨α, A, hα, hA, h⟩ := R.moment
  obtain ⟨m, hm, hl⟩ := hm
  refine ⟨α, A / m, hα, div_pos hA hm, ?_⟩
  filter_upwards [h, hl, eventually_small 1 one_pos] with s h hl hs
  have hs' : ‖s‖ < 1 := by simpa using hs.2.1
  obtain ⟨G⟩ := D.metricFor b hs.1 hs'
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hfin : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  refine ⟨G.existsUnique_topPower hs.1, fun μ hμ => ?_⟩
  rw [G.probability_eq hs.1 hμ, abs_log_eq hs.1 hs']
  refine ⟨normalizedMeasure_probability ((ENNReal.ofReal_pos.mpr hm).trans_le (hl G))
    (measure_lt_top _ _), fun u hu => ?_⟩
  rw [normalizedMeasure, lintegral_smul_measure, smul_eq_mul,
    ENNReal.ofReal_div_of_pos hm, ENNReal.div_eq_inv_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (hl G)) (h (LogTest.of_discs G hu))

/-- In the ambient Kähler case a single ordinary patch gives the mass bound. -/
theorem uniform_integrability_kahler :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∃! μ, TopPower E n D.π D.frames s μ) ∧
        ∀ μ, TopPower E n D.π D.frames s μ → IsProbabilityMeasure (normalizedMeasure μ) ∧
          ∀ u, NormalizedPotential E D.π D.frames s |Real.log ‖s‖| u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂normalizedMeasure μ) ≤ ENNReal.ofReal C :=
  D.integrability_of_mass (D.kahler.relative n D.π) D.mass

end SmallEigenvalues
