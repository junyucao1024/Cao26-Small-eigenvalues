module

public import SmallEigenvalues.Volume.Constancy
public import SmallEigenvalues.Resolution.Integrability

/-!
# Rescaled Skoda for a general singular fibre

The ambient form β is closed and semipositive. We use strict positivity
only on the regular fibres. The normalized volume and the disc test
are both stated on the original family.
-/

public section

open Set Filter MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)
    [MeasurableSpace X] [BorelSpace X] {F : Set (Frame X)}

/-- The integral of β_s^n is a single strictly positive finite number
on the punctured disc. The measure is uniquely fixed by its chart formula. -/
theorem fibre_volume (β : RelativeForm E n D.π F) :
    ∃ V : ℝ, 0 < V ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      (∃! μ, TopPower E n D.π F s μ) ∧
        ∀ μ, TopPower E n D.π F s μ → μ univ = ENNReal.ofReal V := by
  obtain ⟨v, hv, hc⟩ := FibreVolume.constant β
  refine ⟨n.factorial * v, by positivity, fun s hs hs' => ?_⟩
  obtain ⟨G⟩ := D.metricFor β hs hs'
  refine ⟨G.existsUnique_topPower hs, fun μ hμ => ?_⟩
  rw [G.topPower_unique hs hμ G.topPower, smul_apply, smul_eq_mul, hc s hs hs' G,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Proposition on the rescaled relative Kähler class. No regularity
or reducedness of the central fibre is required. -/
theorem uniform_integrability_general (β : RelativeForm E n D.π F) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∃! μ, TopPower E n D.π F s μ) ∧
        ∀ μ, TopPower E n D.π F s μ → IsProbabilityMeasure (normalizedMeasure μ) ∧
          ∀ u, NormalizedPotential E D.π F s |Real.log ‖s‖| u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂normalizedMeasure μ) ≤ ENNReal.ofReal C := by
  obtain ⟨v, hv, hc⟩ := FibreVolume.constant β
  refine D.integrability_of_mass β ⟨v, hv, ?_⟩
  filter_upwards [eventually_small 1 one_pos] with s hs G
  exact (hc s hs.1 (by simpa using hs.2.1) G).ge

end SmallEigenvalues
