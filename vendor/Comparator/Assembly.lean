-- Adapted from wxkj99/calabi-yau. Retain the global existence argument.
-- See vendor-licenses/calabiyau/SOURCE.txt.
module

public import CalabiYau.MongeAmpere.Existence
import CalabiYau.Geometry.Kahler.Sobolev.Compact
import CalabiYau.Geometry.Kahler.Sobolev.Poincare
import CalabiYau.Analysis.Elliptic.Schauder.InteriorEstimate
import CalabiYau.Geometry.Kahler.Poisson.Solvability

/-!
# Solvability of the auxiliary Monge–Ampère equation

Combine the global analytic estimates with the continuity method.
-/

@[expose] public section

open scoped Manifold ContDiff
open Set MeasureTheory

namespace CalabiYau

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

section Measurable

variable [MeasurableSpace M] [BorelSpace M]

/-- The four global analytic inputs supply the hypotheses of Yau's conditional continuity
argument for each background Kähler form. -/
theorem mongeAmpereSolvable_of_compact (ω₀ : KahlerForm n M) :
    ω₀.MongeAmpereSolvable := by
  obtain ⟨κ, C_S, hκ, hS⟩ := sobolevInequality_of_compact ω₀
  obtain ⟨C_P, _, hP⟩ := poincareInequality_of_compact ω₀
  exact KahlerForm.mongeAmpereSolvable
    (interiorSchauderEstimate_all n) (poissonSolvable_of_compact (n := n) (M := M))
    ω₀ hκ hS hP

end Measurable

end CalabiYau
