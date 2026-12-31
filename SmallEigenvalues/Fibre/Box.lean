module

public import SmallEigenvalues.Fibre.Charts
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Holomorphic submersion charts on the total space
-/

public section

open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

/-- A product chart of a submersion to the base. -/
structure Box (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ) (n : ℕ) where
  chart : OpenPartialHomeomorph X (ℂ × Space n)
  forward : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ × Space n) ω chart chart.source
  backward : ContMDiffOn 𝓘(ℂ, ℂ × Space n) 𝓘(ℂ, E) ω chart.symm chart.target
  base : ∀ x ∈ chart.source, (chart x).1 = π x

end SmallEigenvalues
