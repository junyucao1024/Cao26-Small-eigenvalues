module

public import SmallEigenvalues.Geometry.Integrability
public import UniformSkoda.WeightedNormalize

/-!
# The Poisson equation and Green functions on the level set

For a smooth test v with complex trace h the nonnegative Laplacian is
−h. All integrals use the same top power. The normalization of the
Green function fixes the additive constant in each row.
-/

public section
noncomputable section

open Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [MeasurableSpace X]

/-- Continuous normalized solution in the sense of distributions. -/
@[expose] def WeakPoisson (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ)
    (μ : Measure (level π s)) (f u : level π s → ℝ) : Prop :=
  Continuous u ∧ (∫ x, u x ∂μ) = 0 ∧ ∀ v h, TraceEq E n π F s v h →
    (∫ x, u x * h x ∂μ) = -(∫ x, f x * v x ∂μ)

/-- The value on the diagonal does not enter the pointwise bound.
The integral identity is the equation with point source minus the
uniform probability measure of the fibre. -/
@[expose] def GreenKernel (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ)
    (μ : Measure (level π s)) (K : level π s → level π s → ℝ) : Prop :=
  ∀ x, Integrable (K x) μ ∧ ContinuousOn (K x) {x}ᶜ ∧ (∫ y, K x y ∂μ) = 0 ∧
    ∀ v h, TraceEq E n π F s v h →
      (∫ y, K x y * h y ∂μ) = (∫ y, v y ∂normalizedMeasure μ) - v x

end SmallEigenvalues
