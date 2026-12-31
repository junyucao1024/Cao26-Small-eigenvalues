module

public import SmallEigenvalues.Geometry.Integrability
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Quasiplurisubharmonic functions for a possibly nonclosed form

Only the continuous quadratic evaluation of the background form is
needed. We use the Levi convention, so the evaluation associated to a
local potential h is levi h, four times the Hermitian quadratic form.

On each holomorphic disc, add any smooth correction whose Levi form
dominates the pullback of the background. The corrected function must
satisfy the circle submean inequality. This formulation keeps the
canonical upper semicontinuous representative, including at poles.
-/

public section
noncomputable section

open Set UniformSkoda UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- Continuous and two-homogeneous on the tangent bundle. In particular
one can take the evaluation of any smooth real (1,1)-form. -/
structure LeviBound (X : Type*) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X] where
  eval : TangentBundle 𝓘(ℂ, E) X → ℝ
  continuous : Continuous eval
  homogeneous : ∀ x (v : TangentSpace 𝓘(ℂ, E) x) (c : ℝ),
    eval ⟨x, (c : ℂ) • v⟩ = c ^ 2 * eval ⟨x, v⟩

/-- Test against upper bounds for the background on holomorphic discs. -/
@[expose] def RelativePsh (π : X → ℂ) (θ : LeviBound E X) (s : ℂ)
    (u : level π s → EReal) : Prop :=
  UpperSemicontinuous u ∧ (∀ x, u x ≠ ⊤) ∧ (∃ x, u x ≠ ⊥) ∧
    ∀ Ω : Set ℂ, IsOpen Ω → ∀ q : ℂ → level π s,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ q) Ω →
      ∀ h : ℂ → ℝ, ContDiffOn ℝ (2 : ℕ) h Ω →
        (∀ z ∈ Ω, ∀ v : ℂ, θ.eval ⟨(q z).val,
          mfderiv 𝓘(ℂ) 𝓘(ℂ, E) (Subtype.val ∘ q) z v⟩ ≤ levi h z v) →
          CircleSubmeanOn (fun z => u (q z) + (h z : EReal)) Ω

end SmallEigenvalues
