module

public import SmallEigenvalues.Geometry.Equation
public import UniformSkoda.Snc.FibrePotential
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Potentials and the top exterior power on a regular fibre

These definitions are intrinsic to the level set. The potential may have
poles. The disc test uses a finite upper bound to express the submean
inequality without subtracting two infinite integrals. The measure uses
the complex Hessian in arbitrary local holomorphic parametrizations.
-/

public section
noncomputable section

open Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal ComplexOrder

namespace SmallEigenvalues

-- Use the instance paths of the Mathlib-only statement.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

open Fibre

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- Normalized plurisubharmonic potential relative to the form divided
by L. Test by all holomorphic discs contained in a potential domain. -/
@[expose] def NormalizedPotential (π : X → ℂ) (F : Set (Frame X)) (s : ℂ) (L : ℝ)
    (u : level π s → EReal) : Prop :=
  UpperSemicontinuous u ∧ sSup (range u) = 0 ∧
    ∀ V ∈ F, ∀ Ω : Set ℂ, IsOpen Ω → ∀ f : ℂ → level π s,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ f) Ω →
      MapsTo (Subtype.val ∘ f) Ω V.domain →
        CircleSubmeanOn (fun z => u (f z) + ((V.pot (f z).val / L : ℝ) : EReal)) Ω

variable [MeasurableSpace X]

/-- The measure of the top wedge power. The n! belongs to the top
power and cancels in the probability normalization. -/
@[expose] def TopPower (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ)
    (μ : Measure (level π s)) : Prop :=
  ∀ (q : Space n → level π s) (U : Set (Space n)), IsOpen U →
    (∀ z ∈ U, Param E q z) → ∀ V ∈ F, (∀ z ∈ U, (q z).val ∈ V.domain) →
    ∃ H : Space n → Matrix (Fin n) (Fin n) ℂ,
      (∀ z ∈ U, (H z).PosDef ∧ LeviMatrix (V.pot ∘ Subtype.val ∘ q) z (H z)) ∧
      ∀ K, MeasurableSet K → K ⊆ U → InjOn q K →
        μ (q '' K) =
          ∫⁻ z in K, ENNReal.ofReal ((↑(2 : ℕ) : ℝ) ^ n * n.factorial * (H z).det.re)

end SmallEigenvalues
