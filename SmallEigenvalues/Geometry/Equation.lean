module

public import SmallEigenvalues.Spectral.Threshold
public import SmallEigenvalues.Fibre.GraphMetric

/-!
# The spectrum written on the actual level set

The test uses holomorphic parameters admitting a local holomorphic
left inverse in the ambient space. The complex Laplacian in parameters
is the trace of the complex Hessian against the inverse metric.
This definition needs no choice of an atlas on the level set.
-/

public section
noncomputable section

open Set Filter Matrix
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Manifold ContDiff Topology ComplexOrder

namespace SmallEigenvalues

-- Use the same instance path as the Mathlib-only statement.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

open Fibre

variable {X : Type*}

/-- The underlying set of the fibre. -/
@[expose] def level (π : X → ℂ) (s : ℂ) : Set X := π ⁻¹' {s}

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {n : ℕ}

/-- A holomorphic parameter with injective differential. We express
the latter by the existence of a germ of a left inverse. -/
@[expose] def Param (q : Space n → level π s) (z : Space n) : Prop :=
  ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω (Subtype.val ∘ q) z ∧
  ∃ r : X → Space n, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω r (q z).val ∧
    r ∘ Subtype.val ∘ q =ᶠ[𝓝 z] id

/-- The first index is holomorphic. The real Laplacian along a complex
line is four times the corresponding Hermitian quadratic form. -/
@[expose] def LeviMatrix (f : Space n → ℝ) (z : Space n) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ v, levi f z v = (4 : ℕ) * matrixLength Aᵀ v.ofLp

/-- Smoothness and the (signed) trace of the complex Hessian in
every holomorphic parametrization of the level set. -/
@[expose] def TraceEq (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ)
    (u h : level π s → ℝ) : Prop :=
  ∀ (q : Space n → level π s) (z : Space n), Param E q z →
    ContDiffAt ℝ ∞ (u ∘ q) z ∧ ∀ V ∈ F, (q z).val ∈ V.domain →
      ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧
        LeviMatrix (V.pot ∘ Subtype.val ∘ q) z A ∧ LeviMatrix (u ∘ q) z B ∧
        (A⁻¹ * B).trace.re = h (q z)

/-- A real eigenfunction for the nonnegative complex Laplacian on the
level set. The background is specified by its local potentials. -/
@[expose] def Wave (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ)
    (a : ℝ) (u : level π s → ℝ) : Prop :=
  (∃ x, u x ≠ 0) ∧ TraceEq E n π F s u (fun x => -a * u x)

/-- Ordered with multiplicities and numbered from zero. -/
@[expose] def frequency (n : ℕ) (π : X → ℂ) (F : Set (Frame X)) (s : ℂ) (k : ℕ) : ℝ :=
  Spectral.threshold (Wave E n π F s) k

open ContinuousAlternatingMap

variable {f : Space n → ℝ} {z : Space n} {A : Matrix (Fin n) (Fin n) ℂ}

theorem leviMatrix_ddbar (hf : ContDiffAt ℝ 2 f z) :
    LeviMatrix f z (ddbar f z).coeffMatrix := by
  have ht := isOneOne_ddbar hf
  refine ⟨ht.isHermitian_coeffMatrix, fun v => ?_⟩
  have h := form_eval ht v
  rw [ddbar_eval hf] at h
  change levi f z v = (4 : ℕ) * matrixLength (ddbar f z).coeffMatrixᵀ (cart n v)
  norm_num
  linarith

theorem LeviMatrix.eq (h : LeviMatrix f z A) (hf : ContDiffAt ℝ 2 f z) :
    A = (ddbar f z).coeffMatrix :=
  Matrix.transpose_injective (coeff_transpose_eq hf h.1.transpose h.2).symm

end SmallEigenvalues
