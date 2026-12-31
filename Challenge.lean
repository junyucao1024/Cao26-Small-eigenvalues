module

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.LinearAlgebra.Determinant

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Small eigenvalues of Kähler degenerations

The last section states the general theorems. The earlier statements also
give the local results for reduced simple normal crossings, including
uniform Skoda integrability for potentials allowed to have poles.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology

namespace Skoda

/-- The nonnegative extended weight exp(−αt), infinite at a pole for positive α. -/
@[expose] def exponentialWeight (α : ℝ) (t : EReal) : ℝ≥0∞ :=
  EReal.exp ((-α : ℝ) * t)

end Skoda

namespace UniformSkoda

/-- Independent graph variables, first logarithmic and then transverse. -/
abbrev LogSpace (p q : ℕ) := (Fin p → ℂ) × (Fin q → ℂ)
/-- One dependent coordinate, p further branch coordinates and q transverse coordinates. -/
abbrev Ambient (p q : ℕ) := (Option (Fin p) → ℂ) × (Fin q → ℂ)
/-- Positive logarithmic length on the punctured unit disc. -/
@[expose] def logLength (t : ℂ) : ℝ := -Real.log ‖t‖

section
variable {p q : ℕ}
/-- Solve the product equation for the coordinate indexed by none. -/
@[expose] def cartesianFibre (s : ℂ) (z : LogSpace p q) : Ambient p q :=
  (fun i => match i with
    | none => s / ∏ j, z.1 j
    | some j => z.1 j, z.2)

end

/-- Independent coordinates of the fibre with product equation `∏ zᵢ = s`
inside the unit polydisc. -/
@[expose] def independentDomain (p q : ℕ) (s : ℂ) : Set (LogSpace p q) :=
  {z | (∀ j, z.1 j ≠ 0) ∧ cartesianFibre s z ∈ ball 0 1}

section
variable {p q n : ℕ}

/-- Number the independent divisorial and transverse coordinates consecutively. -/
@[expose] def independentIndex (h : p + q = n) : Fin p ⊕ Fin q ≃ Fin n :=
  finSumFinEquiv.trans (finCongr h)

/-- Ordered independent coordinates on the common fibre model. -/
@[expose] def flatten (h : p + q = n) : LogSpace p q ≃L[ℂ] (Fin n → ℂ) :=
  (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin p) (Fin q) (fun _ => ℂ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) (independentIndex h))
end

@[expose] def normalizedMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) : Measure X :=
  (μ univ)⁻¹ • μ

namespace TestFunction
open Matrix

@[expose] def second {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x v : E) : F :=
  fderiv ℝ (fderiv ℝ f) x v v

@[expose] def levi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (x v : E) : ℝ :=
  second f x v + second f x (Complex.I • v)

@[expose] def matrixLength {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

end TestFunction

/-- Circle submeans in deficit form, including discs on which the
potential can be identically negative infinity. -/
@[expose] def CircleSubmeanOn (φ : ℂ → EReal) (U : Set ℂ) : Prop :=
  ∀ c : ℂ, ∀ r : ℝ, 0 < r → closedBall c r ⊆ U →
    ∀ C : ℝ, (∀ z ∈ closedBall c r, φ z ≤ (C : EReal)) →
      (∫⁻ θ in Ioc 0 (↑(2 : ℕ) * Real.pi), ((C : EReal) - φ (circleMap c r θ)).toENNReal) ≤
        ENNReal.ofReal (↑(2 : ℕ) * Real.pi) * ((C : EReal) - φ c).toENNReal

namespace Snc

open IsManifold
open scoped Manifold ContDiff

/-- A domain and a continuous local potential for the fixed background. -/
structure Frame (X : Type*) [TopologicalSpace X] where
  domain : Set X
  isOpen : IsOpen domain
  pot : X → ℝ
  continuous : ContinuousOn pot domain

section
variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {d : ℕ}

/-- At a central point the equation is a nonvanishing unit times
a product of distinct coordinates. The local branches have global labels. -/
@[expose] def SimpleAt (ψ : E ≃L[ℂ] (Fin d → ℂ)) (π : X → ℂ) (D : I → Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X E, e ∈ maximalAtlas 𝓘(ℂ, E) ω X ∧ x ∈ e.source ∧
    ∃ (J : Finset (Fin d)) (label : J ↪ I) (u : X → ℂ),
      (∀ j : J, ψ (e x) j = 0) ∧ ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω u x ∧ u x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, π y = u y * ∏ j : J, ψ (e y) j ∧
        ∀ i, y ∈ D i ↔ ∃ j : J, label j = i ∧ ψ (e y) j = 0

/-- Proper germ with connected nearby fibres and labelled simple central divisor. -/
structure Family (E X I : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (d : ℕ) where
  ψ : E ≃L[ℂ] (Fin d → ℂ)
  π : X → ℂ
  continuous : Continuous π
  proper : ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (π ⁻¹' closedBall 0 ρ)
  connected : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsPreconnected (π ⁻¹' {t})
  component : I → Set X
  nonempty : ∀ i, (component i).Nonempty
  vertical : ∀ i, component i ⊆ π ⁻¹' {0}
  simple : ∀ x, π x = 0 → SimpleAt ψ π component x
  frames : Set (Frame X)
  covered : ∀ x, π x = 0 → ∃ V ∈ frames, x ∈ V.domain

namespace Family
variable (S : Family E X I d)

/-- The level set at the specified base value. -/
@[expose] def fibre (t : ℂ) : Set X := S.π ⁻¹' {t}

/-- Biholomorphic chart with a constant times a product as base parameter. -/
structure Polydisc where
  p : ℕ
  q : ℕ
  dim : p + q + 1 = d
  map : OpenPartialHomeomorph (Ambient p q) X
  source : closedBall 0 1 ⊆ map.source
  analytic : ∀ z ∈ closedBall 0 1, ContMDiffAt 𝓘(ℂ, Ambient p q) 𝓘(ℂ, E) ω map z
  inverse : ∀ z ∈ closedBall 0 1, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient p q) ω map.symm (map z)
  a : ℂ
  a_ne : a ≠ 0
  equation : ∀ z ∈ closedBall 0 1, S.π (map z) = a * ∏ i, z.1 i
  label : Option (Fin p) ↪ I
  branches : ∀ z ∈ closedBall 0 1, ∀ i, map z ∈ S.component i ↔
    ∃ j, label j = i ∧ z.1 j = 0

@[expose] def FibreNormalized (t : ℂ) (u : S.fibre t → EReal) : Prop :=
  UpperSemicontinuous u ∧ sSup (range u) = 0 ∧
    ∀ V ∈ S.frames, ∀ Ω : Set ℂ, IsOpen Ω → ∀ f : ℂ → S.fibre t,
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ f) Ω →
      MapsTo (Subtype.val ∘ f) Ω V.domain →
        CircleSubmeanOn (fun z => u (f z) +
          ((V.pot (f z).val / logLength t : ℝ) : EReal)) Ω

open UniformSkoda.TestFunction
/-- Smooth strictly plurisubharmonic local potentials with equal Levi
forms on overlaps, tested on the charts used around the central fibre. -/
structure KahlerPotentials (S : Family E X I d) : Prop where
  /-- The potential domains cover the total space. -/
  cover : ∀ x, ∃ V ∈ S.frames, x ∈ V.domain
  /-- Smoothness in adapted coordinates. -/
  smooth : ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain → ContDiffAt ℝ ∞ (V.pot ∘ P.map) z
  /-- Strict positivity of the Levi form on nonzero tangent vectors. -/
  positive : ∀ (P : S.Polydisc) (V : Frame X), V ∈ S.frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain →
    ∀ v, v ≠ 0 → 0 < levi (V.pot ∘ P.map) z v
  /-- The difference of any two local potentials has zero Levi form. -/
  agree : ∀ (P : S.Polydisc) (V W : Frame X), V ∈ S.frames → W ∈ S.frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain → P.map z ∈ W.domain →
    ∀ v, levi (V.pot ∘ P.map) z v = levi (W.pot ∘ P.map) z v

end Family
end
end Snc
end UniformSkoda

namespace UniformSkoda.Snc.Family.Polydisc

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc)

theorem graphDim : P.p + P.q = d - 1 := congrArg (· - 1) P.dim

/-- Graph of the product equation in ordered independent coordinates. -/
@[expose] def graph (t : ℂ) : (Fin (d - 1) → ℂ) → Ambient P.p P.q :=
  cartesianFibre (t / P.a) ∘ (flatten P.graphDim).symm

/-- The full open domain of the graph in the unit polydisc. -/
@[expose] def graphDomain (t : ℂ) : Set (Fin (d - 1) → ℂ) :=
  (flatten P.graphDim).symm ⁻¹' independentDomain P.p P.q (t / P.a)

/-- Independent parametrization in the original total space. -/
@[expose] def graphParam (t : ℂ) : (Fin (d - 1) → ℂ) → X :=
  P.map ∘ P.graph t

end UniformSkoda.Snc.Family.Polydisc

open Set Filter MeasureTheory Metric Matrix
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ENNReal

namespace SmallEigenvalues

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X] {t : ℂ}

/-- The measure is carried by the fibre. In every adapted graph chart it
is the top wedge of the complex Hessian of any local potential. -/
@[expose] def IsTopWedge (S : Family E X I d) (t : ℂ) (μ : Measure X) : Prop :=
  μ (S.fibre t)ᶜ = 0 ∧ ∀ P : S.Polydisc,
    ∃ H : (Fin (d - 1) → ℂ) → Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ,
      (∀ z ∈ P.graphDomain t, (H z).IsHermitian ∧
        ∀ V ∈ S.frames, P.graphParam t z ∈ V.domain → ∀ v,
          levi (V.pot ∘ P.graphParam t) z v = 4 * matrixLength (H z) v) ∧
      ∀ B, MeasurableSet B → B ⊆ P.graphDomain t → ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in P.graphParam t '' B, f x ∂μ) =
          ∫⁻ z in B, ENNReal.ofReal ((2 : ℝ)^(d - 1) * (d - 1).factorial * (H z).det.re) *
            f (P.graphParam t z)

variable [BorelSpace X]

/-- Existence and uniqueness of the top wedge and a uniform rescaled
Skoda estimate for its probability normalization on the nearby fibres. -/
theorem uniform_integrability (S : Family E X I d) (h : S.KahlerPotentials)
    (hne : (S.fibre 0).Nonempty) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      (∃! μ : Measure X, IsTopWedge S t μ) ∧
      ∀ μ : Measure X, IsTopWedge S t μ →
        let ν := (normalizedMeasure μ).comap (Subtype.val : S.fibre t → X)
        IsProbabilityMeasure ν ∧
        ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂ν) ≤ ENNReal.ofReal C := by
  sorry

end SmallEigenvalues

/-! ## The spectrum of the induced metric -/

namespace SmallEigenvalues
open scoped Manifold ContDiff ComplexOrder

namespace Fibre
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)
end Fibre
open Fibre

namespace Spectral
variable {Y : Type*} (P : ℝ → (Y → ℝ) → Prop)

/-- There are at least k + 1 independent real eigenfunctions with
eigenvalues at most C. Index zero counts the constant solution. -/
@[expose] def AtLeast (k : ℕ) (C : ℝ) : Prop :=
  ∃ v : Fin (k + 1) → Y → ℝ, LinearIndependent ℝ v ∧
    ∀ i, ∃ a : ℝ, a ≤ C ∧ P a (v i)

@[expose] def threshold (k : ℕ) : ℝ := sInf {C | AtLeast P k C}

end Spectral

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

end SmallEigenvalues

namespace SmallEigenvalues

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ}
    [MeasurableSpace X] [BorelSpace X]

/-- Both inequalities, with the Laplacian defined by holomorphic parameters. -/
theorem small_eigenvalues_snc (S : Family E X I (n + 1)) (hn : 0 < n)
    (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      let lam := frequency E n S.π S.frames s
      lam 0 = 0 ∧ Monotone lam ∧
      (∀ k, ∃ u, Wave E n S.π S.frames s (lam k) u) ∧
      ∀ k : ℕ, 0 < k →
        c / |Real.log ‖s‖| ≤ lam k ∧ (k < Nat.card I → lam k ≤ C / |Real.log ‖s‖|) := by
  sorry

end SmallEigenvalues

/-! ## General degenerations and the normalized central fibre -/

open scoped Manifold ContDiff ComplexOrder

namespace SmallEigenvalues

open Fibre

/-- A closed smooth real (1,1)-form, given by its local potentials. -/
structure LocalPotentials (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (F : Set (Frame X)) : Prop where
  cover : ∀ x, ∃ V ∈ F, x ∈ V.domain
  smooth : ∀ V ∈ F, ∀ x ∈ V.domain,
    ContDiffAt ℝ ∞ (V.pot ∘ (chartAt E x).symm) (chartAt E x x)
  agree : ∀ V ∈ F, ∀ W ∈ F, ∀ x ∈ V.domain ∩ W.domain, ∀ v,
    levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v =
      levi (W.pot ∘ (chartAt E x).symm) (chartAt E x x) v

/-- A smooth Kähler form on the total space. -/
structure Background (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (F : Set (Frame X)) : Prop
    extends LocalPotentials E F where
  positive : ∀ V ∈ F, ∀ x ∈ V.domain, ∀ v, v ≠ 0 →
    0 < levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v

/-- A closed semipositive form on the total space whose restriction
to every noncentral fibre is Kähler. Positivity on each fibre is
expressed in arbitrary local holomorphic parameters. -/
structure RelativeForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) (π : X → ℂ)
    (F : Set (Frame X)) : Prop extends LocalPotentials E F where
  nonnegative : ∀ V ∈ F, ∀ x ∈ V.domain, ∀ v,
    0 ≤ levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v
  vertical : ∀ s : ℂ, s ≠ 0 → ∀ q : Space n → level π s, ∀ z, Param E q z →
    ∀ V ∈ F, (q z).val ∈ V.domain → ∀ v, v ≠ 0 →
      0 < levi (V.pot ∘ Subtype.val ∘ q) z v

/-- The base is the open unit disc. We use a complex-valued function
so that differences, powers and derivatives are expressed directly. -/
structure Degeneration (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) where
  coordinates : E ≃L[ℂ] (Fin (n + 1) → ℂ)
  π : X → ℂ
  holomorphic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π
  disc : ∀ x, ‖π x‖ < 1
  proper : ∀ r : ℝ, 0 < r → r < 1 → IsCompact (π ⁻¹' closedBall 0 r)
  connected : ∀ s : ℂ, ‖s‖ < 1 → IsConnected (level π s)
  submersion : ∀ x, π x ≠ 0 → Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x)
  frames : Set (Frame X)
  kahler : Background E frames

/-- Maximal irreducible closed analytic subsets. Using ordinary topological
irreducibility on a Hausdorff space would only detect singletons. -/
@[expose] def components {Y : Type*} (closedAnalytic : Set Y → Prop) : Set (Set Y) :=
  let irr := fun D : Set Y ↦ closedAnalytic D ∧ D.Nonempty ∧
    ∀ A B, closedAnalytic A → closedAnalytic B → D = A ∪ B → D = A ∨ D = B
  {D | irr D ∧ ∀ D', irr D' → D ⊆ D' → D' = D}

namespace Central

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ)

/-- Closed complex analytic subsets of the original central fiber, in X. -/
@[expose] def analytic (D : Set X) : Prop :=
  D ⊆ π ⁻¹' {0} ∧ IsClosed D ∧ ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ (r : ℕ) (f : Fin r → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (f i) U) ∧
      ∀ y ∈ U, y ∈ D ↔ ∀ i, f i y = 0

/-- At smooth points away from the other components, π is locally a power
of a holomorphic submersion, absorbing the nonvanishing unit into the coordinate. -/
@[expose] def localPower (D : Set X) (d : ℕ) : Prop :=
  0 < d ∧ ∃ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ z : X → ℂ, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω z U ∧
      Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) z x) ∧
      ∀ y ∈ U, π y = z y ^ d ∧ (y ∈ D ↔ z y = 0)

@[expose] def multiplicity (D : Set X) : ℕ := sInf {d | localPower E π D d}

/-- The product in the introduction, one factor per irreducible component. -/
@[expose] def degree : ℕ := ∏ᶠ D ∈ components (analytic E π), multiplicity E π D

/-- The open part of the hypersurface X ×_Δ Δ after s = t^m. -/
@[expose] def punctured (m : ℕ) : Set (X × ℂ) := {p | π p.1 = p.2 ^ m ∧ p.2 ≠ 0}

/-- A bounded section on the punctured part of an open set. Holomorphicity
means local holomorphic extendibility in the ambient product. Values elsewhere
are irrelevant. -/
structure Section (m : ℕ) where
  domain : Set (X × ℂ)
  isOpen : IsOpen domain
  f : X × ℂ → ℂ
  bounded : ∃ C : ℝ, ∀ p ∈ domain ∩ punctured π m, ‖f p‖ ≤ C
  holomorphic : ∀ p ∈ domain ∩ punctured π m,
    ∃ V : Set (X × ℂ), IsOpen V ∧ p ∈ V ∧ ∃ g : X × ℂ → ℂ,
      ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ)) 𝓘(ℂ) ω g V ∧
        EqOn f g (V ∩ domain ∩ punctured π m)

/-- Central points of the closure of the joint graph. A point remembers
the values, not a choice of approaching filter. Zero outside each domain
prevents spurious copies indexed by unconstrained values. -/
@[ext] structure Point (m : ℕ) where
  x : X
  central : π x = 0
  value : Section E π m → ℂ
  off : ∀ f, (x, 0) ∉ f.domain → value f = 0
  graph : ∃ l : Filter (X × ℂ), l.NeBot ∧ l ≤ 𝓝 (x, 0) ∧ punctured π m ∈ l ∧
    ∀ f, (x, 0) ∈ f.domain → Tendsto f.f l (𝓝 (value f))

variable {E π} {m : ℕ}

/-- Initial topology for the projection and all locally defined evaluations. -/
instance : TopologicalSpace (Point E π m) :=
  TopologicalSpace.generateFrom {V |
    (∃ U : Set X, IsOpen U ∧ V = Point.x ⁻¹' U) ∨
    (∃ (f : Section E π m) (W : Set ℂ), IsOpen W ∧
      V = {p | (p.x, 0) ∈ f.domain ∧ p.value f ∈ W})}

/-- Local analytic equations upstairs, restricted to the central fiber. -/
@[expose] def upstairsAnalytic (D : Set (Point E π m)) : Prop :=
  IsClosed D ∧ ∀ p ∈ D, ∃ V : Set (Point E π m), IsOpen V ∧ p ∈ V ∧
    ∃ (r : ℕ) (f : Fin r → Section E π m), ∀ q ∈ V,
      (∀ i, (q.x, 0) ∈ (f i).domain) ∧ (q ∈ D ↔ ∀ i, q.value (f i) = 0)

variable (E π)

abbrev Z := Point E π (degree E π)

@[expose] def irrZ : Set (Set (Z E π)) := components upstairsAnalytic

@[expose] def count : ℕ := (irrZ E π).ncard

/-- Well-definedness obligations are separate proof goals. This statement
excludes every default value from infinite products, empty infima or infinite counts. -/
@[expose] def countWellDefined : Prop :=
  (components (analytic E π)).Finite ∧
  (∀ D ∈ components (analytic E π), ∃! d, localPower E π D d) ∧
  (irrZ E π).Finite ∧ (irrZ E π).Nonempty

end Central
end SmallEigenvalues

namespace SmallEigenvalues

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)

/-- The component and multiplicity definitions have no empty or infinite
indexing sets. Both the base change exponent and the count are positive. -/
theorem normalization_count :
    Central.countWellDefined E D.π ∧ 0 < Central.degree E D.π ∧ 0 < Central.count E D.π := by
  sorry

omit [SecondCountableTopology X] in
/-- All the thresholds used in the bounds are genuine eigenvalues. -/
theorem fibre_spectrum (hn : 0 < n) (s : ℂ) (hs : 0 < ‖s‖) (hs' : ‖s‖ < 1) :
    let lam := frequency E n D.π D.frames s
    lam 0 = 0 ∧ (∀ k, 0 < k → 0 < lam k) ∧ Monotone lam ∧
      Tendsto lam atTop atTop ∧ ∀ k, ∃ u, Wave E n D.π D.frames s (lam k) u := by
  sorry

/-- Lower bound in the introduction. There is no reducibility assumption. -/
theorem small_eigenvalues_lower (hn : 0 < n) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      c / |Real.log ‖s‖| ≤ frequency E n D.π D.frames s 1 := by
  sorry

/-- Upper bound in the introduction. The last index is included. -/
theorem small_eigenvalues_upper (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      let lam := frequency E n D.π D.frames s
      Monotone lam ∧ lam 1 ≤ lam (Central.count E D.π - 1) ∧
        lam (Central.count E D.π - 1) ≤ C / |Real.log ‖s‖| := by
  sorry

/-- Main theorem. Both constants are chosen before the fibre and the index.
The bounds hold throughout the punctured closed half-disc. -/
theorem small_eigenvalues (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      let lam := frequency E n D.π D.frames s
      lam 0 = 0 ∧ 0 < lam 1 ∧ Monotone lam ∧
      (∀ k, ∃ u, Wave E n D.π D.frames s (lam k) u) ∧
      ∀ k : ℕ, 1 ≤ k → k < Central.count E D.π →
        c / |Real.log ‖s‖| ≤ lam 1 ∧ lam 1 ≤ lam k ∧
        lam k ≤ lam (Central.count E D.π - 1) ∧
        lam (Central.count E D.π - 1) ≤ C / |Real.log ‖s‖| := by
  sorry

theorem normalization_comparison :
    let a := (components (Central.analytic E D.π)).ncard
    a ≤ Central.count E D.π ∧ Central.count E D.π ≤ Central.degree E D.π * a := by
  sorry

theorem normalization_reduced
    (h : ∀ A ∈ components (Central.analytic E D.π), Central.multiplicity E D.π A = 1) :
    Central.count E D.π = (components (Central.analytic E D.π)).ncard := by
  sorry

theorem small_eigenvalues_of_reducible (hn : 0 < n)
    (h : 2 ≤ (components (Central.analytic E D.π)).ncard) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      let a := (components (Central.analytic E D.π)).ncard
      let lam := frequency E n D.π D.frames s
      c / |Real.log ‖s‖| ≤ lam 1 ∧ lam 1 ≤ lam (a - 1) ∧
        lam (a - 1) ≤ C / |Real.log ‖s‖| := by
  sorry

end SmallEigenvalues

/-! ## Singular normalized potentials and the fibre volume -/

namespace SmallEigenvalues

open Fibre

section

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

end

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)
    [MeasurableSpace X] [BorelSpace X] {F : Set (Frame X)}

theorem fibre_volume (β : RelativeForm E n D.π F) :
    ∃ V : ℝ, 0 < V ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      (∃! μ, TopPower E n D.π F s μ) ∧
        ∀ μ, TopPower E n D.π F s μ → μ univ = ENNReal.ofReal V := by
  sorry

theorem uniform_integrability_general (β : RelativeForm E n D.π F) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      (∃! μ, TopPower E n D.π F s μ) ∧
        ∀ μ, TopPower E n D.π F s μ → IsProbabilityMeasure (normalizedMeasure μ) ∧
          ∀ u, NormalizedPotential E D.π F s |Real.log ‖s‖| u →
            (∫⁻ x, Skoda.exponentialWeight α (u x) ∂normalizedMeasure μ) ≤ ENNReal.ofReal C := by
  sorry

end SmallEigenvalues

/-! ## Applications on the smooth fibres -/

namespace SmallEigenvalues

attribute [local instance 2000] NormedField.toNormedCommRing

section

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

end

section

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

end

/-- A single heat mode. The eigenvalues start at zero. -/
@[expose] def heatMode {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (t : ℝ) (x y : Z) (i : ℕ) : ℝ :=
  Real.exp (-a i * t) * Φ i x * Φ i y

/-- Heat kernel with indices strictly below `N` omitted. -/
@[expose] def truncatedHeat {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (N : ℕ) (t : ℝ) (x y : Z) : ℝ :=
  ∑' i : ℕ, heatMode a Φ t x y (i + N)

/-- The high Green kernel. The time integral is absolutely
convergent for distinct endpoints under `GreenExpansion`. -/
@[expose] def truncatedGreen {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (N : ℕ) (x y : Z) : ℝ :=
  ∫ t in Ioi (0 : ℝ), truncatedHeat a Φ N t x y

/-- Off-diagonal Green decomposition. At positive times both series
converge absolutely. The Green series has the specified heat limit
as the regularization tends to zero. The last estimates display the
two integrals in Cao's argument separately. -/
@[expose] def GreenExpansion {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (N : ℕ) (K : Z → Z → ℝ) (γ U T L : ℝ) : Prop :=
  let H := truncatedHeat a Φ N
  let low := fun x y => ∑ i ∈ Finset.Ico 1 N, Φ i x * Φ i y / a i
  let high := truncatedGreen a Φ N
  (∀ t : ℝ, 0 < t → ∀ x y, Summable (fun i => heatMode a Φ t x y (i + N)) ∧
    HasSum (fun i => heatMode a Φ t x y (i + N) / a (i + N))
      (∫ r in Ioi t, H r x y) ∧
    0 ≤ (∑ i ∈ Finset.range N, heatMode a Φ t x y i) + H t x y) ∧
  (∀ x, 0 ≤ H 1 x x ∧ H 1 x x ≤ T) ∧
  (∀ t : ℝ, 1 ≤ t → ∀ x y,
    |H t x y| ≤ √(H 1 x x * H 1 y y) * Real.exp (-γ * (t - 1))) ∧
  ∀ x y, x ≠ y →
    IntegrableOn (fun t => H t x y) (Ioi 0) ∧
    Tendsto (fun t => ∑' i, heatMode a Φ t x y (i + N) / a (i + N)) (𝓝[>] 0)
      (𝓝 (high x y)) ∧
    K x y = low x y + high x y ∧ |low x y| ≤ L ∧
    high x y = (∫ t in Ioc (0 : ℝ) 1, H t x y) + (∫ t in Ioi (1 : ℝ), H t x y) ∧
    -(N * U ^ 2) ≤ (∫ t in Ioc (0 : ℝ) 1, H t x y) ∧
    -(T / γ) ≤ (∫ t in Ioi (1 : ℝ), H t x y) ∧
    -(N * U ^ 2 + T / γ) ≤ high x y

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X n)

/-- Squared L² norm after subtracting the average. -/
@[expose] def deviation {M : Type*} [MeasurableSpace M] (μ : Measure M) (f : M → ℝ) :=
  ∫ x, (f x - ∫ z, f z ∂normalizedMeasure μ) ^ 2 ∂μ

open Fibre

/-- Squared norm of the real differential, tested in every holomorphic
fibre coordinate. In the complex trace convention this is twice the
squared length of the (1,0) part. -/
@[expose] def RealGradientSq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) (π : X → ℂ)
    (F : Set (Frame X)) (s : ℂ) (u e : level π s → ℝ) : Prop :=
  ∀ (q : Space n → level π s) (z : Space n), Param E q z →
    ∀ V ∈ F, (q z).val ∈ V.domain →
      ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧
        LeviMatrix (V.pot ∘ Subtype.val ∘ q) z A ∧
        let L := fderiv ℝ (u ∘ q) z
        let d := fun i => (((L (EuclideanSpace.single i 1) : ℂ) -
          Complex.I * L (Complex.I • EuclideanSpace.single i 1)) / (2 : ℕ))
        e (q z) = (2 : ℕ) * (A⁻¹ * Matrix.vecMulVec d (star d)).trace.re

omit [SecondCountableTopology X] in
theorem poincare (hn : 0 < n) {s : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ < 1)
    {μ : Measure (level D.π s)} (hμ : TopPower E n D.π D.frames s μ) :
    let lam := frequency E n D.π D.frames s 1
    (∀ u h, TraceEq E n D.π D.frames s u h →
      lam * deviation μ u ≤ -(∫ x, u x * h x ∂μ)) ∧
    ∃ u h, TraceEq E n D.π D.frames s u h ∧ 0 < deviation μ u ∧
      -(∫ x, u x * h x ∂μ) = lam * deviation μ u := by
  sorry

theorem poincare_bounds (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
        (∀ u h, TraceEq E n D.π D.frames s u h →
          deviation μ u ≤ C * |Real.log ‖s‖| * -(∫ x, u x * h x ∂μ)) ∧
        (2 ≤ Central.count E D.π → ∃ u h, TraceEq E n D.π D.frames s u h ∧
          0 < -(∫ x, u x * h x ∂μ) ∧
          c * |Real.log ‖s‖| * -(∫ x, u x * h x ∂μ) ≤ deviation μ u) := by
  sorry

omit [SecondCountableTopology X] in
theorem green_function (hn : 0 < n) {s : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ < 1)
    {μ : Measure (level D.π s)} (hμ : TopPower E n D.π D.frames s μ) :
    ∃ K, GreenKernel E n D.π D.frames s μ K ∧ (∀ x, K x x = 0) ∧
      (∀ x y, K x y = K y x) ∧
      (∀ x y, x ≠ y → ContinuousAt (Function.uncurry K) (x, y)) ∧
      (∀ K', GreenKernel E n D.π D.frames s μ K' → ∀ x y, x ≠ y → K' x y = K x y) ∧
      ∀ f : level D.π s → ℝ, Continuous f → (∫ z, f z ∂μ) = 0 →
        WeakPoisson E n D.π D.frames s μ f (fun x => ∫ z, K x z * f z ∂μ) ∧
        ∀ u, WeakPoisson E n D.π D.frames s μ f u → ∀ x, u x = ∫ z, K x z * f z ∂μ := by
  sorry

theorem uniform_sobolev (hn : 0 < n) :
    ∃ C_Sob : ℝ, 0 < C_Sob ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u : level D.π s → ℝ,
        (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
          ContDiffAt ℝ ∞ (u ∘ q) z) →
        ∃! e : level D.π s → ℝ, RealGradientSq E n D.π D.frames s u e ∧
          let ν : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)
          (∫ x, |u x| ^ ((2 : ℕ) * ν) ∂μ) ^ ν⁻¹ ≤
            C_Sob ^ 2 * ((∫ x, e x ∂μ) + ∫ x, |u x| ^ 2 ∂μ) := by
  sorry

theorem uniform_moser (hn : 0 < n) :
    ∃ C_Sob : ℝ, 1 ≤ C_Sob ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      (∀ u : level D.π s → ℝ,
        (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
          ContDiffAt ℝ ∞ (u ∘ q) z) →
        ∃! e : level D.π s → ℝ, RealGradientSq E n D.π D.frames s u e ∧
          let ν : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)
          (∫ x, |u x| ^ ((2 : ℕ) * ν) ∂μ) ^ ν⁻¹ ≤
            C_Sob ^ 2 * ((∫ x, e x ∂μ) + ∫ x, |u x| ^ 2 ∂μ)) ∧
      ∀ a b : ℝ, a ≤ b → 0 ≤ b → ∀ u, Wave E n D.π D.frames s a u →
        (∫ x, u x ^ 2 ∂μ) ≤ 1 → ∀ x,
          let ν : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)
          |u x| ≤ Real.exp (√(ν * b) / (√ν - 1)) * C_Sob ^ (1 / (1 - ν⁻¹)) := by
  sorry

omit [MeasurableSpace X] [BorelSpace X] in
theorem uniform_spectral_gap (hn : 0 < n) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      γ ≤ frequency E n D.π D.frames s (Central.count E D.π) := by
  sorry

theorem green_split (hn : 0 < n) :
    ∃ γ U T A : ℝ, 0 < γ ∧ 0 < U ∧ 0 < T ∧ 0 < A ∧
      ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 → ∀ μ, TopPower E n D.π D.frames s μ →
      let a := frequency E n D.π D.frames s
      let N := Central.count E D.π
      γ ≤ a N ∧ ∃ Φ : ℕ → level D.π s → ℝ,
        (∀ i, Wave E n D.π D.frames s (a i) (Φ i)) ∧
        (∀ i j, (∫ x, Φ i x * Φ j x ∂μ) = if i = j then 1 else 0) ∧
        (∀ f : level D.π s → ℝ, MemLp f 2 μ →
          HasSum (fun i => (∫ x, f x * Φ i x ∂μ) ^ 2) (∫ x, f x ^ 2 ∂μ)) ∧
        (∀ i, i < N → ∀ x, |Φ i x| ≤ U) ∧
        ∀ K, GreenKernel E n D.π D.frames s μ K →
          GreenExpansion a Φ N K γ U T (A * |Real.log ‖s‖|) ∧
          ∀ x, Integrable (truncatedGreen a Φ N x) μ ∧
            ∀ u : level D.π s → ℝ,
              (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
                ContDiffAt ℝ ∞ (u ∘ q) z) →
              HasSum (fun i => Φ (i + N) x * (∫ y, u y * Φ (i + N) y ∂μ) / a (i + N))
                (∫ y, truncatedGreen a Φ N x y * u y ∂μ) := by
  sorry

theorem green_lower (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∀ x y, x ≠ y → -C * |Real.log ‖s‖| ≤ K x y := by
  sorry

theorem psh_mean (θ : LeviBound E X) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u, RelativePsh E D.π θ s u →
      ∃ m : ℝ, sSup (range u) = m ∧ (∀ᵐ x ∂normalizedMeasure μ, u x ≠ ⊥) ∧
        Integrable (fun x => (u x).toReal) (normalizedMeasure μ) ∧
        C * Real.log ‖s‖ ≤ (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ∧
        (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ≤ 0 := by
  sorry

theorem poisson_estimate (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ f : level D.π s → ℝ, Continuous f → (∫ x, f x ∂μ) = 0 →
        (∃! u, WeakPoisson E n D.π D.frames s μ f u) ∧
        ∀ u, WeakPoisson E n D.π D.frames s μ f u →
          sSup (range fun x => |u x|) ≤
            C * |Real.log ‖s‖| * sSup (range fun x => |f x|) := by
  sorry

theorem green_lower_via_poisson (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∀ x y, x ≠ y → -C * |Real.log ‖s‖| ≤ K x y := by
  sorry

omit [MeasurableSpace X] [BorelSpace X] in
theorem vanishing_spectrum (hn : 0 < n) (k : ℕ) :
    Tendsto (fun s => frequency E n D.π D.frames s k) (𝓝[≠] (0 : ℂ)) (𝓝 0) ↔
      k < Central.count E D.π := by
  sorry

theorem uniform_poincare (hn : 0 < n) (hN : Central.count E D.π = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u : level D.π s → ℝ,
        (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
          ContDiffAt ℝ ∞ (u ∘ q) z) →
        ∃! e, RealGradientSq E n D.π D.frames s u e ∧
          √(deviation μ u) ≤ C * √(∫ x, e x ∂μ) := by
  sorry

theorem uniform_green (hn : 0 < n) (hN : Central.count E D.π = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∀ x y, x ≠ y → -R ≤ K x y := by
  sorry

theorem uniform_psh_mean (hn : 0 < n) (hN : Central.count E D.π = 1) (θ : LeviBound E X) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u, RelativePsh E D.π θ s u →
      ∃ m : ℝ, sSup (range u) = m ∧ (∀ᵐ x ∂normalizedMeasure μ, u x ≠ ⊥) ∧
        Integrable (fun x => (u x).toReal) (normalizedMeasure μ) ∧
        -C ≤ (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ∧
        (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ≤ 0 := by
  sorry

theorem uniform_poisson (hn : 0 < n) (hN : Central.count E D.π = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ f : level D.π s → ℝ, Continuous f → (∫ x, f x ∂μ) = 0 →
        (∃! u, WeakPoisson E n D.π D.frames s μ f u) ∧
        ∀ u, WeakPoisson E n D.π D.frames s μ f u →
          sSup (range fun x => |u x|) ≤
            C * sSup (range fun x => |f x|) := by
  sorry

theorem poisson_sharp (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∃ f u : level D.π s → ℝ, Continuous f ∧ (∫ x, f x ∂μ) = 0 ∧
        WeakPoisson E n D.π D.frames s μ f u ∧ 0 < sSup (range fun x => |f x|) ∧
        c * |Real.log ‖s‖| * sSup (range fun x => |f x|) ≤ sSup (range fun x => |u x|) := by
  sorry

theorem green_sharp (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∃ x y, x ≠ y ∧ K x y < -c * |Real.log ‖s‖| := by
  sorry

end SmallEigenvalues
