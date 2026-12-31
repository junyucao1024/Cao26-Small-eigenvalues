module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Defs.Filter

/-!
# The count on the normalized base change

We use the graph description of analytic normalization via locally bounded
holomorphic functions (Demailly, *Complex Analytic and Differential Geometry*,
II §7). Only points above t = 0 are needed. A branch records simultaneous
limiting values of all bounded local holomorphic functions on the dense open
part t ≠ 0. The same filter must work for all functions. Local zero sets in
these coordinates give the reduced analytic subsets. In particular no topology
on X is replaced by the Zariski topology, and no choice of a resolution,
component count or spectrum is an input to the construction.

This file gives definitions. It does not prove the analytic normalization
theorem or finiteness of analytic decompositions.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace SmallEigenvalues

/-- Maximal irreducible closed analytic subsets. Using ordinary topological
irreducibility on a Hausdorff space would only detect singletons. -/
def components {Y : Type*} (closedAnalytic : Set Y → Prop) : Set (Set Y) :=
  let irr := fun D : Set Y ↦ closedAnalytic D ∧ D.Nonempty ∧
    ∀ A B, closedAnalytic A → closedAnalytic B → D = A ∪ B → D = A ∨ D = B
  {D | irr D ∧ ∀ D', irr D' → D ⊆ D' → D' = D}

namespace Central

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ)

/-- Closed complex analytic subsets of the original central fiber, in X. -/
def analytic (D : Set X) : Prop :=
  D ⊆ π ⁻¹' {0} ∧ IsClosed D ∧ ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ (r : ℕ) (f : Fin r → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω (f i) U) ∧
      ∀ y ∈ U, y ∈ D ↔ ∀ i, f i y = 0

/-- At smooth points away from the other components, π is locally a power
of a holomorphic submersion, absorbing the nonvanishing unit into the coordinate. -/
def localPower (D : Set X) (d : ℕ) : Prop :=
  0 < d ∧ ∃ x ∈ D, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ z : X → ℂ, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω z U ∧
      Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) z x) ∧
      ∀ y ∈ U, π y = z y ^ d ∧ (y ∈ D ↔ z y = 0)

def multiplicity (D : Set X) : ℕ := sInf {d | localPower E π D d}

/-- The product in the introduction, one factor per irreducible component. -/
def degree : ℕ := ∏ᶠ D ∈ components (analytic E π), multiplicity E π D

/-- The open part of the hypersurface X ×_Δ Δ after s = t^m. -/
def punctured (m : ℕ) : Set (X × ℂ) := {p | π p.1 = p.2 ^ m ∧ p.2 ≠ 0}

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

theorem continuous_projection : Continuous (Point.x (E := E) (π := π) (m := m)) :=
  continuous_def.mpr fun U hU ↦ TopologicalSpace.GenerateOpen.basic _ (.inl ⟨U, hU, rfl⟩)

theorem isOpen_evaluation (f : Section E π m) {W : Set ℂ} (h : IsOpen W) :
    IsOpen {p : Point E π m | (p.x, 0) ∈ f.domain ∧ p.value f ∈ W} :=
  TopologicalSpace.GenerateOpen.basic _ (.inr ⟨f, W, h, rfl⟩)

instance [T2Space X] : T2Space (Point E π m) where
  t2 p q hpq := by
    by_cases hx : p.x = q.x
    · have hv : p.value ≠ q.value := fun e ↦ hpq (Point.ext hx e)
      obtain ⟨f, hf⟩ := Function.ne_iff.mp hv
      have hdom : (p.x, (0 : ℂ)) ∈ f.domain := by
        by_contra h
        exact hf ((p.off f h).trans (q.off f (hx ▸ h)).symm)
      obtain ⟨U, V, hU, hV, hu, hv', hd⟩ := t2_separation hf
      exact ⟨_, _, isOpen_evaluation f hU, isOpen_evaluation f hV, ⟨hdom, hu⟩,
        ⟨hx ▸ hdom, hv'⟩, disjoint_left.mpr fun _ a b ↦ disjoint_left.mp hd a.2 b.2⟩
    · obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation hx
      exact ⟨_, _, hU.preimage continuous_projection, hV.preimage continuous_projection,
        hu, hv, hd.preimage _⟩

/-- Local analytic equations upstairs, restricted to the central fiber. -/
def upstairsAnalytic (D : Set (Point E π m)) : Prop :=
  IsClosed D ∧ ∀ p ∈ D, ∃ V : Set (Point E π m), IsOpen V ∧ p ∈ V ∧
    ∃ (r : ℕ) (f : Fin r → Section E π m), ∀ q ∈ V,
      (∀ i, (q.x, 0) ∈ (f i).domain) ∧ (q ∈ D ↔ ∀ i, q.value (f i) = 0)

variable (E π)

abbrev Z := Point E π (degree E π)

def irrZ : Set (Set (Z E π)) := components upstairsAnalytic

def count : ℕ := (irrZ E π).ncard

/-- Well-definedness obligations are separate proof goals. This statement
excludes every default value from infinite products, empty infima or infinite counts. -/
def countWellDefined : Prop :=
  (components (analytic E π)).Finite ∧
  (∀ D ∈ components (analytic E π), ∃! d, localPower E π D d) ∧
  (irrZ E π).Finite ∧ (irrZ E π).Nonempty

end Central
end SmallEigenvalues
