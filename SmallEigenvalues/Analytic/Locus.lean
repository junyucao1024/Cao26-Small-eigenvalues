module

public import SmallEigenvalues.Analytic.Equations
import Mathlib.Tactic

/-!
# Finite local systems of equations

Use the same elementary set operations on holomorphic functions on a
manifold and on the evaluations of bounded sections on a normalization.
-/

public section

open Set Filter
open scoped Topology

namespace SmallEigenvalues.Analytic

variable {X S : Type*} [TopologicalSpace X]

/-- Sections defined near a point and their scalar values there. -/
structure EquationsIn (X S : Type*) where
  defined : X → S → Prop
  value : X → S → ℂ
  one : S
  one_spec : ∀ x, defined x one ∧ value x one = 1
  mul : S → S → S
  mul_spec : ∀ x s t, defined x s → defined x t →
    defined x (mul s t) ∧ value x (mul s t) = value x s * value x t

namespace EquationsIn

variable (A : EquationsIn X S) {D D' : Set X} {x : X}

@[expose] def Locus (D : Set X) (x : X) : Prop :=
  ∃ n : ℕ, ∃ f : Fin n → S, ∀ᶠ y in 𝓝 x,
    (∀ i, A.defined y (f i)) ∧ (y ∈ D ↔ ∀ i, A.value y (f i) = 0)

theorem of_finite {ι : Type} [Finite ι] (f : ι → S)
    (h : ∀ᶠ y in 𝓝 x, (∀ i, A.defined y (f i)) ∧
      (y ∈ D ↔ ∀ i, A.value y (f i) = 0)) : A.Locus D x := by
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, f ∘ e, ?_⟩
  filter_upwards [h] with y hy
  exact ⟨fun i => hy.1 (e i), hy.2.trans (e.surjective.forall (p := fun j => A.value y (f j) = 0))⟩

theorem outside (h : Dᶜ ∈ 𝓝 x) : A.Locus D x := by
  refine ⟨1, fun _ => A.one, ?_⟩
  filter_upwards [h] with y hy
  exact ⟨fun _ => (A.one_spec y).1,
    iff_of_false hy (fun h => one_ne_zero ((A.one_spec y).2.symm.trans (h 0)))⟩

theorem univ (x : X) : A.Locus univ x :=
  ⟨0, Fin.elim0, .of_forall fun _ => ⟨fun i => i.elim0, iff_of_true trivial fun i => i.elim0⟩⟩

variable {A}

theorem Locus.inter (hd : A.Locus D x) (hd' : A.Locus D' x) : A.Locus (D ∩ D') x := by
  obtain ⟨n, f, hf⟩ := hd
  obtain ⟨m, g, hg⟩ := hd'
  refine A.of_finite (Sum.elim f g) ?_
  filter_upwards [hf, hg] with y hy hy'
  simpa only [Sum.forall, Sum.elim_inl, Sum.elim_inr, mem_inter_iff, hy.2, hy'.2,
    iff_self, and_true] using And.intro hy.1 hy'.1

theorem Locus.union (hd : A.Locus D x) (hd' : A.Locus D' x) : A.Locus (D ∪ D') x := by
  obtain ⟨n, f, hf⟩ := hd
  obtain ⟨m, g, hg⟩ := hd'
  refine A.of_finite (fun p : Fin n × Fin m => A.mul (f p.1) (g p.2)) ?_
  filter_upwards [hf, hg] with y hy hy'
  have h (i j) := A.mul_spec y (f i) (g j) (hy.1 i) (hy'.1 j)
  refine ⟨fun p => (h _ _).1, ?_⟩
  rw [mem_union, hy.2, hy'.2]
  constructor
  · rintro (he | he) ⟨i, j⟩
    · exact (h i j).2.trans (by rw [he, zero_mul])
    · exact (h i j).2.trans (by rw [he, mul_zero])
  · intro he
    by_cases hh : ∀ i, A.value y (f i) = 0
    · exact .inl hh
    obtain ⟨i, hi⟩ := not_forall.mp hh
    exact .inr fun j => (mul_eq_zero.mp ((h i j).2.symm.trans (he (i,j)))).resolve_left hi

end EquationsIn
end SmallEigenvalues.Analytic
