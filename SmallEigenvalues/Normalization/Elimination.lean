module

public import SmallEigenvalues.Normalization.Section
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Eliminating a finite disjunction of systems of equations

For a finite family of points, the condition that at least one of them
annuls a whole system can be tested by finitely many single equations.
For two functions f and g, try f + k g at more scalars k than points.
Two successful tests at the same point imply that both functions vanish
there. Iterating gives the finite set of equations to which we apply
the product over all rotations.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

namespace Section

private def combine (s t : Section E π m) (k : ℕ) : Section E π m :=
  pair (fun z => z.1 + (k : ℂ) * z.2) (by fun_prop) s t

private theorem combine_eval (s t : Section E π m) (k : ℕ) {p : Point E π m}
    (hs : s.Defined p) (ht : t.Defined p) :
    p.value (combine s t k) = p.value s + (k : ℂ) * p.value t :=
  eval_pair _ _ hs ht

private theorem pair_zero {a b : ℂ} {i j : ℕ} (hne : i ≠ j)
    (hi : a + (i : ℂ) * b = 0) (hj : a + (j : ℂ) * b = 0) :
    a = 0 ∧ b = 0 := by
  have h : ((i : ℂ) - j) * b = 0 := by rw [sub_mul]; linear_combination hi - hj
  have hb := (mul_eq_zero.mp h).resolve_left
    (sub_ne_zero.mpr (show (i : ℂ) ≠ j by exact_mod_cast hne))
  exact ⟨by simpa [hb] using hi, hb⟩

theorem eliminate (G : Type) [Fintype G] (S : Finset (Section E π m)) :
    ∃ T : Finset (Section E π m),
      (∀ p, (∀ s ∈ S, Defined s p) → ∀ t ∈ T, Defined t p) ∧
      ∀ (p : G → Point E π m) (U : Set G), (∀ i, ∀ s ∈ S, Defined s (p i)) →
        ((∀ t ∈ T, ∃ i ∈ U, (p i).value t = 0) ↔
          ∃ i ∈ U, ∀ s ∈ S, (p i).value s = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{const 0}, ?_, fun p U _ => ?_⟩
    · intro p _ t h
      rw [Finset.mem_singleton.mp h]
      trivial
    simp [eval_const]
  | @insert s S _ ih =>
    obtain ⟨T, hd, he⟩ := ih
    let K := Fin (Fintype.card G + 1)
    let W := T ×ˢ (Finset.univ : Finset K)
    let f (a : Section E π m × K) := combine a.1 s a.2.val
    refine ⟨W.image f, ?_, fun p U hp => ?_⟩
    · intro p h t ht
      obtain ⟨⟨u, k⟩, hu, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨hd p (fun _ h' => h _ (Finset.mem_insert_of_mem h')) _
        (Finset.mem_product.mp hu).1, h s (Finset.mem_insert_self _ _)⟩
    have hs (i : G) := hp i s (Finset.mem_insert_self _ _)
    have hS (i : G) : ∀ t ∈ S, Defined t (p i) :=
      fun _ h => hp i _ (Finset.mem_insert_of_mem h)
    have hT (i : G) := hd (p i) (hS i)
    let V := {i ∈ U | (p i).value s = 0}
    constructor
    · intro h
      have h' : ∀ t ∈ T, ∃ i ∈ V, (p i).value t = 0 := by
        intro t ht
        have h'' (k : K) : ∃ i ∈ U, (p i).value t + (k.val : ℂ) * (p i).value s = 0 := by
          obtain ⟨i, hi, h0⟩ := h (f (t, k)) (Finset.mem_image_of_mem _
            (Finset.mem_product.mpr ⟨ht, Finset.mem_univ _⟩))
          exact ⟨i, hi, (combine_eval t s _ (hT i t ht) (hs i)).symm.trans h0⟩
        choose i hi hi' using h''
        obtain ⟨a, b, hab, hab'⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp [K])
        have hb := hi' b
        rw [← hab'] at hb
        obtain ⟨ht', hs'⟩ := pair_zero (fun h => hab (Fin.ext h)) (hi' a) hb
        exact ⟨i a, ⟨hi a, hs'⟩, ht'⟩
      obtain ⟨i, ⟨hi, hi'⟩, h0⟩ := (he p V hS).mp h'
      exact ⟨i, hi, (Finset.forall_mem_insert _ _ _).mpr ⟨hi', h0⟩⟩
    · rintro ⟨i, hi, h⟩
      obtain ⟨hi', hS'⟩ := (Finset.forall_mem_insert _ _ _).mp h
      have h0 := (he p V hS).mpr ⟨i, ⟨hi, hi'⟩, hS'⟩
      intro t ht
      obtain ⟨⟨u, k⟩, hu, rfl⟩ := Finset.mem_image.mp ht
      have hu' := (Finset.mem_product.mp hu).1
      obtain ⟨j, ⟨hj, hj'⟩, hj''⟩ := h0 u hu'
      refine ⟨j, hj, ?_⟩
      change (p j).value (combine u s k.val) = 0
      rw [combine_eval u s k.val (hT j u hu') (hs j), hj'', hj', mul_zero, add_zero]

end Section
end SmallEigenvalues.Central
