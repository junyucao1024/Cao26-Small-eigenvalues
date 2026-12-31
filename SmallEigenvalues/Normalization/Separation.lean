module

public import SmallEigenvalues.Normalization.Section
import Mathlib.Tactic

/-!
# Separating one point from a finite set in a fibre

The joint graph distinguishes two different points over the same centre
by a bounded local section. Subtraction and multiplication suffice to
separate a point from a whole finite orbit.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

theorem Section.Defined.of_eq {p q : Point E π m} {s : Section E π m}
    (hs : s.Defined p) (h : p.x = q.x) : s.Defined q := by
  rwa [Defined, ← h]

namespace Point

variable (p : Point E π m)

private theorem separate_one {q : Point E π m} (hx : q.x = p.x) (hne : p ≠ q) :
    ∃ s : Section E π m, s.Defined p ∧ p.value s ≠ 0 ∧ q.value s = 0 := by
  have hv : p.value ≠ q.value := fun e => hne (Point.ext hx.symm e)
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hv
  have hd : s.Defined p := by
    by_contra h
    exact hs ((p.off s h).trans (q.off s (by rwa [hx])).symm)
  let t : Section E π m := Section.const (q.value s)
  refine ⟨Section.pair (fun z => z.1 - z.2) (by fun_prop) s t, ⟨hd, trivial⟩, ?_, ?_⟩
  · rw [Section.eval_pair _ _ hd (show t.Defined p from trivial), Section.eval_const]
    exact sub_ne_zero.mpr hs
  · rw [Section.eval_pair _ _ (hd.of_eq hx.symm) (show t.Defined q from trivial),
      Section.eval_const]
    exact sub_self _

private theorem separate_many {A : Set (Point E π m)} (ha : A.Finite) (hn : p ∉ A)
    (hx : ∀ q ∈ A, q.x = p.x) :
    ∃ s : Section E π m, s.Defined p ∧ p.value s ≠ 0 ∧ ∀ q ∈ A, q.value s = 0 := by
  induction A, ha using Set.Finite.induction_on with
  | empty =>
    exact ⟨Section.const 1, trivial, by rw [Section.eval_const]; exact one_ne_zero,
      fun _ h => h.elim⟩
  | @insert q A hq _ ih =>
    obtain ⟨s, hs, hsp, hsq⟩ := p.separate_one (hx q (mem_insert _ _))
      (fun e => hn (e.symm ▸ mem_insert q A))
    obtain ⟨t, ht, htp, htA⟩ := ih (fun h => hn (mem_insert_of_mem _ h))
      fun r hr => hx r (mem_insert_of_mem _ hr)
    refine ⟨Section.pair (fun z => z.1 * z.2) (by fun_prop) s t, ⟨hs, ht⟩, ?_, ?_⟩
    · rw [Section.eval_pair _ _ hs ht]
      exact mul_ne_zero hsp htp
    · intro r hr
      rw [Section.eval_pair _ _ (hs.of_eq (hx _ hr).symm) (ht.of_eq (hx _ hr).symm)]
      rcases hr with rfl | h
      · exact mul_eq_zero.mpr (Or.inl hsq)
      exact mul_eq_zero.mpr (Or.inr (htA _ h))

theorem separate {A : Set (Point E π m)} (ha : A.Finite) (hn : p ∉ A)
    (hx : ∀ q ∈ A, q.x = p.x) :
    ∃ s : Section E π m, s.Defined p ∧ p.value s = 0 ∧ ∀ q ∈ A, q.value s ≠ 0 := by
  obtain ⟨s, hs, hp, he⟩ := p.separate_many ha hn hx
  let t : Section E π m := Section.const (p.value s)
  refine ⟨Section.pair (fun z => z.1 - z.2) (by fun_prop) t s, ⟨trivial, hs⟩, ?_, ?_⟩
  · rw [Section.eval_pair _ _ (show t.Defined p from trivial) hs, Section.eval_const]
    exact sub_self _
  · intro q hq
    rw [Section.eval_pair _ _ (show t.Defined q from trivial) (hs.of_eq (hx q hq).symm),
      Section.eval_const, he q hq]
    exact sub_ne_zero.mpr hp

end Point
end SmallEigenvalues.Central
