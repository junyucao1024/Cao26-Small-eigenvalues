module

public import SmallEigenvalues.Analytic.Stabilization
public import SmallEigenvalues.Normalization
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-!
# Finite analytic decompositions

We only use the descending chain condition for closed analytic subsets
of the compact space itself. In particular irreducibility always refers
to analytic subsets, and ordinary open sets are used for local charts.
-/

public section

open Set

namespace SmallEigenvalues.Analytic

variable {X : Type*} {C : Set X → Prop} {K A B D : Set X}

@[expose] def Irred (C : Set X → Prop) (D : Set X) : Prop :=
  C D ∧ D.Nonempty ∧ ∀ A B, C A → C B → D = A ∪ B → D = A ∨ D = B

theorem mem_components_iff : D ∈ components C ↔
    Irred C D ∧ ∀ D', Irred C D' → D ⊆ D' → D' = D := Iff.rfl

/-- Closed analytic sets form a lattice with descending chain condition. -/
structure Noetherian (C : Set X → Prop) (K : Set X) : Prop where
  empty : C ∅
  full : C K
  subset : ∀ ⦃A⦄, C A → A ⊆ K
  union : ∀ ⦃A B⦄, C A → C B → C (A ∪ B)
  inter : ∀ ⦃A B⦄, C A → C B → C (A ∩ B)
  stable : ∀ u : ℕ → Set X, (∀ i, C (u i)) → Antitone u → StableOn u K

namespace Noetherian

variable (H : Noetherian C K)
include H

theorem wf : WellFounded (fun A B : {D // C D} => A.val ⊂ B.val) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨u, hu⟩
  have hm : Antitone (fun i => (u i).val) := antitone_nat_of_succ_le fun i => (hu i).1
  obtain ⟨k, hk⟩ := (H.stable _ (fun i => (u i).property) hm).eventually_eq
    (fun i => H.subset (u i).property)
  exact (hu k).2 (hk (k+1) (Nat.le_succ k)).ge

theorem decompose (h : C D) :
    ∃ S : Set (Set X), S.Finite ∧ (∀ A ∈ S, Irred C A) ∧ D = ⋃₀ S := by
  suffices ∀ d : {D // C D},
      ∃ S : Set (Set X), S.Finite ∧ (∀ A ∈ S, Irred C A) ∧ d.val = ⋃₀ S from
    this ⟨D, h⟩
  intro d
  induction d using H.wf.induction with
  | h d ih =>
    obtain ⟨D, hD⟩ := d
    by_cases hne : D.Nonempty
    · by_cases hir : Irred C D
      · exact ⟨{D}, finite_singleton _, by simpa using hir, by simp⟩
      have hb : ¬∀ A B, C A → C B → D = A ∪ B → D = A ∨ D = B :=
        fun hh => hir ⟨hD, hne, hh⟩
      push Not at hb
      obtain ⟨A, B, ha, hb, he, hna, hnb⟩ := hb
      have hsa : A ⊂ D := ssubset_of_subset_of_ne (he.symm ▸ subset_union_left) hna.symm
      have hsb : B ⊂ D := ssubset_of_subset_of_ne (he.symm ▸ subset_union_right) hnb.symm
      obtain ⟨S, hs, hsi, heS⟩ := ih ⟨A, ha⟩ hsa
      obtain ⟨T, ht, hti, heT⟩ := ih ⟨B, hb⟩ hsb
      exact ⟨S ∪ T, hs.union ht, fun _ hm => hm.elim (hsi _) (hti _),
        by rw [sUnion_union, ← heS, ← heT]; exact he⟩
    · exact ⟨∅, finite_empty, by simp, by simpa using not_nonempty_iff_eq_empty.mp hne⟩

theorem sUnion {S : Set (Set X)} (hs : S.Finite) (hc : ∀ A ∈ S, C A) : C (⋃₀ S) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => simpa using H.empty
  | @insert A S _ _ ih =>
    rw [sUnion_insert]
    exact H.union (hc _ (mem_insert _ _)) (ih fun _ h => hc _ (mem_insert_of_mem _ h))

theorem subset_union (hi : Irred C D) (ha : C A) (hb : C B) (hs : D ⊆ A ∪ B) :
    D ⊆ A ∨ D ⊆ B := by
  have he : D = (D ∩ A) ∪ (D ∩ B) := by
    rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hs]
  exact (hi.2.2 _ _ (H.inter hi.1 ha) (H.inter hi.1 hb) he).imp
    (fun h => h.le.trans inter_subset_right) (fun h => h.le.trans inter_subset_right)

theorem subset_sUnion (hi : Irred C D) {S : Set (Set X)} (hs : S.Finite)
    (hc : ∀ A ∈ S, C A) (hsub : D ⊆ ⋃₀ S) : ∃ A ∈ S, D ⊆ A := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hi.2.1
    exact (by simpa using hsub hx : False).elim
  | @insert A S _ hs ih =>
    have hcs : ∀ B ∈ S, C B := fun _ h => hc _ (mem_insert_of_mem _ h)
    rw [sUnion_insert] at hsub
    rcases H.subset_union hi (hc _ (mem_insert _ _)) (H.sUnion hs hcs) hsub with h | h
    · exact ⟨A, mem_insert _ _, h⟩
    obtain ⟨B, hb, hd⟩ := ih hcs h
    exact ⟨B, mem_insert_of_mem _ hb, hd⟩

theorem finite : (components C).Finite := by
  obtain ⟨S, hs, hi, he⟩ := H.decompose H.full
  apply hs.subset
  intro D hd
  obtain ⟨hD, hm⟩ := mem_components_iff.mp hd
  obtain ⟨A, ha, hsub⟩ := H.subset_sUnion hD hs (fun A ha => (hi A ha).1)
    (he ▸ H.subset hD.1)
  exact (hm A (hi A ha) hsub) ▸ ha

theorem cover : ⋃₀ components C = K := by
  refine Set.Subset.antisymm (sUnion_subset fun D hd => H.subset (mem_components_iff.mp hd).1.1) ?_
  obtain ⟨S, hs, hi, he⟩ := H.decompose H.full
  intro x hx
  obtain ⟨A, ha, hxa⟩ := mem_sUnion.mp (he ▸ hx)
  obtain ⟨B, hab, hb, hm⟩ := hs.exists_le_maximal ha
  refine mem_sUnion.mpr ⟨B, mem_components_iff.mpr ⟨hi B hb, ?_⟩, hab hxa⟩
  intro D hd hbd
  obtain ⟨A', ha', hda⟩ := H.subset_sUnion hd hs (fun A ha => (hi A ha).1)
    (he ▸ H.subset hd.1)
  exact Set.Subset.antisymm (hda.trans (hm ha' (hbd.trans hda))) hbd

theorem nonempty (h : K.Nonempty) : (components C).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨A, ha, _⟩ := mem_sUnion.mp (H.cover.symm ▸ hx)
  exact ⟨A, ha⟩

/-- An ordinary open patch on which a fixed irreducible component is
the only component present. -/
theorem exclusive [TopologicalSpace X] (hc : ∀ A, C A → IsClosed A) (hd : D ∈ components C) :
    ∃ U : Set X, IsOpen U ∧ (K ∩ U).Nonempty ∧ K ∩ U ⊆ D ∧
      ∀ A ∈ components C, (A ∩ U).Nonempty → A = D := by
  let S := components C \ {D}
  have hs : S.Finite := H.finite.sdiff
  have hca : ∀ A ∈ S, C A := fun _ ha => (mem_components_iff.mp ha.1).1.1
  have hn : ¬ D ⊆ ⋃₀ S := by
    intro h
    obtain ⟨A, ha, hda⟩ := H.subset_sUnion (mem_components_iff.mp hd).1 hs hca h
    exact ha.2 ((mem_components_iff.mp hd).2 A (mem_components_iff.mp ha.1).1 hda)
  obtain ⟨x, hx, hn'⟩ := Set.not_subset.mp hn
  have he (A) (ha : A ∈ components C) (h : (A ∩ (⋃₀ S)ᶜ).Nonempty) : A = D := by
    obtain ⟨y, hy, hy'⟩ := h
    by_contra hn
    exact hy' (mem_sUnion.mpr ⟨A, ⟨ha, hn⟩, hy⟩)
  refine ⟨(⋃₀ S)ᶜ, (hc _ (H.sUnion hs hca)).isOpen_compl,
    ⟨x, H.subset (mem_components_iff.mp hd).1.1 hx, hn'⟩, ?_, he⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨A, ha, hay⟩ := mem_sUnion.mp (H.cover.symm ▸ hy)
  exact he A ha ⟨y, hay, hy'⟩ ▸ hay

end Noetherian
end SmallEigenvalues.Analytic
