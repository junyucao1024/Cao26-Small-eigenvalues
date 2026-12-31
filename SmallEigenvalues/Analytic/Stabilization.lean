module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.WellFounded
import Mathlib.Tactic

/-!
# Stabilization on compact sets

Local stabilization of a chain on a neighbourhood of each point gives
a common index on a compact set. The same argument works on finitely
many compact parameter sets covering the set under consideration.
-/

public section

open Set Filter
open scoped Topology

namespace SmallEigenvalues.Analytic

variable {X Y : Type*} {u : ℕ → Set X} {K L : Set X}

/-- A uniform stage after which membership stops changing on K. -/
@[expose] def StableOn (u : ℕ → Set X) (K : Set X) : Prop :=
  ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ x ∈ K, x ∈ u i ↔ x ∈ u j

namespace StableOn

theorem empty (u : ℕ → Set X) : StableOn u ∅ :=
  ⟨0, fun _ _ _ _ _ h => h.elim⟩

theorem mono (h : StableOn u L) (hs : K ⊆ L) : StableOn u K :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i hi j hj x hx => hk i hi j hj x (hs hx)⟩

theorem union (h : StableOn u K) (h' : StableOn u L) : StableOn u (K ∪ L) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h'
  refine ⟨max k l, fun i hi j hj x hx => ?_⟩
  rcases hx with hx | hx
  · exact hk i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj) x hx
  · exact hl i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj) x hx

theorem image {f : Y → X} {S : Set Y}
    (h : StableOn (fun i => f ⁻¹' u i) S) : StableOn u (f '' S) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rintro i hi j hj _ ⟨y, hy, rfl⟩
  exact hk i hi j hj y hy

theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set X}
    (h : ∀ i, StableOn u (s i)) : StableOn u (⋃ i, s i) := by
  classical
  have hf (a : Finset ι) : StableOn u (⋃ i ∈ a, s i) := by
    induction a using Finset.induction_on with
    | empty => simpa using empty u
    | @insert i a _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h i).union ih
  let := Fintype.ofFinite ι
  simpa using hf Finset.univ

theorem compact [TopologicalSpace X] (hk : IsCompact K)
    (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, StableOn u V) : StableOn u K :=
  hk.induction_on (empty u) (fun _ _ hs hh => hh.mono hs)
    (fun _ _ hh hh' => hh.union hh') fun x hx => by
      obtain ⟨V, hv, hh⟩ := h x hx
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, hh⟩

theorem of_subset_term (hu : Antitone u) (k : ℕ) (h : StableOn u (K ∩ u k)) :
    StableOn u K := by
  obtain ⟨l, hl⟩ := h
  refine ⟨max k l, fun i hi j hj x hx => ?_⟩
  by_cases h' : x ∈ u k
  · exact hl i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj) x ⟨hx, h'⟩
  · exact iff_of_false (fun a => h' (hu (le_trans (le_max_left _ _) hi) a))
      (fun a => h' (hu (le_trans (le_max_left _ _) hj) a))

theorem eventually_eq (h : StableOn u K) (hs : ∀ i, u i ⊆ K) :
    ∃ k, ∀ i ≥ k, u i = u k := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun i hi => Set.ext fun x =>
    ⟨fun hx => (hk i hi k le_rfl x (hs i hx)).mp hx,
     fun hx => (hk i hi k le_rfl x (hs k hx)).mpr hx⟩⟩

end StableOn
end SmallEigenvalues.Analytic
