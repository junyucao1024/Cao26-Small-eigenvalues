module

public import SmallEigenvalues.Normalization.Selector
import Mathlib.Tactic

/-!
# Common equations over a finite fibre

First extend the system given at a single branch by zero near each
of the other branches. Then take all these systems together. Compactness
makes the resulting equations valid over a neighbourhood downstairs.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

open Rotation

variable {A : Set (Point E π m)} [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E]
    (hm : 0 < m) (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π)

namespace upstairsAnalytic

include hm hπ in
theorem branch (ha : upstairsAnalytic A) (p : Point E π m) :
    ∃ S : Finset (Section E π m), ∀ q : Point E π m, q.x = p.x →
      ∀ᶠ y in 𝓝 q, (∀ s ∈ S, Section.Defined s y) ∧
        ((∀ s ∈ S, y.value s = 0) ↔ (q = p → y ∈ A)) := by
  classical
  obtain ⟨k, f, hf⟩ := (upstairsAnalytic_iff.mp ha).2 p
  obtain ⟨t, ht⟩ := p.indicator hm hπ
  let g := fun i => Section.pair (fun z => z.1 * z.2) (by fun_prop) t (f i)
  refine ⟨Finset.univ.image g, fun q hq => ?_⟩
  have hd : ∀ᶠ y in 𝓝 q, ∀ i, (f i).Defined y := by
    apply eventually_all.mpr
    intro i
    have h : (f i).Defined p := hf.self_of_nhds.1 i
    exact (f i).isOpen_defined.eventually_mem (h.of_eq hq.symm)
  have he : ∀ᶠ y in 𝓝 q, q = p → (y ∈ A ↔ ∀ i, y.value (f i) = 0) := by
    by_cases h : q = p
    · subst q; exact hf.mono fun _ h' _ => h'.2
    exact .of_forall fun _ h' => (h h').elim
  filter_upwards [ht q hq, hd, he] with y hy hy' h
  have hval (i) : y.value (g i) = (if q = p then 1 else 0) * y.value (f i) := by
    unfold g
    rw [Section.eval_pair _ _ hy.1 (hy' i), hy.2]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨hy.1, hy' i⟩
  · intro h0 heq
    apply (h heq).mpr
    intro i
    have hv := h0 _ (Finset.mem_image_of_mem g (Finset.mem_univ i))
    rwa [hval, ite_eq_left heq, one_mul] at hv
  intro h' s hs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  rw [hval]
  split
  next e => rw [(h e).mp (h' e) i, mul_zero]
  next => rw [zero_mul]

include hm hπ in
theorem system (ha : upstairsAnalytic A) (p : Point E π m) :
    ∃ S : Finset (Section E π m), ∀ q : Point E π m, q.x = p.x →
      ∀ᶠ y in 𝓝 q, (∀ s ∈ S, Section.Defined s y) ∧
        (y ∈ A ↔ ∀ s ∈ S, y.value s = 0) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let := Fintype.ofFinite (rootsOfUnity m ℂ)
  choose S hS using fun ζ : rootsOfUnity m ℂ => ha.branch hm hπ (pointMap ζ p)
  refine ⟨Finset.univ.biUnion S, fun q hq => ?_⟩
  obtain ⟨ζ, hζ⟩ := transitive hm hπ hq
  filter_upwards [eventually_all.mpr fun η => hS η q hq] with y hy
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨η, _, h⟩ := Finset.mem_biUnion.mp hs
    exact (hy η).1 s h
  · intro h s hs
    obtain ⟨η, _, h'⟩ := Finset.mem_biUnion.mp hs
    exact (hy η).2.mpr (fun _ => h) s h'
  intro h
  exact (hy ζ).2.mp (fun s hs => h s
    (Finset.mem_biUnion.mpr ⟨ζ, Finset.mem_univ _, hs⟩)) hζ.symm

end upstairsAnalytic

omit [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E] in
theorem Point.uniform [T2Space X] (hk : IsCompact (univ : Set (Point E π m)))
    {p : Point E π m} {P : Point E π m → Prop} (h : ∀ q, q.x = p.x → ∀ᶠ y in 𝓝 q, P y) :
    ∀ᶠ x in 𝓝 p.x, ∀ y : Point E π m, y.x = x → P y := by
  let U := interior {q | P q}
  have hc := ((hk.of_isClosed_subset (isOpen_interior (s := {q | P q})).isClosed_compl
    (subset_univ _)).image continuous_projection).isClosed
  have hn : p.x ∉ Point.x '' Uᶜ := by
    rintro ⟨q, hq, he⟩
    exact hq (mem_interior_iff_mem_nhds.mpr (h q he))
  filter_upwards [hc.isOpen_compl.eventually_mem hn] with x hx y hy
  exact interior_subset (s := {q | P q}) (Classical.byContradiction fun h' =>
    hx ⟨y, h', hy⟩)

end SmallEigenvalues.Central
