module

public import SmallEigenvalues.Central.Multiplicity

/-!
# The local ramification degree divides the global base-change degree

Every ordinary chart contains a smaller nonempty patch in a single
irreducible component. Thus the exponent of its defining parameter
occurs as one of the factors in the product in the introduction.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

private theorem patch_in_finite {Y : Type*} [TopologicalSpace Y] {s : Set (Set Y)}
    (hs : s.Finite) (hc : ∀ A ∈ s, IsClosed A) {K U : Set Y} (hu : IsOpen U)
    (he : (K ∩ U).Nonempty) (hh : K ∩ U ⊆ ⋃₀ s) :
    ∃ A ∈ s, ∃ V ⊆ U, IsOpen V ∧ (K ∩ V).Nonempty ∧ K ∩ V ⊆ A := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing U with
  | empty => simp at hh; exact (he.ne_empty hh).elim
  | @insert A s _ _ ih =>
    by_cases h : K ∩ U ⊆ A
    · exact ⟨A, mem_insert _ _, U, subset_rfl, hu, he, h⟩
    obtain ⟨x, ⟨hx, hx'⟩, hx''⟩ := not_subset.mp h
    have hs' : K ∩ (U \ A) ⊆ ⋃₀ s := by
      rw [sUnion_insert] at hh
      exact fun y hy => (hh ⟨hy.1, hy.2.1⟩).resolve_left hy.2.2
    obtain ⟨B, hb, V, hv, hv', he', hB⟩ := ih (fun B hb => hc B (mem_insert_of_mem _ hb))
      (hu.sdiff (hc _ (mem_insert _ _))) ⟨x, hx, hx', hx''⟩ hs'
    exact ⟨B, mem_insert_of_mem _ hb, V, hv.trans sdiff_subset, hv', he', hB⟩

namespace Degeneration

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    (D : Degeneration E X n)

theorem root_dvd (h : RootAt E D.π n x d g) : d ∣ degree E D.π := by
  obtain ⟨hd, hz, B, hx, he⟩ := h
  have hc : ∀ A ∈ components (Central.analytic E D.π), IsClosed A :=
    fun A ha => (mem_components_iff.mp ha).1.1.2.1
  obtain ⟨A, ha, V, hv, ho, ⟨y, hy, hy'⟩, hs⟩ := patch_in_finite D.finite_components hc
    (K := level D.π 0) B.chart.open_source
    ⟨x, show D.π x = 0 by rw [he _ hx, hz, zero_pow hd.ne'], hx⟩
    (by rw [D.cover_components]; exact inter_subset_left)
  have hr : RootAt E D.π n y d g :=
    ⟨hd, (pow_eq_zero_iff hd.ne').mp ((he _ (hv hy')).symm.trans hy), B, hv hy', he⟩
  have hl : localPower E D.π A d := by
    refine ⟨hd, y, hs ⟨hy, hy'⟩, V, ho, hy', g, ?_, TauCeti.isRegularPoint_iff.mp hr.regular, ?_⟩
    · intro a ha'
      have hm := B.chart.open_source.mem_nhds (hv ha')
      have hf := (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := Space n)).contDiffAt.contMDiffAt.comp a
        (B.forward.contMDiffAt hm)
      exact (hf.congr_of_eventuallyEq (eventually_of_mem hm
        fun b hb => (B.base b hb).symm)).contMDiffWithinAt
    intro a ha'
    refine ⟨he a (hv ha'), fun h => ?_, fun h => hs ⟨?_, ha'⟩⟩
    · exact (pow_eq_zero_iff hd.ne').mp ((he _ (hv ha')).symm.trans
        ((mem_components_iff.mp ha).1.1.1 h))
    · change D.π a = 0
      rw [he _ (hv ha'), h, zero_pow hd.ne']
  rw [D.localPower_eq ha hl (D.multiplicity_spec ha), degree,
    finprod_mem_eq_finite_toFinset_prod _ D.finite_components]
  exact Finset.dvd_prod_of_mem _ (D.finite_components.mem_toFinset.mpr ha)

end Degeneration

end SmallEigenvalues
