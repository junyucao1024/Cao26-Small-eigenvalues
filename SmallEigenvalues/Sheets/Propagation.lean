module

public import SmallEigenvalues.Sheets.Separation
public import SmallEigenvalues.Normalization.Count

/-!
# Propagation from one ordinary sheet per component

A locally constant property of ordinary sheets holds everywhere if it
holds at one such point on each irreducible component of the normalized
central fibre. The number of tests is exactly N_Z.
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

namespace Degeneration

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    (D : Degeneration E X n)

theorem compactZ : CompactSpace (Z E D.π) := by
  obtain ⟨Y, _, _, R, _⟩ := D.resolve
  exact ⟨R.compact_graph D.degree_pos⟩

theorem on_component {A : Set (Z E D.π)} (ha : A ∈ irrZ E D.π)
    {T : Set (Z E D.π)} (ht : ChoiceOn n T) {p q : Z E D.π}
    (hp : p ∈ A) (hp' : p ∈ good E D.π n (degree E D.π)) (hpT : p ∈ T)
    (hq : q ∈ A) (hq' : q ∈ good E D.π n (degree E D.π)) : q ∈ T := by
  let := D.compactZ
  let G := good E D.π n (degree E D.π)
  have h₁ : ChoiceOn n (G ∩ T) := by
    intro y hy
    filter_upwards [good_open.eventually_mem hy, ht y hy] with w hw hw'
    exact and_congr (iff_of_true hw hy) hw'
  have h₂ : ChoiceOn n (G \ T) := by
    intro y hy
    filter_upwards [good_open.eventually_mem hy, ht y hy] with w hw hw'
    exact and_congr (iff_of_true hw hy) (not_congr hw')
  have hc₁ := D.analytic_compl inter_subset_left h₁
  have hc₂ := D.analytic_compl sdiff_subset h₂
  obtain ⟨Y, _, _, R, _⟩ := D.resolve
  have h := (R.graph_noetherian D.degree_pos).subset_union (mem_components_iff.mp ha).1
    hc₁ hc₂ (by intro y _; by_cases h : y ∈ T
                · exact Or.inr fun he => he.2 h
                · exact Or.inl fun he => h he.2)
  exact by_contra fun hn => h.elim (fun h => h hp ⟨hp', hpT⟩) (fun h => h hq ⟨hq', hn⟩)

theorem sheet_samples :
    ∃ a : Fin (count E D.π) → Z E D.π,
      (∀ i, a i ∈ good E D.π n (degree E D.π)) ∧
      ∀ T : Set (Z E D.π), ChoiceOn n T → (∀ i, a i ∈ T) → good E D.π n (degree E D.π) ⊆ T := by
  obtain ⟨Y, _, _, R, _⟩ := D.resolve
  have hx (A : ↥(irrZ E D.π)) :
      ∃ p ∈ A.val, p ∈ good E D.π n (degree E D.π) := by
    obtain ⟨U, _, x, hx, ho, hs⟩ := D.component_patch (R.component_image D.degree_pos A.property)
    have hc : D.π x = 0 := by
      obtain ⟨d, g, hg⟩ := ho
      exact hg.central
    obtain ⟨p, hp, rfl⟩ := hs ⟨hc, hx⟩
    exact ⟨p, hp, ho⟩
  choose a ha ho using hx
  let := D.finite_irrZ.fintype
  let e : ↥(irrZ E D.π) ≃ Fin (count E D.π) := Fintype.equivFinOfCardEq (by
    rw [count, Set.ncard_eq_toFinset_card', Set.toFinset_card])
  refine ⟨a ∘ e.symm, fun i => ho _, fun T ht he q hq => ?_⟩
  obtain ⟨A, hA, hq'⟩ := mem_sUnion.mp ((R.graph_noetherian D.degree_pos).cover.symm.subset
    (mem_univ q))
  let i : ↥(irrZ E D.π) := ⟨A, hA⟩
  have h : a i ∈ T := by simpa only [Function.comp_apply, e.symm_apply_apply] using he (e i)
  exact D.on_component hA ht (ha i) (ho i) h hq' hq

end Degeneration

end SmallEigenvalues
