module

public import SmallEigenvalues.Normalization.Image

/-!
# Comparing the central component counts

The image of every irreducible component is an irreducible component
of the original fibre. Two components have the same image precisely
when they differ by a deck rotation. This proves in particular the
statements on reduced and reducible fibres in the introduction.
-/

public section
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Central SmallEigenvalues.Analytic Central.Rotation

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

theorem Central.Rotation.component (ζ : rootsOfUnity m ℂ) {A : Set (Point E π m)}
    (ha : A ∈ components upstairsAnalytic) :
    pointMap ζ ⁻¹' A ∈ components upstairsAnalytic := by
  have h := mem_components_iff.mp ha
  refine mem_components_iff.mpr ⟨irred ζ h.1, fun B hb hs => ?_⟩
  have h' := preimage_mono (f := pointMap ζ⁻¹) hs
  have hc : pointMap ζ⁻¹ ⁻¹' (pointMap ζ ⁻¹' A) = A := by
    simpa only [inv_inv] using preimage_cancel ζ⁻¹ A
  rw [hc] at h'
  have he := h.2 _ (irred ζ⁻¹ hb) h'
  rw [← he, preimage_cancel]

variable [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ} [T2Space X]

namespace Resolved

variable [TopologicalSpace Y] {D : Degeneration E X n} (R : Resolved D Y) (hm : 0 < m)
    {A A' : Set (Point E D.π m)}

include R hm

/-- Every component of the original central fibre is dominated by some
component of the graph, and that component maps onto it. -/
theorem component_above {B : Set X} (hb : B ∈ components (Central.analytic E D.π)) :
    ∃ A ∈ components (upstairsAnalytic (E := E) (π := D.π) (m := m)), Point.x '' A = B := by
  let := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let C := components (upstairsAnalytic (E := E) (π := D.π) (m := m))
  let L := fun A : Set (Point E D.π m) => Point.x '' A
  have h := mem_components_iff.mp hb
  have H := R.graph_noetherian hm
  have hs : B ⊆ ⋃₀ (L '' C) := by
    intro x hx
    obtain ⟨p, rfl⟩ := (R.projection_range hm).symm.subset (h.1.1.1 hx)
    obtain ⟨A, ha, hp⟩ := mem_sUnion.mp (H.cover.symm ▸ (mem_univ p))
    exact mem_sUnion.mpr ⟨_, mem_image_of_mem L ha, mem_image_of_mem _ hp⟩
  have hc : ∀ U ∈ L '' C, Central.analytic E D.π U := by
    rintro _ ⟨U, hu, rfl⟩
    exact (mem_components_iff.mp hu).1.1.image hm D.holomorphic
      (R.compact_graph hm) (R.projection_range hm)
  obtain ⟨_, ⟨A, ha, rfl⟩, hs'⟩ :=
    D.noetherian.subset_sUnion h.1 (H.finite.image L) hc hs
  obtain ⟨B', hb', he⟩ := R.lies_over hm (mem_components_iff.mp ha).1
  have he' := h.2 _ (mem_components_iff.mp hb').1 (hs'.trans he)
  exact ⟨A, ha, Set.Subset.antisymm (he.trans he'.subset) hs'⟩

/-- A comparison of images already determines a component up to rotation. -/
theorem rotation_of_subset (ha : A ∈ components upstairsAnalytic)
    (ha' : A' ∈ components upstairsAnalytic) (hs : Point.x '' A ⊆ Point.x '' A') :
    ∃ ζ : rootsOfUnity m ℂ, pointMap ζ ⁻¹' A' = A := by
  let : NeZero m := ⟨hm.ne'⟩
  let := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let V := fun ζ : rootsOfUnity m ℂ => pointMap ζ ⁻¹' A'
  have h : A ⊆ ⋃₀ range V := by
    intro p hp
    obtain ⟨q, hq, he⟩ := hs (mem_image_of_mem _ hp)
    obtain ⟨ζ, hζ⟩ := Rotation.transitive hm D.holomorphic he
    exact mem_sUnion.mpr ⟨V ζ, mem_range_self _, show pointMap ζ p ∈ A' by rwa [hζ]⟩
  have ha'' := mem_components_iff.mp ha'
  have hc : ∀ U ∈ range V, upstairsAnalytic U := by
    rintro _ ⟨ζ, rfl⟩
    exact Rotation.preimage ζ ha''.1.1
  have hi := mem_components_iff.mp ha
  obtain ⟨_, ⟨ζ, rfl⟩, hζ⟩ := (R.graph_noetherian hm).subset_sUnion hi.1 (finite_range V) hc h
  exact ⟨ζ, hi.2 _ (irred ζ ha''.1) hζ⟩

theorem component_image (ha : A ∈ components upstairsAnalytic) :
    Point.x '' A ∈ components (Central.analytic E D.π) := by
  obtain ⟨B, hb, hs⟩ := R.lies_over hm (mem_components_iff.mp ha).1
  obtain ⟨A', ha', he⟩ := R.component_above hm hb
  obtain ⟨ζ, hζ⟩ := R.rotation_of_subset hm ha ha' (hs.trans he.symm.subset)
  have h : B ⊆ Point.x '' A := by
    rw [← he, ← hζ]
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨pointMap ζ⁻¹ p, ?_, rfl⟩
    rwa [mem_preimage, pointMap_mul, mul_inv_cancel, pointMap_one]
  rwa [Set.Subset.antisymm hs h]

theorem component_count :
    let a := (components (Central.analytic E D.π)).ncard
    let b := (components (upstairsAnalytic (E := E) (π := D.π) (m := m))).ncard
    a ≤ b ∧ b ≤ m * a := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let B := components (Central.analytic E D.π)
  let A := components (upstairsAnalytic (E := E) (π := D.π) (m := m))
  let := D.finite_components.to_subtype
  let := (R.graph_noetherian hm).finite.to_subtype
  choose U hU he using fun b : ↥B => R.component_above hm b.property
  let g : ↥B → ↥A := fun b => ⟨U b, hU b⟩
  have hg : Function.Injective g := by
    intro a b h
    have h' : U a = U b := congrArg Subtype.val h
    exact Subtype.ext ((he a).symm.trans (by rw [h', he]))
  let f : rootsOfUnity m ℂ × ↥B → ↥A :=
    fun z => ⟨pointMap z.1 ⁻¹' U z.2, component z.1 (hU z.2)⟩
  have hf : Function.Surjective f := by
    intro a
    let b : ↥B := ⟨_, R.component_image hm a.property⟩
    obtain ⟨ζ, hζ⟩ := R.rotation_of_subset hm a.property (hU b) (he b).symm.subset
    exact ⟨(ζ, b), Subtype.ext hζ⟩
  have hl := Nat.card_le_card_of_injective g hg
  have hu := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod, Complex.card_rootsOfUnity] at hu
  exact ⟨hl, hu⟩

end Resolved

variable [SecondCountableTopology X] (D : Degeneration E X n)

/-- No component is lost by the power base change and normalization. -/
theorem normalization_comparison :
    let a := (components (Central.analytic E D.π)).ncard
    a ≤ Central.count E D.π ∧ Central.count E D.π ≤ Central.degree E D.π * a := by
  obtain ⟨Y, _, _, R, _⟩ := D.resolve
  exact R.component_count D.degree_pos

/-- In the reduced case the normalized count is just the number of
irreducible components of the original central fibre. -/
theorem normalization_reduced
    (h : ∀ A ∈ components (Central.analytic E D.π), Central.multiplicity E D.π A = 1) :
    Central.count E D.π = (components (Central.analytic E D.π)).ncard := by
  have hd : Central.degree E D.π = 1 := by
    rw [Central.degree, finprod_mem_eq_finite_toFinset_prod _ D.finite_components]
    exact Finset.prod_eq_one fun A ha => h A (D.finite_components.mem_toFinset.mp ha)
  obtain ⟨hl, hu⟩ := normalization_comparison D
  rw [hd, one_mul] at hu
  exact hu.antisymm hl

end SmallEigenvalues
