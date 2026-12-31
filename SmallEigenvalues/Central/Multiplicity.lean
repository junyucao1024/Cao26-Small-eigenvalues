module

public import SmallEigenvalues.Central.LocalPower
public import SmallEigenvalues.Central.Stalk
import UniformSkoda.Reduction.Principal

/-!
# The exponent of a component is well defined

For the principal analytic ideal J of the parameter, the order at a
point of a power chart is at least the exponent, with equality at the
transverse centre. Both the high-order locus and the closure of the
remaining part of the divisor are analytic. The second set misses that
centre. Irreducibility therefore puts the entire component in the first.
-/

public section
noncomputable section

open Set Filter Manifold TopologicalSpace IsLocalRing
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues

open Central SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {n d e : ℕ} {A : Set X} {π : X → ℂ}
    {J : IdealSheaf (structureSheaf ℂ E X)}

namespace Central

/-- The support and the generators of the ideal of the divisor. -/
def Principal (π : X → ℂ) (J : IdealSheaf (structureSheaf ℂ E X)) : Prop :=
  J.support = π ⁻¹' {0} ∧ ∀ x : X, ∃ s : (structureSheaf ℂ E X).presheaf.stalk x,
    J.stalkIdeal x = Ideal.span {s} ∧ stalkToGerm 𝓘(ℂ, E) ω X x s = (π : (𝓝 x).Germ ℂ)

theorem Principal.order_patch (h : Principal π J) (L : E ≃L[ℂ] (Fin n → ℂ))
    (hd : localPower E π A d) :
    ∃ x ∈ A, J.ord x = d ∧ ∀ᶠ y in 𝓝 x, y ∈ J.support → (d : ℕ∞) ≤ J.ord y := by
  obtain ⟨_, x, hx, U, ho, hu, g, hg, hr, he⟩ := hd
  let V : Opens X := ⟨U, ho⟩
  have hv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω g V := hg
  have ho' (y : X) (hy : y ∈ V) : J.ord y = (d : ℕ∞) *
      ordElem ((structureSheaf ℂ E X).presheaf.germ V y hy (sectionOfContMDiffOn g V hv)) := by
    obtain ⟨s, hs, hs'⟩ := h.2 y
    apply power_ideal_order L hy hv hs
    rw [hs']
    apply (Germ.coe_eq (f := π) (g := g ^ d)).mpr
    exact eventually_of_mem (ho.mem_nhds hy) fun z hz => (he z hz).1
  refine ⟨x, hx, ?_, ?_⟩
  · rw [ho' x hu, regular_order_one L hu hv ((he x hu).2.mp hx)
      (TauCeti.isRegularPoint_iff.mpr hr), mul_one]
  · filter_upwards [ho.eventually_mem hu] with y hy hy'
    have hne : J.ord y ≠ 0 := fun h0 => (J.ord_eq_zero_iff.mp h0) hy'
    rw [ho' y hy] at hne ⊢
    exact le_mul_of_one_le_right' (Order.one_le_iff_ne_zero.mpr
      fun hz => hne (by rw [hz, mul_zero]))

end Central

namespace Degeneration

variable [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)

theorem exists_principal : ∃ J, Principal D.π (E := E) J :=
  UniformSkoda.Reduction.exists_function_ideal (M := { carrier := X }) D.holomorphic

theorem order_component (h : Principal D.π J) (ha : A ∈ components (analytic E D.π))
    (hd : localPower E D.π A d) : ∀ x ∈ A, (d : ℕ∞) ≤ J.ord x := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let I := J.iteratedDeriv (d - 1)
  have hi (y : X) : y ∈ I.support ↔ (d : ℕ∞) ≤ J.ord y := by
    unfold I
    rw [J.support_iteratedDeriv hd.1]
    rfl
  have hs : I.support ⊆ D.π ⁻¹' {0} := by
    rw [← h.1]
    intro y hy
    by_contra hy'
    have hpos : 0 < (d : ℕ∞) := Nat.cast_pos.mpr hd.1
    exact (hpos.trans_le ((hi y).mp hy)).ne' (J.ord_eq_zero_iff.mpr hy')
  have hir := (mem_components_iff.mp ha).1
  have hsub : A ⊆ I.support ∪ closure (J.support \ I.support) := by
    intro y hy
    by_cases hm : y ∈ I.support
    · exact Or.inl hm
    exact Or.inr (subset_closure ⟨h.1.symm ▸ hir.1.1 hy, hm⟩)
  rcases D.noetherian.subset_union hir (support_analytic I hs)
    (analytic_closure_sdiff_support J I D.coordinates h.1.le) hsub with hA | hA
  · exact fun y hy => (hi y).mp (hA hy)
  obtain ⟨x, hx, _, hne⟩ := h.order_patch D.coordinates hd
  have hn : x ∉ closure (J.support \ I.support) := by
    rw [mem_closure_iff_frequently]
    exact fun hf => hf (hne.mono fun y hy hm => hm.2 ((hi y).mpr (hy hm.1)))
  exact (hn (hA hx)).elim

theorem localPower_eq (ha : A ∈ components (analytic E D.π))
    (hd : localPower E D.π A d) (he : localPower E D.π A e) : d = e := by
  obtain ⟨J, h⟩ := D.exists_principal
  have hle {r t : ℕ} (hr : localPower E D.π A r) (ht : localPower E D.π A t) : r ≤ t := by
    obtain ⟨x, hx, hxt, _⟩ := h.order_patch D.coordinates ht
    exact ENat.natCast_le_natCast.mp ((D.order_component h ha hr x hx).trans_eq hxt)
  exact le_antisymm (hle hd he) (hle he hd)

theorem unique_localPower (ha : A ∈ components (analytic E D.π)) :
    ∃! d, localPower E D.π A d := by
  obtain ⟨d, hd⟩ := D.exists_localPower ha
  exact ⟨d, hd, fun _ he => D.localPower_eq ha he hd⟩

omit [T2Space X] [SecondCountableTopology X] in
theorem multiplicity_spec (ha : A ∈ components (analytic E D.π)) :
    localPower E D.π A (multiplicity E D.π A) :=
  Nat.sInf_mem (s := {d | localPower E D.π A d}) (D.exists_localPower ha)

omit [T2Space X] [SecondCountableTopology X] in
theorem degree_pos : 0 < degree E D.π := by
  rw [degree, finprod_mem_eq_finite_toFinset_prod _ D.finite_components]
  exact Finset.prod_pos fun A ha => (D.multiplicity_spec (D.finite_components.mem_toFinset.mp ha)).1

end Degeneration
end SmallEigenvalues
