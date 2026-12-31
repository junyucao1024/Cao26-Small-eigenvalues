module

public import SmallEigenvalues.Central.Decomposition
public import Hironaka.Manifold.IdealSheaf.Basic
import Hironaka.Manifold.IdealSheaf.Order
import Hironaka.Manifold.Germ.StalkMap
import Hironaka.Manifold.Germ.StalkNoetherian
import Hironaka.Manifold.BlowUp.Transform.StrictSubspaceClosure
import Hironaka.AnalyticSpace.Noether.Saturation

/-!
# Analytic closure of a difference of supports

Saturate the first ideal sheaf by the second. Local finite generation
is the one from Hironaka. Rückert's Nullstellensatz characterizes the
points at which the resulting stalk is the whole ring. This will separate
components of distinct multiplicity by analytic subsets.
-/

public section
noncomputable section

open Set Manifold TopologicalSpace
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type u} [TopologicalSpace X] [ChartedSpace E X] {n : ℕ}
    {π : X → ℂ} (J I : IdealSheaf (structureSheaf ℂ E X))

theorem support_analytic (hs : J.support ⊆ π ⁻¹' {0}) : analytic E π J.support := by
  refine ⟨hs, J.isClosed_support, fun x _ => ?_⟩
  obtain ⟨U, hx, k, f, _, hf⟩ := J.exists_generators x
  refine ⟨U, U.isOpen, hx, k, fun i => extendSection ℂ E (f i),
    fun i => contMDiffOn_extendSection (f i), fun y hy => ?_⟩
  rw [J.mem_support_iff_forall_eq_zero hf hy]
  exact forall_congr' fun i => by simp only [extendSection_of_mem ℂ E _ hy]

section

variable {R : Type*} [CommRing R]

private def saturate (A B : Ideal R) : Ideal R :=
  ⨆ k : ℕ, Submodule.colon A (SetLike.coe (B ^ k))

private theorem sat_top (A B : Ideal R) [IsNoetherianRing R] (h : B ≤ A.radical) :
    saturate A B = ⊤ := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical h
    (IsNoetherian.noetherian _)
  apply (Ideal.eq_top_iff_one _).mpr
  unfold saturate
  refine Submodule.mem_iSup_of_mem k (Submodule.mem_colon.mpr fun p hp => ?_)
  rw [one_smul]
  exact hk hp

private theorem sat_le (A B : Ideal R) (h : B = ⊤) : saturate A B ≤ A := by
  subst B
  refine iSup_le fun k z hz => ?_
  have ho : (1 : R) ∈ (⊤ : Ideal R) ^ k := by
    rw [Ideal.top_pow]; exact Submodule.mem_top
  simpa only [smul_eq_mul, mul_one] using Submodule.mem_colon.mp hz _ ho

end

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    (L : E ≃L[ℂ] (Fin n → ℂ))

include L

private theorem sat_generators :
    IdealSheaf.HasLocalGenerators (𝒪 := structureSheaf ℂ E X)
      (fun x => saturate (J.stalkIdeal x) (I.stalkIdeal x)) :=
  AnalyticSpace.saturation_hasLocalGenerators
    (AnalyticSpace.toSpace L ({ carrier := X } : AnalyticManifold.{u} ℂ E)) J I

theorem closure_sdiff_support :
    ∃ S : IdealSheaf (structureSheaf ℂ E X),
      S.support = closure (J.support \ I.support) := by
  let : FiniteDimensional ℂ E := L.symm.toLinearEquiv.finiteDimensional
  let F := fun x => saturate (J.stalkIdeal x) (I.stalkIdeal x)
  have hF := sat_generators J I L
  let S := IdealSheaf.ofStalks (structureSheaf ℂ E X) F hF
  have hS (x) : S.stalkIdeal x = F x := IdealSheaf.stalkIdeal_ofStalks F hF x
  refine ⟨S, Set.Subset.antisymm ?_ (closure_minimal ?_ S.isClosed_support)⟩
  · intro x hx
    by_contra hn
    obtain ⟨U, ho, hu, he⟩ : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ (J.support \ I.support) = ∅ := by
      rw [mem_closure_iff] at hn
      push Not at hn
      exact hn
    have hsub : ∀ y ∈ (⟨U, ho⟩ : Opens X), y ∈ J.support → y ∈ I.support := by
      intro y hy hj
      by_contra hi
      exact Set.eq_empty_iff_forall_notMem.mp he y ⟨hy, hj, hi⟩
    have hr : I.stalkIdeal x ≤ (J.stalkIdeal x).radical := fun _ hf =>
      mem_radical_stalkIdeal_of_cosupport_subset L J I hu hsub hf
    exact hx ((hS x).trans (sat_top _ _ hr))
  · rintro x ⟨hx, hn⟩
    have ht : I.stalkIdeal x = ⊤ := not_ne_iff.mp hn
    have hle : S.stalkIdeal x ≤ J.stalkIdeal x := (hS x).le.trans (sat_le _ _ ht)
    exact fun ht' => hx (top_unique (ht'.ge.trans hle))

theorem analytic_closure_sdiff_support (h : J.support ⊆ π ⁻¹' {0}) :
    analytic E π (closure (J.support \ I.support)) := by
  obtain ⟨S, he⟩ := closure_sdiff_support J I L
  have hs : S.support ⊆ J.support := he.le.trans
    (closure_minimal sdiff_subset J.isClosed_support)
  rw [← he]
  exact support_analytic S (hs.trans h)

end SmallEigenvalues.Central
