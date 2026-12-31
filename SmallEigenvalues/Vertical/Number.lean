module

public import SmallEigenvalues.Central.Vertical
import Hironaka.Analytic.Weierstrass.FunctionLevel
import Hironaka.Analytic.Germ.CoordDiv
import Hironaka.Analytic.Rueckert.EvalTools
import Mathlib.Tactic

/-!
# Uniform finiteness in vertical discs

Use the function-level Weierstrass preparation theorem from Hironaka
in coordinates with the distinguished variable first. We only count
distinct roots here.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Vertical

open Central

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F G : A × ℂ → ℂ} {x z : A} {a b v : ℂ} {n k d : ℕ} {R r C : ℝ}

open Polynomial in
private theorem finite_polynomial (c : Fin d → ℂ) :
    ∃ S : Finset ℂ, S.card ≤ d ∧
      ∀ v : ℂ, v ^ d + (∑ j : Fin d, c j * v ^ (d - 1 - (j : ℕ))) = 0 → v ∈ S := by
  classical
    let p := ∑ j : Fin d, Polynomial.C (c j.rev) * X ^ (j : ℕ)
    have h : p.degree < d := degree_sum_fin_lt _
    let P := X ^ d + p
    have hm : P.Monic := monic_X_pow_add h
    have hd : P.natDegree = d := by
      have hh : p.degree < (X ^ d : ℂ[X]).degree := by rwa [degree_X_pow]
      exact natDegree_eq_of_degree_eq_some
        ((degree_add_eq_left_of_degree_lt hh).trans (degree_X_pow _))
    refine ⟨P.roots.toFinset, (Multiset.toFinset_card_le _).trans
      (P.card_roots'.trans_eq hd), fun v hv => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot.def]
    simp only [P, p, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [← Equiv.sum_comp Fin.revPerm]
    simpa only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1] using hv

private def pack (L : A ≃L[ℂ] (Fin n → ℂ)) (p : A × ℂ) : Fin (n + 1) → ℂ :=
  Fin.cons p.2 (L p.1)

private theorem pack_continuous (L : A ≃L[ℂ] (Fin n → ℂ)) : Continuous (pack L) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simpa only [pack, Fin.cons_zero] using (continuous_snd : Continuous (@Prod.snd A ℂ))
  | succ i =>
    simp only [pack, Fin.cons_succ]
    exact (continuous_apply i).comp (L.continuous.comp continuous_fst)

/-- A common bound on the number of roots in a fixed neighbourhood for
all nearby specializations. The bound may depend on the direction. -/
theorem uniform_number (L : A ≃L[ℂ] (Fin n → ℂ)) (ha : AnalyticAt ℂ F 0)
    (hn : ¬∀ᶠ w in 𝓝 (0 : ℂ), F (0, w) = 0) :
    ∃ d : ℕ, ∃ U ∈ 𝓝 (0 : A × ℂ), ∀ z : A, ∃ S : Finset ℂ, S.card ≤ d ∧
      ∀ v : ℂ, (z, v) ∈ U → F (z, v) = 0 → v ∈ S := by
  let T : (Fin (n + 1) → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  let J := (L.symm.toContinuousLinearMap.comp T).prod (ContinuousLinearMap.proj 0)
  have hj (t : ℂ) : J (Pi.single 0 t) = (0, t) := by
    have he : T (Pi.single 0 t) = 0 := by
      ext i
      change (Pi.single 0 t : Fin (n + 1) → ℂ) i.succ = 0
      simp
    change (L.symm (T _), (Pi.single 0 t : Fin (n + 1) → ℂ) 0) = _
    rw [he, map_zero, Pi.single_eq_same]
  have hw (p : A × ℂ) : J (pack L p) = p := by
    have he : T (pack L p) = L p.1 := by
      ext i
      change pack L p i.succ = _
      simp only [pack, Fin.cons_succ]
    change (L.symm (T _), pack L p 0) = _
    rw [he, L.symm_apply_apply]
    rfl
  have hf : AnalyticAt ℂ (F ∘ J) 0 := ha.comp_of_eq (J.analyticAt _) J.map_zero
  have hs : AnalyticAt ℂ (fun v => F (0, v)) 0 := analytic_slice ha
  obtain ⟨d, e, he, he', ht⟩ := hs.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  obtain ⟨ρ, u, c, _, hu, _, _, h⟩ := hf.exists_weierstrass_product_nhd
    (d := d) ⟨e, he, he', by simpa only [Function.comp_apply, hj, sub_zero, smul_eq_mul] using ht⟩
  have hz : pack L 0 = 0 := by
    funext i
    cases i using Fin.cases <;> simp [pack]
  have hU := (Analytic.isOpen_polydisc ρ (K := ℂ)).preimage (pack_continuous L)
  refine ⟨d, _, hU.mem_nhds (show pack L 0 ∈ Analytic.polydisc ℂ ρ by
    rw [hz]; exact Analytic.zero_mem_polydisc _), fun z => ?_⟩
  obtain ⟨S, hS, he⟩ := finite_polynomial (fun i => c i (L z))
  refine ⟨S, hS, fun v hv hv' => he v ?_⟩
  have hg := h (pack L (z, v)) hv
  rw [Function.comp_apply, hw, hv'] at hg
  simpa only [pack, Fin.cons_zero, Fin.tail_cons] using
    (mul_eq_zero.mp hg.symm).resolve_left (hu _ hv)

end SmallEigenvalues.Vertical
