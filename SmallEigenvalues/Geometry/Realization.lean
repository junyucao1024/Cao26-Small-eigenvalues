module

public import SmallEigenvalues.Geometry.Equation
public import SmallEigenvalues.Fibre.Local

/-!
# Comparing all holomorphic parametrizations of a fibre

A realization is a geometric identification of the level set with a
Kähler manifold. The input concerns charts and local potentials.
No statement about eigenfunctions or integration is assumed.
-/

public section
noncomputable section

open Set Filter ContinuousAlternatingMap
open UniformSkoda.Snc
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {n : ℕ}
    {q : Space n → level π s} {z : Space n}

theorem Param.continuousAt (hq : Param E q z) : ContinuousAt q z :=
  tendsto_subtype_rng.mpr hq.1.continuousAt

/-- A transition with a holomorphic left inverse is nonsingular. -/
theorem Param.injective {p : Space n → level π s} {f : Space n → Space n}
    (hq : Param E q z) (hp : Param E p (f z)) (hf : ContDiffAt ℂ ω f z)
    (he : p ∘ f =ᶠ[𝓝 z] q) : Function.Injective (fderiv ℂ f z) := by
  obtain ⟨r, hr, hl⟩ := hq.2
  have h₁ : ContDiffAt ℂ ω (r ∘ Subtype.val ∘ p) (f z) :=
    (hr.comp_of_eq hp.1 (congrArg Subtype.val he.eq_of_nhds)).contDiffAt
  have h₂ : (r ∘ Subtype.val ∘ p) ∘ f =ᶠ[𝓝 z] id :=
    ((he.fun_comp (r ∘ Subtype.val))).trans hl
  have hd := h₂.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (h₁.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    fderiv_id] at hd
  apply Function.LeftInverse.injective (g := fderiv ℂ (r ∘ Subtype.val ∘ p) (f z))
  intro v
  exact congrArg (fun L => L v) hd

variable [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {F : Set (Frame X)} {g : KahlerForm n M} {e : M ≃ₜ level π s}

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

/-- The chosen local coordinates parametrize the indicated analytic fibre
and the metric is given there by the indicated ambient potentials. -/
structure Realizes (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (F : Set (Frame X)) (e : M ≃ₜ level π s) (g : KahlerForm n M) : Prop where
  cover : ∀ x, ∃ V ∈ F, (e x).val ∈ V.domain
  param : ∀ x, Param E (e ∘ (χ x).symm) (χ x x)
  potential : ∀ x, ∀ V ∈ F, (e x).val ∈ V.domain →
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (V.pot ∘ Subtype.val ∘ e) x ∧
    g x = mddbar n (V.pot ∘ Subtype.val ∘ e) x

namespace Realizes

/-- Write a parametrization in the coordinates of the target chart. -/
@[expose] def reparam (e : M ≃ₜ level π s) (q : Space n → level π s) (z : Space n) :=
  χ (e.symm (q z)) ∘ e.symm ∘ q

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
@[simp] theorem change_self (e : M ≃ₜ level π s) (q : Space n → level π s) (z : Space n) :
    reparam e q z z = χ (e.symm (q z)) (e.symm (q z)) := rfl

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem change_inverse (e : M ≃ₜ level π s) (hq : Param E q z) :
    (χ (e.symm (q z))).symm ∘ reparam e q z =ᶠ[𝓝 z] e.symm ∘ q := by
  have hc : ContinuousAt (e.symm ∘ q) z := e.symm.continuous.continuousAt.comp hq.continuousAt
  filter_upwards [hc.eventually ((isOpen_extChartAt_source _).eventually_mem
    (mem_extChartAt_source (I := 𝓘(ℝ, Space n)) (e.symm (q z))))] with w hw
  exact (χ (e.symm (q z))).left_inv hw

variable (H : Realizes E F e g)

include H

theorem holomorphic (hq : Param E q z) : ContDiffAt ℂ ω (reparam e q z) z := by
  let x := e.symm (q z)
  obtain ⟨r, hr, hl⟩ := (H.param x).2
  have hx : (e ∘ (χ x).symm) (χ x x) = q z := by
    rw [Function.comp_apply, (χ x).left_inv (mem_extChartAt_source x)]
    exact e.apply_symm_apply _
  rw [hx] at hr
  have ha : ContDiffAt ℂ ω (r ∘ Subtype.val ∘ q) z := (hr.comp z hq.1).contDiffAt
  have hc : ContinuousAt (reparam e q z) z :=
    (continuousAt_extChartAt (I := 𝓘(ℝ, Space n)) x).comp_of_eq
      (e.symm.continuous.continuousAt.comp hq.continuousAt) rfl
  apply ha.congr_of_eventuallyEq
  filter_upwards [hc.eventually hl, change_inverse e hq] with w hw hw'
  change r (e ((χ x).symm (reparam e q z w))).val = reparam e q z w at hw
  change (χ x).symm (reparam e q z w) = e.symm (q w) at hw'
  rw [hw', e.apply_symm_apply] at hw
  exact hw.symm

theorem derivative_injective (hq : Param E q z) :
    Function.Injective (fderiv ℂ (reparam e q z) z) := by
  refine hq.injective (p := e ∘ (χ (e.symm (q z))).symm) (H.param _) (H.holomorphic hq) ?_
  filter_upwards [change_inverse e hq] with w hw
  exact (congrArg e hw).trans (e.apply_symm_apply _)

theorem exists_equiv (hq : Param E q z) :
    ∃ L : Space n ≃L[ℂ] Space n, L.toContinuousLinearMap = fderiv ℂ (reparam e q z) z :=
  ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℂ (reparam e q z) z).toLinearMap
    (H.derivative_injective hq)).toContinuousLinearEquiv, rfl⟩

omit H in
theorem smooth_coord {x : M} {f : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ f x) :
    ContDiffAt ℝ ∞ (f ∘ (χ x).symm) (χ x x) := by
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, Space n)) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  exact (hf.comp_of_eq hi ((χ x).left_inv (mem_extChartAt_source x))).contDiffAt

theorem smooth_pull {f : M → ℝ} (hq : Param E q z)
    (hf : ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ f (e.symm (q z))) :
    ContDiffAt ℝ ∞ (f ∘ e.symm ∘ q) z := by
  have ht := ((H.holomorphic hq).of_le (m := ∞) (by simp)).restrict_scalars ℝ
  exact ((smooth_coord hf).comp z ht).congr_of_eventuallyEq ((change_inverse e hq).fun_comp f).symm

theorem pull {f : M → ℝ} (hq : Param E q z)
    (hf : ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ f (e.symm (q z))) :
    ddbar (f ∘ e.symm ∘ q) z = (mddbar n f (e.symm (q z))).compContinuousLinearMap
      ((fderiv ℂ (reparam e q z) z).restrictScalars ℝ) := by
  have he : f ∘ e.symm ∘ q =ᶠ[𝓝 z] (f ∘ (χ (e.symm (q z))).symm) ∘ reparam e q z :=
    ((change_inverse e hq).fun_comp f).symm
  rw [ddbar_congr he]
  have hd := ((H.holomorphic hq).analyticAt).eventually_analyticAt
  exact ddbar_comp_holomorphic (f := f ∘ (χ (e.symm (q z))).symm)
    (ψ := reparam e q z) (hd.mono fun _ h => h.differentiableAt)
    ((smooth_coord hf).of_le (by simp))

end Realizes
end SmallEigenvalues
