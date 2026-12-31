module

public import SmallEigenvalues.Upper.Flow.Estimate
public import TauCeti.Analysis.ODE.InitialCondition
import Mathlib.Tactic

/-!
# Smooth local time maps

Use a smooth, globally Lipschitz extension in one coordinate chart.
Only the equation on the original ball and the speed and Lipschitz
bounds there will be used in comparing charts. The extension supplies
a genuine smooth inverse by reversing time.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace SmallEigenvalues.Upper.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : E → E
  K : ℝ≥0
  lip : LipschitzWith K v
  smooth : ContDiff ℝ ∞ v

namespace Field

variable [CompleteSpace E] (W : Field E)

@[expose] def atTime (t : ℝ) (x : E) := ODE.globalSolution W.v W.lip x t

@[simp] theorem start (x : E) : W.atTime 0 x = x :=
  ODE.globalSolution_zero _ _ _

theorem solves (x : E) (t : ℝ) :
    HasDerivAt (fun u => W.atTime u x) (W.v (W.atTime t x)) t :=
  ODE.hasDerivAt_globalSolution _ _ _ _

@[simp] theorem reverse (t : ℝ) (x : E) : W.atTime (-t) (W.atTime t x) = x := by
  unfold atTime
  rw [← ODE.globalSolution_add, add_neg_cancel, ODE.globalSolution_zero]

@[simp] theorem reverse' (t : ℝ) (x : E) : W.atTime t (W.atTime (-t) x) = x := by
  simpa only [neg_neg] using W.reverse (-t) x

theorem regular (t : ℝ) : ContDiff ℝ ∞ (W.atTime t) := by
  have e : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hs := W.smooth
  rw [← e] at hs ⊢
  exact ODE.contDiff_globalSolution_apply _ _ hs _

theorem differentiable (t : ℝ) (x : E) : DifferentiableAt ℝ (W.atTime t) x :=
  (W.regular t).differentiable (by simp) _

theorem inverse_differential (T : ℝ) (x : E) (u : E) :
    fderiv ℝ (W.atTime T) x (fderiv ℝ (W.atTime (-T)) (W.atTime T x) u) = u := by
  have hid : W.atTime T ∘ W.atTime (-T) = id := funext (W.reverse' T)
  have h := fderiv_comp (W.atTime T x)
    (W.differentiable T (W.atTime (-T) (W.atTime T x))) (W.differentiable (-T) _)
  rw [hid, W.reverse, fderiv_id] at h
  exact (congrArg (fun A : E →L[ℝ] E => A u) h).symm

theorem inverse_bound {T : ℝ} {x : E}
    (h : ‖fderiv ℝ (W.atTime T) x - ContinuousLinearMap.id ℝ E‖ ≤ 1/2) :
    ‖fderiv ℝ (W.atTime (-T)) (W.atTime T x)‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  let v := fderiv ℝ (W.atTime (-T)) (W.atTime T x) u
  have hh : ‖u - v‖ ≤ 1/2 * ‖v‖ := by
    have hb := ContinuousLinearMap.le_of_opNorm_le _ h v
    change ‖fderiv ℝ (W.atTime T) x v - v‖ ≤ _ at hb
    rw [show fderiv ℝ (W.atTime T) x v = u from W.inverse_differential T x u] at hb
    exact hb
  change ‖v‖ ≤ _
  linarith [norm_sub_norm_le v u, norm_sub_rev v u]

variable {M N r T : ℝ} {z x : E}

theorem local_bound (hM : 0 ≤ M) (hs : M * T + dist x z < r)
    (hv : ∀ y ∈ ball z r, ‖W.v y‖ ≤ M) {t} (ht : t ∈ Icc 0 T) :
    W.atTime t x ∈ ball z r ∧ dist (W.atTime t x) x ≤ M * t := by
  simpa only [W.start] using stays (W.solves x) hv hM
    (T := T) (by simpa only [W.start] using hs) t ht

theorem differential_bound (hM : 0 ≤ M) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hs : M * T + dist x z < r) (hsmall : N * T ≤ 1/2)
    (hv : ∀ y ∈ ball z r, ‖W.v y‖ ≤ M)
    (hl : ∀ y ∈ ball z r, ∀ w ∈ ball z r, ‖W.v y - W.v w‖ ≤ N * ‖y - w‖) :
    ‖fderiv ℝ (W.atTime T) x - ContinuousLinearMap.id ℝ E‖ ≤ 2 * N * T := by
  apply differential (W.differentiable T x) (by positivity)
  have hc : Continuous (fun y => M * T + dist y z) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hs)] with y hy
  have h := drift (γ := fun t => W.atTime t y) (δ := fun t => W.atTime t x)
    (v := W.v) (fun t _ => W.solves y t) (fun t _ => W.solves x t)
    (fun _ ht => hl _ (W.local_bound hM hy hv ht).1 _ (W.local_bound hM hs hv ht).1)
    hN hT hsmall
  simpa only [W.start] using h

/-- Along the flight the parameter increases at the prescribed constant
velocity. This also holds for starts in a neighbourhood of the central point. -/
theorem project {π : E → ℂ} {ξ : ℂ} (hM : 0 ≤ M)
    (hs : M * T + dist x z < r)
    (hv : ∀ y ∈ ball z r, ‖W.v y‖ ≤ M)
    (hp : ∀ y ∈ ball z r, DifferentiableAt ℝ π y ∧ fderiv ℝ π y (W.v y) = ξ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    π (W.atTime t x) = π x + t • ξ := by
  let f := fun u => π (W.atTime u x) - u • ξ
  have hg (u) (hu : u ∈ Icc 0 T) : HasDerivAt f 0 u := by
    obtain ⟨hd, he⟩ := hp _ (W.local_bound hM hs hv hu).1
    have h := (hd.hasFDerivAt.comp_hasDerivAt u (W.solves x u)).sub
      ((hasDerivAt_id' u).smul_const ξ)
    rw [he, one_smul, sub_self] at h
    exact h
  have hh := constant_of_has_deriv_right_zero
    (f := f) (a := 0) (b := T) (fun u hu => (hg u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hg u (Ico_subset_Icc_self hu)).hasDerivWithinAt) t ht
  simpa [f, sub_eq_iff_eq_add] using hh

end Field
end SmallEigenvalues.Upper.Flow
