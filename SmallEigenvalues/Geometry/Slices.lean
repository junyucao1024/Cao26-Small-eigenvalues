module

public import SmallEigenvalues.Geometry.Change

/-!
# Continuity of the fibre Hessian

A twice continuously differentiable potential on a product has a
continuous family of vertical Hessians. No positivity is needed at zero.
-/

public section
noncomputable section

open Filter ContinuousAlternatingMap
open scoped Topology ContDiff

namespace SmallEigenvalues

open Fibre

variable {n : ℕ} {A G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : A × Space n}

theorem slice_derivative {f : A → Space n → G} {k : WithTop ℕ∞}
    (h : ContDiffAt ℝ (k + 1) (Function.uncurry f) p) :
    ContDiffAt ℝ k (Function.uncurry (fun a => fderiv ℝ (f a))) p := by
  have hp : ContDiffAt ℝ (k + 1)
      (Function.uncurry (fun x : A × Space n => f x.1)) (p, p.2) :=
    h.comp (f := fun x : (A × Space n) × Space n => (x.1.1, x.2)) (p, p.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact hp.fderiv_succ contDiffAt_snd

variable {φ : A → Space n → ℝ}

theorem slice_smooth (h : ContDiffAt ℝ 2 (Function.uncurry φ) p) :
    ContDiffAt ℝ 2 (φ p.1) p.2 :=
  h.comp (f := fun w : Space n => (p.1, w)) p.2 (contDiffAt_const.prodMk contDiffAt_id)

open scoped Matrix.Norms.Elementwise

/-- Taking the complex Hessian along a slice costs two derivatives
also in the presence of real parameters. -/
theorem smooth_slice_matrix {k : WithTop ℕ∞}
    (h : ContDiffAt ℝ (k + 1 + 1) (Function.uncurry φ) p) :
    ContDiffAt ℝ k (fun w : A × Space n => (ddbar (φ w.1) w.2).coeffMatrix) p := by
  have hd := slice_derivative (k := k) (slice_derivative (k := k + 1) h)
  let T := Function.uncurry fun a => fderiv ℝ (fderiv ℝ (φ a))
  have hc (v w : Space n) : ContDiffAt ℝ k (fun x => (T x v w : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  let v : Space n := EuclideanSpace.single i 1
  let w : Space n := EuclideanSpace.single j 1
  let u := Complex.I • v
  let t := Complex.I • w
  have he : ContDiffAt ℝ k (fun x =>
      ((T x v w : ℂ) + T x u t + Complex.I * ((T x v t : ℂ) - T x u w)) / 4) p :=
    (((hc v w).add (hc u t)).add (contDiffAt_const.mul ((hc v t).sub (hc u w)))).div_const _
  apply he.congr_of_eventuallyEq
  have h₂ := h.of_le (m := 2) (by rw [add_assoc, one_add_one_eq_two]; exact le_add_self)
  filter_upwards [h₂.eventually (by decide)] with x hx
  exact complexHessian_apply (slice_smooth hx) i j

theorem continuous_slice_matrix (h : ContDiffAt ℝ 2 (Function.uncurry φ) p) :
    ContinuousAt (fun w : A × Space n => (ddbar (φ w.1) w.2).coeffMatrix) p :=
  (smooth_slice_matrix (k := 0) h).continuousAt

theorem continuous_slice_jacobian (h : ContDiffAt ℝ 2 (Function.uncurry φ) p) :
    ContinuousAt (fun w : A × Space n => jacobian (φ w.1) w.2) p :=
  continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp (continuous_slice_matrix h)))

end SmallEigenvalues
