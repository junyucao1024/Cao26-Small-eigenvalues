module

public import SmallEigenvalues.Retraction.Coordinates
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables on each lifted sheet

We use injectivity of the time map in the ambient coordinates.
Projection to a finite quotient comes only after this step.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold ENNReal

namespace SmallEigenvalues.Retraction

open Fibre Resolved Upper.Flow ProductGraph

variable {p q n : ℕ} (h : p + q = n) {ε K : ℝ} {t : ℂ}
    {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop}
    (F : TimeMap rel ε t K) {u v : Space n} {z : Ambient p q}

theorem transfer_injOn (g : Space n → Ambient p q)
    (he : ∀ u ∈ domain h ε, g (transfer h F u) = F.send (flat h u)) :
    InjOn (transfer h F) (domain h ε) := by
  intro u hu v hv huv
  have hh := congrArg g huv
  rw [he _ hu, he _ hv] at hh
  simpa only [F.back_send, proj_flat] using congrArg (fun z => proj h (F.back z)) hh

variable {U : Set (Space n)}

theorem transfer_deriv (X : Set (Space n)) (u : Space n) (_ : u ∈ X) :
    HasFDerivWithinAt (transfer h F) (fderiv ℝ (transfer h F) u) X u :=
  ((smooth_transfer h F).differentiable (by simp) u).hasFDerivAt.hasFDerivWithinAt

theorem transfer_lintegral (hi : InjOn (transfer h F) (domain h ε)) (hm : MeasurableSet U)
    (hu : U ⊆ domain h ε) (g : Space n → ℝ≥0∞) :
    (∫⁻ v in transfer h F '' U, g v) =
      ∫⁻ u in U, ENNReal.ofReal |(fderiv ℝ (transfer h F) u).det| * g (transfer h F u) :=
  lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (transfer_deriv h F U) (hi.mono hu) g

theorem transfer_integral (hi : InjOn (transfer h F) (domain h ε)) (hm : MeasurableSet U)
    (hu : U ⊆ domain h ε) (g : Space n → ℝ) :
    (∫ v in transfer h F '' U, g v) =
      ∫ u in U, |(fderiv ℝ (transfer h F) u).det| * g (transfer h F u) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (transfer_deriv h F U) (hi.mono hu) g

end SmallEigenvalues.Retraction
