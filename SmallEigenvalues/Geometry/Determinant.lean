module

public import SmallEigenvalues.Semi.Form

/-!
# Polynomial dependence of the Jacobian and cofactors

No invertibility assumption enters either regularity assertion.
We use the determinant expansion also for real differentials.
-/

public section
noncomputable section

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

namespace SmallEigenvalues.Fibre

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

theorem smooth_det : ContDiff ℝ ∞ (fun A : Matrix ι ι 𝕜 => A.det) := by
  simp_rw [det_apply']
  refine ContDiff.sum fun σ _ => ?_
  exact contDiff_const.mul (contDiff_prod fun i _ =>
    contDiff_pi.mp (contDiff_pi.mp contDiff_id (σ i)) i)

theorem smooth_adjugate : ContDiff ℝ ∞ (fun A : Matrix ι ι 𝕜 => A.adjugate) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp_rw [adjugate_apply]
  refine smooth_det.comp (contDiff_pi.mpr fun k => contDiff_pi.mpr fun l => ?_)
  by_cases h : k = j
  · simp only [updateRow_apply, ite_eq_left h]
    exact contDiff_const
  · simp only [updateRow_apply, ite_eq_right h]
    exact contDiff_pi.mp (contDiff_pi.mp contDiff_id k) l

theorem smooth_real_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : ContDiff ℝ ∞ (fun L : V →L[ℝ] V => L.det) := by
  let b := Module.finBasis ℝ V
  let T := (LinearMap.toMatrix b b).toLinearMap.comp
    (ContinuousLinearMap.coeLM ℝ : (V →L[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V))
  have he : (fun L : V →L[ℝ] V => L.det) =
      (fun A => Matrix.det A) ∘ T.toContinuousLinearMap := by
    funext L
    exact (LinearMap.det_toMatrix b (L : V →ₗ[ℝ] V)).symm
  rw [he]
  exact smooth_det.comp T.toContinuousLinearMap.contDiff

end SmallEigenvalues.Fibre
