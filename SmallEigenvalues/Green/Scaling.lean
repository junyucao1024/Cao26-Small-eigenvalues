module

public import SmallEigenvalues.Fibre.Charts
public import CalabiYau.Analysis.Elliptic.Schauder

/-!
# Dilating a complex elliptic operator

Composing with a real dilation multiplies the complex Hessian by
the square of the scale. We will use this identity both to control
oscillation and to create smooth tests localized at a point.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {a p z : Space n} {r R b C : ℝ} {U V W : Set (Space n)}
    {u : Space n → ℝ} {A : Space n → Matrix (Fin n) (Fin n) ℂ}

@[expose] def dilate (a : Space n) (r : ℝ) (z : Space n) := a + r • z

@[simp] theorem dilate_zero (a : Space n) (r : ℝ) : dilate a r 0 = a := by simp [dilate]

theorem dilate_dist (a : Space n) (hr : 0 ≤ r) (z w : Space n) :
    dist (dilate a r z) (dilate a r w) = r * dist z w := by
  rw [dilate, dilate, dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr, dist_eq_norm]

theorem dilate_mem (a : Space n) (hr : 0 < r) (hz : z ∈ ball (0 : Space n) 1) :
    dilate a r z ∈ ball a r := by
  rw [mem_ball, show dist (dilate a r z) a = r * dist z 0 by
    simpa using dilate_dist a hr.le z 0]
  exact mul_lt_of_lt_one_right hr hz

theorem smooth_dilate (a : Space n) (r : ℝ) : ContDiff ℝ ∞ (dilate a r) :=
  contDiff_const.add (contDiff_id.const_smul r)

theorem derivative_dilate (a : Space n) (r : ℝ) (z : Space n) :
    HasFDerivAt (dilate a r) (r • ContinuousLinearMap.id ℂ (Space n)) z :=
  ((hasFDerivAt_id (𝕜 := ℂ) z).const_smul r).const_add a

theorem ddbar_dilate (hu : ContDiffAt ℝ 2 u (dilate a r z)) :
    ddbar (u ∘ dilate a r) z = r ^ 2 • ddbar u (dilate a r z) := by
  rw [ddbar_comp_holomorphic (.of_forall fun w => (derivative_dilate a r w).differentiableAt) hu,
    (derivative_dilate a r z).fderiv]
  ext v
  rw [compContinuousLinearMap_apply, smul_apply]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using!
    (ddbar u (dilate a r z)).map_smul_univ (fun _ => r) v

theorem operator_dilate (A : Space n → Matrix (Fin n) (Fin n) ℂ)
    (hu : ContDiffAt ℝ 2 u (dilate a r z)) :
    complexEllipticOp (A ∘ dilate a r) (u ∘ dilate a r) z =
      r ^ 2 * complexEllipticOp A u (dilate a r z) := by
  rw [complexEllipticOp, complexHessian, ddbar_dilate hu, coeffMatrix_smul, Matrix.mul_smul,
    Matrix.trace_smul, RCLike.smul_re]
  rfl

end SmallEigenvalues.Green
