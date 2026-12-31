module

public import SmallEigenvalues.Semi.Levi
import Mathlib.Tactic

/-!
# Squared distance for the metric frozen at the centre

The model space of the ambient complex manifold can have any norm.
We use the real bilinear form of the Levi quadratic form divided by
four. Its diagonal agrees with the Hermitian length squared used by
the complex Laplacian.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {a b : E} {K L : ℝ} {U : Set E}

/-- Bilinear representative of the Hermitian length. -/
@[expose] def frozen (φ : E → ℝ) (a : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let H := fderiv ℝ (fderiv ℝ φ) a
  let J := Complex.I • ContinuousLinearMap.id ℝ E
  (1 / 4 : ℝ) • (H + H.bilinearComp J J)

theorem frozen_apply (φ : E → ℝ) (a v : E) :
    frozen φ a v v = levi φ a v / 4 := by
  unfold frozen
  change 1 / 4 * (second φ a v + second φ a (Complex.I • v)) = _
  unfold levi
  ring

theorem levi_I (φ : E → ℝ) (a v : E) : levi φ a (Complex.I • v) = levi φ a v := by
  rw [levi, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  simp [levi, second, add_comm]

section Bilinear

variable (B : E →L[ℝ] E →L[ℝ] ℝ)

private theorem deriv_sq (x : E) :
    HasFDerivAt (fun y => B y y) ((B + B.flip) x) x :=
  B.hasFDerivAt.clm_apply (hasFDerivAt_id _)

private theorem second_sq (a b v : E) :
    second (fun x => B (x - a) (x - a)) b v = 2 * B v v := by
  have he : fderiv ℝ (fun x => B (x - a) (x - a)) = fun x => (B + B.flip) (x - a) :=
    funext fun x => ((deriv_sq B (x - a)).comp x ((hasFDerivAt_id x).sub_const a)).fderiv
  have hd : HasFDerivAt (fun x => (B + B.flip) (x - a)) (B + B.flip) b :=
    (B + B.flip).hasFDerivAt.comp b ((hasFDerivAt_id b).sub_const a)
  rw [second, he, hd.fderiv]
  change B v v + B v v = _
  ring

private theorem square_cs (hp : ∀ v, 0 ≤ B v v) (v w : E) :
    (B v w + B w v) ^ 2 ≤ 4 * B w w * B v v := by
  have h (t : ℝ) : 0 ≤ B w w * (t * t) + (B v w + B w v) * t + B v v := by
    have he := hp (v + t • w)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at he
    linarith only [he]
  exact sub_nonpos.mp (discrim_le_zero h)

end Bilinear

/-- The function is smooth in its second argument, even at the centre. -/
@[expose] def radial (φ : E → ℝ) (a b : E) := frozen φ a (b - a) (b - a)

theorem radial_eq (φ : E → ℝ) (a b : E) : radial φ a b = levi φ a (b - a) / 4 :=
  frozen_apply φ a _

theorem radial_smooth (φ : E → ℝ) (a : E) : ContDiff ℝ ∞ (radial φ a) := by
  unfold radial
  fun_prop

theorem radial_levi (φ : E → ℝ) (a b w : E) : levi (radial φ a) b w = levi φ a w := by
  unfold radial
  rw [levi, second_sq, second_sq, frozen_apply, frozen_apply, levi_I]
  ring

theorem radial_deriv (hp : ∀ v, 0 ≤ levi φ a v) (b w : E) :
    fderiv ℝ (radial φ a) b w ^ 2 ≤ radial φ a b * levi φ a w := by
  have he : fderiv ℝ (radial φ a) b = (frozen φ a + (frozen φ a).flip) (b - a) :=
    ((deriv_sq (frozen φ a) (b - a)).comp b ((hasFDerivAt_id b).sub_const a)).fderiv
  rw [he]
  have h0 (v : E) : 0 ≤ frozen φ a v v := by
    rw [frozen_apply]
    exact div_nonneg (hp v) (by norm_num)
  have h := square_cs (frozen φ a) h0 (b - a) w
  rw [frozen_apply φ a w] at h
  change (frozen φ a (b - a) w + frozen φ a w (b - a)) ^ 2 ≤ _
  unfold radial
  linarith only [h]

end SmallEigenvalues.Sobolev
