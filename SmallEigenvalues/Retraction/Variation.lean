module

public import SmallEigenvalues.Retraction.Density

/-!
# The real change of variables factor

The determinant is smooth as a function of a linear endomorphism.
Taking the absolute value after comparing with the identity avoids
any orientation assumption on the nearby graph parametrization.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace SmallEigenvalues.Retraction

open Fibre

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {φ : V → ℝ}

theorem det_variation (n : ℕ) (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : EndR n, ‖J - ContinuousLinearMap.id ℝ _‖ ≤ B →
      |abs J.det - 1| ≤ C * ‖J - ContinuousLinearMap.id ℝ _‖ := by
  let I := ContinuousLinearMap.id ℝ (Space n)
  obtain ⟨C, hC⟩ := (smooth_real_det (V := Space n)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall I B) (isCompact_closedBall _ _)
  refine ⟨C + 1, by positivity, fun J hJ => ?_⟩
  have h := hC.dist_le_mul J (mem_closedBall.mpr (by rwa [dist_eq_norm])) I
    (mem_closedBall_self hb)
  rw [Real.dist_eq, dist_eq_norm, show I.det = 1 from LinearMap.det_id] at h
  have hh : |abs J.det - 1| ≤ |J.det - 1| := by simpa using abs_abs_sub_abs_le_abs_sub J.det 1
  exact hh.trans (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))

theorem split_error (j a b : ℝ) :
    |abs j * a - b| ≤ |abs j - 1| * |a| + |a - b| := by
  rw [← abs_mul]
  apply le_trans _ (abs_add_le _ _)
  exact le_of_eq (congrArg abs (by ring))

variable [FiniteDimensional ℂ V] {d : ℕ} {W : Arguments n V → ℝ}

theorem Density.variation (h : Density d W) (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      let S := (closedBall (0 : V) (7/8) ×ˢ closedBall (0 : Space n →L[ℂ] V) B) ×ˢ
        closedBall (0 : Space n →L[ℝ] ℝ) B
      ∀ x ∈ S, ∀ y ∈ S, ∀ J : EndR n, ‖J - ContinuousLinearMap.id ℝ _‖ ≤ B →
        |abs J.det * W x - W y| ≤ C * (‖J - ContinuousLinearMap.id ℝ _‖ + dist x y) := by
  obtain ⟨A, ha, hA⟩ := h.bounds B
  obtain ⟨D, hd, hD⟩ := det_variation n B hb
  refine ⟨D * A + A, by positivity, fun x hx y hy J hJ => ?_⟩
  obtain ⟨hw, hl⟩ := hA x hx
  apply (split_error _ _ _).trans
  rw [mul_add (D * A + A)]
  refine add_le_add ?_ ((hl y hy).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg hd.le ha.le)) dist_nonneg))
  refine (mul_le_mul (hD J hJ) hw (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_right_comm D]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ha.le) (norm_nonneg _)

end SmallEigenvalues.Retraction
