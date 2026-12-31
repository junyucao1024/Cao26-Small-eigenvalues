module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-!
# Estimates for the normalized dual vector

If D is a covector and A its metric dual, write b = D A. Metric
comparison gives bounds on both squared norms by B |b|. Expanding
the difference of two denominators in the indicated order gives
the inverse square loss, uniformly under a change of direction.
-/

public section
noncomputable section

namespace SmallEigenvalues.Upper.Flow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

structure DualBound (B : ℝ) (D : V →L[ℂ] ℂ) (A : V) : Prop where
  vec : ‖A‖ ^ 2 ≤ B * ‖D A‖
  covec : ‖D‖ ^ 2 ≤ B * ‖D A‖

namespace DualBound

variable {B : ℝ} {D F : V →L[ℂ] ℂ} {A H : V} {ξ : ℂ}

theorem mixed (hb : DualBound B D A) : ‖D‖ * ‖A‖ ≤ B * ‖D A‖ := by
  nlinarith only [hb.vec, hb.covec, sq_nonneg (‖D‖ - ‖A‖)]

theorem ne (hb : DualBound B D A) (hd : 0 < ‖D‖) : D A ≠ 0 := by
  intro he
  have h := hb.covec
  rw [he, norm_zero, mul_zero] at h
  exact (sq_pos_of_pos hd).not_ge h

theorem mul_bound (hb : DualBound B D A) (hξ : ‖ξ‖ = 1) (hd : 0 < ‖D‖) :
    ‖D‖ * ‖(ξ / D A) • A‖ ≤ B := by
  rw [norm_smul, norm_div, hξ, div_mul_eq_mul_div, one_mul, ← mul_div_assoc]
  exact (div_le_iff₀ (norm_pos_iff.mpr (hb.ne hd))).mpr hb.mixed

theorem speed (hb : DualBound B D A) (hξ : ‖ξ‖ = 1) {δ : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ ‖D‖) : ‖(ξ / D A) • A‖ ≤ B / δ := by
  rw [le_div_iff₀ hδ, mul_comm]
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans (hb.mul_bound hξ (hδ.trans_le hd))

private theorem denom_diff (D F : V →L[ℂ] ℂ) (A H : V) :
    ‖D A - F H‖ ≤ ‖F‖ * ‖A - H‖ + ‖D - F‖ * ‖A‖ := by
  rw [show D A - F H = F (A - H) + (D - F) A by
    rw [map_sub]
    change D A - F H = F A - F H + (D A - F A)
    abel]
  exact (norm_add_le _ _).trans (add_le_add (F.le_opNorm _) ((D - F).le_opNorm _))

theorem difference (hb : DualBound B D A) (hf : DualBound B F H)
    (hξ : ‖ξ‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ ‖D‖) (he : δ ≤ ‖F‖) :
    δ ^ 2 * ‖(ξ / D A) • A - (ξ / F H) • H‖ ≤
      B * (1 + B) * ‖A - H‖ + B ^ 2 * ‖D - F‖ := by
  let X := (ξ / D A) • A
  let Y := (ξ / F H) • H
  have hx := hb.ne (hδ.trans_le hd)
  have hy := hf.ne (hδ.trans_le he)
  have hid : D A • (X - Y) = ξ • (A - H) - (D A - F H) • Y := by
    have h₁ : D A • X = ξ • A := by unfold X; rw [smul_smul, mul_div_cancel₀ _ hx]
    have h₂ : F H • Y = ξ • H := by unfold Y; rw [smul_smul, mul_div_cancel₀ _ hy]
    rw [smul_sub, h₁, sub_smul, smul_sub, h₂]
    abel
  have hY : ‖F‖ * ‖Y‖ ≤ B := hf.mul_bound hξ (hδ.trans_le he)
  have hY' : δ * ‖Y‖ ≤ B := (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans hY
  have hX : δ * ‖A‖ ≤ B * ‖D A‖ :=
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans hb.mixed
  have hδ' : δ ^ 2 ≤ B * ‖D A‖ :=
    (pow_le_pow_left₀ hδ.le hd 2).trans hb.covec
  have h : ‖D A‖ * ‖X - Y‖ ≤ (1 + B) * ‖A - H‖ + ‖D - F‖ * ‖A‖ * ‖Y‖ := by
    rw [← norm_smul, hid]
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_smul, hξ]
    calc
      _ ≤ 1 * ‖A - H‖ + (‖F‖ * ‖A - H‖ + ‖D - F‖ * ‖A‖) * ‖Y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (denom_diff _ _ _ _) (norm_nonneg _))
      _ ≤ _ := by
        rw [add_mul, mul_right_comm ‖F‖, ← add_assoc, add_mul]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hY (norm_nonneg _))) le_rfl
  have hB : 0 ≤ B := (by positivity : 0 ≤ δ * ‖Y‖).trans hY'
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  change ‖D A‖ * (δ ^ 2 * ‖X - Y‖) ≤ _
  calc
    _ = δ ^ 2 * (‖D A‖ * ‖X - Y‖) := mul_left_comm _ _ _
    _ ≤ δ ^ 2 * ((1 + B) * ‖A - H‖ + ‖D - F‖ * ‖A‖ * ‖Y‖) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = δ ^ 2 * ((1 + B) * ‖A - H‖) + ‖D - F‖ * (δ * ‖A‖) * (δ * ‖Y‖) := by ring
    _ ≤ B * ‖D A‖ * ((1 + B) * ‖A - H‖) + ‖D - F‖ * (B * ‖D A‖) * B := by gcongr
    _ = _ := by ring

end DualBound
end SmallEigenvalues.Upper.Flow
