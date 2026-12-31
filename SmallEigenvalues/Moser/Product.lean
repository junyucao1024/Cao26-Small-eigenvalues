module

public import SmallEigenvalues.Sobolev.Powers
import Mathlib.Tactic

/-!
# The product in the eigenfunction iteration

We keep the exact geometric-series bound in Petersen, Theorem 9.2.7,
with the Sobolev constant multiplying both terms of the inequality.
The two geometric series are accounted for at each finite stage.
-/

public section
noncomputable section

open Real Filter
open scoped Topology

namespace SmallEigenvalues.Moser

variable {ν C b p : ℝ}

/-- The factor for an eigenvalue at most `b`. -/
@[expose] def factor (ν C b : ℝ) :=
  exp (√(ν * b) / (√ν - 1)) * C ^ (1 / (1 - ν⁻¹))

theorem factor_pos (ν : ℝ) (hc : 0 < C) (b : ℝ) : 0 < factor ν C b := by
  unfold factor
  positivity

private def rest (ν C b p : ℝ) :=
  log C / (1 - ν⁻¹) / p + (√(ν * b) / (√ν - 1)) / √p

private theorem sqrt_gt (hν : 1 < ν) : 1 < √ν := by
  simpa using sqrt_lt_sqrt zero_le_one hν

private theorem rest_nonneg (hν : 1 < ν) (hc : 1 ≤ C) (hp : 0 < p) (b : ℝ) :
    0 ≤ rest ν C b p := by
  have hv := sub_pos.mpr (inv_lt_one_of_one_lt₀ hν)
  have ht := sub_pos.mpr (sqrt_gt hν)
  have hh := log_nonneg hc
  unfold rest
  positivity

private theorem initial (ν b : ℝ) (hc : 0 < C) :
    exp (2 * rest ν C b 1) = factor ν C b ^ 2 := by
  unfold rest factor
  rw [sqrt_one, div_one, div_one, two_mul, exp_add, exp_add, rpow_def_of_pos hc]
  rw [mul_one_div, sq]
  ring

private theorem telescope (hν : 1 < ν) (C : ℝ) (hb : 0 ≤ b) (hp : 0 < p) :
    rest ν C b (p * ν) + (log C / p + √(b * p) / p) = rest ν C b p := by
  have hv := zero_lt_one.trans hν
  have hi := sub_pos.mpr (inv_lt_one_of_one_lt₀ hν)
  have ht := sub_pos.mpr (sqrt_gt hν)
  have hd : log C / (1 - ν⁻¹) / (p * ν) + log C / p = log C / (1 - ν⁻¹) / p := by
    field_simp
    ring
  have hh : √(b * p) / p = √b / √p := by
    rw [sqrt_mul hb, mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]
  have he : √(ν * b) / (√ν - 1) / √(p * ν) + √(b * p) / p =
      √(ν * b) / (√ν - 1) / √p := by
    rw [hh, sqrt_mul hp.le, sqrt_mul hv.le]
    field_simp
    ring
  unfold rest
  linarith only [hd, he]

private theorem exponential (hc : 0 < C) (hb : 0 ≤ b) (hp : 0 < p) :
    (C ^ 2 * (1 + b * p)) ^ p⁻¹ ≤ exp (2 * (log C / p + √(b * p) / p)) := by
  have he : 1 + b * p ≤ exp (√(b * p) + √(b * p)) := by
    rw [exp_add, ← sq]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) 2)
    linarith [sq_sqrt (mul_nonneg hb hp.le), sqrt_nonneg (b * p)]
  have hh : 2 * (log C / p + √(b * p) / p) =
      (log C + log C + (√(b * p) + √(b * p))) * p⁻¹ := by ring
  rw [hh, exp_mul, exp_add, exp_add, exp_log hc, ← sq]
  exact rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left he (sq_nonneg C)) (by positivity)

theorem iterate (hν : 1 < ν) (hc : 1 ≤ C) (hb : 0 ≤ b)
    (m : ℝ → ℝ) (hm : ∀ p, 0 ≤ m p)
    (step : ∀ p, 1 ≤ p → m (p * ν) ^ ν⁻¹ ≤ C ^ 2 * ((1 + b * p) * m p)) (k : ℕ) :
    m (ν ^ k) ^ (ν ^ k)⁻¹ ≤ factor ν C b ^ 2 * m 1 := by
  have hv := zero_lt_one.trans hν
  have hp' := zero_lt_one.trans_le hc
  have hk : exp (2 * rest ν C b (ν ^ k)) * m (ν ^ k) ^ (ν ^ k)⁻¹ ≤
      factor ν C b ^ 2 * m 1 := by
    induction k with
    | zero =>
      rw [pow_zero, initial _ _ hp', inv_one, rpow_one]
    | succ k ih =>
      rw [pow_succ]
      let p := ν ^ k
      have hp : 0 < p := by unfold p; positivity
      have hs := rpow_le_rpow (rpow_nonneg (hm _) _)
        (step p (one_le_pow₀ hν.le)) (inv_pos.mpr hp).le
      rw [← rpow_mul (hm _), ← mul_inv_rev, ← mul_assoc,
        mul_rpow (by positivity) (hm _)] at hs
      have h1 := hs.trans (mul_le_mul_of_nonneg_right (exponential hp' hb hp)
        (rpow_nonneg (hm _) _))
      apply le_trans _ ih
      apply (mul_le_mul_of_nonneg_left h1 (exp_pos (2 * rest ν C b (p * ν))).le).trans_eq
      rw [← mul_assoc, ← exp_add, ← mul_add, telescope hν C hb hp]
  exact le_trans (le_mul_of_one_le_left (rpow_nonneg (hm _) _)
    (one_le_exp (mul_nonneg (by norm_num) (rest_nonneg hν hc (by positivity) b)))) hk

end SmallEigenvalues.Moser
