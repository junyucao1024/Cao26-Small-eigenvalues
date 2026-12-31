module

public import SmallEigenvalues.Sobolev.Kernel
import Mathlib.Tactic

/-!
# Exponents for the uniform Sobolev inequality

In complex dimension one the first-order potential estimate is
stronger than needed. We lower the exponent on the volume of a level
set using the uniform upper bound for total volume. This gives the
finite exponent four for the function in that case.
-/

public section
noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SmallEigenvalues.Sobolev

variable {n : ℕ} {ν θ s t m V C A B I J G : ℝ}

@[expose] def exponent (n : ℕ) : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)

@[expose] def fraction (ν : ℝ) := (1 - ν⁻¹) / 2

theorem exponent_one : exponent 1 = 2 := ite_eq_left rfl

theorem exponent_ge_two (hn : 2 ≤ n) : exponent n = (n : ℝ) / (n - 1) :=
  ite_eq_right (by omega)

theorem exponent_gt (hn : 0 < n) : 1 < exponent n := by
  rcases eq_or_ne n 1 with rfl | h
  · rw [exponent_one]; norm_num
  · have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [exponent, ite_eq_right h, one_lt_div (by linarith)]
    linarith

theorem exponent_pos (hn : 0 < n) : 0 < exponent n := zero_lt_one.trans (exponent_gt hn)

theorem fraction_pos (hν : 1 < ν) : 0 < fraction ν := by
  unfold fraction
  exact div_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hν)) (by norm_num)

theorem fraction_le (hn : 0 < n) : fraction (exponent n) ≤ ((↑(2 * n : ℕ) : ℝ)⁻¹) := by
  rcases eq_or_ne n 1 with rfl | h
  · norm_num [fraction, exponent_one]
  · have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hp : 0 < (n : ℝ) := by linarith
    rw [fraction, exponent, ite_eq_right h, inv_div]
    push_cast
    exact le_of_eq (by field_simp; ring)

theorem fraction_identity (hν : 0 < ν) :
    ν + 1 + 2 * ν * fraction ν = 2 * ν := by unfold fraction; field_simp; ring

private theorem reduce_power (hθ : 0 ≤ θ) (hs : θ ≤ s) (hs' : s ≤ 1)
    (hm : 0 ≤ m) (hv : m ≤ V) : m ^ s ≤ (1 + V) * m ^ θ := by
  have h : m ^ (s - θ) ≤ 1 + V := by
    rcases le_total m 1 with h | h
    · exact (rpow_le_one hm h (sub_nonneg.mpr hs)).trans (le_add_of_nonneg_right (hm.trans hv))
    · refine (rpow_le_rpow_of_exponent_le h (show s - θ ≤ 1 by linarith)).trans ?_
      rw [rpow_one]
      linarith
  have he : m ^ (s - θ) * m ^ θ = m ^ s := by
    rw [← rpow_add_of_nonneg hm (sub_nonneg.mpr hs) hθ, sub_add_cancel]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_right h (by positivity))

/-- Each summand has a small-set factor controlled by the same moment
`I`. The remaining power of the scale pays for one derivative. -/
theorem summand (hν : 1 < ν) (ht : 0 < t) (hs : fraction ν ≤ s) (hs' : s ≤ 1)
    (hm : 0 ≤ m) (hv : m ≤ V) (hc : 0 < C) (hg : 0 ≤ G)
    (ha : m ≤ C * (m ^ s * G)) (hi : t ^ (2 * ν) * m ≤ I) :
    (4 * t) ^ (2 * ν) * m ≤
      (4 ^ (2 * ν) * C * (1 + V) * I ^ fraction ν) * (t ^ (ν + 1) * G) := by
  have hp := fraction_pos hν
  have hv' := hm.trans hv
  have ht' := hν.trans' zero_lt_one
  have hb := ha.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (reduce_power hp.le hs hs' hm hv) hg) hc.le)
  have hd := rpow_le_rpow (by positivity) hi hp.le
  rw [mul_rpow (by positivity) hm, ← rpow_mul ht.le] at hd
  rw [mul_rpow (by norm_num) ht.le]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4 : ℝ) ^ (2 * ν) *
    t ^ (2 * ν))).trans ?_
  calc
    _ = 4 ^ (2 * ν) * C * (1 + V) *
        (t ^ (2 * ν * fraction ν) * m ^ fraction ν) * (t ^ (ν + 1) * G) := by
      have he := congrArg (fun x : ℝ => t ^ x) (fraction_identity ht')

      rw [rpow_add ht] at he
      rw [← he]
      ring
    _ ≤ _ := by gcongr

theorem cancel_moment (hν : 1 < ν) (hi : 0 ≤ I)
    (hh : I ≤ C * I ^ fraction ν * J) (hj : J ^ 2 ≤ I * G)
    (hg : 0 ≤ G) : I ^ ν⁻¹ ≤ C ^ 2 * G := by
  have hp := zero_lt_one.trans hν
  obtain hi | hi := hi.eq_or_lt
  · rw [← hi, zero_rpow (by positivity : ν⁻¹ ≠ 0)]
    positivity
  have hd : I ^ 2 ≤ (C * I ^ fraction ν) ^ 2 * (I * G) := (pow_le_pow_left₀ hi.le hh 2).trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hj (sq_nonneg _))
  have he : I ^ ν⁻¹ * ((I ^ fraction ν) ^ 2 * I) = I ^ 2 := by
    rw [← rpow_two (I ^ _), ← rpow_mul hi.le, ← rpow_add_one hi.ne', ← rpow_add hi,
      show ν⁻¹ + (fraction ν * 2 + 1) = 2 by unfold fraction; ring, rpow_two]
  apply le_of_mul_le_mul_right _ (show 0 < (I ^ fraction ν) ^ 2 * I by positivity)
  rw [he]
  exact hd.trans_eq (by ring)

end SmallEigenvalues.Sobolev
