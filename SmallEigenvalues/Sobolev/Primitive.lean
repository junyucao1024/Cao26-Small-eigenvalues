module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# A smooth regularized radial primitive

On the nonnegative axis its derivative is
`(1 + D √Q) / Q^n`, where `Q = t + ε²`. The square-root correction
will absorb the first-order change in the ambient Hermitian form.
The extension across the negative axis allows unrestricted smooth
composition even at the centre of the chart.
-/

public section
noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology ContDiff

namespace SmallEigenvalues.Sobolev

variable {n : ℕ} {D L t ε q : ℝ}

/-- Smooth positive extension of the translation on the positive axis. -/
@[expose] def shift (ε t : ℝ) :=
  t * smoothTransition (2 + 4 * t / ε ^ 2) + ε ^ 2

theorem shift_pos (he : 0 < ε) (t : ℝ) : 0 < shift ε t := by
  unfold shift
  by_cases h : 2 + 4 * t / ε ^ 2 ≤ 0
  · rw [smoothTransition.zero_of_nonpos h, mul_zero, zero_add]
    positivity
  have ht : -(ε ^ 2) / 2 < t := by
    have hu : -2 < 4 * t / ε ^ 2 := by linarith
    rw [lt_div_iff₀ (by positivity)] at hu
    linarith
  rcases le_total 0 t with h' | h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h' (smoothTransition.nonneg _)) (by positivity)
  · linarith [mul_le_mul_of_nonpos_left (smoothTransition.le_one (2 + 4 * t / ε ^ 2)) h',
      sq_pos_of_pos he]

theorem shift_smooth (ε : ℝ) : ContDiff ℝ ∞ (shift ε) :=
  (contDiff_id.mul (smoothTransition.contDiff.comp
    (contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _)))).add contDiff_const

theorem shift_eq (ht : 0 ≤ t) (ε : ℝ) : shift ε t = t + ε ^ 2 := by
  have h : 0 ≤ 4 * t / ε ^ 2 := by positivity
  rw [shift, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + 4 * t / ε ^ 2), mul_one]

theorem shift_deriv (ht : 0 ≤ t) (ε : ℝ) : HasDerivAt (shift ε) 1 t := by
  apply ((hasDerivAt_id' t).add_const (ε ^ 2)).congr_of_eventuallyEq
  have h : ContinuousAt (fun x => 2 + 4 * x / ε ^ 2) t := by fun_prop
  have hp : 0 ≤ 4 * t / ε ^ 2 := by positivity
  filter_upwards [continuousAt_const.eventually_lt h (show 1 < 2 + 4 * t / ε ^ 2 by linarith)]
    with x hx
  rw [shift, smoothTransition.one_of_one_le hx.le, mul_one]

private def speed (n : ℕ) (D ε t : ℝ) := (1 + D * √(shift ε t)) / shift ε t ^ n

private theorem speed_smooth (n : ℕ) (D : ℝ) (he : 0 < ε) : ContDiff ℝ ∞ (speed n D ε) := by
  have h := shift_smooth ε
  exact (contDiff_const.add (contDiff_const.mul (h.sqrt (fun x => (shift_pos he x).ne')))).div
    (h.pow n) (fun x => pow_ne_zero _ (shift_pos he x).ne')

def primitive (n : ℕ) (D ε t : ℝ) := ∫ x in (0 : ℝ)..t, speed n D ε x

private theorem first (n : ℕ) (D : ℝ) (he : 0 < ε) (t : ℝ) :
    HasDerivAt (primitive n D ε) (speed n D ε t) t := by
  have h := (speed_smooth n D he).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem primitive_smooth (n : ℕ) (D : ℝ) (he : 0 < ε) :
    ContDiff ℝ ∞ (primitive n D ε) := by
  rw [contDiff_infty_iff_deriv, show deriv (primitive n D ε) = speed n D ε from
    funext fun t => (first n D he t).deriv]
  exact ⟨fun t => (first n D he t).differentiableAt, speed_smooth _ _ he⟩

theorem primitive_first (n : ℕ) (D : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    deriv (primitive n D ε) t = (1 + D * √(t + ε ^ 2)) / (t + ε ^ 2) ^ n := by
  rw [(first n D he t).deriv, speed, shift_eq ht]

theorem primitive_second (hn : 0 < n) (D : ℝ) (he : 0 < ε) (ht : 0 ≤ t) :
    deriv (deriv (primitive n D ε)) t =
      -(n * (1 + D * √(t + ε ^ 2)) - D * √(t + ε ^ 2) / 2) / (t + ε ^ 2) ^ (n + 1) := by
  rw [show deriv (primitive n D ε) = speed n D ε from funext fun t => (first n D he t).deriv]
  have h := shift_deriv ht ε
  have hp := shift_pos he t
  have hd := ((h.sqrt hp.ne').const_mul D |>.const_add 1).div (h.pow n) (pow_ne_zero n hp.ne')
  change deriv ((fun x => 1 + D * √(shift ε x)) / shift ε ^ n) t = _
  rw [hd.deriv, Pi.pow_apply, ← shift_eq ht ε]
  generalize shift ε t = q at hp ⊢
  have hs := Real.sq_sqrt hp.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
  field_simp
  ring_nf
  grind

/-- Absorption of the metric error. The inequality is sharp in its
dependence on the regularization scale at the centre. -/
theorem radial_algebra {m r a z : ℝ} (hm : 1 ≤ m) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hd : 0 ≤ D) (hD : D ≤ 1) (hl : 0 ≤ L) (hc : 8 * m * L ≤ D)
    (ha : m * (1 - L) ≤ a) (hz : z ≤ (1 + L) * t) :
    r ≤ (1 + D) * (t + r) * a - (m * (1 + D) - D / 2) * z := by
  have hm' : 0 ≤ m := zero_le_one.trans hm
  have hp : 0 ≤ m * (1 + D) - D / 2 := by
    nlinarith only [hm, hd, mul_le_mul_of_nonneg_right hm hd]
  have he : 2 * m * (1 + D) * L ≤ D / 2 := by
    linarith only [hc, mul_le_mul_of_nonneg_left hD (mul_nonneg hm' hl)]
  have h₁ : 0 ≤ (1 + D) * (m * (1 - L)) - (m * (1 + D) - D / 2) * (1 + L) := by
    linarith only [he, mul_nonneg hd hl]
  have h₂ : 1 ≤ (1 + D) * (m * (1 - L)) := by
    linarith only [he, hm, hd, mul_le_mul_of_nonneg_right hm hd]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (1 + D) * (t + r) by positivity),
    mul_le_mul_of_nonneg_left hz hp, mul_nonneg h₁ ht, mul_le_mul_of_nonneg_right h₂ hr]

theorem radial_laplace {a z : ℝ} (hn : 0 < n) (he : 0 < ε) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hD : 8 * n * L ≤ D) (hs : D * √(t + ε ^ 2) ≤ 1)
    (ha : |a - n| ≤ n * (L * √t)) (hz : z ≤ (1 + L * √t) * t) :
    ε ^ 2 / (t + ε ^ 2) ^ (n + 1) ≤
      deriv (primitive n D ε) t * a + deriv (deriv (primitive n D ε)) t * z := by
  let q := t + ε ^ 2
  have hq : 0 < q := by unfold q; positivity
  have hD' : 0 ≤ D := le_trans (by positivity) hD
  have hm : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (sq_nonneg ε) : t ≤ q)) hL
  have hj : 8 * n * (L * √q) ≤ D * √q := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (sqrt_nonneg _)
  have hh := radial_algebra (t := t) (a := a) (z := z) hm (sq_nonneg ε) ht
    (by positivity) hs (by positivity) hj (by
      linarith only [(abs_le.mp ha).1, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)])
    (by linarith only [hz, mul_le_mul_of_nonneg_right hl ht])
  rw [primitive_first n D he ht, primitive_second hn D he ht]
  change ε ^ 2 / q ^ (n + 1) ≤ (1 + D * √q) / q ^ n * a +
    -(n * (1 + D * √q) - D * √q / 2) / q ^ (n + 1) * z
  simp only [pow_succ q n]
  have hp : 0 < q ^ n := by positivity
  generalize q ^ n = p at hp ⊢
  field_simp
  unfold q
  linarith only [hh]

theorem radial_gradient {w : ℝ} (hn : 0 < n) (he : 0 < ε) (ht : 0 ≤ t)
    (hL : 0 ≤ L) (hD : 8 * n * L ≤ D) (hs : D * √(t + ε ^ 2) ≤ 1)
    (hw : w ^ 2 ≤ (1 + L * √t) * t) :
    |deriv (primitive n D ε) t| * w ≤ 4 / √(t + ε ^ 2) ^ (2 * n - 1) := by
  let q := t + ε ^ 2
  have hq : 0 < q := by unfold q; positivity
  have hm : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : L ≤ D := le_trans (le_mul_of_one_le_left hL (by linarith : (1 : ℝ) ≤ 8 * n)) hD
  have hD' := hL.trans hl
  have htq : t ≤ q := le_add_of_nonneg_right (sq_nonneg _)
  have h : L * √t ≤ 1 := (mul_le_mul hl (Real.sqrt_le_sqrt htq) (sqrt_nonneg _) hD').trans hs
  have hw' : w ≤ 2 * √q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hq.le]
    linarith only [ht, htq, hw, mul_le_mul_of_nonneg_right h ht]
  have hpow : √q ^ (2 * n - 1) * √q = q ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul, sq_sqrt hq.le]
  rw [primitive_first n D he ht, abs_of_pos (by positivity)]
  calc
    _ ≤ (1 + D * √q) / q ^ n * (2 * √q) := mul_le_mul_of_nonneg_left hw' (by positivity)
    _ ≤ 2 / q ^ n * (2 * √q) := by
      gcongr
      linarith only [hs]
    _ = 4 / √q ^ (2 * n - 1) := by
      rw [← hpow]
      field_simp
      ring

end SmallEigenvalues.Sobolev
