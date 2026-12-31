module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# A superlevel set iteration

The comparison function will have slope proportional to `4^k`. The level
increments only decrease like `2^(-k)`, so the exponential moment yields
a factor `exp (K * 2^k)`. This beats the polynomial loss in the determinant
in complex dimension `n`. We need only the moments of individual auxiliary
solutions. No Poincaré or Sobolev constant enters the iteration.
-/

public section
noncomputable section

open Filter

namespace SmallEigenvalues.Iteration

/-- The target levels start at 1/2 and remain below 3/4. -/
@[expose] def level (k : ℕ) : ℝ := 3/4 - 1 / (4 * 2^k)

/-- Half of the level increment is used to smooth a characteristic function. -/
@[expose] def width (k : ℕ) : ℝ := 1 / (16 * 2^k)

@[simp] theorem level_zero : level 0 = 1/2 := by norm_num [level]

theorem level_lt (k : ℕ) : level k < 3/4 := sub_lt_self _ (by positivity)

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem level_succ (k : ℕ) : level (k + 1) = level k + width k + width k := by
  unfold level width
  rw [pow_succ]
  field_simp
  ring

/-- A choice depending only on dimension and the prefactor in the moment. -/
@[expose] def rate (n : ℕ) (A : ℝ) : ℝ :=
  max 1 (max ((4:ℝ)^n) ((3/2:ℝ) * 4^n * A))

theorem rate_spec (n : ℕ) (A : ℝ) :
    0 < rate n A ∧ (4:ℝ)^n ≤ Real.exp (rate n A) ∧
      (3/2:ℝ) * 4^n * A ≤ Real.exp (rate n A) := by
  have h : rate n A ≤ Real.exp (rate n A) := by linarith [Real.add_one_le_exp (rate n A)]
  exact ⟨zero_lt_one.trans_le (le_max_left _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

variable {n : ℕ} {A K V : ℝ}

/-- Double exponential gain dominates the next geometric target. -/
theorem rate_bound (hK : 0 < K) (h₁ : (4:ℝ)^n ≤ Real.exp K)
    (h₂ : (3/2:ℝ) * 4^n * A ≤ Real.exp K) (k : ℕ) :
    (3/2:ℝ) * (4^(k + 1))^n * A ≤ Real.exp (K * 2^k) := by
  induction k with
  | zero => simpa using h₂
  | succ k ih =>
    have h : (4:ℝ)^n ≤ Real.exp (K * 2^k) :=
      h₁.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right hK.le
        (one_le_pow₀ (by norm_num))))
    calc
      _ = ((3/2:ℝ) * (4^(k + 1))^n * A) * 4^n := by
        rw [pow_succ (4:ℝ) (k + 1), mul_pow]
        ring
      _ ≤ Real.exp (K * 2^k) * Real.exp (K * 2^k) :=
        mul_le_mul ih h (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, pow_succ]; ring_nf

/-- A positive superlevel mass above 3/4 is inconsistent with the
auxiliary Monge–Ampère comparisons at all the preceding levels. -/
theorem impossible (hn : 0 < n) (hA : 0 < A) (hK : 0 < K)
    (h₁ : (4:ℝ)^n ≤ Real.exp K) (h₂ : (3/2:ℝ) * 4^n * A ≤ Real.exp K)
    (m : ℝ → ℝ) (hm : Antitone m) (hpos : 0 < m (3/4))
    (hbase : (3/2) * m (1/2) ≤ V)
    (hstep : ∀ k : ℕ, (3/2) * (4^k)^n * m (level k) ≤ V →
      Real.exp (K * 2^k) * m (level (k + 1)) ≤ A * V) : False := by
  have hbound (k : ℕ) : (3/2) * (4^k)^n * m (level k) ≤ V := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      apply le_of_mul_le_mul_right _ hA
      rw [mul_right_comm, mul_comm V]
      exact (mul_le_mul_of_nonneg_right (rate_bound hK h₁ h₂ k)
        (hpos.le.trans (hm (level_lt _).le))).trans (hstep k ih)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_pow₀ (by norm_num : (1:ℝ) < 4) hn.ne')).eventually
      (eventually_gt_atTop (V / ((3/2) * m (3/4))))).exists
  change V / ((3/2) * m (3/4)) < ((4:ℝ)^n)^k at hk
  rw [← pow_mul, Nat.mul_comm, pow_mul, div_lt_iff₀ (by positivity),
    ← mul_assoc, mul_comm _ (3/2)] at hk
  exact (hk.trans_le ((mul_le_mul_of_nonneg_left (hm (level_lt k).le)
    (by positivity)).trans (hbound k))).false

end SmallEigenvalues.Iteration
