module

public import SmallEigenvalues.Lower.Scale.Weight
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distortion on one logarithmic scale

Use the half-open unit cells of Yang Li's grid. The independent moduli
vary by at most e < 4. The dependent modulus can vary by a factor 4^p,
since the corresponding depth is T minus a sum of p independent depths.
-/

public section
noncomputable section

open Set Metric MeasureTheory UniformSkoda UniformSkoda.Snc

namespace SmallEigenvalues.Scale

variable {p q : ℕ} {T : ℝ} {k : Option (Fin p) → ℕ} {z w : LogSpace p q}

private theorem sum_interval (hz : z ∈ scaleCell q k) :
    ∑ i, gridCorner k i ≤ ∑ i, radial z i ∧
    ∑ i, radial z i ≤ (∑ i, gridCorner k i) + p := by
  refine ⟨Finset.sum_le_sum fun i _ => (hz.1 i).1.1, ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hz.1 i).1.2.le
  simpa [Finset.sum_add_distrib] using h

theorem depth_diff (T : ℝ) (hz : z ∈ scaleCell q k) (hw : w ∈ scaleCell q k)
    (j : Option (Fin p)) : depth T (radial z) j - depth T (radial w) j ≤ p := by
  cases j with
  | some i =>
    rw [depth_some, depth_some]
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt (Fin.pos i))
    linarith [(hz.1 i).1.2, (hw.1 i).1.1]
  | none =>
    rw [depth_none, depth_none]
    linarith [(sum_interval hz).1, (sum_interval hw).2]

theorem cell_depth (hk : k ∈ scaleGrid p T) (hz : z ∈ scaleCell q k)
    (j : Option (Fin p)) : 2 ≤ depth T (radial z) j := by
  have hc := (mem_scaleGrid.mp hk).2 j
  cases j with
  | some i =>
    rw [depth_some] at hc ⊢
    linarith [(hz.1 i).1.1, Nat.cast_nonneg (α := ℝ) p]
  | none =>
    rw [depth_none] at hc ⊢
    linarith [(sum_interval hz).2]

theorem cell_subset_margin (q : ℕ) (hk : k ∈ scaleGrid p T) :
    scaleCell q k ⊆ marginBox p q T (-Real.log (1/2)) (1/2) := by
  intro z hz
  refine ⟨fun j => ?_, fun i => (hz.1 i).2, hz.2.trans (by norm_num)⟩
  have h := Real.log_le_self (by norm_num : 0 ≤ (2 : ℝ))
  rw [one_div, Real.log_inv, neg_neg]
  exact h.trans (cell_depth hk hz j)

theorem cell_subset_scale (q : ℕ) (hk : k ∈ scaleGrid p T) :
    scaleCell q k ⊆ marginScale q T 1 (1/4) p (gridCorner k) := by
  intro z hz
  have h0 : shift q (gridCorner k) ∈ scaleCell q k := by
    simp [scaleCell, shift, radial, Real.pi_pos.le]
  have he : radial (shift q (gridCorner k)) = gridCorner k := by ext; simp [radial, shift]
  refine ⟨fun j => ⟨by linarith [cell_depth hk hz j], abs_sub_le_iff.mpr ?_⟩,
    fun i => (hz.1 i).2, hz.2⟩
  simpa only [he] using And.intro (depth_diff T hz h0 j) (depth_diff T h0 hz j)

theorem cell_mem_ball {s : ℂ} (hs : s ≠ 0) (hk : k ∈ scaleGrid p (logLength s))
    (hz : z ∈ scaleCell q k) : logParam s z ∈ ball 0 1 :=
  logParam_mem_ball hs ⟨fun j => lt_of_lt_of_le (by norm_num) (cell_depth hk hz j),
    hz.2.trans_lt (by norm_num)⟩

theorem coordinate_ratio {s : ℂ} (hs : s ≠ 0)
    (hz : z ∈ scaleCell q k) (hw : w ∈ scaleCell q k) (j : Option (Fin p)) :
    ‖(logParam s w).1 j‖ ≤ 4 ^ p * ‖(logParam s z).1 j‖ := by
  rw [norm_logParam hs, norm_logParam hs]
  have he : Real.exp (p : ℝ) ≤ 4 ^ p := by
    rw [← mul_one (p : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _
  apply le_trans _ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [depth_diff (logLength s) hz hw j]

theorem model_ratio {s : ℂ} (hs : s ≠ 0)
    (hz : z ∈ scaleCell q k) (hw : w ∈ scaleCell q k) :
    modelWeight s (logParam s z) ≤ 4 ^ (2 * p) * modelWeight s (logParam s w) := by
  rw [modelWeight, modelWeight, mul_left_comm, Finset.mul_sum (a := (4 : ℝ) ^ (2 * p))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine Finset.sum_le_sum fun j _ => ?_
  have hn (x : LogSpace p q) : 0 < ‖(logParam s x).1 j‖ ^ 2 := by
    rw [norm_logParam hs]
    positivity
  rw [← div_eq_mul_inv, le_div_iff₀ (hn w), inv_mul_le_iff₀ (hn z),
    mul_comm (‖(logParam s z).1 j‖ ^ 2), Nat.mul_comm 2 p, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (coordinate_ratio hs hz hw j) _

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (G : S.AmbientMetric) (P : S.Polydisc)

/-- Cao's bound on W(z)/W(w), in a form which does not require attaining
the supremum on the half-open cell. -/
theorem weight_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ∀ k ∈ scaleGrid P.p (logLength (t / P.a)),
      ∀ z ∈ scaleCell P.q k, ∀ w ∈ scaleCell P.q k,
        weight G P t z ≤ C * 4 ^ (2 * P.p) * weight G P t w := by
  obtain ⟨c, hc, hb⟩ := weight_bounds G P
  refine ⟨c⁻¹ * c⁻¹, by positivity, fun t ht k hk z hz w hw => ?_⟩
  have hs := div_ne_zero ht P.a_ne
  have h₁ := (hb t ht z (cell_mem_ball hs hk hz)).2
  have h₂ := (hb t ht w (cell_mem_ball hs hk hw)).1
  let R := (4 : ℝ) ^ (2 * P.p)
  have h₃ := mul_le_mul_of_nonneg_left (model_ratio hs hz hw)
    (Nat.cast_nonneg (α := ℝ) (d - 1).factorial)
  rw [mul_left_comm] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (h₁.trans h₃) hc.le
  rw [mul_left_comm c R] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ R by positivity))
  rw [← mul_assoc] at h₅
  rw [mul_assoc (c⁻¹ * c⁻¹), ← mul_inv, le_inv_mul_iff₀ (by positivity)]
  exact h₅

end SmallEigenvalues.Scale
