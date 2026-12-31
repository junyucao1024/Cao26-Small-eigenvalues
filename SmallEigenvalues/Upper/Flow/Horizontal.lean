module

public import SmallEigenvalues.Upper.Flow.Dual

/-!
# The horizontal lift of a constant base velocity

In real coordinates the vector field for a direction ξ of unit modulus
is ξΘ. We use the ambient Hermitian Cauchy-Schwarz inequality to bound
the operator norm of dπ in terms of the exact denominator of Θ.
-/

public section
noncomputable section

open Set Filter Metric Matrix
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff ComplexOrder

namespace SmallEigenvalues.Upper.Flow

theorem real_base {p q : ℕ} (a : ℂ) (z : Ambient p q) :
    fderiv ℝ (productMap a) z = (base a z).restrictScalars ℝ :=
  (((smooth_product a).differentiable (by simp) z).hasFDerivAt.restrictScalars ℝ).fderiv

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (h : S.KahlerPotentials) (P : S.Polydisc) {z : Ambient P.p P.q}

/-- The squared length of dπ in the dual ambient metric. -/
@[expose] def denom (z : Ambient P.p P.q) : ℂ := base P.a z (sharp h P z)

/-- The real vector field in the base direction ξ, in complex coordinates. -/
@[expose] def horizontal (ξ : ℂ) (z : Ambient P.p P.q) : Ambient P.p P.q :=
  (ξ / denom h P z) • sharp h P z

theorem form_length (hz : z ∈ ball 0 1) (v : Ambient P.p P.q) :
    star (coords v) ⬝ᵥ (h.matrix P z *ᵥ coords v) = (h.metric.lengthSq P z v : ℂ) := by
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · exact (h.posDef P (ball_subset_closedBall hz)).isHermitian.im_star_dotProduct_mulVec_self _

theorem denom_eq (hz : z ∈ ball 0 1) :
    denom h P z = (h.metric.lengthSq P z (sharp h P z) : ℂ) := by
  have he := pairing h P hz (sharp h P z)
  rw [form_length h P hz] at he
  have h' := congrArg star he.symm
  rw [star_star, Complex.star_def, Complex.conj_ofReal] at h'
  exact h'

theorem denom_nonneg (hz : z ∈ ball 0 1) : 0 ≤ denom h P z := by
  rw [denom_eq h P hz, ← form_length h P hz]
  exact (h.posDef P (ball_subset_closedBall hz)).posSemidef.dotProduct_mulVec_nonneg _

theorem cauchy (hz : z ∈ ball 0 1) (v : Ambient P.p P.q) :
    ‖base P.a z v‖ ^ 2 ≤ h.metric.lengthSq P z v * ‖denom h P z‖ := by
  have hh := (h.posDef P (ball_subset_closedBall hz)).star_dotProduct_mulVec_mul_le
    (coords v) (coords (sharp h P z))
  rw [pairing h P hz v, form_length h P hz, form_length h P hz, ← denom_eq h P hz] at hh
  have hn := denom_nonneg h P hz
  have hreal : (denom h P z).re = ‖denom h P z‖ := by
    rw [denom_eq h P hz] at hn ⊢
    rw [Complex.ofReal_re, Complex.norm_real]
    exact (Real.norm_of_nonneg (Complex.le_def.mp hn).1).symm
  rw [star_star, Complex.star_def, Complex.mul_conj] at hh
  simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, hreal] using (Complex.le_def.mp hh).1

/-- The two inequalities use the same comparison constant. -/
theorem denominator_bounds :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ ball 0 1,
      ‖sharp h P z‖ ^ 2 ≤ B * ‖denom h P z‖ ∧
      ‖base P.a z‖ ^ 2 ≤ B * ‖denom h P z‖ := by
  obtain ⟨B, hB, hb⟩ := h.metric.bounds P
  have hB' := zero_le_one.trans hB
  refine ⟨B, hB, fun z hz => ⟨?_, ?_⟩⟩
  · apply (hb z (ball_subset_closedBall hz) _).1.trans
    rw [denom_eq h P hz, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hB'
  · rw [← Real.le_sqrt (by positivity) (by positivity)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_right_comm]
    exact (cauchy h P hz v).trans (mul_le_mul_of_nonneg_right
      (hb z (ball_subset_closedBall hz) v).2 (norm_nonneg _))

theorem denom_ne (hz : z ∈ ball 0 1) (hr : base P.a z ≠ 0) : denom h P z ≠ 0 := by
  obtain ⟨_, _, hb⟩ := denominator_bounds h P
  intro he
  have hh := (hb z hz).2
  rw [he, norm_zero, mul_zero] at hh
  exact (sq_pos_of_pos (norm_pos_iff.mpr hr)).not_ge hh

theorem projects (ξ : ℂ) (hz : z ∈ ball 0 1) (hr : base P.a z ≠ 0) :
    fderiv ℝ (productMap P.a) z (horizontal h P ξ z) = ξ := by
  rw [real_base]
  change base P.a z _ = _
  rw [horizontal, map_smul, smul_eq_mul]
  exact div_mul_cancel₀ ξ (denom_ne h P hz hr)

theorem smooth_denom (hz : z ∈ ball 0 1) : ContDiffAt ℝ ∞ (denom h P) z := by
  have he := (((smooth_product (p := P.p) (q := P.q) P.a).restrict_scalars ℝ).fderiv_right
    (m := ∞) (by simp)).contDiffAt.clm_apply (smooth_sharp h P hz)
  simp_rw [real_base] at he
  exact he

theorem smooth_horizontal (ξ : ℂ) (hz : z ∈ ball 0 1) (hr : base P.a z ≠ 0) :
    ContDiffAt ℝ ∞ (horizontal h P ξ) z := by
  unfold horizontal
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.mul ((smooth_denom h P hz).inv
    (denom_ne h P hz hr))).smul (smooth_sharp h P hz)

theorem denom_change (R : S.Polydisc) {w : Ambient R.p R.q} (hz : z ∈ ball 0 1)
    (hw : w ∈ ball 0 1) (he : R.map w = P.map z) :
    denom h R w = denom h P z := by
  rw [denom, ← sharp_change h P R hz hw he]
  exact P.transition_fderiv_productMap R hz hw he _

theorem horizontal_change (ξ : ℂ) (R : S.Polydisc) {w : Ambient R.p R.q}
    (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1) (he : R.map w = P.map z) :
    fderiv ℂ (R.map.symm ∘ P.map) z (horizontal h P ξ z) = horizontal h R ξ w := by
  rw [horizontal, horizontal, map_smul, sharp_change h P R hz hw he, denom_change h P R hz hw he]

end SmallEigenvalues.Upper.Flow
