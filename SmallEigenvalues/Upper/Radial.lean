module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-!
# The logarithmic annular cutoff of §2.3

On a normal complex line the transition runs from ε to √ε. We use the
maximum with ε in the formula to make the zero extension continuous
even at the origin. The untruncated smooth formula holds near the inner
circle, including on the circle itself.
-/

public section
noncomputable section

open Set Filter Metric Real
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper

/-- A single normal coordinate in the central test function. -/
@[expose] def radial (ε : ℝ) (z : ℂ) : ℝ :=
  smoothTransition ((log (max ε ‖z‖) - log ε) * 2 / (-log ε))

/-- A common bound, up to constants, for the derivative and the error
of replacing the cutoff by one in the partition of unity. -/
@[expose] def majorant (ε : ℝ) (z : ℂ) : ℝ :=
  1 / ((-log ε) * max ε ‖z‖)

variable {ε : ℝ} {z : ℂ}

theorem majorant_pos (hε : 0 < ε) (h₁ : ε < 1) (z : ℂ) : 0 < majorant ε z :=
  one_div_pos.mpr (mul_pos (neg_pos.mpr (log_neg hε h₁)) (lt_max_of_lt_left hε))

theorem radial_nonneg (ε : ℝ) (z : ℂ) : 0 ≤ radial ε z := smoothTransition.nonneg _

theorem radial_le_one (ε : ℝ) (z : ℂ) : radial ε z ≤ 1 := smoothTransition.le_one _

theorem radial_zero (hz : ‖z‖ ≤ ε) : radial ε z = 0 := by
  simp [radial, max_eq_left hz]

theorem radial_one (hε : 0 < ε) (h₁ : ε < 1) (hz : √ε ≤ ‖z‖) :
    radial ε z = 1 := by
  apply smoothTransition.one_of_one_le
  apply (one_le_div (neg_pos.mpr (log_neg hε h₁))).mpr
  have h := log_le_log (sqrt_pos.2 hε) (hz.trans (le_max_right ε _))
  rw [log_sqrt hε.le] at h
  linarith

theorem radial_param (z : ℂ) : ContinuousOn (fun ε => radial ε z) (Ioo (0 : ℝ) 1) := by
  intro ε h
  obtain ⟨hε, h₁⟩ := h
  have hL := (log_neg hε h₁).ne
  have hmax : max ε ‖z‖ ≠ 0 := (lt_max_of_lt_left hε).ne'
  apply ContinuousAt.continuousWithinAt
  unfold radial
  exact smoothTransition.continuousAt.comp
    (((((continuousAt_id.max continuousAt_const).log hmax).sub
      (continuousAt_id.log hε.ne')).mul continuousAt_const).div
        (continuousAt_id.log hε.ne').neg (neg_ne_zero.mpr hL))

private def profile (ε r : ℝ) := smoothTransition ((log r - log ε) * 2 / (-log ε))

private theorem radial_eq (hε : 0 < ε) (h₁ : ε < 1) (hz : z ≠ 0) :
    radial ε =ᶠ[𝓝 z] profile ε ∘ norm := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  rcases le_total ε ‖w‖ with h | h
  · simp only [radial, max_eq_right h, Function.comp_apply, profile]
  rw [radial_zero h, Function.comp_apply, profile]
  exact (smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (log_le_log (norm_pos_iff.mpr hw) h))
      (by norm_num)) (neg_nonneg.mpr (log_neg hε h₁).le))).symm

private theorem radial_eq_zero (hz : ‖z‖ < ε) : radial ε =ᶠ[𝓝 z] 0 := by
  filter_upwards [(continuous_norm.continuousAt (x := z)).eventually (gt_mem_nhds hz)] with w hw
  exact radial_zero (le_of_lt hw)

theorem radial_smooth (hε : 0 < ε) (h₁ : ε < 1) : ContDiff ℝ ∞ (radial ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases lt_or_ge ‖z‖ ε with hz | hz
  · exact contDiffAt_const.congr_of_eventuallyEq (radial_eq_zero hz)
  have hn := hε.trans_le hz
  apply ContDiffAt.congr_of_eventuallyEq _ (radial_eq hε h₁ (norm_pos_iff.mp hn))
  have h : ContDiffAt ℝ ∞ (norm : ℂ → ℝ) z := contDiffAt_id.norm ℝ (norm_pos_iff.mp hn)
  exact smoothTransition.contDiffAt.comp z ((((h.log hn.ne').sub
    contDiffAt_const).mul contDiffAt_const).div_const _)

theorem radial_error (hε : 0 < ε) (h₁ : ε < 1) (z : ℂ) :
    1 - radial ε z ≤ 2 * majorant ε z := by
  have hL := neg_pos.mpr (log_neg hε h₁)
  rcases le_or_gt (√ε) ‖z‖ with hz | hz
  · rw [radial_one hε h₁ hz, sub_self]
    exact mul_nonneg (by norm_num) (majorant_pos hε h₁ z).le
  have hp := sqrt_pos.mpr hε
  have he : ε ≤ √ε := by nlinarith [sq_sqrt hε.le]
  have hl := log_le_self (inv_nonneg.mpr hp.le)
  rw [log_inv, log_sqrt hε.le, ← one_div] at hl
  have hs := (le_div_iff₀ hp).mp hl
  apply (sub_le_self 1 (radial_nonneg ε z)).trans
  rw [majorant, ← mul_div_assoc, mul_one]
  exact (one_le_div (mul_pos hL (lt_max_of_lt_left hε))).mpr
    ((mul_le_mul_of_nonneg_left (max_le he hz.le) hL.le).trans (by linarith))

/-- The constant is independent of the shrinking annulus. -/
theorem radial_derivative :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ z : ℂ,
      ‖fderiv ℝ (radial ε) z‖ ≤ B * majorant ε z := by
  obtain ⟨A, hA⟩ := smoothTransition.exists_forall_norm_deriv_le
  let B := max 1 A
  have hB : 0 < B := lt_max_of_lt_left zero_lt_one
  have hb (x : ℝ) : ‖deriv smoothTransition x‖ ≤ B := (hA x).trans (le_max_right _ _)
  refine ⟨B * 2, by positivity, fun ε hε h₁ z => ?_⟩
  rcases lt_or_ge ‖z‖ ε with hz | hz
  · rw [(radial_eq_zero hz).fderiv_eq (𝕜 := ℝ)]
    simp only [fderiv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg hB.le (by norm_num)) (majorant_pos hε h₁ z).le
  have hp := hε.trans_le hz
  have hn : DifferentiableAt ℝ (norm : ℂ → ℝ) z :=
    differentiableAt_id.norm ℝ (norm_pos_iff.mp hp)
  let u := (log ‖z‖ - log ε) * 2 / (-log ε)
  have hd : DifferentiableAt ℝ smoothTransition u :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  have h : HasDerivAt (profile ε)
      (deriv smoothTransition u * (‖z‖⁻¹ * 2 / (-log ε))) ‖z‖ :=
    hd.hasDerivAt.comp ‖z‖ ((((hasDerivAt_log hp.ne').sub_const (log ε)).mul_const 2).div_const (-log ε))
  rw [(radial_eq hε h₁ (norm_pos_iff.mp hp)).fderiv_eq (𝕜 := ℝ),
    (h.comp_hasFDerivAt z hn.hasFDerivAt).fderiv, norm_smul, norm_mul]
  have hL := neg_pos.mpr (log_neg hε h₁)
  have hnorm : ‖fderiv ℝ (norm : ℂ → ℝ) z‖ ≤ 1 :=
    by simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm)
  apply (mul_le_of_le_one_right (by positivity) hnorm).trans
  apply (mul_le_mul_of_nonneg_right (hb u) (norm_nonneg _)).trans
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹ * 2 / (-log ε)), majorant,
      max_eq_right hz]
  exact le_of_eq (by ring)

end SmallEigenvalues.Upper
