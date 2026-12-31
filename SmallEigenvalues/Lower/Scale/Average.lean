module

import Mathlib.Analysis.Real.Pi.Bounds
public import SmallEigenvalues.Lower.Scale.Cell

/-!
# From the logarithmic average to the induced volume average

Each half-open cell contains a ball of fixed radius, so the uniform
integral bound from Li's Corollary 2.8 gives a uniform average bound.
To compare averages we integrate the two-point distortion inequality
in one variable, then in the other. This also works for singular
potentials taking the value minus infinity.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped ENNReal Topology

namespace SmallEigenvalues.Scale

/-- Two integrations replace the supremum and infimum over a scale. -/
theorem change_average {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {U : Set Y} (hU : MeasurableSet U) (h0 : μ U ≠ 0) (htop : μ U ≠ ⊤)
    {f W : Y → ℝ≥0∞} {A D : ℝ≥0∞} (hD : D ≠ ⊤) (hA : A ≠ ⊤)
    (hf : (∫⁻ z in U, f z ∂μ) ≤ A * μ U)
    (hw : ∀ z ∈ U, ∀ w ∈ U, W z ≤ D * W w) (hfin : ∀ z ∈ U, W z ≠ ⊤) :
    (∫⁻ z in U, W z * f z ∂μ) ≤ D * A * ∫⁻ z in U, W z ∂μ := by
  have h (w) (hw' : w ∈ U) :
      (∫⁻ z in U, W z * f z ∂μ) ≤ D * (A * μ U) * W w := by
    calc
      _ ≤ ∫⁻ z in U, (D * W w) * f z ∂μ :=
        setLIntegral_mono' hU fun z hz => mul_le_mul_left (hw z hz w hw') _
      _ ≤ D * W w * (A * μ U) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hD (hfin w hw'))]
        exact mul_le_mul_right hf _
      _ = _ := mul_right_comm _ _ _
  have h' := setLIntegral_mono' (μ := μ) (f := fun _ =>
    ∫⁻ z in U, W z * f z ∂μ) (g := fun w => D * (A * μ U) * W w) hU h
  rw [setLIntegral_const, lintegral_const_mul' _ _
    (ENNReal.mul_ne_top hD (ENNReal.mul_ne_top hA htop))] at h'
  calc
    _ = ((∫⁻ z in U, W z * f z ∂μ) * μ U) * (μ U)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel h0 htop, mul_one]
    _ ≤ _ := (mul_le_mul_left h' _).trans_eq (by
      rw [← mul_assoc D, mul_right_comm (D * A), mul_assoc, ENNReal.mul_inv_cancel h0 htop, mul_one])

variable {p q : ℕ}

/-- A ball contained in the cell, including in complex dimension zero. -/
theorem cell_ball (q : ℕ) (k : Option (Fin p) → ℕ) :
    ball (shift q (fun i => gridCorner k i + 1/2)) (1/4) ⊆ scaleCell q k := by
  intro z hz
  let x := shift q (fun i => gridCorner k i + 1/2)
  have h : ‖z - x‖ < 1/4 := by rwa [← dist_eq_norm]
  rw [Prod.norm_def, max_lt_iff, Prod.fst_sub, Prod.snd_sub] at h
  refine ⟨fun i => ?_, by simpa [x, shift] using h.2.le⟩
  have hi := (norm_le_pi_norm (z.1 - x.1) i).trans h.1.le
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hi)
  have hm := (Complex.abs_im_le_norm _).trans hi
  simp only [x, shift, Pi.sub_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hr hm
  exact ⟨⟨by unfold radial; linarith, by unfold radial; linarith⟩,
    hm.trans (by linarith [Real.pi_gt_three])⟩

theorem cell_volume (p q : ℕ) :
    ∃ V : ℝ, 0 < V ∧ ∀ k : Option (Fin p) → ℕ,
      ENNReal.ofReal V ≤ volume (scaleCell q k) ∧ volume (scaleCell q k) < ⊤ := by
  let μ : Measure (LogSpace p q) := volume
  let : μ.IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin p → ℂ)) (volume : Measure (Fin q → ℂ))
  have hv : 0 < μ.real (ball 0 (1/4)) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num : (0:ℝ) < 1/4)).ne'
      measure_ball_lt_top.ne
  refine ⟨_, hv, fun k => ⟨?_, ?_⟩⟩
  · apply le_trans _ (measure_mono (cell_ball q k))
    change ENNReal.ofReal (μ.real _) ≤ μ (ball _ _)
    rw [Measure.addHaar_ball_center, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  · exact (measure_mono (scaleCell_subset q k)).trans_lt
      ((isCompact_logBox p q).image (continuous_const.add continuous_id)).measure_lt_top

variable {X : Type*} [TopologicalSpace X] [T2Space X] {M : Model X} {c : Chart X}

/-- Uniform version of the local log-measure average in the proof of
the rescaled Skoda estimate. -/
theorem log_average (hc : c ∈ M.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α, ∀ k ∈ scaleGrid c.p (c.length t),
        (∫⁻ z in scaleCell c.q k, Skoda.exponentialWeight β (u (c.lift t z))) ≤
          ENNReal.ofReal A * volume (scaleCell c.q k) := by
  obtain ⟨α, B, hα, hB, hb⟩ := M.uniform_marginScale hc zero_lt_one
    (by norm_num : (1:ℝ)/4 < 1) (Nat.cast_nonneg c.p)
  obtain ⟨V, hV, hv⟩ := cell_volume c.p c.q
  refine ⟨α, B / V, hα, div_pos hB hV, ?_⟩
  filter_upwards [hb] with t ht
  intro u hu β hβ k hk
  have hd := (mem_scaleGrid.mp hk).2
  have h := (ht u hu β hβ (gridCorner k)
    (fun j => le_trans (by positivity) (hd j))).2
  apply ((lintegral_mono_set (cell_subset_scale c.q hk)).trans h).trans
  apply le_trans _ (mul_le_mul_right (hv k).1 _)
  rw [← ENNReal.ofReal_mul (div_pos hB hV).le, div_mul_cancel₀ B hV.ne']

end SmallEigenvalues.Scale
