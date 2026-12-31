module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Choice of direction, time and cutoff scale

Write T = |s| and ε = T^(1/(4ν)). For speed C/ε^ν and Lipschitz
constant C/ε^(2ν), the displacement bound is C T^(3/4) and the
bound for the differential is 2C T^(1/2).
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Upper.Flow

@[expose] def direction (s : ℂ) : ℂ := ‖s‖⁻¹ • s

@[expose] def radius (ν : ℕ) (s : ℂ) : ℝ := ‖s‖ ^ (1 / (4 * (ν : ℝ)))

variable {s : ℂ} {ν : ℕ}

theorem norm_direction (hs : s ≠ 0) : ‖direction s‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)

@[simp] theorem direction_time (s : ℂ) : ‖s‖ • direction s = s := by
  by_cases hs : s = 0
  · simp [hs]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hs) s

theorem radius_pos (ν : ℕ) (hs : s ≠ 0) : 0 < radius ν s :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hs) _

theorem radius_lt_one (hν : 0 < ν) (hs : ‖s‖ < 1) : radius ν s < 1 :=
  Real.rpow_lt_one (norm_nonneg _) hs (by positivity)

theorem time_eq (hν : 0 < ν) (s : ℂ) : (radius ν s ^ ν) ^ 4 = ‖s‖ := by
  rw [radius, ← Real.rpow_mul_natCast (norm_nonneg _),
    ← Real.rpow_mul_natCast (norm_nonneg _)]
  rw [show 1 / (4 * (ν : ℝ)) * ν * ↑(4 : ℕ) = 1 by push_cast; field_simp, Real.rpow_one]

theorem sqrt_time (hν : 0 < ν) (s : ℂ) : (radius ν s ^ ν) ^ 2 = √‖s‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [← pow_mul, Real.sq_sqrt (norm_nonneg _)]
  exact time_eq hν s

theorem displacement_time (hν : 0 < ν) (s : ℂ) :
    (radius ν s ^ ν) ^ 3 = ‖s‖ ^ (3 / 4 : ℝ) := by
  rw [radius, ← Real.rpow_mul_natCast (norm_nonneg _),
    ← Real.rpow_mul_natCast (norm_nonneg _)]
  congr 1
  push_cast
  field_simp

theorem log_radius (ν : ℕ) (hs : s ≠ 0) :
    Real.log (radius ν s) = Real.log ‖s‖ / (4 * ν) := by
  rw [radius, Real.log_rpow (norm_pos_iff.mpr hs)]
  ring

theorem radius_tendsto (hν : 0 < ν) : Tendsto (radius ν) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hp : 0 < 1 / (4 * (ν : ℝ)) := by positivity
  have hc : Continuous (radius ν) :=
    (Real.continuous_rpow_const hp.le).comp continuous_norm
  have he : radius ν 0 = 0 := by rw [radius, norm_zero, Real.zero_rpow hp.ne']
  simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))

theorem eventually_radius (hν : 0 < ν) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ 0 < radius ν s ∧ radius ν s < 1 := by
  filter_upwards [self_mem_nhdsWithin, (radius_tendsto hν).eventually (gt_mem_nhds zero_lt_one)]
    with s hs hr
  exact ⟨hs, radius_pos ν hs, hr⟩

/-- Uniform smallness for fixed C. -/
theorem eventually_short (hν : 0 < ν) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      C / radius ν s ^ ν * ‖s‖ < radius ν s / 8 ∧
      C / (radius ν s ^ ν) ^ 2 * ‖s‖ ≤ 1/4 := by
  have ht : Tendsto (fun s : ℂ => C * √‖s‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℂ => C * √‖s‖) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ) |>.tendsto
  filter_upwards [eventually_radius hν, ht.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/8))] with s hs h
  let r := radius ν s ^ ν
  have hr : 0 < r := pow_pos hs.2.1 _
  have hr' : r ≤ radius ν s := pow_le_of_le_one hs.2.1.le hs.2.2.le hν.ne'
  have hh : C * r ^ 2 < 1 / 8 := by unfold r; rw [sqrt_time hν s]; exact h
  have hT : r ^ 4 = ‖s‖ := time_eq hν s
  constructor
  · calc
      C / r * ‖s‖ = C * r ^ 2 * r := by rw [← hT]; field_simp
      _ < 1 / 8 * r := mul_lt_mul_of_pos_right hh hr
      _ ≤ _ := by linarith
  · calc
      C / r ^ 2 * ‖s‖ = C * r ^ 2 := by rw [← hT]; field_simp
      _ ≤ 1/4 := by linarith

end SmallEigenvalues.Upper.Flow
