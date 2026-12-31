module

public import SmallEigenvalues.Heat.OffDiagonal

/-!
# Heat regularization of a Green row at a point of continuity

The L¹ datum may have a singularity elsewhere. The small-time bound
off a neighbourhood of the point makes its contribution tend to zero.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {N m k : ℕ} {B : Eigenbasis g} {S c γ U t : ℝ} {x y : M}

variable [ConnectedSpace M]

namespace Control

variable (h : Control B S)
include h

theorem approximate (hf : Integrable f g.volume) (hx : ContinuousAt f x) :
    Tendsto (fun t => action B t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let U := {z | |f z - f x| < ε / 2}
  have hu : U ∈ 𝓝 x := by
    have hu' := hx.eventually (Metric.ball_mem_nhds (f x) (half_pos hε))
    change ∀ᶠ z in 𝓝 x, |f z - f x| < ε / 2
    simpa only [Metric.mem_ball, Real.dist_eq] using hu'
  obtain ⟨C, hc, he⟩ := h.off_diagonal x hu
  let I := ∫ z, |f z - f x| ∂g.volume
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t * I < ε / 2 := by
    have ht : ContinuousAt (fun t => C * t * I) (0 : ℝ) := by fun_prop
    exact (ht.eventually (gt_mem_nhds (by simpa using half_pos hε))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hs, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)]
    with t ht hp ht'
  let H := kernel B 0 t x
  have hh : Continuous H := h.continuous 0 hp x
  have h₀ : (∫ z, f x * H z ∂g.volume) = f x := by
    rw [integral_const_mul, h.normalized hp, mul_one]
  have eq : action B t f x - f x = ∫ z, (f z - f x) * H z ∂g.volume := by
    simp only [sub_mul]
    rw [integral_sub (Poisson.mul_integrable hf hh)
      ((Poisson.integrable g hh).const_mul (f x)), h₀]
    rfl
  have hi : Integrable (fun z => |f z - f x|) g.volume := (hf.sub (integrable_const _)).abs
  have hj := (Poisson.integrable g hh).const_mul (ε / 2)
  have hk := hi.const_mul (C * t)
  have hl : (∫ z, ε / 2 * H z + C * t * |f z - f x| ∂g.volume) < ε := by
    rw [integral_add hj hk, integral_const_mul, integral_const_mul, h.normalized hp]
    change ε / 2 * 1 + C * t * I < ε
    linarith
  rw [Real.dist_eq, eq]
  refine lt_of_le_of_lt (abs_integral_le_integral_abs.trans (integral_mono
    (Poisson.mul_integrable (hf.sub (integrable_const _)) hh).abs (hj.add hk) ?_)) hl
  intro z
  change |(f z - f x) * H z| ≤ ε / 2 * H z + C * t * |f z - f x|
  have hz : 0 ≤ H z := h.positive hp x z
  rw [abs_mul, abs_of_nonneg hz]
  by_cases hu' : z ∈ U
  · exact (mul_le_mul_of_nonneg_right (le_of_lt hu') hz).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc (le_of_lt hp)) (abs_nonneg _)))
  · rw [mul_comm |f z - f x|]
    exact (mul_le_mul_of_nonneg_right (he _ hp ht' _ hu') (abs_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le hz))

end Control

end SmallEigenvalues.Heat
