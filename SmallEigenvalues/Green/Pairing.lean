module

public import SmallEigenvalues.Green.Limit
public import SmallEigenvalues.Poisson.Row

/-!
# Pairing the limiting kernel against continuous functions

Near the pole a test vanishing there is small and the integral
norms are uniformly bounded. Away from the pole we have uniform
convergence. For a general test we keep track of the possible
contribution concentrated at the pole.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {p a z : Space n} {r R T : ℝ} {x y : M} {u f : M → ℝ}
    {W : Set (Space n)}

    [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : KahlerForm n M} {U : Set M} {F : ℕ → M → ℝ}

variable {P : ℕ → M → ℝ} {k : M → ℝ}

namespace Kernel

variable (h : Kernel g x T P k)
include h

theorem pairing (hf : Continuous f) (hx : f x = 0) :
    Tendsto (fun i => ∫ z, P i z * f z ∂g.volume) atTop (𝓝 (∫ z, k z * f z ∂g.volume)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let B := T + (∫ z, |k z| ∂g.volume) + ∫ z, |f z| ∂g.volume
  have ht : 0 ≤ T := (integral_nonneg (fun _ => abs_nonneg _)).trans (h.bound 0)
  have hB : 0 ≤ B := add_nonneg (add_nonneg ht (integral_nonneg fun _ => abs_nonneg _))
    (integral_nonneg fun _ => abs_nonneg _)
  let δ := ε / (B + 1)
  have hd : 0 < δ := div_pos hε (by positivity)
  let U := {z | δ ≤ |f z|}
  have hc : IsCompact U := (isClosed_le continuous_const hf.abs).isCompact
  have hU : x ∉ U := not_le.mpr (by rwa [hx, abs_zero] : |f x| < δ)
  filter_upwards [h.uniform hc hU hd] with i hi
  have hp := Poisson.integrable g (h.smooth i).continuous
  have hj := Poisson.integrable g hf
  have h₁ := Poisson.mul_integrable hp hf
  have h₂ := Poisson.mul_integrable h.finite hf
  rw [Real.dist_eq, ← integral_sub h₁ h₂]
  refine abs_integral_le_integral_abs.trans_lt ?_
  calc
    _ ≤ ∫ z, δ * (|P i z| + |k z| + |f z|) ∂g.volume := by
      apply integral_mono (h₁.sub h₂).abs (((hp.abs.add h.finite.abs).add hj.abs).const_mul δ)
      intro z
      change |P i z * f z - k z * f z| ≤ δ * (|P i z| + |k z| + |f z|)
      rw [← sub_mul, abs_mul]
      by_cases hz : z ∈ U
      · exact (mul_le_mul_of_nonneg_right (hi z hz) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hd.le)
      · rw [mul_comm]
        exact mul_le_mul (le_of_not_ge hz)
          ((abs_sub _ _).trans (le_add_of_nonneg_right (abs_nonneg _))) (abs_nonneg _) hd.le
    _ ≤ δ * B := by
      rw [integral_const_mul, integral_add (f := fun z => |P i z| + |k z|)
        (hp.abs.add h.finite.abs) hj.abs,
        integral_add hp.abs h.finite.abs]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left (h.bound i) _) _) hd.le
    _ < ε := (mul_lt_mul_of_pos_left (lt_add_one B) hd).trans_eq
      (div_mul_cancel₀ _ (by positivity : B + 1 ≠ 0))

theorem defect {v : M → ℝ} (hf : Continuous f) (hv : Poisson.Weak g f v) :
    (∫ z, k z * f z ∂g.volume) - (∫ z, k z ∂g.volume) * f x = v x := by
  have ht := h.pairing (f := fun z => f z - f x) (hf.sub continuous_const) (sub_self _)
  have he (i : ℕ) : (∫ z, P i z * (f z - f x) ∂g.volume) =
      ∫ z, f z * P i z ∂g.volume := by
    have hi := Poisson.integrable g (h.smooth i).continuous
    simp_rw [mul_sub]
    rw [integral_sub (Poisson.mul_integrable hi hf) (hi.mul_const _), integral_mul_const,
      h.zero, zero_mul, sub_zero]
    simp_rw [mul_comm (f _)]
  simp_rw [he] at ht
  have hh := tendsto_nhds_unique ht (h.test f v hv)
  simp_rw [mul_sub] at hh
  rwa [integral_sub (Poisson.mul_integrable h.finite hf) (h.finite.mul_const _),
    integral_mul_const] at hh

end Kernel

end SmallEigenvalues.Green
