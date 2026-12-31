module

public import SmallEigenvalues.Heat.Abel
import SmallEigenvalues.Lower.Eigenfunction

/-!
# Identifying the high and low parts of a Green function

For a row of the given Green function its defining distributional
identity determines each Fourier coefficient. Apply heat regularization
to that row, split at N, then pass to the pointwise limit away from the
pole. This proof uses no a priori estimate for the Poisson equation.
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

theorem row_mode (B : Eigenbasis g) (hf : Poisson.Row g g.volume x f) (i : ℕ) :
    pair g f (B.vec i) = B.vec i x / B.value i := by
  rcases i.eq_zero_or_pos with hi | hi
  · rw [hi, B.value_zero, div_zero, orth_zero B hf.zero]
  have hp := B.value_pos hi
  have he := hf.test _ (B.smooth i)
  simp only [B.equation, Pi.smul_apply, smul_eq_mul, average_eq,
    (B.isEigenfunction i).mean_zero hp.ne', mul_zero, zero_sub] at he
  simp_rw [mul_left_comm (f _) (-B.value i), integral_const_mul] at he
  rw [pair, eq_div_iff hp.ne']
  linarith

namespace Control

variable (h : Control B S)
include h

theorem green_series (hf : Poisson.Row g g.volume x f) (ht : 0 < t) (y : M) :
    HasSum (fun i => term B t x y i / B.value i) (action B t f y) := by
  refine (h.integrate 0 ht y hf.finite).congr_fun fun i => ?_
  change term B t x y i / B.value i = exp (-B.value i * t) * B.vec i y * pair g f (B.vec i)
  rw [row_mode B hf, term]
  ring

theorem separated (hf : Poisson.Row g g.volume x f) (hN : 0 < N) (ht : 0 < t) (y : M) :
    action B t f y = (∑ i ∈ Finset.Ico 1 N, term B t x y i / B.value i) +
      ∑' i, term B t x y (i + N) / B.value (i + N) := by
  have hs := h.green_series hf ht y
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add N,
    ← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one, B.value_zero, div_zero, zero_add]

theorem decomposition (hf : Poisson.Row g g.volume x f) (hy : ContinuousAt f y)
    (hN : 0 < N) (hxy : x ≠ y) : f y = low B N x y + high B N x y := by
  have hc : Continuous (fun t => ∑ i ∈ Finset.Ico 1 N, term B t x y i / B.value i) := by
    unfold term
    fun_prop
  have hl : Tendsto (fun t => ∑ i ∈ Finset.Ico 1 N, term B t x y i / B.value i)
      (𝓝[>] 0) (𝓝 (low B N x y)) := by
    simpa only [low, term, mul_zero, exp_zero, one_mul] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine tendsto_nhds_unique (h.approximate hf.finite hy) ((hl.add (h.abel hN hxy)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.separated hf hN ht y).symm

/-- Combine the two estimates on one smooth fibre. The logarithm is
introduced only after bounding the high-frequency kernel uniformly. -/
theorem green_bound (hf : Poisson.Row g g.volume x f) (hy : ContinuousAt f y)
    (hN : 0 < N) (hxy : x ≠ y) (hg : 0 < γ) (hval : γ ≤ B.value N)
    (hu : Bounded B N U) (hl : |low B N x y| ≤ A) :
    -(A + (N * U ^ 2 + bound n S 1 / γ)) ≤ f y := by
  rw [h.decomposition hf hy hN hxy, neg_add]
  exact add_le_add (abs_le.mp hl).1 (h.high_lower hN hg hval hu hxy)

end Control

end SmallEigenvalues.Heat
