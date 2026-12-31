module

public import SmallEigenvalues.Heat.Rapid
public import SmallEigenvalues.Heat.Decomposition
import SmallEigenvalues.Green.Volume

/-!
# Undamped Green series against smooth test functions

The off-diagonal heat integral agrees almost everywhere with an
integrable row. Testing the raw spectral series against a smooth
function is justified by absolute convergence. The convergence
statement does not require a dimension restriction.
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

/-- Testing the full unregularized series. The zeroth summand vanishes. -/
theorem full_distribution (hf : Poisson.Row g g.volume x f) (hu : Smooth n u) :
    HasSum (fun i => B.vec i x * pair g u (B.vec i) / B.value i) (pair g f u) := by
  obtain ⟨a, ha, hb⟩ := h.smooth_majorant hu
  have hh := test_series (F := fun i y => pair g u (B.vec i) * B.vec i y) hf.finite ha
    (fun i => (continuous_const.mul (B.smooth i).continuous).aestronglyMeasurable) hb
    (q := u) (h.smooth_series hu)
  refine hh.congr_fun fun i => ?_
  rw [mul_div_right_comm, ← row_mode B hf, pair, ← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem high_ae (hf : Poisson.Row g g.volume x f) (hc : ∀ y, x ≠ y → ContinuousAt f y)
    (hN : 0 < N) : high B N x =ᵐ[g.volume] f - low B N x := by
  have ha : ∀ᵐ y ∂g.volume, y ≠ x := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using Green.volume_singleton g h.dim x
  filter_upwards [ha] with y hy
  rw [Pi.sub_apply, h.decomposition hf (hc _ hy.symm) hN hy.symm, add_sub_cancel_left]

theorem high_finite (hf : Poisson.Row g g.volume x f) (hc : ∀ y, x ≠ y → ContinuousAt f y)
    (hN : 0 < N) : Integrable (high B N x) g.volume :=
  (hf.finite.sub (Poisson.integrable g (low_continuous B N x))).congr (h.high_ae hf hc hN).symm

theorem distribution (hf : Poisson.Row g g.volume x f) (hc : ∀ y, x ≠ y → ContinuousAt f y)
    (hN : 0 < N) (hu : Smooth n u) :
    HasSum (fun i => B.vec (i + N) x * pair g u (B.vec (i + N)) / B.value (i + N))
      (pair g (high B N x) u) := by
  have hh := (hasSum_nat_add_iff' N).mpr (h.full_distribution hf hu)
  rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one, B.value_zero,
    div_zero, zero_add, ← low_test B N hu x] at hh
  convert hh using 1
  rw [pair, pair, ← integral_sub (Poisson.mul_integrable hf.finite hu.continuous)
    (Poisson.mul_integrable (Poisson.integrable g (low_continuous B N x)) hu.continuous)]
  refine integral_congr_ae ?_
  filter_upwards [h.high_ae hf hc hN] with y hy
  simp only [hy, Pi.sub_apply, sub_mul]

end Control

end SmallEigenvalues.Heat
