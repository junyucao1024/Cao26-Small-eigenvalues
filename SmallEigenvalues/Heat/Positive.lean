module

public import SmallEigenvalues.Heat.Weak

/-!
# Positivity and the maximum principle for the heat operator

The lower bound on the projected evolution tends to zero as the
cutoff is removed. We use nonnegative smooth tests first in one
variable, then in the other, to obtain pointwise positivity.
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

theorem positive_test (ht : 0 < t) (hf : Smooth n f) (hp : 0 ≤ f)
    (hu : Smooth n u) (hq : 0 ≤ u) : 0 ≤ pair g (action B t f) u := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  have he (x : M) : u x ≤ |A| :=
    (le_abs_self _).trans ((hA x (mem_univ _)).trans (le_abs_self _))
  have hl : Tendsto (fun m => -|A| * (mass g (evolve B m f 0) - ∫ x, f x ∂g.volume))
      atTop (𝓝 0) := by
    simpa using ((mass_limit B hf hp).sub_const (∫ x, f x ∂g.volume)).const_mul (-|A|)
  have hr : Tendsto (fun m => pair g (evolve B m f t) u)
      atTop (𝓝 (pair g (action B t f) u)) := by
    simp only [evolve_pair B _ _ _ hu]
    exact (h.tested ht hf.continuous hu.continuous).tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact positivity_error B hm f hu.continuous hq (abs_nonneg A) he ht.le

theorem positive_action (ht : 0 < t) (hf : Smooth n f) (hp : 0 ≤ f) (x : M) :
    0 ≤ action B t f x := by
  have hc := h.action_cont ht hf.continuous
  apply Poisson.lower_of_smooth n (Poisson.integrable g hc) hc.continuousAt
  intro u hu hq
  rw [zero_mul]
  exact h.positive_test ht hf hp hu hq

theorem positive (ht : 0 < t) (x y : M) : 0 ≤ kernel B 0 t x y := by
  have hc := h.continuous 0 ht x
  apply Poisson.lower_of_smooth n (Poisson.integrable g hc) hc.continuousAt
  intro f hf hp
  rw [zero_mul]
  change 0 ≤ pair g (kernel B 0 t x) f
  rw [Spectral.pair_comm]
  exact h.positive_action ht hf hp x

theorem max_principle (ht : 0 < t) (x : M) (hf : Continuous f) (ha : ∀ y, |f y| ≤ A) :
    |action B t f x| ≤ A := by
  have hc := h.continuous 0 ht x
  have he : (∫ y, A * kernel B 0 t x y ∂g.volume) = A := by
    rw [integral_const_mul, h.normalized ht, mul_one]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (Poisson.integrable g (hf.mul hc)).abs (Poisson.integrable g (continuous_const.mul hc))
    (fun y => ?_)).trans_eq he)
  change |f y * kernel B 0 t x y| ≤ A * kernel B 0 t x y
  rw [abs_mul, abs_of_nonneg (h.positive ht x y)]
  exact mul_le_mul_of_nonneg_right (ha y) (h.positive ht x y)

end Control

end SmallEigenvalues.Heat
