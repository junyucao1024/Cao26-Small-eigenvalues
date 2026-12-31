module

public import SmallEigenvalues.Heat.Time

/-!
# Smooth initial values and rapid localization

The time derivative is bounded by the sup norm of the initial
Laplacian. Testing against smooth functions identifies the time-zero
limit. Iterating on successive Laplacians then gives arbitrarily high
order decay wherever the initial function vanishes locally.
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

private theorem abs_test (g : KahlerForm n M) (hf : Continuous f) (hu : Continuous u)
    (hp : 0 ≤ u) (h : ∀ x, |f x| ≤ A) : |pair g f u| ≤ A * ∫ y, u y ∂g.volume := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (Poisson.integrable g (hf.mul hu)).abs
    (Poisson.integrable g (continuous_const.mul hu)) fun x => ?_)
  change |f x * u x| ≤ A * u x
  rw [abs_mul, abs_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_right (h x) (hp x)

theorem abs_of_tests (g : KahlerForm n M) (hf : Continuous f) (x : M)
    (h : ∀ u, Smooth n u → 0 ≤ u → |pair g f u| ≤ A * ∫ z, u z ∂g.volume) : |f x| ≤ A := by
  refine abs_le.mpr ⟨?_, upper_of_smooth g hf x (fun u hu hp => (abs_le.mp (h u hu hp)).2)⟩
  apply Poisson.lower_of_smooth n (Poisson.integrable g hf) hf.continuousAt
  intro u hu hp
  rw [neg_mul]
  exact (abs_le.mp (h u hu hp)).1

variable [ConnectedSpace M]

namespace Control

variable (h : Control B S)
include h

theorem initial_bound (hf : Smooth n f) (ha : ∀ x, |g.laplacian f x| ≤ A)
    (ht : 0 < t) (x : M) : |action B t f x - f x| ≤ A * t := by
  have hc := h.action_cont ht hf.continuous
  apply abs_of_tests g (f := action B t f - f) (hc.sub hf.continuous) x
  intro u hu hp
  rw [pair_sub g hc hf.continuous hu.continuous]
  refine le_of_tendsto ((tendsto_const_nhds (x := pair g (action B t f) u)).sub
    (h.weak_limit hf hu)).abs ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with a ha' hat
  have hd := h.action_cont ha' hf.continuous
  rw [← pair_sub g hc hd hu.continuous]
  exact abs_test g (hc.sub hd) hu.continuous hp (h.variation_pos hf ha ha' hat)

theorem initial (hf : Smooth n f) (x : M) :
    Tendsto (fun t => action B t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨A, ha⟩ := isCompact_univ.exists_bound_of_continuousOn
    (g.contMDiff_laplacian hf).continuous.continuousOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun t => A * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t => A * t) (0 : ℝ) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.initial_bound hf (fun y => ha y (mem_univ _)) ht x

theorem localized (k : ℕ) (hf : Smooth n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, f =ᶠ[𝓝 x] 0 → ∀ t : ℝ, 0 < t → |action B t f x| ≤ C * t ^ k := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨|C|, abs_nonneg _, fun x _ t ht => ?_⟩
    rw [pow_zero, mul_one]
    exact h.max_principle ht x hf.continuous fun y => (hc y (mem_univ _)).trans (le_abs_self C)
  | succ k ih =>
    obtain ⟨C, hc, he⟩ := ih (g.contMDiff_laplacian hf)
    refine ⟨C, hc, fun x hx t ht => ?_⟩
    have h₁ : g.laplacian f =ᶠ[𝓝 x] 0 := by
      filter_upwards [hx.eventuallyEq_nhds] with y hy
      change g.laplacian f y = 0
      rw [show g.laplacian f y = g.laplacian (fun _ => 0) y by
        unfold KahlerForm.laplacian
        rw [mddbar_congr hy]; rfl]
      simp
    have h₂ := h.initial hf x
    rw [hx.eq_of_nhds, Pi.zero_apply] at h₂
    have h₃ := ((tendsto_const_nhds (x := action B t f x)).sub h₂).abs
    rw [sub_zero] at h₃
    refine le_of_tendsto h₃ ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with a ha hat
    rw [pow_succ, ← mul_assoc]
    have ha' : 0 < a := ha
    refine variation ha'.le hat (fun r hr =>
      (h.derivative hf (ha'.trans_le hr.1) x).continuousAt.continuousWithinAt)
      (fun r hr => h.derivative hf (ha'.trans hr.1) x) ?_
    intro r hr
    have hr' := ha'.trans hr.1
    exact (he _ h₁ r hr').trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr'.le hr.2.le _) hc)

end Control

end SmallEigenvalues.Heat
