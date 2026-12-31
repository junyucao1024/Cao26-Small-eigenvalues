module

public import SmallEigenvalues.Heat.Short
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The long-time part of Cao's estimate

The integral from 1 to infinity of the diagonal comparison factor
is exactly 1/γ. The time-one diagonal bound controls the remaining
geometric mean independently of the fibre.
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

@[expose] def profile (γ t : ℝ) := exp (-γ * (t - 1))

/-- The quantity I₂ including the integral of the exponential tail. -/
@[expose] def second (B : Eigenbasis g) (N : ℕ) (γ : ℝ) (x y : M) :=
  √(kernel B N 1 x x * kernel B N 1 y y) * ∫ t in Ioi (1 : ℝ), profile γ t

theorem profile_eq (γ : ℝ) :
    profile γ = fun t => exp γ * exp (-γ * t) := by
  funext t
  rw [profile, ← exp_add]
  congr 1
  ring

theorem profile_integrable (hg : 0 < γ) : IntegrableOn (profile γ) (Ioi 1) := by
  rw [profile_eq]
  exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hg) 1).const_mul _

theorem profile_integral (hg : 0 < γ) : (∫ t in Ioi (1 : ℝ), profile γ t) = 1 / γ := by
  rw [profile_eq, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hg),
    mul_one, neg_div_neg_eq, ← mul_div_assoc, ← exp_add, add_neg_cancel, exp_zero]

namespace Control

variable (h : Control B S)
include h

theorem second_bound (N : ℕ) (hg : 0 < γ) (x y : M) :
    second B N γ x y ≤ bound n S 1 / γ := by
  have hp := (bound_pos h.dim h.pos (one_pos : (0 : ℝ) < 1)).le
  have he := h.diagonal_le N one_pos
  rw [second, profile_integral hg, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right ((sqrt_le_sqrt
    (mul_le_mul (he x) (he y) (diagonal_nonneg B N 1 y) hp)).trans_eq
      (sqrt_mul_self hp)) hg.le

theorem long_integrable (hg : 0 < γ) (hval : γ ≤ B.value N) (x y : M) :
    IntegrableOn (fun t => kernel B N t x y) (Ioi 1) := by
  let A := √(kernel B N 1 x x * kernel B N 1 y y)
  have hi := (profile_integrable hg).const_mul A
  refine Integrable.mono' hi ((h.time N x y).mono (Ioi_subset_Ioi zero_le_one)
    |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact h.exponential hval (le_of_lt ht) x y

theorem long_lower (hg : 0 < γ) (hval : γ ≤ B.value N) (x y : M) :
    -second B N γ x y ≤ ∫ t in Ioi (1 : ℝ), kernel B N t x y := by
  let A := √(kernel B N 1 x x * kernel B N 1 y y)
  have hi := (profile_integrable hg).const_mul A
  rw [second, ← integral_const_mul, ← integral_neg]
  refine setIntegral_mono_on hi.neg (h.long_integrable hg hval x y) measurableSet_Ioi
    fun t ht => ?_
  exact (abs_le.mp (h.exponential hval (le_of_lt ht) x y)).1

end Control

end SmallEigenvalues.Heat
