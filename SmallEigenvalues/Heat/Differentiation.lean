module

public import SmallEigenvalues.Heat.Semigroup
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating the truncated heat kernel

On every half-line starting at positive time, a fixed amount of the
heat exponential absorbs the eigenvalue in the derivative. This gives
a summable majorant independent of both endpoints.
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

@[expose] def rate (B : Eigenbasis g) (N : ℕ) (t : ℝ) (x y : M) :=
  ∑' i : ℕ, -B.value (i + N) * term B t x y (i + N)

private theorem absorb {v r : ℝ} (hr : 0 < r) :
    v * exp (-v * r) ≤ 1 / r := by
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hr, one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

namespace Control

variable (h : Control B S)
include h

theorem derivative_majorant {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ i t, r ≤ t → ∀ x y,
      ‖-B.value (i + N) * term B t x y (i + N)‖ ≤ a i := by
  obtain ⟨a, ha, he⟩ := h.majorant (half_pos hr) N
  refine ⟨_, ha.mul_left (1 / (r / 2)), ?_⟩
  intro i t ht x y
  have eq : term B t x y (i + N) =
      exp (-B.value (i + N) * (r / 2)) * term B (t - r / 2) x y (i + N) := by
    simp only [term, ← mul_assoc, ← exp_add]
    ring_nf
  rw [eq, ← mul_assoc, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (B.nonneg _),
    Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (absorb (half_pos hr)) (he i _ (by linarith) x y)
    (norm_nonneg _) (by positivity)

theorem rate_series (N : ℕ) (ht : 0 < t) (x y : M) :
    HasSum (fun i => -B.value (i + N) * term B t x y (i + N)) (rate B N t x y) := by
  obtain ⟨a, ha, he⟩ := h.derivative_majorant ht N
  exact (ha.of_norm_bounded (fun i => he i t le_rfl x y)).hasSum

theorem kernel_derivative (N : ℕ) (ht : 0 < t) (x y : M) :
    HasDerivAt (fun r => kernel B N r x y) (rate B N t x y) t := by
  obtain ⟨a, ha, he⟩ := h.derivative_majorant (half_pos ht) N
  have hd (i : ℕ) (r : ℝ) (_ : r ∈ Ioi (t / 2)) :
      HasDerivAt (fun v => term B v x y (i + N))
        (-B.value (i + N) * term B r x y (i + N)) r := by
    unfold term
    convert ((((hasDerivAt_id' r).const_mul (-B.value (i + N))).exp.mul_const
      (B.vec (i + N) x)).mul_const (B.vec (i + N) y)) using 1
    ring
  have h₀ : t ∈ Ioi (t / 2) := half_lt_self ht
  exact hasDerivAt_tsum_of_isPreconnected ha isOpen_Ioi (convex_Ioi (t / 2)).isPreconnected
    hd (fun i r hr => he _ _ (le_of_lt hr) x y) h₀ (h.summable N x y ht) h₀

theorem diagonal_inequality (hg : γ ≤ B.value N) (ht : 0 < t) (x : M) :
    rate B N t x x ≤ -γ * kernel B N t x x := by
  refine hasSum_le ?_ (h.rate_series N ht x x) ((h.summable N x x ht).hasSum.mul_left _)
  exact fun i => mul_le_mul_of_nonneg_right
    (neg_le_neg (hg.trans (B.mono (Nat.le_add_left _ _)))) (diag_pos B _ _ _)

end Control

end SmallEigenvalues.Heat
