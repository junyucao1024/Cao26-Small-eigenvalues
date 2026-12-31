module

public import SmallEigenvalues.Heat.Differentiation

/-!
# Long-time estimate for the truncated heat kernel

We apply Grönwall to the diagonal differential inequality for the
truncated series. Cauchy–Schwarz transfers the bound to two points.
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

namespace Control

variable (h : Control B S)
include h

theorem cauchy_kernel (N : ℕ) (ht : 0 < t) (x y : M) :
    |kernel B N t x y| ≤ √(kernel B N t x x * kernel B N t y y) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  have hs (x y : M) := (h.summable N x y ht).hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto' ((hs x y).pow 2) ((hs x x).mul (hs y y)) fun m => ?_
  simp only [diag_term, term_product]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => rootTerm B t x (i + N))
    (fun i => rootTerm B t y (i + N))

theorem kernel_bound (N : ℕ) (ht : 0 < t) (x y : M) : |kernel B N t x y| ≤ bound n S t := by
  refine (h.cauchy_kernel N ht x y).trans ?_
  have he := h.diagonal_le N ht
  have hp := (diagonal_nonneg B N t x).trans (he x)
  exact (sqrt_le_sqrt (mul_le_mul (he x) (he y) (diagonal_nonneg B N t y) hp)).trans_eq
    (sqrt_mul_self hp)

theorem diagonal_decay (hg : γ ≤ B.value N) (ht : 1 ≤ t) (x : M) :
    kernel B N t x x ≤ kernel B N 1 x x * exp (-γ * (t - 1)) := by
  have hc := (h.time N x x).mono (show Icc 1 t ⊆ Ioi 0 from
    fun _ hr => one_pos.trans_le hr.1)
  have hl (r : ℝ) (hr : r ∈ Ico 1 t) (b : ℝ) (hb : rate B N r x x < b) :=
    (h.kernel_derivative N (one_pos.trans_le hr.1) x x).hasDerivWithinAt.liminf_right_slope_le hb
  have hd (r : ℝ) (hr : r ∈ Ico 1 t) : rate B N r x x ≤ -γ * kernel B N r x x + 0 :=
    (h.diagonal_inequality hg (one_pos.trans_le hr.1) x).trans_eq (add_zero _).symm
  rw [← gronwallBound_ε0]
  exact le_gronwallBound_of_liminf_deriv_right_le hc hl le_rfl hd t ⟨ht, le_rfl⟩

theorem exponential (hg : γ ≤ B.value N) (ht : 1 ≤ t) (x y : M) :
    |kernel B N t x y| ≤
      √(kernel B N 1 x x * kernel B N 1 y y) * exp (-γ * (t - 1)) := by
  have hp (x : M) := diagonal_nonneg B N 1 x
  have hd := h.diagonal_decay hg ht
  refine (h.cauchy_kernel N (one_pos.trans_le ht) x y).trans ?_
  refine (sqrt_le_sqrt (mul_le_mul (hd x) (hd y) (diagonal_nonneg B N t y)
    (mul_nonneg (hp x) (exp_pos _).le))).trans_eq ?_
  rw [mul_mul_mul_comm, sqrt_mul (mul_nonneg (hp x) (hp y)),
    sqrt_mul_self (exp_pos _).le]

end Control

end SmallEigenvalues.Heat
