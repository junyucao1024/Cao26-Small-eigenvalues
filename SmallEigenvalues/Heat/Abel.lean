module

public import SmallEigenvalues.Heat.Truncated
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Positive-time regularization of the spectral Green series

In arbitrary dimension, no ordinary pointwise convergence of sharp
spectral cutoffs is assumed. For every positive lower time cutoff we
prove absolute convergence and interchange summation with integration.
The limit as the cutoff goes down to zero gives the Green kernel in
the Abel sense, pointwise away from the diagonal.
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

omit [BorelSpace M] in
theorem term_integrable (hval : 0 < B.value k) (x y : M) (t : ℝ) :
    IntegrableOn (fun r => term B r x y k) (Ioi t) :=
  ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hval) t).mul_const _).mul_const _

omit [BorelSpace M] in
theorem term_integral (hval : 0 < B.value k) (x y : M) (t : ℝ) :
    (∫ r in Ioi t, term B r x y k) = term B t x y k / B.value k := by
  unfold term
  rw [integral_mul_const, integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hval),
    neg_div_neg_eq]
  ring

omit [BorelSpace M] in
theorem abs_term_integral (hval : 0 < B.value k) (x y : M) (t : ℝ) :
    (∫ r in Ioi t, ‖term B r x y k‖) = ‖term B t x y k‖ / B.value k := by
  simp only [term, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  rw [integral_mul_const, integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos hval),
    neg_div_neg_eq]
  ring

variable [ConnectedSpace M]

namespace Control

variable (h : Control B S)
include h

theorem regularized_series (hN : 0 < N) (ht : 0 < t) (x y : M) :
    HasSum (fun i => term B t x y (i + N) / B.value (i + N)) (regularized B N t x y) := by
  have hp (i : ℕ) := B.value_pos (hN.trans_le (Nat.le_add_left N i))
  have h₀ := (h.summable N x y ht).norm.div_const (B.value N)
  have hs : Summable (fun i => ∫ r in Ioi t, ‖term B r x y (i + N)‖) := by
    refine h₀.of_norm_bounded fun i => ?_
    rw [abs_term_integral (hp i), Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hp i).le)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (B.value_pos hN) (B.mono (Nat.le_add_left _ _))
  have hi := hasSum_integral_of_summable_integral_norm
    (F := fun i r => term B r x y (i + N)) (fun i => term_integrable (hp i) x y t) hs
  exact hi.congr_fun (fun i => (term_integral (hp i) x y t).symm)

theorem abel (hN : 0 < N) (hxy : x ≠ y) :
    Tendsto (fun t => ∑' i, term B t x y (i + N) / B.value (i + N)) (𝓝[>] 0)
      (𝓝 (high B N x y)) := by
  refine (h.high_limit hN hxy).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.regularized_series hN ht x y).tsum_eq.symm

end Control

end SmallEigenvalues.Heat
