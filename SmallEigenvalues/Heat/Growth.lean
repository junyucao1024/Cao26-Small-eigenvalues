module

public import SmallEigenvalues.Heat.OffDiagonal
import Mathlib.Analysis.PSeries

/-!
# Polynomial bounds from the heat estimate

Test the trace and pointwise estimates at time `(1 + λᵢ)⁻¹`. The
result is sufficient for absolute convergence on smooth test
functions, without a sharp Weyl asymptotic.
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

/-- A polynomial in the eigenvalue. The exponent is two for curves. -/
@[expose] def polynomial (B : Eigenbasis g) (i : ℕ) := (1 + B.value i) ^ (max 2 n)

omit [BorelSpace M] in
theorem polynomial_pos (B : Eigenbasis g) (i : ℕ) : 0 < polynomial B i :=
  pow_pos (add_pos_of_pos_of_nonneg one_pos (B.nonneg i)) _

namespace Control

variable (h : Control B S)
include h

omit [BorelSpace M] in
theorem at_frequency (i : ℕ) :
    ∃ t : ℝ, 0 < t ∧ bound n S t = bound n S 1 * polynomial B i ∧
      ∀ j, j ≤ i → exp (-1) ≤ exp (-B.value j * t) := by
  have hv := B.nonneg i
  let t := (1 + B.value i)⁻¹
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, ?_, fun j hj => exp_le_exp.mpr ?_⟩
  · have he := bound_scale h.dim ht
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hv)) S
    rw [show t = (1 + B.value i)⁻¹ from rfl, inv_pow, ← div_eq_mul_inv] at he
    exact (div_eq_iff (polynomial_pos B i).ne').mp he
  rw [neg_mul, neg_le_neg_iff, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr ((B.mono hj).trans (le_add_of_nonneg_left zero_le_one))

theorem counting (i : ℕ) :
    (i : ℝ) + 1 ≤ exp 1 * (g.volume.real univ * bound n S 1) * polynomial B i := by
  obtain ⟨t, ht, he, h₀⟩ := h.at_frequency i
  have hv := h.trace_bound (i + 1) ht
  have hs := (Finset.sum_le_sum (s := Finset.range (i + 1))
    (fun j hj => h₀ j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).trans hv
  rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, exp_neg, ← div_eq_mul_inv] at hs
  rw [div_le_iff₀ (exp_pos _)] at hs
  exact hs.trans_eq (by ring)

theorem product_bound (i : ℕ) (x y : M) :
    ‖B.vec i x * B.vec i y‖ ≤ exp 1 * bound n S 1 * polynomial B i := by
  obtain ⟨t, ht, he, h₀⟩ := h.at_frequency i
  have hv := h.absolute x y i ht
  rw [term, mul_assoc, norm_mul, Real.norm_of_nonneg (exp_pos _).le, he] at hv
  have h' := (mul_le_mul_of_nonneg_right (h₀ i le_rfl) (norm_nonneg _)).trans hv
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), ← mul_assoc] at h'
  exact h'

theorem summable_polynomial :
    Summable (fun i => 1 / polynomial B i ^ 2) := by
  let C := exp 1 * (g.volume.real univ * bound n S 1)
  have hs : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine (hs.mul_left (C ^ 2)).of_nonneg_of_le (fun i => by positivity) fun i => ?_
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (pow_pos (polynomial_pos _ _) _) (by positivity),
    one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h.counting i) _

end Control

end SmallEigenvalues.Heat
