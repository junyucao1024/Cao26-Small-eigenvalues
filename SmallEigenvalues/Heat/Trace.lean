module

public import SmallEigenvalues.Heat.Diagonal

/-!
# Heat trace and normal convergence away from time zero

First integrate the finite diagonal estimate, using orthonormality.
The resulting heat trace controls the off-diagonal terms by a summable
majorant on every positive-time strip, uniformly in the spatial points.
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

structure Control (B : Eigenbasis g) (S : ℝ) : Prop where
  dim : 0 < n
  pos : 0 < S
  sob : Holds g (S ^ 2)

@[expose] def bound (n : ℕ) (S t : ℝ) := halfBound (order n) S (min t 1)

omit [BorelSpace M] in
theorem term_decreases (B : Eigenbasis g) (x : M) (i : ℕ) {r t : ℝ} (ht : r ≤ t) :
    term B t x x i ≤ term B r x x i := by
  simp only [term, mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (B.nonneg _))))
    (mul_self_nonneg _)

namespace Control

variable (h : Control B S)
include h

theorem diagonal (m : ℕ) (x : M) (ht : 0 < t) :
    (∑ i ∈ Finset.range m, term B t x x i) ≤ bound n S t := by
  refine (Finset.sum_le_sum fun i _ => term_decreases B x i (min_le_left t 1)).trans ?_
  exact diagonal_small h.dim h.pos h.sob B _ _ (lt_min ht one_pos) (min_le_right _ _)

theorem trace_bound (m : ℕ) (ht : 0 < t) :
    (∑ i ∈ Finset.range m, exp (-B.value i * t)) ≤
      g.volume.real univ * bound n S t := by
  have hc (i : ℕ) : Continuous (fun x => term B t x x i) :=
    (continuous_const.mul (B.smooth i).continuous).mul (B.smooth i).continuous
  have he (i : ℕ) : (∫ x, term B t x x i ∂g.volume) = exp (-B.value i * t) := by
    simp only [term, mul_assoc, integral_const_mul, ← sq, normalize, mul_one]
  have hh := integral_mono (Poisson.integrable g (continuous_finsetSum (Finset.range m)
    fun i _ => hc i)) (integrable_const (bound n S t)) (fun x => h.diagonal m x ht)
  rw [integral_finsetSum _ (fun i _ => Poisson.integrable g (hc i)),
    integral_const, smul_eq_mul] at hh
  simp only [he] at hh
  exact hh

theorem trace (ht : 0 < t) : Summable (fun i => exp (-B.value i * t)) :=
  summable_of_sum_range_le (fun _ => (exp_pos _).le) (fun m => h.trace_bound m ht)

theorem single (x : M) (i : ℕ) (ht : 0 < t) : term B t x x i ≤ bound n S t :=
  (Finset.single_le_sum (f := term B t x x) (fun j _ => diag_pos B t x j)
    (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans (h.diagonal _ _ ht)

theorem absolute (x y : M) (i : ℕ) (ht : 0 < t) :
    ‖term B t x y i‖ ≤ bound n S t := by
  have h₁ := h.single x i ht
  have h₂ := h.single y i ht
  rw [diag_term] at h₁ h₂
  rw [Real.norm_eq_abs, term_product, abs_le]
  constructor <;> nlinarith [sq_nonneg (rootTerm B t x i - rootTerm B t y i),
    sq_nonneg (rootTerm B t x i + rootTerm B t y i)]

theorem majorant {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ i t, r ≤ t → ∀ x y, ‖term B t x y (i + N)‖ ≤ a i := by
  have he := half_pos hr
  refine ⟨fun i => exp (-B.value (i + N) * (r / 2)) * bound n S (r / 2),
    ((summable_nat_add_iff N).mpr (h.trace he)).mul_right _, ?_⟩
  intro i t ht x y
  have eq : term B t x y (i + N) =
      exp (-B.value (i + N) * (t - r / 2)) * term B (r / 2) x y (i + N) := by
    simp only [term, ← mul_assoc, ← exp_add]
    ring_nf
  rw [eq, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith)
    (neg_nonpos.mpr (B.nonneg _)))) (h.absolute x y _ he) (norm_nonneg _) (exp_pos _).le

theorem summable (N : ℕ) (x y : M) (ht : 0 < t) :
    Summable (fun i => term B t x y (i + N)) := by
  obtain ⟨_, ha, hu⟩ := h.majorant ht N
  exact ha.of_norm_bounded fun i => hu i t le_rfl x y

end Control

end SmallEigenvalues.Heat
