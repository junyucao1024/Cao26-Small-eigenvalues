module

public import SmallEigenvalues.Heat.Approximation
import Mathlib.Tactic

/-!
# The short-time part of Cao's truncated Green function estimate

Subtract the constant mode and the nonconstant low modes from the
nonnegative full heat kernel. Only for integrability at zero do we
use a bound depending on the two distinct points.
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

@[expose] def supAbs (f : M → ℝ) := sSup (Set.range fun x => |f x|)

/-- The quantity I₁ in the short-time integral. -/
@[expose] def first (B : Eigenbasis g) (N : ℕ) :=
  ∑ i ∈ Finset.Ico 1 N, supAbs (B.vec i) ^ 2

omit [BorelSpace M] [MeasurableSpace M] [T2Space M] in
theorem le_supAbs (hf : Continuous f) (x : M) : |f x| ≤ supAbs f :=
  le_csSup (isCompact_range hf.abs).bddAbove ⟨x, rfl⟩

omit [BorelSpace M] in
theorem first_nonneg (B : Eigenbasis g) (N : ℕ) : 0 ≤ first B N :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [BorelSpace M] in
theorem short_modes (B : Eigenbasis g) (N : ℕ) (ht : 0 < t) (x y : M) :
    |∑ i ∈ Finset.Ico 1 N, term B t x y i| ≤ first B N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hx := le_supAbs (B.smooth i).continuous x
  have hy := le_supAbs (B.smooth i).continuous y
  have he : exp (-B.value i * t) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (B.nonneg _)) ht.le)
  rw [term, mul_assoc, abs_mul, abs_of_pos (exp_pos _), abs_mul, sq]
  exact (mul_le_of_le_one_left (by positivity) he).trans
    (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

variable [ConnectedSpace M]

theorem first_bound (hN : 0 < N) (hu : Bounded B N U) :
    1 / g.volume.real univ + first B N ≤ N * U ^ 2 := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have h₀ : 1 / g.volume.real univ ≤ U ^ 2 := by
    rw [← Control.constant B x x 0]
    simp only [term, mul_zero, exp_zero, one_mul, ← sq]
    exact sq_le_sq' (abs_le.mp (hu _ hN x)).1 (abs_le.mp (hu _ hN x)).2
  have h₁ : first B N ≤ ∑ _i ∈ Finset.Ico 1 N, U ^ 2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hh : supAbs (B.vec i) ≤ U := csSup_le (Set.range_nonempty _) <| by
      rintro _ ⟨y, rfl⟩
      exact hu i (Finset.mem_Ico.mp hi).2 y
    exact pow_le_pow_left₀ ((abs_nonneg _).trans (le_supAbs (B.smooth i).continuous x)) hh _
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hN, Nat.cast_one] at h₁
  linarith

namespace Control

variable (h : Control B S)
include h

omit [ConnectedSpace M] in
/-- Cao's bound on the omitted modes for I₁, from the full diagonal
at time one. The bound on the low Green sum uses Moser separately. -/
theorem bounded_at_one (hv : ∀ i, i < N → B.value i ≤ b) :
    Bounded B N √(bound n S 1 * exp b) := by
  intro i hi x
  have hm : term B 1 x x i ≤ kernel B 0 1 x x :=
    (h.summable 0 x x one_pos).le_tsum i (fun j _ => diag_pos B _ _ _)
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    B.vec i x ^ 2 = term B 1 x x i * exp (B.value i) := by
      simp only [term, mul_one]
      rw [mul_comm _ (exp (B.value i)), ← mul_assoc, ← mul_assoc, ← exp_add,
        add_neg_cancel, exp_zero, one_mul, sq]
    _ ≤ bound n S 1 * exp b := by
      have he := hm.trans (h.diagonal_le 0 one_pos x)
      exact mul_le_mul he (exp_le_exp.mpr (hv i hi)) (exp_pos _).le ((diag_pos B _ _ _).trans he)

theorem short (hN : 0 < N) (ht : 0 < t) (x y : M) :
    -(1 / g.volume.real univ + first B N) ≤ kernel B N t x y ∧
    kernel B N t x y ≤ kernel B 0 t x y + first B N := by
  have he := h.decompose hN ht x y
  have hp := h.positive ht x y
  obtain ⟨h₀, h₁⟩ := abs_le.mp (short_modes B N ht x y)
  have hv : 0 ≤ 1 / g.volume.real univ := by positivity
  constructor <;> linarith

theorem short_integrable (hN : 0 < N) (hxy : x ≠ y) :
    IntegrableOn (fun t => kernel B N t x y) (Ioc 0 1) := by
  have hx : {y}ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hxy
  obtain ⟨C, hc, hh⟩ := h.off_diagonal _ hx
  have hi : IntegrableOn (fun _ => C + 1 / g.volume.real univ + first B N)
      (Ioc (0 : ℝ) 1) := integrableOn_const
  refine Integrable.mono' hi ((h.time N x y).mono Ioc_subset_Ioi_self
    |>.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have he := (hh t ht.1 ht.2 y (by simp)).trans (mul_le_of_le_one_right hc ht.2)
  obtain ⟨hl, hu⟩ := h.short hN ht.1 x y
  rw [Real.norm_eq_abs, abs_le]
  have hv : 0 ≤ 1 / g.volume.real univ := by positivity
  constructor <;> linarith

theorem short_lower (hN : 0 < N) (hxy : x ≠ y) :
    -(1 / g.volume.real univ + first B N) ≤ ∫ t in Ioc (0 : ℝ) 1, kernel B N t x y := by
  have hh := setIntegral_mono_on (integrableOn_const (C := -(1 / g.volume.real univ + first B N)))
    (h.short_integrable hN hxy) measurableSet_Ioc (fun t ht => (h.short hN ht.1 x y).1)
  simpa only [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one,
    one_smul] using hh

end Control

end SmallEigenvalues.Heat
