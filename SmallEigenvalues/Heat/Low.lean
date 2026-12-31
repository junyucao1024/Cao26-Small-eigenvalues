module

public import SmallEigenvalues.Moser.Limit
public import SmallEigenvalues.Spectral.Positive

/-!
# The finite low-frequency Green kernel

The orthonormal basis starts with the constant mode. We remove that
mode from the Green kernel, while retaining it in the small-time heat
estimate. The low-frequency Green sum is empty for `N = 1`.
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

/-- The kernel uses orthonormal functions for `g.volume`. -/
@[expose] def low (B : Eigenbasis g) (N : ℕ) (x y : M) : ℝ :=
  ∑ i ∈ Finset.Ico 1 N, B.vec i x * B.vec i y / B.value i

omit [BorelSpace M] in
theorem low_one (B : Eigenbasis g) (x y : M) : low B 1 x y = 0 := by simp [low]

omit [BorelSpace M] in
theorem low_continuous (B : Eigenbasis g) (N : ℕ) (x : M) : Continuous (low B N x) :=
  continuous_finsetSum _ fun i _ => (continuous_const.mul (B.smooth i).continuous).div_const _

/-- Uniform control including the zero mode for the small-time heat
kernel. Only an upper bound on these eigenvalues is needed here. -/
@[expose] def Bounded (B : Eigenbasis g) (N : ℕ) (U : ℝ) :=
  ∀ i : ℕ, i < N → ∀ x, |B.vec i x| ≤ U

omit [BorelSpace M] in
theorem normalize (B : Eigenbasis g) (i : ℕ) :
    (∫ x, B.vec i x ^ 2 ∂g.volume) = 1 := by
  simpa [pair, sq] using B.orth i i

theorem bounded_of_sobolev (hn : 0 < n) (hS : Holds g (S ^ 2)) (hs : 1 ≤ S)
    (hb : 0 ≤ b) (h : ∀ i : ℕ, i < N → B.value i ≤ b) :
    Bounded B N (Moser.factor (exponent n) S b) := by
  intro i hi x
  have hm := Moser.pointwise hn hs (h _ hi) hb (B.isEigenfunction i) hS x
  rwa [normalize, sqrt_one, mul_one] at hm

omit [BorelSpace M] in
theorem low_bound (hL : 0 < L) (hc : 0 < c)
    (h : ∀ i : ℕ, 0 < i → c / L ≤ B.value i) (hu : Bounded B N U) (x y : M) :
    |low B N x y| ≤ (N * U ^ 2 / c) * L := by
  have h₁ (i : ℕ) (hi : i ∈ Finset.Ico 1 N) :
      |B.vec i x * B.vec i y / B.value i| ≤ U ^ 2 / (c / L) := by
    obtain ⟨hp, he⟩ := Finset.mem_Ico.mp hi
    have h₀ := h _ hp
    rw [abs_div, abs_mul, abs_of_nonneg (B.nonneg _), sq]
    exact div_le_div₀ (mul_self_nonneg _) (mul_le_mul (hu i he x) (hu i he y) (abs_nonneg _)
      ((abs_nonneg _).trans (hu i he x))) (div_pos hc hL) h₀
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h₁).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  calc
    _ ≤ (N : ℝ) * (U ^ 2 / (c / L)) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N _)) (by positivity)
    _ = _ := by rw [div_div_eq_mul_div]; ring

/-- Separate the zero frequency from the rest by orthogonality. -/
theorem orth_zero [ConnectedSpace M] (B : Eigenbasis g) {f : M → ℝ}
    (hf : (∫ x, f x ∂g.volume) = 0) : pair g f (B.vec 0) = 0 := by
  obtain ⟨c, _, he⟩ := B.constant_of_zero B.value_zero
  simp only [pair, he, integral_mul_const, hf, zero_mul]

/-- Testing one low mode against a smooth function. -/
theorem low_test (B : Eigenbasis g) (N : ℕ) (hf : Smooth n f) (x : M) :
    (∫ y, low B N x y * f y ∂g.volume) =
      ∑ i ∈ Finset.Ico 1 N, B.vec i x * pair g f (B.vec i) / B.value i := by
  have hi (i : ℕ) (_ : i ∈ Finset.Ico 1 N) :
      Integrable (fun y => B.vec i x * B.vec i y / B.value i * f y) g.volume :=
    Poisson.integrable g (((continuous_const.mul (B.smooth i).continuous).div_const _).mul hf.continuous)
  simp only [low, Finset.sum_mul]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair, ← integral_const_mul, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

end SmallEigenvalues.Heat
