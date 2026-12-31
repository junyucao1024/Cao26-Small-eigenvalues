module

public import SmallEigenvalues.Heat.Low

/-!
# Orthonormal eigenfunctions for the top wedge power

Multiplication by `1 / √(n!)` implements the unitary equivalence
between the two volume conventions.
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

@[expose] def unitFactor (n : ℕ) := (√(n.factorial : ℝ))⁻¹

theorem factorial_one (n : ℕ) : (1 : ℝ) ≤ n.factorial := by
  exact_mod_cast Nat.factorial_pos n

theorem factor_pos (n : ℕ) : 0 < unitFactor n := by
  unfold unitFactor
  positivity

theorem factor_sq (n : ℕ) : unitFactor n ^ 2 = (n.factorial : ℝ)⁻¹ := by
  rw [unitFactor, inv_pow, sq_sqrt (by positivity)]

@[expose] def modes (B : Eigenbasis g) (i : ℕ) := unitFactor n • B.vec i

omit [BorelSpace M] in
theorem modes_eigen (B : Eigenbasis g) (i : ℕ) :
    IsEigenfunction g (B.value i) (modes B i) := by
  obtain ⟨h, ⟨z, hz⟩, he⟩ := B.isEigenfunction i
  refine ⟨h.smul _, ⟨z, mul_ne_zero (factor_pos _).ne' hz⟩, fun x => ?_⟩
  rw [modes, g.laplacian_smul h, Pi.smul_apply, smul_eq_mul, he, Pi.smul_apply, smul_eq_mul]
  ring

omit [BorelSpace M] in
theorem modes_bound (hu : Bounded B N U) (i : ℕ) (hi : i < N) (x : M) :
    |modes B i x| ≤ U := by
  rw [modes, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (factor_pos n)]
  have ht : 1 ≤ √(n.factorial : ℝ) := by simpa using sqrt_le_sqrt (factorial_one n)
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ht)).trans (hu i hi x)

omit [BorelSpace M] in
theorem modes_product (B : Eigenbasis g) (i : ℕ) (x y : M) :
    modes B i x * modes B i y = B.vec i x * B.vec i y / (n.factorial : ℝ) := by
  simp only [modes, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm (unitFactor n) (B.vec i x),
    ← sq, factor_sq, div_eq_mul_inv, mul_comm (n.factorial : ℝ)⁻¹]

omit [BorelSpace M] in
theorem modes_orth (B : Eigenbasis g) (i j : ℕ) :
    (∫ x, modes B i x * modes B j x ∂(n.factorial : ℝ≥0∞) • g.volume) =
      if i = j then 1 else 0 := by
  have hd : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast]
  change (n.factorial : ℝ) * pair g (unitFactor n • B.vec i) (unitFactor n • B.vec j) = _
  rw [pair_smul_left, pair_smul_right, ← mul_assoc (unitFactor n), ← sq, factor_sq,
    ← mul_assoc, mul_inv_cancel₀ hd, one_mul, B.orth]

omit [BorelSpace M] in
theorem modes_parseval (B : Eigenbasis g)
    (hf : MemLp f 2 ((n.factorial : ℝ≥0∞) • g.volume)) :
    HasSum (fun i => (∫ x, f x * modes B i x ∂(n.factorial : ℝ≥0∞) • g.volume) ^ 2)
      (∫ x, f x ^ 2 ∂(n.factorial : ℝ≥0∞) • g.volume) := by
  have h₀ : g.volume ≤ (n.factorial : ℝ≥0∞) • g.volume := by
    refine Measure.le_iff.mpr fun s _ => ?_
    rw [smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left bot_le (by exact_mod_cast Nat.factorial_pos n)
  have hh := hf.mono_measure h₀
  have hd : (n.factorial : ℝ) ≠ 0 := by positivity
  have hi (i : ℕ) :
      (∫ x, f x * modes B i x ∂(n.factorial : ℝ≥0∞) • g.volume) =
        (n.factorial : ℝ) * (unitFactor n * pair g f (B.vec i)) := by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast, ← pair_smul_right]
    rfl
  simp_rw [hi]
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast]
  convert (B.parseval hh hh).mul_left (n.factorial : ℝ) using 1
  · funext i
    rw [mul_pow, mul_pow, factor_sq, pair_comm g (B.vec i) f]
    field_simp
  · simp only [sq, pair]

end SmallEigenvalues.Heat
