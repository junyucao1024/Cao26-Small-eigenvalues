module

public import SmallEigenvalues.Lower.Poisson
import Mathlib.Tactic

/-!
# The quantitative lower bound for smooth eigenfunctions

With our trace convention a positive eigenvalue satisfies
`Δ u = -λ u`. The quantitative constant below only involves the
dimension and the two constants in the exponential moment.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped ContDiff Manifold

namespace SmallEigenvalues

/-- The scale-free constant in the Poisson inequality and the spectral gap. -/
@[expose] def gapConstant (n : ℕ) (α A : ℝ) : ℝ :=
  α / (16 * Iteration.rate n A) * traceGain n

theorem gapConstant_pos {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (A : ℝ) :
    0 < gapConstant n α A :=
  mul_pos (div_pos hα (mul_pos (by norm_num) (Iteration.rate_spec n A).1)) (traceGain_pos hn)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {u : M → ℝ} {lam L α A b : ℝ}

/-- An eigenfunction for the nonnegative complex Laplacian. -/
@[expose] def IsEigenfunction (g : KahlerForm n M) (lam : ℝ) (u : M → ℝ) : Prop :=
  Smooth n u ∧ (∃ x, u x ≠ 0) ∧ ∀ x, g.laplacian u x = -lam * u x

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem IsEigenfunction.mean_zero (hu : IsEigenfunction g lam u) (hlam : lam ≠ 0) :
    ∫ x, u x ∂g.volume = 0 := by
  have h := g.integral_laplacian hu.1
  simp_rw [hu.2.2, integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hlam)

theorem SkodaMoment.poisson_of_solvable (hs : SkodaMoment g L α A)
    (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hA : 0 < A)
    (hsol : g.MongeAmpereSolvable)
    (hu : Smooth n u) (hz : ∫ x, u x ∂g.volume = 0)
    (hb : ∀ x, |g.laplacian u x| ≤ b) :
    ∀ x, gapConstant n α A * |u x| ≤ b * L := by
  intro x
  have : Nonempty M := ⟨x⟩
  obtain ⟨hK, h₁, h₂⟩ := Iteration.rate_spec n A
  exact Auxiliary.poisson_estimate hn hsol hL hα hA hs hK h₁ h₂ hu hz hb x

/-- The same positive lower bound holds for every positive eigenvalue. -/
theorem SkodaMoment.gap_of_solvable (hs : SkodaMoment g L α A)
    (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hA : 0 < A)
    (hsol : g.MongeAmpereSolvable) (hu : IsEigenfunction g lam u) (hlam : 0 < lam) :
    gapConstant n α A / L ≤ lam := by
  obtain ⟨x, hx⟩ := hu.2.1
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩
    hu.1.continuous.abs.continuousOn
  have hpos : 0 < |u y| := (abs_pos.mpr hx).trans_le (hy (mem_univ x))
  have hb (z : M) : |g.laplacian u z| ≤ lam * |u y| := by
    rw [hu.2.2, abs_mul, abs_neg, abs_of_pos hlam]
    exact mul_le_mul_of_nonneg_left (hy (mem_univ z)) hlam.le
  have h := hs.poisson_of_solvable hn hL hα hA hsol hu.1 (hu.mean_zero hlam.ne') hb y
  rw [mul_right_comm lam] at h
  exact (div_le_iff₀ hL).mpr (le_of_mul_le_mul_right h hpos)

end SmallEigenvalues
