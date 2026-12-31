module

public import SmallEigenvalues.Heat.Growth
public import SmallEigenvalues.Heat.Approximation
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Absolute uniform convergence for smooth data

Apply the shifted Laplacian repeatedly. The shift avoids separating
the constant mode in the decay estimate for the coefficients.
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

theorem shifted (B : Eigenbasis g) (hf : Smooth n f) (k : ℕ) :
    ∃ u : M → ℝ, Smooth n u ∧
      ∀ i, pair g u (B.vec i) = (1 + B.value i) ^ k * pair g f (B.vec i) := by
  induction k with
  | zero => exact ⟨f, hf, fun i => by rw [pow_zero, one_mul]⟩
  | succ k ih =>
    obtain ⟨u, hu, he⟩ := ih
    have hd := g.contMDiff_laplacian hu
    refine ⟨u - g.laplacian u, hu.sub hd, fun i => ?_⟩
    rw [pair_sub g hu.continuous hd.continuous (B.smooth i).continuous,
      ← green g hu (B.smooth i), B.equation, pair_smul_right, he, pow_succ]
    ring

namespace Control

variable (h : Control B S)
include h

theorem projection_bound (hf : Continuous f) (i : ℕ) (x : M) :
    ‖pair g f (B.vec i) * B.vec i x‖ ≤
      ((∫ y, ‖f y‖ ∂g.volume) * (exp 1 * bound n S 1)) * polynomial B i := by
  have hi := Poisson.integrable g hf
  rw [pair, ← integral_mul_const, mul_assoc _ _ (polynomial B i), ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (((Poisson.integrable g (hf.mul (B.smooth i).continuous)).mul_const _).norm)
    (hi.norm.mul_const _) ?_)
  intro y
  dsimp only
  rw [mul_assoc (f y), norm_mul]
  exact mul_le_mul_of_nonneg_left (h.product_bound i y x) (norm_nonneg _)

theorem smooth_majorant (hf : Smooth n f) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ i x, ‖pair g f (B.vec i) * B.vec i x‖ ≤ a i := by
  obtain ⟨u, hu, he⟩ := shifted B hf ((max 2 n) * 3)
  let C := (∫ y, ‖u y‖ ∂g.volume) * (exp 1 * bound n S 1)
  refine ⟨_, h.summable_polynomial.mul_left C, fun i x => ?_⟩
  have hi := h.projection_bound hu.continuous i x
  rw [he, pow_mul, ← polynomial, mul_assoc, norm_mul, Real.norm_of_nonneg (pow_nonneg (polynomial_pos B i).le 3)]
    at hi
  change polynomial B i ^ 3 * _ ≤ C * polynomial B i at hi
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos (polynomial_pos _ _) _)]
  exact le_of_mul_le_mul_right (by convert hi using 1; ring) (polynomial_pos B i)

variable [ConnectedSpace M]

theorem smooth_series (hf : Smooth n f) (x : M) :
    HasSum (fun i => pair g f (B.vec i) * B.vec i x) (f x) := by
  obtain ⟨a, ha, he⟩ := h.smooth_majorant hf
  have hs := ha.of_norm_bounded (fun i => he i x)
  suffices hh : (∑' i, pair g f (B.vec i) * B.vec i x) = f x from hh ▸ hs.hasSum
  let F := fun t i => coeff B f t i * B.vec i x
  have ht : Tendsto (fun t => ∑' i, F t i) (𝓝[>] 0)
      (𝓝 (∑' i, pair g f (B.vec i) * B.vec i x)) := by
    refine tendsto_tsum_of_dominated_convergence ha (fun i => ?_) ?_
    · have hc : Continuous (fun t => F t i) := by unfold F coeff; fun_prop
      simpa only [F, coeff, mul_zero, exp_zero, one_mul] using
        (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro i
    have hp : exp (-B.value i * t) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (B.nonneg i)) (le_of_lt ht))
    rw [show F t i = exp (-B.value i * t) * (pair g f (B.vec i) * B.vec i x) from
      mul_assoc _ _ _, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans (he i x)
  refine tendsto_nhds_unique ht
    ((h.approximate (Poisson.integrable g hf.continuous) hf.continuous.continuousAt).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.series ht x hf.continuous).tsum_eq.symm

end Control

end SmallEigenvalues.Heat
