module

public import SmallEigenvalues.Sobolev.Local

/-!
# Localizing the Dirichlet integral

We use the complex gradient and the normalized Kähler volume
internally. The real gradient is larger by a factor of square root
of two. We do not require an exact partition of unity.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {B C : ℝ}

@[expose] def energy (g : KahlerForm n M) (u : M → ℝ) :=
  (∫ x, g.gradNormSq u x ∂g.volume) + ∫ x, u x ^ 2 ∂g.volume

/-- The squared Sobolev constant in the complex convention. -/
@[expose] def Holds (g : KahlerForm n M) (C : ℝ) : Prop :=
  ∀ u : M → ℝ, Smooth n u →
    moment g u (2 * exponent n) ^ (exponent n)⁻¹ ≤ C * energy g u

omit [BorelSpace M] in
theorem energy_nonneg (g : KahlerForm n M) (u : M → ℝ) : 0 ≤ energy g u :=
  add_nonneg (integral_nonneg (g.gradNormSq_nonneg _)) (integral_nonneg fun x => sq_nonneg (u x))

theorem cutoff_energy (g : KahlerForm n M) (hu : Smooth n u) (hv : Smooth n v)
    (hv' : ∀ x, v x ∈ Icc (0 : ℝ) 1) (hb : ∀ x, grad g v x ≤ B) :
    (∫ x, g.gradNormSq (v * u) x ∂g.volume) ≤ 2 * (1 + B ^ 2) * energy g u := by
  have h (x : M) : g.gradNormSq (v * u) x ≤
      2 * (1 + B ^ 2) * (g.gradNormSq u x + u x ^ 2) := by
    have ha := grad_nonneg g u x
    have hb' := (grad_nonneg g v x).trans (hb x)
    have hp : grad g (v * u) x ≤ grad g u x + |u x| * B := by
      apply (grad_mul g hv hu x).trans
      rw [abs_of_nonneg (hv' x).1]
      exact add_le_add (mul_le_of_le_one_left ha (hv' x).2)
        (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))
    rw [← grad_sq, ← grad_sq]
    refine (pow_le_pow_left₀ (grad_nonneg _ _ _) hp 2).trans ?_
    rw [← sq_abs (u x)]
    linarith only [sq_nonneg (grad g u x - |u x| * B), sq_nonneg (B * grad g u x),
      sq_nonneg |u x|]
  have he : Smooth n (v * u) := ContMDiff.mul hv hu
  have hi := Poisson.integrable g (g.contMDiff_gradNormSq hu).continuous
  have hj : Integrable (fun x => u x ^ 2) g.volume := Poisson.integrable g (hu.continuous.pow 2)
  unfold energy
  rw [← integral_add hi hj, ← integral_const_mul]
  exact integral_mono (Poisson.integrable g (g.contMDiff_gradNormSq he).continuous)
    ((hi.add hj).const_mul _) h

theorem cutoff_moment (hn : 0 < n) (hu : Smooth n u) (hv : Smooth n v)
    (hv' : ∀ x, v x ∈ Icc (0 : ℝ) 1) (hb : ∀ x, grad g v x ≤ B)
    (hc : 0 < C)
    (hl : moment g (v * u) (2 * exponent n) ^ (exponent n)⁻¹ ≤
      C * ∫ x, g.gradNormSq (v * u) x ∂g.volume) :
    moment g (v * u) (2 * exponent n) ≤
      (C * (2 * (1 + B ^ 2))) ^ exponent n * energy g u ^ exponent n := by
  have hm := hl.trans (mul_le_mul_of_nonneg_left (cutoff_energy g hu hv hv' hb) hc.le)
  have hν := exponent_pos hn
  rw [← mul_assoc] at hm
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (moment_nonneg _ _ _) _) hm hν.le
  rwa [← Real.rpow_mul (moment_nonneg _ _ _), inv_mul_cancel₀ hν.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (energy_nonneg g u)] at h

end SmallEigenvalues.Sobolev
