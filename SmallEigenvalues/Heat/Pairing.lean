module

public import SmallEigenvalues.Heat.Distribution
public import SmallEigenvalues.Heat.Rescale
import Mathlib.Tactic

/-!
# Testing the normalized high-frequency Green kernel

In a spectral projection the two factors of the unitary scaling
cancel the change of measure.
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
theorem truncatedGreen_eq (B : Eigenbasis g) (N : ℕ) (x y : M) :
    truncatedGreen B.value (modes B) N x y = high B N x y / (n.factorial : ℝ) := by
  simp only [truncatedGreen, truncated_eq, integral_div, high]

omit [BorelSpace M] in
theorem scaled_pair (g : KahlerForm n M) (f u : M → ℝ) :
    (∫ y, f y / (n.factorial : ℝ) * u y ∂(n.factorial : ℝ≥0∞) • g.volume) =
      pair g f u := by
  have hd : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast, div_mul_eq_mul_div,
    integral_div, pair]
  field_simp

omit [BorelSpace M] in
theorem scaled_coefficient (B : Eigenbasis g) (u : M → ℝ) (i : ℕ) (x : M) :
    modes B i x * (∫ y, u y * modes B i y ∂(n.factorial : ℝ≥0∞) • g.volume) =
      B.vec i x * pair g u (B.vec i) := by
  rw [← integral_const_mul]
  have he : (fun y => modes B i x * (u y * modes B i y)) =
      fun y => B.vec i x * B.vec i y / (n.factorial : ℝ) * u y := by
    funext y
    rw [mul_comm (u y), ← mul_assoc, modes_product]
  rw [he, scaled_pair g (fun y => B.vec i x * B.vec i y), pair, pair, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

variable [ConnectedSpace M]

namespace Control

variable (h : Control B S)
include h

theorem paired (hf : Poisson.Row g ((n.factorial : ℝ≥0∞) • g.volume) x f)
    (hc : ∀ y, x ≠ y → ContinuousAt f y) (hN : 0 < N) :
    let μ := (n.factorial : ℝ≥0∞) • g.volume
    let Φ := modes B
    Integrable (truncatedGreen B.value Φ N x) μ ∧
      ∀ u : M → ℝ, Smooth n u →
        HasSum (fun i => Φ (i + N) x * (∫ y, u y * Φ (i + N) y ∂μ) / B.value (i + N))
          (∫ y, truncatedGreen B.value Φ N x y * u y ∂μ) := by
  have hr := scale_row hf
  have he (y) (hy : x ≠ y) := continuousAt_const (y := (n.factorial : ℝ)) |>.mul (hc y hy)
  constructor
  · rw [show truncatedGreen B.value (modes B) N x = fun y =>
        high B N x y / (n.factorial : ℝ) from funext (truncatedGreen_eq B N x)]
    exact (integrable_smul_measure (by positivity) (by finiteness)).mpr
      ((h.high_finite hr he hN).div_const _)
  intro u hu
  simp only [truncatedGreen_eq, scaled_coefficient, scaled_pair]
  exact h.distribution hr he hN hu

end Control

end SmallEigenvalues.Heat
