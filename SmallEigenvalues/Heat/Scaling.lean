module

public import SmallEigenvalues.Heat.Decomposition
import Mathlib.Tactic

/-!
# Normalization of a Green row under a change of volume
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
theorem scale_row (hf : Poisson.Row g ((n.factorial : ℝ≥0∞) • g.volume) x f) :
    Poisson.Row g g.volume x (fun z => (n.factorial : ℝ) * f z) := by
  have hp : (n.factorial : ℝ≥0∞) ≠ 0 := by positivity
  refine ⟨((integrable_smul_measure hp (by finiteness)).mp hf.finite).const_mul _, ?_, ?_⟩
  · have hh := hf.zero
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast] at hh
    rwa [integral_const_mul]
  intro v hv
  have hh := hf.test v hv
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast] at hh
  simpa only [mul_assoc, integral_const_mul] using hh

end SmallEigenvalues.Heat
