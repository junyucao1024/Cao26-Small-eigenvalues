module

public import SmallEigenvalues.Volume.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Topology.Algebra.Support

/-!
# The local first variation formula

Differentiating the integral of a cutoff against the vertical
determinant amounts to differentiating the cutoff itself along
the horizontal lift. The vertical divergences integrate to zero.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open MeasureTheory KahlerForm

variable {U : Set (Space (n + 1))} {φ ψ : Space (n + 1) → ℝ}
    (P : Piece U φ ψ)

/-- Local volume without the common factor 2^n. -/
@[expose] def contribution (φ ψ : Space (n + 1) → ℝ) (s : ℂ) :=
  ∫ z : Space n, part φ ψ (slice s z)

namespace Piece

include P

theorem part_smooth_prod :
    ContDiff ℝ 1 (part φ ψ ∘ pack n) :=
  P.smooth_part.comp ((pack n).contDiff.restrict_scalars ℝ)

omit P in
theorem part_compact_prod (hc : HasCompactSupport ψ) :
    HasCompactSupport (part φ ψ ∘ pack n) :=
  (compact_part hc).comp_homeomorph (pack n).toHomeomorph

theorem differentiable : Differentiable ℝ (contribution φ ψ) := fun s =>
  (TauCeti.hasFDerivAt_integral_of_contDiff_of_hasCompactSupport
    P.part_smooth_prod (part_compact_prod P.compact) s (ν := volume)).differentiableAt

theorem integrable_part (s : ℂ) : Integrable (fun z : Space n => part φ ψ (slice s z)) :=
  (P.smooth_part.continuous.comp (slice_smooth s).continuous).integrable_of_hasCompactSupport
    ((part_compact_prod P.compact).comp_prodMk_right s)

theorem first_variation (s b : ℂ) :
    Integrable (fun z : Space n => variation φ ψ b (slice s z)) ∧
    fderiv ℝ (contribution φ ψ) s b = ∫ z : Space n, variation φ ψ b (slice s z) := by
  let G := fun j : Fin n => flux φ ψ j.succ
  let D := fun z : Space n => fderiv ℝ (fun t => part φ ψ (pack n (t, z))) s b
  let d := fun z : Space n =>
    2 * ((∑ j, chartPartialZComplex (G j) (slice s z) j.succ) * b).re
  have he : (fun z : Space n => variation φ ψ b (slice s z)) = fun z => D z + d z := by
    funext z
    rw [P.variation_eq, Fin.sum_univ_succ, add_mul, Complex.add_re, mul_add, P.base_partial]
  have hD : Integrable D :=
    (ContinuousLinearMap.apply ℝ ℝ b).integrable_comp
      (TauCeti.integrable_fderiv_of_contDiff_of_hasCompactSupport
      P.part_smooth_prod (part_compact_prod P.compact) s (ν := volume))
  obtain ⟨hd, hv⟩ : Integrable d ∧ ∫ z, d z = 0 :=
    divergence_integral (G := G) (fun j => P.smooth_flux j.succ)
      (fun j => compact_flux P.compact j.succ) s b
  rw [he]
  refine ⟨hD.add hd, ?_⟩
  rw [integral_add hD hd, hv, add_zero]
  exact TauCeti.fderiv_integral_apply_of_contDiff_of_hasCompactSupport
    P.part_smooth_prod (part_compact_prod P.compact) s b

end Piece

end SmallEigenvalues.FibreVolume
