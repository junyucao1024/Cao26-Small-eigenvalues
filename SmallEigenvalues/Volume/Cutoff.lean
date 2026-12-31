module

public import SmallEigenvalues.Volume.Integration
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Cutoffs in a product chart

The potential need only be smooth on a neighbourhood of the support
of the cutoff. Off the support, the products and all the terms of the
divergence formula vanish locally.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open KahlerForm

/-- Hypotheses on one chart in the partition of unity. -/
structure Piece (U : Set (Space (n + 1))) (φ ψ : Space (n + 1) → ℝ) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ φ U
  cutoff : ContDiff ℝ 1 ψ
  compact : HasCompactSupport ψ
  contained : tsupport ψ ⊆ U
  positive : ∀ x ∈ U, (vertical (complexHessian φ x)).PosDef

variable {U : Set (Space (n + 1))} {φ ψ : Space (n + 1) → ℝ}
    {x : Space (n + 1)} (P : Piece U φ ψ)

/-- Vertical determinant. The factor 2^n is restored after differentiation. -/
@[expose] def density (φ : Space (n + 1) → ℝ) (x : Space (n + 1)) : ℝ :=
  (vertical (complexHessian φ x)).det.re

@[expose] def part (φ ψ : Space (n + 1) → ℝ) (x : Space (n + 1)) : ℝ :=
  ψ x * density φ x

@[expose] def variation (φ ψ : Space (n + 1) → ℝ) (b : ℂ) (x : Space (n + 1)) : ℝ :=
  density φ x * fderiv ℝ ψ x (lift (complexHessian φ x) b)

namespace Piece

include P

theorem zero_flux (hx : x ∉ U) (j) : flux φ ψ j =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport ψ from fun h => hx (P.contained h))] with w hw
  simp [flux, hw]

theorem smooth_flux (j) : ContDiff ℝ 1 (flux φ ψ j) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x P.cutoff.contDiffAt).mul
      ((adjugate_smooth (hessian_smooth P.isOpen P.smooth hx) 0 j).of_le (by simp))
  exact contDiffAt_const.congr_of_eventuallyEq (P.zero_flux hx j)

omit P in
theorem compact_flux (h : HasCompactSupport ψ) (j) : HasCompactSupport (flux φ ψ j) :=
  (h.comp_left (g := Complex.ofReal) (by simp)).mul_right
    (f' := fun w => (complexHessian φ w).adjugate 0 j)

theorem base_flux : flux φ ψ 0 = fun w => (part φ ψ w : ℂ) := by
  funext w
  rw [flux, cofactor_zero, part, density, Complex.ofReal_mul]
  by_cases hw : w ∈ U
  · exact congrArg _ (Complex.ext rfl (Complex.pos_iff.mp (P.positive w hw).det_pos).2.symm)
  simp [image_eq_zero_of_notMem_tsupport (show w ∉ tsupport ψ from fun h => hw (P.contained h))]

theorem smooth_part : ContDiff ℝ 1 (part φ ψ) := by
  have h := P.smooth_flux 0
  rw [P.base_flux] at h
  exact Complex.reCLM.contDiff.comp h

omit P in
theorem compact_part (h : HasCompactSupport ψ) : HasCompactSupport (part φ ψ) :=
  h.mul_right (f' := density φ)

theorem variation_eq (b : ℂ) (x : Space (n + 1)) :
    variation φ ψ b x =
      2 * ((∑ j, chartPartialZComplex (flux φ ψ j) x j) * b).re := by
  by_cases hx : x ∈ U
  · exact (flux_divergence P.isOpen P.smooth hx (P.cutoff.differentiable one_ne_zero x)
      (P.positive x hx) b).symm
  have he : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport ψ from fun h => hx (P.contained h))
  have hd (j) := (P.zero_flux hx j).fderiv_eq (𝕜 := ℝ)
  simp [variation, chartPartialZComplex, hd, he.fderiv_eq (𝕜 := ℝ)]

theorem base_partial (s b : ℂ) (z : Space n) :
    2 * (chartPartialZComplex (flux φ ψ 0) (slice s z) 0 * b).re =
      fderiv ℝ (fun t => part φ ψ (pack n (t, z))) s b := by
  let C := (pack n).toContinuousLinearMap.restrictScalars ℝ
  have H := (P.smooth_part.differentiable one_ne_zero).comp C.differentiable
  have hd := (H (s, z)).hasFDerivAt_slice_fst.fderiv
  have hf := (P.smooth_part.differentiable one_ne_zero _).hasFDerivAt.comp (s, z) C.hasFDerivAt
  rw [P.base_flux, partial_direction (P.smooth_part.differentiable one_ne_zero _),
    show fderiv ℝ (fun t => part φ ψ (pack n (t, z))) s = _ from hd, hf.fderiv]
  change _ = fderiv ℝ (part φ ψ) (slice s z) (pack n (b, 0))
  rw [base_direction]
  congr 1
  ext j
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj]

end Piece

end SmallEigenvalues.FibreVolume
