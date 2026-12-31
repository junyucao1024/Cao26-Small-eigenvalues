module

public import SmallEigenvalues.Volume.Closed
public import SmallEigenvalues.Volume.Product

/-!
# Differentiating the density with a cutoff

For a real cutoff χ and a complex base velocity b, multiply the row
of cofactors by χ and take its real divergence in the direction b.
Closedness leaves just the derivative of χ along the horizontal lift,
weighted by the determinant of the vertical metric.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open KahlerForm

theorem direction (v : Space n) :
    ∑ j, v j • EuclideanSpace.single j (1 : ℂ) = v := by
  apply (cart n).injective
  funext i
  simp [Finset.sum_apply, cart, Pi.single_apply]

theorem scalar_action (v : Space n) (b : ℂ) :
    b • v = b.re • v + b.im • (Complex.I • v) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul b.im, ← mul_smul,
    ← add_smul, Complex.re_add_im]

variable {χ : Space n → ℝ} {z : Space n}

/-- Evaluation of a real differential from its (1,0) part. -/
theorem partial_direction (h : DifferentiableAt ℝ χ z) (j : Fin n) (b : ℂ) :
    2 * (chartPartialZComplex (fun w => (χ w : ℂ)) z j * b).re =
      fderiv ℝ χ z (b • EuclideanSpace.single j 1) := by
  have hd : fderiv ℝ (fun w => (χ w : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ χ z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [chartPartialZComplex, hd, scalar_action _ b]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    map_add, map_smul, smul_eq_mul, div_mul_eq_mul_div, Complex.div_ofNat_re,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem sum_partial (h : DifferentiableAt ℝ χ z) (v : Space n) :
    2 * (∑ j, chartPartialZComplex (fun w => (χ w : ℂ)) z j * v j).re =
      fderiv ℝ χ z v := by
  rw [Complex.re_sum, Finset.mul_sum]
  simp_rw [partial_direction h]
  rw [← map_sum, direction]

variable {φ ψ : Space (n + 1) → ℝ} {x : Space (n + 1)} {U : Set (Space (n + 1))}

/-- The compactly supported cofactor entries when ψ has compact support. -/
@[expose] def flux (φ ψ : Space (n + 1) → ℝ) (j : Fin (n + 1))
    (w : Space (n + 1)) : ℂ := ψ w * (complexHessian φ w).adjugate 0 j

theorem flux_divergence (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ φ U) (hx : x ∈ U)
    (hp : DifferentiableAt ℝ ψ x) (hv : (vertical (complexHessian φ x)).PosDef) (b : ℂ) :
    2 * ((∑ j, chartPartialZComplex (flux φ ψ j) x j) * b).re =
      (vertical (complexHessian φ x)).det.re * fderiv ℝ ψ x (lift (complexHessian φ x) b) := by
  let A := complexHessian φ x
  have hd := hessian_smooth ho hf hx
  have ha : DifferentiableAt ℝ (fun w => (ψ w : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hp
  have hc (j : Fin (n + 1)) : chartPartialZComplex (flux φ ψ j) x j =
      chartPartialZComplex (fun w => (ψ w : ℂ)) x j * A.adjugate 0 j +
      ψ x * chartPartialZComplex (fun w => (complexHessian φ w).adjugate 0 j) x j :=
    chartPartialZComplex_mul ha
      ((adjugate_smooth hd 0 j).differentiableAt (by simp)) j
  simp_rw [hc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, cofactor_closed ho hf hx hv.isUnit, mul_zero,
    add_zero, ← smul_eq_mul (vertical (complexHessian φ x)).det.re, ← map_smul, ← sum_partial hp, Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdet : (vertical A).det ≠ 0 := hv.det_pos.ne'
  have he : ((vertical A).det.re : ℂ) = (vertical A).det :=
    Complex.ext rfl (Complex.pos_iff.mp hv.det_pos).2
  rw [PiLp.smul_apply, Complex.real_smul, lift_apply, he]
  change _ * A.adjugate 0 j * b = _ * ((vertical A).det * (b / (vertical A).det * A.adjugate 0 j))
  field_simp

end SmallEigenvalues.FibreVolume
