module

public import SmallEigenvalues.Volume.Flux
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Topology.Algebra.Support

/-!
# Integration of vertical derivatives

A slice of a compactly supported function has compact support. Each
vertical Wirtinger derivative integrates to zero on the slice, by
real integration by parts in the two corresponding directions.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open KahlerForm MeasureTheory

variable {f : Space n → ℂ} {s : ℂ}

theorem integrable_direction (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : Space n) :
    Integrable (fun z => fderiv ℝ f z v) :=
  ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) v)

theorem partial_integral (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (j : Fin n) :
    Integrable (fun z => chartPartialZComplex f z j) ∧
      ∫ z, chartPartialZComplex f z j = 0 := by
  let v := EuclideanSpace.single j (1 : ℂ)
  have hx := integrable_direction hf hc v
  have hy := integrable_direction hf hc (Complex.I • v)
  unfold chartPartialZComplex
  refine ⟨(hx.sub (hy.const_mul _)).div_const _, ?_⟩
  rw [integral_div, integral_sub hx (hy.const_mul _), integral_const_mul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hf hc,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hf hc]
  simp

variable {F : Space (n + 1) → ℂ}

theorem vertical_partial (hf : ContDiff ℝ 1 F) (s : ℂ) (z : Space n) (j : Fin n) :
    chartPartialZComplex (F ∘ slice s) z j =
      chartPartialZComplex F (slice s z) j.succ := by
  have h := ((slice_smooth (n := n) s).differentiable (by simp) z).hasFDerivAt
  have he := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp z (h.restrictScalars ℝ)).fderiv
  simp only [chartPartialZComplex, he, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, slice_deriv, fibre_direction]

theorem vertical_integral (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (s : ℂ) (j : Fin n) :
    Integrable (fun z => chartPartialZComplex F (slice s z) j.succ) ∧
      ∫ z, chartPartialZComplex F (slice s z) j.succ = 0 := by
  have h₁ : ContDiff ℝ 1 (F ∘ slice s) :=
    hf.comp (((slice_smooth s).of_le (by simp)).restrict_scalars ℝ)
  have h₂ : HasCompactSupport (F ∘ slice s) :=
    (hc.comp_homeomorph (pack n).toHomeomorph).comp_prodMk_right s
  simpa only [vertical_partial hf] using partial_integral h₁ h₂ j

theorem divergence_integral {G : Fin n → Space (n + 1) → ℂ}
    (hf : ∀ j, ContDiff ℝ 1 (G j)) (hc : ∀ j, HasCompactSupport (G j)) (s b : ℂ) :
    let d := fun z => 2 * ((∑ j, chartPartialZComplex (G j) (slice s z) j.succ) * b).re
    Integrable d ∧ ∫ z, d z = 0 := by
  let p := fun j z => chartPartialZComplex (G j) (slice s z) j.succ
  have h (j) : Integrable (p j) ∧ ∫ z, p j z = 0 :=
    vertical_integral (hf j) (hc j) s j
  have hi : Integrable (fun z => (∑ j, p j z) * b) :=
    (integrable_finsetSum _ (fun j _ => (h j).1)).mul_const _
  change Integrable (fun z => 2 * ((∑ j, p j z) * b).re) ∧
    ∫ z, 2 * ((∑ j, p j z) * b).re = 0
  refine ⟨hi.re.const_mul _, ?_⟩
  change (∫ z, 2 * Complex.reCLM ((∑ j, p j z) * b)) = 0
  rw [integral_const_mul, Complex.reCLM.integral_comp_comm hi, integral_mul_const,
    integral_finsetSum _ (fun j _ => (h j).1)]
  simp [fun j => (h j).2]

end SmallEigenvalues.FibreVolume
