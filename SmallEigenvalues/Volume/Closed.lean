module

public import SmallEigenvalues.Volume.Row
public import CalabiYau.Geometry.Kahler.Laplacian.Cofactor
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# Closedness in coordinates

The first two holomorphic indices of the derivative of a complex
Hessian are symmetric. Freezing one antiholomorphic column preserves
the symmetry. This gives the divergence identity even for a degenerate
ambient form.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open ContinuousAlternatingMap KahlerForm

variable {U : Set (Space n)} {f : Space n → ℝ} {z : Space n}

theorem hessian_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U)
    (j k : Fin n) : ContDiffAt ℝ ∞ (fun w => complexHessian f w j k) z := by
  have h := (ContDiffOn.ddbar ho hf).contDiffAt (ho.mem_nhds hz)
  have he (v : Fin 2 → Space n) : ContDiffAt ℝ ∞ (fun w => ddbar f w v) z :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ v).contDiff.contDiffAt.comp _ h
  simp only [complexHessian, coeffMatrix, Matrix.of_apply]
  have hc (v : Fin 2 → Space n) : ContDiffAt ℝ ∞ (fun w => (ddbar f w v : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (he v)
  exact ((hc _).sub (contDiffAt_const.mul (hc _))).div_const _

theorem hessian_closed (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U) :
    extDeriv (ddbar f) z = 0 := by
  let η := fun w => ofSubsingleton ℝ (Space n) ℝ (0 : Fin 1)
    ((fderiv ℝ f w).comp (EuclideanSpace.complexStructure n))
  let L : (Space n →L[ℝ] ℝ) →L[ℝ] (Space n [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearMap
  have hfd := (hf.fderiv_of_isOpen ho (m := ∞) le_rfl).contDiffAt (ho.mem_nhds hz)
  have hη : ContDiffAt ℝ ∞ η z := L.contDiff.contDiffAt.comp _
    (hfd.clm_comp contDiffAt_const)
  change extDeriv ((-(1 / 2 : ℝ)) • extDeriv η) z = 0
  rw [extDeriv_smul, extDeriv_extDeriv_apply hη (by simp), smul_zero]

theorem hessian_symm (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hz : z ∈ U)
    (i j k : Fin n) :
    chartPartialZComplex (fun w => complexHessian f w j k) z i =
      chartPartialZComplex (fun w => complexHessian f w i k) z j := by
  apply chartPartialZComplex_coeffMatrix_symm
    (((ContDiffOn.ddbar ho hf).contDiffAt (ho.mem_nhds hz)).of_le (by simp))
    (hessian_closed ho hf hz) _ i j k
  filter_upwards [ho.mem_nhds hz] with w hw
  exact isOneOne_ddbar ((hf.contDiffAt (ho.mem_nhds hw)).of_le (by simp))

variable {G : Space n → Matrix (Fin n) (Fin n) ℂ}

theorem adjugate_smooth (hd : ∀ i j, ContDiffAt ℝ ∞ (fun w => G w i j) z)
    (i j : Fin n) : ContDiffAt ℝ ∞ (fun w => (G w).adjugate i j) z :=
  ContDiffAt.matrix_adjugate hd i j

/-- The Jacobi formula contracts against the two symmetric indices. -/
theorem adjugate_closed (hd : ∀ i j, ContDiffAt ℝ 1 (fun w => G w i j) z)
    (hs : ∀ i j k, chartPartialZComplex (fun w => G w j k) z i =
      chartPartialZComplex (fun w => G w i k) z j) (hu : IsUnit (G z)) (k : Fin n) :
    ∑ j, chartPartialZComplex (fun w => (G w).adjugate k j) z j = 0 := by
  let T := fun j a b => chartPartialZComplex (fun w => G w a b) z j
  let B := (G z)⁻¹
  have hdet : (G z).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  have he : ∀ᶠ w in 𝓝 z, (G w).adjugate = (G w).det • (G w)⁻¹ := by
    filter_upwards [(ContDiffAt.matrix_det hd).continuousAt.eventually_ne hdet] with w hw
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hw, one_smul]
  have hc (j : Fin n) :
      chartPartialZComplex (fun w => (G w).adjugate k j) z j = (G z).det *
        ((∑ a, ∑ b, B a b * T j b a * B k j) - ∑ a, ∑ b, B k a * T j a b * B b j) := by
    have e : (fun w => (G w).adjugate k j) =ᶠ[𝓝 z]
        (fun w => (G w).det * (G w)⁻¹ k j) := by
      filter_upwards [he] with w hw
      rw [hw]; rfl
    rw [show chartPartialZComplex _ _ _ = _ from
      (show chartPartialZComplex (fun w => (G w).adjugate k j) z j =
        chartPartialZComplex (fun w => (G w).det * (G w)⁻¹ k j) z j by
          unfold chartPartialZComplex; rw [e.fderiv_eq]),
      chartCofactor_partial_formula hd hu]
    simp [B, T, Matrix.trace, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  simp_rw [hc]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, cofactor_divergence_algebra B T hs,
    sub_self, mul_zero]

variable {V : Set (Space (n + 1))} {φ : Space (n + 1) → ℝ} {x : Space (n + 1)}

/-- The required cofactor identity only needs a nonsingular vertical block. -/
theorem cofactor_closed (ho : IsOpen V) (hf : ContDiffOn ℝ ∞ φ V) (hx : x ∈ V)
    (hv : IsUnit (vertical (complexHessian φ x))) :
    ∑ j, chartPartialZComplex (fun w => (complexHessian φ w).adjugate 0 j) x j = 0 := by
  let H := fun w => freeze (complexHessian φ w)
  have hd (i j) : ContDiffAt ℝ 1 (fun w => H w i j) x := by
    by_cases hj : j = 0
    · simp only [H, freeze, updateCol_apply, hj, ite_true]
      exact contDiffAt_const
    · simp only [H, freeze, updateCol_apply, hj, ite_false]
      exact (hessian_smooth ho hf hx i j).of_le (by simp)
  have hs (i j k) : chartPartialZComplex (fun w => H w j k) x i =
      chartPartialZComplex (fun w => H w i k) x j := by
    by_cases hk : k = 0
    · simp [H, freeze, hk, chartPartialZComplex]
    · simp only [H, freeze, updateCol_apply, hk, ite_false]
      exact hessian_symm ho hf hx i j k
  simpa only [H, freeze_cofactor] using adjugate_closed hd hs (freeze_unit _ hv) 0

end SmallEigenvalues.FibreVolume
