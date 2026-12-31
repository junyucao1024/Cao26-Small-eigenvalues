module

public import SmallEigenvalues.Green.Scaling

/-!
# Compactly supported model for detecting a point mass

The model is exactly the squared norm near zero. Its second
derivatives after scaling have a fixed bound on the unit ball.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {a p z : Space n} {r R b C : ℝ} {U V W : Set (Space n)}
    {u : Space n → ℝ} {A : Space n → Matrix (Fin n) (Fin n) ℂ}

theorem hessian_germ {v : Space n → ℝ} (he : u =ᶠ[𝓝 z] v) :
    complexHessian u z = complexHessian v z := by
  unfold complexHessian ddbar
  congr 2
  apply EventuallyEq.extDeriv_eq
  filter_upwards [he.fderiv (𝕜 := ℝ)] with w hw
  rw [hw]

theorem hessian_zero (z : Space n) :
    complexHessian (fun _ => 0) z = 0 := by
  ext j k
  rw [complexHessian_apply contDiffAt_const]
  simp

theorem continuous_hessian (hu : ContDiff ℝ ∞ u) : Continuous (complexHessian u) := by
  have hd : Continuous (ddbar u) := continuousOn_univ.mp
    (ContDiffOn.ddbar isOpen_univ hu.contDiffOn).continuousOn
  have h (v : Fin 2 → Space n) : Continuous fun z => ddbar u z v :=
    (ContinuousAlternatingMap.apply ℝ _ _ v).continuous.comp hd
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [complexHessian, coeffMatrix, Matrix.of_apply]
  exact ((Complex.continuous_ofReal.comp (h _)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (h _)))).div_const 2

theorem hessian_scaled (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (dilate a r z))
    {v : Space n → ℝ} (hv : ContDiffAt ℝ 2 v z)
    (he : u ∘ dilate a r =ᶠ[𝓝 z] r ^ 2 • v) :
    complexHessian u (dilate a r z) = complexHessian v z := by
  have h := hessian_germ he
  simp only [complexHessian, ddbar_dilate hu, ddbar_smul hv, coeffMatrix_smul] at h
  exact smul_right_injective _ (pow_pos hr 2).ne' h

/-- A fixed smooth profile with complex Hessian equal to one at zero. -/
theorem model (n : ℕ) :
    ∃ v : Space n → ℝ, ContDiff ℝ ∞ v ∧ Function.support v ⊆ ball 0 1 ∧
      complexHessian v 0 = 1 := by
  let η : ContDiffBump (0 : Space n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let v := fun z => η z * ‖z‖ ^ 2
  refine ⟨v, η.contDiff.mul (contDiff_id.norm_sq ℝ), ?_, ?_⟩
  · intro z hz
    have h : z ∈ Function.support ⇑η := fun he => hz (by simp [v, he])
    rw [η.support_eq] at h
    exact h
  · rw [← complexHessian_normSq (0 : Space n)]
    apply hessian_germ
    filter_upwards [η.eventuallyEq_one] with z hz
    exact congrArg (· * ‖z‖ ^ 2) (show η z = 1 from hz) |>.trans (one_mul _)

end SmallEigenvalues.Green
