module

public import SmallEigenvalues.Retraction.Pullback

/-!
# Integrating the retraction error

This estimate works on any measurable part of a central slice. Smooth
Jacobian and Dirichlet densities on compact pieces meet its hypotheses.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold ENNReal

namespace SmallEigenvalues.Retraction

open Fibre Resolved Upper.Flow ProductGraph

variable {p q n : ℕ} (h : p + q = n) {ε K : ℝ} {t : ℂ}
    {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop}
    (F : TimeMap rel ε t K) {u v : Space n} {z : Ambient p q}

variable {U : Set (Space n)} {X Y M : Space n → ℝ} {a : ℝ}

theorem integral_error (hi : InjOn (transfer h F) (domain h ε)) (hu : U ⊆ domain h ε)
    (hm : MeasurableSet U) (hx : IntegrableOn X (transfer h F '' U))
    (hy : IntegrableOn Y U) (hg : IntegrableOn M U)
    (he : ∀ u ∈ U, |abs (fderiv ℝ (transfer h F) u).det * X (transfer h F u) - Y u| ≤ a * M u) :
    |(∫ v in transfer h F '' U, X v) - ∫ u in U, Y u| ≤ a * ∫ u in U, M u := by
  have h₁ := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
    (transfer_deriv h F U) (hi.mono hu) X).mp hx
  simp only [smul_eq_mul] at h₁
  rw [transfer_integral h F hi hm hu, ← integral_sub h₁ hy, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_ae (h₁.sub hy).abs
    (hg.const_mul a) ((ae_restrict_mem hm).mono he))

variable {φ : Ambient p q → ℝ} {g : Space n → Ambient p q}

theorem central_smooth (hφ : ∀ z ∈ ball (0 : Ambient p q) 1, ContDiffAt ℝ ∞ φ z)
    (hu : u ∈ domain h ε) :
    ContDiffAt ℝ ∞ (φ ∘ flat h) u :=
  (hφ _ (region_mem hu)).comp u ((flat h).contDiff.contDiffAt.restrict_scalars ℝ)

theorem GraphAt.nearby_smooth (hg : GraphAt h F u g)
    (hφ : ∀ z ∈ ball (0 : Ambient p q) 1, ContDiffAt ℝ ∞ φ z) :
    ContDiffAt ℝ 2 (φ ∘ g) (transfer h F u) := by
  have hz : g (transfer h F u) ∈ ball 0 1 := by
    rw [show g (transfer h F u) = F.send (flat h u) from hg.germ.self_of_nhds]
    exact F.send_mem hg.mem
  exact ((hφ _ hz).of_le (by simp)).comp _ (hg.smooth.restrict_scalars ℝ)

variable {f V : Space n → ℝ} {w : Space n}

theorem matrix_continuous (hf : ContDiffAt ℝ 2 f w) :
    ContinuousAt (fun x => (ddbar f x).coeffMatrix) w := by
  have h : ContDiffAt ℝ 2 (Function.uncurry (fun _ : ℝ => f)) (0, w) :=
    hf.comp (0, w) contDiffAt_snd
  exact (continuous_slice_matrix h).comp (f := fun x => (0, x)) (by fun_prop)

theorem jacobian_continuous (hf : ContDiffAt ℝ 2 f w) :
    ContinuousAt (jacobian f) w :=
  continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp (matrix_continuous hf)))

@[expose] def cost (f V : Space n → ℝ) : Space n → ℝ :=
  (fun p : Matrix (Fin n) (Fin n) ℂ × (Space n →L[ℝ] ℝ) => dirichlet p.1 p.2) ∘
    fun u => ((ddbar f u).coeffMatrix, fderiv ℝ V u)

theorem cost_continuous (hf : ContDiffAt ℝ 2 f w) (hv : ContDiffAt ℝ 2 V w) :
    ContinuousAt (cost f V) w := by
  unfold cost
  exact (continuous_dirichlet (n := n)).continuousAt.comp
    ((matrix_continuous hf).prodMk_nhds (hv.continuousAt_fderiv (by simp)))

end SmallEigenvalues.Retraction
