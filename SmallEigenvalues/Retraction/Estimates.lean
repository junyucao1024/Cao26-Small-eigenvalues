module

public import SmallEigenvalues.Retraction.Integral

/-!
# Integral estimates for the volume form and the energy

These are the two estimates from the quantitative retraction, in
independent coordinates on a compact part of one central face.
The weight in the first estimate may change sign.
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

variable {φ : Ambient p q → ℝ} {g : Space n → Ambient p q}

local notation "ι" => flat h

theorem graph_inj (hg : ∀ u ∈ domain h ε, GraphAt h F u g) :
    InjOn (transfer h F) (domain h ε) :=
  transfer_injOn h F g fun _ hu => (hg _ hu).germ.self_of_nhds

/-- Volume-form estimate with the L¹ norm of the original weight. -/
theorem volume_change (hφ : ∀ z ∈ ball (0 : Ambient p q) 1, ContDiffAt ℝ ∞ φ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε K : ℝ} {t : ℂ}
      {r : ℂ → ℝ → Ambient p q → Ambient p q → Prop} (F : TimeMap r ε t K)
      (g : Space n → Ambient p q), (∀ u ∈ domain h ε, GraphAt h F u g) →
      ∀ U : Set (Space n), IsCompact U → U ⊆ domain h ε →
      ∀ f₀ f : Space n → ℝ, ContinuousOn f₀ U → ContinuousOn f (transfer h F '' U) →
      EqOn (f ∘ transfer h F) f₀ U →
        |(∫ v in transfer h F '' U, jacobian (φ ∘ g) v * f v) -
          ∫ u in U, jacobian (φ ∘ ι) u * f₀ u| ≤
            C * (K * √‖t‖) * ∫ u in U, |f₀ u| := by
  obtain ⟨C, hc, hw⟩ := volume_error h hφ
  refine ⟨C, hc, ?_⟩
  intro ε K t r F g hg U hk hu f₀ f h₀ hf he
  have h₁ : ContinuousOn (jacobian (φ ∘ g)) (transfer h F '' U) := by
    rintro _ ⟨u, hU, rfl⟩
    exact (jacobian_continuous (GraphAt.nearby_smooth h F (hg _ (hu hU)) hφ)).continuousWithinAt
  have h₂ : ContinuousOn (jacobian (φ ∘ ι)) U := fun _ hx =>
    (jacobian_continuous ((central_smooth h hφ (hu hx)).of_le (by simp))).continuousWithinAt
  refine integral_error h F (graph_inj h F hg) hu hk.measurableSet
    ((h₁.mul hf).integrableOn_compact (hk.image (smooth_transfer h F).continuous))
    ((h₂.mul h₀).integrableOn_compact hk) (h₀.abs.integrableOn_compact hk) ?_
  intro u hU
  rw [show f (transfer h F u) = f₀ u from he hU, ← mul_assoc, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw F u g (hg u (hu hU))) (abs_nonneg _)

/-- Dirichlet estimate with the squared L² norm of the original differential.
The trial functions are compared by their actual pullback identity on germs. -/
theorem energy_change (hφ : ∀ z ∈ ball (0 : Ambient p q) 1, ContDiffAt ℝ ∞ φ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε K : ℝ} {t : ℂ}
      {r : ℂ → ℝ → Ambient p q → Ambient p q → Prop} (F : TimeMap r ε t K)
      (g : Space n → Ambient p q), (∀ u ∈ domain h ε, GraphAt h F u g) →
      ∀ U : Set (Space n), IsCompact U → U ⊆ domain h ε →
      ∀ f₀ f : Space n → ℝ, (∀ u ∈ U, ContDiffAt ℝ 2 f₀ u) →
      (∀ u ∈ U, ContDiffAt ℝ 2 f (transfer h F u)) →
      (∀ u ∈ U, f ∘ transfer h F =ᶠ[𝓝 u] f₀) →
        IntegrableOn (cost (φ ∘ g) f) (transfer h F '' U) ∧
        IntegrableOn (cost (φ ∘ ι) f₀) U ∧
        IntegrableOn (fun u => ‖fderiv ℝ f₀ u‖ ^ 2) U ∧
        |(∫ v in transfer h F '' U, cost (φ ∘ g) f v) -
          ∫ u in U, cost (φ ∘ ι) f₀ u| ≤
            C * (K * √‖t‖) * ∫ u in U, ‖fderiv ℝ f₀ u‖ ^ 2 := by
  obtain ⟨C, hc, hw⟩ := energy_error h hφ
  refine ⟨C, hc, ?_⟩
  intro ε K t r F g hg U hk hu f₀ f h₀ hf he
  have h₁ : IntegrableOn (cost (φ ∘ g) f) (transfer h F '' U) := by
    apply ContinuousOn.integrableOn_compact (hk.image (smooth_transfer h F).continuous)
    rintro _ ⟨u, hU, rfl⟩
    exact (cost_continuous (GraphAt.nearby_smooth h F (hg _ (hu hU)) hφ)
      (hf _ hU)).continuousWithinAt
  have h₂ : IntegrableOn (cost (φ ∘ ι) f₀) U :=
    ContinuousOn.integrableOn_compact hk (fun u hx =>
      (cost_continuous ((central_smooth h hφ (hu hx)).of_le (by simp)) (h₀ u hx)).continuousWithinAt)
  have h₃ : IntegrableOn (fun u => ‖fderiv ℝ f₀ u‖ ^ 2) U :=
    ContinuousOn.integrableOn_compact hk (fun u hx =>
      (((h₀ u hx).continuousAt_fderiv (by simp)).norm.pow 2).continuousWithinAt)
  refine ⟨h₁, h₂, h₃, integral_error h F (graph_inj h F hg) hu hk.measurableSet h₁ h₂ h₃ ?_⟩
  intro u hU
  have hd : fderiv ℝ (f ∘ transfer h F) u = fderiv ℝ f₀ u := (he u hU).fderiv_eq
  rw [fderiv_comp _ ((hf u hU).differentiableAt (by simp))
    ((smooth_transfer h F).differentiable (by simp) _)] at hd
  have h' := hw F u g (hg u (hu hU)) (fderiv ℝ f (transfer h F u))
  dsimp only at h'
  rw [hd] at h'
  exact h'

end SmallEigenvalues.Retraction
