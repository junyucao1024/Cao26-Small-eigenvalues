module

public import SmallEigenvalues.Retraction.Comparison
public import SmallEigenvalues.Retraction.Area

/-!
# Quantitative pullback of the volume and Dirichlet densities

The estimates apply to any smooth potential on the chart. Neither
the full ambient form nor the central slice needs to be positive.
The covector on the central plane is the pullback of the one on
the moving graph.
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

open ContinuousAlternatingMap

variable {φ : Ambient p q → ℝ} {g : Space n → Ambient p q}

structure GraphAt (h : p + q = n)
    {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop} (F : TimeMap rel ε t K)
    (u : Space n) (g : Space n → Ambient p q) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/2
  mem : u ∈ domain h ε
  smooth : ContDiffAt ℂ 2 g (transfer h F u)
  bound : ‖fderiv ℂ g (transfer h F u)‖ ≤ n
  germ : g ∘ transfer h F =ᶠ[𝓝 u] F.send ∘ flat h

local notation "Q" => transfer h F
local notation "ι" => flat h

theorem matrices (hg : GraphAt h F u g)
    (hφ : ∀ z ∈ ball (0 : Ambient p q) 1, ContDiffAt ℝ ∞ φ z) :
    (ddbar (affineSlice φ (g (Q u), fderiv ℂ g (Q u))) 0).coeffMatrix =
        (ddbar (φ ∘ g) (Q u)).coeffMatrix ∧
      (ddbar (affineSlice φ (ι u, ι)) 0).coeffMatrix =
        (ddbar (φ ∘ ι) u).coeffMatrix := by
  have hm : g (Q u) ∈ ball 0 1 := by
    rw [show g (Q u) = F.send (ι u) from hg.germ.self_of_nhds]
    exact F.send_mem hg.mem
  refine ⟨tangent_matrix hg.smooth ((hφ _ hm).of_le (by simp)), ?_⟩
  have he := tangent_matrix (f := ι) (z := u) (ι).contDiff.contDiffAt
    ((hφ _ (region_mem hg.mem)).of_le (by simp))
  rw [(ι).hasFDerivAt.fderiv] at he
  exact he

theorem volume_error (hφ : ∀ z ∈ ball (0 : Ambient p q) 1, ContDiffAt ℝ ∞ φ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε K : ℝ} {t : ℂ}
      {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop} (F : TimeMap rel ε t K)
      (u : Space n) (g : Space n → Ambient p q), GraphAt h F u g →
        |abs (fderiv ℝ (transfer h F) u).det * jacobian (φ ∘ g) (transfer h F u) -
          jacobian (φ ∘ ι) u| ≤ C * (K * √‖t‖) := by
  obtain ⟨C, hc, hw⟩ := compare_frame h (volume_density n hφ)
  refine ⟨C, hc, ?_⟩
  intro ε K t r F u g hg
  obtain ⟨ha, hb⟩ := matrices h F hg hφ
  have he := hw F hg.pos hg.small u hg.mem g (hg.smooth.differentiableAt (by simp)) hg.bound hg.germ 0
  simpa only [volumeDensity, ha, hb, pow_zero, mul_one, jacobian] using he

theorem energy_error (hφ : ∀ z ∈ ball (0 : Ambient p q) 1, ContDiffAt ℝ ∞ φ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε K : ℝ} {t : ℂ}
      {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop} (F : TimeMap rel ε t K)
      (u : Space n) (g : Space n → Ambient p q), GraphAt h F u g →
      ∀ L : Space n →L[ℝ] ℝ, let J := fderiv ℝ (transfer h F) u
        |abs J.det * dirichlet (ddbar (φ ∘ g) (transfer h F u)).coeffMatrix L -
          dirichlet (ddbar (φ ∘ ι) u).coeffMatrix (L.comp J)| ≤
            C * (K * √‖t‖) * ‖L.comp J‖ ^ 2 := by
  obtain ⟨C, hc, hw⟩ := compare_frame h (energy_density n hφ)
  refine ⟨C, hc, ?_⟩
  intro ε K t r F u g hg L
  obtain ⟨ha, hb⟩ := matrices h F hg hφ
  have he := hw F hg.pos hg.small u hg.mem g (hg.smooth.differentiableAt (by simp)) hg.bound hg.germ L
  simpa only [energyDensity, Function.comp_apply, ha, hb] using he

end SmallEigenvalues.Retraction
