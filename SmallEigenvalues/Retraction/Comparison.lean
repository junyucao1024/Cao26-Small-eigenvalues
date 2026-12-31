module

public import SmallEigenvalues.Retraction.Scaling

/-!
# Quantitative pullback on a time slice

The transfer maps the independent coordinates on the central face to
the independent coordinates on the moving graph. The bound is uniform
in the graph, the lift and the choice of test function.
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

variable {f : Space n → Ambient p q}

/-- A smooth real parametrization of the motion and the holomorphic
parametrization of its image give the same map on a neighbourhood. -/
theorem tangent_identity (hf : DifferentiableAt ℂ f (transfer h F u))
    (he : f ∘ transfer h F =ᶠ[𝓝 u] F.send ∘ flat h) (v : Space n) :
    fderiv ℂ f (transfer h F u) (fderiv ℝ (transfer h F) u v) =
      fderiv ℝ F.send (flat h u) (flat h v) := by
  have hd := ((hf.hasFDerivAt.restrictScalars ℝ).comp u
    ((smooth_transfer h F).differentiable (by simp) u).hasFDerivAt).fderiv
  rw [he.fderiv_eq, fderiv_comp _ (F.smooth_send.differentiable (by simp) _)
    ((flat h).differentiableAt.restrictScalars ℝ),
    ((flat h).hasFDerivAt.restrictScalars ℝ).fderiv] at hd
  exact congrArg (fun A : Space n →L[ℝ] Ambient p q => A v) hd.symm

theorem coefficient_bound (h : p + q = n) :
    ∃ B : ℝ, 1 ≤ B ∧ n ≤ B ∧ ‖flat h‖ ≤ B ∧ tangentBound h ≤ B ∧ projectionBound h ≤ B ∧
      inverseBound h ≤ B := by
  refine ⟨max 1 (max n (max ‖flat h‖
    (max (tangentBound h) (max (projectionBound h) (inverseBound h))))), ?_⟩
  simp [le_sup_iff]

theorem compare_frame {d : ℕ} {W : Arguments n (Ambient p q) → ℝ} (hw : Density d W) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε K : ℝ} {t : ℂ}
      {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop} (F : TimeMap rel ε t K),
      0 < ε → ε ≤ 1/2 → ∀ u ∈ domain h ε, ∀ f : Space n → Ambient p q,
      DifferentiableAt ℂ f (transfer h F u) → ‖fderiv ℂ f (transfer h F u)‖ ≤ n →
      f ∘ transfer h F =ᶠ[𝓝 u] F.send ∘ flat h →
      ∀ L : Space n →L[ℝ] ℝ,
      let J := fderiv ℝ (transfer h F) u
      |abs J.det * W ((f (transfer h F u), fderiv ℂ f (transfer h F u)), L) -
        W ((flat h u, flat h), L.comp J)| ≤ C * (K * √‖t‖) * ‖L.comp J‖ ^ d := by
  obtain ⟨B, hb, hn, hf, hg, hp, hi⟩ := coefficient_bound h
  obtain ⟨C, hc, hC⟩ := hw.compare B hb
  refine ⟨C, hc, ?_⟩
  intro ε K t r F hε h₁ u hu f hd hL he L
  have hk := (norm_nonneg _).trans (F.derivative _ hu)
  have hh := tangent_identity h F hd he
  have hz : f (transfer h F u) = F.send (flat h u) := he.self_of_nhds
  refine hC _ hk (F.small.trans (by norm_num)) _ ?_ _ ?_ ?_ _ _
    (hL.trans hn) hf ((graph_close h F hu hL hh).trans
      (mul_le_mul_of_nonneg_right hg hk)) _ ((transfer_close h F hu).trans
      (mul_le_mul_of_nonneg_right hp hk)) _ ((inverse_estimate h F hu hL hh L).trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  · rw [hz]
    exact F.send_closed hu hε h₁
  · exact closedBall_subset_closedBall (by norm_num : (3:ℝ)/4 ≤ 7/8) hu.1
  · rw [hz]
    exact (F.shift hu).trans (mul_le_of_le_one_right hk (h₁.trans (by norm_num)))

end SmallEigenvalues.Retraction
