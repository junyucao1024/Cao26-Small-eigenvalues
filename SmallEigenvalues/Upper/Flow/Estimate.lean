module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Quantitative short-time flow estimates

For a trajectory starting in a coordinate ball, the first exit time is
bounded below by the distance to its boundary divided by the speed bound.
For two trajectories we apply the integral inequality for their difference
at a time of maximum separation. On the short interval N t ≤ 1/2 this
gives the differential estimate of §2.2 without differentiating under the
time integral.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Upper.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M N T r : ℝ} {z : E} {v : E → E} {γ δ : ℝ → E}

private theorem segment {g g' : ℝ → E} (h : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Ico 0 T, ‖g' t‖ ≤ M) {t} (ht : t ∈ Icc 0 T) :
    ‖g t - g 0‖ ≤ M * t := by
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
    (f := g) (f' := g') (a := 0) (b := T)
    (fun s hs => (h s hs).hasDerivWithinAt) hb t ht

/-- First exit estimate in a chart. Only local speed control enters. -/
theorem stays (hγ : ∀ t, HasDerivAt γ (v (γ t)) t)
    (hv : ∀ y ∈ ball z r, ‖v y‖ ≤ M) (hM : 0 ≤ M)
    (hshort : M * T + dist (γ 0) z < r) :
    ∀ t ∈ Icc 0 T, γ t ∈ ball z r ∧ dist (γ t) (γ 0) ≤ M * t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hin : ∀ t ∈ Icc 0 T, γ t ∈ ball z r := by
    intro t ht
    by_contra hout
    let A := Icc (0 : ℝ) T ∩ γ ⁻¹' (ball z r)ᶜ
    have hA : IsCompact A := isCompact_Icc.inter_right (isOpen_ball.isClosed_compl.preimage hc)
    obtain ⟨s, ⟨hs, he⟩, hmin⟩ := hA.exists_isLeast ⟨t, ht, hout⟩
    have hb (u) (hu : u ∈ Ico 0 s) : ‖v (γ u)‖ ≤ M := by
      apply hv
      by_contra h
      exact hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans hs.2⟩, h⟩)
    have hd := segment (g' := v ∘ γ)
      (fun u _ => hγ u) hb (right_mem_Icc.mpr hs.1)
    rw [← dist_eq_norm] at hd
    apply he
    exact (dist_triangle (γ s) (γ 0) z).trans_lt
      ((add_le_add_left (hd.trans (mul_le_mul_of_nonneg_left hs.2 hM)) _).trans_lt hshort)
  exact fun t ht => ⟨hin t ht, by
    rw [dist_eq_norm]
    exact segment (g' := v ∘ γ) (T := T) (fun u _ => hγ u)
      (fun s hs => hv _ (hin s (Ico_subset_Icc_self hs))) ht⟩

/-- The change of the difference of two solutions, with the small factor N t. -/
theorem drift (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (v (γ t)) t)
    (hδ : ∀ t ∈ Icc 0 T, HasDerivAt δ (v (δ t)) t)
    (hlip : ∀ t ∈ Icc 0 T, ‖v (γ t) - v (δ t)‖ ≤ N * ‖γ t - δ t‖)
    (hN : 0 ≤ N) (hT : 0 ≤ T) (hs : N * T ≤ 1/2) :
    ‖(γ T - γ 0) - (δ T - δ 0)‖ ≤ 2 * N * T * ‖γ 0 - δ 0‖ := by
  let f := fun t => γ t - δ t
  have hd (t) (ht : t ∈ Icc 0 T) :
      HasDerivAt f (v (γ t) - v (δ t)) t := (hγ t ht).sub (hδ t ht)
  have hc : ContinuousOn f (Icc 0 T) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨s, hs', hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc.norm
  have h t (ht : t ∈ Icc 0 T) : ‖f t - f 0‖ ≤ N * ‖f s‖ * t :=
    segment (g' := fun u => v (γ u) - v (δ u)) hd (fun u hu =>
      (hlip u (Ico_subset_Icc_self hu)).trans (mul_le_mul_of_nonneg_left
        (hmax (Ico_subset_Icc_self hu)) hN)) ht
  have hs₀ : ‖f s‖ ≤ 2 * ‖f 0‖ := by
    have h₁ : ‖f s - f 0‖ ≤ 1/2 * ‖f s‖ := by
      apply (h s hs').trans
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hs'.2 hN).trans hs)
        (norm_nonneg _)
    linarith [norm_sub_norm_le (f s) (f 0)]
  rw [show (γ T - γ 0) - (δ T - δ 0) = f T - f 0 by dsimp [f]; abel]
  apply (h T (right_mem_Icc.mpr hT)).trans
  calc
    _ ≤ N * (2 * ‖f 0‖) * T := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs₀ hN) hT
    _ = _ := by dsimp [f]; ring

/-- A local bound on the displacement gives the derivative estimate at
the initial point, in the same chart on both ends of the flow. -/
theorem differential {F : E → E} {x : E} {C : ℝ} (hf : DifferentiableAt ℝ F x) (hC : 0 ≤ C)
    (hd : ∀ᶠ y in 𝓝 x, ‖(F y - y) - (F x - x)‖ ≤ C * ‖y - x‖) :
    ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ C := by
  have h := norm_fderiv_le_of_lip' ℝ (f := F - id) (x₀ := x) hC hd
  rwa [fderiv_sub hf differentiableAt_id, fderiv_id] at h

end SmallEigenvalues.Upper.Flow
