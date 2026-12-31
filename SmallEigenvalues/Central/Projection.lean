module

public import UniformSkoda.Reduction.Analytic
import Mathlib.Analysis.Complex.AbsMax

/-!
# Projection of a holomorphic hypersurface

Near a zero isolated on one transverse complex line, every nearby parallel
line contains a zero in the prescribed neighbourhood. We use the maximum
principle on the reciprocal on a disc, comparing its boundary to its centre.
-/

public section

open Filter Set Metric
open scoped Topology

namespace SmallEigenvalues.Central

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {x : E} {b : ℂ}

theorem analytic_slice (h : AnalyticAt ℂ F (x, b)) :
    AnalyticAt ℂ (fun z => F (x, z)) b :=
  h.comp (f := fun z => (x, z)) (analyticAt_const.prod analyticAt_id)

private theorem zero_in_disc {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ closedBall b r, AnalyticAt ℂ f z)
    (hlt : ∀ z ∈ sphere b r, ‖f b‖ < ‖f z‖) :
    ∃ z ∈ closedBall b r, f z = 0 := by
  by_contra! hn
  have hd : DifferentiableOn ℂ (fun z => (f z)⁻¹) (closure (ball b r)) := by
    rw [closure_ball b hr.ne']
    exact fun z hz => ((ha _ hz).differentiableAt.inv (hn z hz)).differentiableWithinAt
  obtain ⟨w, hw, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨b, mem_ball_self hr⟩ hd.diffContOnCl
  rw [frontier_ball b hr.ne'] at hw
  have he : ‖(f b)⁻¹‖ ≤ ‖(f w)⁻¹‖ := hm (subset_closure (mem_ball_self hr))
  rw [norm_inv, norm_inv] at he
  exact (inv_strictAnti₀ (norm_pos_iff.mpr (hn b (mem_closedBall_self hr.le)))
    (hlt w hw)).not_ge he

/-- Openness of the projection at a point with isolated vertical zero. -/
theorem project_zero (ha : AnalyticAt ℂ F (x, b)) (hz : F (x, b) = 0)
    (hn : ¬∀ᶠ z in 𝓝 b, F (x, z) = 0) {U : Set (E × ℂ)} (hU : U ∈ 𝓝 (x, b)) :
    ∀ᶠ y in 𝓝 x, ∃ z, (y, z) ∈ U ∧ F (y, z) = 0 := by
  have hline := ((analytic_slice ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left hn
  rw [eventually_nhdsWithin_iff] at hline
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp
    (inter_mem hU ha.eventually_analyticAt)
  obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hW hline)
  have hal : ∀ y ∈ V, ∀ z ∈ closedBall b r, (y, z) ∈ U ∧ AnalyticAt ℂ F (y, z) :=
    fun y hy z ht => @hVW (y, z) ⟨hy, (hrW ht).1⟩
  have hlt : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere b r, ‖F (y, b)‖ < ‖F (y, z)‖ := by
    apply (isCompact_sphere b r).eventually_forall_of_forall_eventually
    intro z hzs
    have hzc := sphere_subset_closedBall hzs
    have hne : z ≠ b := by
      rintro rfl
      exact hr.ne (dist_self z ▸ mem_sphere.mp hzs : 0 = r)
    have hl : ‖F (x, b)‖ < ‖F (x, z)‖ := by
      rw [hz, norm_zero]
      exact norm_pos_iff.mpr ((hrW hzc).2 hne)
    have hc : ContinuousAt (fun p : E × ℂ => F (p.1, b)) (x, z) :=
      ha.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl
    exact hc.norm.eventually_lt (hal x (mem_of_mem_nhds hV) z hzc).2.continuousAt.norm hl
  filter_upwards [hV, hlt] with y hy h
  obtain ⟨z, hz', he⟩ := zero_in_disc hr (fun z ht => (hal y hy z ht).2 |> analytic_slice) h
  exact ⟨z, (hal y hy z hz').1, he⟩

end SmallEigenvalues.Central
