module

public import SmallEigenvalues.Green.Hessian
public import SmallEigenvalues.Green.Equicontinuity

/-!
# Localized second-order tests on the manifold

Extend the rescaled profile by zero. A compact subset of the chart
contains its support. The factor r² makes the second derivatives
independent of the scale in the rescaled coordinates.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {p a z : Space n} {r R T : ℝ} {x y : M} {u f : M → ℝ}
    {W : Set (Space n)}

local notation "e" => chartAt (Space n)

variable [T2Space M] {ψ : Space n → ℝ}

@[expose] def cutoff (x : M) (ψ : Space n → ℝ) (r : ℝ) : M → ℝ :=
  (e x).source.indicator fun y => r ^ 2 * ψ (r⁻¹ • (e x y - e x x))

omit [T2Space M] [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem cutoff_support (x : M) (hs : Function.support ψ ⊆ ball 0 1) (hr : 0 < r) :
    Function.support (cutoff x ψ r) ⊆ (e x).symm '' closedBall (e x x) r := by
  intro y hy
  have he : y ∈ (e x).source := by
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  have h : r⁻¹ • (e x y - e x x) ∈ ball (0 : Space n) 1 :=
    hs (show ψ _ ≠ 0 from fun hz => hy (by simp [cutoff, he, hz]))
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    inv_mul_lt_iff₀ hr, mul_one, ← dist_eq_norm] at h
  exact ⟨_, mem_closedBall.mpr h.le, (e x).left_inv he⟩

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem cutoff_vanish (hs : Function.support ψ ⊆ ball 0 1) (hr : 0 < r)
    (ht : closedBall (e x x) r ⊆ (e x).target)
    (hy : y ∉ (e x).symm '' closedBall (e x x) r) :
    cutoff x ψ r =ᶠ[𝓝 y] fun _ => 0 := by
  have hc := (isCompact_closedBall _ _).image_of_continuousOn ((e x).symm.continuousOn.mono ht)
  filter_upwards [hc.isClosed.isOpen_compl.eventually_mem hy] with w hw
  by_contra hn
  exact hw (cutoff_support x hs hr hn)

theorem cutoff_smooth (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ ⊆ ball 0 1)
    (hr : 0 < r) (ht : closedBall (e x x) r ⊆ (e x).target) : Smooth n (cutoff x ψ r) := by
  intro y
  by_cases hy : y ∈ (e x).source
  · have hm : ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) ∞ (e x) y :=
      contMDiffOn_chart.contMDiffAt ((e x).open_source.mem_nhds hy)
    have hc : ContDiff ℝ ∞ (fun z : Space n => r ^ 2 * ψ (r⁻¹ • (z - e x x))) := by fun_prop
    refine (hc.contMDiff.contMDiffAt.comp y hm).congr_of_eventuallyEq ?_
    filter_upwards [(e x).open_source.eventually_mem hy] with z hz
    exact indicator_of_mem hz _
  apply contMDiffAt_const.congr_of_eventuallyEq (cutoff_vanish hs hr ht ?_)
  rintro ⟨z, hz, rfl⟩
  exact hy ((e x).map_target (ht hz))

omit [T2Space M] [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem cutoff_eq (hr : 0 < r) (hz : dilate (e x x) r z ∈ (e x).target) :
    cutoff x ψ r ((e x).symm (dilate (e x x) r z)) = r ^ 2 * ψ z := by
  rw [cutoff, indicator_of_mem ((e x).map_target hz), (e x).right_inv hz, dilate,
    add_sub_cancel_left, inv_smul_smul₀ hr.ne']

omit [T2Space M] in
theorem laplace_vanish (g : KahlerForm n M) (hu : Smooth n u)
    (h : u =ᶠ[𝓝 y] fun _ => 0) : g.laplacian u y = 0 := by
  have hy := mem_chart_source (Space n) y
  have ht := (e y).map_source hy
  have hh := laplace g hu ht
  rw [(e y).left_inv hy, complexEllipticOp] at hh
  have he : u ∘ (e y).symm =ᶠ[𝓝 (e y y)] fun _ => 0 := by
    have hc := (e y).symm.continuousAt ht
    rw [← (e y).left_inv hy] at h
    exact h.comp_tendsto hc
  rw [hh, hessian_germ he, hessian_zero, Matrix.mul_zero, Matrix.trace_zero, _root_.map_zero]

theorem laplace_cutoff (g : KahlerForm n M) (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ ball 0 1) (hr : 0 < r) (ht : closedBall (e x x) r ⊆ (e x).target)
    (hz : dilate (e x x) r z ∈ (e x).target) :
    g.laplacian (cutoff x ψ r) ((e x).symm (dilate (e x x) r z)) =
      RCLike.re (inverse g x (dilate (e x x) r z) * complexHessian ψ z).trace := by
  have hu := cutoff_smooth hψ hs hr ht
  rw [laplace g hu hz, complexEllipticOp]
  have hd := ((smooth_comp hu x).contDiffAt ((e x).open_target.mem_nhds hz)).of_le
    (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  refine congrArg (fun H => RCLike.re (inverse g x (dilate (e x x) r z) * H).trace)
    (hessian_scaled hr hd (hψ.contDiffAt.of_le (by simp)) ?_)
  filter_upwards [(smooth_dilate (e x x) r).continuous.continuousAt.eventually
    ((e x).open_target.eventually_mem hz)] with w hw
  exact cutoff_eq hr hw

end SmallEigenvalues.Green
