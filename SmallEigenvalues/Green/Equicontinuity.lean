module

public import SmallEigenvalues.Green.Chart

/-!
# Equicontinuity away from the support of the data

Only a constant right hand side is needed locally. This is exactly
the equation away from a shrinking approximate point source.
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

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem chart_ball {U : Set M} (h : U ∈ 𝓝 x) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ closedBall (e x x) R ⊆ (e x).target ∧
      MapsTo (e x).symm (closedBall (e x x) R) U := by
  have hx := mem_chart_source (Space n) x
  have ht := (e x).map_source hx
  have hmem := (e x).symm.continuousAt ht
    (show U ∈ 𝓝 ((e x).symm (e x x)) by rwa [(e x).left_inv hx])
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((e x).open_target.mem_nhds ht) hmem)
  have hsub := (closedBall_subset_closedBall (x := e x x) (min_le_left r 1)).trans hs
  exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun _ hz => (hsub hz).1,
    fun _ hz => (hsub hz).2⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : KahlerForm n M)

theorem equicontinuity (hn : 0 < n) {U : Set M} (h : U ∈ 𝓝 x)
    (b T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ u, Smooth n u → (∫ z, |u z| ∂g.volume) ≤ T →
      (∀ z ∈ U, g.laplacian u z = b) → |u y - u x| < ε := by
  obtain ⟨R, hr, hr', hs, hU⟩ := chart_ball (n := n) h
  let p := e x x
  obtain ⟨B, hb, hB⟩ := chart_bound g hn hr hr' hs b T
  obtain ⟨S, hS, ho⟩ := chart_oscillation g (isCompact_closedBall _ _) hs
  let D := S * (|b| + B)
  have hd : 0 ≤ D := by unfold D; positivity
  let δ := min (1 / 2) (ε / (D + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hx := mem_chart_source (Space n) x
  filter_upwards [(e x).open_source.eventually_mem hx,
    (e x).continuousAt hx (ball_mem_nhds p (mul_pos hδ (half_pos hr)))] with y hy hy' u hu hi he
  have hΔ : ∀ z ∈ closedBall p R, g.laplacian u ((e x).symm z) = b :=
    fun z hz => he _ (hU hz)
  have hq : ∀ z ∈ closedBall p R, complexEllipticOp (inverse g x) (u ∘ (e x).symm) z = b :=
    fun z hz => (laplace g hu (hs hz)).symm.trans (hΔ z hz)
  obtain ⟨w, hw, hew⟩ := rescaled_point (half_pos hr) (show e x y ∈ ball p (δ * (R / 2)) from hy')
  have hw' := mem_ball_zero_iff.mp hw
  have hinc := ho ((smooth_comp hu x).mono hs) hq p (R / 2) (half_pos hr) (by linarith)
    ((ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall)
    B hb (hB u hu hi hΔ) w (mem_ball_zero_iff.mpr (lt_min_iff.mp hw').1)
  have hlt : D * ‖w‖ < ε := by
    have he' := (lt_div_iff₀' (by positivity : 0 < D + 1)).mp (lt_min_iff.mp hw').2
    linarith [norm_nonneg w]
  simpa only [Function.comp_apply, hew, p, (e x).left_inv hy, (e x).left_inv hx] using
    hinc.trans_lt hlt

end SmallEigenvalues.Green
