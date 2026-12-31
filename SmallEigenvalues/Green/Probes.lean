module

public import SmallEigenvalues.Green.Cutoff

/-!
# Detecting a point mass with bounded Laplacians

These tests have uniformly bounded Laplacians with a fixed positive
value at the centre. Off that point both the functions and their
Laplacians eventually vanish.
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

open scoped ComplexOrder

variable (g : KahlerForm n M)

omit [T2Space M] in
theorem inverse_continuous (hc : IsCompact W) (hs : W ⊆ (e x).target) :
    ContinuousOn (inverse g x) W := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  have ht := hs.trans (to_extended x)
  obtain ⟨_, _, h⟩ := g.exists_metricInChartInverseEntryHolderBound x W hc ht
    (1 / 2) (by norm_num) i j
  exact h.continuousOn.mono ht

omit [T2Space M] in
theorem uniform_trace (hψ : ContDiff ℝ ∞ ψ) (hc : IsCompact W) (hs : W ⊆ (e x).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ W, ∀ w ∈ closedBall (0 : Space n) 1,
      |RCLike.re (inverse g x z * complexHessian ψ w).trace| ≤ B := by
  let K := W ×ˢ closedBall (0 : Space n) 1
  let q (p : Space n × Space n) := inverse g x p.1 * complexHessian ψ p.2
  have h : ContinuousOn q K := ((inverse_continuous g hc hs).comp continuous_fst.continuousOn
    (fun p (hp : p ∈ K) => hp.1)).mul (((continuous_hessian hψ).comp continuous_snd).continuousOn)
  have ht : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => RCLike.re A.trace) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  obtain ⟨B, hb⟩ := (hc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (ht.comp_continuousOn h)
  exact ⟨max 0 B, le_max_left _ _, fun z hz w hw => (hb (z, w) ⟨hz, hw⟩).trans (le_max_right _ _)⟩

theorem bounds (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ ⊆ ball 0 1)
    (ht : closedBall (e x x) R ⊆ (e x).target) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r, 0 < r → r ≤ R → ∀ y,
      |cutoff x ψ r y| ≤ r ^ 2 * B ∧ |g.laplacian (cutoff x ψ r) y| ≤ B := by
  obtain ⟨B, hb, h⟩ := uniform_trace g hψ (isCompact_closedBall _ _) ht
  obtain ⟨C, hc⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  refine ⟨max B C, hb.trans (le_max_left _ _), fun r hr hr' y => ?_⟩
  have ht' := (closedBall_subset_closedBall hr').trans ht
  by_cases hy : y ∈ (e x).symm '' closedBall (e x x) r
  · obtain ⟨z, hz, rfl⟩ := hy
    let w := r⁻¹ • (z - e x x)
    have hw : w ∈ closedBall (0 : Space n) 1 := by
      rw [mem_closedBall_zero_iff]
      unfold w
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one,
        ← dist_eq_norm]
      exact hz
    have he : dilate (e x x) r w = z := by
      unfold w
      rw [dilate, smul_inv_smul₀ hr.ne', add_sub_cancel]
    have hd : dilate (e x x) r w ∈ (e x).target := he.symm ▸ ht' hz
    rw [← he, cutoff_eq hr hd, laplace_cutoff g hψ hs hr ht' hd, he, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact ⟨mul_le_mul_of_nonneg_left ((hc w hw).trans (le_max_right _ _)) (sq_nonneg _),
      (h z (closedBall_subset_closedBall hr' hz) w hw).trans (le_max_left _ _)⟩
  have he := cutoff_vanish hs hr ht' hy
  rw [laplace_vanish g (cutoff_smooth hψ hs hr ht') he, he.eq_of_nhds, abs_zero]
  exact ⟨mul_nonneg (sq_nonneg _) (hb.trans (le_max_left _ _)), hb.trans (le_max_left _ _)⟩

theorem probes (hn : 0 < n) (x : M) :
    ∃ (φ : ℝ → M → ℝ) (a B : ℝ), 0 < a ∧ 0 ≤ B ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), Smooth n (φ r) ∧ g.laplacian (φ r) x = a ∧
        ∀ y, |φ r y| ≤ r ^ 2 * B ∧ |g.laplacian (φ r) y| ≤ B) ∧
      ∀ y, y ≠ x → ∀ᶠ r in 𝓝[>] (0 : ℝ), g.laplacian (φ r) y = 0 := by
  obtain ⟨ψ, hψ, hs, h₀⟩ := model n
  obtain ⟨R, hr, _, ht, _⟩ := chart_ball (n := n) (x := x) univ_mem
  obtain ⟨B, hb, h⟩ := bounds g hψ hs ht
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he := mem_chart_source (Space n) x
  have hp := (g.posDef_metricInChart x (to_extended x ((e x).map_source he))).inv.trace_pos
  refine ⟨cutoff x ψ, _, B, (Complex.pos_iff.mp hp).1, hb, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with r (h₁ : 0 < r) (h₂ : r < R)
    have ht' := (closedBall_subset_closedBall h₂.le).trans ht
    refine ⟨cutoff_smooth hψ hs h₁ ht', ?_, h r h₁ h₂.le⟩
    have hv := laplace_cutoff g hψ hs h₁ ht' (z := 0) (by rw [dilate_zero]; exact (e x).map_source he)
    rw [dilate_zero, (e x).left_inv he, h₀, Matrix.mul_one] at hv
    exact hv
  intro y hy
  obtain ⟨t, ht₀, _, _, ht₁⟩ := chart_ball (n := n) (x := x)
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({y} : Set M)ᶜ from hy.symm))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht₀)] with r (h₁ : 0 < r) (h₂ : r < R) (h₃ : r < t)
  have ht' := (closedBall_subset_closedBall h₂.le).trans ht
  refine laplace_vanish g (cutoff_smooth hψ hs h₁ ht') (cutoff_vanish hs h₁ ht' ?_)
  rintro ⟨z, hz, he'⟩
  exact ht₁ (closedBall_subset_closedBall h₃.le hz) he'

end SmallEigenvalues.Green
