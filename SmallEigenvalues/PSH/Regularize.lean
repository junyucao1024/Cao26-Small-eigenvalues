module

public import SmallEigenvalues.PSH.Mollifier

/-!
# Smooth approximations on coordinate balls

Convergence follows from Lebesgue differentiation. On compactly
contained balls the complex Hessian is eventually nonnegative.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace PshLines
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.PSH

open Fibre

variable {n : ℕ} {z : Space n} {U : Set (Space n)} {f : Space n → ℝ}

open scoped Convolution
open ContinuousLinearMap (lsmul lsmul_apply)

def bump (n k : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨1 / (k + 1 : ℝ), 2 * (1 / (k + 1 : ℝ)), by positivity, by
    have h : 0 < 1 / (k + 1 : ℝ) := by positivity
    linarith⟩

theorem bump_radius (n : ℕ) : Tendsto (fun k => (bump n k).rOut) atTop (𝓝 0) := by
  simpa only [bump, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)

def smooth (f : Space n → ℝ) (k : ℕ) := translationPairing volume f ((bump n k).normed volume)

theorem smooth_eq (f : Space n → ℝ) (k : ℕ) :
    smooth f k = (bump n k).normed volume ⋆[lsmul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [lsmul_apply, smul_eq_mul, mul_comm (f y), ← neg_sub y x, ContDiffBump.normed_neg]

theorem smooth_contDiff (hi : LocallyIntegrable f volume) (k : ℕ) :
    ContDiff ℝ ∞ (smooth f k) :=
  contDiff_translationPairing hi (bump n k).hasCompactSupport_normed
    ((bump n k).contDiff_normed (n := ⊤))

theorem smooth_bound {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) (k : ℕ) (x : Space n) :
    ‖smooth f k x‖ ≤ C := by
  rw [smooth_eq, convolution_def]
  let b := bump n k
  calc
    _ ≤ ∫ y, b.normed volume y * C := by
      refine norm_integral_le_of_norm_le (b.integrable_normed.mul_const C)
        (Eventually.of_forall fun y => ?_)
      rw [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg ((bump n k).nonneg_normed _)]
      exact mul_le_mul_of_nonneg_left (hc _) (b.nonneg_normed _)
    _ = C := by rw [integral_mul_const, b.integral_normed, one_mul]

theorem smooth_ae (hi : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun k => smooth f k x) atTop (𝓝 (f x)) := by
  simp only [smooth_eq]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (bump_radius n)
    (K := 2) (Eventually.of_forall fun _ => le_rfl) hi

theorem smooth_levi (ho : IsOpen U)
    (hp : PlurisubharmonicOn (fun x => (f x : EReal)) U)
    (hi : LocallyIntegrable f volume) {K : Set (Space n)} (hk : IsCompact K) (hs : K ⊆ U) :
    ∀ᶠ k in atTop, ∀ z ∈ K, ∀ v, 0 ≤ leviForm (smooth f k) z v := by
  obtain ⟨δ, hδ, hd⟩ := hk.exists_thickening_subset_open ho hs
  filter_upwards [(bump_radius n).eventually (gt_mem_nhds hδ)] with k hk'
  intro y hy v
  refine levi_mollified ho hp hi _ (fun w hw => hd ?_) v
  exact mem_thickening_iff.mpr ⟨y, hy, (mem_closedBall.mp hw).trans_lt hk'⟩

end SmallEigenvalues.PSH
