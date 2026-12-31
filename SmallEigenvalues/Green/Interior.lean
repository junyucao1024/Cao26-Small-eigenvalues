module

public import SmallEigenvalues.Green.Scaling
import CalabiYau.Analysis.Elliptic.Schauder.InteriorProvider

/-!
# Oscillation on smaller balls

A contraction preserves the order-zero Hölder bound of the
coefficients. The interior estimate on the unit ball therefore gives
a single constant that works for all radii at most one.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {a p z : Space n} {r R b C : ℝ} {U V W : Set (Space n)}
    {u : Space n → ℝ} {A : Space n → Matrix (Fin n) (Fin n) ℂ}

variable {α K : ℝ≥0}

theorem holder_dilate {f : Space n → ℂ} (h : HolderBoundOn 0 α K W f)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : ball a r ⊆ W) :
    HolderBoundOn 0 α K (ball 0 1) (f ∘ dilate a r) := by
  have hmem := fun z (hz : z ∈ ball (0 : Space n) 1) => hs (dilate_mem a hr hz)
  constructor
  · intro j hj z hz
    have := h.1 j hj (dilate a r z) (hmem z hz)
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using this
  intro z hz w hw
  have h' := h.2 _ (hmem z hz) _ (hmem w hw)
  rw [iteratedFDeriv_zero_eq_comp] at h' ⊢
  refine h'.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ α.coe_nonneg) _)
  rw [edist_dist, edist_dist, dilate_dist a hr.le]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left dist_nonneg hr')

theorem holder_const (he : ∀ z ∈ U, u z = b) (hb : |b| ≤ K) :
    HolderBoundOn 0 α K U u := by
  constructor
  · intro j hj z hz
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [norm_iteratedFDeriv_zero, he z hz, Real.norm_eq_abs]
    exact hb
  intro z hz w hw
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, he z hz, he w hw,
    edist_self, zero_le]

/-- The scale-invariant local gradient estimate in increment form. -/
@[expose] def Oscillation (A : Space n → Matrix (Fin n) (Fin n) ℂ) (W : Set (Space n)) (S : ℝ) : Prop :=
  ∀ ⦃u : Space n → ℝ⦄ ⦃b : ℝ⦄, ContDiffOn ℝ ∞ u W → (∀ z ∈ W, complexEllipticOp A u z = b) →
    ∀ a r, 0 < r → r ≤ 1 → ball a r ⊆ W → ∀ B : ℝ, 0 ≤ B → (∀ z ∈ ball a r, |u z| ≤ B) →
      ∀ z ∈ ball (0 : Space n) (1 / 2), |u (dilate a r z) - u a| ≤ S * (|b| + B) * ‖z‖

set_option maxHeartbeats 500000 in
theorem oscillation {lam : ℝ≥0} (ha : 0 < α) (ha' : α < 1) (hl : 0 < lam)
    (hc : ∀ j k, ContDiffOn ℝ ∞ (fun z => A z j k) W)
    (hell : IsUniformlyEllipticOn A lam W)
    (hh : ∀ j k, HolderBoundOn 0 α K W (fun z => A z j k)) :
    ∃ S : ℝ, 0 < S ∧ Oscillation A W S := by
  let V : Set (Space n) := closedBall 0 (1 / 2)
  have hV : V ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨S, hS⟩ := (interiorSchauderEstimate_all n).holderBoundOn_of_contDiffOn 0 α ha ha'
    lam K hl (ball 0 1) V isOpen_ball (by simpa [V] using isCompact_closedBall (0 : Space n) (1 / 2))
    (by simpa only [V, isClosed_closedBall.closure_eq] using hV)
  refine ⟨(S : ℝ) + 1, by positivity, ?_⟩
  intro u b hu he a r hr hr' hs B hb hub z hz
  let q := dilate a r
  have hq : MapsTo q (ball 0 1) W := fun _ hw => hs (dilate_mem _ hr hw)
  have hd : ContDiffOn ℝ ∞ q (ball 0 1) := (smooth_dilate a r).contDiffOn
  have hqu := hu.comp hd hq
  have hop (w) (hw : w ∈ ball (0 : Space n) 1) :
      complexEllipticOp (A ∘ q) (u ∘ q) w = r ^ 2 * b := by
    have hu' := ((hu.mono hs).contDiffAt (isOpen_ball.mem_nhds (dilate_mem a hr hw))).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)
    rw [operator_dilate _ hu', he _ (hq hw)]
  have hh' : HolderBoundOn 0 α (⟨|b|, abs_nonneg _⟩ : ℝ≥0) (ball 0 1)
      (complexEllipticOp (A ∘ q) (u ∘ q)) := by
    apply holder_const hop
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.le hr')
  have h := hS (A ∘ q) (u ∘ q) (fun j k => (hc j k).comp hd hq) hqu
    (fun _ hw => hell _ (hq hw)) (fun j k => holder_dilate (hh j k) hr hr' hs)
    ⟨B, hb⟩ _ hh' (fun _ hw => hub _ (dilate_mem a hr hw))
  have hder (w) (hw : w ∈ V) : ‖fderiv ℝ (u ∘ q) w‖ ≤ ((S : ℝ) + 1) * (|b| + B) := by
    have hi := h.1 1 (by decide) w hw
    rw [norm_iteratedFDeriv_one, NNReal.coe_mul] at hi
    change ‖fderiv ℝ (u ∘ q) w‖ ≤ (S : ℝ) * (|b| + B) at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity))
  have hinc := (convex_closedBall (0 : Space n) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hqu.contDiffAt (isOpen_ball.mem_nhds (hV hw))).differentiableAt (by simp))
    hder (mem_closedBall_self (by norm_num)) (ball_subset_closedBall hz)
  simpa only [Function.comp_apply, q, dilate_zero, sub_zero, Real.norm_eq_abs] using hinc

end SmallEigenvalues.Green
