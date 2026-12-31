module

public import SmallEigenvalues.Green.Depth

/-!
# A local supremum bound from integral control

The radius of the ball with large values is proportional to the
distance of the weighted maximum from the boundary. Its volume
cancels the weight.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {a p z : Space n} {r R b C : ℝ} {U V W : Set (Space n)}
    {u : Space n → ℝ} {A : Space n → Matrix (Fin n) (Fin n) ℂ}

variable {d : ℕ} {δ S T B : ℝ}

theorem peak_weight (hd : 0 < d) (hr' : R ≤ 1)
    (hS : 0 < S) (ho : Oscillation A (closedBall p R) S)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hSδ : S * (1 + 2 ^ d) * δ ≤ 1 / 2)
    (hu : ContDiffOn ℝ ∞ u (closedBall p R)) (he : ∀ z ∈ closedBall p R, complexEllipticOp A u z = b)
    (hi : MassBound d (closedBall p R) u T)
    (ha : a ∈ closedBall p R)
    (hm : ∀ z ∈ closedBall p R, |u z| * (R - dist z p) ^ d ≤
      |u a| * (R - dist a p) ^ d) :
    |u a| * (R - dist a p) ^ d ≤ max |b| (2 * 2 ^ d * T / δ ^ d) := by
  have h₀ : 0 ≤ R - dist a p := sub_nonneg.mpr (mem_closedBall.mp ha)
  rcases h₀.eq_or_lt with heq | hp
  · rw [← heq, zero_pow hd.ne', mul_zero]
    exact (abs_nonneg _).trans (le_max_left _ _)
  by_cases hb : |u a| ≤ |b|
  · have h₁ : R - dist a p ≤ 1 := (sub_le_self _ dist_nonneg).trans hr'
    exact ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h₀ h₁)).trans hb).trans
      (le_max_left _ _)
  let r := (R - dist a p) / 2
  have hr₀ : 0 < r := half_pos hp
  have hr₁ : r ≤ 1 := by unfold r; linarith [dist_nonneg (x := a) (y := p)]
  have ha' : R - dist a p = 2 * r := (mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
  have hs : ball a r ⊆ closedBall p R := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z a p, mem_ball.mp hz])
  have hs' : ball a (δ * r) ⊆ closedBall p R :=
    (ball_subset_ball (mul_le_of_le_one_left hr₀.le (by linarith : δ ≤ 1))).trans hs
  have hl := spread hS ho hu he hr₀ hr₁ hs hδ' hSδ (le_of_not_ge hb)
    (height_on_ball hr₀ ha' hm)
  have ht := hi a _ (mul_pos hδ hr₀) hs' _ (by positivity) hl
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (pow_pos hδ _), ha', mul_pow]
  calc
    _ = (2 * 2 ^ d) * (|u a| / 2 * (δ * r) ^ d) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

theorem interior_bound (hd : 0 < d) (hr : 0 < R) (hr' : R ≤ 1)
    (hS : 0 < S) (ho : Oscillation A (closedBall p R) S) (b T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Space n → ℝ, ContDiffOn ℝ ∞ u (closedBall p R) →
      (∀ z ∈ closedBall p R, complexEllipticOp A u z = b) →
      MassBound d (closedBall p R) u T → ∀ z ∈ ball p (R / 2), |u z| ≤ B := by
  let δ := min (1 / 2) (1 / 2 / (S * (1 + 2 ^ d)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hSδ : S * (1 + 2 ^ d) * δ ≤ 1 / 2 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  let B := max |b| (2 * 2 ^ d * T / δ ^ d)
  have hb : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨B / (R / 2) ^ d, by positivity, fun u hu he hi z hz => ?_⟩
  have hc : ContinuousOn (fun y => |u y| * (R - dist y p) ^ d) (closedBall p R) :=
    hu.continuousOn.abs.mul ((continuous_const.sub (continuous_id.dist continuous_const)).pow d).continuousOn
  obtain ⟨a, ha, hm⟩ := (isCompact_closedBall p R).exists_isMaxOn
    ⟨p, mem_closedBall_self hr.le⟩ hc
  have hw := peak_weight hd hr' hS ho hδ (min_le_left _ _) hSδ hu he hi ha (fun _ h => hm h)
  have hz' : z ∈ closedBall p R := mem_closedBall.mpr (by linarith [mem_ball.mp hz])
  apply (le_div_iff₀ (pow_pos (half_pos hr) d)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hr).le
    (by linarith [mem_ball.mp hz] : R / 2 ≤ R - dist z p) d)
    (abs_nonneg _)).trans ((hm hz').trans hw)

end SmallEigenvalues.Green
