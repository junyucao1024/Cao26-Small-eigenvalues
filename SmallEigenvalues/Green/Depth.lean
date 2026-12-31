module

public import SmallEigenvalues.Green.Interior

/-!
# Ruling out narrow peaks

Weight the absolute value by the distance to the boundary raised
to the real dimension. At a maximum the absolute value on a ball
of half that distance is at most a fixed multiple of its central
value. The interior estimate forces a comparable lower bound on a
smaller ball.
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

/-- The bound obtained by integrating any constant lower bound for
the absolute value over a ball. Here T includes the reciprocal of
the lower bound for the volume density. -/
@[expose] def MassBound (d : ℕ) (W : Set (Space n)) (u : Space n → ℝ) (T : ℝ) : Prop :=
  ∀ a r, 0 < r → ball a r ⊆ W → ∀ c : ℝ, 0 ≤ c →
    (∀ z ∈ ball a r, c ≤ |u z|) → c * r ^ d ≤ T

theorem rescaled_point (hr : 0 < r) (hz : z ∈ ball a (δ * r)) :
    ∃ w ∈ ball (0 : Space n) δ, dilate a r w = z := by
  refine ⟨r⁻¹ • (z - a), mem_ball_zero_iff.mpr ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm]
    exact (inv_mul_lt_iff₀ hr).mpr (by rw [mul_comm]; exact hz)
  · rw [dilate, smul_inv_smul₀ hr.ne', add_sub_cancel]

theorem height_on_ball (hr : 0 < r) (ha : R - dist a p = 2 * r)
    (hm : ∀ z ∈ closedBall p R, |u z| * (R - dist z p) ^ d ≤
      |u a| * (R - dist a p) ^ d) (z : Space n) (hz : z ∈ ball a r) :
    |u z| ≤ 2 ^ d * |u a| := by
  have h₁ : r ≤ R - dist z p := by linarith [dist_triangle z a p, mem_ball.mp hz]
  have h₂ : z ∈ closedBall p R := mem_closedBall.mpr (by linarith)
  apply le_of_mul_le_mul_right _ (pow_pos hr d)
  calc
    _ ≤ |u z| * (R - dist z p) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h₁ _) (abs_nonneg _)
    _ ≤ _ := hm z h₂
    _ = _ := by rw [ha, mul_pow]; ring

theorem spread (hS : 0 < S) (ho : Oscillation A W S)
    (hu : ContDiffOn ℝ ∞ u W) (he : ∀ z ∈ W, complexEllipticOp A u z = b)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : ball a r ⊆ W)
    (hδ : δ ≤ 1 / 2) (hSδ : S * (1 + 2 ^ d) * δ ≤ 1 / 2)
    (hb : |b| ≤ |u a|) (hm : ∀ z ∈ ball a r, |u z| ≤ 2 ^ d * |u a|) :
    ∀ z ∈ ball a (δ * r), |u a| / 2 ≤ |u z| := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := rescaled_point hr hz
  have hi := ho hu he a r hr hr' hs _ (by positivity : 0 ≤ 2 ^ d * |u a|) hm w
    (ball_subset_ball hδ hw)
  have h : |u (dilate a r w) - u a| ≤ |u a| / 2 := by
    calc
      _ ≤ _ := hi
      _ ≤ S * (|u a| + 2 ^ d * |u a|) * δ := by gcongr; exact (mem_ball_zero_iff.mp hw).le
      _ = S * (1 + 2 ^ d) * δ * |u a| := by ring
      _ ≤ (1 / 2) * |u a| := mul_le_mul_of_nonneg_right hSδ (abs_nonneg _)
      _ = _ := by ring
  linarith [(abs_le.mp (abs_abs_sub_abs_le_abs_sub (u (dilate a r w)) (u a))).1]

end SmallEigenvalues.Green
