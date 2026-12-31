module

public import SmallEigenvalues.Upper.Flow.Horizontal
public import SmallEigenvalues.Upper.Flow.Quotient

/-!
# Uniform estimates for horizontal vector fields

The constants below are independent of the unit direction. Only the
distance of the independent branch coordinates to zero is needed to
estimate dπ on charts used for a specified central component.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Flow

variable {p q : ℕ}

/-- A lower bound for the distances to all the other branches. -/
@[expose] def Away (ε : ℝ) (z : Ambient p q) : Prop := ∀ j, ε ≤ ‖z.1 (some j)‖

theorem branch_partial (a : ℂ) (z : Ambient p q) :
    base a z (Pi.single none 1, 0) = a * ∏ j, z.1 (some j) := by
  let v : Ambient p q := (Pi.single none 1, 0)
  let l := fun s : ℂ => z + s • v
  have h0 : l 0 = z := by simp [l]
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add z
  have hd := ((smooth_product a).differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he : productMap a ∘ l = fun s => a * ((z.1 none + s) * ∏ j, z.1 (some j)) := by
    ext s
    simp [l, v, productMap, Fintype.prod_option]
  rw [he, h0] at hd
  have h := hd.unique
    ((((hasDerivAt_id' (0 : ℂ)).const_add (z.1 none)).mul_const _).const_mul a)
  rw [one_mul] at h
  exact h

theorem base_lower (a : ℂ) {ν : ℕ} (hp : p ≤ ν) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    {z : Ambient p q} (hz : Away ε z) : ‖a‖ * ε ^ ν ≤ ‖base a z‖ := by
  have hv : ‖((Pi.single none 1, 0) : Ambient p q)‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => by cases i <;> simp, by simp⟩
  have hprod : ε ^ p ≤ ∏ j, ‖z.1 (some j)‖ := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => hε.le) (fun j _ => hz j)
  have h := (base a z).le_opNorm (Pi.single none 1, 0)
  rw [branch_partial, norm_mul, norm_prod] at h
  exact (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hε.le hε' hp).trans hprod) (norm_nonneg a)).trans
    (h.trans (mul_le_of_le_one_right (norm_nonneg _) hv))

theorem branch_dist (z w : Ambient p q) (j : Option (Fin p)) :
    |‖z.1 j‖ - ‖w.1 j‖| ≤ dist z w := by
  rw [dist_eq_norm]
  exact (abs_norm_sub_norm_le _ _).trans
    ((norm_le_pi_norm (z.1 - w.1) j).trans (norm_fst_le (z - w)))

theorem Away.near {ε r : ℝ} {z w : Ambient p q} (hz : Away ε z) (hw : dist w z ≤ r) :
    Away (ε - r) w := by
  intro j
  have h := (abs_le.mp ((branch_dist w z (some j)).trans hw)).1
  linarith [hz j]

/-- Normalize a metric dual so that the base derivative of the vector is ξ. -/
@[expose] def normalize (a : ℂ) (A : Ambient p q → Ambient p q) (ξ : ℂ)
    (z : Ambient p q) := (ξ / base a z (A z)) • A z

/-- The same dual bounds apply to smooth and quotient charts. -/
theorem normalized_bounds (a : ℂ) (A : Ambient p q → Ambient p q)
    (ha : ContDiffOn ℝ ∞ A (closedBall 0 (7/8))) {B : ℝ} (hB : 1 ≤ B)
    (hb' : ∀ x ∈ closedBall 0 (7/8), DualBound B (base a x) (A x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ δ : ℝ, 0 < δ →
      ∀ z ∈ closedBall 0 (7/8), δ ≤ ‖base a z‖ →
      ‖normalize a A ξ z‖ ≤ C / δ ∧
      ∀ w ∈ closedBall 0 (7/8), δ ≤ ‖base a w‖ →
        ‖normalize a A ξ z - normalize a A ξ w‖ ≤ C / δ ^ 2 * ‖z - w‖ := by
  let K := closedBall (0 : Ambient p q) (7/8)
  obtain ⟨L, hL⟩ := ha.exists_lipschitzOnWith (by simp)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (smooth_base (p := p) (q := q) a).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (show IsCompact K from isCompact_closedBall _ _)
  let C := B * (1 + B) * L + B ^ 2 * M
  have hB' : 0 < B := zero_lt_one.trans_le hB
  refine ⟨max B C, hB'.trans_le (le_max_left _ _), ?_⟩
  intro ξ hξ δ hδ z hz hd
  refine ⟨((hb' z hz).speed hξ hδ hd).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) hδ.le), ?_⟩
  intro w hw he
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  apply ((hb' z hz).difference (hb' w hw) hξ hδ hd he).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right B C) (norm_nonneg (z - w)))
  unfold C
  rw [add_mul, mul_assoc (B * _), mul_assoc (B ^ 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hL.norm_sub_le hz hw) (by positivity))
    (mul_le_mul_of_nonneg_left (hM.norm_sub_le hz hw) (sq_nonneg _))

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (h : S.KahlerPotentials) (P : S.Polydisc)

/-- Bounds on the real vector field and its difference quotient, away
from the critical set. The powers of δ are one and two respectively. -/
theorem horizontal_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ δ : ℝ, 0 < δ →
      ∀ z ∈ closedBall 0 (7/8), δ ≤ ‖base P.a z‖ →
      ‖horizontal h P ξ z‖ ≤ C / δ ∧
      ∀ w ∈ closedBall 0 (7/8), δ ≤ ‖base P.a w‖ →
        ‖horizontal h P ξ z - horizontal h P ξ w‖ ≤ C / δ ^ 2 * ‖z - w‖ := by
  let K := closedBall (0 : Ambient P.p P.q) (7/8)
  have hk : K ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have ha : ContDiffOn ℝ ∞ (sharp h P) K :=
    fun _ hz => (smooth_sharp h P (hk hz)).contDiffWithinAt
  obtain ⟨B, hB, hb⟩ := denominator_bounds h P
  have hb' (x) (hx : x ∈ K) : DualBound B (base P.a x) (sharp h P x) :=
    ⟨(hb x (hk hx)).1, (hb x (hk hx)).2⟩
  exact normalized_bounds _ _ ha hB hb'

end SmallEigenvalues.Upper.Flow
