module

public import SmallEigenvalues.Retraction.Variation

/-!
# Relative error after scaling the covectors

The normalization is by the length of the central differential. Its
vanishing forces vanishing of the transported one by the inverse
estimate. Thus the comparison works also on constant plateaus.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace SmallEigenvalues.Retraction

open Fibre

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {φ : V → ℝ}

theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E} {a B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ B) (hl : ‖L‖ ≤ B * a) :
    ‖a⁻¹ • L‖ ≤ B ∧ a • a⁻¹ • L = L := by
  rcases ha.eq_or_lt with rfl | ha
  · have h : L = 0 := norm_le_zero_iff.mp (by simpa using hl)
    simp [h, hb]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ha, mul_comm a]
  exact ⟨hl, smul_inv_smul₀ ha.ne' _⟩

theorem covector_change (L : Space n →L[ℝ] ℝ) (J : EndR n) (a : ℝ) :
    dist (a • L) (a • L.comp J) ≤ ‖a • L‖ * ‖J - ContinuousLinearMap.id ℝ _‖ := by
  have he : a • L.comp J - a • L = (a • L).comp (J - ContinuousLinearMap.id ℝ _) := by
    ext v
    simp
  rw [dist_comm, dist_eq_norm, he]
  exact ContinuousLinearMap.opNorm_comp_le _ _

variable [FiniteDimensional ℂ V] {d : ℕ} {W : Arguments n V → ℝ}

/-- Compare the actual densities in two frames with the real Jacobian
included in the nearby density. The coefficient is independent of the
covectors and of the size of the perturbation. -/
theorem Density.compare (h : Density d W) (B : ℝ) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      ∀ z ∈ closedBall (0 : V) (7/8), ∀ w ∈ closedBall (0 : V) (7/8), dist z w ≤ r →
      ∀ G H : Space n →L[ℂ] V, ‖G‖ ≤ B → ‖H‖ ≤ B → ‖G - H‖ ≤ B * r →
      ∀ J : EndR n, ‖J - ContinuousLinearMap.id ℝ _‖ ≤ B * r →
      ∀ L : Space n →L[ℝ] ℝ, ‖L‖ ≤ B * ‖L.comp J‖ →
        |abs J.det * W ((z,G), L) - W ((w,H), L.comp J)| ≤ C * r * ‖L.comp J‖ ^ d := by
  have hb' : 0 ≤ B := zero_le_one.trans hb
  obtain ⟨A, ha, hA⟩ := h.variation B hb'
  refine ⟨A * (B + B * B), by have := zero_lt_one.trans_le hb; positivity, ?_⟩
  intro r hr hr' z hz w hw hz' G H hg hh he J hj L hl
  let a := ‖L.comp J‖
  let x := ((z,G), a⁻¹ • L)
  let y := ((w,H), a⁻¹ • L.comp J)
  have ha' : 0 ≤ a := norm_nonneg _
  obtain ⟨hx, hx'⟩ := rescale ha' hb' hl
  obtain ⟨hy, hy'⟩ := rescale ha' hb'
    (show ‖L.comp J‖ ≤ B * a from le_mul_of_one_le_left ha' hb)
  have h₁ : r ≤ B * r := le_mul_of_one_le_left hr hb
  have h₂ : B * r ≤ B * B * r := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hb' hb) hr
  have hxy : dist x y ≤ B * B * r := by
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
    refine ⟨⟨hz'.trans (h₁.trans h₂), ?_⟩, ?_⟩
    · rw [dist_eq_norm]
      exact he.trans h₂
    exact (covector_change L J a⁻¹).trans
      ((mul_le_mul hx hj (norm_nonneg _) hb').trans_eq (mul_assoc _ _ _).symm)
  have hv := hA x ⟨⟨hz, mem_closedBall_zero_iff.mpr hg⟩, mem_closedBall_zero_iff.mpr hx⟩
    y ⟨⟨hw, mem_closedBall_zero_iff.mpr hh⟩, mem_closedBall_zero_iff.mpr hy⟩ J
    (hj.trans (mul_le_of_le_one_right hb' hr'))
  have hm : |abs J.det * W x - W y| ≤ A * (B + B * B) * r := by
    rw [mul_assoc, add_mul]
    exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add hj hxy) ha.le)
  have hscale : |abs J.det * W ((z,G), L) - W ((w,H), L.comp J)| =
      |abs J.det * W x - W y| * a ^ d := by
    have h₃ : W ((z,G), L) = a ^ d * W x := by
      rw [show a ^ d * W x = W ((z,G), a • a⁻¹ • L) from (h.scale _ _ _).symm, hx']
    have h₄ : W ((w,H), L.comp J) = a ^ d * W y := by
      rw [show a ^ d * W y = W ((w,H), a • a⁻¹ • L.comp J) from (h.scale _ _ _).symm, hy']
    rw [h₃, h₄, mul_left_comm |J.det|, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ha' _),
      mul_comm (a ^ d)]
  rw [hscale]
  exact mul_le_mul_of_nonneg_right hm (pow_nonneg ha' _)

end SmallEigenvalues.Retraction
