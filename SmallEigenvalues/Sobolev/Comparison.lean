module

public import SmallEigenvalues.Sobolev.Frozen
import Mathlib.Tactic

/-!
# Uniform comparison in an ambient holomorphic chart

The first derivative of the metric is controlled on the total space.
Neither the graphing radii of the fibres nor the derivatives of their
second fundamental forms enter the constants.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {a b : E} {K L : ℝ} {U : Set E}

structure Comparison (φ : E → ℝ) (U : Set E) (K : ℝ) : Prop where
  one : 1 ≤ K
  lower : ∀ a ∈ U, ∀ v, ‖v‖ ^ 2 ≤ K * (levi φ a v / 4)
  upper : ∀ a ∈ U, ∀ v, levi φ a v / 4 ≤ K * ‖v‖ ^ 2
  change : ∀ a ∈ U, ∀ b ∈ U, ∀ v,
    |levi φ a v - levi φ b v| ≤ K * ‖a - b‖ * ‖v‖ ^ 2

private theorem hess_bound (H : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    |H v v + H (Complex.I • v) (Complex.I • v)| ≤ 2 * ‖H‖ * ‖v‖ ^ 2 := by
  have h := H.le_opNorm₂ v v
  have k := H.le_opNorm₂ (Complex.I • v) (Complex.I • v)
  rw [Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul] at k
  exact (abs_add_le _ _).trans (by linarith only [h, k])

theorem comparison [FiniteDimensional ℂ E] (hf : ContDiffAt ℝ ∞ φ a)
    (hp : ∀ v, v ≠ 0 → 0 < levi φ a v) :
    ∃ K : ℝ, ∃ U ∈ 𝓝 a, Comparison φ U K := by
  obtain ⟨c, hc, he⟩ := Semi.local_le_of_homogeneous (T := fun _ => 0)
    (Q := fun _ v => ‖v‖ ^ 2) (hf.of_le (by simp)) (fun _ => by fun_prop)
    (fun _ _ r => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
    continuousAt_const (fun v _ => hp v)
  let H := fderiv ℝ (fderiv ℝ φ)
  have hd : ContDiffAt ℝ 1 H a :=
    (hf.fderiv_right (m := 2) (by simp)).fderiv_right le_rfl
  obtain ⟨C, U, hu, hl⟩ := hd.exists_lipschitzOnWith
  let B := ‖H a‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have he' : ∀ᶠ b in 𝓝 a, b ∈ U ∧ ‖H b‖ < B ∧ ∀ v, c * ‖v‖ ^ 2 ≤ levi φ b v := by
    have hh : ∀ᶠ b in 𝓝 a, ‖H b‖ < B := by
      filter_upwards [hd.continuousAt.preimage_mem_nhds (ball_mem_nhds (H a) one_pos)] with b hb
      have h : dist (H b) (H a) < 1 := hb
      unfold B
      linarith [norm_sub_norm_le (H b) (H a), dist_eq_norm (H b) (H a)]
    filter_upwards [hu, hh, he] with b hb hb' h
    exact ⟨hb, hb', fun v => h v rfl⟩
  let K := 1 + 4 / c + B + 2 * C
  obtain ⟨V, hV, heV⟩ := eventually_iff_exists_mem.mp he'
  refine ⟨K, V, hV, ?_, ?_, ?_, ?_⟩
  · unfold K
    linarith [show (0 : ℝ) ≤ C from C.coe_nonneg, show 0 < 4 / c by positivity]
  · intro x hx v
    have h := (heV x hx).2.2 v
    have ht : 0 ≤ levi φ x v := le_trans (by positivity) h
    have hk : 4 / c ≤ K := by unfold K; linarith [C.coe_nonneg]
    apply le_trans _ (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ levi φ x v / 4))
    field_simp
    simpa [mul_comm] using h
  · intro x hx v
    have hk : ‖H x‖ ≤ K := (heV x hx).2.1.le.trans (by
      unfold K
      linarith [C.coe_nonneg, show 0 < 4 / c by positivity])
    have hu : levi φ x v ≤ 2 * ‖H x‖ * ‖v‖ ^ 2 :=
      le_trans (le_abs_self _) (hess_bound (H x) v)
    linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ‖v‖),
      mul_nonneg (norm_nonneg (H x)) (sq_nonneg ‖v‖)]
  · intro x hx y hy v
    have hk : 2 * (C : ℝ) ≤ K := by unfold K; linarith [show 0 < 4 / c by positivity]
    have hd := hl.dist_le_mul x (heV x hx).1 y (heV y hy).1
    rw [dist_eq_norm, dist_eq_norm] at hd
    have he : levi φ x v - levi φ y v =
        (H x - H y) v v + (H x - H y) (Complex.I • v) (Complex.I • v) := by
      simp only [sub_apply, levi, second, H]
      ring
    rw [he]
    apply (hess_bound _ _).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [hd, mul_le_mul_of_nonneg_right hk (norm_nonneg (x - y))]

namespace Comparison

variable (h : Comparison φ U K)
include h

theorem pos : 0 < K := zero_lt_one.trans_le h.one

theorem mono {V : Set E} (hs : V ⊆ U) : Comparison φ V K where
  one := h.one
  lower a ha := h.lower a (hs ha)
  upper a ha := h.upper a (hs ha)
  change a ha b hb := h.change a (hs ha) b (hs hb)

theorem nonneg (ha : a ∈ U) (v : E) : 0 ≤ levi φ a v := by
  have : 0 ≤ levi φ a v / 4 :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.lower a ha v)) h.pos
  linarith

theorem radial_nonneg (ha : a ∈ U) (b : E) : 0 ≤ radial φ a b := by
  rw [radial_eq]
  exact div_nonneg (h.nonneg ha _) (by norm_num)

theorem radial_lower (ha : a ∈ U) (b : E) :
    ‖b - a‖ ≤ K * √(radial φ a b) := by
  have hp := h.pos
  have hr := h.radial_nonneg ha b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hr]
  refine (h.lower a ha _).trans ?_
  rw [radial_eq, sq]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le h.one) (by rwa [← radial_eq])

theorem radial_upper (ha : a ∈ U) (b : E) :
    √(radial φ a b) ≤ K * ‖b - a‖ := by
  have hp := h.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (h.radial_nonneg ha b), radial_eq, mul_pow, sq K]
  exact (h.upper a ha _).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hp.le h.one) (sq_nonneg _))

theorem relative (ha : a ∈ U) (hb : b ∈ U) (v : E) :
    |levi φ a v - levi φ b v| ≤ K ^ 3 * √(radial φ a b) * levi φ b v := by
  have hp := h.pos
  have hx := h.nonneg hb v
  apply (h.change a ha b hb v).trans
  rw [norm_sub_rev a b]
  calc
    _ ≤ K * (K * √(radial φ a b)) * (K * (levi φ b v / 4)) := by
      gcongr
      · exact h.radial_lower ha _
      · exact h.lower _ hb _
    _ = K ^ 3 * √(radial φ a b) * levi φ b v / 4 := by ring
    _ ≤ _ := by linarith [show 0 ≤ K ^ 3 * √(radial φ a b) * levi φ b v by positivity]

end Comparison

end SmallEigenvalues.Sobolev
