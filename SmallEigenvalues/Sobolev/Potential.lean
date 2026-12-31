module

public import SmallEigenvalues.Sobolev.Kernel
import Mathlib.Tactic

/-!
# Weak potential estimate from volume growth

Split at radius `R` and sum over the successively halved balls. The
kernel is truncated at a positive scale, so only finitely many shells
are needed. This proof does not assume a lower bound for the radius
of an intrinsic coordinate system.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace SmallEigenvalues.Sobolev

variable {M E : Type*} [PseudoMetricSpace E] {d : ℕ} {z : M → E} {x y : M} {r s K : ℝ}
    {W A : Set M}

variable [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {B : ℝ}

/-- Upper growth in extrinsic balls, with exponent the real dimension. -/
@[expose] def Growth (μ : Measure M) (z : M → E) (W : Set M) (d : ℕ) (B : ℝ) :=
  ∀ x ∈ W, ∀ R : ℝ, 0 < R → μ.real (window W z x R) ≤ B * R ^ d

omit [TopologicalSpace M] [CompactSpace M] [BorelSpace M] in
private theorem split {f : M → ℝ} {T : Set M} (hi : Integrable f μ)
    (hp : ∀ x, 0 ≤ f x) (ha : MeasurableSet A) (ht : MeasurableSet T)
    (hh : 0 ≤ K) (hb : ∀ x ∈ A, x ∉ T → f x ≤ K) :
    ∫ x in A, f x ∂μ ≤ (∫ x in T, f x ∂μ) + μ.real A * K := by
  have h (x : M) : A.indicator f x ≤ T.indicator f x + A.indicator (fun _ => K) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      by_cases hy : x ∈ T
      · rw [indicator_of_mem hy]
        exact le_add_of_nonneg_right hh
      · rw [indicator_of_notMem hy, zero_add]
        exact hb x hx hy
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
      exact indicator_nonneg (fun y _ => hp y) _
  have h' := integral_mono (hi.indicator ha)
    ((hi.indicator ht).add ((integrable_const K).indicator ha)) h
  simp only [Pi.add_apply] at h'
  rw [integral_add (hi.indicator ht) ((integrable_const _).indicator ha),
    integral_indicator ht, integral_indicator ha, integral_indicator ha,
    setIntegral_const, smul_eq_mul] at h'
  exact h'

private theorem cancel (hd : 1 ≤ d) (hr : 0 < r) :
    r ^ d * (r ^ (d - 1))⁻¹ = r := by
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hd, pow_succ]
  field_simp

private theorem near (hz : Continuous z) (hd : 1 ≤ d) (hw : IsOpen W) (hb : 0 < B)
    (hg : Growth μ z W d B) (hx : x ∈ W) (hr : 0 < r) (hs : 0 < s) :
    ∫ y in window W z x s, kernel d z r x y ∂μ ≤ (2 * B * 2 ^ (d - 1)) * s := by
  have hi : Integrable (kernel d z r x) μ :=
    (kernel_cont_right d hz hr x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (s / r) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hr] at hk
  induction k generalizing s with
  | zero =>
    rw [pow_zero, one_mul] at hk
    have hh := integral_mono (hi.integrableOn (s := window W z x s))
      (integrable_const ((s ^ (d - 1))⁻¹)) (fun y => kernel_upper d z
        (hk.le.trans (le_add_of_nonneg_left dist_nonneg)) hs)
    rw [setIntegral_const, smul_eq_mul] at hh
    refine hh.trans ?_
    apply (mul_le_mul_of_nonneg_right (hg x hx s hs) (by positivity :
      0 ≤ (s ^ (d - 1))⁻¹)).trans
    rw [mul_assoc, cancel hd hs]
    have hp : 1 ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
    exact mul_le_mul_of_nonneg_right ((show B ≤ 2 * B by linarith).trans
      (le_mul_of_one_le_right (by positivity) hp)) hs.le
  | succ k ih =>
    have hs' : 0 < s / 2 := by positivity
    have hk' : s / 2 < 2 ^ k * r := by rw [pow_succ] at hk; linarith
    have h : ∫ y in window W z x s, kernel d z r x y ∂μ ≤
        (∫ y in window W z x (s / 2), kernel d z r x y ∂μ) +
          μ.real (window W z x s) * ((s / 2) ^ (d - 1))⁻¹ := by
      apply split hi (fun y => (kernel_pos _ _ hr _ _).le)
        (window_open hw hz _ _).measurableSet (window_open hw hz _ _).measurableSet (by positivity)
      intro y hy h'
      have h₁ : s / 2 ≤ dist (z y) (z x) := le_of_not_gt (fun h₂ => h' ⟨hy.1, h₂⟩)
      exact kernel_upper d z (h₁.trans (le_add_of_nonneg_right hr.le)) hs'
    apply h.trans
    apply (add_le_add (ih hs' hk') (mul_le_mul_of_nonneg_right (hg _ hx _ hs)
      (by positivity : 0 ≤ ((s / 2) ^ (d - 1))⁻¹))).trans_eq
    rw [div_pow, inv_div, div_eq_mul_inv, ← mul_assoc]
    have hc := cancel hd hs
    linear_combination B * 2 ^ (d - 1) * hc

theorem potential (hz : Continuous z) (hd : 1 ≤ d) (hw : IsOpen W) (hb : 0 < B)
    (hg : Growth μ z W d B) (hx : x ∈ W) (ha : MeasurableSet A) (haw : A ⊆ W)
    (hm : 0 < μ.real A) (hr : 0 < r) :
    ∫ y in A, kernel d z r x y ∂μ ≤
      (2 * B * 2 ^ (d - 1) + 1) * μ.real A ^ (d : ℝ)⁻¹ := by
  let s := μ.real A ^ (d : ℝ)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have he : s ^ d = μ.real A := Real.rpow_inv_natCast_pow hm.le (by omega)
  have hi : Integrable (kernel d z r x) μ :=
    (kernel_cont_right d hz hr x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : ∫ y in A, kernel d z r x y ∂μ ≤
      (∫ y in window W z x s, kernel d z r x y ∂μ) + μ.real A * (s ^ (d - 1))⁻¹ := by
    apply split hi (fun y => (kernel_pos _ _ hr _ _).le)
      ha (window_open hw hz _ _).measurableSet (by positivity)
    intro y hy h'
    have h₁ : s ≤ dist (z y) (z x) := le_of_not_gt (fun h₂ => h' ⟨haw hy, h₂⟩)
    exact kernel_upper d z (h₁.trans (le_add_of_nonneg_right hr.le)) hs
  apply h.trans
  rw [← he, cancel hd hs, he, add_mul, one_mul]
  exact add_le_add_left (near hz hd hw hb hg hx hr hs) _

end SmallEigenvalues.Sobolev
