module

public import SmallEigenvalues.Sobolev.Gradient
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth truncations on dyadic shells

Use the square of the test function. This allows both signs without
any loss at zero. The derivatives are supported on disjoint open
shells, and the cutoffs are one on neighbourhoods of closed level sets.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

open Real

variable {ν t r C : ℝ}

@[expose] def trunc (t a : ℝ) := smoothTransition (a ^ 2 / t ^ 2 - 2)

theorem trunc_smooth (t : ℝ) : ContDiff ℝ ∞ (trunc t) :=
  smoothTransition.contDiff.comp (((contDiff_id.pow 2).div_const _).sub contDiff_const)

theorem trunc_zero (t : ℝ) : trunc t 0 = 0 := by
  unfold trunc
  apply smoothTransition.zero_of_nonpos
  norm_num

theorem trunc_one (ht : 0 < t) {a : ℝ} (ha : 2 * t ≤ |a|) :
    ∀ᶠ w in 𝓝 a, trunc t w = 1 := by
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * t) ha 2
  rw [sq_abs] at hh
  have h : 1 < a ^ 2 / t ^ 2 - 2 := by
    have : 3 < a ^ 2 / t ^ 2 := (lt_div_iff₀ (by positivity)).mpr
      (by nlinarith [sq_pos_of_pos ht])
    linarith
  have hc : ContinuousAt (fun x => x ^ 2 / t ^ 2 - 2) a := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt hc h] with x hx
  exact smoothTransition.one_of_one_le hx.le

theorem trunc_deriv (t a : ℝ) :
    deriv (trunc t) a = deriv smoothTransition (a ^ 2 / t ^ 2 - 2) * (2 * a / t ^ 2) := by
  have h : HasDerivAt (fun x => x ^ 2 / t ^ 2 - 2) (2 * a / t ^ 2) a := by
    simpa using (((hasDerivAt_id' a).pow 2).div_const (t ^ 2)).sub_const 2
  have hd := (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  exact ((hd _).hasDerivAt.comp a h).deriv

theorem shell (ht : 0 < t) {a : ℝ} (ha : deriv (trunc t) a ≠ 0) :
    t < |a| ∧ |a| < 2 * t := by
  rw [trunc_deriv] at ha
  have hn := left_ne_zero_of_mul ha
  constructor
  · by_contra! h
    have hh := pow_le_pow_left₀ (abs_nonneg a) h 2
    rw [sq_abs] at hh
    exact hn (smoothTransition.deriv_of_nonpos (sub_nonpos.mpr
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg t]))))
  · by_contra! h
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * t) h 2
    rw [sq_abs] at hh
    exact hn (smoothTransition.deriv_of_one_le (le_sub_iff_add_le.mpr
      ((le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg t]))))

theorem trunc_bound : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ a : ℝ,
    t * |deriv (trunc t) a| ≤ C := by
  obtain ⟨B, hB⟩ := smoothTransition.exists_forall_norm_deriv_le
  let b := max 1 B
  have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨4 * b, by positivity, fun t ht a => ?_⟩
  by_cases h : deriv (trunc t) a = 0
  · rw [h, abs_zero, mul_zero]
    positivity
  have hs := (shell ht h).2
  rw [trunc_deriv, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (sq_pos_of_pos ht)]
  have h1 : |deriv smoothTransition (a ^ 2 / t ^ 2 - 2)| ≤ b := by
    rw [← Real.norm_eq_abs]
    exact (hB _).trans (le_max_right _ _)
  calc
    _ ≤ t * (b * (2 * (2 * t) / t ^ 2)) := by gcongr
    _ = _ := by field_simp; ring

theorem trunc_support (u : M → ℝ) (t : ℝ) :
    tsupport (trunc t ∘ u) ⊆ tsupport u := by
  apply closure_mono
  intro x hx
  exact fun he => hx (show trunc t (u x) = 0 by rw [he, trunc_zero])

theorem trunc_grad (g : KahlerForm n M) (hu : Smooth n u) (t : ℝ) (x : M) :
    grad g (trunc t ∘ u) x = |deriv (trunc t) (u x)| * grad g u x :=
  grad_comp g hu ((trunc_smooth t).differentiable (by simp) _)

@[expose] def scale (r : ℝ) (i : ℕ) : ℝ := 2 ^ i * r

theorem scale_pos (hr : 0 < r) (i : ℕ) : 0 < scale r i := by unfold scale; positivity

theorem scale_next (r : ℝ) (i : ℕ) : scale r (i + 1) = 2 * scale r i := by
  unfold scale
  ring

theorem shells_disjoint (hr : 0 < r) {i j : ℕ} {a : ℝ}
    (hi : deriv (trunc (scale r i)) a ≠ 0) (hj : deriv (trunc (scale r j)) a ≠ 0) : i = j := by
  have h {k l : ℕ} (h : k < l) : 2 * scale r k ≤ scale r l := by
    rw [← scale_next]
    unfold scale
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr.le
  obtain ⟨hi₁, hi₂⟩ := shell (scale_pos hr _) hi
  obtain ⟨hj₁, hj₂⟩ := shell (scale_pos hr _) hj
  exact le_antisymm (le_of_not_gt fun he => (h he).not_gt (hi₁.trans hj₂))
    (le_of_not_gt fun he => (h he).not_gt (hj₁.trans hi₂))

theorem sum_trunc (g : KahlerForm n M) (hu : Smooth n u) (hr : 0 < r)
    (hν : 0 ≤ ν) (hc : 0 < C) (hb : ∀ t : ℝ, 0 < t → ∀ a, t * |deriv (trunc t) a| ≤ C)
    (I : Finset ℕ) (x : M) :
    ∑ i ∈ I, scale r i ^ (ν + 1) * grad g (trunc (scale r i) ∘ u) x ≤
      C * (|u x| ^ ν * grad g u x) := by
  simp_rw [trunc_grad g hu]
  have hg := grad_nonneg g u x
  by_cases h : ∃ i ∈ I, deriv (trunc (scale r i)) (u x) ≠ 0
  · obtain ⟨i, hi, hd⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj => by
      have h₀ : deriv (trunc (scale r j)) (u x) = 0 := by
        by_contra h₀
        exact hj (shells_disjoint hr h₀ hd)
      rw [h₀, abs_zero, zero_mul, mul_zero])]
    have ht := scale_pos hr i
    rw [rpow_add ht, rpow_one]
    calc
      _ = (scale r i * |deriv (trunc (scale r i)) (u x)|) *
          (scale r i ^ ν * grad g u x) := by ring
      _ ≤ _ := by
        have h₁ := hb _ ht (u x)
        have h₂ := (shell ht hd).1.le
        gcongr
  · push Not at h
    rw [Finset.sum_eq_zero (fun i hi => by rw [h i hi, abs_zero, zero_mul, mul_zero])]
    positivity

end SmallEigenvalues.Sobolev
