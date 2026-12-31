module

public import SmallEigenvalues.Vertical.Branches
import Mathlib.Tactic

/-!
# Holomorphic sums over the simple roots

A fourth power of the vertical derivative absorbs the possible
coalescence of roots. We prove a second-order error estimate, then
use it for differentiation off the central fibre and for convergence
along arbitrary filters approaching the central fibre.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Vertical

open Central

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F G : A × ℂ → ℂ} {x z : A} {a b v : ℂ} {n k d : ℕ} {R r C : ℝ}

open scoped Classical

namespace Branches

variable (P : Branches G r x)
    {Y : Type*} {Z : Y → A} {W : Y → ℂ → ℂ} {l : Filter Y}

theorem estimate (h : ∀ᶠ z in 𝓝 x, Disc G r d z) (hz : Tendsto Z l (𝓝 x)) (hc : 0 ≤ C)
    (hw : ∀ᶠ y in l, ∀ u ∈ roots G r (Z y), ‖W y u‖ ≤ C * ‖vertical 1 G (Z y, u)‖ ^ 4) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y in l,
      ‖(∑ u ∈ roots G r (Z y), W y u) -
        ∑ u ∈ simple G r x, W y (P.path u (Z y))‖ ≤ D * ‖Z y - x‖ ^ 2 := by
  obtain ⟨K, hk, hr⟩ := P.remainder h
  refine ⟨d * (C * K ^ 2), by positivity, ?_⟩
  filter_upwards [hw, hz.eventually h, hz.eventually hr, hz.eventually P.injective,
    hz.eventually (P.subset h)] with y hw' hd h₁ h₂ h₃
  let s := roots G r (Z y) \ (simple G r x).image fun u => P.path u (Z y)
  have hs : s.card ≤ d :=
    (Finset.card_le_card Finset.sdiff_subset).trans hd.bound
  rw [← Finset.sum_image h₂, ← Finset.sum_sdiff_eq_sub h₃]
  have he : ∀ u ∈ s, ‖W y u‖ ≤ C * (K * ‖Z y - x‖) ^ 2 := by
    intro u hu
    obtain ⟨h₄, h₅⟩ := Finset.mem_sdiff.mp hu
    apply (hw' u h₄).trans
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (h₁ u h₄ h₅) _) hc
  refine (norm_sum_le_of_le _ he).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq (by ring)

theorem limit (h : ∀ᶠ z in 𝓝 x, Disc G r d z) (hz : Tendsto Z l (𝓝 x)) (hc : 0 ≤ C)
    (hw : ∀ᶠ y in l, ∀ u ∈ roots G r (Z y), ‖W y u‖ ≤ C * ‖vertical 1 G (Z y, u)‖ ^ 4)
    {f : ℂ → ℂ} (hf : ∀ u ∈ simple G r x, Tendsto (fun y => W y (P.path u (Z y))) l (𝓝 (f u))) :
    Tendsto (fun y => ∑ u ∈ roots G r (Z y), W y u) l (𝓝 (∑ u ∈ simple G r x, f u)) := by
  obtain ⟨D, _, he⟩ := P.estimate h hz hc hw
  have hl : Tendsto (fun y => D * ‖Z y - x‖ ^ 2) l (𝓝 0) := by
    simpa using ((hz.sub_const x).norm.pow 2).const_mul D
  have he' : Tendsto (fun y => (∑ u ∈ roots G r (Z y), W y u) -
      ∑ u ∈ simple G r x, W y (P.path u (Z y))) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      he hl)
  simpa only [sub_add_cancel, zero_add] using he'.add (tendsto_finsetSum _ hf)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {y : Y}

theorem differentiable (h : ∀ᶠ z in 𝓝 x, Disc G r d z) (hz : Tendsto Z (𝓝 y) (𝓝 x))
    (hb : ∀ w, ‖Z w - x‖ ≤ ‖w - y‖) (hc : 0 ≤ C)
    (hw : ∀ᶠ w in 𝓝 y, ∀ u ∈ roots G r (Z w), ‖W w u‖ ≤ C * ‖vertical 1 G (Z w, u)‖ ^ 4)
    (hf : ∀ u ∈ simple G r x, DifferentiableAt ℂ (fun w => W w (P.path u (Z w))) y) :
    DifferentiableAt ℂ (fun w => ∑ u ∈ roots G r (Z w), W w u) y := by
  obtain ⟨D, hd, he⟩ := P.estimate h hz hc hw
  let H (w : Y) := ∑ u ∈ simple G r x, W w (P.path u (Z w))
  let R (w : Y) := (∑ u ∈ roots G r (Z w), W w u) - H w
  have hr : R y = 0 := by
    have hh := he.self_of_nhds
    have eq : ‖Z y - x‖ = 0 := le_antisymm (by simpa using hb y) (norm_nonneg _)
    rw [eq, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  have hR : HasFDerivAt R (0 : Y →L[ℂ] ℂ) y := by
    rw [hasFDerivAt_iff_isLittleO]
    simp [hr]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    have ht : ContinuousAt (fun w => D * ‖w - y‖) y := by fun_prop
    filter_upwards [he, ht.eventually (ge_mem_nhds (by simpa using hε))] with w hw' h₀
    exact hw'.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hb w) _) hd).trans (by
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)))
  have hH : DifferentiableAt ℂ H y := DifferentiableAt.fun_sum hf
  simpa only [R, H, sub_add_cancel] using hR.differentiableAt.fun_add hH

end Branches

end SmallEigenvalues.Vertical
