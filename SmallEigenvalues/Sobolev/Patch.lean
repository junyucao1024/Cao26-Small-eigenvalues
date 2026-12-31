module

public import SmallEigenvalues.Sobolev.Immersion
public import SmallEigenvalues.Sobolev.Primitive
public import SmallEigenvalues.Sobolev.Kernel

/-!
# The local Michael–Simon differential inequalities

Here the immersion is isometric only in the patch. The coordinate
functions are extended smoothly away from it. All the estimates apply
only where there is an immersion.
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

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : M → E} {x y : M} {U : Set E} {W V : Set M} {K r : ℝ}

@[expose] def correction (n : ℕ) (K : ℝ) := 8 * n * K ^ 3

theorem correction_pos (hn : 0 < n) (hk : 0 < K) : 0 < correction n K := by
  unfold correction
  positivity

structure Patch (g : KahlerForm n M) (φ : E → ℝ) (U : Set E)
    (z : M → E) (W : Set M) (K : ℝ) : Prop where
  dim : 0 < n
  coord : Continuous z
  domain : IsOpen W
  maps : MapsTo z W U
  bound : Comparison φ U K
  immersion : ∀ x ∈ W, ImmersionAt g φ z x
  small : ∀ x ∈ W, ∀ y ∈ W, correction n K * (K * dist (z y) (z x)) ≤ 1 / 2
  smooth : ∀ x ∈ W, Smooth n (radial φ (z x) ∘ z)

@[expose] def probe (n : ℕ) (K r : ℝ) (φ : E → ℝ) (z : M → E) (x : M) : M → ℝ :=
  primitive n (correction n K) r ∘ (radial φ (z x) ∘ z)

namespace Patch

variable (h : Patch g φ U z W K)
include h

theorem smooth_probe (hx : x ∈ W) (hr : 0 < r) : Smooth n (probe n K r φ z x) :=
  (primitive_smooth n _ hr).comp_contMDiff (h.smooth _ hx)

theorem size (hx : x ∈ W) (hy : y ∈ W) (hr : 0 < r) (hs : correction n K * r ≤ 1 / 2) :
    correction n K * √(radial φ (z x) (z y) + r ^ 2) ≤ 1 := by
  let t := radial φ (z x) (z y)
  have ht := h.bound.radial_nonneg (h.maps hx) (z y)
  have hp := correction_pos h.dim h.bound.pos
  have h1 : √(t + r ^ 2) ≤ √t + r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity : 0 ≤ t + r ^ 2), add_sq, Real.sq_sqrt ht]
    linarith [mul_nonneg (Real.sqrt_nonneg t) hr.le]
  have h2 : √t ≤ K * dist (z y) (z x) := by
    rw [dist_eq_norm]
    exact h.bound.radial_upper (h.maps hx) _
  have hj := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 r)) hp.le
  change correction n K * √(t + r ^ 2) ≤ _
  linarith only [hj, h.small _ hx _ hy, hs]

theorem laplace (hx : x ∈ W) (hy : y ∈ W) (hr : 0 < r) (hs : correction n K * r ≤ 1 / 2) :
    r ^ 2 / (radial φ (z x) (z y) + r ^ 2) ^ (n + 1) ≤
      g.laplacian (probe n K r φ z x) y := by
  have ha := h.maps hx
  have hb := h.maps hy
  have hh := h.smooth _ hx
  have hk := h.bound.pos
  have he : radial φ (z x) ∘ z =ᶠ[𝓝 y] radial φ (z x) ∘ z := .rfl
  rw [probe, g.laplacian_comp hh ((primitive_smooth _ _ hr).of_le (by simp))]
  exact radial_laplace (L := K ^ 3) h.dim hr (h.bound.radial_nonneg ha _) (by positivity)
    le_rfl (h.size hx hy hr hs) ((h.immersion y hy).minimality h.bound hb ha hh he)
    ((h.immersion y hy).gradient h.bound hb ha he)

theorem gradient (hx : x ∈ W) (hy : y ∈ W) (hr : 0 < r) (hs : correction n K * r ≤ 1 / 2) :
    grad g (probe n K r φ z x) y ≤
      4 * (2 * K) ^ (2 * n - 1) * kernel (2 * n) z r x y := by
  let t := radial φ (z x) (z y)
  let d := 2 * n - 1
  have ha := h.maps hx
  have ht : 0 ≤ t := h.bound.radial_nonneg ha _
  have hk := h.bound.pos
  have he : radial φ (z x) ∘ z =ᶠ[𝓝 y] radial φ (z x) ∘ z := .rfl
  rw [probe, grad_comp g (h.smooth x hx) ((primitive_smooth _ _ hr).differentiable (by simp) _)]
  have hb : grad g (radial φ (z x) ∘ z) y ^ 2 ≤ (1 + K ^ 3 * √t) * t := by
    rw [grad_sq]
    exact (h.immersion y hy).gradient h.bound (h.maps hy) ha he
  apply (radial_gradient (L := K ^ 3) h.dim hr ht (by positivity)
    (show 8 * n * K ^ 3 ≤ correction n K from le_rfl) (h.size hx hy hr hs) hb).trans
  have hq : dist (z y) (z x) + r ≤ 2 * K * √(t + r ^ 2) := by
    have h1 := h.bound.radial_lower ha (z y)
    rw [dist_eq_norm]
    have h2 : r ≤ √(t + r ^ 2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity : 0 ≤ t + r ^ 2)]
      linarith
    have h3 := h2.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) h.bound.one)
    have h4 := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg r) : t ≤ _)) hk.le
    change ‖z y - z x‖ ≤ K * √t at h1
    linarith only [h1, h3, h4]
  change 4 / √(t + r ^ 2) ^ d ≤ 4 * (2 * K) ^ d * ((dist (z y) (z x) + r) ^ d)⁻¹
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq d) (by norm_num)

/-- On the ball of radius `r` the regularized Laplacian is at least
a fixed multiple of `r^(-2n)`. -/
theorem inside (hx : x ∈ W) (hy : y ∈ window W z x r) (hr : 0 < r)
    (hs : correction n K * r ≤ 1 / 2) :
    1 ≤ ((K + 1) ^ (n + 1) * r ^ (2 * n)) * g.laplacian (probe n K r φ z x) y := by
  have hk := h.bound.pos
  have hl := h.laplace hx hy.1 hr hs
  have hp := h.bound.radial_nonneg (h.maps hx) (z y)
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [← mul_div_assoc, one_le_div (by positivity)]
  have hd : ‖z y - z x‖ < r := by rw [← dist_eq_norm]; exact hy.2
  have hu := h.bound.upper _ (h.maps hx) (z y - z x)
  rw [← radial_eq] at hu
  have hm : radial φ (z x) (z y) + r ^ 2 ≤ (K + 1) * r ^ 2 := by
    linarith only [hu, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hd.le 2) hk.le]
  refine (pow_le_pow_left₀ (by positivity) hm (n + 1)).trans_eq ?_
  rw [mul_pow, pow_succ (r ^ 2), pow_mul]
  ring

end Patch

end SmallEigenvalues.Sobolev
