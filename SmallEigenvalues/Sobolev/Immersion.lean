module

public import SmallEigenvalues.Sobolev.Comparison
public import SmallEigenvalues.Sobolev.Normal

/-!
# The radial inequalities on a holomorphic submanifold

In a flat chart the complex Laplacian of squared distance is exactly
the complex dimension, the minimal submanifold identity. For a smooth
ambient metric we freeze it at the centre. The only error is the
first-order variation between the centre and the evaluation point.
Holomorphicity cancels all second derivatives of the parametrization.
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

open ContinuousAlternatingMap UniformSkoda.TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : M → E} {x : M} {U : Set E} {K : ℝ} {a : E}

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

/-- A local isometric holomorphic immersion, expressed in one chart
of the source. No uniform lower bound on its chart radius is assumed. -/
structure ImmersionAt (g : KahlerForm n M) (φ : E → ℝ) (z : M → E) (x : M) : Prop where
  hol : ContDiffAt ℂ ω (z ∘ (χ x).symm) (χ x x)
  metric : ∀ v, g x ![v, Complex.I • v] =
    levi φ (z x) (fderiv ℂ (z ∘ (χ x).symm) (χ x x) v) / 2

theorem immersion (hz : ContDiffAt ℂ ω (z ∘ (χ x).symm) (χ x x))
    (hf : ContDiffAt ℝ 2 φ (z x)) (hg : g x = mddbar n (φ ∘ z) x) :
    ImmersionAt g φ z x := by
  refine ⟨hz, fun v => ?_⟩
  have he : (z ∘ (χ x).symm) (χ x x) = z x := congrArg z ((χ x).left_inv (mem_extChartAt_source x))
  have hd := hz.of_le (m := 2) (by simp)
  rw [← he] at hf
  have ht := hf.comp (χ x x) (hd.restrict_scalars ℝ)
  rw [hg]
  change ddbar (φ ∘ (z ∘ (χ x).symm)) (χ x x) _ = _
  rw [ddbar_eval ht, levi_comp hf hd, he]

namespace ImmersionAt

variable (h : ImmersionAt g φ z x)
include h

theorem derivative {p : E → ℝ} (hp : DifferentiableAt ℝ p (z x))
    (he : u =ᶠ[𝓝 x] p ∘ z) (v : Space n) :
    differential n u x v =
      fderiv ℝ p (z x) (fderiv ℂ (z ∘ (χ x).symm) (χ x x) v) := by
  have ht := (continuousAt_extChartAt_symm'' (I := 𝓘(ℝ, Space n)) (mem_extChartAt_target x)).tendsto
  rw [(χ x).left_inv (mem_extChartAt_source x)] at ht
  have hi := (h.hol.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have hj : (z ∘ (χ x).symm) (χ x x) = z x :=
    (congrArg z ((χ x).left_inv (mem_extChartAt_source x)))
  rw [← hj] at hp
  have hf := hp.hasFDerivAt.comp (χ x x) hi
  unfold differential
  rw [(he.comp_tendsto ht).fderiv_eq, Function.comp_assoc, hf.fderiv, hj]
  rfl

theorem hessian {p : E → ℝ} (hp : ContDiffAt ℝ 2 p (z x))
    (he : u =ᶠ[𝓝 x] p ∘ z) (v : Space n) :
    mddbar n u x ![v, Complex.I • v] =
      levi p (z x) (fderiv ℂ (z ∘ (χ x).symm) (χ x x) v) / 2 := by
  have hd := h.hol.of_le (m := 2) (by simp)
  have hh : (z ∘ (χ x).symm) (χ x x) = z x := congrArg z ((χ x).left_inv (mem_extChartAt_source x))
  rw [← hh] at hp
  have ht := hp.comp (χ x x) (hd.restrict_scalars ℝ)
  rw [mddbar_congr he]
  change ddbar (p ∘ (z ∘ (χ x).symm)) (χ x x) _ = _
  rw [ddbar_eval ht, levi_comp hp hd, hh]

variable (hc : Comparison φ U K) (hb : z x ∈ U)
include hc hb

/-- A cutoff from the total space has a uniformly bounded intrinsic gradient. -/
theorem cutoff {p : E → ℝ} (hp : DifferentiableAt ℝ p (z x)) (he : u =ᶠ[𝓝 x] p ∘ z) :
    g.gradNormSq u x ≤ K * ‖fderiv ℝ p (z x)‖ ^ 2 := by
  have hk := hc.pos
  apply grad_bound _ _ _ (by positivity)
  intro v
  let w := fderiv ℂ (z ∘ (χ x).symm) (χ x x) v
  let D := fderiv ℝ p (z x)
  rw [h.derivative hp he v, h.metric v]
  have hd := pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm w) 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow] at hd
  change D w ^ 2 ≤ 2 * (K * ‖D‖ ^ 2) * (levi φ (z x) w / 2)
  linarith only [hd, mul_le_mul_of_nonneg_left (hc.lower _ hb w) (sq_nonneg ‖D‖),
    sq_nonneg (D w)]

theorem minimality (ha : a ∈ U) (hu : Smooth n u) (he : u =ᶠ[𝓝 x] radial φ a ∘ z) :
    |g.laplacian u x - n| ≤ n * (K ^ 3 * √(u x)) := by
  have hd : ContDiffAt ℝ 2 (radial φ a) (z x) := (radial_smooth φ a).contDiffAt.of_le (m := 2) (by simp)
  conv_lhs => rw [KahlerForm.laplacian, ← relTrace_self (g.isPositive x), ← relTrace_sub]
  refine abs_trace_le (g.isPositive x) ((isOneOne_mddbar hu x).sub (g.isPositive x).1) ?_
  intro v
  rw [sub_apply, h.hessian hd he, h.metric, radial_levi, he.eq_of_nhds, Function.comp_apply,
    ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc.relative ha hb _) (by norm_num)

theorem gradient (ha : a ∈ U) (he : u =ᶠ[𝓝 x] radial φ a ∘ z) :
    g.gradNormSq u x ≤ (1 + K ^ 3 * √(u x)) * u x := by
  have hd := (radial_smooth φ a).differentiable (by simp) (z x)
  have hn : 0 ≤ u x := he.eq_of_nhds.symm ▸ hc.radial_nonneg ha (z x)
  have hk := hc.pos
  apply grad_bound _ _ _ (by positivity)
  intro v
  rw [h.derivative hd he v, h.metric, he.eq_of_nhds, Function.comp_apply]
  let w := fderiv ℂ (z ∘ (χ x).symm) (χ x x) v
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp (hc.relative ha hb w)).2
    (hc.radial_nonneg ha (z x))
  linarith only [hr, radial_deriv (hc.nonneg ha) (z x) w]

end ImmersionAt

end SmallEigenvalues.Sobolev
