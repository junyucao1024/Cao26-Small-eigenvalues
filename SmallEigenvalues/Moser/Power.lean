module

public import SmallEigenvalues.Sobolev.Energy

/-!
# Smooth powers in the Moser iteration

We apply the chain rule to `(u² + ε²)^p` and take the gradient of
`(u² + ε²)^(p/2)`. This proves the integrated power inequality also
for nonintegral exponents and for sign-changing eigenfunctions.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Moser

open Fibre Real SmallEigenvalues.Sobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable {ε p a c C t ν σ : ℝ}

@[expose] def weight (ε p t : ℝ) := (t ^ 2 + ε ^ 2) ^ p

theorem weight_pos (hε : 0 < ε) (p t : ℝ) : 0 < weight ε p t := by
  unfold weight
  positivity

theorem weight_smooth (hε : 0 < ε) (p : ℝ) : ContDiff ℝ ∞ (weight ε p) :=
  ((contDiff_id.pow 2).add contDiff_const).rpow_const_of_ne (fun t => by dsimp; positivity)

theorem weight_mul (hε : 0 < ε) (p t s : ℝ) : weight ε p t ^ s = weight ε (p * s) t :=
  (Real.rpow_mul (by positivity) _ _).symm

theorem weight_half (hε : 0 < ε) (p t : ℝ) :
    weight ε (p / 2) t ^ 2 = weight ε p t := by
  rw [← Real.rpow_two, weight_mul hε, div_mul_cancel₀ _ (by norm_num)]

theorem weight_step (hε : 0 < ε) (p t : ℝ) :
    weight ε p t = weight ε (p - 1) t * (t ^ 2 + ε ^ 2) := by
  unfold weight
  rw [Real.rpow_sub_one (by positivity)]
  field_simp

theorem weight_deriv (hε : 0 < ε) (p t : ℝ) :
    HasDerivAt (weight ε p) (2 * p * t * weight ε (p - 1) t) t := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_id' t).pow 2).add_const (ε ^ 2)
  convert h.rpow_const (p := p) (.inl (by dsimp; positivity)) using 1
  · rfl
  unfold weight
  ring

theorem weight_second (hε : 0 < ε) (p t : ℝ) :
    deriv (deriv (weight ε p)) t = 2 * p * weight ε (p - 1) t +
      4 * p * (p - 1) * t ^ 2 * weight ε (p - 1 - 1) t := by
  have h : HasDerivAt (fun x => 2 * p * x) (2 * p) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * p)
  have he : deriv (weight ε p) = (fun x => 2 * p * x) * weight ε (p - 1) :=
    funext fun x => (weight_deriv hε p x).deriv
  rw [he, (h.mul (weight_deriv hε (p - 1) t)).deriv]
  ring

theorem weight_convexity (hε : 0 < ε) (hp : 1 ≤ p) (t : ℝ) :
    2 * deriv (weight ε (p / 2)) t ^ 2 ≤ deriv (deriv (weight ε p)) t := by
  rw [weight_second hε, (weight_deriv hε _ _).deriv, mul_pow, weight_step hε (p - 1),
    ← Real.rpow_two (weight ε (p / 2 - 1) t), weight_mul hε,
    show (p / 2 - 1) * 2 = p - 1 - 1 by ring]
  have h := (weight_pos hε (p - 1 - 1) t).le
  have hp' : 0 ≤ p := zero_le_one.trans hp
  linarith only [mul_nonneg (mul_nonneg hp' (sq_nonneg ε)) h,
    mul_nonneg (mul_nonneg (mul_nonneg hp' (sub_nonneg.mpr hp)) (sq_nonneg t)) h]

theorem weight_source (hε : 0 < ε) (hp : 1 ≤ p) (ha : a ≤ b) (hb : 0 ≤ b) (t : ℝ) :
    -(2 * b * p * weight ε p t) ≤ deriv (weight ε p) t * (-a * t) := by
  rw [(weight_deriv hε _ _).deriv, weight_step hε p]
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have h := (weight_pos hε (p - 1) t).le
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg hp' (sq_nonneg t)) h),
    mul_nonneg (mul_nonneg (mul_nonneg hb hp') (sq_nonneg ε)) h]

theorem power_pointwise (hε : 0 < ε) (hp : 1 ≤ p) (ha : a ≤ b) (hb : 0 ≤ b)
    (hu : IsEigenfunction g a u) (x : M) :
    2 * g.gradNormSq (weight ε (p / 2) ∘ u) x ≤
      g.laplacian (weight ε p ∘ u) x + (2 * b * p) * weight ε p (u x) := by
  have hs := weight_smooth hε
  rw [← grad_sq, grad_comp g hu.1 ((hs _).differentiable (by simp) _), mul_pow, sq_abs,
    grad_sq, g.laplacian_comp hu.1 ((hs p).of_le (by simp)), hu.2.2]
  linarith only [weight_source hε hp ha hb (u x), mul_le_mul_of_nonneg_right
    (weight_convexity hε hp (u x)) (g.gradNormSq_nonneg u x)]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

@[expose] def mass (g : KahlerForm n M) (ε p : ℝ) (u : M → ℝ) :=
  ∫ x, weight ε p (u x) ∂g.volume

omit [BorelSpace M] in
theorem mass_nonneg (g : KahlerForm n M) (hε : 0 < ε) (p : ℝ) (u : M → ℝ) :
    0 ≤ mass g ε p u := integral_nonneg fun x => (weight_pos hε p (u x)).le

theorem power_integral (hε : 0 < ε) (hp : 1 ≤ p) (ha : a ≤ b) (hb : 0 ≤ b)
    (hu : IsEigenfunction g a u) :
    energy g (weight ε (p / 2) ∘ u) ≤ (1 + b * p) * mass g ε p u := by
  have hs (q : ℝ) : Smooth n (weight ε q ∘ u) := (weight_smooth hε q).comp_contMDiff hu.1
  have h1 := Poisson.integrable g (g.contMDiff_gradNormSq (hs (p / 2))).continuous
  have h2 := Poisson.integrable g (g.contMDiff_laplacian (hs p)).continuous
  have h3 : Integrable (fun x => 2 * b * p * weight ε p (u x)) g.volume :=
    (Poisson.integrable g (hs p).continuous).const_mul _
  have hh := integral_mono (h1.const_mul 2) (h2.add h3) (power_pointwise hε hp ha hb hu)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_add h2 h3, g.integral_laplacian (hs p),
    integral_const_mul] at hh
  simp only [energy, mass, Function.comp_apply, weight_half hε]
  linarith only [hh]

/-- Single step with the same Sobolev constant at every exponent. -/
theorem recurrence (hε : 0 < ε) (hp : 1 ≤ p) (ha : a ≤ b) (hb : 0 ≤ b)
    (hu : IsEigenfunction g a u) (hS : Holds g (C ^ 2)) :
    mass g ε (p * exponent n) u ^ (exponent n)⁻¹ ≤
      C ^ 2 * ((1 + b * p) * mass g ε p u) := by
  have hs : Smooth n (weight ε (p / 2) ∘ u) :=
    (weight_smooth hε _).comp_contMDiff hu.1
  have hj (x : M) : |weight ε (p / 2) (u x)| ^ (2 * exponent n) =
      weight ε (p * exponent n) (u x) := by
    rw [abs_of_pos (weight_pos hε _ _), weight_mul hε, show p / 2 * (2 * exponent n) =
      p * exponent n by ring]
  have h := (hS _ hs).trans (mul_le_mul_of_nonneg_left (power_integral hε hp ha hb hu) (sq_nonneg C))
  simpa only [mass, moment, Function.comp_apply, hj] using h

end SmallEigenvalues.Moser
