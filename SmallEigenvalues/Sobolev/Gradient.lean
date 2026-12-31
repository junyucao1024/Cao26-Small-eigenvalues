module

public import SmallEigenvalues.Poisson.Smooth
public import SmallEigenvalues.Geometry.Energy

/-!
# The length of the complex gradient and integration by parts

We keep the factor two in the relation between the real and complex
Dirichlet forms out of the local estimates. The pointwise Cauchy
inequality follows by polarization before integrating.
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
    {g : KahlerForm n M} {f h u v : M → ℝ} {L α A b : ℝ}

open ContinuousAlternatingMap

@[expose] def grad (g : KahlerForm n M) (u : M → ℝ) (x : M) :=
  Real.sqrt (g.gradNormSq u x)

theorem grad_nonneg (g : KahlerForm n M) (u : M → ℝ) (x : M) : 0 ≤ grad g u x :=
  Real.sqrt_nonneg _

theorem grad_sq (g : KahlerForm n M) (u : M → ℝ) (x : M) :
    grad g u x ^ 2 = g.gradNormSq u x := Real.sq_sqrt (g.gradNormSq_nonneg _ _)

theorem grad_cont (g : KahlerForm n M) (hu : Smooth n u) : Continuous (grad g u) :=
  (g.contMDiff_gradNormSq hu).continuous.sqrt

private theorem quadratic (L R : Space n →L[ℝ] ℝ) (a b : ℝ) :
    dWedgeDBar (a • L + b • R) =
      a ^ 2 • dWedgeDBar L + b ^ 2 • dWedgeDBar R +
        (a * b) • (dWedgeDBar (L + R) - dWedgeDBar L - dWedgeDBar R) := by
  have h (T : Space n →L[ℝ] ℝ) := (isNonneg_dWedgeDBar T).1
  apply form_ext (h _) (((h _).smul _).add ((h _).smul _) |>.add
    ((((h _).sub (h _)).sub (h _)).smul _))
  intro v
  simp only [add_apply, sub_apply, smul_apply, wedge_eval,
    smul_eq_mul]
  ring

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

@[expose] def differential (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    (u : M → ℝ) (x : M) : Space n →L[ℝ] ℝ :=
  fderiv ℝ (u ∘ (extChartAt 𝓘(ℝ, Space n) x).symm) (extChartAt 𝓘(ℝ, Space n) x x)

theorem diff_add (hu : Smooth n u) (hv : Smooth n v) (x : M) :
    differential n (u + v) x = differential n u x + differential n v x :=
  ((Realizes.smooth_coord (hu x)).differentiableAt (by simp) |>.hasFDerivAt.add
    ((Realizes.smooth_coord (hv x)).differentiableAt (by simp)).hasFDerivAt).fderiv

theorem diff_mul (hu : Smooth n u) (hv : Smooth n v) (x : M) :
    differential n (u * v) x = u x • differential n v x + v x • differential n u x := by
  have h := ((Realizes.smooth_coord (hu x)).differentiableAt (by simp) |>.hasFDerivAt.mul
    ((Realizes.smooth_coord (hv x)).differentiableAt (by simp)).hasFDerivAt).fderiv
  simp only [Function.comp_apply, (χ x).left_inv (mem_extChartAt_source x)] at h
  exact h

theorem grad_comp (g : KahlerForm n M) (hu : Smooth n u) {p : ℝ → ℝ} {x : M}
    (hp : DifferentiableAt ℝ p (u x)) :
    grad g (p ∘ u) x = |deriv p (u x)| * grad g u x := by
  have h : differential n (p ∘ u) x = deriv p (u x) • differential n u x :=
    (hp.hasDerivAt.comp_hasFDerivAt_of_eq (χ x x)
      ((Realizes.smooth_coord (hu x)).differentiableAt (by simp)).hasFDerivAt
      (congrArg u ((χ x).left_inv (mem_extChartAt_source x))).symm).fderiv
  change √(relTrace (g x) (dWedgeDBar (differential n (p ∘ u) x))) = _
  rw [h, wedge_smul, relTrace_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem grad_zero (g : KahlerForm n M) {x : M} {a : ℝ} (he : u =ᶠ[𝓝 x] fun _ => a) :
    grad g u x = 0 := by
  have ht := (continuousAt_extChartAt_symm'' (I := 𝓘(ℝ, Space n))
    (mem_extChartAt_target x)).tendsto
  rw [(χ x).left_inv (mem_extChartAt_source x)] at ht
  have h : differential n u x = 0 :=
    (he.comp_tendsto ht).fderiv_eq.trans (fderiv_const_apply _)
  change √(relTrace (g x) (dWedgeDBar (differential n u x))) = _
  have hz := wedge_smul (0 : Space n →L[ℝ] ℝ) 0
  simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hz
  rw [h, hz]
  simp [relTrace]

@[expose] def cross (g : KahlerForm n M) (u v : M → ℝ) (x : M) :=
  (g.gradNormSq (u + v) x - g.gradNormSq u x - g.gradNormSq v x) / 2

theorem expand (g : KahlerForm n M) (hu : Smooth n u) (hv : Smooth n v)
    {x : M} {w : M → ℝ} {a b : ℝ}
    (hd : differential n w x = a • differential n u x + b • differential n v x) :
    g.gradNormSq w x =
      a ^ 2 * g.gradNormSq u x + b ^ 2 * g.gradNormSq v x + 2 * a * b * cross g u v x := by
  have h (f : M → ℝ) : g.gradNormSq f x =
      relTrace (g x) (dWedgeDBar (differential n f x)) := rfl
  simp only [cross, h, hd, diff_add hu hv, quadratic, relTrace_add, relTrace_smul, relTrace_sub]
  ring

theorem cross_bound (g : KahlerForm n M) (hu : Smooth n u) (hv : Smooth n v) (x : M) :
    |cross g u v x| ≤ grad g u x * grad g v x := by
  have h (a : ℝ) : 0 ≤ g.gradNormSq u x * (a * a) + 2 * cross g u v x * a +
      g.gradNormSq v x := by
    let L := differential n u x
    let R := differential n v x
    have he : relTrace (g x) (dWedgeDBar (L + R)) = g.gradNormSq (u + v) x := by
      rw [show L + R = _ from (diff_add hu hv x).symm]; rfl
    have h := relTrace_nonneg (g.isPositive x) (isNonneg_dWedgeDBar (a • L + (1 : ℝ) • R))
    rw [quadratic, relTrace_add, relTrace_add, relTrace_smul, relTrace_smul, relTrace_smul,
      relTrace_sub, relTrace_sub, he] at h
    change 0 ≤ a ^ 2 * g.gradNormSq u x + 1 ^ 2 * g.gradNormSq v x + _ *
      (g.gradNormSq (u + v) x - g.gradNormSq u x - g.gradNormSq v x) at h
    unfold cross
    linarith only [h]
  have hd := discrim_le_zero h
  unfold discrim at hd
  apply le_of_sq_le_sq _ (mul_nonneg (grad_nonneg _ _ _) (grad_nonneg _ _ _))
  rw [sq_abs, mul_pow, grad_sq, grad_sq]
  linarith only [hd]

theorem grad_mul (g : KahlerForm n M) (hu : Smooth n u) (hv : Smooth n v) (x : M) :
    grad g (u * v) x ≤ |u x| * grad g v x + |v x| * grad g u x := by
  have h : u x * v x * cross g v u x ≤ |u x| * |v x| * (grad g v x * grad g u x) :=
     le_trans (le_abs_self (u x * v x * cross g v u x)) (by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (cross_bound g hv hu x) (by positivity))
  have h1 := grad_nonneg g v x
  have h2 := grad_nonneg g u x
  apply le_of_sq_le_sq _ (by positivity)
  rw [grad_sq, expand g hv hu (diff_mul hu hv x), add_sq, mul_pow, mul_pow, sq_abs, sq_abs,
    grad_sq, grad_sq]
  linarith only [h]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

open Spectral Poisson

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem cross_cont (g : KahlerForm n M) (hu : Smooth n u) (hv : Smooth n v) :
    Continuous (cross g u v) :=
  (((g.contMDiff_gradNormSq (hu.add hv)).continuous.sub
    (g.contMDiff_gradNormSq hu).continuous).sub (g.contMDiff_gradNormSq hv).continuous).div_const _

theorem parts (g : KahlerForm n M) (hu : Smooth n u) (hv : Smooth n v) :
    (∫ x, u x * g.laplacian v x ∂g.volume) = - ∫ x, cross g u v x ∂g.volume := by
  have h : pair g (u + v) (g.laplacian (u + v)) =
      - ∫ x, g.gradNormSq (u + v) x ∂g.volume :=
    g.integral_mul_laplacian_self (hu.add hv)
  have h1 : Smooth n (g.laplacian u) := g.contMDiff_laplacian hu
  have h2 : Smooth n (g.laplacian v) := g.contMDiff_laplacian hv
  rw [g.laplacian_add hu hv, pair_add_left g hu hv (h1.add h2),
    pair_comm g u, pair_add_left g h1 h2 hu, pair_comm g v, pair_add_left g h1 h2 hv,
    pair_comm g (g.laplacian v) u, ← green g hu hv, pair_comm g (g.laplacian u) u,
    pair_comm g (g.laplacian v) v] at h
  unfold pair at h
  rw [g.integral_mul_laplacian_self hu, g.integral_mul_laplacian_self hv] at h
  have hi {w : M → ℝ} (hw : Smooth n w) :=
    Poisson.integrable g (g.contMDiff_gradNormSq hw).continuous
  unfold cross
  rw [integral_div, integral_sub ((hi (hu.add hv)).sub' (hi hu)) (hi hv),
    integral_sub (hi (hu.add hv)) (hi hu)]
  linarith only [h]

theorem parts_le (g : KahlerForm n M) (hu : Smooth n u) (hv : Smooth n v) :
    |∫ x, u x * g.laplacian v x ∂g.volume| ≤ ∫ x, grad g u x * grad g v x ∂g.volume := by
  rw [parts g hu hv, abs_neg]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (Poisson.integrable g (cross_cont g hu hv).abs)
      (Poisson.integrable g ((grad_cont g hu).mul (grad_cont g hv))) (cross_bound g hu hv))

end SmallEigenvalues.Sobolev
