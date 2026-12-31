module

public import SmallEigenvalues.Lower.Iteration
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
# Smooth densities supported above a level, with a positive background

For an auxiliary equation we smooth the characteristic function of
`{u > s}` across a strip of width `r`. Adding the constant 1 gives a
strictly positive smooth density on the whole manifold. Its mass before
normalization is at most nine times the original volume.
-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff

namespace SmallEigenvalues

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) (u : M → ℝ)

/-- Unnormalized volume above a strict level of a real function. -/
@[expose] def tailVolume (s : ℝ) : ℝ := μ.real {x | s < u x}

variable [IsFiniteMeasure μ]

theorem antitone_tailVolume : Antitone (tailVolume μ u) :=
  fun _ _ h => measureReal_mono fun _ hx => lt_of_le_of_lt h hx

variable [TopologicalSpace M] [BorelSpace M] [CompactSpace M]

/-- Integrate a pointwise lower bound on a superlevel set. -/
theorem tailVolume_mul_le {s c : ℝ} (hu : Continuous u) {f : M → ℝ}
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, s < u x → c ≤ f x) :
    c * tailVolume μ u s ≤ ∫ x, f x ∂μ := by
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : MeasurableSet {x | s < u x} := (isOpen_lt continuous_const hu).measurableSet
  rw [tailVolume, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm h).trans
    (setIntegral_le_integral hi (ae_of_all _ h0))

theorem tailVolume_half_le (hu : Continuous u) (hlo : ∀ x, -1 ≤ u x)
    (hz : ∫ x, u x ∂μ = 0) : (3/2) * tailVolume μ u (1/2) ≤ μ.real univ := by
  have hi : Integrable u μ := hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := tailVolume_mul_le μ u (s := 1/2) (c := 3/2) hu (continuous_const.add hu)
    (f := fun x => 1 + u x) (fun x => by linarith [hlo x]) (fun x hx => by linarith)
  simpa [integral_add (integrable_const (1:ℝ)) hi, hz] using h

omit [BorelSpace M] [CompactSpace M] in
theorem tailVolume_pos [μ.IsOpenPosMeasure] (hu : Continuous u) {s : ℝ}
    (h : ∃ x, s < u x) : 0 < tailVolume μ u s :=
  ENNReal.toReal_pos ((isOpen_lt continuous_const hu).measure_pos μ h).ne' (measure_ne_top _ _)

namespace Auxiliary

/-- A one-variable weight. The equation uses its composition with `u`. -/
@[expose] def weight (s r D x : ℝ) : ℝ :=
  1 + 12 * D * Real.smoothTransition ((x - s) / r)

variable {s r D : ℝ}

theorem smooth_weight (s r D : ℝ) : ContDiff ℝ ∞ (weight s r D) := by
  unfold weight
  fun_prop

theorem one_le_weight (hD : 0 < D) (s r x : ℝ) : 1 ≤ weight s r D x :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _))

theorem weight_ge (hr : 0 < r) {x : ℝ} (hx : s + r < x) : 12 * D ≤ weight s r D x := by
  rw [weight, Real.smoothTransition.one_of_one_le ((one_le_div hr).mpr (by linarith)), mul_one]
  exact le_add_of_nonneg_left zero_le_one

omit [MeasurableSpace M] [IsFiniteMeasure μ] [CompactSpace M] [BorelSpace M] in
theorem continuous_weight (hu : Continuous u) (s r D : ℝ) :
    Continuous fun x => weight s r D (u x) :=
  (smooth_weight s r D).continuous.comp hu

/-- Total mass of the smooth unnormalized density. -/
@[expose] def mass (s r D : ℝ) : ℝ := ∫ x, weight s r D (u x) ∂μ

theorem integrable_weight (hu : Continuous u) (s r D : ℝ) :
    Integrable (fun x => weight s r D (u x)) μ :=
  (continuous_weight u hu s r D).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mass_pos [NeZero μ] (hu : Continuous u) (hD : 0 < D) (s r : ℝ) :
    0 < mass μ u s r D := by
  have h := integral_mono (μ := μ) (integrable_const (1:ℝ)) (integrable_weight μ u hu s r D)
    (fun x => one_le_weight hD s r (u x))
  simp only [integral_const, smul_eq_mul, mul_one] at h
  exact measureReal_univ_pos.trans_le h

theorem mass_le (hu : Continuous u) (hr : 0 < r) (hD : 0 < D)
    (h : (3/2) * D * tailVolume μ u s ≤ μ.real univ) :
    mass μ u s r D ≤ 9 * μ.real univ := by
  let S := {x | s < u x}
  have hm : MeasurableSet S := (isOpen_lt continuous_const hu).measurableSet
  have hi : Integrable (S.indicator fun _ => (12 * D : ℝ)) μ := (integrable_const _).indicator hm
  calc
    _ ≤ ∫ x, 1 + S.indicator (fun _ => 12 * D) x ∂μ := by
      refine integral_mono (integrable_weight μ u hu s r D) ((integrable_const _).add hi) ?_
      intro x
      change 1 + 12 * D * Real.smoothTransition ((u x - s) / r) ≤ 1 + _
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact add_le_add_right (mul_le_of_le_one_right (by positivity)
          (Real.smoothTransition.le_one _)) _
      · have hx' : u x ≤ s := not_lt.mp hx
        rw [indicator_of_notMem hx, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') hr.le), mul_zero]
    _ = μ.real univ + tailVolume μ u s * (12 * D) := by
      rw [integral_add (integrable_const _) hi, integral_indicator hm, setIntegral_const,
        integral_const, smul_eq_mul, smul_eq_mul, mul_one]
      rfl
    _ ≤ _ := by linarith

/-- Logarithm of the normalized right-hand side of the equation. -/
@[expose] def source (s r D : ℝ) (x : M) : ℝ :=
  Real.log (weight s r D (u x) * μ.real univ / mass μ u s r D)

variable [NeZero μ]

theorem exp_source (hu : Continuous u) (hD : 0 < D) (s r : ℝ) (x : M) :
    Real.exp (source μ u s r D x) = weight s r D (u x) * μ.real univ / mass μ u s r D :=
  Real.exp_log (div_pos (mul_pos (zero_lt_one.trans_le (one_le_weight hD _ _ _))
    measureReal_univ_pos) (mass_pos μ u hu hD s r))

theorem integral_exp_source (hu : Continuous u) (hD : 0 < D) (s r : ℝ) :
    ∫ x, Real.exp (source μ u s r D x) ∂μ = μ.real univ := by
  simp_rw [exp_source μ u hu hD]
  rw [integral_div, integral_mul_const]
  exact mul_div_cancel_left₀ _ (mass_pos μ u hu hD s r).ne'

theorem exp_source_lower (hu : Continuous u) (hr : 0 < r) (hD : 0 < D)
    (h : (3/2) * D * tailVolume μ u s ≤ μ.real univ) {x : M} (hx : s + r < u x) :
    (4/3) * D ≤ Real.exp (source μ u s r D x) := by
  rw [exp_source μ u hu hD, le_div_iff₀ (mass_pos μ u hu hD s r)]
  calc
    _ ≤ (4/3) * D * (9 * μ.real univ) :=
      mul_le_mul_of_nonneg_left (mass_le μ u hu hr hD h) (by positivity)
    _ = 12 * D * μ.real univ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (weight_ge hr hx) measureReal_nonneg

end Auxiliary
end SmallEigenvalues
