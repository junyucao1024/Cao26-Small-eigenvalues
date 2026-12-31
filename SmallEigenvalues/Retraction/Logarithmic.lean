module

public import SmallEigenvalues.Retraction.Estimates
public import SmallEigenvalues.Upper.Energy.Polydisc

/-!
# Central energy of logarithmic cutoffs

Before the flow, the independent coordinates give a fixed polydisc.
The cutoff on the central slice has squared differential integral of
order 1 / (−log ε) by the one-variable radial integral.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold ENNReal

namespace SmallEigenvalues.Retraction

open Fibre Resolved Upper.Flow ProductGraph

variable {p q n : ℕ} (h : p + q = n) {ε K : ℝ} {t : ℂ}
    {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop}
    (F : TimeMap rel ε t K) {u v : Space n} {z : Ambient p q}

open Upper

theorem slice_size (ε : ℝ) :
    split h '' domain h ε ⊆ closedBall (0 : LogSpace p q) 1 := by
  rintro _ ⟨u, hu, rfl⟩
  have he := ball_subset_closedBall (region_mem (show flat h u ∈ region p q ε from hu))
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one] at he ⊢
  exact ⟨fun j => he.1 (some j), he.2⟩

theorem independent_integral (h : p + q = n) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → r < 1 → 1 ≤ -Real.log r →
      (∫ u in domain h r, independent r (split h u) ^ 2) ≤ B / (-Real.log r) := by
  obtain ⟨B, hB, hb⟩ := independent_estimate p q
  refine ⟨B, hB, fun r hr hr' hL => ?_⟩
  have he := (measure_split h).setIntegral_image_emb
    (split h).toHomeomorph.measurableEmbedding (fun z => independent r z ^ 2) (domain h r)
  have hi := ((continuous_independent p q hr hr').pow 2).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall (0 : LogSpace p q) 1)
  rw [← he]
  exact (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun _ hx => slice_size h r hx)).trans (hb r hr hr' hL)

theorem cutoff_energy (C : ℝ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → r < 1 → 1 ≤ -Real.log r →
      ∀ f : Ambient p q → ℝ,
      (∀ u ∈ domain h r, DifferentiableAt ℝ f (flat h u)) →
      (∀ u ∈ domain h r, ‖fderiv ℝ f (flat h u)‖ ≤ C * barrier r (flat h u)) →
      IntegrableOn (fun u => ‖fderiv ℝ (f ∘ flat h) u‖ ^ 2) (domain h r) →
        (∫ u in domain h r, ‖fderiv ℝ (f ∘ flat h) u‖ ^ 2) ≤ B / (-Real.log r) := by
  obtain ⟨B, hB, hb⟩ := independent_integral h
  let a := C * (‖flat h‖ + 1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a ^ 2 * B, by positivity, fun r hr hr' hL f hd hf hi => ?_⟩
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb r hr hr' hL) (sq_nonneg _))
  rw [← integral_const_mul]
  have hj := (((continuous_independent p q hr hr').comp (split h).continuous).pow 2).continuousOn
    |>.integrableOn_compact (μ := volume) (compact_domain h r)
  apply integral_mono_ae hi (hj.const_mul (a ^ 2))
  filter_upwards [ae_restrict_mem (compact_domain h r).measurableSet] with u hu
  change _ ≤ a ^ 2 * independent r (split h u) ^ 2
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [fderiv_comp _ (hd u hu) ((flat h).differentiableAt.restrictScalars ℝ),
    ((flat h).hasFDerivAt.restrictScalars ℝ).fderiv]
  have ht := independent_nonneg hr hr' (split h u)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars, show a = C * (‖flat h‖ + 1) from rfl, mul_right_comm C]
  exact mul_le_mul (hf u hu) (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    (mul_nonneg hc.le ht)

end SmallEigenvalues.Retraction
