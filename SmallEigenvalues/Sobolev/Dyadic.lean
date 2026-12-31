module

public import SmallEigenvalues.Sobolev.Truncation
public import SmallEigenvalues.Sobolev.Powers

/-!
# Integrating over dyadic superlevel sets

Work between two finite levels, choosing the highest above the
maximum of the function. Taking the lowest level to zero does not
require any interchange of an infinite sum and an integral.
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

variable {ν t r C p : ℝ}

@[expose] def tail (u : M → ℝ) (t : ℝ) := {x | 2 * t ≤ |u x|}

omit [IsManifold 𝓘(ℂ, Space n) ω M] [ChartedSpace (Space n) M] in
theorem tail_closed (hu : Continuous u) (t : ℝ) : IsClosed (tail u t) :=
  isClosed_le continuous_const hu.abs

omit [IsManifold 𝓘(ℂ, Space n) ω M] [ChartedSpace (Space n) M] in
theorem tail_supported (u : M → ℝ) (ht : 0 < t) : tail u t ⊆ tsupport u := by
  intro x hx
  exact subset_tsupport u (show u x ≠ 0 from abs_pos.mp (lt_of_lt_of_le (by positivity) hx))

omit [IsManifold 𝓘(ℂ, Space n) ω M] [ChartedSpace (Space n) M] [TopologicalSpace M] in
private theorem dominate (hr : 0 < r) (hp : 0 < p) (u : M → ℝ) (x : M) (k : ℕ)
    (hk : |u x| ≤ 2 * scale r k) :
    |u x| ^ p ≤ (2 * r) ^ p + ∑ i ∈ Finset.range k,
      (tail u (scale r i)).indicator (fun _ => (4 * scale r i) ^ p) x := by
  have h (i : ℕ) : 0 ≤ (tail u (scale r i)).indicator (fun _ => (4 * scale r i) ^ p) x :=
    indicator_nonneg (fun _ _ => by have := scale_pos hr i; positivity) _
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    apply rpow_le_rpow (abs_nonneg _) _ hp.le
    simpa [scale] using hk
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    by_cases he : |u x| ≤ 2 * scale r k
    · exact (ih he).trans (le_add_of_nonneg_right (h _))
    · have hm : x ∈ tail u (scale r k) := (lt_of_not_ge he).le
      rw [indicator_of_mem hm]
      apply le_add_of_nonneg_of_le (add_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ => h i))
      apply rpow_le_rpow (abs_nonneg _) _ hp.le
      rw [scale_next] at hk
      linarith


variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

@[expose] def moment (g : KahlerForm n M) (u : M → ℝ) (p : ℝ) :=
  ∫ x, |u x| ^ p ∂g.volume

omit [BorelSpace M] in
theorem moment_nonneg (g : KahlerForm n M) (u : M → ℝ) (p : ℝ) : 0 ≤ moment g u p :=
  integral_nonneg fun _ => by positivity

theorem moment_cont (g : KahlerForm n M) (hu : Continuous u) (hp : 0 ≤ p) :
    Integrable (fun x => |u x| ^ p) g.volume :=
  Poisson.integrable g (hu.abs.rpow_const fun _ => Or.inr hp)

theorem tail_moment (g : KahlerForm n M) (hu : Continuous u) (hp : 0 < p) (ht : 0 < t) :
    t ^ p * g.volume.real (tail u t) ≤ moment g u p := by
  have hi := moment_cont g hu hp.le
  have h : ∫ _ in tail u t, t ^ p ∂g.volume ≤ ∫ x in tail u t, |u x| ^ p ∂g.volume := by
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn (tail_closed hu t).measurableSet
    intro x hx
    exact rpow_le_rpow ht.le (le_trans (by linarith : t ≤ 2 * t) hx) hp.le
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h.trans (setIntegral_le_integral hi (Eventually.of_forall fun _ => by positivity))

theorem finite_layers (g : KahlerForm n M) (hu : Continuous u) (hp : 0 < p) (hr : 0 < r) :
    ∃ k : ℕ, moment g u p ≤ g.volume.real univ * (2 * r) ^ p +
      ∑ i ∈ Finset.range k, (4 * scale r i) ^ p * g.volume.real (tail u (scale r i)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / r) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hr] at hk
  have h (x : M) : |u x| ≤ 2 * scale r k := by
    rw [← Real.norm_eq_abs]
    apply (hB x (mem_univ x)).trans
    exact hk.le.trans (le_mul_of_one_le_left (scale_pos hr k).le (by norm_num))
  let f (i : ℕ) := (tail u (scale r i)).indicator (fun _ => (4 * scale r i) ^ p)
  have hi (i : ℕ) : Integrable (f i) g.volume :=
    (integrable_const _).indicator (tail_closed hu _).measurableSet
  have hj := integrable_finsetSum (Finset.range k) fun i _ => hi i
  have hl := integral_mono (moment_cont g hu hp.le)
    ((integrable_const ((2 * r) ^ p)).add hj) (fun x => dominate hr hp u x k (h x))
  refine ⟨k, hl.trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hj, integral_const, smul_eq_mul,
    integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [show f i = _ from rfl, integral_indicator (tail_closed hu _).measurableSet,
      setIntegral_const, smul_eq_mul, mul_comm]

theorem layers (g : KahlerForm n M) (hu : Continuous u) (hp : 0 < p)
    (h : ∀ r : ℝ, 0 < r → ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (4 * scale r i) ^ p * g.volume.real (tail u (scale r i)) ≤ C) :
    moment g u p ≤ C := by
  have hc : ContinuousAt (fun r : ℝ => g.volume.real univ * (2 * r) ^ p + C) 0 :=
    (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).rpow_const
      (Or.inr hp.le))).add continuousAt_const
  have ht : Tendsto (fun r : ℝ => g.volume.real univ * (2 * r) ^ p + C) (𝓝[>] 0) (𝓝 C) := by
    simpa [zero_rpow hp.ne'] using hc.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨k, hk⟩ := finite_layers g hu hp hr
  exact hk.trans (add_le_add_right (h r hr k) _)

theorem cauchy (g : KahlerForm n M) (hu : Continuous u) (hv : Continuous v) :
    (∫ x, u x * v x ∂g.volume) ^ 2 ≤ (∫ x, u x ^ 2 ∂g.volume) * ∫ x, v x ^ 2 ∂g.volume := by
  have h (a : ℝ) : 0 ≤ (∫ x, u x ^ 2 ∂g.volume) * (a * a) +
      2 * (∫ x, u x * v x ∂g.volume) * a + ∫ x, v x ^ 2 ∂g.volume := by
    have h1 : Integrable (fun x => u x ^ 2 * (a * a)) g.volume :=
      Poisson.integrable g ((hu.pow 2).mul continuous_const (g := fun _ => a * a))
    have h2 : Integrable (fun x => 2 * a * (u x * v x)) g.volume :=
      Poisson.integrable g ((hu.mul hv).const_mul (2 * a))
    have h12 : Integrable (fun x => u x ^ 2 * (a * a) + 2 * a * (u x * v x)) g.volume :=
      h1.add h2
    have h3 : Integrable (fun x => v x ^ 2) g.volume := Poisson.integrable g (hv.pow 2)
    rw [show 2 * (∫ x, u x * v x ∂g.volume) * a =
      (2 * a) * ∫ x, u x * v x ∂g.volume by ring,
      ← integral_mul_const, ← integral_const_mul, ← integral_add h1 h2,
      ← integral_add h12 h3]
    exact integral_nonneg fun x => by rw [Pi.zero_apply]; linarith only [sq_nonneg (a * u x + v x)]
  have ht := discrim_le_zero h
  unfold discrim at ht
  linarith only [ht]

end SmallEigenvalues.Sobolev
