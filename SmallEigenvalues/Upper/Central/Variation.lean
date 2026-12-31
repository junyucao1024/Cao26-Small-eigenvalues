module

public import SmallEigenvalues.Upper.Central.Deviation

/-!
# Uniform central differential estimates

Estimate d(χ−1) as a sum of derivatives of η times the error of the
product from one. The estimates hold near every point of the central
component, including at a crossing. Compactness supplies one constant
on each integration chart for all ε.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper

variable {p q : ℕ} {ι : Type*} {z : Ambient p q}

/-- Control the error and its first derivative for every cutoff
parameter, on one fixed neighbourhood. -/
@[expose] def DeviationNear (z : Ambient p q) (f : ℝ → Ambient p q → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
    DifferentiableAt ℝ (f ε) w ∧ deviation (f ε) w ≤ B * barrier ε w

theorem DeviationNear.congr {f g : ℝ → Ambient p q → ℝ} (h : DeviationNear z f)
    (he : ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 → g ε w = f ε w) : DeviationNear z g := by
  obtain ⟨B, hB, hb⟩ := h
  refine ⟨B, hB, ?_⟩
  filter_upwards [he.eventually_nhds, hb] with w hw hw'
  intro ε hε h₁
  have heq : g ε =ᶠ[𝓝 w] f ε := hw.mono fun _ hy => hy ε hε h₁
  obtain ⟨hf, hn⟩ := hw' ε hε h₁
  refine ⟨hf.congr_of_eventuallyEq heq, ?_⟩
  rwa [deviation, heq.eq_of_nhds, heq.fderiv_eq]

theorem product_deviation (s : Finset ι) (g : ι → Ambient p q → ℂ)
    (h : ∀ j, ContDiffAt ℝ ∞ (g j) z)
    (hcoord : ∀ j ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      majorant ε (g j w) ≤ C * barrier ε w) :
    DeviationNear z (fun ε w => ∏ j ∈ s, radial ε (g j w)) := by
  classical
  have hd (j) : ContDiffAt ℝ 1 (g j) z := (h j).of_le (by simp)
  have he : ∀ᶠ w in 𝓝 z, ∀ j ∈ s, ContDiffAt ℝ 1 (g j) w :=
    (eventually_all_finset s).mpr fun j _ => (hd j).eventually (by decide)
  obtain ⟨B, hB, hb⟩ := local_sum_bound (z := z) s
    (fun j ε => deviation (radial ε ∘ g j)) (fun j hj => by
      obtain ⟨C, hC, hc⟩ := hcoord j hj
      exact deviation_radial (h j) hC hc)
  refine ⟨B, hB, ?_⟩
  filter_upwards [he, hb] with w hw hw'
  intro ε hε h₁
  let f := fun j => radial ε ∘ g j
  have hf (j) (hj : j ∈ s) : DifferentiableAt ℝ (f j) w :=
    ((radial_smooth hε h₁).differentiable (by simp) _).comp w ((hw j hj).differentiableAt one_ne_zero)
  refine ⟨(HasFDerivAt.finsetProd (fun j hj => (hf j hj).hasFDerivAt)).differentiableAt,
    (deviation_prod s f hf ?_).trans (hw' ε hε h₁)⟩
  intro j _
  exact abs_le.mpr ⟨(by linarith : (-1:ℝ) ≤ 0).trans (radial_nonneg _ _), radial_le_one _ _⟩

/-- Either the weight vanishes identically nearby or the radial product
admits an error estimate. -/
theorem local_weighted_error (a : Ambient p q → ℝ) (f : ℝ → Ambient p q → ℝ)
    (h : (a =ᶠ[𝓝 z] 0) ∨ (ContDiffAt ℝ ∞ a z ∧ DeviationNear z f)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      DifferentiableAt ℝ (fun y => a y * (f ε y - 1)) w ∧
        ‖fderiv ℝ (fun y => a y * (f ε y - 1)) w‖ ≤ B * barrier ε w := by
  rcases h with he | ⟨ha, B, hB, hb⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [he.eventually_nhds] with w hw
    intro ε hε h₁
    have h : (fun y => a y * (f ε y - 1)) =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hw] with y hy
      simp [hy]
    refine ⟨(differentiableAt_const (0:ℝ)).congr_of_eventuallyEq h, ?_⟩
    rw [h.fderiv_eq, fderiv_const_apply, norm_zero, one_mul]
    exact (barrier_pos hε h₁ w).le
  · obtain ⟨M, hM, hm⟩ := local_c1_bounds ha
    refine ⟨M * B, by positivity, ?_⟩
    filter_upwards [hb, hm] with w hw hw'
    intro ε hε h₁
    obtain ⟨hf, ht⟩ := hw ε hε h₁
    refine ⟨hw'.1.mul (hf.sub_const 1), ?_⟩
    rw [mul_assoc]
    exact (weighted_deviation hw'.1 hf hw'.2.1 hw'.2.2).trans
      (mul_le_mul_of_nonneg_left ht hM.le)


/-- Differentiating the partition has no fixed cost because the
weights add up to one on an open neighbourhood. -/
theorem gradient_of_partition (s : Finset ι) (a : ι → Ambient p q → ℝ)
    (f : ι → ℝ → Ambient p q → ℝ)
    (hp : ∀ᶠ w in 𝓝 z, ∑ i ∈ s, a i w = 1)
    (h : ∀ i, (a i =ᶠ[𝓝 z] 0) ∨ (ContDiffAt ℝ ∞ (a i) z ∧ DeviationNear z (f i))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖fderiv ℝ (fun y => ∑ i ∈ s, a i y * f i ε y) w‖ ≤ C * barrier ε w := by
  choose B hB hb using fun i => local_weighted_error _ _ (h i)
  have ht := Finset.sum_nonneg (s := s) fun i _ => (hB i).le
  refine ⟨1 + ∑ i ∈ s, B i, by positivity, ?_⟩
  filter_upwards [hp.eventually_nhds, (eventually_all_finset s).mpr (fun i _ => hb i)] with w hw hw'
  intro ε hε h₁
  have he : (fun y => (∑ i ∈ s, a i y * f i ε y) - 1) =ᶠ[𝓝 w]
      (fun y => ∑ i ∈ s, a i y * (f i ε y - 1)) := by
    filter_upwards [hw] with y hy
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hy]
  have hd (i) (hi : i ∈ s) := (hw' i hi ε hε h₁).1
  rw [← fderiv_sub_const (𝕜 := ℝ) (f := fun y => ∑ i ∈ s, a i y * f i ε y) 1,
    he.fderiv_eq, fderiv_fun_sum hd, add_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum fun i hi => (hw' i hi ε hε h₁).2).trans
    (le_add_of_nonneg_left (mul_nonneg zero_le_one (barrier_pos hε h₁ w).le))

theorem compact_gradient {K : Set (Ambient p q)} (hk : IsCompact K)
    (f : ℝ → Ambient p q → ℝ) (hl : ∀ z ∈ K,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
        ‖fderiv ℝ (f ε) w‖ ≤ C * barrier ε w) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖fderiv ℝ (f ε) z‖ ≤ C * barrier ε z := by
  apply hk.induction_on
    (p := fun U => ∃ C : ℝ, 0 < C ∧ ∀ z ∈ U, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖fderiv ℝ (f ε) z‖ ≤ C * barrier ε z)
  · exact ⟨1, zero_lt_one, by simp⟩
  · rintro V U hv ⟨C, hC, h⟩
    exact ⟨C, hC, fun z hz => h z (hv hz)⟩
  · rintro V U ⟨B, hB, hb⟩ ⟨C, hC, hc⟩
    refine ⟨max B C, lt_max_of_lt_left hB, ?_⟩
    rintro z (hz | hz) ε hε h₁
    · exact (hb z hz ε hε h₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (barrier_pos hε h₁ z).le)
    · exact (hc z hz ε hε h₁).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (barrier_pos hε h₁ z).le)
  · intro z hz
    obtain ⟨C, hC, h⟩ := hl z hz
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, C, hC, fun _ hw => hw⟩

end SmallEigenvalues.Upper
