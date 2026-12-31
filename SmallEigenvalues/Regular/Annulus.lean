module

public import SmallEigenvalues.Regular.Lower
public import SmallEigenvalues.Regular.Upper

/-!
# Extending the two inequalities to the entire punctured half-disc

Near regular parameters we only need local upper and lower bounds.
No spectral convergence or continuity theorem is assumed.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

namespace Degeneration

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, E) ω X]
    (D : Degeneration E X n)

theorem regular_bounds (hn : 0 < n) (hs : s ≠ 0) (hs' : ‖s‖ < 1) (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝 s, ∀ k : ℕ, 0 < k →
      c / |Real.log ‖t‖| ≤ frequency E n D.π D.frames t k ∧
      (k < N → frequency E n D.π D.frames t k ≤ C / |Real.log ‖t‖|) := by
  obtain ⟨c, hc, hl⟩ := D.regular_lower hn hs hs'
  obtain ⟨C, hC, hu⟩ := D.regular_upper hn hs hs' N
  let L := fun t : ℂ => |Real.log ‖t‖|
  have hp : 0 < L s := abs_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs) hs').ne
  have h : ContinuousAt L s :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hs)).comp continuous_norm.continuousAt).abs
  refine ⟨c * (L s / 2), C * (L s + 1), mul_pos hc (half_pos hp), by positivity, ?_⟩
  filter_upwards [hl, hu, h.eventually (lt_mem_nhds (half_lt_self hp)),
    h.eventually (gt_mem_nhds (lt_add_one _))] with t ht ht' h₁ h₂ k hk
  have hp' : 0 < L t := (half_pos hp).trans h₁
  refine ⟨le_trans ((div_le_iff₀ hp').mpr
      (mul_le_mul_of_nonneg_left h₁.le hc.le)) (ht k hk), fun hk' => ?_⟩
  exact (ht' k hk'.le).trans
    ((le_div_iff₀ hp').mpr (mul_le_mul_of_nonneg_left h₂.le hC.le))

/-- Compactness with the log factor, including zero only as a centre
of the open cover. -/
theorem extend_bounds (hn : 0 < n) (N : ℕ)
    (h : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ k : ℕ, 0 < k →
      c / |Real.log ‖t‖| ≤ frequency E n D.π D.frames t k ∧
      (k < N → frequency E n D.π D.frames t k ≤ C / |Real.log ‖t‖|)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ ≤ 1 / 2 →
      ∀ k : ℕ, 0 < k → c / |Real.log ‖t‖| ≤ frequency E n D.π D.frames t k ∧
        (k < N → frequency E n D.π D.frames t k ≤ C / |Real.log ‖t‖|) := by
  let p := fun U : Set ℂ => ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ U, t ≠ 0 →
    ∀ k : ℕ, 0 < k → c / |Real.log ‖t‖| ≤ frequency E n D.π D.frames t k ∧
      (k < N → frequency E n D.π D.frames t k ≤ C / |Real.log ‖t‖|)
  have hp : p (closedBall (0 : ℂ) (1 / 2)) := by
    refine (isCompact_closedBall _ _).induction_on (p := p)
      ⟨1, 1, one_pos, one_pos, fun _ ht => (notMem_empty _ ht).elim⟩ ?_ ?_ ?_
    · rintro U V hs ⟨c, C, hc, hC, he⟩
      exact ⟨c, C, hc, hC, fun t ht => he t (hs ht)⟩
    · rintro U V ⟨a, A, ha, hA, hu⟩ ⟨b, B, hb, hB, hv⟩
      refine ⟨min a b, max A B, lt_min ha hb, hA.trans_le (le_max_left _ _),
        fun t ht ht₀ k hk => ?_⟩
      rcases ht with ht | ht
      · obtain ⟨hl, hh⟩ := hu t ht ht₀ k hk
        exact ⟨(div_le_div_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans hl,
          fun h' => (hh h').trans (div_le_div_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
      · obtain ⟨hl, hh⟩ := hv t ht ht₀ k hk
        exact ⟨(div_le_div_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans hl,
          fun h' => (hh h').trans (div_le_div_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
    · intro x hx
      by_cases h0 : x = 0
      · subst x
        obtain ⟨a, A, ha, hA, he⟩ := h
        rw [eventually_nhdsWithin_iff] at he
        exact ⟨_, mem_nhdsWithin_of_mem_nhds he, a, A, ha, hA, fun _ ht => ht⟩
      obtain ⟨a, A, ha, hA, he⟩ := D.regular_bounds hn h0
        ((mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)) N
      exact ⟨_, mem_nhdsWithin_of_mem_nhds he, a, A, ha, hA, fun _ ht _ => ht⟩
  obtain ⟨c, C, hc, hC, h'⟩ := hp
  exact ⟨c, C, hc, hC, fun t ht ht' => h' t (mem_closedBall_zero_iff.mpr ht')
    (norm_pos_iff.mp ht)⟩

end Degeneration
end SmallEigenvalues
