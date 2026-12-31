module

public import SmallEigenvalues.Semi.Moment
public import SmallEigenvalues.Semi.Upper
public import SmallEigenvalues.Lower.SncGap
import UniformSkoda.TestFunction.VolumeBound

/-!
# Two-sided spectral estimates in the semistable case

Only one positive-volume component is needed for the lower estimate.
All positive-volume components enter the upper estimate.
-/

public section
noncomputable section

open Filter Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology ENNReal

namespace SmallEigenvalues

open Fibre Spectral Upper

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    [MeasurableSpace X] [BorelSpace X]

namespace Fibre

theorem volume_upper (h : S.KahlerPotentials) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      (induced h s).volume.real univ ≤ M := by
  obtain ⟨M, hM, hu⟩ := h.metric.exists_volume_bound
  refine ⟨M / n.factorial, by positivity, ?_⟩
  filter_upwards [hu] with s hs
  intro hnear
  rw [top_wedge_eq h, smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable
    (S.measurableEmbedding_fibre s).measurable.aemeasurable MeasurableSet.univ, preimage_univ] at hs
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hM.le] at ht
  exact (le_div_iff₀' (by positivity : (0:ℝ) < n.factorial)).mpr ht

end Fibre

variable (b : Semipositive S) (h : S.KahlerPotentials) (hb : 0 < b.count)

include hb

theorem Semipositive.volume_lower :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      m ≤ (b.induced h s).volume.real univ := by
  obtain ⟨i, x, hx, hp⟩ := b.exists_positive hb
  obtain ⟨U, hu, hm, c, hc, he⟩ := b.neighbourhood h (background h) hp
  obtain ⟨m, hm', ht⟩ := neighbourhood_volume h hx (hu.mem_nhds hm)
  refine ⟨c ^ n * m, by positivity, ?_⟩
  filter_upwards [ht] with s hs
  intro hnear
  obtain ⟨V, hv, hU, hV⟩ := hs
  have h₁ := Semi.mass_le_pair (Fibre.induced h s) (b.induced h s) hc hv
    (fun y hy => he s y (hU hy)) (continuous_const (y := (1:ℝ))) (fun _ _ => rfl)
  simpa only [pair, one_mul, integral_const, smul_eq_mul, mul_one] using
    (mul_le_mul_of_nonneg_left hV (pow_nonneg hc.le n)).trans h₁

theorem uniform_moment_semistable :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ∃ _ : Nearby S s, 0 < logLength s ∧ SkodaMoment (b.induced h s) (logLength s) α A := by
  obtain ⟨C, hC, hc⟩ := b.eventually_dominated h
  obtain ⟨m, hm, hl⟩ := b.volume_lower h hb
  obtain ⟨B, hB, hu⟩ := volume_upper h
  obtain ⟨α, A, hα, hA, hi⟩ := uniform_moment_snc h (b.central_nonempty hb)
  refine ⟨α / C, C ^ n * (A * B) / m, by positivity, by positivity, ?_⟩
  filter_upwards [hc, hl, hu, hi] with s he h₁ h₂ hs
  obtain ⟨hnear, hL, hS⟩ := hs
  exact ⟨hnear, hL, Semi.Dominated.moment he hC hA hm h₁ h₂ hS⟩

theorem lower_semistable (hn : 0 < n) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ∃ _ : Nearby S s, ∀ k : ℕ, 0 < k →
        c / |Real.log ‖s‖| ≤ eigenvalue (b.induced h s) k := by
  obtain ⟨α, A, hα, hA, hi⟩ := uniform_moment_semistable b h hb
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hi
  refine ⟨_, δ, gapConstant_pos hn hα A, hδ, fun s hs hs' => ?_⟩
  obtain ⟨hnear, hL, hm⟩ := hd (show s ∈ Metric.ball 0 δ ∩ ({0} : Set ℂ)ᶜ from
    ⟨mem_ball_zero_iff.mpr hs', norm_pos_iff.mp hs⟩)
  refine ⟨hnear, fun k hk => ?_⟩
  obtain ⟨hp, u, hu⟩ := positive_eigenfunction (b.induced h s) hn hk
  rw [show |Real.log ‖s‖| = logLength s from abs_of_neg (neg_pos.mp hL)]
  exact hm.gap hn hL hα hA hu hp

theorem bounds_semistable (hn : 0 < n) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ∃ _ : Nearby S s, ∀ k : ℕ, 0 < k →
        c / |Real.log ‖s‖| ≤ eigenvalue (b.induced h s) k ∧
        (k < b.count → eigenvalue (b.induced h s) k ≤ C / |Real.log ‖s‖|) := by
  obtain ⟨c, d, hc, hd, hl⟩ := lower_semistable b h hb hn
  obtain ⟨C, e, hC, he, hu⟩ := upper_semistable b hn h hb
  refine ⟨c, C, min d e, hc, hC, lt_min hd he, fun s hs hs' => ?_⟩
  obtain ⟨h₁, hlo⟩ := hl s hs (lt_min_iff.mp hs').1
  obtain ⟨h₂, hup⟩ := hu s hs (lt_min_iff.mp hs').2
  exact ⟨h₁, fun k hk => ⟨hlo k hk, hup k⟩⟩

end SmallEigenvalues
