module

public import SmallEigenvalues.Upper.Energy.Transport

/-!
# Dirichlet bound on the whole fibre

Sum the chart estimates for the pushforward. The number of estimates
is fixed before choosing s. We use the complex gradient convention of
the spectral theory, with volume equal to the top wedge divided by n!.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology ENNReal

namespace SmallEigenvalues.Upper

open Fibre Flow

namespace Cover

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    [MeasurableSpace X] [BorelSpace X] {i : I} (A : Cover S i)
    {h : S.KahlerPotentials} {s : ℂ} {ε : ℝ}

/-- The original geometric top wedge on the swept region computes the
energy, up to the factorial in the convention for Kähler volume. -/
theorem energy_eq [Nearby S s] (hr : A.Ready h ε s) (hε : 0 < ε) (h₁ : ε < 1) :
    (∫⁻ y in A.swept h ε s, energyDensity h (A.trial h ε s) y ∂h.metric.volume s) =
      n.factorial * ENNReal.ofReal
        (∫ x, (induced h s).gradNormSq (A.trial h ε s) x ∂(induced h s).volume) := by
  let v := A.trial h ε s
  let g := induced h s
  have hv : Smooth n v := A.trial_smooth hr hε h₁
  have he (x : S.fibre s) :
      (A.swept h ε s).indicator (energyDensity h v) x.val = ENNReal.ofReal (g.gradNormSq v x) := by
    rw [← energyDensity_val]
    by_cases hx : x.val ∈ A.swept h ε s
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx, energyDensity_zero h hv (A.trial_zero hr hε hx)]
  have hi : Integrable (g.gradNormSq v) g.volume :=
    (g.contMDiff_gradNormSq hv).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← lintegral_indicator (A.swept_compact hr).measurableSet, top_wedge_eq,
    lintegral_smul_measure, smul_eq_mul, (S.measurableEmbedding_fibre s).lintegral_map,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (g.gradNormSq_nonneg v))]
  exact congrArg (_ * ·) (lintegral_congr fun x => he x)

theorem energy (h : S.KahlerPotentials) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ -Real.log ε →
      ∀ s : ℂ, ∀ [Nearby S s], A.Ready h ε s →
      (∫ x, (induced h s).gradNormSq (A.trial h ε s) x ∂(induced h s).volume) ≤
        B / (-Real.log ε) := by
  choose B hB hb using fun D => A.energy_patch h D
  have ht := Finset.sum_nonneg (s := A.charts) fun D _ => (hB D).le
  refine ⟨1 + ∑ D ∈ A.charts, B D, by positivity, ?_⟩
  intro ε hε h₁ hL s hs hr
  have hl := neg_pos.mpr (Real.log_neg hε h₁)
  let v := A.trial h ε s
  let g := induced h s
  have hi : 0 ≤ ∫ x, g.gradNormSq v x ∂g.volume :=
    integral_nonneg (g.gradNormSq_nonneg v)
  have hn : (1 : ℝ≥0∞) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hh : ENNReal.ofReal (∫ x, g.gradNormSq v x ∂g.volume) ≤
      ENNReal.ofReal ((1 + ∑ D ∈ A.charts, B D) / (-Real.log ε)) := by
    calc
      _ ≤ (n.factorial : ℝ≥0∞) * ENNReal.ofReal (∫ x, g.gradNormSq v x ∂g.volume) :=
        le_mul_of_one_le_left zero_le hn
      _ = _ := (A.energy_eq hr hε h₁).symm
      _ ≤ ∑ D ∈ A.charts, ∫⁻ x in D.moved h ε s, energyDensity h v x ∂h.metric.volume s :=
        integral_finite_union _ _ _ _
      _ ≤ ∑ D ∈ A.charts, ENNReal.ofReal (B D / (-Real.log ε)) := by
        apply Finset.sum_le_sum
        intro D hd
        obtain ⟨K, ⟨F⟩⟩ := hr D hd
        exact hb D ε hε h₁ hL s hr K F
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun D _ => (div_pos (hB D) hl).le),
          ← Finset.sum_div]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le)
  simpa only [ENNReal.toReal_ofReal hi, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (1 + ∑ D ∈ A.charts, B D) / (-Real.log ε))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

theorem eventually_energy (hn : 0 < n) (h : S.KahlerPotentials) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      Smooth n (A.trial h (radius n s) s) ∧
      (∫ x, (induced h s).gradNormSq (A.trial h (radius n s) s) x ∂(induced h s).volume) ≤
        B / |Real.log ‖s‖| := by
  obtain ⟨B, hB, hb⟩ := A.energy h
  have hp : 0 < 4 * (n : ℝ) := by positivity
  refine ⟨B * (4 * n), mul_pos hB hp, ?_⟩
  filter_upwards [A.eventually_ready hn h, eventually_radius hn,
    tendsto_logLength.eventually (eventually_gt_atTop (4 * (n:ℝ)))] with s hr hs hl
  intro ht
  change 4 * (n : ℝ) < -Real.log ‖s‖ at hl
  have ha : 1 ≤ -Real.log (radius n s) := by
    rw [log_radius n hs.1, ← neg_div]
    exact (one_le_div hp).mpr hl.le
  refine ⟨A.trial_smooth hr hs.2.1 hs.2.2, (hb _ hs.2.1 hs.2.2 ha s hr).trans_eq ?_⟩
  rw [abs_of_neg (neg_pos.mp (hp.trans hl)), log_radius n hs.1, ← neg_div, div_div_eq_mul_div]

end Cover
end SmallEigenvalues.Upper
