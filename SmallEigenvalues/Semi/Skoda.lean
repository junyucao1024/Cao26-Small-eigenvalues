module

public import SmallEigenvalues.Semi.Frames
public import SmallEigenvalues.Semi.Bounds

/-!
# Rescaled Skoda for a semipositive form

Both the singular plurisubharmonic tests and the normalized measure
in the conclusion use the semipositive form. We may compare measures
directly because the chart proof works with any continuous frame
potentials.
-/

public section
noncomputable section

open Filter Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology ENNReal ContDiff Manifold

namespace SmallEigenvalues

open Spectral Fibre

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {g b : KahlerForm n M}
    {C A B m : ℝ}

theorem Semi.Dominated.volume_le (h : Semi.Dominated g b C) :
    b.volume ≤ ENNReal.ofReal (C ^ n) • g.volume := by
  rw [g.volume_eq_withDensity_relDet b, ← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (Semi.ratio_le g b h x))

theorem Semi.Dominated.normalized_le [Nonempty M] (h : Semi.Dominated g b C)
    (hC : 0 < C) (hm : 0 < m) (hb : m ≤ b.volume.real univ) (hg : g.volume.real univ ≤ B)
    (f : M → ℝ≥0∞) (hS : (∫⁻ x, f x ∂normalizedMeasure g.volume) ≤ ENNReal.ofReal A) :
    (∫⁻ x, f x ∂normalizedMeasure b.volume) ≤ ENNReal.ofReal (C ^ n * (B * A) / m) := by
  have hl : ENNReal.ofReal m ≤ b.volume univ :=
    (ENNReal.ofReal_le_ofReal hb).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hu : g.volume univ ≤ ENNReal.ofReal B :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal hg)
  have hB := measureReal_nonneg.trans hg
  have hp : 0 < g.volume univ := isOpen_univ.measure_pos _ univ_nonempty
  rw [normalizedMeasure, lintegral_smul_measure, smul_eq_mul] at hS ⊢
  have ha := mul_le_mul' hu hS
  rw [← mul_assoc, ENNReal.mul_inv_cancel hp.ne' (measure_ne_top _ _), one_mul] at ha
  have hi := lintegral_mono' h.volume_le (le_refl f)
  rw [lintegral_smul_measure, smul_eq_mul] at hi
  rw [ENNReal.ofReal_div_of_pos hm, ENNReal.div_eq_inv_mul,
    ENNReal.ofReal_mul (pow_nonneg hC.le n), ENNReal.ofReal_mul hB]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hl) (hi.trans (mul_le_mul_right ha _))

end

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    [MeasurableSpace X] [BorelSpace X]

theorem rescaled_skoda_semistable (b : Semipositive S) (h : S.KahlerPotentials)
    (hb : 0 < b.count) :
    ∃ δ α A : ℝ, 0 < δ ∧ 0 < α ∧ 0 < A ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∃ _ : Nearby S t, IsProbabilityMeasure (normalizedMeasure (b.induced h t).volume) ∧
      ∀ u : S.fibre t → EReal, b.Normalized t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂normalizedMeasure (b.induced h t).volume)
          ≤ ENNReal.ofReal A := by
  have h₀ := b.central_nonempty hb
  obtain ⟨α, A, hα, hA, hi⟩ := b.background_moment h h₀
  obtain ⟨C, hC, hc⟩ := b.eventually_dominated h
  obtain ⟨m, hm, hl⟩ := b.volume_lower h hb
  obtain ⟨B, hB, hu⟩ := volume_upper h
  have he := (eventually_nearby h.metric h₀).and (hi.and (hc.and (hl.and hu)))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ, α, C ^ n * (B * A) / m, hδ, hα, by positivity, ?_⟩
  intro t ht ht'
  obtain ⟨hnear, hs, hdom, h₁, h₂⟩ := hd (show t ∈ Metric.ball 0 δ ∩ ({0} : Set ℂ)ᶜ from
    ⟨mem_ball_zero_iff.mpr ht', norm_pos_iff.mp ht⟩)
  refine ⟨hnear, normalizedMeasure_probability
    (isOpen_univ.measure_pos _ univ_nonempty) (measure_lt_top _ _), fun u hv => ?_⟩
  exact Semi.Dominated.normalized_le hdom hC hm h₁ h₂ _ (hs u hv)

end SmallEigenvalues
