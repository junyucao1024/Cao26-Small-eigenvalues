module

public import SmallEigenvalues.Upper.Energy.Chart
public import SmallEigenvalues.Upper.Central.Gradient
public import SmallEigenvalues.Fibre.Gradient
public import SmallEigenvalues.Fibre.Volume

/-!
# Dirichlet energy of the pushforward on a transported patch

At an endpoint, differentiate χ composed with the inverse time map.
The ambient derivative bound for χ transfers to independent graph
coordinates. Integrating on the transported patch costs O(1/|log ε|).
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped ENNReal Topology Manifold ContDiff

namespace SmallEigenvalues.Upper

open Fibre Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {i : I} {s : ℂ} {ε K : ℝ}

/-- Nonnegative energy integrand regarded as a function on the total space. -/
@[expose] def energyDensity (h : S.KahlerPotentials) {t : ℂ} [Nearby S t] (v : S.fibre t → ℝ) :
    X → ℝ≥0∞ :=
  Function.extend Subtype.val (fun x => ENNReal.ofReal ((induced h t).gradNormSq v x)) 0

theorem energyDensity_val (h : S.KahlerPotentials) [Nearby S s] (v : S.fibre s → ℝ)
    (x : S.fibre s) :
    energyDensity h v x.val = ENNReal.ofReal ((induced h s).gradNormSq v x) :=
  Subtype.val_injective.extend_apply _ _ _

theorem energyDensity_zero (h : S.KahlerPotentials) [Nearby S s] {v : S.fibre s → ℝ}
    (hv : Smooth n v) {x : S.fibre s} (hx : v =ᶠ[𝓝 x] 0) : energyDensity h v x.val = 0 := by
  have he : (induced h s).gradNormSq v x = 0 := by
    rw [(induced h s).gradNormSq_eq_zero_iff hv]
    have hf : v =ᶠ[𝓝 x] fun _ => (0:ℝ) := hx
    rw [hf.mfderiv_eq, mfderiv_const]
    ext u
    simp
  rw [energyDensity_val, he, ENNReal.ofReal_zero]

namespace Cover

variable (A : Cover S i) (h : S.KahlerPotentials) (D : Sheet S i)

theorem pointwise_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ s : ℂ, ∀ [Nearby S s],
      ∀ K : ℝ, Motion h D.P ε s K → ∀ u ∈ D.P.minDomain s,
        D.P.param s u ∈ D.moved h ε s →
          energyDensity h (A.trial h ε s) (D.P.param s u) ≤
            ENNReal.ofReal (C * independent ε u ^ 2) := by
  obtain ⟨B, hB, hb⟩ := A.gradient D
  obtain ⟨M, hM, hm⟩ := gradient_bound h D.P
  refine ⟨M * (4 * B) ^ 2, by positivity, ?_⟩
  intro ε hε h₁ s hs K F u hu hx
  rw [D.moved_eq F] at hx
  obtain ⟨z, hz, he⟩ := hx
  change D.P.map (F.send z) = D.P.param s u at he
  have hz' : z ∈ D.central 0 := ⟨⟨hz.1.1, fun j => norm_nonneg _⟩, hz.2⟩
  let x : S.fibre s := ⟨D.P.param s u, he ▸
    (F.sends hz.1).fibre.mpr (S.vertical i (D.central_mem hz))⟩
  have ht := A.test_smooth hε h₁ (Flow.region_mem hz.1) (D.central_mem hz)
  have hd := F.push_smooth hz.1 ht
  have hw : ‖fderiv ℝ (push h s (A.test ε) ∘ D.P.map) (F.send z)‖ ≤ 4 * B * independent ε u := by
    apply (F.push_bound hz.1 (ht.differentiableAt (by simp))).trans
    calc
      _ ≤ (B * barrier ε z) * 2 :=
        mul_le_mul_of_nonneg_right (hb z hz' ε hε h₁) (by norm_num)
      _ ≤ B * (2 * independent ε u) * 2 := by
        gcongr
        exact D.send_param F hε h₁ hz hu he
      _ = _ := by ring
  change energyDensity h (A.trial h ε s) x.val ≤ _
  rw [energyDensity_val, mul_assoc, ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  exact (hm s x _ (F.send_mem hz.1) he _ (hd.differentiableAt (by simp))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) hM.le)

end Cover

variable [MeasurableSpace X] [BorelSpace X]

theorem measurable_energyDensity (h : S.KahlerPotentials) [Nearby S s] {v : S.fibre s → ℝ}
    (hv : Smooth n v) : Measurable (energyDensity h v) :=
  (S.measurableEmbedding_fibre s).measurable_extend
    ((induced h s).contMDiff_gradNormSq hv).continuous.measurable.ennreal_ofReal measurable_const

namespace Cover

variable (A : Cover S i) (h : S.KahlerPotentials)

theorem energy_patch (D : Sheet S i) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ -Real.log ε →
      ∀ s : ℂ, ∀ [Nearby S s], A.Ready h ε s → ∀ K : ℝ, Motion h D.P ε s K →
        (∫⁻ x in D.moved h ε s, energyDensity h (A.trial h ε s) x ∂h.metric.volume s) ≤
          ENNReal.ofReal (B / (-Real.log ε)) := by
  obtain ⟨C, hC, hc⟩ := A.pointwise_energy h D
  obtain ⟨B, hB, hb⟩ := min_integral h.metric D.P hC
  refine ⟨B, hB, ?_⟩
  intro ε hε h₁ hL s hs hr K F
  exact hb s hs.ne (isVolumeAt _ _) ε hε h₁ hL _ (D.moved_compact F).measurableSet
    (D.moved_subset F hs.ne hε) _ (measurable_energyDensity h (A.trial_smooth hr hε h₁))
    (hc ε hε h₁ s K F)

end Cover
end SmallEigenvalues.Upper
