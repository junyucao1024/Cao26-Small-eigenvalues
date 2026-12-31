module

public import SmallEigenvalues.Transport.Density

/-!
# Energy on the nearby fibre of the original degeneration

The one-sided area inequality covers each transported set, regardless
of multiplicities in the quotient coordinates. The number of panels
and every bound are fixed before the nearby parameter is chosen.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold Classical

namespace SmallEigenvalues.Resolved

open Fibre Transport Upper.Flow

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {t : ℂ} {ε K : ℝ}
    (R : Resolved D Y) {A : Atlas R.model} {b b' x y : Y}

open Upper Spectral MeasureTheory ContinuousAlternatingMap
open scoped ENNReal

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y]

@[expose] def energyDensity (G : MetricFibre D t) (v : level D.π t → ℝ) (x : level D.π t) :
    ℝ≥0∞ := by
  let := G.atlas
  let := G.manifold
  exact ENNReal.ofReal (G.g.gradNormSq v x)

theorem energy_swept [Nonempty (level D.π (t ^ R.N))] (G : MetricFibre D (t ^ R.N))
    (b : Y) (ht : t ≠ 0) (hr : A.Ready ε t) (hε : 0 < ε) (h₁ : ε < 1) :
    ENNReal.ofReal (G.energy (R.trial A b ε t)) =
      ∫⁻ x in R.point t '' A.swept ε t, energyDensity G (R.trial A b ε t) x ∂G.volume := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let v := R.trial A b ε t
  have hv : Smooth n v := R.trial_smooth b ht hr hε h₁ G
  have hk := (A.swept_compact hr).image_of_continuousOn
    (R.point_continuous.mono A.swept_fibre)
  have he : (R.point t '' A.swept ε t).indicator (energyDensity G v) = energyDensity G v := by
    funext x
    by_cases hx : x ∈ R.point t '' A.swept ε t
    · exact indicator_of_mem hx _
    have h0 : G.g.gradNormSq v x = 0 := by
      rw [G.g.gradNormSq_eq_zero_iff hv]
      have h : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := R.trial_zero b hr hε hx
      rw [h.mfderiv_eq, mfderiv_const]
      ext w
      simp
    rw [indicator_of_notMem hx]
    change 0 = ENNReal.ofReal (G.g.gradNormSq v x)
    simp [h0]
  have hi : Integrable (G.g.gradNormSq v) G.g.volume :=
    (G.g.contMDiff_gradNormSq hv).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ENNReal.ofReal (∫ x, G.g.gradNormSq v x ∂G.g.volume) = _
  rw [← lintegral_indicator hk.measurableSet, he,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (G.g.gradNormSq_nonneg v))]
  rfl

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem panel_energy (P : Panel A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : Y) (r : ℝ), 0 < r → r ≤ 1/2 → 1 ≤ -Real.log r →
      ∀ t : ℂ, ∀ [Nonempty (level D.π (t ^ R.N))], t ≠ 0 → A.Ready r t →
      ∀ G : MetricFibre D (t ^ R.N),
        (∫⁻ x in R.point t '' P.moved r t, energyDensity G (R.trial A b r t) x ∂G.volume) ≤
          ENNReal.ofReal (B / (-Real.log r)) := by
  obtain ⟨B, hB, hb⟩ := R.density_integral P
  refine ⟨B, hB, fun b r hr hr' hL t hn ht hA G => ?_⟩
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨K, ⟨F⟩⟩ := hA P
  obtain ⟨V, hv, hm, he⟩ := R.potential _ P.member
  have hq (u) (hu : u ∈ R.graphDomain P t) : Param E (R.surface P t) u :=
    R.surface_param P ht hu
  have hV (u) (hu : u ∈ R.graphDomain P t) : (R.surface P t u).val ∈ V.domain := by
    rw [R.surface_val P hu]
    exact hm (swapFirst_mem_ball _ (R.graph_mem P hu))
  have hs : Smooth n (R.trial A b r t) := R.trial_smooth b ht hA hr (by linarith) G
  have hk := (R.arrivals_compact P F).measurableSet
  have hi := R.arrivals_subset P F ht
  rw [← R.image_arrivals P F ht]
  refine (G.realizes.energy_patch (R.graph_open P t) hq hv hV hk hi hs).trans ?_
  obtain ⟨hint, hbound⟩ := hb b r hr hr' hL t ht K F
  have hpos (u) (hu : u ∈ R.arrivals P F) :
      0 ≤ Retraction.cost (R.facePotential P t) (R.trial A b r t ∘ R.surface P t) u := by
    have hj := G.realizes.jacobian_pos (hq u (hi hu)) hv (hV u (hi hu))
    have hd := G.realizes.energy_density (hq u (hi hu)) hv (hV u (hi hu)) hs
    rw [ddbar_congr (R.surface_potential P he (hi hu))] at hd
    exact (mul_nonneg hj.le (G.g.gradNormSq_nonneg _ _)).trans_eq hd
  have hl := ENNReal.ofReal_le_ofReal hbound
  rw [ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem hk).mono hpos)] at hl
  refine le_trans (le_of_eq ?_) hl
  apply setLIntegral_congr_fun hk
  intro u hu
  dsimp only
  rw [ddbar_congr (R.surface_potential P he (hi hu))]
  rfl

theorem trial_energy (A : Atlas R.model) :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : Y) (r : ℝ), 0 < r → r ≤ 1/2 → 1 ≤ -Real.log r →
      ∀ t : ℂ, ∀ [Nonempty (level D.π (t ^ R.N))], t ≠ 0 → A.Ready r t →
      ∀ G : MetricFibre D (t ^ R.N), G.energy (R.trial A b r t) ≤ B / (-Real.log r) := by
  choose B hB hb using fun P : Panel A => R.panel_energy P
  have ht := Finset.sum_nonneg (s := Finset.univ) fun P _ => (hB P).le
  refine ⟨1 + ∑ P, B P, by positivity, fun b r hr hr' hL t hn ht hA G => ?_⟩
  have hl : 0 < -Real.log r := by linarith
  let v := R.trial A b r t
  have he : R.point t '' A.swept r t =
      ⋃ P ∈ (Finset.univ : Finset (Panel A)), R.point t '' P.moved r t := by
    simp [Transport.Atlas.swept, image_iUnion]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [R.energy_swept G b ht hA hr (by linarith), he]
  apply (integral_finite_union G.volume _ _ (energyDensity G v)).trans
  calc
    _ ≤ ∑ P, ENNReal.ofReal (B P / (-Real.log r)) :=
      Finset.sum_le_sum fun P _ => hb P b r hr hr' hL t ht hA G
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun P _ => (div_pos (hB P) hl).le),
        ← Finset.sum_div]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le)

theorem eventually_trial_energy (A : Atlas R.model) (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ [Nonempty (level D.π (t ^ R.N))],
      ∀ G : MetricFibre D (t ^ R.N), ∀ b : Y,
        G.energy (R.trial A b (radius n t) t) ≤ B / logLength t := by
  obtain ⟨B, hB, hb⟩ := R.trial_energy A
  have hp : 0 < 4 * (n : ℝ) := by positivity
  refine ⟨B * (4 * n), mul_pos hB hp, ?_⟩
  filter_upwards [A.eventually_ready hn (fun c h => (R.dim c h) ▸ Nat.le_add_right _ _),
    eventually_radius hn, (radius_tendsto hn).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    tendsto_logLength.eventually (eventually_gt_atTop (4 * (n:ℝ)))] with t ha ht hr hl
  intro _ G b
  have he : -Real.log (radius n t) = logLength t / (4 * n) := by
    rw [log_radius n ht.1, ← neg_div, logLength]
  have hL : 1 ≤ -Real.log (radius n t) := he.symm ▸ (one_le_div hp).mpr hl.le
  apply (hb b _ ht.2.1 (le_of_lt hr) hL t ht.1 ha G).trans_eq
  rw [he, div_div_eq_mul_div]

end SmallEigenvalues.Resolved
