module

public import SmallEigenvalues.Green.Maximum
public import CalabiYau.Geometry.Kahler.Volume

/-!
# Lower volume bounds in a Kähler chart

On a compact subset of the chart target the density has a positive
minimum. Integrating first on coordinate balls then supplies the
hypothesis of the weighted maximum estimate.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {p a z : Space n} {r R T : ℝ} {x y : M} {u f : M → ℝ}
    {W : Set (Space n)}

local notation "e" => chartAt (Space n)

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
theorem to_extended (x : M) :
    (e x).target ⊆ (extChartAt 𝓘(ℝ, Space n) x).target := by
  rw [extChartAt_target]
  exact fun z hz => ⟨hz, z, rfl⟩

theorem density_continuous (g : KahlerForm n M) (x : M) :
    ContinuousOn (g.volumeDensityInChart x) (e x).target := by
  have hd : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.det) :=
    continuous_id.matrix_det
  have hc : ContinuousOn (g.metricInChart x) (e x).target :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      (g.contDiffOn_metricInChart x i j).continuousOn.mono (to_extended x)
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hd.comp_continuousOn hc))

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (g : KahlerForm n M)

theorem volume_singleton (hn : 0 < n) (y : M) : g.volume {y} = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [g.volume_apply_of_subset_source y (measurableSet_singleton y)
    (singleton_subset_iff.mpr (mem_chart_source _ _)), image_singleton]
  simp

theorem ball_lower (hn : 0 < n) (hc : IsCompact W) (hne : W.Nonempty)
    (hs : W ⊆ (e x).target) :
    ∃ m : ℝ, 0 < m ∧ ∀ a r, 0 < r → ball a r ⊆ W →
      m * r ^ Module.finrank ℝ (Space n) ≤ g.volume.real ((e x).symm '' ball a r) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hne ((density_continuous g x).mono hs)
  let c := g.volumeDensityInChart x z
  have h₀ : 0 < c := g.volumeDensityInChart_pos x (to_extended x (hs hz))
  let v := (volume : Measure (Space n)).real (ball 0 1)
  have hv : 0 < v := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space n) (by norm_num : 0 < (1 : ℝ))).ne' measure_ball_lt_top.ne
  refine ⟨c * v, mul_pos h₀ hv, fun a r hr hb => ?_⟩
  have ht := hb.trans hs
  have ho := (e x).symm.isOpen_image_of_subset_source isOpen_ball ht
  have ha : (e x).symm '' ball a r ⊆ (e x).source := by
    rintro _ ⟨w, hw, rfl⟩
    exact (e x).map_target (ht hw)
  have him : extChartAt 𝓘(ℝ, Space n) x '' ((e x).symm '' ball a r) = ball a r :=
    (e x).toPartialEquiv.image_symm_image_of_subset_target ht
  have hl : ENNReal.ofReal c * volume (ball a r) ≤ g.volume ((e x).symm '' ball a r) := by
    rw [g.volume_apply_of_subset_source x ho.measurableSet ha, him, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun w hw => ENNReal.ofReal_le_ofReal (hmin (hb hw))
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hl
  rw [Measure.addHaar_ball volume a hr.le, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h₀.le, ENNReal.toReal_ofReal (by positivity)] at h
  rw [mul_right_comm, mul_assoc]
  exact h

theorem mass_bound (hn : 0 < n) (hc : IsCompact W) (hne : W.Nonempty)
    (hs : W ⊆ (e x).target) (T : ℝ) :
    ∃ D : ℝ, ∀ u : M → ℝ, Continuous u → (∫ y, |u y| ∂g.volume) ≤ T →
      MassBound (Module.finrank ℝ (Space n)) W (u ∘ (e x).symm) D := by
  obtain ⟨m, hm, hl⟩ := ball_lower g hn hc hne hs
  refine ⟨T / m, fun u hu hi a r hr hb c h₀ h => ?_⟩
  have ho := (e x).symm.isOpen_image_of_subset_source isOpen_ball (hb.trans hs)
  have hu' := hu.abs.integrable_of_hasCompactSupport (μ := g.volume) (HasCompactSupport.of_compactSpace _)
  have he : c * g.volume.real ((e x).symm '' ball a r) ≤ T := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrable_const _).integrableOn hu'.integrableOn
      ho.measurableSet ?_).trans ((setIntegral_le_integral hu' (ae_of_all _ fun _ => abs_nonneg _)).trans hi)
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  rw [le_div_iff₀ hm, mul_assoc, mul_comm _ m]
  exact (mul_le_mul_of_nonneg_left (hl a r hr hb) h₀).trans he

end SmallEigenvalues.Green
