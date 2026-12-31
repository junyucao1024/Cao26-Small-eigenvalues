module

public import SmallEigenvalues.Retraction.Positive
public import SmallEigenvalues.Transport.Energy

/-!
# Uniform positive mass for every selected component

Fix a ball of positive central mass at a full-rank point and transport
that ball by the horizontal flow. The moving mass differs by at most a
constant times the square root of the parameter. The forward and backward
motions place its image in the plateau of the same test.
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

open Retraction Upper Spectral MeasureTheory ContinuousAlternatingMap
open scoped ENNReal

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [T2Space Y]

variable (P : Panel A)

omit [T2Space Y] in
theorem volume_on_graph [Nonempty (level D.π (t ^ R.N))] (G : MetricFibre D (t ^ R.N))
    (hp : P.c.p = 0) (ht : t ≠ 0) {U : Set (Space n)} (hu : MeasurableSet U)
    (hs : U ⊆ R.graphDomain P t) :
    MeasurableSet (R.surface P t '' U) ∧
      G.volume.real (R.surface P t '' U) = ∫ w in U, R.faceDensity P (t, w) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨V, hv, hm, he⟩ := R.potential _ P.member
  have hq (w) (hw : w ∈ R.graphDomain P t) : Param E (R.surface P t) w :=
    R.surface_param P ht hw
  have hV (w) (hw : w ∈ R.graphDomain P t) : (R.surface P t w).val ∈ V.domain := by
    rw [R.surface_val P hw]
    exact hm (swapFirst_mem_ball _ (R.graph_mem P hw))
  have hh := G.realizes.area_eq (R.graph_open P t) hq hv hV hu hs ((R.surface_inj P hp ht).mono hs)
  refine ⟨hh.1, ?_⟩
  have ha := hh.2 (fun _ => 1) measurable_const
  simp only [setLIntegral_one, mul_one] at ha
  let f := V.pot ∘ Subtype.val ∘ R.surface P t
  have hj : ContinuousOn (jacobian f) U := by
    intro w hw
    have hd := (G.realizes.pull_potential (hq w (hs hw)) hv (hV w (hs hw))).1
    exact (jacobian_continuous (hd.of_le (by simp))).continuousWithinAt
  have hp' : 0 ≤ᵐ[volume.restrict U] jacobian f :=
    (ae_restrict_mem hu).mono fun w hw =>
      (G.realizes.jacobian_pos (hq w (hs hw)) hv (hV w (hs hw))).le
  change G.volume (R.surface P t '' U) = ∫⁻ u in U, ENNReal.ofReal (jacobian f u) at ha
  rw [Measure.real, ha, ← integral_eq_lintegral_of_nonneg_ae hp' (hj.aestronglyMeasurable hu)]
  apply setIntegral_congr_fun hu
  intro w hw
  dsimp only [jacobian, f]
  rw [ddbar_congr (R.surface_potential P he (hs hw))]
  rfl

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem trial_mass (hn : 0 < n) (hp : P.c.p = 0) (h : R.FullRank P.member P.i 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ [Nonempty (level D.π (t ^ R.N))],
      ∀ G : MetricFibre D (t ^ R.N), m ≤ G.mass (R.trial A (P.c.map 0) (radius n t) t) := by
  obtain ⟨r, hr, hflat⟩ := P.plateau hp hn
  obtain ⟨U, hk, hu, hz, hmass⟩ := R.positive_ball P hp h hr
  obtain ⟨K, _, hK⟩ := P.eventually_motion hn (hp ▸ Nat.zero_le _)
  obtain ⟨C, _, hc⟩ := R.retracted_volume P
  let m := ∫ u in U, R.faceDensity P (0, u)
  have hpos := half_pos hmass
  have hsmall : Tendsto (fun t : ℂ => C * (K * √‖t‖) * volume.real U) (𝓝[≠] 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℂ => C * (K * √‖t‖) * volume.real U) := by fun_prop
    simpa using hh.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ) |>.tendsto
  refine ⟨m/2, hpos, ?_⟩
  filter_upwards [hflat, hK, hsmall.eventually (gt_mem_nhds hpos), eventually_radius hn,
    (radius_tendsto hn).eventually (gt_mem_nhds (lt_min hr (by norm_num : (0:ℝ) < 1/2))),
    A.eventually_ready hn (fun d hd => (R.dim d hd) ▸ Nat.le_add_right _ _)]
    with t hf hF he ht hr' ha
  intro _ G
  let := G.atlas
  let := G.manifold
  obtain ⟨F⟩ := hF
  let Q := transfer (R.dim _ P.member) F
  have hw : Q '' U ⊆ R.graphDomain P t := by
    rintro _ ⟨u, hU, rfl⟩
    exact R.transfer_mem P F ht.1 (hu _ hU)
  obtain ⟨hm, hvol⟩ := R.volume_on_graph P G hp ht.1
    (hk.image (smooth_transfer _ F).continuous).measurableSet hw
  have hsm := R.trial_smooth (P.c.map 0) ht.1 ha ht.2.1 ht.2.2 G
  refine le_trans ?_ (G.mass_lower hsm.continuous hm ?_)
  · rw [hvol]
    have hl := (abs_le.mp (hc F ht.1 ht.2.1 (lt_min_iff.mp hr').2.le U hk (hu _))).1
    unfold m
    linarith
  · rintro _ ⟨_, ⟨u, hU, rfl⟩, rfl⟩
    have hm' := R.graph_projects P (R.transfer_mem P F ht.1 (hu _ hU))
    have ht' := R.transfer_ball P F ht.1 (hu _ hU) ht.2.1 (lt_min_iff.mp hr').1 (hz u hU)
    obtain ⟨x, hx, hflow, heq⟩ := hf _ ht' hm'
    exact (R.trial_eval _ _ ht.1 hm' hflow).trans ((ite_eq_left hx).trans heq)

end SmallEigenvalues.Resolved
