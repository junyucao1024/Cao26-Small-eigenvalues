module

public import SmallEigenvalues.Regular.Density
public import SmallEigenvalues.Upper.Disjoint

/-!
# Compactly supported trial functions on product charts

Each fibre receives the same smooth function of the vertical variables.
Its support stays in a fixed compact subchart. We compute the energy
there, using the polynomial expression in the Hermitian coefficients.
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

open MeasureTheory Function Spectral
open scoped ENNReal

namespace Box

variable (B : Box E π n) (f : Space n → ℝ) {K : Set (Space n)}


/-- Extend the vertical test by zero. -/
@[expose] def trial (f : Space n → ℝ) (s : ℂ) (x : level π s) : ℝ :=
  B.chart.source.indicator (f ∘ B.coord) x.val

theorem trial_support : support (B.trial f s) ⊆
    Subtype.val ⁻¹' (B.chart.source ∩ B.coord ⁻¹' support f) := by
  intro x hx
  by_cases h : x.val ∈ B.chart.source
  · exact ⟨h, by simpa only [mem_support, trial, indicator_of_mem h, Function.comp_apply,
      mem_preimage] using hx⟩
  exact (hx (indicator_of_notMem h _)).elim

theorem trial_disjoint {f' : Space n → ℝ} (hd : Disjoint (support f) (support f')) :
    Disjoint (support (B.trial f s)) (support (B.trial f' s)) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp hd (B.trial_support f hx).2 (B.trial_support f' hy).2

variable [Nonempty (level π s)]

theorem trial_lift {w : Space n} (hw : w ∈ B.domain s) :
    B.trial f s ∘ B.lift s =ᶠ[𝓝 w] f := by
  filter_upwards [(B.isOpen_domain s).eventually_mem hw] with z hz
  have h : (B.lift s z).val ∈ B.chart.source := (B.slice s).map_target hz
  rw [Function.comp_apply, trial, indicator_of_mem h]
  exact congrArg f ((B.slice s).right_inv hz)

theorem trial_zero [T2Space X] (hk : IsCompact K) (hs : K ⊆ B.domain s)
    (hf : support f ⊆ K) {x : level π s} (hx : x ∉ B.lift s '' K) :
    B.trial f s =ᶠ[𝓝 x] 0 := by
  have hc := hk.image_of_continuousOn
    (show ContinuousOn (B.lift s) K from fun _ h => (B.param (hs h)).continuousAt.continuousWithinAt)
  filter_upwards [hc.isClosed.isOpen_compl.eventually_mem hx] with y hy
  by_contra hn
  obtain ⟨h, h'⟩ := B.trial_support f (show y ∈ support (B.trial f s) from hn)
  exact hy ⟨B.coord y.val, hf h', (B.slice s).left_inv h⟩

end Box

namespace MetricFibre

variable {D : Degeneration E X n} {t : ℂ} [T2Space X] [MeasurableSpace X] [BorelSpace X]

variable (G : MetricFibre D t) (B : Box E D.π n) {K : Set (Space n)} {f : Space n → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem trial_smooth [Nonempty (level D.π t)] (hk : IsCompact K) (hs : K ⊆ B.domain t)
    (hf : ContDiff ℝ ∞ f) (hu : support f ⊆ K) :
    let := G.atlas
    Smooth n (B.trial f t) := by
  let := G.atlas
  let := G.manifold
  change Smooth n (B.trial f t)
  intro x
  by_cases hx : x ∈ B.lift t '' K
  · obtain ⟨w, hw, rfl⟩ := hx
    exact G.realizes.smooth_of_pull (u := B.trial f t) (B.param (hs hw))
      (hf.contDiffAt.congr_of_eventuallyEq (B.trial_lift f (hs hw)))
  · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (B.trial_zero f hk hs hu hx)

@[expose] def energy (v : level D.π t → ℝ) : ℝ := by
  let := G.atlas
  let := G.manifold
  exact ∫ x, G.g.gradNormSq v x ∂G.volume

@[expose] def mass (v : level D.π t → ℝ) : ℝ :=
  ∫ x, v x * v x ∂G.volume

theorem mass_lower {v : level D.π t → ℝ} (hv : Continuous v)
    {U : Set (level D.π t)} (ho : MeasurableSet U) (he : ∀ x ∈ U, v x = 1) :
    G.volume.real U ≤ G.mass v := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let : IsFiniteMeasure G.volume := by unfold volume; infer_instance
  have hi : Integrable (fun x => v x * v x) G.volume :=
    (hv.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_trans _ (setIntegral_le_integral (s := U) hi (Eventually.of_forall fun _ =>
    mul_self_nonneg _))
  rw [show G.volume.real U = ∫ _ in U, (1 : ℝ) ∂G.volume by simp]
  exact le_of_eq (setIntegral_congr_fun ho fun x hx => by rw [he x hx, one_mul])

theorem trial_energy [Nonempty (level D.π t)] (hv : V ∈ D.frames)
    (hk : IsCompact K) (hs : ∀ w ∈ K, (t, w) ∈ B.tube V)
    (hf : ContDiff ℝ ∞ f) (hu : support f ⊆ K)
    {C : ℝ} (hc : 0 < C)
    (hb : ∀ w ∈ K, dirichlet (B.matrix V (t, w)) (fderiv ℝ f w) ≤ C) :
    G.energy (B.trial f t) ≤ C * MeasureTheory.volume.real K := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let v := B.trial f t
  have hs' : K ⊆ B.domain t := fun _ h => (hs _ h).1
  have hsm : Smooth n v := G.trial_smooth B hk hs' hf hu
  let A := B.lift t '' K
  have ha : IsCompact A := hk.image_of_continuousOn
    (fun _ h => (B.param (hs' h)).continuousAt.continuousWithinAt)
  let d := fun x => ENNReal.ofReal (G.g.gradNormSq v x)
  have he : A.indicator d = d := by
    funext x
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx d
    have h0 : G.g.gradNormSq v x = 0 := by
      rw [G.g.gradNormSq_eq_zero_iff hsm]
      have h : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := B.trial_zero f hk hs' hu hx
      rw [h.mfderiv_eq, mfderiv_const]
      ext w
      simp
    rw [indicator_of_notMem hx, show d x = 0 by simp [d, h0]]
  have hq (w : Space n) (hw : (t, w) ∈ B.tube V) : Param E (B.lift t) w := B.param hw.1
  have hm (w : Space n) (hw : (t, w) ∈ B.tube V) : (B.lift t w).val ∈ V.domain := by
    rw [B.lift_val hw.1]; exact hw.2
  have hbound : (∫⁻ x in A, d x ∂G.g.volume) ≤
      ENNReal.ofReal C * MeasureTheory.volume K := by
    refine (G.realizes.energy_patch (B.tube_fibre V t) hq hv hm hk.measurableSet hs hsm).trans ?_
    rw [← setLIntegral_const]
    apply setLIntegral_mono' hk.measurableSet
    intro w hw
    have hφ : V.pot ∘ Subtype.val ∘ B.lift t =ᶠ[𝓝 w] B.potential V t :=
      (B.lift_eq (hs' hw)).fun_comp V.pot
    change ENNReal.ofReal (dirichlet (ddbar
      (V.pot ∘ Subtype.val ∘ B.lift t) w).coeffMatrix (fderiv ℝ (v ∘ B.lift t) w)) ≤ _
    rw [ddbar_congr hφ, (B.trial_lift f (hs' hw)).fderiv_eq]
    exact ENNReal.ofReal_le_ofReal (hb w hw)
  rw [← lintegral_indicator ha.measurableSet, he] at hbound
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.measure_lt_top.ne) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h'
  have hi := (G.g.contMDiff_gradNormSq hsm).continuous.measurable
  change (∫ x, G.g.gradNormSq v x ∂G.g.volume) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (G.g.gradNormSq_nonneg v))
    hi.aestronglyMeasurable]
  exact h'

end MetricFibre
end SmallEigenvalues
