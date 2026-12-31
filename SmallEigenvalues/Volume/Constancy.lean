module

public import SmallEigenvalues.Volume.Sum
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Constancy of the fibre volume

The first variation formula and the partition on each regular band
give zero first derivative. Connectedness of the punctured disc then
gives a single positive total mass, including for semipositive forms
which need not be strictly positive on any patch of the central fibre.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open UniformSkoda.Snc
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X n}
    {F : Set (Frame X)} {x : X} {s : ℂ} {z : Space n}

open MeasureTheory Metric
open scoped ENNReal

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

open Classical in
@[expose] def mass (D : Degeneration E X n) (F : Set (Frame X)) (s : ℂ) : ℝ :=
  if h : Nonempty (MetricFibre D s F) then (Classical.choice h).volume.real univ else 0

omit [BorelSpace X] in
theorem mass_on (G : MetricFibre D s F) :
    ∃ H : MetricFibre D s F, mass D F s = H.volume.real univ :=
  ⟨Classical.choice (show Nonempty (MetricFibre D s F) from ⟨G⟩), by
    rw [mass, dite_eq_left (show Nonempty (MetricFibre D s F) from ⟨G⟩)]⟩

variable [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X] (β : RelativeForm E n D.π F)

include β

theorem first_variation_zero (hs : s ≠ 0) (hs' : ‖s‖ < 1) :
    HasFDerivAt (mass D F) (0 : ℂ →L[ℝ] ℝ) s ∧
      ∀ G : MetricFibre D s F, mass D F s = G.volume.real univ := by
  obtain ⟨a, χ, hχ, he⟩ := partition β hs hs'
  have h : mass D F =ᶠ[𝓝 s] assembled χ := by
    filter_upwards [he, isOpen_ne.eventually_mem hs,
      (continuous_norm.continuousAt.eventually (gt_mem_nhds hs'))] with t ht hn ht'
    obtain ⟨G⟩ := D.metricFor β hn ht'
    obtain ⟨H, hH⟩ := mass_on G
    exact hH.trans (assembled_value β hχ H ht).symm
  obtain ⟨G⟩ := D.metricFor β hs hs'
  refine ⟨?_, fun H => h.eq_of_nhds.trans (assembled_value β hχ H he.self_of_nhds)⟩
  rw [← assembled_derivative β hχ G hs he]
  exact (differentiable_assembled β hχ s).hasFDerivAt.congr_of_eventuallyEq h

theorem constant :
    ∃ V : ℝ, 0 < V ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ∀ G : MetricFibre D t F,
      G.volume univ = ENNReal.ofReal V := by
  let U : Set ℂ := ball 0 1 \ {0}
  have ho : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hc : IsPreconnected U :=
    (TauCeti.isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex])
      (0 : ℂ) one_pos).isPreconnected
  have hd (t) (ht : t ∈ U) := (first_variation_zero β
    (show t ≠ 0 from ht.2) (mem_ball_zero_iff.mp ht.1)).1
  obtain ⟨V, hV⟩ := ho.exists_is_const_of_fderiv_eq_zero hc
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).fderiv)
  have he (t : ℂ) (ht : t ≠ 0) (ht' : ‖t‖ < 1) (G : MetricFibre D t F) :
      G.volume.real univ = V :=
    ((first_variation_zero β ht ht').2 G).symm.trans (hV t ⟨mem_ball_zero_iff.mpr ht', ht⟩)
  refine ⟨V, ?_, fun t ht ht' G => ?_⟩
  · have ht : (1 / 2 : ℂ) ≠ 0 := by norm_num
    have ht' : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    obtain ⟨G⟩ := D.metricFor β ht ht'
    let := G.atlas
    let := G.manifold
    let := G.compact
    let := G.connected
    rw [← he _ ht ht' G]
    unfold MetricFibre.volume
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  · let := G.atlas
    let := G.manifold
    let := G.compact
    rw [← he t ht ht' G, measureReal_def, MetricFibre.volume, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end SmallEigenvalues.FibreVolume
