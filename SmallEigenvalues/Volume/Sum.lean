module

public import SmallEigenvalues.Volume.Partition

/-!
# Cancellation of the horizontal derivatives

The localized integrals add up to the mass of each fibre in the band.
Their parameter derivatives add up to zero, since they differentiate
the same constant sum along one horizontal vector.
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

open MeasureTheory

variable [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F)
    {a : Finset (Patch D F)} {χ : a → X → ℝ} (hχ : ∀ i : a, i.val.Supported (χ i))

@[expose] def assembled (χ : a → X → ℝ) : ℂ → ℝ :=
  ∑ i : a, i.val.localVolume (χ i)

include β hχ

theorem horizontal_sum (he : ∀ᶠ t in 𝓝 s, ∀ y ∈ level D.π t, ∑ i, χ i y = 1)
    (hs : s ≠ 0) (hx : D.π x = s) (b : ℂ) : ∑ i, horizontal β b (χ i) x = 0 := by
  obtain ⟨P, hp⟩ := Patch.exists_at D β (hx.trans_ne hs)
  have h : (fun w => ∑ i, χ i (P.chart.symm w)) =ᶠ[𝓝 (P.chart x)] (fun _ => (1 : ℝ)) := by
    have ht : Tendsto (D.π ∘ P.chart.symm) (𝓝 (P.chart x)) (𝓝 s) := by
      rw [← hx]
      simpa only [Function.comp_apply, P.chart.left_inv hp] using
        (D.continuous.continuousAt.comp
          (P.chart.continuousAt_symm (P.chart.map_source hp))).tendsto
    filter_upwards [ht.eventually he] with w hw
    exact hw _ rfl
  have hd (i : a) (_ : i ∈ (Finset.univ : Finset a)) :
      DifferentiableAt ℝ (fun w => χ i (P.chart.symm w)) (P.chart x) :=
    (P.smooth_in (hχ i).smooth (P.chart.map_source hp)).differentiableAt one_ne_zero
  have hf := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum hd, fderiv_const_apply] at hf
  simp_rw [fun i => horizontal_eq β P hp (hχ i).smooth b]
  let L := ContinuousLinearMap.apply ℝ ℝ (P.velocity b x)
  have hsum := congrArg L hf
  rw [map_sum, map_zero] at hsum
  exact hsum

theorem differentiable_assembled : Differentiable ℝ (assembled χ) :=
  Differentiable.sum fun i _ => (hχ i).differentiable β

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] (G : MetricFibre D s F)

include G in
theorem assembled_value (he : ∀ y ∈ level D.π s, ∑ i, χ i y = 1) :
    assembled χ s = G.volume.real univ := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hfin : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  have hi (i : a) (_ : i ∈ (Finset.univ : Finset a)) :
      Integrable (fun y : level D.π s => χ i y.val) G.volume :=
    ((hχ i).smooth.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [assembled, Finset.sum_apply]
  simp_rw [fun i => (hχ i).value β G]
  rw [← integral_finsetSum _ hi]
  simp_rw [fun y : level D.π s => he y.val y.property]
  simp

include G in
theorem assembled_derivative (hs : s ≠ 0)
    (he : ∀ᶠ t in 𝓝 s, ∀ y ∈ level D.π t, ∑ i, χ i y = 1) :
    fderiv ℝ (assembled χ) s = 0 := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hfin : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  have hi (i : a) (_ : i ∈ (Finset.univ : Finset a)) (b : ℂ) :
      Integrable (fun y : level D.π s => horizontal β b (χ i) y.val) G.volume := by
    have h : Continuous (fun y : level D.π s => horizontal β b (χ i) y.val) :=
      continuous_iff_continuousAt.mpr fun y =>
        (continuous_horizontal β (hχ i).smooth
          ((show D.π y.val = s from y.property).trans_ne hs) b).comp continuous_subtypeVal.continuousAt
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd (i : a) (_ : i ∈ (Finset.univ : Finset a)) := (hχ i).differentiable β s
  apply ContinuousLinearMap.ext
  intro b
  let L := ContinuousLinearMap.apply ℝ ℝ b
  change L (fderiv ℝ (assembled χ) s) = 0
  rw [assembled, fderiv_sum hd, map_sum]
  have h (i : a) : L (fderiv ℝ (i.val.localVolume (χ i)) s) =
      ∫ y, horizontal β b (χ i) y.val ∂G.volume := (hχ i).differential β G hs b
  simp_rw [h]
  rw [← integral_finsetSum _ (fun i h => hi i h b)]
  simp_rw [fun y : level D.π s => horizontal_sum β hχ he hs (x := y.val) y.property b]
  simp

end SmallEigenvalues.FibreVolume
