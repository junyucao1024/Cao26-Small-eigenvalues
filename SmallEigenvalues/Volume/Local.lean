module

public import SmallEigenvalues.Volume.Area

/-!
# First variation of a localized fibre integral

The derivative of a localized volume in a base direction is the
integral of the horizontal derivative of its cutoff. Both sides are
now integrals on the original level set, with its induced volume.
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

namespace Patch

variable (P : Patch D F) {w : Space (n + 1)}


open MeasureTheory

/-- The Euclidean formula makes sense at every parameter. -/
@[expose] def localVolume (χ : X → ℝ) (s : ℂ) : ℝ :=
  2 ^ n * contribution P.potential (P.pull χ) s

namespace Supported

variable [IsManifold 𝓘(ℂ, E) ω X] {P : Patch D F} {χ : X → ℝ}
    (h : P.Supported χ) (β : RelativeForm E n D.π F)

include h β

theorem differentiable : Differentiable ℝ (P.localVolume χ) :=
  (h.piece β).differentiable.const_mul _

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] (G : MetricFibre D s F)

theorem value : P.localVolume χ s = ∫ x, χ x.val ∂G.volume := by
  rw [localVolume, contribution, ← integral_const_mul]
  symm
  refine P.integral β G (h.smooth.continuous.comp continuous_subtypeVal)
    (fun _ hx => image_eq_zero_of_notMem_tsupport (fun hz => hx (h.contained hz)))
    (((h.piece β).integrable_part s).const_mul _) ?_ ?_
  · intro z hz
    have hv : slice s z ∉ tsupport (P.pull χ) := fun hw => hz (h.support hw)
    simp [part, image_eq_zero_of_notMem_tsupport hv]
  · intro z hz
    rw [part, (P.pull_on χ hz).eq_of_nhds, Function.comp_apply]
    ring

theorem differential (hs : s ≠ 0) (b : ℂ) :
    fderiv ℝ (P.localVolume χ) s b = ∫ x, horizontal β b χ x.val ∂G.volume := by
  have pc := h.piece β
  have hc : Continuous (fun x : level D.π s => horizontal β b χ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (continuous_horizontal β h.smooth ((show D.π x.val = s from x.property).trans_ne hs)
        b).comp continuous_subtypeVal.continuousAt
  have hd := pc.differentiable s
  have he := (hd.hasFDerivAt.const_smul ((2 : ℝ) ^ n)).fderiv
  change fderiv ℝ (((2 : ℝ) ^ n) • contribution P.potential (P.pull χ)) s b = _
  obtain ⟨hi, he'⟩ := pc.first_variation s b
  rw [he]
  change (2 : ℝ) ^ n * fderiv ℝ (contribution P.potential (P.pull χ)) s b = _
  rw [he', ← integral_const_mul]
  symm
  refine P.integral β G hc (fun x hx => horizontal_zero β (fun hz => hx (h.contained hz)) b)
    (hi.const_mul _) ?_ ?_
  · intro z hz
    have hv : slice s z ∉ tsupport (P.pull χ) := fun hw => hz (h.support hw)
    have hf := (notMem_tsupport_iff_eventuallyEq.mp hv).fderiv_eq (𝕜 := ℝ)
    simp [variation, hf]
  · intro z hz
    rw [variation, (P.pull_on χ hz).fderiv_eq,
      horizontal_eq β P (P.chart.map_target hz) h.smooth b, along,
      velocity, P.chart.right_inv hz, mul_assoc]

end Supported

end Patch

end SmallEigenvalues.FibreVolume
