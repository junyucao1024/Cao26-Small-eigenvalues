module

public import SmallEigenvalues.Volume.Derivative
public import SmallEigenvalues.Regular.Level
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# Product charts over the punctured disc

A patch uses a submersion box and one potential for the prescribed
form. Its source lies over regular values. The coordinate numbered
zero is the parameter and the remaining coordinates are precisely the
ones used to measure the volume of a level set.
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

structure Patch (D : Degeneration E X n) (F : Set (Frame X)) where
  box : Box E D.π n
  frame : Frame X
  mem : frame ∈ F

namespace Patch

variable (P : Patch D F) {w : Space (n + 1)}

@[expose] def chart : OpenPartialHomeomorph X (Space (n + 1)) :=
  (P.box.chart.restrOpen (P.frame.domain ∩ D.π ⁻¹' {0}ᶜ)
    (P.frame.isOpen.inter (isOpen_compl_singleton.preimage D.continuous))).transHomeomorph
      (pack n).toHomeomorph

theorem source : P.chart.source = P.box.chart.source ∩ (P.frame.domain ∩ D.π ⁻¹' {0}ᶜ) := rfl

theorem target : P.chart.target = {w | (pack n).symm w ∈ P.box.chart.target ∧
    P.chart.symm w ∈ P.frame.domain ∧ D.π (P.chart.symm w) ≠ 0} := rfl

theorem base (hx : x ∈ P.chart.source) : P.chart x 0 = D.π x := P.box.base x hx.1

theorem base_symm (hw : w ∈ P.chart.target) : D.π (P.chart.symm w) = w 0 := by
  rw [← P.base (P.chart.map_target hw), P.chart.right_inv hw]

theorem forward (hx : x ∈ P.chart.source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space (n + 1)) ω P.chart x :=
  (pack n).contDiff.contDiffAt.contMDiffAt.comp x
    (P.box.forward.contMDiffAt (P.box.chart.open_source.mem_nhds hx.1))

theorem backward (hw : w ∈ P.chart.target) :
    ContMDiffAt 𝓘(ℂ, Space (n + 1)) 𝓘(ℂ, E) ω P.chart.symm w :=
  (P.box.backward.contMDiffAt (P.box.chart.open_target.mem_nhds hw.1)).comp w
    (pack n).symm.contDiff.contDiffAt.contMDiffAt

@[expose] def domain (s : ℂ) := slice s ⁻¹' P.chart.target

theorem isOpen_domain (s : ℂ) : IsOpen (P.domain s) :=
  P.chart.open_target.preimage (slice_smooth s).continuous

theorem in_box (hz : z ∈ P.domain s) : z ∈ P.box.domain s := by
  have h : (pack n).symm (slice s z) ∈ P.box.chart.target := hz.1
  rwa [slice, ContinuousLinearEquiv.symm_apply_apply] at h

theorem decode (s : ℂ) (z : Space n) : P.chart.symm (slice s z) = P.box.point s z := by
  change P.box.chart.symm ((pack n).symm (pack n (s, z))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]; rfl

theorem encode (hx : x ∈ P.chart.source) (hs : D.π x = s) :
    slice s (P.box.coord x) = P.chart x := by
  unfold slice
  rw [P.box.at_level hx.1 hs]; rfl

theorem coord_mem (hx : x ∈ P.chart.source) (hs : D.π x = s) : P.box.coord x ∈ P.domain s := by
  rw [domain, mem_preimage, P.encode hx hs]
  exact P.chart.map_source hx

theorem slice_lift [Nonempty (level D.π s)] (hz : z ∈ P.domain s) :
    (P.box.lift s z).val = P.chart.symm (slice s z) := by
  rw [P.box.lift_val (P.in_box hz), P.decode]

@[expose] def potential := P.frame.pot ∘ P.chart.symm

variable [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F)

include β in

theorem smooth : ContDiffOn ℝ ∞ P.potential P.chart.target := fun _ hw =>
  (β.smooth_pull (P.backward hw) P.mem hw.2.1).contDiffWithinAt

theorem exists_at (D : Degeneration E X n) (b : RelativeForm E n D.π F)
    (hx : D.π x ≠ 0) : ∃ P : Patch D F, x ∈ P.chart.source := by
  obtain ⟨B, hb⟩ := D.regular x hx
  obtain ⟨V, hv, hxv⟩ := b.cover x
  exact ⟨⟨B, V, hv⟩, hb, hxv, hx⟩

end Patch

end SmallEigenvalues.FibreVolume
