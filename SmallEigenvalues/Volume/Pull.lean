module

public import SmallEigenvalues.Volume.Transition
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Topology.OpenPartialHomeomorph.Support

/-!
# Transport of a cutoff to product coordinates

Extend the cutoff by zero in the Euclidean space. Compact containment
of its support gives smoothness across the boundary of the chart.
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


variable {χ : X → ℝ}

/-- Only one real derivative of the partition is used. -/
structure Supported (χ : X → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ
  compact : HasCompactSupport χ
  contained : tsupport χ ⊆ P.chart.source

@[expose] def pull (χ : X → ℝ) : Space (n + 1) → ℝ :=
  P.chart.target.indicator (χ ∘ P.chart.symm)

theorem pull_on (χ : X → ℝ) (hw : w ∈ P.chart.target) :
    P.pull χ =ᶠ[𝓝 w] χ ∘ P.chart.symm := by
  filter_upwards [P.chart.open_target.mem_nhds hw] with y hy
  exact indicator_of_mem hy _

theorem smooth_in (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ) (hw : w ∈ P.chart.target) :
    ContDiffAt ℝ 1 (χ ∘ P.chart.symm) w := by
  have h : ContMDiffAt 𝓘(ℝ, Space (n + 1)) 𝓘(ℝ, E) 1 P.chart.symm w :=
    by
      have ha := (P.backward hw).restrictScalars ℝ
      simp only [modelWithCornersSelf_restrictScalars] at ha
      exact ha.of_le (by simp)
  exact ((hχ _).comp w h).contDiffAt

namespace Supported

variable {P} (h : P.Supported χ)

include h

theorem support : tsupport (P.pull χ) ⊆ P.chart.target := by
  have hs : tsupport (P.pull χ) ⊆ P.chart '' tsupport χ :=
    P.chart.symm.tsupport_indicator_comp_subset_image h.compact h.contained
  exact hs.trans (image_subset_iff.mpr fun _ hx => P.chart.map_source (h.contained hx))

theorem compact_pull : HasCompactSupport (P.pull χ) :=
  P.chart.symm.hasCompactSupport_indicator_comp h.compact h.contained h.support

theorem smooth_pull : ContDiff ℝ 1 (P.pull χ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  by_cases hw : w ∈ P.chart.target
  · exact (P.smooth_in h.smooth hw).congr_of_eventuallyEq (P.pull_on χ hw)
  have hx : w ∉ tsupport (P.pull χ) := fun hw' => hw (h.support hw')
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem piece [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F) :
    Piece P.chart.target P.potential (P.pull χ) :=
  ⟨P.chart.open_target, P.smooth β, h.smooth_pull, h.compact_pull,
    h.support, fun _ hw => P.positive β hw⟩

end Supported

end Patch

end SmallEigenvalues.FibreVolume
