module

public import SmallEigenvalues.Volume.Chart
import SmallEigenvalues.Geometry.Affine

/-!
# Vertical positivity on a patch

The Levi form of the ambient potential, evaluated on a vector with
zero parameter coordinate, is the Levi form of the restricted potential.
Strict positivity of the latter is enough for the volume calculation.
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


open ContinuousAlternatingMap

theorem slice_potential [Nonempty (level D.π s)] (hz : z ∈ P.domain s) :
    P.potential ∘ slice s =ᶠ[𝓝 z] P.frame.pot ∘ Subtype.val ∘ P.box.lift s := by
  filter_upwards [(P.isOpen_domain s).mem_nhds hz] with y hy
  exact congrArg P.frame.pot (P.slice_lift hy).symm

variable [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F)

include β

theorem smooth_at (hw : w ∈ P.chart.target) : ContDiffAt ℝ 2 P.potential w :=
  ((P.smooth β).contDiffAt (P.chart.open_target.mem_nhds hw)).of_le (by simp)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem vertical_levi (hz : z ∈ P.domain s) (v : Space n) (hv : v ≠ 0) :
    0 < levi (P.potential ∘ slice s) z v := by
  let : Nonempty (level D.π s) := ⟨P.chart.symm (slice s z), P.base_symm hz⟩
  have hs : s ≠ 0 := by
    have h := hz.2.2
    change D.π (P.chart.symm (slice s z)) ≠ 0 at h
    rwa [P.base_symm hz] at h
  rw [levi_congr (P.slice_potential hz)]
  exact β.vertical s hs _ _ (P.box.param (P.in_box hz)) P.frame P.mem
    (by rw [P.slice_lift hz]; exact hz.2.1) v hv

theorem positive_on_slice (hz : z ∈ P.domain s) :
    (vertical (complexHessian P.potential (slice s z))).PosDef := by
  have h := P.smooth_at β hz
  rw [vertical_hessian h]
  have h₁ := h.comp z (((slice_smooth s).contDiffAt.of_le (m := 2) (by simp)).restrict_scalars ℝ)
  have hp : (ddbar (P.potential ∘ slice s) z).IsPositive := by
    refine ⟨isOneOne_ddbar h₁, fun v hv => ?_⟩
    rw [ddbar_eval h₁]
    exact half_pos (P.vertical_levi β hz v hv)
  exact (isPositive_iff.mp hp).2

theorem positive (hw : w ∈ P.chart.target) :
    (vertical (complexHessian P.potential w)).PosDef := by
  obtain ⟨⟨s, z⟩, rfl⟩ := (pack n).surjective w
  exact P.positive_on_slice β (s := s) (z := z) hw

theorem positive_length (hw : w ∈ P.chart.target) (v : Space (n + 1)) (h₀ : v 0 = 0)
    (hv : v ≠ 0) : 0 < matrixLength (complexHessian P.potential w)ᵀ v.ofLp := by
  obtain ⟨⟨s, z⟩, rfl⟩ := (pack n).surjective w
  obtain ⟨⟨t, u⟩, rfl⟩ := (pack n).surjective v
  change t = (0 : ℂ) at h₀
  subst t
  have hu : u ≠ 0 := by rintro rfl; exact hv ((pack n).map_zero)
  have h := P.vertical_levi β (s := s) (z := z) hw u hu
  have hd : ContDiffAt ℂ 2 (slice s) z := (slice_smooth s).contDiffAt.of_le (by simp)
  rw [levi_comp (f := slice s) (x := z) (P.smooth_at β hw) hd, slice_deriv,
    (leviMatrix_ddbar (P.smooth_at β (w := slice s z) hw)).2] at h
  exact pos_of_mul_pos_right h (by positivity)

end Patch

end SmallEigenvalues.FibreVolume
