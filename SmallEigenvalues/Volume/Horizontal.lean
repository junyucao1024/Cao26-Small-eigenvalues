module

public import SmallEigenvalues.Volume.Pull

/-!
# Horizontal differentiation

A smooth real-valued function can be differentiated in a lifted
direction using any product patch at the point. The derivative is
continuous on the regular locus and vanishes off the closed support.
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


variable {χ : X → ℝ} [IsManifold 𝓘(ℂ, E) ω X]

@[expose] def along (b : ℂ) (χ : X → ℝ) (x : X) : ℝ :=
  fderiv ℝ (χ ∘ P.chart.symm) (P.chart x) (P.velocity b x)

variable (β : RelativeForm E n D.π F)

include β

theorem along_eq (Q : Patch D F) (hp : x ∈ P.chart.source) (hq : x ∈ Q.chart.source)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ) (b : ℂ) :
    P.along b χ x = Q.along b χ x := by
  have he : χ ∘ P.chart.symm =ᶠ[𝓝 (P.chart x)] (χ ∘ Q.chart.symm) ∘ P.change Q := by
    filter_upwards [P.near_change Q hp hq] with y hy
    exact congrArg χ (Q.chart.left_inv hy.2).symm
  have h := (P.smooth_change Q hp hq).differentiableAt (by simp)
  have hm := Q.smooth_in hχ (show P.change Q (P.chart x) ∈ Q.chart.target by
    rw [P.change_at Q hp]; exact Q.chart.map_source hq)
  have hd := (hm.differentiableAt one_ne_zero).hasFDerivAt.comp _ (h.hasFDerivAt.restrictScalars ℝ)
  rw [along, he.fderiv_eq, hd.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', P.change_velocity Q β hp hq, P.change_at Q hp]
  rfl

theorem continuous_velocity (hp : x ∈ P.chart.source) (b : ℂ) :
    ContinuousAt (P.velocity b) x := by
  have hc := P.chart.continuousAt hp
  let A := fun y => complexHessian P.potential (P.chart y)
  have he (j) : ContinuousAt (fun y => (A y).adjugate 0 j) x :=
    (adjugate_smooth (hessian_smooth P.chart.open_target (P.smooth β)
      (P.chart.map_source hp)) 0 j).continuousAt.comp hc
  have hd : ContinuousAt (fun y => (vertical (A y)).det) x := by
    simpa only [cofactor_zero] using he 0
  have hne : (vertical (A x)).det ≠ 0 := (P.positive β (P.chart.map_source hp)).det_pos.ne'
  have hr : ContinuousAt (fun y => (A y).adjugate 0) x :=
    continuousAt_pi.mpr he
  exact (cart (n + 1)).symm.continuous.continuousAt.comp
    ((continuousAt_const.div hd hne).smul hr)

theorem continuous_along (hp : x ∈ P.chart.source) (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ)
    (b : ℂ) : ContinuousAt (P.along b χ) x := by
  have hd := (P.smooth_in hχ (P.chart.map_source hp)).continuousAt_fderiv one_ne_zero
  exact (hd.comp (P.chart.continuousAt hp)).clm_apply (P.continuous_velocity β hp b)

end Patch

variable [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F) {χ : X → ℝ}

open Classical in
@[expose] def horizontal (b : ℂ) (χ : X → ℝ) (x : X) : ℝ :=
  if hx : D.π x ≠ 0 then (Patch.exists_at D β hx).choose.along b χ x else 0

theorem horizontal_eq (P : Patch D F) (hp : x ∈ P.chart.source)
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ) (b : ℂ) :
    horizontal β b χ x = P.along b χ x := by
  have hx : D.π x ≠ 0 := hp.2.2
  rw [horizontal, dite_eq_left hx]
  exact Patch.along_eq _ β P (Patch.exists_at D β hx).choose_spec hp hχ b

theorem horizontal_zero (hx : x ∉ tsupport χ) (b : ℂ) : horizontal β b χ x = 0 := by
  unfold horizontal
  split
  · rename_i h
    let Q := (Patch.exists_at D β h).choose
    have hq : x ∈ Q.chart.source := (Patch.exists_at D β h).choose_spec
    have he : χ ∘ Q.chart.symm =ᶠ[𝓝 (Q.chart x)] 0 := by
      have ht := Q.chart.continuousAt_symm (Q.chart.map_source hq)
      rw [ContinuousAt, Q.chart.left_inv hq] at ht
      exact (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto ht
    change Q.along b χ x = _
    rw [Patch.along, he.fderiv_eq]
    simp
  · rfl

theorem continuous_horizontal (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 χ)
    (hx : D.π x ≠ 0) (b : ℂ) : ContinuousAt (horizontal β b χ) x := by
  obtain ⟨P, hp⟩ := Patch.exists_at D β hx
  apply (P.continuous_along β hp hχ b).congr
  filter_upwards [P.chart.open_source.mem_nhds hp] with y hy
  exact (horizontal_eq β P hy hχ b).symm

end SmallEigenvalues.FibreVolume
