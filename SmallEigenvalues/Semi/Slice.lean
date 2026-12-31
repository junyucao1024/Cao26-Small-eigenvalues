module

public import SmallEigenvalues.Upper.Central.Sheet
public import SmallEigenvalues.Fibre.Charts

/-!
# Coordinates on a whole central component

The zero branch in a sheet is a smooth coordinate hyperplane,
including its intersection with every other branch. Its tangent space
at a regular point agrees with the kernel of the base differential.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Sheet

open SmallEigenvalues.Upper.Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {i : I} (D : Sheet S i) {z : Fin n → ℂ}

/-- Independent coordinates with the first branch set to zero. -/
@[expose] def slice : (Fin n → ℂ) →L[ℂ] Ambient D.P.p D.P.q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        let w := (flatten D.P.graphDim).symm v
        (fun j => j.elim 0 w.1, w.2)
      map_add' := by
        intro v u
        apply Prod.ext
        · funext j
          cases j <;> simp
        · simp
      map_smul' := by
        intro c v
        apply Prod.ext
        · funext j
          cases j <;> simp
        · simp }

@[simp] theorem slice_none (v : Fin n → ℂ) : (D.slice v).1 none = 0 := rfl

@[simp] theorem projection_slice (v : Fin n → ℂ) : D.P.graphProjection (D.slice v) = v :=
  (flatten D.P.graphDim).apply_symm_apply v

theorem slice_injective : Function.Injective D.slice :=
  (show Function.LeftInverse D.P.graphProjection D.slice from D.projection_slice).injective

theorem slice_projection (w : Ambient D.P.p D.P.q) (hw : w.1 none = 0) :
    D.slice (D.P.graphProjection w) = w := by
  let y := (flatten D.P.graphDim).symm (flatten D.P.graphDim (independentProjection w))
  have hy : y = independentProjection w := (flatten D.P.graphDim).symm_apply_apply _
  change (fun j : Option (Fin D.P.p) => j.elim 0 y.1, y.2) = w
  rw [hy]
  exact Prod.ext (funext fun j => by cases j <;> first | exact hw.symm | rfl) rfl

@[expose] def domain : Set (Fin n → ℂ) := D.slice ⁻¹' ball 0 1

theorem isOpen_domain : IsOpen D.domain := isOpen_ball.preimage D.slice.continuous

@[expose] def full : Set (Fin n → ℂ) := D.slice ⁻¹' closedBall 0 1

theorem domain_sub : D.domain ⊆ D.full := fun _ hz => ball_subset_closedBall hz

theorem compact_full : IsCompact D.full := by
  have h := (isCompact_closedBall (0 : Ambient D.P.p D.P.q) 1).image
    D.P.graphProjection.continuous
  exact h.of_isClosed_subset (isClosed_closedBall.preimage D.slice.continuous)
    (fun z hz => ⟨D.slice z, hz, D.projection_slice z⟩)

theorem domain_subset : D.domain ⊆ D.P.graphProjection '' closedBall 0 1 :=
  fun z hz => ⟨D.slice z, ball_subset_closedBall hz, D.projection_slice z⟩

@[expose] def param : (Fin n → ℂ) → X := D.P.map ∘ D.slice

theorem param_mem_full (hz : z ∈ D.full) : D.param z ∈ S.component i := by
  have h := (D.P.mem_component_iff none hz).mpr (D.slice_none z)
  rwa [D.label] at h

theorem param_mem (hz : z ∈ D.domain) : D.param z ∈ S.component i :=
  (D.on_component hz).mpr rfl

theorem continuousAt_param (hz : z ∈ D.domain) : ContinuousAt D.param z :=
  (D.P.map.continuousAt (D.P.source (ball_subset_closedBall hz))).comp D.slice.continuous.continuousAt

theorem param_injOn : InjOn D.param D.domain := by
  intro z hz w hw he
  exact D.slice_injective (D.P.map.injOn (D.P.source (ball_subset_closedBall hz))
    (D.P.source (ball_subset_closedBall hw)) he)

theorem param_recover {x : X} (hi : x ∈ S.component i) (hx : x ∈ D.P.map '' ball 0 1) :
    D.P.graphProjection (D.P.map.symm x) ∈ D.domain ∧
      D.param (D.P.graphProjection (D.P.map.symm x)) = x := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [D.P.map.left_inv (D.P.source (ball_subset_closedBall hw))]
  change D.slice _ ∈ ball 0 1 ∧ D.P.map (D.slice _) = _
  rw [D.slice_projection w ((D.on_component hw).mp hi)]
  exact ⟨hw, rfl⟩

theorem slice_tangent (z v : Fin n → ℂ) : D.slice v ∈ tangent D.P.a (D.slice z) := by
  have he : productMap D.P.a ∘ D.slice = Function.const _ 0 := by
    funext w
    simp [productMap, Fintype.prod_option]
  have hf := congrArg (fun f => fderiv ℂ f z) he

  rw [fderiv_comp _ ((smooth_product D.P.a).differentiable (by simp) _)
      D.slice.differentiableAt, D.slice.fderiv, fderiv_const] at hf
  exact congrArg (fun L => L v) hf

theorem tangent_eq (hz : z ∈ D.domain)
    (hx : ∀ j, D.param z ∈ S.component j ↔ j = i)
    {v : Ambient D.P.p D.P.q} (hv : v ∈ tangent D.P.a (D.slice z)) : v.1 none = 0 := by
  have hn (j : Fin D.P.p) : (D.slice z).1 (some j) ≠ 0 := by
    intro hj
    have h := (D.P.mem_component_iff (some j) (ball_subset_closedBall hz)).mpr hj
    exact Option.some_ne_none _ (D.P.label.injective (((hx _).mp h).trans D.label.symm))
  let u : Ambient D.P.p D.P.q := (Pi.single none 1, 0)
  have he : v = D.slice (D.P.graphProjection v) + v.1 none • u := by
    have h₀ : (v - v.1 none • u).1 none = 0 := by simp [u]
    have h₁ := D.slice_projection _ h₀
    have h₂ : D.P.graphProjection u = 0 := by
      change flatten D.P.graphDim (independentProjection u) = 0
      have : independentProjection u = 0 := by
        exact Prod.ext (funext fun j => by simp [independentProjection, u]) rfl
      rw [this, map_zero]
    rw [map_sub, map_smul, h₂, smul_zero, sub_zero] at h₁
    exact (eq_sub_iff_add_eq.mp h₁).symm
  change base D.P.a (D.slice z) v = 0 at hv
  have ht : base D.P.a (D.slice z) (D.slice (D.P.graphProjection v)) = 0 :=
    D.slice_tangent z _
  rw [he, map_add, ht, zero_add, map_smul, smul_eq_mul, branch_partial] at hv
  exact (mul_eq_zero.mp hv).resolve_right (mul_ne_zero D.P.a_ne
    (Finset.prod_ne_zero_iff.mpr fun j _ => hn j))

end SmallEigenvalues.Upper.Sheet
