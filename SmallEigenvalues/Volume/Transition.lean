module

public import SmallEigenvalues.Volume.Restriction

/-!
# Independence of the lift from the product chart

The derivative of a transition preserves the parameter and the Levi
length. The strict minimizing property identifies the two lifts without
any choice of coordinates on the tangent bundle.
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


variable (Q : Patch D F)

/-- Holomorphic transition between product charts. -/
@[expose] def change := Q.chart ∘ P.chart.symm

theorem change_at (hp : x ∈ P.chart.source) : P.change Q (P.chart x) = Q.chart x := by
  rw [change, Function.comp_apply, P.chart.left_inv hp]

theorem smooth_change (hp : x ∈ P.chart.source) (hq : x ∈ Q.chart.source) :
    ContDiffAt ℂ ω (P.change Q) (P.chart x) :=
  ((Q.forward (by rwa [P.chart.left_inv hp])).comp _ (P.backward (P.chart.map_source hp))).contDiffAt

theorem near_change (hp : x ∈ P.chart.source) (hq : x ∈ Q.chart.source) :
    ∀ᶠ y in 𝓝 (P.chart x), y ∈ P.chart.target ∧ P.chart.symm y ∈ Q.chart.source := by
  have h := P.chart.continuousAt_symm (P.chart.map_source hp)
  rw [ContinuousAt, P.chart.left_inv hp] at h
  exact (P.chart.open_target.eventually_mem (P.chart.map_source hp)).and
    (h.eventually (Q.chart.open_source.eventually_mem hq))

theorem change_base (hp : x ∈ P.chart.source) (hq : x ∈ Q.chart.source)
    (v : Space (n + 1)) : fderiv ℂ (P.change Q) (P.chart x) v 0 = v 0 := by
  let e : Space (n + 1) →L[ℂ] ℂ := EuclideanSpace.proj 0
  have he : e ∘ P.change Q =ᶠ[𝓝 (P.chart x)] e := by
    filter_upwards [P.near_change Q hp hq] with y hy
    exact (Q.base hy.2).trans (P.base_symm hy.1)
  have hd := (P.smooth_change Q hp hq).differentiableAt (by simp)
  have h := (e.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
  rw [he.fderiv_eq, e.hasFDerivAt.fderiv] at h
  exact congrArg (fun L : Space (n + 1) →L[ℂ] ℂ => L v) h.symm

/-- Horizontal velocity in this patch. -/
@[expose] def velocity (b : ℂ) (x : X) :=
  lift (complexHessian P.potential (P.chart x)) b

variable [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F)

include β

theorem change_levi (hp : x ∈ P.chart.source) (hq : x ∈ Q.chart.source)
    (v : Space (n + 1)) :
    levi Q.potential (Q.chart x) (fderiv ℂ (P.change Q) (P.chart x) v) =
      levi P.potential (P.chart x) v := by
  have hd : ContDiffAt ℂ 2 (P.change Q) (P.chart x) :=
    (P.smooth_change Q hp hq).of_le (by simp)
  have hq' : P.change Q (P.chart x) ∈ Q.chart.target := by
    rw [P.change_at Q hp]; exact Q.chart.map_source hq
  have hw : P.chart.symm (P.chart x) ∈ Q.frame.domain := by
    rw [P.chart.left_inv hp]; exact hq.2.1
  have he : Q.potential ∘ P.change Q =ᶠ[𝓝 (P.chart x)] Q.frame.pot ∘ P.chart.symm := by
    filter_upwards [P.near_change Q hp hq] with y hy
    exact congrArg Q.frame.pot (Q.chart.left_inv hy.2)
  rw [← P.change_at Q hp, ← levi_comp (Q.smooth_at β hq') hd, levi_congr he]
  exact β.agree_pull (P.backward (P.chart.map_source hp)) Q.mem hw P.mem
    (P.chart.map_source hp).2.1 v

theorem velocity_base (hp : x ∈ P.chart.source) (b : ℂ) : P.velocity b x 0 = b :=
  lift_base _ (P.positive β (P.chart.map_source hp)).isUnit b

theorem velocity_min (hp : x ∈ P.chart.source) {b : ℂ} {v : Space (n + 1)}
    (hv : v 0 = b) (hne : v ≠ P.velocity b x) :
    levi P.potential (P.chart x) (P.velocity b x) < levi P.potential (P.chart x) v := by
  have hw := P.chart.map_source hp
  have h := leviMatrix_ddbar (P.smooth_at β hw)
  rw [h.2, h.2]
  exact mul_lt_mul_of_pos_left (lift_min _ h.1 (P.positive_length β hw)
    (P.positive β hw).isUnit hv hne) (by positivity)

theorem change_velocity (hp : x ∈ P.chart.source) (hq : x ∈ Q.chart.source) (b : ℂ) :
    fderiv ℂ (P.change Q) (P.chart x) (P.velocity b x) = Q.velocity b x := by
  by_contra hn
  have h := Q.velocity_min β hq
    ((P.change_base Q hp hq _).trans (P.velocity_base β hp b)) hn
  rw [P.change_levi Q β hp hq] at h
  have h' := Q.change_levi P β hq hp (Q.velocity b x)
  rw [← h'] at h
  have he := (Q.change_base P hq hp _).trans (Q.velocity_base β hq b)
  exact (ne_of_lt h) (by
    congr 1
    exact of_not_not fun hne => (P.velocity_min β hp he hne).not_ge h.le)

end Patch

end SmallEigenvalues.FibreVolume
