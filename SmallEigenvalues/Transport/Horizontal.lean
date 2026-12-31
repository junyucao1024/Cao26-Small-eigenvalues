module

public import SmallEigenvalues.Transport.Metric
public import SmallEigenvalues.Upper.Flow.Bounds

/-!
# The horizontal vector field on the reduced orbifold

The cometric contracts the differential of the monomial projection.
Dividing the result by the squared length of that differential gives
a lift of each constant vector on the base. Both the squared length
and the vector field are compatible with every quotient chart lift.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

namespace Atlas

variable {z : Ambient c.p c.q} {w : Ambient d.p d.q}
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}

variable (A : Atlas M)

open Upper.Flow UniformSkoda.TestFunction

@[expose] def sharp (c : Chart Y) (z : Ambient c.p c.q) :=
  A.dual c z (base c.a z)

@[expose] def denom (c : Chart Y) (z : Ambient c.p c.q) :=
  base c.a z (A.sharp c z)

@[expose] def horizontal (c : Chart Y) := normalize c.a (A.sharp c)

theorem base_change (hc : c ∈ M.atlas) (hd : d ∈ M.atlas) (ht : IsTransition c d z w T) :
    base c.a z = (base d.a w).comp (fderiv ℂ T z) := by
  have he : productMap c.a =ᶠ[𝓝 z] productMap d.a ∘ T := by
    filter_upwards [ht.isLift.maps] with v hv
    exact (M.equation c hc v hv.1).symm.trans
      ((congrArg M.π hv.2.2).trans (M.equation d hd _ hv.2.1))
  have h := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ ((smooth_product _).differentiable (by simp) _)
    ht.isLift.analytic.differentiableAt, ht.center] at h
  exact h

theorem sharp_change (hc : c ∈ M.atlas) (hd : d ∈ M.atlas) (ht : IsTransition c d z w T) :
    fderiv ℂ T z (A.sharp c z) = A.sharp d w := by
  rw [sharp, base_change hc hd ht, A.dual_change hd ht, sharp]

theorem denom_change (hc : c ∈ M.atlas) (hd : d ∈ M.atlas) (ht : IsTransition c d z w T) :
    A.denom c z = A.denom d w := by
  rw [denom, base_change hc hd ht, ContinuousLinearMap.comp_apply,
    A.sharp_change hc hd ht, denom]

theorem horizontal_change (hc : c ∈ M.atlas) (hd : d ∈ M.atlas)
    (ht : IsTransition c d z w T) (ξ : ℂ) :
    fderiv ℂ T z (A.horizontal c ξ z) = A.horizontal d ξ w := by
  change fderiv ℂ T z ((ξ / A.denom c z) • A.sharp c z) = (ξ / A.denom d w) • A.sharp d w
  rw [map_smul, A.denom_change hc hd ht, A.sharp_change hc hd ht]

theorem denom_ne (hc : c ∈ A.charts) (hz : z ∈ closedBall 0 (7/8)) (hr : base c.a z ≠ 0) :
    A.denom c z ≠ 0 :=
  A.dual_ne hc hz hr

theorem projects (ξ : ℂ) (hr : A.denom c z ≠ 0) :
    fderiv ℝ (productMap c.a) z (A.horizontal c ξ z) = ξ := by
  rw [real_base]
  change base c.a z ((ξ / A.denom c z) • A.sharp c z) = _
  rw [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ ξ hr

variable [T2Space Y]

theorem smooth_sharp (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (A.sharp c) z :=
  A.dual_smooth hc contDiffAt_id (smooth_base _).contDiffAt hz

theorem smooth_denom (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (A.denom c) z :=
  Frame.smooth_apply (smooth_base _).contDiffAt (A.smooth_sharp hc hz)

theorem smooth_horizontal (hc : c ∈ M.atlas) (ξ : ℂ) (hz : z ∈ ball 0 1)
    (hr : A.denom c z ≠ 0) : ContDiffAt ℝ ∞ (A.horizontal c ξ) z := by
  change ContDiffAt ℝ ∞ (fun x => (ξ / A.denom c x) • A.sharp c x) z
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.mul ((A.smooth_denom hc hz).inv hr)).smul (A.smooth_sharp hc hz)

theorem horizontal_bounds (hc : c ∈ A.charts) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ δ : ℝ, 0 < δ →
      ∀ z ∈ closedBall 0 (7/8), δ ≤ ‖base c.a z‖ →
      ‖A.horizontal c ξ z‖ ≤ C / δ ∧
      ∀ w ∈ closedBall 0 (7/8), δ ≤ ‖base c.a w‖ →
        ‖A.horizontal c ξ z - A.horizontal c ξ w‖ ≤ C / δ ^ 2 * ‖z - w‖ := by
  have hs : ContDiffOn ℝ ∞ (A.sharp c) (closedBall 0 (7/8)) :=
    fun _ hz => (A.smooth_sharp (A.member c hc)
      (closedBall_subset_ball (by norm_num) hz)).contDiffWithinAt
  obtain ⟨B, hB, hb⟩ := A.dual_bounds hc
  exact normalized_bounds _ _ hs hB (fun z hz => hb z hz _)

end Atlas
end SmallEigenvalues.Transport
