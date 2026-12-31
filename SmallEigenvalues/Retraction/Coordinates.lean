module

public import SmallEigenvalues.Upper.Flow.Motion
public import SmallEigenvalues.Resolution.Jacobian
public import UniformSkoda.WeightedBasePartial

/-!
# Coordinates on the central face

Use the same independent coordinates on the central face and on the
nearby product graph. The ambient time map induces a smooth real map
between them. Volume and energy below use its real Jacobian.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold ENNReal

namespace SmallEigenvalues.Retraction

open Fibre Resolved Upper.Flow ProductGraph

variable {p q n : ℕ} (h : p + q = n) {ε K : ℝ} {t : ℂ}
    {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop}
    (F : TimeMap rel ε t K) {u v : Space n} {z : Ambient p q}

/-- The linear embedding into the first coordinate hyperplane. -/
@[expose] def flat : Space n →L[ℂ] Ambient p q :=
  let L : Space n →ₗ[ℂ] Ambient p q :=
    { toFun := embed h 0
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          cases i <;> simp [embed, cartesianFibre]
        · simp [embed, cartesianFibre]
      map_smul' := by
        intro a x
        apply Prod.ext
        · funext i
          cases i <;> simp [embed, cartesianFibre]
        · simp [embed, cartesianFibre] }
  L.toContinuousLinearMap

@[expose] def proj : Ambient p q →L[ℂ] Space n :=
  (split h).symm.toContinuousLinearMap.comp (independentProjectionCLM p q)

theorem flat_first (u : Space n) : (flat h u).1 none = 0 := by
  change (0 : ℂ) / _ = 0
  exact zero_div _

@[simp] theorem proj_flat (u : Space n) : proj h (flat h u) = u :=
  (split h).symm_apply_apply u

theorem flat_proj (hz : z.1 none = 0) : flat h (proj h z) = z := by
  change embed h 0 ((split h).symm (independentProjection z)) = z
  rw [embed_apply]
  apply Prod.ext
  · funext i
    cases i
    · simp [cartesianFibre, hz]
    · rfl
  · rfl

/-- The compact part of the central hyperplane outside the crossing. -/
@[expose] def domain (h : p + q = n) (ε : ℝ) :=
  (flat h) ⁻¹' region p q ε

theorem compact_domain (ε : ℝ) : IsCompact (domain h ε) := by
  have hh : IsClosed (domain h ε) := (region_compact p q ε).isClosed.preimage (flat h).continuous
  refine ((region_compact p q ε).image (proj h).continuous).of_isClosed_subset hh ?_
  exact fun u hu => ⟨_, hu, proj_flat h u⟩

@[expose] def transfer (u : Space n) : Space n := proj h (F.send (flat h u))

theorem smooth_transfer : ContDiff ℝ ∞ (transfer h F) :=
  ((proj h).restrictScalars ℝ).contDiff.comp
    (F.smooth_send.comp ((flat h).restrictScalars ℝ).contDiff)

theorem derivative_transfer (u : Space n) :
    fderiv ℝ (transfer h F) u =
      ((proj h).restrictScalars ℝ).comp
        ((fderiv ℝ F.send (flat h u)).comp ((flat h).restrictScalars ℝ)) :=
  (((proj h).hasFDerivAt.restrictScalars ℝ).comp u
    (((F.smooth_send.differentiable (by simp)) _).hasFDerivAt.comp u
      ((flat h).hasFDerivAt.restrictScalars ℝ))).fderiv

end SmallEigenvalues.Retraction
