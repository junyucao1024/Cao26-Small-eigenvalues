module

public import UniformSkoda.Kahler
public import CalabiYau.Mathlib.Analysis.Matrix.PosDef.LogDet

/-!
# The metric dual of the base differential

The ambient matrix has the conjugate index first. The column used for
the metric dual is therefore the conjugate of the row of holomorphic
derivatives. Its naturality is proved by testing against arbitrary tangent
vectors on a chart overlap.
-/

public section
noncomputable section

open Set Filter Metric Matrix
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction UniformSkoda.Integration UniformSkoda.Kahler
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder

namespace SmallEigenvalues.Upper.Flow

variable {p q : ℕ}

abbrev Index (p q : ℕ) := Option (Fin p) ⊕ Fin q

/-- The differential of the local equation. -/
@[expose] def base (a : ℂ) (z : Ambient p q) : Ambient p q →L[ℂ] ℂ :=
  fderiv ℂ (productMap a) z

theorem smooth_product (a : ℂ) : ContDiff ℂ ∞ (productMap (p := p) (q := q) a) := by
  unfold productMap
  fun_prop

theorem smooth_base (a : ℂ) : ContDiff ℝ ∞ (base (p := p) (q := q) a) :=
  ((smooth_product a).fderiv_right (m := ∞) (by simp)).restrict_scalars ℝ

/-- Coefficients in the dual basis, conjugated. -/
@[expose] def row (a : ℂ) (z : Ambient p q) (i : Index p q) : ℂ :=
  star (base a z (coordinates.symm (axis i)))

theorem smooth_row (a : ℂ) (i : Index p q) :
    ContDiff ℝ ∞ (fun z : Ambient p q => row a z i) :=
  Complex.conjCLE.contDiff.comp
    (((ContinuousLinearMap.apply ℂ ℂ (coordinates.symm (axis i) : Ambient p q)).contDiff.restrict_scalars ℝ).comp
      (smooth_base a))

theorem row_apply (a : ℂ) (z v : Ambient p q) :
    star (coords v) ⬝ᵥ row a z = star (base a z v) := by
  have hv : ∑ i, coords v i • coordinates.symm (axis i) = v := by
    simp_rw [← map_smul, ← map_sum, sum_axis]
    rfl
  conv_rhs => rw [← hv]
  simp [dotProduct, row, map_sum]

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (h : S.KahlerPotentials) (P : S.Polydisc) {z : Ambient P.p P.q}

theorem smooth_matrix (hz : z ∈ ball 0 1) : ContDiffAt ℝ ∞ (h.matrix P) z := by
  obtain ⟨V, hv, hm⟩ := h.cover (P.map z)
  have he : h.matrix P =ᶠ[𝓝 z] gram (V.pot ∘ P.map) := by
    filter_upwards [isOpen_ball.eventually_mem hz,
      (P.map.continuousAt (P.source (ball_subset_closedBall hz))).eventually
        (V.isOpen.eventually_mem hm)] with y hy hym
    exact h.matrix_eq P (ball_subset_closedBall hy) hv hym
  apply ContDiffAt.congr_of_eventuallyEq _ he
  have hf : ContDiffAt ℝ ∞ ((V.pot ∘ P.map) ∘ coordinates.symm) (coordinates z) :=
    (h.smooth P V hv _ (ball_subset_closedBall hz) hm).comp _
      (coordinates.symm.contDiff.restrict_scalars ℝ).contDiffAt
  have hs : ContDiffAt ℝ ∞ (hessian (V.pot ∘ P.map ∘ coordinates.symm)) (coordinates z) := by
    have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf
    apply contDiffAt_pi.mpr
    intro j
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiffAt_dz (m := ∞) i (contDiffAt_dzbar (m := ∞) j hc (by simp))
      (by simp)).div_const _
  exact hs.comp z (coordinates.contDiff.restrict_scalars ℝ).contDiffAt

/-- The column (dπ)^♯ in one chart. -/
@[expose] def sharp (z : Ambient P.p P.q) : Ambient P.p P.q :=
  coordinates.symm ((h.matrix P z)⁻¹ *ᵥ row P.a z)

theorem smooth_sharp (hz : z ∈ ball 0 1) : ContDiffAt ℝ ∞ (sharp h P) z := by
  have hu : IsUnit (h.matrix P z).det :=
    isUnit_iff_ne_zero.mpr (h.posDef P (ball_subset_closedBall hz)).det_pos.ne'
  have hi := (Matrix.contDiffAt_inv hu).comp z (smooth_matrix h P hz)
  apply (coordinates.symm.contDiff.restrict_scalars ℝ).contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ ∞ (fun w => ∑ j, (h.matrix P w)⁻¹ i j * row P.a w j) _
  exact ContDiffAt.sum (fun j _ => ((contDiffAt_pi.mp (contDiffAt_pi.mp hi i)) j).mul
    (smooth_row P.a j).contDiffAt)

theorem pairing (hz : z ∈ ball 0 1) (v : Ambient P.p P.q) :
    star (coords v) ⬝ᵥ (h.matrix P z *ᵥ coords (sharp h P z)) = star (base P.a z v) := by
  change star (coords v) ⬝ᵥ (h.matrix P z *ᵥ coordinates (sharp h P z)) = _
  have hu : IsUnit (h.matrix P z).det :=
    isUnit_iff_ne_zero.mpr (h.posDef P (ball_subset_closedBall hz)).det_pos.ne'
  rw [sharp, ContinuousLinearEquiv.apply_symm_apply, mulVec_mulVec,
    mul_nonsing_inv _ hu, one_mulVec, row_apply]

theorem sharp_unique (hz : z ∈ ball 0 1) {u : Ambient P.p P.q}
    (hu : ∀ v, star (coords v) ⬝ᵥ (h.matrix P z *ᵥ coords u) = star (base P.a z v)) :
    u = sharp h P z := by
  have he : h.matrix P z *ᵥ coords u = h.matrix P z *ᵥ coords (sharp h P z) := by
    funext i
    have h' := (hu (coordinates.symm (axis i))).trans
      (pairing h P hz (coordinates.symm (axis i))).symm
    have he : coords (coordinates.symm (axis i) : Ambient P.p P.q) = axis i :=
      coordinates.apply_symm_apply _
    rw [he] at h'
    simpa [dotProduct, axis, Pi.single_apply] using h'
  exact coords_injective
    (mulVec_injective_of_det_ne_zero (h.posDef P (ball_subset_closedBall hz)).det_pos.ne' he)

theorem sharp_change (R : S.Polydisc) {w : Ambient R.p R.q} (hz : z ∈ ball 0 1)
    (hw : w ∈ ball 0 1) (he : R.map w = P.map z) :
    fderiv ℂ (R.map.symm ∘ P.map) z (sharp h P z) = sharp h R w := by
  apply sharp_unique h R hw
  intro v
  let u := fderiv ℂ (P.map.symm ∘ R.map) w v
  have hu : fderiv ℂ (R.map.symm ∘ P.map) z u = v :=
    R.transition_fderiv_left_inverse P hw hz he.symm v
  rw [← hu]
  have hc := h.metric.overlap P R z w hz hw he u (sharp h P z)
  dsimp only [Family.KahlerPotentials.metric] at hc
  rw [hc, pairing h P hz u]
  exact congrArg star (P.transition_fderiv_productMap R hz hw he u).symm

end SmallEigenvalues.Upper.Flow
