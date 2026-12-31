module

public import PshLines.GermPshLeviPositivity
public import PshLines.TranslationPairing
public import PshLines.PlurisubharmonicAE
public import SmallEigenvalues.Geometry.Plurisubharmonic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Local smoothing of a real plurisubharmonic function

We use the distributional positivity theorem of PshLines on the
translate of a nonnegative kernel. This proves positivity on the
smaller domain without boundary regularity.

See J.-P. Demailly, [Analytic methods in algebraic geometry](https://www-fourier.ujf-grenoble.fr/~demailly/manuscripts/analmeth.pdf#page=6),
Chapter I, for the regularization argument.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace PshLines
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.PSH

open Fibre

variable {n : ℕ} {z : Space n} {U : Set (Space n)} {f : Space n → ℝ}

open scoped Distributions Convolution

theorem levi_translate (hf : ContDiff ℝ 2 f) (z y v : Space n) :
    leviForm (fun x => f (x - z)) y v = leviForm f (y - z) v := by
  have he : (fun x => f (x - z)) = fun x => f (-z + ContinuousLinearMap.id ℝ (Space n) x) := by
    funext x
    rw [sub_eq_add_neg, add_comm]
    rfl
  rw [he, leviForm, leviForm, realHessian_comp_affine hf, realHessian_comp_affine hf,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    sub_eq_add_neg, add_comm (-z)]

/-- A local distributional test with centre `z`. -/
theorem levi_mollified (ho : IsOpen U)
    (hp : PlurisubharmonicOn (fun x => (f x : EReal)) U)
    (hi : LocallyIntegrable f volume) (b : ContDiffBump (0 : Space n))
    (hc : closedBall z b.rOut ⊆ U) (v : Space n) :
    0 ≤ leviForm (translationPairing volume f (b.normed volume)) z v := by
  let Ω : Opens (Space n) := ⟨U, ho⟩
  let φ := fun y => b.normed volume (y - z)
  have hd : ContDiff ℝ ∞ φ :=
    (b.contDiff_normed (μ := volume) (n := ⊤)).comp (contDiff_id.sub contDiff_const)
  have ht : tsupport φ ⊆ closedBall z b.rOut := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have hm : y - z ∈ Function.support (b.normed volume) := hy
    rw [b.support_normed_eq, mem_ball_zero_iff] at hm
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hm.le)
  let ψ : 𝓓(Ω, ℝ) := ⟨φ, hd,
    (isCompact_closedBall z b.rOut).of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hc⟩
  have hl : LocallyIntegrableOn (fun x => (f x : EReal).toReal) (Ω : Set (Space n)) volume := by
    simpa only [EReal.toReal_coe] using hi.locallyIntegrableOn (s := (Ω : Set (Space n)))
  have hn := hp.hasNonnegativeDistributionalLevi_of_locallyIntegrable (Ω := Ω) hl
    (Eventually.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩)
      v ψ (fun y => b.nonneg_normed _)
  rw [distributionalLeviCLM_regularDistribution_apply] at hn
  rw [leviForm_translationPairing hi b.hasCompactSupport_normed b.contDiff_normed]
  refine hn.trans_eq (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [EReal.toReal_coe, ← levi_translate (f := b.normed volume) b.contDiff_normed]
  rfl

end SmallEigenvalues.PSH
