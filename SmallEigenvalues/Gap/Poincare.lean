module

public import SmallEigenvalues.Fibre.Box
public import CalabiYau.Analysis.Sobolev.Euclidean.Poincare.Ball

/-!
# The local Poincaré estimate

We use the smooth unit ball theorem from the vendored Calabi–Yau
development with p = 2. Passing through a real orthonormal basis
preserves the ball, measure and differential norm.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open _root_.Sobolev.Euclidean

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A] {u : A → ℝ} {d : ℕ}

private theorem norm_sq (hu : Continuous u) :
    eLpNorm u 2 (volume.restrict (ball 0 1)) ^ 2 =
      ENNReal.ofReal (∫ x in ball (0 : A) 1, u x ^ 2) := by
  have hi : IntegrableOn (fun x => u x ^ 2) (ball (0 : A) 1) volume :=
    ((hu.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _),
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_two,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0:ℝ) < 2)]
  exact lintegral_congr fun x => by
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem on_real [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    (∫ x in ball 0 1, (f x - ⨍ y in ball 0 1, f y) ^ 2) ≤
      poincareConstant d ^ 2 * ∫ x in ball 0 1, ‖fderiv ℝ f x‖ ^ 2 := by
  have h := pow_le_pow_left₀ zero_le (poincare_smooth_unitBall (p := 2) (by norm_num) hf) 2
  rw [ENNReal.ofReal_ofNat, mul_pow, norm_sq (u := fun x => f x - ⨍ y in ball 0 1, f y)
    (hf.continuous.sub continuous_const),
    norm_sq (u := fun x => ‖fderiv ℝ f x‖) (hf.continuous_fderiv (by simp)).norm, ← ENNReal.ofReal_pow
      (by unfold poincareConstant; positivity), ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _))).mp h

omit [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A] in
private theorem compose_norm (L : A →L[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] A) :
    ‖L.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖L‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact (L.le_opNorm (e v)).trans_eq (by rw [e.norm_map])
  · apply L.opNorm_le_bound (norm_nonneg _)
    intro v
    have h := (L.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm v)
    simpa using h

theorem unit_poincare [Nontrivial A] (hu : ContDiff ℝ ∞ u) :
    (∫ x in ball 0 1, (u x - ⨍ y in ball 0 1, u y) ^ 2) ≤
      poincareConstant (Module.finrank ℝ A) ^ 2 * ∫ x in ball 0 1, ‖fderiv ℝ u x‖ ^ 2 := by
  let d := Module.finrank ℝ A
  let := NeZero.of_pos (Module.finrank_pos (R := ℝ) (M := A))
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] A := (stdOrthonormalBasis ℝ A).repr.symm
  have hp : e ⁻¹' ball 0 1 = ball 0 1 := by rw [e.preimage_ball, map_zero]
  have hi (f : A → ℝ) : (∫ y in ball 0 1, f (e y)) = ∫ x in ball 0 1, f x := by
    rw [← hp, e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding]
  have hm : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      volume.real (ball (0 : A) 1) := by
    rw [← hp, measureReal_def, measureReal_def, e.measurePreserving.measure_preimage
      measurableSet_ball.nullMeasurableSet]
  have ha : (⨍ y in ball 0 1, (u ∘ e) y) = ⨍ x in ball 0 1, u x := by
    rw [setAverage_eq, setAverage_eq, hm, ← hi u]; rfl
  have hd (y) : ‖fderiv ℝ (u ∘ e) y‖ = ‖fderiv ℝ u (e y)‖ := by
    rw [fderiv_comp _ (hu.differentiable (by simp) _) e.differentiableAt,
      show fderiv ℝ e y = e.toContinuousLinearEquiv.toContinuousLinearMap from
        e.toContinuousLinearEquiv.fderiv]
    exact compose_norm _ _
  have h := on_real (hu.comp e.contDiff)
  rw [ha] at h
  simp_rw [hd] at h
  rw [← hi (fun x => (u x - ⨍ y in ball 0 1, u y) ^ 2), ← hi (fun x => ‖fderiv ℝ u x‖ ^ 2)]
  exact h

theorem poincare [Nontrivial A] (hu : ∀ x ∈ closedBall (0 : A) 2, ContDiffAt ℝ ∞ u x) :
    (∫ x in ball 0 1, (u x - ⨍ y in ball 0 1, u y) ^ 2) ≤
      poincareConstant (Module.finrank ℝ A) ^ 2 * ∫ x in ball 0 1, ‖fderiv ℝ u x‖ ^ 2 := by
  let b : ContDiffBump (0 : A) := ⟨1, 2, one_pos, by norm_num⟩
  let f := fun x => b x * u x
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ closedBall (0 : A) 2
    · exact b.contDiffAt.mul (hu _ hx)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem hx] with y hy
    have hh : b.rOut ≤ dist y 0 := le_of_not_ge (mt mem_closedBall.mpr hy)
    exact mul_eq_zero_of_left (b.zero_of_le_dist hh) _
  have he (x) (hx : x ∈ ball (0 : A) 1) : f =ᶠ[𝓝 x] u := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
    exact (congrArg (· * u y) hy).trans (one_mul _)
  have ha : (⨍ y in ball 0 1, f y) = ⨍ y in ball 0 1, u y := by
    rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun measurableSet_ball
      (show EqOn f u (ball 0 1) from fun x hx => (he x hx).self_of_nhds)]
  have h := unit_poincare hf
  rw [ha] at h
  refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball ?_)) (h.trans_eq ?_)
  · intro x hx
    dsimp only
    rw [(he _ hx).self_of_nhds]
  · congr 1
    exact setIntegral_congr_fun measurableSet_ball fun x hx => by rw [(he x hx).fderiv_eq]

end SmallEigenvalues.Gap
