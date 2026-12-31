module

public import SmallEigenvalues.Upper.Flow.Motion

/-!
# Pushforward along the horizontal flow

Uniqueness makes evaluation at the point of departure independent of
the choice of orbit. The pushforward is zero outside the image. On
the image of the controlled region the inverse time map gives a smooth
representative in a whole ambient neighbourhood.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {h : S.KahlerPotentials} {s : ℂ} {f : X → ℝ} {x y : X}

@[expose] def push (h : S.KahlerPotentials) (s : ℂ) (f : X → ℝ) (y : X) : ℝ := by
  classical
  exact if H : ∃ x, Flows h (direction s) ‖s‖ x y then f H.choose else 0

theorem Flows.push_eq (H : Flows h (direction s) ‖s‖ x y) (f : X → ℝ) :
    push h s f y = f x := by
  have he : ∃ z, Flows h (direction s) ‖s‖ z y := ⟨x, H⟩
  rw [push, dite_eq_left he, he.choose_spec.injective H]

theorem push_support (hy : y ∈ S.fibre s) (hf : push h s f y ≠ 0) :
    ∃ x ∈ S.fibre 0, Flows h (direction s) ‖s‖ x y ∧ f x ≠ 0 := by
  unfold push at hf
  split at hf
  · rename_i H
    exact ⟨_, H.choose_spec.fibre.mp hy, H.choose_spec, hf⟩
  · exact (hf rfl).elim

namespace Motion

variable {P : S.Polydisc} {ε K : ℝ} (F : Motion h P ε s K) {z : Ambient P.p P.q}

theorem push_local (hz : z ∈ region P.p P.q ε) (f : X → ℝ) :
    push h s f ∘ P.map =ᶠ[𝓝 (F.send z)] (f ∘ P.map) ∘ F.back :=
  (F.backward hz).mono fun _ hw => hw.push_eq f

theorem push_smooth (hz : z ∈ region P.p P.q ε) (hf : ContDiffAt ℝ ∞ (f ∘ P.map) z) :
    ContDiffAt ℝ ∞ (push h s f ∘ P.map) (F.send z) := by
  have he : ContDiffAt ℝ ∞ (f ∘ P.map) (F.back (F.send z)) := by rwa [F.back_send]
  exact (he.comp _ F.smooth_back.contDiffAt).congr_of_eventuallyEq (F.push_local hz f)

theorem push_differential (hz : z ∈ region P.p P.q ε)
    (hf : DifferentiableAt ℝ (f ∘ P.map) z) :
    fderiv ℝ (push h s f ∘ P.map) (F.send z) =
      (fderiv ℝ (f ∘ P.map) z).comp (fderiv ℝ F.back (F.send z)) := by
  have he : DifferentiableAt ℝ (f ∘ P.map) (F.back (F.send z)) := by rwa [F.back_send]
  rw [(F.push_local hz f).fderiv_eq, fderiv_comp _ he
    (F.smooth_back.differentiable (by simp) _), F.back_send]

theorem push_bound (hz : z ∈ region P.p P.q ε)
    (hf : DifferentiableAt ℝ (f ∘ P.map) z) :
    ‖fderiv ℝ (push h s f ∘ P.map) (F.send z)‖ ≤ ‖fderiv ℝ (f ∘ P.map) z‖ * 2 := by
  rw [F.push_differential hz hf]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (F.back_bound hz) (norm_nonneg _))

end Motion
end SmallEigenvalues.Upper.Flow
