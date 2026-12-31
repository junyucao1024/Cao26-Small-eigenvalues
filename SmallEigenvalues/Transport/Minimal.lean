module

public import SmallEigenvalues.Resolution.Jacobian

/-!
# First derivatives of a graph in a minimal coordinate

The column formula from the volume calculation for Skoda gives a
uniform operator norm bound on each sector where the eliminated
coordinate is smallest.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.ProductGraph

open Fibre Resolved

variable {p q n : ℕ} (h : p + q = n) {s : ℂ} {z : LogSpace p q}

@[expose] def Minimal (w : Ambient p q) : Prop :=
  ∀ j : Fin p, ‖w.1 none‖ ≤ ‖w.1 (some j)‖

theorem slope_le_one (hs : s ≠ 0) (hz : ∀ j, z.1 j ≠ 0)
    (hm : Minimal (cartesianFibre s z)) (i : Fin n) : ‖slope h s z i‖ ≤ 1 := by
  obtain ⟨i, rfl⟩ := (independentIndex h).surjective i
  cases i with
  | inl j =>
    rw [slope_branch h hs hz, norm_div, norm_neg]
    exact div_le_one_of_le₀ (hm j) (norm_nonneg _)
  | inr j => simp [slope_transverse h hs hz]

theorem column_le_one (hs : s ≠ 0) (hz : ∀ j, z.1 j ≠ 0)
    (hm : Minimal (cartesianFibre s z)) (i : Fin n) :
    ‖differential h s z (Pi.single i 1)‖ ≤ 1 := by
  let v := differential h s z (Pi.single i 1)
  have hv : flatten h (independentProjection v) = Pi.single i 1 :=
    projection_differential h hs hz _
  have ht (j) : ‖flatten h (independentProjection v) j‖ ≤ 1 := by
    rw [hv, Pi.single_apply]
    split <;> simp
  change ‖v‖ ≤ 1
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    pi_norm_le_iff_of_nonneg zero_le_one]
  constructor
  · intro j
    cases j with
    | none => exact slope_le_one h hs hz hm i
    | some k =>
      have hh := ht (independentIndex h (.inl k))
      rw [flatten_inl] at hh
      exact hh
  intro j
  have hh := ht (independentIndex h (.inr j))
  rw [flatten_inr] at hh
  exact hh

theorem opNorm_embed (hs : s ≠ 0) (hz : ∀ j, z.1 j ≠ 0)
    (hm : Minimal (cartesianFibre s z)) :
    ‖fderiv ℂ (embed h s) ((split h).symm z)‖ ≤ n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _)
  intro v
  rw [derivative_embed h s hz]
  have hv : cart n v = ∑ i, (v i) • Pi.single i (1 : ℂ) := by
    ext j
    simp [cart, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, ‖v‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul, norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (column_le_one h hs hz hm i)).trans
        (PiLp.norm_apply_le v i)
    _ = _ := by simp

theorem opNorm_embed_at (hs : s ≠ 0) {x : Space n} (hx : ∀ j, (split h x).1 j ≠ 0)
    (hm : Minimal (embed h s x)) :
    ‖fderiv ℂ (embed h s) x‖ ≤ n := by
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using opNorm_embed h hs hx hm

theorem real_opNorm_embed (hs : s ≠ 0) {x : Space n} (hx : ∀ j, (split h x).1 j ≠ 0)
    (hm : Minimal (embed h s x)) :
    ‖fderiv ℝ (embed h s) x‖ ≤ n := by
  rw [((analytic_embed h s hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact opNorm_embed_at h hs hx hm

end SmallEigenvalues.ProductGraph
