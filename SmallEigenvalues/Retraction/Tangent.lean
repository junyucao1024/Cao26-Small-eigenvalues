module

public import SmallEigenvalues.Retraction.Coordinates
public import SmallEigenvalues.Upper.Energy.Sector

/-!
# Differential estimates on the two faces

The nearby graph need not have an orthonormal frame. We therefore
compare both its frame and the change of independent variables.
The inverse bound follows by differentiating the backward flow.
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

abbrev EndR (n : ℕ) := Space n →L[ℝ] Space n

@[expose] def projectionBound (h : p + q = n) := ‖proj h‖ * ‖flat h‖
@[expose] def tangentBound (h : p + q = n) := n * projectionBound h + ‖flat h‖
@[expose] def inverseBound (h : p + q = n) := ‖proj h‖ * (2 * n)

theorem transfer_close (hu : u ∈ domain h ε) :
    ‖fderiv ℝ (transfer h F) u - ContinuousLinearMap.id ℝ _‖ ≤
      projectionBound h * (K * √‖t‖) := by
  let B := fderiv ℝ F.send (flat h u)
  let I := ContinuousLinearMap.id ℝ (Ambient p q)
  let ι := (flat h).restrictScalars ℝ
  let ρ := (proj h).restrictScalars ℝ
  have he : fderiv ℝ (transfer h F) u - ContinuousLinearMap.id ℝ _ =
      ρ.comp ((B - I).comp ι) := by
    rw [derivative_transfer]
    ext v
    simp [B, I, ρ, ι]
  rw [he]
  refine (ρ.opNorm_comp_le _).trans ?_
  have hb : ‖B - I‖ ≤ K * √‖t‖ := F.derivative _ hu
  refine (mul_le_mul_of_nonneg_left (((B - I).opNorm_comp_le ι).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)).trans_eq ?_
  simp only [ρ, ι, ContinuousLinearMap.norm_restrictScalars, projectionBound]
  ring

theorem backward_differential (z w : Ambient p q) :
    fderiv ℝ F.back (F.send z) (fderiv ℝ F.send z w) = w := by
  have he := F.W.inverse_differential (-‖t‖) (F.send z) w
  rw [neg_neg, show F.W.atTime (-‖t‖) (F.send z) = z from F.back_send z] at he
  exact he

variable {G : Space n →L[ℂ] Ambient p q}

theorem graph_close (hu : u ∈ domain h ε) (hg : ‖G‖ ≤ n)
    (he : ∀ v, G (fderiv ℝ (transfer h F) u v) = fderiv ℝ F.send (flat h u) (flat h v)) :
    ‖G - flat h‖ ≤ tangentBound h * (K * √‖t‖) := by
  let J := fderiv ℝ (transfer h F) u
  let B := fderiv ℝ F.send (flat h u)
  have hh : ‖B - ContinuousLinearMap.id ℝ _‖ ≤ K * √‖t‖ := F.derivative _ hu
  have hk := (norm_nonneg _).trans hh
  have hj := transfer_close h F hu
  have hp : 0 ≤ tangentBound h := by unfold tangentBound projectionBound; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hp hk)
  intro v
  have h₁ : ‖G (J v - v)‖ ≤ n * (projectionBound h * (K * √‖t‖) * ‖v‖) :=
    (G.le_of_opNorm_le hg _).trans (mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_of_opNorm_le _ hj v) (Nat.cast_nonneg _))
  have h₂ : ‖B (flat h v) - flat h v‖ ≤ K * √‖t‖ * (‖flat h‖ * ‖v‖) :=
    (ContinuousLinearMap.le_of_opNorm_le _ hh _).trans
      (mul_le_mul_of_nonneg_left ((flat h).le_opNorm _) hk)
  rw [map_sub, show G (J v) = B (flat h v) from he v, norm_sub_rev] at h₁
  change ‖G v - flat h v‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B (flat h v)) _).trans
    ((add_le_add h₁ h₂).trans_eq ?_)
  unfold tangentBound
  ring

theorem inverse_estimate (hu : u ∈ domain h ε) (hg : ‖G‖ ≤ n)
    (he : ∀ v, G (fderiv ℝ (transfer h F) u v) = fderiv ℝ F.send (flat h u) (flat h v))
    (L : Space n →L[ℝ] ℝ) :
    ‖L‖ ≤ inverseBound h * ‖L.comp (fderiv ℝ (transfer h F) u)‖ := by
  let J := fderiv ℝ (transfer h F) u
  let B := fderiv ℝ F.back (F.send (flat h u))
  let A := ((proj h).restrictScalars ℝ).comp (B.comp (G.restrictScalars ℝ))
  have ha : Function.LeftInverse A J := by
    intro v
    change proj h (B (G (fderiv ℝ (transfer h F) u v))) = v
    rw [he, show B _ = flat h v from backward_differential F _ _, proj_flat]
  have hs : Function.Surjective J := LinearMap.surjective_of_injective
    (f := J.toLinearMap) ha.injective
  have hla : (L.comp J).comp A = L := by
    ext v
    exact congrArg L (ha.rightInverse_of_surjective hs v)
  have hb : ‖B‖ ≤ 2 := F.back_bound hu
  have hh : ‖A‖ ≤ inverseBound h := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simp only [ContinuousLinearMap.norm_restrictScalars, inverseBound]
    exact mul_le_mul_of_nonneg_left ((B.opNorm_comp_le _).trans
      (mul_le_mul hb hg (norm_nonneg _) (by norm_num))) (norm_nonneg _)
  rw [mul_comm]
  exact (le_of_eq (congrArg norm hla.symm)).trans
    (((L.comp J).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))

end SmallEigenvalues.Retraction
