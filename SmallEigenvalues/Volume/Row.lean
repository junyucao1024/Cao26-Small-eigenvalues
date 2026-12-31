module

public import SmallEigenvalues.Geometry.Equation

/-!
# The cofactor row of the horizontal lift

Index zero is the parameter. Replacing the first column by the first
coordinate vector leaves all cofactors of that column unchanged. The
new determinant is the vertical minor, also when the original matrix
is singular. The cofactor vector, divided by this minor, minimizes the
Hermitian length among vectors with prescribed base velocity.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

abbrev Block (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

variable (A : Block n)

/-- The matrix of the restriction to a level set. -/
@[expose] def vertical : Matrix (Fin n) (Fin n) ℂ := A.submatrix Fin.succ Fin.succ

/-- Freeze the antiholomorphic parameter column. -/
@[expose] def freeze : Block n := A.updateCol 0 (Pi.single 0 1)

theorem cofactor_zero : A.adjugate 0 0 = (vertical A).det := by
  simp [adjugate_fin_succ_eq_det_submatrix, vertical]

theorem freeze_cofactor (j : Fin (n + 1)) : (freeze A).adjugate 0 j = A.adjugate 0 j := by
  rw [adjugate_fin_succ_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix]
  congr 2

theorem freeze_det : (freeze A).det = (vertical A).det := by
  rw [freeze, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  exact cofactor_zero A

theorem freeze_unit (h : IsUnit (vertical A)) : IsUnit (freeze A) := by
  rwa [isUnit_iff_isUnit_det, freeze_det, ← isUnit_iff_isUnit_det]

/-- Components of the horizontal lift in holomorphic coordinates. -/
@[expose] def lift (b : ℂ) : Space (n + 1) :=
  (cart (n + 1)).symm ((b / (vertical A).det) • A.adjugate 0)

theorem lift_apply (b : ℂ) (j) : lift A b j = b / (vertical A).det * A.adjugate 0 j := rfl

theorem lift_base (h : IsUnit (vertical A)) (b : ℂ) : lift A b 0 = b := by
  rw [lift_apply, cofactor_zero, div_mul_cancel₀ b ((isUnit_iff_isUnit_det _).mp h).ne_zero]

theorem lift_orthogonal (b : ℂ) {v : Fin (n + 1) → ℂ} (hv : v 0 = 0) :
    star v ⬝ᵥ Aᵀ *ᵥ (lift A b).ofLp = 0 := by
  have he : (lift A b).ofLp = (b / (vertical A).det) • A.adjugate 0 := rfl
  have hr : A.adjugate 0 ᵥ* A = (A.det • (1 : Block n)) 0 := by
    funext j
    exact congrArg (fun M : Block n => M 0 j) A.adjugate_mul
  rw [mulVec_transpose, he, smul_vecMul, hr, dotProduct_smul]
  have h0 : (A.det • (1 : Block n)) 0 = A.det • Pi.single (0 : Fin (n + 1)) (1 : ℂ) := by
    funext j
    change A.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 j =
      A.det • (Pi.single (0 : Fin (n + 1)) (1 : ℂ) : Fin (n + 1) → ℂ) j
    simp only [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h0, dotProduct_smul, dotProduct_single, Pi.star_apply, hv, star_zero]
  simp

omit A in
theorem swap_pair {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian)
    (v w : Fin m → ℂ) : star v ⬝ᵥ B *ᵥ w = star (star w ⬝ᵥ B *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hB.eq, ← dotProduct_mulVec]

theorem lift_min (ha : A.IsHermitian)
    (hp : ∀ v : Space (n + 1), v 0 = 0 → v ≠ 0 → 0 < matrixLength Aᵀ v.ofLp)
    (h : IsUnit (vertical A)) {b : ℂ} {w : Space (n + 1)} (hw : w 0 = b)
    (hne : w ≠ lift A b) :
    matrixLength Aᵀ (lift A b).ofLp < matrixLength Aᵀ w.ofLp := by
  let v := w - lift A b
  have hv : v 0 = 0 := by simp [v, hw, lift_base A h]
  have hpos := hp v hv (sub_ne_zero.mpr hne)
  have he : w.ofLp = (lift A b).ofLp + v.ofLp := by
    have hw' : w = lift A b + v := by unfold v; abel
    exact congrArg (cart (n + 1)) hw'
  have h₁ := lift_orthogonal A b (v := v.ofLp) hv
  have h₂ := swap_pair ha.transpose (lift A b).ofLp v.ofLp
  rw [h₁, star_zero] at h₂
  unfold matrixLength at hpos ⊢
  rw [he, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    h₁, h₂, add_zero, zero_add, Complex.add_re]
  exact lt_add_of_pos_right _ hpos

end SmallEigenvalues.FibreVolume
