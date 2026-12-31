module

public import SmallEigenvalues.Volume.Row
import SmallEigenvalues.Geometry.Affine

/-!
# Product coordinates and the vertical minor

We identify the parameter and fibre variables with a single Euclidean
complex space. The determinant appearing in the fibre measure is the
first diagonal cofactor of the Hessian in the total coordinates.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

/-- Use coordinate zero for the parameter. -/
@[expose] def pack (n : ℕ) : (ℂ × Space n) ≃L[ℂ] Space (n + 1) :=
  (((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr (cart n)).trans
    (Fin.consEquivL ℂ (fun _ : Fin (n + 1) => ℂ))).trans (cart (n + 1)).symm

@[simp] theorem pack_base (p : ℂ × Space n) : pack n p 0 = p.1 := rfl

@[simp] theorem pack_succ (p : ℂ × Space n) (j : Fin n) : pack n p j.succ = p.2 j := by
  change Fin.cons (α := fun _ : Fin (n + 1) => ℂ) p.1 p.2.ofLp j.succ = _
  rw [Fin.cons_succ]

@[simp] theorem unpack_base (x : Space (n + 1)) : ((pack n).symm x).1 = x 0 := by
  rw [← pack_base, ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem unpack_succ (x : Space (n + 1)) (j : Fin n) :
    ((pack n).symm x).2 j = x j.succ := by
  rw [← pack_succ, ContinuousLinearEquiv.apply_symm_apply]

/-- The inclusion of a fibre in the product. -/
@[expose] def slice (s : ℂ) (z : Space n) : Space (n + 1) := pack n (s, z)

theorem slice_smooth (s : ℂ) : ContDiff ℂ ω (slice (n := n) s) :=
  (pack n).contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem slice_deriv (s : ℂ) (z v : Space n) :
    fderiv ℂ (slice s) z v = slice 0 v := by
  have h := (pack n).hasFDerivAt.comp z ((hasFDerivAt_const (𝕜 := ℂ) s z).prodMk
    (hasFDerivAt_id (𝕜 := ℂ) (E := Space n) z))
  rw [show fderiv ℂ (slice s) z = _ from h.fderiv]
  rfl

theorem slice_len (A : Block n) (v : Space n) :
    matrixLength Aᵀ (slice 0 v).ofLp = matrixLength (vertical A)ᵀ v.ofLp := by
  simp [matrixLength, dotProduct, mulVec, Fin.sum_univ_succ, vertical, slice]

theorem vertical_hessian {s : ℂ} {z : Space n} {φ : Space (n + 1) → ℝ}
    (h : ContDiffAt ℝ 2 φ (slice s z)) :
    vertical (complexHessian φ (slice s z)) = complexHessian (φ ∘ slice s) z := by
  have hd : ContDiffAt ℂ 2 (slice s) z := (slice_smooth s).contDiffAt.of_le (by simp)
  have H := leviMatrix_ddbar h
  refine LeviMatrix.eq ⟨H.1.submatrix _, fun v => ?_⟩ (h.comp z (hd.restrict_scalars ℝ))
  rw [levi_comp h hd, slice_deriv, H.2, slice_len]
  rfl

theorem base_direction (n : ℕ) (b : ℂ) :
    pack n (b, 0) = EuclideanSpace.single 0 b := by
  ext i
  cases i using Fin.cases <;> simp

theorem fibre_direction (j : Fin n) (b : ℂ) :
    slice 0 (EuclideanSpace.single j b) = EuclideanSpace.single j.succ b := by
  ext i
  cases i using Fin.cases <;> simp [slice]

end SmallEigenvalues.FibreVolume
