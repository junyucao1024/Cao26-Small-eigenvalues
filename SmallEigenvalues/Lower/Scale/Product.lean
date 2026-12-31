module

public import UniformSkoda.TestFunction.VolumeBoundJacobian
public import UniformSkoda.TestFunction.VolumeMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Volume of a product graph with arbitrary independent coordinates

This is linear algebra on a single product hypersurface. It applies
equally to an injective manifold chart and to a parametrization of a
finite quotient. We do not have to assume which coordinate is smallest.
-/

public section
noncomputable section

open Set Metric Matrix UniformSkoda UniformSkoda.TestFunction
open scoped ComplexConjugate

namespace SmallEigenvalues.ProductGraph

variable {p q n : ℕ} (h : p + q = n) {s : ℂ} {z : LogSpace p q}

/-- Independent coordinates of a vector. -/
@[expose] def projection : Ambient p q →L[ℂ] (Fin n → ℂ) :=
  (flatten h).toContinuousLinearMap.comp (independentProjectionCLM _ _)

/-- Derivative of a product graph, with columns in a specified order. -/
@[expose] def differential (s : ℂ) (z : LogSpace p q) : (Fin n → ℂ) →L[ℂ] Ambient p q :=
  (fderiv ℂ (cartesianFibre s) z).comp (flatten h).symm.toContinuousLinearMap

@[expose] def matrixMap (s : ℂ) (z : LogSpace p q) :
    (Fin n → ℂ) →ₗ[ℂ] (Option (Fin p) ⊕ Fin q → ℂ) :=
  coords.comp (differential h s z).toLinearMap

theorem projection_differential (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) (v : Fin n → ℂ) :
    projection h (differential h s z v) = v := by
  have he : productMap 1 (cartesianFibre s z) = s := by
    rw [productMap, one_mul, prod_cartesianFibre s hz]
  have hd := independentProjection_fderiv_graph he hs ((flatten h).symm v)
  rw [div_one, independentProjection_cartesianFibre] at hd
  exact (congrArg (flatten h) hd).trans ((flatten h).apply_symm_apply v)

theorem injective (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) :
    Function.Injective (matrixMap h s z) :=
  coords_injective.comp (show Function.LeftInverse (projection h) (differential h s z)
    from projection_differential h hs hz).injective

theorem differential_projection (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0)
    {v : Ambient p q} (hv : v ∈ tangent 1 (cartesianFibre s z)) :
    differential h s z (projection h v) = v := by
  have he : productMap 1 (cartesianFibre s z) = s := by
    rw [productMap, one_mul, prod_cartesianFibre s hz]
  have hd := fderiv_graph_projection he hs hv
  rw [div_one, independentProjection_cartesianFibre] at hd
  change fderiv ℂ (cartesianFibre s) z ((flatten h).symm (flatten h (independentProjection v))) = v
  rwa [ContinuousLinearEquiv.symm_apply_apply]

theorem branch_vector (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) (i : Fin p) :
    (cartesianFibre s z).1 (some i) •
        differential h s z (Pi.single (independentIndex h (.inl i)) 1) =
      pairVector (cartesianFibre s z) (some i) none := by
  let x := cartesianFibre s z
  have he : projection h (pairVector x (some i) none) =
      x.1 (some i) • Pi.single (independentIndex h (.inl i)) 1 := by
    change flatten h (independentProjection _) = _
    funext j
    obtain ⟨j, rfl⟩ := (independentIndex h).surjective j
    cases j with
    | inl k =>
      rw [flatten_inl]
      simp [independentProjection, pairVector, euler, Pi.single_apply]
      split <;> simp_all
    | inr k =>
      rw [flatten_inr]
      simp [independentProjection, pairVector, euler]
  have hd := differential_projection h hs hz (pairVector_mem 1 x (some i) none)
  rwa [he, map_smul] at hd

theorem transverse_vector (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) (i : Fin q) :
    differential h s z (Pi.single (independentIndex h (.inr i)) 1) = (0, Pi.single i 1) := by
  have he : projection h (0, Pi.single i 1) = Pi.single (independentIndex h (.inr i)) 1 := by
    change flatten h (independentProjection _) = _
    funext j
    obtain ⟨j, rfl⟩ := (independentIndex h).surjective j
    cases j with
    | inl k =>
      rw [flatten_inl]
      simp [independentProjection]
    | inr k =>
      rw [flatten_inr]
      simp [independentProjection, Pi.single_apply]
  rw [← he]
  exact differential_projection h hs hz (transverse_mem_tangent _ _ _)

@[expose] def slope (s : ℂ) (z : LogSpace p q) (i : Fin n) : ℂ :=
  (differential h s z (Pi.single i 1)).1 none

theorem slope_branch (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) (i : Fin p) :
    slope h s z (independentIndex h (.inl i)) =
      -(cartesianFibre s z).1 none / (cartesianFibre s z).1 (some i) := by
  apply (eq_div_iff (cartesianFibre_ne_zero hs hz _)).mpr
  rw [mul_comm]
  have hh := congrArg (fun v : Ambient p q => v.1 none) (branch_vector h hs hz i)
  simpa [slope, pairVector, euler] using hh

theorem slope_transverse (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) (i : Fin q) :
    slope h s z (independentIndex h (.inr i)) = 0 := by
  rw [slope, transverse_vector h hs hz]
  rfl

theorem dot_split (v w : Ambient p q) :
    star (coords v) ⬝ᵥ coords w =
      star (v.1 none) * w.1 none + star (projection h v) ⬝ᵥ projection h w := by
  have hi (v : Ambient p q) (i : Fin p) :
      projection h v (independentIndex h (.inl i)) = v.1 (some i) :=
    flatten_inl h (independentProjection v) i
  have hj (v : Ambient p q) (i : Fin q) :
      projection h v (independentIndex h (.inr i)) = v.2 i :=
    flatten_inr h (independentProjection v) i
  unfold dotProduct
  conv_rhs => arg 2; rw [← Equiv.sum_comp (independentIndex h)]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Pi.star_apply, coords_inl,
    coords_inr, hi, hj, add_assoc]

theorem rank_one (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) :
    pullGram 1 (matrixMap h s z) =
      1 + replicateCol Unit (star (slope h s z)) * replicateRow Unit (slope h s z) := by
  ext i j
  rw [pullGram_apply, one_mulVec]
  let D := differential h s z
  change star (coords (D (Pi.single i 1))) ⬝ᵥ coords (D (Pi.single j 1)) = _
  rw [dot_split h]
  simp [D, projection_differential h hs hz, Matrix.mul_apply, Matrix.one_apply,
    slope, Pi.single_apply, dotProduct, eq_comm, add_comm]

theorem determinant (hs : s ≠ 0) (hz : ∀ i, z.1 i ≠ 0) :
    (pullGram 1 (matrixMap h s z)).det.re =
      1 + ∑ i : Fin p, ‖(cartesianFibre s z).1 none‖ ^ 2 /
        ‖(cartesianFibre s z).1 (some i)‖ ^ 2 := by
  rw [rank_one h hs hz, det_one_add_replicateCol_mul_replicateRow, dotProduct,
    Complex.add_re, Complex.one_re, Complex.re_sum,
    ← Equiv.sum_comp (independentIndex h), Fintype.sum_sum_type]
  have ha (u : ℂ) : (u * star u).re = ‖u‖ ^ 2 := by
    change (u * conj u).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Pi.star_apply, ha]
  simp [slope_branch h hs hz, slope_transverse h hs hz, div_pow]

end SmallEigenvalues.ProductGraph
