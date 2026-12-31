module

public import SmallEigenvalues.Fibre.Charts
public import SmallEigenvalues.Lower.TopWedge
public import CalabiYau.Geometry.Kahler.Basic

/-!
# Agreement of the two complex Hessian conventions

The real two-form i∂∂̄φ evaluated on (v, iv) is half the real Laplacian
along v. The Kähler form library puts the holomorphic index first. The
Hermitian matrix convention of the top-wedge calculation puts it second.
The two matrices are transposes and in particular have equal determinants.
-/

public section
noncomputable section

open Set Filter Metric Matrix ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff ComplexOrder

namespace SmallEigenvalues.Fibre

variable {n : ℕ} {f : Space n → ℝ} {z : Space n}

theorem ddbar_eval (hf : ContDiffAt ℝ 2 f z) (v : Space n) :
    ddbar f z ![v, Complex.I • v] = levi f z v / 2 := by
  rw [ddbar_apply hf, smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg, sub_neg_eq_add,
    add_comm, levi]
  rfl

theorem form_eval {A : Space n [⋀^Fin 2]→L[ℝ] ℝ} (hA : A.IsOneOne) (v : Space n) :
    A ![v, Complex.I • v] = 2 * matrixLength A.coeffMatrixᵀ (cart n v) := by
  rw [hA.apply_I_smul, matrixLength]
  change _ = 2 * (star v.ofLp ⬝ᵥ (A.coeffMatrixᵀ *ᵥ v.ofLp)).re
  simp only [dotProduct, Matrix.mulVec, transpose_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem coeff_transpose_eq (hf : ContDiffAt ℝ 2 f z)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hl : ∀ v, levi f z v = 4 * matrixLength H (cart n v)) :
    (ddbar f z).coeffMatrixᵀ = H := by
  have h := isOneOne_ddbar hf
  refine Kahler.ext_length h.isHermitian_coeffMatrix.transpose hH ?_
  intro w
  obtain ⟨v, rfl⟩ := (cart n).surjective w
  have he := form_eval h v
  rw [ddbar_eval hf, hl] at he
  linarith

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {S : Family E X I (n + 1)}
    {V : Frame X} {t : ℂ} (h : S.KahlerPotentials) (P : S.Polydisc)

/-- Restrict a local potential to the Euclidean graph. -/
@[expose] def graphPotential (P : S.Polydisc) (t : ℂ) (V : Frame X) : Space n → ℝ :=
  (V.pot ∘ P.graphParam t) ∘ cart n

section

variable (hz : cart n z ∈ P.graphDomain t) (hv : V ∈ S.frames)
    (hm : P.graphParam t (cart n z) ∈ V.domain)

include h hz hv hm

theorem smooth_cartesian : ContDiffAt ℝ ∞ (V.pot ∘ P.graphParam t) (cart n z) :=
  (h.smooth P V hv _ (ball_subset_closedBall (P.graph_mem hz)) hm).comp _
    ((show ContDiffAt ℂ ∞ (P.graph t) (cart n z) from
      (P.analyticAt_graph hz).contDiffAt).restrict_scalars ℝ)

theorem smooth_graphPotential : ContDiffAt ℝ ∞ (graphPotential P t V) z :=
  (smooth_cartesian h P hz hv hm).comp _ ((cart n).contDiff.restrict_scalars ℝ).contDiffAt

theorem graphPotential_coeff :
    (ddbar (graphPotential P t V) z).coeffMatrixᵀ = h.metric.graphGram P t (cart n z) := by
  refine coeff_transpose_eq ((smooth_graphPotential h P hz hv hm).of_le (by simp))
    (h.metric.graphGram_posDef P hz).isHermitian fun v => ?_
  rw [graphPotential, levi_comp ((smooth_cartesian h P hz hv hm).of_le (by simp))
    (cart n).contDiff.contDiffAt, (cart n).fderiv]
  exact graphGram_levi h P hz hv hm _

theorem graphPotential_positive : (ddbar (graphPotential P t V) z).IsPositive := by
  refine isPositive_iff.mpr ⟨isOneOne_ddbar
    ((smooth_graphPotential h P hz hv hm).of_le (by simp)), ?_⟩
  rw [← Matrix.transpose_transpose (ddbar (graphPotential P t V) z).coeffMatrix,
    graphPotential_coeff h P hz hv hm]
  exact (h.metric.graphGram_posDef P hz).transpose

end

end SmallEigenvalues.Fibre
