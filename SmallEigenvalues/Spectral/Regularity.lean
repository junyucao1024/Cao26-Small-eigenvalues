module

public import CalabiYau.Analysis.Spectral.Scalar.EigenBasis
public import CalabiYau.Analysis.Elliptic.Operator.VariationalLaplacian
public import CalabiYau.Geometry.Kahler.Riemannian.Laplacian
import CalabiYau.Analysis.Elliptic.Poisson.DomainSobolevGain
import CalabiYau.Analysis.Elliptic.Poisson.GlobalRepresentative

/-!
# Smooth representatives of the resolvent eigenbasis

For a weak eigenvector with nonnegative eigenvalue λ the preimage under
the resolvent is (1 + λ) times the vector itself. This supplies all orders
of the right hand side in the elliptic bootstrap. The strong equation is
then deduced by injectivity on the operator domain.
-/

public section
noncomputable section

open MeasureTheory CalabiYau CalabiYau.Analysis.Laplacian CalabiYau.Laplacian
open scoped Manifold ContDiff ENNReal

namespace SmallEigenvalues.Spectral

abbrev Model (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]

abbrev realModel (n : ℕ) := 𝓘(ℝ, Model n)

variable (g : CalabiYau.SmoothRiemannianMetric (realModel n) M)

abbrev Index := Σ μ : NonzeroResolventEigenvalue g,
    Fin (Module.finrank ℝ (resolventEigenspace g μ.val))

abbrev eig (i : Index g) : ℝ := laplacianEigenvalueOf i.1.val

abbrev lift (v : laplacianDomain g) := h1ComplToLp g (v : H1Compl g)

private theorem shifted_source (v : laplacianDomain g) (a : ℝ)
    (he : laplacianOp g v = -a • lift g v) (k : ℕ)
    (hu : Sobolev.Chart.MemWkpChart (I := realModel n) k 2 (lift g v : M → ℝ)) :
    Sobolev.Chart.MemWkpChart (I := realModel n) k 2 (laplacianDomain.preimage g v : M → ℝ) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let U := lift g v
  let F := laplacianDomain.preimage g v
  have hF : F = (1 + a) • U := by
    rw [laplacianOp_apply] at he
    change U - F = -a • U at he
    rw [neg_smul] at he
    rw [add_smul, one_smul, ← neg_neg (a • U), ← he]
    abel
  have hs := Sobolev.Chart.MemWkpChart_const_smul hp (1 + a) hu
  apply (Sobolev.Chart.MemWkpChart_congr_chartPushed_ae
    (I := realModel n) hp (u := (F : M → ℝ)) (v := fun x => (1 + a) * U x) ?_).mpr hs
  intro α
  apply Sobolev.Chart.chartPushed_aeEq_of_ae_eq_riemannianMeasure (I := realModel n) g α
    (Lp.stronglyMeasurable F).measurable
    (measurable_const.mul (Lp.stronglyMeasurable U).measurable)
  rw [hF]
  exact Lp.coeFn_smul (1 + a) U

variable [NeZero (Module.finrank ℝ (Model n))]

theorem smooth_of_weak_eigenfunction (v : laplacianDomain g) (a : ℝ)
    (he : laplacianOp g v = -a • lift g v) :
    ∃ u : SmoothScalar g, smoothToLp g u = lift g v ∧ u.laplacian = -a • u := by
  have hreg (k : ℕ) : Sobolev.Chart.MemWkpChart (I := realModel n) (k + 1) 2
      (lift g v : M → ℝ) := by
    induction k with
    | zero =>
      exact Sobolev.Chart.MemWkpChart.le_of_le (by omega)
        (laplacianDomain_memWkpChart_two g v.property).1
    | succ k ih =>
      exact poisson_domain_memWkpChart_succ g v k ih
        (shifted_source g v a he k (Sobolev.Chart.MemWkpChart.le_of_le (by omega) ih))
  obtain ⟨u, hu⟩ := poisson_exists_smoothScalar_of_all_even_orders g (lift g v)
    (fun k => Sobolev.Chart.MemWkpChart.le_of_le (by omega) (hreg (2 * k)))
  refine ⟨u, hu, smoothToLp_injective g ?_⟩
  have hd : (⟨smoothToH1Compl g u, smoothToH1Compl_mem_laplacianDomain u⟩ :
      laplacianDomain g) = v := by
    apply Subtype.ext
    apply h1ComplToLp_injective_on_laplacianDomain g
    rw [h1ComplToLp_smoothToH1Compl]
    exact hu
  rw [← laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian, hd, he, map_smul, hu]

theorem smooth_basis (i : Index g) :
    ∃ u : SmoothScalar g, smoothToLp g u = resolventHilbertEigenbasisSigma g i ∧
      u.laplacian = -eig g i • u := by
  have hl : lift g (laplacianEigenfunction g i) = resolventHilbertEigenbasisSigma g i :=
    h1ComplToLp_laplacianEigenfunction g i
  rw [← hl]
  apply smooth_of_weak_eigenfunction
  rw [hl]
  exact laplacianOp_laplacianEigenfunction g i

end SmallEigenvalues.Spectral
