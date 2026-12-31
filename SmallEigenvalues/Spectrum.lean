module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SuccessiveMinima
import TauCeti.Geometry.Manifold.Riemannian.Poincare
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import SmallEigenvalues.Spectral.Infinite

/-!
# The spectrum on a single closed manifold

The form domain is the completion of smooth real functions for the Sobolev norm.
We use the Riemannian metric associated to the Kähler form by g(v,w) = ω(v,Jw).
The paper uses half the nonnegative Riemannian Laplacian, hence the factor 1/2.
-/

@[expose] public section
noncomputable section

open Bundle MeasureTheory Module TauCeti TauCeti.Manifold TauCeti.Manifold.SobolevH1
open scoped ContDiff Manifold InnerProductSpace Topology

namespace SmallEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (I : ModelWithCorners ℝ E E) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- Rellich compactness, density and injectivity applied to the actual Dirichlet form. -/
def laplacePair : CompactFormPair ℝ (SobolevH1 I M) (Lp ℝ 2 (riemannianVolume I M)) where
  inclusion := toLp
  injective := toLp_injective
  denseRange := denseRange_toLp
  isCompactOperator := isCompactOperator_toLp
  form := dirichletForm
  hermitian u v := dirichletForm_comm u v
  exists_shifted_coercive := by
    refine ⟨1, one_pos, 1, fun u ↦ ?_⟩
    simpa using (norm_sq_eq_dirichletForm_add u).le

/-- Zero-based index, with multiplicity. -/
def eigenvalue (k : ℕ) : ℝ := (laplacePair I M).rayleighMinMax ⊤ k / 2

variable [Nonempty M] [Nontrivial E]

omit [I.Boundaryless] in
theorem infinite_volumeL2 : ¬ FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) := by
  exact Spectral.infinite_L2 E (riemannianVolume I M)

/-- The min–max sequence is the ordered spectrum. Its eigenfunctions form a complete
orthonormal basis. This also rules out an empty infimum in the min–max formula. -/
theorem ordered_basis :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (riemannianVolume I M))) (u : ℕ → C^∞⟮I, M; ℝ⟯),
      (∀ k, toLp (ofSmooth (u k)) = b k) ∧
      (∀ k, smoothLaplaceBeltrami I M (u k) = -(2 * eigenvalue I M k) • u k) ∧
      Monotone (eigenvalue I M) ∧ (∀ k, 0 ≤ eigenvalue I M k) := by
  let P := laplacePair I M
  obtain ⟨b, w, μ, hw, hm, -, he⟩ := P.exists_ordered_eigenbasis (infinite_volumeL2 I M)
  have heq (k) : μ k = P.rayleighMinMax ⊤ k :=
    P.eigenvalue_eq_rayleighMinMax b hw hm he k
  have hμ (k) : μ k = 2 * eigenvalue I M k := by
    rw [heq, eigenvalue, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hwk (k) : w k ∈ weakEigenspace I M (μ k) :=
    mem_weakEigenspace_iff.mpr (CompactFormPair.mem_formEigenspace.mp (he k))
  let u (k : ℕ) := (weakEigenspaceEquiv I M (μ k)).symm ⟨w k, hwk k⟩
  refine ⟨b, fun k ↦ u k, fun k ↦ ?_, fun k ↦ ?_, fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · rw [ofSmooth_weakEigenspaceEquiv_symm_apply]
    exact hw k
  · rw [← hμ]
    exact Module.End.mem_eigenspace_iff.mp (u k).property
  · have h := hm hij
    rw [hμ, hμ] at h
    linarith
  · have h := nonneg_of_mem_weakEigenspace_of_toLp_ne_zero (hwk k)
      (show P.inclusion (w k) ≠ 0 by rw [hw]; exact b.orthonormal.ne_zero k)
    rw [hμ] at h
    linarith

end SmallEigenvalues
