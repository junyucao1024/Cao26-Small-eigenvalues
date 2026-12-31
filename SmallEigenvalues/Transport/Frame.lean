module

public import UniformSkoda.Orbifold.Atlas
public import UniformSkoda.Strata
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The dual Hermitian form of a finite frame

Each vector v in the frame contributes conj(D v) • v to the metric
dual of a covector D. Evaluation on D is the sum of squares of its
coordinates. This description is convenient for adding chart metrics
with cutoffs and for transporting frames across chart changes.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

namespace Frame

variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ι : Type*} [Fintype ι]

@[expose] def dual (u : ι → V) (D : V →L[ℂ] ℂ) : V := ∑ i, conj (D (u i)) • u i

theorem eval (u : ι → V) (D : V →L[ℂ] ℂ) :
    D (dual u D) = ↑(∑ i, ‖D (u i)‖ ^ 2) := by
  simp only [dual, map_sum, map_smul, smul_eq_mul, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

theorem nonneg (u : ι → V) (D : V →L[ℂ] ℂ) : 0 ≤ (D (dual u D)).re := by
  rw [eval, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem positive (u : ι → V) {D : V →L[ℂ] ℂ} (h : ∃ i, D (u i) ≠ 0) :
    0 < (D (dual u D)).re := by
  obtain ⟨i, hi⟩ := h
  rw [eval, Complex.ofReal_re]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

theorem scale (u : ι → V) (D : V →L[ℂ] ℂ) (a : ℂ) :
    dual u (a • D) = conj a • dual u D := by
  simp [dual, Finset.smul_sum, mul_smul]

theorem natural (u : ι → V) (D : W →L[ℂ] ℂ) (L : V →L[ℂ] W) :
    L (dual u (D.comp L)) = dual (L ∘ u) D := by
  simp [dual]

theorem smooth_apply {v : Z → V} {A : Z → V →L[ℂ] W} {z : Z}
    (ha : ContDiffAt ℝ ∞ A z) (hv : ContDiffAt ℝ ∞ v z) :
    ContDiffAt ℝ ∞ (fun w => A w (v w)) z :=
  (((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).contDiff.contDiffAt.comp z ha).clm_apply hv)

theorem smooth {u : Z → ι → V} {D : Z → V →L[ℂ] ℂ} {z : Z}
    (hu : ∀ i, ContDiffAt ℝ ∞ (fun w => u w i) z) (hd : ContDiffAt ℝ ∞ D z) :
    ContDiffAt ℝ ∞ (fun w => dual (u w) (D w)) z := by
  refine ContDiffAt.sum fun i _ => ContDiffAt.smul ?_ (hu i)
  exact Complex.conjCLE.contDiff.contDiffAt.comp z (smooth_apply hd (hu i))

theorem basis_detects [FiniteDimensional ℂ V] (D : V →L[ℂ] ℂ) (h : D ≠ 0) :
    ∃ i, D (Module.finBasis ℂ V i) ≠ 0 := by
  by_contra! he
  have he' : D.toLinearMap = 0 := (Module.finBasis ℂ V).ext fun i => he i
  exact h (ContinuousLinearMap.ext fun v => DFunLike.congr_fun he' v)

end Frame

/-- Smooth chart weights with a fixed buffer inside the unit polydisc. -/
structure Weight (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  f : V → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ v, 0 ≤ f v
  support : Function.support f = ball 0 (15/16)

namespace Weight

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : Weight V)

theorem positive {v : V} (hv : v ∈ closedBall 0 (7/8)) : 0 < b.f v := by
  refine (b.nonneg v).lt_of_ne (Ne.symm ?_)
  change v ∈ Function.support b.f
  rw [b.support]
  exact closedBall_subset_ball (by norm_num) hv

theorem vanishes {v : V} (hv : v ∉ closedBall 0 (15/16)) : b.f v = 0 := by
  by_contra hn
  exact hv (ball_subset_closedBall (b.support ▸ (show v ∈ Function.support b.f from hn)))

theorem exists_weight (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : Nonempty (Weight V) := by
  obtain ⟨f, he, hf, hb⟩ := (isOpen_ball (x := (0 : V)) (ε := 15/16)).exists_contDiff_support_eq
    (n := ⊤)
  exact ⟨f, hf, fun v => (hb (mem_range_self v)).1, he⟩

end Weight
end SmallEigenvalues.Transport
