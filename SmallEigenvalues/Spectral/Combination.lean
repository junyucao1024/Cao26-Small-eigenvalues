module

public import SmallEigenvalues.Spectral.Pairing

/-!
# Finite trial families

The positive mass condition for nonzero coefficients includes linear
independence. Keeping coefficients explicit also lets us estimate an
entire subspace from pointwise bounds on its generators.
-/

public section
noncomputable section

open MeasureTheory
open scoped Manifold ContDiff

namespace SmallEigenvalues.Spectral

variable {M ι : Type*} [Fintype ι] {v : ι → M → ℝ} {u : M → ℝ}

/-- A finite real linear combination of functions. -/
@[expose] def combine (v : ι → M → ℝ) (a : ι → ℝ) := ∑ i, a i • v i

theorem combine_apply (v : ι → M → ℝ) (a : ι → ℝ) (x : M) :
    combine v a x = ∑ i, a i * v i x := by simp [combine, Finset.sum_apply]

variable {n : ℕ} [TopologicalSpace M] [ChartedSpace (Model n) M]

omit [Fintype ι] in
theorem smooth_sum (s : Finset ι) (hv : ∀ i, Smooth n (v i)) :
    Smooth n (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact contMDiff_const
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv i).add ih

theorem smooth_combine (hv : ∀ i, Smooth n (v i)) (a : ι → ℝ) :
    Smooth n (combine v a) :=
  smooth_sum _ (fun i => (hv i).smul (a i))

variable [IsManifold 𝓘(ℂ, Model n) ω M] (g : KahlerForm n M)

omit [Fintype ι] in
theorem laplacian_sum (s : Finset ι) (hv : ∀ i, Smooth n (v i)) :
    g.laplacian (∑ i ∈ s, v i) = ∑ i ∈ s, g.laplacian (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact g.laplacian_const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      g.laplacian_add (hv i) (smooth_sum s hv), ih]

theorem laplacian_combine (hv : ∀ i, Smooth n (v i)) (a : ι → ℝ) :
    g.laplacian (combine v a) = combine (fun i => g.laplacian (v i)) a := by
  rw [combine, laplacian_sum g _ (fun i => (hv i).smul (a i)), combine]
  exact Finset.sum_congr rfl fun i _ => g.laplacian_smul (hv i) _

variable [T2Space M] [CompactSpace M] [MeasurableSpace M]

/-- The Rayleigh quotient bound on the span of a finite family. -/
structure Trial (v : ι → M → ℝ) (C : ℝ) : Prop where
  smooth : ∀ i, Smooth n (v i)
  bound : ∀ a : ι → ℝ, a ≠ 0 →
    0 < pair g (combine v a) (combine v a) ∧
    -pair g (combine v a) (g.laplacian (combine v a)) ≤ C * pair g (combine v a) (combine v a)

variable [BorelSpace M]

omit [Fintype ι] in
theorem pair_sum (s : Finset ι) (hv : ∀ i, Smooth n (v i)) (hu : Smooth n u) :
    pair g (∑ i ∈ s, v i) u = ∑ i ∈ s, pair g (v i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pair_add_left g (hv i) (smooth_sum s hv) hu, ih]

theorem pair_combine (hv : ∀ i, Smooth n (v i)) (hu : Smooth n u) (a : ι → ℝ) :
    pair g (combine v a) u = ∑ i, a i * pair g (v i) u := by
  rw [combine, pair_sum g _ (fun i => (hv i).smul (a i)) hu]
  simp_rw [pair_smul_left]

/-- A nonzero combination orthogonal to any shorter list of smooth functions. -/
theorem exists_orthogonal (hv : ∀ i, Smooth n (v i)) {k : ℕ}
    (hk : k < Fintype.card ι) {f : Fin k → M → ℝ} (hf : ∀ i, Smooth n (f i)) :
    ∃ a : ι → ℝ, a ≠ 0 ∧ ∀ i, pair g (combine v a) (f i) = 0 := by
  let T : (ι → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun a j => ∑ i, a i * pair g (v i) (f j)
      map_add' := by
        intro a b
        funext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c a
        funext j
        simp [mul_assoc, Finset.mul_sum] }
  have hdim : Module.finrank ℝ (Fin k → ℝ) < Module.finrank ℝ (ι → ℝ) := by
    simpa using hk
  obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim)
  refine ⟨a, hne, fun i => ?_⟩
  rw [pair_combine g hv (hf i)]
  exact congrFun (LinearMap.mem_ker.mp ha) i

end SmallEigenvalues.Spectral
