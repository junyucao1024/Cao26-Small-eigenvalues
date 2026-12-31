module

public import SmallEigenvalues.Spectral.MinMax
import SmallEigenvalues.Fibre.Local

/-!
# Disjoint test functions and the upper bound

The last step of §2.4 works with the unnormalized functions. Their mass
and Dirichlet matrices are both diagonal, so normalization is implicit
in the ratio of the two uniform bounds.
-/

public section
noncomputable section

open MeasureTheory Filter Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace SmallEigenvalues.Upper

open Spectral

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] (g : KahlerForm n M)

theorem laplacian_zero_of_germ {v : M → ℝ} {x : M} (h : v =ᶠ[𝓝 x] 0) :
    g.laplacian v x = 0 := by
  have h' : mddbar n v x = mddbar n (fun _ => 0) x := Fibre.mddbar_congr h
  exact (congrArg (relTrace (g x)) h').trans (congrFun (g.laplacian_const 0) x)

variable [T2Space M] [CompactSpace M] [MeasurableSpace M]

theorem off_diagonal {u v : M → ℝ} (hu : Continuous u)
    (hd : Disjoint (support u) (support v)) :
    pair g u v = 0 ∧ pair g u (g.laplacian v) = 0 := by
  have h (x : M) (hx : u x ≠ 0) : v =ᶠ[𝓝 x] 0 := by
    filter_upwards [hu.continuousAt.eventually_ne hx] with y hy
    exact not_not.mp (Set.disjoint_left.mp hd (show y ∈ support u from hy))
  constructor
  · have hz : (fun x => u x * v x) = 0 := by
      funext x
      rcases eq_or_ne (u x) 0 with hx | hx
      · exact mul_eq_zero_of_left hx _
      · exact mul_eq_zero_of_right _ (h x hx).eq_of_nhds
    rw [pair, hz]
    exact integral_zero _ _
  · have hz : (fun x => u x * g.laplacian v x) = 0 := by
      funext x
      rcases eq_or_ne (u x) 0 with hx | hx
      · exact mul_eq_zero_of_left hx _
      · exact mul_eq_zero_of_right _ (laplacian_zero_of_germ g (h x hx))
    rw [pair, hz]
    exact integral_zero _ _

variable [BorelSpace M] [Fintype ι] {v w : ι → M → ℝ}

theorem diagonal_pair (hv : ∀ i, Smooth n (v i)) (hw : ∀ i, Smooth n (w i))
    (hd : ∀ i j, i ≠ j → pair g (v i) (w j) = 0) (a : ι → ℝ) :
    pair g (combine v a) (combine w a) = ∑ i, (a i)^2 * pair g (v i) (w i) := by
  classical
  rw [pair_combine g hv (smooth_combine hw a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_comm, pair_combine g hw (hv i), Finset.sum_eq_single i]
  · rw [pair_comm g (w i), sq, mul_assoc]
  · intro j _ hji
    rw [pair_comm, hd i j hji.symm, mul_zero]
  · simp

theorem trial_of_disjoint (hv : ∀ i, Smooth n (v i))
    (hd : Pairwise fun i j => Disjoint (support (v i)) (support (v j)))
    {m D L : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hL : 0 < L)
    (mass : ∀ i, m ≤ pair g (v i) (v i))
    (energy : ∀ i, (∫ x, g.gradNormSq (v i) x ∂g.volume) ≤ D / L) :
    Trial g v (D / m / L) := by
  have h i j (hne : i ≠ j) := off_diagonal g (hv i).continuous (hd hne (j := j))
  refine ⟨hv, fun a ha => ?_⟩
  rw [diagonal_pair g hv hv (fun i j hij => (h i j hij).1)]
  constructor
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have h0 j := hm.trans_le (mass j)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (h0 j).le)
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero hi) (h0 i)⟩
  · rw [laplacian_combine g hv,
      diagonal_pair g hv (fun i => g.contMDiff_laplacian (hv i)) (fun i j hij => (h i j hij).2),
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have he : -pair g (v i) (g.laplacian (v i)) ≤ D / L := by
      rw [pair, g.integral_mul_laplacian_self (hv i), neg_neg]
      exact energy i
    rw [← mul_neg, mul_left_comm (D / m / L)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact he.trans (calc
      D / L = D / m / L * m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mass i) (by positivity))

theorem upper_of_disjoint [Nonempty M] (hn : 0 < n)
    (hv : ∀ i, Smooth n (v i))
    (hd : Pairwise fun i j => Disjoint (support (v i)) (support (v j)))
    {m D L : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hL : 0 < L)
    (mass : ∀ i, m ≤ pair g (v i) (v i))
    (energy : ∀ i, (∫ x, g.gradNormSq (v i) x ∂g.volume) ≤ D / L)
    {k : ℕ} (hk : k < Fintype.card ι) : eigenvalue g k ≤ D / m / L :=
  (trial_of_disjoint g hv hd hm hD hL mass energy).eigenvalue_le hn hk

end SmallEigenvalues.Upper
