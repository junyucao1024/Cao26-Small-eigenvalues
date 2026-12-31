module

public import SmallEigenvalues.Heat.Low
public import SmallEigenvalues.Upper.Disjoint
public import SmallEigenvalues.Spectral.MinMax

/-!
# One more eigenfunction than local averages

A vector in the kernel of the N tests on the first N+1 modes can be
normalized in coefficient space, by orthonormality. The Rayleigh bound
and the uniform Moser estimate then apply to the whole combination.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Spectral

variable {n N : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Space n) Y]
    [IsManifold 𝓘(ℂ, Space n) ω Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {g : KahlerForm n Y}

private theorem coefficients (v : Fin (N+1) → Fin N → ℝ) :
    ∃ a : Fin (N+1) → ℝ, (∑ i, (a i)^2) = 1 ∧
      ∀ j, (∑ i, a i * v i j) = 0 := by
  have h : ¬ LinearIndependent ℝ v := by
    intro e
    simpa using e.fintype_card_le_finrank
  obtain ⟨b, hb, k, hk⟩ := Fintype.not_linearIndependent_iff.mp h
  let S := ∑ i, (b i)^2
  have hs : 0 < S := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
  refine ⟨fun i => b i / Real.sqrt S, ?_, fun j => ?_⟩
  · simp only [div_pow, Real.sq_sqrt hs.le, ← Finset.sum_div]
    exact div_self hs.ne'
  · have hj : (∑ i, b i * v i j) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hb j
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hj, zero_div]

theorem modes {H : ℝ}
    (B : Eigenbasis g) (hb : Heat.Bounded B (N+1) H)
    (q : Fin N → Space n → Y) :
    ∃ u : Y → ℝ, Smooth n u ∧ (∫ x, u x ^ 2 ∂g.volume) = 1 ∧
      (∫ x, g.gradNormSq u x ∂g.volume) ≤ B.value N ∧
      (∀ x, |u x| ≤ (N+1 : ℝ) * H) ∧
      ∀ j, ContinuousOn (q j) (closedBall 0 2) →
        (⨍ z in ball (0 : Space n) 1, u (q j z)) = 0 := by
  let v := fun i : Fin (N+1) => B.vec i.val
  have hv (i) : Smooth n (v i) := B.smooth _
  obtain ⟨a, ha, hz⟩ := coefficients (N := N)
    (fun i j => ∫ z in ball (0 : Space n) 1, v i (q j z))
  let u := combine v a
  have hs : Smooth n u := smooth_combine hv _
  have ht : pair g u u = 1 := by
    have ho (i j) (h : i ≠ j) : pair g (v i) (v j) = 0 := by
      simp [v, B.orth, Fin.val_inj, h]
    rw [show pair g u u = _ from Upper.diagonal_pair g hv hv ho a]
    simpa only [v, B.orth, ite_true, mul_one] using ha
  have hn : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine ⟨u, hs, by simpa only [sq, pair] using ht, ?_, ?_, ?_⟩
  · have he : -pair g u (g.laplacian u) ≤ B.value N * pair g u u :=
      ((B.first_trial N).bound a hn).2
    rwa [ht, mul_one, pair, g.integral_mul_laplacian_self hs, neg_neg] at he
  · intro x
    rw [show u x = _ from combine_apply v a x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h (i : Fin (N+1)) : |a i| ≤ 1 := by
      have hl := (Finset.single_le_sum (f := fun i => (a i)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans_eq ha
      nlinarith [sq_abs (a i)]
    calc
      _ ≤ ∑ _i : Fin (N+1), H := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact (mul_le_mul (h i) (hb _ i.isLt x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by simp
  · intro j hj
    have hi (i : Fin (N+1)) :
        IntegrableOn (fun z => a i * v i (q j z)) (ball (0 : Space n) 1) volume := by
      have hc : ContinuousOn (v i ∘ q j) (closedBall 0 2) := (hv i).continuous.comp_continuousOn hj
      exact (((hc.const_mul _).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
    rw [setAverage_eq]
    simp only [u, combine_apply, integral_finsetSum _ (fun i _ => hi i), integral_const_mul,
      hz j, smul_zero]

end SmallEigenvalues.Gap
