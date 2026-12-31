module

public import SmallEigenvalues.Applications.Trace
public import SmallEigenvalues.Spectral.Positive

/-!
# Optimal Poincaré constant on a single compact Kähler manifold

The constant in front of the variance is the first positive
frequency. Subtraction of the average projects off the zeroth
eigenspace. Equality is attained by any first eigenfunction.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Spectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : KahlerForm n M} {f h u v : M → ℝ} {L α A b : ℝ}

open Poisson

theorem variance (g : KahlerForm n M) (hn : 0 < n) (hu : Smooth n u) :
    eigenvalue g 1 * (∫ x, (u x - ⨍ y, u y ∂g.volume) ^ 2 ∂g.volume) ≤
      -(∫ x, u x * g.laplacian u x ∂g.volume) := by
  obtain ⟨B⟩ := exists_eigenbasis g hn
  obtain ⟨c, _, hc⟩ := B.constant_of_zero B.value_zero
  let a := ⨍ y, u y ∂g.volume
  let v := fun x => u x + -a
  have hv : Smooth n v := hu.add (show Smooth n (fun _ : M => -a) from contMDiff_const)
  have hz : (∫ x, v x ∂g.volume) = 0 := by
    unfold v
    rw [integral_add (integrable g hu.continuous) (integrable_const _), integral_const, smul_neg,
      measure_smul_average, add_neg_cancel]
  have he : ∀ i < 1, pair g v (B.vec i) = 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp only [pair, hc, integral_mul_const, hz, zero_mul]
  have h := B.le_of_orthogonal hv he
  have hp : pair g v (g.laplacian v) = ∫ x, u x * g.laplacian u x ∂g.volume := by
    have hl : g.laplacian v = g.laplacian u := KahlerForm.laplacian_add_const (-a)
    rw [hl, pair]
    have ih := integrable g (KahlerForm.contMDiff_laplacian (ω₀ := g) hu).continuous
    simp_rw [v, add_mul]
    rw [integral_add (integrable g (f := fun x => u x * g.laplacian u x)
      (hu.continuous.mul (KahlerForm.contMDiff_laplacian hu).continuous))
      (ih.const_mul _), integral_const_mul, g.integral_laplacian hu, mul_zero, add_zero]
  rw [hp, B.value_eq] at h
  simp only [sq, sub_eq_add_neg]
  exact h

theorem attained (g : KahlerForm n M) (hn : 0 < n) :
    ∃ u, Smooth n u ∧ 0 < (∫ x, (u x - ⨍ y, u y ∂g.volume) ^ 2 ∂g.volume) ∧
      -(∫ x, u x * g.laplacian u x ∂g.volume) =
        eigenvalue g 1 * (∫ x, (u x - ⨍ y, u y ∂g.volume) ^ 2 ∂g.volume) := by
  obtain ⟨hp, u, hu⟩ := positive_eigenfunction g hn (k := 1) one_pos
  obtain ⟨x, hx⟩ := hu.2.1
  refine ⟨u, hu.1, ?_⟩
  simp only [average_eq, hu.mean_zero hp.ne', smul_zero, sub_zero]
  constructor
  · have h := hu.1.continuous.pow 2
    exact integral_pos_of_integrable_nonneg_ne_zero h (integrable g h)
      (fun y => sq_nonneg _) (show u x ^ 2 ≠ 0 from pow_ne_zero _ hx)
  · simp_rw [hu.2.2, mul_left_comm (u _) (-eigenvalue g 1), integral_const_mul]
    simp only [sq, neg_mul, neg_neg]

end SmallEigenvalues.Spectral
