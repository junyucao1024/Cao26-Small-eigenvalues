module

public import SmallEigenvalues.Green.Pairing
public import SmallEigenvalues.Green.Probes

/-!
# The Green kernel has no residual mass at the pole

Apply the formula with a possible point mass to the Laplacian of
the localized tests. Dominated convergence makes its integral term
vanish. The solution is a centered test, uniformly tending to zero,
while its Laplacian at the pole is fixed and positive.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {p a z : Space n} {r R T : ℝ} {x y : M} {u f : M → ℝ}
    {W : Set (Space n)}

    [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : KahlerForm n M} {U : Set M} {F : ℕ → M → ℝ}

variable {P : ℕ → M → ℝ} {k : M → ℝ}

theorem centered (g : KahlerForm n M) (hf : Smooth n f) :
    Poisson.Strong g (g.laplacian f) (fun z => (⨍ w, f w ∂g.volume) - f z) := by
  let c := ⨍ w, f w ∂g.volume
  refine ⟨contMDiff_const.sub hf, ?_, fun z => ?_⟩
  · rw [integral_sub (integrable_const _) (Poisson.integrable g hf.continuous),
      integral_const, measure_smul_average, sub_self]
  · have he : (fun z => c - f z) = fun z => ((-1 : ℝ) • f) z + c := by
      ext; simp [sub_eq_add_neg, add_comm]
    rw [he, KahlerForm.laplacian_add_const, KahlerForm.laplacian_smul hf, Pi.smul_apply,
      smul_eq_mul, neg_one_mul, average_eq _ (g.laplacian f), g.integral_laplacian hf,
      smul_zero, zero_sub]

namespace Kernel

variable (h : Kernel g x T P k)
include h

theorem laplace_test (hf : Smooth n f) :
    (∫ z, k z * g.laplacian f z ∂g.volume) - (∫ z, k z ∂g.volume) * g.laplacian f x =
      (⨍ w, f w ∂g.volume) - f x := by
  have hc := (KahlerForm.contMDiff_laplacian (ω₀ := g) hf).continuous
  exact h.defect hc ((centered g hf).weak hc)

theorem zero_mass [ConnectedSpace M] : (∫ z, k z ∂g.volume) = 0 := by
  obtain ⟨φ, a, B, ha, _, hp, he⟩ := probes g h.dim x
  let l := 𝓝[>] (0 : ℝ)
  have hi : Tendsto (fun r => ∫ z, k z * g.laplacian (φ r) z ∂g.volume) l (𝓝 0) := by
    have hz : ∀ᵐ z ∂g.volume, z ≠ x := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using volume_singleton g h.dim x
    rw [← integral_zero M ℝ (μ := g.volume)]
    apply tendsto_integral_filter_of_dominated_convergence (fun z => |k z| * B)
    · filter_upwards [hp] with r hr
      exact (Poisson.mul_integrable h.finite (KahlerForm.contMDiff_laplacian (ω₀ := g) hr.1).continuous).aestronglyMeasurable
    · filter_upwards [hp] with r hr
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hr.2.2 z).2 (abs_nonneg _)
    · exact h.finite.abs.mul_const B
    · filter_upwards [hz] with z hz'
      apply tendsto_const_nhds.congr'
      filter_upwards [he z hz'] with r hr
      rw [hr, mul_zero]
  have hj : Tendsto (fun r => (⨍ z, φ r z ∂g.volume) - φ r x) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have ht : Tendsto (fun r : ℝ => r ^ 2 * B + r ^ 2 * B) l (𝓝 (0 ^ 2 * B + 0 ^ 2 * B)) :=
      (show ContinuousAt (fun r : ℝ => r ^ 2 * B + r ^ 2 * B) 0 by fun_prop).continuousWithinAt
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at ht
    filter_upwards [hp, ht.eventually (gt_mem_nhds hε)] with r hr hr'
    rw [Real.dist_eq, sub_zero]
    exact (abs_sub _ _).trans_lt ((add_le_add
      (Poisson.average_bound g hr.1.continuous (fun z => (hr.2.2 z).1)) (hr.2.2 x).1).trans_lt hr')
  have heq : (0 : ℝ) - (∫ z, k z ∂g.volume) * a = 0 := by
    apply tendsto_nhds_unique (hi.sub (tendsto_const_nhds (x := (∫ z, k z ∂g.volume) * a)))
    refine hj.congr' ?_
    filter_upwards [hp] with r hr
    exact ((h.laplace_test hr.1).symm.trans (by rw [hr.2.1]))
  exact (mul_eq_zero.mp (sub_eq_zero.mp heq).symm).resolve_right ha.ne'

theorem represents [ConnectedSpace M] {v : M → ℝ} (hf : Continuous f) (hv : Poisson.Weak g f v) :
    (∫ z, k z * f z ∂g.volume) = v x := by
  simpa only [h.zero_mass, zero_mul, sub_zero] using h.defect hf hv

theorem row [ConnectedSpace M] : Poisson.Row g g.volume x k := by
  refine ⟨h.finite, h.zero_mass, fun v hv => ?_⟩
  simpa only [h.zero_mass, zero_mul, sub_zero] using h.laplace_test hv

end Kernel

end SmallEigenvalues.Green
