module

public import SmallEigenvalues.Heat.Nash

/-!
# The heat equation on finite spectral projections

Truncation is only in the initial datum. Each projection evolves by
the exact heat equation. This allows the Cheng–Li argument to use
smooth test functions without interchanging a differentiated series
and an integral at time zero.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {N m k : ℕ} {B : Eigenbasis g} {S c γ U t : ℝ} {x y : M}

@[expose] def coeff (B : Eigenbasis g) (f : M → ℝ) (t : ℝ) (i : ℕ) :=
  exp (-B.value i * t) * pair g f (B.vec i)

@[expose] def evolve (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) :=
  ∑ i ∈ Finset.range m, coeff B f t i • B.vec i

omit [BorelSpace M] in
theorem evolve_apply (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) (x : M) :
    evolve B m f t x = ∑ i ∈ Finset.range m, coeff B f t i * B.vec i x := by
  simp [evolve, Finset.sum_apply]

omit [BorelSpace M] in
theorem evolve_smooth (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) :
    Smooth n (evolve B m f t) :=
  smooth_sum _ fun i => (B.smooth i).smul _

omit [BorelSpace M] in
theorem evolve_lap (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) :
    g.laplacian (evolve B m f t) =
      ∑ i ∈ Finset.range m, (-B.value i * coeff B f t i) • B.vec i := by
  rw [evolve, laplacian_sum g _ (fun i => (B.smooth i).smul (coeff B f t i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g.laplacian_smul (B.smooth _), B.equation, smul_smul, mul_comm]

omit [BorelSpace M] in
theorem coeff_deriv (B : Eigenbasis g) (f : M → ℝ) (t : ℝ) (i : ℕ) :
    HasDerivAt (fun r => coeff B f r i) (-B.value i * coeff B f t i) t := by
  unfold coeff
  convert (((hasDerivAt_id' t).const_mul (-B.value i)).exp.mul_const
    (pair g f (B.vec i))) using 1
  ring

omit [BorelSpace M] in
theorem heat_equation (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) (x : M) :
    HasDerivAt (fun r => evolve B m f r x) (g.laplacian (evolve B m f t) x) t := by
  simp only [evolve_lap, evolve_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (coeff_deriv B f t i).mul_const (B.vec i x)

omit [BorelSpace M] in
theorem evolve_continuous (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) :
    Continuous (fun z : ℝ × M => evolve B m f z.1 z.2) := by
  simp only [evolve_apply]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ((B.smooth i).continuous.comp
    continuous_snd)
  exact (show Continuous (fun t => coeff B f t i) from
    continuous_iff_continuousAt.mpr fun t => (coeff_deriv B f t i).continuousAt).comp continuous_fst

omit [BorelSpace M] in
theorem lap_continuous (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) :
    Continuous (fun z : ℝ × M => g.laplacian (evolve B m f z.1) z.2) := by
  simp only [evolve_lap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun i _ => Continuous.mul (continuous_const.mul ?_)
    ((B.smooth i).continuous.comp continuous_snd)
  exact (show Continuous (fun t => coeff B f t i) from
    continuous_iff_continuousAt.mpr fun t => (coeff_deriv B f t i).continuousAt).comp continuous_fst

theorem evolve_pair (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) (hu : Smooth n u) :
    pair g (evolve B m f t) u =
      ∑ i ∈ Finset.range m, coeff B f t i * pair g (B.vec i) u := by
  rw [evolve, pair_sum g _ (fun i => (B.smooth i).smul (coeff B f t i)) hu]
  simp_rw [pair_smul_left]

theorem evolve_mode (B : Eigenbasis g) (f : M → ℝ) (t : ℝ) (hk : k < m) :
    pair g (evolve B m f t) (B.vec k) = coeff B f t k := by
  rw [evolve_pair B m f t (B.smooth k)]
  simp [B.orth, Finset.mem_range.mpr hk]

theorem evolve_sq (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) :
    pair g (evolve B m f t) (evolve B m f t) =
      ∑ i ∈ Finset.range m, coeff B f t i ^ 2 := by
  rw [evolve_pair B m f t (evolve_smooth B m f t)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Spectral.pair_comm, evolve_mode B f t (Finset.mem_range.mp hi), sq]

@[expose] def dissipation (g : KahlerForm n M) (u : M → ℝ) :=
  ∫ x, g.gradNormSq u x ∂g.volume

omit [BorelSpace M] in
theorem dissipation_nonneg (g : KahlerForm n M) (u : M → ℝ) : 0 ≤ dissipation g u :=
  integral_nonneg (g.gradNormSq_nonneg _)

theorem evolve_deriv (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (t : ℝ) :
    HasDerivAt (fun r => pair g (evolve B m f r) (evolve B m f r))
      (-2 * dissipation g (evolve B m f t)) t := by
  have hh := evolve_smooth B m f t
  have he : pair g (g.laplacian (evolve B m f t)) (evolve B m f t) =
      -dissipation g (evolve B m f t) := by
    rw [Spectral.pair_comm]
    exact g.integral_mul_laplacian_self hh
  rw [evolve_lap, pair_sum g _
    (fun i => (B.smooth i).smul (-B.value i * coeff B f t i)) hh] at he
  rw [neg_mul, ← mul_neg, ← he, Finset.mul_sum]
  simp only [evolve_sq]
  refine HasDerivAt.fun_sum fun i hi => ?_
  rw [pair_smul_left, Spectral.pair_comm, evolve_mode B f t (Finset.mem_range.mp hi)]
  convert (coeff_deriv B f t i).pow 2 using 1
  norm_num
  ring

end SmallEigenvalues.Heat
