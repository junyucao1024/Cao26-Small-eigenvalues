module

public import SmallEigenvalues.Lower.Eigenfunction
public import SmallEigenvalues.Spectral.Regularity
import CalabiYau.Geometry.Kahler.Riemannian.Volume

/-!
# Smooth pairings and symmetry on the Kähler volume

All spectral comparisons below use the same volume as the exponential
moment. Symmetry follows from the variational real Laplacian, cancelling
the common factor of two in the complex convention.
-/

public section
noncomputable section

open MeasureTheory CalabiYau CalabiYau.Analysis.Laplacian
open scoped Manifold ContDiff InnerProductSpace

namespace SmallEigenvalues.Spectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]
    (g : KahlerForm n M)

section Measure

variable [MeasurableSpace M]

@[expose] def pair (u v : M → ℝ) : ℝ := ∫ x, u x * v x ∂g.volume

theorem pair_comm (u v : M → ℝ) : pair g u v = pair g v u := by
  simp only [pair, mul_comm]

@[simp] theorem pair_zero_left (v : M → ℝ) : pair g 0 v = 0 := by simp [pair]

@[simp] theorem pair_zero_right (u : M → ℝ) : pair g u 0 = 0 := by simp [pair]

theorem pair_smul_left (a : ℝ) (u v : M → ℝ) :
    pair g (a • u) v = a * pair g u v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem pair_smul_right (a : ℝ) (u v : M → ℝ) :
    pair g u (a • v) = a * pair g u v := by
  rw [pair_comm, pair_smul_left, pair_comm g v]

variable [BorelSpace M] {u v w : M → ℝ}

theorem pair_add_left (hu : Smooth n u) (hv : Smooth n v) (hw : Smooth n w) :
    pair g (u + v) w = pair g u w + pair g v w := by
  have h (f : M → ℝ) (hf : Smooth n f) :
      Integrable (fun x => f x * w x) g.volume :=
    (hf.continuous.mul hw.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [pair, Pi.add_apply, add_mul, integral_add (h _ hu) (h _ hv)]

end Measure

variable [MeasurableSpace M] [BorelSpace M]


theorem inner_eq_pair (u v : SmoothScalar g.toRiemannianMetric) :
    ⟪smoothToLp g.toRiemannianMetric u, smoothToLp g.toRiemannianMetric v⟫_ℝ =
      pair g u.toFun v.toFun := by
  cases BorelSpace.measurable_eq (α := M)
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  rw [L2.inner_def, pair, g.volume_eq_riemannianVolumeMeasure]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp u.memLp_two, MemLp.coeFn_toLp v.memLp_two] with x hx hy
  change ⟪u.memLp_two.toLp u.toFun x, v.memLp_two.toLp v.toFun x⟫_ℝ = _
  rw [hx, hy, Real.inner_apply, mul_comm]

private theorem symmetry (u v : SmoothScalar g.toRiemannianMetric) :
    pair g u.toFun v.laplacian.toFun = pair g u.laplacian.toFun v.toFun := by
  let d (f : SmoothScalar g.toRiemannianMetric) : laplacianDomain g.toRiemannianMetric :=
    ⟨smoothToH1Compl g.toRiemannianMetric f, smoothToH1Compl_mem_laplacianDomain f⟩
  have h := laplacianOp_symmetric g.toRiemannianMetric (d u) (d v)
  dsimp only [d] at h
  rw [h1ComplToLp_smoothToH1Compl, h1ComplToLp_smoothToH1Compl,
    laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian,
    laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian] at h
  exact (inner_eq_pair g u v.laplacian).symm.trans (h.trans (inner_eq_pair g u.laplacian v))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem laplace_real (u : SmoothScalar g.toRiemannianMetric) :
    u.laplacian.toFun = (2 : ℝ) • g.laplacian u.toFun := by
  funext x
  exact g.riemannian_laplacian_eq_two_mul_laplacian _ u.smooth x

theorem green {u v : M → ℝ}
    (hu : Smooth n u) (hv : Smooth n v) :
    pair g u (g.laplacian v) = pair g (g.laplacian u) v := by
  have h := symmetry g ⟨u, hu⟩ ⟨v, hv⟩
  rw [laplace_real, laplace_real, pair_smul_left, pair_smul_right] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h

end SmallEigenvalues.Spectral
