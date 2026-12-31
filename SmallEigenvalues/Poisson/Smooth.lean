module

public import SmallEigenvalues.Spectral.Pairing
public import SmallEigenvalues.Lower.KahlerGap
public import Mathlib.MeasureTheory.Integral.Average
import CalabiYau.Geometry.Kahler.Poisson.Solvability

/-!
# Smooth solutions of the projected Poisson equation

The positive complex Laplacian is the negative of the trace used
by `KahlerForm.laplacian`. We subtract the mean on the right, so that
the solution map is defined on all functions and kills constants.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Poisson

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : KahlerForm n M} {f h u v : M → ℝ} {L α A b : ℝ}

omit [ConnectedSpace M] in
theorem integrable (g : KahlerForm n M) (hf : Continuous f) : Integrable f g.volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem average_bound (g : KahlerForm n M) (hf : Continuous f) (hb : ∀ x, |f x| ≤ b) :
    |⨍ x, f x ∂g.volume| ≤ b := by
  obtain ⟨x, hx⟩ := exists_le_average (NeZero.ne _) (integrable g hf)
  obtain ⟨y, hy⟩ := exists_average_le (NeZero.ne _) (integrable g hf)
  exact abs_le.mpr ⟨(abs_le.mp (hb x)).1.trans hx, hy.trans (abs_le.mp (hb y)).2⟩

structure Strong (g : KahlerForm n M) (f u : M → ℝ) : Prop where
  smooth : Smooth n u
  zero : (∫ x, u x ∂g.volume) = 0
  equation : ∀ x, g.laplacian u x = (⨍ y, f y ∂g.volume) - f x

structure Weak (g : KahlerForm n M) (f u : M → ℝ) : Prop where
  continuous : Continuous u
  zero : (∫ x, u x ∂g.volume) = 0
  test : ∀ v, Smooth n v → (∫ x, u x * g.laplacian v x ∂g.volume) =
    (⨍ x, f x ∂g.volume) * (∫ x, v x ∂g.volume) - ∫ x, f x * v x ∂g.volume

theorem solve (g : KahlerForm n M) (hf : Smooth n f) : ∃ u, Strong g f u := by
  let a := ⨍ y, f y ∂g.volume
  have he : ∫ x, a - f x ∂g.volume = 0 := by
    rw [integral_sub (integrable_const _) (integrable g hf.continuous), integral_const,
      measure_smul_average, sub_self]
  obtain ⟨v, hv, h⟩ := CalabiYau.poissonSolvable_of_compact g (fun x => a - f x)
    (contMDiff_const.sub hf) he
  let b := ⨍ y, v y ∂g.volume
  refine ⟨fun x => v x + -b, hv.add contMDiff_const, ?_, fun x => ?_⟩
  · rw [integral_add (integrable g hv.continuous) (integrable_const _), integral_const, smul_neg,
      measure_smul_average, add_neg_cancel]
  · rw [KahlerForm.laplacian_add_const, h]

omit [ConnectedSpace M] in
theorem Strong.weak (hu : Strong g f u) (hf : Continuous f) : Weak g f u := by
  refine ⟨hu.smooth.continuous, hu.zero, fun v hv => ?_⟩
  have he := Spectral.green g hu.smooth hv
  unfold Spectral.pair at he
  rw [he]
  simp_rw [hu.equation, sub_mul]
  rw [integral_sub (f := fun x => (⨍ y, f y ∂g.volume) * v x) (g := fun x => f x * v x)
    (integrable g (continuous_const.mul hv.continuous))
    (integrable g (hf.mul hv.continuous)), integral_const_mul]

omit [ConnectedSpace M] in
theorem Strong.sub (hu : Strong g f u) (hv : Strong g h v) (hf : Continuous f)
    (hh : Continuous h) : Strong g (f - h) (u - v) := by
  refine ⟨hu.smooth.sub hv.smooth, ?_, ?_⟩
  · simp only [Pi.sub_apply, integral_sub (integrable g hu.smooth.continuous)
      (integrable g hv.smooth.continuous), hu.zero, hv.zero, sub_self]
  intro x
  rw [show u - v = u + (-1 : ℝ) • v by simp [sub_eq_add_neg],
    KahlerForm.laplacian_add hu.smooth (hv.smooth.smul _),
    KahlerForm.laplacian_smul hv.smooth, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hu.equation, hv.equation, average_sub (integrable g hf) (integrable g hh), Pi.sub_apply]
  ring

omit [ConnectedSpace M] in
theorem Weak.duality (hu : Weak g f u) (hv : Strong g h v) :
    (∫ x, u x * h x ∂g.volume) = ∫ x, f x * v x ∂g.volume := by
  have eq := hu.test v hv.smooth
  have hh : Continuous h := by
    have he : h = fun x => (⨍ y, h y ∂g.volume) - g.laplacian v x := by
      ext x; rw [hv.equation, sub_sub_cancel]
    rw [he]
    exact continuous_const.sub (KahlerForm.contMDiff_laplacian hv.smooth).continuous
  simp_rw [hv.equation, mul_sub] at eq
  rw [integral_sub (f := fun x => u x * (⨍ y, h y ∂g.volume)) (g := fun x => u x * h x)
    (integrable g (hu.continuous.mul continuous_const))
    (integrable g (hu.continuous.mul hh)), integral_mul_const, hu.zero, hv.zero,
    zero_mul, mul_zero, zero_sub, zero_sub, neg_inj] at eq
  exact eq

end SmallEigenvalues.Poisson
