module

public import SmallEigenvalues.PSH.Closed

/-!
# Testing the weak trace inequality with shifted Green potentials

A Green row is singular at its centre. Instead use an arbitrary smooth
nonnegative source ρ. Its normalized solution has the Green integral
representation, hence is bounded below by minus the shift times the
mass of ρ. Adding that constant makes a valid smooth test.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace PshLines
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.PSH

open Fibre

variable {n : ℕ} {z : Space n} {U : Set (Space n)} {f : Space n → ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℂ, Space n) ω M] {g : KahlerForm n M} {u ψ : M → ℝ} {B : ℝ}

local notation "χ" => chartAt (Space n)

open Spectral

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {K : M → M → ℝ} {R : ℝ} {ρ : M → ℝ}

theorem barrier (hK : ∀ x, Poisson.Row g g.volume x (K x)) (hr : ∀ x y, -R ≤ K x y)
    (hρ : Smooth n ρ) (hp : 0 ≤ ρ) (hψ : Poisson.Strong g ρ ψ) :
    0 ≤ fun x => ψ x + R * ∫ y, ρ y ∂g.volume := by
  intro x
  have h := integral_mono ((Poisson.integrable g hρ.continuous).const_mul (-R))
    (Poisson.mul_integrable (hK x).finite hρ.continuous)
    (fun y => mul_le_mul_of_nonneg_right (hr x y) (hp y))
  rw [integral_const_mul, (hK x).represents hψ hρ.continuous, neg_mul] at h
  exact neg_le_iff_add_nonneg.mp h

variable [ConnectedSpace M]

/-- The pointwise mean estimate for a bounded representative. -/
theorem LocalBounds.green (h : LocalBounds g u B) (hu : Integrable u g.volume)
    (ha : UpperSemicontinuous u) (hK : ∀ x, Poisson.Row g g.volume x (K x))
    (hr : ∀ x y, -R ≤ K x y) (x : M) :
    u x ≤ (⨍ y, u y ∂g.volume) + B * n * R * g.volume.real univ := by
  refine h.pointwise (tested_le hu ha ?_) x
  intro ρ hρ hp
  obtain ⟨ψ, hψ⟩ := Poisson.solve g hρ
  let a := R * ∫ y, ρ y ∂g.volume
  have hi : Smooth n (fun x => ψ x + a) := hψ.smooth.add contMDiff_const
  have hh := h.trace hu hi (barrier hK hr hρ hp hψ)
  rw [TraceLower, integral_add (Poisson.integrable g hψ.smooth.continuous) (integrable_const _),
    hψ.zero, zero_add, integral_const, smul_eq_mul, KahlerForm.laplacian_add_const, pair] at hh
  simp only [hψ.equation, mul_sub] at hh
  rw [integral_sub (hu.mul_const _) (Poisson.mul_integrable hu hρ.continuous),
    integral_mul_const, average_eq, smul_eq_mul] at hh
  rw [average_eq, smul_eq_mul]
  unfold a at hh
  linarith only [hh]

end SmallEigenvalues.PSH
