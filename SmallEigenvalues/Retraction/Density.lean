module

public import SmallEigenvalues.Geometry.Affine
public import SmallEigenvalues.Retraction.Tangent

/-!
# Smooth volume and energy densities on affine planes

A point, a complex linear frame and a real covector determine the
integrands. The degrees in the covector are respectively zero and two.
Compactness gives Lipschitz estimates uniform up to a loss of rank.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace SmallEigenvalues.Retraction

open Fibre

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {φ : V → ℝ}

abbrev Arguments (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  (V × (Space n →L[ℂ] V)) × (Space n →L[ℝ] ℝ)

@[expose] def volumeDensity (φ : V → ℝ) (x : Arguments n V) :=
  2 ^ n * (ddbar (affineSlice φ x.1) 0).coeffMatrix.det.re

@[expose] def energyDensity (φ : V → ℝ) : Arguments n V → ℝ :=
  (fun p : Matrix (Fin n) (Fin n) ℂ × (Space n →L[ℝ] ℝ) => dirichlet p.1 p.2) ∘
    fun x => ((ddbar (affineSlice φ x.1) 0).coeffMatrix, x.2)

/-- Regularity in the chart and homogeneity in the last variable. -/
structure Density (d : ℕ) (W : Arguments n V → ℝ) : Prop where
  smooth : ∀ x : Arguments n V, x.1.1 ∈ ball (0 : V) 1 → ContDiffAt ℝ 1 W x
  scale : ∀ z L (a : ℝ), W (z, a • L) = a ^ d * W (z, L)

theorem volume_density (n : ℕ) (h : ∀ z ∈ ball (0 : V) 1, ContDiffAt ℝ ∞ φ z) :
    Density (n := n) 0 (volumeDensity φ) := by
  refine ⟨fun x hx => ?_, fun _ _ _ => by simp [volumeDensity]⟩
  have hs := smooth_tangent (k := 1) (u := x.1) ((h _ hx).of_le (by norm_num))
  exact contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp x
    ((smooth_det.of_le (by simp)).contDiffAt.comp x (hs.comp x contDiffAt_fst)))

theorem energy_density (n : ℕ) (h : ∀ z ∈ ball (0 : V) 1, ContDiffAt ℝ ∞ φ z) :
    Density (n := n) 2 (energyDensity φ) := by
  refine ⟨fun x hx => ?_, ?_⟩
  swap
  · intro z L a
    simp only [energyDensity, Function.comp_apply, dirichlet_smul]
  unfold energyDensity
  have hs := smooth_tangent (k := 1) (u := x.1) ((h _ hx).of_le (by norm_num))
  let T := fun y : Arguments n V => ((ddbar (affineSlice φ y.1) 0).coeffMatrix, y.2)
  have ht : ContDiffAt ℝ 1 T x := (hs.comp x contDiffAt_fst).prodMk contDiffAt_snd
  exact ((smooth_dirichlet (n := n)).of_le (m := 1) (by simp)).contDiffAt.comp x ht

variable [FiniteDimensional ℂ V] {d : ℕ} {W : Arguments n V → ℝ}

/-- Tangential frames and the rescaled covectors range in fixed compact
balls. Both a bound and a Lipschitz constant are needed for the Jacobian. -/
theorem Density.bounds (h : Density d W) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      let S := (closedBall (0 : V) (7/8) ×ˢ closedBall (0 : Space n →L[ℂ] V) B) ×ˢ
        closedBall (0 : Space n →L[ℝ] ℝ) B
      ∀ x ∈ S, |W x| ≤ C ∧ ∀ y ∈ S, |W x - W y| ≤ C * dist x y := by
  let S := (closedBall (0 : V) (7/8) ×ˢ closedBall (0 : Space n →L[ℂ] V) B) ×ˢ
    closedBall (0 : Space n →L[ℝ] ℝ) B
  have hc : IsCompact S := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  have hv : Convex ℝ S := ((convex_closedBall _ _).prod
    (convex_closedBall _ _)).prod (convex_closedBall _ _)
  have hs : ContDiffOn ℝ 1 W S := fun x hx =>
    (h.smooth x (closedBall_subset_ball (by norm_num : (7:ℝ)/8 < 1) hx.1.1)).contDiffWithinAt
  obtain ⟨C, hC⟩ := hs.exists_lipschitzOnWith (by simp) hv hc
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨max L (C + 1), lt_max_of_lt_right (by positivity), fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hL x hx).trans (le_max_left _ _)
  · rw [← Real.dist_eq]
    exact (hC.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
        dist_nonneg)

end SmallEigenvalues.Retraction
