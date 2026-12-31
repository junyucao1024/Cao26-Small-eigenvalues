module

public import SmallEigenvalues.Retraction.Resolved
import Mathlib.Tactic

/-!
# A central patch of positive mass

A full-rank point is enough. Fix a compact ball of positive mass on
its central face, then use the retraction estimate before taking the
limit in the parameter.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold Classical

namespace SmallEigenvalues.Resolved

open Fibre Transport Upper.Flow

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {t : ℂ} {ε K : ℝ}
    (R : Resolved D Y) {A : Atlas R.model} {b b' x y : Y}

open ProductGraph

variable (P : Panel A) {u : Space n} {z : Ambient P.c.p P.c.q}
    (F : P.Motion ε t K)

open Retraction

local notation "dP" => R.dim P.c P.member
local notation "ι" => flat dP
local notation "Q" => transfer dP F

open MeasureTheory

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem positive_ball (hp : P.c.p = 0) (h : R.FullRank P.member P.i 0) {r : ℝ} (hr : 0 < r) :
    ∃ U : Set (Space n), IsCompact U ∧ (∀ ε, U ⊆ domain dP ε) ∧
      (∀ u ∈ U, ι u ∈ ball 0 (r/2)) ∧ 0 < ∫ u in U, R.faceDensity P (0, u) := by
  have h₀ := R.faceDensity_pos P hp h
  let c := R.faceDensity P (0, 0) / 2
  have hc : 0 < c := half_pos h₀
  have hφ : ContinuousAt (fun v => R.faceDensity P (0, v)) 0 :=
    (R.faceDensity_continuous P hp).comp (f := fun u => (0, u)) (by fun_prop)
  have hm (a : ℝ) (ha : 0 < a) : ∀ᶠ u in 𝓝 (0 : Space n), ι u ∈ ball 0 a :=
    (ι).continuous.continuousAt.eventually
      (isOpen_ball.eventually_mem (by rw [map_zero]; exact mem_ball_self ha))
  obtain ⟨δ, hδ, hv⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hm (3/4) (by norm_num)).and ((hm (r/2) (half_pos hr)).and
      (hφ.eventually (lt_mem_nhds (half_lt_self h₀)))))
  let U := closedBall (0 : Space n) δ
  have hu (ε : ℝ) : U ⊆ domain dP ε := by
    intro u hx
    exact ⟨ball_subset_closedBall (hv hx).1, fun i => by have := i.isLt; omega⟩
  have hi : ContinuousOn (fun v => R.faceDensity P (0, v)) U := by
    intro u hx
    dsimp only [faceDensity, facePotential]
    rw [R.zero_graph]
    apply ContinuousAt.continuousWithinAt
    exact jacobian_continuous ((central_smooth dP (fun z hz => R.potential_on_panel P hz)
      (hu 0 hx)).of_le (by simp))
  have hvol : 0 < volume.real U :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hδ).ne' measure_closedBall_lt_top.ne
  refine ⟨U, isCompact_closedBall _ _, hu, fun _ hx => (hv hx).2.1, ?_⟩
  apply lt_of_lt_of_le (mul_pos hvol hc)
  rw [← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae (integrableOn_const measure_closedBall_lt_top.ne)
    (hi.integrableOn_compact (isCompact_closedBall _ _))
    ((ae_restrict_mem measurableSet_closedBall).mono fun _ hx => (hv hx).2.2.le)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem transfer_ball (ht : t ≠ 0) (hu : u ∈ domain dP ε)
    {r : ℝ} (hε : 0 < ε) (h₁ : ε < r) (hx : ι u ∈ ball 0 (r/2)) :
    R.graph P t (Q u) ∈ ball 0 r := by
  rw [show R.graph P t (Q u) = F.send (ι u) from (R.transfer_germ P F ht hu).self_of_nhds]
  rw [mem_ball]
  linarith [F.shift_le hu hε.le, mem_ball.mp hx, dist_triangle (F.send (ι u)) (ι u) 0]

end SmallEigenvalues.Resolved
