module

public import SmallEigenvalues.Gap.Slice
public import SmallEigenvalues.Gap.Coercive

/-!
# Uniform ellipticity on a fixed ordinary patch
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

namespace Patch

variable (P : Patch D m)

variable [IsManifold 𝓘(ℂ, E) ω X]

open ContinuousAlternatingMap UniformSkoda.TestFunction

@[expose] def cylinder := closedBall (0 : ℂ) P.r ×ˢ closedBall (0 : Space n) 2

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem compact : IsCompact P.cylinder :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem inside : P.cylinder ⊆ P.B.box.tube P.V := fun _ h => P.tube _ h.1 _ h.2

theorem positive {w : ℂ × Space n} (hw : w ∈ P.cylinder) :
    (ddbar (P.B.box.potential P.V w.1) w.2).IsPositive := by
  have h := P.inside hw
  have hz : w.2 ∈ P.B.box.domain w.1 := h.1
  have ha := P.B.box.analytic_point hz
  have hc := P.B.box.analytic_coord (P.B.box.point_mem hz)
  have he : P.B.box.coord ∘ P.B.box.point w.1 =ᶠ[𝓝 w.2] id := by
    filter_upwards [(P.B.box.isOpen_domain w.1).eventually_mem hz] with v hv
    exact congrArg Prod.snd (P.B.box.coordinate hv)
  have hs := (D.kahler.smooth_pull ha P.frame h.2).of_le (m := 2) (by simp)
  refine ⟨isOneOne_ddbar hs, fun v hn => ?_⟩
  rw [Box.potential, ddbar_eval hs]
  exact half_pos (D.kahler.positive_pull ha hc he P.frame h.2 hn)

theorem density_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ w ∈ P.cylinder,
      a ≤ P.B.box.density P.V w ∧ P.B.box.density P.V w ≤ b := by
  have h : P.cylinder.Nonempty :=
    ⟨(0, 0), mem_closedBall_self P.pos.le, mem_closedBall_self (by norm_num)⟩
  have hc : ContinuousOn (P.B.box.density P.V) P.cylinder :=
    fun _ hw => (P.B.box.density_continuous D.kahler P.frame (P.inside hw)).continuousWithinAt
  obtain ⟨x, hx, hl⟩ := P.compact.exists_isMinOn h hc
  obtain ⟨y, hy, hu⟩ := P.compact.exists_isMaxOn h hc
  exact ⟨_, _, P.B.box.density_pos D.kahler P.frame (P.inside hx),
    P.B.box.density_pos D.kahler P.frame (P.inside hy), fun _ hw => ⟨hl hw, hu hw⟩⟩

theorem energy_bound : ∃ C : ℝ, 0 < C ∧ ∀ w ∈ P.cylinder, ∀ L : Space n →L[ℝ] ℝ,
    ‖L‖ ^ 2 ≤ C * dirichlet (P.B.box.matrix P.V w) L := by
  have hc := P.compact.image_of_continuousOn
    ((P.B.box.continuous_matrix D.kahler P.frame).mono P.inside)
  have hp : ∀ A ∈ P.B.box.matrix P.V '' P.cylinder,
      ∃ α : Space n [⋀^Fin 2]→L[ℝ] ℝ, α.IsPositive ∧ α.coeffMatrix = A := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, P.positive hw, rfl⟩
  obtain ⟨C, hC, hb⟩ := elliptic hc hp
  exact ⟨C, hC, fun w hw => hb _ (mem_image_of_mem _ hw)⟩

end Patch

end SmallEigenvalues.Gap
