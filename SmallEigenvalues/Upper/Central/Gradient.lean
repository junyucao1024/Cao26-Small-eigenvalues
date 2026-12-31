module

public import SmallEigenvalues.Upper.Central.Variation

/-!
# Uniform gradient estimate on a marked SNC component

Apply the common partition estimate using the transition units for
all unmarked branch coordinates.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {i : I} {Q : Sheet S i} {z : Ambient Q.P.p Q.P.q}

theorem Sheet.factors_bound (D : Sheet S i) (hz : z ∈ ball 0 1)
    (hx : Q.P.map z ∈ D.patch.outer) :
    DeviationNear z (fun ε => D.factors ε ∘ Q.P.map) :=
  product_deviation Finset.univ (fun j => D.coord j ∘ Q.P.map)
    (D.coord_smooth hz hx) (fun j _ => D.coord_bound hz hx j)

namespace Cover

variable (A : Cover S i)

theorem local_gradient (hz : z ∈ ball 0 1) (hx : Q.P.map z ∈ S.component i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖fderiv ℝ (A.test ε ∘ Q.P.map) w‖ ≤ C * barrier ε w := by
  have hp : ∀ᶠ w in 𝓝 z, 0 < A.total (Q.P.map w) :=
    (A.total_continuous.continuousAt.comp
      (Q.P.map.continuousAt (Q.P.source (ball_subset_closedBall hz)))).eventually
        (lt_mem_nhds (A.total_pos hx))
  apply gradient_of_partition A.charts (fun D => A.part D ∘ Q.P.map)
    (fun D ε => D.factors ε ∘ Q.P.map) (hp.mono fun _ hy => A.sum_part hy)
  intro D
  by_cases ho : Q.P.map z ∈ D.patch.outer
  · exact Or.inr ⟨A.part_smooth D hz hx, Sheet.factors_bound (Q := Q) D hz ho⟩
  exact Or.inl ((Q.P.map.continuousAt (Q.P.source (ball_subset_closedBall hz))).eventually
    (A.part_eventually_zero D ho))

/-- The estimate holds on the full closed three-quarter chart on
the marked component, including the intersection with other branches. -/
theorem gradient (Q : Sheet S i) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Q.central 0, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖fderiv ℝ (A.test ε ∘ Q.P.map) z‖ ≤ C * barrier ε z := by
  exact compact_gradient (Q.central_compact 0) (fun ε => A.test ε ∘ Q.P.map)
    fun _ hz => A.local_gradient (Flow.region_mem hz.1) (Q.central_mem hz)

end Cover
end SmallEigenvalues.Upper
