module

public import SmallEigenvalues.Upper.Central.Partition

/-!
# One integrable majorant for all charts in the partition

A factor belonging to another adapted chart is either nonzero near the
point in question, or is a coordinate of the same labelled branch times
a holomorphic unit. This gives a single sum of radial majorants in the
coordinates used to integrate the energy.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper

variable {p q : ℕ} {ε : ℝ}

/-- The first term covers transitions to nonvanishing factors. -/
@[expose] def barrier (ε : ℝ) (z : Ambient p q) : ℝ :=
  majorant ε 1 + ∑ j, majorant ε (z.1 (some j))

theorem barrier_const (hε : 0 < ε) (h₁ : ε < 1) (z : Ambient p q) :
    majorant ε 1 ≤ barrier ε z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (majorant_pos hε h₁ _).le)

theorem barrier_pos (hε : 0 < ε) (h₁ : ε < 1) (z : Ambient p q) : 0 < barrier ε z :=
  (majorant_pos hε h₁ _).trans_le (barrier_const hε h₁ z)

theorem barrier_branch (hε : 0 < ε) (h₁ : ε < 1) (z : Ambient p q) (j : Fin p) :
    majorant ε (z.1 (some j)) ≤ barrier ε z :=
  (Finset.single_le_sum (f := fun k => majorant ε (z.1 (some k)))
    (fun _ _ => (majorant_pos hε h₁ _).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (majorant_pos hε h₁ _).le)

theorem majorant_compare (hε : 0 < ε) (h₁ : ε < 1) {C : ℝ} (hC : 1 ≤ C) {u v : ℂ}
    (h : ‖u‖ ≤ C * ‖v‖) : majorant ε v ≤ C * majorant ε u := by
  have hL := neg_pos.mpr (Real.log_neg hε h₁)
  have h' : max ε ‖u‖ ≤ C * max ε ‖v‖ :=
    max_le ((le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) hC))
      (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hC)))
  rw [majorant, majorant, ← mul_div_assoc, mul_one, div_le_div_iff₀
    (mul_pos hL (lt_max_of_lt_left hε)) (mul_pos hL (lt_max_of_lt_left hε)),
    one_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left h' hL.le

theorem compare_nonzero {g : Ambient p q → ℂ} {z : Ambient p q}
    (hg : ContinuousAt g z) (hn : g z ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      majorant ε (g w) ≤ C * barrier ε w := by
  let r := ‖g z‖ / 2
  have hp := norm_pos_iff.mpr hn
  have hr : 0 < r := half_pos hp
  let C := max 1 r⁻¹
  have hC : 0 < C := lt_max_of_lt_left zero_lt_one
  refine ⟨C, hC, ?_⟩
  filter_upwards [hg.norm.eventually (lt_mem_nhds (half_lt_self hp))] with w hw
  intro ε hε h₁
  apply le_trans _ (mul_le_mul_of_nonneg_left (barrier_const hε h₁ w) hC.le)
  apply majorant_compare hε h₁ (le_max_left _ _)
  rw [norm_one]
  exact (inv_mul_cancel₀ hr.ne').symm.le.trans
    (mul_le_mul (le_max_right _ _) (le_of_lt hw) hr.le hC.le)

theorem compare_factor {f g : Ambient p q → ℂ} {z : Ambient p q}
    (k : Fin p) (hu : ContinuousAt g z)
    (he : ∀ᶠ w in 𝓝 z, w.1 (some k) = f w * g w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      majorant ε (f w) ≤ C * barrier ε w := by
  let C := ‖g z‖ + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  filter_upwards [he, hu.norm.eventually (gt_mem_nhds
    (show ‖g z‖ < C by unfold C; linarith))] with w hw hw'
  intro ε hε h₁
  apply le_trans _ (mul_le_mul_of_nonneg_left (barrier_branch hε h₁ w k) (zero_le_one.trans hC))
  apply majorant_compare hε h₁ hC
  rw [hw, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hw') (norm_nonneg _)

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} {i : I}

namespace Sheet

variable (D : Sheet S i) {Q : Sheet S i} {z : Ambient Q.P.p Q.P.q}

/-- A common zero identifies a branch of Q different from the marked one. -/
theorem coord_factor (hz : z ∈ ball 0 1) (hx : Q.P.map z ∈ D.patch.outer)
    (j : Fin D.P.p) (hj : D.coord j (Q.P.map z) = 0) :
    ∃ k : Fin Q.P.p, ∃ u : Ambient D.P.p D.P.q → ℂ,
      ContinuousAt (u ∘ D.P.map.symm ∘ Q.P.map) z ∧
      ∀ᶠ w in 𝓝 z, w.1 (some k) = D.coord j (Q.P.map w) * u (D.P.map.symm (Q.P.map w)) := by
  obtain ⟨v, hv, he⟩ := D.patch.outer_subset hx
  change D.P.map v = Q.P.map z at he
  rw [← he, D.coord_apply j hv] at hj
  have hm : Q.P.map z ∈ S.component (D.P.label (some j)) := by
    rw [← he]
    exact (D.P.mem_component_iff _ (ball_subset_closedBall hv)).mpr hj
  obtain ⟨k, hk, _⟩ := (Q.P.branches z (ball_subset_closedBall hz) _).mp hm
  cases k with
  | none =>
    have heq := D.label.trans (Q.label.symm.trans hk)
    cases D.P.label.injective heq
  | some k =>
    obtain ⟨u, hu, _, heq⟩ := Family.Polydisc.transition_unit hv hz he hk.symm
    have ht := Family.Polydisc.transition_tendsto hz hv he.symm
    refine ⟨k, u, ?_, ?_⟩
    · exact (hu.continuousAt.comp_of_eq (Family.Polydisc.analyticAt_transition hz hv he.symm).continuousAt
        (Q.P.transition_eq D.P hz hv he))
    filter_upwards [ht.eventually heq, Family.Polydisc.transition_inverse hz hv he.symm,
      isOpen_ball.eventually_mem hz] with w hw hw' hw''
    simp only [Function.comp_apply, hw', Q.P.map.left_inv (Q.P.source (ball_subset_closedBall hw''))]
      at hw
    exact hw

theorem coord_bound (hz : z ∈ ball 0 1) (hx : Q.P.map z ∈ D.patch.outer)
    (j : Fin D.P.p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      majorant ε (D.coord j (Q.P.map w)) ≤ C * barrier ε w := by
  by_cases hj : D.coord j (Q.P.map z) = 0
  · obtain ⟨k, u, hu, he⟩ := D.coord_factor hz hx j hj
    exact compare_factor (f := D.coord j ∘ Q.P.map) k hu he
  exact compare_nonzero (D.coord_smooth hz hx j).continuousAt hj

end Sheet
end SmallEigenvalues.Upper
