module

public import SmallEigenvalues.Upper.Moved
public import SmallEigenvalues.Upper.Flow.Reverse

/-!
# Fixed regions where the transported function is one

A regular point of the marked component has a neighbourhood where
the finitely many nontrivial factors are uniformly away from zero.
Choose an entire one-branch polydisc inside it. The reverse flow
then proves the assertion on a fixed open part of every nearby fibre.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology

namespace SmallEigenvalues.Upper

open Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {i : I} {x : X} {ν : ℕ}

/-- A regular point of the chosen component has no vanishing unmarked coordinate. -/
theorem Sheet.coord_nonzero (D : Sheet S i)
    (hx : ∀ j, x ∈ S.component j ↔ j = i) (ho : x ∈ D.patch.outer) (j : Fin D.P.p) :
    D.coord j x ≠ 0 := by
  obtain ⟨z, hz, he⟩ := D.patch.outer_subset ho
  change D.P.map z = x at he
  rw [← he, D.coord_apply j hz]
  intro hj
  have hm : x ∈ S.component (D.P.label (some j)) :=
    he ▸ (D.P.mem_component_iff _ (ball_subset_closedBall hz)).mpr hj
  have hn := D.P.label.injective (((hx _).mp hm).trans D.label.symm)
  cases hn

namespace Cover

variable (A : Cover S i)

theorem term_one (D : Sheet S i) (hx : ∀ j, x ∈ S.component j ↔ j = i) :
    ∀ᶠ p in 𝓝 ((0:ℝ), x), 0 < p.1 → p.1 < 1 →
      A.part D p.2 * D.factors p.1 p.2 = A.part D p.2 := by
  by_cases ho : x ∈ D.patch.outer
  · have hb : ∀ᶠ p in 𝓝 ((0:ℝ), x), ∀ j, √p.1 ≤ ‖D.coord j p.2‖ := by
      apply eventually_all.mpr
      intro j
      have hc : ContinuousAt (D.coord j) x :=
        (continuous_apply (some j)).continuousAt.comp
          (D.P.map.continuousAt_symm (D.patch.outer_target ho)).fst
      have hp := norm_pos_iff.mpr (D.coord_nonzero hx ho j)
      have hl : Real.sqrt 0 < ‖D.coord j x‖ := by rwa [Real.sqrt_zero]
      exact (continuousAt_fst.sqrt.eventually_lt
        ((hc.comp_of_eq continuousAt_snd rfl).norm) hl).mono fun _ h => le_of_lt h
    filter_upwards [hb] with p hp
    intro he he'
    rw [D.factors_one he he' hp, mul_one]
  filter_upwards [(continuous_snd.tendsto ((0:ℝ), x)).eventually
    (A.part_eventually_zero D ho)] with p hp
  intro _ _
  rw [hp, zero_mul]

theorem test_one (hx : ∀ j, x ∈ S.component j ↔ j = i) :
    ∃ U ∈ 𝓝 x, ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ε → ε < 1 → ∀ y ∈ U, A.test ε y = 1 := by
  have he : ∀ᶠ p in 𝓝 ((0:ℝ), x), 0 < p.1 → p.1 < 1 → A.test p.1 p.2 = 1 := by
    filter_upwards [(eventually_all_finset A.charts).mpr (fun D _ => A.term_one D hx),
      (continuous_snd.tendsto ((0:ℝ), x)).eventually
        (A.total_continuous.continuousAt.eventually (lt_mem_nhds (A.total_pos ((hx i).mpr rfl))))]
        with p hp ht
    intro hε h₁
    exact (Finset.sum_congr rfl fun D hd => hp D hd hε h₁).trans (A.sum_part ht)
  obtain ⟨V, hv, U, hu, h⟩ := mem_nhds_prod_iff.mp he
  exact ⟨U, hu, mem_of_superset hv fun ε hε hp h₁ y hy =>
    h (show (ε, y) ∈ V ×ˢ U from ⟨hε, hy⟩) hp h₁⟩

theorem regular_chart (hx : ∀ j, x ∈ S.component j ↔ j = i) (h : S.KahlerPotentials)
    (hν : 0 < ν) :
    ∃ P : S.Polydisc, P.map 0 = x ∧ P.Framed ∧ P.p = 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y : S.fibre s, y.val ∈ P.small →
        A.trial h (radius ν s) s y = 1 := by
  obtain ⟨U, hu, he⟩ := A.test_one hx
  have hx0 := S.vertical i ((hx i).mpr rfl)
  obtain ⟨V, hv, hxv⟩ := S.covered _ hx0
  obtain ⟨P, hp, hm⟩ := S.exists_polydisc hx0 (inter_mem (V.isOpen.mem_nhds hxv) hu)
  have hl : P.labels = {i} := by
    ext j
    rw [P.mem_labels_iff, hp, hx, Finset.mem_singleton]
  have hz : P.p = 0 := by
    simpa [Family.Polydisc.labels] using congrArg Finset.card hl
  refine ⟨P, hp, ⟨V, hv, fun _ hy => (hm hy).1⟩, hz, ?_⟩
  filter_upwards [regular_preimage h P hz hν, eventually_radius hν, (radius_tendsto hν).eventually he]
    with s hs hr hh
  intro y hy
  obtain ⟨w, ⟨_, z, hz', rfl⟩, hw⟩ := hs _ ⟨hy, y.property⟩
  rw [trial, hw.push_eq]
  exact hh hr.2.1 hr.2.2 _ (hm hz').2

theorem regular_neighbourhood (hx : ∀ j, x ∈ S.component j ↔ j = i) (h : S.KahlerPotentials)
    (hν : 0 < ν) :
    ∃ U ∈ 𝓝 x, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y : S.fibre s, y.val ∈ U →
      A.trial h (radius ν s) s y = 1 := by
  obtain ⟨P, rfl, _, _, he⟩ := A.regular_chart hx h hν
  exact ⟨P.small, P.isOpen_small.mem_nhds P.mem_small, he⟩

end Cover
end SmallEigenvalues.Upper
