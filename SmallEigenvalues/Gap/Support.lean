module

public import SmallEigenvalues.Gap.Sequence
public import SmallEigenvalues.Regular.Propagation

/-!
# The possible support of concentration

No subsequence of measures needs to be chosen. A point belongs to K
when no fixed neighbourhood has mass tending to zero. Its intersection
with any compact neighbourhood has uniformly non-negligible mass in
open neighbourhoods.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace Sequence

variable (L : Sequence D m)

@[expose] def K := {x | ¬ L.Away x}

theorem closed : IsClosed L.K := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hu, hs⟩ := not_not.mp hx
  filter_upwards [eventually_mem_nhds_iff.mpr hu] with y hy
  exact fun h => h ⟨U, hy, hs⟩

theorem central (hm : 0 < m) (hx : x ∈ L.K) : D.π x = 0 := by
  by_contra he
  obtain ⟨U, V, hu, hv, hx', h₀, hd⟩ := t2_separation he
  refine hx ⟨D.π ⁻¹' U, D.continuous.continuousAt.preimage_mem_nhds (hu.mem_nhds hx'),
    vanishes_empty.mono ?_⟩
  have h := L.zero.pow m
  rw [zero_pow hm.ne'] at h
  filter_upwards [h.eventually (hv.eventually_mem h₀)] with j hj y hy hy'
  exact (disjoint_left.mp hd hy' (by rw [show D.π y = _ from hy]; exact hj)).elim

theorem small_compact {A : Set X} (ha : IsCompact A) (hs : ∀ x ∈ A, L.Away x) :
    L.Vanishes fun _ => A := by
  obtain ⟨U, _, hu, h⟩ := Regular.compact_union ha (p := fun U => L.Vanishes fun _ => U)
    vanishes_empty (fun _ _ he hf => he.union hf) (by
      intro x hx
      obtain ⟨V, hv, hh⟩ := hs _ hx
      exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hv,
        hh.mono (.of_forall fun _ _ _ h => interior_subset h)⟩)
  exact h.mono (.of_forall fun _ _ _ he => hu he)

theorem nonempty_K : L.K.Nonempty := by
  let A := D.π ⁻¹' closedBall (0 : ℂ) (1 / 2)
  have ha : IsCompact A := D.proper _ (by norm_num) (by norm_num)
  by_contra he
  have h := L.small_compact ha (fun x _ => by_contra fun hx => he ⟨x, hx⟩)
  have hh : L.Vanishes fun _ => univ := h.mono (.of_forall fun j y hy _ => by
    unfold A
    rw [mem_preimage, mem_closedBall_zero_iff, show D.π y = _ from hy]
    exact L.small j)
  have h₁ : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [Vanishes, L.mass_univ] using hh
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h₁)

theorem away_of_small {A : Set X} (ha : IsCompact A) (hx : A ∈ 𝓝 x)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧ L.K ∩ A ⊆ U ∧ ∀ j, L.mass j U ≤ ε) :
    L.Away x := by
  refine ⟨A, hx, Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨U, hu, hU, hm⟩ := hs _ (half_pos he)
  have hh := L.small_compact (ha.inter_right hu.isClosed_compl)
    (fun y hy => by_contra fun h => hy.2 (hU ⟨h, hy.1⟩))
  filter_upwards [(show Tendsto _ _ _ from hh).eventually (gt_mem_nhds (half_pos he))]
    with j hj
  rw [dist_zero_right, Real.norm_of_nonneg (L.mass_nonneg _ _)]
  have h₁ : L.mass j A ≤ L.mass j (U ∪ (A ∩ Uᶜ)) :=
    L.mass_mono j (fun y _ hy => or_iff_not_imp_left.mpr fun hn => ⟨hy, hn⟩)
  exact (h₁.trans (L.mass_union j _ _)).trans_lt
    ((add_lt_add_of_le_of_lt (hm j) hj).trans_eq (add_halves ε))

end Sequence

end SmallEigenvalues.Gap
