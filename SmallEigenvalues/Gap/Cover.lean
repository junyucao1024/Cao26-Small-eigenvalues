module

public import SmallEigenvalues.Gap.Thin
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite open ball covers with small total d-th powers

We pass from the diameter definition of Hausdorff measure to open balls
before extracting a finite subcover. The positive summable error gives
positive radii even for singleton members of the original cover.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

variable {X : Type*} [MetricSpace X] {d : ℕ} {S : Set X} {ε : ℝ}

private theorem cover_sets [MeasurableSpace X] [BorelSpace X] (hd : 0 < d)
    (hs : dimH S < d) (he : 0 < ε) :
    ∃ T : ℕ → Set X, S ⊆ ⋃ i, T i ∧ (∀ i, Bornology.IsBounded (T i)) ∧
      ∀ I : Finset ℕ, ∑ i ∈ I, diam (T i) ^ d ≤ ε := by
  have hm : Measure.hausdorffMeasure (d : ℝ) S = 0 := by
    simpa using hausdorffMeasure_of_dimH_lt (s := S) (d := (d : NNReal)) (by simpa using hs)
  rw [Measure.hausdorffMeasure_apply] at hm
  have hsmall := (le_iSup₂ (1 : ℝ≥0∞) one_pos).trans_lt
    (hm.trans_lt (ENNReal.ofReal_pos.mpr he))
  simp only [iInf_lt_iff] at hsmall
  obtain ⟨T, ht, hb, hh⟩ := hsmall
  let a := fun i => ⨆ _ : (T i).Nonempty, (ediam (T i) ^ (d : ℝ))
  have hsum : ∑' i, a i < ENNReal.ofReal ε := hh
  have htop : ∑' i, a i ≠ ⊤ := (hsum.trans_le le_top).ne
  have heq (i) : diam (T i) ^ d = (a i).toReal := by
    rcases (T i).eq_empty_or_nonempty with h | h
    · simp [a, h, hd.ne']
    simp only [a, ciSup_pos h, diam, ENNReal.rpow_natCast, ENNReal.toReal_pow]
  refine ⟨T, ht, fun i => isBounded_iff_ediam_ne_top.mpr
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hb i)), fun I => ?_⟩
  simp_rw [heq]
  have ha (i) : a i ≠ ⊤ := ne_top_of_le_ne_top htop (le_tsum a i)
  rw [← ENNReal.toReal_sum (fun i _ => ha i)]
  have hle := (sum_le_tsum (f := a) I).trans hsum.le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal he.le)

theorem ball_cover [Nonempty X] (hd : 0 < d) (hk : IsCompact S)
    (hs : dimH S < d) (he : 0 < ε) :
    ∃ (I : Finset ℕ) (x : ℕ → X) (r : ℕ → ℝ),
      S ⊆ ⋃ i ∈ I, ball (x i) (r i) ∧ (∀ i, 0 < r i) ∧ ∑ i ∈ I, (r i)^d ≤ ε := by
  borelize X
  obtain ⟨T, ht, hb, hl⟩ := cover_sets hd hs (half_pos he)
  obtain ⟨δ, hδ, hδ'⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le (half_pos he)
  have hr (i : ℕ) : ∃ r : ℝ, diam (T i) < r ∧ r ^ d ≤ diam (T i)^d + δ i := by
    have hh := ((continuousAt_id (x := diam (T i))).pow d).eventually_le_const
      (lt_add_of_pos_right _ (hδ i))
    obtain ⟨r, hr, hr'⟩ := (eventually_mem_nhdsWithin.and
      (hh.filter_mono (nhdsWithin_le_nhds (s := Ioi (diam (T i)))))).exists
    exact ⟨r, hr, hr'⟩
  choose r hr hr' using hr
  have hx (i) : ∃ x, T i ⊆ ball x (r i) := by
    rcases (T i).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨Classical.arbitrary _, h ▸ empty_subset _⟩
    exact ⟨x, fun y hy => mem_ball.mpr ((dist_le_diam_of_mem (hb i) hy hx).trans_lt (hr i))⟩
  choose x hx using hx
  obtain ⟨I, hI⟩ := hk.elim_finite_subcover _ (fun i => isOpen_ball)
    (ht.trans (iUnion_mono hx))
  refine ⟨I, x, r, hI, fun i => diam_nonneg.trans_lt (hr i), ?_⟩
  refine (Finset.sum_le_sum fun i _ => hr' i).trans ?_
  rw [Finset.sum_add_distrib]
  exact (add_le_add (hl I) (hδ' I (subset_univ _))).trans_eq (add_halves _)

end SmallEigenvalues.Gap
