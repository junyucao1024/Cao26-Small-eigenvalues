module

public import SmallEigenvalues.Upper.Mass
public import SmallEigenvalues.Upper.Energy.Bound
public import SmallEigenvalues.Upper.Disjoint

/-!
# Logarithmic upper bound for a reduced SNC degeneration

Choose the central test functions, flow them to the nearby fibre,
and apply min-max to their span. The version with a list of components
also allows a different target form for the mass and energy estimates.
-/

public section
noncomputable section

open Filter Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology

namespace SmallEigenvalues

open Fibre Spectral Upper SmallEigenvalues.Upper.Flow

variable {E X I J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}

theorem finite_components {d : ℕ} (S : Family E X I d) : Finite I := by
  classical
  have hc : S.model.fibre 0 ⊆ ⋃ P : S.Polydisc, P.small := by
    intro x hx
    obtain ⟨P, _, rfl⟩ := S.exists_framed hx
    exact mem_iUnion.mpr ⟨P, P.mem_small⟩
  obtain ⟨s, hs⟩ := S.model.isCompact_central.elim_finite_subcover
    Family.Polydisc.small (fun P => P.isOpen_small) hc
  apply Set.finite_univ_iff.mp
  apply (s.biUnion Family.Polydisc.labels).finite_toSet.subset
  intro i _
  obtain ⟨x, hx⟩ := S.nonempty i
  obtain ⟨P, hp, hx'⟩ := mem_iUnion₂.mp (hs (S.vertical i hx))
  exact Finset.mem_biUnion.mpr ⟨P, hp, P.label_of_mem_small hx' hx⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- Only the selected components must carry positive mass. The background
used in the flow and the metric used in min-max can be different. -/
theorem upper_from_flow [Fintype J] [Nonempty J] (hn : 0 < n)
    (h : S.KahlerPotentials) (l : J ↪ I) (A : ∀ j, Cover S (l j))
    (g : ∀ s : ℂ, [Nearby S s] → KahlerForm n (S.fibre s))
    (mass : ∀ j, ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      m ≤ pair (g s) ((A j).trial h (radius n s) s) ((A j).trial h (radius n s) s))
    (energy : ∀ j, ∃ B : ℝ, 0 < B ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      Smooth n ((A j).trial h (radius n s) s) ∧
      (∫ x, (g s).gradNormSq ((A j).trial h (radius n s) s) x ∂(g s).volume) ≤
        B / |Real.log ‖s‖|) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      ∀ k : ℕ, k < Fintype.card J → eigenvalue (g s) k ≤ C / |Real.log ‖s‖| := by
  choose m hm hm' using mass
  choose B hB hB' using energy
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image m Finset.univ_nonempty
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image B Finset.univ_nonempty
  refine ⟨B b / m a, div_pos (hB b) (hm a), ?_⟩
  filter_upwards [eventually_all.mpr hm', eventually_all.mpr hB', eventually_radius hn,
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with s hs ht hr hl
  intro hnear k hk
  let v := fun j => (A j).trial h (radius n s) s
  have hL : 0 < |Real.log ‖s‖| := abs_pos.mpr (neg_pos.mp hl).ne
  have hv (j) : Smooth n (v j) := (ht j).1
  have hd : Pairwise fun i j => Disjoint (Function.support (v i)) (Function.support (v j)) :=
    fun i j hij => (A i).trial_disjoint (A j) hr.2.1 (l.injective.ne hij)
  exact upper_of_disjoint (g s) hn hv hd (hm a) (hB b).le hL
    (fun j => (ha j (Finset.mem_univ _)).trans (hs j))
    (fun j => (ht j).2.trans (div_le_div_of_nonneg_right (hb j (Finset.mem_univ _)) hL.le)) hk

/-- Every component of the central fibre has positive mass for a Kähler
metric on the total space. Index zero is the constant eigenfunction. -/
theorem upper_snc (hn : 0 < n) (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ∃ _ : Nearby S s, ∀ k : ℕ, k < Nat.card I →
        eigenvalue (induced h s) k ≤ C / |Real.log ‖s‖| := by
  classical
  have hI : Nonempty I := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨P, _, _⟩ := S.exists_framed hx
    exact ⟨P.label none⟩
  let : Finite I := finite_components S
  let : Fintype I := Fintype.ofFinite I
  let A := fun i => Classical.choice (Upper.exists_cover S i)
  obtain ⟨C, hC, hc⟩ := upper_from_flow hn h (Function.Embedding.refl I) A
    (fun t _ => induced h t) (fun i => (A i).mass h hn) (fun i => (A i).eventually_energy hn h)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp ((eventually_nearby h.metric hne).and hc)
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro s hs hs'
  obtain ⟨hnear, he⟩ := hd (show s ∈ Metric.ball 0 δ ∩ ({0} : Set ℂ)ᶜ from
    ⟨mem_ball_zero_iff.mpr hs', norm_pos_iff.mp hs⟩)
  rw [Nat.card_eq_fintype_card]
  exact ⟨hnear, he⟩

end SmallEigenvalues
