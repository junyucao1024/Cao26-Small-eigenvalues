module

public import SmallEigenvalues.Semi.Component
public import SmallEigenvalues.Upper.Snc

/-!
# Semistable upper bound with a semipositive ambient form

Use the background horizontal flow for precisely the components
having positive top wedge integral. All Rayleigh quotients and the
conclusion use the possibly degenerating form on the varying fibres.
-/

public section
noncomputable section

open Filter Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology

namespace SmallEigenvalues

open Fibre Spectral Upper SmallEigenvalues.Upper.Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    (b : Semipositive S) {i : I}

namespace Semipositive

theorem exists_positive (hb : 0 < b.count) :
    ∃ i, ∃ x, (∀ j, x ∈ S.component j ↔ j = i) ∧ b.PositiveAt x := by
  obtain ⟨i, hi⟩ := (Nat.card_pos_iff.mp hb).1
  exact ⟨i, (b.componentVolume_pos_iff i).mp hi⟩

theorem central_nonempty (hb : 0 < b.count) : (S.fibre 0).Nonempty := by
  obtain ⟨i, x, hx, _⟩ := b.exists_positive hb
  exact ⟨x, S.vertical i ((hx i).mpr rfl)⟩

variable [MeasurableSpace X] [BorelSpace X]
    (h : S.KahlerPotentials) (A : Cover S i)

theorem mass (hn : 0 < n) (hi : 0 < b.componentVolume i) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      m ≤ pair (b.induced h s) (A.trial h (radius n s) s) (A.trial h (radius n s) s) := by
  obtain ⟨x, hx, hp⟩ := (b.componentVolume_pos_iff i).mp hi
  obtain ⟨U, hu, hm, c, hc, he⟩ := b.neighbourhood h (background h) hp
  obtain ⟨m, hm', ht⟩ := A.local_mass h hn hx (hu.mem_nhds hm)
  refine ⟨c ^ n * m, by positivity, ?_⟩
  filter_upwards [ht, eventually_radius hn, A.eventually_ready hn h] with s hs hr hd
  intro hnear
  obtain ⟨V, hv, hU, hV, hf⟩ := hs
  exact (mul_le_mul_of_nonneg_left hV (pow_nonneg hc.le _)).trans
    (Semi.mass_le_pair (Fibre.induced h s) (b.induced h s) hc hv
      (fun y hy => he s y (hU hy)) (A.trial_smooth hd hr.2.1 hr.2.2).continuous hf)

theorem energy (hn : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      Smooth n (A.trial h (radius n s) s) ∧
      (∫ x, (b.induced h s).gradNormSq (A.trial h (radius n s) s) x ∂(b.induced h s).volume) ≤
        B / |Real.log ‖s‖| := by
  obtain ⟨C, hC, hc⟩ := b.eventually_dominated h
  obtain ⟨B, hB, hb⟩ := A.eventually_energy hn h
  refine ⟨C ^ n / C * B, by positivity, ?_⟩
  filter_upwards [hc, hb] with s hs ht
  intro hnear
  refine ⟨ht.1, (Semi.energy_le (Fibre.induced h s) (b.induced h s) hC hs ht.1).trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

end Semipositive

variable [MeasurableSpace X] [BorelSpace X]

/-- The upper estimate for all indices below the number of positive-volume
components. The case of a single such component only asserts the bound at zero. -/
theorem upper_semistable (hn : 0 < n) (h : S.KahlerPotentials) (hb : 0 < b.count) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ∃ _ : Nearby S s, ∀ k : ℕ, k < b.count →
        eigenvalue (b.induced h s) k ≤ C / |Real.log ‖s‖| := by
  classical
  let J := {i : I // 0 < b.componentVolume i}
  let : Finite I := finite_components S
  let : Fintype J := Fintype.ofFinite J
  have : Nonempty J := (Nat.card_pos_iff.mp hb).1
  let l : J ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let A := fun j : J => Classical.choice (Upper.exists_cover S (l j))
  obtain ⟨C, hC, hc⟩ := upper_from_flow hn h l A (b.induced h)
    (fun j => b.mass h (A j) hn j.property) (fun j => b.energy h (A j) hn)
  have h₀ := eventually_nearby h.metric (b.central_nonempty hb)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp (h₀.and hc)
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro s hs hs'
  obtain ⟨hnear, he⟩ := hd (show s ∈ Metric.ball 0 δ ∩ ({0} : Set ℂ)ᶜ from
    ⟨mem_ball_zero_iff.mpr hs', norm_pos_iff.mp hs⟩)
  have hcard : b.count = Fintype.card J := Nat.card_eq_fintype_card
  rw [hcard]
  exact ⟨hnear, he⟩

end SmallEigenvalues
