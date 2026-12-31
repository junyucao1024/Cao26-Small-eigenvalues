module

public import SmallEigenvalues.Vertical.Collision
import Mathlib.Tactic

/-!
# A vertical disc with controlled fibres
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Vertical

open Central

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F G : A × ℂ → ℂ} {x z : A} {a b v : ℂ} {n k d : ℕ} {R r C : ℝ}

section Tube

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y}

theorem uniform {P : ℝ → X × Y → Prop} (hk : IsCompact K)
    (hm : ∀ c C, c ≤ C → ∀ p, P c p → P C p)
    (h : ∀ y ∈ K, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (x, y), P C p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ K, P C (z, y) := by
  refine hk.induction_on (p := fun S => ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 x, ∀ y ∈ S, P C (z, y))
    ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hs ⟨C, hc, he⟩
    exact ⟨C, hc, he.mono fun z hz y hy => hz _ (hs hy)⟩
  · rintro S T ⟨c, hc, he⟩ ⟨C, hC, hf⟩
    refine ⟨max c C, hc.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [he, hf] with z hz hz' y hy
    exact hy.elim (fun hy => hm _ _ (le_max_left _ _) _ (hz _ hy))
      (fun hy => hm _ _ (le_max_right _ _) _ (hz' _ hy))
  intro y hy
  obtain ⟨C, hc, he⟩ := h y hy
  obtain ⟨U, hu, V, hv, hh⟩ := mem_nhds_prod_iff.mp he
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, C, hc,
    eventually_of_mem hu fun z hz w hw => hh (show (z, w) ∈ U ×ˢ V from ⟨hz, hw⟩)⟩

theorem tube {P : X × Y → Prop} (hk : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ p in 𝓝 (x, y), P p) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, P (z, y) := by
  obtain ⟨_, _, he⟩ := uniform (P := fun _ => P) hk (fun _ _ _ _ => id)
    (x := x) (fun y hy => ⟨1, one_pos, h y hy⟩)
  exact he

end Tube

open scoped Classical

@[expose] def zeros (G : A × ℂ → ℂ) (r : ℝ) (z : A) : Set ℂ :=
  {u | u ∈ closedBall 0 r ∧ G (z, u) = 0}

@[expose] def roots (G : A × ℂ → ℂ) (r : ℝ) (z : A) : Finset ℂ :=
  if h : (zeros G r z).Finite then h.toFinset else ∅

structure Disc (G : A × ℂ → ℂ) (r : ℝ) (d : ℕ) (z : A) : Prop where
  analytic : ∀ u ∈ closedBall 0 r, AnalyticAt ℂ G (z, u)
  interior : ∀ u ∈ zeros G r z, u ∈ ball 0 r
  finite : (zeros G r z).Finite
  bound : (roots G r z).card ≤ d

theorem Disc.mem (h : Disc G r d z) : v ∈ roots G r z ↔ v ∈ zeros G r z := by
  rw [roots, dite_eq_left h.finite, h.finite.mem_toFinset]

theorem disc (L : A ≃L[ℂ] (Fin n → ℂ)) (ha : AnalyticAt ℂ G 0)
    (hn : ¬∀ᶠ w in 𝓝 (0 : ℂ), G (0, w) = 0) {U : Set (A × ℂ)} (hu : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ d : ℕ, ∀ᶠ z in 𝓝 (0 : A), Disc G r d z ∧
      ∀ u ∈ closedBall 0 r, (z, u) ∈ U := by
  obtain ⟨d, V, hv, he⟩ := uniform_number L ha hn
  have hc : AnalyticAt ℂ (fun w => G (0, w)) 0 := analytic_slice ha
  have h₀ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), G (0, w) ≠ 0 :=
    hc.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  have h₁ : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → G (0, w) ≠ 0 :=
    eventually_nhdsWithin_iff.mp h₀
  obtain ⟨V', hv', ho, hV⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hv)
  have hc' : ContinuousAt (fun w : ℂ => ((0 : A), w)) 0 := continuousAt_const.prodMk continuousAt_id
  have h₂ : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ G (0, w) ∧ ((0 : A), w) ∈ V' :=
    hc'.eventually (ha.eventually_analyticAt.and (ho.eventually_mem hV))
  obtain ⟨r, hr, hh⟩ := nhds_basis_closedBall.mem_iff.mp (h₁.and h₂)
  have ht : ∀ᶠ z in 𝓝 (0 : A), ∀ u ∈ closedBall 0 r,
      ((AnalyticAt ℂ G (z, u) ∧ (z, u) ∈ U) ∧ (z, u) ∈ V) ∧
      (u ∉ ball (0 : ℂ) r → G (z, u) ≠ 0) := by
    apply tube (P := fun p => ((AnalyticAt ℂ G p ∧ p ∈ U) ∧ p ∈ V) ∧
      (p.2 ∉ ball (0 : ℂ) r → G p ≠ 0)) (isCompact_closedBall _ _)
    intro u h
    obtain ⟨hne, h₃, h₄⟩ := hh h
    refine ((h₃.eventually_analyticAt.and (ho.eventually_mem h₄)).mono
      (fun p hp => ⟨⟨hp.1, (hv' hp.2).1⟩, (hv' hp.2).2⟩)).and ?_
    by_cases h₅ : u ∈ ball (0 : ℂ) r
    · filter_upwards [continuousAt_snd.eventually (isOpen_ball.eventually_mem h₅)]
        with q hq using fun h => False.elim (h hq)
    have h₆ := hne (fun h => h₅ (h.symm ▸ mem_ball_self hr))
    exact (h₃.continuousAt.eventually_ne h₆).mono fun _ hw _ => hw
  refine ⟨r, hr, d, ?_⟩
  filter_upwards [ht] with z hz
  obtain ⟨S, hS, hs⟩ := he z
  have hi : zeros G r z ⊆ S := fun u h => hs u (hz _ h.1).1.2 h.2
  have hf := S.finite_toSet.subset hi
  refine ⟨⟨fun u h => (hz u h).1.1.1, fun u h => by_contra fun h' =>
    (hz u h.1).2 h' h.2, hf, ?_⟩, fun u h => (hz u h).1.1.2⟩
  rw [roots, dite_eq_left hf]
  exact (Finset.card_le_card (fun u h => hi (hf.mem_toFinset.mp h))).trans hS

end SmallEigenvalues.Vertical
