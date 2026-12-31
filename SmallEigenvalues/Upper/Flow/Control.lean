module

public import SmallEigenvalues.Upper.Flow.System
public import SmallEigenvalues.Upper.Flow.Local
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# One smooth extension for a whole chart

Keep a margin around the part of the central component carrying the
cutoff. One extension of the horizontal vector field suffices for
the whole region, including points where the cutoff is flat.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Flow

variable {p q : ℕ} {ε : ℝ}

@[expose] def region (p q : ℕ) (ε : ℝ) : Set (Ambient p q) :=
  closedBall 0 (3/4) ∩ {z | Away ε z}

@[expose] def buffer (p q : ℕ) (ε : ℝ) : Set (Ambient p q) :=
  closedBall 0 (7/8) ∩ {z | Away (ε/2) z}

theorem away_closed (p q : ℕ) (ε : ℝ) : IsClosed {z : Ambient p q | Away ε z} := by
  simp only [Away, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem region_compact (p q : ℕ) (ε : ℝ) : IsCompact (region p q ε) :=
  (isCompact_closedBall _ _).inter_right (away_closed _ _ _)

theorem buffer_compact (p q : ℕ) (ε : ℝ) : IsCompact (buffer p q ε) :=
  (isCompact_closedBall _ _).inter_right (away_closed _ _ _)

theorem region_mem {z : Ambient p q} (hz : z ∈ region p q ε) : z ∈ ball 0 1 :=
  closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 1) hz.1

theorem buffer_mem {z : Ambient p q} (hz : z ∈ buffer p q ε) : z ∈ ball 0 1 :=
  closedBall_subset_ball (by norm_num : (7:ℝ)/8 < 1) hz.1

theorem ball_subset_buffer (hε : 0 < ε) (h₁ : ε ≤ 1) {z : Ambient p q}
    (hz : z ∈ region p q ε) : ball z (ε/8) ⊆ buffer p q ε := by
  intro w hw
  have hw' := mem_ball.mp hw
  refine ⟨mem_closedBall.mpr ?_, fun j => ?_⟩
  · linarith [dist_triangle w z 0, mem_closedBall.mp hz.1]
  · exact le_trans (by linarith) (Away.near hz.2 hw'.le j)

variable (L : LiftField p q) {ν : ℕ}

/-- Speed M and difference quotient N on the region traversed by the flow. -/
structure Control (ξ : ℂ) (ε M N : ℝ) (W : Field (Ambient p q)) : Prop where
  active : ∀ z ∈ buffer p q ε, z ∈ L.active
  agrees : ∀ z ∈ buffer p q ε, W.v z = L.v ξ z
  speed : ∀ z ∈ buffer p q ε, ‖W.v z‖ ≤ M
  difference : ∀ z ∈ buffer p q ε, ∀ w ∈ buffer p q ε,
    ‖W.v z - W.v w‖ ≤ N * ‖z - w‖

/-- Construct the fields with the two powers in the horizontal vector
field estimates of the manuscript. -/
theorem exists_control (hp : p ≤ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∃ W, Control L ξ ε (C / ε ^ ν) (C / (ε ^ ν) ^ 2) W := by
  obtain ⟨D, hD, hd⟩ := L.bounds
  let b := ‖L.a‖ / 2 ^ ν
  have ha := norm_pos_iff.mpr L.a_ne
  have hb : 0 < b := by unfold b; positivity
  let C := max (D / b) (D / b ^ 2)
  refine ⟨C, (div_pos hD hb).trans_le (le_max_left _ _), ?_⟩
  intro ε hε h₁ ξ hξ
  let K := buffer p q ε
  have hδ : 0 < b * ε ^ ν := by positivity
  have hl (z) (hz : z ∈ K) : b * ε ^ ν ≤ ‖base L.a z‖ := by
    rw [show b * ε ^ ν = ‖L.a‖ * (ε / 2) ^ ν by unfold b; rw [div_pow]; ring]
    exact base_lower L.a hp (by positivity) (by linarith) hz.2
  have hn (z) (hz : z ∈ K) : base L.a z ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hl z hz))
  have hact (z) (hz : z ∈ K) : z ∈ L.active := L.contains _ hz.1 (hn z hz)
  obtain ⟨v, hv, hc, _, _, he⟩ := (L.smooth ξ).exists_contDiff_eventuallyEq_on_isCompact
    (buffer_compact p q ε) L.isOpen hact
  obtain ⟨L', hL⟩ := hv.lipschitzWith_of_hasCompactSupport hc (by simp)
  let W : Field (Ambient p q) := ⟨v, L', hL, hv⟩
  have he' (z) (hz : z ∈ K) : W.v z = L.v ξ z := (he z hz).eq_of_nhds
  refine ⟨W, hact, he', ?_, ?_⟩
  · intro z hz
    rw [he' z hz]
    apply (hd ξ hξ _ hδ z hz.1 (hl z hz)).1.trans
    rw [← div_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro z hz w hw
    rw [he' z hz, he' w hw]
    apply ((hd ξ hξ _ hδ z hz.1 (hl z hz)).2 w hw.1 (hl w hw)).trans
    rw [mul_pow, ← div_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _)

end SmallEigenvalues.Upper.Flow
