module

public import SmallEigenvalues.Gap.Compactness
public import SmallEigenvalues.Gap.Modes
public import SmallEigenvalues.Heat.Family

/-!
# The small modes in the absence of a gap

The lower half of the main estimate forces a collapsing eigenvalue to
occur near the central fibre. The Moser bound is applied here also to
the extra mode at the cutoff, under the contradiction hypothesis.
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
    {s t ζ : ℂ} {x : X} {z : Space n} (D : Degeneration E X n)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

open SmallEigenvalues.Sobolev

variable [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X]

open Spectral

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

local notation "N₀" => count E D.π
local notation "e" => degree E D.π
local notation "λN₀" => fun s => frequency E n D.π D.frames s N₀

omit [MeasurableSpace X] [BorelSpace X] in
theorem collapsing (hn : 0 < n)
    (h : ∀ γ : ℝ, 0 < γ → ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ ≤ 1 / 2 ∧ (λN₀) s < γ) :
    ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧ (∀ j, t j ≠ 0) ∧
      (∀ j, ‖t j ^ e‖ ≤ 1 / 2) ∧ ∀ j : ℕ, (λN₀) (t j ^ e) < 1 / (j + 1 : ℝ) := by
  obtain ⟨c, _, hc, _, he⟩ := D.bounds hn
  have hs (ε : ℝ) (hp : 0 < ε) :
      ∃ t : ℂ, ‖t‖ < ε ∧ t ≠ 0 ∧ ‖t ^ e‖ ≤ 1 / 2 ∧ (λN₀) (t ^ e) < ε := by
    let r := min (ε ^ e) (1 / 2)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    have h₁ : r ≤ 1 / 2 := min_le_right _ _
    have h₂ : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr (by linarith))
    obtain ⟨s, hs, hs', hh⟩ := h _ (lt_min hp (div_pos hc h₂))
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq s D.degree_pos
    have hs₀ := norm_pos_iff.mpr hs
    have hlt : ‖s‖ < r := by
      by_contra! hr'
      have hle : |Real.log ‖s‖| ≤ -Real.log r := by
        rw [abs_of_neg (Real.log_neg hs₀ (by linarith))]
        exact neg_le_neg (Real.log_le_log hr hr')
      exact (lt_min_iff.mp hh).2.not_ge
        ((div_le_div_of_nonneg_left hc.le (Heat.floor_pos.trans_le (Heat.log_floor hs hs')) hle).trans
          (he s hs₀ hs' _ D.count_pos).1)
    refine ⟨t, ?_, ?_, by rwa [ht], by rw [ht]; exact (lt_min_iff.mp hh).1⟩
    · by_contra! h'
      have hh' := pow_le_pow_left₀ hp.le h' e
      rw [← norm_pow, ht] at hh'
      exact hlt.not_ge ((min_le_left _ _).trans hh')
    · intro h'
      exact hs (ht.symm.trans (by rw [h', zero_pow D.degree_pos.ne']))
  choose t ht hz hb hl using fun j : ℕ => hs (1 / (j + 1 : ℝ)) (by positivity)
  exact ⟨t, tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun j => (ht j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat), hz, hb, hl⟩

omit [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X] in
theorem single (hn : 0 < n)
    (P : Fin N₀ → Patch D e) {S : ℝ} (hs : 1 ≤ S) (t : ℂ)
    [Nonempty (level D.π (t ^ e))] (G : MetricFibre D (t ^ e))
    (hS : let := G.atlas; let := G.manifold; let := G.compact; Sobolev.Holds G.g (S ^ 2))
    (hl : (λN₀) (t ^ e) ≤ 1) :
    ∃ u : level D.π (t ^ e) → ℝ, (let := G.atlas; let := G.manifold; Smooth n u) ∧
      (∫ x, u x ^ 2 ∂G.volume) = 1 ∧ G.energy u ≤ (λN₀) (t ^ e) ∧
      (∀ x, |u x| ≤ (N₀ + 1 : ℝ) * Moser.factor (Sobolev.exponent n) S 1) ∧
      ∀ i, (P i).parameter t ∈ closedBall 0 (P i).r →
        (⨍ z in ball (0 : Space n) 1, u ((P i).lift t z)) = 0 := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨B⟩ := exists_eigenbasis G.g hn
  have he : B.value N₀ = (λN₀) (t ^ e) := by rw [B.value_eq, ← G.realizes.frequency_eq hn]
  have hb := Heat.bounded_of_sobolev (B := B) (N := N₀+1) hn hS hs zero_le_one
    (fun i hi => (B.mono (Nat.le_of_lt_succ hi)).trans (he.trans_le hl))
  obtain ⟨u, hu, h₁, h₂, h₃, h₄⟩ := modes B hb (fun i => (P i).lift t)
  exact ⟨u, hu, h₁, h₂.trans_eq he, h₃, fun i hi => h₄ i fun z hz =>
    ((P i).param ((P i).in_domain hi hz)).continuousAt.continuousWithinAt⟩

end SmallEigenvalues.Gap
