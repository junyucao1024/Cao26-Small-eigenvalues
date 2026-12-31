module

public import SmallEigenvalues.Regular.Local
import SmallEigenvalues.Lower.KahlerGap

/-!
# A uniform spectral gap near a regular value

Here the Skoda scale is one. After normalization the same auxiliary
Monge–Ampère comparison works for all fibres in the neighbourhood.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

open MeasureTheory
open scoped ENNReal

variable {D : Degeneration E X n} {t : ℂ} [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace MetricFibre

variable (G : MetricFibre D s)

theorem lower (hn : 0 < n) {L α A m : ℝ}
    (hL : 0 < L) (ha : 0 < α) (hA : 0 < A) (hm : 0 < m)
    (hl : ENNReal.ofReal m ≤ G.volume univ)
    (hb : ∀ Z : Test D s, (∫⁻ x, ENNReal.ofReal (Real.exp (-α * (Z.ψ x / L)))
      ∂Z.fibre.volume) ≤ ENNReal.ofReal A) {k : ℕ} (hk : 0 < k) :
    gapConstant n α (A / m) / L ≤ frequency E n D.π D.frames s k := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have h : SkodaMoment G.g L α (A / m) := by
    intro ψ hψ h0 he
    let Z : Test D s := ⟨G, ψ, hψ, h0, he⟩
    exact Z.moment hm hA.le hl (hb Z)
  rw [G.realizes.frequency_eq hn]
  obtain ⟨hp, u, hu⟩ := Spectral.positive_eigenfunction G.g hn hk
  exact h.gap hn hL ha (div_pos hA hm) hu hp

end MetricFibre

variable [IsManifold 𝓘(ℂ, E) ω X]

namespace Degeneration

theorem spectrum (D : Degeneration E X n) (hn : 0 < n) (hs : s ≠ 0) (hs' : ‖s‖ < 1) :
    let lam := frequency E n D.π D.frames s
    lam 0 = 0 ∧ (∀ k, 0 < k → 0 < lam k) ∧ Monotone lam ∧
      Tendsto lam atTop atTop ∧ ∀ k, ∃ u, Wave E n D.π D.frames s (lam k) u := by
  let := D.compact_space hs'
  let := D.connected_space hs'
  obtain ⟨c, i, g, h⟩ := D.realization hs hs'
  exact h.spectrum hn

theorem regular_lower (D : Degeneration E X n) (hn : 0 < n) (hs : s ≠ 0) (hs' : ‖s‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 s, ∀ k : ℕ, 0 < k → c ≤ frequency E n D.π D.frames t k := by
  have hv := Regular.mass_near D hs
  obtain ⟨m, hm, hl⟩ := hv univ isOpen_univ (by rw [inter_univ]; exact (D.connected s hs').1)
  obtain ⟨α, A, ha, hA, he⟩ := Regular.propagate hs' hv (Regular.local_skoda D hs)
  refine ⟨gapConstant n α (A / m), gapConstant_pos hn ha _, ?_⟩
  filter_upwards [hl, he, eventually_ne_nhds hs,
    continuous_norm.continuousAt.eventually (gt_mem_nhds hs')] with t ht ht' ht₀ ht₁ k hk
  obtain ⟨G⟩ := D.metric ht₀ ht₁
  have h := G.lower hn one_pos ha hA hm (by simpa using ht G)
    (fun Z => by
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (ht' (Z.logTest one_pos))
      exact (Skoda.exponentialWeight_coe α _).symm) hk
  rwa [div_one] at h

end Degeneration
end SmallEigenvalues
