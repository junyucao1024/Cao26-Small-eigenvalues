module

public import SmallEigenvalues.Resolution.Mass
public import SmallEigenvalues.Resolution.Existence
public import SmallEigenvalues.Regular.Lower
import SmallEigenvalues.Lower.Eigenfunction

/-!
# Logarithmic gap for the original degeneration

The auxiliary equation and the spectral argument are on the original
smooth fibre. Reduction is used to estimate its exponential moment only.
The bound is uniform in the positive spectral index.
-/

public section

open Set Filter Metric MeasureTheory
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Degeneration

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)

theorem lower_eventually (hn : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ k : ℕ, 0 < k →
      c / |Real.log ‖s‖| ≤ frequency E n D.π D.frames s k := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨Y, _, _, R, _⟩ := D.resolve
  obtain ⟨α, A, hα, hA, he⟩ := R.skoda
  obtain ⟨m, hm, hv⟩ := D.mass
  refine ⟨gapConstant n α (A / m), gapConstant_pos hn hα _, ?_⟩
  filter_upwards [he, hv, eventually_small 1 one_pos] with s hs hs' ht k hk
  rw [pow_one] at ht
  obtain ⟨G⟩ := D.metric ht.1 ht.2.1
  rw [abs_log_eq ht.1 ht.2.1]
  exact G.lower hn ht.2.2 hα hA hm (hs' G) hs hk

/-- Theorem 1, including all higher positive eigenvalues by multiplicity. -/
theorem lower (hn : 0 < n) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ∀ k : ℕ, 0 < k → c / |Real.log ‖s‖| ≤ frequency E n D.π D.frames s k := by
  obtain ⟨c, hc, he⟩ := D.lower_eventually hn
  obtain ⟨δ, hδ, hf⟩ := Metric.mem_nhdsWithin_iff.mp he
  exact ⟨c, δ, hc, hδ, fun _ hs hs' => hf ⟨mem_ball_zero_iff.mpr hs', norm_pos_iff.mp hs⟩⟩

end SmallEigenvalues.Degeneration
