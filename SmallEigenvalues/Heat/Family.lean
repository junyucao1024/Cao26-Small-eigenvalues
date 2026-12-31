module

public import SmallEigenvalues.Heat.Low
public import SmallEigenvalues.Main
public import SmallEigenvalues.Sobolev.Uniform
public import SmallEigenvalues.Applications.Trace

/-!
# Uniform low-frequency bounds in a degenerating family

The constant chosen in Sobolev's inequality applies to every fibre.
The upper bound from the flow controls the Moser exponential and the
lower bound from rescaled Skoda controls the inverse eigenvalues.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X n)

theorem floor_pos : 0 < -Real.log (1 / 2) :=
  neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))

theorem log_floor {s : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ ≤ 1 / 2) :
    -Real.log (1 / 2) ≤ |Real.log ‖s‖| :=
  (neg_le_neg (log_le_log (norm_pos_iff.mpr hs) hs')).trans (neg_le_abs _)

theorem uniform_square (hn : 0 < n) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 → ∀ G : MetricFibre D s,
      let := G.atlas
      let := G.manifold
      let := G.compact
      Holds G.g (S ^ 2) := by
  obtain ⟨C, hp, hw⟩ := Sobolev.uniform D hn
  refine ⟨1 + C, by linarith, fun s hs hs' G => ?_⟩
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro u hu
  exact (hw s hs hs' G u hu).trans (mul_le_mul_of_nonneg_right (by nlinarith)
    (energy_nonneg _ _))

theorem family (hn : 0 < n) :
    ∃ S b A : ℝ, 1 ≤ S ∧ 0 < b ∧ 0 < A ∧
      ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 → ∀ G : MetricFibre D s,
      let := G.atlas
      let := G.manifold
      let := G.compact
      let N := Central.count E D.π
      Holds G.g (S ^ 2) ∧ ∀ B : Eigenbasis G.g,
        (∀ i, i < N → B.value i ≤ b) ∧ ∀ x y, |low B N x y| ≤ A * |Real.log ‖s‖| := by
  obtain ⟨S, hs, hw⟩ := uniform_square D hn
  obtain ⟨c, C, hc, hC, h⟩ := D.bounds hn
  let b := C / (-Real.log (1 / 2))
  have hb := div_pos hC floor_pos
  let U := Moser.factor (exponent n) S b
  have hu : 0 < U := Moser.factor_pos _ (zero_lt_one.trans_le hs) _
  let N := Central.count E D.π
  have hN : 0 < N := D.count_pos
  refine ⟨S, b, N * U ^ 2 / c, hs, hb, by positivity, fun s h₀ ht G => ?_⟩
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hS := hw s h₀ ht G
  have hl := log_floor h₀ ht
  have he := h s (norm_pos_iff.mpr h₀) ht
  dsimp only
  refine ⟨hS, fun B => ?_⟩
  have hval (i : ℕ) : B.value i = frequency E n D.π D.frames s i := by
    rw [G.realizes.frequency_eq hn, B.value_eq]
  have hV : ∀ i, i < N → B.value i ≤ b := by
    intro i hi
    rcases i.eq_zero_or_pos with h₀ | hp
    · rw [h₀, B.value_zero]
      exact hb.le
    rw [hval]
    exact ((he i hp).2 hi).trans (div_le_div_of_nonneg_left hC.le floor_pos hl)
  have hU := bounded_of_sobolev hn hS hs hb.le hV
  refine ⟨hV, low_bound (floor_pos.trans_le hl) hc ?_ hU⟩
  intro i hi
  rw [hval]
  exact (he i hi).1

end SmallEigenvalues.Heat
