module

public import SmallEigenvalues.Volume.Skoda
public import SmallEigenvalues.Regular.Lower

/-!
# Uniform moments throughout the punctured half-disc

Use the resolved family at zero. At a regular value the unscaled
estimate propagates through the connected fibre. The logarithm is
bounded from below nearby, so the local estimates have a common
normalization and compactness gives a single exponent.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {D : Degeneration E X n} {s : ℂ}

theorem half_lt_one {s : ℂ} (h : ‖s‖ ≤ 1 / 2) : ‖s‖ < 1 :=
  h.trans_lt (by norm_num)

theorem log_pos {s : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ < 1) : 0 < logLength s :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs) hs')

omit [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X] in
theorem MetricFibre.smooth_moment {α A m : ℝ} (G : MetricFibre D s)
    (hl : 0 < logLength s) (hm : 0 < m) (hA : 0 ≤ A) (he : G.volume univ = ENNReal.ofReal m)
    (h : ∀ Z : LogTest D s D.frames,
      (∫⁻ x, Z.weight α x ∂Z.fibre.volume) ≤ ENNReal.ofReal A) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    SkodaMoment G.g (logLength s) α (A / m) := by
  dsimp only
  let := G.atlas
  let := G.manifold
  let := G.compact
  intro ψ hψ h₀ hmax
  let Z : Test D s := ⟨G, ψ, hψ, h₀, hmax⟩
  refine Z.moment (α := α) (L := logLength s) hm hA he.ge ?_
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (h (Z.logTest hl))
  exact (Skoda.exponentialWeight_coe α _).symm

namespace Degeneration

variable (D)

omit [SecondCountableTopology X] in
theorem local_moment (hs : s ≠ 0) (hs' : ‖s‖ < 1) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝 s, ∀ Z : LogTest D t D.frames,
      (∫⁻ x, Z.weight α x ∂Z.fibre.volume) ≤ ENNReal.ofReal A := by
  obtain ⟨a, A, ha, hA, h⟩ := Regular.propagate hs'
    (Regular.mass_near D hs) (Regular.local_skoda D hs)
  have hp := log_pos hs hs'
  have hc : ContinuousAt logLength s :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hs)).comp continuous_norm.continuousAt).neg
  refine ⟨logLength s / 2 * a, A, mul_pos (half_pos hp) ha, hA, ?_⟩
  filter_upwards [h, hc.eventually (lt_mem_nhds (half_lt_self hp))] with t ht hL Z
  have h₀ : 0 < logLength t := (half_pos hp).trans hL
  refine (lintegral_mono (μ := Z.fibre.volume) ?_).trans
    (ht (Z.rescale h₀ (mul_one _).symm))
  intro x
  rw [LogTest.weight_rescale]
  exact Z.weight_mono (mul_le_mul_of_nonneg_right hL.le ha.le) x

theorem uniform_moment :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 1 / 2 →
      ∀ Z : LogTest D t D.frames,
        (∫⁻ x, Z.weight α x ∂Z.fibre.volume) ≤ ENNReal.ofReal A := by
  let p := fun U : Set ℂ => ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ t ∈ U, t ≠ 0 →
    ∀ Z : LogTest D t D.frames, (∫⁻ x, Z.weight α x ∂Z.fibre.volume) ≤ ENNReal.ofReal A
  have h : p (closedBall 0 (1 / 2)) := by
    refine (isCompact_closedBall _ _).induction_on (p := p)
      ⟨1, 1, one_pos, one_pos, fun _ hx => (notMem_empty _ hx).elim⟩ ?_ ?_ ?_
    · rintro U V hu ⟨α, A, ha, hA, h⟩
      exact ⟨α, A, ha, hA, fun t ht => h t (hu ht)⟩
    · rintro U V ⟨a, A, ha, hA, hu⟩ ⟨b, B, hb, hB, hv⟩
      refine ⟨min a b, max A B, lt_min ha hb, hA.trans_le (le_max_left _ _),
        fun t ht ht₀ Z => ?_⟩
      rcases ht with ht | ht
      · exact (lintegral_mono (Z.weight_mono (min_le_left _ _))).trans
          ((hu t ht ht₀ Z).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      · exact (lintegral_mono (Z.weight_mono (min_le_right _ _))).trans
          ((hv t ht ht₀ Z).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    · intro t ht
      by_cases hn : t = 0
      · subst t
        obtain ⟨Y, _, _, R, _⟩ := D.resolve
        obtain ⟨a, A, ha, hA, he⟩ := R.moment
        rw [eventually_nhdsWithin_iff] at he
        exact ⟨_, mem_nhdsWithin_of_mem_nhds he, a, A, ha, hA, fun _ ht => ht⟩
      obtain ⟨a, A, ha, hA, he⟩ := D.local_moment hn (half_lt_one (mem_closedBall_zero_iff.mp ht))
      exact ⟨_, mem_nhdsWithin_of_mem_nhds he, a, A, ha, hA, fun _ ht _ => ht⟩
  obtain ⟨α, A, ha, hA, h⟩ := h
  exact ⟨α, A, ha, hA, fun t ht ht' => h t (mem_closedBall_zero_iff.mpr ht') ht⟩

/-- The same constants work for singular normalized tests and for the
smooth strict potentials used in the auxiliary Monge–Ampère argument. -/
theorem moments :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 1 / 2 →
      (∀ Z : LogTest D t D.frames,
        (∫⁻ x, Z.weight α x ∂normalizedMeasure Z.fibre.volume) ≤ ENNReal.ofReal C) ∧
      ∀ G : MetricFibre D t,
        let := G.atlas
        let := G.manifold
        let := G.compact
        SkodaMoment G.g (logLength t) α C := by
  obtain ⟨α, A, ha, hA, h⟩ := D.uniform_moment
  obtain ⟨m, hm, he⟩ := FibreVolume.constant (D.kahler.relative n D.π)
  refine ⟨α, A / m, ha, div_pos hA hm, fun t ht ht' => ?_⟩
  have he' := he t ht (half_lt_one ht')
  have hl := log_pos ht (half_lt_one ht')
  constructor
  · intro Z
    rw [normalizedMeasure, lintegral_smul_measure, smul_eq_mul,
      ENNReal.ofReal_div_of_pos hm, ENNReal.div_eq_inv_mul, he' Z.fibre]
    exact mul_le_mul_right (h t ht ht' Z) _
  exact fun G => G.smooth_moment hl hm hA.le (he' G) (h t ht ht')

end Degeneration

end SmallEigenvalues
