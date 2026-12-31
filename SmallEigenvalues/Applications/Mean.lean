module

public import SmallEigenvalues.Applications.GreenMean
public import SmallEigenvalues.Applications.Heat
import SmallEigenvalues.Applications.Deficit

/-!
# The logarithmic estimate for the mean of a θ-psh function

Use the uniform Green lower bound for the truncated potentials, then
remove the truncation. The bound is uniform on the punctured half-disc.
We also record the direct estimate from the first Skoda moment.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Fibre

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X n)

theorem point_fibre {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (Space 0) M] : Subsingleton M := by
  have h : Subsingleton (Space 0) := by
    refine ⟨fun x y => ?_⟩
    ext i
    exact Fin.elim0 i
  have : DiscreteTopology M := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    let e := chartAt (Space 0) x
    have hx : x ∈ e.source := mem_chart_source _ _
    have he : e.source = {x} :=
      Subset.antisymm (fun _ hy => e.injOn hy hx (h.elim _ _)) (singleton_subset_iff.mpr hx)
    exact he ▸ e.open_source
  exact subsingleton_of_preconnected_totallyDisconnected

/-- Uniform bound for the normalized mean minus the supremum, including
functions which take the value `-∞`. -/
theorem psh_mean (θ : LeviBound E X) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u, RelativePsh E D.π θ s u →
      ∃ m : ℝ, sSup (range u) = m ∧ (∀ᵐ x ∂normalizedMeasure μ, u x ≠ ⊥) ∧
        Integrable (fun x => (u x).toReal) (normalizedMeasure μ) ∧
        C * Real.log ‖s‖ ≤ (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ∧
        (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ≤ 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨1, one_pos, fun s hs ht μ hμ u h => ?_⟩
    obtain ⟨G⟩ := D.metric hs (half_lt_one ht)
    let := G.compact
    let := G.connected
    let := G.atlas
    let := G.probability
    obtain ⟨m, hm, y, hy⟩ := h.maximum (D := D)
    have he : u = fun _ => (m : EReal) :=
      funext fun x => (congrArg u (point_fibre.elim x y)).trans hy
    refine ⟨m, hm, ?_⟩
    rw [G.probability_eq hs hμ, he]
    have ht' := Real.log_nonpos (norm_nonneg s) (half_lt_one ht).le
    simp [ht']
  obtain ⟨B, hb, hθ⟩ := θ.uniform D
  obtain ⟨V, hv, hc⟩ := fibre_volume D (D.kahler.relative n D.π)
  obtain ⟨C, hC, h⟩ := green_lower D hn
  refine ⟨B * n * C * V, by positivity, fun s hs ht μ hμ u hu => ?_⟩
  have hm := (hc s hs (half_lt_one ht)).2 μ hμ
  have he := psh_mean_of_green D hn hb hθ hs ht hμ
    (show 0 ≤ C * |Real.log ‖s‖| by positivity)
    (fun K hK x y hxy => by rw [← neg_mul]; exact h s hs ht μ hμ K hK x y hxy) hu
  rw [Measure.real, hm, ENNReal.toReal_ofReal hv.le,
    abs_of_nonpos (Real.log_nonpos (norm_nonneg s) (half_lt_one ht).le),
    show -(B * n * (C * -Real.log ‖s‖) * V) = B * n * C * V * Real.log ‖s‖ by ring] at he
  exact he

/-- Auxiliary proof by direct integration of the normalized deficit. -/
theorem psh_mean_via_moments (θ : LeviBound E X) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u, RelativePsh E D.π θ s u →
      ∃ m : ℝ, sSup (range u) = m ∧ (∀ᵐ x ∂normalizedMeasure μ, u x ≠ ⊥) ∧
        Integrable (fun x => (u x).toReal) (normalizedMeasure μ) ∧
        C * Real.log ‖s‖ ≤ (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ∧
        (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ≤ 0 := by
  obtain ⟨B, hb, hθ⟩ := θ.uniform D
  obtain ⟨α, A, ha, hA, hw⟩ := D.moments
  refine ⟨B / α * A, by positivity, fun s hs hs' μ hμ u h => ?_⟩
  obtain ⟨G⟩ := D.metric hs (half_lt_one hs')
  let := G.compact
  let := G.probability
  obtain ⟨m, hm, he⟩ := h.maximum (D := D)
  obtain ⟨Z, hg, hz⟩ := h.normalize G hb hθ hs hs' hm he
  have hl := log_pos hs (half_lt_one hs')
  have hi := (hw s hs hs').1 Z
  rw [hg] at hi
  refine ⟨m, hm, ?_⟩
  rw [G.probability_eq hs hμ,
    show B / α * A * Real.log ‖s‖ = -(B * logLength s / α * A) by unfold logLength; ring]
  exact RelativePsh.estimate h.1.measurable
    (fun x => (le_sSup (mem_range_self x)).trans_eq hm)
    ha (mul_pos hb hl) hA (fun x => congrArg (Skoda.exponentialWeight α) (hz x))
    (Z.measurable_weight α) hi

end SmallEigenvalues
