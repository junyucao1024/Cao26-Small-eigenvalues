module

public import SmallEigenvalues.Applications.Variational
import SmallEigenvalues.Applications.Moments
public import SmallEigenvalues.Main

/-!
# Sharp Poincaré inequality and degeneration of its constant

In the trace convention, the energy of f is the integral of −f h,
where h is the signed trace of its complex Hessian. We use the same
measure for the energy and the square of the centered norm.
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

/-- Squared L² norm after subtracting the average. -/
@[expose] def deviation {M : Type*} [MeasurableSpace M] (μ : Measure M) (f : M → ℝ) :=
  ∫ x, (f x - ∫ z, f z ∂normalizedMeasure μ) ^ 2 ∂μ

omit [SecondCountableTopology X] in
/-- The inequality holds on the punctured unit disc. The coefficient
of the left side cannot be increased, as witnessed by the second clause. -/
theorem poincare (hn : 0 < n) {s : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ < 1)
    {μ : Measure (level D.π s)} (hμ : TopPower E n D.π D.frames s μ) :
    let lam := frequency E n D.π D.frames s 1
    (∀ u h, TraceEq E n D.π D.frames s u h →
      lam * deviation μ u ≤ -(∫ x, u x * h x ∂μ)) ∧
    ∃ u h, TraceEq E n D.π D.frames s u h ∧ 0 < deviation μ u ∧
      -(∫ x, u x * h x ∂μ) = lam * deviation μ u := by
  obtain ⟨G⟩ := D.metric hs hs'
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have hc : 0 < (n.factorial : ℝ) := by positivity
  have hd (u : level D.π s → ℝ) : deviation μ u = (n.factorial : ℝ) *
      ∫ x, (u x - ⨍ y, u y ∂G.g.volume) ^ 2 ∂G.g.volume := by
    rw [deviation, G.probability_eq hs hμ, G.integral_power hs hμ]
    rfl
  dsimp only
  rw [G.realizes.frequency_eq hn]
  constructor
  · intro u h he
    obtain ⟨hu, hh⟩ := G.trace_iff.mp he
    rw [hd, ← funext hh, G.integral_power hs hμ, mul_left_comm, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (Spectral.variance G.g hn hu) hc.le
  · obtain ⟨u, hu, hp, he⟩ := Spectral.attained G.g hn
    refine ⟨u, G.g.laplacian u, G.trace_iff.mpr ⟨hu, fun _ => rfl⟩,
      (mul_pos hc hp).trans_eq (hd u).symm, ?_⟩
    rw [hd, G.integral_power hs hμ, ← mul_neg, mul_left_comm (Spectral.eigenvalue G.g 1)]
    exact congrArg ((n.factorial : ℝ) * ·) he

/-- The squared Poincaré constant grows at most logarithmically.
When the normalized central fibre is reducible the order is sharp. -/
theorem poincare_bounds (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
        (∀ u h, TraceEq E n D.π D.frames s u h →
          deviation μ u ≤ C * |Real.log ‖s‖| * -(∫ x, u x * h x ∂μ)) ∧
        (2 ≤ Central.count E D.π → ∃ u h, TraceEq E n D.π D.frames s u h ∧
          0 < -(∫ x, u x * h x ∂μ) ∧
          c * |Real.log ‖s‖| * -(∫ x, u x * h x ∂μ) ≤ deviation μ u) := by
  obtain ⟨c, C, hc, hC, h⟩ := D.bounds hn
  refine ⟨C⁻¹, c⁻¹, inv_pos.mpr hC, inv_pos.mpr hc, fun s hs hs' μ hμ => ?_⟩
  obtain ⟨hl, hu⟩ := h s (norm_pos_iff.mpr hs) hs' 1 one_pos
  have hp : 0 < |Real.log ‖s‖| := abs_pos.mpr
    (Real.log_neg (norm_pos_iff.mpr hs) (half_lt_one hs')).ne
  obtain ⟨hi, u, f, he, hd, heq⟩ := poincare D hn hs (half_lt_one hs') hμ
  constructor
  · intro v g hv
    have h₀ : 0 ≤ deviation μ v := integral_nonneg fun _ => sq_nonneg _
    have h' := (mul_le_mul_of_nonneg_right hl h₀).trans (hi v g hv)
    calc
      _ = c⁻¹ * |Real.log ‖s‖| * (c / |Real.log ‖s‖| * deviation μ v) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h' (mul_pos (inv_pos.mpr hc) hp).le
  · intro hn'
    refine ⟨u, f, he, ?_, ?_⟩
    · rw [heq]
      exact mul_pos ((div_pos hc hp).trans_le hl) hd
    · rw [heq]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu hn') hd.le)
        (mul_pos (inv_pos.mpr hC) hp).le).trans
      apply le_of_eq
      field_simp

end SmallEigenvalues
