module

public import SmallEigenvalues.Resolution.Area
public import SmallEigenvalues.Resolution.Scale
public import SmallEigenvalues.Resolution.Potential
import SmallEigenvalues.Lower.Scale.Substitution

/-!
# Integrating the model majorant

After applying the area inequality we pass back to the angular box.
The real polar Jacobian and the product of the independent radii squared
cancel exactly. The remaining factor is the symmetric sum of minors.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {s t : ℂ} {c d : Chart Y}

open MeasureTheory
open scoped ENNReal

namespace Resolved

theorem polar_bound {p q : ℕ} {s : ℂ} (hs : s ≠ 0)
    (J : LogSpace p q → ℝ) {C : ℝ} (hC : 0 < C)
    (h : ∀ z ∈ independentBox p q (logLength s),
      J z * Scale.jac (cartesianFibre s z) ≤ C * Scale.modelWeight s (cartesianFibre s z))
    (g : Ambient p q → ℝ≥0∞) :
    (∫⁻ z in independentBox p q (logLength s), ENNReal.ofReal (J z) * g (cartesianFibre s z)) ≤
      ENNReal.ofReal C * ∫⁻ ζ in innerBox p q (logLength s),
        ENNReal.ofReal (Scale.modelWeight s (logParam s ζ)) * g (logParam s ζ) := by
  let f := fun z : LogSpace p q =>
    ENNReal.ofReal (Scale.modelWeight s (cartesianFibre s z)) * g (cartesianFibre s z)
  have he (ζ : LogSpace p q) : ENNReal.ofReal (Scale.modelWeight s (logParam s ζ)) *
      g (logParam s ζ) = f (polarProjection ζ) := by
    simp only [f, cartesianFibre_polarProjection]
  simp_rw [he]
  rw [lintegral_polarProjection_innerBox, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_independentBox _ _ _) fun z hz => ?_
  have hi := (independentBox_subset_independentDomain p q hs hz).1
  have h' := ENNReal.ofReal_le_ofReal (h z hz)
  rw [ENNReal.ofReal_mul' (Scale.jac_nonneg _), ENNReal.ofReal_mul hC.le] at h'
  calc
    _ = polarDensity z *
        (ENNReal.ofReal (J z) * ENNReal.ofReal (Scale.jac (cartesianFibre s z))) *
          g (cartesianFibre s z) := by
        rw [mul_left_comm, Scale.polar_jac s hi, mul_one]
    _ ≤ _ := by
        apply le_trans (mul_le_mul_left (mul_le_mul_right h' (polarDensity z)) _)
        unfold f
        exact le_of_eq (by ac_rfl)

variable {F : Set (Frame X)} (R : Resolved D Y F) [IsManifold 𝓘(ℂ, E) ω X]

theorem sheet_bound (hc : c ∈ R.model.atlas) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ∀ _ : MetricFibre D (t ^ R.N) F,
      ∀ z ∈ independentBox c.p c.q (c.length t),
        jacobian (c.pot ∘ ProductGraph.embed (R.dim c hc) (t / c.a))
            ((split (R.dim c hc)).symm z) * Scale.jac (cartesianFibre (t / c.a) z) ≤
          C * Scale.modelWeight (t / c.a) (cartesianFibre (t / c.a) z) := by
  obtain ⟨C, hC, h⟩ := ProductGraph.jacobian_bound (R.dim c hc) c.isCompact_coreDomain
    (fun _ hz => (R.smooth hc (c.coreDomain_subset hz)).of_le (by simp))
  refine ⟨C, hC, fun t ht G z hz => ?_⟩
  let := G.connected
  have hs := div_ne_zero ht c.a_ne
  have hi := independentBox_subset_independentDomain c.p c.q hs hz
  refine h _ hs _ hi.1 ?_ (R.sheet_positive G hc ht hi)
  have him : cartesianFibre (t / c.a) z ∈
      cartesianFibre (t / c.a) '' independentBox c.p c.q (c.length t) := mem_image_of_mem _ hz
  rw [cartesianFibre_image_independentBox] at him
  obtain ⟨ζ, hζ, he⟩ := him
  rw [← he]
  exact c.logParam_mem_coreDomain ht hζ

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Only the blow-down image is measured. The exceptional space itself
does not need a measurable structure. -/
theorem core_bound (hc : c ∈ R.model.atlas) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, t ≠ 0 → ∀ [Nonempty (level D.π (t ^ R.N))],
      ∀ (G : MetricFibre D (t ^ R.N) F) (f : level D.π (t ^ R.N) → ℝ≥0∞), Measurable f →
        (∫⁻ x in R.point t '' (R.model.fibre t ∩ c.core), f x ∂G.volume) ≤
          ENNReal.ofReal C * ∫⁻ ζ in innerBox c.p c.q (c.length t),
            ENNReal.ofReal (Scale.modelWeight (t / c.a) (logParam (t / c.a) ζ)) *
              f (R.point t (c.lift t ζ)) := by
  obtain ⟨C, hC, h⟩ := R.sheet_bound hc
  refine ⟨C, hC, fun t ht _ G f hf => ?_⟩
  have hs := div_ne_zero ht c.a_ne
  rw [R.model.core_eq_cartesian_image hc ht, ← image_comp]
  refine (R.area G hc ht (measurableSet_independentBox _ _ _)
    (independentBox_subset_independentDomain c.p c.q hs) hf).trans ?_
  exact polar_bound hs _ hC (h t ht G) (f ∘ R.point t ∘ c.map)

variable [T2Space Y]

theorem chart_skoda (hc : c ∈ R.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ [Nonempty (level D.π (t ^ R.N))] (Z : LogTest D (t ^ R.N) F), ∀ β ≤ α,
        (∫⁻ x in R.point t '' (R.model.fibre t ∩ c.core),
          Z.weight (R.N * β) x ∂Z.fibre.volume) ≤ ENNReal.ofReal A := by
  obtain ⟨C, hC, h⟩ := R.core_bound hc
  obtain ⟨α, A, ha, hA, he⟩ := Scale.model_average hc
  refine ⟨α, C * A, ha, mul_pos hC hA, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht'
  intro _ Z β hb
  refine (h t ht' Z.fibre _ (Z.measurable_weight _)).trans ?_
  rw [ENNReal.ofReal_mul hC.le]
  have hu := ht _ (R.normalized Z ht') β hb
  simp_rw [R.weight] at hu
  exact mul_le_mul_right hu _

end Resolved
end SmallEigenvalues
