module

public import SmallEigenvalues.Lower.Skoda
public import SmallEigenvalues.Lower.Eigenfunction
import Mathlib.Tactic

/-!
# Passing from singular Skoda integrability to a smooth moment

The two conventional volume measures can differ by a constant on each fibre.
Normalizing first removes this constant before passing to real integrals.
-/

public section
noncomputable section

open Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped ContDiff ENNReal Manifold

namespace SmallEigenvalues

theorem integral_le_of_normalized {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasure μ] {f : M → ℝ} {A : ℝ} (hm : μ univ ≠ 0) (hA : 0 ≤ A)
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂normalizedMeasure μ) ≤ ENNReal.ofReal A) :
    ∫ x, f x ∂μ ≤ A * μ.real univ := by
  rw [normalizedMeasure, lintegral_smul_measure, smul_eq_mul] at h
  have hb := mul_le_mul' (le_refl (μ univ)) h
  rw [← mul_assoc, ENNReal.mul_inv_cancel hm (measure_ne_top _ _), one_mul, mul_comm (μ univ)] at hb
  have ht := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA] at ht
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp) hf.aestronglyMeasurable]
  exact ht

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {g : KahlerForm n M} {α A L : ℝ}

/-- The only smooth test functions needed in the comparison are normalized
strict potentials. -/
theorem skodaMoment_of_integrability (hA : 0 < A)
    (h : ∀ ψ : M → ℝ, g.IsPotential ψ → (∀ x, ψ x ≤ 0) → (∃ x, ψ x = 0) →
      (∫⁻ x, Skoda.exponentialWeight α ((ψ x / L : ℝ) : EReal) ∂normalizedMeasure g.volume)
        ≤ ENNReal.ofReal A) : SkodaMoment g L α A := by
  intro ψ hψ h0 hx
  have he := h ψ hψ h0 hx
  simp only [Skoda.exponentialWeight_coe] at he
  have : Nonempty M := ⟨hx.choose⟩
  have hcont := hψ.1.continuous
  exact integral_le_of_normalized (isOpen_univ.measure_pos _ univ_nonempty).ne' hA.le
    (by fun_prop) (fun _ => (Real.exp_pos _).le) he

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X] [BorelSpace X] {t : ℂ}

theorem fibreProbability_eq_of_top_wedge {G : S.AmbientMetric}
    {μ : Measure (S.fibre t)} {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (h : G.volume t = c • μ.map Subtype.val) :
    fibreProbability G t = normalizedMeasure μ := by
  have hEmb := S.measurableEmbedding_fibre t
  rw [fibreProbability, h, normalizedMeasure_smul _ hc hc',
    ← normalizedMeasure_map hEmb.measurable.aemeasurable, hEmb.comap_map]

end SmallEigenvalues
