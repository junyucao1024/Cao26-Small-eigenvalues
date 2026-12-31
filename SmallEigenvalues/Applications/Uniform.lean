module

public import SmallEigenvalues.Applications.Mean
public import SmallEigenvalues.Applications.Poisson
public import SmallEigenvalues.Applications.Poincare
public import SmallEigenvalues.Applications.Sobolev

/-!
# Uniform estimates when the normalized central fibre is irreducible

At N = 1 there are no positive low modes. The time-split bound for
the truncated Green kernel directly gives a uniform bound for the full
Green kernel, even when the original central fibre has multiplicity.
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

/-- Poincaré in real gradient normalization. -/
theorem uniform_poincare (hn : 0 < n) (hN : Central.count E D.π = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u : level D.π s → ℝ,
        (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
          ContDiffAt ℝ ∞ (u ∘ q) z) →
        ∃! e, RealGradientSq E n D.π D.frames s u e ∧
          √(deviation μ u) ≤ C * √(∫ x, e x ∂μ) := by
  obtain ⟨γ, hg, hγ⟩ := uniform_spectral_gap D hn
  rw [hN] at hγ
  refine ⟨√((2 * γ)⁻¹), by positivity, fun s hs ht μ hμ u hu => ?_⟩
  obtain ⟨G⟩ := D.metric hs (half_lt_one ht)
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hv : Smooth n u := fun x => contMDiffAt_iff_source.mpr
    (hu _ _ (G.realizes.param x)).contMDiffAt.contMDiffWithinAt
  let e := fun x => 2 * G.g.gradNormSq u x
  refine ⟨e, ⟨(G.gradient_iff hv).mpr rfl, ?_⟩, fun f hf => (G.gradient_iff hv).mp hf.1⟩
  have he := (poincare D hn hs (half_lt_one ht) hμ).1 u (G.g.laplacian u)
    (G.trace_iff.mpr ⟨hv, fun _ => rfl⟩)
  have hd : 0 ≤ deviation μ u := integral_nonneg fun _ => sq_nonneg _
  have hl := (mul_le_mul_of_nonneg_right (hγ s hs ht) hd).trans he
  rw [G.integral_power hs hμ] at hl
  unfold MetricFibre.volume at hl
  rw [G.g.integral_mul_laplacian_self hv, mul_neg, neg_neg] at hl
  rw [← Real.sqrt_mul (by positivity), G.integral_power hs hμ]
  unfold MetricFibre.volume e
  rw [integral_const_mul]
  apply Real.sqrt_le_sqrt
  rw [le_inv_mul_iff₀ (by positivity)]
  linarith

/-- Uniform Green lower bound from the high modes alone. -/
theorem uniform_green (hn : 0 < n) (hN : Central.count E D.π = 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∀ x y, x ≠ y → -R ≤ K x y := by
  obtain ⟨γ, U, T, A, hg, _, hT, _, hw⟩ := green_split D hn
  refine ⟨U ^ 2 + T / γ, by positivity, fun s hs ht μ hμ K hK x y hxy => ?_⟩
  obtain ⟨_, Φ, _, _, _, _, h⟩ := hw s hs ht μ hμ
  obtain ⟨_, _, he, _, _, _, _, hl⟩ := (h K hK).1.2.2.2 x y hxy
  rw [he]
  simpa only [hN, Finset.Ico_self, Finset.sum_empty, zero_add, Nat.cast_one, one_mul] using hl

/-- No logarithmic loss in the singular mean estimate. -/
theorem uniform_psh_mean (hn : 0 < n) (hN : Central.count E D.π = 1) (θ : LeviBound E X) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u, RelativePsh E D.π θ s u →
      ∃ m : ℝ, sSup (range u) = m ∧ (∀ᵐ x ∂normalizedMeasure μ, u x ≠ ⊥) ∧
        Integrable (fun x => (u x).toReal) (normalizedMeasure μ) ∧
        -C ≤ (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ∧
        (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ≤ 0 := by
  obtain ⟨B, hb, hθ⟩ := θ.uniform D
  obtain ⟨V, hv, hc⟩ := fibre_volume D (D.kahler.relative n D.π)
  obtain ⟨R, hR, hr⟩ := uniform_green D hn hN
  refine ⟨B * n * R * V, by positivity, fun s hs ht μ hμ u hu => ?_⟩
  have he := psh_mean_of_green D hn hb hθ hs ht hμ hR.le (hr s hs ht μ hμ) hu
  rw [Measure.real, (hc s hs (half_lt_one ht)).2 μ hμ, ENNReal.toReal_ofReal hv.le] at he
  exact he

/-- The mean-zero Poisson inverse has bounded sup norm independent of s. -/
theorem uniform_poisson (hn : 0 < n) (hN : Central.count E D.π = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ f : level D.π s → ℝ, Continuous f → (∫ x, f x ∂μ) = 0 →
        (∃! u, WeakPoisson E n D.π D.frames s μ f u) ∧
        ∀ u, WeakPoisson E n D.π D.frames s μ f u →
          sSup (range fun x => |u x|) ≤
            C * sSup (range fun x => |f x|) := by
  obtain ⟨V, hv, hc⟩ := fibre_volume D (D.kahler.relative n D.π)
  obtain ⟨R, hR, hr⟩ := uniform_green D hn hN
  refine ⟨R * V, mul_pos hR hv, fun s hs ht μ hμ => ?_⟩
  have hm := (hc s hs (half_lt_one ht)).2 μ hμ
  let : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have he := poisson_of_green D hn hs (half_lt_one ht) hμ hR.le (hr s hs ht μ hμ)
  rw [Measure.real, hm, ENNReal.toReal_ofReal hv.le] at he
  exact he

end SmallEigenvalues
