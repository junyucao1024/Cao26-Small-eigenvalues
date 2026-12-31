module

public import SmallEigenvalues.Geometry.Poisson
public import SmallEigenvalues.Regular.TopPower
public import SmallEigenvalues.Geometry.Wave
public import SmallEigenvalues.Poisson.Row

/-!
# Weak equations for the actual fibre metric

The reciprocal metric in the coordinate trace is exactly the one
used by the intrinsic operator. The factor n! cancels in the Poisson
equation and is retained in the representation of a Green kernel.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Fibre

namespace MetricFibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ}
    {D : Degeneration E X n} (G : MetricFibre D s)
    {f u v h : level D.π s → ℝ}

theorem trace_iff :
    let := G.atlas
    let := G.manifold
    TraceEq E n D.π D.frames s v h ↔ Smooth n v ∧ ∀ x, G.g.laplacian v x = h x := by
  let := G.atlas
  let := G.manifold
  exact ⟨G.realizes.to_trace, fun ⟨hv, he⟩ => G.realizes.of_trace hv he⟩

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure (level D.π s)}

theorem integral_power (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ)
    (v : level D.π s → ℝ) :
    (∫ x, v x ∂μ) = (n.factorial : ℝ) * ∫ x, v x ∂G.volume := by
  rw [G.topPower_unique hs hμ G.topPower, integral_smul_measure, smul_eq_mul, ENNReal.toReal_natCast]

theorem zero_iff (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ) :
    (∫ x, v x ∂μ) = 0 ↔ (∫ x, v x ∂G.volume) = 0 := by
  rw [G.integral_power hs hμ]
  exact mul_eq_zero.trans (or_iff_right (by exact_mod_cast Nat.factorial_ne_zero n))

include G in
theorem power_open (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ) :
    μ.IsOpenPosMeasure := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  rw [G.topPower_unique hs hμ G.topPower]
  unfold MetricFibre.volume
  exact Measure.isOpenPosMeasure_smul _ (by simp [Nat.factorial_ne_zero])

theorem weak_iff (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ)
    (hf : (∫ x, f x ∂μ) = 0) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    WeakPoisson E n D.π D.frames s μ f u ↔ Poisson.Weak G.g f u := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hm : (⨍ x, f x ∂G.g.volume) = 0 := by
    rw [average_eq, show (∫ x, f x ∂G.g.volume) = 0 from (G.zero_iff hs hμ).mp hf, smul_zero]
  have hc : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  constructor
  · rintro ⟨hu, hz, he⟩
    refine ⟨hu, (G.zero_iff hs hμ).mp hz, fun v hv => ?_⟩
    have he' := he v (G.g.laplacian v) (G.trace_iff.mpr ⟨hv, fun _ => rfl⟩)
    rw [G.integral_power hs hμ, G.integral_power hs hμ, ← mul_neg] at he'
    rw [hm, zero_mul, zero_sub]
    exact mul_left_cancel₀ hc he'
  · intro hu
    refine ⟨hu.continuous, (G.zero_iff hs hμ).mpr hu.zero, fun v h he => ?_⟩
    obtain ⟨hv, hh⟩ := G.trace_iff.mp he
    have he' := hu.test v hv
    rw [hm, zero_mul, zero_sub, funext hh] at he'
    rw [G.integral_power hs hμ, G.integral_power hs hμ, ← mul_neg]
    exact congrArg ((n.factorial : ℝ) * ·) he'

theorem row (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ)
    {K : level D.π s → level D.π s → ℝ} (hK : GreenKernel E n D.π D.frames s μ K)
    (x : level D.π s) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    Poisson.Row G.g μ x (K x) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  obtain ⟨hi, _, hz, h⟩ := hK x
  refine ⟨hi, hz, fun v hv => ?_⟩
  have he := h v (G.g.laplacian v) (G.trace_iff.mpr ⟨hv, fun _ => rfl⟩)
  rw [G.probability_eq hs hμ] at he
  exact he

end MetricFibre
end SmallEigenvalues
