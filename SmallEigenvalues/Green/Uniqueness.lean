module

public import SmallEigenvalues.Poisson.Row

/-!
# Uniqueness of the normalized kernel off the pole

Green functions with the same pole agree wherever they are both
continuous. Test their difference on nonnegative smooth functions.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Poisson

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : KahlerForm n M} {f h u v : M → ℝ} {L α A b : ℝ}

variable {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {x y : M} {r q : M → ℝ}

theorem Row.le (hr : Row g μ x r) (hq : Row g μ x q)
    (hc : ContinuousAt r y) (hd : ContinuousAt q y) : r y ≤ q y := by
  apply sub_nonneg.mp
  refine lower_of_smooth n (r := fun z => q z - r z)
    (hq.finite.sub hr.finite) (hd.sub hc) ?_
  intro f hf _
  simp_rw [sub_mul]
  obtain ⟨u, hu⟩ := solve g hf
  rw [integral_sub (mul_integrable hq.finite hf.continuous)
    (mul_integrable hr.finite hf.continuous), hq.represents hu hf.continuous,
    hr.represents hu hf.continuous, zero_mul, sub_self]

theorem Row.unique (hr : Row g μ x r) (hq : Row g μ x q)
    (hc : ContinuousAt r y) (hd : ContinuousAt q y) : r y = q y :=
  (hr.le hq hc hd).antisymm (hq.le hr hd hc)

end SmallEigenvalues.Poisson
