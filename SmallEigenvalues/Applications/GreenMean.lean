module

public import SmallEigenvalues.Applications.Normalization
public import SmallEigenvalues.Applications.Representation
public import SmallEigenvalues.Green.Shift
public import SmallEigenvalues.Heat.Scaling
public import SmallEigenvalues.PSH.Barrier
public import SmallEigenvalues.PSH.Fibre
public import SmallEigenvalues.PSH.Limit

/-!
# Mean deficit from the lower Green bound

The Laplacian uses the volume normalized by n!, while the statement
uses the top power. The Green row acquires a factor of n! and the mass
loses the same factor. The argument applies at each finite truncation
and passes to the limit with a bound independent of the truncation.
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

omit [SecondCountableTopology X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem MetricFibre.probability {D : Degeneration E X n} {s : ℂ} (G : MetricFibre D s) :
    IsProbabilityMeasure (normalizedMeasure G.volume) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  unfold MetricFibre.volume
  exact normalizedMeasure_probability (isOpen_univ.measure_pos _ univ_nonempty)
    (measure_lt_top _ _)

namespace MetricFibre

variable {D : Degeneration E X n} {s : ℂ} (G : MetricFibre D s)
    {μ : Measure (level D.π s)} {K : level D.π s → level D.π s → ℝ}
    {v : level D.π s → EReal} {B R : ℝ}

omit [SecondCountableTopology X] in
theorem cut_mean (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ)
    (hK : GreenKernel E n D.π D.frames s μ K) (hr : ∀ x y, -R ≤ K x y)
    (hb : 0 < B) (hv : NormalizedPotential E D.π D.frames s (1 / B) v) (k : ℕ) :
    -(∫ x, PSH.cut v k x ∂normalizedMeasure G.volume) ≤ B * n * R * μ.real univ := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  obtain ⟨x, hx⟩ := hv.maximum
  let J := fun x y => (n.factorial : ℝ) * K x y
  have hj (x) : Poisson.Row G.g G.g.volume x (J x) := by
    have h := G.row hs hμ hK x
    rw [G.topPower_unique hs hμ G.topPower] at h
    exact Heat.scale_row h
  have hl (x y) : -((n.factorial : ℝ) * R) ≤ J x y := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (hr x y) (by positivity)
  have hp : PSH.LocalBounds G.g (PSH.cut v k) B := PSH.local_bounds G.realizes hb hv k
  have he := hp.green (PSH.cut_integrable hv.1 hv.nonpos k G.g.volume)
    (PSH.cut_upper hv.1 hv.nonpos k) hj hl x
  rw [PSH.cut_zero hx] at he
  have hm := G.integral_power hs hμ (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at hm
  change -(⨍ y, PSH.cut v k y ∂G.g.volume) ≤ _
  rw [hm]
  unfold volume
  linarith

end MetricFibre

omit [SecondCountableTopology X] in
/-- Fixed-fibre estimate, with the dependence on the lower Hessian
bound, dimension, Green bound and total mass explicit. -/
theorem psh_mean_of_green (hn : 0 < n) {θ : LeviBound E X} {B : ℝ} (hb : 0 < B)
    (hθ : ∀ x ∈ D.π ⁻¹' closedBall 0 (1 / 2), θ.Dominates D x B)
    {s : ℂ} (hs : s ≠ 0) (ht : ‖s‖ ≤ 1 / 2)
    {μ} (hμ : TopPower E n D.π D.frames s μ) {R : ℝ} (hR : 0 ≤ R)
    (hr : ∀ K, GreenKernel E n D.π D.frames s μ K → ∀ x y, x ≠ y → -R ≤ K x y)
    {u} (h : RelativePsh E D.π θ s u) :
    ∃ m : ℝ, sSup (range u) = m ∧ (∀ᵐ x ∂normalizedMeasure μ, u x ≠ ⊥) ∧
      Integrable (fun x => (u x).toReal) (normalizedMeasure μ) ∧
      -(B * n * R * μ.real univ) ≤ (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ∧
      (∫ x, (u x).toReal ∂normalizedMeasure μ) - m ≤ 0 := by
  obtain ⟨G⟩ := D.metric hs (half_lt_one ht)
  let := G.compact
  let := G.probability
  obtain ⟨m, hm, he⟩ := h.maximum (D := D)
  have hv := h.center hθ ht hm he
  obtain ⟨K, hK, h₀, _⟩ := green_function D hn hs (half_lt_one ht) hμ
  refine ⟨m, hm, ?_⟩
  rw [G.probability_eq hs hμ]
  exact PSH.limit h.1.measurable (fun x => (le_sSup (mem_range_self x)).trans_eq hm)
    hv.1 hv.nonpos (fun _ => rfl) (by positivity)
    (G.cut_mean hs hμ hK (Green.extend_lower hR h₀ (hr K hK)) hb hv)

end SmallEigenvalues
