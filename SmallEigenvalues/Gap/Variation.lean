module

public import SmallEigenvalues.Gap.Integral
public import SmallEigenvalues.Gap.Poincare

/-!
# A uniform Poincaré estimate from the global Dirichlet energy
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

namespace Patch

variable (P : Patch D m)

variable [IsManifold 𝓘(ℂ, E) ω X]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty (level D.π (t ^ m))] (G : MetricFibre D (t ^ m))
    {K : Set (Space n)}

local notation "M" => level D.π (t ^ m)
local notation "U" => ball (0 : Space n) 1
local notation "V" => closedBall (0 : Space n) 2

open _root_.Sobolev.Euclidean

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem smooth (ht : P.parameter t ∈ closedBall 0 P.r) {u : M → ℝ}
    (hu : let := G.atlas; let := G.manifold; Smooth n u) (z : Space n) (hz : z ∈ V) :
    ContDiffAt ℝ ∞ (u ∘ P.lift t) z := by
  let := G.atlas
  let := G.manifold
  exact G.realizes.smooth_parameter (P.param (P.in_domain ht hz)) (u := u) hu

private theorem weighted_le (ht : P.parameter t ∈ closedBall 0 P.r) {C : ℝ} (hc : 0 < C)
    {f : M → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) {v : Space n → ℝ}
    (hcont : ContinuousOn v V)
    (hb : ∀ z ∈ U, v z ≤ C * (P.B.box.density P.V (P.parameter t, z) * f (P.lift t z))) :
    (∫ z in U, v z) ≤ C * ∫ x, f x ∂G.volume := by
  let := G.compact
  let : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  have hg : Integrable f G.volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle := setIntegral_le_integral (s := P.lift t '' U) hg (Eventually.of_forall hf₀)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hc.le)
  rw [P.integrate G ht measurableSet_ball unit_sub f hf hf₀, ← integral_const_mul]
  have hi := (hcont.integrableOn_compact (μ := volume)
    (isCompact_closedBall _ _)).mono_set unit_sub
  have hj := ((P.continuous_density ht f hf).integrableOn_compact (μ := volume)
    (isCompact_closedBall _ _)).mono_set unit_sub
  exact setIntegral_mono_on hi (hj.const_mul C) measurableSet_ball hb

theorem derivative (ht : P.parameter t ∈ closedBall 0 P.r) {u : M → ℝ}
    (hu : let := G.atlas; let := G.manifold; Smooth n u)
    {C : ℝ} (hc : 0 < C) (hb : ∀ w ∈ P.cylinder, ∀ L : Space n →L[ℝ] ℝ,
      ‖L‖ ^ 2 ≤ C * dirichlet (P.B.box.matrix P.V w) L) :
    (∫ z in U, ‖fderiv ℝ (u ∘ P.lift t) z‖ ^ 2) ≤ C * G.energy u := by
  let := G.atlas
  let := G.manifold
  have hf : Continuous (G.g.gradNormSq u) := (G.g.contMDiff_gradNormSq hu).continuous
  have hcont : ContinuousOn (fderiv ℝ (u ∘ P.lift t)) V :=
    fun z hz => ((P.smooth G ht (u := u) hu z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hb' (z) (hz : z ∈ U) :
      ‖fderiv ℝ (u ∘ P.lift t) z‖ ^ 2 ≤ C *
        (P.B.box.density P.V (P.parameter t, z) * G.g.gradNormSq u (P.lift t z)) :=
    (hb (P.parameter t, z) ⟨ht, unit_sub hz⟩ (fderiv ℝ (u ∘ P.lift t) z)).trans_eq
      (congrArg (C * ·) (P.energy_identity G ht (unit_sub hz) (u := u) hu).symm)
  have hv : ContinuousOn (fun z => ‖fderiv ℝ (u ∘ P.lift t) z‖ ^ 2) V := hcont.norm.pow 2
  exact P.weighted_le G ht hc hf (G.g.gradNormSq_nonneg u) hv hb'

/-- The average in the parameter ball is taken with respect to Lebesgue
measure. The total energy on the right uses the original Kähler metric. -/
theorem variation (hn : 0 < n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℂ, ∀ [Nonempty (level D.π (t ^ m))],
    ∀ G : MetricFibre D (t ^ m), P.parameter t ∈ closedBall 0 P.r →
    ∀ u : level D.π (t ^ m) → ℝ, (let := G.atlas; let := G.manifold; Smooth n u) →
      (∫ z in U, (u (P.lift t z) - ⨍ w in U, u (P.lift t w)) ^ 2) ≤ A * G.energy u := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, hc, hb⟩ := P.energy_bound
  refine ⟨poincareConstant (Module.finrank ℝ (Space n)) ^ 2 * C, by positivity,
    fun t _ G ht u hu => ?_⟩
  rw [mul_assoc]
  exact (poincare (P.smooth G ht hu)).trans
    (mul_le_mul_of_nonneg_left (P.derivative G ht hu hc hb) (sq_nonneg _))

end Patch

end SmallEigenvalues.Gap
