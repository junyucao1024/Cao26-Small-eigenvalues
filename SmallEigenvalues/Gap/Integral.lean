module

public import SmallEigenvalues.Gap.Uniform
public import SmallEigenvalues.Regular.Trial

/-!
# Volume and energy comparisons on ordinary sheets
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

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] [MeasurableSpace X] [BorelSpace X] in
theorem unit_sub : U ⊆ V := ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_density (ht : P.parameter t ∈ closedBall 0 P.r)
    (f : M → ℝ) (hf : Continuous f) :
    ContinuousOn (fun z => P.B.box.density P.V (P.parameter t, z) * f (P.lift t z)) V := by
  intro z hz
  have hd := P.B.box.density_continuous D.kahler P.frame (P.tube _ ht _ hz)
  exact ((hd.comp (continuousAt_const.prodMk continuousAt_id)).mul
    (hf.continuousAt.comp (P.param (P.in_domain ht hz)).continuousAt)).continuousWithinAt

theorem integrate (ht : P.parameter t ∈ closedBall 0 P.r)
    (hk : MeasurableSet K) (hs : K ⊆ V) (f : M → ℝ) (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x) :
    (∫ x in P.lift t '' K, f x ∂G.volume) =
      ∫ z in K, P.B.box.density P.V (P.parameter t, z) * f (P.lift t z) := by
  have he (z) (hz : z ∈ K) := P.tube _ ht _ (hs hz)
  have hp (z) (hz : z ∈ K) := P.B.box.density_pos D.kahler P.frame (he z hz)
  have hq (z) (hz : z ∈ P.B.box.domain (P.parameter t)) := P.lift_eq hz
  have hc := P.continuous_density ht f hf
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h₀) hf.aestronglyMeasurable,
    G.integral_slice P.B.box hq P.frame hk he _ hf.measurable.ennreal_ofReal,
    integral_eq_lintegral_of_nonneg_ae _ ((hc.mono hs).aestronglyMeasurable hk)]
  · refine congrArg ENNReal.toReal (setLIntegral_congr_fun hk fun z hz => ?_)
    exact (ENNReal.ofReal_mul (hp z hz).le).symm
  exact (ae_restrict_mem hk).mono fun z hz => mul_nonneg (hp z hz).le (h₀ _)

theorem compare :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : ℂ, ∀ [Nonempty (level D.π (t ^ m))],
    ∀ G : MetricFibre D (t ^ m), P.parameter t ∈ closedBall 0 P.r →
    ∀ K : Set (Space n), IsOpen K → K ⊆ U →
    ∀ f : level D.π (t ^ m) → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      a * (∫ z in K, f (P.lift t z)) ≤ (∫ x in P.lift t '' K, f x ∂G.volume) ∧
      (∫ x in P.lift t '' K, f x ∂G.volume) ≤ b * ∫ z in K, f (P.lift t z) := by
  obtain ⟨a, b, ha, hb, hh⟩ := P.density_bounds
  refine ⟨a, b, ha, hb, fun t _ G ht K hk hs f hf h₀ => ?_⟩
  have hk' := hs.trans unit_sub
  have hi := ((P.continuous_density ht f hf).integrableOn_compact (μ := volume)
    (isCompact_closedBall _ _)).mono_set hk'
  have hcont : ContinuousOn (f ∘ P.lift t) V :=
    fun z hz => (hf.continuousAt.comp (P.param (P.in_domain ht hz)).continuousAt).continuousWithinAt
  have hj := (hcont.integrableOn_compact (μ := volume) (isCompact_closedBall _ _)).mono_set hk'
  rw [P.integrate G ht hk.measurableSet hk' f hf h₀, ← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on (hj.const_mul _) hi hk.measurableSet fun z hz =>
      mul_le_mul_of_nonneg_right (hh _ ⟨ht, hk' hz⟩).1 (h₀ _),
    setIntegral_mono_on hi (hj.const_mul _) hk.measurableSet fun z hz =>
      mul_le_mul_of_nonneg_right (hh _ ⟨ht, hk' hz⟩).2 (h₀ _)⟩

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem energy_identity (ht : P.parameter t ∈ closedBall 0 P.r) (hz : z ∈ V)
    {u : M → ℝ} (hu : let := G.atlas; let := G.manifold; Smooth n u) :
    let := G.atlas
    let := G.manifold
    P.B.box.density P.V (P.parameter t, z) * G.g.gradNormSq u (P.lift t z) =
      dirichlet (P.B.box.matrix P.V (P.parameter t, z)) (fderiv ℝ (u ∘ P.lift t) z) := by
  let := G.atlas
  let := G.manifold
  have h := P.in_domain ht hz
  have he : P.V.pot ∘ Subtype.val ∘ P.lift t =ᶠ[𝓝 z] P.B.box.potential P.V (P.parameter t) := by
    filter_upwards [(P.B.box.isOpen_domain _).eventually_mem h] with w hw
    exact congrArg P.V.pot (P.lift_eq hw)
  have hm : (P.lift t z).val ∈ P.V.domain := by
    rw [P.lift_eq h]; exact (P.tube _ ht _ hz).2
  have hh := G.realizes.energy_density (P.param h) P.frame hm (u := u) hu
  rw [jacobian, ddbar_congr he] at hh
  exact hh

end Patch

end SmallEigenvalues.Gap
