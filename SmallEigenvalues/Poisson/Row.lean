module

public import SmallEigenvalues.Poisson.Positive

/-!
# The lower bound for a Green kernel at points of continuity

A row is specified by its integral against the Laplacian of every
smooth test. The measure in the representation can be a constant
multiple of the Kähler volume, for example the top wedge power.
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

variable {μ : Measure M} {r : M → ℝ} {x y : M}

omit [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M] in
theorem mul_integrable (hr : Integrable r μ) (hf : Continuous f) :
    Integrable (fun z => r z * f z) μ :=
  integrableOn_univ.mp (hr.integrableOn.mul_continuousOn hf.continuousOn isCompact_univ)

structure Row (g : KahlerForm n M) (μ : Measure M) (x : M) (r : M → ℝ) : Prop where
  finite : Integrable r μ
  zero : (∫ z, r z ∂μ) = 0
  test : ∀ v, Smooth n v → (∫ z, r z * g.laplacian v z ∂μ) = (⨍ z, v z ∂g.volume) - v x

omit [ConnectedSpace M] in
theorem Row.represents (hr : Row g μ x r) (hu : Strong g f u) (hf : Continuous f) :
    (∫ z, r z * f z ∂μ) = u x := by
  have h := hr.test _ hu.smooth
  simp_rw [hu.equation, mul_sub] at h
  rw [integral_sub (hr.finite.mul_const _) (mul_integrable hr.finite hf), integral_mul_const,
    hr.zero, average_eq _ u, hu.zero, smul_zero, zero_mul, zero_sub, zero_sub, neg_inj] at h
  exact h

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [ConnectedSpace M] in
theorem lower_of_smooth (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {r : M → ℝ} {y : M}
    (hr : Integrable r μ) (hy : ContinuousAt r y)
    (h : ∀ f, Smooth n f → 0 ≤ f → b * (∫ z, f z ∂μ) ≤ ∫ z, r z * f z ∂μ) :
    b ≤ r y := by
  by_contra! hl
  obtain ⟨c, hc, hc'⟩ := exists_between hl
  obtain ⟨U, hu, ho, hy'⟩ := mem_nhds_iff.mp (hy.eventually (gt_mem_nhds hc))
  obtain ⟨f, hs, hf, h₀⟩ := ho.exists_contMDiff_support_eq
    (n := ⊤) 𝓘(ℝ, EuclideanSpace ℂ (Fin n))
  have hi : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hp := integral_pos_of_integrable_nonneg_ne_zero hf.continuous hi h₀
    (show f y ≠ 0 from Function.mem_support.mp (hs.symm ▸ hy' : y ∈ Function.support f))
  have he : (∫ z, r z * f z ∂μ) ≤ c * ∫ z, f z ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono (mul_integrable hr hf.continuous) (hi.const_mul c)
    intro z
    by_cases hz : f z = 0
    · simp [hz]
    have hl' : r z < c := hu (hs ▸ (Function.mem_support.mpr hz) : z ∈ U)
    exact mul_le_mul_of_nonneg_right hl'.le (h₀ z)
  exact (mul_lt_mul_of_pos_right hc' hp).not_ge ((h f hf h₀).trans he)

theorem Control.row_lower (H : Control g L α A) (hr : Row g μ x r)
    (hμ : ∀ f : M → ℝ, (⨍ z, f z ∂g.volume) = ⨍ z, f z ∂μ)
    (hy : ContinuousAt r y) :
    -(6 / gapConstant n α A * L) / μ.real univ ≤ r y := by
  apply lower_of_smooth n hr.finite hy
  intro f hf h₀
  obtain ⟨u, hu⟩ := solve g hf
  rw [hr.represents hu hf.continuous]
  have h := H.lower hu hf.continuous h₀ x
  rw [hμ, average_eq, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

end SmallEigenvalues.Poisson
