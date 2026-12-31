module

public import SmallEigenvalues.Lower.Skoda

/-!
# The intrinsic local formula for the fibre measure

The matrix is determined by the real Levi form of a restricted potential.
The graph uses the usual Cartesian Lebesgue measure, so the density of the
top power of i∂∂̄ is 2^n n! times the complex Hessian determinant.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric Matrix
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ENNReal

namespace SmallEigenvalues

-- Match the coercions of the Mathlib-only statement.
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace
attribute [local instance 2000] NormedField.toNormedCommRing

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X] {t : ℂ}

/-- The measure is carried by the fibre. In every adapted graph chart it
is the top wedge of the complex Hessian of any local potential. -/
@[expose] def IsTopWedge (S : Family E X I d) (t : ℂ) (μ : Measure X) : Prop :=
  μ (S.fibre t)ᶜ = 0 ∧ ∀ P : S.Polydisc,
    ∃ H : (Fin (d - 1) → ℂ) → Matrix (Fin (d - 1)) (Fin (d - 1)) ℂ,
      (∀ z ∈ P.graphDomain t, (H z).IsHermitian ∧
        ∀ V ∈ S.frames, P.graphParam t z ∈ V.domain → ∀ v,
          levi (V.pot ∘ P.graphParam t) z v = 4 * matrixLength (H z) v) ∧
      ∀ B, MeasurableSet B → B ⊆ P.graphDomain t → ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in P.graphParam t '' B, f x ∂μ) =
          ∫⁻ z in B, ENNReal.ofReal ((2 : ℝ)^(d - 1) * (d - 1).factorial * (H z).det.re) *
            f (P.graphParam t z)

omit [MeasurableSpace X] in
/-- The metric pulled back by the graph has the required Levi form. -/
theorem graphGram_levi (h : S.KahlerPotentials) (P : S.Polydisc)
    {z : Fin (d - 1) → ℂ} (hz : z ∈ P.graphDomain t) {V : Frame X} (hv : V ∈ S.frames)
    (hm : P.graphParam t z ∈ V.domain) (v : Fin (d - 1) → ℂ) :
    levi (V.pot ∘ P.graphParam t) z v = 4 * matrixLength (h.metric.graphGram P t z) v := by
  have hz' := ball_subset_closedBall (P.graph_mem hz)
  have hf := (h.smooth P V hv _ hz' hm).of_le (m := 2) (by simp)
  change levi ((V.pot ∘ P.map) ∘ P.graph t) z v = _
  rw [levi_comp hf (P.analyticAt_graph hz).contDiffAt, h.length_eq P hz' hv hm]
  simp only [Family.AmbientMetric.graphGram, pullGram, matrixLength,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    LinearMap.toMatrix'_mulVec]
  rfl

open scoped ComplexOrder in
theorem isTopWedge_iff (h : S.KahlerPotentials) {μ : Measure X} :
    IsTopWedge S t μ ↔ h.metric.IsVolumeAt t μ := by
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨hs, ?_⟩
    rintro _ ⟨P, rfl⟩ B hB hb f hf
    obtain ⟨H, hl, hint⟩ := hc P
    refine (hint B hB hb f hf).trans (setLIntegral_congr_fun hB fun z hz => ?_)
    obtain ⟨V, hv, hm⟩ := h.cover (P.graphParam t z)
    have he : H z = h.metric.graphGram P t z := by
      apply Kahler.ext_length (hl z (hb hz)).1 (h.metric.graphGram_posDef P (hb hz)).isHermitian
      intro v
      exact mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
        (((hl z (hb hz)).2 V hv hm v).symm.trans (graphGram_levi h P (hb hz) hv hm v))
    rw [he, h.metric.volumeChart_norm_sq P (hb hz)]
    rfl
  · intro hμ
    refine ⟨hμ.support, fun P => ⟨h.metric.graphGram P t, fun z hz =>
      ⟨(h.metric.graphGram_posDef P hz).isHermitian,
        fun _ hv hm => graphGram_levi h P hz hv hm⟩, ?_⟩⟩
    intro B hB hb f hf
    refine (VolumeChart.IsVolume.integral hμ _ (h.metric.volumeChart_mem P t)
      B hB hb f hf).trans (setLIntegral_congr_fun hB fun z hz => ?_)
    rw [h.metric.volumeChart_norm_sq P (hb hz)]
    rfl

variable [BorelSpace X]

/-- Existence and uniqueness of the top wedge and a uniform rescaled
Skoda estimate for its probability normalization on the nearby fibres. -/
theorem uniform_integrability (S : Family E X I d) (h : S.KahlerPotentials)
    (hne : (S.fibre 0).Nonempty) :
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ 0 < C ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      (∃! μ : Measure X, IsTopWedge S t μ) ∧
      ∀ μ : Measure X, IsTopWedge S t μ →
        let ν := (normalizedMeasure μ).comap (Subtype.val : S.fibre t → X)
        IsProbabilityMeasure ν ∧
        ∀ u : S.fibre t → EReal, S.FibreNormalized t u →
          (∫⁻ x, Skoda.exponentialWeight α (u x) ∂ν) ≤ ENNReal.ofReal C := by
  obtain ⟨δ, α, C, hδ, hα, hC, hb⟩ := rescaled_skoda_snc h hne
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (h.metric.eventually_existsUnique_volume.and h.metric.eventually_isVolumeAt))
  refine ⟨min r δ, α, C, lt_min hr hδ, hα, hC, fun t ht ht' => ?_⟩
  obtain ⟨hu, hvol⟩ := hr' (y := t)
    (by rw [dist_zero_right]; exact (lt_min_iff.mp ht').1) (norm_pos_iff.mp ht)
  simp_rw [isTopWedge_iff h]
  refine ⟨hu, fun μ hμ => ?_⟩
  rw [hu.unique hμ hvol]
  exact hb t ht (lt_min_iff.mp ht').2

end SmallEigenvalues
