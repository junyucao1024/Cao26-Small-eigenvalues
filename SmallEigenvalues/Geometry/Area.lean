module

public import SmallEigenvalues.Geometry.Change
import all CalabiYau.Geometry.Kahler.Volume
import UniformSkoda.TransportMultiplicity

/-!
# Integration on a parametrized part of a fibre

An injective parametrization gives equality. A locally biholomorphic
parametrization gives an upper bound by counting every sheet. The latter
version applies to cyclic covers without a choice of a root.
-/

public section
noncomputable section

open Set Filter ContinuousAlternatingMap MeasureTheory
open UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal ComplexOrder

namespace SmallEigenvalues

open Fibre

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {n : ℕ}
    {q : Space n → level π s} {z : Space n}
    [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {F : Set (Frame X)} {g : KahlerForm n M} {e : M ≃ₜ level π s}
    {V : Frame X} {U K : Set (Space n)}

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

namespace Realizes

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (H : Realizes E F e g)

include H

theorem area_patch (ho : IsOpen U) (hq : ∀ w ∈ U, Param E q w)
    (hv : V ∈ F) (hm : ∀ w ∈ U, (q w).val ∈ V.domain) :
    ∀ z ∈ U, ∃ W, z ∈ W ∧ IsOpen W ∧ W ⊆ U ∧
      MeasurableEmbedding (W.domRestrict (e.symm ∘ q)) ∧
      ∀ f : M → ℝ≥0∞, Measurable f →
        (∫⁻ y in (e.symm ∘ q) '' W, f y ∂g.volume) =
          ∫⁻ w in W, ENNReal.ofReal (jacobian (V.pot ∘ Subtype.val ∘ q) w) *
            f ((e.symm ∘ q) w) := by
  intro z hz
  let p := e.symm ∘ q
  let x := p z
  let t := χ x ∘ p
  have hc : ∀ w ∈ U, ContinuousAt p w := fun w hw =>
    e.symm.continuous.continuousAt.comp (hq w hw).continuousAt
  obtain ⟨r, -, hr⟩ := (hq z hz).2
  have ha : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ t w :=
    (H.holomorphic (hq z hz)).analyticAt.eventually_analyticAt
  have hx : ∀ᶠ w in 𝓝 z, p w ∈ (χ x).source :=
    (hc z hz).eventually ((isOpen_extChartAt_source x).eventually_mem (mem_extChartAt_source x))
  obtain ⟨W, hW, op, hw⟩ := mem_nhds_iff.mp
    ((ho.eventually_mem hz).and (ha.and (hx.and hr)))
  have hs : W ⊆ U := fun _ h => (hW h).1
  have hj : InjOn p W := by
    intro a a' b b' he
    have h := congrArg (r ∘ Subtype.val) (e.symm.injective he)
    exact (hW a').2.2.2.symm.trans (h.trans (hW b').2.2.2)
  have hp : ContinuousOn p W := fun w h => (hc w (hs h)).continuousWithinAt
  refine ⟨W, hw, op, hs, ContinuousOn.measurableEmbedding op.measurableSet hp hj, ?_⟩
  intro f hf
  have hi : p '' W ⊆ (χ x).source := by
    rintro _ ⟨w, h, rfl⟩
    exact (hW h).2.2.1
  have hsub : p '' W ⊆ (chartAt (Space n) x).source := by rwa [extChartAt_source] at hi
  have he : g.volume.restrict (p '' W) = (g.chartVolume x).restrict (p '' W) := by
    rw [← Measure.restrict_restrict_of_subset (μ := g.volume) hsub,
      ← g.chartVolume_restrict_chartSource_eq_volume_restrict x,
      Measure.restrict_restrict_of_subset hsub]
  have hd : ∀ w ∈ W, HasFDerivWithinAt t (fderiv ℝ t w) W w := fun w h =>
    (((hW h).2.1.differentiableAt.restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt
  have hj' : InjOn t W := (χ x).injOn.comp hj fun _ h => (hW h).2.2.1
  rw [he, g.chartVolume_lintegral_U_eq_image x
    (H.open_image op fun w h => hq w (hs h)) hsub hf, ← image_comp,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume op.measurableSet hd hj']
  apply setLIntegral_congr_fun op.measurableSet
  intro w h
  have hh : e.symm (q w) ∈ (χ x).source := (hW h).2.2.1
  change ENNReal.ofReal |(fderiv ℝ t w).det| *
    (ENNReal.ofReal (g.volumeDensityInChart x (χ x (e.symm (q w)))) *
      f ((χ x).symm (χ x (e.symm (q w))))) =
    ENNReal.ofReal (jacobian (V.pot ∘ Subtype.val ∘ q) w) * f (e.symm (q w))
  rw [(χ x).left_inv hh, H.density_change (hq w (hs h)) hh (hW h).2.1 hv (hm w (hs h)),
    ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]


theorem area_le (ho : IsOpen U) (hq : ∀ w ∈ U, Param E q w)
    (hv : V ∈ F) (hm : ∀ w ∈ U, (q w).val ∈ V.domain)
    (hK : MeasurableSet K) (hs : K ⊆ U) :
    MeasurableSet ((e.symm ∘ q) '' K) ∧ ∀ f : M → ℝ≥0∞, Measurable f →
      (∫⁻ y in (e.symm ∘ q) '' K, f y ∂g.volume) ≤
        ∫⁻ w in K, ENNReal.ofReal (jacobian (V.pot ∘ Subtype.val ∘ q) w) *
          f ((e.symm ∘ q) w) := by
  obtain ⟨h, he⟩ := UniformSkoda.lintegral_image_multiplicity_local
    (H.area_patch ho hq hv hm) hK hs
  refine ⟨h, fun f hf => ?_⟩
  rw [he f hf]
  apply setLIntegral_mono' h
  rintro y ⟨w, hw, rfl⟩
  have hi : 1 ≤ (K ∩ (e.symm ∘ q) ⁻¹' {(e.symm ∘ q) w}).encard :=
    one_le_encard_iff_nonempty.mpr ⟨w, hw, rfl⟩
  simpa only [ENat.toENNReal_one, one_mul] using
    mul_le_mul_left (ENat.toENNReal_mono hi) (f ((e.symm ∘ q) w))

theorem area_eq (ho : IsOpen U) (hq : ∀ w ∈ U, Param E q w)
    (hv : V ∈ F) (hm : ∀ w ∈ U, (q w).val ∈ V.domain)
    (hK : MeasurableSet K) (hs : K ⊆ U) (hj : InjOn q K) :
    MeasurableSet ((e.symm ∘ q) '' K) ∧ ∀ f : M → ℝ≥0∞, Measurable f →
      (∫⁻ y in (e.symm ∘ q) '' K, f y ∂g.volume) =
        ∫⁻ w in K, ENNReal.ofReal (jacobian (V.pot ∘ Subtype.val ∘ q) w) *
          f ((e.symm ∘ q) w) := by
  have hi : ∀ y ∈ (e.symm ∘ q) '' K,
      (K ∩ (e.symm ∘ q) ⁻¹' {y}).encard = (1 : ℕ) := by
    rintro _ ⟨w, hw, rfl⟩
    have he : K ∩ (e.symm ∘ q) ⁻¹' {(e.symm ∘ q) w} = {w} := by
      ext v
      exact ⟨fun h => hj h.1 hw (e.symm.injective h.2), fun h => by
        rw [mem_singleton_iff.mp h]; exact ⟨hw, rfl⟩⟩
    rw [he, encard_singleton, Nat.cast_one]
  obtain ⟨h, he⟩ := UniformSkoda.lintegral_image_of_constant_multiplicity
    (H.area_patch ho hq hv hm) hi hK hs
  exact ⟨h, fun f hf => by simpa using (he f hf).symm⟩

end Realizes
end SmallEigenvalues
