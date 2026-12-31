module

public import SmallEigenvalues.PSH.Patch
public import SmallEigenvalues.Green.Volume

/-!
# Null sets in a holomorphic fibre coordinate

An equivalence of null sets is needed twice, for convergence of the
mollifications and for recovering pointwise bounds at every centre.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace PshLines
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.PSH

open Fibre

variable {n : ℕ} {z : Space n} {U : Set (Space n)} {f : Space n → ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℂ, Space n) ω M] {g : KahlerForm n M} {u ψ : M → ℝ} {B : ℝ}

local notation "χ" => chartAt (Space n)

theorem measurable_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {U : Set X} {q : X → Y} {A : Set Y} (ho : IsOpen U) (hq : ContinuousOn q U)
    (ha : MeasurableSet A) : MeasurableSet (U ∩ q ⁻¹' A) := by
  have h := (MeasurableEmbedding.subtypeVal ho.measurableSet).measurableSet_image'
    ((continuousOn_iff_continuous_domRestrict.mp hq).measurable ha)
  convert h using 1
  ext x
  simp [and_comm]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

private theorem chart_zero (g : KahlerForm n M) (c : M) {A : Set M} (hm : MeasurableSet A)
    (hs : A ⊆ (χ c).source) : g.volume A = 0 ↔ volume (χ c '' A) = 0 := by
  have he : χ c '' A = (χ c).target ∩ (χ c).symm ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(χ c).map_source (hs hx), show (χ c).symm (χ c x) ∈ A by
        rwa [(χ c).left_inv (hs hx)]⟩
    · exact fun h => ⟨_, h.2, (χ c).right_inv h.1⟩
  have ht : χ c '' A ⊆ (χ c).target := he ▸ inter_subset_left
  have ha : MeasurableSet (χ c '' A) := he ▸ measurable_preimage
    (χ c).open_target (χ c).continuousOn_symm hm
  rw [g.volume_apply_of_subset_source c hm hs]
  change (∫⁻ z in χ c '' A, ENNReal.ofReal (g.volumeDensityInChart c z)) = 0 ↔ _
  constructor
  · have hi := ((Green.density_continuous g c).mono ht).aestronglyMeasurable (μ := volume) ha
    intro h
    have hz := (lintegral_eq_zero_iff' hi.aemeasurable.ennreal_ofReal).mp h
    have hh : ∀ᵐ z ∂volume.restrict (χ c '' A), False := by
      filter_upwards [hz, ae_restrict_mem ha] with z h₀ h₁
      have hp := g.volumeDensityInChart_pos c (Green.to_extended c (ht h₁))
      exact (ENNReal.ofReal_pos.mpr hp).ne' h₀
    simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hh
  · intro h
    rw [Measure.restrict_eq_zero.mpr h, lintegral_zero_measure]

theorem chart_ae (g : KahlerForm n M) (c : M) {p : Space n → Prop}
    (hp : ∀ᵐ z ∂volume, p z) : ∀ᵐ x ∂g.volume, x ∈ (χ c).source → p (χ c x) := by
  obtain ⟨A, ha, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  rw [ae_iff]
  apply measure_mono_null (t := (χ c).source ∩ (χ c) ⁻¹' A)
  · intro x hx
    simp only [mem_ofPred_eq, not_forall] at hx
    obtain ⟨h₁, h₂⟩ := hx
    exact ⟨h₁, ha h₂⟩
  rw [chart_zero g c (measurable_preimage (χ c).open_source (χ c).continuousOn hm)
    inter_subset_left]
  exact measure_mono_null (by rintro _ ⟨_, h, rfl⟩; exact h.2) hz

theorem inverse_ae (g : KahlerForm n M) (c : M) (hs : U ⊆ (χ c).target)
    {p : M → Prop} (hp : ∀ᵐ x ∂g.volume, p x) :
    ∀ᵐ z ∂volume.restrict U, p ((χ c).symm z) := by
  obtain ⟨A, ha, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let W := A ∩ (χ c).source
  have he : volume (χ c '' W) = 0 :=
    (chart_zero g c (hm.inter (χ c).open_source.measurableSet) inter_subset_right).mp
      (measure_mono_null inter_subset_left hz)
  apply ae_restrict_of_ae_restrict_of_subset hs
  rw [ae_restrict_iff' (χ c).open_target.measurableSet, ae_iff]
  refine measure_mono_null (fun z hz => ?_) he
  simp only [mem_ofPred_eq, not_forall] at hz
  obtain ⟨ht, hn⟩ := hz
  exact ⟨(χ c).symm z, ⟨ha hn, (χ c).map_target ht⟩, (χ c).right_inv ht⟩

end SmallEigenvalues.PSH
