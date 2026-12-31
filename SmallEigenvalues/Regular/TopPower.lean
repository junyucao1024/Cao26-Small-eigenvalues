module

public import SmallEigenvalues.Geometry.Integrability
public import SmallEigenvalues.Regular.Density
import SmallEigenvalues.Geometry.Wave
import UniformSkoda.WeightedNormalize
import Mathlib.Tactic

/-!
# Existence and uniqueness of the top wedge on a regular level

The Riemannian volume of a realized metric is the top power divided
by n!. This constant disappears after normalization. Equality in every
local parametrization suffices to identify the measure globally.
-/

public section
noncomputable section

open Set Filter MeasureTheory ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal ComplexOrder

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ} {D : Degeneration E X n}
    {F : Set (Frame X)} {V : Frame X} [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (G : MetricFibre D s F) {μ ν : Measure (level D.π s)}

namespace MetricFibre

theorem topPower :
    TopPower E n D.π F s ((n.factorial : ℝ≥0∞) • G.volume) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  intro q U ho hq V hv hm
  let f := V.pot ∘ Subtype.val ∘ q
  refine ⟨fun z => (ddbar f z).coeffMatrix, fun z hz => ?_, fun K hk hs hi => ?_⟩
  · obtain ⟨hd, he⟩ := G.realizes.pull_potential (hq z hz) hv (hm z hz)
    obtain ⟨L, hL⟩ := G.realizes.exists_equiv (hq z hz)
    rw [← hL] at he
    have hp := (G.g.isPositive (q z)).compContinuousLinearMap L
    change ddbar f z = (G.g (q z)).compContinuousLinearMap _ at he
    rw [← he] at hp
    exact ⟨(isPositive_iff.mp hp).2, leviMatrix_ddbar (hd.of_le (by simp))⟩
  have h := (G.realizes.area_eq ho hq hv hm hk hs hi).2 _ (measurable_const (a := (1 : ℝ≥0∞)))
  have h' : G.volume (q '' K) = ∫⁻ z in K, ENNReal.ofReal (jacobian f z) := by
    simpa only [setLIntegral_one, mul_one] using! h
  rw [smul_apply, smul_eq_mul, h', ← lintegral_const_mul' _ _ (by finiteness)]
  refine setLIntegral_congr_fun hk fun z _ => ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [Nat.cast_ofNat]
  unfold jacobian f
  congr 1
  ring

omit [T2Space X] in
include G in
theorem topPower_patch {q : Space n → level D.π s} {U : Set (Space n)}
    (ho : IsOpen U) (hq : ∀ z ∈ U, Param E q z) (hi : InjOn q U)
    (hv : V ∈ F) (hm : ∀ z ∈ U, (q z).val ∈ V.domain)
    (hμ : TopPower E n D.π F s μ) (hν : TopPower E n D.π F s ν) :
    μ.restrict (q '' U) = ν.restrict (q '' U) := by
  let := G.atlas
  let := G.manifold
  obtain ⟨A, hA, ha⟩ := hμ q U ho hq V hv hm
  obtain ⟨B, hB, hb⟩ := hν q U ho hq V hv hm
  have he (z : Space n) (hz : z ∈ U) : A z = B z := by
    have hf := (G.realizes.pull_potential (hq z hz) hv (hm z hz)).1.of_le (m := 2) (by simp)
    exact ((hA z hz).2.eq hf).trans ((hB z hz).2.eq hf).symm
  ext1 W hw
  have hc : ContinuousOn q U := fun z hz => (hq z hz).continuousAt.continuousWithinAt
  have hk : MeasurableSet (U ∩ q ⁻¹' W) := by
    have h := (MeasurableEmbedding.subtypeVal ho.measurableSet).measurableSet_image'
      ((continuousOn_iff_continuous_domRestrict.mp hc).measurable hw)
    convert h using 1
    ext x
    simp [and_comm]
  rw [Measure.restrict_apply hw, Measure.restrict_apply hw, inter_comm W, ← image_inter_preimage,
    ha _ hk inter_subset_left (hi.mono inter_subset_left),
    hb _ hk inter_subset_left (hi.mono inter_subset_left)]
  exact setLIntegral_congr_fun hk fun z hz => by rw [he z hz.1]

variable [IsManifold 𝓘(ℂ, E) ω X]

omit [T2Space X] in
include G in
theorem topPower_unique (hs : s ≠ 0) (hμ : TopPower E n D.π F s μ)
    (hν : TopPower E n D.π F s ν) : μ = ν := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have h : μ.restrict univ = ν.restrict univ := by
    apply isCompact_univ.induction_on (p := fun U => μ.restrict U = ν.restrict U) (by simp)
    · intro U W huw he
      rw [← Measure.restrict_restrict_of_subset huw, he, Measure.restrict_restrict_of_subset huw]
    · exact fun _ _ hu hw => Measure.restrict_union_congr.mpr ⟨hu, hw⟩
    intro x _
    obtain ⟨B, hb⟩ := D.regular x.val ((show D.π x.val = s from x.property).trans_ne hs)
    obtain ⟨V, hv, hxv⟩ := G.realizes.cover x
    let U := {z | (s, z) ∈ B.tube V}
    have hu : U ⊆ B.domain s := fun _ h => h.1
    have ho : IsOpen (B.lift s '' U) :=
      (B.slice s).symm.isOpen_image_of_subset_source (B.tube_fibre V s) hu
    have hx : x ∈ B.lift s '' U := by
      have he := B.recover hb x.property
      exact ⟨B.coord x, ⟨B.coord_mem hb x.property, show B.point s (B.coord x) ∈ V.domain
        by rw [he]; exact hxv⟩, (B.slice s).left_inv hb⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx), G.topPower_patch
      (B.tube_fibre V s) (fun _ h => B.param (hu h)) ((B.lift_injective s).mono hu) hv ?_ hμ hν⟩
    intro z hz
    rw [B.lift_val (hu hz)]
    exact hz.2
  simpa using h

include G in
theorem existsUnique_topPower (hs : s ≠ 0) :
    ∃! μ : Measure (level D.π s), TopPower E n D.π F s μ :=
  ⟨_, G.topPower, fun _ hμ => G.topPower_unique hs hμ G.topPower⟩

theorem probability_eq (hs : s ≠ 0) (hμ : TopPower E n D.π F s μ) :
    normalizedMeasure μ = normalizedMeasure G.volume := by
  rw [G.topPower_unique hs hμ G.topPower]
  exact normalizedMeasure_smul _ (by simp [Nat.factorial_ne_zero]) (by finiteness)

end MetricFibre
end SmallEigenvalues
