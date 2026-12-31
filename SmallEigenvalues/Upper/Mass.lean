module

public import SmallEigenvalues.Upper.Regular
public import SmallEigenvalues.Fibre.Volume
public import SmallEigenvalues.Spectral.Pairing

/-!
# Positive mass of the transported test functions

A fixed transverse ball through a regular point has a volume bounded
below on all nearby fibres. Flowing the test function gives value one
on this ball. This argument also localizes the mass lower bound to
any prescribed neighbourhood of the regular point.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology ENNReal

namespace SmallEigenvalues.Upper

open Fibre SmallEigenvalues.Upper.Flow Spectral

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    [MeasurableSpace X] [BorelSpace X] {i : I} {x : X} {s : ℂ}

theorem neighbourhood_volume (h : S.KahlerPotentials)
    (hx : ∀ j, x ∈ S.component j ↔ j = i) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      ∃ V : Set (S.fibre s), MeasurableSet V ∧ V ⊆ Subtype.val ⁻¹' U ∧
        m ≤ (induced h s).volume.real V := by
  have hx0 := S.vertical i ((hx i).mpr rfl)
  obtain ⟨W, hw, hxw⟩ := S.covered _ hx0
  obtain ⟨P, hp, hm⟩ := S.exists_polydisc hx0 (inter_mem (W.isOpen.mem_nhds hxw) hu)
  have hl : P.labels = {i} := by
    ext j
    rw [P.mem_labels_iff, hp, hx, Finset.mem_singleton]
  have hz : P.p = 0 := by simpa [Family.Polydisc.labels] using congrArg Finset.card hl
  have hf : P.Framed := ⟨W, hw, fun _ hy => (hm hy).1⟩
  obtain ⟨a, ha, hab⟩ := h.metric.positiveRegularVolume.patch_lower_bound P hf hz
  have hn : 0 < (n.factorial : ℝ) := by positivity
  refine ⟨a / n.factorial, div_pos ha hn, ?_⟩
  filter_upwards [hab, (P.eventually_regularBall_subset hz).filter_mono nhdsWithin_le_nhds]
    with s hs ht
  intro hnear
  let V : Set (S.fibre s) := Subtype.val ⁻¹' P.regularPatch s
  have hV := (P.isCompact_regularPatch hz ht).measurableSet
  refine ⟨V, hV.preimage (S.measurableEmbedding_fibre s).measurable, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hZ, he⟩ := (P.regularPatch_subset hz ht hy).2
    change y.val ∈ U
    exact he ▸ (hm hZ).2
  · have hfin : IsFiniteMeasure (h.metric.volume s) := h.metric.volume_finite s
    have he := ENNReal.toReal_mono (measure_ne_top _ _) hs
    rw [ENNReal.toReal_ofReal ha.le, top_wedge_eq h, smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      Measure.map_apply (S.measurableEmbedding_fibre s).measurable hV] at he
    exact (div_le_iff₀' hn).mpr he

namespace Cover

variable (A : Cover S i) (h : S.KahlerPotentials)

/-- The same local lower bound will work for any other volume which
dominates a positive multiple of the background volume on U. -/
theorem local_mass (hn : 0 < n) (hx : ∀ j, x ∈ S.component j ↔ j = i)
    {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      ∃ V : Set (S.fibre s), MeasurableSet V ∧ V ⊆ Subtype.val ⁻¹' U ∧
        m ≤ (induced h s).volume.real V ∧ ∀ y ∈ V, A.trial h (radius n s) s y = 1 := by
  obtain ⟨W, hw, he⟩ := A.regular_neighbourhood hx h hn
  obtain ⟨m, hm, hh⟩ := neighbourhood_volume h hx (inter_mem hu hw)
  refine ⟨m, hm, ?_⟩
  filter_upwards [he, hh] with s hs ht
  intro hnear
  obtain ⟨V, hv, hv', hV⟩ := ht
  exact ⟨V, hv, fun _ hy => (hv' hy).1, hV, fun y hy => hs y (hv' hy).2⟩

theorem mass (hn : 0 < n) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      m ≤ pair (induced h s) (A.trial h (radius n s) s) (A.trial h (radius n s) s) := by
  obtain ⟨x, _, hx⟩ := S.exists_exact_in_open (j := i) isOpen_univ
    (by rw [inter_univ]; exact S.nonempty i)
  obtain ⟨m, hm, he⟩ := A.local_mass h hn hx univ_mem
  refine ⟨m, hm, ?_⟩
  filter_upwards [he, eventually_radius hn, A.eventually_ready hn h] with s hs hr ht
  intro hnear
  obtain ⟨V, hv, _, hV, hf⟩ := hs
  let v := A.trial h (radius n s) s
  have hc : Continuous v := (A.trial_smooth ht hr.2.1 hr.2.2).continuous
  have hi : Integrable (fun y => v y * v y) (induced h s).volume :=
    (hc.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ (induced h s).volume.real V := hV
    _ = ∫ _ in V, (1:ℝ) ∂(induced h s).volume := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ y in V, v y * v y ∂(induced h s).volume := by
      apply setIntegral_congr_fun hv
      intro y hy
      change 1 = v y * v y
      rw [show v y = 1 from hf y hy, one_mul]
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun y => mul_self_nonneg (v y))

end Cover
end SmallEigenvalues.Upper
