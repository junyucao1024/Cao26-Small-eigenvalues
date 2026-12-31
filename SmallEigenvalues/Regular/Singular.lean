module

public import SmallEigenvalues.Geometry.Integrability
public import SmallEigenvalues.Regular.Level
public import PshLines.PlurisubharmonicPullback
public import SmallEigenvalues.Geometry.Plurisubharmonic
import UniformSkoda.Skoda.MeasurableWeight
import UniformSkoda.TransportPsh
import UniformSkoda.Uniform

/-!
# Singular and smooth tests for the same Skoda estimate

The corrected potential is tested on arbitrary holomorphic parameters.
Holomorphic discs give this property even in the presence of poles.
The smooth strict tests of the auxiliary equation enter by Levi positivity.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc PshLines
open scoped Topology ContDiff Manifold ENNReal

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {F : Set (Frame X)}
    {u : level π s → EReal} {L : ℝ} {V : Frame X}

namespace NormalizedPotential

theorem nonpos (h : NormalizedPotential E π F s L u) (x) : u x ≤ 0 :=
  (le_sSup (mem_range_self _)).trans_eq h.2.1

theorem maximum [CompactSpace (level π s)] [Nonempty (level π s)]
    (h : NormalizedPotential E π F s L u) : ∃ x, u x = 0 := by
  obtain ⟨x, _, hx⟩ := (h.1.upperSemicontinuousOn univ).exists_isMaxOn univ_nonempty isCompact_univ
  refine ⟨x, (h.nonpos _).antisymm ?_⟩
  rw [← h.2.1]
  exact sSup_le (by rintro _ ⟨y, rfl⟩; exact hx (mem_univ y))

theorem corrected {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {q : A → level π s} {U : Set A} (h : NormalizedPotential E π F s L u)
    (ho : IsOpen U) (hq : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω (Subtype.val ∘ q) z)
    (hv : V ∈ F) (hm : ∀ z ∈ U, (q z).val ∈ V.domain) :
    PlurisubharmonicOn (fun z => u (q z) + ((V.pot (q z).val / L : ℝ) : EReal)) U := by
  have hc : ContinuousOn q U := fun z hz =>
    (show ContinuousAt q z from tendsto_subtype_rng.mpr (hq z hz).continuousAt).continuousWithinAt
  have hf : ContinuousOn (Subtype.val ∘ q) U :=
    continuous_subtypeVal.comp_continuousOn hc
  apply psh_of_circleSubmeanOn_lines ho
  · intro z _
    exact EReal.add_ne_top (ne_top_of_le_ne_top (by simp) (h.nonpos _)) (EReal.coe_ne_top _)
  · exact upperSemicontinuousOn_add_coe ((h.1.upperSemicontinuousOn univ).comp hc (mapsTo_univ _ _))
      ((V.continuous.comp hf hm).div_const _)
  intro x y
  let f : ℂ → A := fun z => x + z • y
  have ha : ContDiff ℂ ω f := by unfold f; fun_prop
  refine h.2.2 V hv _ (ho.preimage ha.continuous) (q ∘ f) ?_ (fun _ hw => hm _ hw)
  exact fun z hz => ((hq (f z) hz).comp z ha.contMDiff.contMDiffAt).contMDiffWithinAt

end NormalizedPotential

variable {n : ℕ} {D : Degeneration E X n}

/-- The local form of the normalized test used on the resolution.
No boundedness below or smoothness of u is required. -/
structure LogTest (D : Degeneration E X n) (s : ℂ) (F : Set (Frame X))
    (scale : ℝ := logLength s) where
  fibre : MetricFibre D s F
  u : level D.π s → EReal
  upper : UpperSemicontinuous u
  nonpos : ∀ x, u x ≤ 0
  maximum : ∃ x, u x = 0
  corrected : ∀ (q : Space n → level D.π s) (U : Set (Space n)), IsOpen U →
    (∀ z ∈ U, Param E q z) → ∀ V ∈ F, (∀ z ∈ U, (q z).val ∈ V.domain) →
    PlurisubharmonicOn
      (fun z => u (q z) + ((V.pot (q z).val / scale : ℝ) : EReal)) U

namespace LogTest

@[expose] def of_discs (G : MetricFibre D s F) {v : level D.π s → EReal}
    (h : NormalizedPotential E D.π F s L v) : LogTest D s F L := by
  let := G.compact
  let := G.connected
  exact ⟨G, v, h.1, h.nonpos, h.maximum,
    fun _ _ ho hq _ hv hm => h.corrected ho (fun z hz => (hq z hz).1) hv hm⟩

@[expose] def weight (Z : LogTest D s F L) (α : ℝ) (x : level D.π s) : ℝ≥0∞ :=
  Skoda.exponentialWeight α (Z.u x)

theorem measurable_weight [MeasurableSpace X] [BorelSpace X] (Z : LogTest D s F L) (α : ℝ) :
    Measurable (Z.weight α) := by
  simpa only [Set.indicator_univ] using!
    Skoda.measurable_indicator_exponentialWeight MeasurableSet.univ
      (Z.upper.upperSemicontinuousOn univ) α

variable [T2Space X] [MeasurableSpace X] (Z : LogTest D s F L)

/-- Detect a good point in an ambient open set. -/
@[expose] def seed (U : Set X) (H : ℝ) : Prop :=
  ∃ x : level D.π s, x.val ∈ U ∧ ((-H : ℝ) : EReal) ≤ Z.u x

@[expose] def integral (U : Set X) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Subtype.val ⁻¹' U, Z.weight α x ∂Z.fibre.volume

omit [T2Space X] [MeasurableSpace X] in
theorem seed_mono {U V : Set X} {H : ℝ} (h : U ⊆ V) (hu : Z.seed U H) : Z.seed V H := by
  obtain ⟨x, hx, he⟩ := hu
  exact ⟨x, h hx, he⟩

omit [T2Space X] [MeasurableSpace X] in
theorem weight_mono {α β : ℝ} (ha : α ≤ β) (x : level D.π s) :
    Z.weight α x ≤ Z.weight β x :=
  weight_le_of_nonpos ha (Z.nonpos x)

theorem integral_mono {U V : Set X} {α β : ℝ} (hu : U ⊆ V) (ha : α ≤ β) :
    Z.integral U α ≤ Z.integral V β :=
  lintegral_mono' (Measure.restrict_mono (preimage_mono hu) (le_refl _)) (Z.weight_mono ha)

theorem integral_full {U : Set X} (hu : level D.π s ⊆ U) (α : ℝ) :
    Z.integral U α = ∫⁻ x, Z.weight α x ∂Z.fibre.volume := by
  have h : (Subtype.val : level D.π s → X) ⁻¹' U = univ :=
    eq_univ_of_forall fun x => hu x.property
  rw [integral, h, Measure.restrict_univ]

end LogTest

/-- A strict potential ψ gives the scaled test ψ/L. -/
@[expose] def Test.logTest (Z : Test D s) (h : 0 < L) : LogTest D s D.frames L := by
  let := Z.fibre.atlas
  let := Z.fibre.manifold
  have hc : Continuous (fun x => ((Z.ψ x / L : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (Z.isPotential.1.continuous.div_const _)
  refine ⟨Z.fibre, _, hc.upperSemicontinuous, fun x => ?_, ?_, ?_⟩
  · rw [← EReal.coe_zero]
    exact EReal.coe_le_coe_iff.mpr <| div_nonpos_of_nonpos_of_nonneg (Z.nonpos _) h.le
  · obtain ⟨x, hx⟩ := Z.maximum
    exact ⟨x, by simp [hx]⟩
  intro q U ho hq V hv hm
  have hp := Z.fibre.realizes.corrected_psh ho hq hv hm Z.isPotential
  have hp' := plurisubharmonicOn_pos_mul hp (inv_pos.mpr h)
  refine fun z hz => (hp' z hz).congr (.of_forall fun w => ?_)
  change (L⁻¹ : ℝ) *
    ((Z.ψ (q w) : EReal) + (V.pot (q w).val : EReal)) =
    ((Z.ψ (q w) / L : ℝ) : EReal) + ((V.pot (q w).val / L : ℝ) : EReal)
  rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, ← add_div, div_eq_inv_mul]

end SmallEigenvalues
