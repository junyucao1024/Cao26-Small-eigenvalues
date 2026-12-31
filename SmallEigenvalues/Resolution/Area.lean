module

public import SmallEigenvalues.Resolution.Jacobian
public import SmallEigenvalues.Regular.Level
import SmallEigenvalues.Geometry.Energy

/-!
# The Cartesian area inequality on the resolved model

The projection of a product chart can wrap several times around the
same points. This is why the local area formula is used with an inequality.
There is no choice of a measurable fundamental domain for a deck group.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {s t : ℂ} {c d : Chart Y}

open MeasureTheory
open scoped ENNReal

namespace Resolved

variable {F : Set (Frame X)} (R : Resolved D Y F) [Nonempty (level D.π (t ^ R.N))]
    {V : Frame X}

/-- Product graph in a chart followed by the blow-down to the given fibre. -/
@[expose] def sheet (c : Chart Y) : LogSpace c.p c.q → level D.π (t ^ R.N) :=
  R.point t ∘ c.map ∘ cartesianFibre (t / c.a)

omit [Nonempty (level D.π (t ^ R.N))] in
theorem graph_level (hc : c ∈ R.model.atlas) {z : LogSpace c.p c.q}
    (hz : z ∈ independentDomain c.p c.q (t / c.a)) :
    c.map (cartesianFibre (t / c.a) z) ∈ R.model.fibre t := by
  change R.model.π _ = t
  rw [R.model.equation c hc _ hz.2]
  exact productMap_graph c.a_ne t hz.1

theorem sheet_val (hc : c ∈ R.model.atlas) {z : LogSpace c.p c.q}
    (hz : z ∈ independentDomain c.p c.q (t / c.a)) :
    (R.sheet (t := t) c z).val = R.μ (c.map (cartesianFibre (t / c.a) z)) :=
  R.point_val (R.graph_level hc hz)

theorem param_sheet (hc : c ∈ R.model.atlas) (ht : t ≠ 0)
    {x : Space n} (hx : split (R.dim c hc) x ∈ independentDomain c.p c.q (t / c.a)) :
    Param E (R.sheet (t := t) c ∘ split (R.dim c hc)) x := by
  let e := split (R.dim c hc)
  let L := independentProjectionCLM c.p c.q
  have h := (ProductGraph.analytic_embed (R.dim c hc) (t / c.a) hx.1)
  refine R.param hc ht h.contDiffAt hx.2 ?_
    (r := e.symm ∘ L) (e.symm.contDiff.contDiffAt.comp _ L.contDiff.contDiffAt) ?_
  · exact (e.continuous.continuousAt.eventually
      ((isOpen_independentDomain _ _ _).eventually_mem hx)).mono fun _ hw => R.graph_level hc hw
  · exact Eventually.of_forall fun w => e.symm_apply_apply w

theorem sheet_potential (hc : c ∈ R.model.atlas)
    (he : EqOn c.pot (V.pot ∘ R.μ ∘ c.map) (ball 0 1)) {x : Space n}
    (hx : split (R.dim c hc) x ∈ independentDomain c.p c.q (t / c.a)) :
    V.pot ∘ Subtype.val ∘ R.sheet (t := t) c ∘ split (R.dim c hc) =ᶠ[𝓝 x]
      c.pot ∘ ProductGraph.embed (R.dim c hc) (t / c.a) := by
  filter_upwards [(split (R.dim c hc)).continuous.continuousAt.eventually
    ((isOpen_independentDomain _ _ _).eventually_mem hx)] with w hw
  exact (congrArg V.pot (R.sheet_val hc hw)).trans (he hw.2).symm

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] (G : MetricFibre D (t ^ R.N) F)

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem sheet_positive (G : MetricFibre D (t ^ R.N) F) (hc : c ∈ R.model.atlas) (ht : t ≠ 0)
    {z : LogSpace c.p c.q} (hz : z ∈ independentDomain c.p c.q (t / c.a)) :
    (ddbar (c.pot ∘ ProductGraph.embed (R.dim c hc) (t / c.a))
      ((split (R.dim c hc)).symm z)).IsPositive := by
  let := G.atlas
  let := G.manifold
  obtain ⟨V, hv, hm, he⟩ := R.potential c hc
  let e := split (R.dim c hc)
  have hx : e (e.symm z) ∈ independentDomain c.p c.q (t / c.a) := by
    rwa [e.apply_symm_apply]
  rw [← ddbar_congr (R.sheet_potential hc he hx)]
  exact G.realizes.pull_positive (R.param_sheet hc ht hx) hv (by
    rw [Function.comp_apply, R.sheet_val hc hx]; exact hm hx.2)

theorem area (hc : c ∈ R.model.atlas) (ht : t ≠ 0)
    {K : Set (LogSpace c.p c.q)} (hk : MeasurableSet K)
    (hs : K ⊆ independentDomain c.p c.q (t / c.a))
    {f : level D.π (t ^ R.N) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in R.sheet c '' K, f x ∂G.volume) ≤
      ∫⁻ z in K,
        ENNReal.ofReal (jacobian (c.pot ∘ ProductGraph.embed (R.dim c hc) (t / c.a))
          ((split (R.dim c hc)).symm z)) * f (R.sheet c z) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let e := split (R.dim c hc)
  let q := R.sheet (t := t) c ∘ e
  let U := independentDomain c.p c.q (t / c.a)
  have ho : IsOpen (e ⁻¹' U) := (isOpen_independentDomain _ _ _).preimage e.continuous
  obtain ⟨V, hv, hm, he⟩ := R.potential c hc
  have hq (w : Space n) (hw : w ∈ e ⁻¹' U) : Param E q w := R.param_sheet hc ht hw
  have hV (w : Space n) (hw : w ∈ e ⁻¹' U) : (q w).val ∈ V.domain := by
    change (R.sheet (t := t) c (e w)).val ∈ _
    rw [R.sheet_val hc hw]; exact hm (show e w ∈ U from hw).2
  have hk' := hk.preimage e.continuous.measurable
  have ha := (G.realizes.area_le ho hq hv hV hk' (preimage_mono hs)).2 f hf
  change (∫⁻ x in q '' (e ⁻¹' K), f x ∂G.volume) ≤
      ∫⁻ x in e ⁻¹' K, ENNReal.ofReal (jacobian (V.pot ∘ Subtype.val ∘ q) x) * f (q x) at ha
  have hqK : q '' (e ⁻¹' K) = R.sheet (t := t) c '' K := by
    rw [show q = _ from rfl, image_comp, image_preimage_eq _ e.surjective]
  rw [hqK] at ha
  refine ha.trans (le_of_eq ?_)
  conv_rhs => rw [← image_preimage_eq K e.surjective]
  rw [← (measure_split (R.dim c hc)).setLIntegral_comp_emb e.toHomeomorph.measurableEmbedding]
  refine setLIntegral_congr_fun hk' fun x hx => ?_
  change ENNReal.ofReal (jacobian (V.pot ∘ Subtype.val ∘ q) x) * f (q x) =
    ENNReal.ofReal (jacobian _ (e.symm (e x))) * f (q x)
  rw [e.symm_apply_apply, jacobian, jacobian, ddbar_congr (R.sheet_potential hc he (hs hx))]

end Resolved
end SmallEigenvalues
