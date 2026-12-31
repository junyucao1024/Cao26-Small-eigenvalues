module

public import SmallEigenvalues.Resolution.Data
public import SmallEigenvalues.Fibre.Cartesian
public import UniformSkoda.WeightedFlatten
public import UniformSkoda.IndependentDomain
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Parametrizations of a nearby fibre of the original family

The logarithmic lift is locally invertible even on an angular cut.
One must take the logarithm relative to the point where the germ is
needed. The chosen branch then has argument near zero.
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

namespace Resolved

open MeasureTheory

/-- Euclidean coordinates for the independent variables. -/
@[expose] def split {p q : ℕ} (h : p + q = n) : Space n ≃L[ℂ] LogSpace p q :=
  (cart n).trans (flatten h).symm

theorem measure_split {p q : ℕ} (h : p + q = n) : MeasurePreserving (split h) :=
  (measurePreserving_flatten_symm h).comp (volume_preserving_cart n)

theorem local_log {p q : ℕ} (a : ℂ) (z : LogSpace p q) :
    ∃ L : Ambient p q → LogSpace p q, ContDiffAt ℂ ω L (logParam a z) ∧
      L ∘ logParam a =ᶠ[𝓝 z] id := by
  let f (i : Fin p) (v : Ambient p q) := v.1 (some i) * Complex.exp (z.1 i)
  have hf (i : Fin p) (w : LogSpace p q) :
      f i (logParam a w) = Complex.exp (z.1 i - w.1 i) := by
    simp only [f, logParam, Option.elim_some, ← Complex.exp_add, sub_eq_add_neg, add_comm]
  let L := fun v : Ambient p q => (fun i => z.1 i - Complex.log (f i v), v.2)
  refine ⟨L, ?_, ?_⟩
  · refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => contDiffAt_const.sub ?_) (by fun_prop)
    exact (Complex.contDiffAt_log (x := f i (logParam a z))
      (by rw [hf, sub_self, Complex.exp_zero]; exact Complex.one_mem_slitPlane)).comp _
      (show ContDiffAt ℂ ω (f i) (logParam a z) by unfold f; fun_prop)
  · have he : ∀ᶠ w in 𝓝 z, ∀ i, (z.1 i - w.1 i).im ∈ Set.Ioo (-Real.pi) Real.pi := by
      apply eventually_all.mpr
      intro i
      have h : Continuous (fun w : LogSpace p q => (z.1 i - w.1 i).im) := by fun_prop
      exact h.continuousAt.eventually (isOpen_Ioo.eventually_mem (by simp [Real.pi_pos]))
    filter_upwards [he] with w hw
    refine Prod.ext (funext fun i => ?_) rfl
    change z.1 i - Complex.log (f i (logParam a w)) = w.1 i
    rw [hf, Complex.log_exp (hw i).1 (hw i).2.le, sub_sub_cancel]

variable {F : Set (Frame X)} (R : Resolved D Y F) [Nonempty (level D.π (t ^ R.N))]

/-- Corestrict a map to the level set on which it is to be used. -/
@[expose] def point (t : ℂ) [Nonempty (level D.π (t ^ R.N))] (y : Y) :
    level D.π (t ^ R.N) := by
  classical
  exact if h : y ∈ R.model.fibre t then ⟨R.μ y, R.to_level h⟩ else Classical.arbitrary _

theorem point_val {y : Y} (hy : y ∈ R.model.fibre t) : (R.point t y).val = R.μ y := by
  simp [point, hy]

theorem point_continuous : ContinuousOn (R.point t) (R.model.fibre t) := by
  apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
  exact R.continuous.continuousOn.congr fun _ h => R.point_val h

theorem surj (ht : t ≠ 0) : SurjOn (R.point t) (R.model.fibre t) univ := by
  intro x _
  obtain ⟨y, hy, he⟩ := (R.bij t ht).surjOn x.property
  exact ⟨y, hy, Subtype.ext ((R.point_val hy).trans he)⟩

theorem param (hc : c ∈ R.model.atlas) (ht : t ≠ 0)
    {f : Space n → Ambient c.p c.q} {z : Space n}
    (hf : ContDiffAt ℂ ω f z) (hz : f z ∈ ball 0 1)
    (hp : ∀ᶠ w in 𝓝 z, R.model.π (c.map (f w)) = t)
    {r : Ambient c.p c.q → Space n} (hr : ContDiffAt ℂ ω r (f z))
    (he : r ∘ f =ᶠ[𝓝 z] id) : Param E (R.point t ∘ c.map ∘ f) z := by
  have h : Subtype.val ∘ R.point t ∘ c.map ∘ f =ᶠ[𝓝 z] R.μ ∘ c.map ∘ f :=
    hp.mono fun _ hw => R.point_val hw
  have ha := (R.analytic c hc _ hz).comp z hf.contMDiffAt
  obtain ⟨g, hg, hg'⟩ := R.inverse c hc _ hz (hp.self_of_nhds ▸ ht)
  refine ⟨ha.congr_of_eventuallyEq h, r ∘ g, ?_, ?_⟩
  · change ContMDiffAt _ _ _ _ ((Subtype.val ∘ R.point t ∘ c.map ∘ f) z)
    rw [h.eq_of_nhds]
    exact hr.contMDiffAt.comp_of_eq hg hg'.self_of_nhds
  · filter_upwards [h, hf.continuousAt.eventually hg', he] with w hw hw' hi
    exact (congrArg (r ∘ g) hw).trans ((congrArg r hw').trans hi)

omit [Nonempty (level D.π (t ^ R.N))] in
theorem lift_level (hc : c ∈ R.model.atlas) {ζ : LogSpace c.p c.q}
    (hz : logParam (t / c.a) ζ ∈ ball 0 1) : c.lift t ζ ∈ R.model.fibre t := by
  change R.model.π (c.map _) = t
  rw [R.model.equation c hc _ hz, prod_logParam, mul_div_cancel₀ _ c.a_ne]

theorem param_log (hc : c ∈ R.model.atlas) (ht : t ≠ 0)
    {z : Space n} (hz : logParam (t / c.a) (split (R.dim c hc) z) ∈ ball 0 1) :
    Param E (R.point t ∘ c.lift t ∘ split (R.dim c hc)) z := by
  let e := split (R.dim c hc)
  obtain ⟨L, hL, hi⟩ := local_log (t / c.a) (e z)
  have hf : ContDiffAt ℂ ω (logParam (t / c.a) ∘ e) z := (analyticAt_logParam (t / c.a) (e z)).contDiffAt.comp z (e.contDiff.contDiffAt)
  apply R.param hc ht hf hz _ (e.symm.contDiff.contDiffAt.comp _ hL)
  · filter_upwards [e.continuous.continuousAt.eventually hi] with w hw
    exact (congrArg e.symm hw).trans (e.symm_apply_apply w)
  · exact (hf.continuousAt.eventually (isOpen_ball.eventually_mem hz)).mono fun _ h =>
      R.lift_level hc h

end Resolved
end SmallEigenvalues
