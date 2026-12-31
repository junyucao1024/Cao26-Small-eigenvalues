module

public import SmallEigenvalues.Sheets.Coordinates
public import SmallEigenvalues.Vertical.Trace

/-!
# Which simple roots carry ordinary sheets?

Over a simple root of the last vanishing derivative, the graph represents
a transverse power chart on an open and closed subset. Closedness uses
analytic continuation of all lower Taylor coefficients.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

open Vertical

namespace Axis

variable (C : Axis E X n) {u : Space n → ℂ} {a b : ℂ} {y : Space n × ℂ}

/-- The equation whose simple roots are used for interpolation. -/
@[expose] def cut (π : X → ℂ) (d : ℕ) := vertical (d-1) (π ∘ C.chart)

/-- The transverse derivative of a local root. -/
@[expose] def slope (g : X → ℂ) := vertical 1 (g ∘ C.chart)

@[expose] def Eligible (π : X → ℂ) (d : ℕ) (y : Space n × ℂ) : Prop :=
  y ∈ C.chart.source ∧ vertical d (π ∘ C.chart) y ≠ 0 ∧
    ∃ g, RootAt E π n (C.chart y) d g

theorem cut_one (π : X → ℂ) (hd : 0 < d) :
    vertical 1 (C.cut π d) = vertical d (π ∘ C.chart) := by
  rw [cut, Vertical.next, Nat.sub_add_cancel hd]

theorem top (hc : y ∈ C.chart.source) (hr : RootAt E π n (C.chart y) d g) :
    vertical d (π ∘ C.chart) y = (d.factorial : ℂ) * (C.slope g y) ^ d := by
  rcases y with ⟨z, b⟩
  have ha := analytic_slice (C.analytic hc hr.holomorphic)
  have ht : ContinuousAt (fun v => C.chart (z, v)) b :=
    (C.chart.continuousAt hc).comp (continuousAt_const.prodMk continuousAt_id)
  simpa only [slope, vertical, iteratedDeriv_one, Function.comp_apply] using
    at_branch (f := fun v => π (C.chart (z, v))) ha hr.2.1 (ht.eventually hr.equation)

theorem lower (hc : y ∈ C.chart.source) (hr : RootAt E π n (C.chart y) d g) {j : ℕ}
    (hj : j < d) : vertical j (π ∘ C.chart) y = 0 := by
  rcases y with ⟨z, b⟩
  have ha := analytic_slice (C.analytic hc hr.holomorphic)
  have ht : ContinuousAt (fun v => C.chart (z, v)) b :=
    (C.chart.continuousAt hc).comp (continuousAt_const.prodMk continuousAt_id)
  exact below (f := fun v => π (C.chart (z, v))) ha hr.2.1 (ht.eventually hr.equation) hj

variable {C}

theorem Eligible.eq (h : C.Eligible π d y) : π (C.chart y) = 0 := by
  obtain ⟨g, hg⟩ := h.2.2
  exact hg.central

theorem Eligible.zero (h : C.Eligible π d y) : C.cut π d y = 0 := by
  obtain ⟨g, hg⟩ := h.2.2
  exact C.lower h.1 hg (Nat.sub_lt hg.1 one_pos)

theorem Eligible.nonzero (h : C.Eligible π d y) (hr : RootAt E π n (C.chart y) d g) :
    C.slope g y ≠ 0 := by
  intro hz
  apply h.2.1
  rw [C.top h.1 hr, hz, zero_pow hr.1.ne', mul_zero]

theorem Eligible.along (h : C.Eligible π d (z, u z))
    (hf : AnalyticAt ℂ (π ∘ C.chart) (z, u z)) (hu : AnalyticAt ℂ u z)
    (he : ∀ᶠ w in 𝓝 z, C.cut π d (w, u w) = 0) (hr : RootAt E π n (C.chart (z, u z)) d g) :
    ∀ᶠ w in 𝓝 z, C.Eligible π d (w, u w) ∧ RootAt E π n (C.chart (w, u w)) d g := by
  have ha := C.analytic h.1 hr.holomorphic
  obtain ⟨v, hv, hvz, hv₀, _⟩ := UniformSkoda.Reduction.holomorphic_implicit ha hr.2.1
    (hasDerivAt_vertical ha 0) (h.nonzero hr)
  have hG : AnalyticAt ℂ (C.cut π d) (z, u z) := analytic_vertical _ hf
  have h₁ : vertical 1 (C.cut π d) (z, u z) ≠ 0 := by rw [C.cut_one π hr.1]; exact h.2.1
  obtain ⟨l, _, _, _, hl⟩ := UniformSkoda.Reduction.holomorphic_implicit hG h.zero
    (hasDerivAt_vertical hG 0) h₁
  have ht : Tendsto (fun w => (w, v w)) (𝓝 z) (𝓝 (z, u z)) := by
    simpa only [hvz, id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  have ht' : Tendsto (fun w => (w, u w)) (𝓝 z) (𝓝 (z, u z)) :=
    continuousAt_id.tendsto.prodMk_nhds hu.continuousAt.tendsto
  filter_upwards [ht.eventually (C.chart.open_source.eventually_mem h.1),
    ht.eventually ((C.chart.continuousAt h.1).eventually (hr.equation.and hr.nearby)),
    ht.eventually ((analytic_vertical d hf).continuousAt.eventually_ne h.2.1),
    ht.eventually hl, ht'.eventually hl, hv₀, he] with w hw h₀ hn hlv hlu hv' hu'
  have hw' : RootAt E π n (C.chart (w, v w)) d g := by
    apply h₀.2
    exact h₀.1.trans (by rw [show g (C.chart (w, v w)) = 0 from hv', zero_pow hr.1.ne'])
  have hw'' : C.Eligible π d (w, v w) := ⟨hw, hn, g, hw'⟩
  have ev : v w = u w := (hlv.mp hw''.zero).symm.trans (hlu.mp hu')
  rw [← ev]
  exact ⟨hw'', hw'⟩

theorem excluded [IsManifold 𝓘(ℂ, E) ω X] (L : E ≃L[ℂ] (Fin (n+1) → ℂ))
    (hd : 0 < d) (hc : (z, u z) ∈ C.chart.source)
    (hf : AnalyticAt ℂ (π ∘ C.chart) (z, u z)) (hu : AnalyticAt ℂ u z)
    (he : ∀ᶠ w in 𝓝 z, C.cut π d (w, u w) = 0)
    (hn : vertical d (π ∘ C.chart) (z, u z) ≠ 0)
    (h : ¬ C.Eligible π d (z, u z)) :
    ∀ᶠ w in 𝓝 z, ¬ C.Eligible π d (w, u w) := by
  by_contra! hq
  apply h
  refine ⟨hc, hn, C.root_of_graph L hd hc hf hu rfl ?_ hn⟩
  intro j hj
  let D := {w | vertical j (π ∘ C.chart) (w, u w) = 0}
  have ha := (analytic_vertical j hf).comp (f := fun w => (w, u w)) (analyticAt_id.prod hu)
  have heq : Equations D z := ⟨1, fun _ w => vertical j (π ∘ C.chart) (w, u w),
    fun _ => ha, by simp [D]⟩
  apply mem_interior_iff_mem_nhds.mp (heq.interior_of_closure ?_)
  rw [mem_closure_iff_frequently]
  refine (hq.and_eventually ((analyticAt_id.prod hu).continuousAt.eventually
    hf.eventually_analyticAt |>.and (hu.eventually_analyticAt.and he.eventually_nhds))).mono ?_
  rintro w ⟨hw, ha', hu', he'⟩
  obtain ⟨g, hg⟩ := hw.2.2
  exact mem_interior_iff_mem_nhds.mpr ((hw.along ha' hu' he' hg).mono
    fun _ hy => C.lower hy.1.1 hy.2 hj)

end Axis
end SmallEigenvalues
