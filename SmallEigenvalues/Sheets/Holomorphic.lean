module

public import SmallEigenvalues.Sheets.Cylinder
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphicity of the trace on the punctured cover

Near the punctured fibre the trace is defined on an open subset of
the ambient product. First follow each simple root, then control the
remaining terms by the fourth-order collision estimate.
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

variable {T : Set (Point E π m)}
open scoped Classical

variable {k : ℕ} {r R M : ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace (Point E π m)]

theorem weight_smooth (ht : ChoiceOn n T) (he : C.Eligible π d (z, u z))
    (hf : AnalyticAt ℂ (π ∘ C.chart) (z, u z)) (hu : AnalyticAt ℂ u z)
    (hg : ∀ᶠ w in 𝓝 z, C.cut π d (w, u w) = 0) (hm : 0 < m) (hdm : d ∣ m) (a : ℂ) :
    DifferentiableAt ℂ (fun y : Space n × ℂ => C.weight T d (y.1, u y.1) y.2) (z, a) := by
  obtain ⟨B, hb⟩ := he.box hm hdm
  have hs := analytic_vertical 1 (C.analytic he.1 (B.analytic hb))
  let f := fun y : Space n × ℂ => (y.1, u y.1)
  have ha : DifferentiableAt ℂ f (z, a) :=
    differentiableAt_fst.prodMk (hu.differentiableAt.comp _ differentiableAt_fst)
  let Q := B.selected T (C.chart (z, u z))
  refine ((((analytic_vertical d hf).differentiableAt.comp (z, a) ha).fun_pow 4).fun_mul
    ((Interpolation.smooth d Q _).comp (z, a)
      ((hs.differentiableAt.comp (z, a) ha).prodMk differentiableAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (C.weight_near ht he hf hu hg B hb)] with p hp
  exact hp _

variable {C} {w : (Space n × ℂ) × ℂ}

namespace Cylinder

variable (P : C.Cylinder π d)

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
theorem nearby (hz : z ∈ P.base) : ∀ᶠ x in 𝓝 z, Disc (C.cut π d) P.r P.k x :=
  (P.isOpen.eventually_mem hz).mono fun x hx => (P.win x hx).disc

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
theorem simple_data (hz : z ∈ P.base) (hb : b ∈ simple (C.cut π d) P.r z) (hd : 0 < d) :
    (z, b) ∈ C.chart.source ∧ AnalyticAt ℂ (π ∘ C.chart) (z, b) ∧
      vertical d (π ∘ C.chart) (z, b) ≠ 0 := by
  obtain ⟨hu, hn⟩ := Finset.mem_filter.mp hb
  have h := P.win _ hz
  have hu' := (h.disc.mem.mp hu).1
  rw [C.cut_one π hd] at hn
  exact ⟨h.source _ hu', h.hol _ hu', hn⟩

theorem piece (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (ht : ChoiceOn n T)
    (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) (hw : w ∈ P.region m)
    (hu : AnalyticAt ℂ u w.1.1) (hg : ∀ᶠ z in 𝓝 w.1.1, C.cut π d (z, u z) = 0)
    (hb : u w.1.1 ∈ simple (C.cut π d) P.r w.1.1) :
    DifferentiableAt ℂ (fun q => C.summand T d q (u q.1.1)) w := by
  obtain ⟨hc, hf, hn⟩ := P.simple_data hw.1.1 hb hd
  have hz : DifferentiableAt ℂ (fun v : (Space n × ℂ) × ℂ => v.1.1) w :=
    differentiableAt_fst.comp w differentiableAt_fst
  by_cases he : C.Eligible π d (w.1.1, u w.1.1)
  · have hne : w.1.2 - u w.1.1 ≠ 0 := sub_ne_zero.mpr fun h =>
      hw.2.1 (by simpa only [← h] using he.eq)
    have hr : DifferentiableAt ℂ (fun q : (Space n × ℂ) × ℂ => ratio m d q (u q.1.1)) w := by
      have ha : DifferentiableAt ℂ (fun q : (Space n × ℂ) × ℂ => q.1.2 - u q.1.1) w :=
        (differentiableAt_snd.comp w differentiableAt_fst).fun_sub (hu.differentiableAt.comp w hz)
      simp only [ratio, div_eq_mul_inv]
      exact (differentiableAt_snd.fun_pow _).fun_mul (ha.inv hne)
    exact (C.weight_smooth ht he hf hu hg hm hdm _).comp w (hz.prodMk hr)
  · apply (differentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hz.continuousAt.eventually (excluded L hd hc hf hu hg hn he)] with y hy
    exact C.not_eligible hy T _

theorem smooth (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (ht : ChoiceOn n T)
    (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) (hw : w ∈ P.region m) :
    DifferentiableAt ℂ (P.sum T) w := by
  obtain ⟨A, ha, hh⟩ := P.control hd hdm
  obtain ⟨B⟩ := (P.win _ hw.1.1).disc.branches
  apply B.differentiable (Z := fun q : (Space n × ℂ) × ℂ => q.1.1) (W := C.summand T d)
    (P.nearby hw.1.1) (continuousAt_fst.comp continuousAt_fst).tendsto _ ha
    (((P.open_region _).eventually_mem hw).mono fun q hq => hh q hq T)
  · intro b hb
    exact P.piece L ht hd hm hdm hw (B.analytic b hb) (B.follows b hb) ((B.value b hb).symm ▸ hb)
  · intro q
    exact (norm_fst_le (q.1 - w.1)).trans (norm_fst_le (q - w))

theorem analytic (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (ht : ChoiceOn n T)
    (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) (hw : w ∈ P.region m) :
    AnalyticAt ℂ (P.sum T) w :=
  DifferentiableOn.analyticAt_of_finiteDimensional
    (fun _ h => (P.smooth L ht hd hm hdm h).differentiableWithinAt)
    ((P.open_region m).mem_nhds hw)

end Cylinder

end Axis
end SmallEigenvalues
