module

public import SmallEigenvalues.Sheets.Section

/-!
# The limit of the transverse quotient on each ordinary sheet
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

variable {l : Filter ((Space n × ℂ) × ℂ)}

/-- A filter in the punctured cover representing a point of the central
fibre, written in product coordinates. -/
structure Approach (p : Point E π m) (y : Space n × ℂ)
    (l : Filter ((Space n × ℂ) × ℂ)) : Prop where
  value : C.chart y = p.x
  tendsto : Tendsto id l (𝓝 (y, 0))
  cover : ∀ᶠ w in l, (C.chart w.1, w.2) ∈ punctured π m
  sections : ∀ s : Section E π m, (p.x, 0) ∈ s.domain →
    Tendsto (fun w => s.f (C.chart w.1, w.2)) l (𝓝 (p.value s))

theorem approach (hx : p.x ∈ C.chart.target) :
    ∃ l, l.NeBot ∧ C.Approach p (C.chart.symm p.x) l := by
  obtain ⟨l, hl, h, hp, hv⟩ := p.graph
  have ht : ∀ᶠ w in l, w.1 ∈ C.chart.target :=
    h (continuousAt_fst.eventually (C.chart.open_target.eventually_mem hx))
  refine ⟨l.map C.coords, inferInstance, C.chart.right_inv hx, ?_, ?_, ?_⟩
  · exact (C.coords_hol (q := (p.x, 0)) hx).continuousAt.tendsto.mono_left h
  · rw [eventually_map]
    filter_upwards [ht, hp] with w hw he
    simp only [coords, C.chart.right_inv hw, Prod.eta, he]
  · intro s hs
    rw [tendsto_map'_iff]
    refine (hv s hs).congr' ?_
    filter_upwards [ht] with w hw
    simp only [Function.comp_apply, coords, C.chart.right_inv hw, Prod.eta]

variable {C}

namespace Approach

theorem region (h : C.Approach p y l) (P : C.Cylinder π d) (hy : y ∈ P.domain) :
    ∀ᶠ w in l, w ∈ P.region m := by
  filter_upwards [h.tendsto.fst_nhds.eventually (P.open_domain.eventually_mem hy),
    h.cover] with w hw he
  exact P.cover hw he.1 he.2

theorem ratio_limit (h : C.Approach p (z, u z) l)
    (he : C.Eligible π d (z, u z)) (hf : AnalyticAt ℂ (π ∘ C.chart) (z, u z))
    (hu : AnalyticAt ℂ u z) (hg : ∀ᶠ w in 𝓝 z, C.cut π d (w, u w) = 0)
    (B : RootBox E π n m d) (hb : C.chart (z, u z) ∈ B.box.chart.source) :
    Tendsto (fun w => ratio m d w (u w.1.1)) l
      (𝓝 (C.slope B.g (z, u z) / p.value B.label)) := by
  have hx : p.x ∈ B.box.chart.source := h.value ▸ hb
  have hh := he.along hf hu hg (B.root hb he.eq)
  obtain ⟨H, ha, hv⟩ := Vertical.divide (cart n) (C.analytic he.1 (B.analytic hb)) hu rfl
    (hh.mono fun _ hw => hw.2.2.1)
  have hs : C.slope B.g (z, u z) = H (z, u z) := by
    have h₁ := vertical_value (d := 1) (F := B.g ∘ C.chart) (a := u) rfl ha (by simpa using hv)
    simpa only [slope, Nat.factorial_one, Nat.cast_one, one_mul] using h₁
  have hne : p.value B.label ≠ 0 := by
    intro e
    have := B.phase_pow hx
    rw [e, zero_pow B.pos.ne'] at this
    exact zero_ne_one this
  rw [hs]
  refine ((ha.continuousAt.tendsto.comp h.tendsto.fst_nhds).div (h.sections B.label hx) hne).congr' ?_
  filter_upwards [h.cover, h.tendsto.fst_nhds.eventually hv,
    h.tendsto.fst_nhds.eventually ((C.chart.continuousAt he.1).eventually
      (B.box.chart.open_source.eventually_mem hb))] with w hw hw' hw''
  change H w.1 / (B.g (C.chart w.1) / w.2 ^ (m / d)) = w.2 ^ (m / d) / (w.1.2 - u w.1.1)
  have hn : B.g (C.chart w.1) ≠ 0 := by
    intro e
    have hp := B.eq (C.chart w.1) hw''
    rw [show π (C.chart w.1) = w.2 ^ m from hw.1, e, zero_pow B.pos.ne'] at hp
    exact pow_ne_zero m hw.2 hp
  change B.g (C.chart w.1) = (w.1.2 - u w.1.1) * H w.1 at hw'
  rw [hw'] at hn ⊢
  rw [div_div_eq_mul_div, mul_comm, div_mul_eq_div_div, div_right_comm, mul_div_cancel_right₀ _
    (right_ne_zero_of_mul hn)]

theorem ratio_off (h : C.Approach p (z, a) l) (hu : AnalyticAt ℂ u z)
    (hne : u z ≠ a) (hd : 0 < m / d) :
    Tendsto (fun w => ratio m d w (u w.1.1)) l (𝓝 0) := by
  have hh := (h.tendsto.snd_nhds.pow (m/d)).div
    (h.tendsto.fst_nhds.snd_nhds.sub (hu.continuousAt.tendsto.comp h.tendsto.fst_nhds.fst_nhds))
    (sub_ne_zero.mpr hne.symm)
  rw [zero_pow hd.ne', zero_div] at hh
  exact hh

end Approach

end Axis
end SmallEigenvalues
