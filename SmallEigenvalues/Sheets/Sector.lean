module

public import SmallEigenvalues.Sheets.Phase
public import SmallEigenvalues.Analytic.Removable

/-!
# Approaching a single sheet of the cyclic base change

Write t for the new base coordinate. On the sector with constant label
ζ the coordinates are (t,z) and g = ζ t^(m/d). Bounded holomorphic
sections extend through t = 0, so every approach in the sector has
the same joint limit.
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

namespace RootBox

variable (B : RootBox E π n m d)

@[expose] def sector (ζ : ℂ) : Set (X × ℂ) :=
  {w | w ∈ punctured π m ∧ B.label.f w = ζ}

@[expose] def slice (_B : RootBox E π n m d) (ζ : ℂ) (w : ℂ × Space n) := (ζ * w.1 ^ (m / d), w.2)

@[expose] def lift (ζ : ℂ) (w : ℂ × Space n) := (B.box.chart.symm (B.slice ζ w), w.1)

theorem slice_analytic (ζ : ℂ) (w : ℂ × Space n) : AnalyticAt ℂ (B.slice ζ) w :=
  (analyticAt_const.fun_mul (analyticAt_fst.fun_pow _)).prod analyticAt_snd

theorem slice_zero (ζ : ℂ) (z : Space n) : B.slice ζ (0, z) = (0, z) := by
  simp [slice, zero_pow B.exponent_pos.ne']

theorem coords {x : X} (hx : x ∈ B.box.chart.source) (hp : π x = 0) :
    (0, B.box.coord x) = B.box.chart x := by
  have h := B.root hx hp
  exact Prod.ext ((B.box.base _ hx).trans h.2.1).symm rfl

theorem lift_zero (hx : x ∈ B.box.chart.source) (hp : π x = 0) (ζ : ℂ) :
    B.lift ζ (0, B.box.coord x) = (x, 0) := by
  rw [lift, B.slice_zero, B.coords hx hp, B.box.chart.left_inv hx, B.box.base _ hx,
    (B.root hx hp).2.1]

theorem lift_cont {w : ℂ × Space n} (hw : B.slice ζ w ∈ B.box.chart.target) :
    ContinuousAt (B.lift ζ) w :=
  ((B.box.chart.continuousAt_symm hw).comp (B.slice_analytic ζ w).continuousAt).prodMk
    continuousAt_fst

theorem lift_sector (he : ζ ^ d = 1) {w : ℂ × Space n}
    (hw : B.slice ζ w ∈ B.box.chart.target) (ht : w.1 ≠ 0) :
    B.lift ζ w ∈ B.sector ζ := by
  have hg : B.g (B.lift ζ w).1 = ζ * w.1 ^ (m / d) :=
    B.box.point_level (z := w.2) (s := ζ * w.1 ^ (m / d)) hw
  refine ⟨⟨?_, ht⟩, ?_⟩
  · rw [B.eq (B.lift ζ w).1 (B.box.chart.map_target hw), hg, mul_pow, he, one_mul, ← pow_mul, B.degree]
    rfl
  · change B.g (B.lift ζ w).1 / w.1 ^ (m / d) = ζ
    rw [hg, mul_div_cancel_right₀ _ (pow_ne_zero _ ht)]

theorem target (hx : x ∈ B.box.chart.source) (hp : π x = 0) (ζ : ℂ) :
    B.slice ζ (0, B.box.coord x) ∈ B.box.chart.target := by
  rw [B.slice_zero, B.coords hx hp]
  exact B.box.chart.map_source hx

theorem sector_neBot (hx : x ∈ B.box.chart.source) (hp : π x = 0) (he : ζ ^ d = 1) :
    (𝓝[B.sector ζ] (x, 0)).NeBot := by
  let F (t : ℂ) := (t, B.box.coord x)
  have ht : Tendsto F (𝓝[≠] 0) (𝓝 (0, B.box.coord x)) :=
    (continuousAt_id.prodMk continuousAt_const).continuousWithinAt
  have hv := B.target hx hp ζ
  have hl : Tendsto (B.lift ζ ∘ F) (𝓝[≠] 0) (𝓝[B.sector ζ] (x, 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h := (B.lift_cont hv).tendsto.comp ht
      rwa [B.lift_zero hx hp] at h
    filter_upwards [self_mem_nhdsWithin, ht.eventually
      ((B.slice_analytic ζ _).continuousAt.eventually (B.box.chart.open_target.eventually_mem hv))]
      with t h0 h1
    exact B.lift_sector he h1 h0
  exact hl.neBot

theorem extension (hx : x ∈ B.box.chart.source) (hp : π x = 0) (he : ζ ^ d = 1)
    (s : Section E π m) (hd : (x, 0) ∈ s.domain) :
    ∃ f : ℂ × Space n → ℂ, AnalyticAt ℂ f (0, B.box.coord x) ∧
      ∀ᶠ w in 𝓝 (0, B.box.coord x), w.1 ≠ 0 → s.f (B.lift ζ w) = f w := by
  obtain ⟨C, hC⟩ := s.bounded
  have hw := B.target hx hp ζ
  have hd' : B.lift ζ (0, B.box.coord x) ∈ s.domain := by rwa [B.lift_zero hx hp]
  refine SmallEigenvalues.Analytic.bounded_extension (g := Prod.fst) analyticAt_fst
    (f := s.f ∘ B.lift ζ) (C := C) ?_
  have ht := (B.slice_analytic ζ _).continuousAt.eventually (B.box.chart.open_target.eventually_mem hw)
  filter_upwards [ht, (B.lift_cont hw).eventually (s.isOpen.eventually_mem hd')]
    with w hw' hd'' hn
  refine ⟨?_, hC _ ⟨hd'', (B.lift_sector he hw' hn).1⟩⟩
  have hq := (B.box.backward.contMDiffAt (B.box.chart.open_target.mem_nhds hw')).comp w
    (B.slice_analytic ζ w).contDiffAt.contMDiffAt
  refine s.pull hq analyticAt_fst hd'' ?_
  filter_upwards [(B.slice_analytic ζ _).continuousAt.eventually
    (B.box.chart.open_target.eventually_mem hw'), continuousAt_fst.eventually_ne hn]
    with v hv hv'
  exact (B.lift_sector he hv hv').1

end RootBox

end SmallEigenvalues
