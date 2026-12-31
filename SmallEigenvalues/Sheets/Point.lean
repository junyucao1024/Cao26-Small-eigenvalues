module

public import SmallEigenvalues.Sheets.Sector

/-!
# Each ordinary point over the base has exactly the expected sheets

A phase determines all local section values, not only the value of
the coordinate used to define it. Conversely every root of unity gives
a point of the joint graph.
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

theorem section_limit (hx : x ∈ B.box.chart.source) (hp : π x = 0) (he : ζ ^ d = 1)
    (s : Section E π m) (hd : (x, 0) ∈ s.domain) :
    ∃ a, Tendsto s.f (𝓝[B.sector ζ] (x, 0)) (𝓝 a) := by
  obtain ⟨f, hf, hv⟩ := B.extension hx hp he s hd
  let F := fun w : X × ℂ => (w.2, B.box.coord w.1)
  have ht : ContinuousAt F (x, 0) :=
    continuousAt_snd.prodMk (((B.box.chart.continuousAt hx).comp (continuousAt_fst (p := (x, (0 : ℂ))))).snd)
  refine ⟨f (0, B.box.coord x), ((hf.continuousAt.tendsto.comp ht.tendsto).mono_left
    nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ht.eventually hv),
    mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually (B.box.chart.open_source.eventually_mem hx))]
    with w hw h₁ h₂
  have he' : ζ * w.2 ^ (m / d) = B.g w.1 := by
    have hz : B.g w.1 / w.2 ^ (m / d) = ζ := hw.2
    exact ((div_eq_iff (pow_ne_zero _ hw.1.2)).mp hz).symm
  have hl : B.lift ζ (F w) = w := by
    have h : B.slice ζ (F w) = B.box.chart w.1 :=
      Prod.ext (he'.trans (B.box.base _ h₂).symm) rfl
    rw [lift, h, B.box.chart.left_inv h₂]

  exact (h₁ hw.1.2).symm.trans (congrArg s.f hl)

theorem approach (hx : p.x ∈ B.box.chart.source) {s : Section E π m}
    (hd : (p.x, 0) ∈ s.domain) :
    Tendsto s.f (𝓝[B.sector (p.value B.label)] (p.x, 0)) (𝓝 (p.value s)) := by
  obtain ⟨a, ha⟩ := B.section_limit hx p.central (B.phase_pow hx) s hd
  obtain ⟨l, hl, ht, hv, he⟩ := p.graph
  have hw : l ≤ 𝓝[B.sector (p.value B.label)] (p.x, 0) := by
    refine le_inf ht (le_principal_iff.mpr ?_)
    filter_upwards [hv, ht (B.label.isOpen.mem_nhds hx),
      (he B.label hx).eventually (roots_isolated B.pos (p.value B.label))]
      with w hw hw' he'
    exact ⟨hw, he' (B.root_pow hw' hw)⟩
  rwa [← tendsto_nhds_unique (ha.mono_left hw) (he s hd)]

theorem unique (hx : p.x ∈ B.box.chart.source) (he : q.x = p.x)
    (hζ : q.value B.label = p.value B.label) : q = p := by
  refine Point.ext he (funext fun s => ?_)
  by_cases hd : (p.x, 0) ∈ s.domain
  · have : (𝓝[B.sector (p.value B.label)] (p.x, 0)).NeBot :=
      B.sector_neBot hx p.central (B.phase_pow hx)
    have h := B.approach (p := q) (he.symm ▸ hx) (s := s) (he.symm ▸ hd)
    rw [he, hζ] at h
    exact tendsto_nhds_unique h (B.approach hx hd)
  · rw [p.off _ hd, q.off _ (by rwa [he])]

theorem exists_point (hx : x ∈ B.box.chart.source) (hp : π x = 0) (he : ζ ^ d = 1) :
    ∃ p : Point E π m, p.x = x ∧ p.value B.label = ζ := by
  classical
  let l := 𝓝[B.sector ζ] (x, 0)
  have hl : l.NeBot := B.sector_neBot hx hp he
  let v := fun s : Section E π m => if (x, 0) ∈ s.domain then limUnder l s.f else 0
  have ht (s : Section E π m) (hd : (x, 0) ∈ s.domain) : Tendsto s.f l (𝓝 (v s)) := by
    obtain ⟨a, ha⟩ := B.section_limit hx hp he s hd
    have he' : v s = a := (ite_eq_left hd).trans ha.limUnder_eq
    rwa [he']
  let p : Point E π m := ⟨x, hp, v, fun _ h => ite_eq_right h,
    l, hl, nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin (fun _ h => h.1), ht⟩
  refine ⟨p, rfl, tendsto_nhds_unique (ht B.label hx) (tendsto_const_nhds.congr' ?_)⟩
  exact (eventually_mem_nhdsWithin).mono fun _ h => h.2.symm

end RootBox

end SmallEigenvalues
