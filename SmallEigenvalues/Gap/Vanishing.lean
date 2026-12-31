module

public import SmallEigenvalues.Gap.Sequence

/-!
# Local loss of mass on an ordinary sheet

Limits of the phase sections make the definition independent of the
chosen power chart. If all labels above a point have vanishing mass, the
same holds in a single neighbourhood downstairs.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace Sequence

variable (L : Sequence D m)

variable {p q : Point E D.π m}


@[expose] def region (U : Set X) (B : RootBox E D.π n m d) (ζ : ℂ) (j : ℕ) :=
  {y ∈ U | B.label.f (y, L.t j) = ζ}

@[expose] def OnSheet (p : Point E D.π m) :=
  ∃ d, ∃ B : RootBox E D.π n m d, p.x ∈ B.box.chart.source ∧
    ∃ U ∈ 𝓝 p.x, L.Vanishes (L.region U B (p.value B.label))

variable {L}

theorem OnSheet.in_chart (h : L.OnSheet p) (B : RootBox E D.π n m d)
    (hp : p.x ∈ B.box.chart.source) :
    ∃ U ∈ 𝓝 p.x, L.Vanishes (L.region U B (p.value B.label)) := by
  obtain ⟨_, A, ha, U, hu, hs⟩ := h
  have he : ∀ᶠ w in 𝓝[B.sector (p.value B.label)] (p.x, 0),
      A.label.f w = p.value A.label := by
    filter_upwards [eventually_mem_nhdsWithin,
      (continuousAt_fst.eventually (A.box.chart.open_source.eventually_mem ha)).filter_mono
        nhdsWithin_le_nhds,
      (B.approach hp (s := A.label) ha).eventually
        (roots_isolated A.pos (p.value A.label))] with w hw hx hh
    exact hh (A.root_pow hx hw.1)
  obtain ⟨V, hv, W, hw, hh⟩ := mem_nhds_prod_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨U ∩ V, inter_mem hu hv, hs.mono ?_⟩
  filter_upwards [L.zero.eventually (show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ W from hw)] with j hj x hx hx'
  exact ⟨hx'.1.1, hh (show (x, L.t j) ∈ V ×ˢ W from ⟨hx'.1.2, hj⟩)
    ⟨⟨hx, L.ne j⟩, hx'.2⟩⟩

theorem OnSheet.near (h : L.OnSheet p) : ∀ᶠ q in 𝓝 p, L.OnSheet q := by
  obtain ⟨d, A, ha, U, hu, hs⟩ := h
  filter_upwards [A.phase_near ha, continuous_projection.continuousAt.eventually
    (eventually_mem_nhds_iff.mpr hu)] with q hq hq'
  refine ⟨d, A, hq.1, U, hq', ?_⟩
  rwa [hq.2]

theorem all_labels (B : RootBox E D.π n m d) (hx : x ∈ B.box.chart.source)
    (hz : D.π x = 0) (h : ∀ p : Point E D.π m, p.x = x → L.OnSheet p) : L.Away x := by
  let S := {ζ : ℂ | ζ ^ d = 1}
  have hf : S.Finite := finite_phases B.pos
  have hu (ζ : ℂ) (hζ : ζ ∈ S) : ∃ U ∈ 𝓝 x, L.Vanishes (L.region U B ζ) := by
    obtain ⟨p, hp, he⟩ := B.exists_point hx hz hζ
    rw [← he, ← hp]
    exact (h p hp).in_chart B (hp.symm ▸ hx)
  choose! U ho hs using hu
  have hi := hf.eventually_all.mpr (fun a ha => show ∀ᶠ y in 𝓝 x, y ∈ U a from ho a ha)
  refine ⟨B.box.chart.source ∩ {y | ∀ a ∈ S, y ∈ U a},
    inter_mem (B.box.chart.open_source.mem_nhds hx) hi,
    (vanishes_union hf (U := fun a => L.region (U a) B a) hs).mono ?_⟩
  refine Eventually.of_forall fun j y hy hy' => ?_
  let ζ := B.label.f (y, L.t j)
  have hζ : ζ ∈ S := B.root_pow (w := (y, L.t j)) hy'.1 ⟨hy, L.ne j⟩
  exact mem_iUnion₂.mpr ⟨ζ, hζ, hy'.2 ζ hζ, rfl⟩

end Sequence

end SmallEigenvalues.Gap
