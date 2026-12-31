module

public import SmallEigenvalues.Sheets.Point

/-!
# Locally constant choices of ordinary sheets

We keep track of how a subset of the ordinary sheets changes when the
transverse coordinate changes. The same constant root of unity multiplies
both the coordinate and its label.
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

namespace Central

@[expose] def good (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ) (n m : ℕ) :=
  {p : Point E π m | p.x ∈ ordinary E π n}

@[expose] def ChoiceOn (n : ℕ) (T : Set (Point E π m)) : Prop :=
  ∀ p ∈ good E π n m, ∀ᶠ q in 𝓝 p, q ∈ T ↔ p ∈ T

theorem good_open : IsOpen (good E π n m) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨d, g, h⟩
  filter_upwards [continuous_projection.continuousAt.eventually h.nearby] with q hq
  exact ⟨d, g, hq q.central⟩

end Central

namespace RootBox

variable (B : RootBox E π n m d)

@[expose] def selected (T : Set (Point E π m)) (x : X) (ζ : ℂ) : Prop :=
  ∃ p ∈ T, p.x = x ∧ p.value B.label = ζ

theorem selected_iff (T : Set (Point E π m)) (hx : p.x ∈ B.box.chart.source) :
    B.selected T p.x (p.value B.label) ↔ p ∈ T := by
  constructor
  · rintro ⟨q, hq, he, hζ⟩
    rwa [B.unique hx he hζ] at hq
  exact fun h => ⟨p, h, rfl, rfl⟩

theorem phase_change {C : RootBox E π n m d}
    (hb : p.x ∈ B.box.chart.source) (hc : p.x ∈ C.box.chart.source)
    (he : ∀ᶠ y in 𝓝 p.x, C.g y = ζ * B.g y) :
    p.value C.label = ζ * p.value B.label := by
  obtain ⟨l, hl, ht, _, hv⟩ := p.graph
  refine tendsto_nhds_unique (hv C.label hc) (((hv B.label hb).const_mul ζ).congr' ?_)
  filter_upwards [ht (continuousAt_fst.eventually he)] with w hw
  change ζ * (B.g w.1 / w.2 ^ (m / d)) = C.g w.1 / w.2 ^ (m / d)
  rw [hw, mul_div_assoc]

theorem selected_change {C : RootBox E π n m d} (T : Set (Point E π m))
    (hb : x ∈ B.box.chart.source) (hc : x ∈ C.box.chart.source)
    (he : ∀ᶠ y in 𝓝 x, C.g y = ζ * B.g y) (hz : ζ ≠ 0) (a : ℂ) :
    C.selected T x (ζ * a) ↔ B.selected T x a := by
  have h (p : Point E π m) (hp : p.x = x) :
      p.value C.label = ζ * p.value B.label :=
    B.phase_change (hp.symm ▸ hb) (hp.symm ▸ hc) (hp.symm ▸ he)
  constructor
  · rintro ⟨p, ht, hp, hv⟩
    exact ⟨p, ht, hp, mul_left_cancel₀ hz ((h p hp).symm.trans hv)⟩
  rintro ⟨p, ht, hp, hv⟩
  exact ⟨p, ht, hp, (h p hp).trans (congrArg (ζ * ·) hv)⟩

variable [T2Space X] [CompactSpace (Point E π m)]

/-- Compactness and separation in the fibre give a full neighbourhood
downstairs on which every point with the chosen label lies in U. -/
theorem near_label (hx : p.x ∈ B.box.chart.source) {U : Set (Point E π m)} (hu : U ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 p.x, ∀ q : Point E π m, q.x = y → q.value B.label = p.value B.label → q ∈ U := by
  let V := {q : Point E π m | q.x ∈ B.box.chart.source ∧ q.value B.label ≠ p.value B.label}
  have ho : IsOpen V := isOpen_evaluation B.label isClosed_singleton.isOpen_compl
  let K := (interior U ∪ V)ᶜ
  have hk : IsCompact K := (isOpen_interior.union ho).isClosed_compl.isCompact
  have hn : p.x ∉ Point.x '' K := by
    rintro ⟨q, hq, he⟩
    apply hq
    by_cases h : q.value B.label = p.value B.label
    · rw [B.unique hx he h]
      exact Or.inl (mem_interior_iff_mem_nhds.mpr hu)
    exact Or.inr ⟨he.symm ▸ hx, h⟩
  filter_upwards [(hk.image continuous_projection).isClosed.isOpen_compl.eventually_mem hn]
    with y hy q hq he
  by_contra h
  exact hy ⟨q, fun h₁ => h₁.elim (fun h₂ => h (interior_subset h₂))
    (fun h₂ => h₂.2 he), hq⟩

theorem selected_near {T : Set (Point E π m)} (hc : ChoiceOn n T)
    (hx : x ∈ B.box.chart.source) (hp : π x = 0) (he : ζ ^ d = 1) :
    ∀ᶠ y in 𝓝 x, π y = 0 → (B.selected T y ζ ↔ B.selected T x ζ) := by
  obtain ⟨p, rfl, rfl⟩ := B.exists_point hx hp he
  have h := hc p ⟨d, B.g, B.root hx hp⟩
  rw [B.selected_iff T hx]
  filter_upwards [B.box.chart.open_source.eventually_mem hx,
    B.near_label hx (U := {q | q ∈ T ↔ p ∈ T}) h] with y hy hm hy'
  obtain ⟨q, rfl, he'⟩ := B.exists_point hy hy' he
  rw [← he', B.selected_iff T hy]
  exact hm q rfl he'

end RootBox

end SmallEigenvalues
