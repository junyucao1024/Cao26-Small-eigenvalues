module

public import SmallEigenvalues.Sheets.Degree
public import SmallEigenvalues.Central.Order
public import SmallEigenvalues.Normalization.Rotation
public import SmallEigenvalues.Regular.Box

/-!
# Root of unity labels on the normalized central fibre

In a chart with π = g^d and d dividing m the quotient g/t^(m/d)
is a bounded holomorphic section. All its values are roots of unity,
so its evaluation on the central fibre is locally constant.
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

structure RootBox (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ) (n m d : ℕ) where
  g : X → ℂ
  box : Box E g n
  pos : 0 < d
  ram : 0 < m
  dvd : d ∣ m
  eq : ∀ y ∈ box.chart.source, π y = g y ^ d

theorem Central.RootAt.box (h : RootAt E π n x d g) (hm : 0 < m) (hd : d ∣ m) :
    ∃ B : RootBox E π n m d, B.g = g ∧ x ∈ B.box.chart.source := by
  obtain ⟨hp, _, B, hx, he⟩ := h
  exact ⟨⟨g, B, hp, hm, hd, he⟩, rfl, hx⟩

theorem roots_isolated (hd : 0 < d) (ζ : ℂ) :
    ∀ᶠ w in 𝓝 ζ, w ^ d = 1 → w = ζ := by
  have hf := (finite_phases hd).sdiff (t := {ζ})
  filter_upwards [hf.isClosed.isOpen_compl.mem_nhds (show ζ ∈ _ᶜ from
    fun h => h.2 (mem_singleton ζ))] with w hw he
  exact by_contra fun h => hw ⟨he, h⟩

namespace RootBox

variable (B : RootBox E π n m d)

include B in
theorem degree : m / d * d = m := Nat.div_mul_cancel B.dvd

include B in
theorem exponent_pos : 0 < m / d :=
  Nat.div_pos (Nat.le_of_dvd B.ram B.dvd) B.pos

theorem root (hx : x ∈ B.box.chart.source) (hz : π x = 0) :
    RootAt E π n x d B.g :=
  ⟨B.pos, (pow_eq_zero_iff B.pos.ne').mp ((B.eq x hx).symm.trans hz), B.box, hx, B.eq⟩

theorem analytic {x : X} (hx : x ∈ B.box.chart.source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω B.g x := by
  have ha := B.box.chart.open_source.mem_nhds hx
  have h := (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := Space n)).contDiffAt.contMDiffAt.comp x
    (B.box.forward.contMDiffAt ha)
  exact h.congr_of_eventuallyEq (eventually_of_mem ha fun y hy => (B.box.base y hy).symm)

theorem root_pow {w : X × ℂ} (hx : w.1 ∈ B.box.chart.source) (hw : w ∈ punctured π m) :
    (B.g w.1 / w.2 ^ (m / d)) ^ d = 1 := by
  rw [div_pow, ← B.eq _ hx, ← pow_mul, B.degree, hw.1, div_self (pow_ne_zero _ hw.2)]

@[expose] def label : Section E π m where
  domain := Prod.fst ⁻¹' B.box.chart.source
  isOpen := B.box.chart.open_source.preimage continuous_fst
  f w := B.g w.1 / w.2 ^ (m / d)
  bounded := by
    refine ⟨1, fun w hw => ?_⟩
    have he := congrArg norm (B.root_pow hw.1 hw.2)
    rw [norm_pow, norm_one] at he
    exact le_of_not_gt fun h => (one_lt_pow₀ h B.pos.ne').ne' he
  holomorphic := by
    intro w hw
    let V := (Prod.fst ⁻¹' B.box.chart.source) ∩ {q : X × ℂ | q.2 ≠ 0}
    refine ⟨V, (B.box.chart.open_source.preimage continuous_fst).inter
      (isOpen_ne_fun continuous_snd continuous_const), ⟨hw.1, hw.2.2⟩,
      (fun q => B.g q.1 / q.2 ^ (m / d)), ?_, fun _ _ => rfl⟩
    intro q hq
    exact (((B.analytic hq.1).comp q contMDiffAt_fst).div₀
      (contMDiffAt_snd.pow (m / d)) (pow_ne_zero _ hq.2)).contMDiffWithinAt

theorem phase_pow (hx : p.x ∈ B.box.chart.source) : p.value B.label ^ d = 1 := by
  obtain ⟨l, hl, ht, hv, he⟩ := p.graph
  apply tendsto_nhds_unique ((he B.label hx).pow d)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hv, ht (B.label.isOpen.mem_nhds hx)] with w hw hw'
  exact (B.root_pow hw' hw).symm

theorem phase_near (hx : p.x ∈ B.box.chart.source) :
    ∀ᶠ q in 𝓝 p, q.x ∈ B.box.chart.source ∧ q.value B.label = p.value B.label := by
  obtain ⟨U, hu, ho, hz⟩ := _root_.mem_nhds_iff.mp (roots_isolated B.pos (p.value B.label))
  filter_upwards [(isOpen_evaluation B.label ho).mem_nhds ⟨hx, hz⟩] with q hq
  exact ⟨hq.1, hu hq.2 (B.phase_pow hq.1)⟩

end RootBox

end SmallEigenvalues
