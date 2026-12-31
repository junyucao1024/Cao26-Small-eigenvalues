module

public import SmallEigenvalues.Sobolev.Ambient

/-!
# The ambient coordinates on a smooth fibre

The isometric immersion is obtained from the given potential in the
total-space chart. A smooth outer cutoff extends the coordinate map
on the whole fibre, leaving it unchanged on the working region.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ}
    {D : Degeneration E X n}

namespace Ambient

variable (P : Ambient D)

local notation "M" => level D.π s
local notation "χ" => extChartAt 𝓘(ℝ, Space n)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]

def outer : ContDiffBump P.origin :=
  ⟨6 * P.R, 7 * P.R, mul_pos (by norm_num) P.pos, by linarith [P.pos]⟩

@[expose] def coordinate (s : ℂ) : level D.π s → E :=
  P.extend (fun v => P.outer v • v) ∘ Subtype.val

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem coordinate_eq {x : M} (hx : x ∈ P.zone s 6) :
    P.coordinate s x = P.chart x.val := by
  have h : P.outer (P.chart x.val) = 1 := P.outer.one_of_mem_closedBall (ball_subset_closedBall hx.2)
  rw [coordinate, Function.comp_apply, P.extend_eq _ hx.1, h, one_smul]

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] in
theorem coordinate_germ {x : M} (hx : x ∈ P.zone s 6) :
    P.coordinate s =ᶠ[𝓝 x] P.chart ∘ Subtype.val := by
  filter_upwards [(P.zone_open s 6).mem_nhds hx] with y hy
  exact P.coordinate_eq hy

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ω X] in
private theorem outer_support :
    Function.support (fun v => P.outer v • v) ⊆ ball P.origin (8 * P.R) := by
  intro v hv
  by_contra he
  have h : 7 * P.R ≤ dist v P.origin :=
    le_trans (by linarith [P.pos] : 7 * P.R ≤ 8 * P.R) (le_of_not_gt he)
  exact hv (by dsimp only; rw [P.outer.zero_of_le_dist h, zero_smul])

variable [atlas : ChartedSpace (Space n) (level D.π s)] [IsManifold 𝓘(ℂ, Space n) ω (level D.π s)]
    {g : KahlerForm n (level D.π s)} (H : Realizes (s := s) (π := D.π) E D.frames (Homeomorph.refl (level D.π s)) g)
    {x : level D.π s}

include H

omit [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X] in
theorem chart_holomorphic (hx : x.val ∈ P.chart.source) :
    ContDiffAt ℂ ω (P.chart ∘ Subtype.val ∘ (χ x).symm) (χ x x) := by
  have hi : ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω
      (Subtype.val ∘ (χ x).symm) (χ x x) := (H.param x).1
  have hj : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω P.chart x.val :=
    contMDiffOn_chart.contMDiffAt (P.chart.open_source.mem_nhds hx)
  exact (hj.comp_of_eq hi (congrArg Subtype.val
    ((χ x).left_inv (mem_extChartAt_source x)))).contDiffAt

omit [FiniteDimensional ℝ E] in
theorem smooth_extension {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (hf : ContDiff ℝ ∞ f) (hs : Function.support f ⊆ ball P.origin (8 * P.R)) :
    ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, Y) ∞ (P.extend f ∘ (Subtype.val : M → X)) := by
  intro x
  by_cases hx : x.val ∈ P.chart.source
  · have h := ((P.chart_holomorphic H hx).of_le (m := ∞) (by simp)).restrict_scalars ℝ
    refine ContMDiffAt.congr_of_eventuallyEq ?_
      ((P.extend_germ f hx).comp_tendsto continuous_subtypeVal.continuousAt)
    exact contMDiffAt_iff_source.mpr ((hf.contDiffAt.comp _ h).contMDiffAt.contMDiffWithinAt)
  · have he : P.extend f =ᶠ[𝓝 x.val] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => hx (P.support_source f hs h)
    exact contMDiffAt_const.congr_of_eventuallyEq
      (he.comp_tendsto continuous_subtypeVal.continuousAt)

theorem smooth_coordinate :
    ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ, E) ∞ (P.coordinate s) :=
  P.smooth_extension H (P.outer.contDiff.smul contDiff_id) P.outer_support

omit [FiniteDimensional ℂ E] [T2Space X] in
theorem immersed (hx : x ∈ P.zone s 6) :
    ImmersionAt g P.potentialFn (P.coordinate s) x := by
  have ht := (continuousAt_extChartAt_symm'' (I := 𝓘(ℝ, Space n))
    (mem_extChartAt_target x)).tendsto
  rw [(χ x).left_inv (mem_extChartAt_source x)] at ht
  have he := P.coordinate_germ hx
  obtain ⟨hv, hf⟩ := P.potential _ (P.mem_full hx)
  have hV : x.val ∈ P.V.domain := by rwa [P.chart.left_inv hx.1] at hv
  refine immersion ((P.chart_holomorphic H hx.1).congr_of_eventuallyEq (he.comp_tendsto ht))
    (by rw [P.coordinate_eq hx]; exact hf) ?_
  apply (H.potential x P.V P.mem hV).2.trans
  apply mddbar_congr
  filter_upwards [(P.zone_open s 6).mem_nhds hx] with y hy
  change P.V.pot y.val = P.V.pot (P.chart.symm (P.coordinate s y))
  rw [P.coordinate_eq hy, P.chart.left_inv hy.1]

theorem patch (hn : 0 < n) :
    Patch g P.potentialFn (closedBall P.origin (8 * P.R)) (P.coordinate s) (P.zone s 6) P.K := by
  have hc := P.smooth_coordinate H
  refine ⟨hn, hc.continuous, P.zone_open _ _, ?_, P.bound, fun _ hx => P.immersed H hx,
    fun x hx y hy => ?_, fun x _ => (radial_smooth _ _).comp_contMDiff hc⟩
  · intro x hx
    rw [P.coordinate_eq hx]
    exact P.mem_full hx
  · rw [P.coordinate_eq hx, P.coordinate_eq hy]
    apply le_trans _ P.small
    have hk := P.bound.pos
    have hd := correction_pos hn hk
    have h₁ := mem_closedBall.mp (P.mem_full hy)
    have h₂ := mem_closedBall.mp (P.mem_full hx)
    gcongr
    linarith only [h₁, h₂, dist_triangle_right (P.chart y.val) (P.chart x.val) P.origin]

end Ambient

end SmallEigenvalues.Sobolev
