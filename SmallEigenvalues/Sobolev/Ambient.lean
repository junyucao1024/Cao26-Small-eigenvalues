module

public import SmallEigenvalues.Sobolev.Local
public import SmallEigenvalues.Regular.Level
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Choosing charts and cutoffs on the total space

All radii are chosen in ambient coordinates, before taking any
fibre. The outer cutoff extends the coordinate map, the middle one
controls volume, and the inner one localizes an arbitrary test function.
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

local notation "c" => chartAt E

structure Ambient (D : Degeneration E X n) where
  centre : X
  V : Frame X
  mem : V ∈ D.frames
  R : ℝ
  pos : 0 < R
  K : ℝ
  target : closedBall (c centre centre) (8 * R) ⊆ (c centre).target
  potential : ∀ v ∈ closedBall (c centre centre) (8 * R), (c centre).symm v ∈ V.domain ∧
    ContDiffAt ℝ 2 (V.pot ∘ (c centre).symm) v
  bound : Comparison (V.pot ∘ (c centre).symm) (closedBall (c centre centre) (8 * R)) K
  small : correction n K * (K * (16 * R)) ≤ 1 / 2

namespace Ambient

theorem exists_at (D : Degeneration E X n) (hn : 0 < n) (x : X) :
    ∃ P : Ambient D, P.centre = x := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  obtain ⟨V, hv, hx⟩ := D.kahler.cover x
  have hf := D.kahler.smooth V hv x hx
  obtain ⟨K, U, hu, H⟩ := comparison hf (D.kahler.positive V hv x hx)
  have ht := (c x).open_target.mem_nhds (mem_chart_target E x)
  have hi := ((c x).continuousOn_symm.continuousAt ht).tendsto
  rw [(c x).left_inv (mem_chart_source _ _)] at hi
  have he := ((hf.of_le (m := 2) (by simp)).eventually (by simp))
  obtain ⟨ρ, hρ, h₁⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ht (inter_mem hu (inter_mem (hi (V.isOpen.mem_nhds hx)) he)))
  have hk := H.pos
  have hp := correction_pos hn hk
  let r := min (ρ / 8) ((1 / 2) / (correction n K * K * 16))
  have hr : 0 < r := by unfold r; positivity
  have h₂ := closedBall_subset_closedBall (x := c x x)
    (show 8 * r ≤ ρ by linarith only [show r ≤ ρ / 8 from min_le_left _ _])
  refine ⟨⟨x, V, hv, r, hr, K, fun _ h => (h₁ (h₂ h)).1, fun _ h => (h₁ (h₂ h)).2.2,
    H.mono (fun _ h => (h₁ (h₂ h)).2.1), ?_⟩, rfl⟩
  have h₃ := (le_div_iff₀ (by positivity : 0 < correction n K * K * 16)).mp
    (show r ≤ (1 / 2) / (correction n K * K * 16) from min_le_right _ _)
  linarith only [h₃]

variable (P : Ambient D)

abbrev chart := c P.centre

@[expose] def origin : E := P.chart P.centre

@[expose] def potentialFn : E → ℝ := P.V.pot ∘ P.chart.symm

@[expose] def region (r : ℝ) : Set X :=
  P.chart.source ∩ P.chart ⁻¹' ball P.origin (r * P.R)

@[expose] def zone (s : ℂ) (r : ℝ) : Set (level D.π s) := Subtype.val ⁻¹' P.region r

theorem region_open (r : ℝ) : IsOpen (P.region r) :=
  P.chart.isOpen_inter_preimage isOpen_ball

theorem zone_open (s : ℂ) (r : ℝ) : IsOpen (P.zone s r) :=
  (P.region_open r).preimage continuous_subtypeVal

theorem zone_mono {r t : ℝ} (h : r ≤ t) : P.zone s r ⊆ P.zone s t :=
  fun _ hx => ⟨hx.1, ball_subset_ball (mul_le_mul_of_nonneg_right h P.pos.le) hx.2⟩

theorem centre_mem : P.centre ∈ P.region 1 :=
  ⟨mem_chart_source _ _, mem_ball_self (mul_pos one_pos P.pos)⟩

theorem mem_full {x : X} (hx : x ∈ P.region 6) :
    P.chart x ∈ closedBall P.origin (8 * P.R) :=
  ball_subset_closedBall (ball_subset_ball
    (mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 8) P.pos.le) hx.2)

@[expose] def extend {Y : Type*} [Zero Y] (f : E → Y) : X → Y :=
  P.chart.source.indicator (f ∘ P.chart)

theorem extend_eq {Y : Type*} [Zero Y] (f : E → Y) {x : X} (hx : x ∈ P.chart.source) :
    P.extend f x = f (P.chart x) := indicator_of_mem hx _

theorem extend_germ {Y : Type*} [Zero Y] (f : E → Y) {x : X} (hx : x ∈ P.chart.source) :
    P.extend f =ᶠ[𝓝 x] f ∘ P.chart := by
  filter_upwards [P.chart.open_source.mem_nhds hx] with y hy
  exact P.extend_eq f hy

variable [FiniteDimensional ℂ E] [T2Space X]

theorem supported {Y : Type*} [Zero Y] (f : E → Y) {r : ℝ} (hr : r ≤ 8)
    (hf : Function.support f ⊆ ball P.origin (r * P.R)) :
    tsupport (P.extend f) ⊆ P.chart.symm '' closedBall P.origin (r * P.R) := by
  let := FiniteDimensional.proper ℂ E
  have ht := (closedBall_subset_closedBall (x := P.origin)
    (mul_le_mul_of_nonneg_right hr P.pos.le)).trans P.target
  refine closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn
    (P.chart.continuousOn_symm.mono ht)).isClosed
  intro x hx
  have h : x ∈ P.chart.source := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  exact ⟨P.chart x, ball_subset_closedBall (hf (show f (P.chart x) ≠ 0 from
    fun he => hx ((P.extend_eq _ h).trans he))), P.chart.left_inv h⟩

theorem support_source {Y : Type*} [Zero Y] (f : E → Y)
    (hf : Function.support f ⊆ ball P.origin (8 * P.R)) :
    tsupport (P.extend f) ⊆ P.chart.source := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := P.supported f le_rfl hf hx
  exact P.chart.map_target (P.target hv)

theorem support_zone {r t : ℝ} (hr : r < t) (ht : t ≤ 8) {f : E → ℝ}
    (hf : Function.support f ⊆ ball P.origin (r * P.R)) :
    tsupport (P.extend f ∘ Subtype.val) ⊆ P.zone s t := by
  have h : tsupport (P.extend f ∘ (Subtype.val : level D.π s → X)) ⊆
      Subtype.val ⁻¹' tsupport (P.extend f) :=
    closure_minimal (fun _ hx => subset_tsupport _ hx)
      ((isClosed_tsupport _).preimage continuous_subtypeVal)
  intro x hx
  have hh := P.supported f (hr.le.trans ht) hf (h hx)
  have hi : closedBall P.origin (r * P.R) ⊆ P.chart.target :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (hr.le.trans ht) P.pos.le)).trans P.target
  change x.val ∈ P.region t
  obtain ⟨v, hv, he⟩ := hh
  rw [← he]
  refine ⟨P.chart.map_target (hi hv), ?_⟩
  rw [mem_preimage, P.chart.right_inv (hi hv)]
  exact closedBall_subset_ball (mul_lt_mul_of_pos_right hr P.pos) hv

end Ambient

end SmallEigenvalues.Sobolev
