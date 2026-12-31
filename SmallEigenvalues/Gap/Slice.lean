module

public import SmallEigenvalues.Gap.Patch

/-!
# Parametrizing one ordinary sheet over t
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

namespace Patch

variable (P : Patch D m)

@[expose] def parameter (t : ℂ) := P.ζ * t ^ (m / P.d)

theorem parameter_pow (t : ℂ) : P.parameter t ^ P.d = t ^ m := by
  rw [parameter, mul_pow, P.phase, one_mul, ← pow_mul, P.B.degree]

theorem parameter_zero : P.parameter 0 = 0 := by
  rw [parameter, zero_pow P.B.exponent_pos.ne', mul_zero]

theorem fits : ∀ᶠ t in 𝓝 (0 : ℂ), P.parameter t ∈ closedBall 0 P.r := by
  have ht : Continuous P.parameter := continuous_const.mul (continuous_id.pow _)
  exact ht.continuousAt.eventually (by rw [P.parameter_zero]; exact closedBall_mem_nhds _ P.pos)

theorem in_domain (ht : P.parameter t ∈ closedBall 0 P.r) (hz : z ∈ closedBall 0 2) :
    z ∈ P.B.box.domain (P.parameter t) := (P.tube _ ht _ hz).1

/-- A fixed open set in the total space whose intersection with the
chosen sheet is parametrized by the unit ball. -/
@[expose] def unit := P.B.box.chart.source ∩ P.B.box.coord ⁻¹' ball (0 : Space n) 1

theorem open_unit : IsOpen P.unit := by
  rw [isOpen_iff_mem_nhds]
  exact fun _ h => inter_mem (P.B.box.chart.open_source.mem_nhds h.1)
    ((P.B.box.analytic_coord h.1).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h.2))

theorem phase_iff {x : X} (hn : t ≠ 0) :
    P.B.label.f (x, t) = P.ζ ↔ P.B.g x = P.parameter t := by
  exact div_eq_iff (pow_ne_zero _ hn)

variable (t) [Nonempty (level D.π (t ^ m))]

@[expose] def lift (z : Space n) : level D.π (t ^ m) := by
  classical
  by_cases hz : z ∈ P.B.box.domain (P.parameter t)
  · refine ⟨P.B.box.point (P.parameter t) z, ?_⟩
    exact (P.B.eq _ (P.B.box.point_mem hz)).trans
      ((congrArg (· ^ P.d) (show P.B.g _ = _ from P.B.box.point_level hz)).trans (P.parameter_pow t))
  · exact Classical.arbitrary _

variable {t}

theorem lift_eq (hz : z ∈ P.B.box.domain (P.parameter t)) :
    (P.lift t z).val = P.B.box.point (P.parameter t) z := by
  simp only [lift, dite_eq_left hz]

theorem param (hz : z ∈ P.B.box.domain (P.parameter t)) : Param E (P.lift t) z :=
  P.B.box.param_of_slice (fun _ h => P.lift_eq h) hz

theorem image (ht : P.parameter t ∈ closedBall 0 P.r) (hn : t ≠ 0) :
    P.lift t '' ball (0 : Space n) 1 =
      {x : level D.π (t ^ m) | x.val ∈ P.unit ∧ P.B.label.f (x.val, t) = P.ζ} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := P.in_domain ht (ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz))
    rw [mem_ofPred, P.lift_eq h, P.phase_iff hn]
    exact ⟨⟨P.B.box.point_mem h, show P.B.box.coord _ ∈ ball (0 : Space n) 1 by
      rw [Box.coord, P.B.box.coordinate h]; exact hz⟩, P.B.box.point_level h⟩
  · rintro ⟨⟨hx, hz⟩, he⟩
    have hh := (P.phase_iff hn).mp he
    refine ⟨P.B.box.coord x.val, hz, Subtype.ext ?_⟩
    rw [P.lift_eq (P.B.box.coord_mem hx hh), P.B.box.recover hx hh]

theorem subpatch {p : Point E D.π m} (hp : P.Contains p) {U : Set X} (hu : U ∈ 𝓝 p.x) :
    ∃ K : Set (Space n), IsOpen K ∧ K.Nonempty ∧ K ⊆ ball 0 1 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ z ∈ K, P.B.box.point (P.parameter t) z ∈ U := by
  let a := P.B.box.coord p.x
  have he : P.B.box.point 0 a = p.x :=
    P.B.box.recover hp.1 (P.B.root hp.1 p.central).2.1
  have hc := P.B.box.chart.continuousAt_symm (P.B.target hp.1 p.central P.ζ)
  rw [P.B.slice_zero] at hc
  have ht : Tendsto P.B.box.chart.symm (𝓝 (0, a)) (𝓝 p.x) := by
    have h' : P.B.box.chart.symm (0, a) = p.x := he
    exact h' ▸ hc.tendsto
  obtain ⟨V, hv, W, hw, hh⟩ := mem_nhds_prod_iff.mp (ht hu)
  have hW : a ∈ interior W := mem_interior_iff_mem_nhds.mpr hw
  refine ⟨interior W ∩ ball 0 1, isOpen_interior.inter isOpen_ball, ⟨a, hW, hp.2.1⟩,
    inter_subset_right, ?_⟩
  have hparam : Continuous P.parameter := continuous_const.mul (continuous_id.pow _)
  filter_upwards [hparam.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (P.parameter 0) by
    rw [P.parameter_zero]; exact hv)] with b hb z hz
  exact hh (show (P.parameter b, z) ∈ V ×ˢ W from ⟨hb, interior_subset hz.1⟩)

end Patch

end SmallEigenvalues.Gap
