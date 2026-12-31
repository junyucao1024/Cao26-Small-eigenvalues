module

public import SmallEigenvalues.Regular.Density
public import SmallEigenvalues.Regular.Propagation
import SmallEigenvalues.Geometry.Plurisubharmonic

/-!
# Local Skoda estimates at a regular value

On a fixed pair of balls the chart potential and the density have
uniform upper bounds. The positive lower bound used for propagation
comes from a potentially smaller ball inside an overlap.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

open MeasureTheory
open scoped ENNReal

namespace Regular

variable {D : Degeneration E X n} {t : ℂ} [T2Space X] [MeasurableSpace X] [BorelSpace X]

variable [IsManifold 𝓘(ℂ, E) ω X]
    {B : Box E D.π n} {z : Space n} {r : ℝ}

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- A product chart and a frame containing x. -/
theorem centre (hs : s ≠ 0) {x : X} (hx : x ∈ level D.π s) :
    ∃ (B : Box E D.π n) (V : Frame X) (z : Space n),
      V ∈ D.frames ∧ (s, z) ∈ B.tube V ∧ B.point s z = x := by
  obtain ⟨P, hp⟩ := D.regular x ((show D.π x = s from hx).trans_ne hs)
  obtain ⟨W, hw, hw'⟩ := D.kahler.cover x
  have he := P.recover hp (show D.π x = s from hx)
  exact ⟨P, W, P.coord x, hw, ⟨P.coord_mem hp hx, show P.point s _ ∈ W.domain by rwa [he]⟩, he⟩

/-- A fixed positive amount of mass in a box where the projection
depends only on the transverse coordinate. This applies at ordinary
points of a multiple fibre as well as at regular points. -/
theorem mass_of_box (D : Degeneration E X n) (B : Box E π n) {P : ℂ → ℂ}
    (hπ : ∀ y ∈ B.chart.source, D.π y = P (π y))
    {U : Set X} (hu : IsOpen U) {x : X} (hx : x ∈ B.chart.source)
    (hx' : x ∈ U) (hs : π x = s) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝 s, ∀ G : MetricFibre D (P t),
      ENNReal.ofReal m ≤ G.volume (Subtype.val ⁻¹' U) := by
  classical
  obtain ⟨V, hv, hxv⟩ := D.kahler.cover x
  let z := B.coord x
  have he : B.point s z = x := B.recover hx hs
  have hz : (s, z) ∈ B.tube V :=
    ⟨B.coord_mem hx hs, show B.point s z ∈ V.domain by rwa [he]⟩
  let c := B.density V (s, z) / 2
  have hp := B.density_pos D.kahler hv hz
  have hc : 0 < c := half_pos hp
  have h : ∀ᶠ p in 𝓝 (s, z), p ∈ B.tube V ∧ B.chart.symm p ∈ U ∧ c < B.density V p := by
    have h' : B.chart.symm (s, z) ∈ U := by change B.point s z ∈ U; rwa [he]
    exact ((B.isOpen_tube V).eventually_mem hz).and
      (((B.chart.symm.continuousAt hz.1).eventually (hu.eventually_mem h')).and
        ((B.density_continuous D.kahler hv hz).eventually (lt_mem_nhds (half_lt_self hp))))
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp h
  rw [← closedBall_prod_same] at hr'
  have hb : 0 < volume.real (ball z r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hr).ne' measure_ball_lt_top.ne
  refine ⟨c * volume.real (ball z r), mul_pos hc hb, ?_⟩
  filter_upwards [closedBall_mem_nhds s hr] with t ht G
  let := G.connected
  have hR (w : Space n) (hw : w ∈ ball z r) := hr' (a := (t, w)) ⟨ht, ball_subset_closedBall hw⟩
  have hl (w : Space n) (hw : w ∈ B.domain t) : B.point t w ∈ level D.π (P t) :=
    (hπ _ (B.point_mem hw)).trans (congrArg P (show π (B.point t w) = t from B.point_level hw))
  let q : Space n → level D.π (P t) := fun w =>
    if h : w ∈ B.domain t then ⟨B.point t w, hl w h⟩ else Classical.arbitrary _
  have heq (w) (hw : w ∈ B.domain t) : (q w).val = B.point t w := by simp [q, hw]
  have hi : q '' ball z r ⊆ Subtype.val ⁻¹' U := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_preimage, heq w (hR w hw).1.1]
    exact (hR w hw).2.1
  have hv' : G.volume (q '' ball z r) =
      ∫⁻ w in ball z r, ENNReal.ofReal (B.density V (t, w)) := by
    simpa only [setLIntegral_one, mul_one] using G.integral_slice B heq hv measurableSet_ball
      (fun w hw => (hR w hw).1) (fun _ => 1) measurable_const
  apply le_trans _ (measure_mono (μ := G.volume) hi)
  rw [hv',
    ENNReal.ofReal_mul hc.le, ofReal_measureReal measure_ball_lt_top.ne, ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_ball fun w hw => ENNReal.ofReal_le_ofReal (hR w hw).2.2.le

theorem mass_near (D : Degeneration E X n) (hs : s ≠ 0) : MassNear D s := by
  rintro U hu ⟨x, hx, hx'⟩
  obtain ⟨B, hb⟩ := D.regular x ((show D.π x = s from hx).trans_ne hs)
  exact mass_of_box D B (P := id) (fun _ _ => rfl) hu hb hx' hx

section

omit [IsManifold 𝓘(ℂ, E) ω X]

/-- The integral comparison in a single slice, with the maximum point
allowed to move anywhere inside the smaller ball. -/
theorem local_estimate (hv : V ∈ D.frames) (hr : 0 < r) {P C H : ℝ}
    (hP : 0 ≤ P) (hC : 0 < C) (hH : 0 ≤ H) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧
      ∀ t : ℂ, ∀ Z : LogTest D t D.frames 1,
        (∀ w ∈ ball z r, (t, w) ∈ B.tube V ∧
          |B.potential V t w| ≤ P ∧ B.density V (t, w) ≤ C) →
        ∀ U : Set X, (∀ y ∈ U, y ∈ B.chart.source ∧ B.coord y ∈ closedBall z (r / 2)) →
        Z.seed U H → Z.integral U α ≤ ENNReal.ofReal A := by
  have hs := closedBall_subset_ball (half_lt_self hr) (x := z)
  obtain ⟨α, A, ha, hA, hi⟩ := UniformSkoda.local_skoda volume
    (isOpen_ball (x := z) (ε := r)) (convex_ball z r).isPreconnected
    (isCompact_closedBall z (r / 2)) hs hP hH
  refine ⟨α, C * A, ha, mul_pos hC hA, ?_⟩
  rintro t Z h U hu ⟨x, hx, h'⟩
  let := Z.fibre.connected
  let := Z.fibre.atlas
  let := Z.fibre.manifold
  let K := closedBall z (r / 2)
  have hm (w : Space n) (hw : w ∈ ball z r) : (B.lift t w).val ∈ V.domain := by
    rw [B.lift_val (h w hw).1.1]
    exact (h w hw).1.2
  have hpsh := Z.corrected (B.lift t) _ isOpen_ball
    (fun w hw => B.param (h w hw).1.1) V hv hm
  simp only [div_one] at hpsh
  have hc (y : level D.π t) (hy : y.val ∈ U) :
      B.coord y.val ∈ K ∧ B.lift t (B.coord y.val) = y := by
    obtain ⟨hy₁, hy₂⟩ := hu _ hy
    exact ⟨hy₂, (B.slice t).left_inv hy₁⟩
  have hsub : (Subtype.val : level D.π t → X) ⁻¹' U ⊆ B.lift t '' K := fun y hy =>
    ⟨B.coord y.val, hc y hy⟩
  have hb := (hi (Z.u ∘ B.lift t)
    (fun w => V.pot (B.lift t w).val) hpsh (fun w hw => by
      refine ⟨Z.nonpos _, ?_⟩
      rw [B.lift_val (h w hw).1.1]; exact (h w hw).2.1)
    ⟨_, (hc x hx).1, by rw [Function.comp_apply, (hc x hx).2]; exact h'⟩).2
  apply (lintegral_mono_set hsub).trans
  rw [Z.fibre.integral B hv measurableSet_closedBall (fun w hw => (h w (hs hw)).1)
    _ (Z.measurable_weight _), ENNReal.ofReal_mul hC.le]
  apply le_trans _ (mul_le_mul_right hb (ENNReal.ofReal C))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_closedBall fun w hw =>
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (h w (hs hw)).2.2) _

end

theorem local_skoda (D : Degeneration E X n) (hs : s ≠ 0) : Local D s := by
  intro x hx
  obtain ⟨B, V, z, hv, hz, he⟩ := centre (D := D) hs hx
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp ((B.isOpen_tube V).mem_nhds hz)
  let K := closedBall s r ×ˢ closedBall z r
  rw [← closedBall_prod_same] at hsub
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨P, hp⟩ := hk.exists_bound_of_continuousOn (f := Function.uncurry (B.potential V))
    (fun _ h => (B.smooth_potential D.kahler hv (hsub h)).continuousAt.continuousWithinAt)
  obtain ⟨C, hc⟩ := hk.exists_bound_of_continuousOn (f := B.density V)
    (fun _ h => (B.density_continuous D.kahler hv (hsub h)).continuousWithinAt)
  let U := B.chart.source ∩ B.chart ⁻¹' (univ ×ˢ ball z (r / 2))
  have hu : IsOpen U := B.chart.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball)
  have hx' : x ∈ U := by
    rw [← he]
    refine ⟨B.point_mem hz.1, ?_⟩
    rw [mem_preimage, B.coordinate hz.1]
    exact ⟨mem_univ _, mem_ball_self (half_pos hr)⟩
  refine ⟨U, hu, hx', fun H hH => ?_⟩
  obtain ⟨α, A, ha, hA, hi⟩ := local_estimate (B := B) (z := z) hv hr
    (le_max_right P 0) (one_pos.trans_le (le_max_right C 1)) hH
  refine ⟨α, A, ha, hA, ?_⟩
  filter_upwards [closedBall_mem_nhds s hr] with t ht Z hZ
  refine hi t Z ?_ U (fun _ h => ⟨h.1, ball_subset_closedBall h.2.2⟩) hZ
  intro w hw
  have h : (t, w) ∈ K := ⟨ht, ball_subset_closedBall hw⟩
  refine ⟨hsub h, ?_, ?_⟩
  · exact (hp _ h).trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((hc _ h).trans (le_max_left _ _))

end Regular
end SmallEigenvalues
