module

public import SmallEigenvalues.Regular.Data
public import SmallEigenvalues.Geometry.Realization

/-!
# Complex coordinates on a regular level set

Slice a product chart by fixing its first coordinate. The inverse
chart maps into the actual subtype, with its original topology.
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

namespace Box

variable (B : Box E π n) {x : X} {z : Space n}

/-- Chart variables on a slice. -/
@[expose] def domain (s : ℂ) : Set (Space n) := {z | (s, z) ∈ B.chart.target}

@[expose] def point (s : ℂ) (z : Space n) : X := B.chart.symm (s, z)

@[expose] def coord (x : X) := (B.chart x).2

theorem isOpen_domain (s : ℂ) : IsOpen (B.domain s) :=
  B.chart.open_target.preimage (continuous_const.prodMk continuous_id)

theorem coordinate (hz : z ∈ B.domain s) : B.chart (B.point s z) = (s, z) :=
  B.chart.right_inv hz

theorem point_mem (hz : z ∈ B.domain s) : B.point s z ∈ B.chart.source :=
  B.chart.map_target hz

theorem point_level (hz : z ∈ B.domain s) : B.point s z ∈ level π s := by
  change π (B.point s z) = s
  rw [← B.base _ (B.point_mem hz), B.coordinate hz]

theorem analytic_point (hz : z ∈ B.domain s) :
    ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω (B.point s) z := by
  have ha : ContDiffAt ℂ ω (fun w : Space n => (s, w)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (B.backward.contMDiffAt (B.chart.open_target.mem_nhds hz)).comp z ha.contMDiffAt

theorem analytic_coord (hx : x ∈ B.chart.source) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω B.coord x :=
  (contDiff_snd (𝕜 := ℂ) (E := ℂ) (F := Space n)).contDiffAt.contMDiffAt.comp x
    (B.forward.contMDiffAt (B.chart.open_source.mem_nhds hx))

theorem at_level (hx : x ∈ B.chart.source) (he : π x = s) : (s, B.coord x) = B.chart x := by
  rw [← he, ← B.base x hx]; rfl

theorem coord_mem (hx : x ∈ B.chart.source) (he : π x = s) : B.coord x ∈ B.domain s := by
  change (s, B.coord x) ∈ B.chart.target
  rw [B.at_level hx he]; exact B.chart.map_source hx

theorem recover (hx : x ∈ B.chart.source) (he : π x = s) : B.point s (B.coord x) = x := by
  rw [point, B.at_level hx he, B.chart.left_inv hx]

theorem point_injective (s : ℂ) : InjOn (B.point s) (B.domain s) := by
  intro z hz w hw h
  exact congrArg Prod.snd ((B.coordinate hz).symm.trans ((congrArg B.chart h).trans
    (B.coordinate hw)))

/-- Any lift of the slice to a level set is a valid holomorphic
parameter, including when the projection is a power of the chart variable. -/
theorem param_of_slice {f : X → ℂ} {t : ℂ} {q : Space n → level f t}
    (he : ∀ w ∈ B.domain s, (q w).val = B.point s w) (hz : z ∈ B.domain s) :
    Param E q z := by
  have hq : Subtype.val ∘ q =ᶠ[𝓝 z] B.point s :=
    eventually_of_mem ((B.isOpen_domain s).mem_nhds hz) he
  refine ⟨(B.analytic_point hz).congr_of_eventuallyEq hq, B.coord,
    B.analytic_coord (by rw [he _ hz]; exact B.point_mem hz), ?_⟩
  filter_upwards [(B.isOpen_domain s).eventually_mem hz] with w hw
  exact congrArg Prod.snd ((congrArg B.chart (he w hw)).trans (B.coordinate hw))

variable (s) [Nonempty (level π s)]

/-- An arbitrary continuation outside the open parameter domain. -/
@[expose] def lift (z : Space n) : level π s := by
  classical
  exact if hz : z ∈ B.domain s then ⟨B.point s z, B.point_level hz⟩ else Classical.arbitrary _

variable {s}

theorem lift_val (hz : z ∈ B.domain s) : (B.lift s z).val = B.point s z := by
  rw [lift, dite_eq_left hz]

theorem lift_eq (hz : z ∈ B.domain s) :
    Subtype.val ∘ B.lift s =ᶠ[𝓝 z] B.point s :=
  ((B.isOpen_domain s).eventually_mem hz).mono fun _ h => B.lift_val h

theorem param (hz : z ∈ B.domain s) : Param E (B.lift s) z :=
  B.param_of_slice (fun _ h => B.lift_val h) hz

theorem lift_injective (s : ℂ) [Nonempty (level π s)] : InjOn (B.lift s) (B.domain s) := by
  intro z hz w hw h
  exact B.point_injective s hz hw
    ((B.lift_val hz).symm.trans ((congrArg Subtype.val h).trans (B.lift_val hw)))

variable (s) in
@[expose] def slice : OpenPartialHomeomorph (level π s) (Space n) where
  toFun := B.coord ∘ Subtype.val
  invFun := B.lift s
  source := Subtype.val ⁻¹' B.chart.source
  target := B.domain s
  map_source' x hx := B.coord_mem hx x.property
  map_target' z hz := by rw [mem_preimage, B.lift_val hz]; exact B.point_mem hz
  left_inv' x hx := Subtype.ext ((B.lift_val (B.coord_mem hx x.property)).trans
    (B.recover hx x.property))
  right_inv' z hz := congrArg Prod.snd ((congrArg B.chart (B.lift_val hz)).trans (B.coordinate hz))
  open_source := B.chart.open_source.preimage continuous_subtypeVal
  open_target := B.isOpen_domain s
  continuousOn_toFun := fun x hx =>
    ((B.analytic_coord hx).continuousAt.comp continuous_subtypeVal.continuousAt).continuousWithinAt
  continuousOn_invFun := fun _ hz => (B.param hz).continuousAt.continuousWithinAt

theorem transition (C : Box E π n) (hz : z ∈ B.domain s)
    (hw : (B.lift s z).val ∈ C.chart.source) :
    ContDiffAt ℂ ω (C.slice s ∘ (B.slice s).symm) z :=
  ((C.analytic_coord hw).comp z (B.param hz).1).contDiffAt

end Box

namespace Degeneration

variable (D : Degeneration E X n)

theorem atlas [IsManifold 𝓘(ℂ, E) ω X] (hs : s ≠ 0) (hs₁ : ‖s‖ < 1) :
    ∃ _c : ChartedSpace (Space n) (level D.π s),
      IsManifold 𝓘(ℂ, Space n) ω (level D.π s) ∧
      ∀ x : level D.π s,
        Param E (chartAt (Space n) x).symm (chartAt (Space n) x x) := by
  let := D.connected_space hs₁
  have hc (x : level D.π s) : ∃ B : Box E D.π n, x.val ∈ B.chart.source :=
    D.regular x.val ((show D.π x.val = s from x.property).trans_ne hs)
  choose B hB using hc
  let c : ChartedSpace (Space n) (level D.π s) :=
    { atlas := range fun P : Box E D.π n => P.slice s
      chartAt x := (B x).slice s
      mem_chart_source := hB
      chart_mem_atlas _ := mem_range_self _ }
  refine ⟨c, ?_, fun x => (B x).param ((B x).coord_mem (hB x) x.property)⟩
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩ z hz
  exact (P.transition Q (s := s) (z := z) hz.1.1 hz.1.2).contDiffWithinAt

end Degeneration
end SmallEigenvalues
