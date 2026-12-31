module

public import SmallEigenvalues.Upper.Flow.Control
public import SmallEigenvalues.Upper.Radial
public import UniformSkoda.TestFunction.DivisorBump
public import UniformSkoda.TestFunction.VolumeBoundSwap
public import UniformSkoda.Snc.Strata

/-!
# Adapted charts and the central cutoff

Mark the branch of the chosen component as coordinate zero. The
cutoff is the product over the remaining branch coordinates, with
empty product one on a chart meeting no other component.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper

open Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d} {i : I}

structure Sheet (S : Family E X I d) (i : I) where
  P : S.Polydisc
  label : P.label none = i

namespace Sheet

variable (D : Sheet S i) {ε : ℝ} {x : X}

@[expose] def patch : S.DivisorPatch i := ⟨D.P, none, D.label⟩

@[expose] def coord (j : Fin D.P.p) (x : X) : ℂ := (D.P.map.symm x).1 (some j)

@[expose] def factors (ε : ℝ) (x : X) : ℝ := ∏ j, radial ε (D.coord j x)

@[expose] def central (ε : ℝ) : Set (Ambient D.P.p D.P.q) :=
  region D.P.p D.P.q ε ∩ {z | z.1 none = 0}

theorem central_compact (ε : ℝ) : IsCompact (D.central ε) :=
  (region_compact _ _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem on_component {z : Ambient D.P.p D.P.q} (hz : z ∈ ball 0 1) :
    D.P.map z ∈ S.component i ↔ z.1 none = 0 := by
  simpa only [D.label] using D.P.mem_component_iff none (ball_subset_closedBall hz)

theorem central_mem {z : Ambient D.P.p D.P.q} (hz : z ∈ D.central ε) :
    D.P.map z ∈ S.component i := (D.on_component (region_mem hz.1)).mpr hz.2

theorem central_label (hε : 0 < ε) {z : Ambient D.P.p D.P.q} (hz : z ∈ D.central ε)
    {j : I} (hj : D.P.map z ∈ S.component j) : j = i := by
  obtain ⟨k, rfl, hk⟩ := (D.P.branches z (ball_subset_closedBall (region_mem hz.1)) j).mp hj
  cases k with
  | none => exact D.label
  | some j => exact ((norm_pos_iff.mp (hε.trans_le (hz.1.2 j))) hk).elim

theorem coord_apply (j : Fin D.P.p) {z : Ambient D.P.p D.P.q} (hz : z ∈ ball 0 1) :
    D.coord j (D.P.map z) = z.1 (some j) := by
  rw [coord, D.P.map.left_inv (D.P.source (ball_subset_closedBall hz))]

theorem coord_smooth {Q : S.Polydisc} {z : Ambient Q.p Q.q} (hz : z ∈ ball 0 1)
    (hx : Q.map z ∈ D.patch.outer) (j : Fin D.P.p) :
    ContDiffAt ℝ ∞ (D.coord j ∘ Q.map) z := by
  obtain ⟨w, hw, he⟩ := D.patch.outer_subset hx
  have ha : ContDiffAt ℂ ∞ (D.P.map.symm ∘ Q.map) z :=
    (Family.Polydisc.analyticAt_transition hz hw he.symm).contDiffAt
  exact contDiffAt_pi.mp (ha.restrict_scalars ℝ).fst (some j)

theorem factors_smooth {Q : S.Polydisc} {z : Ambient Q.p Q.q} (hz : z ∈ ball 0 1)
    (hx : Q.map z ∈ D.patch.outer) (hε : 0 < ε) (h₁ : ε < 1) :
    ContDiffAt ℝ ∞ (D.factors ε ∘ Q.map) z := by
  exact contDiffAt_prod (t := Finset.univ) fun j _ =>
    (radial_smooth hε h₁).contDiffAt.comp z (D.coord_smooth hz hx j)

theorem factors_param (x : X) : ContinuousOn (fun ε => D.factors ε x) (Ioo 0 1) :=
  continuousOn_finsetProd _ fun _ _ => radial_param _

theorem factors_nonneg (ε : ℝ) (x : X) : 0 ≤ D.factors ε x :=
  Finset.prod_nonneg fun _ _ => radial_nonneg _ _

theorem factors_le_one (ε : ℝ) (x : X) : D.factors ε x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => radial_nonneg _ _) fun _ _ => radial_le_one _ _

theorem factors_one (hε : 0 < ε) (h₁ : ε < 1)
    (hx : ∀ j, √ε ≤ ‖D.coord j x‖) : D.factors ε x = 1 :=
  Finset.prod_eq_one fun j _ => radial_one hε h₁ (hx j)

/-- On the central fibre a nonzero term forces every unmarked
coordinate to be away from zero. -/
theorem of_support (hε : 0 < ε) (hx : x ∈ S.fibre 0) (ho : x ∈ D.patch.outer)
    (hf : D.factors ε x ≠ 0) :
    ∃ z ∈ D.central ε, D.P.map z = x := by
  obtain ⟨z, hz, rfl⟩ := ho
  have hz' : z ∈ ball 0 1 := closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 1) hz
  have ja (j : Fin D.P.p) : ε < ‖z.1 (some j)‖ := by
    have hj := Finset.prod_ne_zero_iff.mp hf j (Finset.mem_univ _)
    change radial ε (D.coord j (D.P.map z)) ≠ 0 at hj
    rw [D.coord_apply j hz'] at hj
    exact lt_of_not_ge fun h => hj (radial_zero h)
  refine ⟨z, ⟨⟨hz, fun j => (ja j).le⟩, ?_⟩, rfl⟩
  change S.π (D.P.map z) = 0 at hx
  rw [D.P.equation z (ball_subset_closedBall hz'), Fintype.prod_option] at hx
  have hj : ∏ j, z.1 (some j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => norm_pos_iff.mp (hε.trans (ja j))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left D.P.a_ne)).resolve_right hj

theorem exists_centred (hx : x ∈ S.component i) : ∃ D : Sheet S i, D.P.map 0 = x := by
  obtain ⟨P, _, rfl⟩ := S.exists_framed (S.vertical _ hx)
  obtain ⟨k, hk, _⟩ := (P.branches 0 (mem_closedBall_self zero_le_one) i).mp hx
  refine ⟨⟨P.swapBranch k, ?_⟩, ?_⟩
  · change P.label (Equiv.swap none k none) = i
    rwa [Equiv.swap_apply_left]
  · change P.map (UniformSkoda.TestFunction.swapFirst k 0) = P.map 0
    rw [map_zero]

end Sheet

/-- The finite list will also index the estimates for the transported energy. -/
structure Cover (S : Family E X I d) (i : I) where
  charts : Finset (Sheet S i)
  covers : S.component i ⊆ ⋃ D ∈ charts, D.patch.inner

theorem exists_cover (S : Family E X I d) (i : I) : Nonempty (Cover S i) := by
  have hK := S.model.isCompact_central.of_isClosed_subset (S.isClosed_component i) (S.vertical i)
  have hu : S.component i ⊆ ⋃ D : Sheet S i, D.patch.inner := by
    intro x hx
    obtain ⟨D, rfl⟩ := Sheet.exists_centred hx
    exact mem_iUnion.mpr ⟨D, 0, mem_ball_self (by norm_num), rfl⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun D : Sheet S i => D.patch.inner)
    (fun D => D.patch.inner_open) hu
  exact ⟨s, hs⟩

end SmallEigenvalues.Upper
