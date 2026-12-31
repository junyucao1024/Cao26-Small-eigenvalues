module

public import SmallEigenvalues.Normalization.Equations
public import SmallEigenvalues.Normalization.Surjective
public import SmallEigenvalues.Resolution.Existence
public import SmallEigenvalues.Central.Multiplicity
import UniformSkoda.Coordinates

/-!
# Finiteness of the analytic components after normalization

A descending chain stabilizes on powered product charts by the ambient
analytic descending chain condition. Openness, compactness and
surjectivity give stabilization on the entire joint graph. This works
for every positive exponent, hence in particular for the product of
the original multiplicities.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues

open Central Central.Cover SmallEigenvalues.Analytic

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n m : ℕ} {D : Degeneration E X n} {c : Chart Y}

namespace Resolved

variable (R : Resolved D Y) (hm : 0 < m)

include hm in
theorem powered_zero (c : Chart Y) : powered c m 0 = c.map 0 := by
  rw [powered, Function.comp_apply, power_zero hm]

include hm in
theorem powered_open {U : Set (Ambient c.p c.q)} (ho : IsOpen U) (hs : U ⊆ ball 0 1) :
    IsOpen (powered c m '' U) := by
  rw [powered, Set.image_comp]
  refine c.opens _ (isOpenMap_powerCoordinates (fun _ => hm) _ ho) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact power_ball hm (hs hz)

theorem stable_graphSet {u : ℕ → Set (Point E D.π m)}
    (hu : Antitone u) (ha : ∀ i, upstairsAnalytic (u i)) :
    StableOn (fun i => R.graphSet hm (u i)) (R.model.fibre 0) := by
  apply StableOn.compact R.model.isCompact_central
  intro y hy
  obtain ⟨c, hc, rfl⟩ := R.model.centred y hy
  let v := fun i => powered c m ⁻¹' R.graphSet hm (u i)
  have hv : Antitone v := fun _ _ h => preimage_mono (R.graphSet_mono hm (hu h))
  let B := Ambient c.p c.q
  let L : B ≃L[ℂ] Plane (Module.finrank ℂ B) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Plane])
  obtain ⟨V, hV, ht⟩ := stableNear_of_equations L hv (ball_mem_nhds 0 one_pos)
    (fun i _ hz => graph_equations hm hc hz (ha i))
  obtain ⟨U, hs, ho, h0⟩ := _root_.mem_nhds_iff.mp (inter_mem hV (ball_mem_nhds _ one_pos))
  have he : c.map 0 ∈ powered c m '' U := ⟨0, h0, powered_zero hm c⟩
  exact ⟨_, (powered_open hm ho (hs.trans inter_subset_right)).mem_nhds he,
    (ht.mono (hs.trans inter_subset_left)).image⟩

variable [T2Space X]

include R hm in
theorem graph_noetherian : Noetherian upstairsAnalytic (univ : Set (Point E D.π m)) := by
  refine ⟨upstairsAnalytic.empty, upstairsAnalytic.full, fun _ _ => subset_univ _,
    fun _ _ => upstairsAnalytic.union, fun _ _ => upstairsAnalytic.inter, ?_⟩
  intro u ha hu
  obtain ⟨k, hk⟩ := R.stable_graphSet hm hu ha
  refine ⟨k, fun i hi j hj p _ => ?_⟩
  obtain ⟨y, rfl⟩ := R.graph_surjective hm p
  exact (R.mem_graphSet hm y.property).symm.trans ((hk i hi j hj y y.property).trans
    (R.mem_graphSet hm y.property))

end Resolved

namespace Degeneration

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    (D : Degeneration E X n)

theorem finite_irrZ : (irrZ E D.π).Finite := by
  obtain ⟨Y, _, _, R, _⟩ := D.resolve
  exact (R.graph_noetherian D.degree_pos).finite

theorem nonempty_irrZ : (irrZ E D.π).Nonempty := by
  obtain ⟨Y, _, _, R, _⟩ := D.resolve
  obtain ⟨x, hx⟩ := (D.connected 0 (by simp)).nonempty
  obtain ⟨p, _⟩ := (R.projection_range D.degree_pos).symm.subset hx
  exact (R.graph_noetherian D.degree_pos).nonempty ⟨p, trivial⟩

theorem count_well_defined : countWellDefined E D.π :=
  ⟨D.finite_components, fun _ => D.unique_localPower, D.finite_irrZ, D.nonempty_irrZ⟩

theorem count_pos : 0 < count E D.π := (Set.ncard_pos D.finite_irrZ).mpr D.nonempty_irrZ

end Degeneration
end SmallEigenvalues
