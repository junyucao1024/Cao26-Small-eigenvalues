module

public import SmallEigenvalues.Volume.Local
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# A partition on a band of regular fibres

Properness lets a finite cover of one regular fibre cover all fibres in
a small closed parameter disc. Intersecting the patches with a slightly
larger open band keeps all the supports compact in the total space.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open UniformSkoda.Snc
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X n}
    {F : Set (Frame X)} {x : X} {s : ℂ} {z : Space n}

open Metric

variable [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F)

include β in
theorem partition [T2Space X] [SecondCountableTopology X] (hs : s ≠ 0) (hs' : ‖s‖ < 1) :
    ∃ (a : Finset (Patch D F)) (χ : a → X → ℝ), (∀ i : a, i.val.Supported (χ i)) ∧
      ∀ᶠ t in 𝓝 s, ∀ x ∈ level D.π t, ∑ i, χ i x = 1 := by
  classical
  let : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : SigmaCompactSpace X := inferInstance
  let : IsManifold 𝓘(ℝ, E) ∞ X :=
    (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ω X)).of_le (by simp)
  let r := (‖s‖ + 1) / 2
  have hr : ‖s‖ < r := by unfold r; linarith
  have hk := D.proper r ((norm_nonneg _).trans_lt hr) (by unfold r; linarith)
  let U := fun P : Patch D F => P.chart.source ∩ D.π ⁻¹' ball 0 r
  have ho (P) : IsOpen (U P) := P.chart.open_source.inter (isOpen_ball.preimage D.continuous)
  have hc : level D.π s ⊆ ⋃ P, U P := by
    intro y hy
    change D.π y = s at hy
    obtain ⟨P, hp⟩ := Patch.exists_at D β (hy.trans_ne hs)
    exact mem_iUnion.mpr ⟨P, hp, mem_ball_zero_iff.mpr (hy.symm ▸ hr)⟩
  obtain ⟨a, ha⟩ := (D.compact hs').elim_finite_subcover U ho hc
  let V := fun i : a => U i.val
  have hV : level D.π s ⊆ ⋃ i : a, V i := by
    intro y hy
    obtain ⟨P, hp, hv⟩ := mem_iUnion₂.mp (ha hy)
    exact mem_iUnion.mpr ⟨⟨P, hp⟩, hv⟩
  have h := D.eventually_in hs' (isOpen_iUnion (fun i : a => ho i.val)) hV
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp h
  let K := D.π ⁻¹' closedBall s (δ / 2)
  have hK : K ⊆ ⋃ i : a, V i :=
    fun y hy => hd (closedBall_subset_ball (half_lt_self hδ) hy) (show y ∈ level D.π (D.π y) from rfl)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_closedBall.preimage D.continuous) V (fun i => ho i.val) hK
  refine ⟨a, fun i => ρ i, fun i => ?_, ?_⟩
  · refine ⟨(ρ i).contMDiff.of_le (by simp), ?_, (hρ i).trans inter_subset_left⟩
    exact hk.of_isClosed_subset (isClosed_tsupport _) fun y hy =>
      ball_subset_closedBall (hρ i hy).2
  filter_upwards [ball_mem_nhds s (half_pos hδ)] with t ht y hy
  have hy' : y ∈ K := by
    unfold K
    rw [mem_preimage, (show D.π y = t from hy)]
    exact ball_subset_closedBall ht
  simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hy'

end SmallEigenvalues.FibreVolume
