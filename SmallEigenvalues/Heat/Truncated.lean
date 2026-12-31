module

public import SmallEigenvalues.Heat.Long

/-!
# The truncated Green kernel as a time integral

We work away from the diagonal. The first nonzero eigenvalue retained
is strictly positive on a fixed fibre. Uniformity of the resulting
lower bound will use a single spectral gap for the family.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {N m k : ℕ} {B : Eigenbasis g} {S c γ U t : ℝ} {x y : M}

/-- Integration starts at time zero. This expression is used off the diagonal. -/
@[expose] def high (B : Eigenbasis g) (N : ℕ) (x y : M) :=
  ∫ t in Ioi (0 : ℝ), kernel B N t x y

/-- The positive-time cutoff used to identify the Green kernel. -/
@[expose] def regularized (B : Eigenbasis g) (N : ℕ) (t : ℝ) (x y : M) :=
  ∫ r in Ioi t, kernel B N r x y

private theorem time_limit {F : ℝ → ℝ} (hi : IntegrableOn F (Ioi 0)) :
    Tendsto (fun t => ∫ r in Ioi t, F r) (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), F r)) := by
  let G := fun t : ℝ => (Ioi t).indicator F
  have hh : Tendsto (fun t => ∫ r in Ioi (0 : ℝ), G t r)
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), F r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖F r‖)
      (Eventually.of_forall fun t => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun t => Eventually.of_forall fun r => ?_) hi.norm ?_
    · by_cases hr : r ∈ Ioi t <;> simp [G, hr]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht
    exact (Set.indicator_of_mem (show r ∈ Ioi t from ht) F).symm
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [show G t = (Ioi t).indicator F by rfl, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (le_of_lt ht))]


variable [ConnectedSpace M]

namespace Control

variable (h : Control B S)
include h

theorem high_limit (hN : 0 < N) (hxy : x ≠ y) :
    Tendsto (fun t => regularized B N t x y) (𝓝[>] 0) (𝓝 (high B N x y)) := by
  apply time_limit
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (h.short_integrable hN hxy).union (h.long_integrable (B.value_pos hN) le_rfl x y)

theorem split_time (hN : 0 < N) (hg : 0 < γ) (hval : γ ≤ B.value N) (hxy : x ≠ y) :
    high B N x y = (∫ t in Ioc (0 : ℝ) 1, kernel B N t x y) +
      ∫ t in Ioi (1 : ℝ), kernel B N t x y := by
  rw [high, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (h.short_integrable hN hxy) (h.long_integrable hg hval x y)

/-- The two error terms and the zero mode, before uniform estimates. -/
theorem truncated_lower (hN : 0 < N) (hg : 0 < γ) (hval : γ ≤ B.value N) (hxy : x ≠ y) :
    -(1 / g.volume.real univ + first B N + second B N γ x y) ≤ high B N x y := by
  rw [h.split_time hN hg hval hxy, neg_add]
  exact add_le_add (h.short_lower hN hxy) (h.long_lower hg hval x y)

theorem high_lower (hN : 0 < N) (hg : 0 < γ) (hval : γ ≤ B.value N)
    (hu : Bounded B N U) (hxy : x ≠ y) :
    -(N * U ^ 2 + bound n S 1 / γ) ≤ high B N x y := by
  exact (neg_le_neg (add_le_add (first_bound hN hu) (h.second_bound N hg x y))).trans
    (h.truncated_lower hN hg hval hxy)

end Control

end SmallEigenvalues.Heat
