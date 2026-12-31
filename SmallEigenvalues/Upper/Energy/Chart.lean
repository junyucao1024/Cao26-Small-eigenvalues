module

public import SmallEigenvalues.Upper.Energy.Sector
public import SmallEigenvalues.Upper.Moved
public import UniformSkoda.TestFunction.VolumeBoundLocal

/-!
# Position of the transported support and its volume bound

The marked coordinate started at zero and moved by at most ε/4.
The other coordinates started at modulus at least ε. At the endpoint
the resulting graph therefore has uniformly bounded volume density,
and each radial majorant changes by at most a factor two.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped ENNReal Topology

namespace SmallEigenvalues.Upper

open Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {i : I} {s : ℂ} {ε K : ℝ}

namespace Sheet

variable {h : S.KahlerPotentials} (D : Sheet S i) (F : Motion h D.P ε s K)
    {z : Ambient D.P.p D.P.q}

include F in
theorem moved_subset (hs : s ≠ 0) (hε : 0 < ε) : D.moved h ε s ⊆ D.P.minPatch s := by
  rw [D.moved_eq F]
  rintro _ ⟨z, hz, rfl⟩
  exact D.P.mem_minPatch hs (F.send_mem hz.1)
    ((F.sends hz.1).fibre.mpr (S.vertical i (D.central_mem hz))) (F.send_minimal hε hz.1 hz.2)


theorem send_param (hε : 0 < ε) (h₁ : ε < 1) (hz : z ∈ D.central ε)
    {u : LogSpace D.P.p D.P.q} (hu : u ∈ D.P.minDomain s)
    (he : D.P.map (F.send z) = D.P.param s u) :
    barrier ε z ≤ 2 * independent ε u := by
  have he' : F.send z = cartesianFibre (s / D.P.a) u :=
    D.P.map.injOn (D.P.source (ball_subset_closedBall (F.send_mem hz.1)))
      (D.P.source (ball_subset_closedBall hu.1.2)) he
  have hh := F.barrier_send hε h₁ hz.1
  rw [he'] at hh
  exact hh

end Sheet

variable [MeasurableSpace X] [BorelSpace X]

/-- Estimate the integral of an energy density known on a transported
support in one polydisc. The parameter and region may vary. -/
theorem min_integral (G : S.AmbientMetric) (P : S.Polydisc) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, s ≠ 0 → G.IsVolumeAt s (G.volume s) →
      ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ -Real.log ε →
      ∀ U : Set X, MeasurableSet U → U ⊆ P.minPatch s →
      ∀ f : X → ℝ≥0∞, Measurable f →
      (∀ u ∈ P.minDomain s, P.param s u ∈ U →
        f (P.param s u) ≤ ENNReal.ofReal (A * independent ε u ^ 2)) →
      (∫⁻ x in U, f x ∂G.volume s) ≤ ENNReal.ofReal (B / (-Real.log ε)) := by
  obtain ⟨C, hC, hc⟩ := G.exists_minDomain_density_bound P
  obtain ⟨D, hD, hd⟩ := independent_lintegral P.p P.q
  refine ⟨C * A * D, by positivity, ?_⟩
  intro s hs hG ε hε h₁ hL U hU hu f hf hb
  have he : (∫⁻ x in U, f x ∂G.volume s) =
      ∫⁻ x in P.minPatch s, U.indicator f x ∂G.volume s := by
    rw [setLIntegral_indicator hU, inter_eq_self_of_subset_left hu]
  rw [he, Family.Polydisc.minPatch, hG.lintegral P (P.measurableSet_minDomain s)
    inter_subset_left _ (hf.indicator hU)]
  calc
    _ ≤ ∫⁻ u in P.minDomain s, ENNReal.ofReal (C * A) *
        ENNReal.ofReal (independent ε u ^ 2) := by
      apply setLIntegral_mono' (P.measurableSet_minDomain s)
      intro u hh
      by_cases hm : P.param s u ∈ U
      · rw [indicator_of_mem hm, ENNReal.ofReal_mul hC.le, mul_assoc, ← ENNReal.ofReal_mul hA.le]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hc s hs u hh)) (hb u hh hm)
      · rw [indicator_of_notMem hm, mul_zero]
        exact zero_le
    _ ≤ ∫⁻ u in closedBall (0 : LogSpace P.p P.q) 1, ENNReal.ofReal (C * A) *
        ENNReal.ofReal (independent ε u ^ 2) :=
      lintegral_mono_set ((P.minDomain_subset_ball s).trans ball_subset_closedBall)
    _ ≤ _ := hd ε hε h₁ hL _ (mul_pos hC hA).le

end SmallEigenvalues.Upper
