module

public import SmallEigenvalues.Applications.Heat
import SmallEigenvalues.Applications.Moments

/-!
# The exact number of eigenvalues tending to zero

The connected smooth fibre contributes the zero mode at index zero.
The test functions and the uniform gap at the normalization count give
both implications without assuming convergence of the positive spectrum.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Fibre

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X n)

theorem eventually_half_disc :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ ≤ 1 / 2 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with s hs ht
  exact ⟨hs, by simpa [mem_closedBall] using ht⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem vanishing_spectrum (hn : 0 < n) (k : ℕ) :
    Tendsto (fun s => frequency E n D.π D.frames s k) (𝓝[≠] (0 : ℂ)) (𝓝 0) ↔
      k < Central.count E D.π := by
  constructor
  · intro h
    by_contra! hk
    obtain ⟨γ, hg, hγ⟩ := uniform_spectral_gap D hn
    obtain ⟨s, ⟨hs, ht⟩, hl⟩ := (eventually_half_disc.and (h.eventually (gt_mem_nhds hg))).exists
    have hm := (fibre_spectrum D hn s (norm_pos_iff.mpr hs) (half_lt_one ht)).2.2.1
    exact hl.not_ge ((hγ s hs ht).trans (hm hk))
  · intro hk
    rcases k.eq_zero_or_pos with rfl | hp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_half_disc] with s hs
      exact (fibre_spectrum D hn s (norm_pos_iff.mpr hs.1) (half_lt_one hs.2)).1.symm
    obtain ⟨c, C, _, _, hb⟩ := D.bounds hn
    have hu : Tendsto (fun s => C / logLength s) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_logLength
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_half_disc] with s hs
      exact ((fibre_spectrum D hn s (norm_pos_iff.mpr hs.1) (half_lt_one hs.2)).2.1 k hp).le
    · filter_upwards [eventually_half_disc] with s hs
      rw [← abs_log_eq hs.1 (half_lt_one hs.2)]
      exact (hb s (norm_pos_iff.mpr hs.1) hs.2 k hp).2 hk

end SmallEigenvalues
