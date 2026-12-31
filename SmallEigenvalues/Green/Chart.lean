module

public import SmallEigenvalues.Green.Volume
public import SmallEigenvalues.Lower.Comparison
public import CalabiYau.MongeAmpere.Continuity.Openness.LaplacianInverse.GlobalSchauder.LocalEstimate

/-!
# Oscillation and local boundedness in a Kähler chart

On the chosen compact ball we use the inverse metric as coefficient
matrix. The bound is uniform in the function as long as its Laplacian
is the same constant there and its integral norm is bounded.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {p a z : Space n} {r R T : ℝ} {x y : M} {u f : M → ℝ}
    {W : Set (Space n)}

local notation "e" => chartAt (Space n)

variable (g : KahlerForm n M)

@[expose] def inverse (x : M) (z : Space n) := (g.metricInChart x z)⁻¹

theorem smooth_comp (hu : Smooth n u) (x : M) :
    ContDiffOn ℝ ∞ (u ∘ (e x).symm) (e x).target := by
  have h := (contMDiff_iff.mp hu).2 x 0
  have ht : ContDiffOn ℝ ∞ (u ∘ (extChartAt 𝓘(ℝ, Space n) x).symm)
      (extChartAt 𝓘(ℝ, Space n) x).target := by
    simpa [extChartAt, chartAt_self_eq] using h
  exact ht.mono (to_extended x)

theorem laplace (hu : Smooth n u) (hz : z ∈ (e x).target) :
    g.laplacian u ((e x).symm z) = complexEllipticOp (inverse g x) (u ∘ (e x).symm) z :=
  g.chartLaplacian_eq_complexEllipticOp u hu x z (to_extended x hz)

theorem chart_oscillation (hc : IsCompact W) (hs : W ⊆ (e x).target) :
    ∃ S : ℝ, 0 < S ∧ Oscillation (inverse g x) W S := by
  let α : ℝ≥0 := 1 / 2
  have ha : 0 < α := by norm_num [α]
  have ha' : α < 1 := by norm_num [α]
  have ht := hs.trans (to_extended x)
  obtain ⟨lam, K, hl, he, hh⟩ := g.exists_inverse_metric_coefficients_on_compact x W hc ht α ha'
  refine oscillation ha ha' hl ?_ he hh
  intro j k
  obtain ⟨_, _, h⟩ := g.exists_metricInChartInverseEntryHolderBound x W hc ht α ha' j k
  exact h.mono ht

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

theorem chart_bound (hn : 0 < n) (hr : 0 < R) (hr' : R ≤ 1)
    (hs : closedBall p R ⊆ (e x).target) (b T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, Smooth n u → (∫ z, |u z| ∂g.volume) ≤ T →
      (∀ z ∈ closedBall p R, g.laplacian u ((e x).symm z) = b) →
      ∀ z ∈ ball p (R / 2), |u ((e x).symm z)| ≤ B := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨S, hS, ho⟩ := chart_oscillation g (isCompact_closedBall _ _) hs
  obtain ⟨D, hd⟩ := mass_bound g hn (isCompact_closedBall _ _) ⟨p, mem_closedBall_self hr.le⟩ hs T
  obtain ⟨B, hb, h⟩ := interior_bound (Module.finrank_pos (R := ℝ) (M := Space n))
    hr hr' hS ho b D
  refine ⟨B, hb, fun u hu hi hΔ => h _ ((smooth_comp hu x).mono hs)
    (fun z hz => ?_) (hd u hu.continuous hi)⟩
  exact (laplace g hu (hs hz)).symm.trans (hΔ z hz)

end SmallEigenvalues.Green
