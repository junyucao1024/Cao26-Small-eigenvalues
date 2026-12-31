module

public import SmallEigenvalues.Sobolev.Cutoff
public import SmallEigenvalues.Sobolev.Energy
import Mathlib.Tactic

/-!
# Uniform estimates from one ambient chart

First use the middle cutoff to get volume growth at small radii. At
large radii use the total volume. Then apply the local Sobolev estimate
to the product with the inner cutoff.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ}
    {D : Degeneration E X n}

namespace Ambient

variable (P : Ambient D)

local notation "M" => level D.π s
local notation "χ" => extChartAt 𝓘(ℝ, Space n)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]

variable [MeasurableSpace X] [BorelSpace X] {b B T : ℝ}

theorem volume_growth (hn : 0 < n) (ht : 0 < T) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, ∀ G : MetricFibre D s, G.volume.real univ ≤ T →
      Growth G.volume (P.coordinate s) (P.zone s 3) (2 * n) B := by
  obtain ⟨b, hb, hd⟩ := P.deriv_bound P.middle
  have hk := P.bound.pos
  have hr := P.pos
  have hc := correction_pos hn hk
  let δ := min P.R ((1 / 2) / correction n P.K)
  have hδ : 0 < δ := by unfold δ; positivity
  let C := meanFactor n P.K * (b * (P.R ^ (2 * n - 1))⁻¹) * T
  have hp : 0 < C := by
    have := meanFactor_pos n hk
    unfold C
    positivity
  refine ⟨C + T / δ ^ (2 * n), by positivity, fun s G hm x hx r h₀ => ?_⟩
  let := G.atlas
  let := G.manifold
  let := G.compact
  let : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  have hw := P.zone_mono (s := s) (by norm_num : (3 : ℝ) ≤ 6)
  by_cases h : r ≤ δ
  · have h₁ : r ≤ P.R := h.trans (min_le_left _ _)
    have h₂ : correction n P.K * r ≤ 1 / 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp (h.trans (min_le_right _ _))
    have hi : window (P.zone s 3) (P.coordinate s) x r ⊆
        window (P.zone s 6) (P.coordinate s) x r := fun _ hy => ⟨hw hy.1, hy.2⟩
    apply (measureReal_mono (μ := G.volume) hi).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : 0 ≤ T / δ ^ (2 * n)) : C ≤ _) (pow_nonneg h₀.le _))
    exact (P.patch G.realizes hn).volume x P.R b T hr hb hm (hw hx)
      (P.middle_smooth G.realizes) (fun y => (P.cut_range _ _ y).1) P.middle_support
      (fun _ hy => P.middle_one hx hy)
      (P.cut_grad _ G.realizes P.middle_support hb hd) h₀ h₁ h₂
  · apply ((measureReal_mono (μ := G.volume) (subset_univ _)).trans hm).trans
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
    exact le_of_not_ge h

theorem estimate (hn : 0 < n) (ht : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ∀ G : MetricFibre D s, G.volume.real univ ≤ T →
      let := G.atlas
      let := G.manifold
      let := G.compact
      ∀ u : level D.π s → ℝ, Smooth n u →
        moment G.g (P.cut P.inner s * u) (2 * exponent n) ≤ C * energy G.g u ^ exponent n := by
  obtain ⟨B, hb, hg⟩ := P.volume_growth hn ht
  obtain ⟨b, hb', hd⟩ := P.deriv_bound P.inner
  obtain ⟨J, hj, hj'⟩ := trunc_bound
  let C := (4 ^ (2 * exponent n) * levelFactor n P.K B * (1 + T) * J) ^ 2
  have hc : 0 < C := by
    have := levelFactor_pos n P.bound.pos hb
    unfold C
    positivity
  refine ⟨(C * (2 * (1 + b ^ 2))) ^ exponent n, by positivity, fun s G hm => ?_⟩
  let := G.atlas
  let := G.manifold
  let := G.compact
  dsimp only
  intro u hu
  have hs := P.inner_smooth G.realizes
  have hv := P.zone_mono (s := s) (by norm_num : (3 : ℝ) ≤ 6)
  refine cutoff_moment hn hu hs (P.cut_range _ _)
    (P.cut_grad _ G.realizes (P.inner_support.trans hv) hb' hd) hc ?_
  exact (P.patch G.realizes hn).local_sobolev (P.zone_open s 3) hv hb (hg s G hm)
    (ContMDiff.mul hs hu) (tsupport_mul_subset_left.trans P.inner_support) hm hj hj'

end Ambient

end SmallEigenvalues.Sobolev
