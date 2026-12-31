module

public import SmallEigenvalues.Fibre.Disc
public import SmallEigenvalues.Fibre.Volume

/-!
# A uniform exponential moment in the metric of the spectral problem

Both the admissible potentials and the integration measure come from the
same induced Kähler form. No comparison between metrics on distinct
fibres enters the statement.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric
open UniformSkoda UniformSkoda.Snc
open scoped Topology

namespace SmallEigenvalues

open Fibre

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    [MeasurableSpace X] [BorelSpace X]

theorem uniform_moment_snc (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∃ _ : Nearby S t, 0 < logLength t ∧
        SkodaMoment (induced h t) (logLength t) α A := by
  obtain ⟨α, A, hα, hA, hs⟩ := skoda_hermitian_snc h.metric hne
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [eventually_nearby h.metric hne,
    tendsto_logLength.eventually (eventually_gt_atTop 0), hs] with t ht hL hb
  refine ⟨ht, hL, skodaMoment_of_integrability hA ?_⟩
  intro ψ hψ h0 hx
  rw [← probability_eq h]
  exact hb _ (Fibre.normalized h hL hψ h0 hx)

end SmallEigenvalues
