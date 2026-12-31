module

public import SmallEigenvalues.Lower.KahlerGap
public import SmallEigenvalues.Lower.Uniform
public import SmallEigenvalues.Spectral.Positive

/-!
# The logarithmic lower bound on a reduced SNC degeneration

The family may have any number of components. We use the positive
complex Laplacian, so the eigenvalue equation has a minus sign for
the trace Laplacian of the induced Kähler form.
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

theorem poisson_snc (hn : 0 < n) (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ _ : Nearby S t,
      ∀ (u : S.fibre t → ℝ) (b : ℝ), Smooth n u →
        (∫ x, u x ∂(induced h t).volume) = 0 → (∀ x, |(induced h t).laplacian u x| ≤ b) →
        ∀ x, c * |u x| ≤ b * |Real.log ‖t‖| := by
  obtain ⟨α, A, hα, hA, hs⟩ := uniform_moment_snc h hne
  refine ⟨_, gapConstant_pos hn hα A, ?_⟩
  filter_upwards [hs] with t ht
  obtain ⟨ht, hL, hm⟩ := ht
  have he : |Real.log ‖t‖| = logLength t := abs_of_neg (neg_pos.mp hL)
  refine ⟨ht, fun u b hu hz hb => ?_⟩
  rw [he]
  exact hm.poisson hn hL hα hA hu hz hb

/-- The same constant works for every positive eigenvalue on every sufficiently
nearby nonzero fibre, with the metric induced from the total space. -/
theorem gap_snc (hn : 0 < n) (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∃ _ : Nearby S t, ∀ (lam : ℝ) (u : S.fibre t → ℝ),
        IsEigenfunction (induced h t) lam u → 0 < lam → c / |Real.log ‖t‖| ≤ lam := by
  obtain ⟨α, A, hα, hA, hs⟩ := uniform_moment_snc h hne
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨_, δ, gapConstant_pos hn hα A, hδ, ?_⟩
  intro t ht htd
  obtain ⟨ht', hL, hm⟩ := hd (show t ∈ ball 0 δ ∩ ({0} : Set ℂ)ᶜ from
    ⟨mem_ball_zero_iff.mpr htd, norm_pos_iff.mp ht⟩)
  have he : |Real.log ‖t‖| = logLength t := abs_of_neg (neg_pos.mp hL)
  refine ⟨ht', fun lam u hu hlam => ?_⟩
  rw [he]
  exact hm.gap hn hL hα hA hu hlam

/-- With multiplicities and the zero eigenvalue at index zero. -/
theorem lower_snc (hn : 0 < n) (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < δ →
      ∃ _ : Nearby S t, ∀ k : ℕ, 0 < k →
        c / |Real.log ‖t‖| ≤ Spectral.eigenvalue (induced h t) k := by
  obtain ⟨c, δ, hc, hδ, hb⟩ := gap_snc hn h hne
  refine ⟨c, δ, hc, hδ, fun t ht htd => ?_⟩
  obtain ⟨ht', he⟩ := hb t ht htd
  refine ⟨ht', fun k hk => ?_⟩
  obtain ⟨hp, u, hu⟩ := Spectral.positive_eigenfunction (induced h t) hn hk
  exact he _ u hu hp

end SmallEigenvalues
