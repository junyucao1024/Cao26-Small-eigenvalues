module

public import SmallEigenvalues.Lower.SncGap
public import SmallEigenvalues.Upper.Snc

/-!
# The small eigenvalues of a reduced SNC family

The spectrum is numbered from zero, with multiplicity.
The two constants and the radius are independent of the index.
-/

public section
noncomputable section

open UniformSkoda.Snc

namespace SmallEigenvalues

open Fibre Spectral

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    [MeasurableSpace X] [BorelSpace X]

theorem bounds_snc (hn : 0 < n) (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ∃ _ : Nearby S s, ∀ k : ℕ, 0 < k →
        c / |Real.log ‖s‖| ≤ eigenvalue (induced h s) k ∧
        (k < Nat.card I → eigenvalue (induced h s) k ≤ C / |Real.log ‖s‖|) := by
  obtain ⟨c, d, hc, hd, hl⟩ := lower_snc hn h hne
  obtain ⟨C, e, hC, he, hu⟩ := upper_snc hn h hne
  refine ⟨c, C, min d e, hc, hC, lt_min hd he, fun s hs hs' => ?_⟩
  obtain ⟨h₁, hlo⟩ := hl s hs (lt_min_iff.mp hs').1
  obtain ⟨h₂, hup⟩ := hu s hs (lt_min_iff.mp hs').2
  exact ⟨h₁, fun k hk => ⟨hlo k hk, hup k⟩⟩

end SmallEigenvalues
