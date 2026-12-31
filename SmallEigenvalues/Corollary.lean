module

public import SmallEigenvalues.Main
public import SmallEigenvalues.Normalization.Count

/-!
# Bounds in terms of the original central components

The number of central components before base change provides a lower
bound on the number of vanishing positive eigenvalues. This also works
in the presence of multiplicities.
-/

public section

open scoped Topology ContDiff Manifold

namespace SmallEigenvalues

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)

theorem small_eigenvalues_of_reducible (hn : 0 < n)
    (h : 2 ≤ (components (Central.analytic E D.π)).ncard) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      let a := (components (Central.analytic E D.π)).ncard
      let lam := frequency E n D.π D.frames s
      c / |Real.log ‖s‖| ≤ lam 1 ∧ lam 1 ≤ lam (a - 1) ∧
        lam (a - 1) ≤ C / |Real.log ‖s‖| := by
  obtain ⟨c, C, hc, hC, hb⟩ := D.bounds hn
  refine ⟨c, C, hc, hC, fun s hs ht => ?_⟩
  have hm := (fibre_spectrum D hn s hs (ht.trans_lt (by norm_num))).2.2.1
  have ha := (normalization_comparison D).1
  exact ⟨(hb s hs ht 1 one_pos).1, hm (by omega), (hb s hs ht _ (by omega)).2 (by omega)⟩

end SmallEigenvalues
