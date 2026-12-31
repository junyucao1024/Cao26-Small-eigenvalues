module

public import SmallEigenvalues.Regular.Annulus
public import SmallEigenvalues.Resolution.Lower
public import SmallEigenvalues.Transport.Upper

/-!
# Small eigenvalues of a one-parameter Kähler degeneration

The count is computed from the normalization of the power base change.
The local estimates are uniform in the index. The last step covers the
closed half-disc, using separate estimates near its regular values.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)

/-- The component and multiplicity definitions have no empty or infinite
indexing sets. Both the base change exponent and the count are positive. -/
theorem normalization_count :
    Central.countWellDefined E D.π ∧ 0 < Central.degree E D.π ∧ 0 < Central.count E D.π :=
  ⟨D.count_well_defined, D.degree_pos, D.count_pos⟩

omit [SecondCountableTopology X] in
/-- All the thresholds used in the bounds are genuine eigenvalues. -/
theorem fibre_spectrum (hn : 0 < n) (s : ℂ) (hs : 0 < ‖s‖) (hs' : ‖s‖ < 1) :
    let lam := frequency E n D.π D.frames s
    lam 0 = 0 ∧ (∀ k, 0 < k → 0 < lam k) ∧ Monotone lam ∧
      Tendsto lam atTop atTop ∧ ∀ k, ∃ u, Wave E n D.π D.frames s (lam k) u := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact D.spectrum hn (norm_pos_iff.mp hs) hs'

/-- Lower bound in the introduction. There is no reducibility assumption. -/
theorem small_eigenvalues_lower (hn : 0 < n) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      c / |Real.log ‖s‖| ≤ frequency E n D.π D.frames s 1 := by
  obtain ⟨c, δ, hc, hδ, hl⟩ := D.lower hn
  exact ⟨c, δ, hc, hδ, fun s hs ht => hl s hs ht 1 one_pos⟩

/-- Upper bound in the introduction. The last index is included. -/
theorem small_eigenvalues_upper (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      let lam := frequency E n D.π D.frames s
      Monotone lam ∧ lam 1 ≤ lam (Central.count E D.π - 1) ∧
        lam (Central.count E D.π - 1) ≤ C / |Real.log ‖s‖| := by
  obtain ⟨C, δ, hC, hδ, hu⟩ := D.upper hn
  refine ⟨C, min 1 δ, hC, lt_min one_pos hδ, fun s hs ht => ?_⟩
  obtain ⟨ht', ht''⟩ := lt_min_iff.mp ht
  obtain ⟨_, _, hm, _⟩ := fibre_spectrum D hn s hs ht'
  exact ⟨hm, hm (by omega), hu s hs ht'' _ (by omega)⟩

/-- Combine the two punctured neighbourhood estimates and cover the
remaining compact annuli. The lower estimate holds at every positive index. -/
theorem Degeneration.bounds (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      ∀ k : ℕ, 0 < k → c / |Real.log ‖s‖| ≤ frequency E n D.π D.frames s k ∧
        (k < Central.count E D.π → frequency E n D.π D.frames s k ≤ C / |Real.log ‖s‖|) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨c, hc, hl⟩ := D.lower_eventually hn
  obtain ⟨C, hC, hu⟩ := D.upper_eventually hn
  apply D.extend_bounds hn (Central.count E D.π)
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hl, hu] with s hs ht k hk
  exact ⟨hs k hk, ht k⟩

/-- Main theorem. Both constants are chosen before the fibre and the index.
The bounds hold throughout the punctured closed half-disc. -/
theorem small_eigenvalues (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ ≤ 1 / 2 →
      let lam := frequency E n D.π D.frames s
      lam 0 = 0 ∧ 0 < lam 1 ∧ Monotone lam ∧
      (∀ k, ∃ u, Wave E n D.π D.frames s (lam k) u) ∧
      ∀ k : ℕ, 1 ≤ k → k < Central.count E D.π →
        c / |Real.log ‖s‖| ≤ lam 1 ∧ lam 1 ≤ lam k ∧
        lam k ≤ lam (Central.count E D.π - 1) ∧
        lam (Central.count E D.π - 1) ≤ C / |Real.log ‖s‖| := by
  obtain ⟨c, C, hc, hC, hb⟩ := D.bounds hn
  refine ⟨c, C, hc, hC, fun s hs ht => ?_⟩
  obtain ⟨hz, hp, hm, _, hw⟩ := fibre_spectrum D hn s hs (ht.trans_lt (by norm_num))
  have hlast := hb s hs ht (Central.count E D.π - 1) (by omega)
  exact ⟨hz, hp 1 one_pos, hm, hw, fun k hk hk' => ⟨(hb s hs ht 1 one_pos).1,
    hm hk, hm (by omega), hlast.2 (by omega)⟩⟩

end SmallEigenvalues
