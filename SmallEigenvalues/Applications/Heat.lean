module

public import SmallEigenvalues.Gap.UniformGap
public import SmallEigenvalues.Heat.Green

/-!
# Uniform spectral gap and Green lower bound

For the gap we use Yoshikawa's compactness argument at zero energy.
The proof for the Green kernel uses Cao's time split for the high
modes and the two-sided spectral theorem for the low modes.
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

omit [MeasurableSpace X] [BorelSpace X] in
/-- The first frequency after the vanishing spectrum has a uniform
positive lower bound. Eigenvalues are counted starting at index zero. -/
theorem uniform_spectral_gap (hn : 0 < n) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      γ ≤ frequency E n D.π D.frames s (Central.count E D.π) := by
  exact Gap.uniform D hn

/-- The ordered orthonormal basis is complete on L² with respect to
`ω_s^n`. The decomposition and all estimates hold for every normalized
Green kernel. All four constants are independent of the fibre. -/
theorem green_split (hn : 0 < n) :
    ∃ γ U T A : ℝ, 0 < γ ∧ 0 < U ∧ 0 < T ∧ 0 < A ∧
      ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 → ∀ μ, TopPower E n D.π D.frames s μ →
      let a := frequency E n D.π D.frames s
      let N := Central.count E D.π
      γ ≤ a N ∧ ∃ Φ : ℕ → level D.π s → ℝ,
        (∀ i, Wave E n D.π D.frames s (a i) (Φ i)) ∧
        (∀ i j, (∫ x, Φ i x * Φ j x ∂μ) = if i = j then 1 else 0) ∧
        (∀ f : level D.π s → ℝ, MemLp f 2 μ →
          HasSum (fun i => (∫ x, f x * Φ i x ∂μ) ^ 2) (∫ x, f x ^ 2 ∂μ)) ∧
        (∀ i, i < N → ∀ x, |Φ i x| ≤ U) ∧
        ∀ K, GreenKernel E n D.π D.frames s μ K →
          GreenExpansion a Φ N K γ U T (A * |Real.log ‖s‖|) ∧
          ∀ x, Integrable (truncatedGreen a Φ N x) μ ∧
            ∀ u : level D.π s → ℝ,
              (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
                ContDiffAt ℝ ∞ (u ∘ q) z) →
              HasSum (fun i => Φ (i + N) x * (∫ y, u y * Φ (i + N) y ∂μ) / a (i + N))
                (∫ y, truncatedGreen a Φ N x y * u y ∂μ) := by
  obtain ⟨γ, hg, h⟩ := uniform_spectral_gap D hn
  obtain ⟨U, T, A, hU, hT, hA, hw⟩ := Heat.of_gap D hn hg h
  exact ⟨γ, U, T, A, hg, hU, hT, hA, hw⟩

/-- Green lower bound via the spectral splitting at the number of
components of the normalized base change. Only off-diagonal values
are intrinsic to the real-valued representative. -/
theorem green_lower (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∀ x y, x ≠ y → -C * |Real.log ‖s‖| ≤ K x y := by
  obtain ⟨γ, U, T, A, hg, _, hT, hA, h⟩ := green_split D hn
  let R := Central.count E D.π * U ^ 2 + T / γ
  let L₀ := -Real.log (1 / 2)
  have h₀ : 0 < L₀ := Heat.floor_pos
  have hR : 0 < R := add_pos_of_nonneg_of_pos (by positivity) (div_pos hT hg)
  refine ⟨A + R / L₀, by positivity, fun s hs ht μ hμ K hK x y hxy => ?_⟩
  obtain ⟨_, Φ, _, _, _, _, he⟩ := h s hs ht μ hμ
  obtain ⟨_, _, heq, hl, _, _, _, hh⟩ := (he K hK).1.2.2.2 x y hxy
  have hr := mul_le_mul_of_nonneg_left (Heat.log_floor hs ht) (div_pos hR h₀).le
  change R / L₀ * L₀ ≤ _ at hr
  rw [div_mul_cancel₀ _ h₀.ne'] at hr
  rw [heq, neg_mul, add_mul, neg_add]
  exact add_le_add (abs_le.mp hl).1 ((neg_le_neg hr).trans hh)

end SmallEigenvalues
