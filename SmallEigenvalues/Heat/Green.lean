module

public import SmallEigenvalues.Heat.Pairing
public import SmallEigenvalues.Heat.Family

/-!
# Uniform decomposition from the first high eigenvalue

The only additional spectral input here is a positive lower bound for
the first retained mode. We use the same cutoff as in the flow upper
bound, and the same Sobolev estimate for both parts. The kernels in
the spectral calculation use the volume divided by n!.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X n)

theorem of_gap (hn : 0 < n) {γ : ℝ} (hg : 0 < γ)
    (hgap : ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      γ ≤ frequency E n D.π D.frames s (Central.count E D.π)) :
    ∃ U T A : ℝ, 0 < U ∧ 0 < T ∧ 0 < A ∧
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
  obtain ⟨S, b, A, hS, _, hA, hw⟩ := family D hn
  have hp := zero_lt_one.trans_le hS
  let N := Central.count E D.π
  have hN : 0 < N := D.count_pos
  let U := √(bound n S 1 * exp b)
  have ht₁ := bound_pos hn hp (one_pos : (0 : ℝ) < 1)
  refine ⟨U, bound n S 1, A, by unfold U; positivity, ht₁, hA, fun s hs ht μ hμ => ?_⟩
  obtain ⟨G⟩ := D.metric hs (by linarith : ‖s‖ < 1)
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  obtain ⟨B⟩ := exists_eigenbasis G.g hn
  obtain ⟨he, hb⟩ := hw s hs ht G
  obtain ⟨hv, hl⟩ := hb B
  have hc : Control B S := ⟨hn, hp, he⟩
  have hu : Bounded B N U := hc.bounded_at_one hv
  have heq : frequency E n D.π D.frames s = B.value := by
    funext i
    rw [G.realizes.frequency_eq hn, B.value_eq]
  have hval := hgap s hs ht
  rw [heq] at hval
  dsimp only
  rw [heq, G.topPower_unique hs hμ G.topPower]
  refine ⟨hval, modes B, fun i => G.realizes.of_eigenfunction (modes_eigen B i),
    modes_orth B, fun _ hf => modes_parseval B hf, modes_bound hu, fun K hK => ?_⟩
  have hr := G.row hs G.topPower hK
  have hcont (x y) (hxy : x ≠ y) : ContinuousAt (K x) y :=
    (hK x).2.1.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hxy.symm)
  refine ⟨hc.certify hr hcont hN hg hval hu hl, fun x => ?_⟩
  obtain ⟨hi, ht⟩ := hc.paired (hr x) (hcont x) hN
  exact ⟨hi, fun u hq => ht u fun y => contMDiffAt_iff_source.mpr
    (hq _ _ (G.realizes.param y)).contMDiffAt.contMDiffWithinAt⟩

end SmallEigenvalues.Heat
