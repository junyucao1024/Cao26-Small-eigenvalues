module

public import SmallEigenvalues.Applications.Sobolev
public import SmallEigenvalues.Heat.Family

/-!
# The same Sobolev constant controls the eigenfunctions

The normalized estimate applies throughout the spectrum, with a
user-specified upper bound on the eigenvalue. The energy in the
iteration is the one for the positive complex Laplacian.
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

/-- Moser iteration with the Sobolev constant and the normalization
of the manuscript. The estimate allows any upper bound `b`. -/
theorem uniform_moser (hn : 0 < n) :
    ∃ C_Sob : ℝ, 1 ≤ C_Sob ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      (∀ u : level D.π s → ℝ,
        (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
          ContDiffAt ℝ ∞ (u ∘ q) z) →
        ∃! e : level D.π s → ℝ, RealGradientSq E n D.π D.frames s u e ∧
          let ν : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)
          (∫ x, |u x| ^ ((2 : ℕ) * ν) ∂μ) ^ ν⁻¹ ≤
            C_Sob ^ 2 * ((∫ x, e x ∂μ) + ∫ x, |u x| ^ 2 ∂μ)) ∧
      ∀ a b : ℝ, a ≤ b → 0 ≤ b → ∀ u, Wave E n D.π D.frames s a u →
        (∫ x, u x ^ 2 ∂μ) ≤ 1 → ∀ x,
          let ν : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)
          |u x| ≤ Real.exp (√(ν * b) / (√ν - 1)) * C_Sob ^ (1 / (1 - ν⁻¹)) := by
  obtain ⟨S, hs, h⟩ := Heat.uniform_square D hn
  refine ⟨S, hs, fun s h₀ ht μ hμ => ?_⟩
  obtain ⟨G⟩ := D.metric h₀ (ht.trans_lt (by norm_num))
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hS := h s h₀ ht G
  refine ⟨G.sobolev hn h₀ hμ hS, fun a b ha hb u hu hi x => ?_⟩
  have he : IsEigenfunction G.g a u := G.realizes.to_eigenfunction hu
  have h₁ := Moser.pointwise hn hs ha hb he hS x
  rw [G.integral_power h₀ hμ] at hi
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h₂ : (∫ y, u y ^ 2 ∂G.g.volume) ≤ 1 :=
    (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) hf).trans hi
  exact h₁.trans (mul_le_of_le_one_right
    (Moser.factor_pos _ (zero_lt_one.trans_le hs) _).le
    (by simpa using Real.sqrt_le_sqrt h₂))

end SmallEigenvalues
