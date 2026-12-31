module

public import SmallEigenvalues.Heat.Normalization
public import SmallEigenvalues.Heat.Scaling

/-!
# Spectral resolution with the volume convention of the manuscript

The two series at positive times are unconditional sums of real
numbers. The Abel limit is claimed only off the diagonal.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

attribute [local instance 2000] NormedField.toNormedCommRing

/-- A single heat mode. The eigenvalues start at zero. -/
@[expose] def heatMode {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (t : ℝ) (x y : Z) (i : ℕ) : ℝ :=
  Real.exp (-a i * t) * Φ i x * Φ i y

/-- Heat kernel with indices strictly below `N` omitted. -/
@[expose] def truncatedHeat {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (N : ℕ) (t : ℝ) (x y : Z) : ℝ :=
  ∑' i : ℕ, heatMode a Φ t x y (i + N)

/-- The high Green kernel. The time integral is absolutely
convergent for distinct endpoints under `GreenExpansion`. -/
@[expose] def truncatedGreen {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (N : ℕ) (x y : Z) : ℝ :=
  ∫ t in Ioi (0 : ℝ), truncatedHeat a Φ N t x y

/-- Off-diagonal Green decomposition. At positive times both series
converge absolutely. The Green series has the specified heat limit
as the regularization tends to zero. The last estimates display the
two integrals in Cao's argument separately. -/
@[expose] def GreenExpansion {Z : Type*} (a : ℕ → ℝ) (Φ : ℕ → Z → ℝ)
    (N : ℕ) (K : Z → Z → ℝ) (γ U T L : ℝ) : Prop :=
  let H := truncatedHeat a Φ N
  let low := fun x y => ∑ i ∈ Finset.Ico 1 N, Φ i x * Φ i y / a i
  let high := truncatedGreen a Φ N
  (∀ t : ℝ, 0 < t → ∀ x y, Summable (fun i => heatMode a Φ t x y (i + N)) ∧
    HasSum (fun i => heatMode a Φ t x y (i + N) / a (i + N))
      (∫ r in Ioi t, H r x y) ∧
    0 ≤ (∑ i ∈ Finset.range N, heatMode a Φ t x y i) + H t x y) ∧
  (∀ x, 0 ≤ H 1 x x ∧ H 1 x x ≤ T) ∧
  (∀ t : ℝ, 1 ≤ t → ∀ x y,
    |H t x y| ≤ √(H 1 x x * H 1 y y) * Real.exp (-γ * (t - 1))) ∧
  ∀ x y, x ≠ y →
    IntegrableOn (fun t => H t x y) (Ioi 0) ∧
    Tendsto (fun t => ∑' i, heatMode a Φ t x y (i + N) / a (i + N)) (𝓝[>] 0)
      (𝓝 (high x y)) ∧
    K x y = low x y + high x y ∧ |low x y| ≤ L ∧
    high x y = (∫ t in Ioc (0 : ℝ) 1, H t x y) + (∫ t in Ioi (1 : ℝ), H t x y) ∧
    -(N * U ^ 2) ≤ (∫ t in Ioc (0 : ℝ) 1, H t x y) ∧
    -(T / γ) ≤ (∫ t in Ioi (1 : ℝ), H t x y) ∧
    -(N * U ^ 2 + T / γ) ≤ high x y

end SmallEigenvalues
