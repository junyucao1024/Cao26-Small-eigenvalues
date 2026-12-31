module

public import SmallEigenvalues.Heat.Expansion

/-!
# Heat and Green series for the top wedge power

All kernel values and all time integrals scale by `1 / n!`.
The off-diagonal restriction is used exactly at time zero.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {N m k : ℕ} {B : Eigenbasis g} {S c γ U t : ℝ} {x y : M}

omit [BorelSpace M] in
theorem heatMode_eq (B : Eigenbasis g) (t : ℝ) (x y : M) (i : ℕ) :
    heatMode B.value (modes B) t x y i = term B t x y i / (n.factorial : ℝ) := by
  rw [heatMode, mul_assoc, modes_product, term, mul_assoc, ← mul_div_assoc]

omit [BorelSpace M] in
theorem truncated_eq (B : Eigenbasis g) (N : ℕ) (t : ℝ) (x y : M) :
    truncatedHeat B.value (modes B) N t x y = kernel B N t x y / (n.factorial : ℝ) := by
  simp only [truncatedHeat, heatMode_eq, kernel, tsum_div_const]

omit [BorelSpace M] in
theorem weighted_eq (B : Eigenbasis g) (N : ℕ) (x y : M) :
    (∑ i ∈ Finset.Ico 1 N, modes B i x * modes B i y / B.value i) =
      low B N x y / (n.factorial : ℝ) := by
  rw [low, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [modes_product, div_right_comm]

private theorem rescale_lower {a z : ℝ} (n : ℕ) (ha : 0 ≤ a) (hz : -a ≤ z) :
    -a ≤ z / (n.factorial : ℝ) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mpr
  rw [neg_mul]
  exact (neg_le_neg (le_mul_of_one_le_right ha (factorial_one n))).trans hz

namespace Control

variable (h : Control B S)
include h

theorem scaled_exponential (hval : γ ≤ B.value N) (ht : 1 ≤ t) (x y : M) :
    let H := truncatedHeat B.value (modes B) N
    |H t x y| ≤ √(H 1 x x * H 1 y y) * exp (-γ * (t - 1)) := by
  have hd : 0 ≤ (n.factorial : ℝ) := by positivity
  simp only [truncated_eq, abs_div, abs_of_nonneg hd]
  rw [div_mul_div_comm,
    Real.sqrt_div (mul_nonneg (diagonal_nonneg B N 1 x) (diagonal_nonneg B N 1 y)),
    sqrt_mul_self hd, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.exponential hval ht x y) hd

variable [ConnectedSpace M]

theorem scaled_series (hN : 0 < N) (ht : 0 < t) (x y : M) :
    HasSum (fun i => heatMode B.value (modes B) t x y (i + N) / B.value (i + N))
      (∫ r in Ioi t, truncatedHeat B.value (modes B) N r x y) := by
  simp only [truncated_eq, heatMode_eq, integral_div]
  simpa only [regularized, div_right_comm _ (n.factorial : ℝ)] using
    (h.regularized_series hN ht x y).div_const (n.factorial : ℝ)

theorem scaled_abel (hN : 0 < N) (hxy : x ≠ y) :
    Tendsto (fun t => ∑' i, heatMode B.value (modes B) t x y (i + N) / B.value (i + N))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), truncatedHeat B.value (modes B) N t x y)) := by
  simp only [truncated_eq, heatMode_eq, integral_div,
    div_right_comm _ (n.factorial : ℝ), tsum_div_const]
  exact (h.abel hN hxy).div_const (n.factorial : ℝ)

theorem certify {K : M → M → ℝ}
    (hr : ∀ x, Poisson.Row g ((n.factorial : ℝ≥0∞) • g.volume) x (K x))
    (hc : ∀ x y, x ≠ y → ContinuousAt (K x) y)
    (hN : 0 < N) (hg : 0 < γ) (hval : γ ≤ B.value N)
    (hu : Bounded B N U) (hl : ∀ x y, |low B N x y| ≤ L) :
    GreenExpansion B.value (modes B) N K γ U (bound n S 1) L := by
  unfold GreenExpansion truncatedGreen
  have hd : 0 < (n.factorial : ℝ) := by positivity
  have hs := bound_pos h.dim h.pos (one_pos : (0 : ℝ) < 1)
  refine ⟨fun t ht x y => ⟨?_, h.scaled_series hN ht x y, ?_⟩, fun x => ?_,
    fun t ht => h.scaled_exponential hval ht, fun x y hxy => ?_⟩
  · simp only [heatMode_eq]
    exact (h.summable N x y ht).div_const _
  · simp only [heatMode_eq, truncated_eq, ← Finset.sum_div, ← add_div, h.split N ht]
    exact div_nonneg (h.positive ht x y) hd.le
  · rw [truncated_eq]
    have hp := diagonal_nonneg B N 1 x
    exact ⟨div_nonneg hp hd.le, (div_le_self hp (factorial_one n)).trans (h.diagonal_le N one_pos x)⟩
  have hh : IntegrableOn (fun t => kernel B N t x y) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (h.short_integrable hN hxy).union (h.long_integrable hg hval x y)
  have h₁ := (neg_le_neg (first_bound hN hu)).trans (h.short_lower hN hxy)
  have h₂ := (neg_le_neg (h.second_bound N hg x y)).trans (h.long_lower hg hval x y)
  refine ⟨?_, h.scaled_abel hN hxy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [truncated_eq]
    exact hh.div_const _
  · simp only [truncated_eq, weighted_eq, integral_div, ← add_div]
    have he := h.decomposition (scale_row (hr x)) (continuousAt_const.mul (hc x y hxy)) hN hxy
    rw [eq_div_iff hd.ne', mul_comm]
    exact he
  · simp only [weighted_eq, abs_div, abs_of_pos hd]
    exact (div_le_self (abs_nonneg _) (factorial_one n)).trans (hl x y)
  · simp only [truncated_eq, integral_div, ← add_div]
    exact congrArg (· / (n.factorial : ℝ)) (h.split_time hN hg hval hxy)
  · simp only [truncated_eq, integral_div]
    exact rescale_lower n (by positivity) h₁
  · simp only [truncated_eq, integral_div]
    exact rescale_lower n (by positivity) h₂
  · simp only [truncated_eq, integral_div]
    exact rescale_lower n (by positivity) (h.high_lower hN hg hval hu hxy)

end Control

end SmallEigenvalues.Heat
