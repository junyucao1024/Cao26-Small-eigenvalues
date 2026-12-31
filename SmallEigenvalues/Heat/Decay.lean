module

public import SmallEigenvalues.Heat.Nash

/-!
# Integrating the heat energy differential inequality

Write Y for the squared L² norm and R for the Dirichlet energy.
If Y at time T/2 were too large, then on the whole preceding interval
the lower-order term in Nash's inequality could be absorbed. Thus
μ Y^(-α) would grow at rate at least α, contradicting the final value.
This also covers initial data of zero L¹ mass without dividing by it.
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

variable {Y R : ℝ → ℝ} {μ T : ℝ}

private theorem rate {x r : ℝ} (ha : 0 < α) (hx : 0 < x)
    (h₀ : 2 * μ ≤ x ^ α) (h : x ^ (1 + α) ≤ μ * (r + x)) :
    α ≤ μ * ((-2 * r) * -α * x ^ (-α - 1)) := by
  rw [show -α - 1 = -(1 + α) by ring, rpow_neg hx.le, ← mul_assoc, ← div_eq_mul_inv]
  apply (le_div_iff₀ (rpow_pos_of_pos hx _)).mpr
  have hh : x ^ (1 + α) ≤ 2 * μ * r := by
    rw [rpow_add hx, rpow_one] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left h₀ hx.le]
  nlinarith only [mul_le_mul_of_nonneg_left hh ha.le]

theorem decay (ha : 0 < α) (ha' : α ≤ 1) (hT : 0 < T) (hT' : T ≤ 1) (hm : 0 ≤ μ)
    (hd : ∀ t, HasDerivAt Y (-2 * R t) t) (hr : ∀ t, 0 ≤ R t)
    (h : ∀ t, 0 ≤ t → Y t ^ (1 + α) ≤ μ * (R t + Y t)) :
    Y (T / 2) ^ α ≤ 2 * μ / (α * T) ∨ Y (T / 2) ≤ 0 := by
  by_contra! hno
  obtain ⟨hbig, hpos⟩ := hno
  have hanti : Antitone Y :=
    antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hr _))
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T / 2)) : 0 < Y t :=
    hpos.trans_le (hanti ht.2)
  let F (t : ℝ) := μ * Y t ^ (-α)
  let F' (t : ℝ) := μ * ((-2 * R t) * -α * Y t ^ (-α - 1))
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T / 2)) : HasDerivAt F (F' t) t :=
    ((hd t).rpow_const (Or.inl (hx t ht).ne')).const_mul μ
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope F F' (show (0 : ℝ) < T / 2 by positivity)
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => he t (Ioo_subset_Icc_self ht))
  have ht' := Ioo_subset_Icc_self ht
  have h₀ : 2 * μ ≤ Y t ^ α := calc
    _ ≤ 2 * μ / (α * T) := le_div_self (by positivity) (mul_pos ha hT) ((mul_le_of_le_one_right ha.le hT').trans ha')
    _ ≤ Y (T / 2) ^ α := hbig.le
    _ ≤ Y t ^ α := rpow_le_rpow hpos.le (hanti ht'.2) ha.le
  have h₁ : α ≤ F' t := rate ha (hx t ht') h₀ (h _ ht'.1)
  have h₂ : 0 ≤ F 0 := mul_nonneg hm (rpow_nonneg (hx 0 (by exact ⟨le_rfl, by positivity⟩)).le _)
  have h₃ : F (T / 2) < α * T / 2 := by
    unfold F
    rw [rpow_neg hpos.le, ← div_eq_mul_inv, div_lt_div_iff₀ (rpow_pos_of_pos hpos _)
      (by norm_num : (0 : ℝ) < 2)]
    linarith [(div_lt_iff₀ (mul_pos ha hT)).mp hbig]
  rw [sub_zero, eq_div_iff (by positivity : (T / 2 : ℝ) ≠ 0)] at eq
  linarith only [eq, mul_le_mul_of_nonneg_right h₁ hT.le, h₂, h₃]

@[expose] def halfBound (α S T : ℝ) := (2 * S ^ 2 / (α * T)) ^ α⁻¹

theorem halfBound_pos (ha : 0 < α) (hs : 0 < S) (hT : 0 < T) : 0 < halfBound α S T :=
  rpow_pos_of_pos (by positivity) _

theorem half_time (ha : 0 < α) (ha' : α ≤ 1) (hT : 0 < T) (hT' : T ≤ 1) (hL : 0 ≤ L)
    (hd : ∀ t, HasDerivAt Y (-2 * R t) t) (hr : ∀ t, 0 ≤ R t)
    (h : ∀ t, 0 ≤ t → Y t ^ (1 + α) ≤ S ^ 2 * (R t + Y t) * L ^ (2 * α)) :
    Y (T / 2) ≤ halfBound α S T * L ^ 2 := by
  let μ := S ^ 2 * L ^ (2 * α)
  have hn (t : ℝ) (ht : 0 ≤ t) : Y t ^ (1 + α) ≤ μ * (R t + Y t) := by
    rw [show μ * (R t + Y t) = S ^ 2 * (R t + Y t) * L ^ (2 * α) by unfold μ; ring]
    exact h t ht
  have hm : 0 ≤ μ := by unfold μ; positivity
  have hp : 0 ≤ halfBound α S T * L ^ 2 := by unfold halfBound; positivity
  rcases decay ha ha' hT hT' hm hd hr hn with h | h
  · by_contra! hl
    have hc := rpow_lt_rpow hp hl ha
    rw [halfBound, mul_rpow (by positivity) (by positivity),
      rpow_inv_rpow (by positivity) ha.ne', ← rpow_two L, ← rpow_mul hL] at hc
    exact hc.not_ge (h.trans_eq (by unfold μ; ring))
  · exact h.trans hp

end SmallEigenvalues.Heat
