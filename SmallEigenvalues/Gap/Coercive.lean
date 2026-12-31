module

public import SmallEigenvalues.Sobolev.Normal
public import SmallEigenvalues.Geometry.Adjugate

/-!
# Lower bound for the Dirichlet density on ordinary slices

On a compact family of positive forms, the Euclidean differential norm
is controlled by the Dirichlet density including its volume factor.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open CalabiYau InnerProductSpace ContinuousAlternatingMap SmallEigenvalues.Sobolev
open scoped ComplexOrder

variable {n : ℕ} {ω₀ : Space n [⋀^Fin 2]→L[ℝ] ℝ}

theorem dirichlet_pos (h : ω₀.IsPositive) {L : Space n →L[ℝ] ℝ} (hl : L ≠ 0) :
    0 < dirichlet ω₀.coeffMatrix L := by
  obtain ⟨A, ha⟩ := unit_frame h
  rw [dirichlet_eq h, ← relTrace_compContinuousLinearMap h.1 (isNonneg_dWedgeDBar L).1 A,
    ← wedge_comp, unit_trace ha]
  have hd := (Complex.pos_iff.mp (isPositive_iff.mp h).2.det_pos).1
  apply mul_pos (mul_pos (by positivity) hd)
  apply div_pos _ (by norm_num)
  apply sq_pos_of_ne_zero
  rw [norm_ne_zero_iff]
  intro hz
  have h₁ := (toDual ℝ (Space n)).symm.injective (hz.trans (_root_.map_zero (toDual ℝ (Space n)).symm).symm)
  apply hl
  ext v
  have e : L (A (A.symm v)) = 0 := congrArg (fun l : Space n →L[ℝ] ℝ => l (A.symm v)) h₁
  simpa using e

theorem elliptic {K : Set (Matrix (Fin n) (Fin n) ℂ)} (hk : IsCompact K)
    (hp : ∀ A ∈ K, ∃ α : Space n [⋀^Fin 2]→L[ℝ] ℝ, α.IsPositive ∧ α.coeffMatrix = A) :
    ∃ C : ℝ, 0 < C ∧ ∀ A ∈ K, ∀ L : Space n →L[ℝ] ℝ, ‖L‖ ^ 2 ≤ C * dirichlet A L := by
  let U := sphere (0 : Space n →L[ℝ] ℝ) 1
  have h (A) (ha : A ∈ K) (L) (hl : L ∈ U) : 0 < dirichlet A L := by
    obtain ⟨α, hα, rfl⟩ := hp _ ha
    exact dirichlet_pos hα (by rintro rfl; simp [U] at hl)
  have hc : ContinuousOn (fun p => (dirichlet p.1 p.2)⁻¹) (K ×ˢ U) :=
    continuous_dirichlet.continuousOn.inv₀ (fun p hp => (h p.1 hp.1 p.2 hp.2).ne')
  obtain ⟨B, hb⟩ := (hk.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun A ha L => ?_⟩
  by_cases hl : L = 0
  · subst L
    have hz := dirichlet_smul A 0 0
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hz
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hn := norm_pos_iff.mpr hl
  have hu : ‖L‖⁻¹ • L ∈ U := by
    change _ ∈ sphere (0 : Space n →L[ℝ] ℝ) 1
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hp' := h A ha _ hu
  have h₁ : (dirichlet A (‖L‖⁻¹ • L))⁻¹ ≤ max B 1 :=
    (le_abs_self _).trans ((hb (A, _) ⟨ha, hu⟩).trans (le_max_left _ _))
  rw [← one_div, div_le_iff₀ hp'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖L‖)
  rwa [mul_one, mul_left_comm, ← dirichlet_smul, smul_inv_smul₀ hn.ne'] at h₂

end SmallEigenvalues.Gap
