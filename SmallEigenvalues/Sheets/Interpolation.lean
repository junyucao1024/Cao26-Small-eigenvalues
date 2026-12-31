module

public import SmallEigenvalues.Sheets.Choice

/-!
# Interpolation on the sheets of a cyclic cover

The factor w kills contributions from different points of the same
vertical line. The divided difference of the d-th power separates the
phases at a single point, with no division by the distance between phases.
-/

public section
noncomputable section

open Filter Set Metric
open scoped Topology Classical

namespace SmallEigenvalues.Interpolation

variable {d : ℕ} {a b w ζ : ℂ} {P Q : ℂ → Prop}

@[expose] def term (d : ℕ) (b w : ℂ) := w * ∑ i ∈ Finset.range d, w ^ i * b ^ (d - 1 - i)

@[expose] def support (d : ℕ) (P : ℂ → Prop) :=
  (Polynomial.nthRootsFinset d (1 : ℂ)).filter P

@[expose] def eval (d : ℕ) (P : ℂ → Prop) (a w : ℂ) :=
  ∑ ζ ∈ support d P, term d (a / ζ) w

theorem mem (hd : 0 < d) : ζ ∈ support d P ↔ ζ ^ d = 1 ∧ P ζ := by
  rw [support, Finset.mem_filter, Polynomial.mem_nthRootsFinset hd]

theorem change (hd : 0 < d) (hζ : ζ ^ d = 1) (he : ∀ s, Q (ζ * s) ↔ P s) :
    eval d P a w = eval d Q (ζ * a) w := by
  have hz : ζ ≠ 0 := fun h => by rw [h, zero_pow hd.ne'] at hζ; exact zero_ne_one hζ
  apply Finset.sum_bij' (fun s _ => ζ * s) (fun s _ => s / ζ)
  · intro s hs
    rw [mem hd] at hs ⊢
    rw [mul_pow, hζ, one_mul, he]
    exact hs
  · intro s hs
    rw [mem hd] at hs ⊢
    rw [div_pow, hζ, div_one, ← he, mul_div_cancel₀ _ hz]
    exact hs
  · exact fun s _ => mul_div_cancel_left₀ _ hz
  · exact fun s _ => mul_div_cancel₀ _ hz
  · intro s _
    rw [mul_div_mul_left _ _ hz]

theorem support_eq (hd : 0 < d) (he : ∀ s : ℂ, s ^ d = 1 → (P s ↔ Q s)) :
    support d P = support d Q := by
  ext s
  rw [mem hd, mem hd]
  exact and_congr_right (he s)

theorem zero : eval d P a 0 = 0 := by simp [eval, term]

theorem value (hd : 0 < d) (ha : a ≠ 0) (hζ : ζ ^ d = 1) :
    eval d P a (a / ζ) = if P ζ then (d : ℂ) * a ^ d else 0 := by
  unfold eval
  have hother (s : ℂ) (hs : s ∈ support d P) (hne : s ≠ ζ) :
      term d (a / s) (a / ζ) = 0 := by
    have hs' := ((mem hd).mp hs).1
    have hg := (Commute.all (a / ζ) (a / s)).geom_sum₂_mul d
    rw [div_pow, div_pow, hζ, hs', sub_self] at hg
    have h : a / ζ - a / s ≠ 0 :=
      sub_ne_zero.mpr fun he => hne (inv_injective (mul_left_cancel₀ ha
        (by simpa only [div_eq_mul_inv] using he.symm)))
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hg).resolve_right h)
  split_ifs with hp
  · rw [Finset.sum_eq_single_of_mem ζ ((mem hd).mpr ⟨hζ, hp⟩) hother, term, geom_sum₂_self,
      mul_left_comm, ← pow_succ', Nat.sub_add_cancel hd, div_pow, hζ, div_one]
  · exact Finset.sum_eq_zero fun s hs =>
      hother s hs (by rintro rfl; exact hp ((mem hd).mp hs).2)

theorem smooth (d : ℕ) (P : ℂ → Prop) :
    Differentiable ℂ (fun y : ℂ × ℂ => eval d P y.1 y.2) := by
  unfold eval term
  fun_prop

theorem bound (d : ℕ) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ P : ℂ → Prop, ∀ a w : ℂ, ‖a‖ ≤ R → ‖w‖ ≤ R →
      ‖eval d P a w‖ ≤ M := by
  let B := closedBall (0 : ℂ × ℂ) R
  let f := fun y : ℂ × ℂ => ∑ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), ‖term d (y.1 / ζ) y.2‖
  have hc : Continuous f := by unfold f term; fun_prop
  obtain ⟨M, hm⟩ := (isCompact_closedBall (0 : ℂ × ℂ) R).bddAbove_image hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun P a w ha hw => ?_⟩
  have hy : (a, w) ∈ B := by
    unfold B
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le ha hw
  apply le_trans _ (le_max_left _ _)
  apply le_trans _ (hm (mem_image_of_mem f hy))
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)

end SmallEigenvalues.Interpolation
