module

public import SmallEigenvalues.Upper.Energy.Polydisc
public import SmallEigenvalues.Upper.Flow.Motion

/-!
# The first coordinate stays minimal after flowing

The distinguished coordinate starts at zero, and the others start at
distance at least ε from zero. A shift of at most ε/4 preserves the
choice of minimal coordinate and changes the majorant by at most two.
-/

public section
noncomputable section

open Set Metric UniformSkoda

namespace SmallEigenvalues.Upper.Flow.TimeMap

variable {p q : ℕ} {ε K : ℝ} {t : ℂ}
    {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop}
    (F : TimeMap rel ε t K) {z : Ambient p q}

theorem send_closed (hz : z ∈ region p q ε) (hε : 0 < ε) (hs : ε ≤ 1/2) :
    F.send z ∈ closedBall 0 (7/8) := by
  rw [mem_closedBall]
  linarith [dist_triangle (F.send z) z 0, F.shift_le hz hε.le, mem_closedBall.mp hz.1]

theorem send_minimal (hε : 0 < ε) (hz : z ∈ region p q ε) (he : z.1 none = 0)
    (j : Fin p) :
    ‖(F.send z).1 none‖ ≤ ‖(F.send z).1 (some j)‖ := by
  have h₀ := abs_le.mp ((branch_dist (F.send z) z none).trans (F.shift_le hz hε.le))
  rw [he, norm_zero] at h₀
  have hⱼ := abs_le.mp ((branch_dist (F.send z) z (some j)).trans (F.shift_le hz hε.le))
  linarith [hz.2 j]

theorem barrier_send (hε : 0 < ε) (h₁ : ε < 1) (hz : z ∈ region p q ε) :
    barrier ε z ≤ 2 * barrier ε (F.send z) := by
  rw [barrier, barrier, mul_add, Finset.mul_sum]
  refine add_le_add (le_mul_of_one_le_left (majorant_pos hε h₁ _).le (by norm_num))
    (Finset.sum_le_sum fun j _ => ?_)
  apply majorant_compare hε h₁ (by norm_num)
  have hj := abs_le.mp ((branch_dist (F.send z) z (some j)).trans (F.shift_le hz hε.le))
  linarith [hz.2 j]

end SmallEigenvalues.Upper.Flow.TimeMap
