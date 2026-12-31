module

public import SmallEigenvalues.Upper.Central.Sheet

/-!
# The partition of unity and the central test function

Normalize a finite family of cutoffs where their sum is positive.
For the energy estimate we keep the identity for χ−1 as an equality
of germs, so that differentiating the partition incurs no fixed error.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Cover

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {i : I} (A : Cover S i) {ε : ℝ} {x : X}

@[expose] def total (x : X) : ℝ := ∑ D ∈ A.charts, D.patch.cutoff x

@[expose] def part (D : Sheet S i) (x : X) : ℝ := D.patch.cutoff x / A.total x

/-- Ambient representative. Its restriction to the central fibre is χ. -/
@[expose] def test (ε : ℝ) (x : X) : ℝ :=
  ∑ D ∈ A.charts, A.part D x * D.factors ε x

theorem total_nonneg (x : X) : 0 ≤ A.total x :=
  Finset.sum_nonneg fun D _ => D.patch.cutoff_nonneg x

theorem total_continuous : Continuous A.total :=
  continuous_finsetSum _ fun D _ => D.patch.continuous_cutoff

theorem total_pos (hx : x ∈ S.component i) : 0 < A.total x := by
  obtain ⟨D, hD, hd⟩ := mem_iUnion₂.mp (A.covers hx)
  exact lt_of_lt_of_le (show 0 < D.patch.cutoff x by rw [D.patch.cutoff_one hd]; exact zero_lt_one)
    (Finset.single_le_sum (fun Q _ => Q.patch.cutoff_nonneg x) hD)

theorem part_nonneg (D : Sheet S i) (x : X) : 0 ≤ A.part D x :=
  div_nonneg (D.patch.cutoff_nonneg x) (A.total_nonneg x)

theorem part_zero (D : Sheet S i) (hx : x ∉ D.patch.outer) : A.part D x = 0 := by
  rw [part, D.patch.cutoff_zero hx, zero_div]

theorem part_eventually_zero (D : Sheet S i) (hx : x ∉ D.patch.outer) :
    A.part D =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [D.patch.cutoff_eventually_zero hx] with y hy
  rw [part, hy, zero_div]

theorem sum_part (hx : 0 < A.total x) : ∑ D ∈ A.charts, A.part D x = 1 := by
  simp only [part, ← Finset.sum_div]
  exact div_self hx.ne'

theorem test_nonneg (ε : ℝ) (x : X) : 0 ≤ A.test ε x :=
  Finset.sum_nonneg fun D _ => mul_nonneg (A.part_nonneg D x) (D.factors_nonneg ε x)

theorem test_le_one (ε : ℝ) (x : X) : A.test ε x ≤ 1 := by
  rcases (A.total_nonneg x).eq_or_lt with h | h
  · simp [test, part, ← h]
  rw [← A.sum_part h]
  exact Finset.sum_le_sum fun D _ =>
    mul_le_of_le_one_right (A.part_nonneg D x) (D.factors_le_one ε x)

theorem test_param (x : X) : ContinuousOn (fun ε => A.test ε x) (Ioo 0 1) :=
  continuousOn_finsetSum _ fun D _ => continuousOn_const.mul (D.factors_param x)

theorem test_error (hx : x ∈ S.component i) (ε : ℝ) :
    ∀ᶠ y in 𝓝 x, A.test ε y - 1 =
      ∑ D ∈ A.charts, A.part D y * (D.factors ε y - 1) := by
  filter_upwards [A.total_continuous.continuousAt.eventually (lt_mem_nhds (A.total_pos hx))]
    with y hy
  simp only [test, mul_sub, mul_one, Finset.sum_sub_distrib, A.sum_part hy]

theorem support_central (hε : 0 < ε) (hx : x ∈ S.fibre 0) (hf : A.test ε x ≠ 0) :
    ∃ D ∈ A.charts, ∃ z ∈ D.central ε, D.P.map z = x := by
  obtain ⟨D, hD, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have ho : x ∈ D.patch.outer := by
    by_contra hn
    exact left_ne_zero_of_mul hd (A.part_zero D hn)
  exact ⟨D, hD, D.of_support hε hx ho (right_ne_zero_of_mul hd)⟩

variable {P : S.Polydisc} {z : Ambient P.p P.q}

theorem part_smooth (D : Sheet S i) (hz : z ∈ ball 0 1) (hx : P.map z ∈ S.component i) :
    ContDiffAt ℝ ∞ (A.part D ∘ P.map) z := by
  have ht : ContDiffAt ℝ ∞ (A.total ∘ P.map) z :=
    ContDiffAt.sum (s := A.charts) (f := fun Q => Q.patch.cutoff ∘ P.map)
      (fun Q _ => Q.patch.smooth_cutoff P hz)
  exact (D.patch.smooth_cutoff P hz).div ht (A.total_pos hx).ne'

theorem test_smooth (hε : 0 < ε) (h₁ : ε < 1)
    (hz : z ∈ ball 0 1) (hx : P.map z ∈ S.component i) :
    ContDiffAt ℝ ∞ (A.test ε ∘ P.map) z := by
  apply ContDiffAt.sum (s := A.charts) (f := fun D y =>
    A.part D (P.map y) * D.factors ε (P.map y))
  intro D _
  by_cases ho : P.map z ∈ D.patch.outer
  · exact (A.part_smooth D hz hx).mul (D.factors_smooth hz ho hε h₁)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(P.map.continuousAt (P.source (ball_subset_closedBall hz))).eventually
    (A.part_eventually_zero D ho)] with w hw
  rw [hw, zero_mul]

end SmallEigenvalues.Upper.Cover
