module

public import SmallEigenvalues.Transport.Window
public import SmallEigenvalues.Upper.Radial

/-!
# The partition of unity and the products of logarithmic cutoffs

In a crossing chart sum over the choices of distinguished branch.
On the central fibre every term except the one with the distinguished
coordinate zero vanishes. At a crossing all the terms vanish. This
description requires no labeling of the branches on overlaps.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

open Upper Upper.Flow UniformSkoda.TestFunction

variable {A : Atlas M}

open scoped Classical

variable {ε : ℝ} {x : Y}

/-- Product of the one-dimensional cutoffs on the other branches. -/
@[expose] def product (i : Option (Fin p)) (ε : ℝ) (w : Ambient p q) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, radial ε (w.1 j)

@[expose] def branches (ε : ℝ) (w : Ambient p q) : ℝ := ∑ i, product i ε w

theorem branches_eq (hε : 0 < ε) {i : Option (Fin p)} {w : Ambient p q}
    (hw : w.1 i = 0) : branches ε w = product i ε w := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hj
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩)
    (radial_zero (by rw [hw, norm_zero]; exact hε.le))

theorem branches_rot {e : Exponents p} (ε : ℝ) (ζ : DeckGroup e) (w : Ambient p q) :
    branches ε (Average.rot ζ w) = branches ε w := by
  have hn (i : Option (Fin p)) : ‖(Average.rot ζ w).1 i‖ = ‖w.1 i‖ := by
    rw [show (Average.rot ζ w).1 i = ((ζ.val i : ℂˣ) : ℂ) * w.1 i from rfl, norm_mul,
      Complex.norm_eq_one_of_mem_rootsOfUnity (ζ.val i).property, one_mul]
  simp only [branches, product, Upper.radial, hn]

namespace Atlas

variable (A : Atlas M) (b : ↥A.charts) {z : Ambient c.p c.q}

@[expose] def total (x : Y) : ℝ := ∑ b : ↥A.charts, A.cutoff b x

@[expose] def part (x : Y) : ℝ := A.cutoff b x / A.total x

@[expose] def factors (ε : ℝ) : Y → ℝ := descend b.val (branches ε)

@[expose] def profile (ε : ℝ) (x : Y) : ℝ :=
  ∑ b : ↥A.charts, A.part b x * A.factors b ε x

theorem factors_apply {w : Ambient b.val.p b.val.q} (hw : w ∈ ball 0 1) :
    A.factors b ε (b.val.map w) = branches ε w :=
  A.descend_apply (hc := A.member _ b.property) (branches_rot ε) hw

theorem exists_zero (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1) (hx : M.π (c.map z) = 0) :
    ∃ i, z.1 i = 0 := by
  rw [M.equation c hc z hz] at hx
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left c.a_ne)
  exact ⟨i, hi⟩

theorem total_pos (hx : M.π x = 0) : 0 < A.total x := by
  obtain ⟨c, hc, hm⟩ := mem_iUnion₂.mp (A.cover hx)
  exact Finset.sum_pos' (fun b _ => A.cutoff_nonneg b x)
    ⟨⟨c, hc⟩, Finset.mem_univ _, A.cutoff_pos _ hm⟩

theorem part_zero (hx : x ∉ window b.val) : A.part b x = 0 := by
  rw [part, A.cutoff_zero b hx, zero_div]

theorem sum_part (hx : 0 < A.total x) : ∑ b : ↥A.charts, A.part b x = 1 := by
  simp only [part, ← Finset.sum_div]
  exact div_self hx.ne'

theorem profile_bounds (hε : 0 < ε) (hx : M.π x = 0) :
    0 ≤ A.profile ε x ∧ A.profile ε x ≤ 1 := by
  have he (b : ↥A.charts) : 0 ≤ A.part b x * A.factors b ε x ∧
      A.part b x * A.factors b ε x ≤ A.part b x := by
    by_cases ho : x ∈ window b.val
    · obtain ⟨w, hw, rfl⟩ := window_subset _ ho
      obtain ⟨i, hi⟩ := exists_zero (A.member _ b.property) hw hx
      have hn := div_nonneg (A.cutoff_nonneg b (b.val.map w)) (A.total_pos hx).le
      rw [A.factors_apply b hw, branches_eq hε hi]
      exact ⟨mul_nonneg hn (Finset.prod_nonneg fun _ _ => radial_nonneg _ _),
        mul_le_of_le_one_right hn
          (Finset.prod_le_one₀ (fun _ _ => radial_nonneg _ _) fun _ _ => radial_le_one _ _)⟩
    simp [A.part_zero b ho]
  exact ⟨Finset.sum_nonneg fun b _ => (he b).1, (Finset.sum_le_sum fun b _ =>
    (he b).2).trans_eq (A.sum_part (A.total_pos hx))⟩

theorem profile_param (x : Y) : ContinuousOn (fun ε => A.profile ε x) (Ioo 0 1) := by
  refine continuousOn_finsetSum _ fun b _ => continuousOn_const.mul ?_
  unfold factors descend
  split
  · exact continuousOn_finsetSum _ fun _ _ => continuousOn_finsetProd _ fun _ _ => radial_param _
  · exact continuousOn_const

theorem profile_support (hε : 0 < ε) (hx : M.π x = 0) (hf : A.profile ε x ≠ 0) :
    ∃ P : Panel A, ∃ z ∈ P.central ε, P.map z = x := by
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have ho : x ∈ window b.val := by
    by_contra hn
    exact left_ne_zero_of_mul hb (A.part_zero b hn)
  obtain ⟨w, hw, rfl⟩ := ho
  have hw' : w ∈ ball 0 1 := closedBall_subset_ball (by norm_num) hw
  obtain ⟨i, hi⟩ := exists_zero (A.member _ b.property) hw' hx
  have hh := right_ne_zero_of_mul hb
  rw [A.factors_apply b hw', branches_eq hε hi] at hh
  let P : Panel A := ⟨b.val, b.property, i⟩
  refine ⟨P, swapFirst i w, ⟨⟨swap_closed i hw, fun j => ?_⟩, by simpa⟩,
    congrArg b.val.map (swapFirst_swapFirst i w)⟩
  have hj : Equiv.swap none i (some j) ≠ i := fun he => Option.some_ne_none j
    ((Equiv.swap none i).injective (he.trans (Equiv.swap_apply_left _ _).symm))
  have hn := Finset.prod_ne_zero_iff.mp hh _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  exact le_of_not_gt fun hl => hn (radial_zero hl.le)

variable [T2Space Y]

theorem total_smooth (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (A.total ∘ c.map) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun b => A.cutoff b ∘ c.map)
    (fun b _ => A.cutoff_smooth b hc hz)

theorem part_smooth (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1) (hx : M.π (c.map z) = 0) :
    ContDiffAt ℝ ∞ (A.part b ∘ c.map) z :=
  (A.cutoff_smooth b hc hz).div (A.total_smooth hc hz) (A.total_pos hx).ne'

theorem part_eventually_zero (hx : x ∉ window b.val) : A.part b =ᶠ[𝓝 x] 0 := by
  filter_upwards [(window_compact b.val).isClosed.isOpen_compl.eventually_mem hx] with y hy
  exact A.part_zero b hy

end Atlas
end SmallEigenvalues.Transport
