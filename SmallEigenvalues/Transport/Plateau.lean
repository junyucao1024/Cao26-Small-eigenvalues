module

public import SmallEigenvalues.Transport.Cutoff
public import SmallEigenvalues.Upper.Flow.Reverse

/-!
# A fixed region where the profile is one

At a regular point each of the finitely many relevant charts has
exactly one vanishing coordinate. The unmarked coordinates are thus
uniformly beyond the upper edges of the logarithmic cutoffs. Reversing
the short flow gives a whole patch on the nearby fibre with value one.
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

namespace Atlas

variable (A : Atlas M) {z : Ambient c.p c.q}

/-- Central regularity is independent of the chosen lift. -/
theorem profile_term_one [T2Space Y] (b : ↥A.charts) (hc : c ∈ M.atlas)
    (hz : z ∈ ball 0 1) (hr : c.map z ∈ M.regular) :
    ∀ᶠ v : ℝ × Ambient c.p c.q in 𝓝 (0, z), 0 < v.1 → v.1 < 1 →
      M.π (c.map v.2) = 0 →
      A.part b (c.map v.2) * A.factors b v.1 (c.map v.2) = A.part b (c.map v.2) := by
  by_cases hx : c.map z ∈ window b.val
  · obtain ⟨w, hw, he⟩ := window_subset _ hx
    have hd := A.member _ b.property
    obtain ⟨T, _, ht, _⟩ := A.quotient.transition c hc _ hd ⟨z, hz⟩ ⟨w, hw⟩ he.symm
    have h : IsTransition c b.val z w T := ht
    have hm : b.val.map w ∈ M.regular := he.symm ▸ hr
    obtain ⟨i, hi⟩ := exists_zero hd hw hm.1
    have hn (j) (hj : j ≠ i) : w.1 j ≠ 0 := fun h' => hm.2
      ((M.crossing _ hd _ hw).mpr ⟨j, i, hj, h', hi⟩)
    have ha : ∀ᶠ v : ℝ × Ambient c.p c.q in 𝓝 (0, z),
        ∀ j, j ≠ i → √v.1 < ‖(T v.2).1 j‖ := by
      apply eventually_all.mpr
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ hne => (hne hj).elim
      have ht' : ContinuousAt (fun v : ℝ × Ambient c.p c.q => ‖(T v.2).1 j‖) (0, z) :=
        ((continuous_apply j).continuousAt.comp
          (h.isLift.analytic.continuousAt.comp continuousAt_snd).fst).norm
      exact ((continuousAt_fst.sqrt).eventually_lt ht'
        (by simpa only [h.center, Real.sqrt_zero] using norm_pos_iff.mpr (hn j hj))).mono
          fun _ hv _ => hv
    filter_upwards [ha, continuousAt_snd.eventually h.isLift.maps] with v hv ht'
    intro hε h₁ h0
    rw [ht'.2.2] at h0 ⊢
    obtain ⟨j, hj⟩ := exists_zero hd ht'.2.1 h0
    have hji : j = i := by
      by_contra hne
      have hh := hv j hne
      rw [hj, norm_zero] at hh
      exact (Real.sqrt_nonneg _).not_gt hh
    subst j
    rw [A.factors_apply b ht'.2.1, branches_eq hε hj,
      product, Finset.prod_eq_one (fun j h => radial_one hε h₁
        (hv j (Finset.mem_erase.mp h).1).le), mul_one]
  have ht : ContinuousAt (fun v : ℝ × Ambient c.p c.q => c.map v.2) (0, z) :=
    (c.continuousAt_map hz).comp continuousAt_snd
  filter_upwards [ht.eventually (A.part_eventually_zero b hx)] with v hv
  simp [hv]

theorem profile_one [T2Space Y] (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1)
    (hr : c.map z ∈ M.regular) :
    ∀ᶠ v : ℝ × Ambient c.p c.q in 𝓝 (0, z), 0 < v.1 → v.1 < 1 →
      M.π (c.map v.2) = 0 → A.profile v.1 (c.map v.2) = 1 := by
  filter_upwards [eventually_all.mpr (fun b => A.profile_term_one b hc hz hr)] with v hv
  intro hε h₁ h0
  exact (Finset.sum_congr rfl (fun b _ => hv b hε h₁ h0)).trans (A.sum_part (A.total_pos h0))

end Atlas

namespace Panel

variable (P : Panel A) {n : ℕ}

theorem plateau [T2Space Y] (hp : P.c.p = 0) (hn : 0 < n) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z ∈ ball (0 : Ambient P.c.p P.c.q) r,
      M.π (P.map z) = t →
      ∃ x ∈ connectedComponentIn M.regular (P.c.map 0),
        A.Flows (direction t) ‖t‖ x (P.map z) ∧ A.profile (radius n t) x = 1 := by
  have hzero : IsEmpty (Fin P.c.p) := by rw [hp]; infer_instance
  have hz : P.c.map 0 ∈ P.c.patch P.i := by
    rw [show P.i = none from Subsingleton.elim _ _]
    exact ⟨0, ⟨mem_ball_self one_pos, rfl, fun j he => (he (Subsingleton.elim _ _)).elim⟩, rfl⟩
  have hr := M.patch_regular P.member P.i hz
  obtain ⟨δ, hδ, he⟩ := Metric.mem_nhds_iff.mp (A.profile_one P.member (mem_ball_self one_pos) hr)
  let r := min (1/2) (δ/2)
  have hpos : 0 < r := by unfold r; positivity
  obtain ⟨K, _, hK⟩ := P.eventually_motion hn (hp ▸ Nat.zero_le _)
  refine ⟨r, hpos, ?_⟩
  filter_upwards [neg_tendsto.eventually hK, eventually_radius hn,
    (radius_tendsto hn).eventually (gt_mem_nhds hδ)] with t ht hs hδ'
  intro z hz' hm
  have heq : radius n (-t) = radius n t := by simp [radius]
  rw [heq] at ht
  obtain ⟨F⟩ := ht
  have hreg : z ∈ region P.c.p P.c.q (radius n t) :=
    ⟨ball_subset_closedBall (ball_subset_ball ((min_le_left _ _).trans
      (by norm_num : (1:ℝ)/2 ≤ 3/4)) hz'), fun j => isEmptyElim j⟩
  have hf := (F.sends hreg).reverse_direction
  have hh := hf.fibre.mp hm
  have hw := F.send_mem hreg
  have hv : (F.send z).1 none = 0 := by
    rw [P.equation hw, productMap, Fintype.prod_option] at hh
    simpa using (mul_eq_zero.mp hh).resolve_left P.c.a_ne
  have hsub := M.patch_subset_component P.member (i := P.i)
    ⟨_, hz, mem_connectedComponentIn hr⟩
  refine ⟨_, hsub (P.patch hw hv fun j => isEmptyElim j), hf, ?_⟩
  apply he (a := (radius n t, swapFirst P.i (F.send z))) _ hs.2.1 hs.2.2 hh
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨by simpa [Real.dist_eq, abs_of_pos hs.2.1] using hδ', ?_⟩
  rw [dist_zero_right, norm_swap, ← dist_zero_right]
  change radius n t < δ at hδ'
  linarith [dist_triangle (F.send z) z 0, F.shift_le hreg hs.2.1.le,
    (mem_ball.mp hz').trans_le (min_le_right _ _)]

end Panel
end SmallEigenvalues.Transport
