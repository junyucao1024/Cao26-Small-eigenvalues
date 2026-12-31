module

public import SmallEigenvalues.Transport.Crossing
public import SmallEigenvalues.Upper.Central.Variation

/-!
# Uniform differential estimates on the central faces

Restrict the partition identity to a hyperplane before differentiating.
A lifted transition chooses a unique marked target coordinate locally,
even at a crossing. The other target coordinates are controlled by the
unmarked source coordinates through analytic divisibility. This supplies
the same logarithmic majorant as on an ordinary crossing chart.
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

namespace Panel

variable (P : Panel A) {z : Ambient P.c.p P.c.q} (b : ↥A.charts)

@[expose] def embed (w : Ambient P.c.p P.c.q) := swapFirst P.i (cut none w)

@[expose] def pull (w : Ambient P.c.p P.c.q) := P.c.map (P.embed w)

theorem embed_smooth (z : Ambient P.c.p P.c.q) : ContDiffAt ℝ ∞ P.embed z :=
  (((swapFirst P.i).contDiff.contDiffAt).comp z (analyticAt_cut none z).contDiffAt).restrict_scalars ℝ

theorem embed_eq (hz : z.1 none = 0) : P.embed z = swapFirst P.i z := by
  rw [embed, cut_self hz]

theorem embed_zero (w : Ambient P.c.p P.c.q) : (P.embed w).1 P.i = 0 := by
  simp [embed, cut]

theorem pull_eq (hz : z.1 none = 0) : P.pull z = P.map z := by
  rw [pull, P.embed_eq hz, map]

theorem embed_other {i : Option (Fin P.c.p)} (hi : i ≠ P.i) :
    ∃ j : Fin P.c.p, ∀ w : Ambient P.c.p P.c.q, (P.embed w).1 i = w.1 (some j) := by
  have h : Equiv.swap none P.i i ≠ none := fun he => hi
    ((Equiv.swap none P.i).injective (he.trans (Equiv.swap_apply_right _ _).symm))
  cases he : Equiv.swap none P.i i with
  | none => exact (h he).elim
  | some j => exact ⟨j, fun _ => by simp [embed, he, cut]⟩

theorem embed_mem (hz : z ∈ P.central ε) : P.embed z ∈ ball 0 1 := by
  rw [P.embed_eq hz.2]
  exact swapFirst_mem_ball _ (region_mem hz.1)

theorem pull_continuous (hz : z ∈ P.central ε) : ContinuousAt P.pull z :=
  (P.c.continuous.continuousAt (isOpen_ball.mem_nhds (P.embed_mem hz))).comp
    (P.embed_smooth z).continuousAt

theorem pull_fibre (hz : z ∈ P.central ε) :
    ∀ᶠ w in 𝓝 z, M.π (P.pull w) = 0 := by
  filter_upwards [(P.embed_smooth z).continuousAt.eventually
    (isOpen_ball.eventually_mem (P.embed_mem hz))] with w hw
  rw [pull, M.equation _ P.member _ hw, Finset.prod_eq_zero (Finset.mem_univ _) (P.embed_zero w),
    mul_zero]

theorem product_rep (hz : z ∈ P.central ε) (hx : P.pull z ∈ Atlas.window b.val) :
    ∃ (s : Finset (Option (Fin b.val.p)))
      (g : Option (Fin b.val.p) → Ambient P.c.p P.c.q → ℂ),
      (∀ j, ContDiffAt ℝ ∞ (g j) z) ∧
      (∀ j ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ r : ℝ, 0 < r → r < 1 →
        majorant r (g j w) ≤ C * barrier r w) ∧
      ∀ᶠ w in 𝓝 z, ∀ r : ℝ, 0 < r → r < 1 →
        A.factors b r (P.pull w) = ∏ j ∈ s, Upper.radial r (g j w) := by
  obtain ⟨y, hy, he⟩ := Atlas.window_subset _ hx
  have hd := A.member _ b.property
  obtain ⟨T, _, ht, _⟩ := A.quotient.transition P.c P.member b.val hd
    ⟨P.embed z, P.embed_mem hz⟩ ⟨y, hy⟩ he.symm
  have hf : IsTransition P.c b.val (P.embed z) y T := ht
  obtain ⟨l, hl, hu⟩ := target_branch P.member hd hf (P.embed_zero z)
  let g := fun (j : Option (Fin b.val.p)) (w : Ambient P.c.p P.c.q) => (T (P.embed w)).1 j
  have hs : ContDiffAt ℝ ∞ (T ∘ P.embed) z :=
    (hf.isLift.analytic.contDiffAt.restrict_scalars ℝ).comp z (P.embed_smooth z)
  have hg (j) : ContDiffAt ℝ ∞ (g j) z := contDiffAt_pi.mp hs.fst j
  have hc := (P.embed_smooth z).continuousAt
  refine ⟨Finset.univ.erase l, g, hg, ?_, ?_⟩
  · intro j hj
    by_cases hn : y.1 j = 0
    · obtain ⟨i, u, hi, ha, he'⟩ := hu j (Finset.mem_erase.mp hj).1 hn
      obtain ⟨k, hk⟩ := P.embed_other hi
      have hh : ContinuousAt (u ∘ T ∘ P.embed) z :=
        ha.continuousAt.comp_of_eq hs.continuousAt hf.center
      apply compare_factor k hh
      filter_upwards [hc.eventually he'] with w hw
      exact (hk w).symm.trans hw
    exact compare_nonzero (hg j).continuousAt (by simpa only [g, hf.center] using hn)
  filter_upwards [hc.eventually hl, hc.eventually hf.isLift.maps] with w hw hv
  intro r hr _
  rw [pull, hv.2.2, A.factors_apply b hv.2.1, branches_eq hr (hw (P.embed_zero w))]
  rfl

variable [T2Space Y]

theorem part_smooth (hz : z ∈ P.central ε) : ContDiffAt ℝ ∞ (A.part b ∘ P.pull) z :=
  (A.part_smooth b P.member (P.embed_mem hz) (P.pull_fibre hz).self_of_nhds).comp z
    (P.embed_smooth z)

theorem profile_smooth (hε : 0 < ε) (h₁ : ε < 1) (hz : z ∈ P.central ε) :
    ContDiffAt ℝ ∞ (A.profile ε ∘ P.pull) z := by
  apply ContDiffAt.sum (s := Finset.univ)
    (f := fun b w => A.part b (P.pull w) * A.factors b ε (P.pull w))
  intro b _
  by_cases hx : P.pull z ∈ Atlas.window b.val
  · obtain ⟨s, g, hg, _, he⟩ := P.product_rep b hz hx
    have hs : ContDiffAt ℝ ∞ (fun w => ∏ j ∈ s, Upper.radial ε (g j w)) z :=
      contDiffAt_prod fun j _ => (radial_smooth hε h₁).contDiffAt.comp z (hg j)
    exact (P.part_smooth b hz).mul (hs.congr_of_eventuallyEq (he.mono fun _ h => h ε hε h₁))
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [(P.pull_continuous hz).eventually (A.part_eventually_zero b hx)] with w hw
  simp [hw]

theorem gradient :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ P.central 0, ∀ r : ℝ, 0 < r → r < 1 →
      ‖fderiv ℝ (A.profile r ∘ P.pull) z‖ ≤ C * barrier r z := by
  apply compact_gradient (P.central_compact 0) (fun r => A.profile r ∘ P.pull)
  intro z hz
  apply gradient_of_partition Finset.univ (fun b => A.part b ∘ P.pull)
    (fun b r => A.factors b r ∘ P.pull)
    ((P.pull_fibre hz).mono fun _ hw => A.sum_part (A.total_pos hw))
  intro b
  by_cases hx : P.pull z ∈ Atlas.window b.val
  · obtain ⟨s, g, hg, hc, he⟩ := P.product_rep b hz hx
    exact Or.inr ⟨P.part_smooth b hz, (product_deviation s g hg hc).congr he⟩
  exact Or.inl ((P.pull_continuous hz).eventually (A.part_eventually_zero b hx))

theorem gradient_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ z ∈ P.central r,
      ‖fderiv ℝ (A.profile r ∘ P.pull) z‖ ≤ C * barrier r z := by
  obtain ⟨C, hC, hc⟩ := P.gradient
  exact ⟨C, hC, fun r hr hr' z hz => hc z ⟨⟨hz.1.1, fun _ => norm_nonneg _⟩, hz.2⟩ r hr hr'⟩

end Panel
end SmallEigenvalues.Transport
