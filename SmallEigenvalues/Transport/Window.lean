module

public import SmallEigenvalues.Transport.Motion

/-!
# Scalar functions on quotient charts

A deck-invariant function has a well-defined value on the chart
image. For cutoffs supported on the three-quarter polydisc we extend
this value by zero. Their pullbacks to all the other charts are smooth.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

open Upper.Flow UniformSkoda.TestFunction

variable {A : Atlas M}

open scoped Classical

namespace Atlas

variable (A : Atlas M)

open Average

variable {z w : Ambient c.p c.q} {x : Y}

theorem representatives (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1) (hw : w ∈ ball 0 1)
    (he : c.map z = c.map w) : ∃ ζ : DeckGroup (A.e c hc), w = rot ζ z := by
  obtain ⟨T, _, hT, _⟩ := A.quotient.transition c hc c hc ⟨z, hz⟩ ⟨w, hw⟩ he
  obtain ⟨ζ, hζ⟩ := A.quotient.rigidity c c hc (IsLift.refl c hz) hT.isLift
  exact ⟨ζ, hT.center.symm.trans hζ.eq_of_nhds⟩

@[expose] def descend (c : Chart Y) (f : Ambient c.p c.q → ℝ) (x : Y) : ℝ :=
  if h : x ∈ c.map '' ball 0 1 then f h.choose else 0

@[expose] def Invariant (hc : c ∈ M.atlas) (f : Ambient c.p c.q → ℝ) : Prop :=
  ∀ ζ : DeckGroup (A.e c hc), ∀ z, f (rot ζ z) = f z

theorem descend_apply {hc : c ∈ M.atlas} {f : Ambient c.p c.q → ℝ}
    (hf : A.Invariant hc f) (hz : z ∈ ball 0 1) :
    descend c f (c.map z) = f z := by
  have hx : c.map z ∈ c.map '' ball 0 1 := ⟨z, hz, rfl⟩
  obtain ⟨ζ, hζ⟩ := A.representatives hc hz hx.choose_spec.1 hx.choose_spec.2.symm
  rw [descend, dite_eq_left hx, hζ, hf ζ z]

@[expose] def window (c : Chart Y) := c.map '' closedBall 0 (3/4)

theorem window_compact (c : Chart Y) : IsCompact (window c) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (c.continuous.mono (closedBall_subset_ball (by norm_num)))

theorem window_subset (c : Chart Y) : window c ⊆ c.map '' ball 0 1 :=
  image_mono (closedBall_subset_ball (by norm_num))

namespace Bump

local instance finite (e : Exponents p) : Fintype (DeckGroup e) :=
  @Fintype.ofFinite _ (finite_deckGroup e)

variable (e : Exponents p) (b : Weight (Ambient p q))

/-- Rescale the auxiliary bump, and average over the finite group
before passing to the quotient. Normalization is done on the sum. -/
@[expose] def value (z : Ambient p q) : ℝ :=
  ∑ ζ : DeckGroup e, b.f ((5/4 : ℝ) • rot ζ z)

theorem invariant (δ : DeckGroup e) (z : Ambient p q) :
    value e b (rot δ z) = value e b z := by
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun ζ => ?_
  rw [Equiv.coe_mulRight, rot_mul]

theorem smooth : ContDiff ℝ ∞ (value e b) := by
  unfold value
  exact ContDiff.sum fun ζ _ => b.smooth.comp
    ((contDiff_const (c := (5/4 : ℝ))).smul ((rot ζ).contDiff.restrict_scalars ℝ))

theorem nonneg (z : Ambient p q) : 0 ≤ value e b z :=
  Finset.sum_nonneg fun _ _ => b.nonneg _

theorem pos {z : Ambient p q} (hz : ‖z‖ ≤ 1/2) : 0 < value e b z := by
  refine Finset.sum_pos' (fun _ _ => b.nonneg _) ⟨1, Finset.mem_univ _, b.positive ?_⟩
  rw [rot_one, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

theorem vanishes {z : Ambient p q} (hz : z ∉ closedBall 0 (3/4)) : value e b z = 0 := by
  apply Finset.sum_eq_zero
  intro ζ _
  apply b.vanishes
  rw [mem_closedBall_zero_iff, norm_smul, rot_norm, Real.norm_of_nonneg (by norm_num)]
  rw [mem_closedBall_zero_iff] at hz
  linarith

end Bump

theorem core_small (hz : z ∈ c.coreDomain) : ‖z‖ ≤ 1/2 := by
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine ⟨fun j => (hz.1 j).trans ?_, hz.2.trans (by norm_num)⟩
  rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num
  linarith [Real.add_one_le_exp (c.p + 4 : ℝ), Nat.cast_nonneg (α := ℝ) c.p]

variable (b : ↥A.charts)

@[expose] def cutoff : Y → ℝ :=
  descend b.val (Bump.value (A.e _ (A.member _ b.property)) (weight b.val))

theorem cutoff_apply {v : Ambient b.val.p b.val.q} (hv : v ∈ ball 0 1) :
    A.cutoff b (b.val.map v) =
      Bump.value (A.e _ (A.member _ b.property)) (weight b.val) v :=
  A.descend_apply (hc := A.member _ b.property) (Bump.invariant _ _) hv

theorem cutoff_nonneg (x : Y) : 0 ≤ A.cutoff b x := by
  unfold cutoff descend
  split
  · exact Bump.nonneg _ _ _
  · exact le_rfl

theorem cutoff_pos (hx : x ∈ b.val.small) : 0 < A.cutoff b x := by
  obtain ⟨z, hz, rfl⟩ := b.val.small_subset_core hx
  rw [A.cutoff_apply b (b.val.coreDomain_subset hz)]
  exact Bump.pos _ _ (core_small hz)

theorem cutoff_zero (hx : x ∉ window b.val) : A.cutoff b x = 0 := by
  unfold cutoff descend
  split
  · rename_i h
    exact Bump.vanishes _ _ fun hv => hx ⟨_, hv, h.choose_spec.2⟩
  · rfl

theorem cutoff_eventually_zero [T2Space Y] (hx : x ∉ window b.val) :
    A.cutoff b =ᶠ[𝓝 x] 0 := by
  filter_upwards [(window_compact b.val).isClosed.isOpen_compl.eventually_mem hx] with y hy
  exact A.cutoff_zero b hy

theorem cutoff_smooth [T2Space Y] (hc : c ∈ M.atlas) (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (A.cutoff b ∘ c.map) z := by
  by_cases hw : c.map z ∈ window b.val
  · obtain ⟨v, hv, he⟩ := window_subset _ hw
    obtain ⟨T, _, ht, _⟩ := A.quotient.transition c hc _ (A.member _ b.property)
      ⟨z, hz⟩ ⟨v, hv⟩ he.symm
    refine ((Bump.smooth (A.e _ (A.member _ b.property)) (weight b.val)).contDiffAt.comp z
      (ht.isLift.analytic.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ht.isLift.maps] with u hu
    simp only [Function.comp_apply, hu.2.2, A.cutoff_apply b hu.2.1]
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
  exact (c.continuous.continuousAt (isOpen_ball.mem_nhds hz)).eventually
    (A.cutoff_eventually_zero b hw)

end Atlas
end SmallEigenvalues.Transport
