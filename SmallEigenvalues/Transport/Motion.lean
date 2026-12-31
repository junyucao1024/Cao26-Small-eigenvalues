module

public import SmallEigenvalues.Transport.Panel
public import UniformSkoda.Propagation

/-!
# Short time maps and compact transported patches

We solve the equation with the chosen branch moved into the first
slot, then conjugate the entire trajectory back to the original chart.
In this way the projected relation is independent of the branch used
for the quantitative estimates.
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

variable {ε K : ℝ} {t : ℂ}

namespace Panel

variable (P : Panel A) {z w : Ambient P.c.p P.c.q}

@[expose] def central (ε : ℝ) : Set (Ambient P.c.p P.c.q) :=
  region _ _ ε ∩ {z | z.1 none = 0}

theorem central_compact (ε : ℝ) : IsCompact (P.central ε) :=
  (region_compact _ _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem central_fibre (hz : z ∈ P.central ε) : M.π (P.map z) = 0 := by
  rw [P.equation (region_mem hz.1), productMap, Fintype.prod_option, hz.2, zero_mul, mul_zero]

theorem patch (hz : z ∈ ball 0 1) (h₀ : z.1 none = 0)
    (hn : ∀ j, z.1 (some j) ≠ 0) : P.map z ∈ P.c.patch P.i := by
  refine ⟨swapFirst P.i z, ⟨swapFirst_mem_ball _ hz, by simpa, ?_⟩, rfl⟩
  intro j hj
  rw [swapFirst_fst]
  have he : Equiv.swap none P.i j ≠ none := by
    intro h
    exact hj ((Equiv.swap none P.i).injective (h.trans (Equiv.swap_apply_right _ _).symm))
  cases hl : Equiv.swap none P.i j with
  | none => exact (he hl).elim
  | some k => exact hn k

theorem central_patch (hε : 0 < ε) (hz : z ∈ P.central ε) : P.map z ∈ P.c.patch P.i :=
  P.patch (region_mem hz.1) hz.2 fun j => norm_pos_iff.mp (hε.trans_le (hz.1.2 j))

theorem near_central (hε : 0 < ε) (hz : z ∈ P.central ε) :
    ∀ᶠ w in 𝓝 z, M.π (P.map w) = 0 → w.1 none = 0 ∧ P.map w ∈ P.c.patch P.i := by
  have hn : ∀ᶠ w in 𝓝 z, ∀ j, w.1 (some j) ≠ 0 :=
    eventually_all.mpr fun j => (show Continuous (fun w : Ambient P.c.p P.c.q => w.1 (some j))
      by fun_prop).continuousAt.eventually_ne (norm_pos_iff.mp (hε.trans_le (hz.1.2 j)))
  filter_upwards [isOpen_ball.eventually_mem (region_mem hz.1), hn] with w hw hn
  intro he
  rw [P.equation hw, productMap, Fintype.prod_option] at he
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left P.c.a_ne)).resolve_right
    (Finset.prod_ne_zero_iff.mpr fun j _ => hn j)
  exact ⟨h0, P.patch hw h0 hn⟩

abbrev Motion := TimeMap (fun ξ T z w => A.Flows ξ T (P.map z) (P.map w))

theorem eventually_motion [T2Space Y] {n : ℕ} (hn : 0 < n) (hp : P.c.p ≤ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), Nonempty (P.Motion (radius n t) t K) := by
  apply eventually_timeMap P.field _ hn hp
  intro ξ T γ ht hg
  refine ⟨ht, P.c, swapFirst P.i ∘ γ, ⟨P.member, ?_⟩, rfl, rfl⟩
  intro u hu
  filter_upwards [hg u hu] with v hv
  refine ⟨swapFirst_mem_ball _ hv.1.1, hv.1.2, ?_⟩
  have hd := (((swapFirst (q := P.c.q) P.i).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt v hv.2)
  change HasDerivAt _ (swapFirst P.i (P.vector ξ (γ v))) v at hd
  rwa [vector, swapFirst_swapFirst] at hd

@[expose] def moved (ε : ℝ) (t : ℂ) : Set Y :=
  {y | ∃ z ∈ P.central ε, A.Flows (direction t) ‖t‖ (P.map z) y}

theorem moved_fibre : P.moved ε t ⊆ M.fibre t := by
  rintro y ⟨z, hz, hf⟩
  exact hf.fibre.mpr (P.central_fibre hz)

variable [T2Space Y]

theorem moved_eq (F : P.Motion ε t K) : P.moved ε t = (P.map ∘ F.send) '' P.central ε := by
  ext y
  constructor
  · rintro ⟨z, hz, hf⟩
    exact ⟨z, hz, (F.sends hz.1).deterministic hf⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, F.sends hz.1⟩

theorem moved_compact (F : P.Motion ε t K) : IsCompact (P.moved ε t) := by
  rw [P.moved_eq F]
  exact (P.central_compact ε).image_of_continuousOn fun z hz =>
    ((P.continuous (F.send_mem hz.1)).comp F.smooth_send.continuous.continuousAt).continuousWithinAt

end Panel

namespace Atlas

variable (A : Atlas M)

@[expose] def Ready (ε : ℝ) (t : ℂ) : Prop :=
  ∀ P : Panel A, ∃ K, Nonempty (P.Motion ε t K)

@[expose] def swept (ε : ℝ) (t : ℂ) := ⋃ P : Panel A, P.moved ε t

theorem swept_fibre : A.swept ε t ⊆ M.fibre t := iUnion_subset fun P => P.moved_fibre

theorem swept_compact [T2Space Y] (hr : A.Ready ε t) : IsCompact (A.swept ε t) := by
  apply isCompact_iUnion
  intro P
  obtain ⟨_, ⟨F⟩⟩ := hr P
  exact P.moved_compact F

theorem eventually_ready [T2Space Y] {n : ℕ} (hn : 0 < n)
    (hp : ∀ c ∈ M.atlas, c.p ≤ n) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), A.Ready (radius n t) t :=
  eventually_all.mpr fun P => by
    obtain ⟨K, _, hK⟩ := P.eventually_motion hn (hp _ P.member)
    exact hK.mono fun _ ht => ⟨K, ht⟩

end Atlas
end SmallEigenvalues.Transport
