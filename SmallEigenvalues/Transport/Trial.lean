module

public import SmallEigenvalues.Transport.Gradient
public import SmallEigenvalues.Resolution.Parameters

/-!
# Pushing the central test onto a nearby fibre of the original family

The flow runs upstairs, on the resolved base change. After transporting
a cutoff from its regular connected component we identify the nearby
fibre with the original level. This only requires bijectivity off zero.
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

variable (P : Panel A) {z : Ambient P.c.p P.c.q}

@[expose] def selected (b : Y) : Prop :=
  (P.c.patch P.i ∩ connectedComponentIn M.regular b).Nonempty

theorem selected_iff {b x : Y} (hx : x ∈ P.c.patch P.i) :
    P.selected b ↔ x ∈ connectedComponentIn M.regular b :=
  ⟨fun h => M.patch_subset_component P.member h hx, fun h => ⟨x, hx, h⟩⟩

@[expose] def localTest (b : Y) (ε : ℝ) : Ambient P.c.p P.c.q → ℝ :=
  if P.selected b then A.profile ε ∘ P.pull else 0

variable [T2Space Y]

theorem localTest_smooth (b : Y) (hε : 0 < ε) (h₁ : ε < 1) (hz : z ∈ P.central ε) :
    ContDiffAt ℝ ∞ (P.localTest b ε) z := by
  unfold localTest
  split
  · exact P.profile_smooth hε h₁ hz
  · exact contDiffAt_const

theorem localTest_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Y, ∀ r : ℝ, 0 < r → r < 1 → ∀ z ∈ P.central r,
      ‖fderiv ℝ (P.localTest b r) z‖ ≤ C * barrier r z := by
  obtain ⟨C, hC, hc⟩ := P.gradient_bound
  refine ⟨C, hC, fun b r hr hr' z hz => ?_⟩
  unfold localTest
  split
  · exact hc r hr hr' z hz
  · simpa using mul_nonneg hC.le (barrier_pos hr hr' z).le

end Panel
end SmallEigenvalues.Transport

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold Classical

namespace SmallEigenvalues.Resolved

open Fibre Transport Upper.Flow

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {t : ℂ} {ε K : ℝ}
    (R : Resolved D Y) {A : Atlas R.model} {b b' x y : Y}

open Function

variable [Nonempty (level D.π (t ^ R.N))]

@[expose] def endpoint (A : Atlas R.model) (t : ℂ) [Nonempty (level D.π (t ^ R.N))]
    (x : Y) (u : level D.π (t ^ R.N)) : Prop :=
  ∃ y ∈ R.model.fibre t, A.Flows (direction t) ‖t‖ x y ∧ R.point t y = u

@[expose] def trial (A : Atlas R.model) (b : Y) (ε : ℝ) (t : ℂ)
    [Nonempty (level D.π (t ^ R.N))] (u : level D.π (t ^ R.N)) : ℝ :=
  if h : ∃ x, R.endpoint A t x u then
    if h.choose ∈ connectedComponentIn R.model.regular b then A.profile ε h.choose else 0
  else 0

variable {u : level D.π (t ^ R.N)}

theorem endpoint_unique [T2Space Y] (ht : t ≠ 0) (hx : R.endpoint A t x u)
    (hy : R.endpoint A t y u) : x = y := by
  obtain ⟨v, hv, hf, rfl⟩ := hx
  obtain ⟨w, hw, hg, he⟩ := hy
  have hh : R.μ w = R.μ v := (R.point_val hw).symm.trans
    ((congrArg Subtype.val he).trans (R.point_val hv))
  obtain rfl := (R.bij t ht).injOn hw hv hh
  exact hf.injective hg

theorem trial_eval [T2Space Y] (b : Y) (ε : ℝ) (ht : t ≠ 0)
    (hy : y ∈ R.model.fibre t) (hf : A.Flows (direction t) ‖t‖ x y) :
    R.trial A b ε t (R.point t y) =
      if x ∈ connectedComponentIn R.model.regular b then A.profile ε x else 0 := by
  have hh : R.endpoint A t x (R.point t y) := ⟨y, hy, hf, rfl⟩
  have he : ∃ a, R.endpoint A t a (R.point t y) := ⟨x, hh⟩
  rw [trial, dite_eq_left he, R.endpoint_unique ht he.choose_spec hh]

theorem trial_origin (hu : u ∈ support (R.trial A b ε t)) :
    ∃ x ∈ connectedComponentIn R.model.regular b, R.endpoint A t x u ∧ A.profile ε x ≠ 0 := by
  rw [mem_support, trial] at hu
  split at hu
  · rename_i h
    split at hu
    · rename_i h'
      exact ⟨_, h', h.choose_spec, hu⟩
    · exact (hu rfl).elim
  exact (hu rfl).elim

theorem trial_support (hε : 0 < ε) :
    support (R.trial A b ε t) ⊆ R.point t '' A.swept ε t := by
  intro u hu
  obtain ⟨x, _, ⟨y, hy, hf, rfl⟩, hn⟩ := R.trial_origin hu
  obtain ⟨P, z, hz, rfl⟩ := A.profile_support hε (hf.fibre.mp hy) hn
  exact ⟨y, mem_iUnion.mpr ⟨P, z, hz, hf⟩, rfl⟩

theorem trial_disjoint [T2Space Y] (A : Atlas R.model) (ε : ℝ) (ht : t ≠ 0)
    (hd : Disjoint (connectedComponentIn R.model.regular b)
      (connectedComponentIn R.model.regular b')) :
    Disjoint (support (R.trial A b ε t)) (support (R.trial A b' ε t)) := by
  apply disjoint_left.mpr
  intro u hu hu'
  obtain ⟨x, hx, hf, _⟩ := R.trial_origin hu
  obtain ⟨y, hy, hg, _⟩ := R.trial_origin hu'
  exact disjoint_left.mp hd hx ((R.endpoint_unique ht hf hg).symm ▸ hy)

theorem trial_zero [T2Space Y] [T2Space X] (b : Y) (hr : A.Ready ε t) (hε : 0 < ε)
    (hu : u ∉ R.point t '' A.swept ε t) : R.trial A b ε t =ᶠ[𝓝 u] 0 := by
  have hk := (A.swept_compact hr).image_of_continuousOn
    (R.point_continuous.mono A.swept_fibre)
  filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hu] with v hv
  exact not_ne_iff.mp fun hn => hv (R.trial_support hε (b := b) hn)

/-- Near a transported point, restrict the reverse flow to the central
face. The component indicator is constant on the resulting germ. -/
theorem trial_germ [T2Space Y] (b : Y) (P : Panel A) (F : P.Motion ε t K)
    (ht : t ≠ 0) (hε : 0 < ε) {z : Ambient P.c.p P.c.q} (hz : z ∈ P.central ε) :
    ∀ᶠ w in 𝓝 (F.send z), R.model.π (P.map w) = t →
      R.trial A b ε t (R.point t (P.map w)) = P.localTest b ε (F.back w) := by
  have hc : Tendsto F.back (𝓝 (F.send z)) (𝓝 z) := by
    simpa only [F.back_send] using F.smooth_back.continuous.tendsto (F.send z)
  filter_upwards [F.backward hz.1, hc.eventually (P.near_central hε hz)] with w hw he
  intro hm
  obtain ⟨h0, hp⟩ := he (hw.fibre.mp hm)
  rw [R.trial_eval b ε ht hm hw, ← P.selected_iff hp, Panel.localTest]
  split
  · exact congrArg (A.profile ε) (P.pull_eq h0).symm
  · rfl

end SmallEigenvalues.Resolved
