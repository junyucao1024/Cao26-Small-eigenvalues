module

public import SmallEigenvalues.Gap.Vanishing
public import SmallEigenvalues.Gap.Variation
public import SmallEigenvalues.Gap.Oscillation

/-!
# Low energy propagates vanishing on an ordinary component
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace Sequence

variable (L : Sequence D m)

variable {p q : Point E D.π m}

variable [IsManifold 𝓘(ℂ, E) ω X] (P : Patch D m)

local notation "U" => ball (0 : Space n) 1
local notation "V" => closedBall (0 : Space n) 2

@[expose] def localFn (j : ℕ) := L.u j ∘ P.lift (L.t j)

@[expose] def mean (j : ℕ) := ⨍ z in U, L.localFn P j z

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem local_cont : ∀ᶠ j in atTop, ContinuousOn (L.localFn P j) V := by
  filter_upwards [L.zero.eventually P.fits] with j hj z hz
  exact (P.smooth (L.G j) hj (L.smooth j) z hz).continuousAt.continuousWithinAt

theorem oscillation (hn : 0 < n) :
    Tendsto (fun j => ∫ z in U, (L.localFn P j z - L.mean P j)^2) atTop (𝓝 0) := by
  obtain ⟨A, _, h⟩ := P.variation hn
  have ht := L.energy.const_mul A
  rw [mul_zero] at ht
  exact squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ((L.zero.eventually P.fits).mono fun j hj => h _ (L.G j) hj _ (L.smooth j)) ht

theorem unit_vanishes (hn : 0 < n)
    (h : Tendsto (fun j => L.mean P j ^ 2) atTop (𝓝 0)) :
    L.Vanishes (L.region P.unit P.B P.ζ) := by
  have ht := propagate_ball (L.local_cont P) h (L.oscillation P hn)
  obtain ⟨_, b, _, _, hh⟩ := P.compare
  have ht' := ht.const_mul b
  rw [mul_zero] at ht'
  apply squeeze_zero' (.of_forall fun _ => L.mass_nonneg _ _) _ ht'
  filter_upwards [L.zero.eventually P.fits] with j hj
  have h' := (hh _ (L.G j) hj U isOpen_ball subset_rfl (fun x => L.u j x ^ 2)
    ((L.continuous _).pow 2) (fun _ => sq_nonneg _)).2
  rw [P.image hj (L.ne j)] at h'
  exact h'

theorem sheet_of_mean (hn : 0 < n) (hp : P.Contains p)
    (h : Tendsto (fun j => L.mean P j ^ 2) atTop (𝓝 0)) : L.OnSheet p := by
  refine ⟨P.d, P.B, hp.1, P.unit, P.open_unit.mem_nhds ⟨hp.1, hp.2.1⟩, ?_⟩
  rw [hp.2.2]
  exact L.unit_vanishes P hn h

theorem mean_of_sheet (hn : 0 < n) (hp : P.Contains p) (h : L.OnSheet p) :
    Tendsto (fun j => L.mean P j ^ 2) atTop (𝓝 0) := by
  obtain ⟨W, hw, hs⟩ := h.in_chart P.B hp.1
  rw [hp.2.2] at hs
  obtain ⟨K, ho, he, hk, hK⟩ := P.subpatch hp hw
  apply propagate_mean ho he hk (L.local_cont P) _ (L.oscillation P hn)
  obtain ⟨a, _, ha, _, hh⟩ := P.compare
  have ht := (show Tendsto _ _ _ from hs).div_const a
  rw [zero_div] at ht
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) _ ht
  filter_upwards [L.zero.eventually P.fits, L.zero.eventually hK] with j hj hW
  apply (le_div_iff₀' ha).mpr
  have h' := (hh _ (L.G j) hj K ho hk (fun x => L.u j x ^ 2)
    ((L.continuous _).pow 2) (fun _ => sq_nonneg _)).1
  refine h'.trans (setIntegral_mono_set (L.integrable j).integrableOn
    (.of_forall fun _ => sq_nonneg _) (.of_forall ?_))
  rintro _ ⟨z, hz, rfl⟩
  have h₁ := P.in_domain hj (Patch.unit_sub (hk hz))
  exact ⟨by rw [P.lift_eq h₁]; exact hW z hz,
    (P.phase_iff (L.ne j)).mpr (by rw [P.lift_eq h₁]; exact P.B.box.point_level h₁)⟩

theorem propagate (hn : 0 < n) (hp : P.Contains p) (hq : P.Contains q) :
    L.OnSheet p ↔ L.OnSheet q :=
  ⟨fun h => L.sheet_of_mean P hn hq (L.mean_of_sheet P hn hp h),
    fun h => L.sheet_of_mean P hn hp (L.mean_of_sheet P hn hq h)⟩

variable [SecondCountableTopology X]

theorem choice (L : Sequence D (degree E D.π)) (hn : 0 < n) :
    ChoiceOn n {p | L.OnSheet p} := by
  intro p hp
  obtain ⟨A, ha⟩ := Patch.centered D hp
  filter_upwards [A.near ha] with q hq
  exact L.propagate A hn hq ha

theorem ordinary (L : Sequence D (degree E D.π))
    (h : ∀ p ∈ good E D.π n (degree E D.π), L.OnSheet p) (hx : x ∈ Central.ordinary E D.π n) :
    L.Away x := by
  obtain ⟨d, g, hg⟩ := hx
  obtain ⟨B, _, hb⟩ := hg.box D.degree_pos (D.root_dvd hg)
  exact all_labels B hb hg.central (fun p hp => h p ⟨d, g, hp.symm ▸ hg⟩)

end Sequence

end SmallEigenvalues.Gap
