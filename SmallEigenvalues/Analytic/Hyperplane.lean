module

public import SmallEigenvalues.Analytic.Equations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic

/-!
# Restriction of descending chains to coordinate hyperplanes

If a tail of a chain is supported in a union of coordinate hyperplanes,
the local stabilization theorem in one lower dimension suffices.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace SmallEigenvalues.Analytic

abbrev Plane (n : ℕ) := Fin n → ℂ

/-- Local version of the descending chain condition in dimension n. -/
@[expose] def Stabilization (n : ℕ) : Prop :=
  ∀ {u : ℕ → Set (Plane n)} {U : Set (Plane n)} {x : Plane n},
    Antitone u → U ∈ 𝓝 x → (∀ j, ∀ z ∈ U, Equations (u j) z) → StableNear u x

variable {n : ℕ}

@[expose] def insertZero (i : Fin (n+1)) (z : Plane n) : Plane (n+1) :=
  i.insertNth (α := fun _ => ℂ) 0 z

theorem analytic_insertZero (i : Fin (n+1)) (z : Plane n) :
    AnalyticAt ℂ (insertZero i) z := by
  have h : ContDiff ℂ ω (insertZero i) := by
    apply contDiff_pi.mpr
    intro j
    cases j using Fin.succAboveCases i with
    | p j =>
      simpa [insertZero] using (contDiff_apply ℂ (fun _ : Fin n => ℂ) j : ContDiff ℂ ω (fun y : Plane n => y j))
    | x => simp [insertZero, contDiff_const]
  exact h.contDiffAt.analyticAt

theorem insertZero_drop (i : Fin (n+1)) {z : Plane (n+1)} (h : z i = 0) :
    insertZero i (z ∘ i.succAbove) = z := by
  change i.insertNth (α := fun _ => ℂ) 0 (i.removeNth z) = z
  rw [← h, Fin.insertNth_self_removeNth]

variable {u : ℕ → Set (Plane (n+1))} {U : Set (Plane (n+1))} {x : Plane (n+1)}

theorem stable_face (ih : Stabilization n) (hu : Antitone u) (hx : U ∈ 𝓝 x)
    (he : ∀ j, ∀ z ∈ U, Equations (u j) z) (i : Fin (n+1)) :
    ∃ V ∈ 𝓝 x, StableOn u (V ∩ {z | z i = 0}) := by
  by_cases hi : x i = 0
  · let d : Plane (n+1) → Plane n := fun z => z ∘ i.succAbove
    have hd : Continuous d := continuous_pi fun j => continuous_apply _
    have hi' : insertZero i (d x) = x := insertZero_drop i hi
    have ht : insertZero i ⁻¹' U ∈ 𝓝 (d x) :=
      (analytic_insertZero _ _).continuousAt.preimage_mem_nhds (by rwa [hi'])
    have hm : Antitone (fun j => insertZero i ⁻¹' u j) := fun _ _ h => preimage_mono (hu h)
    obtain ⟨W, hw, hs⟩ := ih hm ht fun j z hz =>
      (he j _ hz).preimage (analytic_insertZero i z)
    refine ⟨d ⁻¹' W, hd.continuousAt.preimage_mem_nhds hw, hs.image.mono ?_⟩
    exact fun z hz => ⟨d z, hz.1, insertZero_drop i hz.2⟩
  · refine ⟨{z | z i ≠ 0}, (continuous_apply i).continuousAt.eventually_ne hi,
      0, fun _ _ _ _ _ h => (h.1 h.2).elim⟩

theorem stable_hyperplanes (ih : Stabilization n) (hu : Antitone u) (hx : U ∈ 𝓝 x)
    (he : ∀ j, ∀ z ∈ U, Equations (u j) z) {k : ℕ}
    (hs : ∀ᶠ z in 𝓝 x, z ∈ u k → ∃ i, z i = 0) : StableNear u x := by
  choose V hv hv' using stable_face ih hu hx he
  have ha := StableOn.iUnion hv'
  let W := {z | (z ∈ u k → ∃ i, z i = 0) ∧ ∀ i, z ∈ V i}
  refine ⟨W, hs.and (eventually_all.mpr hv),
    StableOn.of_subset_term hu k (ha.mono ?_)⟩
  intro z hz
  obtain ⟨i, hi⟩ := hz.1.1 hz.2
  exact mem_iUnion.mpr ⟨i, hz.1.2 i, hi⟩

theorem stableNear_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {v : ℕ → Set X} {a : X} {c : OpenPartialHomeomorph X Y} (ha : a ∈ c.source)
    (h : StableNear (fun j => c.symm ⁻¹' v j) (c a)) : StableNear v a := by
  obtain ⟨U, hu, hs⟩ := h
  refine ⟨c.source ∩ c ⁻¹' U,
    inter_mem (c.open_source.mem_nhds ha) ((c.continuousAt ha).preimage_mem_nhds hu),
    hs.image.mono ?_⟩
  exact fun x hx => ⟨c x, hx.2, c.left_inv hx.1⟩

end SmallEigenvalues.Analytic
