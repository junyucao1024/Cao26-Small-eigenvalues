module

public import SmallEigenvalues.Analytic.Stabilization
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Local equations on complex vector spaces

We express the local property by finitely many equations, including
the cases of the empty set and the whole ambient space. The identity
theorem makes a full germ propagate across a connected chart.
-/

public section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Analytic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D U : Set E} {x : E} {u : ℕ → Set E}

@[expose] def Equations (D : Set E) (x : E) : Prop :=
  ∃ r : ℕ, ∃ f : Fin r → E → ℂ, (∀ i, AnalyticAt ℂ (f i) x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ D ↔ ∀ i, f i y = 0

namespace Equations

theorem outside (h : Dᶜ ∈ 𝓝 x) : Equations D x := by
  refine ⟨1, fun _ _ => 1, fun _ => analyticAt_const, ?_⟩
  filter_upwards [h] with y hy
  exact iff_of_false hy (fun h => one_ne_zero (h 0))

theorem preimage {g : F → E} {y : F} (h : Equations D (g y)) (hg : AnalyticAt ℂ g y) :
    Equations (g ⁻¹' D) y := by
  obtain ⟨r, f, ha, he⟩ := h
  exact ⟨r, fun i => f i ∘ g, fun i => (ha i).comp hg, hg.continuousAt.eventually he⟩

theorem interior_of_closure (h : Equations D x) (hc : x ∈ closure (interior D)) :
    x ∈ interior D := by
  obtain ⟨r, f, ha, he⟩ := h
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp
    ((eventually_all.mpr (fun i => (ha i).eventually_analyticAt)).and he)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp hc _ (ball_mem_nhds x hδ)
  have hall (i) : EqOn (f i) 0 (ball x δ) := by
    have hf : AnalyticOnNhd ℂ (f i) (ball x δ) := fun _ hz => (hs hz).1 i
    apply hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball hy
    filter_upwards [isOpen_ball.mem_nhds hy, mem_interior_iff_mem_nhds.mp hy'] with z hz hz'
    exact (hs hz).2.mp hz' i
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ball_mem_nhds x hδ] with z hz
  exact (hs hz).2.mpr fun i => hall i hz

theorem full (hu : IsPreconnected U) (h : ∀ x ∈ U, Equations D x)
    (hx : x ∈ U) (hd : D ∈ 𝓝 x) : U ⊆ D := by
  have hs : U ⊆ interior D ∪ (closure (interior D))ᶜ := fun y hy =>
    or_iff_not_imp_left.mpr fun hn he => hn ((h y hy).interior_of_closure he)
  exact (hu.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hs
    ⟨x, hx, mem_interior_iff_mem_nhds.mpr hd⟩).trans interior_subset

theorem proper (h : Equations D x) (hn : D ∉ 𝓝 x) :
    ∃ f : E → ℂ, AnalyticAt ℂ f x ∧ (¬∀ᶠ y in 𝓝 x, f y = 0) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D → f y = 0 := by
  obtain ⟨r, f, ha, he⟩ := h
  have hn' : ¬∀ i, ∀ᶠ y in 𝓝 x, f i y = 0 := by
    intro hh
    apply hn
    filter_upwards [he, eventually_all.mpr hh] with y hy hy'
    exact hy.mpr hy'
  obtain ⟨i, hi⟩ := not_forall.mp hn'
  exact ⟨f i, ha i, hi, he.mono fun _ h hy => h.mp hy i⟩

end Equations

/-- Stabilization of the chain as a family of sets on one neighbourhood,
with the same neighbourhood for the whole tail. -/
@[expose] def StableNear {X : Type*} [TopologicalSpace X] (u : ℕ → Set X) (x : X) : Prop :=
  ∃ V ∈ 𝓝 x, StableOn u V

theorem stableNear_full (hu : U ∈ 𝓝 x) (he : ∀ i, ∀ z ∈ U, Equations (u i) z)
    (hx : ∀ i, u i ∈ 𝓝 x) : StableNear u x := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hu
  have h (i) : ball x r ⊆ u i :=
    Equations.full isPreconnected_ball (fun z hz => he i z (hs hz)) (mem_ball_self hr) (hx i)
  exact ⟨_, ball_mem_nhds x hr, 0, fun i _ j _ _ hy => iff_of_true (h i hy) (h j hy)⟩

theorem stableNear_zero {X : Type*} [TopologicalSpace X] {v : ℕ → Set X} {a : X}
    (hv : Antitone v) {k : ℕ} (hn : (v k)ᶜ ∈ 𝓝 a) : StableNear v a :=
  ⟨_, hn, k, fun _ hi _ hj _ h => iff_of_false (fun he => h (hv hi he)) (fun he => h (hv hj he))⟩

end SmallEigenvalues.Analytic
