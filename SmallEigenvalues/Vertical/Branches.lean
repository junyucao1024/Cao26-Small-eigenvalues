module

public import SmallEigenvalues.Vertical.Disc
import UniformSkoda.Reduction.Analytic
import Mathlib.Tactic

/-!
# Continued simple roots and the remaining roots

The implicit function theorem continues precisely the simple roots at
a given point. A compactness argument controls the vertical derivative
at every remaining root, even if the other roots have different orders.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Vertical

open Central

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F G : A × ℂ → ℂ} {x z : A} {a b v : ℂ} {n k d : ℕ} {R r C : ℝ}

open scoped Classical

@[expose] def simple (G : A × ℂ → ℂ) (r : ℝ) (x : A) :=
  (roots G r x).filter fun u => vertical 1 G (x, u) ≠ 0

structure Branches (G : A × ℂ → ℂ) (r : ℝ) (x : A) where
  path : ℂ → A → ℂ
  analytic : ∀ u ∈ simple G r x, AnalyticAt ℂ (path u) x
  value : ∀ u ∈ simple G r x, path u x = u
  follows : ∀ u ∈ simple G r x, ∀ᶠ z in 𝓝 x, G (z, path u z) = 0
  unique : ∀ u ∈ simple G r x, ∀ᶠ p in 𝓝 (x, u), G p = 0 → path u p.1 = p.2

theorem Disc.branches [CompleteSpace A] (h : Disc G r d x) :
    Nonempty (Branches G r x) := by
  have he (u : ℂ) (hu : u ∈ simple G r x) :
      ∃ f : A → ℂ, AnalyticAt ℂ f x ∧ f x = u ∧
        (∀ᶠ z in 𝓝 x, G (z, f z) = 0) ∧
        ∀ᶠ p in 𝓝 (x, u), G p = 0 → f p.1 = p.2 := by
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv, hg⟩ := h.mem.mp hr
    have ha := h.analytic _ hv
    obtain ⟨f, hf, hx, he, hu'⟩ := UniformSkoda.Reduction.holomorphic_implicit ha hg
      (hasDerivAt_vertical ha 0) hn
    exact ⟨f, hf, hx, he, hu'.mono fun _ h => h.mp⟩
  choose! f hf hx he hu using he
  exact ⟨f, hf, hx, he, hu⟩

namespace Branches

variable (P : Branches G r x)

theorem injective :
    ∀ᶠ z in 𝓝 x, Set.InjOn (fun u => P.path u z) (simple G r x : Set ℂ) := by
  have he (u : ℂ) (hu : u ∈ simple G r x) (v : ℂ) (hv : v ∈ simple G r x) :
      ∀ᶠ z in 𝓝 x, P.path u z = P.path v z → u = v := by
    by_cases h : u = v
    · exact Eventually.of_forall fun _ _ => h
    have hn : P.path u x - P.path v x ≠ 0 := by rwa [P.value _ hu, P.value _ hv, sub_ne_zero]
    filter_upwards [((P.analytic _ hu).continuousAt.sub
      (P.analytic _ hv).continuousAt).eventually_ne hn] with z hz hz'
    exact (hz (sub_eq_zero.mpr hz')).elim
  filter_upwards [(eventually_all_finset _).mpr (fun u hu =>
    (eventually_all_finset _).mpr (he u hu))] with z hz u hu v hv
  exact hz u hu v hv

theorem subset (h : ∀ᶠ z in 𝓝 x, Disc G r d z) :
    ∀ᶠ z in 𝓝 x, (simple G r x).image (fun u => P.path u z) ⊆ roots G r z := by
  have he (u : ℂ) (hu : u ∈ simple G r x) :
      ∀ᶠ z in 𝓝 x, P.path u z ∈ roots G r z := by
    have hx := h.self_of_nhds
    have hv : P.path u x ∈ ball 0 r := by
      rw [P.value _ hu]
      exact hx.interior _ (hx.mem.mp (Finset.mem_filter.mp hu).1)
    filter_upwards [h, P.follows u hu,
      (P.analytic u hu).continuousAt.eventually (isOpen_ball.eventually_mem hv)]
      with z hz hg hh
    exact hz.mem.mpr ⟨ball_subset_closedBall hh, hg⟩
  filter_upwards [(eventually_all_finset _).mpr he] with z hz v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact hz u hu

theorem remainder (h : ∀ᶠ z in 𝓝 x, Disc G r d z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 x, ∀ v ∈ roots G r z,
      v ∉ (simple G r x).image (fun u => P.path u z) →
        ‖vertical 1 G (z, v)‖ ^ 2 ≤ C * ‖z - x‖ := by
  let Q (C : ℝ) (p : A × ℂ) := G p = 0 →
    p.2 ∉ (simple G r x).image (fun u => P.path u p.1) →
      ‖vertical 1 G p‖ ^ 2 ≤ C * ‖p.1 - x‖
  have hh (v : ℂ) (hv : v ∈ closedBall 0 r) : ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 (x, v), Q C p := by
    have hx := h.self_of_nhds
    have ha := hx.analytic _ hv
    by_cases hz : G (x, v) = 0
    · by_cases hc : vertical 1 G (x, v) = 0
      · obtain ⟨C, hC, he⟩ := collision ha hz hc
        exact ⟨C, hC, he.mono fun _ hw h₀ _ => hw h₀⟩
      have hr : v ∈ simple G r x := Finset.mem_filter.mpr ⟨hx.mem.mpr ⟨hv, hz⟩, hc⟩
      exact ⟨1, one_pos, (P.unique v hr).mono fun _ hw h₀ hn =>
        (hn (Finset.mem_image.mpr ⟨v, hr, hw h₀⟩)).elim⟩
    exact ⟨1, one_pos, (ha.continuousAt.eventually_ne hz).mono fun _ hw h₀ => (hw h₀).elim⟩
  obtain ⟨C, hC, he⟩ := uniform (P := Q) (isCompact_closedBall _ _)
    (fun _ _ h _ hp hg hn => (hp hg hn).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) hh
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, he] with z hz hm v hv
  exact hm _ (hz.mem.mp hv).1 (hz.mem.mp hv).2

end Branches

end SmallEigenvalues.Vertical
