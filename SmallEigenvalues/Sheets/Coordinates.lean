module

public import SmallEigenvalues.Sheets.Choice
public import SmallEigenvalues.Vertical.Division
import UniformSkoda.Reduction.Analytic

/-!
# Recovering a power chart from transverse Taylor coefficients

A simple moving zero of the last vanishing derivative gives a power
chart precisely when the lower coefficients vanish along the graph.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

/-- Coordinates with a distinguished complex line. -/
structure Axis (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) where
  chart : OpenPartialHomeomorph (Space n × ℂ) X
  forward : ContMDiffOn 𝓘(ℂ, Space n × ℂ) 𝓘(ℂ, E) ω chart chart.source
  backward : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Space n × ℂ) ω chart.symm chart.target


open Vertical

namespace Axis

variable (C : Axis E X n) {u : Space n → ℂ} {a b : ℂ} {y : Space n × ℂ}

theorem hol (hy : y ∈ C.chart.source) :
    ContMDiffAt 𝓘(ℂ, Space n × ℂ) 𝓘(ℂ, E) ω C.chart y :=
  C.forward.contMDiffAt (C.chart.open_source.mem_nhds hy)

theorem back (hx : x ∈ C.chart.target) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n × ℂ) ω C.chart.symm x :=
  C.backward.contMDiffAt (C.chart.open_target.mem_nhds hx)

theorem analytic (hy : y ∈ C.chart.source)
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω π (C.chart y)) :
    AnalyticAt ℂ (π ∘ C.chart) y :=
  (hf.comp y (C.hol hy)).contDiffAt.analyticAt

variable [IsManifold 𝓘(ℂ, E) ω X]

private theorem to_root (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (hd : 0 < d)
    (hc : (z, b) ∈ C.chart.source) {q : Space n × ℂ → ℂ}
    (hq : AnalyticAt ℂ q (z, b)) (h₀ : q (z, b) = 0)
    (h₁ : deriv (fun v => q (z, v)) b ≠ 0)
    (he : ∀ᶠ y in 𝓝 (z, b), π (C.chart y) = q y ^ d) :
    ∃ g, RootAt E π n (C.chart (z, b)) d g := by
  let g := q ∘ C.chart.symm
  let γ : ℂ → X := fun v => C.chart (z, v)
  have hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g (γ b) :=
    hq.contDiffAt.contMDiffAt.comp_of_eq (C.back (C.chart.map_source hc)) (C.chart.left_inv hc)
  have ha : AnalyticAt ℂ (fun v => (z, v)) b := analyticAt_const.prod analyticAt_id
  have hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω γ b := (C.hol hc).comp b ha.contDiffAt.contMDiffAt
  have heq : g ∘ γ =ᶠ[𝓝 b] fun v => q (z, v) := by
    filter_upwards [ha.continuousAt.eventually (C.chart.open_source.eventually_mem hc)] with v hv
    exact congrArg q (C.chart.left_inv hv)
  have hs : Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) g (γ b)) := by
    let A := mfderiv 𝓘(ℂ) 𝓘(ℂ, E) γ b
    have hd' : mfderiv 𝓘(ℂ, E) 𝓘(ℂ) g (γ b) (A (1 : ℂ)) ≠ 0 := by
      change (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) g (γ b) ∘L mfderiv 𝓘(ℂ) 𝓘(ℂ, E) γ b) (1 : ℂ) ≠ 0
      rw [← mfderiv_comp _ (hg.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, heq.fderiv_eq]
      exact h₁
    intro w
    let w' : ℂ := w
    let a : ℂ := mfderiv 𝓘(ℂ, E) 𝓘(ℂ) g (γ b) (A (1 : ℂ))
    refine ⟨(w' / a) • A (1 : ℂ), ?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ w' (show a ≠ 0 from hd')
  obtain ⟨B, hb⟩ := Box.of_surjective L hg hs
  have ht : Tendsto C.chart.symm (𝓝 (γ b)) (𝓝 (z, b)) := by
    simpa only [γ, C.chart.left_inv hc] using (C.chart.continuousAt_symm (C.chart.map_source hc)).tendsto
  have hpow : ∀ᶠ y in 𝓝 (γ b), π y = g y ^ d := by
    filter_upwards [ht.eventually he, C.chart.open_target.eventually_mem (C.chart.map_source hc)]
      with y hv hy
    rw [C.chart.right_inv hy] at hv
    exact hv
  obtain ⟨U, hu, ho, hx⟩ := eventually_nhds_iff.mp hpow
  let B' : Box E g n := {
    chart := B.chart.restrOpen U ho
    forward := B.forward.mono fun _ h => h.1
    backward := B.backward.mono fun _ h => h.1
    base := fun y hy => B.base y hy.1 }
  exact ⟨g, hd, (congrArg q (C.chart.left_inv hc)).trans h₀, B', ⟨hb, hx⟩, fun y hy => hu y hy.2⟩

theorem root_of_graph (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (hd : 0 < d)
    (hc : (z, b) ∈ C.chart.source) (hf : AnalyticAt ℂ (π ∘ C.chart) (z, b))
    (hu : AnalyticAt ℂ u z) (he : u z = b)
    (hz : ∀ j < d, ∀ᶠ w in 𝓝 z, vertical j (π ∘ C.chart) (w, u w) = 0)
    (hn : vertical d (π ∘ C.chart) (z, b) ≠ 0) :
    ∃ g, RootAt E π n (C.chart (z, b)) d g := by
  obtain ⟨H, hH, hh⟩ := factor_graph (cart n) hf hu he hz
  have h₀ : H (z, b) ≠ 0 := right_ne_zero_of_mul (by rwa [← vertical_value he hH hh])
  obtain ⟨R, hr, hr₀, hr'⟩ := UniformSkoda.Reduction.analytic_root hH h₀ hd
  let q := fun p : Space n × ℂ => (p.2 - u p.1) * R p
  refine C.to_root L hd hc (q := q) ((analyticAt_snd.fun_sub (hu.comp analyticAt_fst)).fun_mul hr)
    (by simp [q, he]) ?_ ?_
  · have ha : AnalyticAt ℂ (fun v => R (z, v)) b := hr.comp (analyticAt_const.prod analyticAt_id)
    have hs := (((hasDerivAt_id' b).sub_const (u z)).mul ha.differentiableAt.hasDerivAt).deriv
    change deriv ((fun v => v - u z) * fun v => R (z, v)) b ≠ 0
    rw [hs, he, sub_self, zero_mul, one_mul, add_zero]
    exact hr₀
  · filter_upwards [hh, hr'] with y hy hy'
    exact hy.trans (by simp only [q, mul_pow, hy'])

end Axis
end SmallEigenvalues
