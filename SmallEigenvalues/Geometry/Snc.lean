module

public import SmallEigenvalues.Geometry.Wave
public import SmallEigenvalues.Semi.Bounds
public import SmallEigenvalues.Bounds

/-!
# Coordinate statements for semistable families

The level-set spectrum agrees with the intrinsic spectrum of the
induced form. These statements quantify only over the data of the
degeneration and the ambient potentials.
-/

public section
noncomputable section

open Set Metric Filter UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {s : ℂ} [Nearby S s]

theorem Fibre.chart_param (x : S.fibre s) :
    Param E (π := S.π) (s := s) (n := n) (ec x).symm (ec x x) := by
  let P := patch x
  have hz := mem_graph (x := x) (mem_extChartAt_target x)
  have hp := ball_subset_closedBall (P.graph_mem hz)
  have he : Subtype.val ∘ (ec x).symm =ᶠ[𝓝 (ec x x)] P.map ∘ P.graph s ∘ cart n := by
    filter_upwards [(isOpen_extChartAt_target x).eventually_mem
      (mem_extChartAt_target x)] with z h
    exact ec_symm_val h
  constructor
  · have ha : ContDiffAt ℂ ω (P.graph s ∘ cart n) (ec x x) :=
      ((P.analyticAt_graph hz).comp ((cart n).analyticAt _)).contDiffAt
    exact ((P.analytic _ hp).comp (ec x x) ha.contMDiffAt).congr_of_eventuallyEq he
  · let L := (cart n).symm.toContinuousLinearMap.comp P.graphProjection
    refine ⟨L ∘ P.map.symm, ?_, ?_⟩
    · have hx := P.inverse _ hp
      have hx' : P.map (P.graph s (cart n (ec x x))) = ((ec x).symm (ec x x)).val :=
        he.eq_of_nhds.symm
      rw [hx'] at hx
      exact L.contDiff.contDiffAt.contMDiffAt.comp _ hx
    · filter_upwards [(isOpen_extChartAt_target x).eventually_mem
        (mem_extChartAt_target x)] with z h
      exact (ec x).right_inv h

theorem Semipositive.realizes (b : Semipositive S) (h : S.KahlerPotentials) :
    Realizes E b.frames (π := S.π) (s := s) (Homeomorph.refl (S.fibre s)) (b.induced h s) where
  cover x := b.cover x.val
  param x := Fibre.chart_param x
  potential _ _ hv hm := ⟨b.smooth_restrict hv hm, b.form_eq hv hm⟩

theorem Fibre.realizes (h : S.KahlerPotentials) :
    Realizes E S.frames (π := S.π) (s := s) (Homeomorph.refl (S.fibre s)) (induced h s) :=
  (Semipositive.background h).realizes h

variable [MeasurableSpace X] [BorelSpace X]

/-- Both inequalities, with the Laplacian defined by holomorphic parameters. -/
theorem small_eigenvalues_snc (S : Family E X I (n + 1)) (hn : 0 < n)
    (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      let lam := frequency E n S.π S.frames s
      lam 0 = 0 ∧ Monotone lam ∧
      (∀ k, ∃ u, Wave E n S.π S.frames s (lam k) u) ∧
      ∀ k : ℕ, 0 < k →
        c / |Real.log ‖s‖| ≤ lam k ∧ (k < Nat.card I → lam k ≤ C / |Real.log ‖s‖|) := by
  obtain ⟨c, C, δ, hc, hC, hδ, hb⟩ := bounds_snc hn h hne
  refine ⟨c, C, δ, hc, hC, hδ, ?_⟩
  intro s hs hs'
  obtain ⟨ht, h₁⟩ := hb s hs hs'
  have H := Fibre.realizes (s := s) h
  obtain ⟨hz, _, hm, _, he⟩ := H.spectrum hn
  refine ⟨hz, hm, he, fun k hk => ?_⟩
  rw [H.frequency_eq hn]
  exact h₁ k hk

theorem small_eigenvalues_semistable (b : Semipositive S) (hn : 0 < n)
    (h : S.KahlerPotentials) (hb : 0 < b.count) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      let lam := frequency E n S.π b.frames s
      lam 0 = 0 ∧ Monotone lam ∧
      (∀ k, ∃ u, Wave E n S.π b.frames s (lam k) u) ∧
      ∀ k : ℕ, 0 < k →
        c / |Real.log ‖s‖| ≤ lam k ∧ (k < b.count → lam k ≤ C / |Real.log ‖s‖|) := by
  obtain ⟨c, C, δ, hc, hC, hδ, hl⟩ := bounds_semistable b h hb hn
  refine ⟨c, C, δ, hc, hC, hδ, ?_⟩
  intro s hs hs'
  obtain ⟨ht, h₁⟩ := hl s hs hs'
  have H := b.realizes (s := s) h
  obtain ⟨hz, _, hm, _, he⟩ := H.spectrum hn
  refine ⟨hz, hm, he, fun k hk => ?_⟩
  rw [H.frequency_eq hn]
  exact h₁ k hk

end SmallEigenvalues
