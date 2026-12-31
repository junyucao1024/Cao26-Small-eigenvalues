module

public import SmallEigenvalues.Central.Chart
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-!
# Generic power coordinates for a nonzero holomorphic germ

Select a line on which the germ is nonzero and make this line the
last axis. No hypothesis on the tangent cone at the given point is used.
-/

public section
noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace SmallEigenvalues.Central

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {x : E} {f : E → ℂ}

theorem nonzero_line (ha : AnalyticAt ℂ f x) (hz : f x = 0)
    (hn : ¬∀ᶠ p in 𝓝 x, f p = 0) :
    ∃ v : E, v ≠ 0 ∧ ¬∀ᶠ z in 𝓝 (0 : ℂ), f (z • v + x) = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  have hy : ∃ y ∈ ball x (r/2), f y ≠ 0 := by
    by_contra! he
    exact hn (eventually_of_mem (ball_mem_nhds x (half_pos hr)) he)
  obtain ⟨y, hy, hfy⟩ := hy
  let v := y - x
  have hv : ‖v‖ < r/2 := by simpa only [v, mem_ball, dist_eq_norm] using hy
  refine ⟨v, sub_ne_zero.mpr (fun e => hfy (e ▸ hz)), ?_⟩
  intro he
  have hl : AnalyticOnNhd ℂ (fun z : ℂ => f (z • v + x)) (ball 0 2) := by
    intro z hz'
    have hzn : ‖z‖ < 2 := by simpa using hz'
    have hd : dist (z • v + x) x < r := by
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul]
      exact (mul_le_mul_of_nonneg_right hzn.le (norm_nonneg v)).trans_lt (by linarith)
    exact (h hd).comp (f := fun z : ℂ => z • v + x)
      ((analyticAt_id.smul analyticAt_const).add analyticAt_const)
  have h1 := hl.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball
    (mem_ball_self (by norm_num)) he (show (1 : ℂ) ∈ ball 0 2 by simp)
  exact hfy (by simpa [v] using h1)

/-- An analytic germ on a space of dimension n+1 admits ordinary
power charts at a dense set of points of its reduced zero set. -/
theorem generic_chart [CompleteSpace A] (L : A ≃L[ℂ] (Fin n → ℂ))
    (B : (A × ℂ) ≃L[ℂ] E) (ha : AnalyticAt ℂ f x) (hz : f x = 0)
    (hn : ¬∀ᶠ p in 𝓝 x, f p = 0) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ (y : E) (m : ℕ) (e : OpenPartialHomeomorph E (ℂ × A)),
      y ∈ U ∧ f y = 0 ∧ 0 < m ∧ y ∈ e.source ∧ (e y).1 = 0 ∧
      AnalyticAt ℂ (e : E → ℂ × A) y ∧ AnalyticAt ℂ (e.symm : ℂ × A → E) (e y) ∧
      ∀ᶠ p in 𝓝 y, f p = (e p).1 ^ m := by
  obtain ⟨v, hv, hfv⟩ := nonzero_line ha hz hn
  obtain ⟨R, hR⟩ : ∃ R : E ≃L[ℂ] E, R (B (0, 1)) = v :=
    SeparatingDual.exists_continuousLinearEquiv_apply_eq (by simp) hv
  let T := B.trans R
  let H := T.toHomeomorph.trans (Homeomorph.addRight x)
  have h0 : H (0, 0) = x := show T 0 + x = x by rw [map_zero, zero_add]
  have hH : ContDiff ℂ ω H := T.contDiff.add contDiff_const
  have hi : ContDiff ℂ ω H.symm := T.symm.contDiff.comp (contDiff_id.add contDiff_const)
  have hline (z : ℂ) : H (0, z) = z • v + x := by
    change T (0, z) + x = _
    rw [show ((0, z) : A × ℂ) = z • (0, 1) by simp [Prod.smul_mk], map_smul]
    rw [show T (0, 1) = v from hR]
  let F := f ∘ H
  have hF : AnalyticAt ℂ F (0, 0) := ha.comp_of_eq hH.contDiffAt.analyticAt h0
  have hF0 : F (0, 0) = 0 := by simp only [F, Function.comp_apply, h0, hz]
  have hFn : ¬∀ᶠ z in 𝓝 (0 : ℂ), F (0, z) = 0 := by
    simpa only [F, Function.comp_apply, hline] using hfv
  have hV : H ⁻¹' U ∈ 𝓝 (0, 0) := H.continuous.continuousAt.preimage_mem_nhds (h0.symm ▸ hU)
  obtain ⟨a, b, g, hy, h, he, _, hg, hg0, hfg⟩ := generic_graph hF hF0 hFn hV
  obtain ⟨m, e, hm, hp, he0, ha', hb', hform⟩ :=
    chart_of_graph L h he hg hg0 (hfg.mono fun _ h => h.mp)
  let J := ContinuousLinearEquiv.prodComm ℂ A ℂ
  let c := (H.symm.toOpenPartialHomeomorph.trans e).trans J.toHomeomorph.toOpenPartialHomeomorph
  have hc : c (H (a, b)) = (0, a) := by
    change J (e (H.symm (H (a, b)))) = _
    rw [H.symm_apply_apply, he0]; rfl
  refine ⟨H (a,b), m, c, hy, he, hm, ⟨⟨trivial, ?_⟩, trivial⟩, by rw [hc], ?_, ?_, ?_⟩
  · exact (show H.symm (H (a,b)) ∈ e.source by simpa using hp)
  · exact (J.analyticAt _).comp (ha'.comp_of_eq hi.contDiffAt.analyticAt (H.symm_apply_apply _))
  · rw [hc]
    exact hH.contDiffAt.analyticAt.comp (hb'.comp_of_eq (J.symm.analyticAt (0, a)) rfl)
  · have ht : Tendsto H.symm (𝓝 (H (a,b))) (𝓝 (a,b)) := by
      simpa using H.symm.continuous.continuousAt (x := H (a,b)) |>.tendsto
    filter_upwards [ht.eventually hform] with p h'
    change f (H (H.symm p)) = _ at h'
    rw [H.apply_symm_apply] at h'
    exact h'

end SmallEigenvalues.Central
