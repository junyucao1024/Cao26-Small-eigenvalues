module

public import SmallEigenvalues.Sheets.Atlas
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A locally thin piece of a proper analytic zero set

We only need a neighbourhood of one point in a prescribed nonempty
subset. Minimize the transverse order on that subset. The implicit
function theorem then contains it locally in an analytic graph.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {n d : ℕ}

theorem graph_piece {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {F : A × ℂ → ℂ} {S : Set (A × ℂ)} {x : A} {b : ℂ} (hx : (x, b) ∈ S)
    (ha : AnalyticAt ℂ F (x, b)) (hz : ∀ p ∈ S, F p = 0)
    (hn : ¬∀ᶠ t in 𝓝 b, F (x, t) = 0) :
    ∃ (y : A) (v : ℂ) (u : A → ℂ) (d : ℕ), (y, v) ∈ S ∧ AnalyticAt ℂ F (y, v) ∧
      AnalyticAt ℂ u y ∧ u y = v ∧ 0 < d ∧ vertical d F (y, v) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (y, v), p ∈ S → u p.1 = p.2 ∧ ∀ j < d, vertical j F p = 0 := by
  classical
  let Q (j : ℕ) := ∃ p ∈ S, AnalyticAt ℂ F p ∧ vertical j F p ≠ 0
  obtain ⟨k, hk⟩ := exists_vertical ha hn
  have he : ∃ j, Q j := ⟨k, _, hx, ha, hk⟩
  obtain ⟨⟨y, v⟩, hy, hf, hd⟩ := Nat.find_spec he
  have hlow (p) (hp : p ∈ S) (hf' : AnalyticAt ℂ F p) (j) (hj : j < Nat.find he) :
      vertical j F p = 0 :=
    by_contra fun hn' => Nat.find_min he hj ⟨p, hp, hf', hn'⟩
  generalize hN : Nat.find he = N at hd hlow
  cases N with
  | zero => exact (hd (vertical_zero.trans (hz _ hy))).elim
  | succ d =>
    obtain ⟨u, hu, hu₀, _, hh⟩ := UniformSkoda.Reduction.holomorphic_implicit
      (analytic_vertical d hf) (hlow _ hy hf d (Nat.lt_succ_self _)) (hasDerivAt_vertical hf d) hd
    refine ⟨y, v, u, d+1, hy, hf, hu, hu₀, Nat.succ_pos _, hd, ?_⟩
    filter_upwards [hh, hf.eventually_analyticAt] with p hp hp' hs
    exact ⟨hp.mp (hlow p hs hp' d (Nat.lt_succ_self _)), hlow p hs hp'⟩

theorem thin_zero (hn : 0 < n) {f : Space n → ℂ} {S : Set (Space n)} {x : Space n}
    (hx : x ∈ S) (ha : AnalyticAt ℂ f x) (hz : ∀ p ∈ S, f p = 0)
    (hg : ¬∀ᶠ y in 𝓝 x, f y = 0) :
    ∃ y ∈ S, ∃ U ∈ 𝓝 y, dimH (S ∩ U) < ((2 * n : ℕ) : ℝ≥0∞) := by
  obtain ⟨v, hv, hv'⟩ := nonzero_line ha (hz _ hx) hg
  let A := Space (n-1)
  let B : (A × ℂ) ≃L[ℂ] Space n := ContinuousLinearEquiv.ofFinrankEq (by
    simp only [A, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      Nat.sub_add_cancel hn])
  obtain ⟨R, hR⟩ : ∃ R : Space n ≃L[ℂ] Space n, R (B (0, 1)) = v :=
    SeparatingDual.exists_continuousLinearEquiv_apply_eq (by simp) hv
  let T := B.trans R
  let H := T.toHomeomorph.trans (Homeomorph.addRight x)
  have h0 : H (0, 0) = x := show T 0 + x = _ by rw [map_zero, zero_add]
  have hH : ContDiff ℂ ω H := T.contDiff.add contDiff_const
  have hl (z : ℂ) : H (0, z) = z • v + x := by
    change T (0, z) + x = _
    rw [show ((0, z) : A × ℂ) = z • (0, 1) by simp [Prod.smul_mk], map_smul,
      show T (0, 1) = v from hR]
  have hF := ha.comp_of_eq hH.contDiffAt.analyticAt h0
  have hn' : ¬∀ᶠ t in 𝓝 (0 : ℂ), (f ∘ H) (0, t) = 0 := by
    simpa only [Function.comp_apply, hl] using hv'
  obtain ⟨y, b, u, _, hy, _, hu, _, _, _, hh⟩ := graph_piece (S := H ⁻¹' S)
    (show (0, 0) ∈ H ⁻¹' S by rw [mem_preimage, h0]; exact hx) hF (fun _ h => hz _ h) hn'
  let G := fun z => H (z, u z)
  have hG : AnalyticAt ℂ G y := hH.contDiffAt.analyticAt.comp (f := fun z => (z, u z))
    (analyticAt_id.prod hu)
  let W := {z | AnalyticAt ℂ G z}
  have hw : W ∈ 𝓝 y := hG.eventually_analyticAt
  have he : ∀ᶠ p in 𝓝 (H (y, b)), p ∈ S → p ∈ G '' W := by
    have ht : Tendsto H.symm (𝓝 (H (y, b))) (𝓝 (y, b)) := by
      simpa only [H.symm_apply_apply] using (H.symm.continuous.continuousAt (x := H (y,b))).tendsto
    filter_upwards [ht.eventually hh, ht.fst_nhds hw] with p hp hp' hs
    have h₁ := (hp (show H.symm p ∈ H ⁻¹' S by rwa [mem_preimage, H.apply_symm_apply])).1
    exact ⟨(H.symm p).1, hp', show H ((H.symm p).1, u (H.symm p).1) = p by
      rw [h₁, Prod.eta, H.apply_symm_apply]⟩
  refine ⟨H (y, b), hy, {p | p ∈ S → p ∈ G '' W}, he, ?_⟩
  have hd : DifferentiableOn ℂ G W := fun _ h => (show AnalyticAt ℂ G _ from h).differentiableAt.differentiableWithinAt
  have hle : dimH (G '' W) ≤ dimH (univ : Set A) :=
    hd.dimH_image_le.trans (dimH_mono (subset_univ _))
  refine lt_of_le_of_lt (dimH_mono ?_) (hle.trans_lt ?_)
  · exact fun _ h => h.2 h.1
  rw [Real.dimH_univ_eq_finrank, ← Module.finrank_mul_finrank ℝ ℂ,
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  exact Nat.cast_lt.mpr (by omega)

end SmallEigenvalues.Gap
