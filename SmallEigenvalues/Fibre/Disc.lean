module

public import SmallEigenvalues.Fibre.Induced
public import SmallEigenvalues.Lower.Eigenfunction
import PshLines.SmoothPlurisubharmonic

/-!
# Testing smooth potentials on holomorphic discs

A smooth positive potential for the induced Kähler form defines a
singular-test potential at logarithmic scale. The argument is local,
including at critical points of a disc parametrization.
-/

public section
noncomputable section

open Set Filter Metric ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction PshLines
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues.Fibre

/-- The Levi criterion for a function smooth on the open domain of
the disc, with a constant rescaling. -/
theorem submean_scaled {U : Set ℂ} {F : ℂ → ℝ} {c : ℝ} (ho : IsOpen U) (hc : 0 ≤ c)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ F z)
    (hl : ∀ z ∈ U, ∀ v, 0 ≤ levi F z v) :
    CircleSubmeanOn (fun z => ((c * F z : ℝ) : EReal)) U := by
  apply circleSubmeanOn_of_psh
  intro z hz
  obtain ⟨g, hg, he⟩ := extend_smooth_germ
    ((ho.eventually_mem hz).mono fun w hw => (hs w hw).contMDiffAt)
  have hg' : ContDiff ℝ 2 g := (contMDiff_iff_contDiff.mp hg).of_le (by simp)
  obtain ⟨W, hw, hw', hzw⟩ := _root_.mem_nhds_iff.mp he
  have hle (w : ℂ) (hy : w ∈ W ∩ U) (v : ℂ) : 0 ≤ leviForm (c • g) w v := by
    have he' : g =ᶠ[𝓝 w] F := (hw'.eventually_mem hy.1).mono hw
    rw [leviForm_smul hg'.contDiffAt]
    apply mul_nonneg hc
    simp only [leviForm, realHessian_eq_fderiv]
    exact div_nonneg ((levi_congr he' v).symm ▸ hl w hy.2 v : 0 ≤ levi g w v) (by norm_num)
  have hp := discPshOn_of_levi_nonneg (hg'.const_smul c) hle
  apply (show PlurisubharmonicAt (fun w => ((c • g) w : EReal)) z from
    ⟨W ∩ U, hw'.inter ho, ⟨hzw, hz⟩, hp⟩).congr
  filter_upwards [he] with w hw
  rw [Pi.smul_apply, smul_eq_mul, hw]

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    {V : Frame X} {t : ℂ} [Nearby S t] {z : ℂ} {f : ℂ → S.fibre t}

/-- The coordinates of an ambient holomorphic disc are holomorphic
as a map to the Euclidean model of the fibre. -/
theorem disc_in_chart (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ f) z) :
    ContDiffAt ℂ ∞ (ec (f z) ∘ f) z := by
  let P := patch (f z)
  obtain ⟨w, hw, he⟩ := mem_patch (f z)
  have hi := P.inverse w (ball_subset_closedBall hw)
  have hd : ContDiffAt ℂ ω (P.map.symm ∘ (Subtype.val ∘ f)) z :=
    (hi.comp_of_eq hf he.symm).contDiffAt
  exact ((cart n).symm.contDiff.contDiffAt.comp z
    (P.graphProjection.contDiff.contDiffAt.comp z hd)).of_le (by simp)

/-- Compute the Euclidean Levi form of the composite with a disc.
The tangent vector is allowed to vanish. -/
theorem disc_levi {F : S.fibre t → ℝ} (hF : Smooth n F)
    (hp : (mddbar n F (f z)).IsPositive)
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ f) z) :
    ContDiffAt ℝ ∞ (F ∘ f) z ∧ ∀ v, 0 ≤ levi (F ∘ f) z v := by
  let x := f z
  let a := ec x ∘ f
  let u := F ∘ (ec x).symm
  have hz : a z ∈ (ec x).target := mem_extChartAt_target x
  have hu : ContDiffAt ℝ ∞ u (a z) := by
    have hsym := (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, Space n)) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)
    exact ((hF _).comp _ hsym).contDiffAt
  have ha : ContDiffAt ℂ ∞ a z := disc_in_chart hf
  have hc : ContinuousAt f z := tendsto_subtype_rng.mpr hf.continuousAt
  have he : F ∘ f =ᶠ[𝓝 z] u ∘ a := by
    filter_upwards [hc.eventually ((isOpen_extChartAt_source x).eventually_mem
      (mem_extChartAt_source (I := 𝓘(ℝ, Space n)) x))] with w hw
    exact congrArg F ((ec x).left_inv hw).symm
  refine ⟨(hu.comp z (ha.restrict_scalars ℝ)).congr_of_eventuallyEq he, fun v => ?_⟩
  have h₂ := hu.of_le (m := 2) (by simp)
  rw [levi_congr he, levi_comp h₂ (ha.of_le (by simp))]
  have hp' : (ddbar u (a z)).IsNonneg := hp.isNonneg
  have hn := hp'.2 (fderiv ℂ a z v)
  rw [ddbar_eval h₂] at hn
  linarith

variable (h : S.KahlerPotentials) {ψ : S.fibre t → ℝ}

theorem corrected_disc (hψ : (induced h t).IsPotential ψ) (hv : V ∈ S.frames)
    (hm : (f z).val ∈ V.domain)
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω (Subtype.val ∘ f) z) :
    let u := fun w => V.pot (f w).val + ψ (f w)
    ContDiffAt ℝ ∞ u z ∧ ∀ v, 0 ≤ levi u z v := by
  obtain ⟨g, hg, he, he'⟩ := exists_local_potential h hv hm
  have hp : (mddbar n (g + ψ) (f z)).IsPositive := by
    rw [mddbar_add hg hψ.1, Pi.add_apply, ← he'.eq_of_nhds]
    exact hψ.2 (f z)
  have hg' : Smooth n g := hg
  obtain ⟨hs, hl⟩ := disc_levi (hg'.add hψ.1) hp hf
  have hc : ContinuousAt f z := tendsto_subtype_rng.mpr hf.continuousAt
  have heq : (fun w => V.pot (f w).val + ψ (f w)) =ᶠ[𝓝 z] (g + ψ) ∘ f := by
    filter_upwards [hc.eventually he] with w hw
    exact congrArg (· + ψ (f w)) hw.symm
  exact ⟨hs.congr_of_eventuallyEq heq, fun v => by rw [levi_congr heq]; exact hl v⟩

/-- All normalized smooth strict potentials give admissible singular
test functions after division by the logarithmic length. -/
theorem normalized (hL : 0 < logLength t) (hψ : (induced h t).IsPotential ψ)
    (h0 : ∀ x, ψ x ≤ 0) (hx : ∃ x, ψ x = 0) :
    S.FibreNormalized t (fun x => ((ψ x / logLength t : ℝ) : EReal)) := by
  refine ⟨(continuous_coe_real_ereal.comp (hψ.1.continuous.div_const _)).upperSemicontinuous,
    ?_, ?_⟩
  · apply IsGreatest.csSup_eq
    obtain ⟨x, hx⟩ := hx
    refine ⟨⟨x, by simp [hx]⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [← EReal.coe_zero]
    exact EReal.coe_le_coe_iff.mpr <| div_nonpos_of_nonpos_of_nonneg (h0 y) hL.le
  · intro V hv U ho f hf hm
    have hc := fun z hz => corrected_disc h hψ hv (hm hz) ((hf z hz).contMDiffAt (ho.mem_nhds hz))
    have hs := submean_scaled (F := fun z => V.pot (f z).val + ψ (f z))
      ho (inv_nonneg.mpr hL.le) (fun z hz => (hc z hz).1) fun z hz => (hc z hz).2
    apply hs.congr
    intro z _
    dsimp only
    rw [← EReal.coe_add, add_comm (V.pot _), ← add_div, div_eq_inv_mul]

end SmallEigenvalues.Fibre
