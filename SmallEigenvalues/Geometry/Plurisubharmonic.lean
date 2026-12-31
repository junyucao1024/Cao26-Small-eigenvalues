module

public import SmallEigenvalues.Geometry.Energy
public import UniformSkoda.Local
import PshLines.SmoothPlurisubharmonic

/-!
# Correcting potentials in holomorphic parameters

The coordinate formula for a strict potential gives a positive complex
Hessian after adding the local background. It yields the disc definition
of plurisubharmonicity on open parameter domains.
-/

public section
noncomputable section

open Set Filter ContinuousAlternatingMap MeasureTheory
open UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal ComplexOrder

namespace SmallEigenvalues

open Fibre

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {n : ℕ}
    {q : Space n → level π s} {z : Space n}
    [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {F : Set (Frame X)} {g : KahlerForm n M} {e : M ≃ₜ level π s}
    {V : Frame X} {U K : Set (Space n)}

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

open PshLines UniformSkoda.TestFunction

theorem psh_local {f : Space n → ℝ} (ho : IsOpen U)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (hl : ∀ z ∈ U, ∀ v, 0 ≤ levi f z v) :
    PlurisubharmonicOn (fun z => (f z : EReal)) U := by
  intro z hz
  obtain ⟨g, hg, he⟩ := extend_smooth_germ
    ((ho.eventually_mem hz).mono fun w hw => (hs w hw).contMDiffAt)
  have hg' : ContDiff ℝ 2 g := (contMDiff_iff_contDiff.mp hg).of_le (by simp)
  obtain ⟨W, hw, hw', hzw⟩ := mem_nhds_iff.mp he
  have hle (w : Space n) (hy : w ∈ W ∩ U) (v : Space n) : 0 ≤ leviForm g w v := by
    have he' : g =ᶠ[𝓝 w] f := (hw'.eventually_mem hy.1).mono hw
    have h : 0 ≤ levi g w v := by rw [levi_congr he']; exact hl w hy.2 v
    simp only [leviForm, realHessian_eq_fderiv]
    exact div_nonneg h (by norm_num)
  apply (show PlurisubharmonicAt (fun w => (g w : EReal)) z from
    ⟨W ∩ U, hw'.inter ho, ⟨hzw, hz⟩, discPshOn_of_levi_nonneg hg' hle⟩).congr
  filter_upwards [he] with w hw
  rw [hw]

namespace Realizes

variable (H : Realizes E F e g) {ψ : M → ℝ}

include H

theorem corrected_positive (hq : Param E q z) (hv : V ∈ F) (hm : (q z).val ∈ V.domain)
    (hψ : g.IsPotential ψ) :
    let f := (V.pot ∘ Subtype.val ∘ q) + (ψ ∘ e.symm ∘ q)
    ContDiffAt ℝ ∞ f z ∧ (ddbar f z).IsPositive := by
  obtain ⟨hf, he⟩ := H.pull_potential hq hv hm
  have hu := H.smooth_pull hq (hψ.1 _)
  obtain ⟨L, hL⟩ := H.exists_equiv hq
  refine ⟨hf.add hu, ?_⟩
  rw [ddbar_add (hf.of_le (by simp)) (hu.of_le (by simp)), he, H.pull hq (hψ.1 _),
    ← hL, ← ContinuousAlternatingMap.compContinuousLinearMap_add]
  exact (hψ.2 _).compContinuousLinearMap L

theorem corrected_psh (ho : IsOpen U) (hq : ∀ z ∈ U, Param E q z)
    (hv : V ∈ F) (hm : ∀ z ∈ U, (q z).val ∈ V.domain) (hψ : g.IsPotential ψ) :
    PlurisubharmonicOn
      (fun z => (ψ (e.symm (q z)) : EReal) + (V.pot (q z).val : EReal)) U := by
  let f := (V.pot ∘ Subtype.val ∘ q) + (ψ ∘ e.symm ∘ q)
  have h (z : Space n) (hz : z ∈ U) :
      ContDiffAt ℝ ∞ f z ∧ (ddbar f z).IsPositive :=
    H.corrected_positive (hq z hz) hv (hm z hz) hψ
  have he : (fun z => (ψ (e.symm (q z)) : EReal) + (V.pot (q z).val : EReal)) =
      fun z => (f z : EReal) := by
    funext z
    rw [add_comm, ← EReal.coe_add]; rfl
  rw [he]
  refine psh_local ho (fun _ hz => (h _ hz).1) fun z hz v => ?_
  have hh := (h z hz).2.isNonneg.2 v
  rw [ddbar_eval ((h z hz).1.of_le (by simp))] at hh
  linarith

end Realizes
end SmallEigenvalues
