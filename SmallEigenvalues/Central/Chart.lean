module

public import SmallEigenvalues.Central.Factor
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic

/-!
# Power coordinates at a generic point of a hypersurface
-/

public section
noncomputable section

open Set Filter
open scoped Topology

namespace SmallEigenvalues.Central

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {x : E} {n : ℕ} {b : ℂ}

private theorem shift_chart {g : E → ℂ} (hg : AnalyticAt ℂ g x) (he : g x = b) :
    ∃ c : OpenPartialHomeomorph (E × ℂ) (E × ℂ), (x, b) ∈ c.source ∧
      c (x, b) = (x, 0) ∧ AnalyticAt ℂ (c : E × ℂ → E × ℂ) (x, b) ∧
      AnalyticAt ℂ (c.symm : E × ℂ → E × ℂ) (x, 0) ∧
      ∀ p, c.symm p = (p.1, p.2 + g p.1) := by
  obtain ⟨U, hu, ho, hx⟩ := eventually_nhds_iff.mp hg.eventually_analyticAt
  have hs (p : E × ℂ) (hp : p.1 ∈ U) : ContinuousAt (fun q : E × ℂ => g q.1) p :=
    (hu _ hp).continuousAt.comp continuousAt_fst
  let c : OpenPartialHomeomorph (E × ℂ) (E × ℂ) := {
    toFun p := (p.1, p.2 - g p.1)
    invFun p := (p.1, p.2 + g p.1)
    source := Prod.fst ⁻¹' U
    target := Prod.fst ⁻¹' U
    map_source' := fun _ h => h
    map_target' := fun _ h => h
    left_inv' := fun _ _ => by simp
    right_inv' := fun _ _ => by simp
    open_source := ho.preimage continuous_fst
    open_target := ho.preimage continuous_fst
    continuousOn_toFun := fun p hp =>
      (continuousAt_fst.prodMk (continuousAt_snd.sub (hs p hp))).continuousWithinAt
    continuousOn_invFun := fun p hp =>
      (continuousAt_fst.prodMk (continuousAt_snd.add (hs p hp))).continuousWithinAt }
  refine ⟨c, hx, ?_, ?_, ?_, fun _ => rfl⟩
  · change (x, b - g x) = (x, 0)
    rw [he, sub_self]
  · exact analyticAt_fst.prod (analyticAt_snd.fun_sub (hg.comp analyticAt_fst))
  · exact analyticAt_fst.prod (analyticAt_snd.fun_add (hg.comp analyticAt_fst))

/-- Normal form at any point where the reduced zero set is a graph.
The unit is absorbed by an analytic change of the transverse coordinate. -/
theorem chart_of_graph [CompleteSpace E] (L : E ≃L[ℂ] (Fin n → ℂ))
    (ha : AnalyticAt ℂ F (x, b)) (hz : F (x, b) = 0)
    {g : E → ℂ} (hg : AnalyticAt ℂ g x) (he : g x = b)
    (hgraph : ∀ᶠ p in 𝓝 (x, b), F p = 0 → g p.1 = p.2) :
    ∃ (m : ℕ) (e : OpenPartialHomeomorph (E × ℂ) (E × ℂ)), 0 < m ∧
      (x, b) ∈ e.source ∧ e (x, b) = (x, 0) ∧
      AnalyticAt ℂ (e : E × ℂ → E × ℂ) (x, b) ∧
      AnalyticAt ℂ (e.symm : E × ℂ → E × ℂ) (x, 0) ∧
      ∀ᶠ p in 𝓝 (x, b), F p = (e p).2 ^ m := by
  obtain ⟨c, hc, hc0, hc', hi, hs⟩ := shift_chart hg he
  have hci : c.symm (x, 0) = (x, b) := by rw [← hc0, c.left_inv hc]
  let G := F ∘ c.symm
  have hG : AnalyticAt ℂ G (x, 0) := ha.comp_of_eq hi hci
  have hG0 : G (x, 0) = 0 := by rw [show G (x, 0) = F (c.symm (x, 0)) from rfl, hci, hz]
  have ht : Tendsto c.symm (𝓝 (x, (0 : ℂ))) (𝓝 (x, b)) := hci ▸ hi.continuousAt.tendsto
  have hGz : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), G p = 0 → p.2 = 0 := by
    filter_upwards [ht.eventually hgraph] with p hp h
    have := hp h
    rw [hs] at this
    simpa using this.symm
  have hn : analyticOrderAt (fun z => G (x, z)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    have h0 : ∀ᶠ z in 𝓝 (0 : ℂ), G (x, z) = 0 → z = 0 :=
      (continuousAt_const.prodMk continuousAt_id).eventually hGz
    obtain ⟨z, hn', he', hg'⟩ := (eventually_mem_nhdsWithin.and
      ((h0.and h).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)))).exists
    exact hn' (he' hg')
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
  have hm' : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero] at hm
    exact (analytic_slice hG).analyticOrderAt_eq_zero.mp hm.symm hG0
  obtain ⟨u, hu, hu0, hue⟩ := factor_power L hG hGz hm.symm
  obtain ⟨d, hd, hd0, hd', hj, _, hform⟩ :=
    UniformSkoda.Reduction.absorb_analytic_unit (P := fun _ => 1) (t := G) hm' hu hu0
      (by simpa only [mul_one] using hue)
  have hm0 : c (x, b) ∈ d.source := hc0.symm ▸ hd
  refine ⟨m, c.trans d, hm', ⟨hc, hm0⟩, ?_, hd'.comp_of_eq hc' hc0,
    hi.comp_of_eq (f := (d.symm : E × ℂ → E × ℂ)) hj (by simpa only [hd0] using d.left_inv hd), ?_⟩
  · change d (c (x, b)) = (x, 0)
    rw [hc0, hd0]
  · have hcd : Tendsto (d ∘ c) (𝓝 (x, b)) (𝓝 (x, 0)) := by
      have h := (hd'.comp_of_eq hc' hc0).continuousAt.tendsto
      simpa only [Function.comp_apply, hc0, hd0] using h
    filter_upwards [c.open_source.eventually_mem hc,
      hc'.continuousAt.eventually (d.open_source.eventually_mem hm0),
      hcd.eventually hform] with p hp hdp hf
    change F p = (d (c p)).2 ^ m
    simpa only [G, Function.comp_apply, d.left_inv hdp, c.left_inv hp, mul_one] using hf

end SmallEigenvalues.Central
