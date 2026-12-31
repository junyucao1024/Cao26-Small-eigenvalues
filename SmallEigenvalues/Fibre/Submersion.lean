module

public import SmallEigenvalues.Fibre.Box
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Holomorphic submersion charts from a surjective differential

Complete the differential of the projection by a linear projection
onto its kernel, then apply the analytic inverse function theorem.
The restriction step is shared with the charts at generic points of
the nonreduced central fibre.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {x : X} {n : ℕ}

private theorem submersion_chart [FiniteDimensional ℂ E] {f : E → ℂ} {z : E}
    (hdim : Module.finrank ℂ E = n + 1)
    (hf : AnalyticAt ℂ f z) (hs : Function.Surjective (fderiv ℂ f z)) :
    ∃ e : OpenPartialHomeomorph E (ℂ × Space n), z ∈ e.source ∧
      AnalyticAt ℂ (e : E → ℂ × Space n) z ∧
      AnalyticAt ℂ (e.symm : ℂ × Space n → E) (e z) ∧ ∀ u, (e u).1 = f u := by
  let := FiniteDimensional.completeSpace ℂ E
  let L := fderiv ℂ f z
  have ht : L.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hdim' : Module.finrank ℂ L.ker = n := by
    have hr := L.toLinearMap.finrank_range_add_finrank_ker
    rw [show L.toLinearMap.range = ⊤ from ht, finrank_top, Module.finrank_self, hdim] at hr
    exact Nat.add_left_cancel (hr.trans (Nat.add_comm _ _))
  obtain ⟨P, hP⟩ := L.ker_closedComplemented_of_finiteDimensional_range
  let T := L.equivProdOfSurjectiveOfIsCompl P ht (LinearMap.range_eq_of_proj hP)
    (LinearMap.isCompl_of_proj hP)
  let U : L.ker ≃L[ℂ] Space n := ContinuousLinearEquiv.ofFinrankEq (by simp [hdim', Space])
  let V := T.trans ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr U)
  let B := U.toContinuousLinearMap.comp P
  let g := fun y => (f y, B y)
  have hd : HasStrictFDerivAt g V.toContinuousLinearMap z :=
    hf.hasStrictFDerivAt.prodMk B.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph g
  have he : z ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have ha : AnalyticAt ℂ g z := hf.prod (B.analyticAt z)
  exact ⟨e, he, ha, e.analyticAt_symm' he ha hd.hasFDerivAt.fderiv, fun _ => rfl⟩

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem Central.chart_analytic (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω π x) :
    AnalyticAt ℂ (π ∘ (chartAt E x).symm) (chartAt E x x) := by
  let c := chartAt E x
  have hm : x ∈ c.source := mem_chart_source _ _
  have ha : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hm))
  exact (h.comp_of_eq ha (c.left_inv hm)).contDiffAt.analyticAt

theorem Box.of_chart [CompleteSpace E] {x₀ : X} {e : OpenPartialHomeomorph E (ℂ × Space n)}
    {P : X → Prop} (hx : x ∈ (chartAt E x₀).source) (he : chartAt E x₀ x ∈ e.source)
    (hfor : AnalyticAt ℂ (e : E → ℂ × Space n) (chartAt E x₀ x))
    (hback : AnalyticAt ℂ (e.symm : ℂ × Space n → E) (e (chartAt E x₀ x)))
    (hp : ∀ᶠ p in 𝓝 x, (e (chartAt E x₀ p)).1 = π p ∧ P p) :
    ∃ B : Box E π n, x ∈ B.chart.source ∧ ∀ p ∈ B.chart.source, P p := by
  let c := chartAt E x₀
  let d := c.trans e
  have hnh : ∀ᶠ p in 𝓝 x, AnalyticAt ℂ (e : E → ℂ × Space n) (c p) ∧
      AnalyticAt ℂ (e.symm : ℂ × Space n → E) (e (c p)) ∧ (e (c p)).1 = π p ∧ P p :=
    ((c.continuousAt hx).eventually hfor.eventually_analyticAt).and
      ((((hfor.continuousAt.comp (c.continuousAt hx))).eventually
        hback.eventually_analyticAt).and hp)
  obtain ⟨V, hv', ho, hvx⟩ := eventually_nhds_iff.mp hnh
  let d' := d.restrOpen V ho
  have hd' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ × Space n) ω d' d'.source := by
    intro y hy
    have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c y :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy.1.1)
    exact (((hv' _ hy.2).1.contDiffAt.contMDiffAt).comp y hh).contMDiffWithinAt
  have hi : ContMDiffOn 𝓘(ℂ, ℂ × Space n) 𝓘(ℂ, E) ω d'.symm d'.target := by
    intro z h
    have h' := d'.map_target h
    have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (e.symm z) :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds h.1.2)
    have he := (hv' _ h'.2).2.1
    change AnalyticAt ℂ (e.symm : ℂ × Space n → E) (d' (d'.symm z)) at he
    rw [d'.right_inv h] at he
    exact (hh.comp z he.contDiffAt.contMDiffAt).contMDiffWithinAt
  exact ⟨⟨d', hd', hi, fun y hy => (hv' y hy.2).2.2.1⟩, ⟨⟨hx, he⟩, hvx⟩,
    fun y hy => (hv' y hy.2).2.2.2⟩

theorem Box.of_surjective (L : E ≃L[ℂ] (Fin (n + 1) → ℂ))
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω π x)
    (hs : Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x)) :
    ∃ B : Box E π n, x ∈ B.chart.source := by
  let := L.symm.toLinearEquiv.finiteDimensional
  let := FiniteDimensional.completeSpace ℂ E
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hr : TauCeti.IsRegularPoint 𝓘(ℂ, E) 𝓘(ℂ) π x := TauCeti.isRegularPoint_iff.mpr hs
  have hd : Function.Surjective (fderiv ℂ (π ∘ c.symm) (c x)) :=
    hr.surjective_fderiv_comp_extChartAt_symm
  obtain ⟨e, he, hfor, hback, hfst⟩ := submersion_chart (n := n)
    (by rw [L.toLinearEquiv.finrank_eq]; simp) (Central.chart_analytic hf) hd
  obtain ⟨B, hB, _⟩ := Box.of_chart (π := π) (P := fun _ => True) hx he hfor hback
    (eventually_of_mem (c.open_source.mem_nhds hx) fun y hy =>
      ⟨(hfst _).trans (congrArg π (c.left_inv hy)), trivial⟩)
  exact ⟨B, hB⟩

end SmallEigenvalues
