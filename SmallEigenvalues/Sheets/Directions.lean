module

public import SmallEigenvalues.Sheets.Coordinates
public import SmallEigenvalues.Analytic.Equations

/-!
# Finitely many transverse directions

A nonvanishing analytic germ admits lines on which its restriction
is still nonzero and which avoid any prescribed hyperplane. It suffices
to retain a finite spanning subset of these directions.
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

namespace Axis

variable {f : E → ℂ} {a v : E}

theorem directions [FiniteDimensional ℂ E] (ha : AnalyticAt ℂ f a) (hz : f a = 0)
    (hn : ¬∀ᶠ y in 𝓝 a, f y = 0) :
    ∃ V : Finset E, (∀ v ∈ V, v ≠ 0 ∧ ¬∀ᶠ t in 𝓝 (0 : ℂ), f (t • v + a) = 0) ∧
      ∀ L : E →L[ℂ] ℂ, L ≠ 0 → ∃ v ∈ V, L v ≠ 0 := by
  let S := {v : E | v ≠ 0 ∧ ¬∀ᶠ t in 𝓝 (0 : ℂ), f (t • v + a) = 0}
  obtain ⟨V, hv, _, he, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ S
  refine ⟨V, fun _ h => hv h, fun L hl => ?_⟩
  let g := fun y => L (y - a)
  have hg : AnalyticAt ℂ g a := (L.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hp : ¬∀ᶠ y in 𝓝 a, f y * g y = 0 := by
    intro hh
    obtain ⟨y, hy, hy', hh'⟩ := ((not_eventually.mp hn).and_eventually
      (ha.eventually_analyticAt.and hh.eventually_nhds)).exists
    have h₁ : g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hy'.continuousAt.eventually_ne hy, hh'] with p h h'
      exact (mul_eq_zero.mp h').resolve_left h
    have hd : HasFDerivAt g L y := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq, g] using L.hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℂ) y).sub_const a)
    exact hl (hd.fderiv.symm.trans (h₁.fderiv_eq.trans (fderiv_const_apply _)))
  obtain ⟨w, hw, hw'⟩ := nonzero_line (ha.fun_mul hg) (by rw [hz, zero_mul]) hp
  have hs : w ∈ S := ⟨hw, fun h => hw' (h.mono fun _ h => by rw [h, zero_mul])⟩
  by_contra! h
  have hk : Submodule.span ℂ (V : Set E) ≤ L.ker :=
    Submodule.span_le.mpr (fun v hv => h v hv)
  rw [he] at hk
  have hw₀ : L w = 0 := hk (Submodule.subset_span hs)
  exact hw' (Eventually.of_forall fun z => by simp only [g, add_sub_cancel_right, map_smul,
    hw₀, smul_zero, mul_zero])

variable [IsManifold 𝓘(ℂ, E) ω X] {y : X}

theorem root_derivative (hy : y ∈ (chartAt E x).source) (hr : RootAt E π n y d g) :
    fderiv ℂ (g ∘ (chartAt E x).symm) (chartAt E x y) ≠ 0 := by
  let c := chartAt E x
  obtain ⟨γ, hγ, ha, he, _⟩ := hr.transverse
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c y :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have hf := (hr.holomorphic.comp_of_eq hi (c.left_inv hy)).contDiffAt.analyticAt
  have ht : (g ∘ c.symm) ∘ (c ∘ γ) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [he, ha.continuousAt.eventually (c.open_source.eventually_mem
      (show γ 0 ∈ c.source by rwa [hγ]))] with z hz hz'
    simp only [Function.comp_apply, c.left_inv hz', hz, id_eq]
  have hh := ht.fderiv_eq (𝕜 := ℂ)
  have hcg := (hc.comp_of_eq ha hγ).contDiffAt.analyticAt
  rw [fderiv_comp _ (by simpa only [Function.comp_apply, hγ] using hf.differentiableAt)
    hcg.differentiableAt, Function.comp_apply, hγ] at hh
  intro h
  rw [show fderiv ℂ (g ∘ c.symm) (c y) = 0 from h, ContinuousLinearMap.zero_comp,
    fderiv_id] at hh
  exact zero_ne_one (congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) hh)

end Axis
end SmallEigenvalues
