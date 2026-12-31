module

public import SmallEigenvalues.Sheets.Directions
public import SmallEigenvalues.Sheets.Eligible

/-!
# A finite family of product charts detecting ordinary points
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

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem aligned (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (x : X) {v : E} (hv : v ≠ 0) :
    ∃ C : Axis E X n, (0 : Space n × ℂ) ∈ C.chart.source ∧ C.chart 0 = x ∧
      (∀ t : ℂ, C.chart (0, t) = (chartAt E x).symm (t • v + chartAt E x x)) ∧
      ∀ y ∈ (chartAt E x).source, y ∈ C.chart.target ∧
        ∀ g : X → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g y →
          C.slope g (C.chart.symm y) =
            fderiv ℂ (g ∘ (chartAt E x).symm) (chartAt E x y) v := by
  let := L.symm.toLinearEquiv.finiteDimensional
  let B : (Space n × ℂ) ≃L[ℂ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [L.toLinearEquiv.finrank_eq]; simp [Space])
  obtain ⟨R, hR⟩ : ∃ R : E ≃L[ℂ] E, R (B (0, 1)) = v :=
    SeparatingDual.exists_continuousLinearEquiv_apply_eq (by simp) hv
  let T := B.trans R
  let c := chartAt E x
  let H := T.toHomeomorph.trans (Homeomorph.addRight (c x))
  have hH : ContDiff ℂ ω H := T.contDiff.add contDiff_const
  have hi : ContDiff ℂ ω H.symm := T.symm.contDiff.comp (contDiff_id.add contDiff_const)
  let e := H.toOpenPartialHomeomorph.trans c.symm
  let C : Axis E X n := {
    chart := e
    forward := by
      intro y hy
      have ha : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (H y) :=
        contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hy.2)
      exact (ha.comp y hH.contDiffAt.contMDiffAt).contMDiffWithinAt
    backward := by
      intro y hy
      have ha : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c y :=
        contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy.1)
      exact (hi.contDiffAt.contMDiffAt.comp y ha).contMDiffWithinAt }
  have h0 : H 0 = c x := show T 0 + c x = _ by rw [map_zero, zero_add]
  have hx : x ∈ c.source := mem_chart_source _ _
  have hline (z : ℂ) : T (0, z) = z • v := by
    rw [show ((0, z) : Space n × ℂ) = z • (0, 1) by simp [Prod.smul_mk], map_smul,
      show T (0, 1) = v from hR]
  refine ⟨C, ⟨trivial, show H 0 ∈ c.target by rw [h0]; exact c.map_source hx⟩,
    show c.symm (H 0) = x by rw [h0, c.left_inv hx],
    fun t => congrArg c.symm (congrArg (· + c x) (hline t)), ?_⟩
  intro y hy
  refine ⟨⟨hy, trivial⟩, fun g hg => ?_⟩
  let p := H.symm (c y)
  let γ := fun w : ℂ => H (p.1, w)
  have hγ : γ p.2 = c y := H.apply_symm_apply _
  have hd : HasDerivAt γ v p.2 := by
    have he : γ = fun w : ℂ => T (p.1, 0) + w • v + c x := by
      funext w
      change T (p.1, w) + c x = _
      rw [show (p.1, w) = (p.1, (0 : ℂ)) + (0, w) by simp, map_add, hline]
    rw [he]
    simpa only [one_smul] using ((((hasDerivAt_id' p.2).smul_const v).const_add
      (T (p.1, 0))).add_const (c x))
  have hci : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (c y) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have ha := (hg.comp_of_eq hci (c.left_inv hy)).contDiffAt.analyticAt
  have hd' : DifferentiableAt ℂ (g ∘ c.symm) (γ p.2) := by rw [hγ]; exact ha.differentiableAt
  have he := (hd'.hasFDerivAt.comp_hasDerivAt _ hd).deriv
  rw [hγ] at he
  simp only [slope, vertical, iteratedDeriv_one]
  exact he

/-- A centre with a nonzero vertical germ. -/
@[expose] def Based (C : Axis E X n) (π : X → ℂ) (x : X) :=
  0 ∈ C.chart.source ∧ C.chart 0 = x ∧ ¬∀ᶠ t in 𝓝 (0 : ℂ), π (C.chart (0, t)) = 0

theorem atlas (L : E ≃L[ℂ] (Fin (n+1) → ℂ))
    (hp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω π x) (hx : π x = 0)
    (hn : ¬∀ᶠ y in 𝓝 x, π y = 0) :
    ∃ S : Set (Axis E X n), S.Finite ∧ (∀ C ∈ S, C.Based π x) ∧
      ∀ᶠ y in 𝓝 x, ∀ d g, RootAt E π n y d g → ∃ C ∈ S, C.Eligible π d (C.chart.symm y) := by
  let := L.symm.toLinearEquiv.finiteDimensional
  let c := chartAt E x
  have hc : x ∈ c.source := mem_chart_source _ _
  have ha := chart_analytic hp
  have hz : (π ∘ c.symm) (c x) = 0 := by rw [Function.comp_apply, c.left_inv hc, hx]
  have h₁ : ¬∀ᶠ y in 𝓝 (c x), (π ∘ c.symm) y = 0 := by
    intro he
    apply hn
    filter_upwards [c.open_source.eventually_mem hc, (c.continuousAt hc).eventually he] with y hy he'
    simpa only [Function.comp_apply, c.left_inv hy] using he'
  obtain ⟨V, hv, hv'⟩ := directions ha hz h₁
  choose C hC hc₀ hc' hC' using fun v : V => aligned L x (hv v v.property).1
  refine ⟨Set.range C, finite_range _, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨hC v, hc₀ v, fun h => (hv v v.property).2 ?_⟩
    filter_upwards [h] with t ht
    rw [hc' v] at ht
    exact ht
  filter_upwards [c.open_source.eventually_mem hc] with y hy d g hg
  obtain ⟨v, hv, hne⟩ := hv' _ (root_derivative hy hg)
  let w : V := ⟨v, hv⟩
  obtain ⟨ht, hh⟩ := hC' w y hy
  have hh' := (C w).chart.map_target ht
  have hr : RootAt E π n ((C w).chart ((C w).chart.symm y)) d g := by
    rwa [(C w).chart.right_inv ht]
  refine ⟨C w, mem_range_self _, hh', ?_, g, hr⟩
  rw [(C w).top hh' hr, hh _ hg.holomorphic]
  exact mul_ne_zero (by positivity) (pow_ne_zero _ hne)

end Axis
end SmallEigenvalues
