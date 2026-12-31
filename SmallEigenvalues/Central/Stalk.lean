module

public import TauCeti.Geometry.Manifold.RegularValue
public import SmallEigenvalues.Central.Saturation
public import Hironaka.Manifold.IdealSheaf.CosupportDeriv
import UniformSkoda.Reduction.Principal
import Hironaka.Manifold.Chart.Adapted
import Hironaka.Manifold.Chart.Order
public import Hironaka.Manifold.Germ.StalkMap
import Hironaka.Manifold.Germ.StalkNoetherian
import Hironaka.Manifold.BlowUp.Transform.TuningTransform
import Hironaka.Algebra.Local.CohenIso

/-!
# Order of a power of a transverse coordinate

In a chart the differential of a regular parameter is onto. A nonzero
partial derivative therefore witnesses order one in the analytic stalk.
The order of a power is computed in that regular local ring.
-/

public section
noncomputable section

open Set Filter Manifold TopologicalSpace IsManifold IsLocalRing TauCeti
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {n m : ℕ} {x : X} {U : Opens X} {g : X → ℂ}

private theorem nonzero_partial (L : E ≃L[ℂ] (Fin n → ℂ)) (T : E →L[ℂ] ℂ)
    (hs : Function.Surjective T) : ∃ i, T (L.symm (Pi.single i 1)) ≠ 0 := by
  by_contra! h
  have hz : T.toLinearMap.comp L.symm.toLinearEquiv.toLinearMap = 0 := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact h i
  obtain ⟨v, hv⟩ := hs 1
  have h0 : T (L.symm (L v)) = 0 :=
    congrArg (fun F : (Fin n → ℂ) →ₗ[ℂ] ℂ => F (L v)) hz
  rw [L.symm_apply_apply, hv] at h0
  exact one_ne_zero h0

/-- The link between the regular-point formulation and the analytic order. -/
theorem regular_order_one (L : E ≃L[ℂ] (Fin n → ℂ)) (hx : x ∈ U)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω g U) (h0 : g x = 0)
    (hr : IsRegularPoint 𝓘(ℂ, E) 𝓘(ℂ) g x) :
    ordElem ((structureSheaf ℂ E X).presheaf.germ U x hx (sectionOfContMDiffOn g U hg)) = 1 := by
  let c := chartAt E x
  have hc : c ∈ maximalAtlas 𝓘(ℂ, E) ω X := chart_mem_maximalAtlas x
  have hm : x ∈ c.source := mem_chart_source _ _
  apply (ord_eq_one_iff_exists_coordDerivStalk_ne_zero' E L c hc hm _).mpr
  refine ⟨?_, ?_⟩
  · rw [eval_eq_value, stalkToGerm_germ_sectionOfContMDiffOn, Germ.value_ofFun, h0]
  · have hs : Function.Surjective (fderiv ℂ (g ∘ c.symm) (c x)) :=
      hr.surjective_fderiv_comp_extChartAt_symm
    obtain ⟨i, hi⟩ := nonzero_partial L _ hs
    refine ⟨i, ?_⟩
    rw [eval_coordDerivStalk_germ]
    have he : extendSection ℂ E (sectionOfContMDiffOn g U hg) ∘ c.symm =ᶠ[𝓝 (c x)] g ∘ c.symm := by
      have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        simpa only [c.left_inv hm] using (c.continuousAt_symm (c.map_source hm)).tendsto
      filter_upwards [ht.eventually (U.isOpen.eventually_mem hx)] with y hy
      exact extendSection_of_mem ℂ E _ hy
    rw [he.fderiv_eq]
    exact hi

theorem power_ideal_order (L : E ≃L[ℂ] (Fin n → ℂ)) (hx : x ∈ U)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ω g U)
    {J : IdealSheaf (structureSheaf ℂ E X)} {s : (structureSheaf ℂ E X).presheaf.stalk x}
    (hs : J.stalkIdeal x = Ideal.span {s})
    (he : stalkToGerm 𝓘(ℂ, E) ω X x s = ((g ^ m) : (𝓝 x).Germ ℂ)) :
    J.ord x = (m : ℕ∞) *
      ordElem ((structureSheaf ℂ E X).presheaf.germ U x hx (sectionOfContMDiffOn g U hg)) := by
  have hreg := isRegularLocalRing_stalk_of_chart E L (chartAt E x) (mem_chart_source E x)
    (chart_mem_maximalAtlas x)
  let a := (structureSheaf ℂ E X).presheaf.germ U x hx (sectionOfContMDiffOn g U hg)
  have ha : s = a ^ m := by
    apply stalkToGerm_injective 𝓘(ℂ, E) ω X x
    rw [map_pow, he]
    unfold a
    rw [stalkToGerm_germ_sectionOfContMDiffOn]
  rw [IdealSheaf.ord, hs, ha]
  exact ordElem_pow_of_ordElem_mul
    (ordElem_mul_of_algebraRat ((structureSheaf ℂ E X).presheaf.stalk x)) a m

end SmallEigenvalues.Central
