module

public import SmallEigenvalues.Geometry.Area
public import SmallEigenvalues.Geometry.Wave
public import SmallEigenvalues.Geometry.Adjugate

/-!
# The energy in holomorphic parameters

The formula uses the differential on the parameter domain. In particular
it has no dependence on the norm of an inverse chart as the parameters
degenerate.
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

namespace Realizes

variable (H : Realizes E F e g) {u : M → ℝ}

include H

/-- Smoothness can be checked in any one regular parametrization. -/
theorem smooth_of_pull (hq : Param E q z)
    (hu : ContDiffAt ℝ ∞ (u ∘ e.symm ∘ q) z) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ u (e.symm (q z)) := by
  let x := e.symm (q z)
  obtain ⟨r, hr, he⟩ := hq.2
  have he' : r (q z).val = z := he.eq_of_nhds
  have hx : (e ∘ (χ x).symm) (χ x x) = q z := by
    rw [Function.comp_apply, (χ x).left_inv (mem_extChartAt_source x)]
    exact e.apply_symm_apply _
  have hs : ContDiffAt ℂ ω (r ∘ Subtype.val ∘ e ∘ (χ x).symm) (χ x x) :=
    (hr.comp_of_eq (H.param x).1 (congrArg Subtype.val hx)).contDiffAt
  have hr' : (r ∘ Subtype.val ∘ e ∘ (χ x).symm) (χ x x) = z := by
    rw [Function.comp_apply, Function.comp_apply, hx]; exact he'
  have hq' : ∀ᶠ y in 𝓝 x, q (r (e y).val) = e y := by
    change ∀ᶠ y in 𝓝 (e.symm (q z)), _
    rw [← H.map_nhds hq, eventually_map]
    filter_upwards [he] with w hw
    change r (q w).val = w at hw
    simp [hw]
  have hi : Tendsto (χ x).symm (𝓝 (χ x x)) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm'' (I := 𝓘(ℝ, Space n))
      (mem_extChartAt_target x)).tendsto
    rwa [(χ x).left_inv (mem_extChartAt_source x)] at h
  have ht := (hs.of_le (m := ∞) (by simp)).restrict_scalars ℝ
  have h : ContDiffAt ℝ ∞ (u ∘ (χ x).symm) (χ x x) := by
    rw [← hr'] at hu
    apply (hu.comp (χ x x) ht).congr_of_eventuallyEq
    filter_upwards [hi.eventually hq'] with w hw
    simp only [Function.comp_apply, hw, e.symm_apply_apply]
  exact contMDiffAt_iff_source.mpr h.contMDiffAt.contMDiffWithinAt

theorem pull_gradient (hq : Param E q z) (hu : Smooth n u) :
    dWedgeDBar (fderiv ℝ (u ∘ e.symm ∘ q) z) =
      (mdWedgeDBar n u (e.symm (q z))).compContinuousLinearMap
        ((fderiv ℂ (reparam e q z) z).restrictScalars ℝ) := by
  let x := e.symm (q z)
  have he : u ∘ e.symm ∘ q =ᶠ[𝓝 z] (u ∘ (χ x).symm) ∘ reparam e q z :=
    ((change_inverse e hq).fun_comp u).symm
  have ha := ((H.holomorphic hq).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  have ht := ((smooth_coord (hu x)).differentiableAt (by simp)).hasFDerivAt
  rw [he.fderiv_eq, (ht.comp z ha).fderiv, wedge_comp]
  rfl

theorem pull_positive (hq : Param E q z) (hv : V ∈ F) (hm : (q z).val ∈ V.domain) :
    (ddbar (V.pot ∘ Subtype.val ∘ q) z).IsPositive := by
  obtain ⟨L, hL⟩ := H.exists_equiv hq
  rw [(H.pull_potential hq hv hm).2, ← hL]
  exact (g.isPositive _).compContinuousLinearMap L

theorem jacobian_pos (hq : Param E q z) (hv : V ∈ F) (hm : (q z).val ∈ V.domain) :
    0 < jacobian (V.pot ∘ Subtype.val ∘ q) z :=
  mul_pos (by positivity) (Complex.pos_iff.mp
    (isPositive_iff.mp (H.pull_positive hq hv hm)).2.det_pos).1

theorem energy_density (hq : Param E q z) (hv : V ∈ F) (hm : (q z).val ∈ V.domain)
    (hu : Smooth n u) :
    jacobian (V.pot ∘ Subtype.val ∘ q) z * g.gradNormSq u (e.symm (q z)) =
      dirichlet (ddbar (V.pot ∘ Subtype.val ∘ q) z).coeffMatrix
        (fderiv ℝ (u ∘ e.symm ∘ q) z) := by
  obtain ⟨L, hL⟩ := H.exists_equiv hq
  rw [dirichlet_eq (H.pull_positive hq hv hm)]
  refine congrArg (jacobian (V.pot ∘ Subtype.val ∘ q) z * ·) ?_
  rw [(H.pull_potential hq hv hm).2, H.pull_gradient hq hu, ← hL,
    relTrace_compContinuousLinearMap (g.isPositive _).1 (isNonneg_mdWedgeDBar _ _).1 L]
  rfl

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- One-sided area estimate with the adjugate, sufficient for an upper bound. -/
theorem energy_patch (ho : IsOpen U) (hq : ∀ w ∈ U, Param E q w)
    (hv : V ∈ F) (hm : ∀ w ∈ U, (q w).val ∈ V.domain)
    (hK : MeasurableSet K) (hs : K ⊆ U) (hu : Smooth n u) :
    (∫⁻ y in (e.symm ∘ q) '' K, ENNReal.ofReal (g.gradNormSq u y) ∂g.volume) ≤
      ∫⁻ w in K, ENNReal.ofReal (dirichlet (ddbar (V.pot ∘ Subtype.val ∘ q) w).coeffMatrix
        (fderiv ℝ (u ∘ e.symm ∘ q) w)) := by
  apply ((H.area_le ho hq hv hm hK hs).2 _
    (g.contMDiff_gradNormSq hu).continuous.measurable.ennreal_ofReal).trans_eq
  refine setLIntegral_congr_fun hK fun w hw => ?_
  have h := hq w (hs hw)
  have h' := hm w (hs hw)
  exact (ENNReal.ofReal_mul (H.jacobian_pos h hv h').le).symm.trans
    (congrArg ENNReal.ofReal (H.energy_density h hv h' hu))

end Realizes
end SmallEigenvalues
