module

public import SmallEigenvalues.Geometry.Realization
public import CalabiYau.Geometry.Kahler.Volume
import all CalabiYau.Geometry.Kahler.Volume

/-!
# The volume density in holomorphic parameters

The Jacobian for real Lebesgue measure is the squared absolute value
of the complex determinant. The same factor appears when pulling the
Hermitian matrix back, including for a non-unitary parametrization.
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

/-- Density of the volume normalized by n!, in parameters. -/
@[expose] def jacobian (φ : Space n → ℝ) (w : Space n) : ℝ :=
  2 ^ n * (ddbar φ w).coeffMatrix.det.re

theorem jacobian_comp {φ : Space n → ℝ} {p : Space n → Space n}
    (hp : AnalyticAt ℂ p z) (hf : ContDiffAt ℝ 2 φ (p z)) :
    jacobian (φ ∘ p) z = |(fderiv ℝ p z).det| * jacobian φ (p z) := by
  let L := fderiv ℂ p z
  let B := EuclideanSpace.clmMatrix L
  have hm : (B.map star).det = star B.det := ((starRingEnd ℂ).map_det B).symm
  have h : (fderiv ℝ p z).det = Complex.normSq B.det := by
    rw [(hp.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact KahlerForm.clm_det_restrictScalars_eq_normSq L
  have hd := ddbar_comp_holomorphic
    (hp.eventually_analyticAt.mono fun _ t => t.differentiableAt) hf
  unfold jacobian
  rw [hd, (isOneOne_ddbar hf).coeffMatrix_compContinuousLinearMap,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hm, mul_right_comm,
    show B.det * star B.det = (Complex.normSq B.det : ℂ) from Complex.mul_conj B.det,
    h, abs_of_nonneg (Complex.normSq_nonneg _), Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

namespace Realizes

variable (H : Realizes E F e g)

include H

theorem map_nhds (hq : Param E q z) :
    Filter.map (e.symm ∘ q) (𝓝 z) = 𝓝 (e.symm (q z)) := by
  obtain ⟨L, hL⟩ := H.exists_equiv hq
  have ha := (H.holomorphic hq).hasStrictFDerivAt_fderiv (by simp)
  rw [← hL] at ha
  rw [← Filter.map_congr (change_inverse e hq), ← Filter.map_map, ha.map_nhds_eq_of_equiv,
    change_self]
  simpa using map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℝ, Space n)) (e.symm (q z))

theorem open_image (ho : IsOpen U) (hq : ∀ w ∈ U, Param E q w) :
    IsOpen ((e.symm ∘ q) '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact H.map_nhds (hq w hw) ▸ image_mem_map (m := e.symm ∘ q) (ho.mem_nhds hw)

variable [T2Space M] [CompactSpace M]

theorem matrix {x y : M} (hy : y ∈ (χ x).source)
    (hv : V ∈ F) (hm : (e y).val ∈ V.domain) :
    g.metricInChart x (χ x y) =
      (ddbar (V.pot ∘ Subtype.val ∘ e ∘ (χ x).symm) (χ x y)).coeffMatrix := by
  let φ := V.pot ∘ Subtype.val ∘ e
  have hc : ContinuousAt (Subtype.val ∘ e) y :=
    continuous_subtypeVal.continuousAt.comp e.continuous.continuousAt
  have he : ∀ᶠ w in 𝓝 y, (e w).val ∈ V.domain := hc.eventually (V.isOpen.eventually_mem hm)
  obtain ⟨f, hf, hφ⟩ := extend_smooth_germ (he.mono fun w hw => (H.potential w V hv hw).1)
  have h' : g.toFormField =ᶠ[𝓝 ((χ x).symm (χ x y))] mddbar n f := by
    rw [(χ x).left_inv hy]
    filter_upwards [he, hφ.eventuallyEq_nhds] with w hw hw'
    exact (H.potential w V hv hw).2.trans (mddbar_congr hw').symm
  have ht := (χ x).map_source hy
  rw [KahlerForm.metricInChart]
  apply congrArg coeffMatrix
  exact chartRep_of_local ht hf h' (hφ.comp_tendsto (by
    have h := (continuousAt_extChartAt_symm'' ht).tendsto
    rwa [(χ x).left_inv hy] at h))

theorem density_change {x : M} (hq : Param E q z) (hx : e.symm (q z) ∈ (χ x).source)
    (ha : AnalyticAt ℂ (χ x ∘ e.symm ∘ q) z) (hv : V ∈ F) (hm : (q z).val ∈ V.domain) :
    jacobian (V.pot ∘ Subtype.val ∘ q) z =
      |(fderiv ℝ (χ x ∘ e.symm ∘ q) z).det| *
        g.volumeDensityInChart x (χ x (e.symm (q z))) := by
  let p := χ x ∘ e.symm ∘ q
  let φ := V.pot ∘ Subtype.val ∘ e ∘ (χ x).symm
  have h : (e (e.symm (q z))).val ∈ V.domain := by rwa [e.apply_symm_apply]
  have hf := (H.potential _ V hv h).1
  have hi := (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, Space n)) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds ((χ x).map_source hx))
  have hφ : ContDiffAt ℝ ∞ φ (p z) :=
    (hf.comp_of_eq hi ((χ x).left_inv hx)).contDiffAt
  have he : V.pot ∘ Subtype.val ∘ q =ᶠ[𝓝 z] φ ∘ p := by
    have hc : ContinuousAt (e.symm ∘ q) z := e.symm.continuous.continuousAt.comp hq.continuousAt
    filter_upwards [hc.eventually ((isOpen_extChartAt_source x).eventually_mem hx)] with w hw
    change e.symm (q w) ∈ (χ x).source at hw
    simp only [φ, p, Function.comp_apply, (χ x).left_inv hw, e.apply_symm_apply]
  have he' : jacobian (V.pot ∘ Subtype.val ∘ q) z = jacobian (φ ∘ p) z := by
    rw [jacobian, ddbar_congr he]; rfl
  rw [he', jacobian_comp ha (hφ.of_le (by simp)), KahlerForm.volumeDensityInChart,
    H.matrix hx hv h]
  rfl

end Realizes
end SmallEigenvalues
