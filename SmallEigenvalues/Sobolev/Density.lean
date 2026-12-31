module

public import SmallEigenvalues.Sobolev.Mean
import SmallEigenvalues.Green.Volume
import all CalabiYau.Geometry.Kahler.Volume
import Mathlib.Tactic

/-!
# Density at the centre of a small extrinsic ball

At the centre we choose a unitary frame for the induced metric, so
Lebesgue density there is exactly `2^n`. The radius for which density
is at least half this value may depend on both the fibre and the
point. The coefficient of the resulting volume bound does not.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : M → E} {x y : M} {U : Set E} {W V : Set M} {K r : ℝ}

open ContinuousAlternatingMap

local notation "χ" => chartAt (Space n)

private def linearPart (A : Space n ≃L[ℂ] Space n) := A.toContinuousLinearMap.restrictScalars ℝ

private def affine (x : M) (A : Space n ≃L[ℂ] Space n) (v : Space n) := χ x x + A v

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
private theorem affine_zero (x : M) (A : Space n ≃L[ℂ] Space n) :
    affine x A 0 = χ x x := by simp [affine]

omit [IsManifold 𝓘(ℂ, Space n) ω M] in
private theorem affine_cont (x : M) (A : Space n ≃L[ℂ] Space n) :
    Continuous (affine x A) := continuous_const.add A.continuous

variable {A : Space n ≃L[ℂ] Space n}

private theorem density_at (ha : ((g x).compContinuousLinearMap (linearPart A)).coeffMatrix = 1) :
    |(linearPart A).det| * g.volumeDensityInChart x (χ x x) = (2 : ℝ) ^ n := by
  let L := A.toContinuousLinearMap
  let B := EuclideanSpace.clmMatrix L
  have hm : (B.map star).det = star B.det := ((starRingEnd ℂ).map_det B).symm
  have h : (linearPart A).det = Complex.normSq B.det :=
    KahlerForm.clm_det_restrictScalars_eq_normSq L
  have hd := congrArg Matrix.det ha
  unfold linearPart at hd
  rw [(g.isPositive x).1.coeffMatrix_compContinuousLinearMap, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hm, mul_right_comm,
    show B.det * star B.det = (Complex.normSq B.det : ℂ) from Complex.mul_conj B.det,
    Matrix.det_one] at hd
  have he := congrArg Complex.re hd
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.one_re] at he
  change |(linearPart A).det| * (2 ^ n * (g.metricInChart x
    (extChartAt 𝓘(ℝ, Space n) x x)).det.re) = _
  rw [g.metricInChart_self, h, abs_of_nonneg (Complex.normSq_nonneg _), mul_left_comm, he, mul_one]


private theorem displacement (hz : ImmersionAt g φ z x) (hc : Comparison φ U K) (hx : z x ∈ U)
    (ha : ((g x).compContinuousLinearMap (linearPart A)).coeffMatrix = 1) :
    ∀ᶠ v in 𝓝 (0 : Space n), dist (z ((χ x).symm (affine x A v))) (z x) ≤ (K + 1) * ‖v‖ := by
  let f := z ∘ (χ x).symm
  let L := fderiv ℂ f (χ x x)
  have hk := hc.pos
  have hb (v : Space n) : ‖L (A v)‖ ≤ K * ‖v‖ := by
    have he : A.toContinuousLinearMap.restrictScalars ℝ ∘ ![v, Complex.I • v] = ![A v, Complex.I • A v] := by
      funext i
      fin_cases i
      · rfl
      · exact map_smul A Complex.I v
    have hh := unit_length ((g.isPositive x).1.compContinuousLinearMap A.toContinuousLinearMap) ha v
    rw [compContinuousLinearMap_apply, he, hz.metric] at hh
    change UniformSkoda.TestFunction.levi φ (z x) (L (A v)) / 2 = 2 * ‖v‖ ^ 2 at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have hv : UniformSkoda.TestFunction.levi φ (z x) (L (A v)) / 4 = ‖v‖ ^ 2 := by linarith
    apply (hc.lower _ hx _).trans
    rw [hv, sq K]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk.le hc.one) (sq_nonneg _)
  have hd : HasFDerivAt (affine x A) A.toContinuousLinearMap 0 :=
    A.toContinuousLinearMap.hasFDerivAt.const_add _
  have hf : HasFDerivAt f L (χ x x) := (hz.hol.differentiableAt (by simp)).hasFDerivAt
  rw [← affine_zero x A] at hf
  filter_upwards [(hf.comp 0 hd).isLittleO.def one_pos] with v hv
  simp only [Function.comp_apply, affine_zero, f, (χ x).left_inv (mem_chart_source _ _),
    sub_zero, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, one_mul] at hv
  rw [dist_eq_norm]
  linarith only [hv, hb v, norm_sub_norm_le (z ((χ x).symm (affine x A v)) - z x) (L (A v))]

@[expose] def densityFactor (n : ℕ) (K : ℝ) :=
  (1 / 2) * (volume : Measure (Space n)).real (ball 0 1) / (K + 1) ^ (2 * n)

theorem densityFactor_pos (n : ℕ) (hk : 0 < K) : 0 < densityFactor n K := by
  have h : 0 < (volume : Measure (Space n)).real (ball 0 1) := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space n) (by norm_num : 0 < (1 : ℝ))).ne' measure_ball_lt_top.ne
  unfold densityFactor
  positivity

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

private theorem measure_lower (hn : 0 < n) (x : M) (g : KahlerForm n M) (hr : 0 < r)
    (ht : MapsTo (affine x A) (ball 0 r) (χ x).target)
    (hd : ∀ v ∈ ball 0 r, 1 / 2 ≤ |(linearPart A).det| *
      g.volumeDensityInChart x (affine x A v)) :
    1 / 2 * (volume : Measure (Space n)).real (ball 0 1) * r ^ (2 * n) ≤
      g.volume.real ((χ x).symm '' (affine x A '' ball 0 r)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ho : IsOpen (affine x A '' ball 0 r) :=
    ((isOpenMap_add_left (χ x x)).comp A.isOpenMap) _ isOpen_ball
  have hm := (χ x).symm.isOpen_image_of_subset_source ho ht.image_subset
  have ha : (χ x).symm '' (affine x A '' ball 0 r) ⊆ (χ x).source := by
    rintro _ ⟨w, hw, rfl⟩
    exact (χ x).map_target (ht.image_subset hw)
  have him : extChartAt 𝓘(ℝ, Space n) x '' ((χ x).symm '' (affine x A '' ball 0 r)) =
      affine x A '' ball 0 r := (χ x).toPartialEquiv.image_symm_image_of_subset_target ht.image_subset
  have hf : ∀ v ∈ ball (0 : Space n) r, HasFDerivWithinAt (affine x A) (linearPart A) (ball 0 r) v :=
    fun _ _ => ((linearPart A).hasFDerivAt.const_add _).hasFDerivWithinAt
  have hi : InjOn (affine x A) (ball 0 r) :=
    fun _ _ _ _ h => A.injective (add_left_cancel h)
  have hl : ENNReal.ofReal (1 / 2) * volume (ball (0 : Space n) r) ≤
      g.volume ((χ x).symm '' (affine x A '' ball 0 r)) := by
    rw [g.volume_apply_of_subset_source _ hm.measurableSet ha, him,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball hf hi,
      ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hd w hw)
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hl
  have hd' : Module.finrank ℝ (Space n) = 2 * n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [Measure.addHaar_ball volume _ hr.le, hd', ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.toReal_ofReal (by positivity)] at h
  rw [mul_right_comm, mul_assoc]
  exact h

theorem density_lower (hn : 0 < n) (hz : ImmersionAt g φ z x) (hc : Comparison φ U K)
    (hx : z x ∈ U) (hw : W ∈ 𝓝 x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      densityFactor n K * r ^ (2 * n) ≤ g.volume.real (window W z x r) := by
  obtain ⟨A, ha⟩ := unit_frame (g.isPositive x)
  have hk := hc.pos
  have h0 := (χ x).open_target.mem_nhds (mem_chart_target (Space n) x)
  have ht : Tendsto (affine x A) (𝓝 0) (𝓝 (χ x x)) := by
    simpa only [affine_zero] using ((affine_cont x A).continuousAt (x := 0)).tendsto
  have h₁ := ((χ x).continuousOn_symm.continuousAt h0).tendsto.comp ht
  rw [(χ x).left_inv (mem_chart_source _ _)] at h₁
  have h₂ := ((Green.density_continuous g x).continuousAt h0).tendsto.comp ht
  have h₃ := h₂.const_mul |(linearPart A).det|
  rw [density_at ha] at h₃
  have hh : (1 / 2 : ℝ) < 2 ^ n := lt_of_lt_of_le (by norm_num) (one_le_pow₀ (by norm_num))
  obtain ⟨ρ, hρ, hl⟩ := Metric.mem_nhds_iff.mp (((ht.eventually h0).and
    ((h₁.eventually hw).and ((h₃.eventually (lt_mem_nhds hh)).and
      (displacement hz hc hx ha)))))
  refine ⟨ρ * (K + 1), by positivity, fun r hr hr' => ?_⟩
  have hs := ball_subset_ball ((div_le_iff₀ (by positivity : 0 < K + 1)).mpr hr')
    (x := (0 : Space n))
  have hp := measure_lower (A := A) hn x g (show 0 < r / (K + 1) by positivity)
    (fun _ hv => (hl (hs hv)).1) (fun _ hv => (hl (hs hv)).2.2.1.le)
  have hi : (χ x).symm '' (affine x A '' ball 0 (r / (K + 1))) ⊆ window W z x r := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h := hl (hs hv)
    refine ⟨h.2.1, h.2.2.2.trans_lt ?_⟩
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < K + 1)).mp (mem_ball_zero_iff.mp hv)
  apply le_trans _ (measureReal_mono (μ := g.volume) hi)
  apply le_trans _ hp
  unfold densityFactor
  rw [div_pow]
  exact le_of_eq (by ring)

end SmallEigenvalues.Sobolev
