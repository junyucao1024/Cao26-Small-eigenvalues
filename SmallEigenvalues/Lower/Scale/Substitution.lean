module

public import SmallEigenvalues.Lower.Scale.Weight

/-!
# Identifying W with the logarithmic density of the actual top wedge

The angular box parametrizes one period, up to a null boundary. The
identity holds for arbitrary nonnegative measurable functions, and for
every measurable restriction of the independent Cartesian domain.
-/

public section
noncomputable section

open Set MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped ENNReal

namespace SmallEigenvalues.Scale

variable {p q : ℕ}

theorem polar_jac (s : ℂ) {z : LogSpace p q} (hz : ∀ i, z.1 i ≠ 0) :
    polarDensity z * ENNReal.ofReal (jac (cartesianFibre s z)) = 1 := by
  have he : ENNReal.ofReal (jac (cartesianFibre s z)) =
      ∏ i, ENNReal.ofReal ‖z.1 i‖ ^ 2 := by
    rw [jac, ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
    exact Finset.prod_congr rfl fun _ _ => ENNReal.ofReal_pow (norm_nonneg _) _
  rw [he, polarDensity, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => ENNReal.inv_mul_cancel
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hz i))).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    [MeasurableSpace X] {G : S.AmbientMetric} {t : ℂ} {μ : Measure X}
    (P : S.Polydisc)

/-- The logarithmic top wedge is 2^(d-1) times ordinary log-coordinate
Lebesgue measure. The same factor multiplies both local integrals. -/
theorem change_variables (hμ : G.IsVolumeAt t μ) {U : Set (LogSpace P.p P.q)}
    (hU : MeasurableSet U) (hu : U ⊆ independentDomain P.p P.q (t / P.a))
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in P.param t '' U, f x ∂μ) = ENNReal.ofReal (2 ^ (d - 1)) *
      ∫⁻ ζ in polarProjection ⁻¹' U ∩ angularBox P.p P.q,
        ENNReal.ofReal (weight G P t ζ) * f (P.map (logParam (t / P.a) ζ)) := by
  let F := fun z : LogSpace P.p P.q => ENNReal.ofReal (jac (cartesianFibre (t / P.a) z)) *
    (ENNReal.ofReal (G.paramDensity P t z) * f (P.param t z))
  have he (ζ : LogSpace P.p P.q) :
      F (polarProjection ζ) = ENNReal.ofReal (2 ^ (d - 1)) *
        (ENNReal.ofReal (weight G P t ζ) * f (P.map (logParam (t / P.a) ζ))) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), weight_eq, ENNReal.ofReal_mul'
      (jac_nonneg _), mul_comm (ENNReal.ofReal (G.paramDensity _ _ _)), mul_assoc]
    simp only [F, Family.Polydisc.param, Function.comp_apply, cartesianFibre_polarProjection]
  rw [hμ.lintegral P hU hu f hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← he]
  rw [lintegral_polarProjection_restrict hU F]
  refine setLIntegral_congr_fun hU fun z hz => ?_
  dsimp only [F]
  rw [← mul_assoc, polar_jac _ (hu hz).1, one_mul]

theorem inner_integral (hμ : G.IsVolumeAt t μ) (ht : t ≠ 0)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in P.param t '' independentBox P.p P.q (logLength (t / P.a)), f x ∂μ) =
      ENNReal.ofReal (2 ^ (d - 1)) *
      ∫⁻ ζ in innerBox P.p P.q (logLength (t / P.a)),
        ENNReal.ofReal (weight G P t ζ) * f (P.map (logParam (t / P.a) ζ)) := by
  rw [change_variables P hμ (measurableSet_independentBox _ _ _)
      (independentBox_subset_independentDomain _ _ (div_ne_zero ht P.a_ne)) f hf,
    preimage_independentBox_inter_angularBox]

/-- The slightly larger region used to sum cell volumes still lies in
one chart and covers a subset of the same fibre. -/
theorem margin_mass (hμ : G.IsVolumeAt t μ) (ht : t ≠ 0) :
    ENNReal.ofReal (2 ^ (d - 1)) *
      (∫⁻ ζ in marginBox P.p P.q (logLength (t / P.a)) (-Real.log (1/2)) (1/2),
        ENNReal.ofReal (weight G P t ζ)) ≤ μ univ := by
  have hsub : cartesianMargin P.p P.q (t / P.a) (1/2) ⊆
      independentDomain P.p P.q (t / P.a) :=
    fun _ hz => ⟨hz.1, mem_ball_zero_iff.mpr (hz.2.trans_lt (by norm_num))⟩
  have he := change_variables P hμ (measurableSet_cartesianMargin _ _ _ _) hsub
    (fun _ => 1) measurable_const
  rw [preimage_cartesianMargin_inter_angularBox _ _ (div_ne_zero ht P.a_ne)
    (by norm_num : (0:ℝ) < 1/2)] at he
  simp only [setLIntegral_const, one_mul, mul_one] at he
  rw [← he]
  exact measure_mono (subset_univ _)

end SmallEigenvalues.Scale
