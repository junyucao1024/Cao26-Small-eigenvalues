module

public import SmallEigenvalues.Lower.Scale.Gram
public import SmallEigenvalues.Lower.Scale.Euclidean
public import UniformSkoda.ScaleAverageGrid

/-!
# The density relative to logarithmic volume

For the equation t = a z₀ ⋯ zₚ we retain the scale a throughout.
The logarithmic volume defined by the wedge of i dlog z ∧ dlog z̄
and the transverse factors is 2^(d-1) times Lebesgue measure in the
logarithmic chart. That same factor occurs in the graph volume.
-/

public section
noncomputable section

open Set Metric Matrix MeasureTheory UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped ENNReal

namespace SmallEigenvalues.Scale

variable {p q : ℕ}

/-- Real Jacobian in the p independent logarithmic directions. -/
@[expose] def jac (w : Ambient p q) : ℝ := ∏ i : Fin p, ‖w.1 (some i)‖ ^ 2

/-- Sum of squared complementary products, including the dependent branch. -/
@[expose] def minors (w : Ambient p q) : ℝ :=
  ∑ j, ∏ i ∈ Finset.univ.erase j, ‖w.1 i‖ ^ 2

/-- The expression |s|² ∑ |zⱼ|⁻², with s = t/a. -/
@[expose] def modelWeight (s : ℂ) (w : Ambient p q) : ℝ :=
  ‖s‖ ^ 2 * ∑ j, (‖w.1 j‖ ^ 2)⁻¹

variable {w : Ambient p q} {s : ℂ}

theorem modelWeight_eq_minors (hs : s ≠ 0) (he : ∏ j, w.1 j = s) :
    modelWeight s w = minors w := by
  have hn : ∀ i, w.1 i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp (ne_of_eq_of_ne he hs) i (Finset.mem_univ i)
  rw [modelWeight, minors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← he, norm_prod, ← Finset.prod_pow,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_inv_cancel_right₀
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hn j)))]

theorem jac_nonneg (w : Ambient p q) : 0 ≤ jac w :=
  Finset.prod_nonneg (fun _ _ => sq_nonneg _)

theorem modelWeight_nonneg (s : ℂ) (w : Ambient p q) : 0 ≤ modelWeight s w := by
  unfold modelWeight
  positivity

theorem jac_graph (hs : s ≠ 0) (he : ∏ j, w.1 j = s) :
    (1 + ∑ i : Fin p, ‖w.1 none‖ ^ 2 / ‖w.1 (some i)‖ ^ 2) * jac w =
      modelWeight s w := by
  have hn : w.1 none ≠ 0 := Finset.prod_ne_zero_iff.mp
    (ne_of_eq_of_ne he hs) _ (Finset.mem_univ none)
  have hs' : ‖s‖ ^ 2 = ‖w.1 none‖ ^ 2 * jac w := by
    rw [← he, Fintype.prod_option, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow, jac]
  rw [modelWeight, hs', Fintype.sum_option, add_mul, one_mul, mul_add,
    mul_right_comm _ (jac w), mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)),
    one_mul, mul_right_comm, Finset.mul_sum]
  simp_rw [div_eq_mul_inv]

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (G : S.AmbientMetric) (P : S.Polydisc)

/-- The density W of the induced volume relative to logarithmic volume.
It is evaluated at a logarithmic lift and is periodic in the angles. -/
@[expose] def weight (t : ℂ) (ζ : LogSpace P.p P.q) : ℝ :=
  (d - 1).factorial * (G.graphGram P t (flatten P.graphDim (polarProjection ζ))).det.re *
    jac (logParam (t / P.a) ζ)

theorem weight_eq (t : ℂ) (ζ : LogSpace P.p P.q) :
    2 ^ (d - 1) * weight G P t ζ = G.paramDensity P t (polarProjection ζ) *
      jac (logParam (t / P.a) ζ) := by
  unfold weight Family.AmbientMetric.paramDensity Family.AmbientMetric.graphDensity
  ring

theorem ind_mem {t : ℂ} {ζ : LogSpace P.p P.q}
    (hz : logParam (t / P.a) ζ ∈ ball 0 1) :
    polarProjection ζ ∈ independentDomain P.p P.q (t / P.a) := by
  exact ⟨fun _ => Complex.exp_ne_zero _, by rw [cartesianFibre_polarProjection]; exact hz⟩

theorem weight_pos {t : ℂ} (ht : t ≠ 0) {ζ : LogSpace P.p P.q}
    (hz : logParam (t / P.a) ζ ∈ ball 0 1) : 0 < weight G P t ζ := by
  have h0 : 0 < jac (logParam (t / P.a) ζ) := by
    refine Finset.prod_pos fun j _ => pow_pos ?_ 2
    rw [norm_logParam (div_ne_zero ht P.a_ne)]
    exact Real.exp_pos _
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (2 : ℝ) ^ (d - 1))
  rw [weight_eq]
  exact mul_pos (G.paramDensity_pos P t (ind_mem P hz)) h0

/-- Both comparisons are uniform in the parameter and the position in the
whole adapted polydisc. The factorial comes from the unscaled top wedge. -/
theorem weight_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℂ, t ≠ 0 → ∀ ζ : LogSpace P.p P.q,
      logParam (t / P.a) ζ ∈ ball 0 1 →
      c * ((d - 1).factorial * modelWeight (t / P.a) (logParam (t / P.a) ζ)) ≤
        weight G P t ζ ∧
      c * weight G P t ζ ≤ (d - 1).factorial * modelWeight (t / P.a) (logParam (t / P.a) ζ) := by
  obtain ⟨c, hc, h⟩ := graph_det_bounds G P
  refine ⟨c, hc, fun t ht ζ hz => ?_⟩
  let z := flatten P.graphDim (polarProjection ζ)
  have hm : z ∈ P.graphDomain t := by
    simpa only [z, Family.Polydisc.graphDomain, mem_preimage,
      ContinuousLinearEquiv.symm_apply_apply] using ind_mem P hz
  have he : P.graph t z = logParam (t / P.a) ζ := by
    simp only [z, Family.Polydisc.graph, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, cartesianFibre_polarProjection]
  have he' : modelWeight (t / P.a) (logParam (t / P.a) ζ) =
      (pullGram 1 (P.graphLinear t z)).det.re * jac (logParam (t / P.a) ζ) := by
    rw [det_graph P ht hm, he, jac_graph (div_ne_zero ht P.a_ne) (prod_logParam _ _)]
  obtain ⟨h₁, h₂⟩ := h t z hm
  have hn := jac_nonneg (logParam (t / P.a) ζ)
  rw [he', weight]
  have move {u v a b : ℝ} (hu : c * u ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      c * (a * (u * b)) ≤ a * (v * b) := by
    rw [mul_left_comm c, ← mul_assoc c]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hb) ha
  rw [mul_assoc ((d - 1).factorial : ℝ) (G.graphGram _ _ _).det.re]
  exact ⟨move h₁ (Nat.cast_nonneg _) hn, move h₂ (Nat.cast_nonneg _) hn⟩

end SmallEigenvalues.Scale
