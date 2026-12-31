module

public import SmallEigenvalues.Lower.Scale.Summation

/-!
# The model volume in product charts of a finite base change

The pullback of the original form can lose rank on the exceptional
divisor. We keep the scale comparison for the Euclidean majorant and
sum its minors separately. Each minor omits precisely one branch, so
the sum is bounded with logarithmic exponent zero.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda
open scoped ENNReal Topology

namespace SmallEigenvalues.Scale

variable {p q : ℕ}

/-- The minor omitting the coordinate `j`. -/
@[expose] def order (j i : Option (Fin p)) : ℝ := if i = j then 0 else 1

theorem model_decompose {s : ℂ} (hs : s ≠ 0) (z : LogSpace p q) :
    ENNReal.ofReal (modelWeight s (logParam s z)) =
      ∑ j, logWeight (logLength s) (order j) z := by
  rw [modelWeight_eq_minors hs (prod_logParam _ _), minors,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold logWeight
  congr 1
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [order, ite_true, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hi).1, mul_one, norm_logParam hs, sq, ← Real.exp_add]
  congr 1
  ring

theorem measurable_logWeight (q : ℕ) (T : ℝ) (a : Option (Fin p) → ℝ) :
    Measurable (logWeight (q := q) T a) := by
  have hd (i : Option (Fin p)) : Continuous (fun z : LogSpace p q => depth T (radial z) i) := by
    cases i <;> simp only [depth, radial] <;> fun_prop
  unfold logWeight
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  exact (continuous_finsetSum _ fun i _ => continuous_const.mul (hd i)).neg.rexp

theorem model_mass (p q : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → 1 ≤ logLength s →
      (∀ r : Fin p → ℝ, (∀ i, 0 ≤ depth (logLength s) r i) →
        volume (marginScale q (logLength s) (-Real.log (1/2)) (1/2) (p + 1 : ℝ) r) ≤
          ENNReal.ofReal B) →
      (∫⁻ z in marginBox p q (logLength s) (-Real.log (1/2)) (1/2),
        ENNReal.ofReal (modelWeight s (logParam s z))) ≤ ENNReal.ofReal C := by
  have h (j : Option (Fin p)) := weighted_marginBox q 0 (order j)
    (fun i => by unfold order; split <;> norm_num) (by
      have he : (Finset.univ.filter (fun i => order j i = 0)) = {j} := by
        ext i
        by_cases h : i = j <;> simp [order, h]
      rw [he]; simp) B hB
  choose C hC he using h
  refine ⟨∑ j, C j, Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty, ?_⟩
  intro s hs hL hv
  simp_rw [model_decompose hs]
  rw [lintegral_finsetSum _ (fun j _ => measurable_logWeight _ _ (order j)),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => (hC j).le)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hε : 0 ≤ -Real.log (1/2) := neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
  simpa using he j _ hL _ hε (1/2) (fun _ => 1) (by simpa using hv)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {M : Model Y} {c : Chart Y}

theorem model_average (hc : c ∈ M.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, M.Normalized t u →
      ∀ β ≤ α,
        (∫⁻ z in innerBox c.p c.q (c.length t),
          ENNReal.ofReal (modelWeight (t / c.a) (logParam (t / c.a) z)) *
            Skoda.exponentialWeight β (u (c.lift t z))) ≤ ENNReal.ofReal A := by
  obtain ⟨α, A, hα, hA, ha⟩ := log_average hc
  obtain ⟨γ, B, hγ, hB, hb⟩ := M.uniform_marginScale hc
    (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num : (1:ℝ)/2 < 1)))
    (by norm_num : (1:ℝ)/2 < 1) (by positivity : (0:ℝ) ≤ c.p + 1)
  obtain ⟨C, hC, hm⟩ := model_mass c.p c.q hB
  obtain ⟨v, hv, hvol⟩ := cell_volume c.p c.q
  let D : ℝ := 4 ^ (2 * c.p)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨α, D * A * C, hα, by positivity, ?_⟩
  filter_upwards [ha, hb, c.eventually_length 1, self_mem_nhdsWithin] with t ht ht' hl hne
  intro u hu β hβ
  have hs := div_ne_zero (show t ≠ 0 from hne) c.a_ne
  have hv' := hm _ hs hl.1 (fun r hr => by
    simpa [Skoda.exponentialWeight, Chart.length] using! (ht' u hu 0 hγ.le r hr).2)
  rw [ENNReal.ofReal_mul (mul_pos hd hA).le]
  apply le_trans _ (mul_le_mul_right hv' _)
  apply sum_grid
  intro k hk
  rw [ENNReal.ofReal_mul hd.le]
  apply change_average (measurableSet_scaleCell _ _)
    ((ENNReal.ofReal_pos.mpr hv).trans_le (hvol k).1).ne' (hvol k).2.ne
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (ht u hu β hβ k hk)
  · intro z hz w hw
    rw [← ENNReal.ofReal_mul hd.le]
    exact ENNReal.ofReal_le_ofReal (model_ratio hs hz hw)
  · exact fun _ _ => ENNReal.ofReal_ne_top

end SmallEigenvalues.Scale
