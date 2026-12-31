module

public import SmallEigenvalues.Lower.Scale.Average
public import UniformSkoda.Snc.Atlas

/-!
# Summing the weighted scale averages

The half-open cells have overlap one. They cover the inner region and
remain in the fixed larger chart. Hence no factor depending on the
number of scales appears in the final integral.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped ENNReal Topology

namespace SmallEigenvalues.Scale

theorem sum_grid {p q : ℕ} {T : ℝ} {A : ℝ≥0∞} {f W : LogSpace p q → ℝ≥0∞}
    (h : ∀ k ∈ scaleGrid p T, (∫⁻ z in scaleCell q k, W z * f z) ≤
        A * ∫⁻ z in scaleCell q k, W z) :
    (∫⁻ z in innerBox p q T, W z * f z) ≤
      A * ∫⁻ z in marginBox p q T (-Real.log (1/2)) (1/2), W z := by
  let U := ⋃ k ∈ scaleGrid p T, scaleCell q k
  have hU : U ⊆ marginBox p q T (-Real.log (1/2)) (1/2) :=
    iUnion₂_subset fun _ hk => cell_subset_margin q hk
  have hsum (g : LogSpace p q → ℝ≥0∞) :
      (∫⁻ z in U, g z) = ∑ k ∈ scaleGrid p T, ∫⁻ z in scaleCell q k, g z :=
    lintegral_biUnion_finset (scaleGrid_disjoint p q T) (fun k _ => measurableSet_scaleCell q k) _
  calc
    _ ≤ ∫⁻ z in U, W z * f z := lintegral_mono_set (innerBox_subset_grid p q T)
    _ ≤ A * ∫⁻ z in U, W z := by
      rw [hsum, hsum W, Finset.mul_sum]
      exact Finset.sum_le_sum h
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set hU) _

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (G : S.AmbientMetric) (P : S.Polydisc)
    {V : Frame X} {hm : MapsTo P.map (closedBall 0 1) V.domain}

/-- Local Skoda estimate with respect to the induced volume on one
logarithmic scale. Both constants are independent of the scale. -/
theorem induced_average (hc : P.toChart V hm ∈ S.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.model.Normalized t u →
      ∀ β ≤ α, ∀ k ∈ scaleGrid P.p (logLength (t / P.a)),
        (∫⁻ z in scaleCell P.q k, ENNReal.ofReal (weight G P t z) *
          Skoda.exponentialWeight β (u (P.map (logParam (t / P.a) z)))) ≤
          ENNReal.ofReal A * ∫⁻ z in scaleCell P.q k, ENNReal.ofReal (weight G P t z) := by
  obtain ⟨α, A, hα, hA, ha⟩ := log_average hc
  obtain ⟨C, hC, hw⟩ := weight_ratio G P
  obtain ⟨v, hv, hvol⟩ := cell_volume P.p P.q
  let D := C * 4 ^ (2 * P.p)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨α, D * A, hα, mul_pos hd hA, ?_⟩
  filter_upwards [ha, self_mem_nhdsWithin] with t ht hne
  intro u hu β hβ k hk
  rw [ENNReal.ofReal_mul hd.le]
  apply change_average (measurableSet_scaleCell _ _)
    ((ENNReal.ofReal_pos.mpr hv).trans_le (hvol k).1).ne' (hvol k).2.ne
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (ht u hu β hβ k hk)
  · intro z hz w hw'
    rw [← ENNReal.ofReal_mul hd.le]
    exact ENNReal.ofReal_le_ofReal (hw t hne k hk z hz w hw')
  · exact fun _ _ => ENNReal.ofReal_ne_top

theorem induced_inner (hc : P.toChart V hm ∈ S.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ u, S.model.Normalized t u →
      ∀ β ≤ α,
        (∫⁻ z in innerBox P.p P.q (logLength (t / P.a)), ENNReal.ofReal (weight G P t z) *
          Skoda.exponentialWeight β (u (P.map (logParam (t / P.a) z)))) ≤
          ENNReal.ofReal A *
            ∫⁻ z in marginBox P.p P.q (logLength (t / P.a)) (-Real.log (1/2)) (1/2),
              ENNReal.ofReal (weight G P t z) := by
  obtain ⟨α, A, hα, hA, h⟩ := induced_average G P hc
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [h] with t ht
  exact fun u hu β hβ => sum_grid (ht u hu β hβ)

end SmallEigenvalues.Scale
