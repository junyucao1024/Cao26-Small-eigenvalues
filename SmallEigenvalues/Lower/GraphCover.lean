module

public import UniformSkoda.ScaleAverageCover

/-!
# Cartesian volume on the graphs of a product degeneration

In a chart with $t=a z_0\cdots z_p$, give the dependent coordinate order
zero and each independent branch order one. The resulting monomial cancels
the poles of logarithmic volume. The orders may be chosen afresh each time
a different coordinate is eliminated. Li's local theorem only counts the
zero orders in the individual chart.
-/

public section
noncomputable section

open Set Filter MeasureTheory UniformSkoda
open scoped Topology ENNReal

namespace SmallEigenvalues

/-- Weights for Lebesgue measure in the independent graph coordinates. -/
@[expose] def graphOrders {p : ℕ} : Option (Fin p) → ℝ
  | none => 0
  | some _ => 1

theorem graphOrders_valid {X : Type*} [TopologicalSpace X] (M : Model X) :
    M.Orders 0 (fun _ => graphOrders) := by
  intro c _
  constructor
  · rintro (_ | _) <;> simp [graphOrders]
  · have he : (Finset.univ.filter (fun i : Option (Fin c.p) => graphOrders i = 0)) =
        {none} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      cases i <;> simp [graphOrders]
    rw [he, Finset.card_singleton]

/-- In the empty product case this also gives ordinary transverse volume. -/
theorem graphWeight_cancel {p q : ℕ} (s : ℂ) {z : LogSpace p q}
    (hz : ∀ j, z.1 j ≠ 0) :
    independentWeight s graphOrders z * polarDensity z = 1 := by
  have he : independentWeight s graphOrders z =
      ∏ j, ENNReal.ofReal ‖z.1 j‖ ^ 2 := by
    rw [independentWeight, Fintype.prod_option]
    simp only [graphOrders, mul_zero, Real.rpow_zero, one_mul, mul_one, cartesianFibre,
      Real.rpow_two]
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
    exact Finset.prod_congr rfl fun _ _ => ENNReal.ofReal_pow (norm_nonneg _) _
  rw [he, polarDensity, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => ENNReal.mul_inv_cancel
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hz j))).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Li's estimate for a finite, possibly overlapping cover by moving graph pieces.
The multiplicative constants below refer to Lebesgue measure, with no log factor.
The charts may be finite local covers, as in a ramified base change. -/
theorem uniformSkoda_graph_cover {ι : Type*} (M : Model X) (μ : ℂ → Measure X)
    (s : Finset ι) (c : ι → Chart X) (hc : ∀ i ∈ s, c i ∈ M.atlas)
    (U : ι → ℂ → Set X)
    (hcov : ∀ᶠ t in 𝓝[≠] (0 : ℂ), M.fibre t ⊆ ⋃ i ∈ s, U i t)
    (hμ : ∀ i ∈ s, ∃ R C : ℝ, 0 < R ∧ R < 1 ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ f : X → ℝ≥0∞, Measurable f →
        (∫⁻ x in M.fibre t ∩ U i t, f x ∂μ t) ≤
          ENNReal.ofReal C *
            ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧ ‖cartesianFibre (t / (c i).a) z‖ ≤ R ∧
              (c i).map (cartesianFibre (t / (c i).a) z) ∈ U i t},
              f ((c i).map (cartesianFibre (t / (c i).a) z))) :
    M.HasSkodaEstimate μ := by
  refine M.uniform_cover_of_slices (N := M.Normalized) (fun _ hu => hu)
    (fun _ hc => M.uniform_slice_point hc) (graphOrders_valid M) s c hc U hcov ?_
  intro i hi
  obtain ⟨R, C, hR, hR', hC, h⟩ := hμ i hi
  refine ⟨R, C, hR, hR', hC, ?_⟩
  filter_upwards [h] with t ht
  intro f hf
  rw [pow_zero, div_one]
  refine (ht f hf).trans (mul_le_mul_right ?_ _)
  refine lintegral_mono_ae ?_
  have hne : MeasurableSet {z : LogSpace (c i).p (c i).q | ∀ j, z.1 j ≠ 0} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => (isOpen_ne_fun
      ((continuous_apply j).comp continuous_fst) continuous_const).measurableSet
  have ha := ae_restrict_mem (μ := volume) hne
  have hsub : {z : LogSpace (c i).p (c i).q | (∀ j, z.1 j ≠ 0) ∧
      ‖cartesianFibre (t / (c i).a) z‖ ≤ R ∧ (c i).map (cartesianFibre (t / (c i).a) z) ∈ U i t} ⊆
      {z | ∀ j, z.1 j ≠ 0} := fun _ hz => hz.1
  apply Eventually.mono (ha.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  intro z hz
  rw [graphWeight_cancel _ hz, one_mul]

end SmallEigenvalues
