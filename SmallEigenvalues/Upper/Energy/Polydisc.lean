module

public import SmallEigenvalues.Upper.Energy.Plane
public import SmallEigenvalues.Upper.Central.Barrier

/-!
# Integrating the gradient bound over a polydisc

Use Fubini on the independent variables of one graph. The transverse
variables only contribute the volume of a fixed polydisc. The estimate
includes p = 0, where the sum of branch contributions is empty.
-/

public section
noncomputable section

open Set Metric MeasureTheory Real UniformSkoda
open scoped ENNReal

namespace SmallEigenvalues.Upper

variable {p q : ℕ} {ε : ℝ}

theorem disc_coordinate (j : Fin p) (f : ℂ → ℝ) :
    (∫ z in closedBall (0 : Fin p → ℂ) 1, f (z j)) =
      (∫ u in closedBall (0 : ℂ) 1, f u) * volume.real (closedBall (0:ℂ) 1) ^ (p - 1) := by
  let g := fun k : Fin p => if k = j then f else fun _ => (1 : ℝ)
  have hg (z : Fin p → ℂ) : f (z j) = ∏ k, g k (z k) := by
    rw [Finset.prod_eq_single j]
    · simp [g]
    · exact fun k _ hk => by simp [g, hk]
    · simp
  let μ := (volume : Measure ℂ).restrict (closedBall 0 1)
  have he : (volume : Measure (Fin p → ℂ)).restrict (closedBall 0 1) =
      Measure.pi (fun _ : Fin p => μ) := by
    rw [volume_pi, closedBall_pi _ zero_le_one, Measure.restrict_pi_pi]
    rfl
  simp_rw [hg]
  rw [he, integral_fintype_prod_eq_prod (E := fun _ : Fin p => ℂ) g,
    ← Finset.mul_prod_erase Finset.univ (fun k => ∫ u, g k u ∂μ) (Finset.mem_univ j)]
  congr 1
  · simp only [g, ite_true, μ]
  · calc
      _ = ∏ _k ∈ Finset.univ.erase j, volume.real (closedBall (0:ℂ) 1) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        simp [g, (Finset.mem_erase.mp hk).1, integral_const, μ, measureReal_def]
      _ = _ := by simp [Finset.card_erase_of_mem]

theorem log_coordinate (q : ℕ) (j : Fin p) (f : ℂ → ℝ) :
    (∫ z in closedBall (0 : LogSpace p q) 1, f (z.1 j)) =
      volume.real (closedBall (0 : Fin q → ℂ) 1) *
      ((∫ u in closedBall (0 : ℂ) 1, f u) * volume.real (closedBall (0:ℂ) 1) ^ (p - 1)) := by
  have he : closedBall (0 : LogSpace p q) 1 =
      closedBall 0 1 ×ˢ closedBall 0 1 := (closedBall_prod_same _ _ _).symm
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst
    (fun z : Fin p → ℂ => f (z j)), smul_eq_mul, disc_coordinate j f]
  simp [measureReal_def]

/-- The majorant in Cartesian independent coordinates. -/
@[expose] def independent (ε : ℝ) (z : LogSpace p q) : ℝ :=
  majorant ε 1 + ∑ j, majorant ε (z.1 j)

theorem independent_nonneg (hε : 0 < ε) (h₁ : ε < 1) (z : LogSpace p q) :
    0 ≤ independent ε z :=
  add_nonneg (majorant_pos hε h₁ _).le
    (Finset.sum_nonneg fun _ _ => (majorant_pos hε h₁ _).le)

theorem continuous_independent (p q : ℕ) (hε : 0 < ε) (h₁ : ε < 1) :
    Continuous (independent (p := p) (q := q) ε) :=
  continuous_const.add (continuous_finsetSum _ fun i _ =>
    (continuous_majorant hε h₁).comp ((continuous_apply i).comp continuous_fst))

theorem independent_sq_le (ε : ℝ) (z : LogSpace p q) :
    independent ε z ^ 2 ≤ (p + 1 : ℝ) *
      (majorant ε 1 ^ 2 + ∑ j, majorant ε (z.1 j) ^ 2) := by
  let f : Option (Fin p) → ℝ := fun k => Option.elim k (majorant ε 1) (fun i => majorant ε (z.1 i))
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) f
  simpa [independent, Fintype.sum_option, f] using h

theorem const_estimate (hε : 0 < ε) (h₁ : ε < 1) (hL : 1 ≤ -log ε) :
    majorant ε 1 ^ 2 ≤ 1 / (-log ε) := by
  have hl := neg_pos.mpr (log_neg hε h₁)
  rw [majorant, norm_one, max_eq_right h₁.le, mul_one, div_pow, one_pow]
  exact one_div_le_one_div_of_le hl (by nlinarith)

theorem independent_estimate (p q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ -log ε →
      (∫ z in closedBall (0 : LogSpace p q) 1, independent ε z ^ 2) ≤ B / (-log ε) := by
  let U := closedBall (0 : LogSpace p q) 1
  let V := volume.real (closedBall (0 : Fin q → ℂ) 1)
  let H := volume.real (closedBall (0:ℂ) 1) ^ (p - 1)
  have hv : 0 ≤ V := measureReal_nonneg
  have hh : 0 ≤ H := pow_nonneg measureReal_nonneg _
  have hu : 0 ≤ volume.real U := measureReal_nonneg
  let C := V * ((3 * π) * H)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨1 + (p + 1 : ℝ) * (volume.real U + p * C), by positivity, ?_⟩
  intro ε hε h₁ hL
  let L := -log ε
  have hl : 0 < L := neg_pos.mpr (log_neg hε h₁)
  let g := fun (j : Fin p) (z : LogSpace p q) => majorant ε (z.1 j) ^ 2
  have hg (j) : Continuous (g j) :=
    ((continuous_majorant hε h₁).comp ((continuous_apply j).comp continuous_fst)).pow 2
  have hU : IsCompact U := isCompact_closedBall _ _
  have hi (j) : IntegrableOn (g j) U := (hg j).continuousOn.integrableOn_compact hU
  have hj (j) : (∫ z in U, g j z) ≤ C / L := by
    apply (log_coordinate q j (fun u => majorant ε u ^ 2)).le.trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (disc_majorant_estimate hε h₁ hL) hh) hv).trans_eq
    unfold C L
    ring
  have hs : IntegrableOn (fun z => ∑ j, g j z) U :=
    (continuous_finsetSum _ fun j _ => hg j).continuousOn.integrableOn_compact hU
  have hk : IntegrableOn (fun _ => majorant ε 1 ^ 2) U :=
    continuousOn_const.integrableOn_compact hU
  calc
    _ ≤ ∫ z in U, (p + 1 : ℝ) * (majorant ε 1 ^ 2 + ∑ j, g j z) :=
      setIntegral_mono_on (((continuous_independent p q hε h₁).pow 2).continuousOn.integrableOn_compact hU)
        ((continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => hg j))).continuousOn.integrableOn_compact hU)
        hU.measurableSet (fun z _ => independent_sq_le ε z)
    _ = (p + 1 : ℝ) * (volume.real U * majorant ε 1 ^ 2 + ∑ j, ∫ z in U, g j z) := by
      rw [integral_const_mul, integral_add hk hs, setIntegral_const, smul_eq_mul,
        integral_finsetSum _ (fun j _ => hi j)]
    _ ≤ (p + 1 : ℝ) * (volume.real U * (1 / L) + ∑ _j : Fin p, C / L) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (const_estimate hε h₁ hL) hu) (Finset.sum_le_sum fun j _ => hj j)) (by positivity)
    _ = (p + 1 : ℝ) * (volume.real U + p * C) / L := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le

theorem independent_lintegral (p q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → 1 ≤ -log ε →
      ∀ A : ℝ, 0 ≤ A →
      (∫⁻ z in closedBall (0 : LogSpace p q) 1, ENNReal.ofReal A *
        ENNReal.ofReal (independent ε z ^ 2)) ≤ ENNReal.ofReal (A * B / (-log ε)) := by
  obtain ⟨B, hB, hb⟩ := independent_estimate p q
  refine ⟨B, hB, fun ε hε h₁ hL A hA => ?_⟩
  have hint : IntegrableOn (fun u : LogSpace p q => independent ε u ^ 2)
      (closedBall 0 1) :=
    ((continuous_independent _ _ hε h₁).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul hA, mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb ε hε h₁ hL) hA)

theorem integral_finite_union {Y ι : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (s : Finset ι) (U : ι → Set Y) (f : Y → ℝ≥0∞) :
    (∫⁻ y in ⋃ i ∈ s, U i, f y ∂μ) ≤ ∑ i ∈ s, ∫⁻ y in U i, f y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

end SmallEigenvalues.Upper
