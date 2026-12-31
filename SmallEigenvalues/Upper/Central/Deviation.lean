module

public import SmallEigenvalues.Upper.Central.Barrier

/-!
# Differentiating the product of cutoffs

The absolute error from one and the norm of the derivative are
estimated together. The first part of the estimate pays for the
derivatives of the partition in the central test function.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

@[expose] def deviation (f : V → ℝ) (z : V) : ℝ := |f z - 1| + ‖fderiv ℝ f z‖

theorem deviation_mul {f g : V → ℝ} {z : V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hf' : |f z| ≤ 1) (hg' : |g z| ≤ 1) :
    deviation (fun w => f w * g w) z ≤ deviation f z + deviation g z := by
  have he : |f z * g z - 1| ≤ |f z - 1| + |g z - 1| := by
    rw [show f z * g z - 1 = (f z - 1) + f z * (g z - 1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hf')
  unfold deviation
  rw [fderiv_fun_mul hf hg, add_add_add_comm]
  refine add_le_add he ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, add_comm, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hg')
    (mul_le_of_le_one_left (norm_nonneg _) hf')

theorem deviation_prod {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) {z : V}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z)
    (hb : ∀ i ∈ s, |f i z| ≤ 1) :
    deviation (fun w => ∏ i ∈ s, f i w) z ≤ ∑ i ∈ s, deviation (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deviation]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf hb
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    have hd : DifferentiableAt ℝ (fun w => ∏ i ∈ s, f i w) z :=
      (HasFDerivAt.finsetProd (fun j hj => (hf.2 j hj).hasFDerivAt)).differentiableAt
    apply (deviation_mul hf.1 hd hb.1 _).trans
      (add_le_add le_rfl (ih hf.2 hb.2))
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) hb.2

theorem weighted_deviation {f g : V → ℝ} {z : V}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) {B : ℝ}
    (hf₀ : |f z| ≤ B) (hf₁ : ‖fderiv ℝ f z‖ ≤ B) :
    ‖fderiv ℝ (fun w => f w * (g w - 1)) z‖ ≤ B * deviation g z := by
  rw [fderiv_fun_mul hf (hg.sub_const 1), fderiv_sub_const, deviation, mul_add]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_comm, mul_comm |g z - 1|]
  exact add_le_add (mul_le_mul_of_nonneg_right hf₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hf₀ (norm_nonneg _))

theorem local_c1_bounds {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : V → Y} {z : V} (hf : ContDiffAt ℝ ∞ f z) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w ∧ ‖f w‖ ≤ B ∧
      ‖fderiv ℝ f w‖ ≤ B := by
  let B := ‖f z‖ + ‖fderiv ℝ f z‖ + 1
  have h : ContDiffAt ℝ 1 f z := hf.of_le (by simp)
  have hb : ‖f z‖ < B := by unfold B; linarith [norm_nonneg (fderiv ℝ f z)]
  have hb' : ‖fderiv ℝ f z‖ < B := by unfold B; linarith [norm_nonneg (f z)]
  refine ⟨B, (norm_nonneg _).trans_lt hb, ?_⟩
  filter_upwards [h.eventually (by decide), h.continuousAt.norm.eventually (gt_mem_nhds hb),
    (h.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds hb')] with w hw hw' hw''
  exact ⟨hw.differentiableAt one_ne_zero, le_of_lt hw', le_of_lt hw''⟩

variable {p q : ℕ}

/-- A finite family of bounds which hold for all ε on a neighbourhood
of the same point. The empty sum is included. -/
theorem local_sum_bound {ι : Type*} {z : Ambient p q}
    (s : Finset ι) (g : ι → ℝ → Ambient p q → ℝ)
    (h : ∀ i ∈ s, ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      g i ε w ≤ B * barrier ε w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∑ i ∈ s, g i ε w) ≤ C * barrier ε w := by
  classical
  choose! B hb hB using h
  have ht := Finset.sum_nonneg (s := s) fun i hi => (hb i hi).le
  refine ⟨1 + ∑ i ∈ s, B i, by positivity, ?_⟩
  filter_upwards [(eventually_all_finset s).mpr hB] with w hw
  intro ε hε h₁
  rw [add_mul, Finset.sum_mul]
  exact (Finset.sum_le_sum fun i hi => hw i hi ε hε h₁).trans
    (le_add_of_nonneg_left (mul_nonneg zero_le_one (barrier_pos hε h₁ w).le))

theorem deviation_radial {g : Ambient p q → ℂ} {z : Ambient p q}
    (hg : ContDiffAt ℝ ∞ g z) {C : ℝ} (hC : 0 < C)
    (hc : ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 → majorant ε (g w) ≤ C * barrier ε w) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 z, ∀ ε : ℝ, 0 < ε → ε < 1 →
      deviation (radial ε ∘ g) w ≤ B * barrier ε w := by
  obtain ⟨M, hM, hm⟩ := local_c1_bounds hg
  obtain ⟨A, hA, ha⟩ := radial_derivative
  refine ⟨(2 + A * M) * C, by positivity, ?_⟩
  filter_upwards [hm, hc] with w hw hw'
  intro ε hε h₁
  rw [deviation, fderiv_comp w ((radial_smooth hε h₁).differentiable (by simp) _) hw.1,
    Function.comp_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (radial_le_one _ _)), mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw' ε hε h₁) (by positivity))
  rw [add_mul, mul_right_comm A]
  exact add_le_add (radial_error hε h₁ _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (ha _ hε h₁ _) hw.2.2 (norm_nonneg _) (mul_nonneg hA.le (majorant_pos hε h₁ _).le)))

end SmallEigenvalues.Upper
