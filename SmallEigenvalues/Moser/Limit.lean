module

public import SmallEigenvalues.Moser.Power
public import SmallEigenvalues.Moser.Product

/-!
# The pointwise Moser estimate

Pass to the supremum using the positive measure of every nonempty
open set. At the end send the regularization parameter to zero in the
initial second moment, without differentiating an absolute value.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Moser

open Fibre Real SmallEigenvalues.Sobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable {ε p a c C t ν σ : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

private theorem lower (hε : 0 < ε) (hp : 0 < p) (hu : Smooth n u) (ht : 0 < t)
    (g : KahlerForm n M) :
    g.volume.real {x | t < u x ^ 2} ^ p⁻¹ * t ≤ mass g ε p u ^ p⁻¹ := by
  let W := {x | t < u x ^ 2}
  have hw : IsOpen W := isOpen_lt continuous_const (hu.continuous.pow 2)
  have hv : Integrable (fun x => weight ε p (u x)) g.volume :=
    Poisson.integrable g ((weight_smooth hε p).continuous.comp hu.continuous)
  have hh : (∫ _ in W, t ^ p ∂g.volume) ≤ ∫ x in W, weight ε p (u x) ∂g.volume := by
    apply setIntegral_mono_on (integrable_const _) hv.integrableOn hw.measurableSet
    intro x hx
    exact rpow_le_rpow ht.le ((show t < u x ^ 2 from hx).le.trans
      (le_add_of_nonneg_right (sq_nonneg _))) hp.le
  rw [setIntegral_const, smul_eq_mul] at hh
  have h := rpow_le_rpow (mul_nonneg measureReal_nonneg (by positivity))
    (hh.trans (setIntegral_le_integral hv (Eventually.of_forall fun x => (weight_pos hε p (u x)).le)))
    (inv_pos.mpr hp).le
  rw [mul_rpow measureReal_nonneg (by positivity), ← rpow_mul ht.le, mul_inv_cancel₀ hp.ne',
    rpow_one] at h
  exact h

theorem supremum (hν : 1 < ν) (hε : 0 < ε) (hu : Smooth n u) (hc : 0 ≤ C)
    (h : ∀ k : ℕ, mass g ε (ν ^ k) u ^ (ν ^ k)⁻¹ ≤ C) (x : M) : u x ^ 2 ≤ C := by
  by_contra! he
  obtain ⟨t, ht, hx⟩ := exists_between he
  let W := {y | t < u y ^ 2}
  have hw : IsOpen W := isOpen_lt continuous_const (hu.continuous.pow 2)
  have hm : 0 < g.volume.real W :=
    ENNReal.toReal_pos (hw.measure_pos g.volume ⟨x, hx⟩).ne' (measure_ne_top _ _)
  have h₁ : Tendsto (fun k : ℕ => (ν ^ k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hν)
  have h₂ : Tendsto (fun k : ℕ => g.volume.real W ^ (ν ^ k)⁻¹ * t) atTop (𝓝 t) := by
    simpa only [rpow_zero, one_mul] using
      ((tendsto_const_nhds (x := g.volume.real W)).rpow h₁ (.inl hm.ne')).mul_const t
  have hv := zero_lt_one.trans hν
  exact ht.not_ge (le_of_tendsto h₂ (Eventually.of_forall fun k =>
    (lower hε (pow_pos hv k) hu (hc.trans_lt ht) g).trans (h k)))

/-- Petersen's iteration, in the positive complex Laplacian convention.
A zero eigenvalue is allowed. -/
theorem pointwise (hn : 0 < n) (hc : 1 ≤ C) (ha : a ≤ b) (hb : 0 ≤ b)
    (hu : IsEigenfunction g a u) (hS : Holds g (C ^ 2)) (x : M) :
    |u x| ≤ factor (exponent n) C b * √(∫ y, u y ^ 2 ∂g.volume) := by
  let I := ∫ y, u y ^ 2 ∂g.volume
  let F := factor (exponent n) C b
  have hI : 0 ≤ I := integral_nonneg fun y => sq_nonneg (u y)
  have hf : 0 < F := factor_pos _ (zero_lt_one.trans_le hc) _
  have h (ε : ℝ) (hε : 0 < ε) : u x ^ 2 ≤ F ^ 2 * (I + g.volume.real univ * ε ^ 2) := by
    have h0 := iterate (exponent_gt hn) hc hb (fun p => mass g ε p u)
      (fun p => mass_nonneg _ hε p _) (fun _ hp => recurrence hε hp ha hb hu hS)
    have h1 : mass g ε 1 u = I + g.volume.real univ * ε ^ 2 := by
      have hi : Integrable (fun y => u y ^ 2) g.volume := Poisson.integrable g (hu.1.continuous.pow 2)
      simp only [mass, weight, rpow_one]
      rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul]
    apply supremum (exponent_gt hn) hε hu.1
      (show 0 ≤ F ^ 2 * (I + g.volume.real univ * ε ^ 2) by positivity) _ x (g := g)
    intro k
    rw [← h1]
    exact h0 k
  have ht : Tendsto (fun ε : ℝ => F ^ 2 * (I + g.volume.real univ * ε ^ 2))
      (𝓝[>] 0) (𝓝 (F ^ 2 * I)) := by
    have h₁ : ContinuousAt (fun ε : ℝ => F ^ 2 * (I + g.volume.real univ * ε ^ 2)) 0 := by
      fun_prop
    simpa using h₁.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
  apply le_of_sq_le_sq _ (mul_nonneg hf.le (sqrt_nonneg I))
  rw [sq_abs, mul_pow, sq_sqrt hI]
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

end SmallEigenvalues.Moser
