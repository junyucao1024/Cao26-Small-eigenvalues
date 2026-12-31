module

public import SmallEigenvalues.Lower.Comparison
import Mathlib.Tactic

/-!
# A uniform Poisson estimate from exponential integrability

Only a smooth positive density is used in the auxiliary equation. In
particular the proof needs no uniform bound for the Sobolev or Poincaré
constants of the family. The Laplacian here is the trace Laplacian.
-/

public section
noncomputable section

open Set MeasureTheory SmallEigenvalues.Iteration
open scoped ContDiff Manifold

namespace SmallEigenvalues

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- A smooth exponential moment, with `L` measuring the scale of the
background form. The total mass appears on both sides. -/
@[expose] def SkodaMoment (g : KahlerForm n M) (L α A : ℝ) : Prop :=
  ∀ ψ : M → ℝ, g.IsPotential ψ → (∀ x, ψ x ≤ 0) → (∃ x, ψ x = 0) →
    (∫ x, Real.exp (-α * (ψ x / L)) ∂g.volume) ≤ A * g.volume.real univ

namespace Auxiliary

variable {g : KahlerForm n M} {L α A K b : ℝ} {u : M → ℝ}

/-- At level `k`, the comparison costs a multiple of `4^(-k)`. -/
@[expose] def coefficient (α K L : ℝ) (k : ℕ) : ℝ :=
  α / (16 * K) / (L * 4^k)

theorem exponent_bound (hK : 0 < K) (hL : 0 < L) (k : ℕ) {v : ℝ}
    (hv : coefficient α K L k * v ≤ -width k) :
    K * 2^k ≤ -α * (v / L) := by
  have he : 16 * K * (4:ℝ)^k * width k = K * 2^k := by
    unfold width
    rw [show (4:ℝ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num]
    field_simp
  rw [← he]
  have h := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16 * K * (4:ℝ)^k)
  rw [mul_neg, ← neg_le_neg_iff, neg_neg] at h
  refine h.trans_eq ?_
  unfold coefficient
  field_simp

variable [Nonempty M]

theorem tail_step (hn : 0 < n) (hsol : g.MongeAmpereSolvable)
    (hL : 0 < L) (hα : 0 < α) (hK : 0 < K) (hs : SkodaMoment g L α A)
    (hu : Smooth n u) (hb : ∀ x, -b ≤ g.laplacian u x)
    (hsmall : b * L < α / (16 * K) * traceGain n)
    (k : ℕ) (h : (3/2) * (4^k)^n * tailVolume g.volume u (level k) ≤ g.volume.real univ) :
    Real.exp (K * 2^k) * tailVolume g.volume u (level (k + 1)) ≤
      A * g.volume.real univ := by
  have hq : 1 ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
  obtain ⟨ψ, hψ, h0, hmax, hd⟩ := exists_auxiliary hn hsol hu (width_pos k) hq h
  let a := coefficient α K L k
  have ha : 0 < a := by unfold a coefficient; positivity
  have hc : ∀ x, u x + a * ψ x ≤ level k + width k := by
    apply comparison hu hψ h0 hb ha
    intro x hx
    calc
      b < α / (16 * K) * traceGain n / L := (lt_div_iff₀ hL).mpr hsmall
      _ = a * (traceGain n * 4^k) := by unfold a coefficient; field_simp
      _ ≤ a * g.laplacian ψ x := mul_le_mul_of_nonneg_left (hd x hx) ha.le
  have hf : Continuous fun x => Real.exp (-α * (ψ x / L)) :=
    (continuous_const.mul (hψ.1.continuous.div_const L)).rexp
  refine le_trans (tailVolume_mul_le g.volume u hu.continuous hf (fun _ => (Real.exp_pos _).le)
    ?_) (hs ψ hψ h0 hmax)
  intro x hx
  rw [level_succ] at hx
  exact Real.exp_le_exp.mpr (exponent_bound hK hL k (v := ψ x)
    (show a * ψ x ≤ -width k by linarith [hc x]))

/-- Normalize so that the largest absolute value occurs at a maximum. -/
theorem peak_estimate (hn : 0 < n) (hsol : g.MongeAmpereSolvable)
    (hL : 0 < L) (hα : 0 < α) (hA : 0 < A) (hs : SkodaMoment g L α A)
    (hK : 0 < K) (h₁ : (4:ℝ)^n ≤ Real.exp K) (h₂ : (3/2) * 4^n * A ≤ Real.exp K)
    (hu : Smooth n u) (hlo : ∀ x, -1 ≤ u x) (hpeak : ∃ x, u x = 1)
    (hz : ∫ x, u x ∂g.volume = 0) (hb : ∀ x, -b ≤ g.laplacian u x) :
    α / (16 * K) * traceGain n ≤ b * L := by
  by_contra! hsmall
  obtain ⟨x, hx⟩ := hpeak
  exact impossible hn hA hK h₁ h₂ (tailVolume g.volume u) (antitone_tailVolume _ _)
    (tailVolume_pos _ _ hu.continuous ⟨x, by rw [hx]; norm_num⟩)
    (tailVolume_half_le _ _ hu.continuous hlo hz)
    (tail_step hn hsol hL hα hK hs hu hb hsmall)

theorem poisson_estimate (hn : 0 < n) (hsol : g.MongeAmpereSolvable)
    (hL : 0 < L) (hα : 0 < α) (hA : 0 < A) (hs : SkodaMoment g L α A)
    (hK : 0 < K) (h₁ : (4:ℝ)^n ≤ Real.exp K) (h₂ : (3/2) * 4^n * A ≤ Real.exp K)
    (hu : Smooth n u) (hz : ∫ x, u x ∂g.volume = 0)
    (hb : ∀ x, |g.laplacian u x| ≤ b) :
    ∀ x, α / (16 * K) * traceGain n * |u x| ≤ b * L := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.continuous.abs.continuousOn
  have hm (x : M) : |u x| ≤ |u y| := hy (mem_univ x)
  have hc := mul_pos (div_pos hα (by positivity : 0 < 16 * K)) (traceGain_pos hn)
  by_cases h : u y = 0
  · intro x
    have h0 : u x = 0 := abs_nonpos_iff.mp (by simpa [h] using hm x)
    simpa only [h0, abs_zero, mul_zero] using
      (mul_nonneg ((abs_nonneg _).trans (hb y)) hL.le)
  let c := (u y)⁻¹
  have hcy : |c| * |u y| = 1 := by
    unfold c
    rw [abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr h)]
  have hle (x : M) : |c * u x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hm x) (abs_nonneg c)).trans_eq hcy
  have hz' : ∫ x, (c • u) x ∂g.volume = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hz, mul_zero]
  have hb' (x : M) : -(|c| * b) ≤ g.laplacian (c • u) x := by
    rw [KahlerForm.laplacian_smul hu, Pi.smul_apply, smul_eq_mul]
    apply (abs_le.mp _).1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  have he := peak_estimate hn hsol hL hα hA hs hK h₁ h₂ (hu.smul c)
    (fun x => (abs_le.mp (hle x)).1) ⟨y, inv_mul_cancel₀ h⟩ hz' hb'
  intro x
  calc
    _ ≤ α / (16 * K) * traceGain n * |u y| := mul_le_mul_of_nonneg_left (hm x) hc.le
    _ ≤ |c| * b * L * |u y| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ = b * L := by
      rw [show |c| * b * L * |u y| = |c| * |u y| * (b * L) by ring, hcy, one_mul]

end Auxiliary
end SmallEigenvalues
