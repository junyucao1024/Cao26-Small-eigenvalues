module

public import SmallEigenvalues.Vertical.Number
import Mathlib.Tactic

/-!
# A bound at coalescing vertical roots

At a multiple zero the germ of (f′)² is divisible by f. Subtract the
same multiple of G on nearby vertical lines. The difference vanishes
on the original line and is locally Lipschitz in the parameter.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Vertical

open Central

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F G : A × ℂ → ℂ} {x z : A} {a b v : ℂ} {n k d : ℕ} {R r C : ℝ}

theorem derivative_square {f : ℂ → ℂ} (ha : AnalyticAt ℂ f b) (hz : f b = 0)
    (hv : deriv f b = 0) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p b ∧ ∀ᶠ v in 𝓝 b, deriv f v ^ 2 = f v * p v := by
  by_cases hn : ∀ᶠ v in 𝓝 b, deriv f v = 0
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [hn] with v h using by simp [h]
  obtain ⟨k, q, hq, hq', he⟩ := ha.deriv.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have ho := ha.deriv.analyticOrderAt_eq_natCast.mpr ⟨q, hq, hq', he⟩
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega, Nat.cast_zero] at ho
    exact (ha.deriv.analyticOrderAt_eq_zero.mp ho) hv
  have hf : analyticOrderAt f b = ((k + 1 : ℕ) : ℕ∞) := by
    rw [Nat.cast_add_one, analyticOrderAt_deriv_eq_iff ha hz]
    exact ho
  obtain ⟨u, hu, hu', he'⟩ := ha.analyticOrderAt_eq_natCast.mp hf
  refine ⟨fun v => (v - b) ^ (k - 1) * q v ^ 2 / u v,
    ((((analyticAt_id.fun_sub analyticAt_const).fun_pow _).fun_mul
      (hq.fun_pow _)).fun_div hu hu'), ?_⟩
  filter_upwards [he, he', hu.continuousAt.eventually_ne hu'] with v hv hv' h₀
  rw [hv, hv', smul_eq_mul, smul_eq_mul, mul_pow, ← pow_mul,
    show k * 2 = (k + 1) + (k - 1) by omega, pow_add]
  field_simp

theorem collision (ha : AnalyticAt ℂ G (x, b)) (hz : G (x, b) = 0)
    (hv : vertical 1 G (x, b) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (x, b), G p = 0 →
      ‖vertical 1 G p‖ ^ 2 ≤ C * ‖p.1 - x‖ := by
  have he (v : ℂ) : vertical 1 G (x, v) = deriv (fun z => G (x, z)) v := by
    simp only [vertical, iteratedDeriv_one]
  obtain ⟨q, hq, hh⟩ := derivative_square (analytic_slice ha) hz ((he b).symm.trans hv)
  let H (p : A × ℂ) := vertical 1 G p ^ 2 - G p * q p.2
  have hH : AnalyticAt ℂ H (x, b) :=
    ((analytic_vertical 1 ha).fun_pow _).fun_sub (ha.fun_mul (hq.comp analyticAt_snd))
  obtain ⟨C, U, hu, hc⟩ := (hH.contDiffAt (n := 1)).exists_lipschitzOnWith
  refine ⟨C + 1, by positivity, ?_⟩
  have ht : ContinuousAt (fun w : A × ℂ => (x, w.2)) (x, b) :=
    continuousAt_const.prodMk continuousAt_snd
  filter_upwards [hu, ht.eventually hu, continuousAt_snd.eventually hh] with p hp hp' hm h₀
  have hl := hc.dist_le_mul p hp (x, p.2) hp'
  have h₁ : H (x, p.2) = 0 := by simp only [H, he, hm, sub_self]
  rw [h₁, dist_zero_right, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
    dist_eq_norm] at hl
  simp only [H, h₀, zero_mul, sub_zero, norm_pow] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end SmallEigenvalues.Vertical
