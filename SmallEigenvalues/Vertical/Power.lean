module

public import SmallEigenvalues.Vertical.Number
public import SmallEigenvalues.Central.Factor
import Mathlib.Tactic

/-!
# Vanishing to a prescribed vertical order

On a graph the first surviving vertical derivative detects the unit in
a power factorization. We also use this for transverse coordinates
whose d-th power equals the original map.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Vertical

open Central

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F G : A × ℂ → ℂ} {x z : A} {a b v : ℂ} {n k d : ℕ} {R r C : ℝ}

variable {f g h : ℂ → ℂ}

theorem at_power (hg : AnalyticAt ℂ g b) (hb : g b = 0) (hh : AnalyticAt ℂ h b)
    (he : ∀ᶠ v in 𝓝 b, f v = g v ^ d * h v) :
    iteratedDeriv d f b = (d.factorial : ℂ) * deriv g b ^ d * h b := by
  induction d generalizing h f with
  | zero =>
    rw [iteratedDeriv_zero, he.self_of_nhds]
    simp
  | succ d ih =>
    let H := fun v => ((d + 1 : ℕ) : ℂ) * deriv g v * h v + g v * deriv h v
    have ha : AnalyticAt ℂ H b :=
      ((analyticAt_const.fun_mul hg.deriv).fun_mul hh).fun_add (hg.fun_mul hh.deriv)
    have hv : ∀ᶠ v in 𝓝 b, deriv f v = g v ^ d * H v := by
      have hf : f =ᶠ[𝓝 b] fun v => g v ^ (d + 1) * h v := he
      filter_upwards [hf.deriv, hg.eventually_analyticAt, hh.eventually_analyticAt]
        with v hv hg' hh'
      rw [hv, deriv_fun_mul (hg'.differentiableAt.fun_pow _) hh'.differentiableAt,
        deriv_fun_pow hg'.differentiableAt, Nat.add_sub_cancel, pow_succ]
      unfold H
      ring
    rw [iteratedDeriv_succ', ih ha hv]
    unfold H
    rw [hb, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

theorem at_branch (hg : AnalyticAt ℂ g b) (hb : g b = 0)
    (he : ∀ᶠ v in 𝓝 b, f v = g v ^ d) :
    iteratedDeriv d f b = (d.factorial : ℂ) * deriv g b ^ d := by
  simpa using at_power (f := f) (d := d) hg hb (analyticAt_const (v := (1 : ℂ)))
    (by simpa using he)

theorem below (hg : AnalyticAt ℂ g b) (hb : g b = 0)
    (he : ∀ᶠ v in 𝓝 b, f v = g v ^ d) (hk : k < d) :
    iteratedDeriv k f b = 0 := by
  have hh := hg.fun_pow (d - k)
  rw [at_power hg hb hh, hb, zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero]
  filter_upwards [he] with v hv
  rw [← pow_add, Nat.add_sub_of_le hk.le, hv]

omit [NormedAddCommGroup A] [NormedSpace ℂ A] in
theorem next (F : A × ℂ → ℂ) (k : ℕ) : vertical 1 (vertical k F) = vertical (k + 1) F := by
  funext p
  rw [vertical_succ (F := F) k]
  simp only [vertical, iteratedDeriv_one]

theorem vertical_value {a : A → ℂ} {H : A × ℂ → ℂ}
    (ha : a x = b) (hh : AnalyticAt ℂ H (x, b))
    (he : ∀ᶠ p in 𝓝 (x, b), F p = (p.2 - a p.1) ^ d * H p) :
    vertical d F (x, b) = (d.factorial : ℂ) * H (x, b) := by
  have ht : ∀ᶠ v in 𝓝 b, F (x, v) = (v - a x) ^ d * H (x, v) :=
    (show ContinuousAt (fun v => (x, v)) b from continuousAt_const.prodMk continuousAt_id).eventually he
  have hd : deriv (fun v => v - a x) b = 1 := ((hasDerivAt_id' b).sub_const _).deriv
  simpa only [vertical, hd, one_pow, mul_one] using at_power (f := fun v => F (x, v))
    (g := fun v => v - a x) (analyticAt_id.fun_sub analyticAt_const) (sub_eq_zero.mpr ha.symm)
    (analytic_slice hh) (d := d) ht

end SmallEigenvalues.Vertical
