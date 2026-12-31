module

public import SmallEigenvalues.Heat.Low

/-!
# From the fibre Sobolev inequality to Nash's inequality

Interpolate between L¹ and L^(2ν), and raise to the power (2ν−1)/ν.
For complex curves the chosen finite exponent gives α = 1/2. In
higher dimensions α = 1/n. Both suffice at positive heat times.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {N m k : ℕ} {B : Eigenbasis g} {S c γ U t : ℝ} {x y : M}

@[expose] def order (n : ℕ) := 1 - (exponent n)⁻¹

theorem order_pos (hn : 0 < n) : 0 < order n :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (exponent_gt hn))

theorem order_lt (hn : 0 < n) : order n < 1 :=
  sub_lt_self _ (inv_pos.mpr (exponent_pos hn))

@[expose] def mass (g : KahlerForm n M) (f : M → ℝ) := ∫ x, |f x| ∂g.volume

omit [BorelSpace M] in
theorem mass_nonneg (g : KahlerForm n M) (f : M → ℝ) : 0 ≤ mass g f :=
  integral_nonneg fun x => abs_nonneg (f x)

omit [BorelSpace M] in
theorem sq_nonnegative (g : KahlerForm n M) (f : M → ℝ) : 0 ≤ pair g f f :=
  integral_nonneg fun x => mul_self_nonneg (f x)

private theorem power_lp (g : KahlerForm n M) (hu : Continuous u) (ha : 0 ≤ α) (p : ℝ) :
    MemLp (fun x => |u x| ^ α) (ENNReal.ofReal p) g.volume :=
  (hu.abs.rpow_const fun _ => Or.inr ha).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem interpolate (g : KahlerForm n M) {ν p q : ℝ} (hν : 1 < ν)
    (hpq : p.HolderConjugate q) (hp : p = 2 * ν - 1) (hu : Continuous u) :
    pair g u u ≤ moment g u (2 * ν) ^ p⁻¹ * mass g u ^ q⁻¹ := by
  have ha : 0 < p := hpq.pos
  have hb : 0 < q := hpq.symm.pos
  have h : 2 * ν / p + q⁻¹ = 2 := by
    rw [show 2 * ν = p + 1 by linarith, add_div, div_self ha.ne', one_div]
    linarith [hpq.inv_add_inv_eq_one]
  have hm := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg (u x)) _)
    (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg (u x)) _)
    (power_lp g hu (show 0 ≤ 2 * ν / p by positivity) p)
    (power_lp g hu (show 0 ≤ q⁻¹ by positivity) q)
  have he (x : M) : |u x| ^ (2 * ν / p) * |u x| ^ q⁻¹ = u x * u x := by
    rw [← rpow_add_of_nonneg (abs_nonneg _) (by positivity) (by positivity), h,
      rpow_two, sq_abs, sq]
  simp only [he, ← rpow_mul (abs_nonneg _), div_mul_cancel₀ _ ha.ne',
    inv_mul_cancel₀ hb.ne', rpow_one, one_div] at hm
  exact hm

theorem nash (hn : 0 < n) (hS : Holds g (S ^ 2)) (hu : Smooth n u) :
    pair g u u ^ (1 + order n) ≤ S ^ 2 * energy g u * mass g u ^ (2 * order n) := by
  let ν := exponent n
  let p := 2 * ν - 1
  let q := conjExponent p
  have hν : 1 < ν := exponent_gt hn
  have hp : 1 < p := by dsimp [p]; linarith
  have hpq : p.HolderConjugate q := .conjExponent hp
  have ha : 1 + order n = p / ν := by
    change 1 + (1 - ν⁻¹) = (2 * ν - 1) / ν
    field_simp
    ring
  have hb : p⁻¹ * (1 + order n) = ν⁻¹ := by
    rw [ha]
    field_simp
  have hc : q⁻¹ * (1 + order n) = 2 * order n := by
    have he := hpq.inv_add_inv_eq_one
    change p⁻¹ * (1 + (1 - ν⁻¹)) = ν⁻¹ at hb
    change q⁻¹ * (1 + (1 - ν⁻¹)) = 2 * (1 - ν⁻¹)
    rw [show q⁻¹ = 1 - p⁻¹ by linarith]
    linarith
  have ht := interpolate g hν hpq rfl hu.continuous
  have hw := rpow_le_rpow (sq_nonnegative g u) ht (add_nonneg zero_le_one (order_pos hn).le)
  rw [mul_rpow (rpow_nonneg (moment_nonneg _ _ _) _) (rpow_nonneg (mass_nonneg _ _) _),
    ← rpow_mul (moment_nonneg _ _ _), ← rpow_mul (mass_nonneg _ _), hb, hc] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (hS u hu) (rpow_nonneg (mass_nonneg _ _) _))

end SmallEigenvalues.Heat
