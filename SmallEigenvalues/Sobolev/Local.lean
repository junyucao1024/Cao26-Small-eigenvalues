module

public import SmallEigenvalues.Sobolev.Level
public import SmallEigenvalues.Sobolev.Dyadic
import Mathlib.Tactic

/-!
# Sobolev inequality in an ambient coordinate patch

As in the local Michael–Simon argument, bound the measure of a level
set by integrating a first derivative on the adjacent shell. Summing
and using Cauchy–Schwarz gives the critical exponent for real dimension
at least four, and exponent four for real surfaces.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : M → E} {x y : M} {U : Set E} {W V : Set M} {K r : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {B : ℝ} {S : Set M}

variable {T C r : ℝ}

@[expose] def levelFactor (n : ℕ) (K B : ℝ) :=
  meanFactor n K * (2 * B * 2 ^ (2 * n - 1) + 1) / (densityFactor n K / 2)

theorem levelFactor_pos (n : ℕ) (hk : 0 < K) (hb : 0 < B) : 0 < levelFactor n K B := by
  have h1 := meanFactor_pos n hk
  have h2 := densityFactor_pos n hk
  unfold levelFactor
  positivity

namespace Patch

variable (h : Patch g φ U z W K) (hv : IsOpen V) (hv' : V ⊆ W)
    (hb : 0 < B) (hg : Growth g.volume z V (2 * n) B)
    (hu : Smooth n u) (hw : tsupport u ⊆ V)
include h hv hv' hb hg hu hw

theorem level_bound (t : ℝ) (ht : 0 < t) :
    g.volume.real (tail u t) ≤ levelFactor n K B *
      (g.volume.real (tail u t) ^ ((↑(2 * n : ℕ) : ℝ)⁻¹) *
        ∫ y, grad g (trunc t ∘ u) y ∂g.volume) := by
  have hs : Smooth n (trunc t ∘ u) := (trunc_smooth t).comp_contMDiff hu
  have ha := tail_closed hu.continuous t
  have hj := (tail_supported u ht).trans hw
  have hm := (trunc_support u t).trans hw
  have hc := levelFactor_pos n h.bound.pos hb
  rcases (measureReal_nonneg (μ := g.volume) (s := tail u t)).eq_or_lt with he | he
  · rw [← he]
    have : 0 ≤ ∫ y, grad g (trunc t ∘ u) y ∂g.volume := integral_nonneg (grad_nonneg _ _)
    positivity
  obtain ⟨r, hr, hl⟩ := h.level_radius ha.isCompact (hj.trans hv') hs
    (fun y => Real.smoothTransition.nonneg _) (hm.trans hv') (fun x hx =>
      (hu.continuous.continuousAt (x := x)).eventually (trunc_one ht hx) |>.mono fun _ hy => hy.ge)
  have h₀ := h.fubini hr hv hb hg ha.measurableSet hj he hs hm hl
  unfold levelFactor
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos (densityFactor_pos _ h.bound.pos))]
  exact h₀.trans_eq (by ring)

theorem weighted (hm : g.volume.real univ ≤ T) (hr : 0 < r) (i : ℕ) :
    (4 * scale r i) ^ (2 * exponent n) * g.volume.real (tail u (scale r i)) ≤
      (4 ^ (2 * exponent n) * levelFactor n K B * (1 + T) *
        moment g u (2 * exponent n) ^ fraction (exponent n)) *
        (scale r i ^ (exponent n + 1) * ∫ x, grad g (trunc (scale r i) ∘ u) x ∂g.volume) := by
  have hn := h.dim
  have hν := exponent_gt hn
  have hs : (1 : ℝ) ≤ ↑(2 * n : ℕ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
  exact summand hν (scale_pos hr i) (fraction_le hn) (inv_le_one_of_one_le₀ hs)
    measureReal_nonneg ((measureReal_mono (subset_univ _)).trans hm)
    (levelFactor_pos n h.bound.pos hb) (integral_nonneg (grad_nonneg _ _))
    (h.level_bound hv hv' hb hg hu hw _ (scale_pos hr i))
    (tail_moment g hu.continuous (by linarith : 0 < 2 * exponent n) (scale_pos hr i))

theorem weighted_sum (hm : g.volume.real univ ≤ T) (hc : 0 < C)
    (hd : ∀ t : ℝ, 0 < t → ∀ a, t * |deriv (trunc t) a| ≤ C) :
    moment g u (2 * exponent n) ≤
      (4 ^ (2 * exponent n) * levelFactor n K B * (1 + T) * C) *
        moment g u (2 * exponent n) ^ fraction (exponent n) *
        ∫ x, |u x| ^ exponent n * grad g u x ∂g.volume := by
  let ν := exponent n
  have hν : 0 < ν := exponent_pos h.dim
  have hT : 0 ≤ T := measureReal_nonneg.trans hm
  have hf := levelFactor_pos n h.bound.pos hb
  have hi := moment_nonneg g u (2 * ν)
  apply layers g hu.continuous (by positivity : 0 < 2 * ν)
  intro r hr k
  apply (Finset.sum_le_sum (s := Finset.range k) (fun i _ =>
    h.weighted hv hv' hb hg hu hw hm hr i)).trans
  rw [← Finset.mul_sum]
  let f (i : ℕ) (x : M) := scale r i ^ (ν + 1) * grad g (trunc (scale r i) ∘ u) x
  have hj (i : ℕ) : Integrable (f i) g.volume := by
    have hs : Smooth n (trunc (scale r i) ∘ u) := (trunc_smooth _).comp_contMDiff hu
    exact (Poisson.integrable g (grad_cont g hs)).const_mul _
  have he : Continuous (fun x => |u x| ^ ν) :=
    hu.continuous.abs.rpow_const (fun _ => Or.inr hν.le)
  have hk : Integrable (fun x => C * (|u x| ^ ν * grad g u x)) g.volume :=
    (Poisson.integrable g (he.mul (grad_cont g hu))).const_mul _
  have h₁ := integral_mono (integrable_finsetSum (Finset.range k) (fun i _ => hj i))
    hk (sum_trunc g hu hr hν.le hc hd (Finset.range k))
  rw [integral_finsetSum _ (fun i _ => hj i), integral_const_mul] at h₁
  simp only [f, integral_const_mul] at h₁
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ 4 ^ (2 * ν) * levelFactor n K B * (1 + T) * moment g u (2 * ν) ^ fraction ν)).trans_eq
  unfold ν
  ring

/-- The constant depends on `n`, the ambient metric bound `K`, the
volume growth constant `B`, the volume bound `T` and one fixed scalar
cutoff bound `C`. -/
theorem local_sobolev (hm : g.volume.real univ ≤ T) (hc : 0 < C)
    (hd : ∀ t : ℝ, 0 < t → ∀ a, t * |deriv (trunc t) a| ≤ C) :
    moment g u (2 * exponent n) ^ (exponent n)⁻¹ ≤
      (4 ^ (2 * exponent n) * levelFactor n K B * (1 + T) * C) ^ 2 *
        ∫ x, g.gradNormSq u x ∂g.volume := by
  have hν := exponent_pos h.dim
  have he : Continuous (fun x => |u x| ^ exponent n) :=
    hu.continuous.abs.rpow_const (fun _ => Or.inr hν.le)
  refine cancel_moment (exponent_gt h.dim) (moment_nonneg _ _ _)
    (h.weighted_sum hv hv' hb hg hu hw hm hc hd) ?_
    (integral_nonneg (g.gradNormSq_nonneg _))
  have hj := cauchy g he (grad_cont g hu)
  have hh (x : M) : (|u x| ^ exponent n) ^ 2 = |u x| ^ (2 * exponent n) := by
    rw [← Real.rpow_two (|u x| ^ _), ← Real.rpow_mul (abs_nonneg _), mul_comm]
  simp only [grad_sq, hh] at hj
  exact hj

end Patch

end SmallEigenvalues.Sobolev
