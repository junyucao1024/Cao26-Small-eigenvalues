module

public import SmallEigenvalues.Heat.Positive
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiation in heat time for smooth initial data

Moving the Laplacian to the initial datum supplies a summable bound
for the differentiated series on each closed positive-time strip.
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

theorem coeff_lap (B : Eigenbasis g) (hf : Smooth n f) (t : ℝ) (i : ℕ) :
    coeff B (g.laplacian f) t i = -B.value i * coeff B f t i := by
  rw [coeff, ← green g hf (B.smooth i), B.equation, pair_smul_right, coeff]
  ring

theorem variation {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {F F' : ℝ → ℝ}
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t)
    (h : ∀ t ∈ Ioo a b, |F' t| ≤ A) : |F b - F a| ≤ A * b := by
  obtain ⟨t, ht, eq⟩ := exists_hasDerivAt_eq_slope F F' hab hc hd
  have he := h t ht
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp eq, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul he (sub_le_self _ ha) (sub_pos.mpr hab).le ((abs_nonneg _).trans he)

namespace Control

variable (h : Control B S)
include h

theorem derivative (hf : Smooth n f) (ht : 0 < t) (x : M) :
    HasDerivAt (fun r => action B r f x) (action B t (g.laplacian f) x) t := by
  let F := fun i r => coeff B f r i * B.vec i x
  let F' := fun i r => coeff B (g.laplacian f) r i * B.vec i x
  have hc := (g.contMDiff_laplacian hf).continuous
  obtain ⟨a, ha, he⟩ := h.action_majorant (half_pos ht) hc
  have hd (i : ℕ) (r : ℝ) (_ : r ∈ Ioi (t / 2)) : HasDerivAt (F i) (F' i r) r := by
    unfold F'
    rw [coeff_lap B hf]
    exact (coeff_deriv B f r i).mul_const _
  have h₀ : t ∈ Ioi (t / 2) := half_lt_self ht
  have hw := hasDerivAt_tsum_of_isPreconnected ha isOpen_Ioi (convex_Ioi (t / 2)).isPreconnected
    hd (fun i r hr => he _ _ (le_of_lt hr) x) h₀ (h.series ht x hf.continuous).summable h₀
  have eq : (∑' i, F' i t) = _ := (h.series ht x hc).tsum_eq
  rw [eq] at hw
  refine hw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact (h.series hr x hf.continuous).tsum_eq.symm

variable [ConnectedSpace M]

theorem variation_pos (hf : Smooth n f) (ha : ∀ x, |g.laplacian f x| ≤ A)
    {a : ℝ} (ha' : 0 < a) (hat : a < t) (x : M) :
    |action B t f x - action B a f x| ≤ A * t := by
  refine variation ha'.le hat (fun r hr =>
    (h.derivative hf (ha'.trans_le hr.1) x).continuousAt.continuousWithinAt)
    (fun r hr => h.derivative hf (ha'.trans hr.1) x) ?_
  exact fun r hr => h.max_principle (ha'.trans hr.1) x (g.contMDiff_laplacian hf).continuous ha

end Control

end SmallEigenvalues.Heat
