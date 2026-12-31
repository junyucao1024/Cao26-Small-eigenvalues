module

public import SmallEigenvalues.Heat.Evolution
public import SmallEigenvalues.Heat.Decay

/-!
# L¹ contraction and positive-time smoothing

We integrate the heat equation against the derivative of a smooth convex
regularization of the absolute value. This proves contraction for the
full finite-dimensional evolution, including sign-changing projections.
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

open Moser (weight weight_smooth weight_step weight_pos weight_second)

variable {ε : ℝ} {p : ℝ → ℝ}

theorem integral_deriv (g : KahlerForm n M) {F F' : ℝ → M → ℝ}
    (hc : ∀ r, Continuous (F r)) (hc' : Continuous (Function.uncurry F'))
    (hd : ∀ r x, HasDerivAt (fun t => F t x) (F' r x) r) (t : ℝ) :
    HasDerivAt (fun r => ∫ x, F r x ∂g.volume) (∫ x, F' t x ∂g.volume) t := by
  let s := Icc (t - 1) (t + 1)
  have hs : s ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (s := s ×ˢ univ) hc'.continuousOn
  have ht : Continuous (F' t) := hc'.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hs
    (Eventually.of_forall fun r => (hc r).aestronglyMeasurable)
    (Poisson.integrable g (hc t)) ht.aestronglyMeasurable
    (Eventually.of_forall fun x r hr => hC (r, x) ⟨hr, mem_univ _⟩)
    (integrable_const C) (Eventually.of_forall fun x r _ => hd r x)).2

theorem convex_integral (B : Eigenbasis g) (m : ℕ) (f : M → ℝ)
    (hp : ContDiff ℝ ∞ p) (hp' : ∀ r, 0 ≤ deriv (deriv p) r) :
    Antitone (fun t => ∫ x, p (evolve B m f t x) ∂g.volume) := by
  let F := evolve B m f
  let H := fun t x => deriv p (F t x) * g.laplacian (F t) x
  have hc : Continuous (Function.uncurry H) :=
    ((hp.continuous_deriv (by simp)).comp (evolve_continuous B m f)).mul (lap_continuous B m f)
  have hd (t : ℝ) : HasDerivAt (fun r => ∫ x, p (F r x) ∂g.volume) (∫ x, H t x ∂g.volume) t :=
    integral_deriv g (F := fun r x => p (F r x))
      (fun r => hp.continuous.comp (evolve_smooth B m f r).continuous) hc
      (fun r x => ((hp.differentiable (by simp) _).hasDerivAt.comp r
        (heat_equation B m f r x))) t
  refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
  have hs : Smooth n (F t) := evolve_smooth _ _ _ _
  have hv : Smooth n (p ∘ F t) := hp.comp_contMDiff hs
  rw [(hd t).deriv, ← g.integral_laplacian hv]
  have ht : Continuous (H t) := hc.comp (continuous_const.prodMk continuous_id)
  refine integral_mono (Poisson.integrable g ht)
    (Poisson.integrable g (g.contMDiff_laplacian hv).continuous) fun x => ?_
  rw [g.laplacian_comp hs (hp.of_le (by simp))]
  exact le_add_of_nonneg_right (mul_nonneg (hp' _) (g.gradNormSq_nonneg _ _))

private theorem convex_abs (hε : 0 < ε) (r : ℝ) :
    0 ≤ deriv (deriv (weight ε (1 / 2))) r := by
  rw [weight_second hε, weight_step hε (1 / 2 - 1)]
  linarith only [mul_nonneg (sq_nonneg ε) (weight_pos hε (1 / 2 - 1 - 1) r).le]

private theorem compare_abs (g : KahlerForm n M) (hu : Continuous u) (hε : 0 < ε) :
    mass g u ≤ Moser.mass g ε (1 / 2) u ∧
    Moser.mass g ε (1 / 2) u ≤ mass g u + g.volume.real univ * ε := by
  have hi := Poisson.integrable g hu.abs
  have hj := Poisson.integrable g ((weight_smooth hε (1 / 2)).continuous.comp hu)
  have he (x : M) : weight ε (1 / 2) (u x) ^ 2 = u x ^ 2 + ε ^ 2 := by
    rw [Moser.weight_half hε]
    simp [weight]
  constructor
  · refine integral_mono hi hj fun x => ?_
    change |u x| ≤ weight ε (1 / 2) (u x)
    nlinarith [he x, sq_abs (u x), weight_pos hε (1 / 2) (u x)]
  · unfold mass
    rw [← smul_eq_mul, ← integral_const, ← integral_add hi (integrable_const _)]
    refine integral_mono hj (hi.add (integrable_const ε)) fun x => ?_
    change weight ε (1 / 2) (u x) ≤ |u x| + ε
    nlinarith [he x, sq_abs (u x), abs_nonneg (u x)]

theorem contraction (B : Eigenbasis g) (m : ℕ) (f : M → ℝ) (ht : 0 ≤ t) :
    mass g (evolve B m f t) ≤ mass g (evolve B m f 0) := by
  let L := mass g (evolve B m f 0)
  have h : Tendsto (fun ε => L + g.volume.real univ * ε) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hc : ContinuousAt (fun ε => L + g.volume.real univ * ε) (0 : ℝ) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi (0 : ℝ)) |>.tendsto
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  exact (compare_abs g (evolve_smooth B m f t).continuous hp).1.trans
    ((convex_integral B m f (weight_smooth hp _) (convex_abs hp) ht).trans
      (compare_abs g (evolve_smooth B m f 0).continuous hp).2)

theorem smoothing (hn : 0 < n) (hS : Holds g (S ^ 2)) (B : Eigenbasis g)
    (m : ℕ) (f : M → ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    (∑ i ∈ Finset.range m, coeff B f (t / 2) i ^ 2) ≤
      halfBound (order n) S t * mass g (evolve B m f 0) ^ 2 := by
  rw [← evolve_sq]
  refine half_time (order_pos hn) (order_lt hn).le ht ht' (mass_nonneg _ _)
    (evolve_deriv B m f) (fun _ => dissipation_nonneg _ _) ?_
  intro t ht
  have h := nash hn hS (evolve_smooth B m f t)
  have he : energy g (evolve B m f t) = dissipation g (evolve B m f t) +
      pair g (evolve B m f t) (evolve B m f t) := by simp only [energy, dissipation, pair, sq]
  rw [← he]
  exact h.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (mass_nonneg _ _)
    (contraction B m f ht) (mul_nonneg (by norm_num) (order_pos hn).le))
      (mul_nonneg (sq_nonneg _) (energy_nonneg _ _)))

end SmallEigenvalues.Heat
