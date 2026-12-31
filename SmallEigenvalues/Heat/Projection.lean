module

public import SmallEigenvalues.Heat.Contraction

/-!
# The small-time positivity estimate survives the spectral cutoff

We do not assume positivity of a sharp spectral projection. Its L¹
error at time zero tends to zero by completeness. Conservation of the
constant mode and contraction bound the negative part uniformly in
time by that same error.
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


theorem pair_sub (g : KahlerForm n M) (hu : Continuous u) (hv : Continuous v)
    (hf : Continuous f) : pair g (u - v) f = pair g u f - pair g v f := by
  simp only [pair, Pi.sub_apply, sub_mul]
  exact integral_sub (Poisson.integrable g (hu.mul hf)) (Poisson.integrable g (hv.mul hf))

theorem projection_error (B : Eigenbasis g) (m : ℕ) (hf : Smooth n f) :
    pair g (evolve B m f 0 - f) (evolve B m f 0 - f) = pair g f f -
      ∑ i ∈ Finset.range m, pair g f (B.vec i) * pair g (B.vec i) f := by
  have hc := (evolve_smooth B m f 0).continuous
  have hd := hf.continuous
  have he : pair g (evolve B m f 0) (evolve B m f 0) =
      pair g (evolve B m f 0) f := by
    rw [evolve_sq, evolve_pair _ _ _ _ hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Spectral.pair_comm g (B.vec _)]
    simp [coeff, sq]
  rw [pair_sub g hc hd (hc.sub hd), Spectral.pair_comm, pair_sub g hc hd hc, Spectral.pair_comm g f (evolve B m f 0 - f),
    pair_sub g hc hd hd, Spectral.pair_comm g f, he, evolve_pair _ _ _ _ hf]
  simp only [coeff, mul_zero, exp_zero, one_mul]
  ring

theorem mass_error (g : KahlerForm n M) (hu : Continuous u) (hv : Continuous v) :
    ‖mass g u - mass g v‖ ≤ √(pair g (u - v) (u - v) * g.volume.real univ) := by
  have hd := hu.sub hv
  have he := cauchy g hd.abs (continuous_const (y := (1 : ℝ)))
  rw [norm_eq_abs, mass, mass, ← integral_sub (Poisson.integrable g hu.abs)
    (Poisson.integrable g hv.abs)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (Poisson.integrable g (hu.abs.sub hv.abs).abs) (Poisson.integrable g hd.abs)
      (fun x => abs_abs_sub_abs_le _ _)).trans (le_sqrt_of_sq_le ?_))
  simp only [sq_abs, one_pow, mul_one, integral_const, smul_eq_mul] at he
  simpa only [pair, sq] using he

theorem mass_limit (B : Eigenbasis g) (hf : Smooth n f) (hp : 0 ≤ f) :
    Tendsto (fun m => mass g (evolve B m f 0)) atTop (𝓝 (∫ x, f x ∂g.volume)) := by
  have h : Tendsto (fun m =>
      √(pair g (evolve B m f 0 - f) (evolve B m f 0 - f) * g.volume.real univ))
      atTop (𝓝 0) := by
    simp only [projection_error B _ hf]
    simpa using (((tendsto_const_nhds (x := pair g f f)).sub
      (B.expansion hf hf).tendsto_sum_nat).mul_const (g.volume.real univ)).sqrt
  have he : mass g f = ∫ x, f x ∂g.volume := by
    exact integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (hp x))
  rw [← he, tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => norm_nonneg _)
    (fun m => mass_error g (evolve_smooth B m f 0).continuous hf.continuous)

theorem conservation [ConnectedSpace M] (B : Eigenbasis g) (hm : 0 < m) (f : M → ℝ) (t : ℝ) :
    (∫ x, evolve B m f t x ∂g.volume) = ∫ x, f x ∂g.volume := by
  obtain ⟨a, ha, he⟩ := B.constant_of_zero B.value_zero
  have h := evolve_mode B f t hm
  simp only [coeff, B.value_zero, neg_zero, zero_mul, exp_zero, one_mul,
    pair, he, integral_mul_const] at h
  exact mul_right_cancel₀ ha h

theorem positivity_error [ConnectedSpace M] (B : Eigenbasis g) (hm : 0 < m)
    (f : M → ℝ) (hu : Continuous u) (hp : 0 ≤ u) (hA : 0 ≤ A) (h : ∀ x, u x ≤ A)
    (ht : 0 ≤ t) :
    -A * (mass g (evolve B m f 0) - ∫ x, f x ∂g.volume) ≤ pair g (evolve B m f t) u := by
  let w := evolve B m f t
  have hw : Continuous w := (evolve_smooth B m f t).continuous
  have h₁ : -A * (mass g w - ∫ x, w x ∂g.volume) ≤ pair g w u := by
    rw [mass, ← integral_sub (Poisson.integrable g hw.abs) (Poisson.integrable g hw),
      ← integral_const_mul]
    refine integral_mono (Poisson.integrable g (continuous_const.mul (hw.abs.sub hw)))
      (Poisson.integrable g (hw.mul hu)) fun x => ?_
    change -A * (|w x| - w x) ≤ w x * u x
    rcases le_total 0 (w x) with hx | hx
    · rw [abs_of_nonneg hx, sub_self, mul_zero]
      exact mul_nonneg hx (hp x)
    · rw [abs_of_nonpos hx]
      nlinarith [mul_le_mul_of_nonpos_left (h x) hx]
  rw [show (∫ x, w x ∂g.volume) = _ from conservation B hm f t] at h₁
  exact (mul_le_mul_of_nonpos_left (sub_le_sub (contraction B m f ht) le_rfl)
    (neg_nonpos.mpr hA)).trans h₁

end SmallEigenvalues.Heat
