module

public import SmallEigenvalues.Sobolev.Patch

/-!
# From the radial inequalities to extrinsic ball estimates

Apply integration by parts to a nonnegative test function supported
inside the patch. Taking a single cutoff as the test function gives
the upper volume growth, uniformly on the smaller patch.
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

@[expose] def meanFactor (n : ℕ) (K : ℝ) :=
  (K + 1) ^ (n + 1) * (4 * (2 * K) ^ (2 * n - 1))

theorem meanFactor_pos (n : ℕ) (hk : 0 < K) : 0 < meanFactor n K := by
  unfold meanFactor
  positivity

namespace Patch

variable (h : Patch g φ U z W K)
include h

theorem mean (hx : x ∈ W) (hr : 0 < r) (hs : correction n K * r ≤ 1 / 2)
    (hu : Smooth n u) (hp : ∀ x, 0 ≤ u x) (hw : tsupport u ⊆ W)
    (hv : IsOpen V) (hv' : V ⊆ W) (ho : ∀ y ∈ window V z x r, 1 ≤ u y) :
    g.volume.real (window V z x r) ≤ meanFactor n K * r ^ (2 * n) *
      ∫ y, grad g u y * kernel (2 * n) z r x y ∂g.volume := by
  let p := probe n K r φ z x
  let c := (K + 1) ^ (n + 1) * r ^ (2 * n)
  let b := 4 * (2 * K) ^ (2 * n - 1)
  have ht : Smooth n p := h.smooth_probe hx hr
  have hk := h.bound.pos
  have hc : 0 ≤ c := by unfold c; positivity
  have H (y : M) : (window V z x r).indicator (fun _ => (1 : ℝ)) y ≤
      c * (u y * g.laplacian p y) := by
    by_cases hy : y ∈ W
    · have h1 := h.bound.radial_nonneg (h.maps hx) (z y)
      have hm : 0 ≤ g.laplacian p y := le_trans (by positivity) (h.laplace hx hy hr hs)
      by_cases hy' : y ∈ window V z x r
      · rw [indicator_of_mem hy']
        exact (h.inside hx ⟨hv' hy'.1, hy'.2⟩ hr hs).trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hm (ho y hy')) hc)
      · rw [indicator_of_notMem hy']
        exact mul_nonneg hc (mul_nonneg (hp _) hm)
    · rw [indicator_of_notMem (show y ∉ window V z x r from fun e => hy (hv' e.1)),
        image_eq_zero_of_notMem_tsupport (show y ∉ tsupport u from fun e => hy (hw e))]
      simp
  have hb (y : M) : grad g u y * grad g p y ≤
      b * (grad g u y * kernel (2 * n) z r x y) := by
    by_cases hy : y ∈ W
    · rw [mul_left_comm b]
      exact mul_le_mul_of_nonneg_left (h.gradient hx hy hr hs) (grad_nonneg _ _ _)
    · have he : u =ᶠ[𝓝 y] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport u from fun e => hy (hw e))
      simp [grad_zero g he]
  have hm := (window_open hv h.coord x r).measurableSet
  have h0 := integral_mono ((integrable_const _).indicator hm)
    (Poisson.integrable g ((hu.continuous.mul (g.contMDiff_laplacian ht).continuous).const_mul c)) H
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, integral_const_mul] at h0
  have h2 := integral_mono (Poisson.integrable g ((grad_cont g hu).mul (grad_cont g ht)))
    (Poisson.integrable g (((grad_cont g hu).mul (kernel_cont_right _ h.coord hr x)).const_mul b)) hb
  rw [integral_const_mul] at h2
  apply h0.trans
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((parts_le g hu ht).trans h2)) hc).trans_eq
  simp only [c, b, meanFactor, Pi.mul_apply]
  ring

/-- A fixed ambient cutoff, constant on an extrinsic neighbourhood of
the inner patch. Only its first derivatives are used. -/
theorem volume (x : M) (δ B V₀ : ℝ) (hδ : 0 < δ) (hb : 0 < B)
    (hm : g.volume.real univ ≤ V₀) (hx : x ∈ W)
    (hu : Smooth n u) (hp : ∀ y, 0 ≤ u y) (hw : tsupport u ⊆ W)
    (hon : ∀ y ∈ window W z x δ, u y = 1) (hg : ∀ y, grad g u y ≤ B)
    (hr : 0 < r) (hr' : r ≤ δ) (hr'' : correction n K * r ≤ 1 / 2) :
    g.volume.real (window W z x r) ≤
      (meanFactor n K * (B * (δ ^ (2 * n - 1))⁻¹) * V₀) * r ^ (2 * n) := by
  have ho (y : M) (hy : y ∈ window W z x r) : 1 ≤ u y :=
    (hon y ⟨hy.1, ball_subset_ball hr' hy.2⟩).ge
  have h1 (y : M) : grad g u y * kernel (2 * n) z r x y ≤ B * (δ ^ (2 * n - 1))⁻¹ := by
    by_cases hy : y ∈ W
    · by_cases hi : dist (z y) (z x) < δ
      · have he : u =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [(window_open h.domain h.coord _ _).mem_nhds
            (show y ∈ window W z x δ from ⟨hy, hi⟩)] with w hw'
          exact hon w hw'
        rw [grad_zero g he, zero_mul]
        positivity
      · exact mul_le_mul (hg y) (kernel_upper _ _ ((le_of_not_gt hi).trans
          (le_add_of_nonneg_right hr.le)) hδ) (kernel_pos _ _ hr _ _).le hb.le
    · have he : u =ᶠ[𝓝 y] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport u from fun e => hy (hw e))
      rw [grad_zero g he, zero_mul]
      positivity
  have hi := integral_mono (Poisson.integrable g
    ((grad_cont g hu).mul (kernel_cont_right _ h.coord hr x))) (integrable_const _) h1
  rw [integral_const, smul_eq_mul] at hi
  have h2 := hi.trans (mul_le_mul_of_nonneg_right hm (by positivity))
  refine (h.mean hx hr hr'' hu hp hw h.domain Subset.rfl ho).trans ?_
  have hf := meanFactor_pos n h.bound.pos
  exact (mul_le_mul_of_nonneg_left h2 (by positivity :
    0 ≤ meanFactor n K * r ^ (2 * n))).trans_eq (by ring)

end Patch

end SmallEigenvalues.Sobolev
