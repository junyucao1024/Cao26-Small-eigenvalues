module

public import SmallEigenvalues.Heat.Trace
public import SmallEigenvalues.Poisson.Row

/-!
# The full and truncated heat kernels

The index `N` denotes the first mode retained. Thus the ordinary
heat kernel is `kernel B 0` and the first nonconstant mode has
index one. Integration of a positive-time row against any L¹
function is justified by a summable uniform majorant.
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

@[expose] def kernel (B : Eigenbasis g) (N : ℕ) (t : ℝ) (x y : M) :=
  ∑' i : ℕ, term B t x y (i + N)

omit [BorelSpace M] in
theorem symmetric (B : Eigenbasis g) (N : ℕ) (t : ℝ) (x y : M) :
    kernel B N t x y = kernel B N t y x := by
  refine tsum_congr fun i => ?_
  simp only [term_product, mul_comm]

omit [BorelSpace M] in
theorem diagonal_nonneg (B : Eigenbasis g) (N : ℕ) (t : ℝ) (x : M) :
    0 ≤ kernel B N t x x := tsum_nonneg fun i => diag_pos B t x (i + N)

/-- Integrate an absolutely uniformly convergent expansion against
arbitrary L¹ data. This applies to heat kernels and to smooth probes. -/
theorem test_series {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p q : Z → ℝ} {F : ℕ → Z → ℝ} {a : ℕ → ℝ}
    (hp : Integrable p μ) (ha : Summable a) (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hb : ∀ i z, ‖F i z‖ ≤ a i) (h : ∀ z, HasSum (fun i => F i z) (q z)) :
    HasSum (fun i => ∫ z, p z * F i z ∂μ) (∫ z, p z * q z ∂μ) := by
  have hi : Integrable (fun z => ∑' i, ‖p z‖ * a i) μ := by
    simp only [tsum_mul_left]
    exact hp.norm.mul_const _
  refine hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun i z => p z * F i z) (fun i z => ‖p z‖ * a i)
    (fun i => hp.aestronglyMeasurable.mul (hm i)) ?_
    (Eventually.of_forall fun z => ha.mul_left _) hi
    (Eventually.of_forall fun z => (h z).mul_left (p z))
  exact fun i => Eventually.of_forall fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb i z) (norm_nonneg _)

namespace Control

variable (h : Control B S)
include h

theorem split (N : ℕ) (ht : 0 < t) (x y : M) :
    (∑ i ∈ Finset.range N, term B t x y i) + kernel B N t x y = kernel B 0 t x y := by
  have hs : Summable (term B t x y) := h.summable 0 _ _ ht
  exact hs.sum_add_tsum_nat_add N

theorem diagonal_le (N : ℕ) (ht : 0 < t) (x : M) :
    kernel B N t x x ≤ bound n S t := by
  have h₀ : 0 ≤ ∑ i ∈ Finset.range N, term B t x x i :=
    Finset.sum_nonneg fun i _ => diag_pos B t x i
  apply (le_add_of_nonneg_left h₀).trans
  rw [h.split _ ht]
  exact (h.summable 0 x x ht).tsum_le_of_sum_range_le fun m => h.diagonal m x ht

theorem continuous (N : ℕ) (ht : 0 < t) (x : M) : Continuous (kernel B N t x) := by
  obtain ⟨a, ha, he⟩ := h.majorant ht N
  exact continuous_tsum (fun i => term_cont B t x (i + N)) ha fun i y => he i _ le_rfl x y

theorem time (N : ℕ) (x y : M) :
    ContinuousOn (fun r => kernel B N r x y) (Ioi 0) := by
  intro t ht
  have hp : 0 < t := ht
  obtain ⟨a, ha, he⟩ := h.majorant (half_pos hp) N
  have hw : ContinuousOn (fun r => kernel B N r x y) (Ici (t / 2)) := by
    refine continuousOn_tsum (f := fun i r => term B r x y (i + N)) (fun i => ?_) ha
      (fun i t ht => he i _ ht x y)
    unfold term
    fun_prop
  exact (hw.continuousAt (Ici_mem_nhds (half_lt_self hp))).continuousWithinAt

theorem integrate (N : ℕ) (ht : 0 < t) (x : M) {μ : Measure M} (hf : Integrable f μ) :
    HasSum (fun i => exp (-B.value (i + N) * t) * B.vec (i + N) x *
      ∫ y, f y * B.vec (i + N) y ∂μ) (∫ y, f y * kernel B N t x y ∂μ) := by
  obtain ⟨a, ha, he⟩ := h.majorant ht N
  have hsum := test_series (F := fun i y => term B t x y (i + N)) hf ha
    (fun i => (term_cont B t x (i + N)).aestronglyMeasurable)
    (fun i y => he i t le_rfl x y) (q := kernel B N t x)
    (fun y => (h.summable N x y ht).hasSum)
  refine hsum.congr_fun fun i => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by unfold term; ring)

theorem pair_series (N : ℕ) (ht : 0 < t) (x : M) (hf : Continuous f) :
    HasSum (fun i => coeff B f t (i + N) * B.vec (i + N) x)
      (pair g f (kernel B N t x)) := by
  refine (h.integrate N ht x (Poisson.integrable g hf)).congr_fun fun i => ?_
  unfold coeff pair
  ring

end Control

end SmallEigenvalues.Heat
