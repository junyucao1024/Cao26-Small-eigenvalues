module

public import SmallEigenvalues.Heat.Projection
import SmallEigenvalues.Poisson.Row

/-!
# Diagonal bounds for partial heat kernels

An L¹ to L² estimate at half time, followed by duality, bounds the
positive diagonal sums at the full time. We first fix the number of
modes and remove the cutoff on the nonnegative initial data.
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

@[expose] def term (B : Eigenbasis g) (t : ℝ) (x y : M) (i : ℕ) :=
  exp (-B.value i * t) * B.vec i x * B.vec i y

@[expose] def rootTerm (B : Eigenbasis g) (t : ℝ) (x : M) (i : ℕ) :=
  exp (-B.value i * (t / 2)) * B.vec i x

omit [BorelSpace M] in
theorem term_product (B : Eigenbasis g) (t : ℝ) (x y : M) (i : ℕ) :
    term B t x y i = rootTerm B t x i * rootTerm B t y i := by
  have he : exp (-B.value i * t) = exp (-B.value i * (t / 2)) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [term, he, rootTerm, rootTerm]
  ring

omit [BorelSpace M] in
theorem diag_term (B : Eigenbasis g) (t : ℝ) (x : M) (i : ℕ) :
    term B t x x i = rootTerm B t x i ^ 2 := by rw [term_product, sq]

omit [BorelSpace M] in
theorem diag_pos (B : Eigenbasis g) (t : ℝ) (x : M) (i : ℕ) :
    0 ≤ term B t x x i := by rw [diag_term]; exact sq_nonneg _

theorem square_sum (hn : 0 < n) (hS : Holds g (S ^ 2)) (B : Eigenbasis g) (m : ℕ)
    (ht : 0 < t) (ht' : t ≤ 1) (hf : Smooth n f) (hp : 0 ≤ f) :
    (∑ i ∈ Finset.range m, coeff B f (t / 2) i ^ 2) ≤
      halfBound (order n) S t * (∫ x, f x ∂g.volume) ^ 2 := by
  refine ge_of_tendsto (((mass_limit B hf hp).pow 2).const_mul _) ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun _ _ _ => sq_nonneg _)).trans (smoothing hn hS B k f ht ht')

theorem upper_of_smooth (g : KahlerForm n M) (hu : Continuous u) (x : M)
    (h : ∀ f, Smooth n f → 0 ≤ f → pair g u f ≤ A * ∫ z, f z ∂g.volume) :
    u x ≤ A := by
  apply neg_le_neg_iff.mp
  apply Poisson.lower_of_smooth n (r := fun z => -u z) (μ := g.volume)
    (Poisson.integrable g hu.neg) hu.neg.continuousAt
  intro f hf hp
  simpa only [pair, neg_mul, integral_neg, neg_le_neg_iff] using h f hf hp

theorem partial_test (B : Eigenbasis g) (m : ℕ) (x : M) (t : ℝ) (hf : Smooth n f) :
    pair g (fun y => ∑ i ∈ Finset.range m, term B t x y i) f =
      ∑ i ∈ Finset.range m, rootTerm B t x i * coeff B f (t / 2) i := by
  have hi (i : ℕ) (_ : i ∈ Finset.range m) :
      Integrable (fun y => term B t x y i * f y) g.volume :=
    Poisson.integrable g ((continuous_const.mul (B.smooth i).continuous).mul hf.continuous)
  simp only [pair, Finset.sum_mul]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [term_product, rootTerm, coeff, pair, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

omit [BorelSpace M] in
theorem term_cont (B : Eigenbasis g) (t : ℝ) (x : M) (i : ℕ) :
    Continuous (fun y => term B t x y i) :=
  continuous_const.mul (B.smooth i).continuous

theorem diagonal_small (hn : 0 < n) (hs : 0 < S) (hS : Holds g (S ^ 2))
    (B : Eigenbasis g) (m : ℕ) (x : M) (ht : 0 < t) (ht' : t ≤ 1) :
    (∑ i ∈ Finset.range m, term B t x x i) ≤ halfBound (order n) S t := by
  let K := halfBound (order n) S t
  let D := ∑ i ∈ Finset.range m, term B t x x i
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => diag_pos B t x i
  have hK : 0 ≤ K := (halfBound_pos (order_pos hn) hs ht).le
  have h : D ≤ √D * √K := by
    apply upper_of_smooth g (u := fun y => ∑ i ∈ Finset.range m, term B t x y i)
      (continuous_finsetSum _ fun i _ => term_cont B t x i) x
    intro f hf hp
    have h₀ := square_sum hn hS B m ht ht' hf hp
    have h₁ : 0 ≤ ∫ y, f y ∂g.volume := integral_nonneg hp
    rw [partial_test B _ _ _ hf]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [← diag_term]
    rw [mul_assoc, ← sqrt_sq h₁, ← sqrt_mul hK]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₀) (sqrt_nonneg _)
  change D ≤ K
  have he := pow_le_pow_left₀ hD h 2
  rw [mul_pow, sq_sqrt hD, sq_sqrt hK] at he
  nlinarith

end SmallEigenvalues.Heat
