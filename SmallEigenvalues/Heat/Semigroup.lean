module

public import SmallEigenvalues.Heat.Kernel

/-!
# Semigroup property and normalization of the heat kernel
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

@[expose] def action (B : Eigenbasis g) (t : ℝ) (f : M → ℝ) (x : M) :=
  pair g f (kernel B 0 t x)

namespace Control

variable (h : Control B S)
include h

theorem series (ht : 0 < t) (x : M) (hf : Continuous f) :
    HasSum (fun i => coeff B f t i * B.vec i x) (action B t f x) :=
  h.pair_series 0 ht x hf

theorem mode (ht : 0 < t) (x : M) (k : ℕ) :
    action B t (B.vec k) x = exp (-B.value k * t) * B.vec k x := by
  apply (h.series ht x (B.smooth k).continuous).unique
  refine (hasSum_ite_eq k _).congr_fun fun i => ?_
  by_cases hi : i = k
  · subst i
    simp [coeff, B.orth]
  · simp [hi, Ne.symm hi, coeff, B.orth]

theorem convolution {r : ℝ} (ht : 0 < t) (hr : 0 < r) (x y : M) :
    pair g (kernel B 0 t x) (kernel B 0 r y) = kernel B 0 (t + r) x y := by
  apply (h.series hr y (h.continuous 0 ht x)).unique
  refine (h.summable 0 x y (add_pos ht hr)).hasSum.congr_fun fun i => ?_
  rw [coeff, Spectral.pair_comm, ← action, h.mode ht]
  simp only [Nat.add_zero, term, mul_add, exp_add]
  ring

theorem semigroup (ht : 0 < t) (x y : M) :
    (∫ z, kernel B 0 (t / 2) x z * kernel B 0 (t / 2) y z ∂g.volume) = kernel B 0 t x y := by
  simpa only [pair, add_halves] using h.convolution (half_pos ht) (half_pos ht) x y

variable [ConnectedSpace M]

theorem normalized (ht : 0 < t) (x : M) : (∫ y, kernel B 0 t x y ∂g.volume) = 1 := by
  obtain ⟨a, ha, he⟩ := B.constant_of_zero B.value_zero
  have hh := h.mode ht x 0
  simp only [action, pair, he, integral_const_mul, B.value_zero, neg_zero, zero_mul,
    exp_zero, one_mul] at hh
  exact mul_left_cancel₀ ha (by rw [hh, mul_one])

omit h in
theorem constant (B : Eigenbasis g) (x y : M) (t : ℝ) :
    term B t x y 0 = 1 / g.volume.real univ := by
  obtain ⟨a, _, he⟩ := B.constant_of_zero B.value_zero
  have hh := normalize B 0
  simp only [he, integral_const, smul_eq_mul] at hh
  have hp : g.volume.real univ ≠ 0 := by intro hz; simp [hz] at hh
  simp only [term, he, B.value_zero, neg_zero, zero_mul, exp_zero, one_mul]
  rw [eq_div_iff hp]
  nlinarith

theorem decompose (hN : 0 < N) (ht : 0 < t) (x y : M) :
    1 / g.volume.real univ + (∑ i ∈ Finset.Ico 1 N, term B t x y i) +
      kernel B N t x y = kernel B 0 t x y := by
  rw [← h.split N ht x y, ← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_range_one,
    constant]

end Control

end SmallEigenvalues.Heat
