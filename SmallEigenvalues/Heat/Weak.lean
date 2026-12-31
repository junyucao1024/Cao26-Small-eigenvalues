module

public import SmallEigenvalues.Heat.Semigroup

/-!
# Testing the heat operator

We use normal convergence to integrate the eigenfunction series.
After testing twice, Parseval's identity supplies continuity at zero
without any regularity assumption on the kernel at time zero.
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

namespace Control

variable (h : Control B S)
include h

theorem action_majorant {r : ℝ} (hr : 0 < r) (hf : Continuous f) :
    ∃ a : ℕ → ℝ, Summable a ∧ ∀ i t, r ≤ t → ∀ x, ‖coeff B f t i * B.vec i x‖ ≤ a i := by
  obtain ⟨a, ha, he⟩ := h.majorant hr 0
  have hi := Poisson.integrable g hf
  refine ⟨fun i => (∫ y, ‖f y‖ ∂g.volume) * a i, ha.mul_left _, ?_⟩
  intro i t ht x
  have eq : coeff B f t i * B.vec i x = ∫ y, f y * term B t x y i ∂g.volume := by
    rw [coeff, pair, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y => by unfold term; ring)
  dsimp only
  rw [eq, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (Poisson.integrable g (hf.mul (term_cont B t x i))).norm (hi.norm.mul_const _) (fun y => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (he _ _ ht x y) (norm_nonneg _)

theorem action_cont (ht : 0 < t) (hf : Continuous f) : Continuous (action B t f) := by
  obtain ⟨a, ha, he⟩ := h.action_majorant ht hf
  have eq : action B t f = fun x => ∑' i, coeff B f t i * B.vec i x :=
    funext fun x => (h.series ht x hf).tsum_eq.symm
  rw [eq]
  exact continuous_tsum (fun i => continuous_const.mul (B.smooth i).continuous) ha
    (fun i x => he i _ le_rfl x)

theorem tested (ht : 0 < t) (hf : Continuous f) (hu : Continuous u) :
    HasSum (fun i => coeff B f t i * pair g (B.vec i) u) (pair g (action B t f) u) := by
  obtain ⟨a, ha, he⟩ := h.action_majorant ht hf
  rw [Spectral.pair_comm g (action B t f) u]
  have hsum := test_series (F := fun i x => coeff B f t i * B.vec i x)
    (Poisson.integrable g hu) ha
    (fun i => (continuous_const.mul (B.smooth i).continuous).aestronglyMeasurable)
    (fun i x => he i t le_rfl x) (q := action B t f) (fun x => h.series ht x hf)
  refine hsum.congr_fun fun i => ?_
  rw [pair, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem weak_limit (hf : Smooth n f) (hu : Smooth n u) :
    Tendsto (fun t => pair g (action B t f) u) (𝓝[>] 0) (𝓝 (pair g f u)) := by
  let F := fun i t => coeff B f t i * pair g (B.vec i) u
  have hx := B.expansion hf hu
  have hc : ContinuousOn (fun t => ∑' i, F i t) (Ici (0 : ℝ)) := by
    refine continuousOn_tsum (f := F) (fun i => ?_) hx.summable.norm ?_
    · unfold F coeff
      fun_prop
    intro i t ht
    unfold F coeff
    rw [mul_assoc, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (B.nonneg i)) ht))
  have he : (∑' i, F i 0) = pair g f u := by simpa [F, coeff] using hx.tsum_eq
  rw [← he]
  refine ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.tested ht hf.continuous hu.continuous).tsum_eq

end Control

end SmallEigenvalues.Heat
