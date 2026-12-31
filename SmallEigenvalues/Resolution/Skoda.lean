module

public import SmallEigenvalues.Resolution.Volume
import UniformSkoda.Transport

/-!
# Logarithmically rescaled integrability on an arbitrary degeneration

Singular potentials and smooth tests use the same estimate. The proof
is unnormalized until the final volume comparison, so only upper bounds
on the Jacobians of the pullbacks enter the reduction.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {s t : ℂ} {c d : Chart Y}

open MeasureTheory
open scoped ENNReal

theorem eventually_pow {m : ℕ} (hm : 0 < m) {P : ℂ → Prop}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P (t ^ m)) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s := by
  obtain ⟨δ, hδ, he⟩ := small_pow_roots hm h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)] with s hs hs'
  obtain ⟨t, rfl, h⟩ := he s (norm_pos_iff.mpr hs) (mem_ball_zero_iff.mp hs')
  exact h

theorem eventually_small (m : ℕ) (hm : 0 < m) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 ∧ ‖t ^ m‖ < 1 ∧ 0 < logLength t := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one),
    tendsto_logLength.eventually (eventually_gt_atTop 0)] with t ht ht' hL
  rw [norm_pow]
  exact ⟨ht, pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp ht') hm.ne', hL⟩

theorem abs_log_eq {t : ℂ} (ht : t ≠ 0) (ht' : ‖t‖ < 1) :
    |Real.log ‖t‖| = logLength t :=
  abs_of_neg (Real.log_neg (norm_pos_iff.mpr ht) ht')

namespace Resolved

variable {F : Set (Frame X)} (R : Resolved D Y F) [IsManifold 𝓘(ℂ, E) ω X] [T2Space Y]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem union_skoda (a : Finset (Chart Y)) (ha : ∀ c ∈ a, c ∈ R.model.atlas) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ∀ [Nonempty (level D.π (t ^ R.N))] (Z : LogTest D (t ^ R.N) F), ∀ β ≤ α,
        (∫⁻ x in R.point t '' (R.model.fibre t ∩ ⋃ c ∈ a, c.core),
          Z.weight (R.N * β) x ∂Z.fibre.volume) ≤ ENNReal.ofReal A := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, one_pos, one_pos, .of_forall fun _ _ _ _ _ => ?_⟩
    simp
  | @insert c a _ ih =>
    rw [Finset.forall_mem_insert] at ha
    obtain ⟨α, A, hα, hA, h⟩ := R.chart_skoda ha.1
    obtain ⟨γ, B, hγ, hB, h'⟩ := ih ha.2
    refine ⟨min α γ, A + B, lt_min hα hγ, add_pos hA hB, ?_⟩
    filter_upwards [h, h'] with t ht ht'
    intro _ Z β hβ
    rw [Finset.set_biUnion_insert, inter_union_distrib_left, image_union,
      ENNReal.ofReal_add hA.le hB.le]
    exact (lintegral_union_le _ _ _).trans (add_le_add
      (ht Z β (le_min_iff.mp hβ).1) (ht' Z β (le_min_iff.mp hβ).2))

include R in
theorem moment :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ Z : LogTest D s F,
      (∫⁻ x, Z.weight α x ∂Z.fibre.volume) ≤ ENNReal.ofReal A := by
  obtain ⟨a, ha, hcov⟩ := R.model.finite_cover
  obtain ⟨α, A, hα, hA, h⟩ := R.union_skoda a ha
  have hN : (0 : ℝ) < R.N := by exact_mod_cast R.pos
  refine ⟨R.N * α, A, mul_pos hN hα, hA, eventually_pow R.pos ?_⟩
  filter_upwards [h, hcov, eventually_small R.N R.pos] with t ht hc hs Z
  let := Z.fibre.connected
  have hu := ht Z α le_rfl
  have hfull : R.point t '' R.model.fibre t = univ := eq_univ_of_forall fun x =>
    R.surj hs.1 (mem_univ x)
  rw [inter_eq_self_of_subset_left hc, hfull, Measure.restrict_univ] at hu
  exact hu

end Resolved

/-- The specialization used in the auxiliary Monge–Ampère equation. -/
theorem Resolved.skoda (R : Resolved D Y) [IsManifold 𝓘(ℂ, E) ω X] [T2Space Y]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ Z : Test D s,
      (∫⁻ x, ENNReal.ofReal (Real.exp (-α * (Z.ψ x / logLength s))) ∂Z.fibre.volume) ≤
        ENNReal.ofReal A := by
  obtain ⟨α, A, hα, hA, h⟩ := R.moment
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [h, tendsto_logLength.eventually (eventually_gt_atTop 0)] with t ht hL Z
  refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (ht (Z.logTest hL))
  exact (Skoda.exponentialWeight_coe α _).symm

end SmallEigenvalues
