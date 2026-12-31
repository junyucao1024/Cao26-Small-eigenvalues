module

public import SmallEigenvalues.PSH.Partition
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic

/-!
# Comparing with a constant by testing against nonnegative functions

Approximate the indicators of closed superlevel sets by smooth functions
between zero and one. No continuity of the potential is assumed.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace PshLines
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.PSH

open Fibre

variable {n : ℕ} {z : Space n} {U : Set (Space n)} {f : Space n → ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℂ, Space n) ω M] {g : KahlerForm n M} {u ψ : M → ℝ} {B : ℝ}

local notation "χ" => chartAt (Space n)

variable [T2Space M] [CompactSpace M]

theorem approximate_closed (n : ℕ) {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Space n) Z]
    [IsManifold 𝓘(ℂ, Space n) ω Z] [T2Space Z] [CompactSpace Z]
    {W : Set Z} (hw : IsClosed W) :
    ∃ ρ : ℕ → Z → ℝ, (∀ k, Smooth n (ρ k)) ∧ (∀ k x, ρ k x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x, ∀ᶠ k in atTop, ρ k x = W.indicator 1 x := by
  let := ChartedSpace.secondCountable_of_sigmaCompact (Space n) Z
  obtain ⟨V, ho, hv⟩ := hw.isGδ.eq_iInter_nat
  let U (k : ℕ) := ⋂ j ∈ Finset.range k, V j
  have hU (k) : IsOpen (U k) := isOpen_biInter_finset fun i _ => ho i
  have hs (k) : W ⊆ U k := by
    rw [hv]
    exact fun x hx => mem_iInter₂.mpr fun i _ => mem_iInter.mp hx i
  choose ρ h₀ h₁ hr using fun k =>
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, Space n) (n := ⊤)
      (hU k).isClosed_compl hw (disjoint_compl_left.mono_right (hs k))
  refine ⟨fun k => ρ k, fun k => (ρ k).contMDiff, hr, fun x => ?_⟩
  by_cases hx : x ∈ W
  · exact Eventually.of_forall fun k => (h₁ k hx).trans (indicator_of_mem hx _).symm
  have hx' := hx
  rw [hv, mem_iInter, not_forall] at hx'
  obtain ⟨i, hi⟩ := hx'
  filter_upwards [eventually_gt_atTop i] with k hk
  have hxu : x ∈ (U k)ᶜ := fun h => hi (mem_iInter₂.mp h i (Finset.mem_range.mpr hk))
  exact (h₀ k hxu).trans (indicator_of_notMem hx _).symm

variable [MeasurableSpace M] [BorelSpace M]

theorem on_closed (hu : Integrable u g.volume) {W : Set M} (hw : IsClosed W)
    (h : ∀ ψ : M → ℝ, Smooth n ψ → 0 ≤ ψ → (∫ x, u x * ψ x ∂g.volume) ≤ 0) :
    (∫ x in W, u x ∂g.volume) ≤ 0 := by
  obtain ⟨ρ, hρ, hb, he⟩ := approximate_closed n hw
  rw [← integral_indicator hw.measurableSet]
  apply le_of_tendsto (f := fun k => ∫ x, u x * ρ k x ∂g.volume) (b := (0 : ℝ)) (x := atTop)
  · refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖)
      (Eventually.of_forall fun k => (Poisson.mul_integrable hu (hρ k).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall fun x => ?_) hu.norm
      (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (hb k x).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb k x).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [he x] with k hk
      by_cases hx : x ∈ W <;> simp [hk, hx]
  · exact Eventually.of_forall fun k => h _ (hρ k) (fun x => (hb k x).1)

theorem tested_le (hu : Integrable u g.volume) (ha : UpperSemicontinuous u)
    (h : ∀ ψ : M → ℝ, Smooth n ψ → 0 ≤ ψ →
      (∫ x, u x * ψ x ∂g.volume) ≤ B * ∫ x, ψ x ∂g.volume) :
    ∀ᵐ x ∂g.volume, u x ≤ B := by
  have hi : Integrable (fun x => u x - B) g.volume := hu.sub (integrable_const _)
  have hp (ψ : M → ℝ) (hψ : Smooth n ψ) (h₀ : 0 ≤ ψ) :
      (∫ x, (u x - B) * ψ x ∂g.volume) ≤ 0 := by
    simp only [sub_mul, integral_sub (Poisson.mul_integrable hu hψ.continuous)
      ((Poisson.integrable g hψ.continuous).const_mul B), integral_const_mul, sub_nonpos]
    exact h ψ hψ h₀
  have hz (a : ℝ) (ha' : 0 < a) : ∀ᵐ x ∂g.volume, u x < B + a := by
    let W := u ⁻¹' Ici (B + a)
    have hw : IsClosed W := ha.isClosed_preimage _
    have h₁ := on_closed hi hw hp
    have h₂ := setIntegral_mono_on (integrableOn_const (C := a)) hi.integrableOn
      hw.measurableSet (fun x hx => show a ≤ u x - B by
        have : B + a ≤ u x := hx
        linarith)
    rw [setIntegral_const, smul_eq_mul] at h₂
    have h₃ : g.volume W = 0 := by
      by_contra hn
      exact (mul_pos (ENNReal.toReal_pos hn (measure_ne_top _ _)) ha').not_ge
        (h₂.trans h₁)
    rw [ae_iff]
    simpa only [not_lt] using! h₃
  have hh := ae_all_iff.mpr fun k : ℕ => hz (1 / (k + 1 : ℝ)) (by positivity)
  filter_upwards [hh] with x hx
  exact le_of_forall_pos_le_add (fun ε he =>
    let ⟨k, hk⟩ := exists_nat_one_div_lt he
    (hx k).le.trans (by gcongr))

end SmallEigenvalues.PSH
