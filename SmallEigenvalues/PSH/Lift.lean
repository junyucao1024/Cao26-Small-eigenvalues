module

public import SmallEigenvalues.PSH.ChartMeasure

/-!
# Lifting a local approximation across the support of a test

The cutoff equals one on a neighbourhood of the entire support.
Consequently neither derivative of the cutoff enters the estimate.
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

variable [CompactSpace M] [T2Space M]

/-- A smooth function on a neighbourhood of a closed subset of a compact
manifold extends after shrinking the neighbourhood. -/
theorem extend {S W : Set M} (ho : IsOpen W) (hs : IsClosed S) (hw : S ⊆ W)
    (hf : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ u x) :
    ∃ v : M → ℝ, Smooth n v ∧ ∀ x ∈ S, v =ᶠ[𝓝 x] u := by
  obtain ⟨b, h₀, h₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Space n) (n := ⊤) ho.isClosed_compl hs (disjoint_compl_left.mono_right hw)
  refine ⟨fun y => b y * u y, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ W
    · exact (contDiff_fst.mul contDiff_snd).comp_contMDiffAt
        ((b.contMDiff x).prodMk_space (hf _ hx))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ Wᶜ from hx))] with y hy
      rw [hy, zero_mul]
  · filter_upwards [h₁.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_mul]

namespace Patch

variable (P : Patch g u B)

@[expose] def probe (k : ℕ) : M → ℝ :=
  (smooth P.F k - B • P.V) ∘ χ P.c

omit [CompactSpace M] [T2Space M] in
theorem probe_regular (k : ℕ) (x : M) (hx : x ∈ P.domain) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (P.probe k) x := by
  have hd : ContDiffAt ℝ ∞ (smooth P.F k - B • P.V) (χ P.c x) :=
    (smooth_contDiff P.loc k).contDiffAt.sub (contDiffAt_const.smul (P.regular _ hx.2))
  exact hd.contMDiffAt.comp x (contMDiffAt_extChartAt' hx.1)

theorem lifts {S : Set M} (hs : IsClosed S) (hw : S ⊆ P.domain) :
    ∃ v : ℕ → M → ℝ, (∀ k, Smooth n (v k)) ∧
      (∀ k x, x ∈ S → v k x = P.probe k x) ∧
      ∀ᶠ k in atTop, ∀ x ∈ S, -(B * n) ≤ g.laplacian (v k) x := by
  choose v hv he using fun k => extend P.isOpen hs hw (P.probe_regular k)
  refine ⟨v, hv, fun k x hx => (he k x hx).eq_of_nhds, ?_⟩
  have hc := hs.isCompact.image_of_continuousOn
    ((χ P.c).continuousOn.mono (hw.trans inter_subset_left))
  have ht : (χ P.c) '' S ⊆ P.U := image_subset_iff.mpr (hw.trans inter_subset_right)
  filter_upwards [smooth_levi P.op P.psh P.loc hc ht] with k hk
  intro x hx
  have hz := (χ P.c).map_source (hw hx).1
  refine P.trace (hw hx) (hv k)
    ((smooth_contDiff P.loc k).contDiffAt.of_le (by simp))
    (hk _ (mem_image_of_mem _ hx)) ?_
  have hm := ((χ P.c).continuousAt_symm hz).tendsto
  rw [(χ P.c).left_inv (hw hx).1] at hm
  filter_upwards [hm.eventually (he k x hx), (χ P.c).open_target.mem_nhds hz] with y hy hyt
  rw [Function.comp_apply, hy, probe, Function.comp_apply, (χ P.c).right_inv hyt]

end Patch

end SmallEigenvalues.PSH
