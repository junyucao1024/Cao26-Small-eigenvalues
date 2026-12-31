module

public import SmallEigenvalues.PSH.Corrected
public import SmallEigenvalues.Geometry.Change
public import SmallEigenvalues.Green.Volume

/-!
# From the holomorphic-disc definition to the local trace test

The analytic inclusion and the Kähler potential in a chart both come
from the given realization of the fibre metric. No assumption on the
regularity of the singular potential beyond its disc tests is needed.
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

open ContinuousAlternatingMap UniformSkoda.Snc

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {F : Set (Frame X)}
    {e : M ≃ₜ level π s} {v : level π s → EReal}

theorem analytic_inclusion (H : Realizes E F e g) :
    ContMDiff 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω (Subtype.val ∘ e) := by
  intro x
  exact contMDiffAt_iff_source.mpr (H.param x).1.contMDiffWithinAt

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem local_bounds (H : Realizes E F e g) (hb : 0 < B)
    (hv : NormalizedPotential E π F s (1 / B) v) (k : ℕ) :
    LocalBounds g (cut (v ∘ e) k) B := by
  intro c
  obtain ⟨A, ha, hc⟩ := H.cover c
  let q := e ∘ (χ c).symm
  let V := A.pot ∘ Subtype.val ∘ q
  let U := (χ c).target ∩ (Subtype.val ∘ q) ⁻¹' A.domain
  have hq : ContinuousOn (Subtype.val ∘ q) (χ c).target :=
    (continuous_subtypeVal.comp e.continuous).comp_continuousOn (χ c).continuousOn_symm
  have ho : IsOpen U := hq.isOpen_inter_preimage (χ c).open_target A.isOpen
  have ht : U ⊆ (χ c).target := inter_subset_left
  have hU : χ c c ∈ U := by
    refine ⟨(χ c).map_source (mem_chart_source _ _), ?_⟩
    change (e ((χ c).symm (χ c c))).val ∈ A.domain
    rwa [(χ c).left_inv (mem_chart_source _ _)]
  have hm : ∀ z ∈ U, (q z).val ∈ A.domain := fun _ hz => hz.2
  have hi : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω (Subtype.val ∘ q) z := by
    intro z hz
    have h : ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, Space n) ω (χ c).symm z :=
      contMDiffOn_chart_symm.contMDiffAt ((χ c).open_target.mem_nhds (ht hz))
    exact (analytic_inclusion H _).comp z h
  have hs : ∀ z ∈ U, ContDiffAt ℝ ∞ V z := by
    intro z hz
    have h : ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) ∞ (χ c).symm z :=
      contMDiffOn_chart_symm.contMDiffAt ((χ c).open_target.mem_nhds (ht hz))
    exact ((H.potential _ A ha (hm z hz)).1.comp z h).contDiffAt
  have hmat : ∀ y ∈ (χ c).source, χ c y ∈ U →
      g.metricInChart c (χ c y) = (ddbar V (χ c y)).coeffMatrix := by
    intro y hy hy'
    have h : (e ((χ c).symm (χ c y))).val ∈ A.domain := hm _ hy'
    rw [(χ c).left_inv hy] at h
    exact H.matrix (x := c) (by rwa [extChartAt_source]) ha h
  have hd : ∀ z ∈ U, (ddbar V z).IsPositive := by
    intro z hz
    have he := (χ c).right_inv (ht hz)
    have hh := hmat _ ((χ c).map_target (ht hz)) (by rwa [he])
    rw [he] at hh
    refine isPositive_iff.mpr ⟨isOneOne_ddbar ((hs z hz).of_le (by simp)), ?_⟩
    rw [← hh]
    exact g.posDef_metricInChart c (Green.to_extended c (ht hz))
  exact patch_of_corrected c ho hU ht hs hd hmat hb
    (fun x a h => (e.continuous.continuousAt (x := x)).eventually (hv.1 (e x) a h))
    (fun x => hv.nonpos (e x)) (hv.corrected ho hi ha hm) k

end SmallEigenvalues.PSH
