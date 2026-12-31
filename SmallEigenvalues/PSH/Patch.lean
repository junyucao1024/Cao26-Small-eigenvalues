module

public import SmallEigenvalues.PSH.Regularize
public import SmallEigenvalues.Spectral.Pairing

/-!
# Local potentials on a coordinate patch

For the truncated function `u`, the corrected function is
`u + B V` in the chart, with `ddbar V` representing the metric.
The extension of the corrected function outside the patch is only
used to define convolution.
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

open ContinuousAlternatingMap

structure Patch (g : KahlerForm n M) (u : M → ℝ) (B : ℝ) where
  c : M
  U : Set (Space n)
  op : IsOpen U
  target : U ⊆ (χ c).target
  V : Space n → ℝ
  regular : ∀ z ∈ U, ContDiffAt ℝ ∞ V z
  pos : ∀ z ∈ U, (ddbar V z).IsPositive
  metric : ∀ y ∈ (χ c).source, χ c y ∈ U →
    g.metricInChart c (χ c y) = (ddbar V (χ c y)).coeffMatrix
  F : Space n → ℝ
  correct : ∀ z ∈ U, F z = u ((χ c).symm z) + B * V z
  psh : PlurisubharmonicOn (fun z => (F z : EReal)) U
  loc : LocallyIntegrable F volume
  bound : ∃ R, ∀ z, ‖F z‖ ≤ R

theorem nonnegative_ddbar (hf : ContDiffAt ℝ 2 f z) (hl : ∀ v, 0 ≤ leviForm f z v) :
    (ddbar f z).IsNonneg := by
  refine ⟨isOneOne_ddbar hf, fun v => ?_⟩
  rw [ddbar_eval hf]
  have h := hl v
  simp only [leviForm, realHessian_eq_fderiv] at h
  change 0 ≤ UniformSkoda.TestFunction.levi f z v / 4 at h
  linarith

namespace Patch

variable (P : Patch g u B)

@[expose] def domain := (χ P.c).source ∩ (χ P.c) ⁻¹' P.U

theorem isOpen : IsOpen P.domain :=
  (χ P.c).continuousOn.isOpen_inter_preimage (χ P.c).open_source P.op

theorem inverse_mem (hz : z ∈ P.U) : (χ P.c).symm z ∈ P.domain :=
  ⟨(χ P.c).map_target (P.target hz),
    show (χ P.c) ((χ P.c).symm z) ∈ P.U by rwa [(χ P.c).right_inv (P.target hz)]⟩

theorem corrected {x : M} (hx : x ∈ P.domain) :
    P.F (χ P.c x) = u x + B * P.V (χ P.c x) := by
  rw [P.correct _ hx.2, (χ P.c).left_inv hx.1]

theorem trace {x : M} (hx : x ∈ P.domain) {v : M → ℝ} (hv : Smooth n v)
    (hf : ContDiffAt ℝ 2 f (χ P.c x)) (hl : ∀ w, 0 ≤ leviForm f (χ P.c x) w)
    (he : v ∘ (χ P.c).symm =ᶠ[𝓝 (χ P.c x)] f - B • P.V) :
    -(B * n) ≤ g.laplacian v x := by
  let z := χ P.c x
  have hp := P.pos z hx.2
  have hd := (P.regular z hx.2).of_le (m := 2) (by simp)
  have hsm : ContDiffAt ℝ 2 (B • P.V) z := contDiffAt_const.smul hd
  rw [g.laplacian_eq_inChart hv P.c hx.1]
  change -(B * n) ≤ RCLike.re ((g.metricInChart P.c (χ P.c x))⁻¹ *
    (ddbar (v ∘ (χ P.c).symm) (χ P.c x)).coeffMatrix).trace
  rw [P.metric x hx.1 hx.2, ddbar_congr he]
  change -(B * n) ≤ relTrace (ddbar P.V z) (ddbar (f - B • P.V) z)
  rw [ddbar_sub hf hsm, ddbar_smul hd, relTrace_sub, relTrace_smul, relTrace_self hp]
  exact neg_le_sub_iff_le_add.mpr (by
    linarith [relTrace_nonneg hp (nonnegative_ddbar hf hl)])

end Patch

end SmallEigenvalues.PSH
