module

public import SmallEigenvalues.Resolution.Parameters
public import SmallEigenvalues.Regular.Scaling
import PshLines.PlurisubharmonicPullback
import UniformSkoda.TransportPsh

/-!
# Pulling back singular fibre potentials

If s = t^N, multiplying the pulled-back potential by N converts a
correction at scale |log |s|| to a correction at scale |log |t||.
All identities include negative-infinite values.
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

namespace Resolved

open PshLines
open scoped ENNReal

variable {F : Set (Frame X)} (R : Resolved D Y F) [Nonempty (level D.π (t ^ R.N))] (Z : LogTest D (t ^ R.N) F)

@[expose] def scaled (y : Y) : EReal :=
  (R.N : ℝ) * Z.u (R.point t y)

theorem weight (α : ℝ) (y : Y) :
    Skoda.exponentialWeight α (R.scaled Z y) = Z.weight (R.N * α) (R.point t y) := by
  rw [scaled, Skoda.exponentialWeight, LogTest.weight, Skoda.exponentialWeight, ← mul_assoc,
    ← EReal.coe_mul, neg_mul, mul_comm α]


theorem chart_psh (hc : c ∈ R.model.atlas) (ht : t ≠ 0) :
    c.IsPsh t (R.scaled Z) := by
  let e := split (R.dim c hc)
  let U : Set (LogSpace c.p c.q) := logParam (t / c.a) ⁻¹' ball 0 1
  have ho : IsOpen U := isOpen_ball.preimage (differentiable_logParam _).continuous
  let q := R.point t ∘ c.lift t ∘ e
  obtain ⟨V, hv, hm, he⟩ := R.potential c hc
  have hV {w : LogSpace c.p c.q} (hw : w ∈ U) :
      (R.point t (c.lift t w)).val = R.μ (c.map (logParam (t / c.a) w)) :=
    R.point_val (R.lift_level hc hw)
  have hq (z : Space n) (hz : z ∈ e ⁻¹' U) : Param E q z := R.param_log hc ht hz
  have hqV (z : Space n) (hz : z ∈ e ⁻¹' U) : (q z).val ∈ V.domain := by
    change (R.point t (c.lift t (e z))).val ∈ V.domain
    rw [hV hz]
    exact hm hz
  have h := Z.corrected q _ (ho.preimage e.continuous) hq V hv hqV
  have hn : 0 < (R.N : ℝ) := by exact_mod_cast R.pos
  have h' := plurisubharmonicOn_pos_mul (h.comp_continuousLinearMap e.symm.toContinuousLinearMap) hn
  intro z hz
  have hzu : z ∈ U := logParam_mem_ball (div_ne_zero ht c.a_ne) hz
  have hz' : e.symm z ∈ e ⁻¹' U := by rwa [mem_preimage, e.apply_symm_apply]
  apply (h' z hz').congr
  filter_upwards [ho.eventually_mem hzu] with w hw
  change (R.N : ℝ) * (Z.u (q (e.symm w)) +
    ((V.pot (q (e.symm w)).val / logLength (t ^ R.N) : ℝ) : EReal)) = _
  have heq : q (e.symm w) = R.point t (c.lift t w) :=
    congrArg (R.point t ∘ c.lift t) (e.apply_symm_apply w)
  rw [heq, hV hw, scaled, he hw]
  have hh := LogTest.correction (Z.u (R.point t (c.lift t w)))
    (V.pot (R.μ (c.map (logParam (t / c.a) w)))) (logLength t) hn
  rw [← R.logLength_pow] at hh
  rw [hh]
  rfl

theorem normalized (ht : t ≠ 0) :
    R.model.Normalized t (R.scaled Z) := by
  have hn : 0 < (R.N : ℝ) := by exact_mod_cast R.pos
  refine ⟨?_, ?_, fun _ hc => R.chart_psh Z hc ht⟩
  · exact upperSemicontinuousOn_pos_mul
      ((Z.upper.upperSemicontinuousOn univ).comp R.point_continuous (mapsTo_univ _ _)) hn
  · apply IsGreatest.csSup_eq
    obtain ⟨x, hx⟩ := Z.maximum
    obtain ⟨y, hy, he⟩ := R.surj ht (mem_univ x)
    refine ⟨⟨y, hy, by simp [scaled, he, hx]⟩, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact (mul_le_mul_of_nonneg_left (Z.nonpos _) (EReal.coe_nonneg.mpr hn.le)).trans_eq (mul_zero _)

end Resolved
end SmallEigenvalues
