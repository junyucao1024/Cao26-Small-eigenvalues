module

public import SmallEigenvalues.PSH.Partition
public import SmallEigenvalues.PSH.Truncation
public import SmallEigenvalues.Regular.Singular

/-!
# Bounded local representatives of the singular potential

On each chart truncate the normalized potential before adding the smooth
correction. Its two branches have the same correction. The lower branch
is plurisubharmonic by positivity of the background form. Shrinking the
chart and extending by zero gives the bounded representative for convolution.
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

variable {V : Space n → ℝ} {v : M → EReal}

theorem lower_branch (ho : IsOpen U) (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ V z)
    (hd : ∀ z ∈ U, (ddbar V z).IsPositive) (hb : 0 ≤ B) (a : ℝ) :
    PlurisubharmonicOn (fun z => ((B * V z + a : ℝ) : EReal)) U := by
  have hc : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun z => B * V z + a) z :=
    fun z hz => (contDiffAt_const.mul (hs z hz)).add contDiffAt_const
  refine psh_local ho hc fun z hz w => ?_
  have h := mul_nonneg hb ((hd z hz).isNonneg.2 w)
  have he := ddbar_eval ((hc z hz).of_le (by simp)) w
  change ddbar (fun y => (B • V) y + a) z _ = _ at he
  rw [ddbar_add_const, ddbar_smul ((hs z hz).of_le (by simp)),
    smul_apply, smul_eq_mul] at he
  linarith

theorem cut_corrected {Y : Type*} {v : Y → EReal} {q : Space n → Y} (ho : IsOpen U)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ V z) (hd : ∀ z ∈ U, (ddbar V z).IsPositive)
    (hb : 0 < B) (hn : ∀ x, v x ≤ 0)
    (hp : PlurisubharmonicOn (fun z => v (q z) + ((V z / (1/B) : ℝ) : EReal)) U)
    (k : ℕ) :
    PlurisubharmonicOn (fun z => ((cut v k (q z) + B * V z : ℝ) : EReal)) U := by
  have he : (fun z => ((cut v k (q z) + B * V z : ℝ) : EReal)) =
      fun z => max (v (q z) + ((V z / (1/B) : ℝ) : EReal)) ((B * V z + -(k : ℝ) : ℝ) : EReal) := by
    funext z
    rw [EReal.coe_add, cut_coe (hn _), div_div_eq_mul_div, div_one, mul_comm (V z) B,
      add_comm (B * V z), EReal.coe_add, EReal.coe_neg]
    rcases le_total (v (q z)) ((-(k : ℝ)) : EReal) with h | h
    · rw [max_eq_right h, max_eq_right (add_le_add_left h _)]
    · rw [max_eq_left h, max_eq_left (add_le_add_left h _)]
  rw [he]
  exact hp.max (lower_branch ho hs hd hb.le _)

/-- Shrink to a relatively compact ball. Only values inside it are used to
test the local Levi inequality, so the extension carries no boundary claim. -/
theorem patch_of_corrected [MeasurableSpace M] [BorelSpace M]
    (c : M) (ho : IsOpen U) (hc : χ c c ∈ U) (ht : U ⊆ (χ c).target)
    (hs : ∀ z ∈ U, ContDiffAt ℝ ∞ V z) (hd : ∀ z ∈ U, (ddbar V z).IsPositive)
    (hm : ∀ y ∈ (χ c).source, χ c y ∈ U →
      g.metricInChart c (χ c y) = (ddbar V (χ c y)).coeffMatrix)
    (hb : 0 < B) (ha : UpperSemicontinuous v) (hn : ∀ x, v x ≤ 0)
    (hp : PlurisubharmonicOn
      (fun z => v ((χ c).symm z) + ((V z / (1/B) : ℝ) : EReal)) U) (k : ℕ) :
    ∃ P : Patch g (cut v k) B, c ∈ P.domain := by
  obtain ⟨r, hr, hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hc)
  let W := ball (χ c c) r
  have hw : W ⊆ U := ball_subset_closedBall.trans hu
  have hw' : MeasurableSet W := measurableSet_ball
  have hv : ContinuousOn V (closedBall (χ c c) r) :=
    fun z hz => (hs z (hu hz)).continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hv
  have hL' : 0 ≤ L := (norm_nonneg _).trans (hL _ (mem_closedBall_self hr.le))
  let G := fun z => cut v k ((χ c).symm z) + B * V z
  have hG : ∀ z ∈ W, ‖G z‖ ≤ k + ‖B‖ * L := by
    intro z hz
    exact (norm_add_le _ _).trans (add_le_add (cut_bound (hn _) k)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (hL _ (ball_subset_closedBall hz)) (norm_nonneg _))))
  let F := W.indicator G
  have he : ∀ z ∈ W, F z = G z := fun _ hz => indicator_of_mem hz _
  refine ⟨⟨c, W, isOpen_ball, hw.trans ht, V, fun _ hz => hs _ (hw hz),
    fun _ hz => hd _ (hw hz), fun _ hy hz => hm _ hy (hw hz), F, he, ?_, ?_, ?_⟩,
      mem_chart_source _ _, mem_ball_self hr⟩
  · intro z hz
    apply (cut_corrected ho hs hd hb hn hp k z (hw hz)).congr
    filter_upwards [isOpen_ball.eventually_mem hz] with y hy
    exact congrArg (fun t : ℝ => (t : EReal)) (he y hy).symm
  · have hq := ((χ c).continuousOn_symm.mono (hw.trans ht)).aemeasurable
      (μ := volume) hw'
    have hv' := ((hv.mono ball_subset_closedBall).const_mul B).aestronglyMeasurable
      (μ := volume) hw'
    have hgi : IntegrableOn G W volume :=
      .of_bound measure_ball_lt_top
        (((cut_upper ha hn k).measurable.comp_aemeasurable hq).aestronglyMeasurable.add
          hv') _ ((ae_restrict_mem hw').mono hG)
    exact ((integrable_indicator_iff hw').mpr hgi).locallyIntegrable
  · refine ⟨k + ‖B‖ * L, fun z => ?_⟩
    by_cases hz : z ∈ W
    · rw [he _ hz]
      exact hG z hz
    · rw [show F z = 0 from indicator_of_notMem hz _, norm_zero]
      positivity

end SmallEigenvalues.PSH
