module

public import SmallEigenvalues.Retraction.Resolved
public import SmallEigenvalues.Retraction.Logarithmic

/-!
# Energy of the transported cutoffs from the central slice

The central form need only be smooth. Its adjugate bounds the central
energy by a constant times the squared real differential. The integral
comparison for the actual flow then costs at most one further constant
times this same central integral.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold Classical

namespace SmallEigenvalues.Resolved

open Fibre Transport Upper.Flow

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {t : ℂ} {ε K : ℝ}
    (R : Resolved D Y) {A : Atlas R.model} {b b' x y : Y}

open ProductGraph

variable (P : Panel A) {u : Space n} {z : Ambient P.c.p P.c.q}
    (F : P.Motion ε t K)

open Retraction

local notation "dP" => R.dim P.c P.member
local notation "ι" => flat dP
local notation "Q" => transfer dP F

open Upper MeasureTheory ContinuousAlternatingMap
open scoped ENNReal

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem central_cost_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, ∀ u ∈ domain dP r, ∀ L : Space n →L[ℝ] ℝ,
      dirichlet (ddbar (R.facePotential P 0) u).coeffMatrix L ≤ C * ‖L‖ ^ 2 := by
  let U := closedBall (0 : Ambient P.c.p P.c.q) (3/4)
  have hs (z) (hz : z ∈ U) : ContDiffAt ℝ 2 (P.c.pot ∘ swapFirst P.i) z :=
    (R.potential_on_panel P (closedBall_subset_ball (by norm_num : (3:ℝ)/4 < 1) hz)).of_le
      (by simp)
  obtain ⟨C, hC, hc⟩ := dirichlet_chart_bound n (isCompact_closedBall _ _) hs ‖ι‖
  refine ⟨C, hC, fun r u hu L => ?_⟩
  rw [facePotential, R.zero_graph]
  exact hc ι u (ι).contDiff.contDiffAt hu.1 (by rw [(ι).hasFDerivAt.fderiv]) L

variable [T2Space Y]

theorem density_integral :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : Y) (r : ℝ), 0 < r → r ≤ 1/2 → 1 ≤ -Real.log r →
      ∀ t : ℂ, ∀ [Nonempty (level D.π (t ^ R.N))], t ≠ 0 →
      ∀ K : ℝ, ∀ F : P.Motion r t K,
      let e := cost (R.facePotential P t) (R.trial A b r t ∘ R.surface P t)
      IntegrableOn e (R.arrivals P F) ∧
        (∫ u in R.arrivals P F, e u) ≤ B / (-Real.log r) := by
  obtain ⟨C, hC, hc⟩ := R.central_cost_bound P
  obtain ⟨A₁, hA, ha⟩ := R.retracted_energy P
  obtain ⟨D', hD, hd⟩ := P.localTest_bound
  obtain ⟨B, hB, hb⟩ := cutoff_energy dP D' hD
  refine ⟨(A₁ + C) * B, by positivity, fun b r hr hr' hL t hn ht K F => ?_⟩
  have h₁ : r < 1 := hr'.trans_lt (by norm_num)
  let U := domain dP r
  let f := R.centralTest P b r
  let L := ∫ u in U, ‖fderiv ℝ f u‖ ^ 2
  have h₀ : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hi, hi₀, hiL, h⟩ := ha b F ht hr hr'
  have hgrad : L ≤ B / (-Real.log r) := hb r hr h₁ hL (P.localTest b r)
    (fun _ hu => (P.localTest_smooth b hr h₁ (R.central_flat P hu)).differentiableAt (by simp))
    (fun _ hu => hd b r hr h₁ _ (R.central_flat P hu)) hiL
  have hcost : (∫ u in U, cost (R.facePotential P 0) f u) ≤ C * L := by
    unfold L
    rw [← integral_const_mul]
    apply integral_mono_ae hi₀ (hiL.const_mul C)
    exact (ae_restrict_mem (compact_domain dP r).measurableSet).mono fun u hu =>
      hc r u hu (fderiv ℝ f u)
  refine ⟨hi, (sub_le_iff_le_add.mp (abs_le.mp h).2).trans ?_⟩
  have hs : A₁ * (K * √‖t‖) ≤ A₁ :=
    mul_le_of_le_one_right hA.le (F.small.trans (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_right hs h₀) hcost).trans ?_
  rw [← add_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hgrad (add_nonneg hA.le hC.le)

end SmallEigenvalues.Resolved
