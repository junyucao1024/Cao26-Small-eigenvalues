module

public import SmallEigenvalues.Sobolev.Restriction

/-!
# The two scalar cutoffs and their uniform gradient bounds

Bound their coordinate derivatives on the ambient closed ball. The
intrinsic gradient bound follows by applying the immersion estimate on
the support; it is zero off the support.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ}
    {D : Degeneration E X n}

namespace Ambient

variable (P : Ambient D)

local notation "M" => level D.π s
local notation "χ" => extChartAt 𝓘(ℝ, Space n)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]

def middle : ContDiffBump P.origin :=
  ⟨4 * P.R, 5 * P.R, mul_pos (by norm_num) P.pos, by linarith [P.pos]⟩

def inner : ContDiffBump P.origin :=
  ⟨1 * P.R, 2 * P.R, mul_pos one_pos P.pos, by linarith [P.pos]⟩

@[expose] def cut (f : ContDiffBump P.origin) (s : ℂ) : level D.π s → ℝ :=
  P.extend (⇑f) ∘ Subtype.val

variable (f : ContDiffBump P.origin) {b : ℝ}

omit [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E] [T2Space X] in
theorem cut_range (s : ℂ) (x : level D.π s) : P.cut f s x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x.val ∈ P.chart.source
  · rw [cut, Function.comp_apply, P.extend_eq _ hx]
    exact ⟨f.nonneg, f.le_one⟩
  · simp [cut, extend, hx]

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem middle_support : tsupport (P.cut P.middle s) ⊆ P.zone s 6 :=
  P.support_zone (r := 5) (by norm_num) (by norm_num) P.middle.support_eq.subset

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem inner_support : tsupport (P.cut P.inner s) ⊆ P.zone s 3 :=
  P.support_zone (r := 2) (by norm_num) (by norm_num) P.inner.support_eq.subset

omit [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E] [T2Space X] in
theorem middle_one {x y : M} (hx : x ∈ P.zone s 3)
    (hy : y ∈ window (P.zone s 6) (P.coordinate s) x P.R) :
    P.cut P.middle s y = 1 := by
  have hx' := P.zone_mono (by norm_num : (3 : ℝ) ≤ 6) hx
  have hd : dist (P.coordinate s y) (P.coordinate s x) < P.R := hy.2
  rw [P.coordinate_eq hy.1, P.coordinate_eq hx'] at hd
  rw [cut, Function.comp_apply, P.extend_eq _ hy.1.1]
  apply P.middle.one_of_mem_closedBall
  change dist (P.chart y.val) P.origin ≤ 4 * P.R
  linarith only [hd, show dist (P.chart x.val) P.origin < 3 * P.R from hx.2,
    dist_triangle (P.chart y.val) (P.chart x.val) P.origin]

omit [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E] [T2Space X] in
theorem inner_one {x : M} (hx : x ∈ P.zone s 1) : P.cut P.inner s x = 1 := by
  rw [cut, Function.comp_apply, P.extend_eq _ hx.1]
  exact P.inner.one_of_mem_closedBall (ball_subset_closedBall hx.2)

@[expose] def DerivBound (f : ContDiffBump P.origin) (b : ℝ) :=
  ∀ v ∈ closedBall P.origin (8 * P.R), P.K * ‖fderiv ℝ (⇑f) v‖ ^ 2 ≤ b ^ 2

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] in
theorem deriv_bound : ∃ b : ℝ, 0 < b ∧ P.DerivBound f b := by
  let := FiniteDimensional.proper ℂ E
  have hf : ContDiff ℝ ∞ (⇑f) := f.contDiff
  have hc := (hf.continuous_fderiv (by simp))
  obtain ⟨B, hB⟩ := (isCompact_closedBall P.origin (8 * P.R)).exists_bound_of_continuousOn
    hc.continuousOn
  have hk := P.bound.pos
  refine ⟨1 + √(P.K * B ^ 2), by positivity, fun v hv => ?_⟩
  have ht := Real.sq_sqrt (show 0 ≤ P.K * B ^ 2 by positivity)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB v hv) 2) hk.le).trans
    (by nlinarith only [ht, Real.sqrt_nonneg (P.K * B ^ 2)])

variable [ChartedSpace (Space n) (level D.π s)] [IsManifold 𝓘(ℂ, Space n) ω (level D.π s)]
    {g : KahlerForm n (level D.π s)} (H : Realizes (s := s) (π := D.π) E D.frames (Homeomorph.refl (level D.π s)) g)
    {x : (level D.π s)}

include H

theorem cut_smooth (hf : f.rOut ≤ 8 * P.R) : Smooth n (P.cut f s) :=
  P.smooth_extension H f.contDiff (f.support_eq.subset.trans (ball_subset_ball hf))

omit [FiniteDimensional ℂ E] [T2Space X] in
theorem cut_grad (hs : tsupport (P.cut f s) ⊆ P.zone s 6) (hb : 0 < b)
    (hd : P.DerivBound f b) (x : M) : grad g (P.cut f s) x ≤ b := by
  by_cases hx : x ∈ P.zone s 6
  · have he : P.cut f s =ᶠ[𝓝 x] (⇑f) ∘ P.coordinate s := by
      filter_upwards [(P.zone_open _ _).mem_nhds hx] with y hy
      simp only [cut, Function.comp_apply, P.extend_eq _ hy.1, P.coordinate_eq hy]
    have hi : P.coordinate s x ∈ closedBall P.origin (8 * P.R) := by
      rw [P.coordinate_eq hx]
      exact P.mem_full hx
    apply le_of_sq_le_sq _ hb.le
    rw [grad_sq]
    exact ((P.immersed H hx).cutoff P.bound hi
      ((f.contDiff (n := 1)).differentiable (by simp) _) he).trans (hd _ hi)
  · have he : P.cut f s =ᶠ[𝓝 x] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hs h)
    rw [grad_zero g he]
    exact hb.le

theorem inner_smooth : Smooth n (P.cut P.inner s) :=
  P.cut_smooth _ H (show 2 * P.R ≤ 8 * P.R by linarith [P.pos])

theorem middle_smooth : Smooth n (P.cut P.middle s) :=
  P.cut_smooth _ H (show 5 * P.R ≤ 8 * P.R by linarith [P.pos])

end Ambient

end SmallEigenvalues.Sobolev
