module

public import SmallEigenvalues.Transport.Chart
public import SmallEigenvalues.Upper.Flow.Quotient

/-!
# A compatible positive Hermitian cometric near the central fibre

The sum has a strictly positive term in the shrunken part of each
selected chart. Compactness of the unit covector sphere gives both
estimates for the dual pairing, with the same constant near crossings.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

namespace Atlas

variable {z : Ambient c.p c.q} {w : Ambient d.p d.q}
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}

variable (A : Atlas M)

open Upper.Flow

@[expose] def dual (c : Chart Y) (z : Ambient c.p c.q)
    (D : Ambient c.p c.q →L[ℂ] ℂ) : Ambient c.p c.q :=
  ∑ b : ↥A.charts, A.term c b z D

theorem dual_scale (D : Ambient c.p c.q →L[ℂ] ℂ) (a : ℂ) :
    A.dual c z (a • D) = conj a • A.dual c z D := by
  simp only [dual, A.term_scale, Finset.smul_sum]

theorem dual_change (hd : d ∈ M.atlas) (ht : IsTransition c d z w T)
    (D : Ambient d.p d.q →L[ℂ] ℂ) :
    fderiv ℂ T z (A.dual c z (D.comp (fderiv ℂ T z))) = A.dual d w D := by
  simp only [dual, map_sum, A.term_change hd ht]

theorem dual_smooth [T2Space Y] (hc : c ∈ M.atlas)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {x : Z}
    {f : Z → Ambient c.p c.q} {D : Z → Ambient c.p c.q →L[ℂ] ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hD : ContDiffAt ℝ ∞ D x) (hz : f x ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (fun a => A.dual c (f a) (D a)) x :=
  ContDiffAt.sum fun b _ => A.term_smooth hc b hf hD hz

theorem dual_positive (hc : c ∈ A.charts) (hz : z ∈ closedBall 0 (7/8))
    {D : Ambient c.p c.q →L[ℂ] ℂ} (hD : D ≠ 0) :
    0 < (D (A.dual c z D)).re := by
  rw [dual, map_sum, Complex.re_sum]
  refine Finset.sum_pos' (fun b _ => A.term_nonneg b _) ⟨⟨c, hc⟩, Finset.mem_univ _, ?_⟩
  have hz' : z ∈ ball 0 1 := closedBall_subset_ball (by norm_num) hz
  rw [A.term_eq ⟨c, hc⟩ (BringsBack.refl _ hz')]
  exact Average.positive _ _ _ hz hD

theorem dual_ne (hc : c ∈ A.charts) (hz : z ∈ closedBall 0 (7/8))
    {D : Ambient c.p c.q →L[ℂ] ℂ} (hD : D ≠ 0) :
    D (A.dual c z D) ≠ 0 := by
  intro h
  have he := A.dual_positive hc hz hD
  rw [h, Complex.zero_re] at he
  exact lt_irrefl _ he

private theorem norm_ratio {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (H : (V →L[ℂ] ℂ) → V)
    (hs : ∀ D (a : ℂ), H (a • D) = conj a • H D)
    {B : ℝ} (hb : ∀ D, ‖D‖ = 1 → ‖H D‖ ^ 2 + ‖D‖ ^ 2 ≤ B * ‖D (H D)‖)
    (D : V →L[ℂ] ℂ) : DualBound B D (H D) := by
  by_cases hd : D = 0
  · subst D
    have h0 : H 0 = 0 := by
      have hh := hs 0 0
      have hz : (0 : ℂ) • (0 : V →L[ℂ] ℂ) = 0 :=
        ContinuousLinearMap.ext fun _ => zero_mul _
      rwa [hz, map_zero, zero_smul] at hh
    constructor <;> simp [h0]
  let r : ℂ := (‖D‖ : ℂ)⁻¹
  have hr : 0 < ‖r‖ := norm_pos_iff.mpr (inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)))
  have hn : ‖r • D‖ = 1 := by
    rw [norm_smul]
    simp [r, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have h := hb _ hn
  rw [hs, show (r • D) (conj r • H D) = r • D (conj r • H D) from rfl,
    map_smul, norm_smul, norm_smul, norm_smul,
    norm_smul, Complex.norm_conj] at h
  have hh : ‖H D‖ ^ 2 + ‖D‖ ^ 2 ≤ B * ‖D (H D)‖ := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    convert h using 1 <;> ring
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans hh,
    (le_add_of_nonneg_left (sq_nonneg _)).trans hh⟩

theorem dual_bounds [T2Space Y] (hc : c ∈ A.charts) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ closedBall 0 (7/8), ∀ D,
      DualBound B D (A.dual c z D) := by
  let V := Ambient c.p c.q
  let K := closedBall (0 : V) (7/8) ×ˢ sphere (0 : V →L[ℂ] ℂ) 1
  let H (u : V × (V →L[ℂ] ℂ)) := A.dual c u.1 u.2
  let r (u : V × (V →L[ℂ] ℂ)) := (‖H u‖ ^ 2 + ‖u.2‖ ^ 2) / ‖u.2 (H u)‖
  have ne (u) (hu : u ∈ K) : u.2 (H u) ≠ 0 := by
    apply A.dual_ne hc hu.1
    exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hu.2).trans_ne one_ne_zero)
  have h : ContinuousOn r K := by
    intro u hu
    have hH : ContDiffAt ℝ ∞ H u := A.dual_smooth (A.member c hc) contDiffAt_fst contDiffAt_snd
      (closedBall_subset_ball (by norm_num) hu.1)
    have he : ContinuousAt (fun v => v.2 (H v)) u :=
      (Frame.smooth_apply contDiffAt_snd hH).continuousAt
    exact (((hH.continuousAt.norm.pow 2).add (continuousAt_snd.norm.pow 2)).div
      he.norm (norm_ne_zero_iff.mpr (ne u hu))).continuousWithinAt
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn h
  refine ⟨max B 1, le_max_right _ _, fun z hz => norm_ratio _ (fun D a => A.dual_scale D a) ?_⟩
  intro D hd
  have hu : (z, D) ∈ K := ⟨hz, mem_sphere_zero_iff_norm.mpr hd⟩
  apply (div_le_iff₀ (norm_pos_iff.mpr (ne _ hu))).mp
  exact (le_abs_self (r (z, D))).trans ((hb _ hu).trans (le_max_left _ _))

end Atlas
end SmallEigenvalues.Transport
