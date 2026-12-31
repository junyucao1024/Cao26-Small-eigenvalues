module

public import SmallEigenvalues.Semi.Slice
public import SmallEigenvalues.Semi.Dominance

/-!
# Central top wedge in coordinates

We compute the determinant of the complex Hessian of the restricted
potential on the full coordinate hyperplane. The matrix may have
zero determinant. On the one-branch locus a positive determinant is
equivalent to positivity on the vertical tangent space.
-/

public section
noncomputable section

open Set Metric Filter Matrix
open UniformSkoda UniformSkoda.Snc UniformSkoda.Kahler UniformSkoda.TestFunction
open scoped Topology ContDiff ComplexOrder

namespace SmallEigenvalues.Semipositive

open Upper

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    (b : Semipositive S) {i : I} (D : Sheet S i) {z : Fin n → ℂ} {V : Frame X}

theorem vertical_positive {P : S.Polydisc} {w : Ambient P.p P.q} (hw : w ∈ ball 0 1)
    (hp : b.PositiveAt (P.map w)) (hv : V ∈ b.frames) (hm : P.map w ∈ V.domain)
    {v : Ambient P.p P.q} (ht : v ∈ tangent P.a w) (hne : v ≠ 0) :
    0 < levi (V.pot ∘ P.map) w v := by
  obtain ⟨Q, u, hu, he, W, hw', hm', hpos⟩ := hp
  have h₁ := ball_subset_closedBall hw
  have h₂ := ball_subset_closedBall hu
  have hmW : P.map w ∈ W.domain := he ▸ hm'
  rw [b.agree P V W hv hw' w h₁ hm hmW, levi_congr (P.transition_comp Q hw hu he W.pot)]
  have hd : ContDiffAt ℝ 2 (W.pot ∘ Q.map) ((Q.map.symm ∘ P.map) w) := by
    rw [P.transition_eq Q hw hu he]
    exact (b.smooth Q W hw' _ h₂ hm').of_le (by simp)
  rw [levi_comp hd (P.transition_contDiffAt Q hw hu he), P.transition_eq Q hw hu he]
  apply hpos _ ((P.transition_mem_tangent Q hw hu he v).mpr ht)
  intro hn
  apply hne
  rw [← P.transition_fderiv_left_inverse Q hw hu he v, hn, map_zero]

@[expose] def matrix (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  hessian ((b.cover (D.param z)).choose.pot ∘ D.param) z

@[expose] def density (z : Fin n → ℂ) : ℝ :=
  (2 : ℝ) ^ n * n.factorial * (b.matrix D z).det.re

theorem smooth_param (hz : z ∈ D.full) (hv : V ∈ b.frames) (hm : D.param z ∈ V.domain) :
    ContDiffAt ℝ 2 (V.pot ∘ D.param) z :=
  ((b.smooth D.P V hv _ hz hm).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).comp _
    ((D.slice.contDiff (𝕜 := ℂ)).restrict_scalars ℝ).contDiffAt

theorem levi_param (hz : z ∈ D.full) (hv : V ∈ b.frames) (hm : D.param z ∈ V.domain)
    (v : Fin n → ℂ) : levi (V.pot ∘ D.param) z v =
      levi (V.pot ∘ D.P.map) (D.slice z) (D.slice v) := by
  change levi ((V.pot ∘ D.P.map) ∘ D.slice) z v = _
  rw [levi_comp ((b.smooth D.P V hv _ hz hm).of_le (by simp)) D.slice.contDiff.contDiffAt,
    D.slice.fderiv]

theorem matrix_eq (hz : z ∈ D.full) (hv : V ∈ b.frames) (hm : D.param z ∈ V.domain) :
    b.matrix D z = hessian (V.pot ∘ D.param) z := by
  obtain ⟨hw, hm'⟩ := (b.cover (D.param z)).choose_spec
  have hd := b.smooth_param D hz hw hm'
  refine hessian_unique (hessian_hermitian hd) (b.smooth_param D hz hv hm) ?_
  intro v
  unfold matrix
  rw [← levi_eq hd, b.levi_param D hz hv hm, b.levi_param D hz hw hm',
    b.agree D.P _ _ hv hw _ hz hm hm']

theorem continuous_matrix : ContinuousOn (b.matrix D) D.full := by
  intro z hz
  obtain ⟨V, hv, hm⟩ := b.cover (D.param z)
  have hc : ContinuousAt D.param z :=
    (D.P.map.continuousAt (D.P.source hz)).comp D.slice.continuous.continuousAt
  change Tendsto (b.matrix D) _ _
  rw [b.matrix_eq D hz hv hm]
  refine (hessian_continuousAt (b.smooth_param D hz hv hm)).continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (hc.eventually (V.isOpen.eventually_mem hm)).filter_mono
    nhdsWithin_le_nhds] with w hw hw'
  exact (b.matrix_eq D hw hv hw').symm

theorem continuous_density : ContinuousOn (b.density D) D.full :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_const.mul (b.continuous_matrix D).domRestrict.matrix_det.re)

theorem matrix_nonneg (hz : z ∈ D.full) : (b.matrix D z).PosSemidef := by
  obtain ⟨V, hv, hm⟩ := b.cover (D.param z)
  rw [b.matrix_eq D hz hv hm]
  have hd := b.smooth_param D hz hv hm
  have hh := hessian_hermitian hd
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun v => Complex.nonneg_iff.mpr ?_⟩
  have hl : 0 ≤ levi (V.pot ∘ D.param) z v := by
    rw [b.levi_param D hz hv hm]
    exact b.nonneg D.P V hv _ hz hm _
  rw [levi_eq hd, matrixLength] at hl
  exact ⟨by linarith, (hh.im_star_dotProduct_mulVec_self v).symm⟩

theorem density_nonneg (hz : z ∈ D.full) : 0 ≤ b.density D z :=
  mul_nonneg (by positivity) (Complex.nonneg_iff.mp (b.matrix_nonneg D hz).det_nonneg).1

theorem density_pos (hz : z ∈ D.domain) (hp : b.PositiveAt (D.param z)) :
    0 < b.density D z := by
  obtain ⟨V, hv, hm⟩ := b.cover (D.param z)
  have hz' := D.domain_sub hz
  have hd : (b.matrix D z).PosDef := by
    rw [b.matrix_eq D hz' hv hm]
    refine hessian_posDef (b.smooth_param D hz' hv hm) fun v hv' => ?_
    rw [b.levi_param D hz' hv hm]
    exact b.vertical_positive hz hp hv hm (D.slice_tangent z v)
      (fun he => hv' (D.slice_injective (he.trans (map_zero D.slice).symm)))
  exact mul_pos (by positivity) (Complex.pos_iff.mp hd.det_pos).1

theorem positive_of_density (hz : z ∈ D.domain)
    (hx : ∀ j, D.param z ∈ S.component j ↔ j = i)
    (hp : 0 < b.density D z) : b.PositiveAt (D.param z) := by
  have hz' := D.domain_sub hz
  have hd : (b.matrix D z).PosDef := by
    apply (b.matrix_nonneg D hz').posDef_iff_det_ne_zero.mpr
    intro he
    simp [density, he] at hp
  obtain ⟨V, hv, hm⟩ := b.cover (D.param z)
  refine ⟨D.P, D.slice z, hz, rfl, V, hv, hm, fun v ht hne => ?_⟩
  have he := D.slice_projection v (D.tangent_eq hz hx ht)
  have hv' : D.P.graphProjection v ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact hne he.symm
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hd).2 hv'
  have hl := b.levi_param D hz' hv hm (D.P.graphProjection v)
  rw [he, levi_eq (b.smooth_param D hz' hv hm), ← b.matrix_eq D hz' hv hm] at hl
  rw [← hl]
  exact mul_pos (by norm_num) (Complex.pos_iff.mp h).1

end SmallEigenvalues.Semipositive
