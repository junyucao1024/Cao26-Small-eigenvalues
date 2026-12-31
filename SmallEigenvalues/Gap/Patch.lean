module

public import SmallEigenvalues.Sheets.Propagation
public import SmallEigenvalues.Regular.Density

/-!
# Fixed-size ordinary coordinate patches on the cyclic cover
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

private def expand (c : Space n) {ε : ℝ} (he : 0 < ε) : (ℂ × Space n) ≃ₜ (ℂ × Space n) where
  toFun w := (w.1, (ε : ℂ) • w.2 + c)
  invFun w := (w.1, (ε : ℂ)⁻¹ • (w.2 - c))
  left_inv w := by simp only [add_sub_cancel_right, Prod.eta, inv_smul_smul₀ (show (ε : ℂ) ≠ 0 by exact_mod_cast he.ne')]
  right_inv w := by simp [smul_inv_smul₀ (show (ε : ℂ) ≠ 0 by exact_mod_cast he.ne')]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def rescale (B : RootBox E π n m d) (c : Space n) {ε : ℝ} (he : 0 < ε) :
    RootBox E π n m d where
  g := B.g
  box := {
    chart := B.box.chart.trans (expand c he).symm.toOpenPartialHomeomorph
    forward := by
      have ha : ContDiff ℂ ω (expand c he).symm := by
        change ContDiff ℂ ω (fun w : ℂ × Space n => (w.1, (ε : ℂ)⁻¹ • (w.2 - c)))
        fun_prop
      intro y hy
      exact (ha.contDiffAt.contMDiffAt.comp y
        (B.box.forward.contMDiffAt (B.box.chart.open_source.mem_nhds hy.1))).contMDiffWithinAt
    backward := by
      have ha : ContDiff ℂ ω (expand c he) := by
        change ContDiff ℂ ω (fun w : ℂ × Space n => (w.1, (ε : ℂ) • w.2 + c))
        fun_prop
      intro y hy
      exact ((B.box.backward.contMDiffAt (B.box.chart.open_target.mem_nhds hy.2)).comp y
        ha.contDiffAt.contMDiffAt).contMDiffWithinAt
    base := fun y hy => B.box.base y hy.1 }
  pos := B.pos
  ram := B.ram
  dvd := B.dvd
  eq := fun y hy => B.eq y hy.1

structure Patch {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} (D : Degeneration E X n) (m : ℕ) where
  d : ℕ
  B : RootBox E D.π n m d
  ζ : ℂ
  phase : ζ ^ d = 1
  V : UniformSkoda.Snc.Frame X
  frame : V ∈ D.frames
  r : ℝ
  pos : 0 < r
  tube : ∀ b ∈ closedBall (0 : ℂ) r, ∀ z ∈ closedBall (0 : Space n) 2, (b, z) ∈ B.box.tube V

namespace Patch

variable (P : Patch D m)

@[expose] def Contains (p : Point E D.π m) :=
  p.x ∈ P.B.box.chart.source ∧ P.B.box.coord p.x ∈ ball (0 : Space n) 1 ∧
    p.value P.B.label = P.ζ

theorem near {p : Point E D.π m} (hp : P.Contains p) :
    ∀ᶠ q in 𝓝 p, P.Contains q := by
  have h := P.B.box.analytic_coord hp.1
  filter_upwards [P.B.phase_near hp.1,
    continuous_projection.continuousAt.eventually
      (h.continuousAt.eventually (isOpen_ball.eventually_mem hp.2.1))] with q hq hq'
  exact ⟨hq.1, hq', hq.2.trans hp.2.2⟩

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]

theorem centered (D : Degeneration E X n) {p : Z E D.π} (hp : p ∈ good E D.π n (degree E D.π)) :
    ∃ P : Patch D (degree E D.π), P.Contains p := by
  obtain ⟨d, g, hg⟩ := hp
  obtain ⟨B, hb, hx⟩ := hg.box D.degree_pos (D.root_dvd hg)
  obtain ⟨V, hv, hv'⟩ := D.kahler.cover p.x
  let c := B.box.coord p.x
  have h₀ : B.g p.x = 0 := hb ▸ hg.2.1
  have hu : (0, c) ∈ B.box.tube V :=
    ⟨B.box.coord_mem hx h₀, show B.box.point 0 c ∈ V.domain by
      change B.box.point 0 (B.box.coord p.x) ∈ _
      rwa [B.box.recover hx h₀]⟩
  obtain ⟨δ, hδ, he⟩ := nhds_basis_closedBall.mem_iff.mp ((B.box.isOpen_tube V).mem_nhds hu)
  have hε : 0 < δ / 2 := half_pos hδ
  let A := rescale B c hε
  have ht (b : ℂ) (h : b ∈ closedBall (0 : ℂ) δ) (z : Space n) (hz : z ∈ closedBall 0 2) :
      (b, z) ∈ A.box.tube V := by
    have h' : (b, ((δ/2 : ℝ) : ℂ) • z + c) ∈ closedBall ((0 : ℂ), c) δ := by
      rw [mem_closedBall, Prod.dist_eq]
      change max (dist b 0) (dist (((δ/2 : ℝ) : ℂ) • z + c) c) ≤ δ
      rw [dist_eq_norm (_ + c) c, add_sub_cancel_right, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact max_le (mem_closedBall.mp h) ((mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.mp hz) hε.le).trans_eq (div_mul_cancel₀ _ (by norm_num)))
    exact ⟨⟨trivial, (he h').1⟩, (he h').2⟩
  have ha : p.x ∈ A.box.chart.source := ⟨hx, trivial⟩
  refine ⟨⟨d, A, p.value A.label, A.phase_pow ha, V, hv, δ, hδ, ht⟩, ha, ?_, rfl⟩
  change ((δ/2 : ℝ) : ℂ)⁻¹ • (c - c) ∈ ball (0 : Space n) 1
  simp

end Patch

end SmallEigenvalues.Gap
