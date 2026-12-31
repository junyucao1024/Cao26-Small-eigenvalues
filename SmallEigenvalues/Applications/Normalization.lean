module

public import SmallEigenvalues.Applications.Dominance
public import SmallEigenvalues.Applications.Moments

/-!
# From a lower bound on the complex Hessian to normalized tests

The correction along each disc is an affine multiple of a local
potential. Both centering and positive scaling preserve negative
infinity, so no truncation at the poles is necessary.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction UniformSkoda.Snc
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {n : ℕ} {D : Degeneration E X n} {x : X} {s : ℂ} {V : Frame X}

namespace RelativePsh

variable {θ : LeviBound E X} {u : level D.π s → EReal} {C m : ℝ}

theorem maximum [CompactSpace (level D.π s)] (h : RelativePsh E D.π θ s u) :
    ∃ m : ℝ, sSup (range u) = m ∧ ∃ x, u x = m := by
  obtain ⟨y, hy⟩ := h.2.2.1
  have : Nonempty (level D.π s) := ⟨y⟩
  obtain ⟨x, _, hx⟩ := (h.1.upperSemicontinuousOn univ).exists_isMaxOn univ_nonempty isCompact_univ
  have hm := EReal.coe_toReal (h.2.1 x) ((bot_lt_iff_ne_bot.mpr hy).trans_le (hx (mem_univ y))).ne'
  refine ⟨(u x).toReal, ?_, x, hm.symm⟩
  rw [hm]
  exact IsGreatest.csSup_eq ⟨mem_range_self _, by rintro _ ⟨z, rfl⟩; exact hx (mem_univ z)⟩

private theorem affine_levi (m C : ℝ) {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    levi (fun w => -m + C * f w) z v = C * levi f z v := by
  let φ := fun r : ℝ => -m + C * r
  have hφ : deriv φ = fun _ => C := by
    funext t
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul C).const_add (-m)).deriv
  have h : ContDiffAt ℝ 2 φ (f z) := by unfold φ; fun_prop
  change levi (φ ∘ f) z v = _
  simp only [levi_scalar h hf, hφ, deriv_const', zero_mul, zero_add]

theorem center (h : RelativePsh E D.π θ s u)
    (hb : ∀ x ∈ D.π ⁻¹' closedBall 0 (1 / 2), θ.Dominates D x C)
    (hs : ‖s‖ ≤ 1 / 2) (hm : sSup (range u) = m) (he : ∃ x, u x = m) :
    NormalizedPotential E D.π D.frames s (1 / C) (fun x => u x + ((-m : ℝ) : EReal)) := by
  refine ⟨upperSemicontinuousOn_univ_iff.mp
    (upperSemicontinuousOn_add_coe (h.1.upperSemicontinuousOn univ) continuousOn_const), ?_, ?_⟩
  · apply IsGreatest.csSup_eq
    obtain ⟨x, hx⟩ := he
    have hz : (m : EReal) + ((-m : ℝ) : EReal) = 0 := by rw [← EReal.coe_add]; simp
    refine ⟨⟨x, by simpa only [hx] using hz⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (add_le_add_left ((le_sSup (mem_range_self y)).trans_eq hm) _).trans_eq hz
  intro V hv Ω ho q hq hV
  let f := V.pot ∘ (Subtype.val ∘ q)
  have hf : ∀ z ∈ Ω, ContDiffAt ℝ 2 f z := fun z hz =>
    (D.kahler.smooth_pull (hq.contMDiffAt (ho.mem_nhds hz)) hv (hV hz)).of_le (by simp)
  let a := fun w => -m + C * f w
  have ha : ContDiffOn ℝ 2 a Ω := fun z hz =>
    (contDiffAt_const.add (contDiffAt_const.mul (hf z hz))).contDiffWithinAt
  have hl : CircleSubmeanOn (fun z => u (q z) + (a z : EReal)) Ω := by
    apply h.2.2.2 Ω ho q hq a ha
    intro z hz v
    have hm' : (q z).val ∈ D.π ⁻¹' closedBall 0 (1 / 2) := by
      rw [mem_preimage, (show D.π (q z).val = s from (q z).property)]
      exact mem_closedBall_zero_iff.mpr hs
    rw [affine_levi _ _ (hf z hz)]
    exact hb _ hm' _ z rfl (hq.contMDiffAt (ho.mem_nhds hz)) V hv (hV hz) v
  have heq (z : ℂ) : u (q z) + ((-m : ℝ) : EReal) +
      ((V.pot (q z).val / (1 / C) : ℝ) : EReal) = u (q z) + (a z : EReal) := by
    rw [add_assoc, ← EReal.coe_add, div_div_eq_mul_div, div_one, mul_comm _ C]
    rfl
  simp_rw [heq]
  exact hl

theorem normalize (G : MetricFibre D s) (h : RelativePsh E D.π θ s u)
    (hc : 0 < C) (hb : ∀ x ∈ D.π ⁻¹' closedBall 0 (1 / 2), θ.Dominates D x C)
    (hs : s ≠ 0) (hs' : ‖s‖ ≤ 1 / 2) (hm : sSup (range u) = m) (he : ∃ x, u x = m) :
    ∃ Z : LogTest D s D.frames, Z.fibre = G ∧
      ∀ x, Z.u x = ((1 / (C * logLength s) : ℝ) : EReal) * (u x + ((-m : ℝ) : EReal)) := by
  have hl := log_pos hs (half_lt_one hs')
  have hd : 0 < 1 / (C * logLength s) := by positivity
  exact ⟨(LogTest.of_discs G (h.center hb hs' hm he)).rescale hd
    (M := logLength s) (by field_simp), rfl, fun _ => rfl⟩

end RelativePsh
end SmallEigenvalues
