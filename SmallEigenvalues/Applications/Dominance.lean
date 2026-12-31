module

public import SmallEigenvalues.Applications.Tangent

/-!
# Uniform comparison on a compact part of the total space

The same constant bounds the background on all analytic discs. In
particular, it does not depend on the smooth fibre containing the disc.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction UniformSkoda.Snc
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {n : ℕ} {D : Degeneration E X n} {x : X} {s : ℂ} {V : Frame X}

namespace LeviBound

variable (θ : LeviBound E X)

@[expose] def Dominates (D : Degeneration E X n) (x : X) (C : ℝ) : Prop :=
  ∀ (f : ℂ → X) (z : ℂ), f z = x → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω f z →
    ∀ V ∈ D.frames, f z ∈ V.domain → ∀ v,
      θ.pull f z v ≤ C * levi (V.pot ∘ f) z v

theorem near (D : Degeneration E X n) (x : X) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, θ.Dominates D y C := by
  obtain ⟨V, hv, hx⟩ := D.kahler.cover x
  obtain ⟨C, hc, h⟩ := θ.near_chart D hv hx
  let e := chartAt E x
  have he : x ∈ e.source := mem_chart_source E _
  refine ⟨C, hc, ?_⟩
  filter_upwards [V.isOpen.eventually_mem hx, e.open_source.eventually_mem he,
    (e.continuousAt he).eventually h] with y hy he' h' f z hz hf W hw hm v
  subst y
  let q := e ∘ f
  have ht : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e (f z) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds he')
  have hq : ContDiffAt ℂ ω q z := (ht.comp z hf).contDiffAt
  have hp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm (q z) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source he'))
  have eq : f =ᶠ[𝓝 z] e.symm ∘ q := by
    filter_upwards [hf.continuousAt.eventually (e.open_source.eventually_mem he')] with w hw'
    exact (e.left_inv hw').symm
  have hd := D.kahler.smooth_pull hp hv
    (by simpa only [q, Function.comp_apply, e.left_inv he'] using hy : e.symm (q z) ∈ V.domain)
  rw [θ.pull_congr eq, θ.pull_comp hq hp, D.kahler.agree_pull hf hw hm hv hy,
    levi_congr (eq.fun_comp V.pot), ← Function.comp_assoc,
    levi_comp (hd.of_le (by simp)) (hq.of_le (by simp))]
  exact h' _

theorem Dominates.mono {θ : LeviBound E X} {C c : ℝ} (h : θ.Dominates D x c) (hc : c ≤ C) :
    θ.Dominates D x C := by
  intro f z hz hf W hw hm v
  exact (h f z hz hf W hw hm v).trans
    (mul_le_mul_of_nonneg_right hc (D.kahler.nonneg_pull hf hw hm v))

theorem uniform (D : Degeneration E X n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D.π ⁻¹' closedBall 0 (1 / 2), θ.Dominates D x C := by
  let p := fun U : Set X => ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, θ.Dominates D x C
  refine (D.proper (1 / 2) (by norm_num) (by norm_num)).induction_on (p := p)
    ⟨1, one_pos, fun _ hx => (notMem_empty _ hx).elim⟩ ?_ ?_ ?_
  · rintro U V hu ⟨C, hc, h⟩
    exact ⟨C, hc, fun y hy => h y (hu hy)⟩
  · rintro U V ⟨A, ha, hu⟩ ⟨B, _, hv⟩
    refine ⟨max A B, ha.trans_le (le_max_left _ _), fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact (hu y hy).mono (le_max_left _ _)
    · exact (hv y hy).mono (le_max_right _ _)
  · intro y _
    obtain ⟨C, hc, h⟩ := θ.near D y
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, C, hc, fun _ hy => hy⟩

end LeviBound
end SmallEigenvalues
