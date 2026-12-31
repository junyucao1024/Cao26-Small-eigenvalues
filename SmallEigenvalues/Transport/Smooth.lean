module

public import SmallEigenvalues.Transport.Graph
public import SmallEigenvalues.Regular.Trial

/-!
# Smoothness on the nearby fibre and the derivative of the pushforward

In graph parameters the test germ is exactly the composition of the
central representative with the inverse flow and the product graph.
The slope estimate is needed only at the transported endpoints.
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

open Upper Spectral

variable [T2Space Y] [Nonempty (level D.π (t ^ R.N))]

theorem trial_surface_eq (b : Y) (ht : t ≠ 0) (hε : 0 < ε) (hz : z ∈ P.central ε) :
    R.trial A b ε t ∘ R.surface P t =ᶠ[𝓝 (R.drop P (F.send z))]
      (P.localTest b ε ∘ F.back) ∘ R.graph P t := by
  have hu := R.drop_send_mem P F ht hz
  have hh : Tendsto (R.graph P t) (𝓝 (R.drop P (F.send z))) (𝓝 (F.send z)) :=
    by simpa only [R.graph_endpoint P F ht hz] using (R.graph_analytic P hu).continuousAt.tendsto
  filter_upwards [(R.graph_open P t).eventually_mem hu, hh.eventually
    (R.trial_germ b P F ht hε hz)] with v hv he
  exact he (R.graph_projects P hv)

theorem trial_surface_smooth (b : Y) (ht : t ≠ 0) (hε : 0 < ε) (h₁ : ε < 1)
    (hz : z ∈ P.central ε) :
    ContDiffAt ℝ ∞ (R.trial A b ε t ∘ R.surface P t) (R.drop P (F.send z)) := by
  have hu := R.drop_send_mem P F ht hz
  refine ContDiffAt.congr_of_eventuallyEq ?_ (R.trial_surface_eq P F b ht hε hz)
  refine ContDiffAt.comp _ ?_ ((R.graph_analytic P hu).contDiffAt.restrict_scalars ℝ)
  rw [R.graph_endpoint P F ht hz]
  refine ContDiffAt.comp _ ?_ F.smooth_back.contDiffAt
  rw [F.back_send]
  exact P.localTest_smooth b hε h₁ hz

theorem trial_smooth [T2Space X] (b : Y) (ht : t ≠ 0) (hr : A.Ready ε t)
    (hε : 0 < ε) (h₁ : ε < 1) (G : MetricFibre D (t ^ R.N)) :
    let := G.atlas
    Smooth n (R.trial A b ε t) := by
  let := G.atlas
  let := G.manifold
  change Smooth n (R.trial A b ε t)
  intro x
  by_cases hx : x ∈ R.point t '' A.swept ε t
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨P, hp⟩ := mem_iUnion.mp hy
    obtain ⟨_, ⟨F⟩⟩ := hr P
    rw [P.moved_eq F] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    have hu := R.drop_send_mem P F ht hz
    change ContMDiffAt _ _ _ _ (R.point t (P.map (F.send z)))
    rw [← R.surface_endpoint P F ht hz]
    exact G.realizes.smooth_of_pull (u := R.trial A b ε t)
      (R.surface_param P ht hu) (R.trial_surface_smooth P F b ht hε h₁ hz)
  exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (R.trial_zero b hr hε hx)

omit [T2Space Y] [Nonempty (level D.π (t ^ R.N))] in
theorem complex_graph_bound (ht : t ≠ 0) (hε : 0 < ε) (hz : z ∈ P.central ε) :
    ‖fderiv ℂ (R.graph P t) (R.drop P (F.send z))‖ ≤ n := by
  apply opNorm_embed_at _ (div_ne_zero ht P.c.a_ne) (R.drop_send_mem P F ht hz).1
  change Minimal (R.graph P t (R.drop P (F.send z)))
  rw [R.graph_endpoint P F ht hz]
  exact F.send_minimal hε hz.1 hz.2
end SmallEigenvalues.Resolved
