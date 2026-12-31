module

public import SmallEigenvalues.Transport.Graph
public import SmallEigenvalues.Transport.Plateau
public import SmallEigenvalues.Normalization.Positive
public import SmallEigenvalues.Regular.Density

/-!
# A regular transverse patch with positive limiting volume

In a one-branch chart the deck group acts trivially. Thus the graph
is injective on the nearby fibre. Full rank on the marked central
face implies positivity at the origin, and continuity supplies a
uniform lower bound for the volume density nearby.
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

open Face UniformSkoda.Kummer

theorem single_inj (hp : P.c.p = 0) : InjOn P.map (ball 0 1) := by
  have : IsEmpty (Fin P.c.p) := by rw [hp]; infer_instance
  intro z hz w hw he
  obtain ⟨ζ, hζ⟩ := A.representatives P.member (swapFirst_mem_ball P.i hz)
    (swapFirst_mem_ball P.i hw) he
  have hn : ((ζ.val none : ℂˣ) : ℂ) = 1 := by
    have hh : ∏ i, ((ζ.val i : ℂˣ) : ℂ) = 1 := ζ.property
    simpa only [Fintype.prod_option, Finset.prod_of_isEmpty, mul_one] using hh
  apply (swapFirst P.i).injective
  rw [hζ]
  refine Prod.ext (funext fun i => ?_) rfl
  rw [show i = none from Subsingleton.elim _ _]
  exact (show ((ζ.val none : ℂˣ) : ℂ) * (swapFirst P.i z).1 none =
    (swapFirst P.i z).1 none by rw [hn, one_mul]).symm

theorem surface_inj [Nonempty (level D.π (t ^ R.N))] (hp : P.c.p = 0) (ht : t ≠ 0) :
    InjOn (R.surface P t) (R.graphDomain P t) := by
  intro z hz w hw he
  have h := congrArg Subtype.val he
  rw [R.surface_val P hz, R.surface_val P hw] at h
  have he' := (R.bij t ht).injOn (R.graph_projects P hz) (R.graph_projects P hw) h
  have hh := R.single_inj P hp (R.graph_mem P hz) (R.graph_mem P hw) he'
  exact (R.drop_graph P z).symm.trans ((congrArg (R.drop P) hh).trans (R.drop_graph P w))

theorem single_graph (hp : P.c.p = 0) (t : ℂ) (u : Space n) :
    swapFirst P.i (R.graph P t u) = insert (R.dim _ P.member) P.i (t / P.c.a) u := by
  have : IsEmpty (Fin P.c.p) := by rw [hp]; infer_instance
  unfold Face.insert
  apply congrArg (swapFirst P.i)
  refine Prod.ext (funext fun j => ?_) rfl
  cases j with
  | none =>
    change t / P.c.a / (∏ j, (R.indep P u).1 j) = t / P.c.a
    rw [Finset.prod_of_isEmpty, div_one]
  | some k => exact isEmptyElim k

theorem graph_origin (hp : P.c.p = 0) : R.graph P 0 0 = 0 := by
  apply (swapFirst P.i).injective
  rw [R.single_graph P hp, zero_div, insert_zero, map_zero]

theorem graph_family (hp : P.c.p = 0) :
    ContDiff ℂ ω (Function.uncurry (R.graph P)) := by
  have : IsEmpty (Fin P.c.p) := by rw [hp]; infer_instance
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro j
    cases j with
    | none =>
      change ContDiff ℂ ω (fun a : ℂ × Space n => a.1 / P.c.a / ∏ j, (R.indep P a.2).1 j)
      simp only [Finset.prod_of_isEmpty, div_one]
      fun_prop
    | some k => exact isEmptyElim k
  exact ((R.indep P).contDiff.comp contDiff_snd).snd

theorem single_domain (hp : P.c.p = 0) (hu : R.graph P t u ∈ ball 0 1) :
    u ∈ R.graphDomain P t :=
  ⟨fun i => by have := i.isLt; omega, hu⟩

@[expose] def facePotential (t : ℂ) : Space n → ℝ :=
  (P.c.pot ∘ swapFirst P.i) ∘ R.graph P t

@[expose] def faceDensity (p : ℂ × Space n) : ℝ :=
  jacobian (R.facePotential P p.1) p.2

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem faceDensity_continuous (hp : P.c.p = 0) : ContinuousAt (R.faceDensity P) (0, 0) := by
  apply continuous_slice_jacobian (φ := R.facePotential P)
  have hg := ((swapFirst P.i).contDiff.comp (R.graph_family P hp)).restrict_scalars ℝ
  have hh : swapFirst P.i (R.graph P 0 0) ∈ ball 0 1 := by
    rw [R.graph_origin P hp, map_zero]
    exact mem_ball_self one_pos
  exact ((R.smooth P.member hh).of_le (m := 2) (by simp)).comp (0, 0)
    (f := swapFirst P.i ∘ Function.uncurry (R.graph P))
    (hg.of_le (by simp)).contDiffAt

theorem faceDensity_pos (hp : P.c.p = 0) (h : R.FullRank P.member P.i 0) :
    0 < R.faceDensity P (0, 0) := by
  obtain ⟨V, hv, hm, he⟩ := R.potential _ P.member
  let a := Face.insert (R.dim _ P.member) P.i 0
  let f := R.μ ∘ P.c.map ∘ a
  have hz : a 0 ∈ ball 0 1 := by rw [show a 0 = 0 from insert_zero _ _]; exact mem_ball_self one_pos
  have hf : ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω f 0 := face_analytic P.member hz
  obtain ⟨g, hg, hs⟩ := h
  change ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω g (f 0) at hg
  have ha : AnalyticAt ℂ (g ∘ f) 0 := (hg.comp 0 hf).contDiffAt.analyticAt
  obtain ⟨r, hr, hr'⟩ := analytic_inverse_of_rank ha hs
  have hj := D.kahler.jacobian_pos hf (r := r ∘ g)
    (hr.contDiffAt.contMDiffAt.comp (f 0) (f := g) hg) hr' hv (hm hz)
  have heq : R.facePotential P 0 =ᶠ[𝓝 0] V.pot ∘ f := by
    filter_upwards [(analytic_insert (R.dim _ P.member) P.i 0 0).continuousAt.eventually
      (isOpen_ball.eventually_mem hz)] with v hv'
    change P.c.pot (swapFirst P.i (R.graph P 0 v)) = _
    rw [R.single_graph P hp, zero_div]
    exact he hv'
  change 0 < jacobian (R.facePotential P 0) 0
  rwa [jacobian, ddbar_congr heq]

end SmallEigenvalues.Resolved
