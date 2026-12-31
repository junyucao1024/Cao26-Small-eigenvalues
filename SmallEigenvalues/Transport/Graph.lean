module

public import SmallEigenvalues.Transport.Trial
public import SmallEigenvalues.Transport.Minimal
public import SmallEigenvalues.Upper.Energy.Sector

/-!
# Graph coordinates on the transported patches

Parametrize the moved set by the actual endpoints in a chosen lift.
Integrating over this parameter set is sufficient for the one-sided
area estimate. It is compact, and there is no need to choose between
different preimages in the quotient.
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

abbrev indep (P : Panel A) := split (R.dim P.c P.member)

@[expose] def graph (t : ℂ) := ProductGraph.embed (R.dim P.c P.member) (t / P.c.a)

@[expose] def graphDomain (t : ℂ) :=
  (R.indep P) ⁻¹' independentDomain P.c.p P.c.q (t / P.c.a)

@[expose] def drop (z : Ambient P.c.p P.c.q) :=
  (R.indep P).symm (independentProjection z)

theorem graph_open (t : ℂ) : IsOpen (R.graphDomain P t) :=
  (isOpen_independentDomain _ _ _).preimage (R.indep P).continuous

theorem graph_mem (hu : u ∈ R.graphDomain P t) : R.graph P t u ∈ ball 0 1 := hu.2

theorem graph_analytic (hu : u ∈ R.graphDomain P t) : AnalyticAt ℂ (R.graph P t) u :=
  analytic_embed _ _ hu.1

theorem graph_projects (hu : u ∈ R.graphDomain P t) : R.model.π (P.map (R.graph P t u)) = t :=
  (P.equation (R.graph_mem P hu)).trans (productMap_graph P.c.a_ne _ hu.1)

theorem drop_graph (u : Space n) : R.drop P (R.graph P t u) = u :=
  (R.indep P).symm_apply_apply u

theorem graph_drop (ht : t ≠ 0) (hz : z ∈ ball 0 1) (hm : R.model.π (P.map z) = t) :
    R.graph P t (R.drop P z) = z :=
  (embed_apply _ _ _).trans (cartesianFibre_independentProjection ((P.equation hz).symm.trans hm) ht)

theorem drop_mem (ht : t ≠ 0) (hz : z ∈ ball 0 1) (hm : R.model.π (P.map z) = t) :
    R.drop P z ∈ R.graphDomain P t := by
  have he := (P.equation hz).symm.trans hm
  rw [graphDomain, mem_preimage, drop, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun j => factor_ne_zero (he.trans_ne ht) (some j), ?_⟩
  rwa [cartesianFibre_independentProjection he ht]

variable [Nonempty (level D.π (t ^ R.N))]

@[expose] def surface (t : ℂ) [Nonempty (level D.π (t ^ R.N))] :=
  R.point t ∘ P.map ∘ R.graph P t

theorem surface_val (hu : u ∈ R.graphDomain P t) :
    (R.surface P t u).val = R.μ (P.map (R.graph P t u)) :=
  R.point_val (R.graph_projects P hu)

theorem surface_param (ht : t ≠ 0) (hu : u ∈ R.graphDomain P t) :
    Param E (R.surface P t) u := by
  let S := swapFirst (q := P.c.q) P.i
  have hd : ContDiff ℂ ω (R.drop P) :=
    (R.indep P).symm.contDiff.comp (independentProjectionCLM _ _).contDiff
  refine R.param P.member ht (f := S ∘ R.graph P t)
    (S.contDiff.contDiffAt.comp _ (R.graph_analytic P hu).contDiffAt)
    (swapFirst_mem_ball _ (R.graph_mem P hu)) ?_
    (r := R.drop P ∘ S) (hd.comp S.contDiff).contDiffAt ?_
  · exact ((R.graph_open P t).eventually_mem hu).mono fun _ h => R.graph_projects P h
  exact Eventually.of_forall fun v => (congrArg (R.drop P)
    (swapFirst_swapFirst P.i (R.graph P t v))).trans (R.drop_graph P v)

theorem surface_potential {V : UniformSkoda.Snc.Frame X}
    (he : EqOn P.c.pot (V.pot ∘ R.μ ∘ P.c.map) (ball 0 1))
    (hu : u ∈ R.graphDomain P t) :
    V.pot ∘ Subtype.val ∘ R.surface P t =ᶠ[𝓝 u]
      (P.c.pot ∘ swapFirst P.i) ∘ R.graph P t := by
  filter_upwards [(R.graph_open P t).eventually_mem hu] with v hv
  exact (congrArg V.pot (R.surface_val P hv)).trans
    (he (swapFirst_mem_ball _ (R.graph_mem P hv))).symm

variable (F : P.Motion ε t K)

omit [Nonempty (level D.π (t ^ R.N))] in
theorem send_fibre (hz : z ∈ P.central ε) : R.model.π (P.map (F.send z)) = t :=
  (F.sends hz.1).fibre.mpr (P.central_fibre hz)

omit [Nonempty (level D.π (t ^ R.N))] in
theorem drop_send_mem (ht : t ≠ 0) (hz : z ∈ P.central ε) :
    R.drop P (F.send z) ∈ R.graphDomain P t :=
  R.drop_mem P ht (F.send_mem hz.1) (R.send_fibre P F hz)

omit [Nonempty (level D.π (t ^ R.N))] in
theorem graph_endpoint (ht : t ≠ 0) (hz : z ∈ P.central ε) :
    R.graph P t (R.drop P (F.send z)) = F.send z :=
  R.graph_drop P ht (F.send_mem hz.1) (R.send_fibre P F hz)

theorem surface_endpoint (ht : t ≠ 0) (hz : z ∈ P.central ε) :
    R.surface P t (R.drop P (F.send z)) = R.point t (P.map (F.send z)) :=
  congrArg (R.point t ∘ P.map) (R.graph_endpoint P F ht hz)

@[expose] def arrivals := (R.drop P ∘ F.send) '' P.central ε

omit [Nonempty (level D.π (t ^ R.N))] in
theorem arrivals_compact : IsCompact (R.arrivals P F) :=
  (P.central_compact ε).image ((show Continuous (R.drop P) from
    (R.indep P).symm.continuous.comp (independentProjectionCLM _ _).continuous).comp
      F.smooth_send.continuous)

omit [Nonempty (level D.π (t ^ R.N))] in
theorem arrivals_subset (ht : t ≠ 0) : R.arrivals P F ⊆ R.graphDomain P t := by
  rintro _ ⟨z, hz, rfl⟩
  exact R.drop_send_mem P F ht hz

theorem image_arrivals [T2Space Y] (ht : t ≠ 0) :
    R.surface P t '' R.arrivals P F = R.point t '' P.moved ε t := by
  rw [arrivals, image_image, P.moved_eq F, image_image]
  exact Set.EqOn.image_eq fun _ hz => R.surface_endpoint P F ht hz

end SmallEigenvalues.Resolved
