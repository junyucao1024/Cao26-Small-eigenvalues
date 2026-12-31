module

public import SmallEigenvalues.Analytic.Components
public import SmallEigenvalues.Analytic.Locus
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic

/-!
# Algebra of bounded sections on the punctured base change

Taking limits along the joint graph commutes with entire operations.
In particular, products of sections give the local equations of unions.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

namespace Section

/-- A section is defined at a central point when its original domain contains
the point in the product space. -/
@[expose] def Defined (s : Section E π m) (p : Point E π m) : Prop :=
  (p.x, 0) ∈ s.domain

theorem isOpen_defined (s : Section E π m) : IsOpen {p | s.Defined p} :=
  s.isOpen.preimage (continuous_projection.prodMk continuous_const)

@[expose] def const (z : ℂ) : Section E π m where
  domain := univ
  isOpen := isOpen_univ
  f := fun _ => z
  bounded := ⟨‖z‖, fun _ _ => le_rfl⟩
  holomorphic := fun _ _ => ⟨univ, isOpen_univ, trivial, fun _ => z,
    contMDiffOn_const, fun _ _ => rfl⟩

theorem eval_const (p : Point E π m) (z : ℂ) : p.value (const z) = z := by
  obtain ⟨l, hl, _, _, he⟩ := p.graph
  exact tendsto_nhds_unique (he (const z) trivial) tendsto_const_nhds

variable (F : ℂ × ℂ → ℂ) (hF : ContDiff ℂ ω F)

@[expose] def pair (s t : Section E π m) : Section E π m where
  domain := s.domain ∩ t.domain
  isOpen := s.isOpen.inter t.isOpen
  f := fun x => F (s.f x, t.f x)
  bounded := by
    obtain ⟨a, ha⟩ := s.bounded
    obtain ⟨b, hb⟩ := t.bounded
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) a).prod
      (isCompact_closedBall (0 : ℂ) b)).exists_bound_of_continuousOn hF.continuous.continuousOn
    exact ⟨C, fun x hx => hC _ ⟨mem_closedBall_zero_iff.mpr (ha x ⟨hx.1.1, hx.2⟩),
      mem_closedBall_zero_iff.mpr (hb x ⟨hx.1.2, hx.2⟩)⟩⟩
  holomorphic := by
    rintro x ⟨⟨hs, ht⟩, hx⟩
    obtain ⟨U, ho, hu, g, hg, eg⟩ := s.holomorphic x ⟨hs, hx⟩
    obtain ⟨V, ho', hv, f, hf, ef⟩ := t.holomorphic x ⟨ht, hx⟩
    refine ⟨U ∩ V, ho.inter ho', ⟨hu, hv⟩, fun y => F (g y, f y), ?_, ?_⟩
    · intro y hy
      exact (hF.contDiffAt.contMDiffAt.comp y
        ((hg.contMDiffAt (ho.mem_nhds hy.1)).prodMk_space
          (hf.contMDiffAt (ho'.mem_nhds hy.2)))).contMDiffWithinAt
    · rintro y ⟨⟨⟨hy, hy'⟩, hyu, hyv⟩, hπ⟩
      change F (s.f y, t.f y) = F (g y, f y)
      rw [eg ⟨⟨hy, hyu⟩, hπ⟩, ef ⟨⟨hy', hyv⟩, hπ⟩]

theorem eval_pair {s t : Section E π m} {p : Point E π m}
    (hs : s.Defined p) (ht : t.Defined p) :
    p.value (pair F hF s t) = F (p.value s, p.value t) := by
  obtain ⟨l, hl, _, _, he⟩ := p.graph
  exact tendsto_nhds_unique (he (pair F hF s t) ⟨hs, ht⟩)
    (hF.continuous.continuousAt.tendsto.comp ((he s hs).prodMk_nhds (he t ht)))

/-- Restriction to a holomorphic parametrization of the punctured base change. -/
theorem pull {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {q : B → X} {u : B → ℂ} {z : B} (s : Section E π m)
    (hq : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, E) ω q z) (hu : AnalyticAt ℂ u z)
    (hd : (q z, u z) ∈ s.domain) (hm : ∀ᶠ y in 𝓝 z, (q y, u y) ∈ punctured π m) :
    AnalyticAt ℂ (fun y => s.f (q y, u y)) z := by
  obtain ⟨U, ho, hx, g, hg, he⟩ := s.holomorphic _ ⟨hd, hm.self_of_nhds⟩
  have h := hq.prodMk (hu.contDiffAt.contMDiffAt (n := ω))
  apply ((hg.contMDiffAt (ho.mem_nhds hx)).comp z h).contDiffAt.analyticAt.congr
  filter_upwards [hm, h.continuousAt.eventually (ho.eventually_mem hx),
    h.continuousAt.eventually (s.isOpen.eventually_mem hd)] with y hy hy' hy''
  exact (he ⟨⟨hy', hy''⟩, hy⟩).symm

end Section

open SmallEigenvalues.Analytic

@[expose] def evaluations (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (π : X → ℂ) (m : ℕ) :
    EquationsIn (Point E π m) (Section E π m) where
  defined p s := s.Defined p
  value p s := p.value s
  one := Section.const 1
  one_spec p := ⟨trivial, Section.eval_const p 1⟩
  mul := Section.pair (fun z => z.1 * z.2) (by fun_prop)
  mul_spec _ _ _ hs ht := ⟨⟨hs, ht⟩, Section.eval_pair _ _ hs ht⟩

variable {A B : Set (Point E π m)}

theorem upstairsAnalytic_iff : upstairsAnalytic A ↔
    IsClosed A ∧ ∀ p, (evaluations E π m).Locus A p := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun p => ?_⟩
    by_cases hp : p ∈ A
    · obtain ⟨U, ho, hu, n, f, he⟩ := h p hp
      exact ⟨n, f, eventually_of_mem (ho.mem_nhds hu) he⟩
    exact (evaluations E π m).outside (hc.isOpen_compl.mem_nhds hp)
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun p _ => ?_⟩
    obtain ⟨n, f, hf⟩ := h p
    obtain ⟨U, he, ho, hp⟩ := eventually_nhds_iff.mp hf
    exact ⟨U, ho, hp, n, f, he⟩

namespace upstairsAnalytic

theorem inter (ha : upstairsAnalytic A) (hb : upstairsAnalytic B) : upstairsAnalytic (A ∩ B) :=
  upstairsAnalytic_iff.mpr ⟨ha.1.inter hb.1,
    fun p => ((upstairsAnalytic_iff.mp ha).2 p).inter ((upstairsAnalytic_iff.mp hb).2 p)⟩

theorem union (ha : upstairsAnalytic A) (hb : upstairsAnalytic B) : upstairsAnalytic (A ∪ B) :=
  upstairsAnalytic_iff.mpr ⟨ha.1.union hb.1,
    fun p => ((upstairsAnalytic_iff.mp ha).2 p).union ((upstairsAnalytic_iff.mp hb).2 p)⟩

theorem empty : upstairsAnalytic (∅ : Set (Point E π m)) := ⟨isClosed_empty, by simp⟩

theorem full : upstairsAnalytic (univ : Set (Point E π m)) :=
  upstairsAnalytic_iff.mpr ⟨isClosed_univ, (evaluations E π m).univ⟩

end upstairsAnalytic
end SmallEigenvalues.Central
