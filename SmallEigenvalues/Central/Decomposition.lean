module

public import SmallEigenvalues.Analytic.Components
public import SmallEigenvalues.Analytic.Descending
public import SmallEigenvalues.Analytic.Locus
public import SmallEigenvalues.Central.Dense

/-!
# Finite irreducible decomposition of the original divisor

Closed analytic subsets are defined by local holomorphic equations on
the smooth total space. The descending chain condition follows by
passing to ambient charts and using compactness of the central fibre.
-/

public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues

open Analytic

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

namespace Central

/-- Holomorphic germs in the smooth ambient space. -/
@[expose] def ambient (X : Type*) [TopologicalSpace X] [ChartedSpace E X] :
    EquationsIn X (X → ℂ) where
  defined x f := ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω f x
  value x f := f x
  one := fun _ => 1
  one_spec _ := ⟨contMDiffAt_const, rfl⟩
  mul f g := f * g
  mul_spec _ _ _ hf hg := ⟨hf.mul hg, rfl⟩

variable {E} {π : X → ℂ} {A B : Set X}

theorem analytic_iff : analytic E π A ↔
    A ⊆ π ⁻¹' {0} ∧ IsClosed A ∧ ∀ x, (ambient E X).Locus A x := by
  constructor
  · rintro ⟨hs, hc, ha⟩
    refine ⟨hs, hc, fun x => ?_⟩
    by_cases hx : x ∈ A
    · obtain ⟨U, hu, hxu, r, f, hf, he⟩ := ha x hx
      refine ⟨r, f, ?_⟩
      filter_upwards [hu.eventually_mem hxu] with y hy
      exact ⟨fun i => (hf i).contMDiffAt (hu.mem_nhds hy), he y hy⟩
    exact (ambient E X).outside (hc.isOpen_compl.mem_nhds hx)
  · rintro ⟨hs, hc, ha⟩
    refine ⟨hs, hc, fun x _ => ?_⟩
    obtain ⟨r, f, hf⟩ := ha x
    obtain ⟨U, hh, ho, hx⟩ := eventually_nhds_iff.mp hf
    exact ⟨U, ho, hx, r, f, fun i y hy =>
      (show ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω (f i) y from (hh y hy).1 i).contMDiffWithinAt,
      fun y hy => (hh y hy).2⟩

namespace analytic

theorem inter (ha : analytic E π A) (hb : analytic E π B) : analytic E π (A ∩ B) :=
  analytic_iff.mpr ⟨inter_subset_left.trans ha.1, ha.2.1.inter hb.2.1,
    fun x => ((analytic_iff.mp ha).2.2 x).inter ((analytic_iff.mp hb).2.2 x)⟩

theorem union (ha : analytic E π A) (hb : analytic E π B) : analytic E π (A ∪ B) :=
  analytic_iff.mpr ⟨union_subset ha.1 hb.1, ha.2.1.union hb.2.1,
    fun x => ((analytic_iff.mp ha).2.2 x).union ((analytic_iff.mp hb).2.2 x)⟩

theorem empty : analytic E π ∅ :=
  ⟨empty_subset _, isClosed_empty, fun _ h => h.elim⟩

theorem full (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π) : analytic E π (π ⁻¹' {0}) := by
  refine ⟨Subset.rfl, isClosed_singleton.preimage h.continuous,
    fun x _ => ⟨univ, isOpen_univ, trivial, 1, fun _ => π, fun _ => h.contMDiffOn, ?_⟩⟩
  exact fun _ _ => ⟨fun h _ => h, fun h => h 0⟩

theorem equations {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {q : F → X} {p : F} (ha : analytic E π A)
    (hq : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ω q p) : Equations (q ⁻¹' A) p := by
  obtain ⟨r, f, he⟩ := (analytic_iff.mp ha).2.2 (q p)
  refine ⟨r, fun i => f i ∘ q, fun i => ?_, ?_⟩
  · have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω (f i) (q p) := he.self_of_nhds.1 i
    exact (hf.comp p hq).contDiffAt.analyticAt
  · exact hq.continuousAt.eventually (he.mono fun _ hh => hh.2)

end analytic
end Central

open Central
variable {E} [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ} (D : Degeneration E X n)

theorem Degeneration.noetherian : Noetherian (analytic E D.π) (level D.π 0) := by
  refine ⟨analytic.empty, analytic.full D.holomorphic, fun _ h => h.1,
    fun _ _ => analytic.union, fun _ _ => analytic.inter, ?_⟩
  intro u ha hu
  apply StableOn.compact (D.compact (by simp))
  intro x _
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source _ _
  have hm : Antitone (fun i => c.symm ⁻¹' u i) := fun _ _ h => preimage_mono (hu h)
  apply stableNear_chart hx
  refine stableNear_of_equations D.coordinates hm (c.open_target.mem_nhds (c.map_source hx)) ?_
  intro j z hz
  exact (ha j).equations
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz))

theorem Degeneration.finite_components : (components (analytic E D.π)).Finite :=
  D.noetherian.finite

theorem Degeneration.cover_components : ⋃₀ components (analytic E D.π) = level D.π 0 :=
  D.noetherian.cover

end SmallEigenvalues
