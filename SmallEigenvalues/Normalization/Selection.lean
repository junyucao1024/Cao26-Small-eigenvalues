module

public import SmallEigenvalues.Normalization.Propagation

/-!
# Selecting the positive patches for the min-max argument

One point is selected over an exclusive open subset of each analytic
component of the normalized graph. Analytic continuation makes the
regular components through the selected points pairwise disjoint.
The min-max argument only requires this direction of the count comparison.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Resolved

open Central Fibre Face UniformSkoda.Kummer

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n m : ℕ} {D : Degeneration E X n} {c : Chart Y}
    (R : Resolved D Y) (hm : 0 < m)

open SmallEigenvalues.Analytic

variable {R} [T2Space X] [IsManifold 𝓘(ℂ, E) ω X]
    {e : ∀ c ∈ R.model.atlas, Exponents c.p}
    (hq : Orbifold.IsQuotientAtlas R.model.atlas e)

include hq in
theorem select_one {A : Set (Point E D.π m)} (ha : A ∈ components upstairsAnalytic) :
    ∃ y : Y, R.PositiveAt y ∧
      connectedComponentIn R.model.regular y ⊆ R.graphSet hm A ∧
      ∀ B ∈ components upstairsAnalytic, y ∈ R.graphSet hm B → B = A := by
  obtain ⟨U, ho, ⟨p, _, hp⟩, hsub, hex⟩ :=
    (R.graph_noetherian hm).exclusive (fun _ h => h.1) ha
  obtain ⟨y, hy, hr⟩ := positive_in_open hm hq ho ⟨p, hp⟩
  have hu : U ⊆ A := fun x hx => hsub ⟨trivial, hx⟩
  refine ⟨y, hr, propagate hm (mem_components_iff.mp ha).1.1 hr.regular
    (containsNear.of_open hm ho hy hu), ?_⟩
  rintro B hb ⟨hy', hm'⟩
  exact hex B hb ⟨_, hm', (R.mem_graphSet hm hy').mp hy⟩

include hm hq in
theorem select_components :
    ∃ y : ↥(components (upstairsAnalytic (E := E) (π := D.π) (m := m))) → Y,
      (∀ a, R.PositiveAt (y a)) ∧ Pairwise fun a b =>
        Disjoint (connectedComponentIn R.model.regular (y a))
          (connectedComponentIn R.model.regular (y b)) := by
  choose y hy hsub he using fun a :
      ↥(components (upstairsAnalytic (E := E) (π := D.π) (m := m))) =>
    select_one hm hq a.property
  refine ⟨y, hy, fun a b hab => disjoint_left.mpr ?_⟩
  intro w ha hb
  have h : y a ∈ connectedComponentIn R.model.regular (y b) := by
    rw [connectedComponentIn_eq hb, ← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn (hy a).regular
  exact hab (Subtype.ext (he a _ b.property (hsub b h)).symm)

include hq in
theorem select_normalized :
    ∃ y : ↥(irrZ E D.π) → Y, (∀ a, R.PositiveAt (y a)) ∧ Pairwise fun a b =>
      Disjoint (connectedComponentIn R.model.regular (y a))
        (connectedComponentIn R.model.regular (y b)) :=
  select_components D.degree_pos hq

end SmallEigenvalues.Resolved
