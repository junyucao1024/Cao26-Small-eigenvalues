module

public import SmallEigenvalues.Normalization.System
public import SmallEigenvalues.Normalization.Elimination
public import SmallEigenvalues.Normalization.Projection

/-!
# Analyticity of the projection of a closed analytic subset

A finite-map theorem for the normalized power base change. Above a
central point, use common equations for all branches. Eliminate the
choice of a branch by taking finitely many linear combinations and
the product of each over all rotations. The products extend across
the central fibre on X by the removable singularity theorem.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

open Rotation

variable {A : Set (Point E π m)} [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E]
    (hm : 0 < m) (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π)

namespace upstairsAnalytic

include hm hπ in
private theorem single_tests [T2Space X] (ha : upstairsAnalytic A)
    (hk : IsCompact (univ : Set (Point E π m))) (p : Point E π m) :
    ∃ T : Finset (Section E π m), (∀ t ∈ T, Section.Defined t p) ∧
      ∀ᶠ x in 𝓝 p.x, ∀ q : Point E π m, q.x = x →
        (x ∈ Point.x '' A ↔ ∀ t ∈ T, ∃ ζ : rootsOfUnity m ℂ, (pointMap ζ q).value t = 0) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let := Fintype.ofFinite (rootsOfUnity m ℂ)
  obtain ⟨S, hS⟩ := ha.system hm hπ p
  obtain ⟨T, hd, he⟩ := Section.eliminate (rootsOfUnity m ℂ) S
  refine ⟨T, hd p (hS p rfl).self_of_nhds.1, ?_⟩
  filter_upwards [Point.uniform hk hS] with x hx q hq
  have hv := he (fun ζ => pointMap ζ q) univ (fun ζ => (hx _ hq).1)
  simp only [mem_univ, true_and] at hv
  rw [hv]
  constructor
  · rintro ⟨y, hy, hy'⟩
    obtain ⟨ζ, hζ⟩ := transitive hm hπ (hy'.trans hq.symm)
    exact ⟨ζ, hζ.symm ▸ (hx y hy').2.mp hy⟩
  rintro ⟨ζ, hζ⟩
  exact ⟨pointMap ζ q, (hx (pointMap ζ q) hq).2.mpr hζ, hq⟩

include hm hπ in
theorem image [T2Space X] (ha : upstairsAnalytic A)
    (hk : IsCompact (univ : Set (Point E π m)))
    (hr : range (Point.x (E := E) (π := π) (m := m)) = π ⁻¹' {0}) :
    analytic E π (Point.x '' A) := by
  classical
  have hc := ((hk.of_isClosed_subset ha.1 (subset_univ _)).image
    continuous_projection).isClosed
  have hs : Point.x '' A ⊆ π ⁻¹' {0} := by rw [← hr]; exact image_subset_range _ _
  refine analytic_iff.mpr ⟨hs, hc, fun x => ?_⟩
  by_cases hx : x ∈ Point.x '' A
  case neg => exact (ambient E X).outside (hc.isOpen_compl.mem_nhds hx)
  obtain ⟨p, _, rfl⟩ := hx
  let : NeZero m := ⟨hm.ne'⟩
  let := Fintype.ofFinite (rootsOfUnity m ℂ)
  obtain ⟨T, ht, he⟩ := ha.single_tests hm hπ hk p
  let e := (Fintype.equivFin ↥T).symm
  choose v hv using fun i => product_germ (e i).val hm hπ (ht _ (e i).property)
  let f : Option (Fin (Fintype.card ↥T)) → X → ℂ := fun i => i.elim π v
  refine (ambient E X).of_finite f ?_
  filter_upwards [eventually_all.mpr hv, he] with y hy he'
  change (∀ i, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω (f i) y) ∧
    (y ∈ Point.x '' A ↔ ∀ i, f i y = 0)
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact hπ y
    exact (hy i).1
  · intro h
    obtain ⟨q, hq⟩ := hr.symm.subset (hs h)
    rintro (_ | i)
    · exact hs h
    obtain ⟨ζ, hζ⟩ := (he' q hq).mp h _ (e i).property
    exact ((hy i).2 q hq).symm.trans (Finset.prod_eq_zero (Finset.mem_univ ζ) hζ)
  intro h
  obtain ⟨q, hq⟩ := hr.symm.subset (show y ∈ π ⁻¹' {0} from h none)
  apply (he' q hq).mpr
  intro t ht'
  obtain ⟨i, hi⟩ := e.surjective ⟨t, ht'⟩
  have h0 := ((hy i).2 q hq).trans (h (some i))
  obtain ⟨ζ, _, hz⟩ := Finset.prod_eq_zero_iff.mp h0
  exact ⟨ζ, by simpa only [hi] using hz⟩

end upstairsAnalytic
end SmallEigenvalues.Central
