module

public import SmallEigenvalues.Spectral.Regularity
import TauCeti.Order.Northcott.Enumeration

/-!
# Ordering the spectrum with multiplicities

Each compact-resolvent eigenspace contributes its whole finite basis. A
bound on the Laplace eigenvalue gives a positive lower bound on the
corresponding resolvent eigenvalue, including the constant mode.
-/

public section
noncomputable section

open Set Filter CalabiYau CalabiYau.Laplacian CalabiYau.Analysis.Laplacian
open scoped Manifold ContDiff

namespace SmallEigenvalues.Spectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]
    [NeZero (Module.finrank ℝ (Model n))]
    (g : SmoothRiemannianMetric (realModel n) M)

private theorem finite_below (N : ℝ) :
    {i : Index g | eig g i ≤ N}.Finite := by
  let R := max N 0
  have hR : 0 < R + 1 := by dsimp [R]; positivity
  have hf := resolvent_eigenvalues_finite_above_on_closed g (one_div_pos.mpr hR)
  let U := {μ : NonzeroResolventEigenvalue g | 1 / (R + 1) ≤ |μ.val|}
  have hu : U.Finite := by
    have hi : Function.Injective
        (fun μ : NonzeroResolventEigenvalue g => μ.val) := fun _ _ he => Subtype.ext he
    exact (hf.preimage hi.injOn).subset (fun μ hm => ⟨μ.hasEigenvalue, hm⟩)
  let V (μ : NonzeroResolventEigenvalue g) : Set (Index g) :=
    range (fun j => (⟨μ, j⟩ : Index g))
  refine (hu.biUnion (t := V) (fun _ _ => finite_range _)).subset ?_
  rintro ⟨μ, j⟩ hj
  have hp := nonzeroResolventEigenvalue_pos μ
  change (1 - μ.val) / μ.val ≤ N at hj
  have hr := (div_le_iff₀ hp).mp (hj.trans (le_max_left N 0))
  have hm : μ ∈ U := by
    change 1 / (R + 1) ≤ |μ.val|
    rw [abs_of_pos hp, div_le_iff₀ hR]
    change 1 - μ.val ≤ R * μ.val at hr
    linarith
  exact mem_iUnion₂.mpr ⟨μ, hm, j, rfl⟩

theorem exists_ordering [Infinite (Index g)] :
    ∃ e : ℕ ≃ Index g, Monotone (eig g ∘ e) ∧ Tendsto (eig g ∘ e) atTop atTop := by
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le _ (finite_below g)
  exact ⟨e, he, TauCeti.tendsto_comp_atTop_of_finite_setOf_le (finite_below g) e.injective⟩

end SmallEigenvalues.Spectral
