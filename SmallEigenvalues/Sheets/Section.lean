module

public import SmallEigenvalues.Sheets.Holomorphic

/-!
# Local bounded sections on the cyclic base change
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

open Vertical

namespace Axis

variable (C : Axis E X n) {u : Space n → ℂ} {a b : ℂ} {y : Space n × ℂ}

variable {T : Set (Point E π m)}
open scoped Classical

variable {k : ℕ} {r R M : ℝ}

@[expose] def coords (q : X × ℂ) := (C.chart.symm q.1, q.2)

theorem coords_hol {q : X × ℂ} (hx : q.1 ∈ C.chart.target) :
    ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ)) 𝓘(ℂ, (Space n × ℂ) × ℂ) ω C.coords q :=
  ((C.back hx).comp q contMDiffAt_fst).prodMk_space contMDiffAt_snd

variable {C} {w : (Space n × ℂ) × ℂ}

namespace Cylinder

variable (P : C.Cylinder π d)

@[expose] def patch : Set X := C.chart.target ∩ C.chart.symm ⁻¹' P.domain

theorem open_patch : IsOpen P.patch := by
  rw [isOpen_iff_mem_nhds]
  exact fun _ h => inter_mem (C.chart.open_target.mem_nhds h.1)
    ((C.chart.continuousAt_symm h.1).preimage_mem_nhds (P.open_domain.mem_nhds h.2))

theorem center : C.chart 0 ∈ P.patch := by
  have h := P.source P.origin
  exact ⟨C.chart.map_source h, show C.chart.symm (C.chart 0) ∈ P.domain by
    rw [C.chart.left_inv h]; exact P.origin⟩

theorem region_of_mem {q : X × ℂ} (hx : q.1 ∈ P.patch) (hq : q ∈ punctured π m) :
    C.coords q ∈ P.region m := by
  refine P.cover hx.2 ?_ hq.2
  change π (C.chart (C.chart.symm q.1)) = q.2 ^ m
  rw [C.chart.right_inv hx.1, hq.1]

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace (Point E π m)]

@[expose] def separator (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (ht : ChoiceOn n T)
    (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) : Section E π m where
  domain := Prod.fst ⁻¹' P.patch
  isOpen := P.open_patch.preimage continuous_fst
  f q := P.sum T (C.coords q)
  bounded := by
    obtain ⟨A, ha⟩ := P.bounded hd hdm
    exact ⟨A, fun q hq => ha _ (P.region_of_mem hq.1 hq.2) T⟩
  holomorphic := by
    rintro q ⟨hx, hq⟩
    let V : Set (X × ℂ) := Prod.fst ⁻¹' P.patch ∩ C.coords ⁻¹' P.region m
    have ho : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      exact inter_mem ((P.open_patch.preimage continuous_fst).mem_nhds hy.1)
        ((C.coords_hol (q := y) hy.1.1).continuousAt.preimage_mem_nhds
          ((P.open_region m).mem_nhds hy.2))
    refine ⟨V, ho, ⟨hx, P.region_of_mem hx hq⟩, P.sum T ∘ C.coords, ?_, fun _ _ => rfl⟩
    intro y hy
    exact ((P.analytic L ht hd hm hdm hy.2).contDiffAt.contMDiffAt.comp y
      (C.coords_hol hy.1.1)).contMDiffWithinAt

end Cylinder

end Axis
end SmallEigenvalues
