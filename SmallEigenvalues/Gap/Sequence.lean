module

public import SmallEigenvalues.Gap.Slice
public import SmallEigenvalues.Regular.Trial

/-!
# Normalized functions with vanishing energy

Following the compactness argument of Yoshikawa, we follow the L² mass on
the original total space. Sets may depend on the base parameter, which
allows the estimates to distinguish the different ordinary sheets.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

structure Sequence {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (D : Degeneration E X n) (m : ℕ) where
  t : ℕ → ℂ
  zero : Tendsto t atTop (𝓝 0)
  ne : ∀ j, t j ≠ 0
  small : ∀ j, ‖t j ^ m‖ ≤ 1 / 2
  G : ∀ j, MetricFibre D (t j ^ m)
  u : ∀ j, level D.π (t j ^ m) → ℝ
  smooth : ∀ j, let := (G j).atlas; let := (G j).manifold; Smooth n (u j)
  norm : ∀ j, (∫ x, (u j x) ^ 2 ∂(G j).volume) = 1
  energy : Tendsto (fun j => (G j).energy (u j)) atTop (𝓝 0)
  bounded : ∃ H : ℝ, 0 < H ∧ ∀ j x, |u j x| ≤ H

namespace Sequence

variable (L : Sequence D m)

instance nonempty (j : ℕ) : Nonempty (level D.π (L.t j ^ m)) := by
  let := (L.G j).connected
  infer_instance

theorem finite (j : ℕ) : IsFiniteMeasure (L.G j).volume := by
  let := (L.G j).atlas
  let := (L.G j).manifold
  let := (L.G j).compact
  unfold MetricFibre.volume
  infer_instance

theorem continuous (j : ℕ) : Continuous (L.u j) := by
  let := (L.G j).atlas
  let := (L.G j).manifold
  exact (L.smooth j).continuous

theorem integrable (j : ℕ) : Integrable (fun x => (L.u j x)^2) (L.G j).volume := by
  let := L.finite j
  let := (L.G j).compact
  exact ((L.continuous j).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

@[expose] def mass (j : ℕ) (U : Set X) :=
  ∫ x in Subtype.val ⁻¹' U, (L.u j x) ^ 2 ∂(L.G j).volume

theorem mass_nonneg (j : ℕ) (U : Set X) : 0 ≤ L.mass j U :=
  integral_nonneg fun _ => sq_nonneg _

theorem mass_mono (j : ℕ) {U V : Set X}
    (hs : ∀ x ∈ level D.π (L.t j ^ m), x ∈ U → x ∈ V) : L.mass j U ≤ L.mass j V :=
  setIntegral_mono_set (L.integrable j).integrableOn (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun x hx => hs x.val x.property hx)

theorem mass_union (j : ℕ) (U V : Set X) :
    L.mass j (U ∪ V) ≤ L.mass j U + L.mass j V := by
  unfold mass
  rw [preimage_union, ← integral_add_measure (L.integrable j).integrableOn (L.integrable j).integrableOn]
  exact integral_mono_measure (Measure.restrict_union_le _ _)
    (.of_forall fun _ => sq_nonneg _) (Integrable.add_measure (L.integrable j).integrableOn
      (L.integrable j).integrableOn)

theorem mass_univ (j : ℕ) : L.mass j univ = 1 := by
  rw [mass, preimage_univ, setIntegral_univ, L.norm]

@[expose] def Vanishes (U : ℕ → Set X) :=
  Tendsto (fun j => L.mass j (U j)) atTop (𝓝 0)

@[expose] def Away (x : X) :=
  ∃ U ∈ 𝓝 x, L.Vanishes fun _ => U

variable {L} {U V : ℕ → Set X}

theorem Vanishes.mono (h : L.Vanishes V)
    (hs : ∀ᶠ j in atTop, ∀ x ∈ level D.π (L.t j ^ m), x ∈ U j → x ∈ V j) :
    L.Vanishes U :=
  squeeze_zero' (.of_forall fun _ => L.mass_nonneg _ _) (hs.mono fun j hj => L.mass_mono j hj) h

theorem Vanishes.union (hu : L.Vanishes U) (hv : L.Vanishes V) :
    L.Vanishes fun j => U j ∪ V j := by
  refine squeeze_zero (fun _ => L.mass_nonneg _ _) (fun _ => L.mass_union _ _ _) ?_
  simpa only [add_zero] using (show Tendsto _ _ _ from hu).add hv

theorem vanishes_empty : L.Vanishes fun _ => ∅ := by
  simp [Vanishes, mass]

theorem vanishes_union {ι : Type*} {s : Set ι} (hs : s.Finite)
    {U : ι → ℕ → Set X} (h : ∀ i ∈ s, L.Vanishes (U i)) :
    L.Vanishes fun j => ⋃ i ∈ s, U i j := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using vanishes_empty (L := L)
  | @insert i s _ _ ih =>
    simpa using (h i (mem_insert _ _)).union (ih fun j hj => h j (mem_insert_of_mem _ hj))

end Sequence

end SmallEigenvalues.Gap
