module

public import SmallEigenvalues.Normalization.Section
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic

/-!
# Rotations of the base change and its joint graph

A root of unity acts by multiplication of the base coordinate. Pullback
of every bounded section transports all its limiting values at once.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

theorem continuous_into {Y : Type*} [TopologicalSpace Y] {q : Y → Point E π m}
    (hx : Continuous (fun y => (q y).x))
    (hv : ∀ (s : Section E π m) (U : Set ℂ), IsOpen U →
      IsOpen {y | s.Defined (q y) ∧ (q y).value s ∈ U}) : Continuous q := by
  apply continuous_generateFrom_iff.mpr
  rintro _ (⟨V, ho, rfl⟩ | ⟨s, U, ho, rfl⟩)
  · exact ho.preimage hx
  exact hv s U ho

namespace Rotation

/-- Scalar multiplier in the extra base coordinate. -/
@[expose] def scalar (ζ : rootsOfUnity m ℂ) : ℂ := (ζ : ℂˣ)

theorem scalar_ne (ζ : rootsOfUnity m ℂ) : scalar ζ ≠ 0 := Units.ne_zero _

theorem scalar_pow (ζ : rootsOfUnity m ℂ) : scalar ζ ^ m = 1 :=
  (mem_rootsOfUnity' _ _).mp ζ.property

theorem scalar_mul (ζ η : rootsOfUnity m ℂ) :
    scalar (ζ * η) = scalar ζ * scalar η := rfl

theorem exists_scalar {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ^ m = b ^ m) :
    ∃ ζ : rootsOfUnity m ℂ, b = scalar ζ * a := by
  refine ⟨⟨Units.mk0 (b / a) (div_ne_zero hb ha), ?_⟩, (div_mul_cancel₀ _ ha).symm⟩
  apply (mem_rootsOfUnity' _ _).mpr
  change (b / a) ^ m = 1
  rw [div_pow, h, div_self (pow_ne_zero _ hb)]

@[expose] def act (ζ : rootsOfUnity m ℂ) (v : X × ℂ) : X × ℂ := (v.1, scalar ζ * v.2)

omit [TopologicalSpace X] in
theorem centre (ζ : rootsOfUnity m ℂ) (x : X) : act ζ (x, 0) = (x, 0) := by
  simp [act]

theorem continuous (ζ : rootsOfUnity m ℂ) : Continuous (act (X := X) ζ) :=
  continuous_fst.prodMk (continuous_const.mul continuous_snd)

omit [TopologicalSpace X] in
theorem preserves (ζ : rootsOfUnity m ℂ) : MapsTo (act ζ) (punctured π m) (punctured π m) := by
  intro v hv
  refine ⟨?_, mul_ne_zero (scalar_ne ζ) hv.2⟩
  change π v.1 = (scalar ζ * v.2) ^ m
  rw [mul_pow, scalar_pow, one_mul, hv.1]

variable (ζ : rootsOfUnity m ℂ)

@[expose] def sectionMap (s : Section E π m) : Section E π m where
  domain := act ζ ⁻¹' s.domain
  isOpen := s.isOpen.preimage (continuous ζ)
  f := s.f ∘ act ζ
  bounded := by
    obtain ⟨C, hC⟩ := s.bounded
    exact ⟨C, fun v h => hC _ ⟨h.1, preserves ζ h.2⟩⟩
  holomorphic := by
    intro v hv
    obtain ⟨U, ho, hu, g, hg, he⟩ := s.holomorphic _ ⟨hv.1, preserves ζ hv.2⟩
    refine ⟨act ζ ⁻¹' U, ho.preimage (continuous ζ), hu, g ∘ act ζ, ?_, ?_⟩
    · have ha : ContMDiff (𝓘(ℂ, E).prod 𝓘(ℂ)) (𝓘(ℂ, E).prod 𝓘(ℂ)) ω (act (X := X) ζ) :=
        contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
      exact hg.comp ha.contMDiffOn fun _ h => h
    exact fun _ h => he ⟨h.1, preserves ζ h.2⟩

theorem mem_domain {s : Section E π m} {x : X} :
    (x, 0) ∈ (sectionMap ζ s).domain ↔ (x, 0) ∈ s.domain := by
  change act ζ (x, 0) ∈ s.domain ↔ _
  rw [centre]

@[expose] def pointMap (p : Point E π m) : Point E π m where
  x := p.x
  central := p.central
  value s := p.value (sectionMap ζ s)
  off s h := p.off _ (mt (mem_domain ζ).mp h)
  graph := by
    obtain ⟨l, hl, hn, hp, hv⟩ := p.graph
    refine ⟨l.map (act ζ), inferInstance, ?_, mem_map.mpr (mem_of_superset hp (preserves ζ)), ?_⟩
    · exact (centre ζ p.x) ▸ ((continuous ζ).tendsto (p.x, 0)).mono_left hn
    intro s hs
    exact tendsto_map'_iff.mpr (hv _ ((mem_domain ζ).mpr hs))

theorem point_continuous : Continuous (pointMap (E := E) (π := π) ζ) := by
  refine continuous_into continuous_projection fun s U ho => ?_
  have he : {p : Point E π m | s.Defined (pointMap ζ p) ∧ (pointMap ζ p).value s ∈ U} =
      {p | (p.x, 0) ∈ (sectionMap ζ s).domain ∧ p.value (sectionMap ζ s) ∈ U} := by
    ext p
    exact and_congr (mem_domain ζ).symm Iff.rfl
  rw [he]
  exact isOpen_evaluation _ ho

end Rotation
end SmallEigenvalues.Central
