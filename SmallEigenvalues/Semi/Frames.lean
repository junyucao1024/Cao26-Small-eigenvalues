module

public import SmallEigenvalues.Semi.Form
public import SmallEigenvalues.Fibre.Volume

/-!
# Changing the reference potentials for the singular disc tests

The adapted coordinates, metric coefficients and induced volume
are independent of which local potentials enter the disc inequalities.
This lets us apply the logarithmic-scale proof with the original
semipositive potentials, including unbounded test functions.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open UniformSkoda UniformSkoda.Snc
open scoped Topology

namespace SmallEigenvalues.Semipositive

open Fibre

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    (b : Semipositive S)

@[expose] def family : Family E X I (n + 1) :=
  { S with frames := b.frames, covered := fun x _ => b.cover x }

/-- Disc tests for the frame potentials of the semipositive form,
on the same underlying fibres. -/
@[expose] def Normalized (t : ℂ) (u : S.fibre t → EReal) : Prop :=
  b.family.FibreNormalized t u

@[expose] def polydisc : b.family.Polydisc ≃ S.Polydisc where
  toFun P := ⟨P.p, P.q, P.dim, P.map, P.source, P.analytic, P.inverse,
    P.a, P.a_ne, P.equation, P.label, P.branches⟩
  invFun P := ⟨P.p, P.q, P.dim, P.map, P.source, P.analytic, P.inverse,
    P.a, P.a_ne, P.equation, P.label, P.branches⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (G : S.AmbientMetric)

@[expose] def reference : b.family.AmbientMetric where
  gram P := G.gram (b.polydisc P)
  continuous P := G.continuous (b.polydisc P)
  positive P := G.positive (b.polydisc P)
  overlap P Q := G.overlap (b.polydisc P) (b.polydisc Q)

theorem charts_eq (t : ℂ) :
    (b.reference G).volumeCharts t = G.volumeCharts t := by
  ext c
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨b.polydisc P, rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨b.polydisc.symm P, rfl⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem volume_eq (t : ℂ) : (b.reference G).volume t = G.volume t := by
  classical
  let vol := fun A : Set (VolumeChart X n) =>
    if h : t ≠ 0 ∧ IsCompact (S.fibre t) ∧ VolumeChart.Atlas (S.fibre t) A then
      (h.2.2.existsUnique_volume h.2.1).choose else (0 : Measure X)
  exact congrArg vol (b.charts_eq G t)


theorem background_moment (h : S.KahlerPotentials) (hne : (S.fibre 0).Nonempty) :
    ∃ α A : ℝ, 0 < α ∧ 0 < A ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ [Nearby S t],
      ∀ u : S.fibre t → EReal, b.Normalized t u →
        (∫⁻ x, Skoda.exponentialWeight α (u x) ∂normalizedMeasure (Fibre.induced h t).volume)
          ≤ ENNReal.ofReal A := by
  obtain ⟨α, A, hα, hA, hs⟩ := skoda_hermitian_snc (b.reference h.metric) hne
  refine ⟨α, A, hα, hA, ?_⟩
  filter_upwards [hs] with t ht
  intro hnear u hu
  have hi := ht u hu
  rw [← probability_eq h]
  unfold fibreProbability at hi ⊢
  rw [b.volume_eq] at hi
  exact hi

end SmallEigenvalues.Semipositive
