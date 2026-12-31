module

public import SmallEigenvalues.Regular.Metric
public import SmallEigenvalues.Geometry.Energy
public import SmallEigenvalues.Lower.Transport
import Mathlib.Tactic

/-!
# Working uniformly over the regular levels

The atlas and the metric may vary with the parameter. The volume on
each fibre is the ordinary Kähler volume of its realization. The
indexing and the Laplacian do not depend on these choices.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

open MeasureTheory
open scoped ENNReal

structure MetricFibre (D : Degeneration E X n) (s : ℂ) (F : Set (Frame X) := D.frames) where
  atlas : ChartedSpace (Space n) (level D.π s)
  manifold : @IsManifold ℂ _ (Space n) _ _ (Space n) _ 𝓘(ℂ, Space n) ω
    (level D.π s) _ atlas
  compact : CompactSpace (level D.π s)
  connected : ConnectedSpace (level D.π s)
  g : let := atlas
      let := manifold
      KahlerForm n (level D.π s)
  realizes : let := atlas
             let := manifold
             Realizes E F (Homeomorph.refl _) g

variable {D : Degeneration E X n} {t : ℂ}

theorem Degeneration.metricFor [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] (D : Degeneration E X n)
    {F : Set (Frame X)} (b : RelativeForm E n D.π F)
    (ht : t ≠ 0) (ht' : ‖t‖ < 1) : Nonempty (MetricFibre D t F) := by
  obtain ⟨c, i, g, h⟩ := D.realizationFor b ht ht'
  exact ⟨c, i, D.compact_space ht', D.connected_space ht', g, h⟩

theorem Degeneration.metric [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] (D : Degeneration E X n)
    (ht : t ≠ 0) (ht' : ‖t‖ < 1) : Nonempty (MetricFibre D t) :=
  D.metricFor (D.kahler.relative n _) ht ht'

/-- A normalized strict potential on a realized fibre. -/
structure Test (D : Degeneration E X n) (s : ℂ) where
  fibre : MetricFibre D s
  ψ : level D.π s → ℝ
  isPotential : let := fibre.atlas
                let := fibre.manifold
                fibre.g.IsPotential ψ
  nonpos : ∀ x, ψ x ≤ 0
  maximum : ∃ x, ψ x = 0

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

@[expose] def MetricFibre.volume {F : Set (Frame X)} (G : MetricFibre D s F) : Measure (level D.π s) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  exact G.g.volume

namespace Test

variable (Z : Test D s)

theorem moment {L α A m : ℝ} (hm : 0 < m) (ha : 0 ≤ A)
    (hl : ENNReal.ofReal m ≤ Z.fibre.volume univ)
    (hu : (∫⁻ x, ENNReal.ofReal (Real.exp (-α * (Z.ψ x / L))) ∂Z.fibre.volume) ≤
      ENNReal.ofReal A) :
    (∫ x, Real.exp (-α * (Z.ψ x / L)) ∂Z.fibre.volume) ≤
      A / m * Z.fibre.volume.real univ := by
  let := Z.fibre.atlas
  let := Z.fibre.manifold
  let := Z.fibre.compact
  have h : Continuous Z.ψ := Z.isPotential.1.continuous
  have hf : Measurable (fun x => Real.exp (-α * (Z.ψ x / L))) := by fun_prop
  have hfin : IsFiniteMeasure Z.fibre.volume := by unfold MetricFibre.volume; infer_instance
  have h₁ := ENNReal.toReal_mono (by finiteness) hu
  have h₂ := ENNReal.toReal_mono (measure_ne_top _ _) hl
  rw [ENNReal.toReal_ofReal ha] at h₁
  rw [ENNReal.toReal_ofReal hm.le] at h₂
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    hf.aestronglyMeasurable]
  exact h₁.trans (calc
    A = A / m * m := (div_mul_cancel₀ A hm.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (div_nonneg ha hm.le))

end Test
end SmallEigenvalues
