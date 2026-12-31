module

public import SmallEigenvalues.Volume.Horizontal
import SmallEigenvalues.Geometry.Area
import SmallEigenvalues.Fibre.Local

/-!
# Integrals in a product chart

Apply the area formula on a slice. Its Jacobian is 2^n times the
vertical determinant. The real change-of-variables statement applies
both to cutoffs and to their signed horizontal derivatives.
-/

public section
noncomputable section

open Set Filter Matrix UniformSkoda.TestFunction
open scoped ComplexOrder Topology ContDiff

namespace SmallEigenvalues.FibreVolume

open Fibre

variable {n : ℕ}

open UniformSkoda.Snc
open scoped Manifold

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {D : Degeneration E X n}
    {F : Set (Frame X)} {x : X} {s : ℂ} {z : Space n}

namespace Patch

variable (P : Patch D F) {w : Space (n + 1)}


open MeasureTheory
open scoped ENNReal

variable [IsManifold 𝓘(ℂ, E) ω X] (β : RelativeForm E n D.π F)

include β in
theorem density_eq [Nonempty (level D.π s)] (hz : z ∈ P.domain s) :
    2 ^ n * density P.potential (slice s z) =
      jacobian (P.frame.pot ∘ Subtype.val ∘ P.box.lift s) z := by
  rw [density, vertical_hessian (P.smooth_at β hz), complexHessian, jacobian,
    ddbar_congr (P.slice_potential hz)]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] (G : MetricFibre D s F)
    {f : X → ℝ} {u : Space n → ℝ}

include β

theorem lintegral (hf : Continuous (fun x : level D.π s => f x.val))
    (hc : ∀ x ∉ P.chart.source, f x = 0)
    (hu : ∀ z ∉ P.domain s, u z = 0)
    (he : ∀ z ∈ P.domain s, u z =
      2 ^ n * density P.potential (slice s z) * f (P.chart.symm (slice s z))) :
    (∫⁻ x, ENNReal.ofReal (f x.val) ∂G.volume) = ∫⁻ z, ENNReal.ofReal (u z) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  let q := P.box.lift s
  have hq (z : Space n) (hz : z ∈ P.domain s) : Param E q z := P.box.param (P.in_box hz)
  have hv (z : Space n) (hz : z ∈ P.domain s) : (q z).val ∈ P.frame.domain := by
    unfold q
    rw [P.slice_lift hz]
    exact hz.2.1
  have h₁ : Function.support (fun x : level D.π s => ENNReal.ofReal (f x.val)) ⊆
      q '' P.domain s := by
    intro y hy
    have hm : y.val ∈ P.chart.source := by
      by_contra hn
      exact hy (by simp [hc _ hn])
    have hz := P.coord_mem hm y.property
    refine ⟨_, hz, Subtype.ext ?_⟩
    exact (P.box.lift_val (P.in_box hz)).trans (P.box.recover hm.1 y.property)
  have h₂ : Function.support (fun z => ENNReal.ofReal (u z)) ⊆ P.domain s :=
    fun z hz => Classical.byContradiction fun hn => hz (by simp [hu z hn])
  have hj : InjOn q (P.domain s) := (P.box.lift_injective s).mono (fun _ => P.in_box)
  have ha : (∫⁻ y in q '' P.domain s, ENNReal.ofReal (f y.val) ∂G.volume) =
      ∫⁻ z in P.domain s, ENNReal.ofReal
        (jacobian (P.frame.pot ∘ Subtype.val ∘ q) z) * ENNReal.ofReal (f (q z).val) :=
    (G.realizes.area_eq (P.isOpen_domain s) hq P.mem hv (P.isOpen_domain s).measurableSet
      Subset.rfl hj).2 (fun y => ENNReal.ofReal (f y.val)) hf.measurable.ennreal_ofReal
  rw [← setLIntegral_eq_of_support_subset h₁, ha, ← setLIntegral_eq_of_support_subset h₂]
  refine setLIntegral_congr_fun (P.isOpen_domain s).measurableSet fun z hz => ?_
  have hp : 0 < density P.potential (slice s z) :=
    (Complex.pos_iff.mp (P.positive β hz).det_pos).1
  unfold q
  rw [he z hz, ← P.density_eq β hz, P.slice_lift hz, ← ENNReal.ofReal_mul (by positivity)]

theorem integral (hf : Continuous (fun x : level D.π s => f x.val))
    (hc : ∀ x ∉ P.chart.source, f x = 0) (hi : Integrable u)
    (hu : ∀ z ∉ P.domain s, u z = 0)
    (he : ∀ z ∈ P.domain s, u z =
      2 ^ n * density P.potential (slice s z) * f (P.chart.symm (slice s z))) :
    (∫ x, f x.val ∂G.volume) = ∫ z, u z := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hfin : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    P.lintegral β G hf hc hu he]
  have hn := P.lintegral β G (f := -f) (u := -u) hf.neg
    (fun x hx => by simp [hc x hx]) (fun z hz => by simp [hu z hz])
    (fun z hz => by simp [he z hz])
  simp only [Pi.neg_apply] at hn
  rw [hn]

end Patch

end SmallEigenvalues.FibreVolume
