module

public import SmallEigenvalues.Geometry.Equation
public import SmallEigenvalues.Fibre.Submersion

/-!
# A one-parameter Kähler degeneration

There is no hypothesis on the analytic type of the central fibre.
Submersivity over the punctured disc means surjectivity of the differential.
The connectedness assumption includes nonemptiness of every fibre over
the disc. The Kähler form is specified by ordinary local potentials.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

-- Keep the scalar and chart instances in the Mathlib-only statement.
attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

/-- A closed smooth real (1,1)-form, given by its local potentials. -/
structure LocalPotentials (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (F : Set (Frame X)) : Prop where
  cover : ∀ x, ∃ V ∈ F, x ∈ V.domain
  smooth : ∀ V ∈ F, ∀ x ∈ V.domain,
    ContDiffAt ℝ ∞ (V.pot ∘ (chartAt E x).symm) (chartAt E x x)
  agree : ∀ V ∈ F, ∀ W ∈ F, ∀ x ∈ V.domain ∩ W.domain, ∀ v,
    levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v =
      levi (W.pot ∘ (chartAt E x).symm) (chartAt E x x) v

/-- A smooth Kähler form on the total space. -/
structure Background (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (F : Set (Frame X)) : Prop
    extends LocalPotentials E F where
  positive : ∀ V ∈ F, ∀ x ∈ V.domain, ∀ v, v ≠ 0 →
    0 < levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v

/-- A closed semipositive form on the total space whose restriction
to every noncentral fibre is Kähler. Positivity on each fibre is
expressed in arbitrary local holomorphic parameters. -/
structure RelativeForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) (π : X → ℂ)
    (F : Set (Frame X)) : Prop extends LocalPotentials E F where
  nonnegative : ∀ V ∈ F, ∀ x ∈ V.domain, ∀ v,
    0 ≤ levi (V.pot ∘ (chartAt E x).symm) (chartAt E x x) v
  vertical : ∀ s : ℂ, s ≠ 0 → ∀ q : Space n → level π s, ∀ z, Param E q z →
    ∀ V ∈ F, (q z).val ∈ V.domain → ∀ v, v ≠ 0 →
      0 < levi (V.pot ∘ Subtype.val ∘ q) z v

/-- The base is the open unit disc. We use a complex-valued function
so that differences, powers and derivatives are expressed directly. -/
structure Degeneration (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) where
  coordinates : E ≃L[ℂ] (Fin (n + 1) → ℂ)
  π : X → ℂ
  holomorphic : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π
  disc : ∀ x, ‖π x‖ < 1
  proper : ∀ r : ℝ, 0 < r → r < 1 → IsCompact (π ⁻¹' closedBall 0 r)
  connected : ∀ s : ℂ, ‖s‖ < 1 → IsConnected (level π s)
  submersion : ∀ x, π x ≠ 0 → Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) π x)
  frames : Set (Frame X)
  kahler : Background E frames

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ}

namespace Degeneration

variable (D : Degeneration E X n)

theorem regular [IsManifold 𝓘(ℂ, E) ω X] (x : X) (hx : D.π x ≠ 0) :
    ∃ B : Box E D.π n, x ∈ B.chart.source :=
  Box.of_surjective D.coordinates (D.holomorphic x) (D.submersion x hx)

theorem continuous : Continuous D.π := D.holomorphic.continuous

theorem compact (hs : ‖s‖ < 1) : IsCompact (level D.π s) := by
  refine (D.proper ((1 + ‖s‖) / 2) (by positivity) (by linarith)).of_isClosed_subset
    (isClosed_singleton.preimage D.continuous) ?_
  exact preimage_mono (singleton_subset_iff.mpr (mem_closedBall_zero_iff.mpr (by linarith)))

theorem compact_space (hs : ‖s‖ < 1) : CompactSpace (level D.π s) :=
  isCompact_iff_compactSpace.mp (D.compact hs)

theorem connected_space (hs : ‖s‖ < 1) : ConnectedSpace (level D.π s) :=
  isConnected_iff_connectedSpace.mp (D.connected s hs)

theorem proper_at_zero :
    ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (D.π ⁻¹' closedBall 0 ρ) :=
  ⟨1 / 2, by norm_num, D.proper _ (by norm_num) (by norm_num)⟩

theorem eventually_connected :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsPreconnected (level D.π s) := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)] with s hs
  exact (D.connected s (mem_ball_zero_iff.mp hs)).2

theorem eventually_in {U : Set X} (hs : ‖s‖ < 1)
    (ho : IsOpen U) (hc : level D.π s ⊆ U) :
    ∀ᶠ t in 𝓝 s, level D.π t ⊆ U := by
  let r := (1 + ‖s‖) / 2
  have hr : ‖s‖ < r := by unfold r; linarith
  have hk := D.proper r ((norm_nonneg _).trans_lt hr) (by unfold r; linarith)
  have he := ((hk.inter_right ho.isClosed_compl).image D.continuous).isClosed
  have h : s ∉ D.π '' ((D.π ⁻¹' closedBall 0 r) ∩ Uᶜ) := by
    rintro ⟨x, hx, h⟩
    exact hx.2 (hc h)
  filter_upwards [he.isOpen_compl.eventually_mem h,
    isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hr)] with t ht ht' x hx
  by_contra hn
  exact ht ⟨x, ⟨by rw [mem_preimage, (show D.π x = t from hx)]; exact ball_subset_closedBall ht', hn⟩, hx⟩

end Degeneration
end SmallEigenvalues
