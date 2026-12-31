module

public import UniformSkoda.Reduction.Modification
import Hironaka.Manifold.IdealSheaf.Basic
import Hironaka.Manifold.Submanifold.Charts
import Hironaka.Resolution.Analytic.Wlo09.ZeroStalks

/-!
# A monomial modification of an unembedded holomorphic function

We apply the analytic modification theorem to the zero ideal on the
given complex manifold. Its support is the entire manifold. The open
complement of the central fibre has codimension zero in that support.
-/

public section
noncomputable section

open UniformSkoda.Reduction Manifold Set
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : AnalyticManifold.{u} ℂ E} {n : ℕ}

theorem adapted_open (ψ : E ≃L[ℂ] (Fin n → ℂ)) {U : Set M} (ho : IsOpen U) :
    HasAdaptedCharts (M := M) ψ U 0 := by
  intro x hx
  refine ⟨(chartAt E x).restrOpen U ho, ⟨Fin.elim0, fun i => i.elim0⟩,
    ?_, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨mem_chart_source E x, hx⟩
  · rw [OpenPartialHomeomorph.restrOpen_eq_restr]
    exact restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) ho
  · rw [OpenPartialHomeomorph.restrOpen_source] at hy
    exact ⟨fun _ i => i.elim0, fun _ => hy.2⟩

theorem modification_univ (ψ : E ≃L[ℂ] (Fin n → ℂ)) {π : M → ℂ}
    (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π) :
    Nonempty (Modification M univ π n) := by
  let : FiniteDimensional ℂ E := ψ.symm.toLinearEquiv.finiteDimensional
  let J : AnalyticManifold.IdealSheaf M := ⊥
  have hs : J.support = univ := eq_univ_of_forall fun x => by
    change J.stalkIdeal x ≠ ⊤
    rw [show J.stalkIdeal x = ⊥ from IdealSheaf.stalkIdeal_bot x]
    exact bot_ne_top
  have hr : J.support \ {x | π x = 0} ⊆ J.regularLocus :=
    fun x _ => J.zeroLocus_subset_regularLocus (IdealSheaf.stalkIdeal_bot x)
  have ho : IsOpen (J.support \ {x | π x = 0}) := by
    rw [hs]
    exact isOpen_univ.sdiff (isClosed_eq hπ.continuous continuous_const)
  have h := exists_modification ψ hπ J hr (adapted_open (M := M) ψ ho)
  rwa [hs, Nat.sub_zero] at h

end SmallEigenvalues
