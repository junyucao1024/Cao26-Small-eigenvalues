module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.NatEmbedding
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Infinite dimension of the fibre L² space

Both the Riemannian form domain and the complex Laplacian use this
argument. The only measure inputs are finiteness and full support.
-/

public section

open MeasureTheory

namespace SmallEigenvalues.Spectral

theorem infinite_L2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : ¬ FiniteDimensional ℝ (Lp ℝ 2 μ) := by
  let x : M := Classical.arbitrary M
  let e := chartAt E x
  have ht : e.target.Infinite := infinite_of_mem_nhds (e x)
    (e.open_target.mem_nhds (e.map_source (mem_chart_source E x)))
  have : Infinite e.target := ht.to_subtype
  have : Infinite M := Infinite.of_injective (fun v : e.target => e.symm v) e.symm.injOn.injective
  obtain ⟨U, hi, ho, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint M
  exact TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint (fun n => (ho n).measurableSet)
    (fun _ => measure_ne_top _ _) (fun n => ((ho n).measure_pos _ (hi n).nonempty).ne') hd

end SmallEigenvalues.Spectral
