module

public import SmallEigenvalues.Lower.Scale.Product
public import UniformSkoda.TestFunction.VolumeBoundLocal

/-!
# The Euclidean volume of an SNC graph

Apply the determinant identity of the product hypersurface to the
independent coordinates chosen by the polydisc.
-/

public section
noncomputable section

open Matrix UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction

namespace SmallEigenvalues.Scale

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (P : S.Polydisc) {t : ℂ} {z : Fin (d - 1) → ℂ}

theorem det_graph (ht : t ≠ 0) (hz : z ∈ P.graphDomain t) :
    (pullGram 1 (P.graphLinear t z)).det.re =
      1 + ∑ i : Fin P.p, ‖(P.graph t z).1 none‖ ^ 2 / ‖(P.graph t z).1 (some i)‖ ^ 2 := by
  let e := (flatten P.graphDim).symm
  have hd := (analyticAt_cartesianFibre (t / P.a) (z := e z) hz.1).differentiableAt
  have he : fderiv ℂ (P.graph t) z = ProductGraph.differential P.graphDim (t / P.a) (e z) := by
    change fderiv ℂ (cartesianFibre (t / P.a) ∘ e) z = _
    rw [fderiv_comp z hd e.differentiableAt, e.fderiv]
    rfl
  rw [Family.Polydisc.graphLinear, he]
  exact ProductGraph.determinant P.graphDim (div_ne_zero ht P.a_ne) hz.1

end SmallEigenvalues.Scale
