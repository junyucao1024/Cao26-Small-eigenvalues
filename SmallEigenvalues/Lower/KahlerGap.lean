module

public import SmallEigenvalues.Lower.Eigenfunction
import Comparator.Assembly

/-!
# From a Skoda moment to a spectral gap

Use Yau's theorem on each fixed compact connected manifold. The constants
returned by this implication use only the complex dimension and the
exponential moment. The analytic estimates in the continuity method
can therefore depend on the individual fibre.
-/

public section
noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace SmallEigenvalues

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : KahlerForm n M} {u : M → ℝ} {lam L α A b : ℝ}

theorem SkodaMoment.poisson (hs : SkodaMoment g L α A)
    (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hA : 0 < A)
    (hu : Smooth n u) (hz : ∫ x, u x ∂g.volume = 0)
    (hb : ∀ x, |g.laplacian u x| ≤ b) :
    ∀ x, gapConstant n α A * |u x| ≤ b * L :=
  hs.poisson_of_solvable hn hL hα hA (CalabiYau.mongeAmpereSolvable_of_compact g) hu hz hb

theorem SkodaMoment.gap (hs : SkodaMoment g L α A)
    (hn : 0 < n) (hL : 0 < L) (hα : 0 < α) (hA : 0 < A)
    (hu : IsEigenfunction g lam u) (hlam : 0 < lam) :
    gapConstant n α A / L ≤ lam :=
  hs.gap_of_solvable hn hL hα hA (CalabiYau.mongeAmpereSolvable_of_compact g) hu hlam

end SmallEigenvalues
