module

public import SmallEigenvalues.Central.Dense
public import SmallEigenvalues.Resolution.Skoda
public import SmallEigenvalues.Regular.Local

/-!
# A positive lower bound for the induced mass

Take one ordinary point of the original divisor and restrict a power
chart there to one sheet over the nearby fibre. Every open set meeting
the central fibre admits this argument. No volume estimate on exceptional
components or normalization of the modification is used.
-/

public section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Degeneration

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (D : Degeneration E X n)

theorem mass_open {U : Set X} (hu : IsOpen U) (hne : (level D.π 0 ∩ U).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D s,
      ENNReal.ofReal c ≤ G.volume (Subtype.val ⁻¹' U) := by
  obtain ⟨x, hx, hx'⟩ := hne
  obtain ⟨y, hy, m, g, hm, h0, B, hb, he⟩ := D.ordinary_in hx (hu.mem_nhds hx')
  obtain ⟨c, hc, h⟩ := Regular.mass_of_box D B (P := fun z => z ^ m) he hu hb hy h0
  exact ⟨c, hc, eventually_pow hm (h.filter_mono nhdsWithin_le_nhds)⟩

theorem mass :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ G : MetricFibre D s,
      ENNReal.ofReal c ≤ G.volume univ := by
  simpa using D.mass_open isOpen_univ (by rw [inter_univ]; exact (D.connected 0 (by simp)).1)

end SmallEigenvalues.Degeneration
