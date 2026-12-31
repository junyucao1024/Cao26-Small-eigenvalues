module

public import SmallEigenvalues.Central.Order
public import SmallEigenvalues.Regular.Data

/-!
# Density of ordinary points of the reduced central divisor

A whole connected fibre cannot be open in the total space, since
properness would then force all neighbouring nonzero fibres to be empty.
-/

public section

open Set Filter Metric
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues.Degeneration

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    (D : Degeneration E X n) {x : X}

theorem not_zero_germ (hx : D.π x = 0) : ¬∀ᶠ y in 𝓝 x, D.π y = 0 := by
  intro he
  have hd : ‖(0 : ℂ)‖ < 1 := by simp
  have hc : level D.π 0 ⊆ interior (level D.π 0) :=
    (D.connected 0 hd).2.subset_isClopen (isClopen_vanishing D.holomorphic)
      ⟨x, hx, mem_interior_iff_mem_nhds.mpr he⟩
  have h := D.eventually_in hd isOpen_interior hc
  obtain ⟨s, hs, hs', hh⟩ := (eventually_mem_nhdsWithin.and
    (((isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hd)).and h).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)))).exists
  obtain ⟨y, hy⟩ := (D.connected s (mem_ball_zero_iff.mp hs')).1
  exact hs ((show D.π y = s from hy).symm.trans
    (show D.π y = 0 from interior_subset (hh hy)))

theorem ordinary_in (hx : D.π x = 0) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ ordinary E D.π n :=
  exists_ordinary D.coordinates (D.holomorphic x) hx (D.not_zero_germ hx) hu

theorem closure_ordinary : closure (ordinary E D.π n) = level D.π 0 := by
  refine le_antisymm (closure_minimal ?_ (isClosed_singleton.preimage D.continuous)) ?_
  · rintro y ⟨m, g, hg⟩
    exact hg.central
  · intro y hy
    exact mem_closure_iff_nhds.mpr fun U hu => D.ordinary_in hy hu

theorem ordinary_nonempty : (ordinary E D.π n).Nonempty := by
  obtain ⟨y, hy⟩ := (D.connected 0 (by simp)).1
  obtain ⟨w, _, hw⟩ := D.ordinary_in hy univ_mem
  exact ⟨w, hw⟩

end SmallEigenvalues.Degeneration
