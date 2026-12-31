module

public import TauCeti.Geometry.Manifold.RegularValue
public import SmallEigenvalues.Central.Decomposition

/-!
# Existence of a multiplicity on every irreducible component

Choose an ordinary point in a patch disjoint from all other components.
A transverse analytic curve is a local section of the chosen parameter,
which is therefore a regular map at the centre.
-/

public section

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

namespace SmallEigenvalues

open Analytic Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m : ℕ}
    {x : X} {π g : X → ℂ}

theorem Central.RootAt.regular [IsManifold 𝓘(ℂ, E) ω X]
    (h : RootAt E π n x m g) : IsRegularPoint 𝓘(ℂ, E) 𝓘(ℂ) g x := by
  obtain ⟨γ, hγ, ha, he, _⟩ := h.transverse
  have hd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) g (γ 0) := by
    rw [hγ]; exact h.holomorphic.mdifferentiableAt (by simp)
  rw [← hγ]
  exact isRegularPoint_of_comp_eventuallyEq_id hd (ha.mdifferentiableAt (by simp)) he

namespace Degeneration

variable [IsManifold 𝓘(ℂ, E) ω X] (D : Degeneration E X n) {A : Set X}

theorem component_patch (ha : A ∈ components (analytic E D.π)) :
    ∃ U : Set X, IsOpen U ∧ ∃ x ∈ U, x ∈ ordinary E D.π n ∧ level D.π 0 ∩ U ⊆ A := by
  obtain ⟨U, ho, ⟨x, hx, hu⟩, hs, _⟩ := D.noetherian.exclusive (fun _ h => h.2.1) ha
  obtain ⟨y, hy, he⟩ := D.ordinary_in hx (ho.mem_nhds hu)
  exact ⟨U, ho, y, hy, he, hs⟩

theorem exists_localPower (ha : A ∈ components (analytic E D.π)) :
    ∃ d, localPower E D.π A d := by
  obtain ⟨U, ho, x, hx, ⟨m, g, hg⟩, hs⟩ := D.component_patch ha
  have hr := hg.regular
  have hc := hg.central
  obtain ⟨hm, _, B, hb, he⟩ := hg
  have hsub := (mem_components_iff.mp ha).1.1.1
  refine ⟨m, hm, x, hs ⟨hc, hx⟩, U ∩ B.chart.source, ho.inter B.chart.open_source,
    ⟨hx, hb⟩, g, ?_, TauCeti.isRegularPoint_iff.mp hr, ?_⟩
  · intro y hy
    have h := B.chart.open_source.mem_nhds hy.2
    have hf := (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := Fibre.Space n)).contDiffAt.contMDiffAt.comp y
      (B.forward.contMDiffAt h)
    exact (hf.congr_of_eventuallyEq (eventually_of_mem h
      fun z hz => (B.base z hz).symm)).contMDiffWithinAt
  · rintro y ⟨hy, hy'⟩
    refine ⟨he _ hy', fun h => ?_, fun h => hs ⟨?_, hy⟩⟩
    · exact (pow_eq_zero_iff hm.ne').mp ((he y hy').symm.trans (hsub h))
    · change D.π y = 0
      rw [he _ hy', h, zero_pow hm.ne']

end Degeneration
end SmallEigenvalues
