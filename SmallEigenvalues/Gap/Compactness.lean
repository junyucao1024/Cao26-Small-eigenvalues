module

public import SmallEigenvalues.Gap.Growth
public import SmallEigenvalues.Gap.Singular
public import SmallEigenvalues.Gap.Propagation

/-!
# Compactness at zero energy

This is the part of Yoshikawa's spectral compactness argument needed
at zero. A normalized uniformly bounded sequence with energy tending
to zero cannot lose its mass at the nonordinary points. One test per
irreducible component of the normalized central fibre detects it.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

open SmallEigenvalues.Sobolev

variable [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X]

theorem Sequence.survives (L : Sequence D m) (hn : 0 < n) (hm : 0 < m) :
    ∃ x ∈ Central.ordinary E D.π n, x ∈ L.K := by
  obtain ⟨x, hx⟩ := L.nonempty_K
  by_contra! h
  have hk (y) (hy : y ∈ L.K) : D.π y = 0 ∧ y ∉ Central.ordinary E D.π n :=
    ⟨L.central hm hy, fun ho => h y ho hy⟩
  let : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨P, rfl⟩ := Ambient.exists_at D hn x
  have hp : P.centre ∈ P.region 3 := ⟨mem_chart_source _ _, mem_ball_self
    (mul_pos (by norm_num) P.pos)⟩
  obtain ⟨y, hy, U, hu, hs, hd⟩ := singular_piece D hn hk hx (P.region_open 3) hp
  obtain ⟨A, ha, hA, hA'⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hu)
  have hsub : A ⊆ U := hA'.trans interior_subset
  exact hy (L.away_of_small ha (mem_interior_iff_mem_nhds.mp hA)
    (L.small_cover P hn (ha.inter_left L.closed) (inter_subset_right.trans (hsub.trans hs))
      ((dimH_mono (image_mono (inter_subset_inter_right _ hsub))).trans_lt hd)))

theorem testing (D : Degeneration E X n) (hn : 0 < n) :
    ∃ P : Fin (count E D.π) → Patch D (degree E D.π),
      ∀ L : Sequence D (degree E D.π), ¬ ∀ᶠ j in atTop, ∀ i, L.mean (P i) j = 0 := by
  obtain ⟨p, hp, hq⟩ := D.sheet_samples
  choose P hP using fun i => Patch.centered D (hp i)
  refine ⟨P, fun L h => ?_⟩
  have hh (i) : L.OnSheet (p i) := by
    apply L.sheet_of_mean (P i) hn (hP i)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with j hj
    rw [hj i, zero_pow (by decide : 2 ≠ 0)]
  have hg := hq {q | L.OnSheet q} (L.choice hn) hh
  obtain ⟨x, hx, hx'⟩ := L.survives hn D.degree_pos
  exact hx' (L.ordinary (fun _ hy => hg hy) hx)

end SmallEigenvalues.Gap
