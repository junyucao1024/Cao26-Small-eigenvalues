module

public import SmallEigenvalues.Lower.GraphCover
public import UniformSkoda.TestFunction.VolumeBound
public import UniformSkoda.Snc.Strata

/-!
# Skoda bounds for the induced fibre volume

On a reduced SNC family take a finite subcover of the central fibre by
inner polydiscs. In each chart we eliminate a coordinate of least modulus.
The Jacobian of that graph is bounded uniformly even at a tie. The
overlapping pieces suffice because the integrands are nonnegative.

This uses the volume of the restricted ambient Hermitian metric. Neither a
volume comparison nor a fixed logarithmic exponent is a hypothesis.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ENNReal

namespace SmallEigenvalues

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}

namespace GraphPiece

variable (P : S.Polydisc)

/-- Keep the smaller polydisc so that the log estimates can be applied on
a fixed interior set. -/
@[expose] def domain (t : ℂ) : Set (LogSpace P.p P.q) :=
  P.minDomain t ∩ P.param t ⁻¹' P.small

@[expose] def patch (t : ℂ) : Set X := P.param t '' domain P t

theorem measurableSet_domain (t : ℂ) : MeasurableSet (domain P t) := by
  have h := ((P.analytic_param t).continuousOn.isOpen_inter_preimage
    (isOpen_independentDomain _ _ _) P.isOpen_small).measurableSet
  rw [domain, ← inter_eq_self_of_subset_left
    (show P.minDomain t ⊆ independentDomain P.p P.q (t / P.a) from inter_subset_left),
    inter_assoc]
  exact (P.measurableSet_minDomain t).inter h

theorem norm_le_half {t : ℂ} {z : LogSpace P.p P.q} (hz : z ∈ domain P t) :
    ‖cartesianFibre (t / P.a) z‖ ≤ 1/2 := by
  obtain ⟨w, hw, he⟩ := hz.2
  have hw' : w ∈ ball 0 1 := ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hw
  have he' : w = cartesianFibre (t / P.a) z :=
    P.map.injOn (P.source (ball_subset_closedBall hw'))
      (P.source (ball_subset_closedBall hz.1.1.2)) he
  rw [← he']
  exact (mem_ball_zero_iff.mp hw).le

private theorem swap_mem_ball {p q : ℕ} {r : ℝ} (hr : 0 < r) (k : Option (Fin p))
    {w : Ambient p q} (hw : w ∈ ball 0 r) : swapFirst k w ∈ ball 0 r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hr] at hw ⊢
  exact ⟨fun _ => hw.1 _, hw.2⟩

theorem small_swap (k : Option (Fin P.p)) : P.small ⊆ (P.swapBranch k).small := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨swapFirst (q := P.q) k w, swap_mem_ball (by norm_num) k hw,
    congrArg P.map (swapFirst_swapFirst k w)⟩

theorem framed_swap (hP : P.Framed) (k : Option (Fin P.p)) :
    (P.swapBranch k).Framed := by
  obtain ⟨V, hV, hm⟩ := hP
  exact ⟨V, hV, fun _ hz => hm (swapFirst_mem_closedBall k hz)⟩

theorem cover {t : ℂ} (ht : t ≠ 0) :
    S.fibre t ∩ P.small ⊆ ⋃ k, patch (P.swapBranch k) t := by
  rintro x ⟨hf, hx⟩
  have hx' := image_mono (f := P.map)
    (ball_subset_ball (by norm_num : (1 : ℝ)/2 ≤ 1)) hx
  obtain ⟨k, z, hz, he⟩ := mem_iUnion.mp (P.subset_iUnion_minPatch ht ⟨hf, hx'⟩)
  refine mem_iUnion.mpr ⟨k, z, ⟨hz, ?_⟩, he⟩
  rw [mem_preimage, he]
  exact small_swap P k hx

theorem finite_cover (S : Family E X I d) :
    ∃ s : Finset {P : S.Polydisc // P.Framed}, ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      S.fibre t ⊆ ⋃ P ∈ s, patch P.val t := by
  classical
  let D := {P : S.Polydisc // P.Framed}
  let U := fun P : D => P.val.small
  have ho (P : D) : IsOpen (U P) := P.val.isOpen_small
  have hc : S.model.fibre 0 ⊆ ⋃ P, U P := by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := S.exists_framed hx
    exact mem_iUnion.mpr ⟨⟨P, hP⟩, P.mem_small⟩
  obtain ⟨s, hs⟩ := S.model.isCompact_central.elim_finite_subcover U ho hc
  have hcov := S.model.eventually_subset_of_central
    (isOpen_iUnion fun P => isOpen_iUnion fun _ => ho P) hs
  let swap (P : D) (k : Option (Fin P.val.p)) : D :=
    ⟨P.val.swapBranch k, framed_swap P.val P.property k⟩
  refine ⟨s.biUnion fun P => Finset.univ.image (swap P), ?_⟩
  filter_upwards [hcov.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
  intro x hx
  obtain ⟨P, hP, hp⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (cover P.val hne ⟨hx, hp⟩)
  exact mem_iUnion₂.mpr ⟨swap P k, Finset.mem_biUnion.mpr
    ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩, hk⟩

variable [MeasurableSpace X]

theorem integral_le {G : S.AmbientMetric} {t : ℂ} {μ : Measure X}
    (hμ : G.IsVolumeAt t μ) {C : ℝ} (hC : ∀ z ∈ P.minDomain t, G.paramDensity P t z ≤ C)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in S.fibre t ∩ patch P t, f x ∂μ) ≤
      ENNReal.ofReal C * ∫⁻ z in {z | (∀ j, z.1 j ≠ 0) ∧
        ‖cartesianFibre (t / P.a) z‖ ≤ 1/2 ∧ P.param t z ∈ patch P t}, f (P.param t z) := by
  have hm := measurableSet_domain P t
  have hs : domain P t ⊆ independentDomain P.p P.q (t / P.a) := fun _ hz => hz.1.1
  calc
    _ ≤ ∫⁻ x in patch P t, f x ∂μ := lintegral_mono_set inter_subset_right
    _ = ∫⁻ z in domain P t, ENNReal.ofReal (G.paramDensity P t z) * f (P.param t z) :=
      hμ.lintegral P hm hs f hf
    _ ≤ ∫⁻ z in domain P t, ENNReal.ofReal C * f (P.param t z) :=
      setLIntegral_mono' hm fun z hz =>
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hC z hz.1)) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_right (lintegral_mono_set ?_) _
      exact fun z hz => ⟨(hs hz).1, norm_le_half P hz, mem_image_of_mem _ hz⟩

end GraphPiece

variable [MeasurableSpace X] [BorelSpace X]

/-- The Skoda estimate for the unnormalized induced volume on the ambient
space, with the potentials tested in logarithmic coordinates. -/
theorem uniformSkoda_inducedVolume (G : S.AmbientMetric) :
    S.model.HasSkodaEstimate G.volume := by
  obtain ⟨s, hs⟩ := GraphPiece.finite_cover S
  choose V hV hm using fun P : {P : S.Polydisc // P.Framed} => P.property
  refine uniformSkoda_graph_cover S.model G.volume s (fun P => P.val.toChart (V P) (hm P))
    (fun P _ => P.val.mem_atlas (hV P) (hm P)) (fun P => GraphPiece.patch P.val) hs ?_
  intro P _
  obtain ⟨C, hC, hb⟩ := G.exists_minDomain_density_bound P.val
  refine ⟨1/2, C, by norm_num, by norm_num, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, G.eventually_isVolumeAt] with t ht hμ
  exact GraphPiece.integral_le P.val hμ (hb t ht)

end SmallEigenvalues
