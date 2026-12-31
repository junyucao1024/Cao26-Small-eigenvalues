module

public import SmallEigenvalues.Regular.Local
public import SmallEigenvalues.Regular.Variation

/-!
# Uniform upper bounds at regular values

Within a single product chart, pick finitely many disjoint small balls.
For each of them a test function equals one near the centre. All these
functions work simultaneously for nearby parameters.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

open Function
open MeasureTheory
open scoped ENNReal

namespace Regular

variable {D : Degeneration E X n} {t : ℂ} [T2Space X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] [T2Space X] in
theorem bumps (hn : 0 < n) (k : ℕ) (z : Space n) {r : ℝ} (hr : 0 < r) :
    ∃ f : Fin (k + 1) → Space n → ℝ,
      Pairwise (fun i j => Disjoint (support (f i)) (support (f j))) ∧
      ∀ i, ContDiff ℝ ∞ (f i) ∧ support (f i) ⊆ closedBall z r ∧
        ∃ w ∈ ball z r, f i =ᶠ[𝓝 w] 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h : (ball z r).Infinite := infinite_of_mem_nhds z (ball_mem_nhds z hr)
  let v := h.natEmbedding _
  let w : Fin (k + 1) → Space n := fun i => v i
  have hi : Injective w := fun i j he => Fin.ext (v.injective (Subtype.ext he))
  obtain ⟨U, hu, hd⟩ := (finite_range w).t2_separation
  have hr' (i : Fin (k + 1)) : ∃ d : ℝ, 0 < d ∧ closedBall (w i) d ⊆ U (w i) ∩ ball z r :=
    nhds_basis_closedBall.mem_iff.mp
      (((hu _).2.inter isOpen_ball).mem_nhds ⟨(hu _).1, (v i).property⟩)
  choose d hp hs using hr'
  let f (i) : ContDiffBump (w i) := ⟨d i / 2, d i, half_pos (hp i), half_lt_self (hp i)⟩
  have hv (i) : support (⇑(f i)) ⊆ U (w i) ∩ ball z r := by
    rw [(f i).support_eq]
    exact ball_subset_closedBall.trans (hs i)
  refine ⟨fun i => f i, fun i j hij => ?_, fun i =>
    ⟨(f i).contDiff, (hv i).trans (inter_subset_right.trans ball_subset_closedBall),
      w i, (v i).property, (f i).eventuallyEq_one⟩⟩
  exact (hd (mem_range_self i) (mem_range_self j) (hi.ne hij)).mono
    ((hv i).trans inter_subset_left) ((hv j).trans inter_subset_left)

variable [IsManifold 𝓘(ℂ, E) ω X] {B : Box E D.π n} {r : ℝ} {z : Space n}

private theorem bump_mass (hs : s ≠ 0) {f : Space n → ℝ}
    {w : Space n} (hz : w ∈ B.domain s) (he : f =ᶠ[𝓝 w] 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝 s, ∀ G : MetricFibre D t,
      Continuous (B.trial f t) → m ≤ G.mass (B.trial f t) := by
  obtain ⟨W, hw', ho, hwW⟩ := _root_.mem_nhds_iff.mp he
  let U := B.chart.source ∩ B.chart ⁻¹' (univ ×ˢ W)
  have hU : IsOpen U := B.chart.isOpen_inter_preimage (isOpen_univ.prod ho)
  have hne : (level D.π s ∩ U).Nonempty :=
    ⟨B.point s w, B.point_level hz, B.point_mem hz, by
      rw [mem_preimage, B.coordinate hz]; exact ⟨mem_univ _, hwW⟩⟩
  obtain ⟨m, hm, hl⟩ := mass_near D hs U hU hne
  refine ⟨m, hm, ?_⟩
  filter_upwards [hl] with t ht G hv
  let := G.atlas
  let := G.manifold
  let := G.compact
  let : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
  have hlow := ENNReal.toReal_mono (measure_ne_top G.volume _) (ht G)
  rw [ENNReal.toReal_ofReal hm.le] at hlow
  apply hlow.trans
  apply G.mass_lower hv (hU.measurableSet.preimage measurable_subtypeVal)
  intro x hx
  rw [Box.trial, indicator_of_mem hx.1]
  exact hw' hx.2.2

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem bump_density (hv : V ∈ D.frames)
    (hsub : closedBall s r ×ˢ closedBall z r ⊆ B.tube V)
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ closedBall s r, ∀ u ∈ closedBall z r,
      dirichlet (B.matrix V (t, u)) (fderiv ℝ f u) ≤ A := by
  let K := closedBall z r
  let P := closedBall s r ×ˢ K
  have hK : IsCompact K := isCompact_closedBall _ _
  have hP : IsCompact P := (isCompact_closedBall _ _).prod hK
  have hm : ContinuousOn (B.matrix V) P := (B.continuous_matrix D.kahler hv).mono hsub
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hk := (hP.image_of_continuousOn hm).prod (hK.image hd)
  obtain ⟨A, hA⟩ := hk.exists_bound_of_continuousOn (continuous_dirichlet (n := n)).continuousOn
  refine ⟨max A 1, one_pos.trans_le (le_max_right _ _), fun t ht u hu => ?_⟩
  have h' := hA (B.matrix V (t, u), fderiv ℝ f u) ⟨⟨(t, u), ⟨ht, hu⟩, rfl⟩, ⟨u, hu, rfl⟩⟩
  rw [Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans (h'.trans (le_max_left _ _))

theorem bump_bounds (hs : s ≠ 0) (hv : V ∈ D.frames) (hr : 0 < r)
    (hsub : closedBall s r ×ˢ closedBall z r ⊆ B.tube V)
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hu : support f ⊆ closedBall z r)
    (hp : ∃ w ∈ ball z r, f =ᶠ[𝓝 w] 1) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ᶠ t in 𝓝 s, ∀ G : MetricFibre D t,
      G.smooth (B.trial f t) ∧ m ≤ G.mass (B.trial f t) ∧ G.energy (B.trial f t) ≤ C := by
  obtain ⟨w, hw, he⟩ := hp
  have hz : w ∈ B.domain s :=
    (hsub (a := (s, w)) ⟨mem_closedBall_self hr.le, ball_subset_closedBall hw⟩).1
  obtain ⟨m, hm, hl⟩ := bump_mass hs hz he
  obtain ⟨A, hA, ha⟩ := bump_density hv hsub hf
  let K := closedBall z r
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨m, A * volume.real K + 1, hm, by positivity, ?_⟩
  filter_upwards [closedBall_mem_nhds s hr, hl] with t ht ht' G
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have h (u) (hu : u ∈ K) : (t, u) ∈ B.tube V := hsub ⟨ht, hu⟩
  have hsm := G.trial_smooth B hK (fun u hv => (h u hv).1) hf hu
  exact ⟨hsm, ht' G hsm.continuous, (G.trial_energy B hv hK h hf hu hA (ha t ht)).trans
    (le_add_of_nonneg_right zero_le_one)⟩

end Regular

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem Degeneration.regular_upper (D : Degeneration E X n) (hn : 0 < n)
    (hs : s ≠ 0) (hs' : ‖s‖ < 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 s, ∀ j, j ≤ k → frequency E n D.π D.frames t j ≤ C := by
  obtain ⟨x, hx⟩ := (D.connected _ hs').1
  obtain ⟨B, V, z, hv, hz, -⟩ := Regular.centre (D := D) hs hx
  obtain ⟨r, hr, hs''⟩ := nhds_basis_closedBall.mem_iff.mp ((B.isOpen_tube V).mem_nhds hz)
  rw [← closedBall_prod_same] at hs''
  obtain ⟨f, hd, hf⟩ := Regular.bumps hn k z hr
  let v (t : ℂ) (_ : MetricFibre D t) (i) := B.trial (f i) t
  obtain ⟨C, hC, hc⟩ := upper_uniform (p := id) (l := 𝓝 s) (L := fun _ => 1) hn
    (Eventually.of_forall fun _ => one_pos) v
    (Eventually.of_forall fun _ _ _ _ h => B.trial_disjoint _ (hd h))
    (fun i => by
      simpa only [v, div_one] using! Regular.bump_bounds hs hv hr hs''
        (hf i).1 (hf i).2.1 (hf i).2.2)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, eventually_ne_nhds hs,
    continuous_norm.continuousAt.eventually (gt_mem_nhds hs')] with t ht ht₀ ht₁ j hj
  obtain ⟨G⟩ := D.metric ht₀ ht₁
  simpa only [id, div_one] using ht G j (by simpa using hj)

end SmallEigenvalues
