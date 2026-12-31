module

public import SmallEigenvalues.Transport.Mass
public import SmallEigenvalues.Normalization.Selection
public import SmallEigenvalues.Resolution.Skoda
public import SmallEigenvalues.Regular.Variation

/-!
# Upper bound by horizontal transport after reduction

Choose one full-rank patch for each analytic component counted on
the normalization. Adjoin all these patches to the finite cover
*before* choosing the cometric. All tests use the same horizontal
flow. This is what makes their transported supports disjoint.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold Classical

namespace SmallEigenvalues.Resolved

open Fibre Transport Upper.Flow

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {t : ℂ} {ε K : ℝ}
    (R : Resolved D Y) {A : Atlas R.model} {b b' x y : Y}

open Central UniformSkoda.Kummer

variable {J : Type*} [Fintype J] {e : ∀ c ∈ R.model.atlas, Exponents c.p}

/-- Include the finitely many witnesses of positive mass. -/
theorem choose_panels (hq : Orbifold.IsQuotientAtlas R.model.atlas e)
    (a : J → Y) (ha : ∀ j, R.PositiveAt (a j)) :
    ∃ (A : Atlas R.model) (P : J → Panel A), ∀ j, (P j).c.map 0 = a j ∧
      (P j).c.p = 0 ∧ R.FullRank (P j).member (P j).i 0 := by
  obtain ⟨s, hs, hcov⟩ := R.model.finite_atlas
  choose c hc he hp hr using ha
  let u := s ∪ Finset.univ.image c
  have hu (b : Chart Y) (hb : b ∈ u) : b ∈ R.model.atlas := by
    rcases Finset.mem_union.mp hb with h | h
    · exact hs b h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact hc j
  have hw : R.model.fibre 0 ⊆ ⋃ b ∈ u, b.small := by
    intro y hy
    obtain ⟨d, hd, h⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion₂.mpr ⟨d, Finset.mem_union_left _ hd, h⟩
  let A : Atlas R.model := ⟨e, hq, u, hu, hw⟩
  let P : J → Panel A := fun j => ⟨c j, Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), none⟩
  exact ⟨A, P, fun j => ⟨he j, hp j, hr j⟩⟩

/-- Corestrict a test using the nonemptiness that comes with a
connected smooth fibre. -/
@[expose] def test (A : Atlas R.model) (t : ℂ) (G : MetricFibre D (t ^ R.N)) (b : Y) :
    level D.π (t ^ R.N) → ℝ :=
  let := G.connected
  R.trial A b (radius n t) t

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] [IsManifold 𝓘(ℂ, E) ω X] [T2Space Y]

theorem upper_from_flow [Nonempty J] (hn : 0 < n) (hq : Orbifold.IsQuotientAtlas R.model.atlas e)
    (a : J → Y) (ha : ∀ j, R.PositiveAt (a j)) (hd : Pairwise fun i j =>
      Disjoint (connectedComponentIn R.model.regular (a i))
        (connectedComponentIn R.model.regular (a j))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ _ : MetricFibre D (t ^ R.N),
      ∀ k, k < Fintype.card J → frequency E n D.π D.frames (t ^ R.N) k ≤ C / logLength t := by
  obtain ⟨A, P, hp⟩ := R.choose_panels hq a ha
  obtain ⟨C, hC, hc⟩ := R.eventually_trial_energy A hn
  apply upper_uniform (p := fun t => t ^ R.N) hn
    (tendsto_logLength.eventually (eventually_gt_atTop 0))
    (fun t G j => R.test A t G (a j))
  · filter_upwards [self_mem_nhdsWithin] with t ht G i j hij
    let := G.connected
    exact R.trial_disjoint A _ ht (hd hij)
  intro j
  obtain ⟨he, h0, h⟩ := hp j
  obtain ⟨m, hm, hl⟩ := R.trial_mass (P j) hn h0 h
  refine ⟨m, C, hm, hC, ?_⟩
  filter_upwards [hl, hc, eventually_radius hn,
    A.eventually_ready hn (fun c h => (R.dim c h) ▸ Nat.le_add_right _ _)]
    with t ht ht' hr hs G
  let := G.connected
  rw [← he]
  exact ⟨R.trial_smooth _ hr.1 hs hr.2.1 hr.2.2 G, ht G, ht' G _⟩

end SmallEigenvalues.Resolved

namespace SmallEigenvalues.Degeneration

open Central MeasureTheory

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] (D : Degeneration E X n)

/-- Descend the estimate from the power base change. -/
theorem upper_eventually (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ k : ℕ, k < count E D.π →
      frequency E n D.π D.frames s k ≤ C / |Real.log ‖s‖| := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := D.finite_irrZ.fintype
  let : Nonempty ↥(irrZ E D.π) := D.nonempty_irrZ.to_subtype
  obtain ⟨Y, _, _, R, _, hq⟩ := D.resolve
  obtain ⟨a, ha, hd⟩ := Resolved.select_normalized hq
  obtain ⟨C, hC, h⟩ := R.upper_from_flow hn hq a ha hd
  have hN : (0 : ℝ) < R.N := by exact_mod_cast R.pos
  refine ⟨R.N * C, mul_pos hN hC, eventually_pow R.pos ?_⟩
  filter_upwards [h, eventually_small R.N R.pos] with t ht hs k hk
  obtain ⟨G⟩ := D.metric (pow_ne_zero _ hs.1) hs.2.1
  rw [abs_log_eq (pow_ne_zero _ hs.1) hs.2.1, R.logLength_pow, mul_div_mul_left _ _ hN.ne']
  exact ht G k (by rwa [Set.fintypeCard_eq_ncard])

theorem upper (hn : 0 < n) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ∀ k : ℕ, k < count E D.π → frequency E n D.π D.frames s k ≤ C / |Real.log ‖s‖| := by
  obtain ⟨C, hC, he⟩ := D.upper_eventually hn
  obtain ⟨δ, hδ, hf⟩ := Metric.mem_nhdsWithin_iff.mp he
  exact ⟨C, δ, hC, hδ, fun _ hs hs' => hf ⟨mem_ball_zero_iff.mpr hs', norm_pos_iff.mp hs⟩⟩

end SmallEigenvalues.Degeneration
