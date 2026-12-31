module

public import SmallEigenvalues.Normalization.Orbit
import Mathlib.Tactic

/-!
# Local separation of branches

At a point of the base the simultaneous limits of bounded sections
distinguish the finitely many points of the normalization. A punctured
neighbourhood splits according to the same separation. Its characteristic
functions are bounded holomorphic sections. This turns a system of
equations at one branch into equations that are vacuous at all the others.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

/-- Every ultrafilter approaching the central fibre on the open part
defines a point of the graph, simultaneously for every local section. -/
theorem Point.limit {x : X} (hx : π x = 0) (l : Ultrafilter (X × ℂ))
    (hn : (l : Filter (X × ℂ)) ≤ 𝓝 (x, 0)) (hp : punctured π m ∈ l) :
    ∃ p : Point E π m, p.x = x ∧ ∀ s : Section E π m,
      (x, 0) ∈ s.domain → Tendsto s.f (l : Filter (X × ℂ)) (𝓝 (p.value s)) := by
  classical
  have h (s : Section E π m) : ∃ a : ℂ, ((x, 0) ∉ s.domain → a = 0) ∧
      ((x, 0) ∈ s.domain → Tendsto s.f (l : Filter (X × ℂ)) (𝓝 a)) := by
    by_cases hd : (x, 0) ∈ s.domain
    · obtain ⟨C, hC⟩ := s.bounded
      have hb : closedBall 0 C ∈ l.map s.f := by
        change s.f ⁻¹' closedBall 0 C ∈ (l : Filter (X × ℂ))
        filter_upwards [hn (s.isOpen.mem_nhds hd), hp] with v hv hv'
        exact mem_closedBall_zero_iff.mpr (hC v ⟨hv, hv'⟩)
      obtain ⟨a, _, ha⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hb
      exact ⟨a, fun h => (h hd).elim, fun _ => ha⟩
    exact ⟨0, fun _ => rfl, fun h => (hd h).elim⟩
  choose v hv ht using h
  exact ⟨⟨x, hx, v, hv, l, inferInstance, hn, hp, ht⟩, rfl, ht⟩

namespace Section

variable {x : X} (s : Section E π m) {r : ℝ}

/-- Avoiding a circle in the fibre gives the same avoidance nearby
on the open part of the base change. -/
theorem avoid (hx : π x = 0) (hd : (x, 0) ∈ s.domain)
    (h : ∀ q : Point E π m, q.x = x → ‖q.value s‖ ≠ r) :
    ∀ᶠ v in 𝓝 (x, (0 : ℂ)), v ∈ punctured π m → ‖s.f v‖ ≠ r := by
  by_contra hn
  have hf : ∃ᶠ v in 𝓝 (x, (0 : ℂ)), v ∈ punctured π m ∧ ‖s.f v‖ = r := by
    simpa only [Filter.Frequently, not_and] using hn
  let A := {v | v ∈ punctured π m ∧ ‖s.f v‖ = r}
  let l := 𝓝[A] (x, (0 : ℂ))
  have hl : NeBot l := frequently_iff_neBot.mp hf
  let u := Ultrafilter.of l
  have hu : (u : Filter (X × ℂ)) ≤ l := Ultrafilter.of_le _
  have hm : A ∈ (u : Filter (X × ℂ)) := hu self_mem_nhdsWithin
  obtain ⟨p, he, ht⟩ := Point.limit (E := E) hx u (hu.trans nhdsWithin_le_nhds)
    (show punctured π m ∈ u from mem_of_superset hm fun _ h => h.1)
  exact h p he (tendsto_nhds_unique (ht s hd).norm
    (tendsto_const_nhds.congr' (eventually_of_mem hm fun _ h => h.2.symm)))

/-- On a domain where the circle is avoided, the cutoff is locally
constant at every punctured point. -/
theorem cut {U : Set (X × ℂ)} (ho : IsOpen U) (hd : U ⊆ s.domain)
    (h : ∀ v ∈ U, v ∈ punctured π m → ‖s.f v‖ ≠ r) :
    ∃ t : Section E π m, t.domain = U ∧
      ∀ q : Point E π m, (q.x, 0) ∈ U → ‖q.value s‖ ≠ r →
        q.value t = if ‖q.value s‖ < r then 1 else 0 := by
  let f := fun v => if ‖s.f v‖ < r then (1 : ℂ) else 0
  have he {g : X × ℂ → ℂ} {v : X × ℂ} (hg : ContinuousAt g v) (hv : ‖g v‖ ≠ r) :
      ∀ᶠ w in 𝓝 v, (‖g w‖ < r ↔ ‖g v‖ < r) := by
    rcases hv.lt_or_gt with h' | h'
    · exact (hg.norm.eventually (gt_mem_nhds h')).mono fun _ hw => iff_of_true hw h'
    exact (hg.norm.eventually (lt_mem_nhds h')).mono fun _ hw =>
      iff_of_false (not_lt_of_ge hw.le) (not_lt_of_ge h'.le)
  have ht : ∀ v ∈ U ∩ punctured π m, ∃ V : Set (X × ℂ), IsOpen V ∧ v ∈ V ∧
      ∃ g : X × ℂ → ℂ, ContMDiffOn (𝓘(ℂ, E).prod 𝓘(ℂ)) 𝓘(ℂ) ω g V ∧
        EqOn f g (V ∩ U ∩ punctured π m) := by
    rintro v ⟨hv, hv'⟩
    obtain ⟨V, hV, hVv, g, hg, hg'⟩ := s.holomorphic v ⟨hd hv, hv'⟩
    have hvf := hg' (show v ∈ V ∩ s.domain ∩ punctured π m from ⟨⟨hVv, hd hv⟩, hv'⟩)
    obtain ⟨W, hw, hW, hWv⟩ := eventually_nhds_iff.mp (he (hg.continuousOn.continuousAt
      (hV.mem_nhds hVv)) (hvf ▸ h v hv hv'))
    refine ⟨V ∩ W, hV.inter hW, ⟨hVv, hWv⟩, fun _ => f v, contMDiffOn_const, ?_⟩
    rintro w ⟨⟨⟨hwV, hwW⟩, hwU⟩, hw'⟩
    simp only [f, hg' (show w ∈ V ∩ s.domain ∩ punctured π m from
      ⟨⟨hwV, hd hwU⟩, hw'⟩), hvf, hw w hwW]
  let t : Section E π m := ⟨U, ho, f, ⟨1, fun v _ => by unfold f; split <;> simp⟩, ht⟩
  refine ⟨t, rfl, fun q hq hne => ?_⟩
  obtain ⟨l, hl, _, _, hv⟩ := q.graph
  apply tendsto_nhds_unique (hv t hq)
  have hg := (hv s (hd hq)).norm
  apply tendsto_const_nhds.congr'
  rcases hne.lt_or_gt with ha | ha
  · filter_upwards [hg.eventually (gt_mem_nhds ha)] with v hv'
    exact (ite_eq_left ha).trans (ite_eq_left hv').symm
  filter_upwards [hg.eventually (lt_mem_nhds ha)] with v hv'
  exact (ite_eq_right ha.not_gt).trans (ite_eq_right hv'.not_gt).symm

end Section

variable [IsManifold 𝓘(ℂ, E) ω X] [FiniteDimensional ℂ E]

open Classical in
theorem Point.indicator (p : Point E π m) (hm : 0 < m)
    (hπ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π) :
    ∃ t : Section E π m, ∀ q : Point E π m, q.x = p.x →
      ∀ᶠ y in 𝓝 q, t.Defined y ∧ y.value t = if q = p then 1 else 0 := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let A := {q : Point E π m | q.x = p.x ∧ q ≠ p}
  have hA : A.Finite := (finite_range fun ζ : rootsOfUnity m ℂ =>
    Rotation.pointMap ζ p).subset fun q hq => Rotation.transitive hm hπ hq.1
  obtain ⟨s, hs, he, hn⟩ := p.separate hA (fun h => h.2 rfl) (fun _ h => h.1)
  have h0 : (0 : ℂ) ∉ (fun q => q.value s) '' A := by
    rintro ⟨q, hq, hz⟩
    exact hn q hq hz
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp
    ((hA.image (fun q => q.value s)).isClosed.isOpen_compl.mem_nhds h0)
  let r := δ / 2
  have hlt : ‖p.value s‖ < r := by rw [he, norm_zero]; exact half_pos hδ
  have hgt (q) (hq : q ∈ A) : r < ‖q.value s‖ := by
    refine (half_lt_self hδ).trans_le (le_of_not_gt fun h => ?_)
    exact hδ' (mem_ball_zero_iff.mpr h) (mem_image_of_mem _ hq)
  have hne (q : Point E π m) (hq : q.x = p.x) : ‖q.value s‖ ≠ r := by
    by_cases e : q = p
    · exact e.symm ▸ hlt.ne
    exact (hgt _ ⟨hq, e⟩).ne'
  obtain ⟨U, hu, ho, hp⟩ := eventually_nhds_iff.mp
    ((s.isOpen.eventually_mem hs).and (s.avoid p.central hs hne))
  obtain ⟨t, hdom, ht⟩ := s.cut ho (fun _ h => (hu _ h).1) (fun _ h => (hu _ h).2)
  refine ⟨t, fun q hq => ?_⟩
  have hq' : t.Defined q := by rw [Section.Defined, hq, hdom]; exact hp
  have aux : ∀ᶠ y in 𝓝 q, (y.x, (0 : ℂ)) ∈ U :=
    (t.isOpen_defined.eventually_mem hq').mono fun _ h => hdom ▸ h
  by_cases e : q = p
  · subst q
    have hu' := isOpen_evaluation s (isOpen_lt continuous_norm (continuous_const (y := r)))
    filter_upwards [aux, hu'.eventually_mem ⟨hs, hlt⟩] with y hy hy'
    exact ⟨by rw [Section.Defined, hdom]; exact hy,
      (ht y hy (ne_of_lt hy'.2)).trans (by rw [ite_eq_left hy'.2, ite_eq_left rfl])⟩
  have hu' := isOpen_evaluation s (isOpen_lt (continuous_const (y := r)) continuous_norm)
  filter_upwards [aux, hu'.eventually_mem ⟨hs.of_eq hq.symm, hgt q ⟨hq, e⟩⟩] with y hy hy'
  have h' : r < ‖y.value s‖ := hy'.2
  exact ⟨by rw [Section.Defined, hdom]; exact hy,
    (ht y hy h'.ne').trans (by rw [ite_eq_right h'.not_gt, ite_eq_right e])⟩

end SmallEigenvalues.Central
