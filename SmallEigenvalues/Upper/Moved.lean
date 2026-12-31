module

public import SmallEigenvalues.Upper.Central.Partition
public import SmallEigenvalues.Upper.Flow.Push
public import SmallEigenvalues.Fibre.Restriction

/-!
# Transported test functions on the smooth fibres

A fixed compact subset of each chart contains the support at the
chosen scale. Its image by the horizontal time map is compact. Off
the union of these images the transported function vanishes locally.
-/

public section
noncomputable section

open Set Filter Metric Function UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Upper

open Fibre Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d n : ℕ} {i j : I} {s : ℂ} {ε K : ℝ}

namespace Sheet

variable {S : Family E X I d} {h : S.KahlerPotentials} (D : Sheet S i)

@[expose] def moved (h : S.KahlerPotentials) (ε : ℝ) (s : ℂ) : Set X :=
  {y | ∃ z ∈ D.central ε, Flows h (direction s) ‖s‖ (D.P.map z) y}

theorem moved_fibre : D.moved h ε s ⊆ S.fibre s := by
  rintro y ⟨z, hz, hf⟩
  exact hf.fibre.mpr (S.vertical _ (D.central_mem hz))

theorem moved_eq (F : Motion h D.P ε s K) :
    D.moved h ε s = (D.P.map ∘ F.send) '' D.central ε := by
  ext y
  constructor
  · rintro ⟨z, hz, hf⟩
    exact ⟨z, hz, (F.sends hz.1).deterministic hf⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, F.sends hz.1⟩

theorem moved_compact (F : Motion h D.P ε s K) : IsCompact (D.moved h ε s) := by
  rw [D.moved_eq F]
  exact (D.central_compact ε).image_of_continuousOn
    (D.P.map.continuousOn.comp F.smooth_send.continuous.continuousOn
      (fun _ hz => D.P.source (ball_subset_closedBall (F.send_mem hz.1))))

theorem moved_disjoint {Q : Sheet S j} (hε : 0 < ε) (hij : i ≠ j) :
    Disjoint (D.moved h ε s) (Q.moved h ε s) := by
  rw [Set.disjoint_left]
  rintro y ⟨z, hz, hf⟩ ⟨w, hw, hg⟩
  have he := hf.injective hg
  exact hij (D.central_label hε hz (he.symm ▸ Q.central_mem hw)).symm

end Sheet

namespace Cover

variable {S : Family E X I d} (A : Cover S i) {h : S.KahlerPotentials}

/-- The pushforward on the fibre, extended by zero. -/
@[expose] def trial (h : S.KahlerPotentials) (ε : ℝ) (s : ℂ) (x : S.fibre s) : ℝ :=
  push h s (A.test ε) x.val

@[expose] def swept (h : S.KahlerPotentials) (ε : ℝ) (s : ℂ) : Set X :=
  ⋃ D ∈ A.charts, D.moved h ε s

theorem trial_support (hε : 0 < ε) {x : S.fibre s} (hx : x ∈ support (A.trial h ε s)) :
    x.val ∈ A.swept h ε s := by
  obtain ⟨y, hy, hf, ht⟩ := push_support (h := h) (f := A.test ε) x.property hx
  obtain ⟨D, hd, z, hz, rfl⟩ := A.support_central hε hy ht
  exact mem_iUnion₂.mpr ⟨D, hd, z, hz, hf⟩

theorem trial_disjoint (B : Cover S j) (hε : 0 < ε) (hij : i ≠ j) :
    Disjoint (support (A.trial h ε s)) (support (B.trial h ε s)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨D, _, hD⟩ := mem_iUnion₂.mp (A.trial_support hε hx)
  obtain ⟨Q, _, hQ⟩ := mem_iUnion₂.mp (B.trial_support hε hy)
  exact Set.disjoint_left.mp (D.moved_disjoint (Q := Q) hε hij) hD hQ

/-- The finitely many chartwise existence times can be chosen simultaneously. -/
@[expose] def Ready (h : S.KahlerPotentials) (ε : ℝ) (s : ℂ) : Prop :=
  ∀ D ∈ A.charts, ∃ K, Nonempty (Motion h D.P ε s K)

theorem swept_compact (hr : A.Ready h ε s) : IsCompact (A.swept h ε s) := by
  apply A.charts.finite_toSet.isCompact_biUnion
  intro D hd
  obtain ⟨_, ⟨F⟩⟩ := hr D hd
  exact D.moved_compact F

theorem trial_zero (hr : A.Ready h ε s) (hε : 0 < ε) {x : S.fibre s}
    (hx : x.val ∉ A.swept h ε s) : A.trial h ε s =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_subtypeVal.tendsto x).eventually
    ((A.swept_compact hr).isClosed.isOpen_compl.eventually_mem hx)] with y hy
  exact not_ne_iff.mp (fun hn => hy (A.trial_support hε hn))

section NearbyFibre

variable {S : Family E X I (n + 1)} (A : Cover S i) {h : S.KahlerPotentials}

theorem eventually_ready (hn : 0 < n) (h : S.KahlerPotentials) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), A.Ready h (radius n s) s := by
  apply (eventually_all_finset A.charts).mpr
  intro D _
  have hp : D.P.p ≤ n := by have he := D.P.dim; omega
  obtain ⟨K, _, hK⟩ := eventually_motion h D.P hn hp
  exact hK.mono fun _ ht => ⟨K, ht⟩

theorem trial_smooth [Nearby S s] (hr : A.Ready h ε s) (hε : 0 < ε) (h₁ : ε < 1) :
    Smooth n (A.trial h ε s) := by
  intro x
  by_cases hx : x.val ∈ A.swept h ε s
  · obtain ⟨D, hd, hm⟩ := mem_iUnion₂.mp hx
    obtain ⟨_, ⟨F⟩⟩ := hr D hd
    rw [D.moved_eq F] at hm
    obtain ⟨z, hz, he⟩ := hm
    exact smooth_pull_at (P := D.P) (f := push h s (A.test ε)) (F.send_mem hz.1) he
      (F.push_smooth hz.1 (A.test_smooth hε h₁ (region_mem hz.1) (D.central_mem hz)))
  exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (A.trial_zero hr hε hx)

end NearbyFibre

end Cover
end SmallEigenvalues.Upper
