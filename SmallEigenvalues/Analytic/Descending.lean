module

public import SmallEigenvalues.Analytic.Hyperplane
import UniformSkoda.Reduction.Principal
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Tactic

/-!
# Descending chains of analytic sets stabilize locally

When the first nontrivial germ appears, monomialize one of its local
equations on an open ball. The pullback of that term lies in the union
of the coordinate hyperplanes. Apply induction on dimension there and
use properness to obtain one index on a neighbourhood downstairs.
-/

public section

open Set Filter Metric Manifold TopologicalSpace IsManifold
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Analytic

theorem stableNear_proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] {p : Y → X} (hp : IsProperMap p) (hs : Function.Surjective p)
    {u : ℕ → Set X} (h : ∀ y, StableNear (fun i => p ⁻¹' u i) y) (x : X) :
    StableNear u x := by
  obtain ⟨K, hK, hx, _⟩ := exists_compact_subset isOpen_univ (mem_univ x)
  have hv := StableOn.compact (hp.isCompact_preimage hK) (fun y _ => h y)
  exact ⟨K, mem_interior_iff_mem_nhds.mp hx, hv.image.mono
    (by rw [Set.image_preimage_eq _ hs])⟩

theorem stabilization_zero : Stabilization 0 := by
  intro u _ x hu _ _
  by_cases h : ∀ i, x ∈ u i
  · exact ⟨_, univ_mem, 0, fun i _ j _ y _ => by
      rw [Subsingleton.elim y x]; exact iff_of_true (h i) (h j)⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact stableNear_zero hu (k := i) (Filter.Eventually.of_forall fun y =>
    show y ∉ u i by rwa [Subsingleton.elim y x])

variable {d : ℕ} {f : Plane d → ℂ} {V : Opens (Plane d)} {x : Plane d}

private theorem dense_nonzero (hc : IsPreconnected (V : Set (Plane d))) (hx : x ∈ V)
    (ha : AnalyticOnNhd ℂ f V) (hn : ¬∀ᶠ y in 𝓝 x, f y = 0) :
    Dense {z : V | f z ≠ 0} := by
  rw [dense_iff_inter_open]
  intro W hw hne
  by_contra h
  obtain ⟨y, hy⟩ := hne
  have ho := V.isOpen.isOpenMap_subtypeVal _ hw
  have he : f =ᶠ[𝓝 y.val] 0 := by
    filter_upwards [ho.mem_nhds (mem_image_of_mem _ hy)] with z hz
    obtain ⟨z, hz, rfl⟩ := hz
    by_contra h'
    exact h ⟨z, hz, h'⟩
  have hh := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc y.property he
  exact hn (eventually_of_mem (V.isOpen.mem_nhds hx) fun _ h => hh h)

variable {n : ℕ} {u : ℕ → Set (Plane (n+1))} {U : Set (Plane (n+1))}

private theorem stableNear_resolve (ih : Stabilization n) (hu : Antitone u)
    {V : Opens (Plane (n+1))} (he : ∀ j, ∀ z ∈ V, Equations (u j) z)
    {f : Plane (n+1) → ℂ} (ha : AnalyticOnNhd ℂ f V)
    (hd : Dense {z : V | f z ≠ 0}) {k : ℕ} (hk : ∀ z ∈ V, z ∈ u k → f z = 0)
    (x : V) : StableNear (fun j => Subtype.val ⁻¹' u j) x := by
  let M : AnalyticManifold.{0} ℂ (Plane (n+1)) := { carrier := V }
  let t : M → ℂ := fun z : V => f z.val
  have ht : ContMDiff 𝓘(ℂ, Plane (n+1)) 𝓘(ℂ) ω t :=
    fun z => contMDiffAt_subtype_iff.mpr (ha z.val z.property).contDiffAt.contMDiffAt
  obtain ⟨Y, p, hp, hs, _, hchart⟩ := UniformSkoda.Reduction.exists_proper_monomialization
    (M := M) (ContinuousLinearEquiv.refl ℂ _) ht hd
  let : LocallyCompactSpace M := V.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  refine stableNear_proper (u := fun i => Subtype.val ⁻¹' u i) hp hs (fun y => ?_) x
  obtain ⟨c, hc, hy, β, v, hv, hv0, hform⟩ := hchart y
  apply stableNear_chart hy
  let q : Plane (n+1) → Plane (n+1) := fun z => (p (c.symm z)).val
  have hq (z) (hz : z ∈ c.target) : AnalyticAt ℂ q z :=
    ((contMDiff_subtypeVal (U := V) (I := 𝓘(ℂ, Plane (n+1))) (n := ω)).contMDiffAt.comp z
      (p.contMDiff.contMDiffAt.comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc hz))).contDiffAt.analyticAt
  have hi : Antitone (fun j => q ⁻¹' u j) := fun _ _ h => preimage_mono (hu h)
  refine stable_hyperplanes ih hi (c.open_target.mem_nhds (c.map_source hy))
    (fun j z hz => (he j (q z) (p (c.symm z)).property).preimage (g := q) (hq _ hz)) (k := k) ?_
  have hl : Tendsto c.symm (𝓝 (c y)) (𝓝 y) := by
    simpa only [c.left_inv hy] using (c.continuousAt_symm (c.map_source hy)).tendsto
  filter_upwards [c.open_target.eventually_mem (c.map_source hy), hl.eventually hform,
    hl.eventually (hv.continuousAt.eventually_ne hv0)] with z hz hf hv' hzk
  have hf' : t (p (c.symm z)) = 0 := hk _ (p (c.symm z)).property hzk
  rw [hf, c.right_inv hz] at hf'
  by_contra! h
  exact (mul_ne_zero hv' (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i))) hf'

theorem stabilization_succ (ih : Stabilization n) : Stabilization (n+1) := by
  intro u U x hu hx he
  by_cases h : ∀ i, u i ∈ 𝓝 x
  · exact stableNear_full hx he h
  obtain ⟨k, hk⟩ := not_forall.mp h
  obtain ⟨f, ha, hn, hf⟩ := (he k x (mem_of_mem_nhds hx)).proper hk
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    ((eventually_mem_set.mpr hx).and (ha.eventually_analyticAt.and hf))
  let V : Opens (Plane (n+1)) := ⟨ball x r, isOpen_ball⟩
  have hx' : x ∈ V := mem_ball_self hr
  have ha' : AnalyticOnNhd ℂ f V := fun _ hy => (hs hy).2.1
  obtain ⟨W, hw, hW⟩ := stableNear_resolve ih hu (V := V)
    (fun j z hz => he j z (hs hz).1) ha' (dense_nonzero isPreconnected_ball hx' ha' hn)
    (k := k) (fun _ hy => (hs hy).2.2) ⟨x, hx'⟩
  refine ⟨Subtype.val '' W, ?_, hW.image⟩
  exact mem_of_superset ((V.isOpen.isOpenMap_subtypeVal _ isOpen_interior).mem_nhds
    (mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hw))) (image_mono interior_subset)

theorem stabilization (d : ℕ) : Stabilization d := by
  induction d with
  | zero => exact stabilization_zero
  | succ _ ih => exact stabilization_succ ih

/-- Arbitrary complex vector space with specified finite coordinates. -/
theorem stableNear_of_equations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E ≃L[ℂ] Plane d) {u : ℕ → Set E} {U : Set E} {x : E}
    (hu : Antitone u) (hx : U ∈ 𝓝 x) (he : ∀ i, ∀ z ∈ U, Equations (u i) z) :
    StableNear u x := by
  have ht : L.symm ⁻¹' U ∈ 𝓝 (L x) := L.symm.continuousAt.preimage_mem_nhds (by simpa using hx)
  have hl : Antitone (fun i => L.symm ⁻¹' u i) := fun _ _ h => preimage_mono (hu h)
  have hs := stabilization d hl ht fun i z hz => (he i _ hz).preimage (L.symm.analyticAt _)
  exact stableNear_chart (c := L.toHomeomorph.toOpenPartialHomeomorph) trivial hs

end SmallEigenvalues.Analytic
