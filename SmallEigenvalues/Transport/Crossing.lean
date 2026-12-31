module

public import SmallEigenvalues.Transport.Cutoff
public import UniformSkoda.Orbifold.Hyperplane

/-!
# Distinguishing a marked branch through a lifted transition

At a crossing a local analytic choice identifies a target coordinate
vanishing along the marked face. The inverse transition carries any
other vanishing coordinate to a different source branch. The argument
only uses germs, so it applies to self-intersections as well.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

open Upper Upper.Flow UniformSkoda.TestFunction

variable {A : Atlas M}

open scoped Classical

variable {ε : ℝ} {x : Y}

variable {z : Ambient c.p c.q} {w : Ambient d.p d.q}
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}
    {i : Option (Fin c.p)} {j l : Option (Fin d.p)}

theorem vanishing_branch (hc : c ∈ M.atlas) (hd : d ∈ M.atlas)
    (ht : IsTransition c d z w T) (hz : z.1 i = 0) :
    ∃ (j : Option (Fin d.p)) (u : Ambient c.p c.q → ℂ), AnalyticAt ℂ u z ∧
      ∀ᶠ v in 𝓝 z, (T v).1 j = v.1 i * u v := by
  apply exists_coord_of_hyperplane hz ht.isLift.analytic
  filter_upwards [ht.isLift.maps] with v hv
  intro he
  apply Atlas.exists_zero hd hv.2.1
  rw [← hv.2.2, M.equation c hc v hv.1, Finset.prod_eq_zero (Finset.mem_univ _) he, mul_zero]

theorem distinct_hyperplanes (hl : w.1 l = 0) (hj : w.1 j = 0)
    (h : ∀ᶠ v in 𝓝 w, v.1 j = 0 → v.1 l = 0) : j = l := by
  by_contra hne
  let f : ℂ → Ambient d.p d.q := fun a => (Function.update w.1 l a, w.2)
  have hf : Continuous f := by
    refine Continuous.prodMk (continuous_pi fun k => ?_) continuous_const
    by_cases hk : k = l <;> simp [hk] <;> fun_prop
  have he : f 0 = w := cut_self hl
  have ht : Tendsto f (𝓝[≠] 0) (𝓝 w) :=
    he ▸ (hf.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ)).tendsto
  have hn : ∀ᶠ a in 𝓝[≠] (0 : ℂ), a ≠ 0 := self_mem_nhdsWithin
  obtain ⟨a, ha, hv⟩ := (hn.and (ht.eventually h)).exists
  have h0 : (f a).1 j = 0 := by simp [f, hne, hj]
  exact ha (show a = 0 by simpa [f] using hv h0)

theorem target_branch (hc : c ∈ M.atlas) (hd : d ∈ M.atlas)
    (ht : IsTransition c d z w T) (hz : z.1 i = 0) :
    ∃ l : Option (Fin d.p),
      (∀ᶠ v in 𝓝 z, v.1 i = 0 → (T v).1 l = 0) ∧
      ∀ j ≠ l, w.1 j = 0 → ∃ (k : Option (Fin c.p)) (u : Ambient d.p d.q → ℂ),
        k ≠ i ∧ AnalyticAt ℂ u w ∧ ∀ᶠ v in 𝓝 z, v.1 k = (T v).1 j * u (T v) := by
  obtain ⟨l, _, _, he⟩ := vanishing_branch hc hd ht hz
  have hf : ∀ᶠ v in 𝓝 z, v.1 i = 0 → (T v).1 l = 0 :=
    he.mono fun _ hv h => by rw [hv, h, zero_mul]
  refine ⟨l, hf, fun j hj hw => ?_⟩
  have hs := transition_symm ht
  obtain ⟨k, u, hu, he'⟩ := vanishing_branch hd hc hs hw
  refine ⟨k, u, ?_, hu, ?_⟩
  · rintro rfl
    have hl : w.1 l = 0 := ht.center ▸ hf.self_of_nhds hz
    apply hj
    apply distinct_hyperplanes hl hw
    filter_upwards [hs.isLift.tendsto.eventually hf, he',
      T.open_target.eventually_mem hs.source] with v hv hv' hst
    intro h
    have ha := hv (by rw [hv', h, zero_mul])
    rwa [T.right_inv hst] at ha
  filter_upwards [ht.isLift.tendsto.eventually he', T.open_source.eventually_mem ht.source]
    with v hv hv'
  rwa [T.left_inv hv'] at hv

end SmallEigenvalues.Transport
