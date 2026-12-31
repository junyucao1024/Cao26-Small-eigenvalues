module

public import SmallEigenvalues.Transport.Horizontal
public import SmallEigenvalues.Upper.Flow.Motion

/-!
# Projected orbits on the quotient model

If two orbits meet downstairs, a lift between their charts is chosen
through those precise representatives. Local ODE uniqueness in the
target chart and Hausdorffness then give uniqueness in both directions
on the whole closed time interval.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

open Upper.Flow

namespace Atlas

variable {A : Atlas M} {ξ t : ℂ} {T u : ℝ} {x x' y y' : Y}

@[expose] def Orbit (A : Atlas M) (ξ : ℂ) (T : ℝ) (c : Chart Y)
    (γ : ℝ → Ambient c.p c.q) : Prop :=
  c ∈ M.atlas ∧ ∀ u ∈ Icc 0 T, ∀ᶠ v in 𝓝 u,
    γ v ∈ ball 0 1 ∧ A.denom c (γ v) ≠ 0 ∧ HasDerivAt γ (A.horizontal c ξ (γ v)) v

namespace Orbit

variable {γ : ℝ → Ambient c.p c.q} {η : ℝ → Ambient d.p d.q}

theorem continuous (hg : A.Orbit ξ T c γ) (hu : u ∈ Icc 0 T) :
    ContinuousAt γ u := (hg.2 u hu).self_of_nhds.2.2.continuousAt

theorem in_chart (hg : A.Orbit ξ T c γ) (hu : u ∈ Icc 0 T) :
    γ u ∈ ball 0 1 := (hg.2 u hu).self_of_nhds.1

theorem continuous_map (hg : A.Orbit ξ T c γ) (hu : u ∈ Icc 0 T) :
    ContinuousAt (c.map ∘ γ) u :=
  (c.continuous.continuousAt (isOpen_ball.mem_nhds (hg.in_chart hu))).comp (hg.continuous hu)

theorem transport (hg : A.Orbit ξ T c γ) (hu : u ∈ Icc 0 T) (hd : d ∈ M.atlas)
    {w : Ambient d.p d.q} {F : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}
    (hf : IsTransition c d (γ u) w F) :
    ∀ᶠ v in 𝓝 u, d.map ((F ∘ γ) v) = c.map (γ v) ∧
      HasDerivAt (F ∘ γ) (A.horizontal d ξ ((F ∘ γ) v)) v := by
  filter_upwards [hg.2 u hu, (hg.continuous hu).eventually
    (F.open_source.eventually_mem hf.source)] with v hv hv'
  refine ⟨(hf.commutes _ hv').symm, ?_⟩
  have hh := (((hf.analytic _ hv').differentiableAt.hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt v hv.2.2)
  simp only [Function.comp_apply, ← A.horizontal_change hg.1 hd (transition_at hf hv')]
  exact hh

variable [T2Space Y]

theorem local_unique (hg : A.Orbit ξ T c γ) (hk : A.Orbit ξ T d η)
    (hu : u ∈ Icc 0 T) (he : c.map (γ u) = d.map (η u)) :
    c.map ∘ γ =ᶠ[𝓝 u] d.map ∘ η := by
  obtain ⟨F, _, hf, _⟩ := A.quotient.transition c hg.1 d hk.1
    ⟨γ u, hg.in_chart hu⟩ ⟨η u, hk.in_chart hu⟩ he
  have hc := A.smooth_horizontal hk.1 ξ (hk.in_chart hu) (hk.2 u hu).self_of_nhds.2.1
  exact path_germ (φ := c.map ∘ γ) (hg.transport hu hk.1 hf)
    ((hk.2 u hu).mono fun _ h => h.2.2) hf.center (hc.of_le (by simp))

theorem unique (hg : A.Orbit ξ T c γ) (hk : A.Orbit ξ T d η)
    (hu : u ∈ Icc 0 T) (he : c.map (γ u) = d.map (η u)) :
    EqOn (c.map ∘ γ) (d.map ∘ η) (Icc 0 T) :=
  path_unique (fun _ => hg.continuous_map) (fun _ => hk.continuous_map)
    (fun _ => hg.local_unique hk) hu he

end Orbit

@[expose] def Flows (A : Atlas M) (ξ : ℂ) (T : ℝ) (x y : Y) : Prop :=
  0 ≤ T ∧ ∃ (c : Chart Y) (γ : ℝ → Ambient c.p c.q),
    A.Orbit ξ T c γ ∧ c.map (γ 0) = x ∧ c.map (γ T) = y

theorem Flows.deterministic [T2Space Y] (hf : A.Flows ξ T x y) (hf' : A.Flows ξ T x y') :
    y = y' := by
  obtain ⟨ht, c, γ, hg, hx, rfl⟩ := hf
  obtain ⟨_, d, η, hk, hx', rfl⟩ := hf'
  exact hg.unique hk (left_mem_Icc.mpr ht) (hx.trans hx'.symm) (right_mem_Icc.mpr ht)

theorem Flows.injective [T2Space Y] (hf : A.Flows ξ T x y) (hf' : A.Flows ξ T x' y) :
    x = x' := by
  obtain ⟨ht, c, γ, hg, rfl, hy⟩ := hf
  obtain ⟨_, d, η, hk, rfl, hy'⟩ := hf'
  exact hg.unique hk (right_mem_Icc.mpr ht) (hy.trans hy'.symm) (left_mem_Icc.mpr ht)

theorem Flows.project (hf : A.Flows ξ T x y) : M.π y = M.π x + T • ξ := by
  obtain ⟨ht, c, γ, hg, rfl, rfl⟩ := hf
  rw [M.equation c hg.1 _ (hg.in_chart (right_mem_Icc.mpr ht)),
    M.equation c hg.1 _ (hg.in_chart (left_mem_Icc.mpr ht))]
  exact path_project (a := c.a) (γ := γ) (V := A.horizontal c ξ) ht fun u hu =>
    let he := (hg.2 u hu).self_of_nhds
    ⟨he.2.2, A.projects ξ he.2.1⟩

theorem Flows.fibre (hf : A.Flows (direction t) ‖t‖ x y) :
    M.π y = t ↔ M.π x = 0 := by
  rw [hf.project, direction_time, add_eq_right]

theorem Flows.reverse (hf : A.Flows ξ T x y) : A.Flows (-ξ) T y x := by
  obtain ⟨ht, c, γ, hg, rfl, rfl⟩ := hf
  let r := fun u : ℝ => T - u
  refine ⟨ht, c, γ ∘ r, ⟨hg.1, ?_⟩, by simp [r], by simp [r]⟩
  intro u hu
  have hr : r u ∈ Icc 0 T := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have hc : Continuous r := by unfold r; fun_prop
  filter_upwards [(hc.tendsto u).eventually (hg.2 _ hr)] with v hv
  refine ⟨hv.1, hv.2.1, ?_⟩
  have hd : HasDerivAt r (-1) v := (hasDerivAt_id' v).const_sub T
  simpa [Atlas.horizontal, Upper.Flow.normalize, neg_div] using hv.2.2.scomp v hd

theorem Flows.reverse_direction (hf : A.Flows (direction (-t)) ‖-t‖ x y) :
    A.Flows (direction t) ‖t‖ y x := by
  simpa [direction] using hf.reverse

end Atlas
end SmallEigenvalues.Transport
