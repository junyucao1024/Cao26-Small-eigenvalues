module

public import SmallEigenvalues.Upper.Flow.System

/-!
# Uniqueness across adapted charts

An orbit is stored with a little extra time at each endpoint. At a
common point, the coordinate transition carries the first solution to
a solution of the second equation. Local uniqueness then makes the
coincidence set both open and closed in the time interval.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {h : S.KahlerPotentials} {P R : S.Polydisc} {ξ : ℂ} {T : ℝ}

@[expose] def Orbit (h : S.KahlerPotentials) (ξ : ℂ) (T : ℝ)
    (P : S.Polydisc) (γ : ℝ → Ambient P.p P.q) : Prop :=
  ∀ u ∈ Icc 0 T, ∀ᶠ v in 𝓝 u, γ v ∈ ball 0 1 ∧ base P.a (γ v) ≠ 0 ∧
    HasDerivAt γ (horizontal h P ξ (γ v)) v

namespace Orbit

variable {γ : ℝ → Ambient P.p P.q} {η : ℝ → Ambient R.p R.q} {u : ℝ}

theorem continuous (hg : Orbit h ξ T P γ) (hu : u ∈ Icc 0 T) :
    ContinuousAt γ u := (hg u hu).self_of_nhds.2.2.continuousAt

theorem in_chart (hg : Orbit h ξ T P γ) (hu : u ∈ Icc 0 T) :
    γ u ∈ ball 0 1 := (hg u hu).self_of_nhds.1

theorem continuous_map (hg : Orbit h ξ T P γ) (hu : u ∈ Icc 0 T) :
    ContinuousAt (P.map ∘ γ) u :=
  (P.map.continuousAt (P.source (ball_subset_closedBall (hg.in_chart hu)))).comp (hg.continuous hu)

/-- Changing chart preserves the real ODE, including the complex direction. -/
theorem transport (hg : Orbit h ξ T P γ) (hu : u ∈ Icc 0 T)
    {w : Ambient R.p R.q} (hw : w ∈ ball 0 1) (he : R.map w = P.map (γ u)) :
    let f := (R.map.symm ∘ P.map) ∘ γ
    ∀ᶠ v in 𝓝 u, R.map (f v) = P.map (γ v) ∧
      HasDerivAt f (horizontal h R ξ (f v)) v := by
  let L := R.map.symm ∘ P.map
  have hz := hg.in_chart hu
  have ht : Tendsto (L ∘ γ) (𝓝 u) (𝓝 w) :=
    (Family.Polydisc.transition_tendsto hz hw he.symm).comp (hg.continuous hu)
  filter_upwards [hg u hu, ht.eventually (isOpen_ball.eventually_mem hw),
    (hg.continuous hu).eventually (Family.Polydisc.transition_inverse hz hw he.symm)]
    with v hv hv' he'
  refine ⟨he', ?_⟩
  have hd : DifferentiableAt ℂ L (γ v) :=
    (Family.Polydisc.analyticAt_transition hv.1 hv' he'.symm).differentiableAt
  have hf := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v hv.2.2
  rw [← horizontal_change h P ξ R hv.1 hv' he']
  exact hf

theorem local_unique (hg : Orbit h ξ T P γ) (hk : Orbit h ξ T R η)
    (hu : u ∈ Icc 0 T) (he : P.map (γ u) = R.map (η u)) :
    P.map ∘ γ =ᶠ[𝓝 u] R.map ∘ η := by
  let f := (R.map.symm ∘ P.map) ∘ γ
  have hw := hk.in_chart hu
  have ht := hg.transport hu hw he.symm
  have hef : f u = η u := P.transition_eq R (hg.in_chart hu) hw he.symm
  have hc : ContDiffAt ℝ 1 (horizontal h R ξ) (η u) :=
    (smooth_horizontal h R ξ hw (hk u hu).self_of_nhds.2.1).of_le (by simp)
  exact path_germ (φ := P.map ∘ γ) ht ((hk u hu).mono fun _ hv => hv.2.2) hef hc

theorem unique (hg : Orbit h ξ T P γ) (hk : Orbit h ξ T R η)
    (hu : u ∈ Icc 0 T) (he : P.map (γ u) = R.map (η u)) :
    EqOn (P.map ∘ γ) (R.map ∘ η) (Icc 0 T) := by
  exact path_unique (fun _ => hg.continuous_map) (fun _ => hk.continuous_map)
    (fun _ => hg.local_unique hk) hu he

end Orbit

/-- The part of the flow represented in a single adapted chart. The chart
may be different for each initial point. -/
@[expose] def Flows (h : S.KahlerPotentials) (ξ : ℂ) (T : ℝ) (x y : X) : Prop :=
  0 ≤ T ∧ ∃ (P : S.Polydisc) (γ : ℝ → Ambient P.p P.q),
    Orbit h ξ T P γ ∧ P.map (γ 0) = x ∧ P.map (γ T) = y

variable {x x' y y' : X}

theorem Flows.deterministic (hf : Flows h ξ T x y) (hf' : Flows h ξ T x y') : y = y' := by
  obtain ⟨ht, P, γ, hg, hx, rfl⟩ := hf
  obtain ⟨_, R, η, hk, hx', rfl⟩ := hf'
  exact hg.unique hk (left_mem_Icc.mpr ht) (hx.trans hx'.symm) (right_mem_Icc.mpr ht)

theorem Flows.injective (hf : Flows h ξ T x y) (hf' : Flows h ξ T x' y) : x = x' := by
  obtain ⟨ht, P, γ, hg, rfl, hy⟩ := hf
  obtain ⟨_, R, η, hk, rfl, hy'⟩ := hf'
  exact hg.unique hk (right_mem_Icc.mpr ht) (hy.trans hy'.symm) (left_mem_Icc.mpr ht)

end SmallEigenvalues.Upper.Flow
