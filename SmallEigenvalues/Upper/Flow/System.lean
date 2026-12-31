module

public import SmallEigenvalues.Upper.Flow.Bounds
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local calculus for the horizontal flow

These are the common hypotheses used in an ordinary crossing chart
and on the smooth uniformizing cover of a quotient chart. The active
locus can be smaller than the regular locus away from the compact
part of the chart.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Flow

variable {p q : ℕ} {ξ : ℂ} {T u : ℝ}

/-- Quantitative data in coordinates where the chosen face is first. -/
structure LiftField (p q : ℕ) where
  a : ℂ
  a_ne : a ≠ 0
  active : Set (Ambient p q)
  isOpen : IsOpen active
  contains : ∀ z ∈ closedBall 0 (7/8), base a z ≠ 0 → z ∈ active
  v : ℂ → Ambient p q → Ambient p q
  smooth : ∀ ξ, ContDiffOn ℝ ∞ (v ξ) active
  bounds : ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ δ : ℝ, 0 < δ →
    ∀ z ∈ closedBall 0 (7/8), δ ≤ ‖base a z‖ →
    ‖v ξ z‖ ≤ C / δ ∧ ∀ w ∈ closedBall 0 (7/8), δ ≤ ‖base a w‖ →
      ‖v ξ z - v ξ w‖ ≤ C / δ ^ 2 * ‖z - w‖

/-- Coordinate data on a smooth crossing chart. -/
@[expose] def ordinary {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (h : S.KahlerPotentials) (P : S.Polydisc) : LiftField P.p P.q where
  a := P.a
  a_ne := P.a_ne
  active := ball 0 1 ∩ {z | base P.a z ≠ 0}
  isOpen := isOpen_ball.inter (isOpen_ne_fun (smooth_base P.a).continuous continuous_const)
  contains _ hz hn := ⟨closedBall_subset_ball (by norm_num) hz, hn⟩
  v := horizontal h P
  smooth ξ _ hz := (smooth_horizontal h P ξ hz.1 hz.2).contDiffWithinAt
  bounds := horizontal_bounds h P

/-- An orbit germ is specified even at the ends of the closed time interval. -/
@[expose] def LiftField.Path (L : LiftField p q) (ξ : ℂ) (T : ℝ)
    (γ : ℝ → Ambient p q) : Prop :=
  ∀ u ∈ Icc 0 T, ∀ᶠ v in 𝓝 u, γ v ∈ L.active ∧ HasDerivAt γ (L.v ξ (γ v)) v

theorem path_project {a : ℂ} {γ : ℝ → Ambient p q} {V : Ambient p q → Ambient p q}
    (ht : 0 ≤ T) (hg : ∀ u ∈ Icc 0 T, HasDerivAt γ (V (γ u)) u ∧
      fderiv ℝ (productMap a) (γ u) (V (γ u)) = ξ) :
    productMap a (γ T) = productMap a (γ 0) + T • ξ := by
  let f := fun u => productMap a (γ u) - u • ξ
  have hd (u) (hu : u ∈ Icc 0 T) : HasDerivAt f 0 u := by
    obtain ⟨hv, hp⟩ := hg u hu
    have he := ((((smooth_product a).restrict_scalars ℝ).differentiable
      (by simp) (γ u)).hasFDerivAt.comp_hasDerivAt u hv).sub
      ((hasDerivAt_id' u).smul_const ξ)
    rw [hp, one_smul, sub_self] at he
    exact he
  have he := constant_of_has_deriv_right_zero
    (f := f) (a := 0) (b := T) (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) T (right_mem_Icc.mpr ht)
  simpa [f, sub_eq_iff_eq_add] using he

/-- ODE uniqueness applied after lifting one projected curve into the
coordinate system of the other. -/
theorem path_germ {Y V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : ℝ → Y} {π : V → Y} {f η : ℝ → V} {v : V → V}
    (ht : ∀ᶠ w in 𝓝 u, π (f w) = φ w ∧ HasDerivAt f (v (f w)) w)
    (hk : ∀ᶠ w in 𝓝 u, HasDerivAt η (v (η w)) w)
    (hef : f u = η u) (hc : ContDiffAt ℝ 1 v (η u)) :
    φ =ᶠ[𝓝 u] π ∘ η := by
  obtain ⟨K, U, hU, hl⟩ := hc.exists_lipschitzOnWith
  have hf : ∀ᶠ w in 𝓝 u, f w ∈ U := ht.self_of_nhds.2.continuousAt.eventually
    (show U ∈ 𝓝 (f u) by rwa [hef])
  have hfg : f =ᶠ[𝓝 u] η := by
    apply ODE_solution_unique_of_eventually (v := fun _ => v)
      (s := fun _ => U) (K := K) (.of_forall fun _ => hl) _ _ hef
    · exact (ht.and hf).mono fun _ hw => ⟨hw.1.2, hw.2⟩
    · exact hk.and (hk.self_of_nhds.continuousAt.eventually hU)
  filter_upwards [ht, hfg] with w hw hw'
  exact hw.1.symm.trans (congrArg π hw')

theorem path_unique {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f g : ℝ → Y} (hf : ∀ t ∈ Icc 0 T, ContinuousAt f t)
    (hg : ∀ t ∈ Icc 0 T, ContinuousAt g t)
    (h : ∀ t ∈ Icc 0 T, f t = g t → f =ᶠ[𝓝 t] g)
    (hu : u ∈ Icc 0 T) (he : f u = g u) : EqOn f g (Icc 0 T) := by
  let J := Icc 0 T
  let A := {v : J | f v = g v}
  have hc : IsClosed A := isClosed_eq
    (continuous_iff_continuousAt.mpr fun v =>
      (hf v v.property).comp continuous_subtypeVal.continuousAt)
    (continuous_iff_continuousAt.mpr fun v =>
      (hg v v.property).comp continuous_subtypeVal.continuousAt)
  have ho : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro v hv
    exact (continuous_subtypeVal.tendsto v).eventually (h v v.property hv)
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have ha : A = univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨⟨u, hu⟩, he⟩
  exact fun v hv => show (⟨v, hv⟩ : J) ∈ A from ha.symm ▸ mem_univ _

end SmallEigenvalues.Upper.Flow
