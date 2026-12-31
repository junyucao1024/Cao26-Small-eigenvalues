module

public import SmallEigenvalues.Central.Power
import UniformSkoda.Orbifold.Hyperplane

/-!
# Multiplicities and transverse phases

The order of the projection on a transverse curve determines the exponent.
On the ordinary locus this proves uniqueness of multiplicity, and after
a power base change the possible analytic roots differ by constant phases.
-/

public section
noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues.Central

open Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {π f g : X → ℂ} {x : X} {n m d : ℕ}

/-- A holomorphic d-th root of the monomial of order m forces d ∣ m. -/
theorem order_dvd {u : ℂ → ℂ} (ha : AnalyticAt ℂ u 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), u z ^ d = z ^ m) : d ∣ m := by
  have he' : u ^ d =ᶠ[𝓝 (0 : ℂ)] (id : ℂ → ℂ) ^ m := he
  have h : analyticOrderNatAt (u ^ d) 0 = analyticOrderNatAt ((id : ℂ → ℂ) ^ m) 0 :=
    congrArg ENat.toNat (analyticOrderAt_congr he')
  rw [analyticOrderNatAt_pow ha, analyticOrderNatAt_pow analyticAt_id] at h
  have hi : analyticOrderNatAt (id : ℂ → ℂ) 0 = 1 := by simp [analyticOrderNatAt]
  rw [hi, smul_eq_mul, smul_eq_mul, mul_one] at h
  exact ⟨_, h.symm⟩

theorem phase_of_pow {u v : ℂ} (hm : 0 < m) (he : u ^ m = v ^ m) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ u = ζ * v := by
  by_cases h : v = 0
  · rw [h, zero_pow hm.ne', pow_eq_zero_iff hm.ne'] at he
    exact ⟨1, one_pow _, by rw [h, he, mul_zero]⟩
  exact ⟨u / v, by rw [div_pow, he, div_self (pow_ne_zero _ h)], (div_mul_cancel₀ u h).symm⟩

theorem finite_phases (hm : 0 < m) : Set.Finite {ζ : ℂ | ζ ^ m = 1} := by
  classical
  apply (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.subset
  exact fun _ h => (Polynomial.mem_nthRootsFinset hm _).mpr h

/-- A single phase works throughout a neighbourhood, including at ramification. -/
theorem analytic_phase {u v : E → ℂ} {a : E}
    (hu : AnalyticAt ℂ u a) (hv : AnalyticAt ℂ v a) (hm : 0 < m)
    (he : ∀ᶠ y in 𝓝 a, u y ^ m = v y ^ m) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ᶠ y in 𝓝 a, u y = ζ * v y := by
  let P := {ζ : ℂ | ζ ^ m = 1}
  have : Finite P := finite_phases hm
  obtain ⟨ζ, hζ⟩ := UniformSkoda.Orbifold.analytic_choice (fun ζ : P => fun y => ζ.val * v y)
    (fun _ => analyticAt_const.fun_mul hv) hu (by
      filter_upwards [he] with y hy
      obtain ⟨w, hw, hw'⟩ := phase_of_pow hm hy
      exact ⟨⟨w, hw⟩, hw'⟩)
  exact ⟨ζ, ζ.property, hζ⟩

namespace RootAt

theorem transverse (h : RootAt E π n x m g) :
    ∃ γ : ℂ → X, γ 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω γ 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), g (γ z) = z) ∧ ∀ᶠ z in 𝓝 (0 : ℂ), π (γ z) = z ^ m := by
  obtain ⟨_, h0, B, hx, he⟩ := h
  let j : ℂ → ℂ × Space n := fun z => (z, (B.chart x).2)
  have hj : ContDiffAt ℂ ω j 0 := contDiffAt_id.prodMk contDiffAt_const
  have hj0 : j 0 = B.chart x := Prod.ext ((B.base x hx).trans h0).symm rfl
  have ht : j 0 ∈ B.chart.target := hj0.symm ▸ B.chart.map_source hx
  have hh := B.chart.open_target.mem_nhds ht
  have h' : ∀ᶠ z in 𝓝 (0 : ℂ), g (B.chart.symm (j z)) = z ∧ π (B.chart.symm (j z)) = z ^ m := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds hh] with z hz
    have hs := B.chart.map_target hz
    have he' : g (B.chart.symm (j z)) = z := (B.base _ hs).symm.trans
      (congrArg Prod.fst (B.chart.right_inv hz))
    exact ⟨he', by rw [he _ hs, he']⟩
  exact ⟨B.chart.symm ∘ j, by rw [Function.comp_apply, hj0, B.chart.left_inv hx],
    (B.backward.contMDiffAt hh).comp _ hj.contMDiffAt, h'.mono fun _ h => h.1,
    h'.mono fun _ h => h.2⟩

theorem dvd (h : RootAt E π n x m g) {γ : ℂ → X} (hγ : γ 0 = x)
    (ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ω γ 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), π (γ z) = z ^ d) : m ∣ d := by
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := hγ ▸ ha.continuousAt.tendsto
  apply order_dvd (h.holomorphic.comp_of_eq ha hγ).contDiffAt.analyticAt
  filter_upwards [ht.eventually h.equation, he] with z hz he'
  exact hz.symm.trans he'

theorem unique (h : RootAt E π n x m g) (h' : RootAt E π n x d f) : m = d := by
  obtain ⟨γ, hγ, ha, _, he⟩ := h.transverse
  obtain ⟨δ, hδ, hb, _, he'⟩ := h'.transverse
  exact Nat.dvd_antisymm (h.dvd hδ hb he') (h'.dvd hγ ha he)

theorem phase [IsManifold 𝓘(ℂ, E) ω X] (h : RootAt E π n x m g) (h' : RootAt E π n x m f) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ᶠ y in 𝓝 x, f y = ζ * g y := by
  let c := chartAt E x
  have hm : x ∈ c.source := mem_chart_source _ _
  have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hm] using (c.continuousAt_symm (c.map_source hm)).tendsto
  obtain ⟨ζ, hζ, hf⟩ := analytic_phase (chart_analytic h'.holomorphic)
    (chart_analytic h.holomorphic) h.1 (by
      filter_upwards [ht.eventually h.equation, ht.eventually h'.equation] with p hp hp'
      exact hp'.symm.trans hp)
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [c.open_source.eventually_mem hm, (c.continuousAt hm).eventually hf] with y hy he
  change f (c.symm (c y)) = ζ * g (c.symm (c y)) at he
  simpa only [Function.comp_apply, c.left_inv hy] using he

end RootAt
end SmallEigenvalues.Central
