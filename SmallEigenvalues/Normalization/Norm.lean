module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import SmallEigenvalues.Normalization.Rotation
public import SmallEigenvalues.Analytic.Removable
import UniformSkoda.Reduction.Analytic
import Mathlib.Tactic

/-!
# Descent of the product of the translates

Over the complement of the central divisor the product can be evaluated
on any analytic root of the parameter. It is bounded, hence extends
analytically through the divisor in a chart of the original space.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {m : ℕ}

/-- The chosen root need not vary continuously away from zero. -/
@[expose] def root (hm : 0 < m) (z : ℂ) : ℂ :=
  (IsAlgClosed.exists_pow_nat_eq z hm).choose

theorem root_pow (hm : 0 < m) (z : ℂ) : root hm z ^ m = z :=
  (IsAlgClosed.exists_pow_nat_eq z hm).choose_spec

theorem tendsto_root {ι : Type*} {l : Filter ι} {u : ι → ℂ}
    (hm : 0 < m) (h : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => root hm (u i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ m) (pow_pos hε _)] with i hi
  rw [dist_zero_right, ← root_pow hm (u i), norm_pow] at hi
  rw [dist_zero_right]
  exact lt_of_not_ge fun he => hi.not_ge (pow_le_pow_left₀ hε.le he _)

namespace Rotation

variable [Fintype (rootsOfUnity m ℂ)] (s : Section E π m)

@[expose] def orbitProduct (v : X × ℂ) : ℂ := ∏ ζ : rootsOfUnity m ℂ, s.f (act ζ v)

theorem product_invariant (ζ : rootsOfUnity m ℂ) (v : X × ℂ) :
    orbitProduct s (act ζ v) = orbitProduct s v := by
  refine Fintype.prod_equiv (Equiv.mulRight ζ) _ _ fun η => ?_
  simp only [act, Equiv.coe_mulRight, scalar_mul, mul_assoc]

theorem product_eq {a b : ℂ} (x : X) (ha : a ≠ 0) (hb : b ≠ 0) (h : a ^ m = b ^ m) :
    orbitProduct s (x, a) = orbitProduct s (x, b) := by
  obtain ⟨ζ, rfl⟩ := exists_scalar ha hb h
  exact (product_invariant s ζ (x, a)).symm

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {q : B → X}
    {u : B → ℂ} {x : B}

theorem product_analytic
    (hq : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, E) ω q x) (hu : AnalyticAt ℂ u x)
    (h : ∀ᶠ y in 𝓝 x, (q y, u y) ∈ punctured π m)
    (hd : ∀ ζ : rootsOfUnity m ℂ, act ζ (q x, u x) ∈ s.domain) :
    AnalyticAt ℂ (fun y => orbitProduct s (q y, u y)) x := by
  refine Finset.analyticAt_fun_prod _ fun ζ _ => ?_
  exact (sectionMap ζ s).pull hq hu (hd ζ) h

private theorem product_bound {C : ℝ} (hC : ∀ v ∈ s.domain ∩ punctured π m, ‖s.f v‖ ≤ C)
    {v : X × ℂ} (hv : v ∈ punctured π m)
    (hd : ∀ ζ : rootsOfUnity m ℂ, act ζ v ∈ s.domain) :
    ‖orbitProduct s v‖ ≤ C ^ Fintype.card (rootsOfUnity m ℂ) := by
  rw [orbitProduct, norm_prod]
  exact (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun ζ _ =>
    hC _ ⟨hd ζ, preserves ζ hv⟩)).trans_eq (by simp)

private theorem descended_analytic (hm : 0 < m) {g : B → ℂ}
    (hq : ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, E) ω q x) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, π (q y) = g y) (h0 : g x ≠ 0)
    (hd : ∀ ζ : rootsOfUnity m ℂ, act ζ (q x, root hm (g x)) ∈ s.domain) :
    AnalyticAt ℂ (fun y => orbitProduct s (q y, root hm (g y))) x := by
  obtain ⟨u, hu, hn, hr⟩ := UniformSkoda.Reduction.analytic_root hg h0 hm
  have ha : root hm (g x) ≠ 0 := fun hz =>
    h0 ((root_pow hm _).symm.trans (by rw [hz, zero_pow hm.ne']))
  obtain ⟨η, hη⟩ := exists_scalar ha hn ((root_pow hm _).trans hr.self_of_nhds.symm)
  have hd' (ζ : rootsOfUnity m ℂ) : act ζ (q x, u x) ∈ s.domain := by
    rw [hη]
    simpa only [act, scalar_mul, mul_assoc] using hd (ζ * η)
  have hh : ∀ᶠ y in 𝓝 x, (q y, u y) ∈ punctured π m := by
    filter_upwards [he, hr, hu.continuousAt.eventually_ne hn] with y hy hy' hn'
    exact ⟨hy.trans hy'.symm, hn'⟩
  apply (product_analytic s hq hu hh hd').congr
  filter_upwards [hr, hh] with y hy hv
  have hn' : root hm (g y) ≠ 0 := fun hz => pow_ne_zero m hv.2
    (hy.trans ((root_pow hm _).symm.trans (by rw [hz, zero_pow hm.ne'])))
  exact product_eq s _ hv.2 hn' (hy.trans (root_pow hm _).symm)

theorem extend_product [FiniteDimensional ℂ B] (hm : 0 < m) {g : B → ℂ}
    (hq : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, B) 𝓘(ℂ, E) ω q y) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, π (q y) = g y) (h0 : g x = 0) (hd : (q x, 0) ∈ s.domain) :
    ∃ f : B → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, ∀ w : ℂ,
      (q y, w) ∈ punctured π m → orbitProduct s (q y, w) = f y := by
  let v (y : B) := (q y, root hm (g y))
  have ht : Tendsto v (𝓝 x) (𝓝 (q x, 0)) :=
    hq.self_of_nhds.continuousAt.tendsto.prodMk_nhds (tendsto_root hm
      (h0 ▸ hg.continuousAt.tendsto))
  have hd' : ∀ᶠ y in 𝓝 x, ∀ ζ : rootsOfUnity m ℂ, act ζ (v y) ∈ s.domain :=
    eventually_all.mpr fun ζ => ht.eventually
      ((sectionMap ζ s).isOpen.eventually_mem ((mem_domain ζ).mpr hd))
  obtain ⟨C, hC⟩ := s.bounded
  have h : ∀ᶠ y in 𝓝 x, g y ≠ 0 → AnalyticAt ℂ (orbitProduct s ∘ v) y ∧
      ‖orbitProduct s (v y)‖ ≤ C ^ Fintype.card (rootsOfUnity m ℂ) := by
    filter_upwards [hq, hg.eventually_analyticAt, eventually_eventually_nhds.mpr he, hd']
      with y hy hy' hey hdy hn
    refine ⟨descended_analytic s hm hy hy' hey hn hdy, product_bound s hC ?_ hdy⟩
    refine ⟨hey.self_of_nhds.trans (root_pow hm _).symm, ?_⟩
    exact fun hz => hn ((root_pow hm _).symm.trans (by change root hm (g y) = 0 at hz
                                                       rw [hz, zero_pow hm.ne']))
  obtain ⟨f, hf, he'⟩ := SmallEigenvalues.Analytic.bounded_extension hg h
  refine ⟨f, hf, ?_⟩
  filter_upwards [he, he'] with y hy hy' w hw
  have hp := hy.symm.trans hw.1
  have hn : g y ≠ 0 := hp.symm ▸ pow_ne_zero m hw.2
  have hr : root hm (g y) ≠ 0 := fun hz =>
    hn ((root_pow hm _).symm.trans (by rw [hz, zero_pow hm.ne']))
  exact (product_eq s _ hw.2 hr (hp.symm.trans (root_pow hm _).symm)).trans (hy' hn)

end Rotation
end SmallEigenvalues.Central
