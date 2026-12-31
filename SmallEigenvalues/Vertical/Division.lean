module

public import SmallEigenvalues.Vertical.Power
import Mathlib.Tactic

/-!
# Division along a moving graph

If the first d vertical derivatives vanish along a graph, the d-th
power of its linear equation divides the germ. The leading coefficient
is detected by the d-th derivative.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace SmallEigenvalues.Vertical

open Central

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F G : A × ℂ → ℂ} {x z : A} {a b v : ℂ} {n k d : ℕ} {R r C : ℝ}

variable {u : A → ℂ}

theorem divide (L : A ≃L[ℂ] (Fin n → ℂ)) (hf : AnalyticAt ℂ F (x, b))
    (hu : AnalyticAt ℂ u x) (he : u x = b)
    (hz : ∀ᶠ z in 𝓝 x, F (z, u z) = 0) :
    ∃ H : A × ℂ → ℂ, AnalyticAt ℂ H (x, b) ∧
      ∀ᶠ p in 𝓝 (x, b), F p = (p.2 - u p.1) * H p := by
  let J (p : A × ℂ) := (p.1, p.2 + u p.1)
  let I (p : A × ℂ) := (p.1, p.2 - u p.1)
  have hj : AnalyticAt ℂ J (x, 0) :=
    analyticAt_fst.prod (analyticAt_snd.fun_add (hu.comp analyticAt_fst))
  have hi : AnalyticAt ℂ I (x, b) :=
    analyticAt_fst.prod (analyticAt_snd.fun_sub (hu.comp analyticAt_fst))
  have hj' : J (x, 0) = (x, b) := by simp [J, he]
  have hi' : I (x, b) = (x, 0) := by simp [I, he]
  obtain ⟨R, hr, hh⟩ := divide_axis L (hf.comp_of_eq hj hj') (by
    filter_upwards [continuousAt_fst.eventually hz] with p hp hp'
    simpa only [Function.comp_apply, J, hp', zero_add] using hp)
  refine ⟨R ∘ I, hr.comp_of_eq hi hi', ?_⟩
  have ht : Tendsto I (𝓝 (x, b)) (𝓝 (x, 0)) := hi' ▸ hi.continuousAt.tendsto
  filter_upwards [ht.eventually hh] with p hp
  simpa only [Function.comp_apply, J, I, sub_add_cancel, Prod.eta] using hp

theorem factor_graph (L : A ≃L[ℂ] (Fin n → ℂ)) (hf : AnalyticAt ℂ F (x, b))
    (hu : AnalyticAt ℂ u x) (he : u x = b)
    (hz : ∀ j < d, ∀ᶠ z in 𝓝 x, vertical j F (z, u z) = 0) :
    ∃ H : A × ℂ → ℂ, AnalyticAt ℂ H (x, b) ∧
      ∀ᶠ p in 𝓝 (x, b), F p = (p.2 - u p.1) ^ d * H p := by
  induction d with
  | zero => exact ⟨F, hf, by simp⟩
  | succ d ih =>
    obtain ⟨R, hr, hh⟩ := ih fun j hj => hz j (Nat.lt_succ_of_lt hj)
    have ht : Tendsto (fun z => (z, u z)) (𝓝 x) (𝓝 (x, b)) := by
      rw [← he]
      exact continuousAt_id.tendsto.prodMk_nhds hu.continuousAt.tendsto
    have h₀ : ∀ᶠ z in 𝓝 x, R (z, u z) = 0 := by
      filter_upwards [ht.eventually hr.eventually_analyticAt,
        ht.eventually hh.eventually_nhds, hz d (Nat.lt_succ_self d)] with z hz' he' h₁
      have h₂ := vertical_value (a := u) rfl hz' he'
      rw [h₁] at h₂
      exact (mul_eq_zero.mp h₂.symm).resolve_left (by positivity)
    obtain ⟨H, hH, h₁⟩ := divide L hr hu he h₀
    refine ⟨H, hH, ?_⟩
    filter_upwards [hh, h₁] with p h₁ h₂
    rw [h₁, h₂, pow_succ, mul_assoc]

theorem graph_of_vertical (L : A ≃L[ℂ] (Fin n → ℂ)) (hf : AnalyticAt ℂ F (x, b))
    (hu : AnalyticAt ℂ u x) (he : u x = b)
    (hz : ∀ j < d, ∀ᶠ z in 𝓝 x, vertical j F (z, u z) = 0)
    (hn : vertical d F (x, b) ≠ 0) :
    ∀ᶠ p in 𝓝 (x, b), F p = 0 → u p.1 = p.2 := by
  obtain ⟨H, hH, hh⟩ := factor_graph L hf hu he hz
  have h₀ : H (x, b) ≠ 0 := right_ne_zero_of_mul (by rwa [← vertical_value he hH hh])
  filter_upwards [hh, hH.continuousAt.eventually_ne h₀] with p hp hp' hz'
  have h₁ := (mul_eq_zero.mp (hp.symm.trans hz')).resolve_right hp'
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h₁)).symm

end SmallEigenvalues.Vertical
