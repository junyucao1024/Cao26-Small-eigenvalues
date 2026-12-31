module

public import SmallEigenvalues.Central.Vertical
import UniformSkoda.Orbifold.Germ

/-!
# A smooth zero set has a local equation equal to a power times a unit

At each step divide by the last coordinate. A residual zero at the
centre forces a residual zero over every nearby base point. Those
zeros must be on the same hyperplane, so division can continue until
we reach the vertical order.
-/

public section
noncomputable section

open Set Filter
open scoped Topology

namespace SmallEigenvalues.Central

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {x : E} {n : ℕ}

/-- Division by one transverse coordinate in a product chart. -/
theorem divide_axis (L : E ≃L[ℂ] (Fin n → ℂ)) (ha : AnalyticAt ℂ F (x, 0))
    (hz : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 = 0 → F p = 0) :
    ∃ G : E × ℂ → ℂ, AnalyticAt ℂ G (x, 0) ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℂ)), F p = p.2 * G p := by
  let e : (E × ℂ) ≃L[ℂ] UniformSkoda.Ambient 0 n :=
    (ContinuousLinearEquiv.prodComm ℂ E ℂ).trans
      ((ContinuousLinearEquiv.funUnique (Option (Fin 0)) ℂ ℂ).symm.prodCongr L)
  have he (p) : (e p).1 none = p.2 := rfl
  have hf : AnalyticAt ℂ (F ∘ e.symm) (e (x, 0)) :=
    ha.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)
  have ht : Tendsto e.symm (𝓝 (e (x, 0))) (𝓝 (x, 0)) := by
    simpa using e.symm.continuousAt (x := e (x, 0)) |>.tendsto
  obtain ⟨g, hg, hge⟩ := UniformSkoda.Orbifold.exists_coord_factor none hf
    (by
      filter_upwards [ht.eventually hz] with p hp h
      exact hp (by rw [← he, e.apply_symm_apply, h]))
  refine ⟨g ∘ e, hg.comp (e.analyticAt _), ?_⟩
  filter_upwards [e.continuousAt.eventually hge] with p hp
  simpa only [Function.comp_apply, e.symm_apply_apply, he] using hp

/-- Only the containment of the zero set in the hyperplane is needed. -/
theorem factor_power (L : E ≃L[ℂ] (Fin n → ℂ)) {m : ℕ}
    (ha : AnalyticAt ℂ F (x, 0))
    (hz : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), F p = 0 → p.2 = 0)
    (ho : analyticOrderAt (fun z => F (x, z)) 0 = m) :
    ∃ u : E × ℂ → ℂ, AnalyticAt ℂ u (x, 0) ∧ u (x, 0) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (x, (0 : ℂ)), F p = u p * p.2 ^ m := by
  induction m generalizing F with
  | zero =>
    refine ⟨F, ha, (analytic_slice ha).analyticOrderAt_eq_zero.mp ?_, by simp⟩
    simpa using ho
  | succ m ih =>
    have he : F (x, 0) = 0 := by
      by_contra h
      have := (analytic_slice ha).analyticOrderAt_eq_zero.mpr h
      simp [ho] at this
    have hn : ¬∀ᶠ z in 𝓝 (0 : ℂ), F (x, z) = 0 := by
      rw [← analyticOrderAt_eq_top, ho]
      simp
    have hall : ∀ᶠ y in 𝓝 x, F (y, 0) = 0 := by
      filter_upwards [project_zero ha he hn hz] with y h
      obtain ⟨z, h, he'⟩ := h
      exact (show z = 0 from h he') ▸ he'
    have haxis : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), p.2 = 0 → F p = 0 := by
      filter_upwards [(continuousAt_fst (p := (x, (0 : ℂ)))).eventually hall] with p hp h
      rw [← Prod.eta p, h]; exact hp
    obtain ⟨G, hg, hf⟩ := divide_axis L ha haxis
    have hg' : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), G p = 0 → p.2 = 0 := by
      filter_upwards [hz, hf] with p hp he' h
      exact hp (by rw [he', h, mul_zero])
    have heq : (fun z => F (x, z)) =ᶠ[𝓝 (0 : ℂ)] id * (fun z => G (x, z)) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hf
    have hgo : analyticOrderAt (fun z => G (x, z)) 0 = m := by
      rw [analyticOrderAt_congr heq, analyticOrderAt_mul analyticAt_id (analytic_slice hg),
        analyticOrderAt_id, Nat.cast_succ] at ho
      generalize analyticOrderAt (fun z => G (x, z)) 0 = k at *
      cases k using ENat.recTopCoe with
      | top => rw [← Nat.cast_succ, add_top] at ho; exact (ENat.natCast_ne_top _ ho.symm).elim
      | coe k =>
        rw [add_comm, ← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ← Nat.cast_add,
          Nat.cast_inj] at ho
        exact congrArg Nat.cast (Nat.add_right_cancel ho)
    obtain ⟨u, hu, hu0, hue⟩ := ih hg hg' hgo
    refine ⟨u, hu, hu0, ?_⟩
    filter_upwards [hf, hue] with p hp hp'
    rw [hp, hp', pow_succ]
    ac_rfl

end SmallEigenvalues.Central
