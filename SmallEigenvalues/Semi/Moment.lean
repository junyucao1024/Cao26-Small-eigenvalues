module

public import SmallEigenvalues.Semi.Comparison

/-!
# Transferring the exponential moment to the vertical metric

A potential for the smaller form, divided by the comparison constant,
is admissible for the background form. The determinant inequality controls
the integrals. Only the ratio of the two total masses is required.
-/

public section
noncomputable section

open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace SmallEigenvalues.Semi

open Spectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] {g b : KahlerForm n M}
    {C α A L m B : ℝ}

theorem Dominated.potential (h : Dominated g b C) (hC : 0 < C)
    {ψ : M → ℝ} (hp : b.IsPotential ψ) : g.IsPotential (C⁻¹ • ψ) := by
  refine ⟨Smooth.smul hp.1 _, ?_⟩
  rw [mddbar_smul hp.1]
  intro x
  have ht := ((hp.2 x).add_isNonneg (h x)).smul (inv_pos.mpr hC)
  change (C⁻¹ • ((b x + mddbar n ψ x) + (C • g x - b x))).IsPositive at ht
  change (g x + C⁻¹ • mddbar n ψ x).IsPositive
  have he : (b x + mddbar n ψ x) + (C • g x - b x) = C • g x + mddbar n ψ x := by abel
  rwa [he, smul_add, inv_smul_smul₀ hC.ne'] at ht

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem Dominated.integral_le (h : Dominated g b C)
    {f : M → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂b.volume) ≤ C ^ n * ∫ x, f x ∂g.volume := by
  rw [change_integral g b, ← integral_const_mul]
  have hl := (g.continuous_relDet b).mul hf
  have hr := (continuous_const (y := C ^ n)).mul hf
  exact integral_mono (hl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => mul_le_mul_of_nonneg_right (ratio_le g b h x) (hp x))

theorem Dominated.moment (h : Dominated g b C) (hC : 0 < C)
    (hA : 0 < A) (hm : 0 < m) (hb : m ≤ b.volume.real univ) (hg : g.volume.real univ ≤ B)
    (hS : SkodaMoment g L α A) : SkodaMoment b L (α / C) (C ^ n * (A * B) / m) := by
  intro ψ hp h₀ hx
  have hd := h.potential hC hp
  have hn (x) : (C⁻¹ • ψ) x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (h₀ x)
  have hz : ∃ x, (C⁻¹ • ψ) x = 0 := by
    obtain ⟨x, he⟩ := hx
    exact ⟨x, by simp [he]⟩
  have hi := hS _ hd hn hz
  let f := fun x => Real.exp (-(α / C) * (ψ x / L))
  have hf : Continuous f := by
    have := hp.1.continuous
    unfold f
    fun_prop
  have he : (fun x => Real.exp (-α * ((C⁻¹ • ψ) x / L))) = f := by
    funext x
    unfold f
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  rw [he] at hi
  calc
    _ ≤ C ^ n * ∫ x, f x ∂g.volume := h.integral_le hf (fun _ => (Real.exp_pos _).le)
    _ ≤ C ^ n * (A * B) := mul_le_mul_of_nonneg_left
      (hi.trans (mul_le_mul_of_nonneg_left hg hA.le)) (by positivity)
    _ = C ^ n * (A * B) / m * m := (div_mul_cancel₀ _ hm.ne').symm
    _ ≤ _ := by
      have hB := measureReal_nonneg.trans hg
      exact mul_le_mul_of_nonneg_left hb (by positivity)

end SmallEigenvalues.Semi
