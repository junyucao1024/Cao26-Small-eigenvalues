module

public import SmallEigenvalues.Poisson.Inverse

/-!
# Duality and the integral of the absolute value of a solution

Use uniform approximation in the second argument of the Green
identity. A regularized sign of the solution is an admissible
continuous datum of norm at most one.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Poisson

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : KahlerForm n M} {f h u v : M → ℝ} {L α A b : ℝ}

namespace Control

variable (H : Control g L α A)
include H

theorem reciprocity (hu : Weak g f u) (hv : Weak g h v) (hf : Continuous f)
    (hh : Continuous h) :
    (∫ x, u x * h x ∂g.volume) = ∫ x, f x * v x ∂g.volume := by
  obtain ⟨F, hs, ht⟩ := approximate n (⟨h, hh⟩ : C(M, ℝ))
  obtain ⟨U, w, hw, ht', he⟩ := H.limit hs ht
  have hl := tendsto_pair g ht hu.continuous
  have hr := tendsto_pair g ht' hf
  simp_rw [mul_comm _ (u _), fun i => hu.duality (hw i)] at hl
  simp_rw [mul_comm _ (f _)] at hr
  rw [show v = w from hv.unique he]
  exact tendsto_nhds_unique hl hr

omit H in
private theorem sign_le (a : ℝ) {δ : ℝ} (hd : 0 < δ) :
    |a| - δ ≤ a / (|a| + δ) * a := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_abs a, sq_nonneg δ]

/-- The inverse has the same operator bound on L¹ as on continuous
functions with the supremum norm. Here the estimate is stated on
continuous data, which is enough for the Green bound. -/
theorem l1 (hu : Weak g f u) (hf : Continuous f) :
    (∫ x, |u x| ∂g.volume) ≤ 2 / gapConstant n α A * L * ∫ x, |f x| ∂g.volume := by
  let T := 2 / gapConstant n α A * L
  have hδ (δ : ℝ) (hd : 0 < δ) : (∫ x, |u x| ∂g.volume) - g.volume.real univ * δ ≤
      T * ∫ x, |f x| ∂g.volume := by
    let r := fun x => u x / (|u x| + δ)
    have hr : Continuous r :=
      hu.continuous.div (hu.continuous.abs.add continuous_const) (fun _ => by positivity)
    have hr' (x) : |r x| ≤ 1 := by
      rw [show r x = _ from rfl, abs_div, abs_of_pos (by positivity : 0 < |u x| + δ)]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hd.le)
    obtain ⟨v, hv, _⟩ := H.solution ⟨r, hr⟩
    have hv' (x) : |v x| ≤ T := by simpa using H.weak_bound hv hr hr' x
    calc
      _ = ∫ x, |u x| - δ ∂g.volume := by
        rw [integral_sub (integrable g hu.continuous.abs) (integrable_const _),
          integral_const, smul_eq_mul]
      _ ≤ ∫ x, r x * u x ∂g.volume := integral_mono
        (integrable g (hu.continuous.abs.sub continuous_const)) (integrable g (hr.mul hu.continuous))
        (fun x => sign_le (u x) hd)
      _ = ∫ x, v x * f x ∂g.volume := (H.reciprocity hv hu hr hf).symm
      _ ≤ ∫ x, T * |f x| ∂g.volume := by
        apply integral_mono (integrable g (v.continuous.mul hf))
          (integrable g (continuous_const.mul hf.abs))
        intro x
        exact (le_abs_self (v x * f x)).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_right (hv' x) (abs_nonneg _)))
      _ = _ := integral_const_mul _ _
  have ht : Tendsto (fun δ : ℝ => (∫ x, |u x| ∂g.volume) - g.volume.real univ * δ)
      (𝓝[>] 0) (𝓝 ((∫ x, |u x| ∂g.volume) - g.volume.real univ * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul nhdsWithin_le_nhds)
  simpa only [mul_zero, sub_zero] using
    le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ h => hδ _ h)

end Control

end SmallEigenvalues.Poisson
