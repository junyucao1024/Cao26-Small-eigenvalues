module

public import SmallEigenvalues.Poisson.Approximation

/-!
# The continuous inverse on mean-zero functions

Solving the projected problem is Lipschitz in the uniform norm.
The factor two only accounts for subtracting the mean of the datum.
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

structure Control (g : KahlerForm n M) (L α A : ℝ) : Prop where
  dim : 0 < n
  scale : 0 < L
  exponent : 0 < α
  mass : 0 < A
  moment : SkodaMoment g L α A

namespace Control

variable (H : Control g L α A)
include H

omit [ConnectedSpace M] [BorelSpace M] in
theorem pos : 0 < gapConstant n α A := gapConstant_pos H.dim H.exponent A

omit [ConnectedSpace M] [BorelSpace M] in
theorem factor_pos : 0 < 2 / gapConstant n α A * L :=
  mul_pos (div_pos (by norm_num) H.pos) H.scale

theorem bound (hu : Strong g f u) (hf : Continuous f) (hb : ∀ x, |f x| ≤ b) (x : M) :
    |u x| ≤ 2 / gapConstant n α A * L * b := by
  have hΔ (y) : |g.laplacian u y| ≤ 2 * b := by
    rw [hu.equation, two_mul]
    exact (abs_sub _ _).trans (add_le_add (average_bound g hf hb) (hb y))
  have h := H.moment.poisson H.dim H.scale H.exponent H.mass hu.smooth hu.zero hΔ x
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ H.pos]
  convert h using 1 <;> ring

variable {a d u v : C(M, ℝ)}

theorem lipschitz (hu : Strong g a u) (hv : Strong g d v) :
    dist u v ≤ 2 / gapConstant n α A * L * dist a d := by
  apply ContinuousMap.dist_le_iff_of_nonempty.mpr
  simp_rw [Real.dist_eq]
  exact H.bound (hu.sub hv a.continuous d.continuous)
    (a.continuous.sub d.continuous) (fun x => by
      rw [Pi.sub_apply, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist x)

theorem limit {F : ℕ → C(M, ℝ)} (hf : ∀ i, Smooth n (F i)) (ht : Tendsto F atTop (𝓝 a)) :
    ∃ (U : ℕ → C(M, ℝ)) (u : C(M, ℝ)), (∀ i, Strong g (F i) (U i)) ∧
      Tendsto U atTop (𝓝 u) ∧ Weak g a u := by
  choose w hw using fun i => solve g (hf i)
  let U : ℕ → C(M, ℝ) := fun i => ⟨w i, (hw i).smooth.continuous⟩
  have hs : ∀ i, Strong g (F i) (U i) := hw
  have hc : CauchySeq U := by
    have h := cauchySeq_iff_tendsto_dist_atTop_0.mp ht.cauchySeq
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => H.lipschitz (hs i.1) (hs i.2)) ?_
    simpa only [mul_zero] using h.const_mul (2 / gapConstant n α A * L)
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨U, u, hs, hu, Weak.limit hu ht (fun i => (hs i).weak (F i).continuous)⟩

theorem solution (a : C(M, ℝ)) :
    ∃ u : C(M, ℝ), Weak g a u ∧ ‖u‖ ≤ 2 / gapConstant n α A * L * ‖a‖ := by
  obtain ⟨F, hf, ht⟩ := approximate n a
  obtain ⟨U, u, hs, hu, h⟩ := H.limit hf ht
  refine ⟨u, h, le_of_tendsto_of_tendsto' hu.norm (ht.norm.const_mul _) (fun i => ?_)⟩
  apply (U i).norm_le_of_nonempty.mpr
  simp only [Real.norm_eq_abs]
  exact H.bound (hs i) (F i).continuous (fun x => by
    rw [← Real.norm_eq_abs]; exact (F i).norm_coe_le_norm x)

theorem weak_bound {a u : M → ℝ} (hu : Weak g a u) (ha : Continuous a)
    (hb : ∀ x, |a x| ≤ b) (x : M) :
    |u x| ≤ 2 / gapConstant n α A * L * b := by
  let f : C(M, ℝ) := ⟨a, ha⟩
  obtain ⟨v, hv, h⟩ := H.solution f
  have he : u = v := hu.unique hv
  rw [he, ← Real.norm_eq_abs]
  exact ((v.norm_coe_le_norm x).trans h).trans (mul_le_mul_of_nonneg_left
    (f.norm_le_of_nonempty.mpr fun y => by rw [Real.norm_eq_abs]; exact hb y) H.factor_pos.le)

end Control

end SmallEigenvalues.Poisson
