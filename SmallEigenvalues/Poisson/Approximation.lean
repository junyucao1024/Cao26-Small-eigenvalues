module

public import SmallEigenvalues.Poisson.Smooth
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Passing to uniform limits on a compact manifold

Smooth functions are dense in the sup norm. The functionals used
in the weak equation are continuous in that norm. Testing against
smooth centered inverses therefore determines a solution uniquely.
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

theorem approximate (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M] [T2Space M] [CompactSpace M]
    (f : C(M, ℝ)) :
    ∃ F : ℕ → C(M, ℝ), (∀ i, Smooth n (F i)) ∧ Tendsto F atTop (𝓝 f) := by
  apply (mem_closure_iff_seq_limit (s := {u : C(M, ℝ) | Smooth n u})).mp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨u, hu, _⟩ := f.continuous.exists_contMDiff_approx
    𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ⊤ (ε := fun _ => ε) continuous_const (fun _ => hε)
  exact ⟨⟨u, u.2.continuous⟩, u.2, (ContinuousMap.dist_lt_iff hε).mpr
    (fun x => (dist_comm _ _).trans_lt (hu x))⟩

section
omit [ConnectedSpace M]

theorem continuous_integral (g : KahlerForm n M) :
    Continuous (fun f : C(M, ℝ) => ∫ x, f x ∂g.volume) := by
  suffices LipschitzWith (g.volume.real univ).toNNReal
      (fun f : C(M, ℝ) => ∫ x, f x ∂g.volume) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro f h
  rw [Real.coe_toNNReal _ measureReal_nonneg, dist_eq_norm,
    ← integral_sub (integrable g f.continuous) (integrable g h.continuous), mul_comm]
  apply norm_integral_le_of_norm_le_const
  exact Eventually.of_forall fun x => by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist _

variable {F U : ℕ → C(M, ℝ)} {a b : C(M, ℝ)}

theorem tendsto_pair (g : KahlerForm n M) (hF : Tendsto F atTop (𝓝 a)) (hv : Continuous v) :
    Tendsto (fun i => ∫ x, F i x * v x ∂g.volume) atTop (𝓝 (∫ x, a x * v x ∂g.volume)) := by
  have h := hF.mul (tendsto_const_nhds (x := (⟨v, hv⟩ : C(M, ℝ))))
  exact ((continuous_integral g).tendsto _).comp h

theorem Weak.limit (hU : Tendsto U atTop (𝓝 b)) (hF : Tendsto F atTop (𝓝 a))
    (h : ∀ i, Weak g (F i) (U i)) : Weak g a b := by
  refine ⟨b.continuous, ?_, fun v hv => ?_⟩
  · apply tendsto_nhds_unique (((continuous_integral g).tendsto _).comp hU)
    simpa only [Function.comp_def, (h _).zero] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  have hm : Tendsto (fun i => ⨍ x, F i x ∂g.volume) atTop (𝓝 (⨍ x, a x ∂g.volume)) := by
    simp only [average_eq, smul_eq_mul]
    exact tendsto_const_nhds.mul (((continuous_integral g).tendsto _).comp hF)
  apply tendsto_nhds_unique
    (tendsto_pair g hU (KahlerForm.contMDiff_laplacian hv).continuous)
  simp_rw [fun i => (h i).test v hv]
  exact (hm.mul tendsto_const_nhds).sub (tendsto_pair g hF hv.continuous)

end

theorem Weak.unique (hu : Weak g f u) (hv : Weak g f v) : u = v := by
  have hd (h : M → ℝ) (hh : Smooth n h) :
      (∫ x, h x * u x ∂g.volume) = ∫ x, h x * v x ∂g.volume := by
    obtain ⟨w, hw⟩ := solve g hh
    simp_rw [mul_comm (h _)]
    exact (hu.duality hw).trans (hv.duality hw).symm
  obtain ⟨F, hf, ht⟩ := approximate n (⟨u - v, hu.continuous.sub hv.continuous⟩ : C(M, ℝ))
  have hl := tendsto_pair g ht hu.continuous
  simp_rw [fun i => hd _ (hf i)] at hl
  have he := tendsto_nhds_unique hl (tendsto_pair g ht hv.continuous)
  have hc := hu.continuous.sub hv.continuous
  have h₀ : (∫ x, (u x - v x) * (u x - v x) ∂g.volume) = 0 := by
    simp_rw [mul_sub (u _ - v _)]
    rw [integral_sub (by exact integrable g (hc.mul hu.continuous))
      (by exact integrable g (hc.mul hv.continuous)), sub_eq_zero]
    exact he
  have he' := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => mul_self_nonneg _)
    (by exact integrable g (hc.mul hc))).mp h₀
  ext x
  exact sub_eq_zero.mp (mul_self_eq_zero.mp
    (congrFun (((hc.mul hc).ae_eq_iff_eq g.volume continuous_zero).mp he') x))

end SmallEigenvalues.Poisson
