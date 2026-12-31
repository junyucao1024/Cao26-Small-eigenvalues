module

public import SmallEigenvalues.Normalization.Cover
public import SmallEigenvalues.Resolution.Data

/-!
# Limits of bounded sections on a resolved model

The model already has a base parameter t with π ∘ μ = tᴺ. For the
normalization with exponent m, introduce τ with τᵐ = t. The original
base-change coordinate is u = τᴺ. Analytic extension on a powered
product chart computes a unique limit along *all* approaches with
τ ≠ 0, because the chart covers a neighbourhood of the centred pair.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Resolved

open Central Central.Cover

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n m : ℕ} {D : Degeneration E X n} {c : Chart Y}
    (R : Resolved D Y) (hm : 0 < m)

/-- Map from the extra base change of the model to the original one. -/
@[expose] def liftPair (v : Y × ℂ) : X × ℂ := (R.μ v.1, v.2 ^ R.N)

theorem continuous_liftPair : Continuous R.liftPair :=
  (R.continuous.comp continuous_fst).prodMk (continuous_snd.pow R.N)

theorem liftPair_zero (y : Y) : R.liftPair (y, 0) = (R.μ y, 0) := by
  simp [liftPair, zero_pow R.pos.ne']

theorem liftPair_punctured : MapsTo R.liftPair (punctured R.model.π m) (punctured D.π m) := by
  intro v hv
  refine ⟨?_, pow_ne_zero _ hv.2⟩
  change D.π (R.μ v.1) = (v.2 ^ R.N) ^ m
  rw [R.equation, hv.1, ← pow_mul, ← pow_mul, mul_comm]

include hm in
theorem approach_neBot {y : Y} (hy : R.model.π y = 0) :
    (𝓝[punctured R.model.π m] (y, 0)).NeBot := by
  obtain ⟨c, hc, rfl⟩ := R.model.centred _ hy
  rw [← map_pair hc hm]
  have := neBot (p := c.p) (q := c.q) (mem_ball_self one_pos)
  infer_instance

variable {R} {z : Ambient c.p c.q}

theorem extend_section (hc : c ∈ R.model.atlas) (hz : z ∈ ball 0 1)
    (s : Section E D.π m) (hd : R.liftPair (pair c hm z) ∈ s.domain) :
    ∃ f : Ambient c.p c.q → ℂ, AnalyticAt ℂ f z ∧
      ∀ᶠ w in 𝓝 z, productMap (root hm c.a) w ≠ 0 → s.f (R.liftPair (pair c hm w)) = f w := by
  let t : Ambient c.p c.q → ℂ := productMap (root hm c.a)
  let q := R.μ ∘ c.map ∘ power (p := c.p) (q := c.q) m
  let u (w : Ambient c.p c.q) := t w ^ R.N
  have hv (w : Ambient c.p c.q) (hw : w ∈ ball 0 1) (hn : t w ≠ 0) :
      (q w, u w) ∈ punctured D.π m :=
    R.liftPair_punctured (show pair c hm w ∈ punctured R.model.π m from
      ⟨Cover.equation hc hm hw, hn⟩)
  obtain ⟨C, hC⟩ := s.bounded
  refine SmallEigenvalues.Analytic.bounded_extension (product_analytic _ z)
    (f := s.f ∘ R.liftPair ∘ pair c hm) (C := C) ?_
  have ht := R.continuous_liftPair.continuousAt.comp (pair_continuous c hm hz)
  filter_upwards [isOpen_ball.eventually_mem hz, ht.eventually (s.isOpen.eventually_mem hd)]
    with w hw hw' hn
  refine ⟨?_, hC _ ⟨hw', hv w hw hn⟩⟩
  have hq : ContMDiffAt 𝓘(ℂ, Ambient c.p c.q) 𝓘(ℂ, E) ω q w :=
    (R.analytic c hc _ (power_ball hm hw)).comp w
      (power_analytic m w).contDiffAt.contMDiffAt
  have hu : AnalyticAt ℂ u w := (product_analytic _ w).fun_pow R.N
  refine s.pull hq hu hw' ?_
  filter_upwards [isOpen_ball.eventually_mem hw, (product_analytic _ w).continuousAt.eventually_ne hn]
    with v hv' hn'
  exact hv _ hv' hn'

variable (R)

include hm in
theorem section_limit {y : Y} (hy : R.model.π y = 0)
    (s : Section E D.π m) (hd : (R.μ y, 0) ∈ s.domain) :
    ∃ a : ℂ, Tendsto (s.f ∘ R.liftPair) (𝓝[punctured R.model.π m] (y, 0)) (𝓝 a) := by
  obtain ⟨c, hc, rfl⟩ := R.model.centred _ hy
  have hd' : R.liftPair (pair c hm 0) ∈ s.domain := by rwa [pair_zero, liftPair_zero]
  obtain ⟨f, hf, he⟩ := extend_section hm hc (mem_ball_self one_pos) s hd'
  refine ⟨f 0, ?_⟩
  rw [← map_pair hc hm, tendsto_map'_iff]
  refine (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with w hw hw'
  exact (hw' (pair_punctured hc hm hw).2).symm

end SmallEigenvalues.Resolved
