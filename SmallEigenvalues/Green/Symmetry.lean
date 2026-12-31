module

public import SmallEigenvalues.Green.Removal

/-!
# Symmetry and joint continuity of the Green function

Pairing one row against sources concentrating at a different point
recovers its value there. The same pairing evaluates the potential
of the source at the first pole. Uniform interior oscillation and
symmetry then give continuity in the pair of variables.
-/

public section
noncomputable section

open Set Filter MeasureTheory Metric ContinuousAlternatingMap
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace SmallEigenvalues.Green

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {p a z : Space n} {r R T : ℝ} {x y : M} {u f : M → ℝ}
    {W : Set (Space n)}

    [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : KahlerForm n M} {U : Set M} {F : ℕ → M → ℝ}

variable {P : ℕ → M → ℝ} {k : M → ℝ}

namespace Kernel

variable (h : Kernel g x T P k)
include h

theorem reciprocal {r : M → ℝ} (hr : Poisson.Row g g.volume y r) (hx : x ≠ y)
    (hc : ContinuousAt r x) : k y = r x := by
  obtain ⟨F, hf, hp⟩ := h.origin
  have ht := hf.tendsto hr.finite hc
  have he (i) : (∫ z, F i z * r z ∂g.volume) = P i y := by
    simp_rw [mul_comm (F i _)]
    exact hr.represents (hp i) (hf.test i).smooth.continuous
  simp_rw [he] at ht
  exact tendsto_nhds_unique (h.limit y hx.symm) ht

theorem symmetric [ConnectedSpace M] {Q : ℕ → M → ℝ} {q : M → ℝ}
    (h' : Kernel g y T Q q) : k y = q x := by
  by_cases hx : x = y
  · subst x
    exact h.diagonal.trans h'.diagonal.symm
  exact h.reciprocal h'.row hx (h'.regular hx)

omit h in
theorem separated (g : KahlerForm n M) (hn : 0 < n) (T : ℝ)
    {V : Set M} (hu : IsOpen U) (hv : V ∈ 𝓝 y) (hd : Disjoint U V)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ U, ∀ P k, Kernel g x T P k → |k z - k y| ≤ ε := by
  filter_upwards [hv, equicontinuity g hn hv (g.volume.real univ)⁻¹ T hε]
    with z hz he x hx P k h
  have hz' : z ≠ x := fun e => disjoint_left.mp hd hx (e ▸ hz)
  have hy' : y ≠ x := fun e => disjoint_left.mp hd hx (e ▸ mem_of_mem_nhds hv)
  obtain ⟨F, hf, hp⟩ := h.origin
  apply le_of_tendsto ((h.limit z hz').sub (h.limit y hy')).abs
  filter_upwards [hf.shrink U (hu.mem_nhds hx)] with i hi
  apply (he (P i) (h.smooth i) (h.bound i) ?_).le
  intro w hw
  have h₀ : F i w = 0 := by
    by_contra hn
    exact disjoint_left.mp hd (hi hn) hw
  rw [(hp i).equation, average_eq, (hf.test i).mass, h₀, smul_eq_mul, mul_one, sub_zero]

omit h in
theorem joint [ConnectedSpace M] {G : M → M → ℝ}
    (hg : ∀ x, ∃ P, Kernel g x T P (G x)) (hxy : x ≠ y) :
    ContinuousAt (Function.uncurry G) (x, y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := t2_separation hxy
  obtain ⟨Q, hq⟩ := hg y
  have he := separated g hq.dim T hu (hv.mem_nhds hy) hd (half_pos hε)
  have hc := (hq.regular hxy).eventually (ball_mem_nhds _ (half_pos hε))
  filter_upwards [continuous_fst.continuousAt.eventually (hu.eventually_mem hx),
    continuous_snd.continuousAt.eventually he, continuous_fst.continuousAt.eventually hc]
    with z hz hz' h'
  obtain ⟨P, hp⟩ := hg z.1
  obtain ⟨R, hr⟩ := hg x
  change dist (G z.1 z.2) (G x y) < ε
  have h₁ : dist (G z.1 z.2) (G z.1 y) ≤ ε / 2 := by
    rw [Real.dist_eq]
    exact hz' _ hz P _ hp
  have h₂ : dist (G z.1 y) (G x y) < ε / 2 := by
    rw [hp.symmetric hq, hr.symmetric hq]
    exact h'
  exact (dist_triangle _ (G z.1 y) _).trans_lt (by linarith)

end Kernel

end SmallEigenvalues.Green
