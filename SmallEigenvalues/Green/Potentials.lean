module

public import SmallEigenvalues.Green.Source
public import SmallEigenvalues.Green.Equicontinuity
public import SmallEigenvalues.Poisson.Duality

/-!
# Potentials of smooth sources converging to a point

Duality gives convergence against each continuous test. On the
complement of the pole the Laplacian is eventually constant on a
fixed neighbourhood. The local estimates control oscillations there.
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

variable [ConnectedSpace M] {v : M → ℝ} {L α A : ℝ} {H : Poisson.Control g L α A}

/-- Properties of a sequence of approximate Green functions. -/
structure Potentials (g : KahlerForm n M) (x : M) (T : ℝ) (P : ℕ → M → ℝ) : Prop where
  smooth : ∀ i, Smooth n (P i)
  zero : ∀ i, (∫ z, P i z ∂g.volume) = 0
  bound : ∀ i, (∫ z, |P i z| ∂g.volume) ≤ T
  away : ∀ y, y ≠ x → ∃ U ∈ 𝓝 y, ∀ᶠ i in atTop, ∀ z ∈ U,
    g.laplacian (P i) z = (g.volume.real univ)⁻¹
  test : ∀ f v, Poisson.Weak g f v →
    Tendsto (fun i => ∫ z, f z * P i z ∂g.volume) atTop (𝓝 (v x))
  origin : ∃ F, Source g x F ∧ ∀ i, Poisson.Strong g (F i) (P i)

theorem potentials (H : Poisson.Control g L α A) (x : M) :
    ∃ P, Potentials g x (2 / gapConstant n α A * L) P := by
  obtain ⟨F, hF⟩ := source g x
  choose P hP using fun i => Poisson.solve g (hF.test i).smooth
  refine ⟨P, fun i => (hP i).smooth, fun i => (hP i).zero, ?_, ?_, ?_, ⟨F, hF, hP⟩⟩
  · intro i
    have h := H.l1 ((hP i).weak (hF.test i).smooth.continuous) (hF.test i).smooth.continuous
    simpa only [fun z => abs_of_nonneg (show 0 ≤ F i z from (hF.test i).nonneg z),
      (hF.test i).mass, mul_one] using h
  · intro y hy
    obtain ⟨U, V, ho, hv, hy', hx, hd⟩ := t2_separation hy
    refine ⟨U, ho.mem_nhds hy', ?_⟩
    filter_upwards [hF.shrink V (hv.mem_nhds hx)] with i hi z hz
    have h₀ : F i z = 0 := by
      by_contra hn
      exact disjoint_left.mp hd hz (hi hn)
    rw [(hP i).equation, h₀, sub_zero, average_eq, (hF.test i).mass, smul_eq_mul, mul_one]
  · intro f v hv
    have he (i) : (∫ z, f z * P i z ∂g.volume) = ∫ z, F i z * v z ∂g.volume := by
      rw [← hv.duality (hP i)]
      simp_rw [mul_comm (v _)]
    simp_rw [he]
    exact hF.tendsto (Poisson.integrable g hv.continuous) hv.continuous.continuousAt

variable {P : ℕ → M → ℝ}

namespace Potentials

variable (h : Potentials g x T P)
include h

omit [ConnectedSpace M] in
theorem small_oscillation (hn : 0 < n) (hy : y ≠ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 y, ∀ᶠ i in atTop, ∀ z ∈ V, |P i z - P i y| < ε := by
  obtain ⟨U, hu, ha⟩ := h.away y hy
  have he := equicontinuity g hn hu (g.volume.real univ)⁻¹ T hε
  exact ⟨_, he, ha.mono fun i hi z hz => hz _ (h.smooth i) (h.bound i) hi⟩

theorem cauchy (H : Poisson.Control g L α A) (hy : y ≠ x) : CauchySeq fun i => P i y := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨V, hv, he⟩ := h.small_oscillation H.dim hy hd
  obtain ⟨f, hf, hs⟩ := bump g hv
  obtain ⟨v, hsol, _⟩ := H.solution ⟨f, hf.smooth.continuous⟩
  have ht := h.test f v hsol
  have hi : ∀ᶠ i in atTop, |P i y - v x| < ε / 2 := by
    filter_upwards [he, ht.eventually (ball_mem_nhds _ hd)] with i hi hi'
    have h₁ := hf.error hs (Poisson.integrable g (h.smooth i).continuous) (x := y) (δ := ε / 4)
      (fun z hz => (hi z hz).le)
    change dist (∫ z, f z * P i z ∂g.volume) (v x) < ε / 4 at hi'
    rw [Real.dist_eq] at hi'
    exact abs_lt.mpr (by constructor <;> linarith [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
      (abs_lt.mp hi').1, (abs_lt.mp hi').2])
  obtain ⟨j, hj⟩ := eventually_atTop.1 hi
  refine ⟨j, fun i hi k hk => ?_⟩
  have h₁ := hj i hi
  have h₂ := hj k hk
  rw [Real.dist_eq]
  exact (abs_sub_le _ (v x) _).trans_lt (by rw [abs_sub_comm (v x)]; linarith)

end Potentials

end SmallEigenvalues.Green
