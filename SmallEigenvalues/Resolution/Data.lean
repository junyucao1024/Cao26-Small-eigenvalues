module

public import SmallEigenvalues.Regular.Background
public import UniformSkoda.Model

/-!
# Resolution over a finite base change

The local hypotheses below describe holomorphic maps into the original
smooth total space. The positivity of their pulled-back Kähler potentials
is required only where it follows from a local left inverse. See
`Resolution.Existence` for the construction from the original family.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {s t : ℂ} {c d : Chart Y}

/-- Product coordinates on a proper modification of a finite base change.
There need not be a local inverse along a coordinate hyperplane. -/
structure Resolved (D : Degeneration E X n) (Y : Type*) [TopologicalSpace Y]
    (F : Set (Frame X) := D.frames) where
  model : Model Y
  N : ℕ
  pos : 0 < N
  μ : Y → X
  continuous : Continuous μ
  equation : ∀ y, D.π (μ y) = model.π y ^ N
  bij : ∀ t : ℂ, t ≠ 0 → BijOn μ (model.fibre t) (level D.π (t ^ N))
  dim : ∀ c ∈ model.atlas, c.p + c.q = n
  analytic : ∀ c ∈ model.atlas, ∀ z ∈ ball 0 1,
    ContMDiffAt 𝓘(ℂ, Ambient c.p c.q) 𝓘(ℂ, E) ω (μ ∘ c.map) z
  inverse : ∀ c ∈ model.atlas, ∀ z ∈ ball 0 1, model.π (c.map z) ≠ 0 →
    ∃ g : X → Ambient c.p c.q, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Ambient c.p c.q) ω g (μ (c.map z)) ∧
      ∀ᶠ w in 𝓝 z, g (μ (c.map w)) = w
  forms : LocalPotentials E F
  potential : ∀ c ∈ model.atlas, ∃ V ∈ F,
    MapsTo (μ ∘ c.map) (ball 0 1) V.domain ∧ EqOn c.pot (V.pot ∘ μ ∘ c.map) (ball 0 1)

namespace Resolved

variable {F : Set (Frame X)} (R : Resolved D Y F)

theorem chart_eq (hc : c ∈ R.model.atlas) {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    D.π (R.μ (c.map z)) = (c.a * ∏ i, z.1 i) ^ R.N := by
  rw [R.equation, R.model.equation c hc z hz]

theorem smooth [IsManifold 𝓘(ℂ, E) ω X] (hc : c ∈ R.model.atlas)
    {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) : ContDiffAt ℝ ∞ c.pot z := by
  obtain ⟨V, hv, hm, he⟩ := R.potential c hc
  exact (R.forms.smooth_pull (R.analytic c hc z hz) hv (hm hz)).congr_of_eventuallyEq
    (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))

theorem to_level {y : Y} (h : y ∈ R.model.fibre t) : R.μ y ∈ level D.π (t ^ R.N) :=
  (R.equation y).trans (congrArg (· ^ R.N) (show R.model.π y = t from h))

theorem logLength_pow (t : ℂ) : logLength (t ^ R.N) = R.N * logLength t := by
  rw [logLength, norm_pow, Real.log_pow, logLength, mul_neg]

end Resolved
end SmallEigenvalues
