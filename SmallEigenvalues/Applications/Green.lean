module

public import SmallEigenvalues.Applications.Trace
public import SmallEigenvalues.Applications.Moments
public import SmallEigenvalues.Green.Symmetry
public import SmallEigenvalues.Green.Uniqueness
import Mathlib.Tactic

/-!
# Existence of the normalized Green function on each smooth fibre

One regular fibre only needs a local moment. The kernel constructed
for the intrinsic Kähler volume is divided by n! for use with the
top wedge power. The values on the diagonal can be set to zero
because a point has zero volume in positive dimension.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Fibre

namespace MetricFibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ}
    {D : Degeneration E X n} (G : MetricFibre D s)
    {f u v h : level D.π s → ℝ}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure (level D.π s)}

theorem control (hn : 0 < n) (hs : s ≠ 0) (hs' : ‖s‖ < 1) :
    let := G.atlas
    let := G.manifold
    let := G.compact
    ∃ α A, Poisson.Control G.g (logLength s) α A := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  obtain ⟨α, A, ha, hA, hm⟩ := D.local_moment hs hs'
  have hl := log_pos hs hs'
  have hv : 0 < G.g.volume.real univ := ENNReal.toReal_pos
    (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _)
  exact ⟨α, A / G.g.volume.real univ, hn, hl, ha, div_pos hA hv,
    G.smooth_moment hl hv hA.le (ofReal_measureReal (measure_ne_top G.g.volume _)).symm
      hm.self_of_nhds⟩

theorem integral_scaled (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ)
    (u f : level D.π s → ℝ) :
    (∫ z, u z / (n.factorial : ℝ) * f z ∂μ) = ∫ z, u z * f z ∂G.volume := by
  have hc : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [G.integral_power hs hμ]
  simp_rw [div_mul_eq_mul_div, integral_div, mul_div_cancel₀ _ hc]

theorem green_of_kernel (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ)
    {T : ℝ} {K : level D.π s → level D.π s → ℝ}
    (hK : let := G.atlas
          let := G.manifold
          let := G.compact
          ∀ x, ∃ P, Green.Kernel G.g x T P (K x)) :
    GreenKernel E n D.π D.frames s μ (fun x y => K x y / (n.factorial : ℝ)) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  intro x
  obtain ⟨P, hk⟩ := hK x
  refine ⟨?_, fun y hy => (hk.regular hy).continuousWithinAt.div_const _, ?_, ?_⟩
  · rw [G.topPower_unique hs hμ G.topPower]
    exact (hk.finite.div_const _).smul_measure (by finiteness)
  · have he := G.integral_scaled hs hμ (K x) (fun _ => 1)
    simp only [mul_one] at he
    exact he.trans hk.zero_mass
  intro v h he
  obtain ⟨hv, hh⟩ := G.trace_iff.mp he
  rw [G.integral_scaled hs hμ, ← funext hh, G.probability_eq hs hμ]
  exact hk.row.test v hv

include G in
theorem green_unique (hs : s ≠ 0) (hμ : TopPower E n D.π D.frames s μ)
    {K K' : level D.π s → level D.π s → ℝ}
    (hK : GreenKernel E n D.π D.frames s μ K)
    (hK' : GreenKernel E n D.π D.frames s μ K') {x y} (hxy : x ≠ y) :
    K x y = K' x y := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  let := G.power_open hs hμ
  have : IsFiniteMeasure μ := by
    rw [G.topPower_unique hs hμ G.topPower]
    have : IsFiniteMeasure G.volume := by unfold MetricFibre.volume; infer_instance
    constructor
    rw [smul_apply, smul_eq_mul]
    finiteness
  have hy := isClosed_singleton.isOpen_compl.mem_nhds
    (show y ∈ ({x} : Set (level D.π s))ᶜ from hxy.symm)
  exact (G.row hs hμ hK x).unique (G.row hs hμ hK' x)
    ((hK x).2.1.continuousAt hy) ((hK' x).2.1.continuousAt hy)

end MetricFibre
end SmallEigenvalues
