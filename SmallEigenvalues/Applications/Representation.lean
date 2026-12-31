module

public import SmallEigenvalues.Applications.Green

/-!
# Construction and representation on the punctured unit disc

Diagonal values are fixed at zero for the real-valued representative.
The equation itself determines the values everywhere off the diagonal.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Fibre

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X n)

omit [SecondCountableTopology X] in
/-- Existence, symmetry, joint continuity away from the diagonal,
uniqueness there, and representation of the normalized Poisson solution. -/
theorem green_function (hn : 0 < n) {s : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ < 1)
    {μ : Measure (level D.π s)} (hμ : TopPower E n D.π D.frames s μ) :
    ∃ K, GreenKernel E n D.π D.frames s μ K ∧ (∀ x, K x x = 0) ∧
      (∀ x y, K x y = K y x) ∧
      (∀ x y, x ≠ y → ContinuousAt (Function.uncurry K) (x, y)) ∧
      (∀ K', GreenKernel E n D.π D.frames s μ K' → ∀ x y, x ≠ y → K' x y = K x y) ∧
      ∀ f : level D.π s → ℝ, Continuous f → (∫ z, f z ∂μ) = 0 →
        WeakPoisson E n D.π D.frames s μ f (fun x => ∫ z, K x z * f z ∂μ) ∧
        ∀ u, WeakPoisson E n D.π D.frames s μ f u → ∀ x, u x = ∫ z, K x z * f z ∂μ := by
  obtain ⟨G⟩ := D.metric hs hs'
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  obtain ⟨α, A, H⟩ := G.control hn hs hs'
  choose P k hk using Green.kernel H
  have h : ∀ x, ∃ Q, Green.Kernel G.g x (2 / gapConstant n α A * logLength s) Q (k x) :=
    fun x => ⟨P x, hk x⟩
  have hK := G.green_of_kernel hs hμ h
  refine ⟨_, hK, fun x => by simp [(hk x).diagonal], fun x y => ?_,
    fun x y hxy => ?_, fun K' h' x y hxy => G.green_unique hs hμ h' hK hxy, ?_⟩
  · rw [(hk x).symmetric (hk y)]
  · exact (Green.Kernel.joint h hxy).div_const _
  intro f hf hz
  have hr (v) (hv : Poisson.Weak G.g f v) (x) :
      v x = ∫ z, k x z / (n.factorial : ℝ) * f z ∂μ :=
    ((G.integral_scaled hs hμ (k x) f).trans ((hk x).represents hf hv)).symm
  obtain ⟨u, hu, _⟩ := H.solution ⟨f, hf⟩
  refine ⟨?_, fun v hv => hr v ((G.weak_iff hs hμ hz).mp hv)⟩
  rw [← funext (hr u hu)]
  exact (G.weak_iff hs hμ hz).mpr hu

end SmallEigenvalues
