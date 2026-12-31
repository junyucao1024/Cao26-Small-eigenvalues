module

public import SmallEigenvalues.Sobolev.Uniform
public import SmallEigenvalues.Applications.Trace

/-!
# Uniform Sobolev inequality for the degenerating family

This is the estimate in the proof of the Green function bound, in
the normalization of the manuscript. Smoothness, the real differential
and the volume are all specified in holomorphic parameters.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal ComplexOrder

namespace SmallEigenvalues

open Fibre

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {n : ℕ}
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (D : Degeneration E X n)

/-- Squared norm of the real differential, tested in every holomorphic
fibre coordinate. In the complex trace convention this is twice the
squared length of the (1,0) part. -/
@[expose] def RealGradientSq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] (n : ℕ) (π : X → ℂ)
    (F : Set (Frame X)) (s : ℂ) (u e : level π s → ℝ) : Prop :=
  ∀ (q : Space n → level π s) (z : Space n), Param E q z →
    ∀ V ∈ F, (q z).val ∈ V.domain →
      ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef ∧
        LeviMatrix (V.pot ∘ Subtype.val ∘ q) z A ∧
        let L := fderiv ℝ (u ∘ q) z
        let d := fun i => (((L (EuclideanSpace.single i 1) : ℂ) -
          Complex.I * L (Complex.I • EuclideanSpace.single i 1)) / (2 : ℕ))
        e (q z) = (2 : ℕ) * (A⁻¹ * Matrix.vecMulVec d (star d)).trace.re

namespace MetricFibre

open ContinuousAlternatingMap

variable {D} {s : ℂ} (G : MetricFibre D s) {u e : level D.π s → ℝ}

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] in
theorem gradient_iff :
    let := G.atlas
    let := G.manifold
    Smooth n u → (RealGradientSq E n D.π D.frames s u e ↔
      e = fun x => 2 * G.g.gradNormSq u x) := by
  let := G.atlas
  let := G.manifold
  dsimp only
  intro hu
  have h₀ : RealGradientSq E n D.π D.frames s u (fun x => 2 * G.g.gradNormSq u x) := by
    intro q z hq V hv hm
    obtain ⟨hd, he⟩ := G.realizes.pull_potential hq hv hm
    obtain ⟨L, hL⟩ := G.realizes.exists_equiv hq
    have hl := G.realizes.pull_gradient hq hu
    rw [← hL] at he hl
    refine ⟨_, (isPositive_iff.mp (G.realizes.pull_positive hq hv hm)).2,
      leviMatrix_ddbar (hd.of_le (by simp)), ?_⟩
    have hh : relTrace (ddbar (V.pot ∘ Subtype.val ∘ q) z)
        (dWedgeDBar (fderiv ℝ (u ∘ q) z)) = G.g.gradNormSq u (q z) := by
      change dWedgeDBar (fderiv ℝ (u ∘ q) z) = _ at hl
      rw [he, hl, relTrace_compContinuousLinearMap (G.g.isPositive _).1 (isNonneg_mdWedgeDBar _ _).1 L]
      rfl
    dsimp only
    rw [← hh]
    unfold relTrace
    rw [coeffMatrix_dWedgeDBar]
    norm_num
    congr 5
    funext i
    simp
  refine ⟨fun h => ?_, fun h => h.symm ▸ h₀⟩
  funext x
  obtain ⟨V, hv, hm⟩ := G.realizes.cover x
  let χ := extChartAt 𝓘(ℝ, Space n) x
  have hq : Param E χ.symm (χ x) := G.realizes.param _
  have he : χ.symm (χ x) = x := χ.left_inv (mem_extChartAt_source _)
  have hm' : (χ.symm (χ x)).val ∈ V.domain := by rw [he]; exact hm
  have hd := (G.realizes.pull_potential hq hv hm').1.of_le (m := 2) (by simp)
  obtain ⟨A, _, ha, he₁⟩ := h _ _ hq _ hv hm'
  obtain ⟨B, _, hb, he₂⟩ := h₀ _ _ hq _ hv hm'
  rw [ha.eq hd] at he₁
  rw [hb.eq hd] at he₂
  simpa only [he] using he₁.trans he₂.symm

end MetricFibre

open SmallEigenvalues.Sobolev

omit [SecondCountableTopology X] in
theorem MetricFibre.sobolev {D : Degeneration E X n} (hn : 0 < n)
    {s : ℂ} (G : MetricFibre D s) (hs : s ≠ 0)
    {μ} (hμ : TopPower E n D.π D.frames s μ) {C_Sob : ℝ}
    (H : let := G.atlas
         let := G.manifold
         let := G.compact
         Holds G.g (C_Sob ^ 2)) :
      ∀ u : level D.π s → ℝ,
        (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
          ContDiffAt ℝ ∞ (u ∘ q) z) →
        ∃! e : level D.π s → ℝ, RealGradientSq E n D.π D.frames s u e ∧
          let ν : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)
          (∫ x, |u x| ^ ((2 : ℕ) * ν) ∂μ) ^ ν⁻¹ ≤
            C_Sob ^ 2 * ((∫ x, e x ∂μ) + ∫ x, |u x| ^ 2 ∂μ) := by
  intro u hu
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hv : Smooth n u := fun x => contMDiffAt_iff_source.mpr
    (hu _ _ (G.realizes.param x)).contMDiffAt.contMDiffWithinAt
  let e := fun x => 2 * G.g.gradNormSq u x
  refine ⟨e, ⟨(G.gradient_iff hv).mpr rfl, ?_⟩, fun f hf => (G.gradient_iff hv).mp hf.1⟩
  change (∫ x, |u x| ^ ((2 : ℕ) * exponent n) ∂μ) ^ (exponent n)⁻¹ ≤ _
  simp only [G.integral_power hs hμ, Nat.cast_ofNat, sq_abs, e]
  change ((n.factorial : ℝ) * moment G.g u (2 * exponent n)) ^ (exponent n)⁻¹ ≤
    C_Sob ^ 2 * ((n.factorial : ℝ) * (∫ x, 2 * G.g.gradNormSq u x ∂G.g.volume) +
      n.factorial * ∫ x, u x ^ 2 ∂G.g.volume)
  have ha : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have ht := Real.rpow_le_rpow_of_exponent_le ha
    (inv_le_one_of_one_le₀ (exponent_gt hn).le)
  rw [Real.rpow_one] at ht
  rw [Real.mul_rpow (by positivity) (moment_nonneg _ _ _), integral_const_mul]
  refine (mul_le_mul ht (H u hv)
    (Real.rpow_nonneg (moment_nonneg _ _ _) _) (by positivity)).trans ?_
  have hj : 0 ≤ (∫ x, G.g.gradNormSq u x ∂G.g.volume) :=
    integral_nonneg (G.g.gradNormSq_nonneg _)
  unfold energy
  linarith only [mul_nonneg (sq_nonneg C_Sob) (mul_nonneg (zero_le_one.trans ha) hj)]

/-- With the top wedge power and the real gradient, on all smooth
real functions. The constant is fixed before the parameter and the
function. The real energy density in the statement is unique. -/
theorem uniform_sobolev (hn : 0 < n) :
    ∃ C_Sob : ℝ, 0 < C_Sob ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ u : level D.π s → ℝ,
        (∀ (q : Space n → level D.π s) (z : Space n), Param E q z →
          ContDiffAt ℝ ∞ (u ∘ q) z) →
        ∃! e : level D.π s → ℝ, RealGradientSq E n D.π D.frames s u e ∧
          let ν : ℝ := if n = 1 then 2 else (n : ℝ) / (n - 1)
          (∫ x, |u x| ^ ((2 : ℕ) * ν) ∂μ) ^ ν⁻¹ ≤
            C_Sob ^ 2 * ((∫ x, e x ∂μ) + ∫ x, |u x| ^ 2 ∂μ) := by
  obtain ⟨C, hc, H⟩ := Sobolev.uniform D hn
  refine ⟨√C, Real.sqrt_pos.mpr hc, fun s hs hs' μ hμ => ?_⟩
  obtain ⟨G⟩ := D.metric hs (hs'.trans_lt (by norm_num))
  let := G.atlas
  let := G.manifold
  let := G.compact
  exact G.sobolev hn hs hμ (by rw [Real.sq_sqrt hc.le]; exact H s hs hs' G)

end SmallEigenvalues
