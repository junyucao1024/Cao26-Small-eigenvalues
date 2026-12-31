module

public import UniformSkoda.TestFunction.VolumeBoundLocal
public import CalabiYau.Mathlib.Analysis.Matrix.PosDef.EigenvalueBounds

/-!
# Comparing induced Hermitian determinants

Uniform equivalence in the ambient polydisc controls the determinants on
every tangent n-plane with the same constants. This allows us to keep a
single choice of dependent coordinate over an entire logarithmic scale.
-/

public section
noncomputable section

open Metric Matrix UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped ComplexOrder MatrixOrder

namespace SmallEigenvalues.Scale

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem pullGram_length (G : Matrix ι ι ℂ)
    (L : (Fin n → ℂ) →ₗ[ℂ] (ι → ℂ)) (v : Fin n → ℂ) :
    matrixLength (pullGram G L) v = matrixLength G (L v) := by
  let J := LinearMap.toMatrix' L
  change (star v ⬝ᵥ ((Jᴴ * G * J) *ᵥ v)).re = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [J, LinearMap.toMatrix'_mulVec, matrixLength]

theorem det_lower {A B : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hc : 0 < c)
    (h : ∀ v, c * matrixLength A v ≤ matrixLength B v) :
    c ^ n * A.det.re ≤ B.det.re := by
  have hsm : c • A ≤ B := by
    apply Matrix.le_iff.mpr
    have hh := hB.isHermitian.sub (hA.smul hc).isHermitian
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun v => Complex.le_def.mpr ⟨?_, ?_⟩⟩
    · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
        Complex.sub_re, Complex.zero_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact sub_nonneg.mpr (h v)
    · exact (hh.im_star_dotProduct_mulVec_self v).symm
  simpa only [Fintype.card_fin, RCLike.re_to_complex] using
    hA.pow_mul_det_le_det_of_smul_le hc.le hsm

variable {p q : ℕ} {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    (G : S.AmbientMetric) (P : S.Polydisc)

theorem euclidean_bounds (p q : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ v : Ambient p q,
      ‖v‖ ^ 2 ≤ B * matrixLength 1 (coords v) ∧ matrixLength 1 (coords v) ≤ B * ‖v‖ ^ 2 := by
  let J : Matrix (Option (Fin p) ⊕ Fin q) (Option (Fin p) ⊕ Fin q) ℂ := 1
  let Q := fun (_ : Unit) (v : Ambient p q) => matrixLength J (coords v)
  have he (k : Unit) : UniformSkoda.TestFunction.IsHermitian (Q k) :=
    isHermitian_matrixLength_comp Matrix.PosDef.one _ coords_injective
  have hc : Continuous (Function.uncurry Q) :=
    (continuous_matrixLength (fun _ : Unit => J) (fun _ _ => continuous_const)).comp
      (continuous_fst.prodMk (coords.continuous_of_finiteDimensional.comp continuous_snd))
  obtain ⟨B, hB, hb⟩ := uniform_metric_bounds Q hc he
  exact ⟨B, hB, hb ()⟩

/-- Compare the metric to the Euclidean one in both directions using
one reciprocal constant. -/
theorem gram_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall 0 1, ∀ v : Ambient P.p P.q,
      c * matrixLength 1 (coords v) ≤ G.lengthSq P z v ∧
      c * G.lengthSq P z v ≤ matrixLength 1 (coords v) := by
  obtain ⟨A, hA, ha⟩ := G.bounds P
  obtain ⟨B, hB, hb⟩ := euclidean_bounds P.p P.q
  have hA' := zero_lt_one.trans_le hA
  have hB' := zero_lt_one.trans_le hB
  refine ⟨(A * B)⁻¹, by positivity, fun z hz v => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  constructor
  · apply (hb v).2.trans
    rw [mul_comm A, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha z hz v).1 hB'.le
  · apply (ha z hz v).2.trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb v).1 hA'.le

theorem graph_det_bounds :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℂ, ∀ z ∈ P.graphDomain t,
      c * (pullGram 1 (P.graphLinear t z)).det.re ≤ (G.graphGram P t z).det.re ∧
      c * (G.graphGram P t z).det.re ≤ (pullGram 1 (P.graphLinear t z)).det.re := by
  obtain ⟨c, hc, hb⟩ := gram_bounds G P
  refine ⟨c ^ (d - 1), by positivity, fun t z hz => ?_⟩
  have hp := G.graphGram_posDef P hz
  have hq := pullGram_posDef Matrix.PosDef.one (P.graphLinear_injective hz)
  have h v := hb (P.graph t z) (ball_subset_closedBall (P.graph_mem hz))
    (fderiv ℂ (P.graph t) z v)
  constructor
  · refine det_lower hq hp hc fun v => ?_
    rw [Family.AmbientMetric.graphGram, pullGram_length, pullGram_length]
    exact (h v).1
  · refine det_lower hp hq hc fun v => ?_
    rw [Family.AmbientMetric.graphGram, pullGram_length, pullGram_length]
    exact (h v).2

end SmallEigenvalues.Scale
