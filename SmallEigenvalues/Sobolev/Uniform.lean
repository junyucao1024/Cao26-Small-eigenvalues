module

public import SmallEigenvalues.Sobolev.Estimate
public import SmallEigenvalues.Volume.Constancy

/-!
# Uniform Sobolev on the smooth fibres

Following the local argument of Tosatti, Lemma 3.2, and Di Nezza,
Guedj and Guenancia, Proposition 3.8, the constants are chosen on a
finite cover of the compact inverse image of the closed half-disc.
The localized submanifold estimate is proved in `Patch.local_sobolev`.
The proof does not use a resolution, a spectral gap or a Green estimate.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory UniformSkoda.Snc
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {s : ℂ}
    {D : Degeneration E X n}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

/-- A single squared constant works in every realization of every
regular fibre in the punctured closed half-disc. -/
theorem uniform (D : Degeneration E X n) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 → ∀ G : MetricFibre D s,
      let := G.atlas
      let := G.manifold
      let := G.compact
      Holds G.g C := by
  classical
  let : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨T, ht, hv⟩ := FibreVolume.constant (D.kahler.relative n D.π)
  let U (P : Ambient D) := P.region 1
  have hc : D.π ⁻¹' closedBall 0 (1 / 2) ⊆ ⋃ P, U P := by
    intro x _
    obtain ⟨P, rfl⟩ := Ambient.exists_at D hn x
    exact mem_iUnion.mpr ⟨P, P.centre_mem⟩
  obtain ⟨I, hi⟩ := (D.proper _ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).elim_finite_subcover
    U (fun P => P.region_open 1) hc
  choose C hc he using fun P : Ambient D => P.estimate hn ht
  let b := 1 + ∑ P ∈ I, C P
  have hb : 0 < b := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun P _ => (hc P).le)
  have hν := exponent_pos hn
  refine ⟨b ^ (exponent n)⁻¹, by positivity, fun s hs hs' G => ?_⟩
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hm : G.volume.real univ ≤ T := by
    rw [Measure.real, hv s hs (hs'.trans_lt (by norm_num)) G, ENNReal.toReal_ofReal ht.le]
  dsimp only
  intro u hu
  let f (P : Ambient D) := P.cut P.inner s * u
  have hf (P : Ambient D) : Smooth n (f P) := ContMDiff.mul (P.inner_smooth G.realizes) hu
  have hp : 0 < 2 * exponent n := by positivity
  have hx (x : level D.π s) : |u x| ^ (2 * exponent n) ≤
      ∑ P ∈ I, |f P x| ^ (2 * exponent n) := by
    have hsx : x.val ∈ D.π ⁻¹' closedBall 0 (1 / 2) := by
      rw [mem_preimage, mem_closedBall_zero_iff, show D.π x.val = s from x.property]
      exact hs'
    obtain ⟨P, hP, h⟩ := mem_iUnion₂.mp (hi hsx)
    have hl : f P x = u x := by
      rw [show f P x = P.cut P.inner s x * u x from rfl,
        P.inner_one (show x ∈ P.zone s 1 from h), one_mul]
    exact (congrArg (fun a : ℝ => |a| ^ (2 * exponent n)) hl.symm).le.trans
      (Finset.single_le_sum (f := fun Q => |f Q x| ^ (2 * exponent n))
        (fun _ _ => by positivity) hP)
  have hj (P : Ambient D) (_ : P ∈ I) := moment_cont G.g (hf P).continuous hp.le
  have h₁ := integral_mono (moment_cont G.g hu.continuous hp.le) (integrable_finsetSum I hj) hx
  rw [integral_finsetSum _ hj] at h₁
  have h₂ : moment G.g u (2 * exponent n) ≤ b * energy G.g u ^ exponent n := by
    apply h₁.trans
    apply (Finset.sum_le_sum (s := I) (fun P _ => he P s G hm u hu)).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg (energy_nonneg G.g u) _)
  have ht' := Real.rpow_le_rpow (moment_nonneg _ _ _) h₂ (inv_nonneg.mpr hν.le)
  rwa [Real.mul_rpow hb.le (Real.rpow_nonneg (energy_nonneg _ _) _),
    ← Real.rpow_mul (energy_nonneg _ _), mul_inv_cancel₀ hν.ne', Real.rpow_one] at ht'

end SmallEigenvalues.Sobolev
