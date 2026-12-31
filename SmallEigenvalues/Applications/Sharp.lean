module

public import SmallEigenvalues.Applications.Poisson

/-!
# Sharpness of the Poisson and Green estimates

On a fibre with first positive eigenvalue λ, take f = λ u for a
corresponding eigenfunction. The normalized Poisson solution is u,
and the ratio of the two sup norms is exactly 1 / λ. Shifting a
Green kernel bounded below by −R would bound this ratio by R times
the volume. The upper spectral estimate gives the converse bounds
when there is at least one nonzero small eigenvalue.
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
theorem inverse_mode (hn : 0 < n) {s : ℂ} (hs : s ≠ 0) (ht : ‖s‖ < 1)
    {μ} (hμ : TopPower E n D.π D.frames s μ) :
    ∃ f u : level D.π s → ℝ, Continuous f ∧ (∫ x, f x ∂μ) = 0 ∧
      WeakPoisson E n D.π D.frames s μ f u ∧ 0 < sSup (range fun x => |f x|) ∧
      sSup (range fun x => |f x|) =
        frequency E n D.π D.frames s 1 * sSup (range fun x => |u x|) := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  rw [G.realizes.frequency_eq hn]
  let a := Spectral.eigenvalue G.g 1
  obtain ⟨ha, u, hu⟩ := Spectral.positive_eigenfunction G.g hn (k := 1) one_pos
  let f := fun x => a * u x
  have hf : Continuous f := continuous_const.mul hu.1.continuous
  have hz : (∫ x, f x ∂G.g.volume) = 0 := by
    rw [show f = fun x => a * u x from rfl, integral_const_mul, hu.mean_zero ha.ne', mul_zero]
  have hm := (G.zero_iff hs hμ).mpr hz
  have h : Poisson.Strong G.g f u := by
    refine ⟨hu.1, hu.mean_zero ha.ne', fun x => ?_⟩
    rw [hu.2.2, average_eq, hz, smul_zero, zero_sub, neg_mul]
  refine ⟨f, u, hf, hm, (G.weak_iff hs hμ hm).mpr (h.weak hf), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hu.2.1
    apply lt_of_lt_of_le _ (le_csSup (isCompact_range hf.abs).bddAbove (mem_range_self x))
    exact abs_pos.mpr (mul_ne_zero ha.ne' hx)
  · obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.1.continuous.abs.continuousOn
    have hu' : IsGreatest (range fun x => |u x|) |u x| :=
      ⟨mem_range_self _, by rintro _ ⟨y, rfl⟩; exact hx (mem_univ y)⟩
    have hf' : IsGreatest (range fun x => |f x|) |f x| := by
      refine ⟨mem_range_self _, ?_⟩
      rintro _ ⟨y, rfl⟩
      simp only [f, abs_mul, abs_of_pos (show 0 < a from ha)]
      exact mul_le_mul_of_nonneg_left (hx (mem_univ y)) ha.le
    rw [hf'.csSup_eq, hu'.csSup_eq, show f x = a * u x from rfl, abs_mul,
      abs_of_pos (show 0 < a from ha)]

/-- A smooth right hand side witnesses the full logarithmic loss in
the operator norm on each smooth fibre of the half-disc. -/
theorem poisson_sharp (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∃ f u : level D.π s → ℝ, Continuous f ∧ (∫ x, f x ∂μ) = 0 ∧
        WeakPoisson E n D.π D.frames s μ f u ∧ 0 < sSup (range fun x => |f x|) ∧
        c * |Real.log ‖s‖| * sSup (range fun x => |f x|) ≤ sSup (range fun x => |u x|) := by
  obtain ⟨_, C, _, hC, hw⟩ := D.bounds hn
  refine ⟨C⁻¹, inv_pos.mpr hC, fun s hs ht μ hμ => ?_⟩
  obtain ⟨f, u, hf, hz, h, hp, he⟩ := inverse_mode D hn hs (half_lt_one ht) hμ
  refine ⟨f, u, hf, hz, h, hp, ?_⟩
  have hl := (hw s (norm_pos_iff.mpr hs) ht 1 one_pos).2 hN
  have ha := (fibre_spectrum D hn s (norm_pos_iff.mpr hs) (half_lt_one ht)).2.1 1 one_pos
  have hu := pos_of_mul_pos_right (hp.trans_eq he) ha.le
  have ht' := abs_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs) (half_lt_one ht)).ne
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hu.le)
    (mul_pos (inv_pos.mpr hC) ht').le).trans_eq ?_
  field_simp

/-- No uniform improvement of the logarithmic Green lower bound is
possible when positive small eigenvalues occur. This statement uses
only off-diagonal values and holds for every representative. -/
theorem green_sharp (hn : 0 < n) (hN : 2 ≤ Central.count E D.π) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∃ x y, x ≠ y ∧ K x y < -c * |Real.log ‖s‖| := by
  obtain ⟨V, hv, hc⟩ := fibre_volume D (D.kahler.relative n D.π)
  obtain ⟨c, hc', hw⟩ := poisson_sharp D hn hN
  refine ⟨c / 2 / V, by positivity, fun s hs ht μ hμ K hK => ?_⟩
  have hm := (hc s hs (half_lt_one ht)).2 μ hμ
  let : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  by_contra! hb
  obtain ⟨_, _, _, _, _, he, _⟩ := green_function D hn hs (half_lt_one ht) hμ
  have hr : ∀ J, GreenKernel E n D.π D.frames s μ J →
      ∀ x y, x ≠ y → -(c / 2 / V * |Real.log ‖s‖|) ≤ J x y := by
    intro J hJ x y hxy
    rw [he J hJ x y hxy, ← he K hK x y hxy, ← neg_mul]
    exact hb x y hxy
  obtain ⟨f, u, hf, hz, hu, hp, hl⟩ := hw s hs ht μ hμ
  have ha := (poisson_of_green D hn hs (half_lt_one ht) hμ
    (by positivity) hr f hf hz).2 u hu
  rw [Measure.real, hm, ENNReal.toReal_ofReal hv.le, mul_right_comm (c / 2 / V), div_mul_cancel₀ _ hv.ne'] at ha
  have ht' := abs_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs) (half_lt_one ht)).ne
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (half_lt_self hc') ht') hp).not_ge
    (hl.trans ha)

end SmallEigenvalues
