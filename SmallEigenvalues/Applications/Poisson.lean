module

public import SmallEigenvalues.Applications.Heat
public import SmallEigenvalues.Applications.Representation
public import SmallEigenvalues.Green.Shift
public import SmallEigenvalues.Applications.Moments

/-!
# Poisson and Green estimates in a degenerating Kähler family

The constants are chosen before the parameter, the datum and the
Green kernel. We allow arbitrary continuous data on an individual
smooth fibre, which includes restrictions of global continuous data.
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
theorem poisson_of_green (hn : 0 < n) {s : ℂ} (hs : s ≠ 0) (ht : ‖s‖ < 1)
    {μ} (hμ : TopPower E n D.π D.frames s μ) [IsFiniteMeasure μ] {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ K, GreenKernel E n D.π D.frames s μ K → ∀ x y, x ≠ y → -R ≤ K x y) :
      ∀ f : level D.π s → ℝ, Continuous f → (∫ x, f x ∂μ) = 0 →
        (∃! u, WeakPoisson E n D.π D.frames s μ f u) ∧
        ∀ u, WeakPoisson E n D.π D.frames s μ f u →
          sSup (range fun x => |u x|) ≤
            R * μ.real univ * sSup (range fun x => |f x|) := by
  obtain ⟨G⟩ := D.metric hs ht
  let := G.compact
  let := G.connected
  obtain ⟨K, hK, h₀, _, _, _, h⟩ := green_function D hn hs ht hμ
  have hpos := Green.extend_lower hR h₀ (hb K hK)
  intro f hf hz
  obtain ⟨hu, he⟩ := h f hf hz
  refine ⟨⟨_, hu, fun v hv => funext (he v hv)⟩, fun v hv => ?_⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x, rfl⟩
  simp only [he v hv x]
  exact Green.shifted_abs (hK x).1 (hK x).2.2.1 (hpos x) hf hz
    (fun y => le_csSup (isCompact_range hf.abs).bddAbove (mem_range_self y))

/-- The inverse of the positive Laplacian, with its mean set to zero.
We use the weak equation for continuous data. -/
theorem poisson_estimate (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ f : level D.π s → ℝ, Continuous f → (∫ x, f x ∂μ) = 0 →
        (∃! u, WeakPoisson E n D.π D.frames s μ f u) ∧
        ∀ u, WeakPoisson E n D.π D.frames s μ f u →
          sSup (range fun x => |u x|) ≤
            C * |Real.log ‖s‖| * sSup (range fun x => |f x|) := by
  obtain ⟨V, hv, hc⟩ := fibre_volume D (D.kahler.relative n D.π)
  obtain ⟨C, hC, h⟩ := green_lower D hn
  refine ⟨C * V, mul_pos hC hv, fun s hs ht μ hμ => ?_⟩
  have hm := (hc s hs (half_lt_one ht)).2 μ hμ
  let : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have hb := poisson_of_green D hn hs (half_lt_one ht) hμ
    (show 0 ≤ C * |Real.log ‖s‖| by positivity)
    (fun K hK x y hxy => by rw [← neg_mul]; exact h s hs ht μ hμ K hK x y hxy)
  rw [Measure.real, hm, ENNReal.toReal_ofReal hv.le, mul_right_comm C] at hb
  exact hb

/-- An auxiliary Poisson proof of the lower bound for a Green function
normalized with respect to the top wedge power. -/
theorem green_lower_via_poisson (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      ∀ μ, TopPower E n D.π D.frames s μ →
      ∀ K, GreenKernel E n D.π D.frames s μ K →
      ∀ x y, x ≠ y → -C * |Real.log ‖s‖| ≤ K x y := by
  obtain ⟨α, A, ha, hA, hw⟩ := D.moments
  obtain ⟨V, hv, hc⟩ := fibre_volume D (D.kahler.relative n D.π)
  refine ⟨6 / gapConstant n α A / V, div_pos (div_pos (by norm_num) (gapConstant_pos hn ha _)) hv,
    fun s hs hs' μ hμ K hK x y hxy => ?_⟩
  obtain ⟨G⟩ := D.metric hs (half_lt_one hs')
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  have H : Poisson.Control G.g (logLength s) α A :=
    ⟨hn, log_pos hs (half_lt_one hs'), ha, hA, (hw s hs hs').2 G⟩
  have hm := (hc s hs (half_lt_one hs')).2 μ hμ
  let : IsFiniteMeasure μ := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  let := G.power_open hs hμ
  have he (f : level D.π s → ℝ) : (⨍ z, f z ∂G.g.volume) = ⨍ z, f z ∂μ := by
    change (∫ z, f z ∂normalizedMeasure G.volume) = ∫ z, f z ∂normalizedMeasure μ
    rw [G.probability_eq hs hμ]
  have h := H.row_lower (G.row hs hμ hK x) he
    ((hK x).2.1.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hxy.symm))
  rw [Measure.real, hm, ENNReal.toReal_ofReal hv.le] at h
  rw [abs_log_eq hs (half_lt_one hs')]
  convert h using 1
  ring

end SmallEigenvalues
