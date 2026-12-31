module

public import SmallEigenvalues.Green.Potentials

/-!
# The limiting kernel away from the pole

Pointwise convergence plus control of oscillation gives locally
uniform convergence there. The bound on the integral of the absolute
value passes to the limit by Fatou's lemma.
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

structure Kernel (g : KahlerForm n M) (x : M) (T : ℝ) (P : ℕ → M → ℝ)
    (k : M → ℝ) : Prop extends Potentials g x T P where
  dim : 0 < n
  diagonal : k x = 0
  limit : ∀ y, y ≠ x → Tendsto (fun i => P i y) atTop (𝓝 (k y))

theorem kernel [ConnectedSpace M] {L α A : ℝ} (H : Poisson.Control g L α A) (x : M) :
    ∃ P k, Kernel g x (2 / gapConstant n α A * L) P k := by
  obtain ⟨P, hp⟩ := potentials H x
  have h (y : M) : ∃ t : ℝ, (y = x → t = 0) ∧
      (y ≠ x → Tendsto (fun i => P i y) atTop (𝓝 t)) := by
    by_cases hy : y = x
    · exact ⟨0, fun _ => rfl, fun h => (h hy).elim⟩
    obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (hp.cauchy H hy)
    exact ⟨t, fun h => (hy h).elim, fun _ => ht⟩
  choose k he hk using h
  exact ⟨P, k, hp, H.dim, he x rfl, hk⟩

namespace Kernel

variable (h : Kernel g x T P k)
include h

theorem regular (hy : y ≠ x) : ContinuousAt k y := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨V, hv, he⟩ := h.small_oscillation h.dim hy (half_pos hε)
  filter_upwards [hv, isClosed_singleton.isOpen_compl.mem_nhds
    (show y ∈ ({x} : Set M)ᶜ from hy)] with z hz hz'
  rw [Real.dist_eq]
  exact (le_of_tendsto ((h.limit z hz').sub (h.limit y hy)).abs
    (he.mono fun _ hi => (hi z hz).le)).trans_lt (half_lt_self hε)

theorem uniform (hc : IsCompact U) (hu : x ∉ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ U, |P i z - k z| ≤ ε := by
  let p := fun V : Set M => ∀ᶠ i in atTop, ∀ z ∈ V, |P i z - k z| ≤ ε
  refine hc.induction_on (p := p) (.of_forall fun _ _ hz => (notMem_empty _ hz).elim) ?_ ?_ ?_
  · intro V W hs h
    exact h.mono fun i hi z hz => hi z (hs hz)
  · intro V W hv hw
    exact (hv.and hw).mono fun i hi z hz => hz.elim (hi.1 z) (hi.2 z)
  intro y hy
  have hy' : y ≠ x := by rintro rfl; contradiction
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨V, hv, he⟩ := h.small_oscillation h.dim hy' hd
  refine ⟨V ∩ k ⁻¹' ball (k y) (ε / 3), mem_nhdsWithin_of_mem_nhds
    (inter_mem hv (h.regular hy' (ball_mem_nhds _ hd))), ?_⟩
  filter_upwards [he, h.limit y hy' (ball_mem_nhds _ hd)] with i hi hi' z hz
  have h₁ := hi z hz.1
  have h₂ : dist (P i y) (k y) < ε / 3 := hi'
  have h₃ : dist (k z) (k y) < ε / 3 := hz.2
  rw [Real.dist_eq] at h₂ h₃
  linarith [abs_sub_le (P i z) (P i y) (k z), abs_sub_le (P i y) (k y) (k z),
    abs_sub_comm (k z) (k y)]

theorem finite : Integrable k g.volume := by
  have ha : ∀ᵐ z ∂g.volume, z ≠ x := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using volume_singleton g h.dim x
  have ht : ∀ᵐ z ∂g.volume, Tendsto (fun i => P i z) atTop (𝓝 (k z)) :=
    ha.mono fun z hz => h.limit z hz
  have hm (i) : AEStronglyMeasurable (P i) g.volume :=
    (h.smooth i).continuous.aestronglyMeasurable
  have hk := aestronglyMeasurable_of_tendsto_ae _ hm ht
  have hb (i) : eLpNorm (P i) 1 g.volume ≤ ENNReal.ofReal T := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hm i),
      ← ofReal_integral_norm_eq_lintegral_eNorm (Poisson.integrable g (h.smooth i).continuous)]
    exact ENNReal.ofReal_le_ofReal (h.bound i)
  apply memLp_one_iff_integrable.mp
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
  exact (Lp.eLpNorm_le_of_ae_tendsto
    (.of_forall hb) hm hk ht).trans_lt ENNReal.ofReal_lt_top

end Kernel

end SmallEigenvalues.Green
