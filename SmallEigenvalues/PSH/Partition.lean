module

public import SmallEigenvalues.PSH.Weak
public import SmallEigenvalues.Spectral.Combination

/-!
# Testing globally and recovering the canonical representative

A finite nonnegative partition of unity gives the weak inequality
for arbitrary positive probes. Local plurisubharmonic comparison
then recovers a pointwise inequality from an almost everywhere one.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace PshLines
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.PSH

open Fibre

variable {n : ℕ} {z : Space n} {U : Set (Space n)} {f : Space n → ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℂ, Space n) ω M] {g : KahlerForm n M} {u ψ : M → ℝ} {B : ℝ}

local notation "χ" => chartAt (Space n)

open Spectral

/-- The function admits the local corrected representatives. -/
@[expose] def LocalBounds (g : KahlerForm n M) (u : M → ℝ) (B : ℝ) :=
  ∀ x, ∃ P : Patch g u B, x ∈ P.domain

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem TraceLower.sum {ι : Type*} [Fintype ι] {v : ι → M → ℝ} (hu : Integrable u g.volume)
    (hv : ∀ i, Smooth n (v i)) (h : ∀ i, TraceLower g u B (v i)) :
    TraceLower g u B (∑ i, v i) := by
  have hm (i : ι) (_ : i ∈ Finset.univ) := Poisson.integrable g (hv i).continuous
  have hi (i : ι) (_ : i ∈ Finset.univ) :=
    Poisson.mul_integrable hu (g.contMDiff_laplacian (hv i)).continuous
  rw [TraceLower, laplacian_sum g Finset.univ hv, pair]
  simp only [Finset.sum_apply, Finset.mul_sum, integral_finsetSum _ hi, integral_finsetSum _ hm]
  exact Finset.sum_le_sum fun i _ => h i

theorem LocalBounds.trace (h : LocalBounds g u B) (hu : Integrable u g.volume)
    (hψ : Smooth n ψ) (hp : 0 ≤ ψ) : TraceLower g u B ψ := by
  classical
  have hc : (univ : Set M) ⊆ ⋃ P : Patch g u B, P.domain :=
    fun x _ => mem_iUnion.mpr (h x)
  obtain ⟨a, ha⟩ := isCompact_univ.elim_finite_subcover Patch.domain Patch.isOpen hc
  let W (i : a) := i.val.domain
  have hw : (univ : Set M) ⊆ ⋃ i : a, W i := by
    intro x hx
    obtain ⟨P, hm, hp⟩ := mem_iUnion₂.mp (ha hx)
    exact mem_iUnion.mpr ⟨⟨P, hm⟩, hp⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space n)
    isClosed_univ W (fun i => i.val.isOpen) hw
  let v := fun i : a => fun x => ρ i x * ψ x
  have hv (i) : Smooth n (v i) := by
    have mul : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) := contDiff_fst.mul contDiff_snd
    exact fun x => mul.comp_contMDiffAt (((ρ i).contMDiff x).prodMk_space (hψ x))
  have he (i : a) : TraceLower g u B (v i) :=
    i.val.weak hu (hv i) (fun x => mul_nonneg (ρ.nonneg i x) (hp x))
      (tsupport_mul_subset_left.trans (hρ i))
  have hs : (∑ i : a, v i) = ψ := by
    funext x
    have hx : ∑ i : a, ρ i x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
    simp only [v, Finset.sum_apply, ← Finset.sum_mul, hx, one_mul]
  exact hs ▸ TraceLower.sum hu hv he

theorem LocalBounds.pointwise (h : LocalBounds g u B) {C : ℝ}
    (ha : ∀ᵐ x ∂g.volume, u x ≤ C) (x : M) : u x ≤ C := by
  obtain ⟨P, hx⟩ := h x
  have hc : ContinuousOn (fun z => ((C + B * P.V z : ℝ) : EReal)) P.U :=
    continuous_coe_real_ereal.comp_continuousOn (continuousOn_const.add
      (continuousOn_const.mul (fun z hz => (P.regular z hz).continuousAt.continuousWithinAt)))
  have hm : ∀ᵐ z ∂volume.restrict P.U, (P.F z : EReal) ≤ ((C + B * P.V z : ℝ) : EReal) := by
    filter_upwards [ae_restrict_mem P.op.measurableSet, inverse_ae g P.c P.target ha] with z hz he
    rw [P.correct _ hz, EReal.coe_le_coe_iff]
    exact add_le_add_left he _
  have he := P.psh.le_of_ae_le P.op hc.upperSemicontinuousOn volume hm (χ P.c x) hx.2
  simpa only [P.corrected hx, EReal.coe_le_coe_iff, add_le_add_iff_right] using he

end SmallEigenvalues.PSH
