module

public import SmallEigenvalues.Sobolev.Density
public import SmallEigenvalues.Sobolev.Potential
import SmallEigenvalues.Poisson.Approximation

/-!
# The local weak Sobolev estimate

The small-radius lower volume bound is only pointwise. First take
one admissible radius per centre, then use continuity and monotonicity
of the truncated potential to get a single radius on the compact level
set. Fubini and the upper growth estimate finish the argument.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Sobolev

open Fibre

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : E → ℝ} {z : M → E} {x y : M} {U : Set E} {W V : Set M} {K r : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {B : ℝ} {S : Set M}

namespace Patch

variable (h : Patch g φ U z W K)
include h

theorem pointwise (hx : x ∈ W) (hu : Smooth n u) (hp : ∀ y, 0 ≤ u y)
    (hw : tsupport u ⊆ W) (ho : ∀ᶠ y in 𝓝 x, 1 ≤ u y) :
    ∃ r : ℝ, 0 < r ∧ densityFactor n K ≤ meanFactor n K *
      ∫ y, grad g u y * kernel (2 * n) z r x y ∂g.volume := by
  obtain ⟨V, hV, hv, hvx⟩ := mem_nhds_iff.mp (inter_mem (h.domain.mem_nhds hx) ho)
  obtain ⟨δ, hδ, hd⟩ := density_lower h.dim (h.immersion _ hx) h.bound (h.maps hx) (hv.mem_nhds hvx)
  have hc := correction_pos h.dim h.bound.pos
  let r := min δ ((1 / 2) / correction n K)
  have hr : 0 < r := by unfold r; positivity
  have hs : correction n K * r ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)
  refine ⟨r, hr, le_of_mul_le_mul_right ?_ (pow_pos hr (2 * n))⟩
  rw [mul_right_comm (meanFactor n K)]
  exact (hd r hr (min_le_left _ _)).trans (h.mean hx hr hs hu hp hw hv
    (fun _ h' => (hV h').1) (fun _ hy => (hV hy.1).2))

theorem level_radius (ha : IsCompact S) (hs : S ⊆ W) (hu : Smooth n u)
    (hp : ∀ y, 0 ≤ u y) (hw : tsupport u ⊆ W) (ho : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, 1 ≤ u y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, densityFactor n K / 2 ≤ meanFactor n K *
      ∫ y, grad g u y * kernel (2 * n) z r x y ∂g.volume := by
  let F := fun (r : ℝ) (x : M) => meanFactor n K *
    ∫ y, grad g u y * kernel (2 * n) z r x y ∂g.volume
  have h₁ (r : ℝ) (hr : 0 < r) : Continuous (F r) := by
    let p : C(M × M, ℝ) :=
      ⟨fun v => grad g u v.2 * kernel (2 * n) z r v.1 v.2,
        ((grad_cont g hu).comp continuous_snd).mul (kernel_cont _ h.coord hr)⟩
    exact ((Poisson.continuous_integral g).comp p.curry.continuous).const_mul _
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ S, 0 < r → densityFactor n K / 2 ≤ F r x := by
    apply ha.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨r, hr, ht⟩ := h.pointwise (hs hx) hu hp hw (ho _ hx)
    have hlt : densityFactor n K / 2 < F r x :=
      lt_of_lt_of_le (half_lt_self (densityFactor_pos _ h.bound.pos)) ht
    have hj := (h₁ r hr).continuousAt.preimage_mem_nhds (lt_mem_nhds hlt)
    filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds hr),
      continuousAt_snd.preimage_mem_nhds hj] with w hw₁ hw₂ hw₀
    change w.1 < r at hw₁
    change densityFactor n K / 2 < F r w.2 at hw₂
    refine hw₂.le.trans (mul_le_mul_of_nonneg_left ?_ (meanFactor_pos _ h.bound.pos).le)
    have hi (b : ℝ) (hb : 0 < b) :=
      Poisson.integrable g ((grad_cont g hu).mul (kernel_cont_right (2 * n) h.coord hb w.2))
    exact integral_mono (hi r hr) (hi w.1 hw₀) fun y =>
      mul_le_mul_of_nonneg_left (kernel_mono _ _ hw₀ hw₁.le _ _) (grad_nonneg _ _ _)
  obtain ⟨r, h0, hx⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ)) he)).exists
  exact ⟨r, h0, fun x hx' => hx _ hx' h0⟩

theorem fubini (hr : 0 < r) (hv : IsOpen V) (hb : 0 < B) (hg : Growth g.volume z V (2 * n) B)
    (ha : MeasurableSet S) (hs : S ⊆ V) (hm : 0 < g.volume.real S)
    (hu : Smooth n u) (hw : tsupport u ⊆ V)
    (hl : ∀ x ∈ S, densityFactor n K / 2 ≤ meanFactor n K *
      ∫ y, grad g u y * kernel (2 * n) z r x y ∂g.volume) :
    g.volume.real S * (densityFactor n K / 2) ≤
      meanFactor n K * (((2 * B * 2 ^ (2 * n - 1) + 1) *
        g.volume.real S ^ ((↑(2 * n : ℕ) : ℝ)⁻¹)) * ∫ y, grad g u y ∂g.volume) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact (Space n) M
  let μ := g.volume
  let c := 2 * B * 2 ^ (2 * n - 1) + 1
  let m := μ.real S ^ ((↑(2 * n : ℕ) : ℝ)⁻¹)
  let f (x y : M) := grad g u y * kernel (2 * n) z r x y
  have hc : Continuous (Function.uncurry f) :=
    ((grad_cont g hu).comp continuous_snd).mul (kernel_cont _ h.coord hr)
  have hi : Integrable (Function.uncurry f) ((μ.restrict S).prod μ) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := integral_mono_ae (integrable_const (densityFactor n K / 2))
    (hi.integral_prod_left.const_mul (meanFactor n K)) ((ae_restrict_mem ha).mono hl)
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, integral_const_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (meanFactor_pos _ h.bound.pos).le)
  change (∫ x in S, ∫ y, f x y ∂μ ∂μ) ≤ c * m * ∫ y, grad g u y ∂μ
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_mono hi.integral_prod_right ((Poisson.integrable g (grad_cont g hu)).const_mul _)
  intro y
  change (∫ x in S, grad g u y * kernel (2 * n) z r x y ∂μ) ≤ _
  simp_rw [kernel_comm (2 * n) z r _ y, integral_const_mul]
  by_cases hy : y ∈ V
  · have hn := h.dim
    rw [mul_comm (c * m)]
    exact mul_le_mul_of_nonneg_left (potential h.coord (by omega) hv hb hg hy ha hs hm hr)
      (grad_nonneg _ _ _)
  · have he : u =ᶠ[𝓝 y] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport u from fun e => hy (hw e))
    simp [grad_zero g he]

end Patch

end SmallEigenvalues.Sobolev
