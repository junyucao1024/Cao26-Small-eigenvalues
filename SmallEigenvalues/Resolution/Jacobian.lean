module

public import SmallEigenvalues.Resolution.Parameters
public import SmallEigenvalues.Geometry.Change
public import SmallEigenvalues.Lower.Scale.Weight
import SmallEigenvalues.Semi.Levi

/-!
# Upper bound for the induced volume in a product chart

On compact subsets the Levi form of a smooth potential is bounded above
by the flat metric. Restricting this inequality to a graph gives a
determinant inequality independent of the slope. Multiplication by the
polar Jacobian restores the symmetric expression in all branches.
-/

public section
noncomputable section

open Set Filter Metric Matrix ContinuousAlternatingMap UniformSkoda UniformSkoda.TestFunction
open scoped ComplexOrder MatrixOrder ContDiff Topology

namespace SmallEigenvalues.ProductGraph

open Fibre Resolved

variable {p q n : ℕ} {φ : Ambient p q → ℝ} {K : Set (Ambient p q)}

theorem uniform_levi (hk : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v, levi φ x v ≤ C * ‖v‖ ^ 2 := by
  have hc : ContinuousOn (fun w : Ambient p q × Ambient p q => levi φ w.1 w.2)
      (K ×ˢ sphere 0 1) := fun _ h => (Semi.continuous_levi (hf _ h.1) _).continuousWithinAt
  obtain ⟨A, ha⟩ := (hk.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  refine ⟨max A 1, one_pos.trans_le (le_max_right _ _), fun x hx v => ?_⟩
  by_cases he : v = 0
  · simp [he, levi, second]
  have hn := norm_pos_iff.mpr he
  have hs : ‖v‖⁻¹ • v ∈ sphere (0 : Ambient p q) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have h := ha (x, _) ⟨hx, hs⟩
  change ‖levi φ x (‖v‖⁻¹ • v)‖ ≤ A at h
  rw [Real.norm_eq_abs, Semi.levi_smul, inv_pow] at h
  rw [mul_comm, ← inv_mul_le_iff₀ (by positivity)]
  exact ((le_abs_self _).trans h).trans (le_max_left _ _)

theorem metric_bound (hk : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 φ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v,
      c * (levi φ x v / 4) ≤ matrixLength 1 (coords v) := by
  obtain ⟨A, ha, h⟩ := uniform_levi hk hf
  obtain ⟨B, hb, hB⟩ := Scale.euclidean_bounds p q
  have hb' := zero_lt_one.trans_le hb
  refine ⟨4 / (A * B), by positivity, fun x hx v => ?_⟩
  rw [show 4 / (A * B) * (levi φ x v / 4) = (A * B)⁻¹ * levi φ x v by ring,
    inv_mul_le_iff₀ (by positivity), mul_assoc]
  exact (h x hx v).trans (mul_le_mul_of_nonneg_left (hB v).1 ha.le)

variable (h : p + q = n) {s : ℂ} {z : LogSpace p q}

/-- Cartesian parametrization with Euclidean domain. -/
@[expose] def embed (s : ℂ) : Space n → Ambient p q := cartesianFibre s ∘ split h

theorem embed_apply (s : ℂ) (z : LogSpace p q) :
    embed h s ((split h).symm z) = cartesianFibre s z := by
  rw [embed, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem analytic_embed (s : ℂ) {x : Space n} (hx : ∀ i, (split h x).1 i ≠ 0) :
    AnalyticAt ℂ (embed h s) x :=
  (analyticAt_cartesianFibre s hx).comp ((split h).analyticAt x)

theorem derivative_embed (s : ℂ) (hz : ∀ i, z.1 i ≠ 0) (v : Space n) :
    fderiv ℂ (embed h s) ((split h).symm z) v = differential h s z (cart n v) := by
  have hd : DifferentiableAt ℂ (cartesianFibre s) (split h ((split h).symm z)) := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (analyticAt_cartesianFibre s hz).differentiableAt
  rw [embed, fderiv_comp _ hd (split h).differentiableAt, ContinuousLinearEquiv.fderiv,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem length (s : ℂ) (hz : ∀ i, z.1 i ≠ 0)
    (hf : ContDiffAt ℝ 2 φ (cartesianFibre s z)) (v : Space n) :
    matrixLength (ddbar (φ ∘ embed h s) ((split h).symm z)).coeffMatrixᵀ (cart n v) =
      levi φ (cartesianFibre s z) (differential h s z (cart n v)) / 4 := by
  let x := (split h).symm z
  have hh : ContDiffAt ℂ 2 (embed h s) x :=
    (analytic_embed h s (x := x) (by rwa [show split h x = z from (split h).apply_symm_apply z])).contDiffAt
  have hg : ContDiffAt ℝ 2 φ (embed h s x) := by rwa [embed_apply]
  have ht := hg.comp x (hh.restrict_scalars ℝ)
  have he := ddbar_eval ht v
  rw [form_eval (isOneOne_ddbar ht), levi_comp hg hh, embed_apply, derivative_embed h s hz] at he
  linarith

theorem jacobian_bound (hk : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 φ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s ≠ 0 → ∀ z : LogSpace p q, (∀ i, z.1 i ≠ 0) →
      cartesianFibre s z ∈ K → (ddbar (φ ∘ embed h s) ((split h).symm z)).IsPositive →
      jacobian (φ ∘ embed h s) ((split h).symm z) * Scale.jac (cartesianFibre s z) ≤
        C * Scale.modelWeight s (cartesianFibre s z) := by
  obtain ⟨c, hc, hb⟩ := metric_bound hk hf
  refine ⟨2 ^ n / c ^ n, by positivity, fun s hs z hz hm hp => ?_⟩
  have hA := (isPositive_iff.mp hp).2.transpose
  have hB := pullGram_posDef Matrix.PosDef.one (injective h hs hz)
  have hd := Scale.det_lower hA hB hc (by
    intro v
    obtain ⟨v, rfl⟩ := (cart n).surjective v
    rw [length h s hz (hf _ hm), Scale.pullGram_length]
    exact hb _ hm _)
  rw [det_transpose, determinant h hs hz] at hd
  rw [← Scale.jac_graph hs (prod_cartesianFibre _ hz), ← mul_assoc, jacobian]
  apply mul_le_mul_of_nonneg_right _ (Scale.jac_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (c ^ n)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end SmallEigenvalues.ProductGraph
