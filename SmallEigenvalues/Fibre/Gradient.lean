module

public import SmallEigenvalues.Fibre.Restriction
import CalabiYau.Geometry.Complex.Forms.Positive

/-!
# First derivatives in an ambient chart

The energy tensor on a fibre is evaluated on a tangent vector and its
multiple by i. Computing both the tensor and the restricted metric in
the same ambient coordinates removes any dependence on the size of the
transition from the preferred graph chart.
-/

public section
noncomputable section

open Set Filter Metric ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Fibre

variable {n : ℕ}

theorem wedge_eval (L : Space n →L[ℝ] ℝ) (v : Space n) :
    dWedgeDBar L ![v, Complex.I • v] = (L (Complex.I • v) ^ 2 + L v ^ 2) / 2 := by
  change ((1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    ((L.comp (Complex.I • ContinuousLinearMap.id ℝ (Space n))).smulRight
      (ofSubsingleton ℝ (Space n) ℝ (0 : Fin 1) L))) ![v, Complex.I • v] = _
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.removeNth, smul_smul,
    Complex.I_mul_I]
  ring

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {S : Family E X I (n + 1)}
    {t : ℂ} [Nearby S t] {P : S.Polydisc} {x : S.fibre t}
    {z : Ambient P.p P.q} {f : X → ℝ}

theorem induced_length (h : S.KahlerPotentials) (hz : z ∈ ball 0 1)
    (hx : P.map z = x.val) (v : Space n) :
    (induced h t) x ![v, Complex.I • v] =
      2 * h.metric.lengthSq P z (fderiv ℂ (toAmbient P x) (ec x x) v) := by
  obtain ⟨V, hv, hm⟩ := h.cover (P.map z)
  have hz' := ball_subset_closedBall hz
  have hV : ContDiffAt ℝ 2 (V.pot ∘ P.map) z := (h.smooth _ _ hv _ hz' hm).of_le (by simp)
  change form h t x _ = _
  rw [form_eq h hv (hx ▸ hm)]
  change mddbar n (fun y : S.fibre t => V.pot y.val) x _ = _
  rw [mddbar_pull hz hx hV, h.length_eq P hz' hv hm]
  ring_nf
  rfl

theorem diff_pull (hz : z ∈ ball 0 1) (hx : P.map z = x.val)
    (hf : DifferentiableAt ℝ (f ∘ P.map) z) :
    fderiv ℝ ((fun y : S.fibre t => f y.val) ∘ (ec x).symm) (ec x x) =
      (fderiv ℝ (f ∘ P.map) z).comp
        ((fderiv ℂ (toAmbient P x) (ec x x)).restrictScalars ℝ) := by
  have ht := (analytic_toAmbient hz hx).differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [(pull_chart hz hx f).fderiv_eq, ← toAmbient_self hz hx]
  rw [← toAmbient_self hz hx] at hf
  exact (hf.hasFDerivAt.comp _ ht).fderiv

theorem energy_form_bound (hz : z ∈ ball 0 1) (hx : P.map z = x.val)
    (hf : DifferentiableAt ℝ (f ∘ P.map) z) (v : Space n) :
    mdWedgeDBar n (fun y : S.fibre t => f y.val) x ![v, Complex.I • v] ≤
      ‖fderiv ℝ (f ∘ P.map) z‖ ^ 2 * ‖fderiv ℂ (toAmbient P x) (ec x x) v‖ ^ 2 := by
  let L := fderiv ℝ (f ∘ P.map) z
  let u := fderiv ℂ (toAmbient P x) (ec x x) v
  have hh (u : Ambient P.p P.q) : L u ^ 2 ≤ ‖L‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm u) 2
  have hi := hh (Complex.I • u)
  rw [norm_smul, Complex.norm_I, one_mul] at hi
  unfold mdWedgeDBar
  rw [wedge_eval, diff_pull hz hx hf]
  change (L (fderiv ℂ (toAmbient P x) (ec x x) (Complex.I • v)) ^ 2 + L u ^ 2) / 2 ≤
    ‖L‖ ^ 2 * ‖u‖ ^ 2
  rw [map_smul]
  linarith only [hi, hh u]

theorem gradient_bound (h : S.KahlerPotentials) (P : S.Polydisc) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℂ, ∀ [Nearby S t], ∀ x : S.fibre t, ∀ z ∈ ball 0 1,
      P.map z = x.val → ∀ f : X → ℝ, DifferentiableAt ℝ (f ∘ P.map) z →
        (induced h t).gradNormSq (fun y : S.fibre t => f y.val) x ≤
          C * ‖fderiv ℝ (f ∘ P.map) z‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := h.metric.bounds P
  have hB' := zero_lt_one.trans_le hB
  refine ⟨1 + n * (B / 2), by positivity, ?_⟩
  intro t ht x z hz hx f hf
  let α := mdWedgeDBar n (fun y : S.fibre t => f y.val) x
  let g := induced h t
  let c := (B / 2) * ‖fderiv ℝ (f ∘ P.map) z‖ ^ 2
  have hα : α.IsOneOne := (isNonneg_mdWedgeDBar _ _).1
  have hg : (c • g x - α).IsNonneg := by
    refine ⟨((g.isPositive x).1.smul c).sub hα, fun v => sub_nonneg.mpr ?_⟩
    change α ![v, Complex.I • v] ≤ c * ((induced h t) x ![v, Complex.I • v])
    rw [induced_length h hz hx]
    apply (energy_form_bound hz hx hf v).trans
    apply (mul_le_mul_of_nonneg_left (hb z (ball_subset_closedBall hz) _).1 (sq_nonneg _)).trans_eq
    unfold c
    ring
  apply (relTrace_le_of_isNonneg_smul_sub (g.isPositive x) hα hg).trans
  unfold c
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end SmallEigenvalues.Fibre
