module

public import SmallEigenvalues.Lower.Superlevel
public import CalabiYau.MongeAmpere.Operator
import CalabiYau.Geometry.Complex.Forms.Positive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The auxiliary Monge–Ampère comparison

Use the trace Laplacian, nonpositive at a maximum. Solve a smooth equation
whose normalized density is at least `(4/3) q^n` above the transition strip.
The trace of the solution there is at least a dimensional constant times
`q`. A maximum principle then compares the superlevel set with a sublevel
set of the normalized potential.
-/

public section
noncomputable section

open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace SmallEigenvalues

/-- The AM–GM gain for a mass ratio of 4/3. -/
@[expose] def traceGain (n : ℕ) : ℝ :=
  (n : ℝ) * ((4/3 : ℝ) ^ ((n : ℝ)⁻¹) - 1)

theorem traceGain_pos {n : ℕ} (hn : 0 < n) : 0 < traceGain n :=
  mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]

variable (n) in
/-- Real scalar smoothness on the underlying real manifold. -/
@[expose] def Smooth (u : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) 𝓘(ℝ) ∞ u

namespace Smooth

variable {u v : M → ℝ}

theorem continuous (hu : Smooth n u) : Continuous u := ContMDiff.continuous hu

theorem add (hu : Smooth n u) (hv : Smooth n v) : Smooth n (u + v) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 + p.2) := contDiff_fst.add contDiff_snd
  exact hs.comp_contMDiff (ContMDiff.prodMk_space hu hv)

theorem smul (hu : Smooth n u) (a : ℝ) : Smooth n (a • u) := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => a * x) := contDiff_const.mul contDiff_id
  exact hs.comp_contMDiff hu

end Smooth

variable [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M] {g : KahlerForm n M}
    {u ψ : M → ℝ} {s q b a r : ℝ}

theorem laplacian_gain (hn : 0 < n) (hψ : g.IsPotential ψ) (hq : 1 ≤ q)
    {x : M} (hx : (4/3) * q^n ≤ g.mongeAmpere ψ x) :
    traceGain n * q ≤ g.laplacian ψ x := by
  let : NeZero n := ⟨hn.ne'⟩
  have hn' : 0 < (n : ℝ) := by positivity
  have ht := relDet_rpow_le_relTrace_div (g.isPositive x) (hψ.2 x).isNonneg
  change g.mongeAmpere ψ x ^ ((n : ℝ)⁻¹) ≤ relTrace (g x) (g x + mddbar n ψ x) / n at ht
  have hq' := zero_le_one.trans hq
  have he := (Real.rpow_le_rpow (by positivity) hx (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans ht
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.pow_rpow_inv_natCast hq' hn.ne',
    relTrace_add, relTrace_self (g.isPositive x), le_div_iff₀ hn'] at he
  unfold traceGain KahlerForm.laplacian
  linarith [mul_le_mul_of_nonneg_left hq hn'.le]

variable [CompactSpace M] [Nonempty M]

/-- A maximum above the chosen level would have strictly positive trace. -/
theorem comparison (hu : Smooth n u) (hψ : g.IsPotential ψ) (h0 : ∀ x, ψ x ≤ 0)
    (hb : ∀ x, -b ≤ g.laplacian u x) (ha : 0 < a)
    (hgain : ∀ x, s < u x → b < a * g.laplacian ψ x) :
    ∀ x, u x + a * ψ x ≤ s := by
  have hs : Smooth n ψ := hψ.1
  have hw := hu.add (hs.smul a)
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hw.continuous.continuousOn
  have ht := KahlerForm.laplacian_nonpos_of_isLocalMax (ω₀ := g) hw
    (hy.isLocalMax (isOpen_univ.mem_nhds (mem_univ _)))
  rw [KahlerForm.laplacian_add hu (hs.smul a), KahlerForm.laplacian_smul hs,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  have hy' : u y ≤ s := le_of_not_gt fun h => by linarith [hb y, hgain y h]
  exact fun x => (hy (mem_univ x)).trans
    ((add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le (h0 y))).trans hy')

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- Here the solvability lemma is separated from the estimates to track
the constants. It will be discharged by the compact Kähler theorem. -/
theorem exists_auxiliary (hn : 0 < n) (hsol : g.MongeAmpereSolvable)
    (hu : Smooth n u) (hr : 0 < r) (hq : 1 ≤ q)
    (h : (3/2) * q^n * tailVolume g.volume u s ≤ g.volume.real univ) :
    ∃ ψ : M → ℝ, g.IsPotential ψ ∧ (∀ x, ψ x ≤ 0) ∧ (∃ x, ψ x = 0) ∧
      ∀ x, s + r < u x → traceGain n * q ≤ g.laplacian ψ x := by
  have hD : 0 < q^n := pow_pos (zero_lt_one.trans_le hq) _
  have hm := Auxiliary.mass_pos g.volume u hu.continuous hD s r
  have hF : Smooth n (Auxiliary.source g.volume u s r (q^n)) := by
    have hc : ContDiff ℝ ∞ (fun y => Real.log
        (Auxiliary.weight s r (q^n) y * g.volume.real univ /
          Auxiliary.mass g.volume u s r (q^n))) :=
      (((Auxiliary.smooth_weight s r _).mul contDiff_const).div_const _).log fun y =>
        (div_pos (mul_pos (zero_lt_one.trans_le (Auxiliary.one_le_weight hD _ _ _))
          measureReal_univ_pos) hm).ne'
    exact hc.comp_contMDiff hu
  obtain ⟨v, hv, he⟩ := hsol _ hF (Auxiliary.integral_exp_source g.volume u hu.continuous hD s r)
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.1.continuous.continuousOn
  refine ⟨fun x => v x + -v y, hv.add_const _, fun x => sub_nonpos.mpr (hy (mem_univ x)),
    ⟨y, add_neg_cancel _⟩, ?_⟩
  intro x hx
  rw [KahlerForm.laplacian_add_const]
  apply laplacian_gain hn hv hq
  rw [he]
  exact Auxiliary.exp_source_lower g.volume u hu.continuous hr hD h hx

end SmallEigenvalues
