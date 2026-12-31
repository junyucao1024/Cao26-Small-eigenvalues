module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Hironaka.Manifold.IdealSheaf.Order
import Hironaka.Manifold.BlowUp.Transform.Colon
import Hironaka.Manifold.Germ.StalkNoetherian
import Hironaka.Manifold.Germ.StalkFactorial
import Hironaka.Manifold.Germ.StalkMap
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Tactic

/-!
# Bounded extension across an analytic hypersurface

If `f` is bounded and holomorphic off `g = 0`, all `g² fⁿ` are differentiable
at every zero with derivative zero, hence analytic. The same denominator
thus clears all powers of the meromorphic germ. Almost integrality and
normality of the analytic local ring give a holomorphic representative.

See also Lebl, *Tasty Bits of Several Complex Variables*, §1.6 for the
Riemann extension theorem by one-dimensional slices.
-/

public section
noncomputable section
open Set Filter Manifold Asymptotics
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Analytic

private theorem clear_powers {R S : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [CommRing S]
    (G : R →+* S) (hi : Function.Injective G) (b : R) (u : S)
    (h : ∀ n : ℕ, G b * u ^ n ∈ Set.range G) :
    ∃ c : R, G b * u = G b * G c := by
  by_cases hb : b = 0
  · exact ⟨0, by simp [hb]⟩
  obtain ⟨a, ha⟩ := h 1
  rw [pow_one] at ha
  let i := algebraMap R (FractionRing R)
  have hinj : Function.Injective i := IsFractionRing.injective _ _
  have h0 : i b ≠ 0 := fun hz => hb (hinj (hz.trans (map_zero i).symm))

  have ht : IsAlmostIntegral R (i a / i b) := by
    refine ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb, fun n => ?_⟩
    obtain ⟨y, hy⟩ := h n
    have he : y * b ^ n = b * a ^ n := hi (by
      rw [map_mul, map_pow, map_mul, map_pow, hy, ha, mul_pow]
      ac_rfl)
    refine ⟨y, ?_⟩
    change i y = b • (i a / i b) ^ n
    rw [Algebra.smul_def, div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ h0)]
    simpa only [map_mul, map_pow] using congrArg i he
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht.isIntegral
  have he : a = b * c := by
    apply hinj
    rw [map_mul, mul_comm]
    exact ((eq_div_iff h0).mp hc).symm
  exact ⟨c, by rw [← ha, he, map_mul]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {f g : E → ℂ} {C : ℝ}

private theorem hasFDerivAt_zero_square (h : DifferentiableAt ℂ g x) (hz : g x = 0)
    (hb : ∀ᶠ y in 𝓝 x, g y ≠ 0 → ‖f y‖ ≤ C) :
    HasFDerivAt (fun y => g y ^ 2 * f y) (0 : E →L[ℂ] ℂ) x := by
  have hd : HasFDerivAt (fun y => g y ^ 2) (0 : E →L[ℂ] ℂ) x := by
    simp only [pow_two]
    convert! h.hasFDerivAt.mul h.hasFDerivAt using 1
    ext v
    simp [hz]
  rw [hasFDerivAt_iff_isLittleO] at hd ⊢
  simp [hz] at hd ⊢

  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨C, ?_⟩) hd
  filter_upwards [hb] with y hy
  by_cases hm : g y = 0
  · simp [hm]
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hy hm) (norm_nonneg _)

variable [FiniteDimensional ℂ E]

private theorem analytic_square (hg : AnalyticAt ℂ g x)
    (hf : ∀ᶠ y in 𝓝 x, g y ≠ 0 → AnalyticAt ℂ f y ∧ ‖f y‖ ≤ C) (n : ℕ) :
    AnalyticAt ℂ (fun y => g y ^ 2 * f y ^ n) x := by
  obtain ⟨U, he, ho, hx⟩ := eventually_nhds_iff.mp (hg.eventually_analyticAt.and hf)
  refine DifferentiableOn.analyticAt_of_finiteDimensional (s := U) ?_ (ho.mem_nhds hx)
  intro y hy
  have hd := (he y hy).1.differentiableAt
  by_cases h0 : g y = 0
  · refine (hasFDerivAt_zero_square (f := fun z => f z ^ n) (C := C ^ n) hd h0
      ?_).differentiableAt.differentiableWithinAt
    filter_upwards [ho.eventually_mem hy] with z hz hn
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((he z hz).2 hn).2 _
  exact ((hd.pow 2).mul (((he y hy).2 h0).1.differentiableAt.pow n)).differentiableWithinAt

omit [FiniteDimensional ℂ E] in
private theorem mem_stalk (ha : AnalyticAt ℂ f x) :
    (f : (𝓝 x).Germ ℂ) ∈ Set.range (stalkToGerm 𝓘(ℂ, E) ω E x) := by
  obtain ⟨U, he, ho, hx⟩ := eventually_nhds_iff.mp ha.eventually_analyticAt
  exact (mem_range_stalkToGerm_iff 𝓘(ℂ, E) ω E x _).mpr
    ⟨f, rfl, ⟨U, ho⟩, hx, fun y hy =>
      (contMDiffAt_iff_contDiffAt.mpr (he y hy).contDiffAt).contMDiffWithinAt⟩

/-- Local bounded extension requires neither a smooth divisor nor a reduced equation. -/
theorem bounded_extension (hg : AnalyticAt ℂ g x)
    (hf : ∀ᶠ y in 𝓝 x, g y ≠ 0 → AnalyticAt ℂ f y ∧ ‖f y‖ ≤ C) :
    ∃ h : E → ℂ, AnalyticAt ℂ h x ∧ ∀ᶠ y in 𝓝 x, g y ≠ 0 → f y = h y := by
  have hdom : IsDomain ((structureSheaf ℂ E E).presheaf.stalk x) :=
    isDomain_stalk (IdealSheaf.modelCoord (𝕜 := ℂ) (E := E)) (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source E x)
  have hfac := uniqueFactorizationMonoid_stalk (𝕜 := ℂ) E x
  obtain ⟨b, hb⟩ := mem_stalk (hg.pow 2)
  let G := stalkToGerm 𝓘(ℂ, E) ω E x
  have hp (n : ℕ) : G b * (f : (𝓝 x).Germ ℂ) ^ n ∈ Set.range G := by
    unfold G
    rw [hb]
    exact mem_stalk (analytic_square hg hf n)
  obtain ⟨c, he⟩ := clear_powers (R := (structureSheaf ℂ E E).presheaf.stalk x)
    G (stalkToGerm_injective _ _ _ _) b (f : (𝓝 x).Germ ℂ) hp
  obtain ⟨h, hc, U, hx, hh⟩ := (mem_range_stalkToGerm_iff _ _ _ _ (G c)).mp ⟨c, rfl⟩
  refine ⟨h, (hh.contMDiffAt (U.2.mem_nhds hx)).contDiffAt.analyticAt, ?_⟩
  rw [hc] at he
  unfold G at he
  rw [hb] at he
  have he' : (fun y => g y ^ 2 * f y) =ᶠ[𝓝 x] (fun y => g y ^ 2 * h y) := Germ.coe_eq.mp he
  filter_upwards [he'] with y hy hn
  exact mul_left_cancel₀ (pow_ne_zero _ hn) hy

end SmallEigenvalues.Analytic
