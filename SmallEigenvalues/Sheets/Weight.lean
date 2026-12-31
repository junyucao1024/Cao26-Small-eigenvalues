module

public import SmallEigenvalues.Sheets.Eligible
public import SmallEigenvalues.Sheets.Interpolation

/-!
# A coordinate-independent weight at each moving root

We multiply the interpolating polynomial by the fourth power of the
derivative of the cut equation. This preserves its nonvanishing locus on
transverse sheets and makes collisions contribute zero first derivative.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

open Vertical

namespace Axis

variable (C : Axis E X n) {u : Space n → ℂ} {a b : ℂ} {y : Space n × ℂ}

variable {T : Set (Point E π m)}
open scoped Classical

variable {C}

theorem Eligible.box (h : C.Eligible π d y) (hm : 0 < m) (hd : d ∣ m) :
    ∃ B : RootBox E π n m d, C.chart y ∈ B.box.chart.source := by
  obtain ⟨g, hr⟩ := h.2.2
  obtain ⟨B, _, hb⟩ := hr.box hm hd
  exact ⟨B, hb⟩

variable (C)

@[expose] def weight (T : Set (Point E π m)) (d : ℕ) (y : Space n × ℂ) (w : ℂ) : ℂ :=
  if h : C.Eligible π d y ∧ 0 < m ∧ d ∣ m then
    let B := (h.1.box h.2.1 h.2.2).choose
    vertical d (π ∘ C.chart) y ^ 4 *
      Interpolation.eval d (B.selected T (C.chart y)) (C.slope B.g y) w
  else 0

theorem not_eligible (he : ¬ C.Eligible π d y) (T : Set (Point E π m)) (w : ℂ) :
    C.weight T d y w = 0 := dite_eq_right (fun h => he h.1)

theorem slope_mul (hc : y ∈ C.chart.source) (hr : RootAt E π n (C.chart y) d g)
    {f : X → ℂ} (he : ∀ᶠ x in 𝓝 (C.chart y), f x = ζ * g x) :
    C.slope f y = ζ * C.slope g y := by
  rcases y with ⟨z, b⟩
  have ha := analytic_slice (C.analytic hc hr.holomorphic)
  have ht : ContinuousAt (fun v => C.chart (z, v)) b :=
    (C.chart.continuousAt hc).comp (continuousAt_const.prodMk continuousAt_id)
  have hd := (ha.differentiableAt.hasDerivAt.const_mul ζ).congr_of_eventuallyEq (ht.eventually he)
  simp only [slope, vertical, iteratedDeriv_one]
  exact hd.deriv

theorem weight_bound (d : ℕ) (R : ℝ) (hr : 1 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : Set (Point E π m), ∀ y w, ‖vertical d (π ∘ C.chart) y‖ ≤ R →
      (C.Eligible π d y → ‖w‖ ≤ R) →
      ‖C.weight T d y w‖ ≤ M * ‖vertical d (π ∘ C.chart) y‖ ^ 4 := by
  obtain ⟨M, hm, hb⟩ := Interpolation.bound d R
  refine ⟨M, hm, fun T y w hy hw => ?_⟩
  unfold weight
  split_ifs with h
  · let B := (h.1.box h.2.1 h.2.2).choose
    have hB : C.chart y ∈ B.box.chart.source := (h.1.box h.2.1 h.2.2).choose_spec
    have hs : ‖C.slope B.g y‖ ≤ R := by
      rcases le_total ‖C.slope B.g y‖ 1 with hh | hh
      · exact hh.trans hr
      rw [C.top h.1.1 (B.root hB h.1.eq), norm_mul, norm_pow, Complex.norm_natCast] at hy
      exact (le_self_pow₀ hh B.pos.ne').trans ((le_mul_of_one_le_left (by positivity)
        (show (1 : ℝ) ≤ d.factorial by exact_mod_cast Nat.factorial_pos d)).trans hy)
    rw [norm_mul, norm_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb _ _ _ hs (hw h.1)) (by positivity)
  · rw [norm_zero]
    positivity

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem weight_eq (he : C.Eligible π d y) (B : RootBox E π n m d)
    (hb : C.chart y ∈ B.box.chart.source) (T : Set (Point E π m)) (w : ℂ) :
    C.weight T d y w = vertical d (π ∘ C.chart) y ^ 4 *
      Interpolation.eval d (B.selected T (C.chart y)) (C.slope B.g y) w := by
  rw [weight, dite_eq_left (show C.Eligible π d y ∧ 0 < m ∧ d ∣ m from ⟨he, B.ram, B.dvd⟩)]
  let A := (he.box B.ram B.dvd).choose
  have ha : C.chart y ∈ A.box.chart.source := (he.box B.ram B.dvd).choose_spec
  have hr := A.root ha he.eq
  obtain ⟨ζ, hζ, hh⟩ := hr.phase (B.root hb he.eq)
  have hz : ζ ≠ 0 := fun h => by rw [h, zero_pow B.pos.ne'] at hζ; exact zero_ne_one hζ
  rw [C.slope_mul he.1 hr hh]
  exact congrArg (_ * ·) (Interpolation.change B.pos hζ (A.selected_change T ha hb hh hz))

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem weight_zero (T : Set (Point E π m)) (d : ℕ) (y : Space n × ℂ) :
    C.weight T d y 0 = 0 := by
  unfold weight
  split_ifs
  · simp only [Interpolation.zero, mul_zero]
  · rfl

variable [T2Space X] [CompactSpace (Point E π m)]

theorem weight_near (hc : ChoiceOn n T) (he : C.Eligible π d (z, u z))
    (hf : AnalyticAt ℂ (π ∘ C.chart) (z, u z)) (hu : AnalyticAt ℂ u z)
    (hg : ∀ᶠ w in 𝓝 z, C.cut π d (w, u w) = 0)
    (B : RootBox E π n m d) (hb : C.chart (z, u z) ∈ B.box.chart.source) :
    ∀ᶠ w in 𝓝 z, ∀ r, C.weight T d (w, u w) r = vertical d (π ∘ C.chart) (w, u w) ^ 4 *
      Interpolation.eval d (B.selected T (C.chart (z, u z))) (C.slope B.g (w, u w)) r := by
  have ht : ContinuousAt (fun w => C.chart (w, u w)) z :=
    (C.chart.continuousAt he.1).comp (f := fun w => (w, u w)) (continuousAt_id.prodMk hu.continuousAt)
  have hs := (finite_phases B.pos).eventually_all.mpr (fun a ha => B.selected_near hc hb he.eq ha)
  filter_upwards [ht.eventually hs, ht.eventually (B.box.chart.open_source.eventually_mem hb),
    he.along hf hu hg (B.root hb he.eq)] with w hw hw' he' r
  rw [C.weight_eq he'.1 B hw']
  exact congrArg (_ * ·) (by unfold Interpolation.eval
                             rw [Interpolation.support_eq B.pos (fun s hs => hw s hs he'.1.eq)])

end Axis
end SmallEigenvalues
