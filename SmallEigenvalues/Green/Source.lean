module

public import SmallEigenvalues.Poisson.Row
public import SmallEigenvalues.Fibre.Charts

/-!
# Smooth approximations to a unit point source

The choice of approximating functions needs only positivity, unit
mass and shrinking support. No bounds on their derivatives enter
the argument.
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

structure UnitMass (g : KahlerForm n M) (f : M → ℝ) : Prop where
  smooth : Smooth n f
  nonneg : 0 ≤ f
  mass : (∫ y, f y ∂g.volume) = 1

theorem bump (g : KahlerForm n M) (hU : U ∈ 𝓝 x) :
    ∃ f, UnitMass g f ∧ Function.support f ⊆ U := by
  obtain ⟨V, hs, ho, hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨f, he, hf, h₀⟩ := ho.exists_contMDiff_support_eq (n := ⊤) 𝓘(ℝ, Space n)
  let c := ∫ y, f y ∂g.volume
  have hc : 0 < c := integral_pos_of_integrable_nonneg_ne_zero hf.continuous
    (Poisson.integrable g hf.continuous) h₀
    (show f x ≠ 0 from Function.mem_support.mp (he.symm ▸ hx : x ∈ Function.support f))
  have hf' : Smooth n f := hf
  refine ⟨c⁻¹ • f, ⟨hf'.smul _, fun y => mul_nonneg (inv_pos.mpr hc).le (h₀ y), ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact inv_mul_cancel₀ hc.ne'
  · intro y hy
    apply hs
    rw [← he]
    exact Function.mem_support.mpr fun h => hy (by simp [h])

theorem UnitMass.error (hf : UnitMass g f) (hs : Function.support f ⊆ U)
    (hu : Integrable u g.volume) {δ : ℝ} (h : ∀ y ∈ U, |u y - u x| ≤ δ) :
    |(∫ y, f y * u y ∂g.volume) - u x| ≤ δ := by
  have hc := hf.smooth.continuous
  have hfu : Integrable (fun y => f y * u y) g.volume := by
    simp_rw [mul_comm (f _)]
    exact Poisson.mul_integrable hu hc
  have he : (∫ y, f y * u y ∂g.volume) - u x = ∫ y, f y * (u y - u x) ∂g.volume := by
    simp_rw [mul_sub]
    rw [integral_sub hfu
      ((Poisson.integrable g hc).mul_const _), integral_mul_const, hf.mass, one_mul]
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Integrable (fun y => |f y * (u y - u x)|) g.volume :=
    by simp_rw [mul_sub]; exact (hfu.sub ((Poisson.integrable g hc).mul_const _)).abs
  calc
    _ ≤ ∫ y, f y * δ ∂g.volume := by
      apply integral_mono hi ((Poisson.integrable g hc).mul_const _)
      intro y
      by_cases h₀ : f y = 0
      · simp [h₀]
      change |f y * (u y - u x)| ≤ f y * δ
      rw [abs_mul, abs_of_nonneg (hf.nonneg y)]
      exact mul_le_mul_of_nonneg_left (h _ (hs h₀)) (hf.nonneg _)
    _ = _ := by rw [integral_mul_const, hf.mass, one_mul]

structure Source (g : KahlerForm n M) (x : M) (F : ℕ → M → ℝ) : Prop where
  test : ∀ i, UnitMass g (F i)
  shrink : ∀ U ∈ 𝓝 x, ∀ᶠ i in atTop, Function.support (F i) ⊆ U

theorem source (g : KahlerForm n M) (x : M) : ∃ F, Source g x F := by
  let := ChartedSpace.secondCountable_of_sigmaCompact (Space n) M
  obtain ⟨U, h⟩ := (𝓝 x).exists_antitone_basis
  choose F hF hU using fun i => bump g (h.mem i)
  exact ⟨F, hF, fun V hv => (h.eventually_subset hv).mono (fun i hi => (hU i).trans hi)⟩

theorem Source.tendsto (h : Source g x F) (hu : Integrable u g.volume) (hc : ContinuousAt u x) :
    Tendsto (fun i => ∫ y, F i y * u y ∂g.volume) atTop (𝓝 (u x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.shrink (u ⁻¹' ball (u x) (ε / 2))
    (hc (ball_mem_nhds _ (half_pos he)))] with i hi
  rw [Real.dist_eq]
  refine ((h.test i).error hi hu (x := x) (δ := ε / 2) ?_).trans_lt (half_lt_self he)
  intro y hy
  rw [← Real.dist_eq]
  exact le_of_lt hy

end SmallEigenvalues.Green
