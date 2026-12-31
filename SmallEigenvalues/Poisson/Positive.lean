module

public import SmallEigenvalues.Poisson.Duality
import Comparator.Assembly

/-!
# A one-sided estimate for the inverse

For nonnegative input the negative part of the solution can have a
large peak only if its half-height set has large volume. Otherwise the
same Monge–Ampère iteration as in the spectral gap proof excludes the
peak. Duality bounds the volume of this set without a pointwise upper
bound on the input.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Poisson

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : KahlerForm n M} {f h u v : M → ℝ} {L α A b : ℝ}

namespace Control

variable (H : Control g L α A)
include H

omit [BorelSpace M] [ConnectedSpace M] in
theorem lower_factor_pos : 0 < 6 / gapConstant n α A * L :=
  mul_pos (div_pos (by norm_num) H.pos) H.scale

theorem peak (hu : Smooth n u) (hx : ∃ x, u x = 1)
    (hb : ∀ x, -b ≤ g.laplacian u x)
    (hi : 3 * (∫ x, |u x| ∂g.volume) ≤ g.volume.real univ) :
    gapConstant n α A ≤ b * L := by
  have h := tailVolume_mul_le g.volume u (s := 1 / 2) (c := 1 / 2) hu.continuous
    (f := fun x => |u x|) hu.continuous.abs (fun x => abs_nonneg _)
    (fun x h => h.le.trans (le_abs_self _))
  obtain ⟨x, hx⟩ := hx
  obtain ⟨hK, h₁, h₂⟩ := Iteration.rate_spec n A
  by_contra! hs
  exact Iteration.impossible H.dim H.mass hK h₁ h₂ (tailVolume g.volume u)
    (antitone_tailVolume _ _) (tailVolume_pos _ _ hu.continuous ⟨x, by rw [hx]; norm_num⟩)
    (by linarith)
    (Auxiliary.tail_step H.dim (CalabiYau.mongeAmpereSolvable_of_compact g)
      H.scale H.exponent hK H.moment hu hb hs)

theorem one_sided (hu : Smooth n u) (hb : 0 ≤ b) (hΔ : ∀ x, -b ≤ g.laplacian u x)
    (hi : (∫ x, |u x| ∂g.volume) ≤
      2 / gapConstant n α A * L * (g.volume.real univ * b)) (x : M) :
    u x ≤ 6 / gapConstant n α A * L * b := by
  by_contra! h
  have hp := H.pos
  have hx := (mul_nonneg H.lower_factor_pos.le hb).trans_lt h
  let c := (u x)⁻¹
  have hc : 0 < c := inv_pos.mpr hx
  have h₀ : c * (6 / gapConstant n α A * L * b) < 1 := by
    rw [show (1 : ℝ) = c * u x from (inv_mul_cancel₀ hx.ne').symm]
    exact mul_lt_mul_of_pos_left h hc
  have h₁ (y : M) : -(c * b) ≤ g.laplacian (c • u) y := by
    rw [KahlerForm.laplacian_smul hu, Pi.smul_apply, smul_eq_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hΔ y) hc.le
  have h₂ : 3 * (∫ y, |(c • u) y| ∂g.volume) ≤ g.volume.real univ := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, integral_const_mul]
    calc
      _ ≤ 3 * (c * (2 / gapConstant n α A * L * (g.volume.real univ * b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hc.le) (by norm_num)
      _ = c * (6 / gapConstant n α A * L * b) * g.volume.real univ := by ring
      _ ≤ _ := mul_le_of_le_one_left measureReal_nonneg h₀.le
  have h₃ := H.peak (hu.smul c) ⟨x, inv_mul_cancel₀ hx.ne'⟩ h₁ h₂
  have h₄ : 6 * (c * b * L) / gapConstant n α A < 1 := by convert h₀ using 1; ring
  rw [div_lt_one hp] at h₄
  linarith

theorem lower (hu : Strong g f u) (hf : Continuous f) (h₀ : 0 ≤ f) (x : M) :
    -(6 / gapConstant n α A * L) * (⨍ y, f y ∂g.volume) ≤ u x := by
  have hm : 0 ≤ ⨍ y, f y ∂g.volume := by
    obtain ⟨y, hy⟩ := exists_le_average (NeZero.ne _) (integrable g hf)
    exact (h₀ y).trans hy
  have hΔ (y : M) : -(⨍ z, f z ∂g.volume) ≤ g.laplacian ((-1 : ℝ) • u) y := by
    rw [KahlerForm.laplacian_smul hu.smooth, Pi.smul_apply, smul_eq_mul, hu.equation]
    linarith [show 0 ≤ f y from h₀ y]
  have hi := H.l1 (hu.weak hf) hf
  simp_rw [fun y => abs_of_nonneg (show 0 ≤ f y from h₀ y)] at hi
  have he := H.one_sided (hu.smooth.smul (-1)) hm hΔ (by
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul, abs_neg]
    rw [← smul_eq_mul (g.volume.real univ), measure_smul_average]
    exact hi) x
  simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul] at he
  rw [neg_mul]
  exact neg_le.mp he

end Control

end SmallEigenvalues.Poisson
