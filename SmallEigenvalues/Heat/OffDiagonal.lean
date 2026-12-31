module

public import SmallEigenvalues.Heat.Initial
public import SmallEigenvalues.Heat.Exponential

/-!
# Small-time heat kernel decay off the diagonal

For a cutoff equal to one near x and zero off U, split the semigroup
integral at time t/2 into its two pieces. Estimate one heat factor by
the on-diagonal bound and apply localization to the complementary
factor. All constants here may depend on the single smooth fibre.
-/

public section
noncomputable section

open CalabiYau Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Heat

open Fibre Spectral SmallEigenvalues.Sobolev Real

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin n)) ω M]
    {g : KahlerForm n M} {f u v : M → ℝ} {L α A b : ℝ}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

variable {N m k : ℕ} {B : Eigenbasis g} {S c γ U t : ℝ} {x y : M}

theorem order_inv (hn : 0 < n) : (order n)⁻¹ = (max 2 n : ℕ) := by
  rcases eq_or_ne n 1 with rfl | he
  · norm_num [order, exponent_one]
  have hn' : 2 ≤ n := by omega
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rw [order, exponent_ge_two hn', max_eq_right hn']
  field_simp
  ring

theorem bound_pos (hn : 0 < n) (hs : 0 < S) (ht : 0 < t) : 0 < bound n S t :=
  halfBound_pos (order_pos hn) hs (lt_min ht one_pos)

theorem bound_scale (hn : 0 < n) (ht : 0 < t) (ht' : t ≤ 1) (S : ℝ) :
    bound n S t * t ^ (max 2 n) = bound n S 1 := by
  simp only [bound, halfBound, min_eq_left ht', min_self, mul_one, order_inv hn, rpow_natCast]
  rw [← mul_pow]
  congr 1
  field_simp


variable [ConnectedSpace M]

namespace Control

variable (h : Control B S)
include h

theorem split_cutoff (ht : 0 < t) (x y : M) (hf : Continuous f)
    (hu : ∀ z, f z ∈ Icc 0 1) :
    kernel B 0 t x y ≤ bound n S (t / 2) *
      (action B (t / 2) f y + action B (t / 2) (fun z => 1 - f z) x) := by
  let K := bound n S (t / 2)
  let F := kernel B 0 (t / 2)
  have hc (x : M) : Continuous (F x) := h.continuous 0 (half_pos ht) x
  have hp (x z : M) : 0 ≤ F x z := h.positive (half_pos ht) x z
  have hb (x z : M) : F x z ≤ K := (le_abs_self _).trans (h.kernel_bound 0 (half_pos ht) x z)
  have hi : Integrable (fun z => f z * kernel B 0 (t / 2) y z) g.volume :=
    Poisson.integrable g (hf.mul (hc y))
  have hj : Integrable (fun z => (1 - f z) * kernel B 0 (t / 2) x z) g.volume :=
    Poisson.integrable g ((continuous_const.sub hf).mul (hc x))
  rw [← h.semigroup ht x y, action, action, pair, pair,
    ← integral_add hi hj,
      ← integral_const_mul]
  refine integral_mono (Poisson.integrable g ((hc x).mul (hc y)))
    ((hi.add hj).const_mul K) fun z => ?_

  change F x z * F y z ≤ K * (f z * F y z + (1 - f z) * F x z)
  linarith only [mul_le_mul_of_nonneg_right (hb x z) (mul_nonneg (hu z).1 (hp y z)),
    mul_le_mul_of_nonneg_right (hb y z) (mul_nonneg (sub_nonneg.mpr (hu z).2) (hp x z))]

theorem off_diagonal (x : M) {U : Set M} (hu : U ∈ 𝓝 x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y ∉ U, kernel B 0 t x y ≤ C * t := by
  obtain ⟨V, hv, ho, hx⟩ := mem_nhds_iff.mp hu
  have hd : Disjoint Vᶜ {x} := disjoint_singleton_right.mpr (not_not.mpr hx)
  obtain ⟨p, h₀, h₁, hp⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, Space n) (n := ⊤) ho.isClosed_compl isClosed_singleton hd
  have hf : Smooth n (fun z => 1 - p z) := contMDiff_const.sub p.contMDiff
  have he : (fun z => 1 - p z) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h₁.filter_mono (nhds_le_nhdsSet (mem_singleton x))] with z hz
    exact sub_eq_zero.mpr hz.symm
  let d := max 2 n
  obtain ⟨A, ha, hA⟩ := h.localized (d + 1) p.contMDiff
  obtain ⟨D, hd', hD⟩ := h.localized (d + 1) hf
  have hK := bound_pos h.dim h.pos (one_pos : (0 : ℝ) < 1)
  refine ⟨bound n S 1 * (A + D) / 2, by positivity, fun t ht ht' y hy => ?_⟩
  have h₀' : (fun z => p z) =ᶠ[𝓝 y] 0 :=
    h₀.filter_mono (nhds_le_nhdsSet (show y ∈ Vᶜ from fun h => hy (hv h)))
  apply (h.split_cutoff (f := p) ht x y p.contMDiff.continuous hp).trans
  have hh := half_pos ht
  refine (mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans (hA _ h₀' _ hh))
    ((le_abs_self _).trans (hD _ he _ hh))) (bound_pos h.dim h.pos hh).le).trans_eq ?_
  rw [← bound_scale h.dim hh ((half_lt_self ht).le.trans ht') S, pow_succ]
  dsimp [d]
  ring

end Control

end SmallEigenvalues.Heat
