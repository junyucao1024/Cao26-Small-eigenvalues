module

public import SmallEigenvalues.Spectral.MinMax

/-!
# The constant mode and the first positive eigenvalue

The nonnegative Laplacian starts at index zero. Connectedness enters
through constancy of harmonic functions and implies simplicity of zero.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace SmallEigenvalues.Spectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {g : KahlerForm n M}

namespace Eigenbasis

variable (B : Eigenbasis g)

theorem value_zero [Nonempty M] : B.value 0 = 0 := by
  have hp : 0 < pair g (fun _ => 1) (fun _ => 1) := by
    simp [pair]
  have h := B.le_of_orthogonal (k := 0)
    (show Smooth n (fun _ : M => 1) from contMDiff_const) (by simp)
  rw [g.laplacian_const, pair_zero_right, neg_zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_left h hp) (B.nonneg _)

variable [ConnectedSpace M]

theorem constant_of_zero {i : ℕ} (hi : B.value i = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x, B.vec i x = c := by
  have hl : g.laplacian (B.vec i) = 0 := by simp [B.equation, hi]
  obtain ⟨c, hc⟩ := g.eq_const_of_laplacian_eq_zero (B.smooth i) hl
  obtain ⟨x, hx⟩ := (B.isEigenfunction i).2.1
  exact ⟨c, (hc x) ▸ hx, hc⟩

theorem value_pos {i : ℕ} (hi : 0 < i) : 0 < B.value i := by
  refine lt_of_le_of_ne (B.nonneg i) fun he => ?_
  obtain ⟨a, ha, h₀⟩ := B.constant_of_zero B.value_zero
  obtain ⟨b, hb, hi'⟩ := B.constant_of_zero he.symm
  have ho := B.orth 0 i
  rw [ite_eq_right hi.ne] at ho
  simp only [pair, h₀, hi', integral_const, smul_eq_mul] at ho
  exact (mul_ne_zero (measureReal_univ_pos (μ := g.volume)).ne' (mul_ne_zero ha hb)) ho

end Eigenbasis

variable (g)

/-- Attainment and monotonicity of the smooth min–max sequence. -/
theorem spectrum [ConnectedSpace M] (hn : 0 < n) :
    eigenvalue g 0 = 0 ∧ (∀ k : ℕ, 0 < k → 0 < eigenvalue g k) ∧
    Monotone (eigenvalue g) ∧ Filter.Tendsto (eigenvalue g) Filter.atTop Filter.atTop ∧
    ∀ k, ∃ u, IsEigenfunction g (eigenvalue g k) u := by
  obtain ⟨B⟩ := exists_eigenbasis g hn
  rw [← show B.value = eigenvalue g from funext B.value_eq]
  exact ⟨B.value_zero, fun _ => B.value_pos, B.mono, B.unbounded,
    fun k => ⟨_, B.isEigenfunction k⟩⟩

theorem positive_eigenfunction [ConnectedSpace M] (hn : 0 < n) {k : ℕ} (hk : 0 < k) :
    0 < eigenvalue g k ∧ ∃ u, IsEigenfunction g (eigenvalue g k) u := by
  obtain ⟨-, hp, -, -, he⟩ := spectrum g hn
  exact ⟨hp k hk, he k⟩

end SmallEigenvalues.Spectral
