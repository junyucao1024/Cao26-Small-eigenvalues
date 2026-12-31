module

public import SmallEigenvalues.Spectral.Positive

/-!
# Characterizing the ordered spectrum by the differential equation

Counting linearly independent solutions avoids choosing an orthonormal
basis or a measure in a coordinate definition of the eigenvalues.
The characterization includes multiplicities even when eigenvalues
coincide. We prove it agrees with the Rayleigh min-max definition.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff

namespace SmallEigenvalues.Spectral

section

variable {Y Z : Type*} (P : ℝ → (Y → ℝ) → Prop)

/-- There are at least k + 1 independent real eigenfunctions with
eigenvalues at most C. Index zero counts the constant solution. -/
@[expose] def AtLeast (k : ℕ) (C : ℝ) : Prop :=
  ∃ v : Fin (k + 1) → Y → ℝ, LinearIndependent ℝ v ∧
    ∀ i, ∃ a : ℝ, a ≤ C ∧ P a (v i)

@[expose] def threshold (k : ℕ) : ℝ := sInf {C | AtLeast P k C}

theorem independent_comp {ι : Type*} [Fintype ι] {u : ι → Y → ℝ}
    (h : LinearIndependent ℝ u) {e : Z → Y} (he : Function.Surjective e) :
    LinearIndependent ℝ (fun i => u i ∘ e) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp h a
  funext y
  obtain ⟨z, rfl⟩ := he y
  simpa [Finset.sum_apply] using congrFun ha z

theorem atLeast_map {Q : ℝ → (Z → ℝ) → Prop} {e : Z → Y} (he : Function.Surjective e)
    (h : ∀ a u, P a u → Q a (u ∘ e)) {k : ℕ} {C : ℝ} (hl : AtLeast P k C) :
    AtLeast Q k C := by
  obtain ⟨v, hv, hh⟩ := hl
  refine ⟨_, independent_comp hv he, fun i => ?_⟩
  obtain ⟨a, ha, hu⟩ := hh i
  exact ⟨a, ha, h _ _ hu⟩

theorem threshold_equiv {Q : ℝ → (Z → ℝ) → Prop} (e : Z ≃ Y)
    (h : ∀ a u, P a u ↔ Q a (u ∘ e)) (k : ℕ) : threshold P k = threshold Q k := by
  unfold threshold
  congr 1
  ext C
  refine ⟨atLeast_map P e.surjective (fun a u => (h a u).mp),
    atLeast_map Q e.symm.surjective ?_⟩
  intro a u hu
  apply (h _ _).mpr
  simpa [Function.comp_assoc] using hu

end

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {g : KahlerForm n M}

theorem pair_self_pos {u : M → ℝ} (hu : Continuous u) (hne : u ≠ 0) : 0 < pair g u u := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have hc := hu.mul hu
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => mul_self_nonneg (u y)) (x := x) (mul_ne_zero hx hx)

namespace Eigenbasis

variable (B : Eigenbasis g)

theorem pair_eq_zero {a : ℝ} {u : M → ℝ} (hu : IsEigenfunction g a u)
    {j : ℕ} (hlt : a < B.value j) : pair g u (B.vec j) = 0 := by
  have he : g.laplacian u = -a • u := funext hu.2.2
  have h := green g hu.1 (B.smooth j)
  rw [he, B.equation, pair_smul_left, pair_smul_right] at h
  exact (mul_eq_zero.mp (show (B.value j - a) * pair g u (B.vec j) = 0 by linarith)).resolve_left
    (sub_pos.mpr hlt).ne'

theorem first_independent (k : ℕ) :
    LinearIndependent ℝ (fun i : Fin (k + 1) => B.vec i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  by_contra h
  have hp := ((B.first_trial k).bound a (fun e => h (congrFun e i))).1
  unfold combine at hp
  rw [ha, pair_zero_left] at hp
  exact lt_irrefl _ hp

theorem value_le_iff (k : ℕ) (C : ℝ) : B.value k ≤ C ↔ AtLeast (IsEigenfunction g) k C := by
  constructor
  · intro h
    exact ⟨_, B.first_independent k, fun i =>
      ⟨_, (B.mono (Nat.le_of_lt_succ i.isLt)).trans h, B.isEigenfunction _⟩⟩
  · rintro ⟨v, hv, hs⟩
    choose a ha he using hs
    have hu (i) := (he i).1
    obtain ⟨c, hc, ho⟩ := exists_orthogonal g hu
      (show k < Fintype.card (Fin (k + 1)) by simp)
      (f := fun i => B.vec i.val) (fun i => B.smooth _)
    by_contra! h
    have hz (j : ℕ) : pair g (combine v c) (B.vec j) = 0 := by
      rcases lt_or_ge j k with hj | hj
      · exact ho ⟨j, hj⟩
      rw [pair_combine g hu (B.smooth j)]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
        (B.pair_eq_zero (he i) ((ha i).trans_lt (h.trans_le (B.mono hj))))
    have hi := B.expansion (smooth_combine hu c) (smooth_combine hu c)
    simp_rw [hz, zero_mul] at hi
    have hne : combine v c ≠ 0 := fun e => hc (funext (Fintype.linearIndependent_iff.mp hv c e))
    exact (pair_self_pos (g := g) (smooth_combine hu c).continuous hne).ne'
      (hi.unique hasSum_zero)

end Eigenbasis

theorem threshold_eq [Nonempty M] (g : KahlerForm n M) (hn : 0 < n) (k : ℕ) :
    threshold (IsEigenfunction g) k = eigenvalue g k := by
  obtain ⟨B⟩ := exists_eigenbasis g hn
  rw [← B.value_eq]
  exact IsLeast.csInf_eq (s := {C | AtLeast (IsEigenfunction g) k C})
    ⟨(B.value_le_iff k _).mp le_rfl, fun C h => (B.value_le_iff k C).mpr h⟩

end SmallEigenvalues.Spectral
