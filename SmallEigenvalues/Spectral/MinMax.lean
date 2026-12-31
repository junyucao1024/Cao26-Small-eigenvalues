module

public import SmallEigenvalues.Spectral.Basis
public import SmallEigenvalues.Spectral.Combination

/-!
# Courant–Fischer on smooth real test functions

We minimize over lists of k + 1 functions. Positivity for every nonzero
coefficient vector expresses independence in L². The resulting number
is independent of the choices made in ordering each eigenspace.
-/

public section
noncomputable section

open MeasureTheory
open scoped Manifold ContDiff

namespace SmallEigenvalues.Spectral

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] (g : KahlerForm n M)

/-- The zero-based eigenvalue for the nonnegative complex Laplacian. -/
@[expose] def eigenvalue (k : ℕ) : ℝ :=
  sInf {C : ℝ | ∃ v : Fin (k + 1) → M → ℝ, Trial g v C}

variable [BorelSpace M] {g}

namespace Eigenbasis

variable (B : Eigenbasis g)

theorem le_of_orthogonal {k : ℕ} {u : M → ℝ} (hu : Smooth n u)
    (horth : ∀ i < k, pair g u (B.vec i) = 0) :
    B.value k * pair g u u ≤ -pair g u (g.laplacian u) := by
  refine hasSum_le ?_ ((B.expansion hu hu).mul_left (B.value k))
    (B.expansion hu (g.contMDiff_laplacian hu)).neg
  intro i
  change B.value k * (pair g u (B.vec i) * pair g (B.vec i) u) ≤
    -(pair g u (B.vec i) * pair g (B.vec i) (g.laplacian u))
  rw [green g (B.smooth i) hu, B.equation, pair_smul_left, pair_comm g (B.vec i) u]
  rcases lt_or_ge i k with hi | hi
  · rw [horth i hi]
    simp
  · nlinarith [mul_nonneg (sub_nonneg.mpr (B.mono hi)) (sq_nonneg (pair g u (B.vec i)))]

/-- An arbitrary trial space bounds every lower index. -/
theorem le_of_trial [Fintype ι] {k : ℕ} {C : ℝ} {v : ι → M → ℝ}
    (hv : Trial g v C) (hk : k < Fintype.card ι) : B.value k ≤ C := by
  obtain ⟨a, ha, ho⟩ := exists_orthogonal g hv.smooth hk
    (f := fun i => B.vec i.val) (fun i => B.smooth i.val)
  obtain ⟨hp, hq⟩ := hv.bound a ha
  exact le_of_mul_le_mul_right ((B.le_of_orthogonal (k := k) (smooth_combine hv.smooth a)
    (fun i hi => ho ⟨i, hi⟩)).trans hq) hp

theorem first_trial (k : ℕ) :
    Trial g (fun i : Fin (k + 1) => B.vec i.val) (B.value k) := by
  let v := fun i : Fin (k + 1) => B.vec i.val
  have hs (i) : Smooth n (v i) := B.smooth _
  refine ⟨hs, fun a ha => ?_⟩
  let u := combine v a
  have hu : Smooth n u := smooth_combine hs a
  have hcoeff (i) : pair g (v i) u = a i := by
    rw [pair_comm, pair_combine g hs (hs i)]
    simp [v, B.orth, Fin.val_inj]
  have hm : pair g u u = ∑ i, (a i)^2 := by
    rw [show pair g u u = _ from pair_combine g hs hu a]
    simp_rw [hcoeff, sq]
  change 0 < pair g u u ∧ -pair g u (g.laplacian u) ≤ B.value k * pair g u u
  rw [hm]
  constructor
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  · have hl (i) : Smooth n (g.laplacian (v i)) := g.contMDiff_laplacian (hs i)
    have hΔ : g.laplacian u = combine (fun i => g.laplacian (v i)) a :=
      laplacian_combine g hs a
    rw [pair_comm, hΔ, pair_combine g hl hu, ← Finset.sum_neg_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he : g.laplacian (v i) = -B.value i.val • v i := B.equation _
    rw [he, pair_smul_left, hcoeff]
    nlinarith [mul_nonneg (sub_nonneg.mpr (B.mono (Nat.le_of_lt_succ i.isLt)))
      (sq_nonneg (a i))]

theorem value_eq (k : ℕ) : B.value k = eigenvalue g k := by
  let s := {C : ℝ | ∃ v : Fin (k + 1) → M → ℝ, Trial g v C}
  have hm : B.value k ∈ s := ⟨_, B.first_trial k⟩
  have hl : ∀ C ∈ s, B.value k ≤ C := by
    rintro C ⟨v, hv⟩
    exact B.le_of_trial hv (by simp)
  exact le_antisymm (le_csInf ⟨_, hm⟩ hl) (csInf_le ⟨_, hl⟩ hm)

end Eigenbasis

theorem Trial.eigenvalue_le [Fintype ι] [Nonempty M] {k : ℕ} {C : ℝ} {v : ι → M → ℝ}
    (hv : Trial g v C) (hn : 0 < n) (hk : k < Fintype.card ι) : eigenvalue g k ≤ C := by
  obtain ⟨B⟩ := exists_eigenbasis g hn
  rw [← B.value_eq]
  exact B.le_of_trial hv hk

end SmallEigenvalues.Spectral
