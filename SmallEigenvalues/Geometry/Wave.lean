module

public import SmallEigenvalues.Geometry.Realization

/-!
# The chart equation is the intrinsic eigenfunction equation

Pullback by the holomorphic transition conjugates both Hessians by
the same invertible matrix. The relative trace and its sign are
therefore unchanged.
-/

public section
noncomputable section

open Set Filter Matrix ContinuousAlternatingMap MeasureTheory
open UniformSkoda.Snc
open scoped Topology Manifold ContDiff ComplexOrder

namespace SmallEigenvalues.Realizes

open Fibre Spectral

variable {E X M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {π : X → ℂ} {s : ℂ} {n : ℕ}
    {q : Space n → level π s} {z : Space n}
    [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold 𝓘(ℂ, Space n) ω M]
    {F : Set (Frame X)} {g : KahlerForm n M} {e : M ≃ₜ level π s}
    (H : Realizes E F e g) {V : Frame X} {a : ℝ} {u : level π s → ℝ}

include H

theorem smooth_parameter (hq : Param E q z) (hu : Smooth n (u ∘ e)) :
    ContDiffAt ℝ ∞ (u ∘ q) z := by
  have h := H.smooth_pull hq (hu (e.symm (q z)))
  have he : (u ∘ e) ∘ e.symm ∘ q = u ∘ q := by funext w; simp
  rwa [he] at h

theorem pull_potential (hq : Param E q z) (hv : V ∈ F) (hm : (q z).val ∈ V.domain) :
    ContDiffAt ℝ ∞ (V.pot ∘ Subtype.val ∘ q) z ∧
    ddbar (V.pot ∘ Subtype.val ∘ q) z = (g (e.symm (q z))).compContinuousLinearMap
      ((fderiv ℂ (reparam e q z) z).restrictScalars ℝ) := by
  obtain ⟨hf, he⟩ := H.potential (e.symm (q z)) V hv (by rwa [e.apply_symm_apply])
  have h := H.smooth_pull hq hf
  have h' := H.pull hq hf
  have he' : (V.pot ∘ Subtype.val ∘ e) ∘ e.symm ∘ q = V.pot ∘ Subtype.val ∘ q := by
    funext w
    simp
  rw [he'] at h h'
  exact ⟨h, h'.trans (by rw [he])⟩

variable {h : level π s → ℝ}

theorem of_trace (hu : Smooth n (u ∘ e))
    (hh : ∀ x, g.laplacian (u ∘ e) x = h (e x)) : TraceEq E n π F s u h := by
  intro q z hq
  refine ⟨H.smooth_parameter hq hu, fun V hv hm => ?_⟩
  obtain ⟨hd, he⟩ := H.pull_potential hq hv hm
  obtain ⟨L, hL⟩ := H.exists_equiv hq
  have hl := H.pull hq (hu (e.symm (q z)))
  have hq' : (u ∘ e) ∘ e.symm ∘ q = u ∘ q := by funext w; simp
  rw [hq', ← hL] at hl
  rw [← hL] at he
  have hp := (g.isPositive (e.symm (q z))).compContinuousLinearMap L
  rw [← he] at hp
  refine ⟨_, _, (isPositive_iff.mp hp).2, leviMatrix_ddbar (hd.of_le (by simp)),
    leviMatrix_ddbar ((H.smooth_parameter hq hu).of_le (by simp)), ?_⟩
  change relTrace (ddbar (V.pot ∘ Subtype.val ∘ q) z) (ddbar (u ∘ q) z) = _
  rw [he, hl, relTrace_compContinuousLinearMap (g.isPositive _).1 (isOneOne_mddbar hu _) L]
  have h' := hh (e.symm (q z))
  rw [e.apply_symm_apply] at h'
  exact h'

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

theorem to_trace (hu : TraceEq E n π F s u h) :
    Smooth n (u ∘ e) ∧ ∀ x, g.laplacian (u ∘ e) x = h (e x) := by
  constructor
  · intro x
    exact contMDiffAt_iff_source.mpr (hu _ _ (H.param x)).1.contMDiffAt.contMDiffWithinAt
  · intro x
    obtain ⟨V, hv, hm⟩ := H.cover x
    obtain ⟨hf, he⟩ := H.potential x V hv hm
    obtain ⟨hs, h⟩ := hu _ _ (H.param x)
    obtain ⟨A, B, _, hA, hB, htr⟩ := h V hv
      (by rwa [Function.comp_apply, (χ x).left_inv (mem_extChartAt_source x)])
    rw [hA.eq ((smooth_coord hf).of_le (by simp)), hB.eq (hs.of_le (by simp)),
      Function.comp_apply, (χ x).left_inv (mem_extChartAt_source x)] at htr
    unfold KahlerForm.laplacian
    rw [he]
    exact htr

theorem of_eigenfunction (hu : IsEigenfunction g a (u ∘ e)) : Wave E n π F s a u := by
  obtain ⟨x, hx⟩ := hu.2.1
  exact ⟨⟨e x, hx⟩, H.of_trace hu.1 hu.2.2⟩

theorem to_eigenfunction (hu : Wave E n π F s a u) : IsEigenfunction g a (u ∘ e) := by
  obtain ⟨hs, he⟩ := H.to_trace hu.2
  obtain ⟨y, hy⟩ := hu.1
  exact ⟨hs, ⟨e.symm y, by simpa using hy⟩, he⟩

theorem wave_iff : Wave E n π F s a u ↔ IsEigenfunction g a (u ∘ e) :=
  ⟨H.to_eigenfunction, H.of_eigenfunction⟩

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

theorem frequency_eq [Nonempty M] (hn : 0 < n) (k : ℕ) :
    frequency E n π F s k = eigenvalue g k :=
  (threshold_equiv _ e.toEquiv (Q := IsEigenfunction g)
    (fun _ _ => H.wave_iff) k).trans (threshold_eq _ hn k)

theorem spectrum [ConnectedSpace M] (hn : 0 < n) :
    frequency E n π F s 0 = 0 ∧ (∀ k, 0 < k → 0 < frequency E n π F s k) ∧
      Monotone (frequency E n π F s) ∧ Tendsto (frequency E n π F s) atTop atTop ∧
      ∀ k, ∃ u, Wave E n π F s (frequency E n π F s k) u := by
  rw [show frequency E n π F s = eigenvalue g from funext (H.frequency_eq hn)]
  obtain ⟨hz, hp, hm, ht, he⟩ := Spectral.spectrum g hn
  refine ⟨hz, hp, hm, ht, fun k => ?_⟩
  obtain ⟨u, hu⟩ := he k
  refine ⟨u ∘ e.symm, H.of_eigenfunction ?_⟩
  simpa [Function.comp_assoc] using hu

end SmallEigenvalues.Realizes
