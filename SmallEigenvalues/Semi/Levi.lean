module

public import UniformSkoda.TestFunction.Levi
import Mathlib.Tactic

/-!
# Strict vertical inequalities persist on nearby levels

The differential defining the vertical tangent space is allowed to
lose rank. We work on the fixed unit sphere and use the closed graph
of its kernel. The same lemma applies to the ambient background and
to a form positive on one smooth central patch.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Semi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℝ} {x : E}

theorem levi_smul (f : E → ℝ) (x v : E) (c : ℝ) :
    levi f x (c • v) = c ^ 2 * levi f x v := by
  rw [levi, smul_comm Complex.I c]
  simp only [second, map_smul, smul_apply, smul_eq_mul, levi]
  ring

theorem continuous_levi (hf : ContDiffAt ℝ 2 f x) (v : E) :
    ContinuousAt (fun w : E × E => levi f w.1 w.2) (x, v) := by
  have hd := ((hf.fderiv_right (m := 1) (by decide)).fderiv_right
    (m := 0) (by decide)).continuousAt
  have hh : ContinuousAt (fun w : E × E => fderiv ℝ (fderiv ℝ f) w.1) (x, v) :=
    hd.comp continuousAt_fst
  unfold levi second
  fun_prop

variable [FiniteDimensional ℂ E] {T : E → E →L[ℂ] ℂ}

/-- A comparison with any continuous degree-two homogeneous function.
The kernel allows a restriction to vertical directions. -/
theorem local_le_of_homogeneous {Q : E → E → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ v, ContinuousAt (fun p : E × E => Q p.1 p.2) (x, v))
    (hs : ∀ y v (c : ℝ), Q y (c • v) = c ^ 2 * Q y v)
    (ht : ContinuousAt T x) (hp : ∀ v, T x v = 0 → v ≠ 0 → 0 < levi f x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ v, T y v = 0 → c * Q y v ≤ levi f y v := by
  let := FiniteDimensional.proper ℂ E
  let P (a : ℝ × E) (v : E) := T a.2 v = 0 → a.1 * Q a.2 v < levi f a.2 v
  have H : ∀ᶠ a in 𝓝 ((0 : ℝ), x), ∀ v ∈ sphere (0 : E) 1, P a v := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro v hv
    have hv' : v ≠ 0 := norm_pos_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp hv]
      exact one_pos)
    let z := (((0 : ℝ), x), v)
    by_cases he : T x v = 0
    · have hw : ContinuousAt (fun w : (ℝ × E) × E => (w.1.2, w.2)) z := by fun_prop
      have h₁ : ContinuousAt (fun w : (ℝ × E) × E => w.1.1 * Q w.1.2 w.2) z :=
        continuousAt_fst.fst.mul ((hg v).comp_of_eq hw rfl)
      have h₂ : ContinuousAt (fun w : (ℝ × E) × E => levi f w.1.2 w.2) z :=
        (continuous_levi hf v).comp_of_eq hw rfl
      have h₃ : z.1.1 * Q z.1.2 z.2 < levi f z.1.2 z.2 := by
        simpa [z] using hp v he hv'
      exact (h₁.eventually_lt h₂ h₃).mono fun _ h _ => h
    · have hc : ContinuousAt (fun w : (ℝ × E) × E => T w.1.2 w.2) z := by
        have h₁ : ContinuousAt (fun w : (ℝ × E) × E => T w.1.2) z :=
          ht.comp continuousAt_fst.snd
        fun_prop
      exact (hc.eventually_ne he).mono fun _ h h' => False.elim (h h')
  obtain ⟨U, hu, V, hv, huv⟩ := mem_nhds_prod_iff.mp H
  obtain ⟨c, hcu, hc⟩ := (show ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ U ∧ 0 < c from
    (Eventually.filter_mono nhdsWithin_le_nhds hu).and self_mem_nhdsWithin).exists
  refine ⟨c, hc, ?_⟩
  filter_upwards [hv] with y hy v hv
  by_cases he : v = 0
  · have h : Q y 0 = 0 := by simpa using hs y 0 0
    simp [he, h, levi, second]
  have hn := norm_pos_iff.mpr he
  have hsp : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have h' : P (c, y) (‖v‖⁻¹ • v) := huv (a := (c, y)) ⟨hcu, hy⟩ _ hsp
  have h'' : c * Q y (‖v‖⁻¹ • v) < levi f y (‖v‖⁻¹ • v) :=
    h' (by change T y _ = 0
           rw [← Complex.coe_smul, map_smul, hv, smul_zero])
  rw [hs, levi_smul, mul_left_comm] at h''
  exact (lt_of_mul_lt_mul_left h'' (sq_nonneg _)).le


theorem local_le (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (ht : ContinuousAt T x) (hp : ∀ v, T x v = 0 → v ≠ 0 → 0 < levi f x v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ v, T y v = 0 → c * levi g y v ≤ levi f y v :=
  local_le_of_homogeneous (Q := levi g) hf (continuous_levi hg) (levi_smul g) ht hp

end SmallEigenvalues.Semi
