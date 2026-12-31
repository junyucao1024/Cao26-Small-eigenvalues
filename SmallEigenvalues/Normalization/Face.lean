module

public import SmallEigenvalues.Resolution.Parameters
public import UniformSkoda.TestFunction.VolumeBoundSwap
public import UniformSkoda.Strata
import UniformSkoda.Branches.Polydisc

/-!
# Linear coordinates on the central hyperplanes

Use the same Euclidean parameter space for each of the coordinate
hyperplanes. The open face, on which only the chosen coordinate
vanishes, is dense in the entire hyperplane inside the polydisc.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Resolved

open Fibre

variable {Y : Type*} [TopologicalSpace Y] {n p q : ℕ} {c : Chart Y}

namespace Face

variable (h : p + q = n) (i : Option (Fin p))

/-- Insert the base coordinate into the chosen slot. -/
@[expose] def insert (a : ℂ) (z : Space n) : Ambient p q :=
  swapFirst i ((fun j => Option.elim j a (split h z).1), (split h z).2)

/-- Delete one vertical coordinate. -/
@[expose] def drop (w : Ambient p q) : Space n :=
  (split h).symm (independentProjection (swapFirst i w))

theorem analytic_insert (a : ℂ) (z : Space n) : AnalyticAt ℂ (insert h i a) z := by
  apply ContDiffAt.analyticAt
  unfold insert
  refine (swapFirst (q := q) i).contDiff.contDiffAt.comp z (ContDiffAt.prodMk
    (contDiffAt_pi.mpr fun j => ?_) (split h).contDiff.contDiffAt.snd)
  cases j with
  | none => exact contDiffAt_const
  | some j => exact (contDiffAt_apply ℂ (fun _ : Fin p => ℂ) j _).comp z (split h).contDiff.contDiffAt.fst

theorem analytic_drop (w : Ambient p q) : AnalyticAt ℂ (drop h i) w := by
  apply ContDiffAt.analyticAt
  unfold drop independentProjection
  fun_prop

theorem insert_index (a : ℂ) (z : Space n) : (insert h i a z).1 i = a := by
  simp [insert]

theorem drop_insert (a : ℂ) (z : Space n) : drop h i (insert h i a z) = z := by
  rw [drop, insert, swapFirst_swapFirst]
  exact (split h).symm_apply_apply z

theorem insert_drop (w : Ambient p q) : insert h i (w.1 i) (drop h i w) = w := by
  rw [insert, drop, (split h).apply_symm_apply]
  conv_rhs => rw [← swapFirst_swapFirst i w]
  apply (swapFirst i).injective
  refine Prod.ext (funext fun j => ?_) rfl
  cases j <;> simp [independentProjection]

theorem drop_zero : drop h i 0 = 0 := by
  rw [drop, map_zero]
  exact map_zero (split h).symm

theorem insert_zero : insert h i 0 0 = 0 := by
  simpa only [drop_zero] using! insert_drop h i 0

theorem insert_ne {w : Ambient p q} (hw : ∀ j, w.1 j ≠ 0) :
    ∀ j, j ≠ i → (insert h i 0 (drop h i w)).1 j ≠ 0 := by
  intro j hj
  rw [insert, drop, (split h).apply_symm_apply, swapFirst_fst]
  generalize he : Equiv.swap none i j = k
  cases k with
  | none =>
    have := congrArg (Equiv.swap none i) he
    exact (hj (by simpa using this)).elim
  | some k => exact hw _

theorem regular_near {z : Space n} {P : Space n → Prop}
    (hz : insert h i 0 z ∈ ball 0 1) (hp : ∀ᶠ v in 𝓝 z, P v) :
    ∃ v, P v ∧ ∀ j, j ≠ i → (insert h i 0 v).1 j ≠ 0 := by
  let w := insert h i 0 z
  have hh : ∀ᶠ u in 𝓝 w, P (drop h i u) := by
    apply (analytic_drop h i w).continuousAt.eventually
    rwa [show drop h i w = z from drop_insert h i _ _]
  obtain ⟨u, hu, hv⟩ := (mem_closure_iff_frequently.mp
    (Branches.subset_closure_punctured hz) |>.and_eventually hh).exists
  exact ⟨_, hv, insert_ne h i hu.2⟩

end Face

open Face

/-- Parameter maps for a fixed chart and all of its central faces. -/
@[expose] def faceMap (c : Chart Y) (h : c.p + c.q = n) (i : Option (Fin c.p)) :
    Space n → Y := c.map ∘ insert h i 0

variable {M : Model Y} {z : Space n} {h : c.p + c.q = n} {i : Option (Fin c.p)}

theorem faceMap_continuous (hz : insert h i 0 z ∈ ball 0 1) :
    ContinuousAt (faceMap c h i) z :=
  (c.continuousAt_map hz).comp (analytic_insert h i _ _).continuousAt

theorem faceMap_central (hc : c ∈ M.atlas) (hz : insert h i 0 z ∈ ball 0 1) :
    faceMap c h i z ∈ M.fibre 0 := by
  rw [M.mem_fibre, faceMap, Function.comp_apply, M.equation c hc _ hz,
    Finset.prod_eq_zero (Finset.mem_univ i) (insert_index h i 0 z), mul_zero]

theorem faceMap_cover (hc : c ∈ M.atlas) (hd : c.p + c.q = n)
    {y : Y} (hy : y ∈ M.fibre 0) (hu : y ∈ c.region) :
    ∃ (i : Option (Fin c.p)) (z : Space n), insert hd i 0 z ∈ ball 0 1 ∧ faceMap c hd i z = y := by
  obtain ⟨w, hw, rfl⟩ := hu
  rw [M.mem_fibre, M.equation c hc w hw] at hy
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left c.a_ne)
  refine ⟨i, drop hd i w, ?_, ?_⟩
  · rwa [← hi, insert_drop]
  · rw [faceMap, Function.comp_apply, ← hi, insert_drop]

end SmallEigenvalues.Resolved
