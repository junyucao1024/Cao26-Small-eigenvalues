module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Truncated potentials in extrinsic coordinates

All radii here are positive. Keeping the denominator regularized
allows the argument to use ordinary real integrals, including on the
diagonal.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace SmallEigenvalues.Sobolev

variable {M E : Type*} [PseudoMetricSpace E] {d : ℕ} {z : M → E} {x y : M} {r s K : ℝ}
    {W A : Set M}

@[expose] def window (W : Set M) (z : M → E) (x : M) (r : ℝ) :=
  W ∩ z ⁻¹' ball (z x) r

@[expose] def kernel (d : ℕ) (z : M → E) (r : ℝ) (x y : M) :=
  ((dist (z y) (z x) + r) ^ (d - 1))⁻¹

theorem kernel_pos (d : ℕ) (z : M → E) (hr : 0 < r) (x y : M) :
    0 < kernel d z r x y := by unfold kernel; positivity

theorem kernel_comm (d : ℕ) (z : M → E) (r : ℝ) (x y : M) :
    kernel d z r x y = kernel d z r y x := by simp only [kernel, dist_comm (z y) (z x)]

theorem kernel_mono (d : ℕ) (z : M → E) (hr : 0 < r) (hs : r ≤ s) (x y : M) :
    kernel d z s x y ≤ kernel d z r x y := by
  unfold kernel
  gcongr

theorem kernel_upper (d : ℕ) (z : M → E)
    (h : s ≤ dist (z y) (z x) + r) (hs : 0 < s) :
    kernel d z r x y ≤ (s ^ (d - 1))⁻¹ := by
  unfold kernel
  gcongr

variable [TopologicalSpace M]

theorem window_open (hw : IsOpen W) (hz : Continuous z) (x : M) (r : ℝ) :
    IsOpen (window W z x r) := hw.inter (isOpen_ball.preimage hz)

theorem kernel_cont (d : ℕ) (hz : Continuous z) (hr : 0 < r) :
    Continuous (Function.uncurry (kernel d z r)) := by
  unfold Function.uncurry kernel
  exact (((hz.comp continuous_snd).dist (hz.comp continuous_fst)).add continuous_const
    |>.pow _).inv₀ fun _ => by dsimp; positivity

theorem kernel_cont_right (d : ℕ) (hz : Continuous z) (hr : 0 < r) (x : M) :
    Continuous (kernel d z r x) :=
  (kernel_cont d hz hr).comp (continuous_const.prodMk continuous_id)

end SmallEigenvalues.Sobolev
