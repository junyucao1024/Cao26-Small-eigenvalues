module

public import SmallEigenvalues.Transport.Orbit
public import UniformSkoda.TestFunction.VolumeBoundSwap

/-!
# Coordinates adapted to each face

We choose a distinguished vanishing coordinate, and move it into the
first slot. This permutation is an isometry for the polydisc norm and
preserves the base projection. In particular the flow estimates in a
first-coordinate chart apply without changing the constants.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

open Upper.Flow UniformSkoda.TestFunction

variable {A : Atlas M}

theorem norm_swap (i : Option (Fin p)) (z : Ambient p q) : ‖swapFirst i z‖ = ‖z‖ := by
  have h (w : Ambient p q) : ‖swapFirst i w‖ ≤ ‖w‖ := by
    have hl : ‖w‖ ≤ ‖w‖ := le_rfl
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_right
      (norm_nonneg _))] at hl
    rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact ⟨fun _ => hl.1 _, hl.2⟩
  exact le_antisymm (h z) (by simpa only [swapFirst_swapFirst] using h (swapFirst i z))

theorem dist_swap (i : Option (Fin p)) (z w : Ambient p q) :
    dist (swapFirst i z) (swapFirst i w) = dist z w := by
  rw [dist_eq_norm, ← map_sub, norm_swap, dist_eq_norm]

theorem swap_closed {r : ℝ} (i : Option (Fin p)) {z : Ambient p q}
    (hz : z ∈ closedBall 0 r) : swapFirst i z ∈ closedBall 0 r := by
  rwa [mem_closedBall_zero_iff, norm_swap, ← mem_closedBall_zero_iff]

theorem product_swap (a : ℂ) (i : Option (Fin p)) (z : Ambient p q) :
    productMap a (swapFirst i z) = productMap a z :=
  congrArg (a * ·) (Equiv.prod_comp (Equiv.swap none i) z.1)

theorem base_swap (a : ℂ) (i : Option (Fin p)) (z v : Ambient p q) :
    base a (swapFirst i z) (swapFirst i v) = base a z v := by
  have hd := (((smooth_product a).differentiable (by simp) (swapFirst i z)).hasFDerivAt.comp z
    (swapFirst i).hasFDerivAt)
  rw [show productMap a ∘ swapFirst (q := q) i = productMap a from funext (product_swap a i)]
    at hd
  exact DFunLike.congr_fun hd.fderiv.symm v

theorem base_le_swap (a : ℂ) (i : Option (Fin p)) (z : Ambient p q) :
    ‖base a z‖ ≤ ‖base a (swapFirst i z)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [base_swap, norm_swap] using (base a (swapFirst i z)).le_opNorm (swapFirst i v)

/-- A selected chart with a distinguished branch. -/
structure Panel (A : Atlas M) where
  c : Chart Y
  mem : c ∈ A.charts
  i : Option (Fin c.p)

namespace Panel

instance : Fintype (Panel A) :=
  Fintype.ofEquiv (Σ c : ↥A.charts, Option (Fin c.val.p))
    ⟨fun b => ⟨b.1.val, b.1.property, b.2⟩, fun P => ⟨⟨P.c, P.mem⟩, P.i⟩,
      fun _ => rfl, fun _ => rfl⟩

variable (P : Panel A) {z w : Ambient P.c.p P.c.q}

theorem member : P.c ∈ M.atlas := A.member P.c P.mem

@[expose] def map (z : Ambient P.c.p P.c.q) := P.c.map (swapFirst P.i z)

theorem continuous (hz : z ∈ ball 0 1) : ContinuousAt P.map z :=
  (P.c.continuous.continuousAt (isOpen_ball.mem_nhds (swapFirst_mem_ball P.i hz))).comp
    (swapFirst P.i).continuous.continuousAt

theorem equation (hz : z ∈ ball 0 1) : M.π (P.map z) = productMap P.c.a z :=
  (M.equation P.c P.member _ (swapFirst_mem_ball P.i hz)).trans (product_swap _ _ _)

@[expose] def active : Set (Ambient P.c.p P.c.q) :=
  ball 0 1 ∩ {z | A.denom P.c (swapFirst P.i z) ≠ 0}

@[expose] def vector (ξ : ℂ) (z : Ambient P.c.p P.c.q) : Ambient P.c.p P.c.q :=
  swapFirst P.i (A.horizontal P.c ξ (swapFirst P.i z))

variable [T2Space Y]

@[expose] def field : LiftField P.c.p P.c.q where
  a := P.c.a
  a_ne := P.c.a_ne
  active := P.active
  isOpen := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have ht := (A.smooth_denom P.member (swapFirst_mem_ball P.i hz.1)).continuousAt.comp
      (swapFirst P.i).continuous.continuousAt
    exact inter_mem (isOpen_ball.mem_nhds hz.1) (ht.eventually_ne hz.2)
  contains z hz hn := ⟨closedBall_subset_ball (by norm_num) hz,
    A.denom_ne P.mem (swap_closed _ hz) (norm_pos_iff.mp
      ((norm_pos_iff.mpr hn).trans_le (base_le_swap _ _ _)))⟩
  v := P.vector
  smooth := by
    intro ξ z hz
    have hs := ((swapFirst (q := P.c.q) P.i).contDiff (n := ∞)).restrict_scalars ℝ
    have hh := A.smooth_horizontal P.member ξ (swapFirst_mem_ball P.i hz.1) hz.2
    exact (hs.contDiffAt.comp z (hh.comp z hs.contDiffAt)).contDiffWithinAt
  bounds := by
    obtain ⟨C, hC, hc⟩ := A.horizontal_bounds P.mem
    refine ⟨C, hC, fun ξ hξ δ hδ z hz hd => ?_⟩
    obtain ⟨hv, hu⟩ := hc ξ hξ δ hδ _ (swap_closed P.i hz) (hd.trans (base_le_swap _ _ _))
    refine ⟨by rw [vector, norm_swap]; exact hv, fun w hw he => ?_⟩
    have hx := hu _ (swap_closed P.i hw) (he.trans (base_le_swap _ _ _))
    rw [← map_sub, norm_swap] at hx
    rw [vector, vector, ← map_sub, norm_swap]
    exact hx

end Panel
end SmallEigenvalues.Transport
