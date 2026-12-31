module

public import SmallEigenvalues.Transport.Frame

/-!
# Averaging a local cometric over the chart group

Pull the basis back by each deck transformation and push it forward by
the given linear map. The resulting expression is independent of which
representative and inverse derivative were chosen in the target chart.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

namespace Average

variable {e : Exponents p} {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

local instance finite (e : Exponents p) : Fintype (DeckGroup e) :=
  @Fintype.ofFinite _ (finite_deckGroup e)

/-- The linear action of the chart group, before restriction to a disc. -/
@[expose] def rot (ζ : DeckGroup e) : Ambient p q →L[ℂ] Ambient p q where
  toFun := rotate ζ.val
  map_add' _ _ := Prod.ext (funext fun _ => mul_add _ _ _) rfl
  map_smul' _ _ := Prod.ext (funext fun _ => mul_left_comm _ _ _) rfl
  cont := continuous_rotate ζ.val

theorem rot_one (w : Ambient p q) : rot (1 : DeckGroup e) w = w := rotate_one w

theorem rot_mul (ζ η : DeckGroup e) (w : Ambient p q) :
    rot (ζ * η) w = rot ζ (rot η w) := rotate_mul ζ.val η.val w

theorem rot_norm (ζ : DeckGroup e) (w : Ambient p q) : ‖rot ζ w‖ = ‖w‖ := by
  have hn (i : Option (Fin p)) : ‖(rot ζ w).1 i‖ = ‖w.1 i‖ := by
    rw [show (rot ζ w).1 i = ((ζ.val i : ℂˣ) : ℂ) * w.1 i from rfl, norm_mul,
      Complex.norm_eq_one_of_mem_rootsOfUnity (ζ.val i).property, one_mul]
  have he : ‖(rot ζ w).1‖ = ‖w.1‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (hn i).le.trans (norm_le_pi_norm _ i)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (hn i).ge.trans (norm_le_pi_norm _ i)
  rw [Prod.norm_def, he, Prod.norm_def]
  rfl

abbrev Index (p q : ℕ) := Fin (Module.finrank ℂ (Ambient p q))

@[expose] def frame (L : Ambient p q →L[ℂ] V) (ζ : DeckGroup e) (i : Index p q) : V :=
  L (rot ζ⁻¹ (Module.finBasis ℂ (Ambient p q) i))

variable (e) (b : Weight (Ambient p q)) (w : Ambient p q) (L : Ambient p q →L[ℂ] V)

@[expose] def sharp (D : V →L[ℂ] ℂ) : V :=
  ∑ ζ : DeckGroup e, (b.f (rot ζ w) : ℂ) • Frame.dual (frame L ζ) D

theorem scale (D : V →L[ℂ] ℂ) (a : ℂ) :
    sharp e b w L (a • D) = conj a • sharp e b w L D := by
  simp only [sharp, Frame.scale, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem natural (D : W →L[ℂ] ℂ) (T : V →L[ℂ] W) :
    T (sharp e b w L (D.comp T)) = sharp e b w (T.comp L) D := by
  simp only [sharp, map_sum, map_smul, Frame.natural]
  rfl

theorem nonneg (D : V →L[ℂ] ℂ) : 0 ≤ (D (sharp e b w L D)).re := by
  simp only [sharp, map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (b.nonneg _) (Frame.nonneg _ _)

theorem positive {D : Ambient p q →L[ℂ] ℂ} (hw : w ∈ closedBall 0 (7/8)) (hd : D ≠ 0) :
    0 < (D (sharp e b w (ContinuousLinearMap.id ℂ _) D)).re := by
  simp only [sharp, map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  refine Finset.sum_pos' (fun _ _ => mul_nonneg (b.nonneg _) (Frame.nonneg _ _))
    ⟨1, Finset.mem_univ _, ?_⟩
  rw [rot_one]
  refine mul_pos (b.positive hw) (Frame.positive _ ?_)
  simpa only [frame, inv_one, rot_one, ContinuousLinearMap.id_apply] using Frame.basis_detects D hd

theorem vanishes {w : Ambient p q} (hw : w ∉ closedBall 0 (15/16)) (D : V →L[ℂ] ℂ) :
    sharp e b w L D = 0 := by
  apply Finset.sum_eq_zero
  intro ζ _
  have hn : rot ζ w ∉ closedBall 0 (15/16) := by simpa only [mem_closedBall_zero_iff, rot_norm] using hw
  rw [b.vanishes hn, Complex.ofReal_zero, zero_smul]

theorem invariant (δ : DeckGroup e) {L' : Ambient p q →L[ℂ] V}
    (he : ∀ v, L' (rot δ v) = L v) (D : V →L[ℂ] ℂ) :
    sharp e b (rot δ w) L' D = sharp e b w L D := by
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun ζ => ?_
  have hf : frame L' ζ = frame L (ζ * δ) := by
    funext i
    rw [frame, frame, ← he, ← rot_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [Equiv.coe_mulRight, rot_mul, hf]

theorem smooth {z : Z} {w : Z → Ambient p q} {L : Z → Ambient p q →L[ℂ] V}
    {D : Z → V →L[ℂ] ℂ} (hw : ContDiffAt ℝ ∞ w z) (hl : ContDiffAt ℝ ∞ L z)
    (hd : ContDiffAt ℝ ∞ D z) :
    ContDiffAt ℝ ∞ (fun u => sharp e b (w u) (L u) (D u)) z := by
  refine ContDiffAt.sum fun ζ _ => ContDiffAt.smul ?_ (Frame.smooth (fun _ =>
    Frame.smooth_apply hl contDiffAt_const) hd)
  have ht := ((rot (q := q) ζ).contDiff.restrict_scalars ℝ).contDiffAt.comp z hw
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z (b.smooth.contDiffAt.comp z ht)

end Average
end SmallEigenvalues.Transport
