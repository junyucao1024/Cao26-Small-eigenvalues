module

public import SmallEigenvalues.Regular.Singular
public import UniformSkoda.TransportPsh

/-!
# Rescaling tests including their poles

Changing the denominator in the local correction from L to M amounts
to multiplying the normalized potential by L/M. This works at a pole
and respects the extended exponential integrand.
-/

public section
noncomputable section

open Set Filter MeasureTheory UniformSkoda UniformSkoda.Snc
open scoped Topology ContDiff Manifold ENNReal

namespace SmallEigenvalues.LogTest

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {F : Set (Frame X)}
    {s : ℂ} {n : ℕ} {D : Degeneration E X n} {L M d : ℝ}

theorem correction (a : EReal) (b L : ℝ) {d : ℝ} (hd : 0 < d) :
    (d : EReal) * (a + ((b / (d * L) : ℝ) : EReal)) =
      (d : EReal) * a + ((b / L : ℝ) : EReal) := by
  cases a with
  | bot => simp [EReal.coe_mul_bot_of_pos hd]
  | top => simp [EReal.coe_mul_top_of_pos hd]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add,
      ← mul_div_assoc, mul_div_mul_left _ _ hd.ne']

@[expose] def rescale (Z : LogTest D s F L) (hd : 0 < d) (he : L = d * M) :
    LogTest D s F M := by
  refine ⟨Z.fibre, fun x => (d : EReal) * Z.u x, ?_, ?_, ?_, ?_⟩
  · exact upperSemicontinuousOn_univ_iff.mp
      (upperSemicontinuousOn_pos_mul (Z.upper.upperSemicontinuousOn univ) hd)
  · intro x
    exact (mul_le_mul_of_nonneg_left (Z.nonpos x) (EReal.coe_nonneg.mpr hd.le)).trans_eq
      (mul_zero _)
  · obtain ⟨x, hx⟩ := Z.maximum
    exact ⟨x, by simp [hx]⟩
  intro q U ho hq V hv hm
  have hp := plurisubharmonicOn_pos_mul (Z.corrected q U ho hq V hv hm) hd
  intro z hz
  apply (hp z hz).congr
  exact .of_forall fun w => by simpa only [← he] using correction (Z.u (q w)) (V.pot (q w).val) M hd

theorem weight_rescale (Z : LogTest D s F L) (hd : 0 < d) (he : L = d * M)
    (a : ℝ) (x : level D.π s) :
    (Z.rescale hd he).weight a x = Z.weight (d * a) x := by
  change Skoda.exponentialWeight a ((d : EReal) * Z.u x) = _
  rw [weight, Skoda.exponentialWeight, Skoda.exponentialWeight, ← mul_assoc,
    ← EReal.coe_mul, neg_mul, mul_comm a]

end SmallEigenvalues.LogTest
