module

public import SmallEigenvalues.Transport.Lift

/-!
# One chart's contribution to the cometric

The contribution is read through any transition to the chosen chart.
It vanishes off a compact subset of that chart, so its extension by
zero is smooth on every other chart.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

structure Atlas (M : Model Y) where
  e : ∀ c ∈ M.atlas, Exponents c.p
  quotient : IsQuotientAtlas M.atlas e
  charts : Finset (Chart Y)
  member : ∀ c ∈ charts, c ∈ M.atlas
  cover : M.fibre 0 ⊆ ⋃ c ∈ charts, c.small

structure InverseFrame (c d : Chart Y) (z : Ambient c.p c.q) where
  image : Ambient d.p d.q
  linear : Ambient d.p d.q →L[ℂ] Ambient c.p c.q
  lift : BringsBack c d z image linear

namespace Atlas

open scoped Classical

variable {z : Ambient c.p c.q} {w : Ambient d.p d.q}
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}

variable (A : Atlas M)

/-- A fixed choice per chart. Averaging will make it invariant. -/
@[expose] def weight (d : Chart Y) : Weight (Ambient d.p d.q) :=
  Classical.choice (Weight.exists_weight _)

@[expose] def term (c : Chart Y) (b : ↥A.charts) (z : Ambient c.p c.q)
    (D : Ambient c.p c.q →L[ℂ] ℂ) : Ambient c.p c.q :=
  if h : Nonempty (InverseFrame c b.val z) then
    let l := Classical.choice h
    Average.sharp (A.e _ (A.member _ b.property)) (weight b.val) l.image l.linear D
  else 0

theorem term_eq (b : ↥A.charts) {u : Ambient b.val.p b.val.q}
    {L : Ambient b.val.p b.val.q →L[ℂ] Ambient c.p c.q}
    (hl : BringsBack c b.val z u L) (D : Ambient c.p c.q →L[ℂ] ℂ) :
    A.term c b z D =
      Average.sharp (A.e _ (A.member _ b.property)) (weight b.val) u L D := by
  have hn : Nonempty (InverseFrame c b.val z) := ⟨⟨u, L, hl⟩⟩
  let l := Classical.choice hn
  rw [term, dite_eq_left hn]
  obtain ⟨δ, hu, he⟩ := BringsBack.compare A.quotient (A.member _ b.property) hl l.lift
  change Average.sharp _ _ l.image l.linear D = _
  rw [hu]
  exact Average.invariant _ _ _ _ δ he D

theorem term_off (b : ↥A.charts) (hn : c.map z ∉ b.val.map '' closedBall 0 (15/16))
    (D : Ambient c.p c.q →L[ℂ] ℂ) : A.term c b z D = 0 := by
  by_cases h : Nonempty (InverseFrame c b.val z)
  · obtain ⟨⟨u, L, hl⟩⟩ := h
    rw [A.term_eq b hl]
    obtain ⟨_, hf, _⟩ := hl
    exact Average.vanishes _ _ _ (fun h => hn ⟨u, h, hf.eq.symm⟩) _
  simp [term, h]

theorem term_nonneg (b : ↥A.charts) (D : Ambient c.p c.q →L[ℂ] ℂ) :
    0 ≤ (D (A.term c b z D)).re := by
  by_cases h : Nonempty (InverseFrame c b.val z)
  · obtain ⟨⟨_, _, hl⟩⟩ := h
    rw [A.term_eq b hl]
    exact Average.nonneg _ _ _ _ _
  simp [term, h]

theorem term_scale (b : ↥A.charts) (D : Ambient c.p c.q →L[ℂ] ℂ) (a : ℂ) :
    A.term c b z (a • D) = conj a • A.term c b z D := by
  by_cases h : Nonempty (InverseFrame c b.val z)
  · obtain ⟨⟨_, _, hl⟩⟩ := h
    rw [A.term_eq b hl, A.term_eq b hl]
    exact Average.scale _ _ _ _ _ _
  simp [term, h]

theorem term_change (hd : d ∈ M.atlas) (ht : IsTransition c d z w T)
    (b : ↥A.charts) (D : Ambient d.p d.q →L[ℂ] ℂ) :
    fderiv ℂ T z (A.term c b z (D.comp (fderiv ℂ T z))) = A.term d b w D := by
  by_cases hy : d.map w ∈ b.val.region
  · obtain ⟨u, hu, he⟩ := hy
    obtain ⟨P, _, hp, _⟩ := A.quotient.transition d hd _ (A.member _ b.property)
      ⟨w, ht.isLift.target⟩ ⟨u, hu⟩ he.symm
    have hL := BringsBack.of_transition hp
    rw [A.term_eq b ((BringsBack.of_transition ht).comp hL), A.term_eq b hL, Average.natural]
    have hi : (fderiv ℂ T z).comp
        ((fderiv ℂ T.symm w).comp (fderiv ℂ P.symm u)) = fderiv ℂ P.symm u :=
      ContinuousLinearMap.ext fun _ => differential_left (transition_symm ht) _
    rw [hi]
  have hn : d.map w ∉ b.val.map '' closedBall 0 (15/16) :=
    fun h => hy (image_mono (closedBall_subset_ball (by norm_num : (15:ℝ)/16 < 1)) h)
  rw [A.term_off b hn, A.term_off b (show c.map z ∉ _ from mt
    (fun h => ht.isLift.eq ▸ h) hn), map_zero]

theorem term_smooth [T2Space Y] (hc : c ∈ M.atlas) (b : ↥A.charts)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {x : Z}
    {f : Z → Ambient c.p c.q} {D : Z → Ambient c.p c.q →L[ℂ] ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hD : ContDiffAt ℝ ∞ D x) (hz : f x ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (fun a => A.term c b (f a) (D a)) x := by
  by_cases hy : c.map (f x) ∈ b.val.region
  · obtain ⟨u, hu, he⟩ := hy
    obtain ⟨P, _, hp, _⟩ := A.quotient.transition c hc _ (A.member _ b.property)
      ⟨f x, hz⟩ ⟨u, hu⟩ he.symm
    have hs : f x ∈ P.source := hp.source
    have hg : ContDiffAt ℝ ∞ (P ∘ f) x :=
      ((hp.analytic _ hs).contDiffAt.restrict_scalars ℝ).comp x hf
    have hl : ContDiffAt ℝ ∞ (fun a => fderiv ℂ P.symm (P (f a))) x :=
      (((hp.analytic_symm _ (P.map_source hs)).fderiv.contDiffAt).restrict_scalars ℝ).comp x hg
    refine (Average.smooth (A.e _ (A.member _ b.property)) (weight b.val) hg hl hD).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually (P.open_source.eventually_mem hs)] with a ha
    exact A.term_eq b (BringsBack.of_transition (transition_at hp ha)) _
  let K := b.val.map '' closedBall 0 (15/16)
  have sub : closedBall (0 : Ambient b.val.p b.val.q) (15/16) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hk : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (b.val.continuous.mono sub)).isClosed
  have hn : c.map (f x) ∈ Kᶜ := fun h => hy (image_mono sub h)
  apply (contDiffAt_const (c := (0 : Ambient c.p c.q))).congr_of_eventuallyEq
  exact (((c.continuousAt_map hz).comp hf.continuousAt).eventually
    (hk.isOpen_compl.eventually_mem hn)).mono fun _ h => A.term_off b h _

end Atlas
end SmallEigenvalues.Transport
