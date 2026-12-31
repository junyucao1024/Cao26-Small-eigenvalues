module

public import SmallEigenvalues.Transport.Average

/-!
# Inverse differentials of quotient chart lifts

Two lifts over the same map differ by one deck transformation as germs.
Their inverse derivatives differ by the inverse unitary action. We keep
the inverse derivative explicit so that its smooth dependence can be
read from the inverse transition.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Kummer UniformSkoda.Orbifold
open scoped Topology ContDiff Manifold ComplexConjugate

namespace SmallEigenvalues.Transport

variable {Y : Type*} [TopologicalSpace Y] {M : Model Y}
    {c d k : Chart Y} {p q : ℕ}

variable {z : Ambient c.p c.q} {w : Ambient d.p d.q} {u : Ambient k.p k.q}
    {F : Ambient c.p c.q → Ambient d.p d.q}
    {A : Set (Chart Y)} {e : ∀ c ∈ A, Exponents c.p}
    {T : OpenPartialHomeomorph (Ambient c.p c.q) (Ambient d.p d.q)}

theorem transition_at (h : IsTransition c d z w T) {v : Ambient c.p c.q}
    (hv : v ∈ T.source) : IsTransition c d v (T v) T :=
  ⟨hv, rfl, h.subset_source, h.subset_target, h.analytic, h.analytic_symm, h.commutes⟩

theorem transition_symm (h : IsTransition c d z w T) : IsTransition d c w z T.symm := by
  have hw : w ∈ T.target := h.center ▸ T.map_source h.source
  refine ⟨hw, h.center ▸ T.left_inv h.source, h.subset_target, h.subset_source,
    h.analytic_symm, h.analytic, fun v hv => ?_⟩
  exact ((h.commutes _ (T.map_target hv)).trans (congrArg d.map (T.right_inv hv))).symm

theorem differential_left (h : IsTransition c d z w T) (v : Ambient c.p c.q) :
    fderiv ℂ T.symm w (fderiv ℂ T z v) = v := by
  have he : T.symm ∘ T =ᶠ[𝓝 z] id := eventually_of_mem
    (T.open_source.mem_nhds h.source) fun _ h' => T.left_inv h'
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (h.analytic_symm _ (T.map_source h.source)).differentiableAt
    h.isLift.analytic.differentiableAt, h.center, fderiv_id] at hd
  exact DFunLike.congr_fun hd v

/-- Linear map bringing a frame from d back to c. -/
@[expose] def BringsBack (c d : Chart Y) (z : Ambient c.p c.q) (w : Ambient d.p d.q)
    (L : Ambient d.p d.q →L[ℂ] Ambient c.p c.q) : Prop :=
  ∃ F : Ambient c.p c.q → Ambient d.p d.q, IsLift c d z w F ∧
    (∀ v, L (fderiv ℂ F z v) = v) ∧ ∀ v, fderiv ℂ F z (L v) = v

namespace BringsBack

variable {L : Ambient d.p d.q →L[ℂ] Ambient c.p c.q}
    {P : Ambient k.p k.q →L[ℂ] Ambient d.p d.q}

theorem refl (c : Chart Y) {z : Ambient c.p c.q} (hz : z ∈ ball 0 1) :
    BringsBack c c z z (ContinuousLinearMap.id ℂ _) :=
  ⟨id, IsLift.refl c hz, by simp, by simp⟩

theorem of_transition (h : IsTransition c d z w T) :
    BringsBack c d z w (fderiv ℂ T.symm w) :=
  ⟨T, h.isLift, differential_left h, differential_left (transition_symm h)⟩

theorem comp (hl : BringsBack c d z w L) (hp : BringsBack d k w u P) :
    BringsBack c k z u (L.comp P) := by
  obtain ⟨F, hF, hFl, hFr⟩ := hl
  obtain ⟨G, hG, hGl, hGr⟩ := hp
  have hd : fderiv ℂ (G ∘ F) z = (fderiv ℂ G w).comp (fderiv ℂ F z) := by
    have h : DifferentiableAt ℂ G (F z) := hF.center.symm ▸ hG.analytic.differentiableAt
    rw [fderiv_comp _ h hF.analytic.differentiableAt, hF.center]
  exact ⟨_, hG.comp hF, fun v => by rw [hd]; simp only [ContinuousLinearMap.comp_apply, hGl, hFl],
    fun v => by rw [hd]; simp only [ContinuousLinearMap.comp_apply, hFr, hGr]⟩

theorem compare (hq : IsQuotientAtlas A e) (hd : d ∈ A)
    {w' : Ambient d.p d.q} {L' : Ambient d.p d.q →L[ℂ] Ambient c.p c.q}
    (hl : BringsBack c d z w L) (hl' : BringsBack c d z w' L') :
    ∃ δ : DeckGroup (e d hd), w' = Average.rot δ w ∧ ∀ v, L' (Average.rot δ v) = L v := by
  obtain ⟨F, hF, _, hFr⟩ := hl
  obtain ⟨G, hG, hGl, _⟩ := hl'
  obtain ⟨δ, he⟩ := hq.rigidity c d hd hF hG
  change G =ᶠ[𝓝 z] Average.rot δ ∘ F at he
  refine ⟨δ, hG.center.symm.trans (he.self_of_nhds.trans
    (congrArg (Average.rot δ) hF.center)), fun v => ?_⟩
  have hh := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (Average.rot δ).differentiableAt hF.analytic.differentiableAt,
    (Average.rot δ).hasFDerivAt.fderiv] at hh
  have h := hGl (L v)
  rwa [hh, ContinuousLinearMap.comp_apply, hFr] at h

end BringsBack
end SmallEigenvalues.Transport
