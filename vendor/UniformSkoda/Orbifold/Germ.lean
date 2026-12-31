-- Adapted from Li24 for SmallEigenvalues. See vendor-licenses/li24/SOURCE.txt.
module

public import UniformSkoda.Snc.Family
import Hironaka.Manifold.BlowUp.Lift
import Mathlib.Tactic

public section
noncomputable section

open Set Filter Topology Metric

namespace UniformSkoda.Orbifold

variable {p q : ℕ}

/-- A holomorphic function vanishing on the germ of a coordinate
hyperplane has its local equation as an analytic factor. -/
theorem exists_coord_factor (i : Option (Fin p)) {z : Ambient p q} {f : Ambient p q → ℂ}
    (hf : AnalyticAt ℂ f z) (h : ∀ᶠ w in 𝓝 z, w.1 i = 0 → f w = 0) :
    ∃ φ : Ambient p q → ℂ, AnalyticAt ℂ φ z ∧
      ∀ᶠ w in 𝓝 z, f w = w.1 i * φ w := by
  let e := Fintype.equivFin (Option (Fin p) ⊕ Fin q)
  let L : Ambient p q ≃L[ℂ] (Fin (Fintype.card (Option (Fin p) ⊕ Fin q)) → ℂ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm.trans
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm)).toContinuousLinearEquiv
  let k := e (.inl i)
  have hL (w : Ambient p q) : L w k = w.1 i := by
    change ((LinearEquiv.sumArrowLequivProdArrow (Option (Fin p)) (Fin q) ℂ ℂ).symm w)
      (e.symm (e (.inl i))) = _
    rw [e.symm_apply_apply]
    rfl
  have ha : AnalyticAt ℂ (f ∘ L.symm) (L z) :=
    hf.comp_of_eq (L.symm.analyticAt _) (L.symm_apply_apply z)
  have hz : Tendsto L.symm (𝓝 (L z)) (𝓝 z) := by
    simpa using L.symm.continuousAt (x := L z) |>.tendsto
  obtain ⟨U, hU, ho, hm⟩ := _root_.eventually_nhds_iff.mp (ha.eventually_analyticAt.and (hz.eventually h))
  have h0 (w) (hw : w ∈ U) (hw0 : w k = 0) : (f ∘ L.symm) w = 0 :=
    (hU w hw).2 (by rw [← hL, L.apply_symm_apply, hw0])
  let g := Manifold.coordQuot k (f ∘ L.symm)
  have hg : AnalyticAt ℂ g (L z) :=
    Manifold.analyticOnNhd_coordQuot k _ ho (fun w hw => (hU w hw).1) h0 _ hm
  refine ⟨g ∘ L, hg.comp (L.analyticAt _), ?_⟩
  filter_upwards [L.continuousAt.eventually (ho.eventually_mem hm)] with w hw
  have he : (L w) k * g (L w) = f (L.symm (L w)) := Manifold.mul_coordQuot k _ h0 hw
  rw [hL, L.symm_apply_apply] at he
  exact he.symm

end UniformSkoda.Orbifold
