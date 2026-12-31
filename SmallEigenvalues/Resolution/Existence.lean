module

public import SmallEigenvalues.Resolution.Data
public import UniformSkoda.Orbifold.Atlas
import SmallEigenvalues.Resolution.Modification
import UniformSkoda.Reduction.RamifiedFamilyHolomorphic

/-!
# Holomorphic reduction of the given Kähler degeneration

The modification, ramification degree and analytic quotient atlas are
constructed here. The Kähler potentials on the product charts are those
of the original space pulled back through both maps.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.Reduction
open scoped UniformSkoda.Reduction.Modification
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

universe u v

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

private theorem resolve_manifold {M : AnalyticManifold.{u} ℂ E}
    (D : Degeneration E M n) {F : Set (Frame M)} (b : LocalPotentials E F) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (R : Resolved D Y F),
      ∃ e, Orbifold.IsQuotientAtlas R.model.atlas e := by
  obtain ⟨B⟩ := modification_univ (M := M) D.coordinates D.holomorphic
  let i := Homeomorph.Set.univ M
  obtain ⟨ρ, hρ, hk⟩ := D.proper_at_zero
  have hp : IsCompact ((fun x : (univ : Set M) => D.π x) ⁻¹' closedBall 0 ρ) :=
    i.isCompact_preimage.mpr hk
  have hconn : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      IsPreconnected ((fun x : (univ : Set M) => D.π x) ⁻¹' {s}) :=
    D.eventually_connected.mono fun _ hs => i.isPreconnected_preimage.mpr hs
  let f := Subtype.val ∘ B.f
  choose V hv hv' using b.cover
  let U := fun x => f ⁻¹' (V (f x)).domain
  let φ := fun x => (V (f x)).pot ∘ f
  have hφ (x : B.X) (_ : B.π x = 0) : U x ∈ 𝓝 x ∧ ContinuousOn (φ x) (U x) :=
    ⟨B.analytic.continuous.continuousAt.preimage_mem_nhds
      ((V _).isOpen.mem_nhds (hv' (f x))),
      (V _).continuous.comp B.analytic.continuous.continuousOn (mapsTo_preimage _ _)⟩
  obtain ⟨L, hL⟩ := B.uniformize D.continuous ⟨ρ, hρ, hp⟩ hconn U φ hφ
  let μ : L.R.Space → M := Subtype.val ∘ L.map
  have hb (t : ℂ) (ht : t ≠ 0) : BijOn μ (L.model.fibre t) (level D.π (t ^ L.R.N)) := by
    have h := L.fibre_bij D.continuous ht
    refine ⟨fun _ hx => h.mapsTo hx, fun _ hx _ hy he => h.injOn hx hy (Subtype.ext he), ?_⟩
    intro y hy
    obtain ⟨x, hx, he⟩ := h.surjOn (show (⟨y, mem_univ y⟩ : (univ : Set M)) ∈
      (fun x : (univ : Set M) => D.π x) ⁻¹' {t ^ L.R.N} from hy)
    exact ⟨x, hx, congrArg Subtype.val he⟩
  have hd (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) : c.p + c.q = n := by
    rw [L.atlas_eq] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    exact Nat.succ.inj (L.analytic _ hk).1
  have ha (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) (z : Ambient c.p c.q)
      (hz : z ∈ ball 0 1) :
      ContMDiffAt 𝓘(ℂ, Ambient c.p c.q) 𝓘(ℂ, E) ω (μ ∘ c.map) z :=
    (B.analytic _).comp z (L.contMDiffAt_down_chart c hc hz)
  have hi (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) (z : Ambient c.p c.q)
      (hz : z ∈ ball 0 1) (hn : L.model.π (c.map z) ≠ 0) :
      HasAnalyticLeftInverseAt (Ambient c.p c.q) E (μ ∘ c.map) z := by
    have h : D.π (μ (c.map z)) ≠ 0 := by
      rw [show D.π (μ (c.map z)) = _ from L.equation D.continuous (c.map z)]
      exact pow_ne_zero _ hn
    exact (B.inverse _ h).comp (f := L.R.down ∘ c.map) (x := z)
      (L.hasAnalyticLeftInverseAt_down_chart c hc hz hn)
      (L.contMDiffAt_down_chart c hc hz).continuousAt
  have hpot (c : Chart L.R.Space) (hc : c ∈ L.model.atlas) :
      ∃ W ∈ F, MapsTo (μ ∘ c.map) (ball 0 1) W.domain ∧
        EqOn c.pot (W.pot ∘ μ ∘ c.map) (ball 0 1) := by
    rw [L.atlas_eq] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    let W := V (f (k.d.c.map 0))
    obtain ⟨hm, he⟩ := hL _ hk
    have h (z : Ambient k.d.c.p k.d.c.q) (hz : z ∈ ball 0 1) :
        μ ((L.R.chart k hk).map z) = f (k.d.c.map (powerCoordinates k.e z)) :=
      congrArg Subtype.val (L.map_chart k hk hz)
    refine ⟨W, hv _, ?_, ?_⟩
    · intro z hz
      rw [Function.comp_apply, h z hz]
      exact hm (mapsTo_powerCoordinates_closedBall k.e_pos (ball_subset_closedBall hz))
    · intro z hz
      change k.d.c.pot (powerCoordinates k.e z) = W.pot (μ ((L.R.chart k hk).map z))
      rw [he, h z hz]
      rfl
  refine ⟨L.R.Space, inferInstance, inferInstance,
    ⟨L.model, L.R.N, L.R.pos, μ, continuous_subtypeVal.comp L.continuous_map,
      L.equation D.continuous, hb, hd, ha, hi, b, hpot⟩, L.analytic_quotient_atlas⟩

theorem Degeneration.resolveFor {X : Type u} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    (D : Degeneration E X n) {F : Set (Frame X)} (b : LocalPotentials E F) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (R : Resolved D Y F),
      ∃ e, Orbifold.IsQuotientAtlas R.model.atlas e :=
  resolve_manifold (M := { carrier := X }) D b

theorem Degeneration.resolve {X : Type u} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    (D : Degeneration E X n) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (R : Resolved D Y),
      ∃ e, Orbifold.IsQuotientAtlas R.model.atlas e :=
  D.resolveFor D.kahler.toLocalPotentials

end SmallEigenvalues
