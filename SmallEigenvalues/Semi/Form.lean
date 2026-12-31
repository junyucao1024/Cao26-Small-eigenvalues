module

public import SmallEigenvalues.Fibre.Gradient

/-!
# A semipositive form on a degeneration

The ambient form is specified by smooth local potentials. It may be
degenerate in every direction on some central components. On nonzero
fibres strict positivity is required only on the kernel of the base
differential. The restricted Kähler form is constructed here.
-/

public section
noncomputable section

open Set Filter Metric ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold MatrixOrder ComplexOrder

namespace SmallEigenvalues

open Fibre

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}

structure Semipositive (S : Family E X I (n + 1)) where
  frames : Set (Frame X)
  cover : ∀ x, ∃ V ∈ frames, x ∈ V.domain
  smooth : ∀ (P : S.Polydisc) (V : Frame X), V ∈ frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain → ContDiffAt ℝ ∞ (V.pot ∘ P.map) z
  agree : ∀ (P : S.Polydisc) (V W : Frame X), V ∈ frames → W ∈ frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain → P.map z ∈ W.domain →
    ∀ v, levi (V.pot ∘ P.map) z v = levi (W.pot ∘ P.map) z v
  nonneg : ∀ (P : S.Polydisc) (V : Frame X), V ∈ frames →
    ∀ z ∈ closedBall 0 1, P.map z ∈ V.domain →
    ∀ v, 0 ≤ levi (V.pot ∘ P.map) z v
  vertical : ∀ (P : S.Polydisc) (V : Frame X), V ∈ frames →
    ∀ z ∈ ball 0 1, P.map z ∈ V.domain → S.π (P.map z) ≠ 0 →
    ∀ v ∈ tangent P.a z, v ≠ 0 → 0 < levi (V.pot ∘ P.map) z v

namespace Fibre

variable {t : ℂ} [ht : Nearby S t] {P : S.Polydisc} {x : S.fibre t} {z : Ambient P.p P.q}

theorem tangent_toAmbient (hz : z ∈ ball 0 1) (hx : P.map z = x.val) (v : Space n) :
    fderiv ℂ (toAmbient P x) (ec x x) v ∈ tangent P.a z := by
  have h := analytic_toAmbient hz hx
  have he : productMap P.a ∘ toAmbient P x =ᶠ[𝓝 (ec x x)] Function.const _ t := by
    have hm : toAmbient P x (ec x x) ∈ ball 0 1 := by rwa [toAmbient_self hz hx]
    filter_upwards [h.continuousAt.eventually (isOpen_ball.eventually_mem hm),
      pull_chart hz hx S.π] with w hw hw'
    change P.a * ∏ i, (toAmbient P x w).1 i = t
    rw [← P.equation _ (ball_subset_closedBall hw)]
    exact hw'.symm.trans ((ec x).symm w).property
  have hd := he.fderiv_eq (𝕜 := ℂ)
  have hf : DifferentiableAt ℂ (productMap P.a) (toAmbient P x (ec x x)) := by
    unfold productMap
    fun_prop
  rw [fderiv_comp _ hf h.differentiableAt, toAmbient_self hz hx, fderiv_const] at hd
  exact congrArg (fun L => L v) hd

theorem toAmbient_ne_zero (h : S.KahlerPotentials) (hz : z ∈ ball 0 1)
    (hx : P.map z = x.val) {v : Space n} (hv : v ≠ 0) :
    fderiv ℂ (toAmbient P x) (ec x x) v ≠ 0 := by
  have hp := ((induced h t).isPositive x).2 v hv
  intro he
  rw [induced_length h hz hx, he] at hp
  simp [Family.AmbientMetric.lengthSq, matrixLength] at hp

theorem form_ext {α β : Space n [⋀^Fin 2]→L[ℝ] ℝ} (ha : α.IsOneOne) (hb : β.IsOneOne)
    (h : ∀ v, α ![v, Complex.I • v] = β ![v, Complex.I • v]) : α = β := by
  apply ha.ext hb
  apply le_antisymm
  · exact (isNonneg_sub_iff hb ha).mp ⟨hb.sub ha, fun v => sub_nonneg.mpr (h v).le⟩
  · exact (isNonneg_sub_iff ha hb).mp ⟨ha.sub hb, fun v => sub_nonneg.mpr (h v).ge⟩

end Fibre

namespace Semipositive

variable (b : Semipositive S) {t : ℂ} [ht : Nearby S t] {x : S.fibre t}
    {P : S.Polydisc} {z : Ambient P.p P.q} {V : Frame X}

theorem smooth_restrict (hv : V ∈ b.frames) (hm : x.val ∈ V.domain) :
    ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (Fibre.restrict (S := S) t V) x := by
  obtain ⟨P, z, hz, hx⟩ := ht.cover x
  exact smooth_pull_at hz hx (b.smooth P V hv z (ball_subset_closedBall hz) (hx.symm ▸ hm))

theorem germ (hv : V ∈ b.frames) (hm : x.val ∈ V.domain) :
    ∃ f : S.fibre t → ℝ, ContMDiff 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ f ∧
      f =ᶠ[𝓝 x] Fibre.restrict (S := S) t V := by
  have hx : ∀ᶠ y in 𝓝 x, y.val ∈ V.domain :=
    continuous_subtypeVal.continuousAt.eventually (V.isOpen.eventually_mem hm)
  exact extend_smooth_germ (hx.mono fun _ hy => b.smooth_restrict hv hy)

theorem type_restrict (hv : V ∈ b.frames) (hm : x.val ∈ V.domain) :
    (mddbar n (Fibre.restrict (S := S) t V) x).IsOneOne := by
  obtain ⟨f, hf, he⟩ := b.germ hv hm
  rw [← mddbar_congr he]
  exact isOneOne_mddbar hf x

@[expose] def form (b : Semipositive S) (t : ℂ) [Nearby S t] :
    FormField (Space n) (S.fibre t) 2 := fun x =>
  mddbar n (Fibre.restrict (S := S) t (b.cover x.val).choose) x

theorem form_eq (hv : V ∈ b.frames) (hm : x.val ∈ V.domain) :
    b.form t x = mddbar n (Fibre.restrict (S := S) t V) x := by
  obtain ⟨hw, hy⟩ := (b.cover x.val).choose_spec
  refine form_ext (b.type_restrict hw hy) (b.type_restrict hv hm) ?_
  obtain ⟨P, z, hz, hx⟩ := ht.cover x
  have h := ball_subset_closedBall hz
  have h₁ : P.map z ∈ (b.cover x.val).choose.domain := by rwa [hx]
  have h₂ := hx.symm ▸ hm
  intro v
  unfold form Fibre.restrict
  rw [mddbar_pull hz hx ((b.smooth P _ hw z h h₁).of_le (by simp)),
    mddbar_pull hz hx ((b.smooth P _ hv z h h₂).of_le (by simp)),
    b.agree P _ _ hw hv z h h₁ h₂]

theorem local_potential : LocallyPotential (b.form t) := by
  intro x
  obtain ⟨V, hv, hm⟩ := b.cover x.val
  obtain ⟨f, hf, he⟩ := b.germ hv hm
  refine ⟨f, hf, ?_⟩
  have hx : ∀ᶠ y in 𝓝 x, y.val ∈ V.domain :=
    continuous_subtypeVal.continuousAt.eventually (V.isOpen.eventually_mem hm)
  filter_upwards [hx, he.eventuallyEq_nhds] with y hy hye
  exact (b.form_eq hv hy).trans (mddbar_congr hye).symm

theorem evaluation (hz : z ∈ ball 0 1) (hx : P.map z = x.val)
    (hv : V ∈ b.frames) (hm : P.map z ∈ V.domain) (v : Space n) :
    b.form t x ![v, Complex.I • v] =
      levi (V.pot ∘ P.map) z (fderiv ℂ (toAmbient P x) (ec x x) v) / 2 := by
  rw [b.form_eq hv (hx ▸ hm)]
  exact mddbar_pull hz hx ((b.smooth P _ hv z (ball_subset_closedBall hz) hm).of_le (by simp)) v

theorem form_positive (h : S.KahlerPotentials) (x : S.fibre t) : (b.form t x).IsPositive := by
  obtain ⟨P, z, hz, hx⟩ := ht.cover x
  obtain ⟨V, hv, hm⟩ := b.cover (P.map z)
  refine ⟨b.type_restrict (b.cover x.val).choose_spec.1 (b.cover x.val).choose_spec.2,
    fun v hne => ?_⟩
  rw [b.evaluation hz hx hv hm]
  have ht' : S.π (P.map z) ≠ 0 := by
    rw [hx, show S.π x.val = t from x.property]
    exact ht.ne
  exact half_pos (b.vertical P V hv z hz hm ht' _ (tangent_toAmbient hz hx v)
    (toAmbient_ne_zero h hz hx hne))

/-- The restriction uses no uniform ellipticity hypothesis. -/
@[expose] def induced (h : S.KahlerPotentials) (t : ℂ) [Nearby S t] :
    KahlerForm n (S.fibre t) where
  toFormField := b.form t
  isSmooth' := b.local_potential.smooth
  isClosed' := b.local_potential.closed
  isPositive' := b.form_positive h

end Semipositive
end SmallEigenvalues
