module

public import SmallEigenvalues.Regular.Background
public import SmallEigenvalues.Regular.Box
public import SmallEigenvalues.Geometry.Realization
import SmallEigenvalues.Semi.Form

/-!
# The induced Kähler metric on a regular level

The frame chosen at a point has no effect on the value of the form.
We obtain local smooth representatives by cutting off the potentials.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

open ContinuousAlternatingMap

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X]

namespace RelativeForm

variable [CompactSpace (level π s)] [ChartedSpace (Space n) (level π s)]
    [IsManifold 𝓘(ℂ, Space n) ω (level π s)]

local notation "χ" => extChartAt 𝓘(ℝ, Space n)

theorem realizes (b : RelativeForm E n π F) (hs : s ≠ 0)
    (hp : ∀ x : level π s, Param E (chartAt (Space n) x).symm (chartAt (Space n) x x)) :
    ∃ g : KahlerForm n (level π s), Realizes E F (Homeomorph.refl _) g := by
  let φ (V : Frame X) : level π s → ℝ := V.pot ∘ Subtype.val
  let A : FormField (Space n) (level π s) 2 :=
    fun x => mddbar n (φ (b.cover x.val).choose) x
  have hq (x : level π s) : Param E (χ x).symm (χ x x) := hp x
  have eq (x : level π s) : (Subtype.val ∘ (χ x).symm) (χ x x) = x.val :=
    congrArg Subtype.val ((χ x).left_inv (mem_extChartAt_source x))
  have hd (x : level π s) (V : Frame X) (hv : V ∈ F) (hx : x.val ∈ V.domain) :
      ContDiffAt ℝ ∞ (φ V ∘ (χ x).symm) (χ x x) :=
    b.smooth_pull (hq x).1 hv (by rwa [(χ x).left_inv (mem_extChartAt_source x)])
  have hf (x : level π s) (V : Frame X) (hv : V ∈ F) (hx : x.val ∈ V.domain) :
      ContMDiffAt 𝓘(ℝ, Space n) 𝓘(ℝ) ∞ (φ V) x :=
    contMDiffAt_iff_source.mpr (hd x V hv hx).contMDiffAt.contMDiffWithinAt
  have hp' (x : level π s) (V : Frame X) (hv : V ∈ F) (hx : x.val ∈ V.domain) :
      (mddbar n (φ V) x).IsPositive := by
    refine ⟨isOneOne_ddbar ((hd x V hv hx).of_le (by simp)), fun v h => ?_⟩
    rw [mddbar, ddbar_eval ((hd x V hv hx).of_le (by simp))]
    exact half_pos (b.vertical s hs _ _ (hq x) V hv (by rwa [(χ x).left_inv (mem_extChartAt_source x)]) v h)
  have ha (x : level π s) : (A x).IsPositive :=
    hp' x _ (b.cover x.val).choose_spec.1 (b.cover x.val).choose_spec.2
  have he (x : level π s) (V : Frame X) (hv : V ∈ F) (hx : x.val ∈ V.domain) :
      A x = mddbar n (φ V) x := by
    obtain ⟨hw, hm⟩ := (b.cover x.val).choose_spec
    refine form_ext (ha x).1 (hp' x V hv hx).1 fun v => ?_
    unfold A mddbar
    rw [ddbar_eval ((hd x _ hw hm).of_le (by simp)), ddbar_eval ((hd x V hv hx).of_le (by simp))]
    exact congrArg (· / 2) (b.agree_pull (hq x).1 hw (by rwa [eq]) hv (by rwa [eq]) v)
  have hl : LocallyPotential A := by
    intro x
    obtain ⟨V, hv, hx⟩ := b.cover x.val
    have h : ∀ᶠ y : level π s in 𝓝 x, y.val ∈ V.domain :=
      continuous_subtypeVal.continuousAt.eventually (V.isOpen.eventually_mem hx)
    obtain ⟨f, hf', he'⟩ := extend_smooth_germ (h.mono fun y hy => hf y V hv hy)
    refine ⟨f, hf', ?_⟩
    filter_upwards [h, he'.eventuallyEq_nhds] with y hy hy'
    exact (he y V hv hy).trans (mddbar_congr hy').symm
  let g : KahlerForm n (level π s) :=
    { toFormField := A
      isSmooth' := hl.smooth
      isClosed' := hl.closed
      isPositive' := ha }
  exact ⟨g, fun x => b.cover x.val, hq, fun x V hv hx => ⟨hf x V hv hx, he x V hv hx⟩⟩

end RelativeForm

/-- An actual Kähler realization, with no assumption on the central fibre. -/
theorem Degeneration.realizationFor (D : Degeneration E X n) (b : RelativeForm E n D.π F)
    (hs : s ≠ 0) (hs₁ : ‖s‖ < 1) :
    ∃ _c : ChartedSpace (Space n) (level D.π s),
    ∃ _i : IsManifold 𝓘(ℂ, Space n) ω (level D.π s),
    ∃ g : KahlerForm n (level D.π s), Realizes E F (Homeomorph.refl _) g := by
  let := D.compact_space hs₁
  obtain ⟨c, i, hp⟩ := D.atlas hs hs₁
  exact ⟨c, i, b.realizes hs hp⟩

theorem Degeneration.realization (D : Degeneration E X n) (hs : s ≠ 0) (hs₁ : ‖s‖ < 1) :
    ∃ _c : ChartedSpace (Space n) (level D.π s),
    ∃ _i : IsManifold 𝓘(ℂ, Space n) ω (level D.π s),
    ∃ g : KahlerForm n (level D.π s), Realizes E D.frames (Homeomorph.refl _) g :=
  D.realizationFor (D.kahler.relative n _) hs hs₁

end SmallEigenvalues
