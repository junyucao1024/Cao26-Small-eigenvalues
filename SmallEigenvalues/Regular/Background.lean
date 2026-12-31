module

public import SmallEigenvalues.Regular.Data

/-!
# Local potentials pulled back through holomorphic germs

The pullback of a background form is semipositive. It is strictly
positive in the presence of a holomorphic left inverse.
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

variable [IsManifold 𝓘(ℂ, E) ω X]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : A → X} {z : A}

namespace Background

theorem analytic_coord (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z) :
    ContDiffAt ℂ ω (chartAt E (f z) ∘ f) z := by
  have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (chartAt E (f z)) (f z) :=
    contMDiffOn_chart.contMDiffAt ((chartAt E (f z)).open_source.mem_nhds (mem_chart_source _ _))
  exact (h.comp z hf).contDiffAt

omit [IsManifold 𝓘(ℂ, E) ω X] [NormedSpace ℂ E] [NormedSpace ℂ A] in
theorem coord_eq (hf : ContinuousAt f z) (φ : X → ℝ) :
    φ ∘ f =ᶠ[𝓝 z] (φ ∘ (chartAt E (f z)).symm) ∘ (chartAt E (f z) ∘ f) := by
  filter_upwards [hf.eventually ((chartAt E (f z)).open_source.eventually_mem
    (mem_chart_source _ _))] with w hw
  exact congrArg φ ((chartAt E (f z)).left_inv hw).symm

theorem coord_injective (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z)
    {r : X → A} (hr : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, A) ω r (f z))
    (he : r ∘ f =ᶠ[𝓝 z] id) :
    Function.Injective (fderiv ℂ (chartAt E (f z) ∘ f) z) := by
  let c := chartAt E (f z)
  have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm (c (f z)) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  have ha : ContDiffAt ℂ ω (r ∘ c.symm) ((c ∘ f) z) :=
    (hr.comp_of_eq hi (c.left_inv (mem_chart_source _ _))).contDiffAt
  have h : (r ∘ c.symm) ∘ (c ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [he, hf.continuousAt.eventually
      (c.open_source.eventually_mem (mem_chart_source _ _))] with w hw hw'
    exact (congrArg r (c.left_inv hw')).trans hw
  have hd := h.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (ha.differentiableAt (by simp))
    ((analytic_coord hf).differentiableAt (by simp)), fderiv_id] at hd
  apply Function.LeftInverse.injective (g := fderiv ℂ (r ∘ c.symm) ((c ∘ f) z))
  exact fun v => congrArg (fun L => L v) hd

end Background

namespace LocalPotentials

open Background

variable (b : LocalPotentials E F)

include b

theorem smooth_pull (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z)
    (hv : V ∈ F) (hm : f z ∈ V.domain) : ContDiffAt ℝ ∞ (V.pot ∘ f) z := by
  have h := ((analytic_coord hf).of_le (m := ∞) (by simp)).restrict_scalars ℝ
  exact ((b.smooth V hv _ hm).comp z h).congr_of_eventuallyEq
    (coord_eq (E := E) hf.continuousAt V.pot)

theorem levi_pull (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z)
    (hv : V ∈ F) (hm : f z ∈ V.domain) (v : A) :
    levi (V.pot ∘ f) z v =
      levi (V.pot ∘ (chartAt E (f z)).symm) (chartAt E (f z) (f z))
        (fderiv ℂ (chartAt E (f z) ∘ f) z v) := by
  rw [levi_congr (coord_eq (E := E) hf.continuousAt V.pot)]
  exact levi_comp (f := chartAt E (f z) ∘ f) (g := V.pot ∘ (chartAt E (f z)).symm)
    ((b.smooth V hv _ hm).of_le (by simp))
    ((analytic_coord hf).of_le (by simp)) v

theorem agree_pull (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z)
    (hv : V ∈ F) (hm : f z ∈ V.domain) (hw : W ∈ F) (hw' : f z ∈ W.domain) (v : A) :
    levi (V.pot ∘ f) z v = levi (W.pot ∘ f) z v := by
  rw [b.levi_pull hf hv hm, b.levi_pull hf hw hw']
  exact b.agree V hv W hw _ ⟨hm, hw'⟩ _

end LocalPotentials

namespace Background

variable (b : Background E F)

include b

theorem positive_pull (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z)
    {r : X → A} (hr : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, A) ω r (f z)) (he : r ∘ f =ᶠ[𝓝 z] id)
    (hv : V ∈ F) (hm : f z ∈ V.domain) {v : A} (hn : v ≠ 0) :
    0 < levi (V.pot ∘ f) z v := by
  rw [b.levi_pull hf hv hm]
  apply b.positive V hv _ hm
  exact fun h => hn ((coord_injective hf hr he) (h.trans (map_zero _).symm))

theorem nonneg_pull (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z)
    (hv : V ∈ F) (hm : f z ∈ V.domain) (v : A) :
    0 ≤ levi (V.pot ∘ f) z v := by
  rw [b.levi_pull hf hv hm]
  by_cases he : fderiv ℂ (chartAt E (f z) ∘ f) z v = 0
  · simp [he, levi, second]
  exact (b.positive V hv _ hm _ he).le

theorem relative (n : ℕ) (π : X → ℂ) : RelativeForm E n π F where
  toLocalPotentials := b.toLocalPotentials
  nonnegative V hv x hx v := by
    by_cases h : v = 0
    · simp [h, levi, second]
    exact (b.positive V hv x hx v h).le
  vertical _ _ _ _ hq _ hv hm _ hn := by
    obtain ⟨r, hr, he⟩ := hq.2
    exact b.positive_pull hq.1 hr he hv hm hn

end Background
end SmallEigenvalues
