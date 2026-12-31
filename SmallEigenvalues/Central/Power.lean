module

public import SmallEigenvalues.Central.Line
public import SmallEigenvalues.Fibre.Submersion

/-!
# Ordinary points of a multiple central fibre

A transverse parameter is a holomorphic submersion whose positive power
is the original projection. This definition uses the total space alone.
-/

public section
noncomputable section

open Set Filter Metric
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues.Central

open Fibre

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- A choice of a transverse parameter, including its phase. -/
@[expose] def RootAt (π : X → ℂ) (n : ℕ) (x : X) (m : ℕ) (g : X → ℂ) : Prop :=
  0 < m ∧ g x = 0 ∧ ∃ B : Box E g n, x ∈ B.chart.source ∧
    ∀ y ∈ B.chart.source, π y = g y ^ m

/-- Smooth locus of the reduced central hypersurface in the original space. -/
@[expose] def ordinary (π : X → ℂ) (n : ℕ) : Set X :=
  {x | ∃ m g, RootAt E π n x m g}

variable {E} {π g : X → ℂ} {x : X} {n m : ℕ}

namespace RootAt

theorem central (h : RootAt E π n x m g) : π x = 0 := by
  obtain ⟨hm, hg, B, hx, he⟩ := h
  rw [he x hx, hg, zero_pow hm.ne']

theorem equation (h : RootAt E π n x m g) : ∀ᶠ y in 𝓝 x, π y = g y ^ m := by
  obtain ⟨_, _, B, hx, he⟩ := h
  exact eventually_of_mem (B.chart.open_source.mem_nhds hx) he

theorem holomorphic (h : RootAt E π n x m g) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω g x := by
  obtain ⟨_, _, B, hx, _⟩ := h
  have ht := B.chart.open_source.mem_nhds hx
  have ha := (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := Space n)).contDiffAt.contMDiffAt.comp x
    (B.forward.contMDiffAt ht)
  exact ha.congr_of_eventuallyEq (eventually_of_mem ht fun y hy => (B.base y hy).symm)

theorem nearby (h : RootAt E π n x m g) :
    ∀ᶠ y in 𝓝 x, π y = 0 → RootAt E π n y m g := by
  obtain ⟨hm, _, B, hx, he⟩ := h
  filter_upwards [B.chart.open_source.eventually_mem hx] with y hy hz
  exact ⟨hm, (pow_eq_zero_iff hm.ne').mp ((he y hy).symm.trans hz), B, hy, he⟩

end RootAt

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- The identity theorem on a complex manifold in the form needed below. -/
theorem isClopen_vanishing (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω π) :
    IsClopen (interior (π ⁻¹' {0})) := by
  refine ⟨isClosed_of_closure_subset ?_, isOpen_interior⟩
  intro z hz
  let c := chartAt E z
  have hm : z ∈ c.source := mem_chart_source _ _
  have ha := chart_analytic (h z)
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (c.open_target.eventually_mem (c.map_source hm)))
  have hc : c ⁻¹' ball (c z) r ∈ 𝓝 z :=
    (c.continuousAt hm).preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨hw, hw'⟩, hwz⟩ := mem_closure_iff_nhds.mp hz _
    (inter_mem (c.open_source.mem_nhds hm) hc)
  have hv : π ∘ c.symm =ᶠ[𝓝 (c w)] 0 := by
    have ht := c.continuousAt_symm (c.map_source hw)
    have hh : π ⁻¹' {0} ∈ 𝓝 (c.symm (c w)) := by
      rw [c.left_inv hw]; exact mem_interior_iff_mem_nhds.mp hwz
    exact ht.preimage_mem_nhds hh
  have han : AnalyticOnNhd ℂ (π ∘ c.symm) (ball (c z) r) := fun _ hy => (hs hy).1
  have he := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball hw' hv
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [c.open_source.mem_nhds hm, hc] with y hy hy'
  exact (congrArg π (c.left_inv hy)).symm.trans (he hy')

/-- Move a power chart from the model vector space back to the manifold. -/
theorem exists_ordinary (L : E ≃L[ℂ] (Fin (n + 1) → ℂ))
    (ha : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω π x) (hz : π x = 0)
    (hn : ¬∀ᶠ y in 𝓝 x, π y = 0) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ∈ ordinary E π n := by
  let c := chartAt E x
  have hm : x ∈ c.source := mem_chart_source _ _
  let f := π ∘ c.symm
  have h0 : f (c x) = 0 := by simp only [f, Function.comp_apply, c.left_inv hm, hz]
  have hf : ¬∀ᶠ p in 𝓝 (c x), f p = 0 := by
    intro he
    apply hn
    filter_upwards [c.open_source.mem_nhds hm, (c.continuousAt hm).eventually he] with y hy he'
    simpa only [f, Function.comp_apply, c.left_inv hy] using he'
  have hv : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds (c.map_source hm))
      ((c.continuousAt_symm (c.map_source hm)).preimage_mem_nhds (by rw [c.left_inv hm]; exact hu))
  let : FiniteDimensional ℂ E := L.symm.toLinearEquiv.finiteDimensional
  let B : (Space n × ℂ) ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq (by
    rw [L.toLinearEquiv.finrank_eq]
    simp [Space])
  obtain ⟨a, m, e, ⟨hat, hau⟩, _, hpos, hae, he0, hfor, hback, hform⟩ :=
    generic_chart (cart n) B (chart_analytic ha) h0 hf hv
  have hs := c.map_target hat
  have hc : c (c.symm a) = a := c.right_inv hat
  let g : X → ℂ := fun p => (e (c p)).1
  have he : c (c.symm a) ∈ e.source := hc.symm ▸ hae
  have ht : Tendsto c (𝓝 (c.symm a)) (𝓝 a) := by
    simpa only [hc] using (c.continuousAt hs).tendsto
  have hp : ∀ᶠ p in 𝓝 (c.symm a), (e (c p)).1 = g p ∧ π p = g p ^ m := by
    filter_upwards [ht.eventually hform, c.open_source.mem_nhds hs] with p hp hp'
    exact ⟨rfl, (congrArg π (c.left_inv hp')).symm.trans hp⟩
  let := FiniteDimensional.completeSpace ℂ E
  obtain ⟨D, hd, hh⟩ := Box.of_chart (x₀ := x) (x := c.symm a) (e := e) (π := g)
    (P := fun p => π p = g p ^ m) hs he
    (by change AnalyticAt ℂ (e : E → ℂ × Space n) (c (c.symm a)); rwa [hc])
    (by change AnalyticAt ℂ (e.symm : ℂ × Space n → E) (e (c (c.symm a))); rwa [hc]) hp
  exact ⟨c.symm a, hau, m, g, hpos, by simp only [g, hc, he0], D, hd, hh⟩

end SmallEigenvalues.Central
