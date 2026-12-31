module

public import SmallEigenvalues.Gap.Thin

/-!
# A thin piece in every nonempty subset of the nonordinary locus

At the minimal transverse order we have an analytic graph. If all lower
coefficients vanished on it, the original projection would be a power
of a coordinate. Thus the residual subset lies locally in a proper
analytic zero set on the graph.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} {D : Degeneration E X n}

variable [IsManifold 𝓘(ℂ, E) ω X]

private theorem first_axis (D : Degeneration E X n) (hx : D.π x = 0) :
    ∃ C : Axis E X n, C.Based D.π x := by
  let c := chartAt E x
  have hc : x ∈ c.source := mem_chart_source _ _
  have ha := chart_analytic (D.holomorphic x)
  have hz : (D.π ∘ c.symm) (c x) = 0 := by rw [Function.comp_apply, c.left_inv hc, hx]
  have h₁ : ¬∀ᶠ y in 𝓝 (c x), (D.π ∘ c.symm) y = 0 := by
    intro he
    apply D.not_zero_germ hx
    filter_upwards [c.open_source.eventually_mem hc, (c.continuousAt hc).eventually he] with y hy he'
    simpa only [Function.comp_apply, c.left_inv hy] using he'
  obtain ⟨v, hv, hv'⟩ := nonzero_line ha hz h₁
  obtain ⟨C, hC, hc₀, hc', _⟩ := Axis.aligned D.coordinates x hv
  refine ⟨C, hC, hc₀, fun h => hv' ?_⟩
  filter_upwards [h] with t ht
  rw [hc' t] at ht
  exact ht

variable {K W : Set X}

/-- The open set W can in particular be the coordinate region where
the uniform volume growth estimate holds. -/
theorem singular_piece (D : Degeneration E X n) (hn : 0 < n)
    (hk : ∀ y ∈ K, D.π y = 0 ∧ y ∉ ordinary E D.π n) (hx : x ∈ K)
    (ho : IsOpen W) (hw : x ∈ W) :
    ∃ y ∈ K, ∃ U ∈ 𝓝 y, U ⊆ W ∧
      dimH (chartAt E x '' (K ∩ U)) < ((2 * n : ℕ) : ℝ≥0∞) := by
  let c := chartAt E x
  obtain ⟨C, h₀, he, hv⟩ := first_axis D (hk x hx).1
  let F := D.π ∘ C.chart
  let S := {q | q ∈ C.chart.source ∧ C.chart q ∈ K ∧ C.chart q ∈ W ∧ C.chart q ∈ c.source}
  have hs : ((0 : Space n), (0 : ℂ)) ∈ S := by
    change (0 : Space n × ℂ) ∈ S
    exact ⟨h₀, by rw [he]; exact hx, by rw [he]; exact hw, by rw [he]; exact mem_chart_source _ _⟩
  have ha : AnalyticAt ℂ F 0 := C.analytic h₀ (D.holomorphic _)
  obtain ⟨a, b, u, d, hq, hf, hu, hu₀, hd, hd', hh⟩ := graph_piece hs ha
    (fun _ h => (hk _ h.2.1).1) hv
  have hn' : ∃ j < d, ¬∀ᶠ z in 𝓝 a, vertical j F (z, u z) = 0 := by
    by_contra! h
    obtain ⟨g, hg⟩ := C.root_of_graph D.coordinates hd hq.1 hf hu hu₀ h hd'
    exact (hk _ hq.2.1).2 ⟨d, g, hg⟩
  obtain ⟨j, hj, hn'⟩ := hn'
  let f := fun z => vertical j F (z, u z)
  have hf' : AnalyticAt ℂ f a :=
    (analytic_vertical j hf).comp_of_eq (f := fun z => (z, u z)) (analyticAt_id.prod hu)
      (by rw [hu₀])
  obtain ⟨V, hv, hvo, hv₀⟩ := _root_.eventually_nhds_iff.mp hh
  let I := S ∩ V
  let J := {z | (z, u z) ∈ I ∧ AnalyticAt ℂ u z}
  have hi : a ∈ J := ⟨by rw [hu₀]; exact ⟨hq, hv₀⟩, hu⟩
  have hz (z) (h : z ∈ J) : f z = 0 := (hv _ h.1.2 h.1.1).2 _ hj
  obtain ⟨z, hJ, A, hA, hdim⟩ := thin_zero hn hi hf' hz hn'
  let y := C.chart (z, u z)
  have hy : y ∈ K := hJ.1.1.2.1
  let U := {w | w ∈ W ∧ w ∈ c.source ∧ w ∈ C.chart.target ∧ C.chart.symm w ∈ V ∧
    (C.chart.symm w).1 ∈ A ∩ {v | AnalyticAt ℂ u v}}
  have hu' : U ∈ 𝓝 y := by
    have ht := C.chart.map_source hJ.1.1.1
    have hti : Tendsto C.chart.symm (𝓝 y) (𝓝 (z, u z)) := by
      simpa only [C.chart.left_inv hJ.1.1.1] using (C.chart.continuousAt_symm ht).tendsto
    exact inter_mem (ho.mem_nhds hJ.1.1.2.2.1) (inter_mem
      (c.open_source.mem_nhds hJ.1.1.2.2.2) (inter_mem (C.chart.open_target.mem_nhds ht)
        (inter_mem (hti (hvo.mem_nhds hJ.1.2)) (hti.fst_nhds (inter_mem hA hJ.2.eventually_analyticAt)))))
  let g := fun v => c (C.chart (v, u v))
  have hg : DifferentiableOn ℂ g (J ∩ A) := by
    intro v h
    have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c (C.chart (v, u v)) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds h.1.1.1.2.2.2)
    have h1 := hc.comp _ (C.hol h.1.1.1.1)
    exact (h1.contDiffAt.analyticAt.comp (f := fun z => (z, u z))
      (analyticAt_id.prod h.1.2)).differentiableAt.differentiableWithinAt
  refine ⟨y, hy, U, hu', fun _ h => h.1,
    (dimH_mono ?_).trans_lt (hg.dimH_image_le.trans_lt hdim)⟩
  rintro _ ⟨w, ⟨hw, hU⟩, rfl⟩
  have ht := hU.2.2.1
  have H : C.chart.symm w ∈ S := by
    refine ⟨C.chart.map_target ht, ?_⟩
    rw [C.chart.right_inv ht]
    exact ⟨hw, hU.1, hU.2.1⟩
  have hh' := hU.2.2.2
  have h₂ := (hv _ hh'.1 H).1
  have h₃ : ((C.chart.symm w).1, u (C.chart.symm w).1) = C.chart.symm w := by rw [h₂]
  exact ⟨(C.chart.symm w).1, ⟨⟨by rw [h₃]; exact ⟨H, hh'.1⟩, hh'.2.2⟩, hh'.2.1⟩,
    show c (C.chart _) = c w by rw [h₃, C.chart.right_inv ht]⟩

end SmallEigenvalues.Gap
