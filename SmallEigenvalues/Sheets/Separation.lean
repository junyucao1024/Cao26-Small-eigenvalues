module

public import SmallEigenvalues.Sheets.Atlas
public import SmallEigenvalues.Sheets.Evaluation
public import SmallEigenvalues.Normalization.Section

/-!
# Analytic separation of ordinary sheets

Let T be relatively clopen in the ordinary locus of the normalized
central fibre. Finitely many sections, indexed by transverse axes and
divisors of the base change degree, define the complement of T.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

namespace Axis

private theorem small_order {C : Axis E X n} (hc : C.Based π x)
    (hf : AnalyticAt ℂ (π ∘ C.chart) 0)
    (hz : ∀ᶠ t in 𝓝 (0 : ℂ), C.cut π d (0, t) = 0) :
    ∀ᶠ y in 𝓝 x, ¬ C.Eligible π d (C.chart.symm y) := by
  obtain ⟨j, hj⟩ := exists_vertical (x := 0) (b := 0) hf hc.2.2
  have hlt : j < d := by
    by_contra! h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show d-1 ≤ j by omega)
    have hn : vertical k (C.cut π d) ((0 : Space n), 0) ≠ 0 := by
      rw [hk, Nat.add_comm, vertical, iteratedDeriv_eq_iterate, Function.iterate_add_apply] at hj
      simp only [vertical, cut, iteratedDeriv_eq_iterate]
      exact hj
    exact nonzero_slice hn hz
  have hx : x ∈ C.chart.target := hc.2.1 ▸ C.chart.map_source hc.1
  have ht : Tendsto C.chart.symm (𝓝 x) (𝓝 0) := by
    have he : C.chart.symm x = 0 := by rw [← hc.2.1, C.chart.left_inv hc.1]
    simpa only [he] using (C.chart.continuousAt_symm hx).tendsto
  filter_upwards [ht.eventually ((analytic_vertical j hf).continuousAt.eventually_ne hj)]
    with y hy he
  obtain ⟨g, hg⟩ := he.2.2
  exact hy (C.lower he.1 hg hlt)

theorem Based.detect [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace (Point E π m)]
    {C : Axis E X n} (hc : C.Based π x)
    (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ω π x)
    (hm : 0 < m) (hdm : d ∣ m) {T : Set (Point E π m)} (ht : ChoiceOn n T) (hx : p.x = x) :
    ∃ s : Section E π m, ∀ᶠ q in 𝓝 p, s.Defined q ∧
      (q.value s ≠ 0 ↔ q ∈ T ∧ C.Eligible π d (C.chart.symm q.x)) := by
  have ha := C.analytic hc.1 (π := π) (by rwa [hc.2.1])
  by_cases h : ∀ᶠ t in 𝓝 (0 : ℂ), C.cut π d (0, t) = 0
  · refine ⟨Section.const 0, ?_⟩
    have ht : Tendsto Point.x (𝓝 p) (𝓝 x) := hx ▸ continuous_projection.continuousAt.tendsto
    filter_upwards [ht.eventually (small_order hc ha h)] with q hq
    exact ⟨trivial, iff_of_false (not_not.mpr (Section.eval_const _ _)) fun e => hq e.2⟩
  obtain ⟨P⟩ := C.cylinder hc.1 ha h
  have hp : p.x ∈ P.patch := by rw [hx, ← hc.2.1]; exact P.center
  have hd := Nat.pos_of_dvd_of_pos hdm hm
  refine ⟨P.separator L ht hd hm hdm, ?_⟩
  filter_upwards [continuous_projection.continuousAt.eventually (P.open_patch.eventually_mem hp)]
    with q hq
  exact ⟨hq, P.nonzero L ht hd hm hdm hq⟩

end Axis

namespace Degeneration

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [SecondCountableTopology X]
    (D : Degeneration E X n) [CompactSpace (Z E D.π)]

theorem analytic_compl {T : Set (Z E D.π)}
    (hs : T ⊆ good E D.π n (degree E D.π)) (ht : ChoiceOn n T) :
    upstairsAnalytic Tᶜ := by
  refine ⟨isOpen_compl_iff.mp ?_, fun p _ => ?_⟩
  · rw [compl_compl, isOpen_iff_mem_nhds]
    exact fun p hp => (ht p (hs hp)).mono fun _ h => h.mpr hp
  obtain ⟨S, hs', hb, hd⟩ := Axis.atlas D.coordinates (D.holomorphic p.x)
    p.central (D.not_zero_germ p.central)
  let I := S × ↥(degree E D.π).divisors
  have : Finite S := hs'
  let := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  choose s he using fun i : I => (hb i.1 i.1.property).detect D.coordinates
    (D.holomorphic p.x) D.degree_pos (Nat.mem_divisors.mp i.2.property).1 ht (p := p) rfl
  have hh := (eventually_all.mpr he).and (continuous_projection.continuousAt.eventually hd)
  obtain ⟨V, hv, ho, hp⟩ := _root_.eventually_nhds_iff.mp hh
  refine ⟨V, ho, hp, Fintype.card I, s ∘ e, fun q hq => ⟨fun j => ((hv q hq).1 (e j)).1, ?_⟩⟩
  constructor
  · exact fun h j => not_ne_iff.mp fun hn => h ((((hv q hq).1 (e j)).2.mp hn).1)
  intro h hq'
  obtain ⟨d, g, hg⟩ := hs hq'
  obtain ⟨C, hc, hC⟩ := (hv q hq).2 d g hg
  let i : I := (⟨C, hc⟩, ⟨d, Nat.mem_divisors.mpr ⟨D.root_dvd hg, D.degree_pos.ne'⟩⟩)
  apply (((hv q hq).1 i).2.mpr ⟨hq', hC⟩)
  simpa only [Function.comp_apply, e.apply_symm_apply] using h (e.symm i)

end Degeneration

end SmallEigenvalues
