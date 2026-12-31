module

public import SmallEigenvalues.Central.Projection
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.TypeStar

/-!
# A generic graph in the zero fibre

Choose a zero of least vertical order in the given open set. At every
nearby zero the preceding derivative vanishes. Its simple root gives a
holomorphic graph, and openness of the projection fills the graph.
-/

public section
noncomputable section

open Filter Set
open scoped Topology

namespace SmallEigenvalues.Central

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × ℂ → ℂ} {x : E} {b : ℂ} {p : E × ℂ}

/-- Derivatives on the complex lines parallel to the last coordinate. -/
@[expose] def vertical (n : ℕ) (F : E × ℂ → ℂ) (p : E × ℂ) : ℂ :=
  iteratedDeriv n (fun z => F (p.1, z)) p.2

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
@[simp] theorem vertical_zero : vertical 0 F p = F p := by
  simp [vertical]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem vertical_succ (n : ℕ) :
    vertical (n+1) F p = deriv (fun z => vertical n F (p.1, z)) p.2 := by
  simp only [vertical, iteratedDeriv_succ]

theorem analytic_vertical (n : ℕ) (ha : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (vertical n F) p := by
  induction n with
  | zero => rw [show vertical 0 F = F from funext fun _ => vertical_zero]; exact ha
  | succ n ih =>
    have he := ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : E × ℂ)).analyticAt _).comp
      ih.fderiv
    apply he.congr
    filter_upwards [ih.eventually_analyticAt] with y hy
    rw [vertical_succ]
    exact (hy.differentiableAt.hasFDerivAt.comp_hasDerivAt y.2
      ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))).deriv.symm

theorem hasDerivAt_vertical (ha : AnalyticAt ℂ F (x, b)) (n : ℕ) :
    HasDerivAt (fun z => vertical n F (x, z)) (vertical (n+1) F (x, b)) b := by
  rw [vertical_succ]
  exact (analytic_slice (analytic_vertical n ha)).differentiableAt.hasDerivAt

theorem exists_vertical (ha : AnalyticAt ℂ F (x, b))
    (hn : ¬∀ᶠ z in 𝓝 b, F (x, z) = 0) :
    ∃ n, vertical n F (x, b) ≠ 0 := by
  have ht : analyticOrderAt (fun z => F (x, z)) b ≠ ⊤ :=
    mt analyticOrderAt_eq_top.mp hn
  obtain ⟨n, he⟩ := ENat.ne_top_iff_exists.mp ht
  exact ⟨n, ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analytic_slice ha)).mp
    he.symm).2⟩

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem nonzero_slice {n : ℕ} (hn : vertical n F (x, b) ≠ 0) :
    ¬∀ᶠ z in 𝓝 b, F (x, z) = 0 := by
  intro he
  have hh : (fun z => F (x, z)) =ᶠ[𝓝 b] (fun _ => 0) := he
  apply hn
  rw [vertical, hh.iteratedDeriv_eq]
  simp

/-- A hypersurface with an isolated intersection with a line is a
single holomorphic graph near some point in every given neighbourhood. -/
theorem generic_graph [CompleteSpace E] (ha : AnalyticAt ℂ F (x, b)) (hz : F (x, b) = 0)
    (hn : ¬∀ᶠ z in 𝓝 b, F (x, z) = 0) {U : Set (E × ℂ)} (hU : U ∈ 𝓝 (x, b)) :
    ∃ (y : E) (t : ℂ) (g : E → ℂ), (y, t) ∈ U ∧ AnalyticAt ℂ F (y, t) ∧
      F (y, t) = 0 ∧ (¬∀ᶠ z in 𝓝 t, F (y, z) = 0) ∧
      AnalyticAt ℂ g y ∧ g y = t ∧
      ∀ᶠ q in 𝓝 (y, t), F q = 0 ↔ g q.1 = q.2 := by
  classical
  let P (n : ℕ) := ∃ p ∈ interior U, AnalyticAt ℂ F p ∧ F p = 0 ∧ vertical n F p ≠ 0
  obtain ⟨k, hk⟩ := exists_vertical ha hn
  have hex : ∃ j, P j := ⟨k, (x, b), mem_interior_iff_mem_nhds.mpr hU, ha, hz, hk⟩
  obtain ⟨⟨y, t⟩, hp, hf, he, hd⟩ := Nat.find_spec hex
  generalize hN : Nat.find hex = N at hd
  cases N with
  | zero => exact (hd (vertical_zero.trans he)).elim
  | succ n =>
  have hprev : ∀ q ∈ interior U, AnalyticAt ℂ F q → F q = 0 → vertical n F q = 0 := by
    intro q hq hq' hqz
    by_contra h
    exact (Nat.find_min hex (show n < Nat.find hex by rw [hN]; exact Nat.lt_succ_self n))
      ⟨q, hq, hq', hqz, h⟩
  obtain ⟨g, hg, hgy, _, hgl⟩ := UniformSkoda.Reduction.holomorphic_implicit
    (analytic_vertical n hf) (hprev _ hp hf he) (hasDerivAt_vertical hf n) hd
  have hfg : ∀ᶠ q in 𝓝 (y, t), F q = 0 → g q.1 = q.2 := by
    filter_upwards [isOpen_interior.mem_nhds hp, hf.eventually_analyticAt, hgl] with q hq hqa hge
    exact fun h => hge.mp (hprev q hq hqa h)
  have hall : ∀ᶠ a in 𝓝 y, F (a, g a) = 0 := by
    filter_upwards [project_zero hf he (nonzero_slice hd) hfg] with a h
    obtain ⟨z, hg', hz'⟩ := h
    rw [show g a = z from hg' hz']
    exact hz'
  refine ⟨y, t, g, interior_subset hp, hf, he, nonzero_slice hd, hg, hgy, ?_⟩
  filter_upwards [hfg, (continuousAt_fst (p := (y, t))).eventually hall] with q hq hqa
  exact ⟨hq, fun h => by rw [← Prod.eta q, ← h]; exact hqa⟩

end SmallEigenvalues.Central
