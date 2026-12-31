module

public import SmallEigenvalues.Sheets.Approach

/-!
# Evaluation of the separating sections

For a fixed vertical direction and power d, the nonzero locus on the
central fibre is exactly the chosen transverse ordinary sheets of power d.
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

open Vertical

namespace Axis

variable (C : Axis E X n) {u : Space n → ℂ} {a b : ℂ} {y : Space n × ℂ}

variable {T : Set (Point E π m)}
open scoped Classical

variable {k : ℕ} {r R M : ℝ}

variable {l : Filter ((Space n × ℂ) × ℂ)}

variable [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace (Point E π m)]

@[expose] def result (T : Set (Point E π m)) (d : ℕ) (p : Point E π m)
    (y : Space n × ℂ) : ℂ :=
  if p ∈ T ∧ C.Eligible π d y then
    vertical d (π ∘ C.chart) y ^ 4 * ((d : ℂ) * (vertical d (π ∘ C.chart) y / d.factorial))
  else 0

omit [IsManifold 𝓘(ℂ, E) ω X] [T2Space X] [CompactSpace (Point E π m)] in
theorem result_ne (hd : 0 < d) :
    C.result T d p y ≠ 0 ↔ p ∈ T ∧ C.Eligible π d y := by
  unfold result
  split_ifs with h
  · exact iff_of_true (mul_ne_zero (pow_ne_zero _ h.2.2.1)
      (mul_ne_zero (by positivity) (div_ne_zero h.2.2.1 (by positivity)))) h
  exact iff_of_false (not_not.mpr rfl) h

omit [T2Space X] [CompactSpace (Point E π m)] in
theorem value (he : C.Eligible π d y) (hx : C.chart y = p.x)
    (B : RootBox E π n m d) (hb : C.chart y ∈ B.box.chart.source) :
    C.weight T d y (C.slope B.g y / p.value B.label) = C.result T d p y := by
  have hp : p.x ∈ B.box.chart.source := hx ▸ hb
  have hr := B.root hb he.eq
  have hh : vertical d (π ∘ C.chart) y / (d.factorial : ℂ) = C.slope B.g y ^ d := by
    rw [C.top he.1 hr, mul_div_cancel_left₀ _ (by positivity)]
  rw [C.weight_eq he B hb, Interpolation.value B.pos (he.nonzero hr) (B.phase_pow hp), result,
    hh, hx, B.selected_iff T hp]
  by_cases h : p ∈ T <;> simp [h, he]

variable {C}

theorem Approach.piece (h : C.Approach p (z, a) l)
    (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (ht : ChoiceOn n T) (hd : 0 < d)
    (hm : 0 < m) (hdm : d ∣ m)
    (hc : (z, u z) ∈ C.chart.source) (hf : AnalyticAt ℂ (π ∘ C.chart) (z, u z))
    (hu : AnalyticAt ℂ u z) (hg : ∀ᶠ w in 𝓝 z, C.cut π d (w, u w) = 0)
    (hn : vertical d (π ∘ C.chart) (z, u z) ≠ 0) :
    Tendsto (fun w => C.summand T d w (u w.1.1)) l
      (𝓝 (if u z = a then C.result T d p (z, a) else 0)) := by
  have hz : Tendsto (fun w => w.1.1) l (𝓝 z) := h.tendsto.fst_nhds.fst_nhds
  by_cases he : C.Eligible π d (z, u z)
  · obtain ⟨B, hb⟩ := he.box hm hdm
    have ht' (r : ℂ) (hr : Tendsto (fun w => ratio m d w (u w.1.1)) l (𝓝 r)) :
        Tendsto (fun w => C.summand T d w (u w.1.1)) l (𝓝 (C.weight T d (z, u z) r)) :=
      (C.weight_smooth ht he hf hu hg hm hdm r).continuousAt.tendsto.comp
        (hz.prodMk_nhds hr)
    split_ifs with ha
    · subst a
      rw [← C.value he h.value B hb]
      exact ht' _ (h.ratio_limit he hf hu hg B hb)
    · rw [← C.weight_zero T d (z, u z)]
      exact ht' _ (h.ratio_off hu ha B.exponent_pos)
  · have h₀ : (if u z = a then C.result T d p (z, a) else 0) = 0 := by
      split_ifs with h'
      · subst a
        exact not_ne_iff.mp (fun hh => he ((C.result_ne hd).mp hh).2)
      · rfl
    rw [h₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz.eventually (excluded L hd hc hf hu hg hn he)] with w hw
    exact (C.not_eligible hw T _).symm

namespace Cylinder

variable (P : C.Cylinder π d)

theorem limit (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (ht : ChoiceOn n T)
    (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) (hy : y ∈ P.domain) (h : C.Approach p y l) :
    Tendsto (P.sum T) l (𝓝 (C.result T d p y)) := by
  rcases y with ⟨z, a⟩
  obtain ⟨A, ha, hh⟩ := P.control hd hdm
  have hD := (P.win z hy.1).disc
  obtain ⟨B⟩ := hD.branches
  let f := fun b : ℂ => if b = a then C.result T d p (z, a) else 0
  have heq : (∑ b ∈ simple (C.cut π d) P.r z, f b) = C.result T d p (z, a) := by
    by_cases he : C.Eligible π d (z, a)
    · have hs : a ∈ simple (C.cut π d) P.r z :=
        Finset.mem_filter.mpr ⟨hD.mem.mpr ⟨ball_subset_closedBall hy.2, he.zero⟩,
          by rw [C.cut_one π hd]; exact he.2.1⟩
      simp [f, hs]
    · have hn := not_ne_iff.mp (fun hh : C.result T d p (z, a) ≠ 0 =>
        he ((C.result_ne hd).mp hh).2)
      simp [f, hn]
  rw [← heq]
  apply B.limit (Z := fun w => w.1.1) (W := C.summand T d) (P.nearby hy.1)
    h.tendsto.fst_nhds.fst_nhds ha ((h.region P hy).mono fun w hw => hh w hw T)
  intro b hb
  obtain ⟨hc, hf, hn⟩ := P.simple_data hy.1 (b := B.path b z) ((B.value b hb).symm ▸ hb) hd
  have hp := h.piece L ht hd hm hdm hc hf (B.analytic b hb) (B.follows b hb) hn
  simpa only [f, B.value b hb] using hp

theorem nonzero (L : E ≃L[ℂ] (Fin (n+1) → ℂ)) (ht : ChoiceOn n T)
    (hd : 0 < d) (hm : 0 < m) (hdm : d ∣ m) (hp : p.x ∈ P.patch) :
    p.value (P.separator L ht hd hm hdm) ≠ 0 ↔ p ∈ T ∧ C.Eligible π d (C.chart.symm p.x) := by
  obtain ⟨l, hl, h⟩ := C.approach hp.1
  have hh := h.sections (P.separator L ht hd hm hdm) hp
  have he : p.value (P.separator L ht hd hm hdm) = C.result T d p (C.chart.symm p.x) := by
    apply tendsto_nhds_unique hh
    refine (P.limit L ht hd hm hdm hp.2 h).congr' ?_
    filter_upwards [h.tendsto.fst_nhds.eventually
      (C.chart.open_source.eventually_mem (P.source hp.2))] with w hw
    change P.sum T w = P.sum T (C.chart.symm (C.chart w.1), w.2)
    rw [C.chart.left_inv (show w.1 ∈ C.chart.source from hw)]
  rw [he, C.result_ne hd]

end Cylinder

end Axis
end SmallEigenvalues
