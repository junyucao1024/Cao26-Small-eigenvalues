module

public import SmallEigenvalues.Regular.Singular
import Mathlib.Tactic

/-!
# Moving the local Skoda estimate through a connected level

Fix a neighbourhood containing a maximum. The points admitting a
uniform estimate near them form an open set. A fixed positive volume in
any overlap supplies a bounded point in the next chart, hence this set
is relatively closed in the reference level. Compactness is used twice,
first for the points of integration and then for the possible maxima.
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

open MeasureTheory
open scoped ENNReal

namespace Regular

variable {D : Degeneration E X n} {t : ℂ} [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Uniform lower volume in every open set meeting the reference fibre. -/
@[expose] def MassNear (D : Degeneration E X n) (s : ℂ) : Prop :=
  ∀ U : Set X, IsOpen U → (level D.π s ∩ U).Nonempty →
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ t in 𝓝 s, ∀ G : MetricFibre D t,
      ENNReal.ofReal m ≤ G.volume (Subtype.val ⁻¹' U)

/-- One good point suffices for the whole local estimate. -/
@[expose] def Local (D : Degeneration E X n) (s : ℂ) : Prop :=
  ∀ x ∈ level D.π s, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ H : ℝ, 0 ≤ H → ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ t in 𝓝 s, ∀ Z : LogTest D t D.frames 1, Z.seed U H → Z.integral U α ≤ ENNReal.ofReal C

/-- The maximum lies in P, the integral is estimated on U. -/
@[expose] def Bound (D : Degeneration E X n) (s : ℂ) (P U : Set X) : Prop :=
  ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
    ∀ᶠ t in 𝓝 s, ∀ Z : LogTest D t D.frames 1, Z.seed P 0 → Z.integral U α ≤ ENNReal.ofReal C

variable {P Q U R : Set X}

namespace Bound

section
omit [BorelSpace X]

theorem empty_left : Bound D s ∅ U := by
  refine ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun t Z h => ?_⟩
  exact (notMem_empty _ h.choose_spec.1).elim

theorem empty_right : Bound D s P ∅ := by
  exact ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun t Z _ => by simp [LogTest.integral]⟩

theorem mono (h : Bound D s P U) (hp : Q ⊆ P) (hu : R ⊆ U) : Bound D s Q R := by
  obtain ⟨α, C, ha, hc, hb⟩ := h
  refine ⟨α, C, ha, hc, ?_⟩
  filter_upwards [hb] with t ht Z hz
  exact (Z.integral_mono hu le_rfl).trans (ht Z (Z.seed_mono hp hz))

theorem union_left (h : Bound D s P U) (h' : Bound D s Q U) : Bound D s (P ∪ Q) U := by
  obtain ⟨α, A, ha, hA, hb⟩ := h
  obtain ⟨β, B, hβ, hB, hb'⟩ := h'
  refine ⟨min α β, max A B, lt_min ha hβ, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hb, hb'] with t ht ht' Z hz
  obtain ⟨x, hx, he⟩ := hz
  rcases hx with h | h
  · exact ((Z.integral_mono Subset.rfl (min_le_left _ _)).trans (ht Z ⟨x, h, he⟩)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact ((Z.integral_mono Subset.rfl (min_le_right _ _)).trans (ht' Z ⟨x, h, he⟩)).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem union_right (h : Bound D s P U) (h' : Bound D s P R) : Bound D s P (U ∪ R) := by
  obtain ⟨α, A, ha, hA, hb⟩ := h
  obtain ⟨β, B, hβ, hB, hb'⟩ := h'
  refine ⟨min α β, A + B, lt_min ha hβ, add_pos hA hB, ?_⟩
  filter_upwards [hb, hb'] with t ht ht' Z hz
  rw [ENNReal.ofReal_add hA.le hB.le, LogTest.integral, preimage_union]
  exact (lintegral_union_le _ _ _).trans (add_le_add
    ((Z.integral_mono Subset.rfl (min_le_left _ _)).trans (ht Z hz))
    ((Z.integral_mono Subset.rfl (min_le_right _ _)).trans (ht' Z hz)))

end

/-- If there were no such point, the integral on the overlap alone
would exceed the bound on the entire previous chart. -/
theorem transfer (h : Bound D s P U) (hm : MassNear D s)
    (ho : IsOpen U) (hr : IsOpen R) (hne : (level D.π s ∩ (U ∩ R)).Nonempty) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ t in 𝓝 s, ∀ Z : LogTest D t D.frames 1, Z.seed P 0 → Z.seed R H := by
  obtain ⟨α, C, ha, hc, hb⟩ := h
  obtain ⟨m, hm', hl⟩ := hm _ (ho.inter hr) hne
  let H := (C / m) / α
  have hh : C < Real.exp (α * H) * m := by
    apply (div_lt_iff₀ hm').mp
    rw [show α * H = C / m by unfold H; field_simp]
    exact lt_of_lt_of_le (lt_add_one _) (Real.add_one_le_exp _)
  refine ⟨H, by unfold H; positivity, ?_⟩
  filter_upwards [hb, hl] with t ht ht' Z hz
  by_contra hn
  have hi : ENNReal.ofReal C < Z.integral U α := by
    calc
      _ < ENNReal.ofReal (Real.exp (α * H) * m) :=
        by
          by_contra! h
          have h' := ENNReal.toReal_mono (by finiteness) h
          rw [ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal (by positivity)] at h'
          exact hh.not_ge h'
      _ = ENNReal.ofReal (Real.exp (α * H)) * ENNReal.ofReal m :=
        ENNReal.ofReal_mul (Real.exp_pos _).le
      _ ≤ ENNReal.ofReal (Real.exp (α * H)) *
          Z.fibre.volume (Subtype.val ⁻¹' (U ∩ R)) := mul_le_mul_right (ht' _) _
      _ ≤ Z.integral (U ∩ R) α := by
        rw [← setLIntegral_const]
        apply setLIntegral_mono' ((ho.inter hr).measurableSet.preimage measurable_subtypeVal)
        intro x hx
        have hn' : Z.u x < ((-H : ℝ) : EReal) := lt_of_not_ge fun he => hn ⟨x, hx.2, he⟩
        rw [show α * H = -α * (-H) by ring, ← Skoda.exponentialWeight_coe]
        unfold LogTest.weight Skoda.exponentialWeight
        rw [mul_comm ((-α : ℝ) : EReal), mul_comm ((-α : ℝ) : EReal)]
        exact EReal.exp_monotone (EReal.mul_le_mul_of_nonpos_right hn'.le
          (EReal.coe_nonpos.mpr (neg_nonpos.mpr ha.le)))
      _ ≤ _ := Z.integral_mono inter_subset_left le_rfl
  exact (not_lt_of_ge (ht Z hz)) hi

end Bound

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- Assemble estimates known near every point of a compact set. -/
theorem compact_union {K : Set X} (hk : IsCompact K)
    {p : Set X → Prop} (he : p ∅) (ha : ∀ U V, p U → p V → p (U ∪ V))
    (hl : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ p U) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ p U := by
  refine hk.induction_on (p := fun S => ∃ U, IsOpen U ∧ S ⊆ U ∧ p U)
    ⟨∅, isOpen_empty, Subset.rfl, he⟩ ?_ ?_ ?_
  · rintro S T h ⟨U, ho, hu, hp⟩
    exact ⟨U, ho, h.trans hu, hp⟩
  · rintro S T ⟨U, ho, hu, hp⟩ ⟨V, hv, ht, hp'⟩
    exact ⟨U ∪ V, ho.union hv, union_subset_union hu ht, ha _ _ hp hp'⟩
  · intro x hx
    obtain ⟨U, ho, hu, hp⟩ := hl x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu), U, ho, Subset.rfl, hp⟩

theorem from_maximum (hs : ‖s‖ < 1) (hm : MassNear D s) (hl : Local D s)
    (hne : (level D.π s ∩ P).Nonempty) (hp : IsOpen P) (hb : Bound D s P P) :
    Bound D s P univ := by
  let good := {x : X | ∃ U, IsOpen U ∧ x ∈ U ∧ Bound D s P U}
  have ho : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U, hu, hx, h⟩
    exact mem_of_superset (hu.mem_nhds hx) fun y hy => ⟨U, hu, hy, h⟩
  have hne' : (level D.π s ∩ good).Nonempty :=
    hne.mono (inter_subset_inter_right _ fun _ h => ⟨P, hp, h, hb⟩)
  have hclosed : closure (level D.π s ∩ good) ∩ level D.π s ⊆ good := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨R, hr, hxr, hR⟩ := hl x hx'
    obtain ⟨y, hy, hy₀, U, hu, hy', hU⟩ := (mem_closure_iff.mp hx) R hr hxr
    obtain ⟨H, hH, he⟩ := hU.transfer hm hu hr ⟨y, hy₀, hy', hy⟩
    obtain ⟨α, C, ha, hC, he'⟩ := hR H hH
    exact ⟨R, hr, hxr, α, C, ha, hC, (he.and he').mono
      fun _ h Z hz => h.2 Z (h.1 Z hz)⟩
  have hc : level D.π s ⊆ good := by
    let A := (closure (level D.π s ∩ good))ᶜ
    have h : level D.π s ⊆ good ∪ A := fun x hx =>
      or_iff_not_imp_left.mpr fun hn hh => hn (hclosed ⟨hh, hx⟩)
    intro x hx
    by_contra hn
    obtain ⟨y, hy, hu, hv⟩ := (D.connected _ hs).2 good A ho isClosed_closure.isOpen_compl
      h hne' ⟨x, hx, (h hx).resolve_left hn⟩
    exact hv (subset_closure ⟨hy, hu⟩)
  obtain ⟨U, hu, hs', α, C, ha, hC, h⟩ := compact_union (D.compact hs)
    Bound.empty_right (fun _ _ a b => a.union_right b) (fun _ hx => hc hx)
  refine ⟨α, C, ha, hC, ?_⟩
  filter_upwards [h, D.eventually_in hs hu hs'] with t ht hsub Z hz
  rw [Z.integral_full (subset_univ _), ← Z.integral_full hsub]
  exact ht Z hz

theorem propagate (hs : ‖s‖ < 1) (hm : MassNear D s) (hl : Local D s) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ᶠ t in 𝓝 s, ∀ Z : LogTest D t D.frames 1,
        (∫⁻ x, Z.weight α x ∂Z.fibre.volume) ≤ ENNReal.ofReal C := by
  have h (x : X) (hx : x ∈ level D.π s) : ∃ P, IsOpen P ∧ x ∈ P ∧ Bound D s P univ := by
    obtain ⟨P, ho, hx', h⟩ := hl x hx
    exact ⟨P, ho, hx', from_maximum hs hm hl ⟨x, hx, hx'⟩ ho (h 0 le_rfl)⟩
  obtain ⟨P, ho, hp, α, C, ha, hc, hb⟩ := compact_union (D.compact hs) (p := fun P => Bound D s P univ)
    Bound.empty_left (fun _ _ a b => a.union_left b) h
  refine ⟨α, C, ha, hc, ?_⟩
  filter_upwards [hb, D.eventually_in hs ho hp] with t ht ht' Z
  obtain ⟨x, hx⟩ := Z.maximum
  rw [← Z.integral_full (subset_univ _)]
  exact ht Z ⟨x, ht' x.property, by simp [hx]⟩

end Regular
end SmallEigenvalues
