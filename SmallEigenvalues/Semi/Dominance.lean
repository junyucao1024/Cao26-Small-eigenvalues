module

public import SmallEigenvalues.Semi.Form
public import SmallEigenvalues.Semi.Comparison
public import SmallEigenvalues.Semi.Levi

/-!
# Vertical metric comparison on the family

The upper comparison is uniform over all nearby fibres by properness.
The reverse comparison is local around points where the central
restriction is strictly positive.
-/

public section
noncomputable section

open Set Filter Metric ContinuousAlternatingMap
open UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Semipositive

open Fibre

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {n : ℕ} {S : Family E X I (n + 1)}
    (b : Semipositive S) (h : S.KahlerPotentials)

/-- Regard a strictly positive background as a semipositive form. -/
@[expose] def background (h : S.KahlerPotentials) : Semipositive S where
  frames := S.frames
  cover := h.cover
  smooth := h.smooth
  agree := h.agree
  nonneg P V hv z hz hm v := by
    by_cases he : v = 0
    · simp [he, levi, second]
    exact (h.positive P V hv z hz hm v he).le
  vertical P V hv z hz hm _ v _ hv' := h.positive P V hv z (ball_subset_closedBall hz) hm v hv'

@[simp] theorem induced_background (s : ℂ) [Nearby S s] :
    (background h).induced h s = Fibre.induced h s := rfl

variable {P : S.Polydisc} {z : Ambient P.p P.q} {V : Frame X}

/-- Positivity at a point tested on the kernel of the base differential. -/
@[expose] def PositiveAt (x : X) : Prop :=
  ∃ (P : S.Polydisc) (z : Ambient P.p P.q), z ∈ ball 0 1 ∧ P.map z = x ∧
    ∃ V ∈ b.frames, P.map z ∈ V.domain ∧
      ∀ v ∈ tangent P.a z, v ≠ 0 → 0 < levi (V.pot ∘ P.map) z v

theorem background_positive (x : S.fibre 0) : (background h).PositiveAt x.val := by
  obtain ⟨P, _, hx⟩ := S.exists_framed x.property
  obtain ⟨V, hv, hm⟩ := h.cover (P.map 0)
  have hz : (0 : Ambient P.p P.q) ∈ ball 0 1 := mem_ball_self one_pos
  exact ⟨P, 0, hz, hx, V, hv, hm, fun v _ => h.positive P V hv _ (ball_subset_closedBall hz) hm v⟩

theorem neighbourhood (a : Semipositive S) {x : X} (hp : b.PositiveAt x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ c : ℝ, 0 < c ∧
      ∀ s : ℂ, ∀ [Nearby S s], ∀ y : S.fibre s, y.val ∈ U →
        (b.induced h s y - c • a.induced h s y).IsNonneg := by
  obtain ⟨P, z, hz, rfl, V, hv, hm, hpos⟩ := hp
  obtain ⟨W, hw, hw'⟩ := a.cover (P.map z)
  have hz' := ball_subset_closedBall hz
  have ht : ContinuousAt (fderiv ℂ (productMap P.a)) z := by
    have hf : ContDiffAt ℂ 1 (productMap P.a) z := by unfold productMap; fun_prop
    exact hf.continuousAt_fderiv one_ne_zero
  obtain ⟨c, hc, he⟩ := Semi.local_le ((b.smooth _ _ hv z hz' hm).of_le (by simp))
    ((a.smooth _ _ hw z hz' hw').of_le (by simp)) ht hpos
  have hP := P.map.continuousAt (P.source hz')
  have H := (isOpen_ball.eventually_mem hz).and
    ((hP.eventually (V.isOpen.eventually_mem hm)).and
      ((hP.eventually (W.isOpen.eventually_mem hw')).and he))
  obtain ⟨B, hb, ho, hzB⟩ := _root_.mem_nhds_iff.mp H
  have hs : B ⊆ P.map.source := fun _ hB => P.source (ball_subset_closedBall (hb hB).1)
  refine ⟨P.map '' B, P.map.isOpen_image_of_subset_source ho hs, mem_image_of_mem _ hzB,
    c, hc, ?_⟩
  intro s hs' y hy
  obtain ⟨w, hbw, hwy⟩ := hy
  obtain ⟨hwz, hm₁, hm₂, hc'⟩ := hb hbw
  refine ⟨((b.induced h s).isPositive y).1.sub (((a.induced h s).isPositive y).1.smul _),
    fun v => sub_nonneg.mpr ?_⟩
  change c * (a.form s y ![v, Complex.I • v]) ≤ b.form s y ![v, Complex.I • v]
  rw [a.evaluation hwz hwy hw hm₂, b.evaluation hwz hwy hv hm₁, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc' _ (tangent_toAmbient hwz hwy v)) (by norm_num)

/-- The coefficient depends only on the forms and the central fibre. -/
theorem eventually_dominated :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ [Nearby S s],
      Semi.Dominated (Fibre.induced h s) (b.induced h s) C := by
  classical
  choose U ho hm c hc hb using fun x : S.fibre 0 =>
    (background h).neighbourhood h b (background_positive h x)
  have hcov : S.model.fibre 0 ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hm _⟩
  obtain ⟨J, hJ⟩ := S.model.isCompact_central.elim_finite_subcover U ho hcov
  have ht := S.model.eventually_subset_of_central
    (isOpen_iUnion fun x => isOpen_iUnion fun _ => ho x) hJ
  let C := 1 + ∑ x ∈ J, (c x)⁻¹
  have hi (x) : 0 ≤ (c x)⁻¹ := (inv_pos.mpr (hc x)).le
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ => hi x)
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with s hs
  intro hnear y
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hs y.property)
  let g := Fibre.induced h s
  let β := b.induced h s
  have hcx : (c x)⁻¹ ≤ C := (Finset.single_le_sum (f := fun x => (c x)⁻¹)
    (fun x _ => hi x) hx).trans (le_add_of_nonneg_left zero_le_one)
  have hh := hb x s y hy
  rw [induced_background] at hh
  refine ⟨((g.isPositive y).1.smul _).sub (β.isPositive y).1, fun v => sub_nonneg.mpr ?_⟩
  change β y ![v, Complex.I • v] ≤ C * g y ![v, Complex.I • v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcx ((g.isPositive y).isNonneg.2 v))
  exact (le_inv_mul_iff₀ (hc x)).mpr (sub_nonneg.mp (hh.2 v))

end SmallEigenvalues.Semipositive
