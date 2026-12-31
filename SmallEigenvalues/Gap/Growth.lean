module

public import SmallEigenvalues.Gap.Support
public import SmallEigenvalues.Gap.Cover
public import SmallEigenvalues.Sobolev.Uniform

/-!
# No concentration on sets of small Hausdorff dimension

The extrinsic growth estimate from the uniform Sobolev proof gives the
correct real exponent 2n on every nearby fibre. A ball need not have a
centre on that fibre. In the nonempty case we recenter at twice the
radius.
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

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace Sequence

variable (L : Sequence D m)

open SmallEigenvalues.Sobolev

variable (P : Ambient D)

@[expose] def cap (b : E) (r : ℝ) := P.region 3 ∩ P.chart ⁻¹' ball b r

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem open_cap (b : E) (r : ℝ) : IsOpen (cap P b r) := by
  rw [isOpen_iff_mem_nhds]
  exact fun _ h => inter_mem ((P.region_open _).mem_nhds h.1)
    ((P.chart.continuousAt h.1.1).preimage_mem_nhds (isOpen_ball.mem_nhds h.2))

private theorem mass_bound {H : ℝ} (hh : ∀ j x, |L.u j x| ≤ H) (j : ℕ) (U : Set X) :
    L.mass j U ≤ H ^ 2 * (L.G j).volume.real (Subtype.val ⁻¹' U) := by
  let := L.finite j
  unfold mass
  rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono (L.integrable _).integrableOn (integrable_const _)
    fun x => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh j x) 2

private theorem recenter [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ω X]
    {B : ℝ} (hb : 0 < B) (j : ℕ)
    (h : Growth (L.G j).volume (P.coordinate (L.t j ^ m)) (P.zone (L.t j ^ m) 3) (2*n) B)
    (b : E) (r : ℝ) (hr : 0 < r) :
    (L.G j).volume.real (Subtype.val ⁻¹' cap P b r) ≤ B * (2*r) ^ (2*n) := by
  let := L.finite j
  let S : Set (level D.π (L.t j ^ m)) := Subtype.val ⁻¹' cap P b r
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · change (L.G j).volume.real S ≤ _
    rw [hS, measureReal_empty]; positivity
  apply le_trans _ (h x hx.1 (2*r) (by positivity))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro y hy
  refine ⟨hy.1, ?_⟩
  have hz : P.zone (L.t j ^ m) 3 ⊆ P.zone (L.t j ^ m) 6 := P.zone_mono (by norm_num)
  rw [mem_preimage, P.coordinate_eq (hz hy.1), P.coordinate_eq (hz hx.1), mem_ball, two_mul]
  exact (dist_triangle_right _ _ b).trans_lt (add_lt_add (mem_ball.mp hy.2) (mem_ball.mp hx.2))

variable [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X]

theorem growth (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : E) (r : ℝ), 0 < r → ∀ j, L.mass j (cap P b r) ≤ C * r ^ (2*n) := by
  let : FiniteDimensional ℂ E := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨T, ht, hv⟩ := FibreVolume.constant (D.kahler.relative n D.π)
  obtain ⟨B, hb, hh⟩ := P.volume_growth hn ht
  obtain ⟨H, hp, hu⟩ := L.bounded
  refine ⟨H^2 * (B * 2^(2*n)), by positivity, fun b r hr j => ?_⟩
  have hm : (L.G j).volume.real univ ≤ T := by
    rw [Measure.real, hv _ (pow_ne_zero _ (L.ne j)) ((L.small j).trans_lt (by norm_num)) (L.G j),
      ENNReal.toReal_ofReal ht.le]
  have hc := L.recenter P hb j (hh _ _ hm) b r hr
  apply (L.mass_bound hu j _).trans
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg H)).trans_eq (by rw [mul_pow]; ring)

omit [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X] in
private theorem finite_union (j : ℕ) (I : Finset ℕ) (U : ℕ → Set X) :
    L.mass j (⋃ i ∈ I, U i) ≤ ∑ i ∈ I, L.mass j (U i) := by
  induction I using Finset.induction_on with
  | empty => simp [mass]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (L.mass_union j _ _).trans (add_le_add le_rfl ih)

theorem small_cover (hn : 0 < n) {A : Set X} (ha : IsCompact A)
    (hs : A ⊆ P.region 3) (hd : dimH (P.chart '' A) < ((2*n : ℕ) : ℝ≥0∞))
    (ε : ℝ) (he : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ ∀ j, L.mass j U ≤ ε := by
  obtain ⟨C, hc, hh⟩ := L.growth P hn
  have hk := ha.image_of_continuousOn (P.chart.continuousOn.mono (hs.trans inter_subset_left))
  obtain ⟨I, x, r, hI, hr, hsum⟩ := ball_cover (by positivity : 0 < 2*n) hk hd (div_pos he hc)
  let U := fun i => cap P (x i) (r i)
  refine ⟨⋃ i ∈ I, U i, isOpen_biUnion fun i _ => open_cap _ _ _, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hI (mem_image_of_mem _ hy))
    exact mem_iUnion₂.mpr ⟨i, hi, hs hy, he⟩
  intro j
  refine (L.finite_union j I U).trans ((Finset.sum_le_sum
    (fun i _ => hh (x i) (r i) (hr i) j)).trans ?_)
  rw [← Finset.mul_sum]
  exact (le_div_iff₀' hc).mp hsum


end Sequence

end SmallEigenvalues.Gap
