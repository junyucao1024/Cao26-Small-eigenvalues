module

public import SmallEigenvalues.Normalization.Norm
public import UniformSkoda.PowerCoordinates
public import UniformSkoda.Branches.Polydisc
public import UniformSkoda.Model
public import UniformSkoda.TestFunction.Tangent

/-!
# A product chart on a further base change

Raise each vertical coordinate to the m-th power, and take the product
of the new coordinates as base parameter, with an m-th root of the old
chart constant. All sufficiently nearby punctured pairs lift close to
the origin. Adjusting just the first coordinate realizes any phase.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Central.Cover

variable {p q m : ℕ} {Y : Type*} [TopologicalSpace Y]
    {M : Model Y} {c : Chart Y}

@[expose] def power (m : ℕ) (z : Ambient p q) : Ambient p q :=
  powerCoordinates (fun _ => m) z

theorem power_analytic (m : ℕ) (z : Ambient p q) : AnalyticAt ℂ (power m) z := by
  apply ContDiffAt.analyticAt
  unfold power powerCoordinates
  fun_prop

theorem power_zero (hm : 0 < m) : power m (0 : Ambient p q) = 0 :=
  powerCoordinates_zero (fun _ => hm)

theorem power_ball (hm : 0 < m) {z : Ambient p q} (hz : z ∈ ball 0 1) :
    power m z ∈ ball 0 1 := mapsTo_powerCoordinates_ball (fun _ => hm) hz

theorem product_analytic (b : ℂ) (z : Ambient p q) : AnalyticAt ℂ (productMap b) z := by
  apply ContDiffAt.analyticAt
  unfold productMap
  fun_prop


theorem product_zero (b : ℂ) : productMap b (0 : Ambient p q) = 0 := by
  simp [productMap]

private theorem adjust [NeZero m] {z : Ambient p q} {δ : ℝ} (hδ : 0 < δ) (hz : z ∈ ball 0 δ)
    (ζ : rootsOfUnity m ℂ) (b : ℂ) :
    ∃ w ∈ ball (0 : Ambient p q) δ, power m w = power m z ∧
      productMap b w = Rotation.scalar ζ * productMap b z := by
  let w : Ambient p q := (Function.update z.1 none (Rotation.scalar ζ * z.1 none), z.2)
  refine ⟨w, ?_, Prod.ext (funext fun i => ?_) rfl, ?_⟩
  · rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hδ] at hz ⊢
    refine ⟨fun i => ?_, hz.2⟩
    cases i with
    | none =>
      have hn : ‖Rotation.scalar ζ‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property
      simpa only [w, Function.update_self, norm_mul, hn, one_mul] using hz.1 none
    | some j => simpa [w] using hz.1 (some j)
  · cases i <;> simp [power, powerCoordinates, w, mul_pow, Rotation.scalar_pow]
  · simp [productMap, w, Fintype.prod_option]
    ring

@[expose] def pair (c : Chart Y) (hm : 0 < m) (z : Ambient c.p c.q) : Y × ℂ :=
  (c.map (power m z), productMap (root hm c.a) z)

theorem pair_zero (c : Chart Y) (hm : 0 < m) : pair c hm 0 = (c.map 0, 0) := by
  rw [pair, power_zero hm, product_zero]

theorem pair_continuous (c : Chart Y) (hm : 0 < m) {z : Ambient c.p c.q}
    (hz : z ∈ ball 0 1) : ContinuousAt (pair c hm) z :=
  ((c.continuous.continuousAt (isOpen_ball.mem_nhds (power_ball hm hz))).comp
    (power_analytic m z).continuousAt).prodMk (product_analytic _ z).continuousAt

theorem equation (hc : c ∈ M.atlas) (hm : 0 < m) {z : Ambient c.p c.q}
    (hz : z ∈ ball 0 1) :
    M.π (c.map (power m z)) = productMap (root hm c.a) z ^ m := by
  rw [M.equation _ hc _ (power_ball hm hz)]
  simp only [power, powerCoordinates, productMap, mul_pow, Finset.prod_pow, root_pow]

theorem pair_punctured (hc : c ∈ M.atlas) (hm : 0 < m) :
    MapsTo (pair c hm) (Branches.punctured c.p c.q) (punctured M.π m) := by
  intro z hz
  have hb : root hm c.a ≠ 0 := fun h =>
    c.a_ne ((root_pow hm _).symm.trans (by rw [h, zero_pow hm.ne']))
  exact ⟨equation hc hm hz.1, mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => hz.2 i)⟩

theorem neBot {z : Ambient p q} (hz : z ∈ ball 0 1) :
    (𝓝[Branches.punctured p q] z).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (Branches.subset_closure_punctured hz)

theorem pair_tendsto (hc : c ∈ M.atlas) (hm : 0 < m) {z : Ambient c.p c.q}
    (hz : z ∈ ball 0 1) : Tendsto (pair c hm) (𝓝[Branches.punctured c.p c.q] z)
      (𝓝[punctured M.π m] (pair c hm z)) :=
  (pair_continuous c hm hz).continuousWithinAt.tendsto_nhdsWithin (pair_punctured hc hm)

/-- The centred covering chart sees every punctured approach. -/
theorem map_pair (hc : c ∈ M.atlas) (hm : 0 < m) :
    Filter.map (pair c hm) (𝓝[Branches.punctured c.p c.q] 0) =
      𝓝[punctured M.π m] (c.map 0, 0) := by
  apply le_antisymm
  · rw [← pair_zero c hm]
    exact pair_tendsto hc hm (mem_ball_self one_pos)
  intro U hu
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhdsWithin_iff.mp (mem_map.mp hu)
  let B := ball (0 : Ambient c.p c.q) δ ∩ ball 0 1
  have hb : IsOpen B := isOpen_ball.inter isOpen_ball
  have ho : IsOpen (power m '' B) := isOpenMap_powerCoordinates (fun _ => hm) _ hb
  have hsub : power m '' B ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact power_ball hm hz.2
  have h0 : c.map 0 ∈ c.map '' (power m '' B) :=
    ⟨0, ⟨0, ⟨mem_ball_self hδ, mem_ball_self one_pos⟩, power_zero hm⟩, rfl⟩
  have hc' := c.opens _ ho hsub
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨Prod.fst ⁻¹' (c.map '' (power m '' B)), (hc'.preimage continuous_fst).mem_nhds h0, ?_⟩
  rintro ⟨y, t⟩ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, he, ht⟩
  have h := (equation hc hm hz.2).symm.trans he
  have hn : productMap (root hm c.a) z ≠ 0 := fun e =>
    pow_ne_zero m ht (h.symm.trans (by rw [e, zero_pow hm.ne']))
  obtain ⟨ζ, hζ⟩ := Rotation.exists_scalar hn ht h
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨w, hw, hew, htw⟩ := adjust hδ hz.1 ζ (root hm c.a)
  have hpair : pair c hm w = (c.map (power m z), t) :=
    Prod.ext (congrArg c.map hew) (htw.trans hζ.symm)
  rw [← hpair]
  refine hU ⟨hw, ?_, ?_⟩
  · exact (powerCoordinates_mem_ball (e := fun _ => m) (fun _ => hm)).mp
      (show power m w ∈ ball 0 1 by rw [hew]; exact power_ball hm hz.2)
  have hn' : productMap (root hm c.a) w ≠ 0 := fun e => ht ((htw.trans hζ.symm).symm.trans e)
  exact factor_ne_zero hn'

end SmallEigenvalues.Central.Cover
