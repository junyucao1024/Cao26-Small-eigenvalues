module

public import SmallEigenvalues.Regular.Level
public import SmallEigenvalues.Geometry.Slices

/-!
# The density in product charts

At any regular parameter, including a reference parameter in an annulus,
the vertical Hermitian matrix is positive definite and continuous in
the product variables. The Lebesgue density in these variables therefore
has positive lower and finite upper bounds on each compact subchart.
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff ComplexOrder

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

open MeasureTheory ContinuousAlternatingMap
open scoped ENNReal


/-- Positivity also applies on a limiting slice when the map into the
total space still has full rank. -/
theorem Background.jacobian_pos [IsManifold 𝓘(ℂ, E) ω X] (b : Background E F)
    {f : Space n → X} {r : X → Space n} {z : Space n}
    (hf : ContMDiffAt 𝓘(ℂ, Space n) 𝓘(ℂ, E) ω f z)
    (hr : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Space n) ω r (f z)) (he : r ∘ f =ᶠ[𝓝 z] id)
    (hv : V ∈ F) (hm : f z ∈ V.domain) : 0 < jacobian (V.pot ∘ f) z := by
  have hs := (b.smooth_pull hf hv hm).of_le (m := 2) (by simp)
  have hd : (ddbar (V.pot ∘ f) z).IsPositive := by
    refine ⟨isOneOne_ddbar hs, fun v hn => ?_⟩
    rw [ddbar_eval hs]
    exact half_pos (b.positive_pull hf hr he hv hm hn)
  exact mul_pos (by positivity) (Complex.pos_iff.mp (isPositive_iff.mp hd).2.det_pos).1

namespace Box

variable (B : Box E π n) {p : ℂ × Space n}

/-- Common domain of a frame and a product chart. -/
@[expose] def tube (V : Frame X) : Set (ℂ × Space n) :=
  B.chart.target ∩ B.chart.symm ⁻¹' V.domain

@[expose] def potential (V : Frame X) (t : ℂ) : Space n → ℝ := V.pot ∘ B.point t

@[expose] def matrix (V : Frame X) (p : ℂ × Space n) : Matrix (Fin n) (Fin n) ℂ :=
  (ddbar (B.potential V p.1) p.2).coeffMatrix

@[expose] def density (V : Frame X) (p : ℂ × Space n) : ℝ :=
  jacobian (B.potential V p.1) p.2

theorem isOpen_tube (V : Frame X) : IsOpen (B.tube V) :=
  B.chart.isOpen_inter_preimage_symm V.isOpen

theorem tube_fibre (V : Frame X) (s : ℂ) : IsOpen {z | (s, z) ∈ B.tube V} :=
  (B.isOpen_tube V).preimage (continuous_const.prodMk continuous_id)

variable [IsManifold 𝓘(ℂ, E) ω X] (b : Background E F)
include b

theorem smooth_potential (hv : V ∈ F) (hp : p ∈ B.tube V) :
    ContDiffAt ℝ ∞ (Function.uncurry (B.potential V)) p :=
  b.smooth_pull (B.backward.contMDiffAt (B.chart.open_target.mem_nhds hp.1)) hv hp.2

theorem continuous_matrix (hv : V ∈ F) : ContinuousOn (B.matrix V) (B.tube V) :=
  fun _ hp => (continuous_slice_matrix
    ((B.smooth_potential b hv hp).of_le (by simp))).continuousWithinAt

theorem density_continuous (hv : V ∈ F) (hp : p ∈ B.tube V) :
    ContinuousAt (B.density V) p :=
  continuous_slice_jacobian ((B.smooth_potential b hv hp).of_le (by simp))

theorem density_pos (hv : V ∈ F) (hp : p ∈ B.tube V) : 0 < B.density V p := by
  have hz : p.2 ∈ B.domain p.1 := hp.1
  have he : B.coord ∘ B.point p.1 =ᶠ[𝓝 p.2] id := by
    filter_upwards [(B.isOpen_domain p.1).eventually_mem hz] with w hw
    exact congrArg Prod.snd (B.coordinate hw)
  exact b.jacobian_pos (B.analytic_point hz) (B.analytic_coord (B.point_mem hz)) he hv hp.2

end Box

namespace MetricFibre

variable {D : Degeneration E X n} {t : ℂ} [T2Space X] [MeasurableSpace X] [BorelSpace X]

variable (G : MetricFibre D t) (B : Box E D.π n) {K : Set (Space n)}

/-- Area formula for a slice of a transverse parameter. The original
projection may be a ramified function of this parameter. -/
theorem integral_slice (P : Box E π n) {q : Space n → level D.π t}
    (he : ∀ w ∈ P.domain s, (q w).val = P.point s w)
    (hv : V ∈ D.frames) (hk : MeasurableSet K) (hs : ∀ z ∈ K, (s, z) ∈ P.tube V)
    (f : level D.π t → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in q '' K, f x ∂G.volume) =
      ∫⁻ z in K, ENNReal.ofReal (P.density V (s, z)) * f (q z) := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  have hq (z : Space n) (hz : (s, z) ∈ P.tube V) : Param E q z := P.param_of_slice he hz.1
  have hm (z : Space n) (hz : (s, z) ∈ P.tube V) : (q z).val ∈ V.domain := by
    rw [he _ hz.1]; exact hz.2
  have hj : InjOn q K := by
    intro z hz w hw h
    exact P.point_injective s (hs z hz).1 (hs w hw).1
      ((he z (hs z hz).1).symm.trans ((congrArg Subtype.val h).trans (he w (hs w hw).1)))
  have hi := G.realizes.area_eq (P.tube_fibre V s) hq hv hm hk hs hj
  refine (hi.2 _ hf).trans (setLIntegral_congr_fun hk ?_)
  intro z hz
  have he' : V.pot ∘ Subtype.val ∘ q =ᶠ[𝓝 z] P.potential V s := by
    filter_upwards [(P.isOpen_domain s).eventually_mem (hs z hz).1] with w hw
    exact congrArg V.pot (he w hw)
  have h : jacobian (V.pot ∘ Subtype.val ∘ q) z = P.density V (s, z) := by
    rw [jacobian, ddbar_congr he']; rfl
  exact congrArg (· * f (q z)) (congrArg ENNReal.ofReal h)

/-- Integral formula in a product chart of the original projection. -/
theorem integral [Nonempty (level D.π t)] (hv : V ∈ D.frames)
    (hk : MeasurableSet K) (hs : ∀ z ∈ K, (t, z) ∈ B.tube V)
    (f : level D.π t → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in B.lift t '' K, f x ∂G.volume) =
      ∫⁻ z in K, ENNReal.ofReal (B.density V (t, z)) * f (B.lift t z) :=
  G.integral_slice B (fun _ hw => B.lift_val hw) hv hk hs f hf

end MetricFibre
end SmallEigenvalues
