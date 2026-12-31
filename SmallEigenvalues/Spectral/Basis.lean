module

public import SmallEigenvalues.Spectral.Pairing
import SmallEigenvalues.Spectral.Ordering
import SmallEigenvalues.Spectral.Infinite
import CalabiYau.Geometry.Kahler.Riemannian.Volume

/-!
# The ordered spectrum in the Kähler metric

An index is used once for every vector in a finite eigenspace. Parseval's
identity is stated directly for square integrable representatives.
-/

public section
noncomputable section

open Filter MeasureTheory CalabiYau CalabiYau.Analysis.Laplacian
  CalabiYau.Laplacian CalabiYau.RiemannianVolume
open scoped Manifold ContDiff InnerProductSpace

namespace SmallEigenvalues.Spectral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℂ, Model n) ω M] [T2Space M] [CompactSpace M]

/-- The resolvent has infinitely many linearly independent eigenvectors. -/
private theorem infinite_index [Nonempty M] [NeZero (Module.finrank ℝ (Model n))]
    (g : SmoothRiemannianMetric (realModel n) M) : Infinite (Index g) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure (I := realModel n) (M := M) g
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := realModel n) (M := M) g
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (I := realModel n) (M := M) g
  have : Nontrivial (Model n) :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ (Model n))))
  refine ⟨fun hfin => ?_⟩
  let : Fintype (Index g) := Fintype.ofFinite _
  exact infinite_L2 (Model n) μ
    (Module.Finite.of_basis (resolventHilbertEigenbasisSigma g).toOrthonormalBasis.toBasis)

variable [MeasurableSpace M] [BorelSpace M] (g : KahlerForm n M)

/-- A complete ordered orthonormal family for the positive complex Laplacian. -/
structure Eigenbasis where
  value : ℕ → ℝ
  vec : ℕ → M → ℝ
  mono : Monotone value
  nonneg : ∀ k, 0 ≤ value k
  unbounded : Tendsto value atTop atTop
  smooth : ∀ k, Smooth n (vec k)
  equation : ∀ k, g.laplacian (vec k) = -value k • vec k
  orth : ∀ i j, pair g (vec i) (vec j) = if i = j then 1 else 0
  parseval : ∀ {f h : M → ℝ}, MemLp f 2 g.volume → MemLp h 2 g.volume →
    HasSum (fun i => pair g f (vec i) * pair g (vec i) h) (pair g f h)

private theorem inner_integral {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {f h : Z → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    ⟪hf.toLp f, hh.toLp h⟫_ℝ = ∫ x, f x * h x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply, mul_comm]

theorem exists_eigenbasis [Nonempty M] (hn : 0 < n) : Nonempty (Eigenbasis g) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : NeZero (Module.finrank ℝ (Model n)) :=
    ⟨(Module.finrank_pos (R := ℝ) (M := Model n)).ne'⟩
  let G := g.toRiemannianMetric
  have : Infinite (Index G) := infinite_index G
  obtain ⟨e, hm, ht⟩ := exists_ordering G
  let b := (resolventHilbertEigenbasisSigma G).reindex e.symm
  choose u hu he using fun k => smooth_basis G (e k)
  have hb (k : ℕ) : smoothToLp G (u k) = b k := by
    simpa only [b, HilbertBasis.reindex_apply, Equiv.symm_symm] using hu k
  refine ⟨⟨fun k => eig G (e k) / 2, fun k => (u k).toFun,
    fun i j hij => div_le_div_of_nonneg_right (hm hij) (by norm_num),
    fun k => div_nonneg (laplacianEigenvalueOf_nonneg (e k).1) (by norm_num),
    ht.atTop_div_const (by norm_num : (0 : ℝ) < 2),
    fun k => (u k).smooth, ?_, ?_, ?_⟩⟩
  · intro k
    funext x
    have h := congrFun (laplace_real g (u k)) x
    rw [he] at h
    change -eig G (e k) * (u k).toFun x = 2 * g.laplacian (u k).toFun x at h
    change g.laplacian (u k).toFun x = -(eig G (e k) / 2) * (u k).toFun x
    linarith
  · intro i j
    rw [← inner_eq_pair g (u i) (u j), hb i, hb j]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro f h hf hh
    cases BorelSpace.measurable_eq (α := M)
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    unfold pair
    rw [g.volume_eq_riemannianVolumeMeasure] at hf hh ⊢
    have hs := b.hasSum_inner_mul_inner (hf.toLp f) (hh.toLp h)
    rw [inner_integral hf hh] at hs
    convert hs using 1
    funext k
    rw [← hb k, show smoothToLp G (u k) = (u k).memLp_two.toLp (u k).toFun from rfl,
      inner_integral hf (u k).memLp_two, inner_integral (u k).memLp_two hh]

namespace Eigenbasis

variable {g}

theorem expansion (B : Eigenbasis g) {f h : M → ℝ} (hf : Smooth n f) (hh : Smooth n h) :
    HasSum (fun i => pair g f (B.vec i) * pair g (B.vec i) h) (pair g f h) :=
  B.parseval (hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hh.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

omit [BorelSpace M] in
theorem isEigenfunction (B : Eigenbasis g) (i : ℕ) :
    IsEigenfunction g (B.value i) (B.vec i) := by
  refine ⟨B.smooth i, ?_, fun x => congrFun (B.equation i) x⟩
  by_contra! h
  have hv : B.vec i = 0 := funext h
  have ho := B.orth i i
  simp [hv] at ho

end Eigenbasis
end SmallEigenvalues.Spectral
