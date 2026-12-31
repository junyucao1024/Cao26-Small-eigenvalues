module

public import SmallEigenvalues.Geometry.Energy
public import SmallEigenvalues.Geometry.Slices

/-!
# Uniform Dirichlet density under bounded holomorphic parametrizations

Only the first derivative of a holomorphic chart enters the pulled
back Levi form. Replace the chart by its affine tangent, and range
over a compact family of affine tangents. This avoids estimates on
second derivatives of the degenerating graph and permits a drop in
rank of the limiting form.
-/

public section
noncomputable section

open Set Filter Metric ContinuousAlternatingMap UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Fibre

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {φ : V → ℝ} {f : Space n → V} {z : Space n}

@[expose] def affineSlice (φ : V → ℝ) (u : V × (Space n →L[ℂ] V)) (w : Space n) : ℝ :=
  φ (u.1 + u.2 w)

theorem tangent_matrix (hf : ContDiffAt ℂ 2 f z) (hφ : ContDiffAt ℝ 2 φ (f z)) :
    (ddbar (affineSlice φ (f z, fderiv ℂ f z)) 0).coeffMatrix =
      (ddbar (φ ∘ f) z).coeffMatrix := by
  let a : Space n → V := fun w => f z + fderiv ℂ f z w
  have ha : ContDiffAt ℂ 2 a 0 := contDiffAt_const.add (fderiv ℂ f z).contDiff.contDiffAt
  have he : a 0 = f z := by simp [a]
  have hd : fderiv ℂ a 0 = fderiv ℂ f z :=
    (((fderiv ℂ f z).hasFDerivAt (x := 0)).const_add (f z)).fderiv
  have hφ' : ContDiffAt ℝ 2 φ (a 0) := he ▸ hφ
  have hm := leviMatrix_ddbar (hφ'.comp 0 (ha.restrict_scalars ℝ))
  refine LeviMatrix.eq ⟨hm.1, fun v => ?_⟩ (hφ.comp z (hf.restrict_scalars ℝ))
  refine Eq.trans ?_ (hm.2 v)
  rw [levi_comp hφ hf, levi_comp hφ' ha, he, hd]

open scoped Matrix.Norms.Elementwise

theorem smooth_tangent {k : WithTop ℕ∞} {u : V × (Space n →L[ℂ] V)}
    (h : ContDiffAt ℝ (k + 1 + 1) φ u.1) :
    ContDiffAt ℝ k (fun v : V × (Space n →L[ℂ] V) =>
      (ddbar (affineSlice φ v) 0).coeffMatrix) u := by
  let g : (V × (Space n →L[ℂ] V)) × Space n → V := fun a => a.1.1 + a.1.2 a.2
  have hg : ContDiff ℂ (k + 1 + 1) g := contDiff_fst.fst.add (contDiff_fst.snd.clm_apply contDiff_snd)
  have hv : ContDiffAt ℝ (k + 1 + 1) φ (g (u, 0)) := by simpa only [g, _root_.map_zero, add_zero] using h
  have hs : ContDiffAt ℝ (k + 1 + 1) (Function.uncurry (affineSlice (n := n) φ)) (u, 0) :=
    hv.comp _ (hg.restrict_scalars ℝ).contDiffAt
  exact (smooth_slice_matrix hs).comp (f := fun v => (v, 0)) u
    (contDiffAt_id.prodMk contDiffAt_const)

theorem continuous_tangent {u : V × (Space n →L[ℂ] V)} (h : ContDiffAt ℝ 2 φ u.1) :
    ContinuousAt (fun v : V × (Space n →L[ℂ] V) =>
      (ddbar (affineSlice φ v) 0).coeffMatrix) u :=
  (smooth_tangent (k := 0) h).continuousAt

theorem dirichlet_chart_bound [FiniteDimensional ℂ V] (n : ℕ)
    {K : Set V} (hk : IsCompact K) (hφ : ∀ x ∈ K, ContDiffAt ℝ 2 φ x) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → V, ∀ z, ContDiffAt ℂ 2 f z → f z ∈ K →
      ‖fderiv ℂ f z‖ ≤ B → ∀ L : Space n →L[ℝ] ℝ,
      dirichlet (ddbar (φ ∘ f) z).coeffMatrix L ≤ C * ‖L‖ ^ 2 := by
  let H := K ×ˢ closedBall (0 : Space n →L[ℂ] V) B
  let G (u : V × (Space n →L[ℂ] V)) := (ddbar (affineSlice φ u) 0).coeffMatrix
  have hc : IsCompact (G '' H) := (hk.prod (isCompact_closedBall _ _)).image_of_continuousOn
    fun u hu => (continuous_tangent (u := u) (hφ _ hu.1)).continuousWithinAt
  obtain ⟨C, hC, hb⟩ := dirichlet_bound hc
  refine ⟨C, hC, fun f z hf hx hd L => hb _ ?_ L⟩
  exact ⟨(f z, fderiv ℂ f z), ⟨hx, mem_closedBall_zero_iff.mpr hd⟩,
    tangent_matrix hf (hφ _ hx)⟩

end SmallEigenvalues.Fibre
