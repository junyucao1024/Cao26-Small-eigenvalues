module

public import SmallEigenvalues.Geometry.Theta
public import SmallEigenvalues.Regular.Background
import TauCeti.Geometry.Manifold.IsManifold.Basic
import SmallEigenvalues.Semi.Levi

/-!
# Comparison of the background on a holomorphic chart

Pull the quadratic evaluation back by the tangent map. The pullback
is continuous and homogeneous of degree two. Compactness of the unit
sphere compares it locally with the strictly positive Kähler form.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction UniformSkoda.Snc
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    {n : ℕ} {D : Degeneration E X n} {x : X} {s : ℂ} {V : Frame X}

namespace LeviBound

variable (θ : LeviBound E X)

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] {f g : A → X} {z : A}

@[expose] def pull (f : A → X) (z v : A) :=
  θ.eval ⟨f z, mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) f z v⟩

theorem pull_congr (he : f =ᶠ[𝓝 z] g) (v : A) :
    θ.pull f z v = θ.pull g z v := by
  symm
  apply TauCeti.apply_eq_of_tangentSpaceCast (fun x u => θ.eval ⟨x, u⟩) he.eq_of_nhds.symm
  rw [he.mfderiv_eq]
  rfl

theorem pull_comp {q : A → E} {p : E → X}
    (hq : ContDiffAt ℂ ω q z) (hp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω p (q z)) (v : A) :
    θ.pull (p ∘ q) z v = θ.pull p (q z) (fderiv ℂ q z v) := by
  rw [pull, mfderiv_comp _ (hp.mdifferentiableAt (by simp))
    (hq.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

theorem pull_continuous (hf : ContMDiffAt 𝓘(ℂ, A) 𝓘(ℂ, E) ω f z) (v : A) :
    ContinuousAt (fun p : A × A => θ.pull f p.1 p.2) (z, v) := by
  let e := tangentBundleModelSpaceHomeomorph 𝓘(ℂ, A)
  have ht : ContinuousAt (tangentMap 𝓘(ℂ, A) 𝓘(ℂ, E) f) (e.symm (z, v)) :=
    ContMDiffAt.continuousAt_tangentMap hf (by simp)
  exact θ.continuous.continuousAt.comp (ht.comp e.symm.continuous.continuousAt)

theorem pull_smul (f : A → X) (z v : A) (c : ℝ) :
    θ.pull f z (c • v) = c ^ 2 * θ.pull f z v := by
  rw [pull, ← Complex.coe_smul]
  exact (congrArg (fun w => θ.eval ⟨f z, w⟩)
    ((mfderiv 𝓘(ℂ, A) 𝓘(ℂ, E) f z).map_smul (c : ℂ) (v : TangentSpace 𝓘(ℂ, A) z))).trans
    (θ.homogeneous _ _ _)

theorem near_chart (D : Degeneration E X n) (hv : V ∈ D.frames) (hx : x ∈ V.domain) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (chartAt E x x), ∀ v,
      θ.pull (chartAt E x).symm y v ≤ C * levi (V.pot ∘ (chartAt E x).symm) y v := by
  let := D.coordinates.symm.toLinearEquiv.finiteDimensional
  let e := chartAt E x
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω e.symm (e x) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))
  obtain ⟨c, hc', h⟩ := Semi.local_le_of_homogeneous
    (T := (0 : E → E →L[ℂ] ℂ)) (Q := θ.pull e.symm)
    ((D.kahler.smooth V hv x hx).of_le (by simp)) (θ.pull_continuous hc)
    (θ.pull_smul _) continuousAt_const (fun v _ => D.kahler.positive V hv x hx v)
  refine ⟨c⁻¹, inv_pos.mpr hc', ?_⟩
  filter_upwards [h] with y hy v
  exact (le_inv_mul_iff₀ hc').mpr (hy v rfl)

end LeviBound
end SmallEigenvalues
