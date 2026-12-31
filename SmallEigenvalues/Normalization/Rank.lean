module

public import SmallEigenvalues.Resolution.Parameters

/-!
# Detecting full rank from positive image volume

Use the equal-dimensional Sard theorem in the real coordinates of the
complex vector space. The derivative of the holomorphic germ is then a
complex isomorphism, an open condition.
-/

public section
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff Manifold

namespace SmallEigenvalues.Fibre

variable {n : ℕ} {f : Space n → Space n} {s : Set (Space n)} {z : Space n}

private theorem det_criterion {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (L : E →L[𝕜] E) : L.det ≠ 0 ↔ Surjective L := by
  change LinearMap.det L.toLinearMap ≠ 0 ↔ Surjective L.toLinearMap
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective]

theorem full_rank_near (hf : AnalyticAt ℂ f z) (hs : Surjective (fderiv ℂ f z)) :
    ∀ᶠ w in 𝓝 z, Surjective (fderiv ℂ f w) := by
  have ht : ContinuousAt (fun w => (fderiv ℂ f w).det) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hf.fderiv.continuousAt
  exact (ht.eventually_ne ((det_criterion _).mpr hs)).mono fun _ => (det_criterion _).mp

theorem exists_full_rank (hf : ∀ x ∈ s, AnalyticAt ℂ f x)
    (hv : volume (f '' s) ≠ 0) : ∃ z ∈ s, Surjective (fderiv ℂ f z) := by
  by_contra! h
  apply hv
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun z => (fderiv ℂ f z).restrictScalars ℝ)
  · exact fun x hx => ((hf x hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  intro x hx
  exact Classical.byContradiction fun hn => h x hx ((det_criterion ((fderiv ℂ f x).restrictScalars ℝ)).mp hn)

theorem analytic_inverse_of_rank (hf : AnalyticAt ℂ f z) (hs : Surjective (fderiv ℂ f z)) :
    ∃ g : Space n → Space n, AnalyticAt ℂ g (f z) ∧ g ∘ f =ᶠ[𝓝 z] id := by
  let L := fderiv ℂ f z
  have hsur : Surjective L.toLinearMap := hs
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hsur))
    (LinearMap.range_eq_top.mpr hsur)
  have hd : HasStrictFDerivAt f e.toContinuousLinearMap z := hf.hasStrictFDerivAt
  let V := hd.toOpenPartialHomeomorph f
  have h : z ∈ V.source := hd.mem_toOpenPartialHomeomorph_source
  exact ⟨V.symm, V.analyticAt_symm' h hf hd.hasFDerivAt.fderiv,
    eventually_of_mem (V.open_source.mem_nhds h) fun _ hy => V.left_inv hy⟩

end SmallEigenvalues.Fibre
