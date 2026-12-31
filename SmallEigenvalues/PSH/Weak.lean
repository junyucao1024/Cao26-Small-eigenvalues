module

public import SmallEigenvalues.PSH.Lift
public import SmallEigenvalues.Poisson.Row

/-!
# The weak trace inequality on one patch

Test with a smooth nonnegative function supported inside the patch.
Symmetry puts both derivatives on the test function before passing
to the limit, so no derivative bound on the approximations is needed.
-/

public section
noncomputable section

open Set Metric MeasureTheory Filter TopologicalSpace PshLines
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.PSH

open Fibre

variable {n : ℕ} {z : Space n} {U : Set (Space n)} {f : Space n → ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℂ, Space n) ω M] {g : KahlerForm n M} {u ψ : M → ℝ} {B : ℝ}

local notation "χ" => chartAt (Space n)

theorem laplacian_zero (g : KahlerForm n M) {x : M} (hx : x ∉ tsupport ψ) :
    g.laplacian ψ x = 0 := by
  have he : ψ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [show g.laplacian ψ x = g.laplacian (fun _ => 0) x by
    unfold KahlerForm.laplacian
    rw [mddbar_congr he]]
  simp

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

open Spectral

/-- The tested lower bound for the complex trace, with our convention
that the operator `g.laplacian` has nonpositive spectrum. -/
@[expose] def TraceLower (g : KahlerForm n M) (u : M → ℝ) (B : ℝ) (ψ : M → ℝ) :=
  -(B * n) * (∫ x, ψ x ∂g.volume) ≤ pair g u (g.laplacian ψ)

theorem trace_lower_of_smooth (hψ : Smooth n ψ) (hp : 0 ≤ ψ) (hu : Smooth n u)
    (hb : ∀ x ∈ tsupport ψ, -(B * n) ≤ g.laplacian u x) : TraceLower g u B ψ := by
  rw [TraceLower, green g hu hψ, pair, ← integral_const_mul]
  refine integral_mono ((Poisson.integrable g hψ.continuous).const_mul _)
    (Poisson.integrable g ((g.contMDiff_laplacian hu).continuous.mul hψ.continuous)) ?_
  intro x
  by_cases hx : x ∈ tsupport ψ
  · exact mul_le_mul_of_nonneg_right (hb x hx) (hp x)
  · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, le_refl]

namespace Patch

variable (P : Patch g u B)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem probe_eq (k : ℕ) {x : M} (hx : x ∈ P.domain) :
    P.probe k x = smooth P.F k (χ P.c x) - P.F (χ P.c x) + u x := by
  rw [probe, Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, P.corrected hx]
  ring

theorem weak (hu : Integrable u g.volume) (hψ : Smooth n ψ) (hp : 0 ≤ ψ)
    (hw : tsupport ψ ⊆ P.domain) : TraceLower g u B ψ := by
  obtain ⟨v, hv, he, h⟩ := P.lifts (isClosed_tsupport _) hw
  obtain ⟨R, hR⟩ := P.bound
  have hd := (g.contMDiff_laplacian hψ).continuous
  have hlim : Tendsto (fun k => pair g (v k) (g.laplacian ψ)) atTop
      (𝓝 (pair g u (g.laplacian ψ))) := by
    have hi := Poisson.mul_integrable
      ((integrable_const (μ := g.volume) (R + R)).add hu.norm) hd.norm
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      (fun k => ((hv k).continuous.mul hd).aestronglyMeasurable)) ?_ hi ?_
    · refine Eventually.of_forall fun k => Eventually.of_forall fun x => ?_
      simp only [Pi.add_apply, norm_mul]
      by_cases hx : x ∈ tsupport ψ
      · rw [he _ _ hx, P.probe_eq k (hw hx)]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add_left
          ((norm_sub_le _ _).trans (add_le_add (smooth_bound hR _ _) (hR _))) _)
      · simp [laplacian_zero g hx]
    filter_upwards [chart_ae g P.c (smooth_ae P.loc)] with x hx
    by_cases hs : x ∈ tsupport ψ
    · apply Tendsto.mul_const
      simp only [he _ _ hs, P.probe_eq _ (hw hs)]
      simpa only [sub_self, zero_add] using
        (((hx (hw hs).1).sub_const (P.F (χ P.c x))).add_const (u x))
    · simp [laplacian_zero g hs]
  exact ge_of_tendsto hlim (h.mono fun k hk => trace_lower_of_smooth hψ hp (hv k) hk)

end Patch

end SmallEigenvalues.PSH
