module

public import SmallEigenvalues.Retraction.Estimates
public import SmallEigenvalues.Retraction.Panel
public import SmallEigenvalues.Transport.Regular

/-!
# Applying the integral comparison on the resolved charts

The plane at zero is exactly the zero-time graph. The chart potential
is the pullback of the original smooth potential and may have degenerate
Levi form on this plane.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.TestFunction
open scoped Topology ContDiff Manifold Classical

namespace SmallEigenvalues.Resolved

open Fibre Transport Upper.Flow

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    {n : ℕ} {D : Degeneration E X n} {t : ℂ} {ε K : ℝ}
    (R : Resolved D Y) {A : Atlas R.model} {b b' x y : Y}

open ProductGraph

variable (P : Panel A) {u : Space n} {z : Ambient P.c.p P.c.q}
    (F : P.Motion ε t K)

open Retraction

local notation "dP" => R.dim P.c P.member
local notation "ι" => flat dP
local notation "Q" => transfer dP F

open MeasureTheory

theorem graph_motion (ht : t ≠ 0) (hε : 0 < ε) (h₁ : ε ≤ 1/2) (hu : u ∈ domain dP ε) :
    GraphAt dP F u (R.graph P t) :=
  ⟨hε, h₁, hu, (R.graph_analytic P (R.transfer_mem P F ht hu)).contDiffAt,
    R.complex_graph_bound P F ht hε (R.central_flat P hu), R.transfer_germ P F ht hu⟩

theorem zero_graph : R.graph P 0 = ι := by
  rw [graph, zero_div]
  rfl

variable [IsManifold 𝓘(ℂ, E) ω X]

theorem potential_on_panel (hz : z ∈ ball 0 1) :
    ContDiffAt ℝ ∞ (P.c.pot ∘ swapFirst P.i) z :=
  (R.smooth P.member (swapFirst_mem_ball _ hz)).comp z
    ((swapFirst P.i).contDiff.contDiffAt.restrict_scalars ℝ)

theorem retracted_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε K : ℝ} {t : ℂ} (F : P.Motion ε t K),
      t ≠ 0 → 0 < ε → ε ≤ 1/2 → ∀ U, IsCompact U → U ⊆ domain dP ε →
      |(∫ v in transfer dP F '' U, R.faceDensity P (t, v)) -
        ∫ u in U, R.faceDensity P (0, u)| ≤ C * (K * √‖t‖) * volume.real U := by
  obtain ⟨C, hc, h⟩ := volume_change dP (fun z hz => R.potential_on_panel P hz)
  refine ⟨C, hc, ?_⟩
  intro ε K t F ht hε h₁ U hk hu
  have he := h F (R.graph P t) (fun _ h => R.graph_motion P F ht hε h₁ h)
    U hk hu (fun _ => 1) (fun _ => 1) continuousOn_const continuousOn_const (fun _ _ => rfl)
  simpa only [faceDensity, facePotential, R.zero_graph, mul_one, abs_one,
    setIntegral_const, smul_eq_mul] using he

@[expose] def centralTest (b : Y) (ε : ℝ) := P.localTest b ε ∘ ι

omit [IsManifold 𝓘(ℂ, E) ω X] in
theorem centralTest_smooth [T2Space Y] (b : Y) (hε : 0 < ε) (h₁ : ε < 1) (hu : u ∈ domain dP ε) :
    ContDiffAt ℝ ∞ (R.centralTest P b ε) u :=
  (P.localTest_smooth b hε h₁ (R.central_flat P hu)).comp u
    ((ι).contDiff.contDiffAt.restrict_scalars ℝ)

variable [T2Space Y]

theorem retracted_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Y) {ε K : ℝ} {t : ℂ} [Nonempty (level D.π (t ^ R.N))]
      (F : P.Motion ε t K), t ≠ 0 → 0 < ε → ε ≤ 1/2 →
      let f := R.trial A b ε t ∘ R.surface P t
      let f₀ := R.centralTest P b ε
      let V := domain dP ε
      IntegrableOn (cost (R.facePotential P t) f) (R.arrivals P F) ∧
      IntegrableOn (cost (R.facePotential P 0) f₀) V ∧
      IntegrableOn (fun u => ‖fderiv ℝ f₀ u‖ ^ 2) V ∧
      |(∫ v in R.arrivals P F, cost (R.facePotential P t) f v) -
        ∫ u in V, cost (R.facePotential P 0) f₀ u| ≤
          C * (K * √‖t‖) * ∫ u in V, ‖fderiv ℝ f₀ u‖ ^ 2 := by
  obtain ⟨C, hc, h⟩ := energy_change dP (fun z hz => R.potential_on_panel P hz)
  refine ⟨C, hc, ?_⟩
  intro b ε K t inst F ht hε h₁
  have h₂ : ε < 1 := h₁.trans_lt (by norm_num)
  have he := h F (R.graph P t) (fun _ hu => R.graph_motion P F ht hε h₁ hu)
    _ (compact_domain dP ε) Subset.rfl (R.centralTest P b ε) (R.trial A b ε t ∘ R.surface P t)
    (fun _ hu => (R.centralTest_smooth P b hε h₂ hu).of_le (by simp))
    (fun _ hu => (R.trial_surface_smooth P F b ht hε h₂ (R.central_flat P hu)).of_le (by simp))
    (fun _ hu => R.test_transfer P F b ht hε hu)
  rw [R.transfer_image P F, ← R.zero_graph P] at he
  exact he

end SmallEigenvalues.Resolved
