module

public import SmallEigenvalues.Retraction.Area
public import SmallEigenvalues.Transport.Smooth

/-!
# The time map in a lifted panel

Flowing a point of the central plane and then projecting to the
independent variables recovers the endpoint on the nearby graph.
The identity holds as a germ, even at the edge of the chosen compact
region. This permits differentiation without a boundary hypothesis.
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

theorem central_flat (hu : u ∈ domain dP ε) : ι u ∈ P.central ε :=
  ⟨hu, flat_first dP u⟩

theorem transfer_image : Q '' domain dP ε = R.arrivals P F := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, R.central_flat P hu, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨proj dP z, ?_, ?_⟩
    · change ι (proj dP z) ∈ region _ _ _
      rw [flat_proj dP hz.2]
      exact hz.1
    · rw [transfer, flat_proj dP hz.2]
      rfl

theorem transfer_mem (ht : t ≠ 0) (hu : u ∈ domain dP ε) : Q u ∈ R.graphDomain P t :=
  R.drop_send_mem P F ht (R.central_flat P hu)

theorem transfer_germ (ht : t ≠ 0) (hu : u ∈ domain dP ε) :
    R.graph P t ∘ Q =ᶠ[𝓝 u] F.send ∘ ι := by
  have hι := (ι).continuous.continuousAt (x := u)
  filter_upwards [hι.eventually (F.forward _ hu),
    hι.eventually (isOpen_ball.eventually_mem (region_mem hu))] with v hv hv'
  have hr : A.Flows (direction t) ‖t‖ (P.map (ι v)) (P.map (F.send (ι v))) := hv.2
  refine R.graph_drop P ht hv.1 (hr.fibre.mpr ?_)
  rw [P.equation hv', productMap, Fintype.prod_option, flat_first, zero_mul, mul_zero]

theorem transfer_inj (ht : t ≠ 0) : InjOn Q (domain dP ε) :=
  transfer_injOn dP F (R.graph P t) fun _ hu => (R.transfer_germ P F ht hu).self_of_nhds

variable [T2Space Y] [Nonempty (level D.π (t ^ R.N))]

theorem test_transfer (b : Y) (ht : t ≠ 0) (hε : 0 < ε) (hu : u ∈ domain dP ε) :
    (R.trial A b ε t ∘ R.surface P t) ∘ Q =ᶠ[𝓝 u] P.localTest b ε ∘ ι := by
  have hh := (R.trial_surface_eq P F b ht hε (R.central_flat P hu)).comp_tendsto
    ((smooth_transfer dP F).continuous.tendsto u)
  refine hh.trans ?_
  filter_upwards [R.transfer_germ P F ht hu] with v hv
  change R.graph P t (Q v) = F.send (ι v) at hv
  simp only [Function.comp_apply, hv, F.back_send]

end SmallEigenvalues.Resolved
