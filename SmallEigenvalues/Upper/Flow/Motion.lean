module

public import SmallEigenvalues.Upper.Flow.Control
public import SmallEigenvalues.Upper.Flow.Orbit
public import SmallEigenvalues.Upper.Flow.Time

/-!
# A quantitative retraction onto the nearby fibre

The flow for time |s| in direction s/|s| projects to translation by s.
Both the forward map and its inverse agree with the intrinsic flow as
germs, so smooth local calculations can be used to push test functions.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology ContDiff

namespace SmallEigenvalues.Upper.Flow

variable {p q : ℕ} {ξ s : ℂ} {T ε M N : ℝ}
    {W : Field (Ambient p q)} {L : LiftField p q}
    {rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop}

namespace Control

variable {z w : Ambient p q}

/-- A strict speed margin gives a common extension on a neighbourhood
of the entire trajectory, including both endpoints in time. -/
theorem flows (H : Control L ξ ε M N W) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (hz : z ∈ region p q ε) (hT : 0 ≤ T) (hm : 0 ≤ M)
    (hw : M * T + dist w z < ε/8) :
    W.atTime T w ∈ ball 0 1 ∧ L.Path ξ T (fun u => W.atTime u w) := by
  have hb := ball_subset_buffer hε h₁ hz
  have ht (u : ℝ) (hu : u ∈ Icc 0 T) : W.atTime u w ∈ ball z (ε/8) :=
    (W.local_bound hm hw (fun v hv => H.speed v (hb hv)) hu).1
  refine ⟨buffer_mem (hb (ht T (right_mem_Icc.mpr hT))),
    ?_⟩
  intro u hu
  filter_upwards [(W.solves w u).continuousAt.eventually
    (isOpen_ball.eventually_mem (ht u hu))] with v hv
  have hh := hb hv
  refine ⟨H.active _ hh, ?_⟩
  rw [← H.agrees _ hh]
  exact W.solves w v

end Control

/-- A single time map on a chart. The quantitative estimates refer
to the ambient differential, before restriction to a tangent plane. -/
structure TimeMap (rel : ℂ → ℝ → Ambient p q → Ambient p q → Prop)
    (ε : ℝ) (s : ℂ) (K : ℝ) where
  W : Field (Ambient p q)
  forward : ∀ z ∈ region p q ε, ∀ᶠ w in 𝓝 z,
    W.atTime ‖s‖ w ∈ ball 0 1 ∧ rel (direction s) ‖s‖ w (W.atTime ‖s‖ w)
  displacement : ∀ z ∈ region p q ε,
    dist (W.atTime ‖s‖ z) z ≤ K * ‖s‖ ^ (3 / 4 : ℝ) ∧
    dist (W.atTime ‖s‖ z) z ≤ K * √‖s‖ * ε
  derivative : ∀ z ∈ region p q ε,
    ‖fderiv ℝ (W.atTime ‖s‖) z - ContinuousLinearMap.id ℝ _‖ ≤ K * √‖s‖
  small : K * √‖s‖ ≤ 1/4

namespace TimeMap

variable {K : ℝ} (F : TimeMap rel ε s K) {z : Ambient p q}

@[expose] def send := F.W.atTime ‖s‖
@[expose] def back := F.W.atTime (-‖s‖)

@[simp] theorem back_send (z : Ambient p q) : F.back (F.send z) = z := F.W.reverse _ _
@[simp] theorem send_back (z : Ambient p q) : F.send (F.back z) = z := F.W.reverse' _ _

theorem send_mem (hz : z ∈ region p q ε) : F.send z ∈ ball 0 1 :=
  (F.forward z hz).self_of_nhds.1

theorem sends (hz : z ∈ region p q ε) :
    rel (direction s) ‖s‖ z (F.send z) :=
  (F.forward z hz).self_of_nhds.2

theorem smooth_send : ContDiff ℝ ∞ F.send := F.W.regular _
theorem smooth_back : ContDiff ℝ ∞ F.back := F.W.regular _

theorem backward (hz : z ∈ region p q ε) :
    ∀ᶠ w in 𝓝 (F.send z), rel (direction s) ‖s‖ (F.back w) w := by
  have ht : Tendsto F.back (𝓝 (F.send z)) (𝓝 z) := by
    simpa only [back_send] using F.smooth_back.continuous.tendsto (F.send z)
  filter_upwards [ht.eventually (F.forward z hz)] with w hw
  have he : rel (direction s) ‖s‖ (F.back w) (F.send (F.back w)) := hw.2
  rwa [F.send_back] at he

theorem shift (hz : z ∈ region p q ε) : dist (F.send z) z ≤ K * √‖s‖ * ε :=
  (F.displacement z hz).2

theorem shift_le (hz : z ∈ region p q ε) (hε : 0 ≤ ε) :
    dist (F.send z) z ≤ ε/4 :=
  (F.shift hz).trans ((mul_le_mul_of_nonneg_right F.small hε).trans_eq (by ring))

theorem back_bound (hz : z ∈ region p q ε) :
    ‖fderiv ℝ F.back (F.send z)‖ ≤ 2 :=
  F.W.inverse_bound ((F.derivative z hz).trans (F.small.trans (by norm_num)))

end TimeMap

/-- The same estimate holds for every sufficiently small s with fixed
K, before choosing any central starting point. -/
theorem eventually_timeMap (L : LiftField p q)
    (lift : ∀ ξ T γ, 0 ≤ T → L.Path ξ T γ → rel ξ T (γ 0) (γ T))
    {ν : ℕ} (hν : 0 < ν) (hp : p ≤ ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), Nonempty (TimeMap rel (radius ν s) s K) := by
  obtain ⟨C, hC, hc⟩ := exists_control L hp
  refine ⟨2*C, by positivity, ?_⟩
  have ht : Tendsto (fun s : ℂ => 2*C * √‖s‖) (𝓝[≠] 0) (𝓝 0) := by
    have he : Continuous (fun s : ℂ => 2*C * √‖s‖) := by fun_prop
    simpa using he.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ) |>.tendsto
  filter_upwards [eventually_radius hν, eventually_short hν C hC,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with s hs hshort hsmall
  let ε := radius ν s
  let M := C / ε ^ ν
  let N := C / (ε ^ ν) ^ 2
  have hε : 0 < ε := hs.2.1
  have h₁ : ε ≤ 1 := hs.2.2.le
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  obtain ⟨W, H⟩ := hc ε hε h₁ _ (norm_direction hs.1)
  have hm (z : Ambient p q) : M * ‖s‖ + dist z z < ε/8 := by
    rw [dist_self, add_zero]
    exact hshort.1
  refine ⟨W, ?_, ?_, ?_, le_of_lt hsmall⟩
  · intro z hz
    have hh : Continuous (fun w => M * ‖s‖ + dist w z) := by fun_prop
    filter_upwards [hh.continuousAt.eventually (gt_mem_nhds (hm z))] with w hw
    obtain ⟨hmem, hp⟩ := H.flows hε h₁ hz (norm_nonneg _) hM hw
    have hh := lift _ _ _ (norm_nonneg _) hp
    rw [W.start] at hh
    exact ⟨hmem, hh⟩
  · intro z hz
    have hdist := (W.local_bound hM (hm z) (fun w hw => H.speed w
      (ball_subset_buffer hε h₁ hz hw)) (right_mem_Icc.mpr (norm_nonneg _))).2
    have he : (ε ^ ν) ^ 4 = ‖s‖ := time_eq hν s
    have hsqrt : (ε ^ ν) ^ 2 = √‖s‖ := sqrt_time hν s
    refine ⟨hdist.trans ?_, hdist.trans ?_⟩
    · have hr : (ε ^ ν) ^ 3 = ‖s‖ ^ (3 / 4 : ℝ) := displacement_time hν s
      calc
        M * ‖s‖ = C * ‖s‖ ^ (3 / 4 : ℝ) := by unfold M; rw [← hr, ← he]; field_simp
        _ ≤ _ := by gcongr; linarith
    calc
      M * ‖s‖ = C * √‖s‖ * ε ^ ν := by unfold M; rw [← hsqrt, ← he]; field_simp
      _ ≤ 2 * C * √‖s‖ * ε := by
        have hh := pow_le_of_le_one hε.le h₁ hν.ne'
        gcongr
        linarith
  · intro z hz
    have hb := ball_subset_buffer hε h₁ hz
    apply (W.differential_bound hM hN (norm_nonneg _) (hm z)
      (hshort.2.trans (by norm_num)) (fun w hw => H.speed w (hb hw))
      (fun w hw v hv => H.difference w (hb hw) v (hb hv))).trans_eq
    have he : (ε ^ ν) ^ 4 = ‖s‖ := time_eq hν s
    have hsqrt : (ε ^ ν) ^ 2 = √‖s‖ := sqrt_time hν s
    unfold N
    rw [← hsqrt, ← he]
    field_simp

section Ordinary

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {h : S.KahlerPotentials} {P : S.Polydisc} {x y : X}
theorem Flows.project (hf : Flows h ξ T x y) : S.π y = S.π x + T • ξ := by
  obtain ⟨ht, Q, γ, hg, rfl, rfl⟩ := hf
  rw [Q.equation _ (ball_subset_closedBall (hg.in_chart (right_mem_Icc.mpr ht))),
    Q.equation _ (ball_subset_closedBall (hg.in_chart (left_mem_Icc.mpr ht)))]
  exact path_project (a := Q.a) (γ := γ) (V := horizontal h Q ξ) ht fun u hu =>
    let he := (hg u hu).self_of_nhds
    ⟨he.2.2, projects h Q ξ he.1 he.2.1⟩

theorem Flows.fibre (hf : Flows h (direction s) ‖s‖ x y) :
    y ∈ S.fibre s ↔ x ∈ S.fibre 0 := by
  change S.π y = s ↔ S.π x = 0
  rw [hf.project, direction_time, add_eq_right]

/-- The ordinary time map realizes the intrinsic projected relation. -/
abbrev Motion (h : S.KahlerPotentials) (P : S.Polydisc) :=
  TimeMap (fun ξ T z w => Flows h ξ T (P.map z) (P.map w))

theorem eventually_motion (h : S.KahlerPotentials) (P : S.Polydisc)
    {ν : ℕ} (hν : 0 < ν) (hp : P.p ≤ ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), Nonempty (Motion h P (radius ν s) s K) := by
  apply eventually_timeMap (ordinary h P) _ hν hp
  intro ξ T γ ht hg
  refine ⟨ht, P, γ, ?_, rfl, rfl⟩
  exact fun u hu => (hg u hu).mono fun _ hv => ⟨hv.1.1, hv.1.2, hv.2⟩

end Ordinary
end SmallEigenvalues.Upper.Flow
