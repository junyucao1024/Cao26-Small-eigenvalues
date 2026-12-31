module

public import SmallEigenvalues.Upper.Flow.Push
public import UniformSkoda.TestFunction.NeighbourVolume

/-!
# Reversing the flow on a regular patch

A transverse patch of fixed radius lies in the image of the time map.
Indeed the orbit starting on the nearby fibre in direction −s/|s|
stays in the one-branch chart and reaches the central fibre. Reversing
the orbit gives the required forward preimage.
-/

public section
noncomputable section

open Set Filter Metric UniformSkoda UniformSkoda.Snc
open scoped Topology

namespace SmallEigenvalues.Upper.Flow

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MetricSpace X] [ChartedSpace E X] {d : ℕ} {S : Family E X I d}
    {h : S.KahlerPotentials} {ξ s : ℂ} {T : ℝ} {x y : X}

theorem Flows.reverse (hf : Flows h ξ T x y) : Flows h (-ξ) T y x := by
  obtain ⟨ht, P, γ, hg, rfl, rfl⟩ := hf
  let r := fun u : ℝ => T - u
  refine ⟨ht, P, γ ∘ r, ?_, by simp [r], by simp [r]⟩
  intro u hu
  have hr : r u ∈ Icc 0 T := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have hc : Continuous r := by unfold r; fun_prop
  filter_upwards [(hc.tendsto u).eventually (hg _ hr)] with v hv
  refine ⟨hv.1, hv.2.1, ?_⟩
  have hd : HasDerivAt r (-1) v := (hasDerivAt_id' v).const_sub T
  simpa [horizontal, neg_div] using hv.2.2.scomp v hd

theorem Flows.reverse_direction (hf : Flows h (direction (-s)) ‖-s‖ x y) :
    Flows h (direction s) ‖s‖ y x := by
  simpa [direction] using hf.reverse

theorem neg_tendsto : Tendsto (fun s : ℂ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous (fun s : ℂ => -s) := continuous_neg
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact neg_ne_zero.mpr hz

theorem regular_preimage (h : S.KahlerPotentials) (P : S.Polydisc) (hp : P.p = 0)
    {ν : ℕ} (hν : 0 < ν) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ y ∈ P.small ∩ S.fibre s,
      ∃ x ∈ S.fibre 0 ∩ P.closedImage, Flows h (direction s) ‖s‖ x y := by
  obtain ⟨_, _, hc⟩ := eventually_motion h P hν (by omega)
  let : IsEmpty (Fin P.p) := by rw [hp]; infer_instance
  filter_upwards [neg_tendsto.eventually hc] with s hF
  obtain ⟨F⟩ := hF
  rintro _ ⟨⟨z, hv, rfl⟩, hf⟩
  have hz : z ∈ region P.p P.q (radius ν (-s)) := by
    have hn : ‖z‖ < 1/2 := mem_ball_zero_iff.mp hv
    exact ⟨mem_closedBall_zero_iff.mpr (hn.le.trans (by norm_num)), fun j => isEmptyElim j⟩
  have he := (F.sends hz).reverse_direction
  exact ⟨_, ⟨he.fibre.mp hf, mem_image_of_mem _ (ball_subset_closedBall (F.send_mem hz))⟩, he⟩

end SmallEigenvalues.Upper.Flow
