module

public import SmallEigenvalues.Regular.Trial

/-!
# A uniform variational estimate for an indexed family of levels
-/

public section
noncomputable section

open Set Filter Metric
open UniformSkoda.Snc UniformSkoda.TestFunction
open scoped Topology Manifold ContDiff

namespace SmallEigenvalues

open Fibre

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {π : X → ℂ}
    {s : ℂ} {F : Set (Frame X)} {V W : Frame X}

open MeasureTheory Function
open scoped ENNReal

variable {D : Degeneration E X n} {t : ℂ} [T2Space X] [MeasurableSpace X] [BorelSpace X]

namespace MetricFibre

variable (G : MetricFibre D t) {J : Type*}

@[expose] def smooth (v : level D.π t → ℝ) : Prop :=
  let := G.atlas
  Smooth n v

theorem upper [Fintype J] (hn : 0 < n) (v : J → level D.π t → ℝ)
    (hv : ∀ j, G.smooth (v j))
    (hd : Pairwise fun i j => Disjoint (support (v i)) (support (v j)))
    {m C L : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hL : 0 < L)
    (ha : ∀ j, m ≤ G.mass (v j)) (he : ∀ j, G.energy (v j) ≤ C / L)
    {k : ℕ} (hk : k < Fintype.card J) :
    frequency E n D.π D.frames t k ≤ C / m / L := by
  let := G.atlas
  let := G.manifold
  let := G.compact
  let := G.connected
  rw [G.realizes.frequency_eq hn]
  exact Upper.upper_of_disjoint G.g hn (v := v) hv hd hm hC hL ha he hk

end MetricFibre

/-- Uniformity is over every fibre and every index in the prescribed range.
The test functions are chosen only after the parameter and metric. -/
theorem upper_uniform {J A : Type*} [Fintype J] [Nonempty J]
    {l : Filter A} {p : A → ℂ} {L : A → ℝ} (hn : 0 < n) (hL : ∀ᶠ a in l, 0 < L a)
    (v : ∀ a, MetricFibre D (p a) → J → level D.π (p a) → ℝ)
    (hd : ∀ᶠ a in l, ∀ G, Pairwise fun i j =>
      Disjoint (support (v a G i)) (support (v a G j)))
    (hb : ∀ j, ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ᶠ a in l, ∀ G : MetricFibre D (p a),
      G.smooth (v a G j) ∧ m ≤ G.mass (v a G j) ∧ G.energy (v a G j) ≤ C / L a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in l, ∀ _ : MetricFibre D (p a),
      ∀ k, k < Fintype.card J → frequency E n D.π D.frames (p a) k ≤ C / L a := by
  choose m C hm hC h using hb
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image m Finset.univ_nonempty
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image C Finset.univ_nonempty
  refine ⟨C j / m i, div_pos (hC j) (hm i), ?_⟩
  filter_upwards [eventually_all.mpr h, hd, hL] with a ha hd' hL' G k hk
  exact G.upper hn (v a G) (fun q => (ha q G).1) (hd' G) (hm i) (hC j).le hL'
    (fun q => (hi q (Finset.mem_univ _)).trans (ha q G).2.1)
    (fun q => (ha q G).2.2.trans (div_le_div_of_nonneg_right
      (hj q (Finset.mem_univ _)) hL'.le)) hk

end SmallEigenvalues
