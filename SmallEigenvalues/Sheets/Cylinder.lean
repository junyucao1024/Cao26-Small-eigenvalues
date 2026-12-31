module

public import SmallEigenvalues.Sheets.Window

/-!
# Summing the weighted interpolation polynomials on a product neighbourhood

Off the central fibre we allow an ambient neighbourhood in which the
ratio t^m / π stays bounded. Its value on the cyclic cover is one.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues

open Central Fibre SmallEigenvalues.Analytic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ} {x : X}
    {p q : Point E π m} {z : Space n} {t ζ : ℂ}

open Vertical

namespace Axis

variable (C : Axis E X n) {u : Space n → ℂ} {a b : ℂ} {y : Space n × ℂ}

variable {T : Set (Point E π m)}
open scoped Classical

variable {k : ℕ} {r R M : ℝ}

structure Cylinder (π : X → ℂ) (d : ℕ) where
  k : ℕ
  r : ℝ
  M : ℝ
  base : Set (Space n)
  isOpen : IsOpen base
  zero : 0 ∈ base
  pos : 0 < r
  large : 1 ≤ M
  win : ∀ z ∈ base, C.Window π d k r M z

theorem cylinder (hc : 0 ∈ C.chart.source) (hf : AnalyticAt ℂ (π ∘ C.chart) 0)
    (hn : ¬∀ᶠ w in 𝓝 (0 : ℂ), C.cut π d (0, w) = 0) : Nonempty (C.Cylinder π d) := by
  obtain ⟨r, hr, k, M, hm, he⟩ := C.window hc hf hn
  obtain ⟨U, hu, ho, hz⟩ := _root_.eventually_nhds_iff.mp he
  exact ⟨k, r, M, U, ho, hz, hr, hm, hu⟩

@[expose] def ratio (m d : ℕ) (w : (Space n × ℂ) × ℂ) (b : ℂ) :=
  w.2 ^ (m / d) / (w.1.2 - b)

@[expose] def summand (T : Set (Point E π m)) (d : ℕ) (w : (Space n × ℂ) × ℂ) (b : ℂ) :=
  C.weight T d (w.1.1, b) (ratio m d w b)

variable {C} {w : (Space n × ℂ) × ℂ}

namespace Cylinder

variable (P : C.Cylinder π d)

@[expose] def domain := P.base ×ˢ ball (0 : ℂ) P.r

theorem open_domain : IsOpen P.domain := P.isOpen.prod isOpen_ball

theorem origin : 0 ∈ P.domain := ⟨P.zero, mem_ball_self P.pos⟩

theorem source (hy : y ∈ P.domain) : y ∈ C.chart.source :=
  (P.win _ hy.1).source _ (ball_subset_closedBall hy.2)

theorem hol (hy : y ∈ P.domain) : AnalyticAt ℂ (π ∘ C.chart) y :=
  (P.win _ hy.1).hol _ (ball_subset_closedBall hy.2)

@[expose] def sum (T : Set (Point E π m)) (w : (Space n × ℂ) × ℂ) :=
  ∑ b ∈ roots (C.cut π d) P.r w.1.1, C.summand T d w b

@[expose] def region (m : ℕ) :=
  {w : (Space n × ℂ) × ℂ | w.1 ∈ P.domain ∧ π (C.chart w.1) ≠ 0 ∧
    ‖w.2 ^ m / π (C.chart w.1)‖ < 2}

theorem open_region (m : ℕ) : IsOpen (P.region m) := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨hw, hn, hm⟩
  have ht : ContinuousAt (fun q : (Space n × ℂ) × ℂ => π (C.chart q.1)) w :=
    (P.hol hw).continuousAt.comp continuousAt_fst
  exact (continuousAt_fst.eventually (P.open_domain.eventually_mem hw)).and
    ((ht.eventually_ne hn).and (((continuousAt_snd.pow m).div ht hn).norm.eventually_lt_const hm))

theorem cover (hw : w.1 ∈ P.domain) (he : π (C.chart w.1) = w.2 ^ m) (hn : w.2 ≠ 0) :
    w ∈ P.region m := by
  refine ⟨hw, he.symm ▸ pow_ne_zero _ hn, ?_⟩
  rw [he, div_self (pow_ne_zero m hn), norm_one]
  norm_num

theorem control (hd : 0 < d) (hdm : d ∣ m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w ∈ P.region m, ∀ T : Set (Point E π m),
      ∀ b ∈ roots (C.cut π d) P.r w.1.1,
        ‖C.summand T d w b‖ ≤ A * ‖vertical 1 (C.cut π d) (w.1.1, b)‖ ^ 4 := by
  have hm := P.large
  have hpos : 0 ≤ P.M := zero_le_one.trans hm
  obtain ⟨A, ha, hh⟩ := C.weight_bound (π := π) (m := m) d (2 * P.M) (by linarith)
  refine ⟨A, ha, ?_⟩
  rintro w ⟨hw, hn, hc⟩ T b hb
  have h := P.win _ hw.1
  have hu := (h.disc.mem.mp hb).1
  rw [C.cut_one π hd]
  refine hh _ _ _ ((h.cap _ hu).trans (by linarith)) ?_
  intro he
  have hne : w.1.2 ≠ b := by
    intro e
    exact hn (by simpa only [← e] using he.eq)
  have heq : ratio m d w b ^ d =
      (w.2 ^ m / π (C.chart w.1)) * (π (C.chart w.1) / (w.1.2 - b) ^ d) := by
    unfold ratio
    rw [div_pow, ← pow_mul, Nat.div_mul_cancel hdm, ← mul_div_assoc, div_mul_cancel₀ _ hn]
  rcases le_total ‖ratio m d w b‖ 1 with h' | h'
  · exact h'.trans (by linarith)
  apply (le_self_pow₀ h' hd.ne').trans
  rw [← norm_pow, heq, norm_mul]
  exact mul_le_mul hc.le (h.ratio _ hu he _ (ball_subset_closedBall hw.2) hne)
    (norm_nonneg _) (by norm_num)

theorem bounded (hd : 0 < d) (hdm : d ∣ m) :
    ∃ A : ℝ, ∀ w ∈ P.region m, ∀ T : Set (Point E π m), ‖P.sum T w‖ ≤ A := by
  obtain ⟨A, ha, hh⟩ := P.control hd hdm
  refine ⟨P.k * (A * P.M ^ 4), fun w hw T => ?_⟩
  have h := P.win _ hw.1.1
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * P.M ^ 4) ?_).trans ?_)
  · intro b hb
    have hb' := h.cap b (h.disc.mem.mp hb).1
    apply (hh w hw T b hb).trans
    rw [C.cut_one π hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb' _) ha
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.disc.bound) (by positivity)

end Cylinder

end Axis
end SmallEigenvalues
