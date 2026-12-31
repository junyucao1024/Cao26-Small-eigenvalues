module

public import SmallEigenvalues.Gap.Small

/-!
# Yoshikawa's gap above the vanishing spectrum

The base change is taken with the product of all original
multiplicities. The cutoff is the number of analytic components
of its normalized central fibre, with frequency indices starting at zero.
Only the compactness argument at zero energy from §§5–6 of
K. Yoshikawa, *Degeneration of algebraic manifolds and the spectrum of
Laplacian*, Nagoya Math. J. 146 (1997), pp. 83–129,
[doi:10.1017/S002776300000622X](https://doi.org/10.1017/S002776300000622X), is needed here.
-/

public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace SmallEigenvalues.Gap

open Fibre

open Central

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] {n m d : ℕ} {π g : X → ℂ}
    {s t ζ : ℂ} {x : X} {z : Space n} (D : Degeneration E X n)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

open SmallEigenvalues.Sobolev

variable [IsManifold 𝓘(ℂ, E) ω X] [SecondCountableTopology X]

open Spectral

attribute [local instance 2000] NormedField.toNormedCommRing
attribute [local instance 2000] chartedSpaceSelf
attribute [-instance] NonUnitalCStarAlgebra.toNormedSpace

local notation "N₀" => count E D.π
local notation "e" => degree E D.π
local notation "λN₀" => fun s => frequency E n D.π D.frames s N₀


private theorem combine (hn : 0 < n) (P : Fin N₀ → Patch D e)
    (t : ℕ → ℂ) (h₀ : Tendsto t atTop (𝓝 0)) (ht : ∀ j, t j ≠ 0)
    (hb : ∀ j, ‖t j ^ e‖ ≤ 1 / 2)
    (hl : ∀ j : ℕ, (λN₀) (t j ^ e) < 1 / (j + 1 : ℝ)) :
    ∃ L : Sequence D e, ∀ᶠ j in atTop, ∀ i, L.mean (P i) j = 0 := by
  obtain ⟨S, hs, hS⟩ := Heat.uniform_square D hn
  have hne (j) : t j ^ e ≠ 0 := pow_ne_zero _ (ht j)
  let G := fun j => Classical.choice (D.metric (hne j) ((hb j).trans_lt (by norm_num)))
  let hnz (j : ℕ) : Nonempty (level D.π (t j ^ e)) := by
    let := (G j).connected
    infer_instance
  have h₁ (j) := (hl j).le.trans
    (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  choose u hu hnorm hen hbound havg using fun j =>
    single D hn P hs (t j) (G j) (hS _ (hne j) (hb j) (G j)) (h₁ j)
  have hpositive (j) : 0 ≤ (G j).energy (u j) := by
    let := (G j).atlas
    let := (G j).manifold
    exact integral_nonneg ((G j).g.gradNormSq_nonneg _)
  have he : Tendsto (fun j => (G j).energy (u j)) atTop (𝓝 0) :=
    squeeze_zero hpositive (fun j => (hen j).trans (hl j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hm := Moser.factor_pos (Sobolev.exponent n) (zero_lt_one.trans_le hs) 1
  let L : Sequence D e := ⟨t, h₀, ht, hb, G, u, hu, hnorm, he, ⟨_, mul_pos (by positivity : (0:ℝ) < N₀ + 1) hm,
    hbound⟩⟩
  refine ⟨L, eventually_all.mpr fun i => ?_⟩
  filter_upwards [h₀.eventually (P i).fits] with j hj
  exact havg j i hj

omit [MeasurableSpace X] [BorelSpace X] in
theorem uniform (hn : 0 < n) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s : ℂ, s ≠ 0 → ‖s‖ ≤ 1 / 2 →
      γ ≤ frequency E n D.π D.frames s (count E D.π) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  by_contra! h
  obtain ⟨t, h₀, ht, hb, hl⟩ := collapsing D hn h
  obtain ⟨P, hP⟩ := testing D hn
  obtain ⟨L, hL⟩ := combine D hn P t h₀ ht hb hl
  exact hP L hL

end SmallEigenvalues.Gap
