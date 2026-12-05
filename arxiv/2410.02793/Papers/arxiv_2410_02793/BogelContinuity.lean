module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Ayoub Bhat, Asif Khan, "Boundary
   Interpolation on Triangles via Neural Network Operators", arXiv:2410.02793,
   https://arxiv.org/abs/2410.02793. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Modulus of Continuity, Bögel Continuity, and Mixed Modulus of Continuity

This module develops, under standard Lean axioms, the bivariate modulus of continuity, Bögel
mixed differences, Bögel continuity (B-continuity), uniform B-continuity and mixed-difference
boundedness on compact rectangles, and the bivariate mixed modulus of continuity used for
error estimates of bivariate product and Generalized Boolean Sum (GBS) neural network operators.

## Main declarations

- `Papers.arxiv_2410_02793.bivariateModulus`: bivariate modulus of continuity
  `ω(f, δ₁, δ₂)` on a subset `X ⊆ ℝ × ℝ`, together with upper-boundedness on compact sets,
  pointwise difference bounds, shift equivalence, monotonicity, and convergence to `0` as
  `(δ₁, δ₂) → (0, 0)`.
- `Papers.arxiv_2410_02793.mixedDiff`: Bögel mixed difference
  `Λ_{(s, t)} f (x, y) = f (x, y) - f (s, y) - f (x, t) + f (s, t)` and the four-point
  base-change identity `mixedDiff_eq_four_point`.
- `Papers.arxiv_2410_02793.IsBogelContinuousOn`: Bögel continuity on `X ⊆ ℝ × ℝ`, verified
  for continuous functions on product domains (`ContinuousOn.isBogelContinuousOn_prod`,
  `ContinuousOn.isBogelContinuousOn_rect`), globally continuous functions
  (`Continuous.isBogelContinuousOn`), and arbitrary additive-separable functions
  (`isBogelContinuousOn_add_sep`), with a discontinuous B-continuous witness
  (`exists_bogelContinuousOn_not_continuousOn`).
- `Papers.arxiv_2410_02793.uniform_mixedDiff_of_isBogelContinuousOn_rect` and
  `Papers.arxiv_2410_02793.bddAbove_mixedDiff_of_isBogelContinuousOn_rect`: Bögel's uniform
  B-continuity theorem and global boundedness of mixed differences on compact rectangles
  `Icc a₁ b₁ ×ˢ Icc a₂ b₂`.
- `Papers.arxiv_2410_02793.mixedModulus` and `Papers.arxiv_2410_02793.mixedModulusDiag`:
  mixed modulus of continuity `ω_mixed(f, δ₁, δ₂)` (requiring all four evaluation corners to
  lie in `X`) and its diagonal specialization `ω_mixed(f, δ)`, together with rectangular
  simplification (`mixedModulus_rect_eq`), shift equivalence (`mixedModulus_eq_shift`),
  boundedness, pointwise mixed-difference bounds, vanishing on additive-separable functions,
  and convergence to `0` on compact rectangles (`tendsto_mixedModulus_rect_zero`).

## Source correspondence

- `Triangle_arXiv_1.tex`, Section 4, Definition 4, Eq. (4.2) (lines 355–360):
  `bivariateModulus`, `bivariateModulus_eq_shift`, `bddAbove_bivariateModulus_set`,
  `abs_sub_le_bivariateModulus`, `bivariateModulus_mono`, `tendsto_bivariateModulus_zero`.
- `Triangle_arXiv_1.tex`, Section 5, Definition 5 (lines 390–397):
  `mixedDiff`, `IsBogelContinuousOn`, `ContinuousOn.isBogelContinuousOn_rect`,
  `isBogelContinuousOn_add_sep`, `uniform_mixedDiff_of_isBogelContinuousOn_rect`,
  `bddAbove_mixedDiff_of_isBogelContinuousOn_rect`.
- `Triangle_arXiv_1.tex`, Section 5, Definition 6, Eq. (5.1) (lines 430–435):
  `mixedModulus`, `mixedModulusDiag`, `mixedModulus_rect_eq`, `mixedModulus_eq_shift`,
  `bddAbove_mixedModulus_set_rect`, `abs_mixed_le_mixedModulus_rect`,
  `tendsto_mixedModulus_rect_zero`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2410_02793

/-! ### Bivariate modulus of continuity -/

/-- The bivariate modulus of continuity of `f : ℝ × ℝ → ℝ` on `X ⊆ ℝ × ℝ` at scales `δ₁, δ₂`,
defined as the supremum of `|f q - f p|` over pairs `p, q ∈ X` satisfying `|q.1 - p.1| ≤ δ₁`
and `|q.2 - p.2| ≤ δ₂`. -/
noncomputable def bivariateModulus (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p ∈ X, ∃ q ∈ X, |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧ r = |f q - f p|}

/-- Definitional unfolding of `bivariateModulus`. -/
theorem bivariateModulus_def (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    bivariateModulus X f δ₁ δ₂ =
      sSup {r : ℝ | ∃ p ∈ X, ∃ q ∈ X,
        |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧ r = |f q - f p|} := by
  rfl

/-- For a continuous function on a compact set `X ⊆ ℝ × ℝ`, the set of pairwise differences
defining `bivariateModulus` is bounded above. -/
theorem bddAbove_bivariateModulus_set {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hX : IsCompact X) (hf : ContinuousOn f X) (δ₁ δ₂ : ℝ) :
    BddAbove {r : ℝ | ∃ p ∈ X, ∃ q ∈ X,
      |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧ r = |f q - f p|} := by
  have habs : ContinuousOn (fun p ↦ |f p|) X := continuous_abs.comp_continuousOn hf
  obtain ⟨M, hM⟩ := (hX.image_of_continuousOn habs).bddAbove
  refine ⟨M + M, ?_⟩
  rintro r ⟨p, hp, q, hq, -, -, rfl⟩
  have hpM : |f p| ≤ M := hM ⟨p, hp, rfl⟩
  have hqM : |f q| ≤ M := hM ⟨q, hq, rfl⟩
  calc
    |f q - f p| ≤ |f q| + |f p| := abs_sub_le (f q) 0 (f p) |>.trans (by simp)
    _ ≤ M + M := add_le_add hqM hpM

/-- The bivariate modulus of continuity is always nonnegative. -/
theorem bivariateModulus_nonneg (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    0 ≤ bivariateModulus X f δ₁ δ₂ := by
  apply Real.sSup_nonneg
  rintro r ⟨_, -, _, -, -, -, rfl⟩
  exact abs_nonneg _

/-- Pointwise upper bound `|f q - f p| ≤ bivariateModulus X f δ₁ δ₂` for a continuous function
on a compact domain `X`. -/
theorem abs_sub_le_bivariateModulus {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}
    {δ₁ δ₂ : ℝ} (hX : IsCompact X) (hf : ContinuousOn f X) (hp : p ∈ X) (hq : q ∈ X)
    (h₁ : |q.1 - p.1| ≤ δ₁) (h₂ : |q.2 - p.2| ≤ δ₂) :
    |f q - f p| ≤ bivariateModulus X f δ₁ δ₂ :=
  le_csSup (bddAbove_bivariateModulus_set hX hf δ₁ δ₂) ⟨p, hp, q, hq, h₁, h₂, rfl⟩

/-- Symmetric pointwise upper bound `|f p - f q| ≤ bivariateModulus X f δ₁ δ₂` for a continuous
function on a compact domain `X`. -/
theorem abs_sub_le_bivariateModulus_symm {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}
    {δ₁ δ₂ : ℝ} (hX : IsCompact X) (hf : ContinuousOn f X) (hp : p ∈ X) (hq : q ∈ X)
    (h₁ : |q.1 - p.1| ≤ δ₁) (h₂ : |q.2 - p.2| ≤ δ₂) :
    |f p - f q| ≤ bivariateModulus X f δ₁ δ₂ := by
  rw [abs_sub_comm]
  exact abs_sub_le_bivariateModulus hX hf hp hq h₁ h₂

/-- A function constant on `X` has vanishing bivariate modulus of continuity on `X`. -/
theorem bivariateModulus_eq_zero_of_const {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (c : ℝ)
    (hf : ∀ p ∈ X, f p = c) (δ₁ δ₂ : ℝ) :
    bivariateModulus X f δ₁ δ₂ = 0 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ le_rfl
    rintro r ⟨p, hp, q, hq, -, -, rfl⟩
    simp [hf p hp, hf q hq]
  · exact bivariateModulus_nonneg X f δ₁ δ₂

/-- A function identically zero on `X` has vanishing bivariate modulus of continuity on `X`. -/
theorem bivariateModulus_eq_zero_of_eq_on_zero {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ∀ p ∈ X, f p = 0) (δ₁ δ₂ : ℝ) :
    bivariateModulus X f δ₁ δ₂ = 0 :=
  bivariateModulus_eq_zero_of_const 0 hf δ₁ δ₂

/-- Constant functions have zero bivariate modulus of continuity. -/
@[simp]
theorem bivariateModulus_const (X : Set (ℝ × ℝ)) (c δ₁ δ₂ : ℝ) :
    bivariateModulus X (fun _ ↦ c) δ₁ δ₂ = 0 :=
  bivariateModulus_eq_zero_of_const c (fun _ _ ↦ rfl) δ₁ δ₂

/-- At zero step sizes `(0, 0)`, the bivariate modulus of continuity vanishes. -/
@[simp, grind =]
theorem bivariateModulus_zero_zero (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    bivariateModulus X f 0 0 = 0 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ le_rfl
    rintro r ⟨p, -, q, -, h₁, h₂, rfl⟩
    have hq₁ : q.1 = p.1 := by linarith [abs_nonneg (q.1 - p.1), abs_le.mp h₁]
    have hq₂ : q.2 = p.2 := by linarith [abs_nonneg (q.2 - p.2), abs_le.mp h₂]
    have hqp : q = p := Prod.ext hq₁ hq₂
    simp [hqp]
  · exact bivariateModulus_nonneg X f 0 0

/-- Shift characterization of `bivariateModulus` in terms of increments `(h, k)` with
`|h| ≤ δ₁` and `|k| ≤ δ₂`. -/
theorem bivariateModulus_eq_shift (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    bivariateModulus X f δ₁ δ₂ =
      sSup {r : ℝ | ∃ p ∈ X, ∃ h k : ℝ,
        (p.1 + h, p.2 + k) ∈ X ∧ |h| ≤ δ₁ ∧ |k| ≤ δ₂ ∧
          r = |f (p.1 + h, p.2 + k) - f p|} := by
  rw [bivariateModulus_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, q, hq, h₁, h₂, rfl⟩
    have hqp : (p.1 + (q.1 - p.1), p.2 + (q.2 - p.2)) = q := by
      ext <;> ring
    exact ⟨p, hp, q.1 - p.1, q.2 - p.2, hqp.symm ▸ hq, h₁, h₂, by rw [hqp]⟩
  · rintro ⟨p, hp, h, k, hq, h₁, h₂, rfl⟩
    refine ⟨p, hp, (p.1 + h, p.2 + k), hq, ?_, ?_, rfl⟩
    · simpa using h₁
    · simpa using h₂

/-- Monotonicity of `bivariateModulus` in both step-size arguments on compact domains. -/
theorem bivariateModulus_mono {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hX : IsCompact X) (hf : ContinuousOn f X) (h₁ : δ₁ ≤ δ₁') (h₂ : δ₂ ≤ δ₂') :
    bivariateModulus X f δ₁ δ₂ ≤ bivariateModulus X f δ₁' δ₂' := by
  refine Real.sSup_le ?_ (bivariateModulus_nonneg X f δ₁' δ₂')
  rintro r ⟨p, hp, q, hq, hpq₁, hpq₂, rfl⟩
  exact abs_sub_le_bivariateModulus hX hf hp hq (hpq₁.trans h₁) (hpq₂.trans h₂)

/-- For a continuous function on a compact set `X ⊆ ℝ × ℝ`, `bivariateModulus X f (d₁ n) (d₂ n)`
converges to `0` whenever `d₁ n → 0` and `d₂ n → 0`. -/
theorem tendsto_bivariateModulus_zero {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hX : IsCompact X) (hf : ContinuousOn f X) {d₁ d₂ : ℕ → ℝ}
    (hd₁ : Tendsto d₁ atTop (𝓝 0)) (hd₂ : Tendsto d₂ atTop (𝓝 0)) :
    Tendsto (fun n ↦ bivariateModulus X f (d₁ n) (d₂ n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := Metric.uniformContinuousOn_iff.mp
    (hX.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδ_bound⟩ := huc
  have ev₁ : ∀ᶠ n in atTop, d₁ n < δ / 2 := hd₁.eventually (Iio_mem_nhds (half_pos hδ))
  have ev₂ : ∀ᶠ n in atTop, d₂ n < δ / 2 := hd₂.eventually (Iio_mem_nhds (half_pos hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ev₁.and ev₂)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn₁, hn₂⟩ := hN n hn
  have hle : bivariateModulus X f (d₁ n) (d₂ n) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro r ⟨p, hp, q, hq, hpq₁, hpq₂, rfl⟩
    have hdist : dist q p < δ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq]
        linarith
      · rw [Real.dist_eq]
        linarith
    have hfq : dist (f q) (f p) < ε / 2 := hδ_bound q hq p hp hdist
    rw [Real.dist_eq] at hfq
    exact hfq.le
  have hnn : 0 ≤ bivariateModulus X f (d₁ n) (d₂ n) :=
    bivariateModulus_nonneg X f (d₁ n) (d₂ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-! ### Bögel mixed difference and Bögel continuity -/

/-- The Bögel mixed difference `Λ_{(s, t)} f (x, y) = f (x, y) - f (s, y) - f (x, t) + f (s, t)`
of a bivariate function `f : ℝ × ℝ → ℝ` at base point `st` and evaluation point `xy`. -/
def mixedDiff (f : ℝ × ℝ → ℝ) (st xy : ℝ × ℝ) : ℝ :=
  f xy - f (st.1, xy.2) - f (xy.1, st.2) + f st

/-- Definitional unfolding of `mixedDiff`. -/
theorem mixedDiff_def (f : ℝ × ℝ → ℝ) (st xy : ℝ × ℝ) :
    mixedDiff f st xy = f xy - f (st.1, xy.2) - f (xy.1, st.2) + f st := by
  rfl

/-- `mixedDiff` vanishes when base point and evaluation point coincide. -/
@[simp, grind =]
theorem mixedDiff_self (f : ℝ × ℝ → ℝ) (st : ℝ × ℝ) :
    mixedDiff f st st = 0 := by
  simp only [mixedDiff, Prod.mk.eta]
  ring

/-- `mixedDiff` vanishes whenever the first coordinates coincide. -/
@[simp, grind =]
theorem mixedDiff_self_fst (f : ℝ × ℝ → ℝ) (x t y : ℝ) :
    mixedDiff f (x, t) (x, y) = 0 := by
  simp only [mixedDiff]
  ring

/-- `mixedDiff` vanishes whenever the second coordinates coincide. -/
@[simp, grind =]
theorem mixedDiff_self_snd (f : ℝ × ℝ → ℝ) (s x y : ℝ) :
    mixedDiff f (s, y) (x, y) = 0 := by
  simp only [mixedDiff]
  ring

/-- Convenience specialization of `mixedDiff_self_fst` with second coordinate `p.2`. -/
@[grind =]
theorem mixedDiff_self_left (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (x y : ℝ) :
    mixedDiff f (x, p.2) (x, y) = 0 :=
  mixedDiff_self_fst f x p.2 y

/-- If `st.1 = xy.1`, then `mixedDiff f st xy = 0`. -/
theorem mixedDiff_eq_zero_of_fst_eq (f : ℝ × ℝ → ℝ) {st xy : ℝ × ℝ} (h : st.1 = xy.1) :
    mixedDiff f st xy = 0 := by
  rcases st with ⟨s, t⟩
  rcases xy with ⟨x, y⟩
  simp only at h
  subst h
  exact mixedDiff_self_fst f s t y

/-- If `st.2 = xy.2`, then `mixedDiff f st xy = 0`. -/
theorem mixedDiff_eq_zero_of_snd_eq (f : ℝ × ℝ → ℝ) {st xy : ℝ × ℝ} (h : st.2 = xy.2) :
    mixedDiff f st xy = 0 := by
  rcases st with ⟨s, t⟩
  rcases xy with ⟨x, y⟩
  simp only at h
  subst h
  exact mixedDiff_self_snd f s x t

/-- Symmetry of the Bögel mixed difference in its two point arguments. -/
theorem mixedDiff_symm (f : ℝ × ℝ → ℝ) (st xy : ℝ × ℝ) :
    mixedDiff f st xy = mixedDiff f xy st := by
  simp only [mixedDiff]
  ring

/-- Relation between the off-diagonal minus on-diagonal combination in GBS operators and
`mixedDiff`. -/
theorem mixedDiff_swap_diag (f : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) :
    f (p.1, q.2) + f (q.1, p.2) - f q - f p = -mixedDiff f p q := by
  simp only [mixedDiff]
  ring

/-- Absolute-value identity equating the GBS corner combination with `|mixedDiff f p q|`. -/
theorem abs_mixedDiff_swap_diag (f : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) :
    |f (p.1, q.2) + f (q.1, p.2) - f q - f p| = |mixedDiff f p q| := by
  rw [mixedDiff_swap_diag, abs_neg]

/-- Linearity of `mixedDiff` with respect to pointwise addition of functions. -/
theorem mixedDiff_add (f g : ℝ × ℝ → ℝ) (st xy : ℝ × ℝ) :
    mixedDiff (fun p ↦ f p + g p) st xy = mixedDiff f st xy + mixedDiff g st xy := by
  simp only [mixedDiff]
  ring

/-- Linearity of `mixedDiff` with respect to pointwise subtraction of functions. -/
theorem mixedDiff_sub (f g : ℝ × ℝ → ℝ) (st xy : ℝ × ℝ) :
    mixedDiff (fun p ↦ f p - g p) st xy = mixedDiff f st xy - mixedDiff g st xy := by
  simp only [mixedDiff]
  ring

/-- Linearity of `mixedDiff` with respect to scalar multiplication. -/
theorem mixedDiff_const_smul (c : ℝ) (f : ℝ × ℝ → ℝ) (st xy : ℝ × ℝ) :
    mixedDiff (fun p ↦ c * f p) st xy = c * mixedDiff f st xy := by
  simp only [mixedDiff]
  ring

/-- Four-point base-change identity expressing `mixedDiff f p q` in terms of mixed differences
anchored at an arbitrary base point `s₀`. -/
theorem mixedDiff_eq_four_point (f : ℝ × ℝ → ℝ) (s₀ p q : ℝ × ℝ) :
    mixedDiff f p q =
      mixedDiff f s₀ q - mixedDiff f s₀ (p.1, q.2) - mixedDiff f s₀ (q.1, p.2) +
        mixedDiff f s₀ p := by
  simp only [mixedDiff]
  ring

/-- Any additive-separable function `p ↦ g p.1 + h p.2` has identically zero mixed difference. -/
@[simp]
theorem mixedDiff_add_sep (g h : ℝ → ℝ) (st xy : ℝ × ℝ) :
    mixedDiff (fun p : ℝ × ℝ ↦ g p.1 + h p.2) st xy = 0 := by
  simp only [mixedDiff]
  ring

/-- A function `f : ℝ × ℝ → ℝ` is Bögel continuous (B-continuous) on `X ⊆ ℝ × ℝ` if at every
point `st ∈ X`, `xy ↦ mixedDiff f st xy` tends to `0` along `𝓝[X] st`. -/
def IsBogelContinuousOn (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ st ∈ X, Tendsto (fun xy ↦ mixedDiff f st xy) (𝓝[X] st) (𝓝 0)

/-- Definitional unfolding of `IsBogelContinuousOn`. -/
theorem isBogelContinuousOn_def (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    IsBogelContinuousOn X f =
      ∀ st ∈ X, Tendsto (fun xy ↦ mixedDiff f st xy) (𝓝[X] st) (𝓝 0) := by
  rfl

/-- Characterization of `IsBogelContinuousOn` in terms of `Tendsto` within `X`. -/
@[simp, grind =]
theorem isBogelContinuousOn_iff {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} :
    IsBogelContinuousOn X f ↔
      ∀ st ∈ X, Tendsto (fun xy ↦ mixedDiff f st xy) (𝓝[X] st) (𝓝 0) := by
  rfl

/-- Every globally continuous function `f : ℝ × ℝ → ℝ` is Bögel continuous on any subset `X`. -/
theorem Continuous.isBogelContinuousOn {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {X : Set (ℝ × ℝ)} : IsBogelContinuousOn X f := by
  intro st _
  have hcont : Continuous (fun xy ↦ mixedDiff f st xy) := by
    unfold mixedDiff
    fun_prop
  have hlim : Tendsto (fun xy ↦ mixedDiff f st xy) (𝓝 st) (𝓝 0) := by
    simpa using hcont.tendsto st
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Every function continuous on a Cartesian product `S₁ ×ˢ S₂` is Bögel continuous on
`S₁ ×ˢ S₂`. -/
theorem ContinuousOn.isBogelContinuousOn_prod {S₁ S₂ : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (S₁ ×ˢ S₂)) :
    IsBogelContinuousOn (S₁ ×ˢ S₂) f := by
  intro st hst
  have h1 : Tendsto f (𝓝[S₁ ×ˢ S₂] st) (𝓝 (f st)) := (hf st hst).tendsto
  have hproj₁ : Tendsto (fun xy : ℝ × ℝ ↦ (st.1, xy.2)) (𝓝[S₁ ×ˢ S₂] st) (𝓝[S₁ ×ˢ S₂] st) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun xy hxy ↦ ⟨hst.1, hxy.2⟩⟩
    have hcont : Continuous (fun xy : ℝ × ℝ ↦ (st.1, xy.2)) :=
      continuous_const.prodMk continuous_snd
    simpa only [Prod.mk.eta] using (hcont.tendsto st).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun xy : ℝ × ℝ ↦ f (st.1, xy.2)) (𝓝[S₁ ×ˢ S₂] st) (𝓝 (f st)) :=
    h1.comp hproj₁
  have hproj₂ : Tendsto (fun xy : ℝ × ℝ ↦ (xy.1, st.2)) (𝓝[S₁ ×ˢ S₂] st) (𝓝[S₁ ×ˢ S₂] st) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun xy hxy ↦ ⟨hxy.1, hst.2⟩⟩
    have hcont : Continuous (fun xy : ℝ × ℝ ↦ (xy.1, st.2)) :=
      continuous_fst.prodMk continuous_const
    simpa only [Prod.mk.eta] using (hcont.tendsto st).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun xy : ℝ × ℝ ↦ f (xy.1, st.2)) (𝓝[S₁ ×ˢ S₂] st) (𝓝 (f st)) :=
    h1.comp hproj₂
  have h4 : Tendsto (fun _ : ℝ × ℝ ↦ f st) (𝓝[S₁ ×ˢ S₂] st) (𝓝 (f st)) :=
    tendsto_const_nhds
  simpa [mixedDiff] using ((h1.sub h2).sub h3).add h4

/-- Every function continuous on a closed rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂` is Bögel
continuous on `Icc a₁ b₁ ×ˢ Icc a₂ b₂`. -/
theorem ContinuousOn.isBogelContinuousOn_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f :=
  ContinuousOn.isBogelContinuousOn_prod hf

/-- Bögel continuity is preserved under pointwise addition. -/
theorem IsBogelContinuousOn.add {X : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn X f) (hg : IsBogelContinuousOn X g) :
    IsBogelContinuousOn X (fun p ↦ f p + g p) := by
  intro st hst
  simpa [mixedDiff_add] using (hf st hst).add (hg st hst)

/-- Bögel continuity is preserved under pointwise subtraction. -/
theorem IsBogelContinuousOn.sub {X : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn X f) (hg : IsBogelContinuousOn X g) :
    IsBogelContinuousOn X (fun p ↦ f p - g p) := by
  intro st hst
  simpa [mixedDiff_sub] using (hf st hst).sub (hg st hst)

/-- Bögel continuity is preserved under scalar multiplication. -/
theorem IsBogelContinuousOn.const_smul {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (c : ℝ) (hf : IsBogelContinuousOn X f) :
    IsBogelContinuousOn X (fun p ↦ c * f p) := by
  intro st hst
  simpa [mixedDiff_const_smul] using (hf st hst).const_mul c

/-- Any additive-separable function `p ↦ g p.1 + h p.2` (with arbitrary univariate `g, h`,
not necessarily continuous or bounded) is Bögel continuous on every subset `X ⊆ ℝ × ℝ`. -/
theorem isBogelContinuousOn_add_sep (X : Set (ℝ × ℝ)) (g h : ℝ → ℝ) :
    IsBogelContinuousOn X (fun p ↦ g p.1 + h p.2) := by
  intro st _
  simp [tendsto_const_nhds]

/-- There exists a Bögel continuous function on `[-1, 1] × [-1, 1]` that is not continuous on
`[-1, 1] × [-1, 1]`, demonstrating that Bögel continuity is strictly weaker than ordinary
continuity. -/
theorem exists_bogelContinuousOn_not_continuousOn :
    ∃ f : ℝ × ℝ → ℝ,
      IsBogelContinuousOn (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) f ∧
        ¬ ContinuousOn f (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  let R : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let f : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ 0 then 0 else 1
  refine ⟨f, ?_, ?_⟩
  · have hf_sep : f = fun p : ℝ × ℝ ↦ (if p.1 ≤ 0 then (0 : ℝ) else 1) + (0 : ℝ) := by
      ext p
      simp [f]
    rw [hf_sep]
    exact isBogelContinuousOn_add_sep R (fun x ↦ if x ≤ 0 then 0 else 1) (fun _ ↦ 0)
  · intro hc
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ R := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    let u : ℕ → ℝ × ℝ := fun n ↦ (1 / ((n : ℝ) + 1), 0)
    have hu_mem : ∀ n : ℕ, u n ∈ R := by
      intro n
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hpos]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨⟨by linarith [div_nonneg zero_le_one hpos.le], hle1⟩, ⟨by norm_num, by norm_num⟩⟩
    have hu_tendsto : Tendsto u atTop (𝓝[R] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_mem⟩
      have hx : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact hx.prodMk_nhds tendsto_const_nhds
    have hfu_lim : Tendsto (f ∘ u) atTop (𝓝 (f (0, 0))) :=
      (hc (0, 0) h00).tendsto.comp hu_tendsto
    have hfu_eq : f ∘ u = fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      change (if 1 / ((n : ℝ) + 1) ≤ 0 then (0 : ℝ) else 1) = 1
      split_ifs with hle
      · have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · rfl
    have hf00 : f (0, 0) = 0 := by simp [f]
    rw [hfu_eq, hf00] at hfu_lim
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hfu_lim
    norm_num at h10

/-! ### Uniform Bögel continuity and boundedness of mixed differences on compact rectangles -/

private theorem abs_four_term_le (a b c d : ℝ) :
    |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  calc
    |a - b - c + d| = |(a - b) + (-c + d)| := by ring_nf
    _ ≤ |a - b| + |-c + d| := abs_add_le _ _
    _ ≤ (|a| + |b|) + (|-c| + |d|) := add_le_add (abs_sub a b) (abs_add_le (-c) d)
    _ = |a| + |b| + |c| + |d| := by rw [abs_neg]; ring

/-- **Uniform Bögel continuity on compact rectangles**: if `f` is Bögel continuous on
`Icc a₁ b₁ ×ˢ Icc a₂ b₂`, then for every `ε > 0` there exists `δ > 0` such that
`|mixedDiff f p q| < ε` for all `p, q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂` with `|q.1 - p.1| ≤ δ` and
`|q.2 - p.2| ≤ δ`. -/
theorem uniform_mixedDiff_of_isBogelContinuousOn_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      |q.1 - p.1| ≤ δ → |q.2 - p.2| ≤ δ → |mixedDiff f p q| < ε := by
  classical
  let R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have hloc : ∀ s₀ : ℝ × ℝ, ∃ r > 0,
      s₀ ∈ R → ∀ u ∈ R, dist u s₀ < r → |mixedDiff f s₀ u| < ε / 4 := by
    intro s₀
    by_cases hs₀ : s₀ ∈ R
    · obtain ⟨r, hr_pos, hr_bd⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (hf s₀ hs₀) (ε / 4) (by positivity)
      refine ⟨r, hr_pos, fun _ u hu hdist ↦ ?_⟩
      simpa [Real.dist_eq] using hr_bd hu hdist
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hs₀⟩
  choose r hr_pos hr_bd using hloc
  have hR_compact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨t, ht_sub, hR_cov⟩ := hR_compact.elim_nhds_subcover
    (fun s₀ ↦ Metric.ball s₀ (r s₀ / 2))
    (fun s₀ _ ↦ Metric.ball_mem_nhds s₀ (half_pos (hr_pos s₀)))
  by_cases ht_ne : t.Nonempty
  · let δ : ℝ := t.inf' ht_ne r / 4
    have hinf_pos : 0 < t.inf' ht_ne r := (Finset.lt_inf'_iff ht_ne).mpr (fun s₀ _ ↦ hr_pos s₀)
    refine ⟨δ, by positivity, fun p hp q hq h₁ h₂ ↦ ?_⟩
    have hp_cov := hR_cov hp
    rw [mem_iUnion₂] at hp_cov
    obtain ⟨s₀, hs₀t, hp_ball⟩ := hp_cov
    have hs₀R : s₀ ∈ R := ht_sub s₀ hs₀t
    have hδ_lt : δ < r s₀ / 2 := by
      have hle : t.inf' ht_ne r ≤ r s₀ := Finset.inf'_le r hs₀t
      have hrs₀ : 0 < r s₀ := hr_pos s₀
      dsimp [δ]
      linarith
    have hp_dist2 : dist p s₀ < r s₀ / 2 := Metric.mem_ball.mp hp_ball
    have hp_dist : dist p s₀ < r s₀ := by linarith [hr_pos s₀]
    have hqp_dist : dist q p ≤ δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le h₁ h₂
    have hq_dist : dist q s₀ < r s₀ := by
      calc
        dist q s₀ ≤ dist q p + dist p s₀ := dist_triangle q p s₀
        _ < r s₀ / 2 + r s₀ / 2 := add_lt_add_of_le_of_lt (hqp_dist.trans hδ_lt.le) hp_dist2
        _ = r s₀ := add_halves (r s₀)
    have hpq_mem : (p.1, q.2) ∈ R := ⟨hp.1, hq.2⟩
    have hqp_mem : (q.1, p.2) ∈ R := ⟨hq.1, hp.2⟩
    have hpq_dist : dist (p.1, q.2) s₀ < r s₀ := by
      rw [Prod.dist_eq]
      exact max_lt ((le_max_left _ _).trans_lt hp_dist) ((le_max_right _ _).trans_lt hq_dist)
    have hqp_dist' : dist (q.1, p.2) s₀ < r s₀ := by
      rw [Prod.dist_eq]
      exact max_lt ((le_max_left _ _).trans_lt hq_dist) ((le_max_right _ _).trans_lt hp_dist)
    have hb₁ : |mixedDiff f s₀ q| < ε / 4 := hr_bd s₀ hs₀R q hq hq_dist
    have hb₂ : |mixedDiff f s₀ (p.1, q.2)| < ε / 4 := hr_bd s₀ hs₀R (p.1, q.2) hpq_mem hpq_dist
    have hb₃ : |mixedDiff f s₀ (q.1, p.2)| < ε / 4 := hr_bd s₀ hs₀R (q.1, p.2) hqp_mem hqp_dist'
    have hb₄ : |mixedDiff f s₀ p| < ε / 4 := hr_bd s₀ hs₀R p hp hp_dist
    rw [mixedDiff_eq_four_point f s₀ p q]
    have hsum := abs_four_term_le
      (mixedDiff f s₀ q) (mixedDiff f s₀ (p.1, q.2))
      (mixedDiff f s₀ (q.1, p.2)) (mixedDiff f s₀ p)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at ht_ne
    refine ⟨1, zero_lt_one, fun p hp ↦ ?_⟩
    have hp_cov := hR_cov hp
    simp [ht_ne] at hp_cov

/-- Two-dimensional telescoping identity decomposing a rectangular mixed difference into the sum
of cell mixed differences over an `N × M` grid. -/
private theorem mixedDiff_sum_grid (f : ℝ × ℝ → ℝ) (x y : ℕ → ℝ) (N M : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
      mixedDiff f (x i, y j) (x (i + 1), y (j + 1))) =
        mixedDiff f (x 0, y 0) (x N, y M) := by
  have hinner : ∀ i : ℕ,
      (∑ j ∈ Finset.range M, mixedDiff f (x i, y j) (x (i + 1), y (j + 1))) =
        (f (x (i + 1), y M) - f (x (i + 1), y 0)) - (f (x i, y M) - f (x i, y 0)) := by
    intro i
    have hcell : ∀ j : ℕ,
        mixedDiff f (x i, y j) (x (i + 1), y (j + 1)) =
          (f (x (i + 1), y (j + 1)) - f (x i, y (j + 1))) -
            (f (x (i + 1), y j) - f (x i, y j)) := by
      intro j
      simp only [mixedDiff]
      ring
    simp_rw [hcell]
    rw [Finset.sum_range_sub (fun j ↦ f (x (i + 1), y j) - f (x i, y j)) M]
    ring
  simp_rw [hinner]
  rw [Finset.sum_range_sub (fun i ↦ f (x i, y M) - f (x i, y 0)) N]
  simp only [mixedDiff]
  ring

private theorem interp_mem_Icc {a b u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    {i N : ℕ} (hi : i ≤ N) (hN : 0 < (N : ℝ)) :
    u + ((i : ℝ) / (N : ℝ)) * (v - u) ∈ Icc a b := by
  let t : ℝ := (i : ℝ) / (N : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg i) hN.le
  have ht1 : t ≤ 1 := (div_le_one hN).mpr (Nat.cast_le.mpr hi)
  have hconv : u + t * (v - u) = (1 - t) * u + t * v := by ring
  rw [hconv]
  exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩

/-- **Boundedness of mixed differences on compact rectangles**: if `f` is Bögel continuous on
`Icc a₁ b₁ ×ˢ Icc a₂ b₂`, then `{|mixedDiff f p q| : p, q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂}` is
bounded above (even though `f` itself need not be bounded). -/
theorem bddAbove_mixedDiff_of_isBogelContinuousOn_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f) :
    BddAbove {r : ℝ | ∃ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∃ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      r = |mixedDiff f p q|} := by
  let R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  obtain ⟨δ, hδ, hδ_bd⟩ := uniform_mixedDiff_of_isBogelContinuousOn_rect hf zero_lt_one
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (max (b₁ - a₁) (b₂ - a₂) / δ) 1)
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
  have hN_pos : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hmax_lt : max (b₁ - a₁) (b₂ - a₂) / δ < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
  have hmax_le : max (b₁ - a₁) (b₂ - a₂) ≤ δ * (N : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hmax_lt
    linarith
  refine ⟨(N : ℝ) * (N : ℝ), ?_⟩
  rintro r ⟨p, hp, q, hq, rfl⟩
  let x : ℕ → ℝ := fun i ↦ p.1 + ((i : ℝ) / (N : ℝ)) * (q.1 - p.1)
  let y : ℕ → ℝ := fun j ↦ p.2 + ((j : ℝ) / (N : ℝ)) * (q.2 - p.2)
  have hx0 : x 0 = p.1 := by simp [x]
  have hy0 : y 0 = p.2 := by simp [y]
  have hxN : x N = q.1 := by
    simp only [x, div_self hN_ne]
    ring
  have hyN : y N = q.2 := by
    simp only [y, div_self hN_ne]
    ring
  have hp_eq : (x 0, y 0) = p := Prod.ext hx0 hy0
  have hq_eq : (x N, y N) = q := Prod.ext hxN hyN
  rw [← hp_eq, ← hq_eq, ← mixedDiff_sum_grid f x y N N]
  have hcell_le : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      |mixedDiff f (x i, y j) (x (i + 1), y (j + 1))| ≤ 1 := by
    intro i hi j hj
    have hi_lt : i < N := Finset.mem_range.mp hi
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hmem₁ : (x i, y j) ∈ R :=
      ⟨interp_mem_Icc hp.1 hq.1 hi_lt.le hN_pos, interp_mem_Icc hp.2 hq.2 hj_lt.le hN_pos⟩
    have hmem₂ : (x (i + 1), y (j + 1)) ∈ R :=
      ⟨interp_mem_Icc hp.1 hq.1 hi_lt hN_pos, interp_mem_Icc hp.2 hq.2 hj_lt hN_pos⟩
    have hx_step : |x (i + 1) - x i| ≤ δ := by
      have hdiff : x (i + 1) - x i = (q.1 - p.1) / (N : ℝ) := by
        simp only [x]
        push_cast
        ring
      rw [hdiff, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
      have hqp₁ : |q.1 - p.1| ≤ b₁ - a₁ :=
        abs_sub_le_iff.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
      exact hqp₁.trans ((le_max_left _ _).trans hmax_le)
    have hy_step : |y (j + 1) - y j| ≤ δ := by
      have hdiff : y (j + 1) - y j = (q.2 - p.2) / (N : ℝ) := by
        simp only [y]
        push_cast
        ring
      rw [hdiff, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
      have hqp₂ : |q.2 - p.2| ≤ b₂ - a₂ :=
        abs_sub_le_iff.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
      exact hqp₂.trans ((le_max_right _ _).trans hmax_le)
    exact (hδ_bd (x i, y j) hmem₁ (x (i + 1), y (j + 1)) hmem₂ hx_step hy_step).le
  calc
    |∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        mixedDiff f (x i, y j) (x (i + 1), y (j + 1))|
      ≤ ∑ i ∈ Finset.range N,
          |∑ j ∈ Finset.range N, mixedDiff f (x i, y j) (x (i + 1), y (j + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          |mixedDiff f (x i, y j) (x (i + 1), y (j + 1))| :=
        Finset.sum_le_sum (fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum (fun i hi ↦ Finset.sum_le_sum (fun j hj ↦ hcell_le i hi j hj))
    _ = (N : ℝ) * (N : ℝ) := by simp

/-! ### Mixed modulus of continuity -/

/-- The mixed modulus of continuity `ω_mixed(f, δ₁, δ₂)` of `f : ℝ × ℝ → ℝ` on `X ⊆ ℝ × ℝ`,
taking the supremum of `|f (p.1, q.2) + f (q.1, p.2) - f q - f p|` over pairs `p, q ∈ X` whose
off-diagonal corners `(p.1, q.2)` and `(q.1, p.2)` also belong to `X` and satisfy
`|q.1 - p.1| ≤ δ₁` and `|q.2 - p.2| ≤ δ₂`. -/
noncomputable def mixedModulus (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p ∈ X, ∃ q ∈ X, (p.1, q.2) ∈ X ∧ (q.1, p.2) ∈ X ∧
    |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧
    r = |f (p.1, q.2) + f (q.1, p.2) - f q - f p|}

/-- Diagonal specialization `ω_mixed(f, δ) := ω_mixed(f, δ, δ)` of the mixed modulus of
continuity. -/
noncomputable def mixedModulusDiag (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ : ℝ) : ℝ :=
  mixedModulus X f δ δ

/-- Definitional unfolding of `mixedModulus`. -/
theorem mixedModulus_def (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    mixedModulus X f δ₁ δ₂ =
      sSup {r : ℝ | ∃ p ∈ X, ∃ q ∈ X, (p.1, q.2) ∈ X ∧ (q.1, p.2) ∈ X ∧
        |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧
        r = |f (p.1, q.2) + f (q.1, p.2) - f q - f p|} := by
  rfl

/-- Definitional unfolding of `mixedModulusDiag`. -/
@[simp, grind =]
theorem mixedModulusDiag_def (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ : ℝ) :
    mixedModulusDiag X f δ = mixedModulus X f δ δ := by
  rfl

/-- On any Cartesian product `S₁ ×ˢ S₂`, the off-diagonal corner membership conditions in
`mixedModulus` hold automatically whenever `p, q ∈ S₁ ×ˢ S₂`. -/
theorem mixedModulus_prod_eq (S₁ S₂ : Set ℝ) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    mixedModulus (S₁ ×ˢ S₂) f δ₁ δ₂ =
      sSup {r : ℝ | ∃ p ∈ S₁ ×ˢ S₂, ∃ q ∈ S₁ ×ˢ S₂,
        |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧
        r = |f (p.1, q.2) + f (q.1, p.2) - f q - f p|} := by
  rw [mixedModulus_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, q, hq, -, -, h₁, h₂, rfl⟩
    exact ⟨p, hp, q, hq, h₁, h₂, rfl⟩
  · rintro ⟨p, hp, q, hq, h₁, h₂, rfl⟩
    exact ⟨p, hp, q, hq, ⟨hp.1, hq.2⟩, ⟨hq.1, hp.2⟩, h₁, h₂, rfl⟩

/-- On a closed rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂`, the off-diagonal corner conditions in
`mixedModulus` simplify away automatically. -/
theorem mixedModulus_rect_eq (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f δ₁ δ₂ =
      sSup {r : ℝ | ∃ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∃ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
        |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧
        r = |f (p.1, q.2) + f (q.1, p.2) - f q - f p|} :=
  mixedModulus_prod_eq (Icc a₁ b₁) (Icc a₂ b₂) f δ₁ δ₂

/-- For a Bögel continuous function on a compact rectangle, the set defining `mixedModulus`
is bounded above. -/
theorem bddAbove_mixedModulus_set_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f) (δ₁ δ₂ : ℝ) :
    BddAbove {r : ℝ | ∃ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∃ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      (p.1, q.2) ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ∧ (q.1, p.2) ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ∧
      |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧
      r = |f (p.1, q.2) + f (q.1, p.2) - f q - f p|} := by
  refine (bddAbove_mixedDiff_of_isBogelContinuousOn_rect hf).mono ?_
  rintro r ⟨p, hp, q, hq, -, -, -, -, rfl⟩
  exact ⟨p, hp, q, hq, abs_mixedDiff_swap_diag f p q⟩

/-- Two-point rectangular form of `bddAbove_mixedModulus_set_rect`. -/
theorem bddAbove_mixedModulus_two_point_set_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f) (δ₁ δ₂ : ℝ) :
    BddAbove {r : ℝ | ∃ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∃ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧
      r = |f (p.1, q.2) + f (q.1, p.2) - f q - f p|} := by
  refine (bddAbove_mixedDiff_of_isBogelContinuousOn_rect hf).mono ?_
  rintro r ⟨p, hp, q, hq, -, -, rfl⟩
  exact ⟨p, hp, q, hq, abs_mixedDiff_swap_diag f p q⟩

/-- On any compact set `X`, if `f` is continuous on `X`, then the set defining `mixedModulus`
is bounded above. -/
theorem bddAbove_mixedModulus_set_of_compact_continuousOn {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hX : IsCompact X) (hf : ContinuousOn f X) (δ₁ δ₂ : ℝ) :
    BddAbove {r : ℝ | ∃ p ∈ X, ∃ q ∈ X, (p.1, q.2) ∈ X ∧ (q.1, p.2) ∈ X ∧
      |q.1 - p.1| ≤ δ₁ ∧ |q.2 - p.2| ≤ δ₂ ∧
      r = |f (p.1, q.2) + f (q.1, p.2) - f q - f p|} := by
  have habs : ContinuousOn (fun p ↦ |f p|) X := continuous_abs.comp_continuousOn hf
  obtain ⟨M, hM⟩ := (hX.image_of_continuousOn habs).bddAbove
  refine ⟨M + M + M + M, ?_⟩
  rintro r ⟨p, hp, q, hq, hpq, hqp, -, -, rfl⟩
  have h1 : |f (p.1, q.2)| ≤ M := hM ⟨(p.1, q.2), hpq, rfl⟩
  have h2 : |f (q.1, p.2)| ≤ M := hM ⟨(q.1, p.2), hqp, rfl⟩
  have h3 : |f q| ≤ M := hM ⟨q, hq, rfl⟩
  have h4 : |f p| ≤ M := hM ⟨p, hp, rfl⟩
  have hle := abs_four_term_le (f (p.1, q.2)) (-f (q.1, p.2)) (f q) (-f p)
  have hrew : f (p.1, q.2) - -f (q.1, p.2) - f q + -f p =
      f (p.1, q.2) + f (q.1, p.2) - f q - f p := by ring
  rw [hrew, abs_neg, abs_neg] at hle
  linarith

/-- The mixed modulus of continuity is always nonnegative. -/
theorem mixedModulus_nonneg (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    0 ≤ mixedModulus X f δ₁ δ₂ := by
  apply Real.sSup_nonneg
  rintro r ⟨_, -, _, -, -, -, -, -, rfl⟩
  exact abs_nonneg _

/-- Pointwise bound on `|f (p.1, q.2) + f (q.1, p.2) - f q - f p|` by `mixedModulus` on a
compact rectangle under Bögel continuity. -/
theorem abs_mixed_le_mixedModulus_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}
    {δ₁ δ₂ : ℝ} (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f)
    (hp : p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂) (hq : q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂)
    (h₁ : |q.1 - p.1| ≤ δ₁) (h₂ : |q.2 - p.2| ≤ δ₂) :
    |f (p.1, q.2) + f (q.1, p.2) - f q - f p| ≤
      mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f δ₁ δ₂ :=
  le_csSup (bddAbove_mixedModulus_set_rect hf δ₁ δ₂)
    ⟨p, hp, q, hq, ⟨hp.1, hq.2⟩, ⟨hq.1, hp.2⟩, h₁, h₂, rfl⟩

/-- Pointwise bound on `|f (q.1, p.2) + f (p.1, q.2) - f q - f p|` by `mixedModulus` on a
compact rectangle under Bögel continuity. -/
theorem abs_mixed_swap_le_mixedModulus_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}
    {δ₁ δ₂ : ℝ} (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f)
    (hp : p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂) (hq : q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂)
    (h₁ : |q.1 - p.1| ≤ δ₁) (h₂ : |q.2 - p.2| ≤ δ₂) :
    |f (q.1, p.2) + f (p.1, q.2) - f q - f p| ≤
      mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f δ₁ δ₂ := by
  rw [add_comm (f (q.1, p.2)) (f (p.1, q.2))]
  exact abs_mixed_le_mixedModulus_rect hf hp hq h₁ h₂

/-- Pointwise bound on `|mixedDiff f p q|` by `mixedModulus` on a compact rectangle under
Bögel continuity. -/
theorem abs_mixedDiff_le_mixedModulus_rect {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ} {p q : ℝ × ℝ}
    {δ₁ δ₂ : ℝ} (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f)
    (hp : p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂) (hq : q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂)
    (h₁ : |q.1 - p.1| ≤ δ₁) (h₂ : |q.2 - p.2| ≤ δ₂) :
    |mixedDiff f p q| ≤ mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f δ₁ δ₂ := by
  rw [← abs_mixedDiff_swap_diag]
  exact abs_mixed_le_mixedModulus_rect hf hp hq h₁ h₂

/-- Shift characterization of `mixedModulus` in terms of increments `(h, k)` with
`|h| ≤ δ₁`, `|k| ≤ δ₂`, and all four shifted corners in `X`. -/
theorem mixedModulus_eq_shift (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    mixedModulus X f δ₁ δ₂ =
      sSup {r : ℝ | ∃ p ∈ X, ∃ h k : ℝ,
        (p.1 + h, p.2 + k) ∈ X ∧ (p.1, p.2 + k) ∈ X ∧ (p.1 + h, p.2) ∈ X ∧
        |h| ≤ δ₁ ∧ |k| ≤ δ₂ ∧
        r = |f (p.1 + h, p.2) + f (p.1, p.2 + k) - f (p.1 + h, p.2 + k) - f p|} := by
  rw [mixedModulus_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hqp, h₁, h₂, rfl⟩
    have hq_eq : (p.1 + (q.1 - p.1), p.2 + (q.2 - p.2)) = q := by ext <;> ring
    have hpq_eq : (p.1, p.2 + (q.2 - p.2)) = (p.1, q.2) := by ext <;> ring
    have hqp_eq : (p.1 + (q.1 - p.1), p.2) = (q.1, p.2) := by ext <;> ring
    refine ⟨p, hp, q.1 - p.1, q.2 - p.2,
      hq_eq.symm ▸ hq, hpq_eq.symm ▸ hpq, hqp_eq.symm ▸ hqp, h₁, h₂, ?_⟩
    rw [hq_eq, hpq_eq, hqp_eq]
    congr 1
    ring
  · rintro ⟨p, hp, h, k, hq, hpq, hqp, h₁, h₂, rfl⟩
    refine ⟨p, hp, (p.1 + h, p.2 + k), hq, hpq, hqp, ?_, ?_, ?_⟩
    · simpa using h₁
    · simpa using h₂
    · congr 1
      ring

/-- Shift characterization of `mixedModulus` on a closed rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂`. -/
theorem mixedModulus_rect_eq_shift (a₁ b₁ a₂ b₂ : ℝ) (f : ℝ × ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f δ₁ δ₂ =
      sSup {r : ℝ | ∃ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∃ h k : ℝ,
        (p.1 + h, p.2 + k) ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ∧ |h| ≤ δ₁ ∧ |k| ≤ δ₂ ∧
        r = |f (p.1 + h, p.2) + f (p.1, p.2 + k) - f (p.1 + h, p.2 + k) - f p|} := by
  rw [mixedModulus_eq_shift]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, h, k, hq, -, -, h₁, h₂, rfl⟩
    exact ⟨p, hp, h, k, hq, h₁, h₂, rfl⟩
  · rintro ⟨p, hp, h, k, hq, h₁, h₂, rfl⟩
    exact ⟨p, hp, h, k, hq, ⟨hp.1, hq.2⟩, ⟨hq.1, hp.2⟩, h₁, h₂, rfl⟩

/-- If `f` vanishes at every point of `X`, then `mixedModulus X f δ₁ δ₂ = 0` (since all four
evaluation corners in `mixedModulus` lie in `X`). -/
theorem mixedModulus_eq_zero_of_eq_zero_on {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ X, f z = 0) (δ₁ δ₂ : ℝ) :
    mixedModulus X f δ₁ δ₂ = 0 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ le_rfl
    rintro r ⟨p, hp, q, hq, hpq, hqp, -, -, rfl⟩
    simp [hf p hp, hf q hq, hf (p.1, q.2) hpq, hf (q.1, p.2) hqp]
  · exact mixedModulus_nonneg X f δ₁ δ₂

/-- Alias of `mixedModulus_eq_zero_of_eq_zero_on`. -/
theorem mixedModulus_eq_zero_of_eq_on_zero {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ∀ z ∈ X, f z = 0) (δ₁ δ₂ : ℝ) :
    mixedModulus X f δ₁ δ₂ = 0 :=
  mixedModulus_eq_zero_of_eq_zero_on hf δ₁ δ₂

/-- Any function constant on `X` has vanishing mixed modulus of continuity on `X`. -/
theorem mixedModulus_eq_zero_of_const {X : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (c : ℝ)
    (hf : ∀ z ∈ X, f z = c) (δ₁ δ₂ : ℝ) :
    mixedModulus X f δ₁ δ₂ = 0 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ le_rfl
    rintro r ⟨p, hp, q, hq, hpq, hqp, -, -, rfl⟩
    simp [hf p hp, hf q hq, hf (p.1, q.2) hpq, hf (q.1, p.2) hqp]
  · exact mixedModulus_nonneg X f δ₁ δ₂

/-- Every additive-separable function `p ↦ g p.1 + h p.2` has zero mixed modulus of continuity
on every subset `X ⊆ ℝ × ℝ` and at all scales `(δ₁, δ₂)`. -/
@[simp]
theorem mixedModulus_add_sep_eq_zero (X : Set (ℝ × ℝ)) (g h : ℝ → ℝ) (δ₁ δ₂ : ℝ) :
    mixedModulus X (fun p ↦ g p.1 + h p.2) δ₁ δ₂ = 0 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ le_rfl
    rintro r ⟨p, -, q, -, -, -, -, -, rfl⟩
    have hzero :
        (fun p : ℝ × ℝ ↦ g p.1 + h p.2) (p.1, q.2) +
          (fun p : ℝ × ℝ ↦ g p.1 + h p.2) (q.1, p.2) -
          (fun p : ℝ × ℝ ↦ g p.1 + h p.2) q -
          (fun p : ℝ × ℝ ↦ g p.1 + h p.2) p = 0 := by
      dsimp
      ring
    rw [hzero, abs_zero]
  · exact mixedModulus_nonneg X (fun p ↦ g p.1 + h p.2) δ₁ δ₂

/-- At zero step sizes `(0, 0)`, the mixed modulus of continuity vanishes. -/
@[simp, grind =]
theorem mixedModulus_zero_zero (X : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    mixedModulus X f 0 0 = 0 := by
  apply le_antisymm
  · refine Real.sSup_le ?_ le_rfl
    rintro r ⟨p, -, q, -, -, -, h₁, h₂, rfl⟩
    have hq₁ : q.1 = p.1 := by linarith [abs_nonneg (q.1 - p.1), abs_le.mp h₁]
    have hq₂ : q.2 = p.2 := by linarith [abs_nonneg (q.2 - p.2), abs_le.mp h₂]
    have hqp : q = p := Prod.ext hq₁ hq₂
    subst hqp
    rw [abs_mixedDiff_swap_diag, mixedDiff_self, abs_zero]
  · exact mixedModulus_nonneg X f 0 0

/-- Monotonicity of `mixedModulus` in `(δ₁, δ₂)` on a compact rectangle under Bögel continuity. -/
theorem mixedModulus_rect_mono {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f)
    (h₁ : δ₁ ≤ δ₁') (h₂ : δ₂ ≤ δ₂') :
    mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f δ₁ δ₂ ≤
      mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f δ₁' δ₂' := by
  refine Real.sSup_le ?_ (mixedModulus_nonneg _ f δ₁' δ₂')
  rintro r ⟨p, hp, q, hq, -, -, hpq₁, hpq₂, rfl⟩
  exact abs_mixed_le_mixedModulus_rect hf hp hq (hpq₁.trans h₁) (hpq₂.trans h₂)

/-- For a Bögel continuous function on a compact rectangle `Icc a₁ b₁ ×ˢ Icc a₂ b₂`,
`mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f (d₁ n) (d₂ n)` converges to `0` whenever
`d₁ n → 0` and `d₂ n → 0`. -/
theorem tendsto_mixedModulus_rect_zero {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f) {d₁ d₂ : ℕ → ℝ}
    (hd₁ : Tendsto d₁ atTop (𝓝 0)) (hd₂ : Tendsto d₂ atTop (𝓝 0)) :
    Tendsto (fun n ↦ mixedModulus (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f (d₁ n) (d₂ n)) atTop (𝓝 0) := by
  let R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := uniform_mixedDiff_of_isBogelContinuousOn_rect hf (half_pos hε)
  have ev₁ : ∀ᶠ n in atTop, d₁ n < δ := hd₁.eventually (Iio_mem_nhds hδ)
  have ev₂ : ∀ᶠ n in atTop, d₂ n < δ := hd₂.eventually (Iio_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ev₁.and ev₂)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn₁, hn₂⟩ := hN n hn
  have hle : mixedModulus R f (d₁ n) (d₂ n) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro r ⟨p, hp, q, hq, -, -, hpq₁, hpq₂, rfl⟩
    rw [abs_mixedDiff_swap_diag]
    exact (hδ_bd p hp q hq (hpq₁.trans hn₁.le) (hpq₂.trans hn₂.le)).le
  have hnn : 0 ≤ mixedModulus R f (d₁ n) (d₂ n) := mixedModulus_nonneg R f (d₁ n) (d₂ n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Diagonal specialization of `tendsto_mixedModulus_rect_zero`. -/
theorem tendsto_mixedModulusDiag_rect_zero {a₁ b₁ a₂ b₂ : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IsBogelContinuousOn (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ mixedModulusDiag (Icc a₁ b₁ ×ˢ Icc a₂ b₂) f (d n)) atTop (𝓝 0) :=
  tendsto_mixedModulus_rect_zero hf hd hd

end Papers.arxiv_2410_02793

end
