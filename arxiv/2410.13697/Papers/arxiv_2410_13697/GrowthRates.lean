module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.Discrete

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generalized Growth Rates and Integral-Sum Estimates

Formalizes discrete growth rates $\mu : \mathbb{N} \to [0, +\infty)$, forward differences
$\mu_n' = \mu_{n+1} - \mu_n$, growth ratios $\varphi_n = \mu_n / \mu_n'$, canonical exponential,
polynomial, and shifted logarithmic growth rates, ratio-step window sequences
$L_1 \le \mu_{q_n} / \mu_n \le L_2$, and the two-sided integral-sum comparison estimates of
`arXiv:2410.13697`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.IsGrowthRateWith`, `Papers.arxiv_2410_13697.IsGrowthRate`:
  generalized growth rates with explicit successive-ratio bound $\eta \ge 1$ and existential form.
- `Papers.arxiv_2410_13697.growthDiff`, `Papers.arxiv_2410_13697.growthRatio`:
  forward differences $\mu_n'$ and ratios $\varphi_n = \mu_n / \mu_n'$.
- `Papers.arxiv_2410_13697.HasGrowthWindow`, `Papers.arxiv_2410_13697.windowIter`:
  ratio-step window hypothesis $L_1 \le \mu_{q_n} / \mu_n \le L_2$ (`q_n ≥ n + 1`) and block
  iterates $\gamma(\ell, k)$.
- `Papers.arxiv_2410_13697.sum_rpow_mul_growthDiff_bounds`,
  `Papers.arxiv_2410_13697.lemma_estimates_rpow`,
  `Papers.arxiv_2410_13697.sum_growthDiff_div_bounds`,
  `Papers.arxiv_2410_13697.lemma_estimates_log`,
  `Papers.arxiv_2410_13697.sum_rpow_mul_growthDiff_le_of_nonneg`:
  two-sided integral-sum comparison bounds.

## Source correspondence

- `main.tex`, lines 303--316: `IsGrowthRateWith`, `IsGrowthRate`,
  `growthDiff`, `growthRatio`.
- `main.tex`, lines 373--414:
  `isGrowthRateWith_discreteExpRate`, `isGrowthRateWith_discretePolyRate`,
  `logShiftTwoRate`, `isGrowthRateWith_logShiftTwoRate`, `logShiftThreeRate`,
  `isGrowthRateWith_logShiftThreeRate`.
- `main.tex`, lines 526--601:
  `sum_rpow_mul_growthDiff_bounds`, `lemma_estimates_rpow`, `sum_growthDiff_div_bounds`,
  `lemma_estimates_log`.
- `main.tex`, lines 741--746
  and line 1064: `HasGrowthWindow`, `windowIter`.

## Formalization Notes

In `main.tex` lines 403--414 and line 1521, the unshifted sequence $\mu_n = \log(n + 1)$ vanishes
at $n = 0 \in \mathbb{Z}^+$, violating $\mu_1 \le \eta \mu_0$; shifting to $\log(n + 2)$ (and
$\log(n + 3)$ when $\nu_n \ge 1$ is required) restores all growth-rate axioms. See
`README.md#formalization-notes` and `Papers/arxiv_2410_13697/Errata.lean`.
-/

public section

namespace Papers.arxiv_2410_13697

open Filter MeasureTheory Set Dynamics

/-! ### Generalized discrete growth rates -/

/-- A map `μ : ℕ → ℝ` is a growth rate with ratio constant `η` if `0 ≤ μ 0`, `μ` is strictly
increasing, `μ n → +∞` as `n → ∞`, `1 ≤ η`, and `μ (n + 1) ≤ η * μ n` for all `n : ℕ`. -/
def IsGrowthRateWith (μ : ℕ → ℝ) (η : ℝ) : Prop :=
  0 ≤ μ 0 ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ 1 ≤ η ∧ ∀ n : ℕ, μ (n + 1) ≤ η * μ n

lemma isGrowthRateWith_def (μ : ℕ → ℝ) (η : ℝ) :
    IsGrowthRateWith μ η ↔
      0 ≤ μ 0 ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ 1 ≤ η ∧
        ∀ n : ℕ, μ (n + 1) ≤ η * μ n := Iff.rfl

@[simp, grind =]
lemma isGrowthRateWith_iff {μ : ℕ → ℝ} {η : ℝ} :
    IsGrowthRateWith μ η ↔
      0 ≤ μ 0 ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ 1 ≤ η ∧
        ∀ n : ℕ, μ (n + 1) ≤ η * μ n := Iff.rfl

/-- A map `μ : ℕ → ℝ` is a growth rate if `IsGrowthRateWith μ η` holds for some `η ≥ 1`. -/
def IsGrowthRate (μ : ℕ → ℝ) : Prop :=
  ∃ η : ℝ, IsGrowthRateWith μ η

lemma isGrowthRate_def (μ : ℕ → ℝ) : IsGrowthRate μ ↔ ∃ η : ℝ, IsGrowthRateWith μ η := Iff.rfl

@[simp, grind =]
lemma isGrowthRate_iff {μ : ℕ → ℝ} : IsGrowthRate μ ↔ ∃ η : ℝ, IsGrowthRateWith μ η := Iff.rfl

namespace IsGrowthRateWith

variable {μ : ℕ → ℝ} {η : ℝ}

lemma nonneg_zero (hμ : IsGrowthRateWith μ η) : 0 ≤ μ 0 := hμ.1
lemma strictMono (hμ : IsGrowthRateWith μ η) : StrictMono μ := hμ.2.1
lemma monotone (hμ : IsGrowthRateWith μ η) : Monotone μ := hμ.strictMono.monotone
lemma tendsto_atTop (hμ : IsGrowthRateWith μ η) : Tendsto μ atTop atTop := hμ.2.2.1
lemma one_le_eta (hμ : IsGrowthRateWith μ η) : 1 ≤ η := hμ.2.2.2.1
lemma eta_pos (hμ : IsGrowthRateWith μ η) : 0 < η := zero_lt_one.trans_le hμ.one_le_eta
lemma mul_le (hμ : IsGrowthRateWith μ η) (n : ℕ) : μ (n + 1) ≤ η * μ n := hμ.2.2.2.2 n
lemma isGrowthRate (hμ : IsGrowthRateWith μ η) : IsGrowthRate μ := ⟨η, hμ⟩

lemma lt_of_lt (hμ : IsGrowthRateWith μ η) {m n : ℕ} (h : m < n) : μ m < μ n := hμ.strictMono h
lemma le_of_le (hμ : IsGrowthRateWith μ η) {m n : ℕ} (h : m ≤ n) : μ m ≤ μ n := hμ.monotone h

/-- Strict positivity `0 < μ 0` forced by `0 ≤ μ 0`, `μ 0 < μ 1`, and `μ 1 ≤ η * μ 0`. -/
theorem pos_zero (hμ : IsGrowthRateWith μ η) : 0 < μ 0 := by
  rcases eq_or_lt_of_le hμ.nonneg_zero with h0 | hpos
  · exfalso
    have hlt : μ 0 < μ 1 := hμ.lt_of_lt Nat.zero_lt_one
    have hle : μ 1 ≤ η * μ 0 := hμ.mul_le 0
    rw [← h0, mul_zero] at hle
    exact not_lt_of_ge hle (h0 ▸ hlt)
  · exact hpos

lemma pos (hμ : IsGrowthRateWith μ η) (n : ℕ) : 0 < μ n :=
  hμ.pos_zero.trans_le (hμ.le_of_le (Nat.zero_le n))

lemma nonneg (hμ : IsGrowthRateWith μ η) (n : ℕ) : 0 ≤ μ n := (hμ.pos n).le
lemma ne_zero (hμ : IsGrowthRateWith μ η) (n : ℕ) : μ n ≠ 0 := (hμ.pos n).ne'

lemma div_succ_le (hμ : IsGrowthRateWith μ η) (n : ℕ) : μ (n + 1) / μ n ≤ η :=
  (div_le_iff₀ (hμ.pos n)).mpr (hμ.mul_le n)

lemma one_le_div_of_le (hμ : IsGrowthRateWith μ η) {m n : ℕ} (h : m ≤ n) : 1 ≤ μ n / μ m :=
  (one_le_div (hμ.pos m)).mpr (hμ.le_of_le h)

lemma div_pos (hμ : IsGrowthRateWith μ η) (m n : ℕ) : 0 < μ m / μ n :=
  _root_.div_pos (hμ.pos m) (hμ.pos n)

/-- Normalizing a growth rate by `μ 0 > 0` yields a `Dynamics.IsDiscreteGrowthRate`. -/
theorem isDiscreteGrowthRate_div_zero (hμ : IsGrowthRateWith μ η) :
    IsDiscreteGrowthRate (fun n ↦ μ n / μ 0) :=
  isDiscreteGrowthRate_iff.mpr ⟨div_self (hμ.ne_zero 0),
    fun _ _ hmn ↦ div_lt_div_of_pos_right (hμ.lt_of_lt hmn) (hμ.pos 0),
    Tendsto.atTop_div_const (hμ.pos 0) hμ.tendsto_atTop⟩

end IsGrowthRateWith

namespace IsGrowthRate

variable {μ : ℕ → ℝ}

lemma strictMono (hμ : IsGrowthRate μ) : StrictMono μ := by
  obtain ⟨_, h⟩ := hμ; exact h.strictMono

lemma monotone (hμ : IsGrowthRate μ) : Monotone μ := hμ.strictMono.monotone

lemma tendsto_atTop (hμ : IsGrowthRate μ) : Tendsto μ atTop atTop := by
  obtain ⟨_, h⟩ := hμ; exact h.tendsto_atTop

lemma pos (hμ : IsGrowthRate μ) (n : ℕ) : 0 < μ n := by
  obtain ⟨_, h⟩ := hμ; exact h.pos n

lemma nonneg (hμ : IsGrowthRate μ) (n : ℕ) : 0 ≤ μ n := (hμ.pos n).le
lemma ne_zero (hμ : IsGrowthRate μ) (n : ℕ) : μ n ≠ 0 := (hμ.pos n).ne'

lemma le_of_le (hμ : IsGrowthRate μ) {m n : ℕ} (h : m ≤ n) : μ m ≤ μ n := hμ.monotone h
lemma lt_of_lt (hμ : IsGrowthRate μ) {m n : ℕ} (h : m < n) : μ m < μ n := hμ.strictMono h

lemma one_le_div_of_le (hμ : IsGrowthRate μ) {m n : ℕ} (h : m ≤ n) : 1 ≤ μ n / μ m :=
  (one_le_div (hμ.pos m)).mpr (hμ.le_of_le h)

lemma div_pos (hμ : IsGrowthRate μ) (m n : ℕ) : 0 < μ m / μ n :=
  _root_.div_pos (hμ.pos m) (hμ.pos n)

end IsGrowthRate

/-- Any `Dynamics.IsDiscreteGrowthRate` with `HasBoundedDiscreteRatio μ η` satisfies
`IsGrowthRateWith μ η`. -/
theorem isGrowthRateWith_of_isDiscreteGrowthRate {μ : ℕ → ℝ} {η : ℝ}
    (hμ : IsDiscreteGrowthRate μ) (hη : HasBoundedDiscreteRatio μ η) :
    IsGrowthRateWith μ η :=
  ⟨(hμ.pos 0).le, hμ.strictMono, hμ.tendsto_atTop,
    hη.one_le_of_isDiscreteGrowthRate hμ, hη.mul_le hμ⟩

/-- Forward first difference `μ_n' = μ (n + 1) - μ n` of a sequence `μ : ℕ → ℝ`. -/
def growthDiff (μ : ℕ → ℝ) (n : ℕ) : ℝ := μ (n + 1) - μ n

theorem growthDiff_def (μ : ℕ → ℝ) (n : ℕ) : growthDiff μ n = μ (n + 1) - μ n := by rfl

@[simp, grind =]
theorem growthDiff_apply (μ : ℕ → ℝ) (n : ℕ) : growthDiff μ n = μ (n + 1) - μ n := by rfl

/-- Normalized discrete growth ratio `φ_n = μ n / (μ (n + 1) - μ n)`. -/
noncomputable def growthRatio (μ : ℕ → ℝ) (n : ℕ) : ℝ := μ n / growthDiff μ n

theorem growthRatio_def (μ : ℕ → ℝ) (n : ℕ) : growthRatio μ n = μ n / growthDiff μ n := by rfl

@[simp, grind =]
theorem growthRatio_inv_eq_div (μ : ℕ → ℝ) (n : ℕ) :
    (growthRatio μ n)⁻¹ = growthDiff μ n / μ n := by
  rw [growthRatio_def, inv_div]

lemma IsGrowthRateWith.growthDiff_pos {μ : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ η) (n : ℕ) :
    0 < growthDiff μ n :=
  sub_pos.mpr (hμ.lt_of_lt (Nat.lt_succ_self n))

lemma IsGrowthRateWith.growthRatio_pos {μ : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ η) (n : ℕ) :
    0 < growthRatio μ n := by
  rw [growthRatio_def]
  exact _root_.div_pos (hμ.pos n) (hμ.growthDiff_pos n)

lemma IsGrowthRate.growthDiff_pos {μ : ℕ → ℝ} (hμ : IsGrowthRate μ) (n : ℕ) :
    0 < growthDiff μ n := by
  obtain ⟨_, h⟩ := hμ; exact h.growthDiff_pos n

lemma IsGrowthRate.growthRatio_pos {μ : ℕ → ℝ} (hμ : IsGrowthRate μ) (n : ℕ) :
    0 < growthRatio μ n := by
  obtain ⟨_, h⟩ := hμ; exact h.growthRatio_pos n

lemma IsGrowthRate.growthRatio_ne_zero {μ : ℕ → ℝ} (hμ : IsGrowthRate μ) (n : ℕ) :
    growthRatio μ n ≠ 0 := (hμ.growthRatio_pos n).ne'

lemma IsGrowthRate.inv_growthRatio_pos {μ : ℕ → ℝ} (hμ : IsGrowthRate μ) (n : ℕ) :
    0 < (growthRatio μ n)⁻¹ := inv_pos.mpr (hμ.growthRatio_pos n)

/-! ### Canonical exponential, polynomial, and shifted logarithmic growth rates -/

/-- The exponential growth rate `n ↦ exp n` satisfies `IsGrowthRateWith` with `η = exp 1`. -/
theorem isGrowthRateWith_discreteExpRate : IsGrowthRateWith discreteExpRate (Real.exp 1) :=
  isGrowthRateWith_of_isDiscreteGrowthRate isDiscreteGrowthRate_discreteExpRate
    hasBoundedDiscreteRatio_discreteExpRate

/-- The polynomial growth rate `n ↦ n + 1` satisfies `IsGrowthRateWith` with `η = 2`. -/
theorem isGrowthRateWith_discretePolyRate : IsGrowthRateWith discretePolyRate 2 :=
  isGrowthRateWith_of_isDiscreteGrowthRate isDiscreteGrowthRate_discretePolyRate
    hasBoundedDiscreteRatio_discretePolyRate

/-- Shifted logarithmic growth rate `n ↦ log (n + 2)` on `ℕ`. -/
noncomputable def logShiftTwoRate (n : ℕ) : ℝ := Real.log ((n : ℝ) + 2)

theorem logShiftTwoRate_def (n : ℕ) : logShiftTwoRate n = Real.log ((n : ℝ) + 2) := by rfl

@[simp, grind =]
theorem logShiftTwoRate_apply (n : ℕ) : logShiftTwoRate n = Real.log ((n : ℝ) + 2) := by rfl

/-- `n ↦ log (n + 2)` is a growth rate with ratio constant `2`. -/
theorem isGrowthRateWith_logShiftTwoRate : IsGrowthRateWith logShiftTwoRate 2 := by
  refine ⟨Real.log_nonneg (by norm_num),
    fun _ _ hmn ↦ Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 2),
    Real.tendsto_log_atTop.comp
      ((tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop),
    by norm_num, fun n ↦ ?_⟩
  simp only [logShiftTwoRate_apply]
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [two_mul, ← Real.log_mul hpos.ne' hpos.ne']
  exact Real.log_le_log (by positivity) (by push_cast; nlinarith)

/-- Shifted logarithmic growth rate `n ↦ log (n + 3)` satisfying `log (n + 3) ≥ 1` for all `n`. -/
noncomputable def logShiftThreeRate (n : ℕ) : ℝ := Real.log ((n : ℝ) + 3)

theorem logShiftThreeRate_def (n : ℕ) : logShiftThreeRate n = Real.log ((n : ℝ) + 3) := by rfl

@[simp, grind =]
theorem logShiftThreeRate_apply (n : ℕ) : logShiftThreeRate n = Real.log ((n : ℝ) + 3) := by rfl

/-- Every value of `logShiftThreeRate` is at least `1`. -/
theorem one_le_logShiftThreeRate (n : ℕ) : 1 ≤ logShiftThreeRate n := by
  rw [logShiftThreeRate_apply, ← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    (le_trans Real.exp_one_lt_three.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- `n ↦ log (n + 3)` is a growth rate with ratio constant `2`. -/
theorem isGrowthRateWith_logShiftThreeRate : IsGrowthRateWith logShiftThreeRate 2 := by
  refine ⟨zero_le_one.trans (one_le_logShiftThreeRate 0),
    fun _ _ hmn ↦ Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 3),
    Real.tendsto_log_atTop.comp
      ((tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop),
    by norm_num, fun n ↦ ?_⟩
  simp only [logShiftThreeRate_apply]
  have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  rw [two_mul, ← Real.log_mul hpos.ne' hpos.ne']
  exact Real.log_le_log (by positivity) (by push_cast; nlinarith)

/-! ### Ratio-step window sequences -/

/-- Ratio-step window condition `L₁ ≤ μ (q n) / μ n ≤ L₂` with `q n ≥ n + 1` and `L₁, L₂ > 1`. -/
def HasGrowthWindow (μ : ℕ → ℝ) (q : ℕ → ℕ) (L₁ L₂ : ℝ) : Prop :=
  1 < L₁ ∧ 1 < L₂ ∧ ∀ n : ℕ, n + 1 ≤ q n ∧ L₁ ≤ μ (q n) / μ n ∧ μ (q n) / μ n ≤ L₂

lemma hasGrowthWindow_def (μ : ℕ → ℝ) (q : ℕ → ℕ) (L₁ L₂ : ℝ) :
    HasGrowthWindow μ q L₁ L₂ ↔
      1 < L₁ ∧ 1 < L₂ ∧ ∀ n : ℕ, n + 1 ≤ q n ∧ L₁ ≤ μ (q n) / μ n ∧ μ (q n) / μ n ≤ L₂ := Iff.rfl

@[simp, grind =]
lemma hasGrowthWindow_iff {μ : ℕ → ℝ} {q : ℕ → ℕ} {L₁ L₂ : ℝ} :
    HasGrowthWindow μ q L₁ L₂ ↔
      1 < L₁ ∧ 1 < L₂ ∧ ∀ n : ℕ, n + 1 ≤ q n ∧ L₁ ≤ μ (q n) / μ n ∧ μ (q n) / μ n ≤ L₂ := Iff.rfl

/-- Iterated window sequence `γ(ℓ, 0) = ℓ`, `γ(ℓ, k + 1) = q (γ(ℓ, k))`. -/
def windowIter (q : ℕ → ℕ) (ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ
  | k + 1 => q (windowIter q ℓ k)

@[simp, grind =]
theorem windowIter_zero (q : ℕ → ℕ) (ℓ : ℕ) : windowIter q ℓ 0 = ℓ := by rfl

@[simp, grind =]
theorem windowIter_succ (q : ℕ → ℕ) (ℓ k : ℕ) :
    windowIter q ℓ (k + 1) = q (windowIter q ℓ k) := by rfl

lemma windowIter_add (q : ℕ → ℕ) (ℓ j k : ℕ) :
    windowIter q ℓ (j + k) = windowIter q (windowIter q ℓ j) k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Nat.add_succ, windowIter_succ, ih, windowIter_succ]

lemma HasGrowthWindow.strictMono_windowIter {μ : ℕ → ℝ} {q : ℕ → ℕ} {L₁ L₂ : ℝ}
    (hw : HasGrowthWindow μ q L₁ L₂) (ℓ : ℕ) : StrictMono (windowIter q ℓ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [windowIter_succ]
    exact Nat.lt_of_succ_le (hw.2.2 (windowIter q ℓ k)).1

lemma HasGrowthWindow.le_windowIter_add {μ : ℕ → ℝ} {q : ℕ → ℕ} {L₁ L₂ : ℝ}
    (hw : HasGrowthWindow μ q L₁ L₂) (ℓ k : ℕ) : ℓ + k ≤ windowIter q ℓ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [windowIter_succ, Nat.add_succ]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Nat.lt_of_succ_le (hw.2.2 (windowIter q ℓ m)).1))

/-- Iterated window ratio bounds `L₁ ^ k ≤ μ (windowIter q ℓ k) / μ ℓ ≤ L₂ ^ k`. -/
theorem HasGrowthWindow.pow_bounds_windowIter {μ : ℕ → ℝ} {q : ℕ → ℕ} {L₁ L₂ : ℝ}
    (hμ : IsGrowthRate μ) (hw : HasGrowthWindow μ q L₁ L₂) (ℓ k : ℕ) :
    L₁ ^ k ≤ μ (windowIter q ℓ k) / μ ℓ ∧ μ (windowIter q ℓ k) / μ ℓ ≤ L₂ ^ k := by
  induction k with
  | zero => simp [div_self (hμ.ne_zero ℓ)]
  | succ m ih =>
    rw [windowIter_succ]
    set a := windowIter q ℓ m
    have hstep := (hw.2.2 a).2
    have hsplit : μ (q a) / μ ℓ = (μ (q a) / μ a) * (μ a / μ ℓ) := by
      rw [div_mul_div_cancel₀ (hμ.ne_zero a)]
    rw [hsplit, pow_succ', pow_succ']
    refine ⟨mul_le_mul hstep.1 ih.1 (pow_nonneg (zero_lt_one.trans hw.1).le m)
      (zero_lt_one.trans hw.1 |>.le.trans hstep.1),
      mul_le_mul hstep.2 ih.2 (hμ.div_pos a ℓ).le (zero_lt_one.trans hw.2.1).le⟩

/-- Every slow growth rate `μ` admits a ratio-step window `(q, 2, 2 * η)`. -/
theorem IsGrowthRateWith.exists_hasGrowthWindow {μ : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ η) :
    ∃ q : ℕ → ℕ, HasGrowthWindow μ q 2 (2 * η) := by
  classical
  have hex : ∀ n : ℕ, ∃ k : ℕ, n + 1 ≤ k ∧ 2 * μ n ≤ μ k := fun n ↦ by
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hμ.tendsto_atTop (2 * μ n)).exists_forall_of_atTop
    exact ⟨max (n + 1) N, le_max_left _ _, hN _ (le_max_right _ _)⟩
  refine ⟨fun n ↦ Nat.find (hex n), by norm_num, by linarith [hμ.one_le_eta], fun n ↦ ?_⟩
  dsimp only
  set qn := Nat.find (hex n)
  have hspec : n + 1 ≤ qn ∧ 2 * μ n ≤ μ qn := Nat.find_spec (hex n)
  refine ⟨hspec.1, (le_div_iff₀ (hμ.pos n)).mpr hspec.2, (div_le_iff₀ (hμ.pos n)).mpr ?_⟩
  rcases eq_or_lt_of_le hspec.1 with hEq | hLt
  · rw [← hEq]
    nlinarith [hμ.mul_le n, hμ.pos n, hμ.one_le_eta]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : qn ≠ 0)
    have hm_lt : m < qn := by omega
    have hm_ge : n + 1 ≤ m := by omega
    have hnot := Nat.find_min (hex n) hm_lt
    push Not at hnot
    have hlt_prev : μ m < 2 * μ n := hnot hm_ge
    calc μ qn = μ (m + 1) := by rw [hm]
      _ ≤ η * μ m := hμ.mul_le m
      _ ≤ η * (2 * μ n) := mul_le_mul_of_nonneg_left hlt_prev.le hμ.eta_pos.le
      _ = 2 * η * μ n := by ring

/-! ### Integral-sum comparison estimates (Lemma 3.1) -/

private lemma sum_Icc_sub (f : ℕ → ℝ) {s r : ℕ} (hsr : s ≤ r) :
    ∑ k ∈ Finset.Icc s r, (f (k + 1) - f k) = f (r + 1) - f s := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_sub f (Nat.le_add_right_of_le hsr)]

private lemma sum_rpow_mul_growthDiff_bounds_of_pos_at {μ : ℕ → ℝ} {η α : ℝ}
    (hmono : StrictMono μ) (hη : 1 ≤ η) (hmul : ∀ n : ℕ, μ (n + 1) ≤ η * μ n)
    (hα : 0 < α) (hα₁ : α ≠ 1) {s r : ℕ} (hs_pos : 0 < μ s) (hsr : s ≤ r) :
    (μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α) ≤
        ∑ k ∈ Finset.Icc s r, μ k ^ (-α) * growthDiff μ k ∧
      ∑ k ∈ Finset.Icc s r, μ k ^ (-α) * growthDiff μ k ≤
        η ^ α * ((μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α)) := by
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  have hstep : ∀ k ∈ Finset.Icc s r,
      η ^ (-α) * (μ k ^ (-α) * growthDiff μ k) ≤
          (μ (k + 1) ^ (1 - α) - μ k ^ (1 - α)) / (1 - α) ∧
        (μ (k + 1) ^ (1 - α) - μ k ^ (1 - α)) / (1 - α) ≤ μ k ^ (-α) * growthDiff μ k := by
    intro k hk
    have hk_pos : 0 < μ k := lt_of_lt_of_le hs_pos (hmono.monotone (Finset.mem_Icc.mp hk).1)
    have hkle : μ k ≤ μ (k + 1) := (hmono (Nat.lt_succ_self k)).le
    have hk1_pos : 0 < μ (k + 1) := lt_trans hk_pos (hmono (Nat.lt_succ_self k))
    have hdiff_nn : 0 ≤ growthDiff μ k := sub_nonneg.mpr hkle
    have hnot0 : (0 : ℝ) ∉ uIcc (μ k) (μ (k + 1)) := notMem_uIcc_of_lt hk_pos hk1_pos
    have hint_f : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume (μ k) (μ (k + 1)) :=
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (ne_of_mem_of_not_mem hx hnot0)).intervalIntegrable
    have hint_eval : ∫ x in μ k..μ (k + 1), x ^ (-α) =
        (μ (k + 1) ^ (1 - α) - μ k ^ (1 - α)) / (1 - α) := by
      have hr := integral_rpow (a := μ k) (b := μ (k + 1)) (r := -α)
        (Or.inr ⟨fun h ↦ hα₁ (neg_inj.mp h), hnot0⟩)
      have hexp : -α + 1 = 1 - α := by ring
      simpa only [hexp] using hr
    have hupper : ∫ x in μ k..μ (k + 1), x ^ (-α) ≤ μ k ^ (-α) * growthDiff μ k := by
      have hmono_int := intervalIntegral.integral_mono_on hkle hint_f intervalIntegrable_const
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (neg_nonpos.mpr hα.le)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, growthDiff_apply]
        using hmono_int
    have hlower_int : μ (k + 1) ^ (-α) * growthDiff μ k ≤ ∫ x in μ k..μ (k + 1), x ^ (-α) := by
      have hmono_int := intervalIntegral.integral_mono_on hkle intervalIntegrable_const hint_f
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hx.1) hx.2
          (neg_nonpos.mpr hα.le)
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, growthDiff_apply]
        using hmono_int
    have hratio_pow : η ^ (-α) * μ k ^ (-α) ≤ μ (k + 1) ^ (-α) := by
      rw [← Real.mul_rpow hη_pos.le hk_pos.le]
      exact Real.rpow_le_rpow_of_nonpos hk1_pos (hmul k) (neg_nonpos.mpr hα.le)
    have hlower : η ^ (-α) * (μ k ^ (-α) * growthDiff μ k) ≤
        ∫ x in μ k..μ (k + 1), x ^ (-α) :=
      (le_of_eq (by ring : η ^ (-α) * (μ k ^ (-α) * growthDiff μ k) =
        (η ^ (-α) * μ k ^ (-α)) * growthDiff μ k)).trans
        ((mul_le_mul_of_nonneg_right hratio_pow hdiff_nn).trans hlower_int)
    exact hint_eval ▸ ⟨hlower, hupper⟩
  have htel : ∑ k ∈ Finset.Icc s r, (μ (k + 1) ^ (1 - α) - μ k ^ (1 - α)) / (1 - α) =
      (μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α) := by
    simpa only [sub_div] using sum_Icc_sub (fun k ↦ μ k ^ (1 - α) / (1 - α)) hsr
  refine ⟨htel ▸ Finset.sum_le_sum fun k hk ↦ (hstep k hk).2, ?_⟩
  have hsum_lo : η ^ (-α) * ∑ k ∈ Finset.Icc s r, μ k ^ (-α) * growthDiff μ k ≤
      (μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α) := by
    rw [Finset.mul_sum, ← htel]; exact Finset.sum_le_sum fun k hk ↦ (hstep k hk).1
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_lo (Real.rpow_pos_of_pos hη_pos α).le
  rwa [← mul_assoc, ← Real.rpow_add hη_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul_lo

/-- Two-sided integral-sum comparison estimate for `0 < α` and `α ≠ 1`: for every `s ≤ r`,
`(μ_{r+1}^{1-α} - μ_s^{1-α}) / (1 - α) ≤ ∑_{k=s}^r μ_k^{-α} μ_k' ≤
η^α (μ_{r+1}^{1-α} - μ_s^{1-α}) / (1 - α)`. -/
theorem sum_rpow_mul_growthDiff_bounds {μ : ℕ → ℝ} {η α : ℝ}
    (hμ : IsGrowthRateWith μ η) (hα : 0 < α) (hα₁ : α ≠ 1) {s r : ℕ} (hsr : s ≤ r) :
    (μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α) ≤
        ∑ k ∈ Finset.Icc s r, μ k ^ (-α) * growthDiff μ k ∧
      ∑ k ∈ Finset.Icc s r, μ k ^ (-α) * growthDiff μ k ≤
        η ^ α * ((μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α)) :=
  sum_rpow_mul_growthDiff_bounds_of_pos_at hμ.strictMono hμ.one_le_eta hμ.mul_le hα hα₁
    (hμ.pos s) hsr

/-- Power-law integral-sum comparison estimate for `α ∈ (0, 1) ∪ (1, ∞)` and `1 < s ≤ r`. -/
theorem lemma_estimates_rpow {μ : ℕ → ℝ} {η α : ℝ} (hμ : IsGrowthRateWith μ η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi 1) {s r : ℕ} (hs : 1 < s) (hsr : s ≤ r) :
    (μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α) ≤
        ∑ k ∈ Finset.Icc s r, μ k ^ (-α) * growthDiff μ k ∧
      ∑ k ∈ Finset.Icc s r, μ k ^ (-α) * growthDiff μ k ≤
        η ^ α * ((μ (r + 1) ^ (1 - α) - μ s ^ (1 - α)) / (1 - α)) := by
  have hs_pos : 0 < μ s := lt_of_le_of_lt hμ.nonneg_zero (hμ.lt_of_lt (Nat.zero_lt_one.trans hs))
  rcases hα with ⟨h0, h1⟩ | h1
  · exact sum_rpow_mul_growthDiff_bounds_of_pos_at hμ.strictMono hμ.one_le_eta hμ.mul_le
      h0 h1.ne hs_pos hsr
  · exact sum_rpow_mul_growthDiff_bounds_of_pos_at hμ.strictMono hμ.one_le_eta hμ.mul_le
      (zero_lt_one.trans h1) h1.ne' hs_pos hsr

private lemma sum_growthDiff_div_bounds_of_pos_at {μ : ℕ → ℝ} {η : ℝ}
    (hmono : StrictMono μ) (hη : 1 ≤ η) (hmul : ∀ n : ℕ, μ (n + 1) ≤ η * μ n)
    {s r : ℕ} (hs_pos : 0 < μ s) (hsr : s ≤ r) :
    Real.log (μ (r + 1) / μ s) ≤ ∑ k ∈ Finset.Icc s r, growthDiff μ k / μ k ∧
      ∑ k ∈ Finset.Icc s r, growthDiff μ k / μ k ≤ η * Real.log (μ (r + 1) / μ s) := by
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  have hstep : ∀ k ∈ Finset.Icc s r,
      η⁻¹ * (growthDiff μ k / μ k) ≤ Real.log (μ (k + 1)) - Real.log (μ k) ∧
        Real.log (μ (k + 1)) - Real.log (μ k) ≤ growthDiff μ k / μ k := by
    intro k hk
    have hk_pos : 0 < μ k := lt_of_lt_of_le hs_pos (hmono.monotone (Finset.mem_Icc.mp hk).1)
    have hkle : μ k ≤ μ (k + 1) := (hmono (Nat.lt_succ_self k)).le
    have hk1_pos : 0 < μ (k + 1) := lt_trans hk_pos (hmono (Nat.lt_succ_self k))
    have hdiff_nn : 0 ≤ growthDiff μ k := sub_nonneg.mpr hkle
    have hnot0 : (0 : ℝ) ∉ uIcc (μ k) (μ (k + 1)) := notMem_uIcc_of_lt hk_pos hk1_pos
    have hint_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume (μ k) (μ (k + 1)) :=
      (continuousOn_inv₀.mono fun x hx ↦ ne_of_mem_of_not_mem hx hnot0).intervalIntegrable
    have hint_eval : ∫ x in μ k..μ (k + 1), x⁻¹ = Real.log (μ (k + 1)) - Real.log (μ k) := by
      rw [integral_inv_of_pos hk_pos hk1_pos, Real.log_div hk1_pos.ne' hk_pos.ne']
    have hupper : ∫ x in μ k..μ (k + 1), x⁻¹ ≤ growthDiff μ k / μ k := by
      have hmono_int := intervalIntegral.integral_mono_on hkle hint_inv intervalIntegrable_const
        fun x hx ↦ inv_anti₀ hk_pos hx.1
      simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, growthDiff_apply]
        using hmono_int
    have hlower_int : growthDiff μ k / μ (k + 1) ≤ ∫ x in μ k..μ (k + 1), x⁻¹ := by
      have hmono_int := intervalIntegral.integral_mono_on hkle intervalIntegrable_const hint_inv
        fun x hx ↦ inv_anti₀ (lt_of_lt_of_le hk_pos hx.1) hx.2
      simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, growthDiff_apply]
        using hmono_int
    have hinv_le : η⁻¹ * (μ k)⁻¹ ≤ (μ (k + 1))⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ hk1_pos (hmul k)
    have hlower : η⁻¹ * (growthDiff μ k / μ k) ≤ ∫ x in μ k..μ (k + 1), x⁻¹ :=
      (le_of_eq (by rw [div_eq_mul_inv]; ring :
        η⁻¹ * (growthDiff μ k / μ k) = growthDiff μ k * (η⁻¹ * (μ k)⁻¹))).trans
        ((mul_le_mul_of_nonneg_left hinv_le hdiff_nn).trans
          ((div_eq_mul_inv (growthDiff μ k) (μ (k + 1))).symm ▸ hlower_int))
    exact hint_eval ▸ ⟨hlower, hupper⟩
  have hr1_pos : 0 < μ (r + 1) :=
    lt_trans hs_pos (hmono (lt_of_le_of_lt hsr (Nat.lt_succ_self r)))
  have htel : ∑ k ∈ Finset.Icc s r, (Real.log (μ (k + 1)) - Real.log (μ k)) =
      Real.log (μ (r + 1) / μ s) := by
    rw [sum_Icc_sub (fun k ↦ Real.log (μ k)) hsr, Real.log_div hr1_pos.ne' hs_pos.ne']
  refine ⟨htel ▸ Finset.sum_le_sum fun k hk ↦ (hstep k hk).2, ?_⟩
  have hsum_lo : η⁻¹ * ∑ k ∈ Finset.Icc s r, growthDiff μ k / μ k ≤
      Real.log (μ (r + 1) / μ s) := by
    rw [Finset.mul_sum, ← htel]; exact Finset.sum_le_sum fun k hk ↦ (hstep k hk).1
  have hmul_lo := mul_le_mul_of_nonneg_left hsum_lo hη_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul] at hmul_lo

/-- Two-sided logarithmic integral-sum comparison estimate (`α = 1`) for every `s ≤ r`:
`log (μ_{r+1} / μ_s) ≤ ∑_{k=s}^r μ_k' / μ_k ≤ η * log (μ_{r+1} / μ_s)`. -/
theorem sum_growthDiff_div_bounds {μ : ℕ → ℝ} {η : ℝ}
    (hμ : IsGrowthRateWith μ η) {s r : ℕ} (hsr : s ≤ r) :
    Real.log (μ (r + 1) / μ s) ≤ ∑ k ∈ Finset.Icc s r, growthDiff μ k / μ k ∧
      ∑ k ∈ Finset.Icc s r, growthDiff μ k / μ k ≤ η * Real.log (μ (r + 1) / μ s) :=
  sum_growthDiff_div_bounds_of_pos_at hμ.strictMono hμ.one_le_eta hμ.mul_le (hμ.pos s) hsr

/-- Two-sided logarithmic integral-sum comparison estimate (`α = 1`) for `1 < s ≤ r`. -/
theorem lemma_estimates_log {μ : ℕ → ℝ} {η : ℝ} (hμ : IsGrowthRateWith μ η)
    {s r : ℕ} (hs : 1 < s) (hsr : s ≤ r) :
    Real.log (μ (r + 1) / μ s) ≤ ∑ k ∈ Finset.Icc s r, growthDiff μ k / μ k ∧
      ∑ k ∈ Finset.Icc s r, growthDiff μ k / μ k ≤ η * Real.log (μ (r + 1) / μ s) := by
  have hs_pos : 0 < μ s := lt_of_le_of_lt hμ.nonneg_zero (hμ.lt_of_lt (Nat.zero_lt_one.trans hs))
  exact sum_growthDiff_div_bounds_of_pos_at hμ.strictMono hμ.one_le_eta hμ.mul_le hs_pos hsr

/-- Upper integral-sum comparison estimate for nonnegative exponents `0 ≤ β`:
`∑_{k=s}^r μ_k^β μ_k' ≤ (μ_{r+1}^{β+1} - μ_s^{β+1}) / (β + 1)`. -/
theorem sum_rpow_mul_growthDiff_le_of_nonneg {μ : ℕ → ℝ} {β : ℝ}
    (hμ : IsGrowthRate μ) (hβ : 0 ≤ β) {s r : ℕ} (hsr : s ≤ r) :
    ∑ k ∈ Finset.Icc s r, μ k ^ β * growthDiff μ k ≤
      (μ (r + 1) ^ (β + 1) - μ s ^ (β + 1)) / (β + 1) := by
  have hstep : ∀ k : ℕ, μ k ^ β * growthDiff μ k ≤
      (μ (k + 1) ^ (β + 1) - μ k ^ (β + 1)) / (β + 1) := by
    intro k
    have hk_pos : 0 < μ k := hμ.pos k
    have hk1_pos : 0 < μ (k + 1) := hμ.pos (k + 1)
    have hkle : μ k ≤ μ (k + 1) := hμ.le_of_le (Nat.le_succ k)
    have hnot0 : (0 : ℝ) ∉ uIcc (μ k) (μ (k + 1)) := notMem_uIcc_of_lt hk_pos hk1_pos
    have hint_f : IntervalIntegrable (fun x : ℝ ↦ x ^ β) volume (μ k) (μ (k + 1)) :=
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (ne_of_mem_of_not_mem hx hnot0)).intervalIntegrable
    have hint_eval : ∫ x in μ k..μ (k + 1), x ^ β =
        (μ (k + 1) ^ (β + 1) - μ k ^ (β + 1)) / (β + 1) :=
      integral_rpow (a := μ k) (b := μ (k + 1)) (r := β) (Or.inl (by linarith))
    have hmono := intervalIntegral.integral_mono_on hkle intervalIntegrable_const hint_f
      fun x hx ↦ Real.rpow_le_rpow hk_pos.le hx.1 hβ
    rw [← hint_eval]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, growthDiff_apply]
      using hmono
  have htel : ∑ k ∈ Finset.Icc s r, (μ (k + 1) ^ (β + 1) - μ k ^ (β + 1)) / (β + 1) =
      (μ (r + 1) ^ (β + 1) - μ s ^ (β + 1)) / (β + 1) := by
    simpa only [sub_div] using sum_Icc_sub (fun k ↦ μ k ^ (β + 1) / (β + 1)) hsr
  exact htel ▸ Finset.sum_le_sum fun k _ ↦ hstep k

end Papers.arxiv_2410_13697
