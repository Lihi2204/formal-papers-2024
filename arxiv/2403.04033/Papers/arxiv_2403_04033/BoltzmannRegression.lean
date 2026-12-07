module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.Defs
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Decision.OnlineRegret.Hedge
import PaperLib.Probability.Martingale.Concentration
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Option
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Baseline-Anchored Boltzmann Multinomial Logistic Regression

Formalizes the baseline-anchored multinomial Boltzmann logistic feedback model and its
reduction from multinomial logistic regret to simultaneous squared-error guarantees across
`m` constraints (`sec_extensions.tex:20-22`) for Karthik Sridharan and Seung Won Wilson Yoo,
*"Online Learning with Unknown Constraints"* (`arXiv:2403.04033v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2403_04033.anchoredBoltzmannProb`,
  `Papers.arxiv_2403_04033.anchoredBoltzmannLogPart`,
  `Papers.arxiv_2403_04033.anchoredBoltzmannPMF`,
  `Papers.arxiv_2403_04033.anchoredBoltzmannLoss`
- `Papers.arxiv_2403_04033.anchoredBoltzmann_bregman_ge`,
  `Papers.arxiv_2403_04033.anchoredBoltzmannRegret_to_sqError_prob_ge`
- `Papers.arxiv_2403_04033.exists_nontrivial_boltzmannRegression_witness_fin2`
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### Part 2: Baseline-Anchored Boltzmann Multinomial Logistic Regression -/

/-- Baseline-anchored Boltzmann probability `exp (z i) / (1 + ∑ j, exp (z j))`. -/
noncomputable def anchoredBoltzmannProb {m : ℕ} (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (z i) / (1 + ∑ j : Fin m, Real.exp (z j))

/-- Definitional expansion of `anchoredBoltzmannProb`. -/
theorem anchoredBoltzmannProb_def {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    anchoredBoltzmannProb z i = Real.exp (z i) / (1 + ∑ j : Fin m, Real.exp (z j)) := by rfl

/-- Baseline reference-category probability `1 / (1 + ∑ j, exp (z j))` for logit `0`. -/
noncomputable def anchoredBoltzmannBaseProb {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  1 / (1 + ∑ j : Fin m, Real.exp (z j))

/-- Definitional expansion of `anchoredBoltzmannBaseProb`. -/
theorem anchoredBoltzmannBaseProb_def {m : ℕ} (z : Fin m → ℝ) :
    anchoredBoltzmannBaseProb z = 1 / (1 + ∑ j : Fin m, Real.exp (z j)) := by rfl

/-- Baseline-anchored log-partition function `log (1 + ∑ j, exp (z j))`. -/
noncomputable def anchoredBoltzmannLogPart {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  Real.log (1 + ∑ j : Fin m, Real.exp (z j))

/-- Definitional expansion of `anchoredBoltzmannLogPart`. -/
theorem anchoredBoltzmannLogPart_def {m : ℕ} (z : Fin m → ℝ) :
    anchoredBoltzmannLogPart z = Real.log (1 + ∑ j : Fin m, Real.exp (z j)) := by rfl

private lemma one_add_sum_exp_pos {m : ℕ} (z : Fin m → ℝ) :
    0 < 1 + ∑ j : Fin m, Real.exp (z j) := by
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m)))
    fun j _ ↦ (Real.exp_pos (z j)).le]

/-- Every `anchoredBoltzmannProb z i` is strictly positive. -/
theorem anchoredBoltzmannProb_pos {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    0 < anchoredBoltzmannProb z i := div_pos (Real.exp_pos (z i)) (one_add_sum_exp_pos z)

/-- Every `anchoredBoltzmannProb z i` is nonnegative. -/
theorem anchoredBoltzmannProb_nonneg {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    0 ≤ anchoredBoltzmannProb z i := (anchoredBoltzmannProb_pos z i).le

/-- `anchoredBoltzmannBaseProb z` is strictly positive. -/
theorem anchoredBoltzmannBaseProb_pos {m : ℕ} (z : Fin m → ℝ) :
    0 < anchoredBoltzmannBaseProb z := div_pos zero_lt_one (one_add_sum_exp_pos z)

/-- The baseline and constraint probabilities sum to `1`. -/
@[simp]
theorem anchoredBoltzmannBaseProb_add_sum {m : ℕ} (z : Fin m → ℝ) :
    anchoredBoltzmannBaseProb z + ∑ i : Fin m, anchoredBoltzmannProb z i = 1 := by
  rw [anchoredBoltzmannBaseProb_def]; simp_rw [anchoredBoltzmannProb_def]
  rw [← Finset.sum_div, ← add_div]; exact div_self (one_add_sum_exp_pos z).ne'

/-- The sum of `anchoredBoltzmannProb z i` over `i : Fin m` is strictly less than `1`. -/
theorem sum_anchoredBoltzmannProb_lt_one {m : ℕ} (z : Fin m → ℝ) :
    ∑ i : Fin m, anchoredBoltzmannProb z i < 1 := by
  linarith [anchoredBoltzmannBaseProb_pos z, anchoredBoltzmannBaseProb_add_sum z]

/-- Every `anchoredBoltzmannProb z i` is strictly less than `1`. -/
theorem anchoredBoltzmannProb_lt_one {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    anchoredBoltzmannProb z i < 1 :=
  (Finset.single_le_sum (fun j _ ↦ anchoredBoltzmannProb_nonneg z j)
    (Finset.mem_univ i)).trans_lt (sum_anchoredBoltzmannProb_lt_one z)

/-- Probability mass function on `Option (Fin m)` assigning `none` the `0`-logit baseline mass and
`some i` the Boltzmann mass `anchoredBoltzmannProb z i` (`sec_extensions.tex:21`). -/
noncomputable def anchoredBoltzmannPMF {m : ℕ} (z : Fin m → ℝ) : PMF (Option (Fin m)) :=
  PMF.ofFintype
    (fun y ↦ ENNReal.ofReal (y.elim (anchoredBoltzmannBaseProb z) (anchoredBoltzmannProb z)))
    (by
      have huniv : (Finset.univ : Finset (Option (Fin m))) =
          (Finset.univ : Finset (Fin m)).insertNone := by ext x; cases x <;> simp
      rw [huniv, Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ anchoredBoltzmannProb_nonneg z i),
        ← ENNReal.ofReal_add (anchoredBoltzmannBaseProb_pos z).le
          (Finset.sum_nonneg fun i _ ↦ anchoredBoltzmannProb_nonneg z i),
        anchoredBoltzmannBaseProb_add_sum z, ENNReal.ofReal_one])

/-- Evaluation of `anchoredBoltzmannPMF` at `none`. -/
@[simp]
theorem anchoredBoltzmannPMF_none {m : ℕ} (z : Fin m → ℝ) :
    anchoredBoltzmannPMF z none = ENNReal.ofReal (anchoredBoltzmannBaseProb z) := by
  rw [anchoredBoltzmannPMF, PMF.ofFintype_apply]; rfl

/-- Evaluation of `anchoredBoltzmannPMF` at `some i`. -/
@[simp]
theorem anchoredBoltzmannPMF_some {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    anchoredBoltzmannPMF z (some i) = ENNReal.ofReal (anchoredBoltzmannProb z i) := by
  rw [anchoredBoltzmannPMF, PMF.ofFintype_apply]; rfl

/-- Multinomial logistic negative log-likelihood `anchoredBoltzmannLogPart z - y.elim 0 z`
(`sec_extensions.tex:21-22`). -/
noncomputable def anchoredBoltzmannLoss {m : ℕ} (z : Fin m → ℝ) (y : Option (Fin m)) : ℝ :=
  anchoredBoltzmannLogPart z - y.elim 0 z

/-- Definitional expansion of `anchoredBoltzmannLoss`. -/
theorem anchoredBoltzmannLoss_def {m : ℕ} (z : Fin m → ℝ) (y : Option (Fin m)) :
    anchoredBoltzmannLoss z y = anchoredBoltzmannLogPart z - y.elim 0 z := by rfl

/-- Evaluation of `anchoredBoltzmannLoss` at `none`. -/
@[simp]
theorem anchoredBoltzmannLoss_none {m : ℕ} (z : Fin m → ℝ) :
    anchoredBoltzmannLoss z none = anchoredBoltzmannLogPart z := by simp [anchoredBoltzmannLoss_def]

/-- Evaluation of `anchoredBoltzmannLoss` at `some i`. -/
@[simp]
theorem anchoredBoltzmannLoss_some {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    anchoredBoltzmannLoss z (some i) = anchoredBoltzmannLogPart z - z i := by
  simp [anchoredBoltzmannLoss_def]

/-- `anchoredBoltzmannLoss z y` is always nonnegative. -/
theorem anchoredBoltzmannLoss_nonneg {m : ℕ} (z : Fin m → ℝ) (y : Option (Fin m)) :
    0 ≤ anchoredBoltzmannLoss z y := by
  cases y with
  | none =>
      rw [anchoredBoltzmannLoss_none, anchoredBoltzmannLogPart_def]
      exact Real.log_nonneg (by linarith [one_add_sum_exp_pos z,
        (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m))) fun j _ ↦
          (Real.exp_pos (z j)).le)])
  | some i =>
      rw [anchoredBoltzmannLoss_some, anchoredBoltzmannLogPart_def, sub_nonneg]
      have hle : Real.exp (z i) ≤ 1 + ∑ j : Fin m, Real.exp (z j) := by
        linarith [Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (z j)).le) (Finset.mem_univ i)]
      calc z i = Real.log (Real.exp (z i)) := (Real.log_exp (z i)).symm
        _ ≤ Real.log (1 + ∑ j : Fin m, Real.exp (z j)) := Real.log_le_log (Real.exp_pos (z i)) hle

private lemma hasDerivAt_one_add_sum_exp {m : ℕ} (z v : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + ∑ j : Fin m, Real.exp (z j + t * v j))
      (∑ j : Fin m, Real.exp (z j + s * v j) * v j) s := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : ℝ ↦ Real.exp (z j + t * v j)) (Real.exp (z j + s * v j) * v j) s :=
    fun j _ ↦ by simpa using (((hasDerivAt_id s).mul_const (v j)).const_add (z j)).exp
  rw [show (fun t : ℝ ↦ 1 + ∑ j : Fin m, Real.exp (z j + t * v j)) =
      fun t ↦ 1 + (∑ j ∈ (Finset.univ : Finset (Fin m)),
        fun t' : ℝ ↦ Real.exp (z j + t' * v j)) t from funext fun _ ↦ by simp]
  exact (HasDerivAt.sum hterm).const_add 1

private lemma hasDerivAt_anchoredBoltzmannLine_first {m : ℕ} (z v : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ anchoredBoltzmannLogPart (fun i ↦ z i + t * v i))
      (∑ i : Fin m, anchoredBoltzmannProb (fun j ↦ z j + s * v j) i * v i) s := by
  simp_rw [anchoredBoltzmannLogPart_def]
  have hlog :=
    (hasDerivAt_one_add_sum_exp z v s).log (one_add_sum_exp_pos (fun j ↦ z j + s * v j)).ne'
  convert hlog using 1; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [anchoredBoltzmannProb_def, mul_div_right_comm]

private lemma hasDerivAt_anchoredBoltzmannLine_second {m : ℕ} (z v : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ i : Fin m, anchoredBoltzmannProb (fun j ↦ z j + t * v j) i * v i)
      ((∑ i : Fin m, anchoredBoltzmannProb (fun j ↦ z j + s * v j) i * v i ^ 2) -
        (∑ i : Fin m, anchoredBoltzmannProb (fun j ↦ z j + s * v j) i * v i) ^ 2) s := by
  let D : ℝ → ℝ := fun t ↦ 1 + ∑ j : Fin m, Real.exp (z j + t * v j)
  let D' : ℝ := ∑ j : Fin m, Real.exp (z j + s * v j) * v j
  have hD : HasDerivAt D D' s := hasDerivAt_one_add_sum_exp z v s
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : ℝ ↦ anchoredBoltzmannProb (fun j ↦ z j + t * v j) i * v i)
        ((anchoredBoltzmannProb (fun j ↦ z j + s * v j) i * v i -
          anchoredBoltzmannProb (fun j ↦ z j + s * v j) i *
            (∑ j : Fin m, anchoredBoltzmannProb (fun j' ↦ z j' + s * v j') j * v j)) *
          v i) s := fun i _ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (z i + t * v i))
        (Real.exp (z i + s * v i) * v i) s := by
      simpa using (((hasDerivAt_id s).mul_const (v i)).const_add (z i)).exp
    have hD_ne : D s ≠ 0 := (one_add_sum_exp_pos (fun j ↦ z j + s * v j)).ne'
    simp_rw [anchoredBoltzmannProb_def]
    convert (hexp.div hD hD_ne).mul_const (v i) using 1
    have hD'_eq : D' / D s =
        ∑ j : Fin m, Real.exp (z j + s * v j) / (1 + ∑ j' : Fin m, Real.exp (z j' + s * v j')) *
          v j := by
      dsimp only [D', D]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_div_right_comm]
    rw [← hD'_eq]; dsimp only [D]; field_simp [hD_ne]
  rw [show (fun t : ℝ ↦ ∑ i : Fin m, anchoredBoltzmannProb (fun j ↦ z j + t * v j) i * v i) =
      ∑ i ∈ (Finset.univ : Finset (Fin m)),
        fun t : ℝ ↦ anchoredBoltzmannProb (fun j ↦ z j + t * v j) i * v i from
      funext fun _ ↦ by simp]
  convert HasDerivAt.sum hp using 1
  simp only [sub_mul, Finset.sum_sub_distrib]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Bregman / Strong-Convexity Lower Bound (`sec_extensions.tex:21-22`)**: on `[-B, B]^m`,
`anchoredBoltzmannLogPart` is `lam`-strongly convex with modulus
`lam = exp (-B) / (1 + m * exp B) ^ 2 > 0`. -/
theorem anchoredBoltzmann_bregman_ge {m : ℕ} {B : ℝ} {z z' : Fin m → ℝ}
    (hz : ∀ i, z i ∈ Set.Icc (-B) B) (hz' : ∀ i, z' i ∈ Set.Icc (-B) B) :
    (Real.exp (-B) / (1 + (m : ℝ) * Real.exp B) ^ 2) / 2 *
        ∑ i : Fin m, (z' i - z i) ^ 2 ≤
      anchoredBoltzmannLogPart z' - anchoredBoltzmannLogPart z -
        ∑ i : Fin m, anchoredBoltzmannProb z i * (z' i - z i) := by
  let v : Fin m → ℝ := fun i ↦ z' i - z i
  let zLine : ℝ → Fin m → ℝ := fun s i ↦ z i + s * v i
  let lam : ℝ := Real.exp (-B) / (1 + (m : ℝ) * Real.exp B) ^ 2
  let M : ℝ := lam * ∑ i : Fin m, v i ^ 2
  let g : ℝ → ℝ := fun s ↦ anchoredBoltzmannLogPart (zLine s)
  let g' : ℝ → ℝ := fun s ↦ ∑ i : Fin m, anchoredBoltzmannProb (zLine s) i * v i
  let g'' : ℝ → ℝ := fun s ↦ (∑ i : Fin m, anchoredBoltzmannProb (zLine s) i * v i ^ 2) - g' s ^ 2
  have hg : ∀ s, HasDerivAt g (g' s) s := hasDerivAt_anchoredBoltzmannLine_first z v
  have hg' : ∀ s, HasDerivAt g' (g'' s) s := hasDerivAt_anchoredBoltzmannLine_second z v
  have hcurv : ∀ s ∈ Set.Icc (0 : ℝ) 1, M ≤ g'' s := fun s hs ↦ by
    let p : Fin m → ℝ := anchoredBoltzmannProb (zLine s)
    let p0 : ℝ := anchoredBoltzmannBaseProb (zLine s)
    have hcs : g' s ^ 2 ≤ (∑ i : Fin m, p i) * (∑ i : Fin m, p i * v i ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
        (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (p i) * v i)
      have h1 : (∑ i : Fin m, Real.sqrt (p i) * (Real.sqrt (p i) * v i)) = g' s :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt (anchoredBoltzmannProb_nonneg (zLine s) i)]
      have h2 : (∑ i : Fin m, Real.sqrt (p i) ^ 2) = ∑ i : Fin m, p i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (anchoredBoltzmannProb_nonneg (zLine s) i)
      have h3 : (∑ i : Fin m, (Real.sqrt (p i) * v i) ^ 2) = ∑ i : Fin m, p i * v i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_pow, Real.sq_sqrt (anchoredBoltzmannProb_nonneg (zLine s) i)]
      rw [h1, h2, h3] at hsq; exact hsq
    have hsum_p : (∑ i : Fin m, p i) = 1 - p0 := by
      linarith [anchoredBoltzmannBaseProb_add_sum (zLine s)]
    have hgap : p0 * (∑ i : Fin m, p i * v i ^ 2) ≤ g'' s := by
      dsimp only [g'']; rw [hsum_p] at hcs; linarith
    have hzLine_bdd : ∀ j : Fin m, zLine s j ∈ Set.Icc (-B) B := fun j ↦
      ⟨by dsimp only [zLine, v]; nlinarith [(hz j).1, (hz' j).1, hs.1, hs.2],
       by dsimp only [zLine, v]; nlinarith [(hz j).2, (hz' j).2, hs.1, hs.2]⟩
    have hden_le : 1 + ∑ j : Fin m, Real.exp (zLine s j) ≤ 1 + (m : ℝ) * Real.exp B := by
      simpa [Finset.card_fin] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
        fun j _ ↦ Real.exp_le_exp.mpr (hzLine_bdd j).2
    have hden_pos : 0 < 1 + ∑ j : Fin m, Real.exp (zLine s j) := one_add_sum_exp_pos (zLine s)
    have hdenB_pos : 0 < 1 + (m : ℝ) * Real.exp B := by positivity
    have hp0_ge : 1 / (1 + (m : ℝ) * Real.exp B) ≤ p0 := by
      dsimp only [p0]; rw [anchoredBoltzmannBaseProb_def]
      exact one_div_le_one_div_of_le hden_pos hden_le
    have hpi_ge : ∀ i : Fin m, Real.exp (-B) / (1 + (m : ℝ) * Real.exp B) ≤ p i := fun i ↦ by
      dsimp only [p]; rw [anchoredBoltzmannProb_def]
      exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (hzLine_bdd i).1) hden_pos hden_le
    have hprod_ge : ∀ i : Fin m, lam ≤ p0 * p i := fun i ↦
      (show lam = 1 / (1 + (m : ℝ) * Real.exp B) *
          (Real.exp (-B) / (1 + (m : ℝ) * Real.exp B)) by
        dsimp only [lam]; rw [div_mul_div_comm, one_mul, ← sq]).trans_le
        (mul_le_mul hp0_ge (hpi_ge i) (div_nonneg (Real.exp_pos (-B)).le hdenB_pos.le)
          (anchoredBoltzmannBaseProb_pos _).le)
    calc M = ∑ i : Fin m, lam * v i ^ 2 := by dsimp only [M]; rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin m, (p0 * p i) * v i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hprod_ge i) (sq_nonneg _)
      _ = p0 * (∑ i : Fin m, p i * v i ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ g'' s := hgap
  let h1 : ℝ → ℝ := fun s ↦ g' s - g' 0 - M * s
  have hh1_deriv : ∀ s, HasDerivAt h1 (g'' s - M) s := fun s ↦ by
    convert ((hg' s).sub (hasDerivAt_const s (g' 0))).sub
      (by simpa using (hasDerivAt_id s).const_mul M) using 1; simp
  have hh1_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h1 s := fun s hs ↦ by
    have hmono : MonotoneOn h1 (Set.Icc (0 : ℝ) 1) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc 0 1)
      (Differentiable.continuous fun s ↦ (hh1_deriv s).differentiableAt).continuousOn
      (fun s _ ↦ (hh1_deriv s).hasDerivWithinAt)
      (fun s hsi ↦ sub_nonneg.mpr (hcurv s (interior_subset hsi)))
    simpa [h1] using hmono ⟨le_rfl, zero_le_one⟩ hs hs.1
  let h0 : ℝ → ℝ := fun s ↦ g s - g 0 - g' 0 * s - M / 2 * s ^ 2
  have hh0_deriv : ∀ s, HasDerivAt h0 (h1 s) s := fun s ↦ by
    have hm2 : HasDerivAt (fun t : ℝ ↦ M / 2 * t ^ 2) (M * s) s := by
      convert ((hasDerivAt_pow 2 s).const_mul (M / 2)) using 1; ring
    convert (((hg s).sub (hasDerivAt_const s (g 0))).sub
      (by simpa using (hasDerivAt_id s).const_mul (g' 0))).sub hm2 using 1; dsimp only [h1]; simp
  have hh0_mono : MonotoneOn h0 (Set.Icc (0 : ℝ) 1) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 1) (Differentiable.continuous fun s ↦ (hh0_deriv s).differentiableAt).continuousOn
    (fun s _ ↦ (hh0_deriv s).hasDerivWithinAt) (fun s hs ↦ hh1_nn s (interior_subset hs))
  have h01 := hh0_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hz0 : zLine 0 = z := funext fun i ↦ by simp [zLine]
  have hz1 : zLine 1 = z' := funext fun i ↦ by simp [zLine, v]
  have h00 : h0 0 = 0 := by simp [h0]
  have h01' : h0 1 = anchoredBoltzmannLogPart z' - anchoredBoltzmannLogPart z -
      ∑ i : Fin m, anchoredBoltzmannProb z i * (z' i - z i) - M / 2 := by
    dsimp only [h0, g, g']; rw [hz0, hz1]; simp [v]
  linarith

/-- Cumulative baseline-anchored multinomial logistic regret oracle guarantee over `G`. -/
def SatisfiesAnchoredBoltzmannRegretOracle {Ω A X : Type*} {m : ℕ}
    (G : Set (Fin m → A × X → ℝ)) (T : ℕ) (a : ℕ → Ω → A) (x : ℕ → Ω → X)
    (zHat : Fin m → ℕ → Ω → ℝ) (yObs : ℕ → Ω → Option (Fin m)) (regPhi : ℝ) : Prop :=
  ∀ ω, (∑ t ∈ Finset.range T, anchoredBoltzmannLoss (fun i ↦ zHat i t ω) (yObs t ω)) -
    sInf ((fun f : Fin m → A × X → ℝ ↦
      ∑ t ∈ Finset.range T, anchoredBoltzmannLoss (fun i ↦ f i (a t ω, x t ω)) (yObs t ω)) ''
      G) ≤ regPhi

/-- Definitional expansion of `SatisfiesAnchoredBoltzmannRegretOracle`. -/
theorem satisfiesAnchoredBoltzmannRegretOracle_def {Ω A X : Type*} {m : ℕ}
    (G : Set (Fin m → A × X → ℝ)) (T : ℕ) (a : ℕ → Ω → A) (x : ℕ → Ω → X)
    (zHat : Fin m → ℕ → Ω → ℝ) (yObs : ℕ → Ω → Option (Fin m)) (regPhi : ℝ) :
    SatisfiesAnchoredBoltzmannRegretOracle G T a x zHat yObs regPhi =
      (∀ ω, (∑ t ∈ Finset.range T, anchoredBoltzmannLoss (fun i ↦ zHat i t ω) (yObs t ω)) -
        sInf ((fun f : Fin m → A × X → ℝ ↦
          ∑ t ∈ Finset.range T, anchoredBoltzmannLoss (fun i ↦ f i (a t ω, x t ω)) (yObs t ω)) ''
          G) ≤ regPhi) := by rfl

/-- Characterization of `SatisfiesAnchoredBoltzmannRegretOracle`. -/
@[simp]
theorem satisfiesAnchoredBoltzmannRegretOracle_iff {Ω A X : Type*} {m : ℕ}
    {G : Set (Fin m → A × X → ℝ)} {T : ℕ} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {zHat : Fin m → ℕ → Ω → ℝ} {yObs : ℕ → Ω → Option (Fin m)} {regPhi : ℝ} :
    SatisfiesAnchoredBoltzmannRegretOracle G T a x zHat yObs regPhi ↔
      ∀ ω, (∑ t ∈ Finset.range T, anchoredBoltzmannLoss (fun i ↦ zHat i t ω) (yObs t ω)) -
        sInf ((fun f : Fin m → A × X → ℝ ↦
          ∑ t ∈ Finset.range T, anchoredBoltzmannLoss (fun i ↦ f i (a t ω, x t ω)) (yObs t ω)) ''
          G) ≤ regPhi := by rfl

private noncomputable def obsInd {Ω : Type*} {m : ℕ} (yObs : ℕ → Ω → Option (Fin m))
    (i : Fin m) (t : ℕ) (ω : Ω) : ℝ :=
  ({some i} : Set (Option (Fin m))).indicator (fun _ ↦ (1 : ℝ)) (yObs t ω)

private lemma obsInd_eq_ite {Ω : Type*} {m : ℕ} (yObs : ℕ → Ω → Option (Fin m))
    (i : Fin m) (t : ℕ) (ω : Ω) : obsInd yObs i t ω = if yObs t ω = some i then 1 else 0 := by
  simp [obsInd, Set.indicator_apply]

private lemma sum_obsInd_mul_eq_elim {m : ℕ} (y : Option (Fin m)) (u : Fin m → ℝ) :
    (∑ i : Fin m, (if y = some i then (1 : ℝ) else 0) * u i) = y.elim 0 u := by
  cases y with
  | none => simp
  | some i₀ => rw [Finset.sum_eq_single i₀] <;> simp +contextual [ne_comm]

private lemma sum_obsInd_mul_sq_eq {m : ℕ} (y : Option (Fin m)) (u : Fin m → ℝ) :
    (∑ i : Fin m, u i * (if y = some i then (1 : ℝ) else 0)) ^ 2 =
      ∑ i : Fin m, u i ^ 2 * (if y = some i then (1 : ℝ) else 0) := by
  cases y with
  | none => simp
  | some i₀ => rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀] <;> simp +contextual [ne_comm]

private lemma abs_sum_mul_obsInd_le {Ω : Type*} {m : ℕ} (yObs : ℕ → Ω → Option (Fin m)) (k : ℕ)
    (u : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i, |u i| ≤ C) (ω : Ω) :
    |∑ i : Fin m, u i * obsInd yObs i k ω| ≤ C := by
  simp_rw [obsInd_eq_ite, mul_comm (u _), sum_obsInd_mul_eq_elim]
  cases yObs k ω with
  | none => simpa
  | some i₀ => exact hu i₀

private lemma sum_abs_mul_le {m : ℕ} {c p : Fin m → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, |c i| ≤ C) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin m, p i ≤ 1) :
    |∑ i : Fin m, c i * p i| ≤ C := by
  calc |∑ i : Fin m, c i * p i| ≤ ∑ i : Fin m, |c i * p i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, |c i| * p i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hp i)]
    _ ≤ ∑ i : Fin m, C * p i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc i) (hp i)
    _ = C * ∑ i : Fin m, p i := (Finset.mul_sum _ _ _).symm
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hsum hC
    _ = C := mul_one C

private lemma anchoredBoltzmann_bregman_sum_le_martingale {Ω A X : Type*} {m : ℕ} {B : ℝ}
    {G : Set (Fin m → A × X → ℝ)} {fStar : Fin m → A × X → ℝ} {T : ℕ} {regPhi : ℝ}
    {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : Fin m → ℕ → Ω → ℝ} {yObs : ℕ → Ω → Option (Fin m)}
    (hfStar : fStar ∈ G) (hG_bdd : ∀ f ∈ G, ∀ i : Fin m, ∀ p, f i p ∈ Set.Icc (-B) B)
    (hzHat_bdd : ∀ i : Fin m, ∀ t < T, ∀ ω, zHat i t ω ∈ Set.Icc (-B) B)
    (horacle : SatisfiesAnchoredBoltzmannRegretOracle G T a x zHat yObs regPhi) (ω : Ω) :
    let lam := Real.exp (-B) / (1 + (m : ℝ) * Real.exp B) ^ 2
    lam / 2 * (∑ t ∈ Finset.range T, ∑ i : Fin m, (zHat i t ω - fStar i (a t ω, x t ω)) ^ 2) -
        regPhi ≤
      ∑ t ∈ Finset.range T, ∑ i : Fin m,
        (zHat i t ω - fStar i (a t ω, x t ω)) *
          (obsInd yObs i t ω - anchoredBoltzmannProb (fun j ↦ fStar j (a t ω, x t ω)) i) := by
  intro lam
  have hbdd : BddBelow ((fun f : Fin m → A × X → ℝ ↦
      ∑ t ∈ Finset.range T, anchoredBoltzmannLoss (fun i ↦ f i (a t ω, x t ω)) (yObs t ω)) ''
      G) :=
    ⟨0, by rintro _ ⟨f, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ anchoredBoltzmannLoss_nonneg _ _⟩
  have hinf_le := csInf_le hbdd ⟨fStar, hfStar, rfl⟩
  have hreg : ∑ t ∈ Finset.range T,
      (anchoredBoltzmannLoss (fun i ↦ zHat i t ω) (yObs t ω) -
        anchoredBoltzmannLoss (fun i ↦ fStar i (a t ω, x t ω)) (yObs t ω)) ≤ regPhi := by
    rw [Finset.sum_sub_distrib]; linarith [horacle ω]
  have hpw : ∀ t ∈ Finset.range T,
      lam / 2 * (∑ i : Fin m, (zHat i t ω - fStar i (a t ω, x t ω)) ^ 2) ≤
        (anchoredBoltzmannLoss (fun i ↦ zHat i t ω) (yObs t ω) -
          anchoredBoltzmannLoss (fun i ↦ fStar i (a t ω, x t ω)) (yObs t ω)) +
          ∑ i : Fin m, (zHat i t ω - fStar i (a t ω, x t ω)) *
            (obsInd yObs i t ω - anchoredBoltzmannProb (fun j ↦ fStar j (a t ω, x t ω)) i) := by
    intro t ht
    have hbreg := anchoredBoltzmann_bregman_ge
      (fun i ↦ hG_bdd fStar hfStar i (a t ω, x t ω))
      (fun i ↦ hzHat_bdd i t (Finset.mem_range.mp ht) ω)
    have hy_diff : (yObs t ω).elim 0 (fun i ↦ zHat i t ω) -
        (yObs t ω).elim 0 (fun i ↦ fStar i (a t ω, x t ω)) =
        ∑ i : Fin m, obsInd yObs i t ω * (zHat i t ω - fStar i (a t ω, x t ω)) := by
      simp_rw [obsInd_eq_ite, ← sum_obsInd_mul_eq_elim (yObs t ω), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsplit : ∑ i : Fin m, (zHat i t ω - fStar i (a t ω, x t ω)) *
          (obsInd yObs i t ω - anchoredBoltzmannProb (fun j ↦ fStar j (a t ω, x t ω)) i) =
        (∑ i : Fin m, obsInd yObs i t ω * (zHat i t ω - fStar i (a t ω, x t ω))) -
          ∑ i : Fin m, anchoredBoltzmannProb (fun j ↦ fStar j (a t ω, x t ω)) i *
            (zHat i t ω - fStar i (a t ω, x t ω)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [anchoredBoltzmannLoss_def]; linarith
  have hsum := Finset.sum_le_sum hpw
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum; linarith

private lemma anchoredBoltzmannTilt_properties {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam) :
    let θ := 3 * lam / (6 + 4 * B * lam)
    0 < θ ∧ θ * (4 * B) < 3 ∧ freedmanCumulant (4 * B) θ = lam / 4 * θ := by
  intro θ
  have hden : 0 < 6 + 4 * B * lam := by positivity
  have hθ : 0 < θ := div_pos (by positivity) hden
  have hθb : θ * (4 * B) < 3 := by
    dsimp only [θ]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith
  refine ⟨hθ, hθb, ?_⟩
  rw [freedmanCumulant_def]; dsimp only [θ]
  have h1 : 1 - 3 * lam / (6 + 4 * B * lam) * (4 * B) / 3 ≠ 0 := by linarith
  field_simp [hden.ne', h1]; ring

private lemma log_inv_lt_log_four_mul_log_ext {T : ℕ} {δ : ℝ} (hT : 3 ≤ T)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) : Real.log (δ⁻¹) < Real.log (4 * δ⁻¹ * Real.log T) := by
  have hT_real : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlog3 : 1 - (3 : ℝ)⁻¹ ≤ Real.log 3 := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hlogT : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT_real
  have h4logT : 1 < 4 * Real.log T := by linarith
  exact Real.log_lt_log (inv_pos.mpr hδ.1) (by nlinarith [inv_pos.mpr hδ.1])

private noncomputable def anchoredBoltzmannMartingale {Ω : Type*} {m : ℕ} (T : ℕ)
    (Δ : Fin m → ℕ → Ω → ℝ) (yObs : ℕ → Ω → Option (Fin m)) (pStar : Fin m → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n,
    if k < T then ∑ i : Fin m, Δ i k ω * (obsInd yObs i k ω - pStar i k ω) else 0

private lemma condExp_sum_mul_obsInd {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {m k : ℕ}
    {yObs : ℕ → Ω → Option (Fin m)} {c pStar : Fin m → Ω → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hc_meas : ∀ i : Fin m, Measurable[ℱ k] (c i)) (hc_abs : ∀ i : Fin m, ∀ ω, |c i ω| ≤ C)
    (hy_meas : ∀ i : Fin m, Measurable[ℱ (k + 1)] (obsInd yObs i k))
    (hcond : ∀ i : Fin m, P[obsInd yObs i k | ℱ k] =ᵐ[P] pStar i) :
    Integrable (fun ω ↦ ∑ i : Fin m, c i ω * obsInd yObs i k ω) P ∧
    P[fun ω ↦ ∑ i : Fin m, c i ω * obsInd yObs i k ω | ℱ k] =ᵐ[P]
      fun ω ↦ ∑ i : Fin m, c i ω * pStar i ω := by
  have hobs_int : ∀ i : Fin m, Integrable (obsInd yObs i k) P := fun i ↦
    Integrable.of_bound ((hy_meas i).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, obsInd_eq_ite]; split_ifs <;> norm_num)
  have hterm_int : ∀ i : Fin m, Integrable (fun ω ↦ c i ω * obsInd yObs i k ω) P := fun i ↦
    Integrable.of_bound (((hc_meas i).mono (ℱ.le k) le_rfl).mul
      ((hy_meas i).mono (ℱ.le (k + 1)) le_rfl)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hobs : |obsInd yObs i k ω| ≤ 1 := by rw [obsInd_eq_ite]; split_ifs <;> norm_num
        exact (mul_le_mul_of_nonneg_left hobs (abs_nonneg _)).trans
          (by rw [mul_one]; exact hc_abs i ω))
  have hall_pull := (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ ↦
    condExp_mul_of_stronglyMeasurable_left (m := ℱ k)
      ((hc_meas i).stronglyMeasurable (β := ℝ)) (hterm_int i) (hobs_int i)
  have hall_cond := (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ ↦ hcond i
  refine ⟨integrable_finsetSum _ fun i _ ↦ hterm_int i, ?_⟩
  filter_upwards [condExp_finsetSum (s := Finset.univ)
    (f := fun i ω ↦ c i ω * obsInd yObs i k ω) (fun i _ ↦ hterm_int i) (ℱ k),
    hall_pull, hall_cond] with ω hsc hp hc
  have hfun : (fun ω' ↦ ∑ i : Fin m, c i ω' * obsInd yObs i k ω') =
      ∑ i : Fin m, fun ω' ↦ c i ω' * obsInd yObs i k ω' := by ext ω'; simp [Finset.sum_apply]
  change P[fun ω' ↦ ∑ i : Fin m, c i ω' * obsInd yObs i k ω' | ℱ k] ω = _
  rw [hfun]
  have hsc' : P[∑ i : Fin m, fun ω' ↦ c i ω' * obsInd yObs i k ω' | ℱ k] ω =
      ∑ i : Fin m, P[fun ω' ↦ c i ω' * obsInd yObs i k ω' | ℱ k] ω := by
    simpa [Finset.sum_apply] using hsc
  rw [hsc']
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show (fun ω' ↦ c i ω' * obsInd yObs i k ω') = c i * obsInd yObs i k from rfl,
    hp i hi, Pi.mul_apply, hc i hi]

private lemma anchoredBoltzmannMartingale_spec
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) {m T : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {Δ : Fin m → ℕ → Ω → ℝ} {yObs : ℕ → Ω → Option (Fin m)} {pStar : Fin m → ℕ → Ω → ℝ}
    (hΔ_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ t] (Δ i t))
    (hp_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ t] (pStar i t))
    (hy_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ (t + 1)] (obsInd yObs i t))
    (hΔ_abs : ∀ i : Fin m, ∀ t < T, ∀ ω, |Δ i t ω| ≤ 2 * B)
    (hp_nn : ∀ i : Fin m, ∀ t < T, ∀ ω, 0 ≤ pStar i t ω)
    (hp_sum : ∀ t < T, ∀ ω, ∑ i : Fin m, pStar i t ω ≤ 1)
    (hcond : ∀ i : Fin m, ∀ t < T, P[obsInd yObs i t | ℱ t] =ᵐ[P] pStar i t) :
    let M := anchoredBoltzmannMartingale T Δ yObs pStar
    Supermartingale M ℱ P ∧ M 0 =ᵐ[P] 0 ∧ (∀ n, MemLp (M n) 2 P) ∧
      (∀ k, ∀ᵐ ω ∂P, M (k + 1) ω - M k ω ≤ 4 * B) ∧
      ∀ᵐ ω ∂P,
        predictableQuadVariation M ℱ P T ω ≤ ∑ t ∈ Finset.range T, ∑ i : Fin m, Δ i t ω ^ 2 := by
  intro M
  let X : ℕ → Ω → ℝ := fun k ω ↦ ∑ i : Fin m, Δ i k ω * obsInd yObs i k ω
  let μX : ℕ → Ω → ℝ := fun k ω ↦ ∑ i : Fin m, Δ i k ω * pStar i k ω
  let D : ℕ → Ω → ℝ := fun k ω ↦ if k < T then X k ω - μX k ω else 0
  have hM_step : ∀ k, M (k + 1) = M k + D k := fun k ↦ funext fun ω ↦ by
    simp [M, anchoredBoltzmannMartingale, D, X, μX, Finset.sum_range_succ,
      ← Finset.sum_sub_distrib, mul_sub]
  have hM_eq_sum : ∀ n ω, M n ω = ∑ k ∈ Finset.range n, D k ω := fun n ω ↦ by
    induction n with
    | zero => simp [M, anchoredBoltzmannMartingale]
    | succ k ih => rw [hM_step k, Pi.add_apply, ih, Finset.sum_range_succ]
  have hμ_meas : ∀ k < T, Measurable[ℱ k] (μX k) := fun k hk ↦
    Finset.measurable_sum _ fun i _ ↦ (hΔ_meas i k hk).mul (hp_meas i k hk)
  have hX_bdd : ∀ k < T, ∀ ω, |X k ω| ≤ 2 * B := fun k hk ω ↦
    abs_sum_mul_obsInd_le yObs k (fun i ↦ Δ i k ω) (by positivity) (fun i ↦ hΔ_abs i k hk ω) ω
  have hμ_bdd : ∀ k < T, ∀ ω, |μX k ω| ≤ 2 * B := fun k hk ω ↦
    sum_abs_mul_le (by positivity) (fun i ↦ hΔ_abs i k hk ω)
      (fun i ↦ hp_nn i k hk ω) (hp_sum k hk ω)
  have hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := fun k ↦ by
    by_cases hk : k < T
    · rw [show D k = X k - μX k from funext fun ω ↦ by simp [D, hk]]
      exact ((Finset.measurable_sum _ fun i _ ↦
        ((hΔ_meas i k hk).mono (ℱ.mono (Nat.le_succ k)) le_rfl).mul (hy_meas i k hk)).sub
        ((hμ_meas k hk).mono (ℱ.mono (Nat.le_succ k)) le_rfl)).stronglyMeasurable
    · rw [show D k = 0 from funext fun ω ↦ by simp [D, hk]]; exact stronglyMeasurable_zero
  have hD_abs : ∀ k ω, |D k ω| ≤ 4 * B := fun k ω ↦ by
    by_cases hk : k < T
    · simp only [D, hk, ↓reduceIte]
      exact ((abs_sub (X k ω) (μX k ω)).trans (add_le_add (hX_bdd k hk ω) (hμ_bdd k hk ω))).trans_eq
        (by ring)
    · simp only [D, hk, ↓reduceIte, abs_zero]; positivity
  have hadp : StronglyAdapted ℱ M := fun n ↦ by
    induction n with
    | zero =>
        rw [show M 0 = 0 from funext fun ω ↦ by simp [M, anchoredBoltzmannMartingale]]
        exact stronglyMeasurable_zero
    | succ k ih => rw [hM_step k]; exact (ih.mono (ℱ.mono (Nat.le_succ k))).add (hD_meas k)
  have hL2 : ∀ n, MemLp (M n) 2 P := fun n ↦ by
    refine MemLp.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable (n * (4 * B))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    calc ‖M n ω‖ = ‖∑ k ∈ Finset.range n, D k ω‖ := by rw [hM_eq_sum n ω]
      _ ≤ ∑ k ∈ Finset.range n, ‖D k ω‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, (4 * B) :=
          Finset.sum_le_sum fun k _ ↦ by rw [Real.norm_eq_abs]; exact hD_abs k ω
      _ = n * (4 * B) := by simp
  have hintM : ∀ n, Integrable (M n) P := fun n ↦ (hL2 n).integrable (by norm_num)
  have hintD : ∀ k, Integrable (D k) P := fun k ↦
    Integrable.of_bound ((hD_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable (4 * B)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hD_abs k ω)
  have hlin1 : ∀ k (hk : k < T), Integrable (X k) P ∧ P[X k | ℱ k] =ᵐ[P] μX k := fun k hk ↦
    condExp_sum_mul_obsInd P ℱ (by positivity) (fun i ↦ hΔ_meas i k hk)
      (fun i ω ↦ hΔ_abs i k hk ω) (fun i ↦ hy_meas i k hk) (fun i ↦ hcond i k hk)
  have hM : Supermartingale M ℱ P := by
    refine supermartingale_nat hadp hintM fun k ↦ ?_
    rw [hM_step k]
    have hMk : P[M k | ℱ k] = M k := condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintM k)
    have hDk_zero : P[D k | ℱ k] =ᵐ[P] 0 := by
      by_cases hk : k < T
      · have hμ_int : Integrable (μX k) P := integrable_condExp.congr (hlin1 k hk).2
        have hμ_ce : P[μX k | ℱ k] = μX k :=
          condExp_of_stronglyMeasurable (ℱ.le k) (hμ_meas k hk).stronglyMeasurable hμ_int
        rw [show D k = X k - μX k from funext fun ω ↦ by simp [D, hk]]
        filter_upwards [condExp_sub (hlin1 k hk).1 hμ_int (ℱ k), (hlin1 k hk).2] with ω hs hx
        have hs' : P[X k - μX k | ℱ k] ω = P[X k | ℱ k] ω - P[μX k | ℱ k] ω := hs
        change P[X k - μX k | ℱ k] ω = 0; rw [hs', hx, hμ_ce, sub_self]
      · rw [show D k = 0 from funext fun ω ↦ by simp [D, hk], condExp_zero]
    filter_upwards [condExp_add (hintM k) (hintD k) (ℱ k), hDk_zero] with ω ha hd
    simp only [Pi.add_apply, Pi.zero_apply] at ha hd ⊢; linarith [congrFun hMk ω]
  have hM0 : M 0 =ᵐ[P] 0 :=
    Filter.Eventually.of_forall fun ω ↦ by simp [M, anchoredBoltzmannMartingale]
  have hb : ∀ k, ∀ᵐ ω ∂P, M (k + 1) ω - M k ω ≤ 4 * B := fun k ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [show M (k + 1) ω - M k ω = D k ω by rw [hM_step k]; simp]
      exact (le_abs_self _).trans (hD_abs k ω)
  have hqv_step : ∀ k < T,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ ∑ i : Fin m, Δ i k ω ^ 2 := by
    intro k hk
    let X2 : Ω → ℝ := fun ω' ↦ ∑ i : Fin m, Δ i k ω' ^ 2 * obsInd yObs i k ω'
    have hX2_spec := condExp_sum_mul_obsInd P ℱ (C := (2 * B) ^ 2) (by positivity)
      (fun i ↦ (hΔ_meas i k hk).pow_const 2) (fun i ω' ↦ by
        rw [abs_pow]; nlinarith [hΔ_abs i k hk ω', abs_nonneg (Δ i k ω')])
      (fun i ↦ hy_meas i k hk) (fun i ↦ hcond i k hk)
    have h2μX_int : Integrable (fun ω' ↦ 2 * μX k ω' * X k ω') P :=
      Integrable.of_bound ((measurable_const.mul ((hμ_meas k hk).mono (ℱ.le k) le_rfl)).mul
        (Finset.measurable_sum _ fun i _ ↦ ((hΔ_meas i k hk).mono (ℱ.le k) le_rfl).mul
          ((hy_meas i k hk).mono (ℱ.le (k + 1)) le_rfl))).aestronglyMeasurable
        (2 * (2 * B) * (2 * B)) (Filter.Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hμ_bdd k hk ω') (by norm_num))
            (hX_bdd k hk ω') (abs_nonneg _) (by positivity))
    have hμX2_int : Integrable (fun ω' ↦ μX k ω' ^ 2) P :=
      Integrable.of_bound (((hμ_meas k hk).pow_const 2).mono (ℱ.le k) le_rfl).aestronglyMeasurable
        ((2 * B) ^ 2) (Filter.Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_abs (μX k ω'), hμ_bdd k hk ω', abs_nonneg (μX k ω')])
    have hce_2μX : P[fun ω' ↦ 2 * μX k ω' * X k ω' | ℱ k] =ᵐ[P] fun ω ↦ 2 * μX k ω ^ 2 := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ k)
        (f := fun ω' ↦ 2 * μX k ω') (g := X k)
        (((hμ_meas k hk).const_mul 2).stronglyMeasurable (β := ℝ))
        (by convert h2μX_int using 1) (hlin1 k hk).1
      filter_upwards [hpull, (hlin1 k hk).2] with ω hp hcx
      rw [show (fun ω' ↦ 2 * μX k ω' * X k ω') = (fun ω' ↦ 2 * μX k ω') * X k by
        ext ω'; simp [mul_assoc]]
      change P[(fun ω' ↦ 2 * μX k ω') * X k | ℱ k] ω = _ at hp
      rw [hp, Pi.mul_apply, hcx]; ring
    have hce_μX2 : P[fun ω' ↦ μX k ω' ^ 2 | ℱ k] = fun ω' ↦ μX k ω' ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le k)
        ((hμ_meas k hk).pow_const 2).stronglyMeasurable hμX2_int
    have hnorm_eq : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) =
        (X2 - fun ω' ↦ 2 * μX k ω' * X k ω') + fun ω' ↦ μX k ω' ^ 2 := by
      ext ω'
      have hdiff : M (k + 1) ω' - M k ω' = X k ω' - μX k ω' := by
        rw [hM_step k]; simp [D, hk]
      have hX2_eq : X k ω' ^ 2 = X2 ω' := by
        simp_rw [X, X2, obsInd_eq_ite]; exact sum_obsInd_mul_sq_eq (yObs k ω') (fun i ↦ Δ i k ω')
      rw [hdiff, Real.norm_eq_abs, sq_abs]
      dsimp only [Pi.add_apply, Pi.sub_apply]; rw [← hX2_eq]; ring
    rw [hnorm_eq]
    filter_upwards [condExp_add (hX2_spec.1.sub h2μX_int) hμX2_int (ℱ k),
      condExp_sub hX2_spec.1 h2μX_int (ℱ k), hX2_spec.2, hce_2μX] with ω h1 h2 hx2 h2m
    have h1' : P[(X2 - fun ω' ↦ 2 * μX k ω' * X k ω') + fun ω' ↦ μX k ω' ^ 2 | ℱ k] ω =
        P[X2 - fun ω' ↦ 2 * μX k ω' * X k ω' | ℱ k] ω + P[fun ω' ↦ μX k ω' ^ 2 | ℱ k] ω := h1
    have h2' : P[X2 - fun ω' ↦ 2 * μX k ω' * X k ω' | ℱ k] ω =
        P[X2 | ℱ k] ω - P[fun ω' ↦ 2 * μX k ω' * X k ω' | ℱ k] ω := h2
    rw [h1', h2', hce_μX2, hx2, h2m]
    have hsum_le : ∑ i : Fin m, Δ i k ω ^ 2 * pStar i k ω ≤ ∑ i : Fin m, Δ i k ω ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (sq_nonneg _)
        ((Finset.single_le_sum (fun j _ ↦ hp_nn j k hk ω) (Finset.mem_univ i)).trans
          (hp_sum k hk ω))
    linarith [sq_nonneg (μX k ω)]
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range T,
      P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ ∑ i : Fin m, Δ i k ω ^ 2 :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun k hk ↦
      hqv_step k (Finset.mem_range.mp hk)
  refine ⟨hM, hM0, hL2, hb, hall.mono fun ω hω ↦ ?_⟩
  rw [predictableQuadVariation_def]; exact Finset.sum_le_sum hω

private lemma measureReal_compl_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    P.real Eᶜ = 1 - P.real E := by
  have h := measureReal_inter_add_sdiff (μ := P) (s := Set.univ) hE
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, probReal_univ] at h; linarith

/-- **Multinomial logistic regret to vector squared error (`sec_extensions.tex:21-22`)**:
for `3 ≤ T`, `δ ∈ (0, 1)`, `B ≥ 0`, `‖zHat‖_∞ ≤ B`, `‖fStar‖_∞ ≤ B`, and conditional choice
probabilities `anchoredBoltzmannProb (fStar · (a t, x t)) i`, logistic regret `≤ regPhi` implies
with probability `≥ 1 - δ` simultaneous squared error `≤ regOR` and
`SatisfiesOnlineRegressionOracle` for every constraint `i : Fin m`. -/
theorem anchoredBoltzmannRegret_to_sqError_prob_ge
    {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {m T : ℕ} {B δ regPhi : ℝ} {G : Set (Fin m → A × X → ℝ)} {fStar : Fin m → A × X → ℝ}
    {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : Fin m → ℕ → Ω → ℝ}
    {yObs : ℕ → Ω → Option (Fin m)}
    (hB : 0 ≤ B) (hfStar : fStar ∈ G)
    (hG_bdd : ∀ f ∈ G, ∀ i : Fin m, ∀ p : A × X, f i p ∈ Set.Icc (-B) B)
    (hzStar_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ t] (fun ω ↦ fStar i (a t ω, x t ω)))
    (hzHat_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ t] (zHat i t))
    (hy_meas : ∀ i : Fin m, ∀ t < T, MeasurableSet[ℱ (t + 1)] {ω | yObs t ω = some i})
    (hzHat_bdd : ∀ i : Fin m, ∀ t < T, ∀ ω, zHat i t ω ∈ Set.Icc (-B) B)
    (hcond : ∀ i : Fin m, ∀ t < T,
      P[({ω' | yObs t ω' = some i}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
        fun ω ↦ anchoredBoltzmannProb (fun j ↦ fStar j (a t ω, x t ω)) i)
    (horacle : SatisfiesAnchoredBoltzmannRegretOracle G T a x zHat yObs regPhi)
    (hT : 3 ≤ T) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let lam := Real.exp (-B) / (1 + (m : ℝ) * Real.exp B) ^ 2
    let regOR := 4 / lam * regPhi +
      (24 + 16 * B * lam) / (3 * lam ^ 2) * Real.log (4 * δ⁻¹ * Real.log T)
    1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.range T, ∑ i : Fin m, (zHat i t ω - fStar i (a t ω, x t ω)) ^ 2 ≤ regOR} ∧
    1 - δ ≤ P.real {ω |
      ∀ i : Fin m, ∑ t ∈ Finset.range T, (zHat i t ω - fStar i (a t ω, x t ω)) ^ 2 ≤ regOR} ∧
    ∀ i : Fin m, SatisfiesOnlineRegressionOracle P (fStar i) T δ a x (zHat i) regOR := by
  intro lam regOR
  have hlam : 0 < lam := by positivity
  let zStar : Fin m → ℕ → Ω → ℝ := fun i t ω ↦ fStar i (a t ω, x t ω)
  let Δ : Fin m → ℕ → Ω → ℝ := fun i t ω ↦ zHat i t ω - zStar i t ω
  let pStar : Fin m → ℕ → Ω → ℝ := fun i t ω ↦ anchoredBoltzmannProb (fun j ↦ zStar j t ω) i
  let M : ℕ → Ω → ℝ := anchoredBoltzmannMartingale T Δ yObs pStar
  have hp_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ t] (pStar i t) := fun i t ht ↦
    (Real.measurable_exp.comp (hzStar_meas i t ht)).div
      (measurable_const.add (Finset.measurable_sum _ fun j _ ↦
        Real.measurable_exp.comp (hzStar_meas j t ht)))
  have hΔ_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ t] (Δ i t) := fun i t ht ↦
    (hzHat_meas i t ht).sub (hzStar_meas i t ht)
  have hy_ind_eq : ∀ i t,
      obsInd yObs i t = ({ω' | yObs t ω' = some i}).indicator (fun _ ↦ (1 : ℝ)) :=
    fun i t ↦ funext fun ω ↦ by simp [obsInd, Set.indicator_apply]
  have hy_ind_meas : ∀ i : Fin m, ∀ t < T, Measurable[ℱ (t + 1)] (obsInd yObs i t) :=
    fun i t ht ↦ hy_ind_eq i t ▸ measurable_const.indicator (hy_meas i t ht)
  have hΔ_abs : ∀ i : Fin m, ∀ t < T, ∀ ω, |Δ i t ω| ≤ 2 * B := fun i t ht ω ↦ by
    have h1 := hzHat_bdd i t ht ω; have h2 := hG_bdd fStar hfStar i (a t ω, x t ω)
    exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  obtain ⟨hM, hM0, hL2, hb, hqv_le⟩ := anchoredBoltzmannMartingale_spec P ℱ hB hΔ_meas
    hp_meas hy_ind_meas hΔ_abs (fun i t _ ω ↦ anchoredBoltzmannProb_nonneg (fun j ↦ zStar j t ω) i)
    (fun _ _ ω ↦ (sum_anchoredBoltzmannProb_lt_one _).le)
    (fun i t ht ↦ hy_ind_eq i t ▸ hcond i t ht)
  let θ : ℝ := 3 * lam / (6 + 4 * B * lam)
  obtain ⟨hθ, hθb, hψ⟩ := anchoredBoltzmannTilt_properties hB hlam
  have hlog_lt := log_inv_lt_log_four_mul_log_ext hT hδ
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ∑ i : Fin m, Δ i t ω ^ 2
  let E : Set Ω := {ω | S ω ≤ regOR}
  have hE_meas : MeasurableSet E := measurableSet_le (Finset.measurable_sum _ fun t ht ↦
    Finset.measurable_sum _ fun i _ ↦
      ((hΔ_meas i t (Finset.mem_range.mp ht)).mono (ℱ.le t) le_rfl).pow_const 2) measurable_const
  let Z : Ω → ℝ := freedmanProcess M ℱ P (4 * B) θ T
  have hZ_sm := hM.freedmanProcess hM0 hL2 (by positivity) hb hθ.le hθb
  let B_ev : Set Ω := {ω | δ⁻¹ ≤ Z ω}
  have hB_meas : MeasurableSet B_ev :=
    measurableSet_le measurable_const ((hZ_sm.stronglyMeasurable T).mono (ℱ.le T)).measurable
  have hPB : P.real B_ev ≤ δ := by
    have hind_le : B_ev.indicator (fun _ : Ω ↦ δ⁻¹) ≤ Z := fun ω ↦ by
      by_cases hω : ω ∈ B_ev
      · rw [Set.indicator_of_mem hω]; exact hω
      · rw [Set.indicator_of_notMem hω]; exact freedmanProcess_nonneg M ℱ P (4 * B) θ T ω
    have hint_le := (integral_mono ((integrable_const δ⁻¹).indicator hB_meas)
      (hZ_sm.integrable T) hind_le).trans
      (hM.integral_freedmanProcess_le_one hM0 hL2 (by positivity) hb hθ.le hθb T)
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul] at hint_le
    calc P.real B_ev = (P.real B_ev * δ⁻¹) * δ := by field_simp [hδ.1.ne']
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hint_le hδ.1.le
      _ = δ := one_mul δ
  let Vok : Set Ω := {ω | predictableQuadVariation M ℱ P T ω ≤ S ω}
  have hsub_B : Eᶜ ∩ Vok ⊆ B_ev := fun ω ⟨hωE, hωV⟩ ↦ by
    have hgt : regOR < S ω := not_le.mp hωE
    have hbreg : lam / 2 * S ω - regPhi ≤ M T ω := by
      have hb1 := anchoredBoltzmann_bregman_sum_le_martingale hfStar hG_bdd hzHat_bdd horacle ω
      change lam / 2 * S ω - regPhi ≤ ∑ t ∈ Finset.range T, ∑ i : Fin m,
          Δ i t ω * (obsInd yObs i t ω - pStar i t ω) at hb1
      have hMT : M T ω = ∑ t ∈ Finset.range T, ∑ i : Fin m,
          Δ i t ω * (obsInd yObs i t ω - pStar i t ω) :=
        Finset.sum_congr rfl fun t ht ↦ by simp [Finset.mem_range.mp ht]
      exact hb1.trans_eq hMT.symm
    have hcomp_le : freedmanCumulant (4 * B) θ * predictableQuadVariation M ℱ P T ω ≤
        lam / 4 * θ * S ω := by rw [hψ]; exact mul_le_mul_of_nonneg_left hωV (by positivity)
    have hexp_lb : lam * θ / 4 * S ω - θ * regPhi ≤
        θ * M T ω - freedmanCumulant (4 * B) θ * predictableQuadVariation M ℱ P T ω := by
      have h1 : θ * (lam / 2 * S ω - regPhi) ≤ θ * M T ω := mul_le_mul_of_nonneg_left hbreg hθ.le
      linarith
    have hC_eq : lam * θ / 4 * regOR - θ * regPhi = Real.log (4 * δ⁻¹ * Real.log T) := by
      dsimp only [regOR, θ]; have hden : 6 + 4 * B * lam ≠ 0 := by positivity
      field_simp [hlam.ne', hden]; ring
    have hcoef_pos : 0 < lam * θ / 4 := by positivity
    have hstrict : Real.log (δ⁻¹) <
        θ * M T ω - freedmanCumulant (4 * B) θ * predictableQuadVariation M ℱ P T ω := by
      have hgt2 : lam * θ / 4 * regOR - θ * regPhi < lam * θ / 4 * S ω - θ * regPhi := by nlinarith
      linarith
    change δ⁻¹ ≤ freedmanProcess M ℱ P (4 * B) θ T ω
    rw [freedmanProcess_def, ← Real.exp_log (inv_pos.mpr hδ.1)]
    exact Real.exp_le_exp.mpr hstrict.le
  have hVok_compl : P Vokᶜ = 0 := ae_iff.mp hqv_le
  have hEc_le_B : P Eᶜ ≤ P B_ev :=
    calc P Eᶜ ≤ P (Eᶜ ∩ Vok ∪ Vokᶜ) := measure_mono fun ω hω ↦
          by by_cases hv : ω ∈ Vok <;> [exact Or.inl ⟨hω, hv⟩; exact Or.inr hv]
      _ ≤ P (Eᶜ ∩ Vok) + P Vokᶜ := measure_union_le _ _
      _ = P (Eᶜ ∩ Vok) := by rw [hVok_compl, add_zero]
      _ ≤ P B_ev := measure_mono hsub_B
  have hEc_real : P.real Eᶜ ≤ P.real B_ev := ENNReal.toReal_mono (measure_ne_top P B_ev) hEc_le_B
  have hcompl := measureReal_compl_eq (P := P) hE_meas
  have hE_prob : 1 - δ ≤ P.real E := by linarith
  have hsim : 1 - δ ≤ P.real {ω |
      ∀ i : Fin m, ∑ t ∈ Finset.range T, (zHat i t ω - fStar i (a t ω, x t ω)) ^ 2 ≤ regOR} :=
    hE_prob.trans (measureReal_mono fun ω hω i ↦ by
      dsimp only [Set.mem_ofPred_eq, E, S, Δ, zStar] at hω ⊢
      exact (Finset.sum_le_sum fun t _ ↦ Finset.single_le_sum
        (f := fun j ↦ (zHat j t ω - fStar j (a t ω, x t ω)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hω)
  refine ⟨hE_prob, hsim, fun i ↦ ?_⟩
  rw [satisfiesOnlineRegressionOracle_iff]; exact hsim.trans (measureReal_mono fun _ hω ↦ hω i)

/-! ### Non-Vacuity Domain Witnesses (`m = 2`) -/

private noncomputable def optOfFin3 : Fin 3 → Option (Fin 2)
  | 0 => none
  | 1 => some 0
  | 2 => some 1

/-- **Concrete `m = 2` non-vacuity witness for anchored Boltzmann logistic regression**:
checks `anchoredBoltzmann_bregman_ge` with `z' - z = ![1, -2]` and
`anchoredBoltzmannRegret_to_sqError_prob_ge` on `Fin 3 × Fin 3 × Fin 3` (`T = 3`, `m = 2`,
`δ = 1 / 2`). -/
theorem exists_nontrivial_boltzmannRegression_witness_fin2 :
    (let z : Fin 2 → ℝ := ![(0 : ℝ), 1]
     let z' : Fin 2 → ℝ := ![(1 : ℝ), -1]
     let lam2 := Real.exp (-1) / (1 + (2 : ℝ) * Real.exp 1) ^ 2
     0 < lam2 ∧ 0 < ∑ i : Fin 2, (z' i - z i) ^ 2 ∧
     lam2 / 2 * ∑ i : Fin 2, (z' i - z i) ^ 2 ≤
       anchoredBoltzmannLogPart z' - anchoredBoltzmannLogPart z -
         ∑ i : Fin 2, anchoredBoltzmannProb z i * (z' i - z i)) ∧
    (∃ (P : Measure (Fin 3 × Fin 3 × Fin 3))
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3 × Fin 3 × Fin 3)))
        (G : Set (Fin 2 → Fin 2 × Fin 2 → ℝ)) (fStar : Fin 2 → Fin 2 × Fin 2 → ℝ)
        (zHat : Fin 2 → ℕ → Fin 3 × Fin 3 × Fin 3 → ℝ)
        (yObs : ℕ → Fin 3 × Fin 3 × Fin 3 → Option (Fin 2)) (regPhi : ℝ),
        let lam2 := Real.exp (-1) / (1 + (2 : ℝ) * Real.exp 1) ^ 2
        let regOR := 4 / lam2 * regPhi +
          (24 + 16 * 1 * lam2) / (3 * lam2 ^ 2) * Real.log (4 * (1 / 2 : ℝ)⁻¹ * Real.log (3 : ℕ))
        IsProbabilityMeasure P ∧ G.Nontrivial ∧ yObs 0 (0, 0, 0) ≠ yObs 0 (1, 0, 0) ∧
        (∀ i : Fin 2, ∀ t < 3,
          P[({ω' | yObs t ω' = some i}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
            fun _ ↦ anchoredBoltzmannProb (fun j ↦ fStar j (0, 0)) i) ∧
        SatisfiesAnchoredBoltzmannRegretOracle G 3 (fun _ _ ↦ (0 : Fin 2))
          (fun _ _ ↦ (0 : Fin 2)) zHat yObs regPhi ∧
        ∀ i : Fin 2, SatisfiesOnlineRegressionOracle P (fStar i) 3 (1 / 2)
          (fun _ _ ↦ (0 : Fin 2)) (fun _ _ ↦ (0 : Fin 2)) (zHat i) regOR) := by
  classical
  refine ⟨?_, ?_⟩
  · dsimp only
    let z : Fin 2 → ℝ := ![(0 : ℝ), 1]
    let z' : Fin 2 → ℝ := ![(1 : ℝ), -1]
    have hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [z]
    have hz' : ∀ i, z' i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [z']
    have hsum : 0 < ∑ i : Fin 2, (z' i - z i) ^ 2 := by rw [Fin.sum_univ_two]; norm_num [z, z']
    exact ⟨by positivity, hsum, anchoredBoltzmann_bregman_ge hz hz'⟩
  · let Ω := Fin 3 × Fin 3 × Fin 3
    let P : Measure Ω := (ProbabilityTheory.uniformPMF Ω).toMeasure
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      { seq := fun n ↦
          if n = 0 then ⊥
          else if n = 1 then MeasurableSpace.comap (fun ω : Ω ↦ ω.1) ⊤
          else if n = 2 then MeasurableSpace.comap (fun ω : Ω ↦ (ω.1, ω.2.1)) ⊤
          else ⊤
        mono' := fun i j hij ↦ by
          have h12 : MeasurableSpace.comap (fun ω : Ω ↦ ω.1) ⊤ ≤
              MeasurableSpace.comap (fun ω : Ω ↦ (ω.1, ω.2.1)) ⊤ :=
            fun s ⟨t, _, hs⟩ ↦ ⟨t ×ˢ Set.univ, trivial, by subst hs; ext ω; simp⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi
          · exact bot_le
          · rcases (show j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj
            · exact le_rfl
            · exact h12
            · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, le_top]
          · rcases (show j = 2 ∨ 3 ≤ j by omega) with rfl | hj
            · exact le_rfl
            · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, le_top]
          · have hj : 3 ≤ j := hi.trans hij
            simp [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
              show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
        le' := fun _ s _ ↦ (Set.toFinite s).measurableSet }
    let fStar : Fin 2 → Fin 2 × Fin 2 → ℝ := fun _ _ ↦ 0
    let g₀ : Fin 2 → Fin 2 × Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 / 2 else 0
    let G : Set (Fin 2 → Fin 2 × Fin 2 → ℝ) := {fStar, g₀}
    let zHat : Fin 2 → ℕ → Ω → ℝ := fun _ _ _ ↦ 0
    let yObs : ℕ → Ω → Option (Fin 2) :=
      fun t ω ↦ if t = 0 then optOfFin3 ω.1 else if t = 1 then optOfFin3 ω.2.1 else optOfFin3 ω.2.2
    let regPhi : ℝ := 3 * (Real.log 3 + 1 / 2)
    have hprob_val : ∀ i : Fin 2, anchoredBoltzmannProb (fun _ : Fin 2 ↦ (0 : ℝ)) i = 1 / 3 :=
      fun i ↦ by simp [anchoredBoltzmannProb_def]; norm_num
    have hopt_sum : ∀ i : Fin 2,
        (∑ c : Fin 3, if optOfFin3 c = some i then (1 : ℝ) else 0) = 1 := fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_three, optOfFin3]
    have hcond : ∀ i : Fin 2, ∀ t < 3,
        P[({ω' | yObs t ω' = some i}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P]
          fun _ ↦ anchoredBoltzmannProb (fun j ↦ fStar j (0, 0)) i := fun i t ht ↦ by
      rw [show (fun _ : Ω ↦ anchoredBoltzmannProb (fun j ↦ fStar j (0, 0)) i) =
          fun _ ↦ (1 / 3 : ℝ) from funext fun _ ↦ hprob_val i]
      refine Filter.EventuallyEq.symm (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t)
        Integrable.of_finite (fun _ _ _ ↦ (integrable_const _).integrableOn) ?_
        stronglyMeasurable_const.aestronglyMeasurable)
      intro s hs _
      rw [← integral_indicator (ℱ.le t s hs), ← integral_indicator (ℱ.le t s hs)]
      have hsum_eq : ∀ f : Ω → ℝ, ∫ ω, f ω ∂P = (27 : ℝ)⁻¹ * ∑ ω : Ω, f ω := fun f ↦ by
        rw [PMF.integral_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ ↦ by
          rw [ProbabilityTheory.toReal_uniformPMF_apply, smul_eq_mul]; norm_num [Ω]
      rw [hsum_eq, hsum_eq]; congr 1
      have hL : (∑ ω : Ω, s.indicator (fun _ ↦ (1 / 3 : ℝ)) ω) =
          ∑ ω : Ω, if ω ∈ s then (1 / 3 : ℝ) else 0 :=
        Finset.sum_congr rfl fun ω _ ↦ Set.indicator_apply s _ ω
      have hR : (∑ ω : Ω,
            s.indicator (({ω' | yObs t ω' = some i}).indicator (fun _ ↦ (1 : ℝ))) ω) =
          ∑ ω : Ω, if ω ∈ s ∧ yObs t ω = some i then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun ω _ ↦ by
          by_cases h1 : ω ∈ s <;> by_cases h2 : yObs t ω = some i <;> simp [h1, h2]
      rw [hL, hR]
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [Set.mem_univ, true_and, ↓reduceIte, yObs]
          dsimp only [Ω]; simp_rw [Fintype.sum_prod_type]
          fin_cases i <;> norm_num [Fin.sum_univ_three, optOfFin3]
      · obtain ⟨u, _, rfl⟩ := hs
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a ∈ u
        · simp only [Set.mem_preimage, ha, true_and, ↓reduceIte, yObs]
          fin_cases i <;> norm_num [Fin.sum_univ_three, optOfFin3]
        · simp [ha]
      · obtain ⟨u, _, rfl⟩ := hs
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hab : (a, b) ∈ u <;> simp [hab, yObs, hopt_sum i]
    have hy_meas : ∀ i : Fin 2, ∀ t < 3, MeasurableSet[ℱ (t + 1)] {ω | yObs t ω = some i} := by
      intro i t ht
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · exact ⟨{a : Fin 3 | optOfFin3 a = some i}, trivial, by ext ω; simp [yObs]⟩
      · exact ⟨{p : Fin 3 × Fin 3 | optOfFin3 p.2 = some i}, trivial, by ext ω; simp [yObs]⟩
      · trivial
    have horacle : SatisfiesAnchoredBoltzmannRegretOracle G 3 (fun _ _ ↦ (0 : Fin 2))
        (fun _ _ ↦ (0 : Fin 2)) zHat yObs regPhi := fun ω ↦ by
      dsimp only
      have hloss : ∀ t, anchoredBoltzmannLoss (fun i ↦ zHat i t ω) (yObs t ω) = Real.log 3 :=
        fun t ↦ by
          have hel : (yObs t ω).elim 0 (fun i ↦ zHat i t ω) = 0 := by cases yObs t ω <;> simp [zHat]
          rw [anchoredBoltzmannLoss_def, anchoredBoltzmannLogPart_def, hel]
          simp only [zHat, Real.exp_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            mul_one, sub_zero]; norm_num
      have hinf_nn : 0 ≤ sInf ((fun f : Fin 2 → Fin 2 × Fin 2 → ℝ ↦
          ∑ t ∈ Finset.range 3, anchoredBoltzmannLoss (fun i ↦ f i (0, 0)) (yObs t ω)) '' G) :=
        Real.sInf_nonneg fun _ ⟨f, _, hf⟩ ↦
          hf ▸ Finset.sum_nonneg fun _ _ ↦ anchoredBoltzmannLoss_nonneg _ _
      simp only [hloss, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
      have hreg_ge : (3 : ℝ) * Real.log 3 ≤ regPhi := by dsimp only [regPhi]; linarith
      linarith [hreg_ge, hinf_nn]
    have hregOR := anchoredBoltzmannRegret_to_sqError_prob_ge P ℱ zero_le_one (δ := 1 / 2)
      (hfStar := Or.inl rfl) (G := G) (fun f hf i _ ↦ by
        rcases hf with rfl | rfl
        · norm_num [fStar]
        · fin_cases i <;> constructor <;> norm_num [g₀])
      (fun _ _ _ ↦ measurable_const) (fun _ _ _ ↦ measurable_const) hy_meas
      (fun _ _ _ _ ↦ by norm_num [zHat]) hcond horacle le_rfl ⟨by norm_num, by norm_num⟩
    have hne : fStar ≠ g₀ := fun h ↦ by
      have := congrFun (congrFun h 0) (0, 0); norm_num [fStar, g₀] at this
    exact ⟨P, ℱ, G, fStar, zHat, yObs, regPhi, inferInstance,
      ⟨fStar, Or.inl rfl, g₀, Or.inr rfl, hne⟩, by simp [yObs, optOfFin3], hcond, horacle,
      hregOR.2.2⟩

end Papers.arxiv_2403_04033
