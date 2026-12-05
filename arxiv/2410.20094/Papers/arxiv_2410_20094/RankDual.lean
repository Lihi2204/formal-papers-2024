module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.LinearAlgebra.RankEnumeration
public import Papers.arxiv_2410_20094.MatrixNorms
public import Papers.arxiv_2410_20094.RankSpectrum

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Univariate Dual Object and Dual Matrices for the Rank Problem

Formalization of Sections 3.3 and 3.4 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.zetaIndexSet`, `zetaPoly`: the correcting polynomial `ζ(t)` of
  `lem:zeta`.
* `Papers.arxiv_2410_20094.phiDual`: the univariate dual function `φ : ℕ → ℝ` of `lem:phi`.
* `Papers.arxiv_2410_20094.rankBasisMat`, `rankDualMat`: the normalized rank-`r` indicator
  matrices `E_r` and dual matrices `E_φ = ∑_{r=0}^n φ(r) E_r` of `def:E-phi`.

## Main results

* `zetaPoly_eval_n`, `zetaPoly_eval_k_sign`, `zetaPoly_eval_eq_zero`, `zetaPoly_degree`,
  `abs_zetaPoly_eval_le` (`lem:zeta`).
* `phiDual_at_n`, `phiDual_at_k_neg`, `phiDual_eq_zero`, `sum_phiDual_poly_eq_zero`,
  `sum_abs_phiDual_tail_le` (`lem:phi`).
* `sum_rankDualMat_of_rank`, `sum_abs_rankDualMat_of_rank`, `l1Norm_rankDualMat`
  (`lem:E_phi-metric`).
* `fourierCoeff_rankIndicator` (`lem:f-t-spectrum`).
* `fourierCoeff_rankDualMat`, `specNorm_rankDualMat_le` (`lem:E_phi-spectral`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

/-! ### Section 3.3: Univariate dual object (`lem:zeta` and `lem:phi`) -/

section UnivariateDual

/-- Index set of roots `{0, ..., ℓ-1} ∪ {k-m, ..., k-1} ∪ {k+1, ..., n-1}` of `ζ`
(`eq:zeta-def`, `ff-rank.tex:2940`). -/
def zetaIndexSet (n k ℓ m : ℕ) : Finset ℕ :=
  Finset.range ℓ ∪ Finset.Ico (k - m) k ∪ Finset.Ico (k + 1) n

/-- The correcting polynomial `ζ(t)` (`eq:zeta-def`, `ff-rank.tex:2940`). -/
noncomputable def zetaPoly (q : ℝ) (n k ℓ m : ℕ) : Polynomial ℝ :=
  ∏ i ∈ zetaIndexSet n k ℓ m,
    Polynomial.C ((q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)))⁻¹) *
      (Polynomial.X - Polynomial.C (q ^ (-(i : ℤ))))

private theorem zetaIndexSet_disj12 {k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) :
    Disjoint (Finset.range ℓ) (Finset.Ico (k - m) k) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [Finset.mem_range] at h1
  rw [Finset.mem_Ico] at h2
  omega

private theorem zetaIndexSet_disj12_3 {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) :
    Disjoint (Finset.range ℓ ∪ Finset.Ico (k - m) k) (Finset.Ico (k + 1) n) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [Finset.mem_Ico] at h2
  rcases Finset.mem_union.mp h1 with ha | hb
  · rw [Finset.mem_range] at ha; omega
  · rw [Finset.mem_Ico] at hb; omega

private theorem zetaIndexSet_card {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    (zetaIndexSet n k ℓ m).card = n + ℓ + m - k - 1 := by
  unfold zetaIndexSet
  rw [Finset.card_union_of_disjoint (zetaIndexSet_disj12_3 hℓm),
    Finset.card_union_of_disjoint (zetaIndexSet_disj12 hℓm),
    Finset.card_range, Nat.card_Ico, Nat.card_Ico]
  omega

private theorem mem_zetaIndexSet_lt {n k ℓ m i : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n)
    (hi : i ∈ zetaIndexSet n k ℓ m) : i < n := by
  unfold zetaIndexSet at hi
  rcases Finset.mem_union.mp hi with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rw [Finset.mem_range] at h1; omega
    · rw [Finset.mem_Ico] at h2; omega
  · rw [Finset.mem_Ico] at h3; omega

/-- **`lem:zeta` (1)** (`ff-rank.tex:2946`): `ζ(q^{-n}) = 1`. -/
theorem zetaPoly_eval_n {q : ℝ} (hq : 1 < q) {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    (zetaPoly q n k ℓ m).eval (q ^ (-(n : ℤ))) = 1 := by
  unfold zetaPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  have hin : i < n := mem_zetaIndexSet_lt hℓm hkn hi
  have hlt : q ^ (-(n : ℤ)) < q ^ (-(i : ℤ)) :=
    zpow_lt_zpow_right₀ hq (by omega)
  have hne : q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)) ≠ 0 := sub_ne_zero.mpr hlt.ne
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  exact inv_mul_cancel₀ hne

/-- **`lem:zeta` (2)** (`ff-rank.tex:2947`): `(-1)^{n - k - 1} * ζ(q^{-k}) > 0`. -/
theorem zetaPoly_eval_k_sign {q : ℝ} (hq : 1 < q) {n k ℓ m : ℕ}
    (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    0 < (-1 : ℝ) ^ (n - k - 1) * (zetaPoly q n k ℓ m).eval (q ^ (-(k : ℤ))) := by
  unfold zetaPoly zetaIndexSet
  rw [Polynomial.eval_prod, Finset.prod_union (zetaIndexSet_disj12_3 hℓm)]
  have hpos12 :
      0 < ∏ i ∈ Finset.range ℓ ∪ Finset.Ico (k - m) k,
        (Polynomial.C ((q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)))⁻¹) *
          (Polynomial.X - Polynomial.C (q ^ (-(i : ℤ))))).eval (q ^ (-(k : ℤ))) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hik : i < k := by
      rcases Finset.mem_union.mp hi with h1 | h2
      · rw [Finset.mem_range] at h1; omega
      · rw [Finset.mem_Ico] at h2; omega
    have hnum : q ^ (-(k : ℤ)) - q ^ (-(i : ℤ)) < 0 :=
      sub_neg.mpr (zpow_lt_zpow_right₀ hq (by omega))
    have hden : q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)) < 0 :=
      sub_neg.mpr (zpow_lt_zpow_right₀ hq (by omega))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hden) hnum
  have hpos3 :
      0 < (-1 : ℝ) ^ (n - k - 1) *
        ∏ i ∈ Finset.Ico (k + 1) n,
          (Polynomial.C ((q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)))⁻¹) *
            (Polynomial.X - Polynomial.C (q ^ (-(i : ℤ))))).eval (q ^ (-(k : ℤ))) := by
    have hcard : (Finset.Ico (k + 1) n).card = n - k - 1 := by rw [Nat.card_Ico]; omega
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hnum : 0 < q ^ (-(k : ℤ)) - q ^ (-(i : ℤ)) :=
      sub_pos.mpr (zpow_lt_zpow_right₀ hq (by omega))
    have hden : q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)) < 0 :=
      sub_neg.mpr (zpow_lt_zpow_right₀ hq (by omega))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    have hneg : (q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)))⁻¹ * (q ^ (-(k : ℤ)) - q ^ (-(i : ℤ))) < 0 :=
      mul_neg_of_neg_of_pos (inv_lt_zero.mpr hden) hnum
    linarith
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ (n - k - 1)), mul_assoc]
  exact mul_pos hpos12 hpos3

/-- **`lem:zeta` (3)** (`ff-rank.tex:2948`): `ζ(q^{-r}) = 0` for
`r ∈ {0, ..., n} \ ({ℓ, ..., k - m - 1} ∪ {k, n})`. -/
theorem zetaPoly_eval_eq_zero {q : ℝ} {n k ℓ m r : ℕ}
    (hrn : r ≤ n) (hr_not_mid : ¬(ℓ ≤ r ∧ r < k - m)) (hrk : r ≠ k) (hrn' : r ≠ n) :
    (zetaPoly q n k ℓ m).eval (q ^ (-(r : ℤ))) = 0 := by
  unfold zetaPoly
  rw [Polynomial.eval_prod]
  have hmem : r ∈ zetaIndexSet n k ℓ m := by
    unfold zetaIndexSet
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  refine Finset.prod_eq_zero hmem ?_
  simp

/-- **`lem:zeta` (4)** (`ff-rank.tex:2949`): `deg ζ = n + ℓ + m - k - 1`. -/
theorem zetaPoly_degree {q : ℝ} (hq : 1 < q) {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    (zetaPoly q n k ℓ m).degree = (n + ℓ + m - k - 1 : ℕ) := by
  unfold zetaPoly
  rw [Polynomial.degree_prod]
  have hdeg_fac (i : ℕ) (hi : i ∈ zetaIndexSet n k ℓ m) :
      (Polynomial.C ((q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)))⁻¹) *
        (Polynomial.X - Polynomial.C (q ^ (-(i : ℤ))))).degree = (1 : WithBot ℕ) := by
    have hin : i < n := mem_zetaIndexSet_lt hℓm hkn hi
    have hne : (q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)))⁻¹ ≠ 0 :=
      inv_ne_zero (sub_ne_zero.mpr (zpow_lt_zpow_right₀ hq (by omega)).ne)
    rw [Polynomial.degree_C_mul hne, Polynomial.degree_X_sub_C]
  rw [Finset.sum_congr rfl hdeg_fac, Finset.sum_const, zetaIndexSet_card hℓm hkn]
  simp

/-- **`lem:zeta` (5)** (`ff-rank.tex:2950`): for `q ≥ 2` and `r ∈ {ℓ, ..., k - m - 1}`,
`|ζ(q^{-r})| ≤ 4 * q ^ (-r * (n - k + m - 1) + n.choose 2 - k - (k - m).choose 2)`. -/
theorem abs_zetaPoly_eval_le {q : ℝ} (hq : 2 ≤ q) {n k ℓ m r : ℕ}
    (hℓm : ℓ + m ≤ k) (hkn : k < n) (hr1 : ℓ ≤ r) (hr2 : r < k - m) :
    |(zetaPoly q n k ℓ m).eval (q ^ (-(r : ℤ)))| ≤
      4 * q ^ (-(r : ℤ) * ((n : ℤ) - k + m - 1) + ((n.choose 2 : ℕ) : ℤ) - k -
        (((k - m).choose 2 : ℕ) : ℤ)) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  unfold zetaPoly zetaIndexSet
  rw [Polynomial.eval_prod, Finset.abs_prod, Finset.prod_union (zetaIndexSet_disj12_3 hℓm),
    Finset.prod_union (zetaIndexSet_disj12 hℓm)]
  have hfac_eval (i : ℕ) :
      |(Polynomial.C ((q ^ (-(n : ℤ)) - q ^ (-(i : ℤ)))⁻¹) *
        (Polynomial.X - Polynomial.C (q ^ (-(i : ℤ))))).eval (q ^ (-(r : ℤ)))| =
      |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| / |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))| := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      abs_mul, abs_inv, div_eq_inv_mul]
  simp_rw [hfac_eval]
  -- Rewrite numerator/denominator by multiplying by `q^i`.
  have hden_eq (i : ℕ) (hin : i < n) :
      |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))| = q ^ (-(i : ℤ)) * (1 - 1 / q ^ (n - i)) := by
    have hlt : q ^ (-(n : ℤ)) < q ^ (-(i : ℤ)) := zpow_lt_zpow_right₀ hq1 (by omega)
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, mul_sub, mul_one, mul_one_div, ← zpow_natCast q,
      ← zpow_sub₀ hq0.ne']
    congr 2; omega
  have hterm1 (i : ℕ) (hi : i < ℓ) :
      |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| / |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))| ≤
      (1 - 1 / q ^ (n - i))⁻¹ := by
    have hin : i < n := by omega
    have hlt : q ^ (-(r : ℤ)) < q ^ (-(i : ℤ)) := zpow_lt_zpow_right₀ hq1 (by omega)
    have hnum : |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| ≤ q ^ (-(i : ℤ)) := by
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      linarith [zpow_pos hq0 (-(r : ℤ))]
    have hden_pos : 0 < 1 - 1 / q ^ (n - i) := by
      have : 1 / q ^ (n - i) < 1 := (div_lt_one (pow_pos hq0 _)).mpr (one_lt_pow₀ hq1 (by omega))
      linarith
    rw [hden_eq i hin, div_le_iff₀ (mul_pos (zpow_pos hq0 _) hden_pos)]
    calc |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| ≤ q ^ (-(i : ℤ)) := hnum
      _ = (1 - 1 / q ^ (n - i))⁻¹ * (1 - 1 / q ^ (n - i)) * q ^ (-(i : ℤ)) := by
          rw [inv_mul_cancel₀ hden_pos.ne', one_mul]
      _ = (1 - 1 / q ^ (n - i))⁻¹ * (q ^ (-(i : ℤ)) * (1 - 1 / q ^ (n - i))) := by ring
  have hterm23 (i : ℕ) (hir : r < i) (hin : i < n) :
      |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| / |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))| ≤
      q ^ ((i : ℤ) - r) * (1 - 1 / q ^ (n - i))⁻¹ := by
    have hlt : q ^ (-(i : ℤ)) < q ^ (-(r : ℤ)) := zpow_lt_zpow_right₀ hq1 (by omega)
    have hnum : |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| ≤ q ^ (-(r : ℤ)) := by
      rw [abs_of_pos (sub_pos.mpr hlt)]
      linarith [zpow_pos hq0 (-(i : ℤ))]
    have hden_pos : 0 < 1 - 1 / q ^ (n - i) := by
      have : 1 / q ^ (n - i) < 1 := (div_lt_one (pow_pos hq0 _)).mpr (one_lt_pow₀ hq1 (by omega))
      linarith
    rw [hden_eq i hin, div_le_iff₀ (mul_pos (zpow_pos hq0 _) hden_pos)]
    calc |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| ≤ q ^ (-(r : ℤ)) := hnum
      _ = q ^ ((i : ℤ) - r) * (1 - 1 / q ^ (n - i))⁻¹ *
            (q ^ (-(i : ℤ)) * (1 - 1 / q ^ (n - i))) := by
          have hpow : q ^ ((i : ℤ) - r) * q ^ (-(i : ℤ)) = q ^ (-(r : ℤ)) := by
            rw [← zpow_add₀ hq0.ne']; congr 1; ring
          calc q ^ (-(r : ℤ)) = (q ^ ((i : ℤ) - r) * q ^ (-(i : ℤ))) * 1 := by rw [hpow, mul_one]
            _ = (q ^ ((i : ℤ) - r) * q ^ (-(i : ℤ))) *
                ((1 - 1 / q ^ (n - i))⁻¹ * (1 - 1 / q ^ (n - i))) := by
                rw [inv_mul_cancel₀ hden_pos.ne']
            _ = _ := by ring
  have hp1 :
      ∏ i ∈ Finset.range ℓ, |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| /
        |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))| ≤
      ∏ i ∈ Finset.range ℓ, (1 - 1 / q ^ (n - i))⁻¹ :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i hi ↦ hterm1 i (Finset.mem_range.mp hi))
  have hp2 :
      ∏ i ∈ Finset.Ico (k - m) k, |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| /
        |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))| ≤
      ∏ i ∈ Finset.Ico (k - m) k, (q ^ ((i : ℤ) - r) * (1 - 1 / q ^ (n - i))⁻¹) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; exact hterm23 i (by omega) (by omega)
  have hp3 :
      ∏ i ∈ Finset.Ico (k + 1) n, |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| /
        |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))| ≤
      ∏ i ∈ Finset.Ico (k + 1) n, (q ^ ((i : ℤ) - r) * (1 - 1 / q ^ (n - i))⁻¹) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; exact hterm23 i (by omega) (by omega)
  have hprod_le :
      (∏ i ∈ Finset.range ℓ,
          |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| / |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))|) *
      (∏ i ∈ Finset.Ico (k - m) k,
          |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| / |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))|) *
      (∏ i ∈ Finset.Ico (k + 1) n,
          |q ^ (-(r : ℤ)) - q ^ (-(i : ℤ))| / |q ^ (-(n : ℤ)) - q ^ (-(i : ℤ))|) ≤
      (∏ i ∈ Finset.Ico (k - m) k ∪ Finset.Ico (k + 1) n, q ^ ((i : ℤ) - r)) *
      (∏ i ∈ zetaIndexSet n k ℓ m, (1 - 1 / q ^ (n - i)))⁻¹ := by
    have h12 := mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun i hi ↦ by
        have hin : i < n := by have := Finset.mem_range.mp hi; omega
        have : 1 / q ^ (n - i) < 1 := (div_lt_one (pow_pos hq0 _)).mpr (one_lt_pow₀ hq1 (by omega))
        positivity)
    have h123 := mul_le_mul h12 hp3 (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (Finset.prod_nonneg fun i hi ↦ by
        have hin : i < n := by have := Finset.mem_range.mp hi; omega
        have : 1 / q ^ (n - i) < 1 := (div_lt_one (pow_pos hq0 _)).mpr (one_lt_pow₀ hq1 (by omega))
        positivity)
        (Finset.prod_nonneg fun i hi ↦ by
          have hin : i < n := by have := (Finset.mem_Ico.mp hi).2; omega
          have : 1 / q ^ (n - i) < 1 :=
            (div_lt_one (pow_pos hq0 _)).mpr (one_lt_pow₀ hq1 (by omega))
          positivity))
    refine h123.trans_eq ?_
    have hdisj23 : Disjoint (Finset.Ico (k - m) k) (Finset.Ico (k + 1) n) := by
      rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_union hdisj23,
      zetaIndexSet, Finset.prod_union (zetaIndexSet_disj12_3 hℓm),
      Finset.prod_union (zetaIndexSet_disj12 hℓm), mul_inv]
    ring
  -- Bound `(∏_{i ∈ S} (1 - 1/q^{n-i}))⁻¹ ≤ 4`.
  have hden_inv : (∏ i ∈ zetaIndexSet n k ℓ m, (1 - 1 / q ^ (n - i)))⁻¹ ≤ 4 := by
    have himg : ∏ i ∈ zetaIndexSet n k ℓ m, (1 - 1 / q ^ (n - i)) =
        ∏ j ∈ (zetaIndexSet n k ℓ m).image (fun i ↦ n - i), (1 - 1 / q ^ j) := by
      refine (Finset.prod_image (f := fun j ↦ 1 - 1 / q ^ j) fun i₁ h₁ i₂ h₂ h ↦ ?_).symm
      have hi1 := mem_zetaIndexSet_lt hℓm hkn h₁
      have hi2 := mem_zetaIndexSet_lt hℓm hkn h₂
      omega
    rw [himg]
    have hge := (prod_one_sub_inv_pow_bounds (I := (zetaIndexSet n k ℓ m).image (fun i ↦ n - i))
      (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hin := mem_zetaIndexSet_lt hℓm hkn hi
        omega) hq).1
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hge) (by norm_num)]
    linarith
  -- Compute `∏_{i ∈ I₂ ∪ I₃} q^{i - r}`.
  have hnum_eq :
      ∏ i ∈ Finset.Ico (k - m) k ∪ Finset.Ico (k + 1) n, q ^ ((i : ℤ) - r) =
      q ^ (-(r : ℤ) * ((n : ℤ) - k + m - 1) + ((n.choose 2 : ℕ) : ℤ) - k -
        (((k - m).choose 2 : ℕ) : ℤ)) := by
    have hprod_zpow (s : Finset ℕ) (f : ℕ → ℤ) :
        ∏ i ∈ s, q ^ (f i) = q ^ (∑ i ∈ s, f i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq0.ne']
    rw [hprod_zpow]
    congr 1
    have hdisj23 : Disjoint (Finset.Ico (k - m) k) (Finset.Ico (k + 1) n) := by
      rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
    have hsum_range (N : ℕ) : (∑ i ∈ Finset.range N, (i : ℤ)) = ((N.choose 2 : ℕ) : ℤ) := by
      have hnat : ∑ i ∈ Finset.range N, i = N.choose 2 := by
        rw [Finset.sum_range_id, Nat.choose_two_right]
      rw [← hnat, Nat.cast_sum]
    have hset : Finset.Ico (k - m) k ∪ Finset.Ico (k + 1) n =
        (Finset.Ico (k - m) n).erase k := by
      ext i; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_erase]; omega
    have hk_mem : k ∈ Finset.Ico (k - m) n := Finset.mem_Ico.mpr ⟨by omega, hkn⟩
    have hIco_sum :
        ∑ i ∈ Finset.Ico (k - m) n, ((i : ℤ) - r) =
        (∑ i ∈ Finset.range n, (i : ℤ)) - (∑ i ∈ Finset.range (k - m), (i : ℤ)) -
          ((n - (k - m) : ℕ) : ℤ) * r := by
      have hun : Finset.range n = Finset.range (k - m) ∪ Finset.Ico (k - m) n := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (k - m)) (Finset.Ico (k - m) n) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hsum_un : (∑ i ∈ Finset.range n, (i : ℤ)) =
          (∑ i ∈ Finset.range (k - m), (i : ℤ)) + ∑ i ∈ Finset.Ico (k - m) n, (i : ℤ) := by
        rw [hun, Finset.sum_union hdisj]
      linarith
    rw [hset]
    have herase := Finset.add_sum_erase (Finset.Ico (k - m) n) (fun i : ℕ ↦ ((i : ℤ) - r)) hk_mem
    rw [hIco_sum, hsum_range, hsum_range] at herase
    have hsub_cast : ((n - (k - m) : ℕ) : ℤ) = (n : ℤ) - k + m := by omega
    rw [hsub_cast] at herase
    linarith
  calc _ ≤ (∏ i ∈ Finset.Ico (k - m) k ∪ Finset.Ico (k + 1) n, q ^ ((i : ℤ) - r)) *
          (∏ i ∈ zetaIndexSet n k ℓ m, (1 - 1 / q ^ (n - i)))⁻¹ := hprod_le
    _ = q ^ (-(r : ℤ) * ((n : ℤ) - k + m - 1) + ((n.choose 2 : ℕ) : ℤ) - k -
          (((k - m).choose 2 : ℕ) : ℤ)) *
        (∏ i ∈ zetaIndexSet n k ℓ m, (1 - 1 / q ^ (n - i)))⁻¹ := by rw [hnum_eq]
    _ ≤ q ^ (-(r : ℤ) * ((n : ℤ) - k + m - 1) + ((n.choose 2 : ℕ) : ℤ) - k -
          (((k - m).choose 2 : ℕ) : ℤ)) * 4 :=
        mul_le_mul_of_nonneg_left hden_inv (by positivity)
    _ = _ := by ring

/-- The univariate dual function `φ : ℕ → ℝ` (`lem:phi`, `ff-rank.tex:2988`). -/
noncomputable def phiDual (q : ℝ) (n k ℓ m r : ℕ) : ℝ :=
  qBinom q n r * (-1 : ℝ) ^ (n - r) *
    q ^ (((r.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) *
    (zetaPoly q n k ℓ m).eval (q ^ (-(r : ℤ)))

/-- **`lem:phi` (1)** (`ff-rank.tex:2978`): `φ(n) = 1`. -/
theorem phiDual_at_n {q : ℝ} (hq : 1 < q) {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    phiDual q n k ℓ m n = 1 := by
  unfold phiDual
  rw [qBinom_self hq (Nat.cast_nonneg n), Nat.sub_self, pow_zero, sub_self, zpow_zero,
    zetaPoly_eval_n hq hℓm hkn]
  ring

/-- **`lem:phi` (2)** (`ff-rank.tex:2979`): `φ(k) < 0`. -/
theorem phiDual_at_k_neg {q : ℝ} (hq : 2 ≤ q) {n k ℓ m : ℕ} (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    phiDual q n k ℓ m k < 0 := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  unfold phiDual
  have hqb : 0 < qBinom q n k := lt_of_lt_of_le (by positivity) (qBinom_bounds hq hkn.le).1
  have hpow : 0 < q ^ (((k.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) := zpow_pos hq0 _
  have hsign := zetaPoly_eval_k_sign hq1 hℓm hkn
  have hnk : n - k = (n - k - 1) + 1 := by omega
  have hprod_neg :
      (-1 : ℝ) ^ (n - k) * (zetaPoly q n k ℓ m).eval (q ^ (-(k : ℤ))) < 0 := by
    rw [hnk, pow_succ]
    linarith
  have hmul : qBinom q n k * (-1 : ℝ) ^ (n - k) *
      q ^ (((k.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) *
      (zetaPoly q n k ℓ m).eval (q ^ (-(k : ℤ))) =
      (qBinom q n k * q ^ (((k.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ))) *
      ((-1 : ℝ) ^ (n - k) * (zetaPoly q n k ℓ m).eval (q ^ (-(k : ℤ)))) := by ring
  rw [hmul]
  exact mul_neg_of_pos_of_neg (mul_pos hqb hpow) hprod_neg

/-- **`lem:phi` (3)** (`ff-rank.tex:2980`): `φ(r) = 0` outside `{ℓ, ..., k - m - 1} ∪ {k, n}`. -/
theorem phiDual_eq_zero {q : ℝ} {n k ℓ m r : ℕ}
    (hrn : r ≤ n) (hr_not_mid : ¬(ℓ ≤ r ∧ r < k - m)) (hrk : r ≠ k) (hrn' : r ≠ n) :
    phiDual q n k ℓ m r = 0 := by
  unfold phiDual
  rw [zetaPoly_eval_eq_zero hrn hr_not_mid hrk hrn', mul_zero]

/-- **`lem:phi` (4)** (`ff-rank.tex:2981`): `∑_{r=0}^n φ(r) ξ(q^{-r}) = 0` for every real
polynomial `ξ` of degree at most `k - ℓ - m`. -/
theorem sum_phiDual_poly_eq_zero {q : ℝ} (hq : 1 < q) {n k ℓ m : ℕ}
    (hℓm : ℓ + m ≤ k) (hkn : k < n) (ξ : Polynomial ℝ)
    (hξ : ξ.degree ≤ (k - ℓ - m : ℕ)) :
    ∑ r ∈ Finset.range (n + 1), phiDual q n k ℓ m r * ξ.eval (q ^ (-(r : ℤ))) = 0 := by
  have hq0 : 0 < q := by linarith
  have hdeg : (zetaPoly q n k ℓ m * ξ).degree < (n : WithBot ℕ) := by
    calc (zetaPoly q n k ℓ m * ξ).degree
        ≤ (zetaPoly q n k ℓ m).degree + ξ.degree := Polynomial.degree_mul_le _ _
      _ ≤ ((n + ℓ + m - k - 1 : ℕ) : WithBot ℕ) + ((k - ℓ - m : ℕ) : WithBot ℕ) := by
          rw [zetaPoly_degree hq hℓm hkn]
          exact add_le_add le_rfl hξ
      _ = (((n + ℓ + m - k - 1) + (k - ℓ - m) : ℕ) : WithBot ℕ) := by norm_cast
      _ < (n : WithBot ℕ) := by
          exact_mod_cast (show (n + ℓ + m - k - 1) + (k - ℓ - m) < n by omega)
  have horth := sum_alternating_qBinom_poly_eq_zero hq (zetaPoly q n k ℓ m * ξ) hdeg
  have hfactor :
      ∑ r ∈ Finset.range (n + 1), phiDual q n k ℓ m r * ξ.eval (q ^ (-(r : ℤ))) =
      (-1 : ℝ) ^ n * q ^ (-((n.choose 2 : ℕ) : ℤ)) *
        ∑ r ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ r * q ^ r.choose 2 * qBinom q n r *
            (zetaPoly q n k ℓ m * ξ).eval (q ^ (-(r : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
    unfold phiDual
    have hpow_eq : q ^ (((r.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) =
        q ^ (-((n.choose 2 : ℕ) : ℤ)) * q ^ r.choose 2 := by
      rw [zpow_sub₀ hq0.ne', div_eq_mul_inv, zpow_natCast, ← _root_.zpow_neg, mul_comm]
    rw [Polynomial.eval_mul, hpow_eq]
    have hsign : (-1 : ℝ) ^ (n - r) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ r := by
      have h1 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - r) * (-1 : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrn]
      rw [h1, mul_assoc, ← pow_add, show r + r = 2 * r by ring, pow_mul]
      norm_num
    rw [hsign]
    ring
  rw [hfactor, horth, mul_zero]

/-- **`lem:phi` (5)** (`ff-rank.tex:2983`):
`∑_{r ∈ {0, ..., n} \ {k, n}} |φ(r)| ≤ 32 * q ^ (-(m + 1))`. -/
theorem sum_abs_phiDual_tail_le {q : ℝ} (hq : 2 ≤ q) {n k ℓ m : ℕ}
    (hℓm : ℓ + m ≤ k) (hkn : k < n) :
    ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |phiDual q n k ℓ m r| ≤
      32 * q ^ (-((m + 1 : ℕ) : ℤ)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hsub : Finset.Ico ℓ (k - m) ⊆ ((Finset.range (n + 1)).erase k).erase n := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  have hsum_eq :
      ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |phiDual q n k ℓ m r| =
      ∑ r ∈ Finset.Ico ℓ (k - m), |phiDual q n k ℓ m r| := by
    refine (Finset.sum_subset hsub fun r hr hnot ↦ ?_).symm
    simp only [Finset.mem_erase, Finset.mem_range] at hr
    rw [Finset.mem_Ico] at hnot
    rw [phiDual_eq_zero (by omega) hnot hr.2.1 hr.1, abs_zero]
  rw [hsum_eq]
  have hterm (r : ℕ) (hr : r ∈ Finset.Ico ℓ (k - m)) :
      |phiDual q n k ℓ m r| ≤
        16 * q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ)) := by
    rw [Finset.mem_Ico] at hr
    have hrn : r ≤ n := by omega
    unfold phiDual
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (le_trans (by positivity) (qBinom_bounds hq hrn).1),
      abs_of_pos (zpow_pos hq0 _)]
    have hqb := (qBinom_bounds hq hrn).2
    have hzeta := abs_zetaPoly_eval_le hq hℓm hkn hr.1 hr.2
    have h1 := mul_le_mul hqb hzeta (abs_nonneg _) (by positivity)
    have hmul : qBinom q n r * q ^ (((r.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) *
        |(zetaPoly q n k ℓ m).eval (q ^ (-(r : ℤ)))| =
        q ^ (((r.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) *
        (qBinom q n r * |(zetaPoly q n k ℓ m).eval (q ^ (-(r : ℤ)))|) := by ring
    rw [hmul]
    calc q ^ (((r.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) *
            (qBinom q n r * |(zetaPoly q n k ℓ m).eval (q ^ (-(r : ℤ)))|)
        ≤ q ^ (((r.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) *
            (4 * q ^ (r * (n - r)) *
              (4 * q ^ (-(r : ℤ) * ((n : ℤ) - k + m - 1) + ((n.choose 2 : ℕ) : ℤ) - k -
                (((k - m).choose 2 : ℕ) : ℤ)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * (q ^ (((r.choose 2 : ℕ) : ℤ) - ((n.choose 2 : ℕ) : ℤ)) *
            q ^ ((r * (n - r) : ℕ) : ℤ) *
            q ^ (-(r : ℤ) * ((n : ℤ) - k + m - 1) + ((n.choose 2 : ℕ) : ℤ) - k -
              (((k - m).choose 2 : ℕ) : ℤ))) := by
          rw [zpow_natCast]; ring
      _ = 16 * q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ)) := by
          rw [← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
          congr 2
          have hch (a : ℕ) : 2 * ((a.choose 2 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
            rcases a with _ | a
            · simp
            · have h2 : 2 * ((a + 1).choose 2) = (a + 1) * a := by
                rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel']
                exact Nat.even_mul_succ_self a |>.two_dvd.trans (by rw [mul_comm])
              have h2z : (2 * ((a + 1).choose 2 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) * (a : ℤ) := by
                exact_mod_cast h2
              push_cast at h2z ⊢; linarith
          have h1' := hch r
          have h2' := hch (k - m)
          have h3' := hch (k - m - r + 1)
          have hcast1 : ((r * (n - r) : ℕ) : ℤ) = (r : ℤ) * ((n : ℤ) - r) := by
            push_cast; rw [Nat.cast_sub hrn]
          have hcast2 : ((k - m : ℕ) : ℤ) = (k : ℤ) - m := by omega
          have hcast3 : ((k - m - r + 1 : ℕ) : ℤ) = (k : ℤ) - m - r + 1 := by omega
          rw [hcast2] at h2'; rw [hcast3] at h3'; rw [hcast1]
          linarith
  have hch_ge (j : ℕ) (hj : 2 ≤ j) : j - 1 ≤ j.choose 2 := by
    rcases j with _ | _ | j
    · omega
    · omega
    · rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hmul : 2 * (j + 1) ≤ (j + 2) * (j + 1) := by nlinarith
      exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)
  -- Reindex `r ∈ Ico ℓ (k - m)` by `d = k - m - 1 - r ∈ range (k - m - ℓ)`.
  have hgeom :
      ∑ r ∈ Finset.Ico ℓ (k - m),
        q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ)) ≤
      2 * q ^ (-((m + 1 : ℕ) : ℤ)) := by
    have hstep (r : ℕ) (hr : r ∈ Finset.Ico ℓ (k - m)) :
        q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ)) ≤
        q ^ (-((m + 1 : ℕ) : ℤ)) * (1 / q) ^ (k - m - 1 - r) := by
      rw [Finset.mem_Ico] at hr
      have h1 : k - m - r ≤ (k - m - r + 1).choose 2 := by
        simpa using hch_ge (k - m - r + 1) (by omega)
      have hexp :
          -(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ) ≤
          -((m + 1 : ℕ) : ℤ) - ((k - m - 1 - r : ℕ) : ℤ) := by omega
      calc q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ))
          ≤ q ^ (-((m + 1 : ℕ) : ℤ) - ((k - m - 1 - r : ℕ) : ℤ)) :=
            zpow_le_zpow_right₀ hq1.le hexp
        _ = q ^ (-((m + 1 : ℕ) : ℤ)) * (1 / q) ^ (k - m - 1 - r) := by
            rw [zpow_sub₀ hq0.ne', zpow_natCast, _root_.one_div_pow, div_eq_mul_inv, one_div]
    calc ∑ r ∈ Finset.Ico ℓ (k - m),
            q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ))
        ≤ ∑ r ∈ Finset.Ico ℓ (k - m),
            q ^ (-((m + 1 : ℕ) : ℤ)) * (1 / q) ^ (k - m - 1 - r) :=
          Finset.sum_le_sum hstep
      _ = q ^ (-((m + 1 : ℕ) : ℤ)) *
            ∑ d ∈ Finset.range (k - m - ℓ), (1 / q) ^ d := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_bij (fun r _ ↦ k - m - 1 - r) (fun r hr ↦ ?_)
            (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
          · rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
          · rw [Finset.mem_Ico] at hr₁ hr₂; omega
          · rw [Finset.mem_range] at hd
            exact ⟨k - m - 1 - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      _ ≤ q ^ (-((m + 1 : ℕ) : ℤ)) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlt1 : 1 / q < 1 := (div_lt_one hq0).mpr hq1
          rw [geom_sum_eq hlt1.ne]
          have hdiv : ((1 / q) ^ (k - m - ℓ) - 1) / (1 / q - 1) =
              (1 - (1 / q) ^ (k - m - ℓ)) / (1 - 1 / q) := by
            rw [← neg_sub 1 ((1 / q) ^ (k - m - ℓ)), ← neg_sub 1 (1 / q), neg_div_neg_eq]
          rw [hdiv, div_le_iff₀ (by linarith)]
          have hnn : 0 ≤ (1 / q) ^ (k - m - ℓ) := by positivity
          have h1q : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
          linarith
      _ = 2 * q ^ (-((m + 1 : ℕ) : ℤ)) := by ring
  calc ∑ r ∈ Finset.Ico ℓ (k - m), |phiDual q n k ℓ m r|
      ≤ ∑ r ∈ Finset.Ico ℓ (k - m),
          16 * q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ)) :=
        Finset.sum_le_sum hterm
    _ = 16 * ∑ r ∈ Finset.Ico ℓ (k - m),
          q ^ (-(((k - m - r + 1).choose 2 : ℕ) : ℤ) - (m : ℤ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 16 * (2 * q ^ (-((m + 1 : ℕ) : ℤ))) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ = 32 * q ^ (-((m + 1 : ℕ) : ℤ)) := by ring

end UnivariateDual

/-! ### Section 3.4: Dual matrices `E_r` and `E_φ` -/

section DualMatrices

/-- Normalized rank-`r` indicator matrix `E_r` (`def:E-phi`, `ff-rank.tex:3030`). -/
noncomputable def rankBasisMat (F : Type*) [Field F] [Fintype F] (n r : ℕ) :
    Matrix (Matrix (Fin n) (Fin n) F) (Matrix (Fin n) (Fin n) F) ℝ :=
  Matrix.of fun A B ↦
    if (A + B).rank = r then
      ((Fintype.card F : ℝ) ^ (n ^ 2) * ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ))⁻¹
    else 0

/-- Dual matrix `E_φ = ∑_{r=0}^n φ(r) E_r` (`def:E-phi`, `ff-rank.tex:3041`). -/
noncomputable def rankDualMat (F : Type*) [Field F] [Fintype F] (n : ℕ)
    (φ : ℕ → ℝ) : Matrix (Matrix (Fin n) (Fin n) F) (Matrix (Fin n) (Fin n) F) ℝ :=
  ∑ r ∈ Finset.range (n + 1), φ r • rankBasisMat F n r

/-- Entrywise formula for `E_φ`. -/
theorem rankDualMat_apply (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (φ : ℕ → ℝ) (A B : Matrix (Fin n) (Fin n) F) :
    rankDualMat F n φ A B =
      φ (A + B).rank *
        ((Fintype.card F : ℝ) ^ (n ^ 2) *
          ((Matrix.rankFinset (Fin n) (Fin n) F (A + B).rank).card : ℝ))⁻¹ := by
  unfold rankDualMat
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankBasisMat, Matrix.of_apply]
  have hr_mem : (A + B).rank ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range]
    have hle : (A + B).rank ≤ n := by
      simpa [Matrix.rank, finrank_fin_fun] using
        Submodule.finrank_le (LinearMap.range (A + B).mulVecLin)
    omega
  rw [Finset.sum_eq_single (A + B).rank]
  · simp
  · intro r _ hne; simp [Ne.symm hne]
  · intro h; exact absurd hr_mem h

/-- Count of matrix pairs `(A, B)` with `rk(A + B) = r`. -/
private theorem card_pairs_rank_eq (F : Type*) [Field F] [Fintype F] (n r : ℕ) :
    #{p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F | (p.1 + p.2).rank = r} =
      (Fintype.card F) ^ (n ^ 2) * (Matrix.rankFinset (Fin n) (Fin n) F r).card := by
  classical
  have hbij :
      #{p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F | (p.1 + p.2).rank = r} =
      ((Finset.univ : Finset (Matrix (Fin n) (Fin n) F)) ×ˢ
        Matrix.rankFinset (Fin n) (Fin n) F r).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.1 + p.2)) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Matrix.mem_rankFinset, hp]
    · rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext h1 (by rw [h1] at h2; exact add_left_cancel h2)
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, Matrix.mem_rankFinset] at hq
      refine ⟨(q.1, q.2 - q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [add_sub_cancel] using hq
      · simp
  rw [hbij, Finset.card_product, Finset.card_univ]
  congr 1
  change Fintype.card (Fin n → Fin n → F) = Fintype.card F ^ n ^ 2
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul, sq]

/-- **`lem:E_phi-metric` (1)** (`eq:E-phi-sum-rank-r`, `ff-rank.tex:3051`):
for `r ≤ n`, `∑_{A, B : rk(A + B) = r} (E_φ)_{A, B} = φ(r)`. -/
theorem sum_rankDualMat_of_rank (F : Type*) [Field F] [Fintype F]
    {n r : ℕ} (hr : r ≤ n) (φ : ℕ → ℝ) :
    ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if (A + B).rank = r then rankDualMat F n φ A B else 0) = φ r := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n ^ 2) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  have hM_pos : (0 : ℝ) < (Matrix.rankFinset (Fin n) (Fin n) F r).card := by
    have hne : (Matrix.rankFinset (Fin n) (Fin n) F r).Nonempty :=
      ⟨rankNormalForm F n n r, (Matrix.mem_rankFinset r _).mpr (rank_rankNormalForm F hr)⟩
    exact_mod_cast Finset.card_pos.mpr hne
  rw [← Fintype.sum_prod_type']
  have hconst :
      ∑ p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
          (if (p.1 + p.2).rank = r then rankDualMat F n φ p.1 p.2 else 0) =
      (#{p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F | (p.1 + p.2).rank = r} : ℝ) *
        (φ r * ((Fintype.card F : ℝ) ^ (n ^ 2) *
          ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ))⁻¹) := by
    rw [← Finset.sum_filter]
    have hcongr :
        ∑ p ∈ Finset.univ.filter
            (fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ↦ (p.1 + p.2).rank = r),
          rankDualMat F n φ p.1 p.2 =
        ∑ _p ∈ Finset.univ.filter
            (fun p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ↦ (p.1 + p.2).rank = r),
          (φ r * ((Fintype.card F : ℝ) ^ (n ^ 2) *
            ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ))⁻¹) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [rankDualMat_apply, (Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, card_pairs_rank_eq]
  push_cast
  have hne : (Fintype.card F : ℝ) ^ (n ^ 2) *
      ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℝ) ≠ 0 :=
    (mul_pos hq_pos hM_pos).ne'
  field_simp [hne]

/-- **`lem:E_phi-metric` (2)** (`eq:E-phi-sum-rank-r-abs-values`, `ff-rank.tex:3052`):
for `r ≤ n`, `∑_{A, B : rk(A + B) = r} |(E_φ)_{A, B}| = |φ(r)|`. -/
theorem sum_abs_rankDualMat_of_rank (F : Type*) [Field F] [Fintype F]
    {n r : ℕ} (hr : r ≤ n) (φ : ℕ → ℝ) :
    ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) = |φ r| := by
  have h1 := sum_rankDualMat_of_rank F hr (fun i ↦ |φ i|)
  rw [← h1]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  split_ifs
  · rw [rankDualMat_apply, rankDualMat_apply, abs_mul,
      abs_of_nonneg (a := ((Fintype.card F : ℝ) ^ (n ^ 2) *
        ((Matrix.rankFinset (Fin n) (Fin n) F (A + B).rank).card : ℝ))⁻¹)
        (inv_nonneg.mpr (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))]
  · rfl

/-- **`lem:E_phi-metric` (3)** (`ff-rank.tex:3056`): `‖E_φ‖₁ = ∑_{r=0}^n |φ(r)|`. -/
theorem l1Norm_rankDualMat (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (φ : ℕ → ℝ) :
    l1Norm (rankDualMat F n φ) = ∑ r ∈ Finset.range (n + 1), |φ r| := by
  rw [l1Norm_eq_sum]
  have hpart (A B : Matrix (Fin n) (Fin n) F) :
      ‖rankDualMat F n φ A B‖ =
        ∑ r ∈ Finset.range (n + 1), (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) := by
    rw [Real.norm_eq_abs]
    have hmem : (A + B).rank ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have hle : (A + B).rank ≤ n := by
        simpa [Matrix.rank, finrank_fin_fun] using Submodule.finrank_le
          (LinearMap.range (A + B).mulVecLin)
      omega
    rw [Finset.sum_eq_single (A + B).rank]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hmem h
  simp_rw [hpart]
  calc ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
          ∑ r ∈ Finset.range (n + 1), (if (A + B).rank = r then |rankDualMat F n φ A B| else 0)
      = ∑ A : Matrix (Fin n) (Fin n) F, ∑ r ∈ Finset.range (n + 1),
          ∑ B : Matrix (Fin n) (Fin n) F,
            (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r ∈ Finset.range (n + 1), ∑ A : Matrix (Fin n) (Fin n) F,
          ∑ B : Matrix (Fin n) (Fin n) F,
            (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) :=
        Finset.sum_comm
    _ = ∑ r ∈ Finset.range (n + 1), |φ r| :=
        Finset.sum_congr rfl fun r hr ↦ sum_abs_rankDualMat_of_rank F
          (by have := Finset.mem_range.mp hr; omega) φ

/-- Multiplying on the left and right by invertible matrices preserves matrix rank. -/
private theorem rank_mul_GL {F : Type*} [Field F] {n : ℕ}
    (U V : Matrix.GeneralLinearGroup (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    (U.1 * X * V.1).rank = X.rank := by
  have hUinv : (U⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 * U.1 = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hVinv : V.1 * (V⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hUinj : Function.Injective U.1.mulVecLin := fun v₁ v₂ hv ↦ by
    have h := congrArg ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 *ᵥ ·) hv
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec] at h
    exact h
  have hVsurj : Function.Surjective V.1.mulVecLin := fun v ↦
    ⟨(V⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 *ᵥ v, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hVinv, Matrix.one_mulVec]⟩
  change finrank F (LinearMap.range (U.1 * X * V.1).mulVecLin) =
    finrank F (LinearMap.range X.mulVecLin)
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hVsurj,
    Submodule.map_top, Matrix.mulVecLin_mul, LinearMap.range_comp,
    (Submodule.equivMapOfInjective _ hUinj _).finrank_eq.symm]

/-- **Fourier transform of the rank-`r` indicator function** (`lem:f-t-spectrum`,
`ff-rank.tex:3088`): for `f_r(X) = 1_{rk X = r}` and any `M : Matrix (Fin n) (Fin n) F`,
`\hat{f_r}(M) = (|M_r^{n,n}| / q^{n^2}) * Γ_n(rk M, r)`. -/
theorem fourierCoeff_rankIndicator (F : Type*) [Field F] [Fintype F]
    {n r : ℕ} (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) F) :
    fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ if X.rank = r then (1 : ℂ) else 0) M =
      ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℂ) / ((Fintype.card F : ℂ) ^ (n ^ 2)) *
        gammaMat F n M.rank r := by
  classical
  set GLn := Matrix.GeneralLinearGroup (Fin n) F
  have hGL_ne : (Fintype.card GLn : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hMr_ne : ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℂ) ≠ 0 := by
    have hne : (Matrix.rankFinset (Fin n) (Fin n) F r).Nonempty :=
      ⟨rankNormalForm F n n r, (Matrix.mem_rankFinset r _).mpr (rank_rankNormalForm F hr)⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have htr_gl (U : GLn) : ∃ U' : GLn, U'.1 = U.1ᵀ := by
    refine ⟨⟨U.1ᵀ, (U⁻¹ : GLn).1ᵀ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
  let trEquiv : GLn ≃ GLn :=
    { toFun := fun U ↦ (htr_gl U).choose
      invFun := fun U ↦ (htr_gl U).choose
      left_inv := fun U ↦ by
        apply Units.ext
        rw [(htr_gl _).choose_spec, (htr_gl U).choose_spec, Matrix.transpose_transpose]
      right_inv := fun U ↦ by
        apply Units.ext
        rw [(htr_gl _).choose_spec, (htr_gl U).choose_spec, Matrix.transpose_transpose] }
  have htr_val (U : GLn) : (trEquiv U).1 = U.1ᵀ := (htr_gl U).choose_spec
  have hneg_rank : (-M).rank = M.rank := by
    change finrank F (LinearMap.range (-M).mulVecLin) = finrank F (LinearMap.range M.mulVecLin)
    have hrange : LinearMap.range (-M).mulVecLin = LinearMap.range M.mulVecLin := by
      ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨-w, by rw [Matrix.mulVec_neg]⟩
      · rintro ⟨w, rfl⟩; exact ⟨-w, by rw [Matrix.mulVec_neg, neg_neg]⟩
    rw [hrange]
  rw [fourierCoeff_eq_sum]
  have hfilt :
      ∑ X : Matrix (Fin n) (Fin n) F,
          (if X.rank = r then (1 : ℂ) else 0) * star (matChar M X) =
      ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, matChar (-M) X := by
    have h1 :
        ∑ X : Matrix (Fin n) (Fin n) F,
            (if X.rank = r then (1 : ℂ) else 0) * star (matChar M X) =
        ∑ X : Matrix (Fin n) (Fin n) F, if X.rank = r then matChar (-M) X else 0 := by
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      split_ifs <;> simp [star_matChar]
    rw [h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext X; simp [Matrix.mem_rankFinset]
  rw [hfilt]
  -- Average over `(U, V) ∈ GLn × GLn` preserving `rankFinset r`.
  have havg_UV (U V : GLn) :
      ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, matChar (-M) (U.1 * X * V.1) =
      ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, matChar (-M) X := by
    have hUinv : (U⁻¹ : GLn).1 * U.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hUinv' : U.1 * (U⁻¹ : GLn).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hVinv : V.1 * (V⁻¹ : GLn).1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hVinv' : (V⁻¹ : GLn).1 * V.1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    refine Finset.sum_bij (fun X _ ↦ U.1 * X * V.1)
      (fun X hX ↦ ?_) (fun X₁ _ X₂ _ h ↦ ?_) (fun Y hY ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Matrix.mem_rankFinset] at hX ⊢
      rw [rank_mul_GL, hX]
    · have h1 := congrArg (fun Z ↦ (U⁻¹ : GLn).1 * Z * (V⁻¹ : GLn).1) h
      simp only [Matrix.mul_assoc] at h1
      rw [← Matrix.mul_assoc (U⁻¹ : GLn).1, hUinv, Matrix.one_mul,
        ← Matrix.mul_assoc (U⁻¹ : GLn).1, hUinv, Matrix.one_mul,
        hVinv, Matrix.mul_one, Matrix.mul_one] at h1
      exact h1
    · rw [Matrix.mem_rankFinset] at hY
      refine ⟨(U⁻¹ : GLn).1 * Y * (V⁻¹ : GLn).1, ?_, ?_⟩
      · rw [Matrix.mem_rankFinset, rank_mul_GL, hY]
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.1, hUinv', Matrix.one_mul, hVinv', Matrix.mul_one]
  have hsum_gamma :
      ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, matChar (-M) X =
      ((Matrix.rankFinset (Fin n) (Fin n) F r).card : ℂ) * gammaMat F n M.rank r := by
    have hstep1 :
        ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, matChar (-M) X =
        ((Fintype.card GLn : ℂ) ^ 2)⁻¹ *
          ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r,
            ∑ U : GLn, ∑ V : GLn, matChar (U.1 * (-M) * V.1) X := by
      have h1 :
          ∑ U : GLn, ∑ V : GLn, ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r,
            matChar (-M) (U.1 * X * V.1) =
          ((Fintype.card GLn : ℂ) ^ 2) *
            ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, matChar (-M) X := by
        simp_rw [havg_UV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      have h2 :
          ∑ U : GLn, ∑ V : GLn, ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r,
            matChar (-M) (U.1 * X * V.1) =
          ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r,
            ∑ U : GLn, ∑ V : GLn, matChar (U.1 * (-M) * V.1) X := by
        calc ∑ U : GLn, ∑ V : GLn, ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r,
                matChar (-M) (U.1 * X * V.1)
            = ∑ U : GLn, ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, ∑ V : GLn,
                matChar (-M) (U.1 * X * V.1) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, ∑ U : GLn, ∑ V : GLn,
                matChar (-M) (U.1 * X * V.1) :=
              Finset.sum_comm
          _ = ∑ X ∈ Matrix.rankFinset (Fin n) (Fin n) F r, ∑ U : GLn, ∑ V : GLn,
                matChar ((trEquiv U).1 * (-M) * (trEquiv V).1) X := by
              refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun U _ ↦
                Finset.sum_congr rfl fun V _ ↦ ?_
              rw [matChar_eq_ffAddChar, matChar_eq_ffAddChar, matInner_mul_left_right,
                htr_val, htr_val]
          _ = _ := by
              refine Finset.sum_congr rfl fun X _ ↦ ?_
              rw [Fintype.sum_equiv trEquiv _ (fun U ↦ ∑ V : GLn,
                matChar (U.1 * (-M) * (trEquiv V).1) X) (fun _ ↦ rfl)]
              refine Finset.sum_congr rfl fun U _ ↦ ?_
              exact Fintype.sum_equiv trEquiv _ _ (fun _ ↦ rfl)
      rw [h2] at h1
      rw [h1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hGL_ne), one_mul]
    rw [hstep1, Finset.mul_sum]
    have hinner (X : Matrix (Fin n) (Fin n) F) :
        ((Fintype.card GLn : ℂ) ^ 2)⁻¹ *
          ∑ U : GLn, ∑ V : GLn, matChar (U.1 * (-M) * V.1) X =
        ((Matrix.rankFinset (Fin n) (Fin n) F M.rank).card : ℂ)⁻¹ *
          ∑ Y ∈ Matrix.rankFinset (Fin n) (Fin n) F M.rank, matChar Y X := by
      simpa [Complex.real_smul] using
        avg_GL_mul_rank (F := F) (E := ℂ) hneg_rank (fun Y ↦ matChar Y X)
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm, gammaMat_eq]
    field_simp [hMr_ne]
  rw [hsum_gamma]
  ring

/-- **Fourier spectrum of `E_φ`** (`lem:E_phi-spectral`, `ff-rank.tex:3126`):
for `E_φ` viewed as an additive matrix `f(A + B)`,
`q^{n^2} * \hat{f}(M) = q^{-n^2} * ∑_{t=0}^n φ(t) * Γ_n(rk M, t)`. -/
theorem fourierCoeff_rankDualMat (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (φ : ℕ → ℝ) (M : Matrix (Fin n) (Fin n) F) :
    ((Fintype.card F : ℂ) ^ (n ^ 2)) *
      fourierCoeff (fun X : Matrix (Fin n) (Fin n) F ↦ (rankDualMat F n φ 0 X : ℂ)) M =
    ((Fintype.card F : ℂ) ^ (n ^ 2))⁻¹ *
      ∑ t ∈ Finset.range (n + 1), (φ t : ℂ) * gammaMat F n M.rank t := by
  classical
  have hq_ne : ((Fintype.card F : ℂ) ^ (n ^ 2)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hf_eq (X : Matrix (Fin n) (Fin n) F) :
      (rankDualMat F n φ 0 X : ℂ) =
      ∑ t ∈ Finset.range (n + 1),
        ((φ t : ℂ) / ((Fintype.card F : ℂ) ^ (n ^ 2) *
          ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ))) *
        (if X.rank = t then (1 : ℂ) else 0) := by
    rw [rankDualMat_apply, zero_add]
    have hmem : X.rank ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      have hle : X.rank ≤ n := by
        simpa [Matrix.rank, finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range X.mulVecLin)
      omega
    rw [Finset.sum_eq_single X.rank]
    · simp [div_eq_mul_inv]
    · intro t _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hmem h
  rw [fourierCoeff_eq_sum]
  rw [← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  simp_rw [hf_eq, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htn : t ≤ n := by have := Finset.mem_range.mp ht; omega
  have hMt_ne : ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ) ≠ 0 := by
    have hne : (Matrix.rankFinset (Fin n) (Fin n) F t).Nonempty :=
      ⟨rankNormalForm F n n t, (Matrix.mem_rankFinset t _).mpr (rank_rankNormalForm F htn)⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have hind := fourierCoeff_rankIndicator F htn M
  rw [fourierCoeff_eq_sum] at hind
  have hsum_ind :
      ∑ X : Matrix (Fin n) (Fin n) F,
        (if X.rank = t then (1 : ℂ) else 0) * star (matChar M X) =
      ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ) * gammaMat F n M.rank t := by
    have h1 := congrArg (((Fintype.card F : ℂ) ^ (n ^ 2)) * ·) hind
    rw [← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul] at h1
    rw [h1]; field_simp [hq_ne]
  have hpull :
      ∑ X : Matrix (Fin n) (Fin n) F,
        ((φ t : ℂ) / ((Fintype.card F : ℂ) ^ (n ^ 2) *
          ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ))) *
        (if X.rank = t then (1 : ℂ) else 0) * star (matChar M X) =
      ((φ t : ℂ) / ((Fintype.card F : ℂ) ^ (n ^ 2) *
          ((Matrix.rankFinset (Fin n) (Fin n) F t).card : ℂ))) *
        ∑ X : Matrix (Fin n) (Fin n) F,
          (if X.rank = t then (1 : ℂ) else 0) * star (matChar M X) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ by ring
  rw [hpull, hsum_ind]
  field_simp [hq_ne, hMt_ne]

/-- **Spectral norm bound for `E_φ`** (`lem:E_phi-spectral`, `ff-rank.tex:3126`):
if `q^{-n^2} ‖∑_{t=0}^n φ(t) Γ_n(s, t)‖ ≤ C` for every `s ∈ {0, ..., n}`, then `‖E_φ‖ ≤ C`. -/
theorem specNorm_rankDualMat_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (φ : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ s ≤ n,
      ((Fintype.card F : ℝ) ^ (n ^ 2))⁻¹ *
        ‖∑ t ∈ Finset.range (n + 1), (φ t : ℂ) * gammaMat F n s t‖ ≤ C) :
    specNorm (rankDualMat F n φ) ≤ C := by
  rw [← specNorm_map_ofReal]
  have hmat : (rankDualMat F n φ).map Complex.ofReal =
      Matrix.of fun A B : Matrix (Fin n) (Fin n) F ↦ (rankDualMat F n φ 0 (A + B) : ℂ) := by
    ext A B
    simp only [Matrix.map_apply, Matrix.of_apply, rankDualMat_apply, zero_add]
  rw [hmat]
  refine specNorm_addMatrix_le (F := F) (n := n)
    (fun X ↦ (rankDualMat F n φ 0 X : ℂ)) hC fun M ↦ ?_
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (n ^ 2) := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  have h1 := congrArg norm (fourierCoeff_rankDualMat F n φ M)
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast] at h1
  rw [h1]
  have hMr : M.rank ≤ n := by
    simpa [Matrix.rank, finrank_fin_fun] using Submodule.finrank_le (LinearMap.range M.mulVecLin)
  exact hbound M.rank hMr

end DualMatrices

end Papers.arxiv_2410_20094
