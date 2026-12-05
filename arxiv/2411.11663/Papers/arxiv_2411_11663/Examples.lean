module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Calvert, Karmen Grizelj, Andrey
   Krutov, Pavle Pandžić, "Clifford algebras and Littlewood-Richardson coefficients",
   arXiv:2411.11663 (v1), https://arxiv.org/abs/2411.11663v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertCalculus
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2411_11663.TypeASchubertBridge

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.DegreeFiltration

/-!
# Two-Row Grassmannian Schur Evaluation Infrastructure and the `2 × 2` Clifford–Schubert Table

This module formalizes, under standard Lean axioms, the reusable two-row Schur evaluation and
matrix-Hadamard multiplication infrastructure together with the worked `2 × 2` Grassmannian example
(Example 3.1 of Section 3, of Calvert–Grizelj–Krutov–Pandžić,
`arXiv:2411.11663v1`), including verification and repair of the source's typographic discrepancies:

- **Two-row Schur evaluation and matrix-Hadamard infrastructure**: closed-form evaluation of
  `firstVarsSchur K 2 m μ` for every two-row partition `μ = (a, b)` (`b ≤ a`), explicit Weyl-orbit
  coordinates of `(2, m)`-shuffles acting on `weylVector ℚ (2 + m)`, general matrix-Hadamard
  multiplication `((u ᵥ* M) * (v ᵥ* M)) ᵥ* M⁻¹` and its identification with quotient multiplication
  in `weylInvariants ℚ k m ⧸ typeAShiftedIdeal ℚ k m ρ`, and recovery of
  `MvPolynomial.schubertClass` products and `TauCeti.LRTableau` counts under top-degree projection.
- **Example 3.1 (`\mathfrak{g} = \mathfrak{gl}_4`, `\mathfrak{k} = \mathfrak{gl}_2 \oplus
  \mathfrak{gl}_2`, `k = 2, m = 2`)**: the `6` Weyl-orbit points `σ • ρ`, the `6` Schur evaluation
  vectors `s_λ` in `ℚ^6`, the full invertible `6 × 6` change-of-basis matrices `ex31M` and
  `ex31MInv`, all `15` deformed bullet products `s_λ • s_μ`, and recovery of the Grassmannian
  Schubert ring `SchubertRing ℚ 2 2` across all `6 × 6` pairs.

## Main declarations

- Two-row Young diagram, Weyl-orbit, and matrix-Hadamard infrastructure:
  `Papers.arxiv_2411_11663.twoRowDiagram`, `Papers.arxiv_2411_11663.twoRowBox`,
  `Papers.arxiv_2411_11663.aeval_firstVarsSchur_twoRow`,
  `Papers.arxiv_2411_11663.permWeight_boxShuffle_zero`,
  `Papers.arxiv_2411_11663.permWeight_boxShuffle_one`,
  `Papers.arxiv_2411_11663.permWeight_boxShuffle_natAdd`,
  `Papers.arxiv_2411_11663.sum_fin10`, `Papers.arxiv_2411_11663.single_one_vecMul`,
  `Papers.arxiv_2411_11663.shiftedBasis_mul_degProj_eq_schubertClass_mul`,
  `Papers.arxiv_2411_11663.reindexed_hadamard_eq_quotient_mul`,
  `Papers.arxiv_2411_11663.reindexed_basis_mul_repr`.
- Example 3.1 (`k = 2, m = 2`):
  `Papers.arxiv_2411_11663.ex31Diag`, `Papers.arxiv_2411_11663.ex31Shuffle`,
  `Papers.arxiv_2411_11663.ex31OrbitPoints_eq`, `Papers.arxiv_2411_11663.ex31SchurEval_eq`,
  `Papers.arxiv_2411_11663.ex31M`, `Papers.arxiv_2411_11663.ex31MInv`,
  `Papers.arxiv_2411_11663.ex31M_eq_transpose_schurEvalMatrix`,
  `Papers.arxiv_2411_11663.ex31M_mul_ex31MInv`, `Papers.arxiv_2411_11663.ex31MInv_mul_ex31M`,
  `Papers.arxiv_2411_11663.ex31Bullet`, `Papers.arxiv_2411_11663.ex31Bullet_eq_quotient_mul`,
  `Papers.arxiv_2411_11663.ex31Bullet_dropLower_eq_degProj`,
  `Papers.arxiv_2411_11663.ex31Bullet_degProj_eq_schubertClass_mul`,
  `Papers.arxiv_2411_11663.ex31Bullet_degProj_eq_lrCoeff`.

## Source correspondence

- `main.tex`, Section 3, Example 3.1
  (lines 783–839): `ex31Shuffle`, `ex31Diag`, `ex31OrbitPoints_eq`, `ex31SchurEval_eq`, `ex31M`,
  `ex31MInv`, `ex31Bullet`, the `15` bullet product theorems `ex31_bullet_10_10` through
  `ex31_bullet_22_22`, `ex31Bullet_dropLower_eq_degProj`, `ex31Bullet_degProj_eq_schubertClass_mul`,
  and `ex31Bullet_degProj_eq_lrCoeff`.

## Formalization Notes

- In Example 3.1 (`main.tex`, line 798, `arXiv:2411.11663v1`),
  $s_{(1,1)}$ is typeset as $(\tfrac{3}{4} - \tfrac{3}{4}, -\tfrac{9}{4}, -\tfrac{1}{4},
  -\tfrac{3}{4}, \tfrac{3}{4})$ with a missing comma between $\tfrac{3}{4}$ and $-\tfrac{3}{4}$,
  producing a $5$-tuple starting with $0$ rather than the $6$-tuple
  $(\tfrac{3}{4}, -\tfrac{3}{4}, -\tfrac{9}{4}, -\tfrac{1}{4}, -\tfrac{3}{4}, \tfrac{3}{4}) \in
  \mathbb{Q}^6$ (`ex31_s11_missing_comma_discrepancy`).
- In Example 3.1 (`main.tex`, lines 803–817, `arXiv:2411.11663v1`),
  both displayed matrices $M$ and $M^{-1}$ have dimensions $5 \times 6$ rather than $6 \times 6$:
  $M$ omits its 4th row $s_{(1,1)} = (\tfrac{3}{4}, -\tfrac{3}{4}, -\tfrac{9}{4}, -\tfrac{1}{4},
  -\tfrac{3}{4}, \tfrac{3}{4})$ (`ex31MDisplayed_eq_submatrix`), $M^{-1}$ omits its 4th row
  $(\tfrac{81}{64}, 0, -\tfrac{9}{16}, \tfrac{9}{16}, 0, \tfrac{1}{4})$ corresponding to the 4th
  orbit point $(\tfrac{1}{2}, -\tfrac{1}{2}, \tfrac{3}{2}, -\tfrac{3}{2})$, and the $(3, 1)$ entry
  (`0`-indexed `(2, 0)`) of displayed $M^{-1}$ is $\tfrac{1}{16}$ rather than $\tfrac{1}{64}$, so
  no $6 \times 6$ matrix containing the displayed 3rd row $(\tfrac{1}{16}, 0, -\tfrac{1}{16},
  \tfrac{1}{16}, 0, \tfrac{1}{4})$ can be a left or right inverse of `ex31M`
  (`ex31MInvDisplayed_comparison` and `ex31MInvDisplayed_row2_not_inv`).
-/

public section

namespace Papers.arxiv_2411_11663

open scoped Matrix

/-! ### Two-Row Young Diagram and Two-Variable Schur Evaluation Helpers -/

section TwoRowHelpers

private theorem antitone_pair {a b : ℕ} (hab : b ≤ a) : Antitone (![a, b] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Young diagram with at most two rows of lengths `a` and `b` (`b ≤ a`). -/
def twoRowDiagram (a b : ℕ) (hab : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (![a, b] : Fin 2 → ℕ) (antitone_pair hab)

/-- Length of row `0` of `twoRowDiagram a b hab`. -/
theorem rowLen_zero_twoRowDiagram (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 0 = a := by
  simpa [twoRowDiagram] using
    YoungDiagram.rowLen_ofRowLensFin (![a, b] : Fin 2 → ℕ) (antitone_pair hab) 0

/-- Length of row `1` of `twoRowDiagram a b hab`. -/
theorem rowLen_one_twoRowDiagram (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).rowLen 1 = b := by
  simpa [twoRowDiagram] using
    YoungDiagram.rowLen_ofRowLensFin (![a, b] : Fin 2 → ℕ) (antitone_pair hab) 1

/-- Column `0` of `twoRowDiagram a b hab` has length at most `2`. -/
theorem colLen_zero_twoRowDiagram_le (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).colLen 0 ≤ 2 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le (![a, b] : Fin 2 → ℕ) (antitone_pair hab)

/-- Number of cells of `twoRowDiagram a b hab`. -/
theorem card_twoRowDiagram (a b : ℕ) (hab : b ≤ a) :
    (twoRowDiagram a b hab).card = a + b := by
  rw [twoRowDiagram, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_two]
  rfl

/-- Length of column `j` of `twoRowDiagram a b hab`. -/
theorem colLen_twoRowDiagram (a b : ℕ) (hab : b ≤ a) (j : ℕ) :
    (twoRowDiagram a b hab).colLen j = (if j < a then 1 else 0) + (if j < b then 1 else 0) := by
  set d := twoRowDiagram a b hab
  have hle2 : d.colLen j ≤ 2 :=
    (d.colLen_anti 0 j (Nat.zero_le j)).trans (colLen_zero_twoRowDiagram_le a b hab)
  have h0 : (0, j) ∈ d ↔ j < a := by
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_zero_twoRowDiagram]
  have h1 : (1, j) ∈ d ↔ j < b := by
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_one_twoRowDiagram]
  have hc0 : 0 < d.colLen j ↔ j < a := YoungDiagram.mem_iff_lt_colLen.symm.trans h0
  have hc1 : 1 < d.colLen j ↔ j < b := YoungDiagram.mem_iff_lt_colLen.symm.trans h1
  split_ifs with hja hjb <;> omega

/-- Two-row Young diagram `(a, b)` packaged in `YoungDiagram.BoxDiagram 2 m` for `b ≤ a ≤ m`. -/
@[expose] def twoRowBox {m : ℕ} (a b : ℕ) (hab : b ≤ a) (ham : a ≤ m) :
    YoungDiagram.BoxDiagram 2 m :=
  ⟨twoRowDiagram a b hab,
    YoungDiagram.fitsInBox_iff.mpr
      ⟨colLen_zero_twoRowDiagram_le a b hab, (rowLen_zero_twoRowDiagram a b hab).le.trans ham⟩⟩

/-- Length of row `0` of `twoRowBox a b hab ham`. -/
@[simp] theorem rowLen_zero_twoRowBox {m a b : ℕ} (hab : b ≤ a) (ham : a ≤ m) :
    (twoRowBox a b hab ham).1.rowLen 0 = a :=
  rowLen_zero_twoRowDiagram a b hab

/-- Length of row `1` of `twoRowBox a b hab ham`. -/
@[simp] theorem rowLen_one_twoRowBox {m a b : ℕ} (hab : b ≤ a) (ham : a ≤ m) :
    (twoRowBox a b hab ham).1.rowLen 1 = b :=
  rowLen_one_twoRowDiagram a b hab

/-- Number of cells of `twoRowBox a b hab ham`. -/
@[simp] theorem card_twoRowBox {m a b : ℕ} (hab : b ≤ a) (ham : a ≤ m) :
    (twoRowBox a b hab ham).1.card = a + b :=
  card_twoRowDiagram a b hab

/-- Length of column `j` of `twoRowBox a b hab ham`. -/
theorem colLen_twoRowBox {m a b : ℕ} (hab : b ≤ a) (ham : a ≤ m) (j : ℕ) :
    (twoRowBox a b hab ham).1.colLen j =
      (if j < a then 1 else 0) + (if j < b then 1 else 0) :=
  colLen_twoRowDiagram a b hab j

private theorem hsymm2_succ {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    (∑ p ∈ Finset.range (n + 2), x ^ p * y ^ (n + 1 - p)) =
      y * (∑ p ∈ Finset.range (n + 1), x ^ p * y ^ (n - p)) + x ^ (n + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsub : n + 1 - p = (n - p) + 1 := by
    have hp' := Finset.mem_range.mp hp; omega
  rw [hsub, pow_succ]; ring

/-- Closed-form evaluation of the two-variable Schur polynomial `firstVarsSchur K 2 m` for any
two-row diagram `twoRowDiagram a b hab` (`b ≤ a`) at a weight `γ : Fin (2 + m) → K`. -/
theorem aeval_firstVarsSchur_twoRow {K : Type*} [CommRing K] (m a b : ℕ) (hab : b ≤ a)
    (γ : Fin (2 + m) → K) :
    MvPolynomial.aeval γ (firstVarsSchur K 2 m (twoRowDiagram a b hab)).1 =
      (γ 0 * γ 1) ^ b * ∑ p ∈ Finset.range (a - b + 1), γ 0 ^ p * γ 1 ^ (a - b - p) := by
  have h1 : (firstVarsSchur K 2 m (twoRowDiagram a b hab)).1 =
      MvPolynomial.rename (Fin.castAdd m) (MvPolynomial.schurSym K 2 (twoRowDiagram a b hab)).1 :=
    by rw [coe_firstVarsSchur, ← MvPolynomial.coe_schurSym]
  rw [h1, MvPolynomial.aeval_rename,
    MvPolynomial.schurSym_eq_det_hsymmSym K 2 _ (colLen_zero_twoRowDiagram_le a b hab)]
  let f : Fin 2 → K := γ ∘ Fin.castAdd m
  have hf0 : f 0 = γ 0 := rfl
  have hf1 : f 1 = γ 1 :=
    congrArg γ (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + m)]))
  have heval : MvPolynomial.aeval f
      ((Matrix.of fun i j : Fin 2 ↦ MvPolynomial.hsymmSym K 2
        (((twoRowDiagram a b hab).rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det).1 =
      MvPolynomial.eval f (TauCeti.hsymmInt (Fin 2) K (a : ℤ)) *
        MvPolynomial.eval f (TauCeti.hsymmInt (Fin 2) K (b : ℤ)) -
      MvPolynomial.eval f (TauCeti.hsymmInt (Fin 2) K ((a + 1 : ℕ) : ℤ)) *
        MvPolynomial.eval f (TauCeti.hsymmInt (Fin 2) K ((b : ℤ) - 1)) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, rowLen_zero_twoRowDiagram,
      rowLen_one_twoRowDiagram, Nat.cast_zero, Nat.cast_one, sub_zero, add_zero,
      Subalgebra.coe_sub, Subalgebra.coe_mul, MvPolynomial.coe_hsymmSym, map_sub, map_mul,
      MvPolynomial.aeval_eq_eval]
    have hb' : (b : ℤ) - 1 + 1 = (b : ℤ) := by ring
    have ha' : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hb', ha']
  rw [heval]
  rcases b with _ | c
  · rw [TauCeti.hsymmInt_natCast 0]
    simp only [Nat.cast_zero, zero_sub, zero_add, Nat.zero_sub, TauCeti.hsymmInt_natCast,
      TauCeti.hsymmInt_of_neg (by omega : (-1 : ℤ) < 0), map_zero, mul_zero, sub_zero,
      TauCeti.eval_hsymm_fin_two, hf0, hf1, Nat.sub_zero, pow_zero, one_mul, Finset.range_one,
      Finset.sum_singleton, mul_one]
  · have hc : ((c + 1 : ℕ) : ℤ) - 1 = ((c : ℕ) : ℤ) := by omega
    rw [hc]
    simp only [TauCeti.hsymmInt_natCast, TauCeti.eval_hsymm_fin_two, hf0, hf1]
    rw [hsymm2_succ (γ 0) (γ 1) c, hsymm2_succ (γ 0) (γ 1) a]
    have hlin : (∑ p ∈ Finset.range (a + 1), γ 0 ^ p * γ 1 ^ (a - p)) *
          (γ 1 * ∑ p ∈ Finset.range (c + 1), γ 0 ^ p * γ 1 ^ (c - p) + γ 0 ^ (c + 1)) -
        (γ 1 * ∑ p ∈ Finset.range (a + 1), γ 0 ^ p * γ 1 ^ (a - p) + γ 0 ^ (a + 1)) *
          ∑ p ∈ Finset.range (c + 1), γ 0 ^ p * γ 1 ^ (c - p) =
        γ 0 ^ (c + 1) * ∑ p ∈ Finset.range (a + 1), γ 0 ^ p * γ 1 ^ (a - p) -
          γ 0 ^ (a + 1) * ∑ p ∈ Finset.range (c + 1), γ 0 ^ p * γ 1 ^ (c - p) := by ring
    rw [hlin]
    have hsplit : a + 1 = (a - c) + (c + 1) := by omega
    nth_rw 1 [hsplit]
    rw [Finset.sum_range_add]
    have htail : γ 0 ^ (c + 1) *
          ∑ q ∈ Finset.range (c + 1), γ 0 ^ (a - c + q) * γ 1 ^ (a - (a - c + q)) =
        γ 0 ^ (a + 1) * ∑ q ∈ Finset.range (c + 1), γ 0 ^ q * γ 1 ^ (c - q) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq_lt := Finset.mem_range.mp hq
      have hexp1 : (c + 1) + (a - c + q) = (a + 1) + q := by omega
      have hexp2 : a - (a - c + q) = c - q := by omega
      rw [← mul_assoc, ← pow_add, hexp1, hexp2, pow_add, mul_assoc]
    rw [mul_add, htail, add_sub_cancel_right]
    have hlen : a - c = a - (c + 1) + 1 := by omega
    rw [hlen, mul_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lt := Finset.mem_range.mp hp
    have hy : a - p = (c + 1) + (a - (c + 1) - p) := by omega
    rw [hy, pow_add]
    ring

/-- Coordinate `0` of `(boxDiagramEquivShuffle 2 m lam) • weylVector ℚ (2 + m)`. -/
theorem permWeight_boxShuffle_zero (m : ℕ) (lam : YoungDiagram.BoxDiagram 2 m) :
    permWeightAction ℚ (2 + m) (boxDiagramEquivShuffle 2 m lam).1 (weylVector ℚ (2 + m)) 0 =
      (lam.1.rowLen 0 : ℚ) + 1 - (((2 + m : ℕ) : ℚ) - 1) / 2 := by
  have h0 : (0 : Fin (2 + m)) = finSumFinEquiv (m := 2) (n := m) (.inl 0) := by ext; simp
  rw [h0, permWeightAction_boxDiagramEquivShuffle_weylVector_inl]
  norm_num; ring

/-- Coordinate `1` of `(boxDiagramEquivShuffle 2 m lam) • weylVector ℚ (2 + m)`. -/
theorem permWeight_boxShuffle_one (m : ℕ) (lam : YoungDiagram.BoxDiagram 2 m) :
    permWeightAction ℚ (2 + m) (boxDiagramEquivShuffle 2 m lam).1 (weylVector ℚ (2 + m)) 1 =
      (lam.1.rowLen 1 : ℚ) - (((2 + m : ℕ) : ℚ) - 1) / 2 := by
  have h1 : (1 : Fin (2 + m)) = finSumFinEquiv (m := 2) (n := m) (.inl 1) :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + m)])
  rw [h1, permWeightAction_boxDiagramEquivShuffle_weylVector_inl]
  norm_num; ring

/-- Coordinate `Fin.natAdd 2 j` of `(boxDiagramEquivShuffle 2 m lam) • weylVector ℚ (2 + m)`. -/
theorem permWeight_boxShuffle_natAdd (m : ℕ) (lam : YoungDiagram.BoxDiagram 2 m)
    (j : Fin m) :
    permWeightAction ℚ (2 + m) (boxDiagramEquivShuffle 2 m lam).1 (weylVector ℚ (2 + m))
        (Fin.natAdd 2 j) =
      (((2 + m : ℕ) : ℚ) - 1) / 2 - (j.val : ℚ) - (lam.1.colLen (m - 1 - j.val) : ℚ) :=
  permWeightAction_boxDiagramEquivShuffle_weylVector_inr ℚ 2 m lam j

end TwoRowHelpers

/-! ### Matrix-Hadamard Bullet Product and Schubert Projection Infrastructure -/

section HadamardSchubertInfra

private theorem sum_fin6 {R : Type*} [AddCommMonoid R] (f : Fin 6 → R) :
    ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- Expands a finite sum indexed by `Fin 10` into an explicit `10`-term sum. -/
theorem sum_fin10 {R : Type*} [AddCommMonoid R] (f : Fin 10 → R) :
    ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-- Left-multiplying a matrix `M` by the standard basis row vector `Pi.single i 1` extracts row
`M i`. -/
theorem single_one_vecMul {n m R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (M : Matrix n m R) (i : n) :
    (Pi.single i (1 : R)) ᵥ* M = M i := by
  ext j
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_eq_single i (fun x hx ↦ by simp [Pi.single_eq_of_ne hx])]
  simp

private theorem firstVarsSchur_symmInvariants_homogeneous (k m : ℕ)
    (ν : YoungDiagram.BoxDiagram k m) :
    ((symmetricAlgebraInvariantsEquivWeylInvariants ℚ k m).symm
      (firstVarsSchur ℚ k m ν.1)).1 ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ
        (Module.Dual ℚ (Fin (k + m) → ℚ)) ν.1.card := by
  let e := symmetricAlgebraInvariantsEquivWeylInvariants ℚ k m
  rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff (b := stdDualBasis ℚ (k + m)),
    ← coe_symmetricAlgebraInvariantsEquivWeylInvariants_apply ℚ k m
      (e.symm (firstVarsSchur ℚ k m ν.1)),
    e.apply_symm_apply, coe_firstVarsSchur]
  exact TauCeti.isHomogeneous_diagramSchurPoly.rename_isHomogeneous

private theorem top_le_span_positiveWeylIdeal_firstVarsSchur (k m : ℕ) :
    ⊤ ≤ Submodule.span ℚ
      (Set.range fun ν : YoungDiagram.BoxDiagram k m ↦
        Ideal.Quotient.mk
          (positiveWeylIdeal (permWeightAction ℚ (k + m)).dual (youngSubgroup k m))
          ((symmetricAlgebraInvariantsEquivWeylInvariants ℚ k m).symm
            (firstVarsSchur ℚ k m ν.1))) := by
  let τ := permWeightAction ℚ (k + m)
  let Wk := youngSubgroup k m
  let e := symmetricAlgebraInvariantsEquivWeylInvariants ℚ k m
  let b : YoungDiagram.BoxDiagram k m →
      Representation.symmetricAlgebraInvariants (τ.dual.comp Wk.subtype) :=
    fun ν ↦ e.symm (firstVarsSchur ℚ k m ν.1)
  rintro q -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  let bPos := basisQuotientTypeAPositiveIdeal ℚ k m
  let α := fun ν ↦ bPos.repr (Ideal.Quotient.mk (typeAPositiveIdeal ℚ k m) (e p)) ν
  have hmem_pos : p - ∑ ν, α ν • b ν ∈ positiveWeylIdeal τ.dual Wk := by
    rw [← comap_typeAPositiveIdeal ℚ k m, Ideal.mem_comap]
    change e (p - ∑ ν, α ν • b ν) ∈ typeAPositiveIdeal ℚ k m
    rw [map_sub, map_sum]
    have hsum : ∑ ν, e (α ν • b ν) = ∑ ν, α ν • firstVarsSchur ℚ k m ν.1 :=
      Finset.sum_congr rfl fun ν _ ↦ by
        change e (α ν • e.symm (firstVarsSchur ℚ k m ν.1)) = _
        rw [map_smul, e.apply_symm_apply]
    rw [hsum, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ, map_sub, map_sum]
    have hsum2 : ∑ ν, (Ideal.Quotient.mkₐ ℚ (typeAPositiveIdeal ℚ k m))
        (α ν • firstVarsSchur ℚ k m ν.1) = ∑ ν, α ν • bPos ν :=
      Finset.sum_congr rfl fun ν _ ↦ by
        rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, basisQuotientTypeAPositiveIdeal_apply]
    rw [hsum2, Ideal.Quotient.mkₐ_eq_mk, bPos.sum_repr, sub_self]
  have hq_eq : Ideal.Quotient.mk (positiveWeylIdeal τ.dual Wk) p =
      ∑ ν, α ν • Ideal.Quotient.mk (positiveWeylIdeal τ.dual Wk) (b ν) := by
    rw [← sub_eq_zero]
    have hmk : ∑ ν, α ν • Ideal.Quotient.mk (positiveWeylIdeal τ.dual Wk) (b ν) =
        Ideal.Quotient.mk (positiveWeylIdeal τ.dual Wk) (∑ ν, α ν • b ν) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk ℚ, map_sum]
      exact (Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, Ideal.Quotient.mkₐ_eq_mk]).symm
    rw [hmk, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem_pos
  rw [hq_eq]
  exact Submodule.sum_mem _ fun ν _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)

private theorem basis_repr_eq_of_eq_sum {ι R M : Type*} [Fintype ι]
    [Semiring R] [AddCommMonoid M] [Module R M]
    (b0 : Module.Basis ι R M) (x : M) (c' : ι → R) (h : x = ∑ i, c' i • b0 i) (ν : ι) :
    b0.repr x ν = c' ν := by
  classical
  change ((Finsupp.lapply ν : (ι →₀ R) →ₗ[R] R).comp b0.repr.toLinearMap) x = c' ν
  rw [h, map_sum, Finset.sum_eq_single ν]
  · simp
  · intro i _ hne
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private theorem quotient_basis_mul_eq_sum {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℚ A]
    (I : Ideal A) (f : ι → A) (b0 : Module.Basis ι ℚ (A ⧸ I))
    (hb0 : ∀ i, b0 i = Ideal.Quotient.mk I (f i))
    (i j : ι) (c' : ι → ℚ) (r : A) (hr : r ∈ I)
    (hprod : f i * f j = (∑ x, c' x • f x) + r) :
    b0 i * b0 j = ∑ x, c' x • b0 x := by
  let π := Ideal.Quotient.mkₐ ℚ I
  have hb0' : ∀ x, b0 x = π (f x) := hb0
  rw [hb0' i, hb0' j, ← map_mul, hprod, map_add, map_sum]
  have hr0 : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
  rw [hr0, add_zero]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, hb0' x]

private theorem algEquiv_quotient_mul_eq_sum {ι A B : Type*} [Fintype ι]
    [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (I : Ideal A) (φ : (A ⧸ I) ≃ₐ[ℚ] B) (f : ι → A) (g : ι → B)
    (hφ : ∀ x, φ (Ideal.Quotient.mk I (f x)) = g x)
    (i j : ι) (w : ι → ℚ)
    (hmem : f i * f j - ∑ x, w x • f x ∈ I) :
    ∑ x, w x • g x = g i * g j := by
  let π := Ideal.Quotient.mkₐ ℚ I
  have hφ' : ∀ x, φ (π (f x)) = g x := hφ
  have h0 : φ (π (f i * f j - ∑ x, w x • f x)) = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  rw [map_sub, map_mul, map_sum, map_sub, map_mul, map_sum, sub_eq_zero] at h0
  symm
  rw [← hφ' i, ← hφ' j, h0]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, hφ' x]

private theorem sub_topDeg_mem_positiveWeylIdeal {ι : Type*} [Fintype ι] (k m : ℕ)
    {ρ : Fin (k + m) → ℚ} (hρ : Function.Injective ρ)
    (b : ι → Representation.symmetricAlgebraInvariants
      ((permWeightAction ℚ (k + m)).dual.comp (youngSubgroup k m).subtype))
    (deg : ι → ℕ)
    (hb_hom : ∀ ν : ι, (b ν).1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ
      (Module.Dual ℚ (Fin (k + m) → ℚ)) (deg ν))
    (lam mu : ι) (c' : ι → ℚ)
    (r' : Representation.symmetricAlgebraInvariants
      ((permWeightAction ℚ (k + m)).dual.comp (youngSubgroup k m).subtype))
    (hc'_zero : ∀ ν : ι, deg lam + deg mu < deg ν → c' ν = 0)
    (hr'_mem : r' ∈ shiftedWeylIdeal (permWeightAction ℚ (k + m)).dual (youngSubgroup k m)
      (Module.Dual.eval ℚ (Fin (k + m) → ℚ) ρ))
    (hprod_eq : b lam * b mu = ∑ ν, c' ν • b ν + r') :
    b lam * b mu - ∑ ν, (if deg ν = deg lam + deg mu then c' ν else 0) • b ν ∈
      positiveWeylIdeal (permWeightAction ℚ (k + m)).dual (youngSubgroup k m) := by
  set d := deg lam + deg mu
  have hprod_hom : (b lam * b mu).1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ
      (Module.Dual ℚ (Fin (k + m) → ℚ)) d := by
    rw [Subalgebra.coe_mul]
    exact SetLike.GradedMul.mul_mem (hb_hom lam) (hb_hom mu)
  have hprod_filt : b lam * b mu ∈
      invariantsFiltration (permWeightAction ℚ (k + m)).dual (youngSubgroup k m) d := by
    rw [mem_invariantsFiltration_iff]
    exact TauCeti.Algebra.range_pow_le_wordFiltration _ d hprod_hom
  have hP_hom : (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν).1 ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Module.Dual ℚ (Fin (k + m) → ℚ)) d := by
    rw [Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum]
    refine sub_mem hprod_hom (Submodule.sum_mem _ fun ν _ ↦ ?_)
    rw [SetLike.val_smul]
    split_ifs with hν
    · rw [← hν]; exact Submodule.smul_mem _ _ (hb_hom ν)
    · rw [zero_smul]; exact Submodule.zero_mem _
  have hr'_eq : r' = b lam * b mu - ∑ ν, c' ν • b ν := by rw [hprod_eq, add_sub_cancel_left]
  have hr'_filt : r' ∈
      invariantsFiltration (permWeightAction ℚ (k + m)).dual (youngSubgroup k m) d := by
    rw [hr'_eq]
    refine sub_mem hprod_filt (Submodule.sum_mem _ fun ν _ ↦ ?_)
    by_cases hle : deg ν ≤ d
    · refine Submodule.smul_mem _ _ ?_
      rw [mem_invariantsFiltration_iff]
      exact TauCeti.Algebra.wordFiltration_mono _ hle
        (TauCeti.Algebra.range_pow_le_wordFiltration _ (deg ν) (hb_hom ν))
    · rw [hc'_zero ν (not_le.mp hle), zero_smul]; exact Submodule.zero_mem _
  have hPr'_prev :
      (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) - r' ∈
        invariantsFiltrationPrevious (permWeightAction ℚ (k + m)).dual (youngSubgroup k m) d := by
    have hdiff :
        (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) - r' =
          ∑ ν, (c' ν - if deg ν = d then c' ν else 0) • b ν := by
      rw [hr'_eq, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ν _ ↦ (sub_smul _ _ _).symm
    rw [hdiff]
    refine Submodule.sum_mem _ fun ν _ ↦ ?_
    split_ifs with heq
    · rw [sub_self, zero_smul]; exact Submodule.zero_mem _
    · rw [sub_zero]
      by_cases hlt : deg ν < d
      · obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.zero_le _).trans_lt hlt).ne'
        rw [hd', mem_invariantsFiltrationPrevious_iff,
          TauCeti.Algebra.wordFiltrationPrevious_succ]
        exact Submodule.smul_mem _ _ <|
          TauCeti.Algebra.wordFiltration_mono _ (Nat.le_of_lt_succ (hd' ▸ hlt)) <|
            TauCeti.Algebra.range_pow_le_wordFiltration _ (deg ν) (hb_hom ν)
      · rw [hc'_zero ν (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)), zero_smul]
        exact Submodule.zero_mem _
  exact (mem_positiveWeylIdeal_iff_exists_shiftedWeylIdeal_dual
    (permWeightAction ℚ (k + m)) (youngSubgroup k m) (shuffles k m)
    (Module.Dual.eval ℚ (Fin (k + m) → ℚ) ρ)
    (pseudoreflectionSubgroup_permWeightAction ℚ (k + m))
    (permWeightAction_injective ℚ (k + m)) (existsUnique_youngSubgroup_mul_shuffle k m)
    (injective_dual_dual_eval hρ) hP_hom).mpr ⟨r', hr'_mem, hr'_filt, hPr'_prev⟩

/-- For any `k, m : ℕ` and coordinate-distinct `ρ : Fin (k + m) → ℚ`, the
`basisQuotientTypeAShiftedIdeal` expansion of `[s_λ] * [s_μ]` vanishes in degrees `> |λ| + |μ|`
and its degree-`(|λ| + |μ|)` slice recovers `σ_λ * σ_μ` in `SchubertRing ℚ k m`. -/
theorem shiftedBasis_mul_degProj_eq_schubertClass_mul (k m : ℕ)
    {ρ : Fin (k + m) → ℚ} (hρ : Function.Injective ρ)
    (lam mu : YoungDiagram.BoxDiagram k m) :
    let bShift := basisQuotientTypeAShiftedIdeal ℚ k m hρ
    let c : YoungDiagram.BoxDiagram k m → ℚ :=
      fun ν ↦ bShift.repr (bShift lam * bShift mu) ν
    (∀ ν : YoungDiagram.BoxDiagram k m, lam.1.card + mu.1.card < ν.1.card → c ν = 0) ∧
      (∑ ν : YoungDiagram.BoxDiagram k m,
          (if ν.1.card = lam.1.card + mu.1.card then c ν else 0) •
            MvPolynomial.schubertClass ℚ k m ν.1 =
        MvPolynomial.schubertClass ℚ k m lam.1 * MvPolynomial.schubertClass ℚ k m mu.1) := by
  intro bShift c
  let e := symmetricAlgebraInvariantsEquivWeylInvariants ℚ k m
  let b : YoungDiagram.BoxDiagram k m →
      Representation.symmetricAlgebraInvariants
        ((permWeightAction ℚ (k + m)).dual.comp (youngSubgroup k m).subtype) :=
    fun ν ↦ e.symm (firstVarsSchur ℚ k m ν.1)
  let deg : YoungDiagram.BoxDiagram k m → ℕ := fun ν ↦ ν.1.card
  have hb_hom := firstVarsSchur_symmInvariants_homogeneous k m
  have hb_span := top_le_span_positiveWeylIdeal_firstVarsSchur k m
  set d := deg lam + deg mu
  have hprod_filt : b lam * b mu ∈
      invariantsFiltration (permWeightAction ℚ (k + m)).dual (youngSubgroup k m) d := by
    rw [mem_invariantsFiltration_iff]
    exact TauCeti.Algebra.range_pow_le_wordFiltration _ d <| by
      rw [Subalgebra.coe_mul]
      exact SetLike.GradedMul.mul_mem (hb_hom lam) (hb_hom mu)
  obtain ⟨c', r', hc'_zero, hr'_mem, hprod_eq⟩ :=
    exists_sum_of_mem_invariantsFiltration_of_span_positiveWeylIdeal
      (permWeightAction ℚ (k + m)).dual (youngSubgroup k m)
      (Module.Dual.eval ℚ (Fin (k + m) → ℚ) ρ) b deg hb_hom hb_span d hprod_filt
  have hc_eq : c = c' := by
    have her' : e r' ∈ typeAShiftedIdeal ℚ k m ρ := by
      have hcomap := comap_typeAShiftedIdeal ℚ k m ρ
      have hmem : r' ∈ (typeAShiftedIdeal ℚ k m ρ).comap e.toRingHom := by
        rwa [hcomap]
      exact hmem
    have he_prod := congrArg e hprod_eq
    rw [map_add, map_mul, map_sum] at he_prod
    have hsum_e : ∑ x, e (c' x • b x) = ∑ x, c' x • firstVarsSchur ℚ k m x.1 :=
      Finset.sum_congr rfl fun x _ ↦ by
        change e (c' x • e.symm (firstVarsSchur ℚ k m x.1)) = _
        rw [map_smul, e.apply_symm_apply]
    have hlhs_e : e (b lam) * e (b mu) = firstVarsSchur ℚ k m lam.1 * firstVarsSchur ℚ k m mu.1 :=
      by dsimp only [b]; rw [e.apply_symm_apply, e.apply_symm_apply]
    rw [hlhs_e, hsum_e] at he_prod
    have hq_shift : bShift lam * bShift mu = ∑ x, c' x • bShift x :=
      quotient_basis_mul_eq_sum (typeAShiftedIdeal ℚ k m ρ)
        (fun ν : YoungDiagram.BoxDiagram k m ↦ firstVarsSchur ℚ k m ν.1) bShift
        (basisQuotientTypeAShiftedIdeal_apply ℚ k m hρ) lam mu c' (e r') her' he_prod
    funext ν
    exact basis_repr_eq_of_eq_sum bShift (bShift lam * bShift mu) c' hq_shift ν
  have hc_zero : ∀ ν : YoungDiagram.BoxDiagram k m, d < deg ν → c ν = 0 := by
    rw [hc_eq]; exact hc'_zero
  refine ⟨hc_zero, ?_⟩
  have hP_pos := sub_topDeg_mem_positiveWeylIdeal k m hρ b deg hb_hom lam mu c' r'
    hc'_zero hr'_mem hprod_eq
  have heP_pos : e (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) ∈
      typeAPositiveIdeal ℚ k m := by
    have hcomap := comap_typeAPositiveIdeal ℚ k m
    have hmem : b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν ∈
        (typeAPositiveIdeal ℚ k m).comap e.toRingHom := by rwa [hcomap]
    exact hmem
  have heP_eq : e (b lam * b mu - ∑ ν, (if deg ν = d then c' ν else 0) • b ν) =
      firstVarsSchur ℚ k m lam.1 * firstVarsSchur ℚ k m mu.1 -
        ∑ ν, (if deg ν = d then c ν else 0) • firstVarsSchur ℚ k m ν.1 := by
    rw [hc_eq, map_sub, map_mul, map_sum]
    congr 1
    · dsimp only [b]; rw [e.apply_symm_apply, e.apply_symm_apply]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      change e ((if deg ν = d then c' ν else 0) • e.symm (firstVarsSchur ℚ k m ν.1)) = _
      rw [map_smul, e.apply_symm_apply]
  rw [heP_eq] at heP_pos
  exact algEquiv_quotient_mul_eq_sum (typeAPositiveIdeal ℚ k m)
    (typeAPositiveQuotientEquivSchubert ℚ k m)
    (fun ν : YoungDiagram.BoxDiagram k m ↦ firstVarsSchur ℚ k m ν.1)
    (fun ν : YoungDiagram.BoxDiagram k m ↦ MvPolynomial.schubertClass ℚ k m ν.1)
    (fun ν ↦ typeAPositiveQuotientEquivSchubert_mk_firstVarsSchur ℚ k m ν.1)
    lam mu (fun ν ↦ if deg ν = d then c ν else 0) heP_pos

/-- Connects any reindexed evaluation matrix `M = ((schurEvalMatrix ℚ k m ρ).submatrix eS eD)ᵀ` and
its left inverse `MInv` (`MInv * M = 1`) to multiplication in the quotient algebra
`weylInvariants ℚ k m ⧸ typeAShiftedIdeal ℚ k m ρ`. -/
theorem reindexed_hadamard_eq_quotient_mul {N : ℕ} {k m : ℕ}
    {ρ : Fin (k + m) → ℚ} (hρ : Function.Injective ρ)
    (eS : Fin N ≃ shuffles k m) (eD : Fin N ≃ YoungDiagram.BoxDiagram k m)
    {M MInv : Matrix (Fin N) (Fin N) ℚ}
    (hM : M = ((schurEvalMatrix ℚ k m ρ).submatrix eS eD)ᵀ)
    (hInv : MInv * M = 1) (u v : Fin N → ℚ) :
    let b := (basisQuotientTypeAShiftedIdeal ℚ k m hρ).reindex eD.symm
    (((u ᵥ* M) * (v ᵥ* M)) ᵥ* MInv) =
      fun r ↦ b.repr (b.equivFun.symm u * b.equivFun.symm v) r := by
  intro b
  let φ := typeAShiftedQuotientAlgEquiv ℚ k m hρ
  have hb_apply (r : Fin N) :
      b r = Ideal.Quotient.mk (typeAShiftedIdeal ℚ k m ρ) (firstVarsSchur ℚ k m (eD r).1) := by
    simp [b, Module.Basis.reindex_apply, Equiv.symm_symm]
  have hφ_vec (w : Fin N → ℚ) (c : Fin N) :
      φ (b.equivFun.symm w) (eS c) = (w ᵥ* M) c := by
    have hw : b.equivFun.symm w = ∑ r : Fin N, w r • b r := b.equivFun_symm_apply w
    rw [hw, map_sum, Finset.sum_apply, Matrix.vecMul, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hb_apply, typeAShiftedQuotientAlgEquiv_mk, hM,
      Matrix.transpose_apply, Matrix.submatrix_apply, schurEvalMatrix_apply, typeAOrbitEval_apply,
      mul_comm]
  set z : Fin N → ℚ := ((u ᵥ* M) * (v ᵥ* M)) ᵥ* MInv
  have hzM : z ᵥ* M = (u ᵥ* M) * (v ᵥ* M) := by
    dsimp only [z]
    rw [Matrix.vecMul_vecMul, hInv, Matrix.vecMul_one]
  have hφ_eq : φ (b.equivFun.symm z) = φ (b.equivFun.symm u * b.equivFun.symm v) := by
    ext σ
    obtain ⟨c, rfl⟩ := eS.surjective σ
    rw [hφ_vec z c, hzM, Pi.mul_apply, map_mul, Pi.mul_apply, hφ_vec u c, hφ_vec v c]
  have hbe := φ.injective hφ_eq
  funext r
  rw [← hbe, ← b.equivFun_apply]
  exact (congr_fun (b.equivFun.apply_symm_apply z) r).symm

end HadamardSchubertInfra

/-! ### Example 3.1: `\mathfrak{g} = \mathfrak{gl}_4`, `k = 2, m = 2` (`2 × 2` Box) -/

section Example31

private def ex31DiagFun : Fin 6 → YoungDiagram.BoxDiagram 2 2
  | 0 => twoRowBox 0 0 le_rfl (by decide)
  | 1 => twoRowBox 1 0 (by decide) (by decide)
  | 2 => twoRowBox 2 0 (by decide) le_rfl
  | 3 => twoRowBox 1 1 le_rfl (by decide)
  | 4 => twoRowBox 2 1 (by decide) le_rfl
  | 5 => twoRowBox 2 2 le_rfl le_rfl

private theorem ex31DiagFun_bijective : Function.Bijective ex31DiagFun := by
  refine (Fintype.bijective_iff_injective_and_card ex31DiagFun).mpr
    ⟨?_, by simp only [Fintype.card_fin, YoungDiagram.BoxDiagram.card_boxDiagram,
      Nat.reduceAdd]; decide⟩
  intro i j hij
  have h0 := congrArg (fun d : YoungDiagram.BoxDiagram 2 2 ↦ d.1.rowLen 0) hij
  have h1 := congrArg (fun d : YoungDiagram.BoxDiagram 2 2 ↦ d.1.rowLen 1) hij
  clear hij
  fin_cases i <;> fin_cases j <;> simp_all [ex31DiagFun]

/-- Ordered bijection from `Fin 6` onto `YoungDiagram.BoxDiagram 2 2` listing the six partitions
`(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (2, 2)`. -/
noncomputable def ex31Diag : Fin 6 ≃ YoungDiagram.BoxDiagram 2 2 :=
  Equiv.ofBijective ex31DiagFun ex31DiagFun_bijective

/-- Row-length pairs `(rowLen 0, rowLen 1)` of `ex31Diag`. -/
theorem ex31Diag_rowLens :
    (fun i : Fin 6 ↦ ((ex31Diag i).1.rowLen 0, (ex31Diag i).1.rowLen 1)) =
      ![(0, 0), (1, 0), (2, 0), (1, 1), (2, 1), (2, 2)] := by
  ext i <;> fin_cases i <;> simp [ex31Diag, ex31DiagFun]

/-- Partition sizes `(ex31Diag i).1.card` for `i : Fin 6`. -/
@[simp, grind =] theorem ex31Diag_card (i : Fin 6) :
    (ex31Diag i).1.card = (![0, 1, 2, 2, 3, 4] : Fin 6 → ℕ) i := by
  fin_cases i <;> simp [ex31Diag, ex31DiagFun]

private def ex31Perm6 : Equiv.Perm (Fin 6) where
  toFun := ![5, 4, 2, 3, 1, 0]
  invFun := ![5, 4, 2, 3, 1, 0]
  left_inv := by decide
  right_inv := by decide

/-- Ordered bijection from `Fin 6` onto `shuffles 2 2` indexing the six `(2, 2)`-shuffles of the
Weyl vector `weylVector ℚ 4 = (3/2, 1/2, -1/2, -3/2)`. -/
noncomputable def ex31Shuffle : Fin 6 ≃ shuffles 2 2 :=
  ex31Perm6.trans (ex31Diag.trans (boxDiagramEquivShuffle 2 2))

/-- Explicit formula for `ex31Shuffle` via `boxDiagramEquivShuffle 2 2`. -/
theorem ex31Shuffle_def (r : Fin 6) :
    ex31Shuffle r = boxDiagramEquivShuffle 2 2
      (ex31Diag ((![5, 4, 2, 3, 1, 0] : Fin 6 → Fin 6) r)) := (rfl)

/-- The six Weyl-orbit points `σ • ρ ∈ ℚ^4` for `σ ∈ shuffles 2 2` and
`ρ = (3/2, 1/2, -1/2, -3/2)`. -/
theorem ex31OrbitPoints_eq :
    (fun r : Fin 6 ↦ permWeightAction ℚ 4 (ex31Shuffle r).1 (weylVector ℚ 4)) =
      ![![3 / 2, 1 / 2, -1 / 2, -3 / 2],
        ![3 / 2, -1 / 2, 1 / 2, -3 / 2],
        ![3 / 2, -3 / 2, 1 / 2, -1 / 2],
        ![1 / 2, -1 / 2, 3 / 2, -3 / 2],
        ![1 / 2, -3 / 2, 3 / 2, -1 / 2],
        ![-1 / 2, -3 / 2, 3 / 2, 1 / 2]] := by
  ext r j
  change permWeightAction ℚ (2 + 2) (ex31Shuffle r).1 (weylVector ℚ (2 + 2)) j = _
  have hj : j = 0 ∨ j = 1 ∨ j = Fin.natAdd 2 (0 : Fin 2) ∨ j = Fin.natAdd 2 (1 : Fin 2) := by
    fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl | rfl
  · rw [ex31Shuffle_def, permWeight_boxShuffle_zero]
    fin_cases r <;> norm_num [ex31Diag, ex31DiagFun]
  · rw [ex31Shuffle_def, permWeight_boxShuffle_one]
    fin_cases r <;> norm_num [ex31Diag, ex31DiagFun]
  · rw [ex31Shuffle_def, permWeight_boxShuffle_natAdd]
    fin_cases r <;> norm_num [ex31Diag, ex31DiagFun, colLen_twoRowBox]
  · rw [ex31Shuffle_def, permWeight_boxShuffle_natAdd]
    fin_cases r <;> norm_num [ex31Diag, ex31DiagFun, colLen_twoRowBox]

/-- Full `6 × 6` Schur evaluation matrix `M` (`rows = BoxDiagram 2 2`, `cols = shuffles 2 2`) for
`\mathfrak{gl}_4 / (\mathfrak{gl}_2 \oplus \mathfrak{gl}_2)`, including the 4th row `s_{(1, 1)}`. -/
def ex31M : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![1, 1, 1, 1, 1, 1],
      ![2, 1, 0, 0, -1, -2],
      ![13 / 4, 7 / 4, 9 / 4, 1 / 4, 7 / 4, 13 / 4],
      ![3 / 4, -3 / 4, -9 / 4, -1 / 4, -3 / 4, 3 / 4],
      ![3 / 2, -3 / 4, 0, 0, 3 / 4, -3 / 2],
      ![9 / 16, 9 / 16, 81 / 16, 1 / 16, 9 / 16, 9 / 16]]

/-- Explicit matrix entries of `ex31M`. -/
theorem ex31M_def : ex31M = Matrix.of
    ![![1, 1, 1, 1, 1, 1],
      ![2, 1, 0, 0, -1, -2],
      ![13 / 4, 7 / 4, 9 / 4, 1 / 4, 7 / 4, 13 / 4],
      ![3 / 4, -3 / 4, -9 / 4, -1 / 4, -3 / 4, 3 / 4],
      ![3 / 2, -3 / 4, 0, 0, 3 / 4, -3 / 2],
      ![9 / 16, 9 / 16, 81 / 16, 1 / 16, 9 / 16, 9 / 16]] := (rfl)

/-- Full `6 × 6` inverse matrix `M⁻¹` (`rows = shuffles 2 2`, `cols = BoxDiagram 2 2`) for
`\mathfrak{gl}_4 / (\mathfrak{gl}_2 \oplus \mathfrak{gl}_2)`, restoring the 4th row and the
`1 / 64` entry at `(2, 0)`. -/
def ex31MInv : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![3 / 64, 1 / 8, 1 / 16, 13 / 48, 1 / 6, 1 / 12],
      ![-3 / 16, 1 / 4, 1 / 4, -7 / 12, -1 / 3, -1 / 3],
      ![1 / 64, 0, -1 / 16, 1 / 16, 0, 1 / 4],
      ![81 / 64, 0, -9 / 16, 9 / 16, 0, 1 / 4],
      ![-3 / 16, -1 / 4, 1 / 4, -7 / 12, 1 / 3, -1 / 3],
      ![3 / 64, -1 / 8, 1 / 16, 13 / 48, -1 / 6, 1 / 12]]

/-- Explicit matrix entries of `ex31MInv`. -/
theorem ex31MInv_def : ex31MInv = Matrix.of
    ![![3 / 64, 1 / 8, 1 / 16, 13 / 48, 1 / 6, 1 / 12],
      ![-3 / 16, 1 / 4, 1 / 4, -7 / 12, -1 / 3, -1 / 3],
      ![1 / 64, 0, -1 / 16, 1 / 16, 0, 1 / 4],
      ![81 / 64, 0, -9 / 16, 9 / 16, 0, 1 / 4],
      ![-3 / 16, -1 / 4, 1 / 4, -7 / 12, 1 / 3, -1 / 3],
      ![3 / 64, -1 / 8, 1 / 16, 13 / 48, -1 / 6, 1 / 12]] := (rfl)

/-- `ex31M` is the transpose of `schurEvalMatrix ℚ 2 2 (weylVector ℚ 4)` reindexed along
`ex31Shuffle` and `ex31Diag`. -/
theorem ex31M_eq_transpose_schurEvalMatrix :
    ex31M = ((schurEvalMatrix ℚ 2 2 (weylVector ℚ 4)).submatrix ex31Shuffle ex31Diag)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, schurEvalMatrix_apply]
  have horb := congr_fun (congr_fun ex31OrbitPoints_eq j)
  fin_cases i
  · change ex31M 0 j = MvPolynomial.aeval _ (firstVarsSchur ℚ 2 2 (twoRowDiagram 0 0 le_rfl)).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex31M]
  · change ex31M 1 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 2 (twoRowDiagram 1 0 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex31M, Finset.sum_range_succ]
  · change ex31M 2 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 2 (twoRowDiagram 2 0 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex31M, Finset.sum_range_succ]
  · change ex31M 3 j = MvPolynomial.aeval _ (firstVarsSchur ℚ 2 2 (twoRowDiagram 1 1 le_rfl)).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex31M]
  · change ex31M 4 j =
      MvPolynomial.aeval _ (firstVarsSchur ℚ 2 2 (twoRowDiagram 2 1 (by decide))).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex31M, Finset.sum_range_succ]
  · change ex31M 5 j = MvPolynomial.aeval _ (firstVarsSchur ℚ 2 2 (twoRowDiagram 2 2 le_rfl)).1
    rw [aeval_firstVarsSchur_twoRow, horb 0, horb 1]
    fin_cases j <;> norm_num [ex31M]

/-- All six Schur evaluation vectors `j ↦ ev_ρ(s_{ex31Diag i})(ex31Shuffle j)` in `ℚ^6`. -/
theorem ex31SchurEval_eq (i : Fin 6) :
    (fun j : Fin 6 ↦
        typeAOrbitEval ℚ 2 2 (weylVector ℚ 4) (firstVarsSchur ℚ 2 2 (ex31Diag i).1)
          (ex31Shuffle j)) =
      ex31M i := by
  ext j
  rw [ex31M_eq_transpose_schurEvalMatrix, Matrix.transpose_apply, Matrix.submatrix_apply,
    schurEvalMatrix_apply, typeAOrbitEval_apply]

/-- Explicit evaluation of `s_{(1, 1)}` across the six `(2, 2)`-shuffles equals the `6`-tuple
`![3/4, -3/4, -9/4, -1/4, -3/4, 3/4]`, whereas subtracting `3/4 - 3/4` at the first entry gives
`0 ≠ 3/4`. -/
theorem ex31_s11_missing_comma_discrepancy :
    (fun j : Fin 6 ↦
        typeAOrbitEval ℚ 2 2 (weylVector ℚ 4) (firstVarsSchur ℚ 2 2 (ex31Diag 3).1)
          (ex31Shuffle j)) =
      ![3 / 4, -3 / 4, -9 / 4, -1 / 4, -3 / 4, 3 / 4] ∧
    typeAOrbitEval ℚ 2 2 (weylVector ℚ 4) (firstVarsSchur ℚ 2 2 (ex31Diag 3).1)
        (ex31Shuffle 0) ≠ (3 / 4 : ℚ) - 3 / 4 := by
  rw [ex31SchurEval_eq 3]
  refine ⟨by ext j; fin_cases j <;> norm_num [ex31M], ?_⟩
  have h := congr_fun (ex31SchurEval_eq 3) 0
  rw [h]
  norm_num [ex31M]

/-- Right-inverse verification `ex31M * ex31MInv = 1`. -/
theorem ex31M_mul_ex31MInv : ex31M * ex31MInv = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin6, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [ex31M, ex31MInv]

/-- Left-inverse verification `ex31MInv * ex31M = 1`. -/
theorem ex31MInv_mul_ex31M : ex31MInv * ex31M = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin6, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> norm_num [ex31M, ex31MInv]

/-- Matrix inverse identity `ex31M⁻¹ = ex31MInv`. -/
@[simp] theorem ex31M_inv : ex31M⁻¹ = ex31MInv :=
  Matrix.inv_eq_right_inv ex31M_mul_ex31MInv

/-- The `5 × 6` matrix `M` literally typeset for `\mathfrak{gl}_4 / (\mathfrak{gl}_2 \oplus
\mathfrak{gl}_2)`, omitting the 4th row `s_{(1, 1)}`. -/
def ex31MDisplayed : Matrix (Fin 5) (Fin 6) ℚ :=
  Matrix.of
    ![![1, 1, 1, 1, 1, 1],
      ![2, 1, 0, 0, -1, -2],
      ![13 / 4, 7 / 4, 9 / 4, 1 / 4, 7 / 4, 13 / 4],
      ![3 / 2, -3 / 4, 0, 0, 3 / 4, -3 / 2],
      ![9 / 16, 9 / 16, 81 / 16, 1 / 16, 9 / 16, 9 / 16]]

/-- The `5 × 6` matrix `M⁻¹` literally typeset for `\mathfrak{gl}_4 / (\mathfrak{gl}_2 \oplus
\mathfrak{gl}_2)`, omitting the 4th row and displaying `1 / 16` at `(2, 0)`. -/
def ex31MInvDisplayed : Matrix (Fin 5) (Fin 6) ℚ :=
  Matrix.of
    ![![3 / 64, 1 / 8, 1 / 16, 13 / 48, 1 / 6, 1 / 12],
      ![-3 / 16, 1 / 4, 1 / 4, -7 / 12, -1 / 3, -1 / 3],
      ![1 / 16, 0, -1 / 16, 1 / 16, 0, 1 / 4],
      ![-3 / 16, -1 / 4, 1 / 4, -7 / 12, 1 / 3, -1 / 3],
      ![3 / 64, -1 / 8, 1 / 16, 13 / 48, -1 / 6, 1 / 12]]

/-- `ex31MDisplayed` equals `ex31M` with row `3` (`s_{(1, 1)}`) deleted. -/
theorem ex31MDisplayed_eq_submatrix :
    ex31MDisplayed = ex31M.submatrix ![0, 1, 2, 4, 5] id := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ex31MDisplayed, ex31M]

/-- Rows `0, 1, 3, 4` of `ex31MInvDisplayed` agree with rows `0, 1, 4, 5` of `ex31MInv`, while row
`2` differs solely at column `0` (`1 / 16` instead of `1 / 64`). -/
theorem ex31MInvDisplayed_comparison :
    ex31MInvDisplayed 0 = ex31MInv 0 ∧
    ex31MInvDisplayed 1 = ex31MInv 1 ∧
    ex31MInvDisplayed 3 = ex31MInv 4 ∧
    ex31MInvDisplayed 4 = ex31MInv 5 ∧
    ex31MInvDisplayed 2 0 = 1 / 16 ∧
    ex31MInv 2 0 = 1 / 64 ∧
    ∀ j : Fin 6, j ≠ 0 → ex31MInvDisplayed 2 j = ex31MInv 2 j := by
  refine ⟨by ext j; fin_cases j <;> norm_num [ex31MInvDisplayed, ex31MInv],
    by ext j; fin_cases j <;> norm_num [ex31MInvDisplayed, ex31MInv],
    by ext j; fin_cases j <;> norm_num [ex31MInvDisplayed, ex31MInv],
    by ext j; fin_cases j <;> norm_num [ex31MInvDisplayed, ex31MInv],
    by norm_num [ex31MInvDisplayed],
    by norm_num [ex31MInv], fun j hj ↦ ?_⟩
  fin_cases j <;> simp_all [ex31MInvDisplayed, ex31MInv]

/-- No `6 × 6` rational matrix `N` containing the displayed 3rd row `![1/16, 0, -1/16, 1/16, 0,
1/4]` at any row index `r` can be a left or right inverse of `ex31M`. -/
theorem ex31MInvDisplayed_row2_not_inv (N : Matrix (Fin 6) (Fin 6) ℚ) (r : Fin 6)
    (hr : N r = ex31MInvDisplayed 2) :
    N * ex31M ≠ 1 ∧ ex31M * N ≠ 1 := by
  have hnot_left : N * ex31M ≠ 1 := fun h ↦ by
    have h0 := congr_fun (congr_fun h r) 0
    rw [Matrix.mul_apply, sum_fin6] at h0
    have hr' := congr_fun hr
    rw [hr' 0, hr' 1, hr' 2, hr' 3, hr' 4, hr' 5] at h0
    fin_cases r <;> norm_num [ex31MInvDisplayed, ex31M, Matrix.one_apply] at h0
  exact ⟨hnot_left, fun hright ↦ hnot_left (mul_eq_one_comm.mp hright)⟩

/-- Standard coordinate basis vector `e_i ∈ ℚ^6` representing `s_{ex31Diag i}`. -/
def ex31Basis (i : Fin 6) : Fin 6 → ℚ := Pi.single i 1

/-- Explicit definition of `ex31Basis`. -/
theorem ex31Basis_def (i : Fin 6) : ex31Basis i = Pi.single i 1 := (rfl)

/-- Coordinate evaluation of `ex31Basis i` at `k`. -/
@[simp, grind =] theorem ex31Basis_apply (i k : Fin 6) :
    ex31Basis i k = if k = i then 1 else 0 :=
  Pi.single_apply i 1 k

/-- Deformed Clifford–Schur bullet multiplication `u • v = ((u ᵥ* ex31M) * (v ᵥ* ex31M)) ᵥ*
ex31MInv` on `ℚ^6`. -/
def ex31Bullet (u v : Fin 6 → ℚ) : Fin 6 → ℚ :=
  ((u ᵥ* ex31M) * (v ᵥ* ex31M)) ᵥ* ex31MInv

/-- Explicit formula for `ex31Bullet`. -/
theorem ex31Bullet_def (u v : Fin 6 → ℚ) :
    ex31Bullet u v = ((u ᵥ* ex31M) * (v ᵥ* ex31M)) ᵥ* ex31MInv := (rfl)

/-- Commutativity of `ex31Bullet`. -/
theorem ex31Bullet_comm (u v : Fin 6 → ℚ) : ex31Bullet u v = ex31Bullet v u := by
  simp [ex31Bullet, mul_comm]

private theorem ex31Bullet_basis_apply (i j k : Fin 6) :
    ex31Bullet (ex31Basis i) (ex31Basis j) k =
      ex31M i 0 * ex31M j 0 * ex31MInv 0 k +
      ex31M i 1 * ex31M j 1 * ex31MInv 1 k +
      ex31M i 2 * ex31M j 2 * ex31MInv 2 k +
      ex31M i 3 * ex31M j 3 * ex31MInv 3 k +
      ex31M i 4 * ex31M j 4 * ex31MInv 4 k +
      ex31M i 5 * ex31M j 5 * ex31MInv 5 k := by
  rw [ex31Bullet, ex31Basis_def, ex31Basis_def, single_one_vecMul, single_one_vecMul,
    Matrix.vecMul, dotProduct, sum_fin6]
  simp only [Pi.mul_apply]

/-- `ex31Bullet` coincides with multiplication in the shifted Weyl quotient algebra
`weylInvariants ℚ 2 2 ⧸ typeAShiftedIdeal ℚ 2 2 (weylVector ℚ 4)` in the basis
`basisQuotientTypeAShiftedIdeal` reindexed by `ex31Diag`. -/
theorem ex31Bullet_eq_quotient_mul (u v : Fin 6 → ℚ) :
    let b := (basisQuotientTypeAShiftedIdeal ℚ 2 2 (weylVector_injective ℚ 4)).reindex ex31Diag.symm
    ex31Bullet u v = fun r ↦ b.repr (b.equivFun.symm u * b.equivFun.symm v) r :=
  reindexed_hadamard_eq_quotient_mul (weylVector_injective ℚ 4) ex31Shuffle ex31Diag
    ex31M_eq_transpose_schurEvalMatrix ex31MInv_mul_ex31M u v

/-- Bullet product `s_{(1,0)} • s_{(1,0)} = s_{(1,1)} + s_{(2,0)}` in `ℚ^6`. -/
theorem ex31_bullet_10_10 :
    ex31Bullet (ex31Basis 1) (ex31Basis 1) = ex31Basis 3 + ex31Basis 2 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(2,0)} = (5 / 2) s_{(1,0)} + s_{(2,1)}` in `ℚ^6`. -/
theorem ex31_bullet_10_20 :
    ex31Bullet (ex31Basis 1) (ex31Basis 2) = (5 / 2 : ℚ) • ex31Basis 1 + ex31Basis 4 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(1,1)} = s_{(2,1)}` in `ℚ^6`. -/
theorem ex31_bullet_10_11 :
    ex31Bullet (ex31Basis 1) (ex31Basis 3) = ex31Basis 4 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(2,1)} = (9 / 16) s_{(0,0)} + (5 / 2) s_{(1,1)} + s_{(2,2)}` in
`ℚ^6`. -/
theorem ex31_bullet_10_21 :
    ex31Bullet (ex31Basis 1) (ex31Basis 4) =
      (9 / 16 : ℚ) • ex31Basis 0 + (5 / 2 : ℚ) • ex31Basis 3 + ex31Basis 5 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,0)} • s_{(2,2)} = (9 / 16) s_{(1,0)}` in `ℚ^6`. -/
theorem ex31_bullet_10_22 :
    ex31Bullet (ex31Basis 1) (ex31Basis 5) = (9 / 16 : ℚ) • ex31Basis 1 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(2,0)} = (5 / 2) s_{(1,1)} + (5 / 2) s_{(2,0)} + s_{(2,2)}` in
`ℚ^6`. -/
theorem ex31_bullet_20_20 :
    ex31Bullet (ex31Basis 2) (ex31Basis 2) =
      (5 / 2 : ℚ) • ex31Basis 3 + (5 / 2 : ℚ) • ex31Basis 2 + ex31Basis 5 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(2,0)} = (9 / 16) s_{(0,0)} + (5 / 2) s_{(1,1)}` in `ℚ^6`. -/
theorem ex31_bullet_11_20 :
    ex31Bullet (ex31Basis 3) (ex31Basis 2) =
      (9 / 16 : ℚ) • ex31Basis 0 + (5 / 2 : ℚ) • ex31Basis 3 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(2,1)} = (9 / 16) s_{(1,0)} + (5 / 2) s_{(2,1)}` in `ℚ^6`. -/
theorem ex31_bullet_20_21 :
    ex31Bullet (ex31Basis 2) (ex31Basis 4) =
      (9 / 16 : ℚ) • ex31Basis 1 + (5 / 2 : ℚ) • ex31Basis 4 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(2,0)} • s_{(2,2)} = (9 / 16) s_{(1,1)} + (5 / 2) s_{(2,2)}` in `ℚ^6`. -/
theorem ex31_bullet_20_22 :
    ex31Bullet (ex31Basis 2) (ex31Basis 5) =
      (9 / 16 : ℚ) • ex31Basis 3 + (5 / 2 : ℚ) • ex31Basis 5 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(1,1)} = s_{(2,2)}` in `ℚ^6`. -/
theorem ex31_bullet_11_11 :
    ex31Bullet (ex31Basis 3) (ex31Basis 3) = ex31Basis 5 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(2,1)} = (9 / 16) s_{(1,0)}` in `ℚ^6`. -/
theorem ex31_bullet_11_21 :
    ex31Bullet (ex31Basis 3) (ex31Basis 4) = (9 / 16 : ℚ) • ex31Basis 1 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(1,1)} • s_{(2,2)} = (9 / 16) s_{(2,0)} - (5 / 2) s_{(2,2)}` in `ℚ^6`. -/
theorem ex31_bullet_11_22 :
    ex31Bullet (ex31Basis 3) (ex31Basis 5) =
      (9 / 16 : ℚ) • ex31Basis 2 - (5 / 2 : ℚ) • ex31Basis 5 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(2,1)} = (9 / 16) s_{(1,1)} + (9 / 16) s_{(2,0)}` in `ℚ^6`. -/
theorem ex31_bullet_21_21 :
    ex31Bullet (ex31Basis 4) (ex31Basis 4) =
      (9 / 16 : ℚ) • ex31Basis 3 + (9 / 16 : ℚ) • ex31Basis 2 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(2,1)} • s_{(2,2)} = (9 / 16) s_{(2,1)}` in `ℚ^6`. -/
theorem ex31_bullet_21_22 :
    ex31Bullet (ex31Basis 4) (ex31Basis 5) = (9 / 16 : ℚ) • ex31Basis 4 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Bullet product `s_{(2,2)} • s_{(2,2)} = (81 / 256) s_{(0,0)} + (45 / 32) s_{(1,1)} -
(45 / 32) s_{(2,0)} + (25 / 4) s_{(2,2)}` in `ℚ^6`. -/
theorem ex31_bullet_22_22 :
    ex31Bullet (ex31Basis 5) (ex31Basis 5) =
      (81 / 256 : ℚ) • ex31Basis 0 + (45 / 32 : ℚ) • ex31Basis 3 -
        (45 / 32 : ℚ) • ex31Basis 2 + (25 / 4 : ℚ) • ex31Basis 5 := by
  ext k; rw [ex31Bullet_basis_apply]; fin_cases k <;> norm_num [ex31M, ex31MInv, ex31Basis_apply]

/-- Homogeneous degree-`d` coordinate projection on `ℚ^6` indexed by `ex31Diag`. -/
noncomputable def ex31DegProj (d : ℕ) (u : Fin 6 → ℚ) : Fin 6 → ℚ :=
  fun k ↦ if (ex31Diag k).1.card = d then u k else 0

/-- Explicit definition of `ex31DegProj`. -/
theorem ex31DegProj_def (d : ℕ) (u : Fin 6 → ℚ) :
    ex31DegProj d u = fun k ↦ if (ex31Diag k).1.card = d then u k else 0 := (rfl)

/-- Coordinate evaluation of `ex31DegProj d u` at `k`. -/
@[simp, grind =] theorem ex31DegProj_apply (d : ℕ) (u : Fin 6 → ℚ) (k : Fin 6) :
    ex31DegProj d u k = if (ex31Diag k).1.card = d then u k else 0 := (rfl)

/-- Coordinates of the product of two reindexed basis vectors in `basisQuotientTypeAShiftedIdeal`
match the un-reindexed basis expansion evaluated along the bijection `eD`. -/
theorem reindexed_basis_mul_repr {N k m : ℕ} {ρ : Fin (k + m) → ℚ}
    (hρ : Function.Injective ρ) (eD : Fin N ≃ YoungDiagram.BoxDiagram k m) (i j r : Fin N) :
    let bShift := basisQuotientTypeAShiftedIdeal ℚ k m hρ
    let b := bShift.reindex eD.symm
    b.repr (b.equivFun.symm (Pi.single i 1) * b.equivFun.symm (Pi.single j 1)) r =
      bShift.repr (bShift (eD i) * bShift (eD j)) (eD r) := by
  intro bShift b
  have hbi (s : Fin N) : b.equivFun.symm (Pi.single s 1) = bShift (eD s) := by
    rw [b.equivFun_symm_apply, Finset.sum_eq_single s]
    · simp only [Pi.single_eq_same, one_smul, b, Module.Basis.reindex_apply, Equiv.symm_symm]
    · intro t _ hne; rw [Pi.single_eq_of_ne hne, zero_smul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hbi i, hbi j]
  simp only [b, Module.Basis.repr_reindex_apply, Equiv.symm_symm]

/-- Deleting coordinates of partition size strictly below `|λ| + |μ|` in `ex31Bullet` coincides
with projecting onto exact partition size `|λ| + |μ|`. -/
theorem ex31Bullet_dropLower_eq_degProj (i j k : Fin 6) :
    (if (ex31Diag i).1.card + (ex31Diag j).1.card ≤ (ex31Diag k).1.card then
        ex31Bullet (ex31Basis i) (ex31Basis j) k else 0) =
      ex31DegProj ((ex31Diag i).1.card + (ex31Diag j).1.card)
        (ex31Bullet (ex31Basis i) (ex31Basis j)) k := by
  let bShift := basisQuotientTypeAShiftedIdeal ℚ 2 2 (weylVector_injective ℚ 4)
  have hrepr : ex31Bullet (ex31Basis i) (ex31Basis j) k =
      bShift.repr (bShift (ex31Diag i) * bShift (ex31Diag j)) (ex31Diag k) :=
    (congr_fun (ex31Bullet_eq_quotient_mul (ex31Basis i) (ex31Basis j)) k).trans
      (reindexed_basis_mul_repr (weylVector_injective ℚ 4) ex31Diag i j k)
  obtain ⟨hzero, -⟩ := shiftedBasis_mul_degProj_eq_schubertClass_mul 2 2
    (weylVector_injective ℚ 4) (ex31Diag i) (ex31Diag j)
  rw [ex31DegProj_apply, hrepr]
  split_ifs with hle heq heq
  · rfl
  · exact hzero (ex31Diag k) (lt_of_le_of_ne hle (Ne.symm heq))
  · exact False.elim (hle (le_of_eq heq.symm))
  · rfl

/-- Projecting `ex31Bullet (ex31Basis i) (ex31Basis j)` to degree `|λ| + |μ|` recovers the exact
Schubert product `σ_λ * σ_μ` in `SchubertRing ℚ 2 2` for all `i, j : Fin 6`. -/
theorem ex31Bullet_degProj_eq_schubertClass_mul (i j : Fin 6) :
    ∑ k : Fin 6,
        ex31DegProj ((ex31Diag i).1.card + (ex31Diag j).1.card)
          (ex31Bullet (ex31Basis i) (ex31Basis j)) k •
            MvPolynomial.schubertClass ℚ 2 2 (ex31Diag k).1 =
      MvPolynomial.schubertClass ℚ 2 2 (ex31Diag i).1 *
        MvPolynomial.schubertClass ℚ 2 2 (ex31Diag j).1 := by
  let bShift := basisQuotientTypeAShiftedIdeal ℚ 2 2 (weylVector_injective ℚ 4)
  have hrepr (k : Fin 6) : ex31Bullet (ex31Basis i) (ex31Basis j) k =
      bShift.repr (bShift (ex31Diag i) * bShift (ex31Diag j)) (ex31Diag k) :=
    (congr_fun (ex31Bullet_eq_quotient_mul (ex31Basis i) (ex31Basis j)) k).trans
      (reindexed_basis_mul_repr (weylVector_injective ℚ 4) ex31Diag i j k)
  obtain ⟨-, hschub⟩ := shiftedBasis_mul_degProj_eq_schubertClass_mul 2 2
    (weylVector_injective ℚ 4) (ex31Diag i) (ex31Diag j)
  rw [← hschub]
  refine Equiv.sum_comp ex31Diag
    (fun ν ↦ (if ν.1.card = (ex31Diag i).1.card + (ex31Diag j).1.card then
        bShift.repr (bShift (ex31Diag i) * bShift (ex31Diag j)) ν else 0) •
      MvPolynomial.schubertClass ℚ 2 2 ν.1) |>.symm.trans ?_ |> Eq.symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ex31DegProj_apply, hrepr k]

/-- For all `i, j, k : Fin 6`, the degree-projected `k`-th coordinate of `ex31Bullet` equals the
Littlewood–Richardson coefficient `|LR(ex31Diag i, ex31Diag k, ex31Diag j)|`. -/
theorem ex31Bullet_degProj_eq_lrCoeff (i j k : Fin 6) :
    ex31DegProj ((ex31Diag i).1.card + (ex31Diag j).1.card)
        (ex31Bullet (ex31Basis i) (ex31Basis j)) k =
      (Nat.card (TauCeti.LRTableau (ex31Diag i).1 (ex31Diag k).1 (ex31Diag j).1) : ℚ) := by
  have heq := (ex31Bullet_degProj_eq_schubertClass_mul i j).trans
    (MvPolynomial.schubertClass_mul_schubertClass ℚ (ex31Diag i) (ex31Diag j))
  rw [← Equiv.sum_comp ex31Diag] at heq
  let sb := (MvPolynomial.schubertBasis ℚ 2 2).reindex ex31Diag.symm
  have hsb (r : Fin 6) : MvPolynomial.schubertClass ℚ 2 2 (ex31Diag r).1 = sb r := by
    simp [sb, Module.Basis.reindex_apply, Equiv.symm_symm]
  simp_rw [hsb] at heq
  let evalK : MvPolynomial.SchubertRing ℚ 2 2 →ₗ[ℚ] ℚ :=
    (Finsupp.lapply k : (Fin 6 →₀ ℚ) →ₗ[ℚ] ℚ).comp sb.repr.toLinearMap
  have hrepr := congrArg evalK heq
  simpa only [evalK, map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    sb.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul, mul_boole,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hrepr

end Example31

end Papers.arxiv_2411_11663
