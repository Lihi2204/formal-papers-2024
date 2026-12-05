module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Rumyantsev, "Fast matrix
   representation for Clifford algebras", arXiv:2410.06103, https://arxiv.org/abs/2410.06103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2410_06103.FastTransform

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Left-Spinor Basis and Minimal-Ideal Matrix Structure

Formalization of Section 2.4 (left-spinor decomposition, erratum counterexamples, and repaired
butterfly/matrix identities) and Section 2.5 (minimal-ideal orthogonal projectors `P_σ`, positive
blades `e^ρ`, signed matrix units `e^ρ P_σ` and `P_σ e^ρ`, left- and right-ideal decompositions,
and the `4 × 4` matrix example for `Cl(2, 2)`) of Gleb Rumyantsev, *"Fast matrix representation
for Clifford algebras"* (`arXiv:2410.06103`), in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06103.printedLeftRec`,
  `Papers.arxiv_2410_06103.printedLeftRec_bladeQuarter`,
  `Papers.arxiv_2410_06103.printedLeftRec_not_mul`,
  `Papers.arxiv_2410_06103.printedLeftInv_counterexample`,
  `Papers.arxiv_2410_06103.projNeg_bladeQuarter_printed_counterexample`:
  printed left-spinor recursive operator and inverse formula (Section 2.4) and intermediate
  negative-projection display (Section 2.1) with compiling counterexamples.
- `Papers.arxiv_2410_06103.leftBladeQuarter`,
  `Papers.arxiv_2410_06103.leftBladeQuarter_mul_projPos`,
  `Papers.arxiv_2410_06103.leftBladeQuarter_mul_projNeg`,
  `Papers.arxiv_2410_06103.leftSpinor_of_leftBladeQuarter`,
  `Papers.arxiv_2410_06103.leftBladeQuarter_of_leftSpinor`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_leftBladeQuarter`,
  `Papers.arxiv_2410_06103.bladeQuarter_mul_projPos`,
  `Papers.arxiv_2410_06103.bladeQuarter_mul_projNeg`,
  `Papers.arxiv_2410_06103.leftSpinor_of_bladeQuarter`,
  `Papers.arxiv_2410_06103.bladeQuarter_of_leftSpinor`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_bladeQuarter_left`:
  repaired left-projection, butterfly, and recursive matrix identities in both conventions.
- `Papers.arxiv_2410_06103.minIdealProjFactor`, `Papers.arxiv_2410_06103.minIdealProj`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_minIdealProj`,
  `Papers.arxiv_2410_06103.minIdealProj_mul_self`,
  `Papers.arxiv_2410_06103.minIdealProj_mul_of_ne`, `Papers.arxiv_2410_06103.sum_minIdealProj`:
  minimal-ideal orthogonal projectors `P_σ` in `SplitClifford R n n` and diagonal units `E_{σ, σ}`.
- `Papers.arxiv_2410_06103.posBlade`, `Papers.arxiv_2410_06103.bitWeight`,
  `Papers.arxiv_2410_06103.bladeProjExp`, `Papers.arxiv_2410_06103.bladeProjSign`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_posBlade_mul_minIdealProj`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_minIdealProj_mul_posBlade`,
  `Papers.arxiv_2410_06103.eq_leftIdealSum`, `Papers.arxiv_2410_06103.eq_rightIdealSum`,
  `Papers.arxiv_2410_06103.fastMatrixEquiv_two_leftIdealSum`:
  positive blades `e^ρ`, signed matrix formulas for `e^ρ P_σ` and `P_σ e^ρ`, left- and right-ideal
  basis decompositions, and `4 × 4` matrix verification for `Cl(2, 2)`.

## Source correspondence

- Section 2.1 (`clifft.tex`, line 168): `projNeg_bladeQuarter_printed_counterexample`.
- Section 2.4 (`clifft.tex`, lines 450–498): `printedLeftRec`, `printedLeftRec_bladeQuarter`,
  `printedLeftRec_not_mul`, `printedLeftInv_counterexample`,
  `negGen_last_mul_posGen_last_mul_projPos`, `negGen_last_mul_posGen_last_mul_projNeg`,
  `leftBladeQuarter`, `leftBladeQuarter_mul_projPos`, `leftBladeQuarter_mul_projNeg`,
  `leftSpinor_of_leftBladeQuarter`, `leftBladeQuarter_of_leftSpinor`,
  `fastMatrixEquiv_leftBladeQuarter`, `bladeQuarter_mul_projPos`, `bladeQuarter_mul_projNeg`,
  `leftSpinor_of_bladeQuarter`, `bladeQuarter_of_leftSpinor`, `fastMatrixEquiv_bladeQuarter_left`.
- Section 2.5 (`clifft.tex`, lines 501–532): `minIdealProjFactor`, `minIdealProj`,
  `fastMatrixEquiv_minIdealProj`, `minIdealProj_mul_self`, `minIdealProj_mul_of_ne`,
  `sum_minIdealProj`, `posBlade`, `bitWeight`, `bladeProjExp`, `bladeProjSign`,
  `fastMatrixEquiv_posBlade_mul_minIdealProj`, `fastMatrixEquiv_minIdealProj_mul_posBlade`,
  `fastMatrixEquiv_leftIdealSum_apply`, `eq_leftIdealSum`, `fastMatrixEquiv_rightIdealSum_apply`,
  `eq_rightIdealSum`, `fastMatrixEquiv_two_leftIdealSum`.

## Formalization Notes

- Section 2.1 (`clifft.tex`, line 168): in the intermediate display for `P_- a`, the first term on
  the right-hand side is printed as `P_+ A_{00}` rather than `P_- A_{00}`
  (`projNeg_bladeQuarter_printed_counterexample`); the subsequent line (`a_0^- = A_{00} - A_{11}`)
  and `projNeg_mul_bladeQuarter` give the exact formula.
- Section 2.4 (`clifft.tex`, lines 451–496): in the left-projection equations (lines 453–454,
  461–462, 469–470), `ẽ P_± = ∓ e P_±` (opposite in sign to `P_± ẽ = ± P_± e`) was inverted,
  swapping the signs of `Ā₁₀` in `b̄₁⁺` and `b̄₁⁻`. Consequently, `printedLeftRec` (lines 480–484)
  swaps `Ā₀₁ + Ā₁₀` and `Ā₀₁ - Ā₁₀` between the off-diagonal blocks and fails multiplicativity
  on `SplitClifford R 1 1` (`printedLeftRec_not_mul`), while the printed inverse formula for
  `Ā₁₀` (line 493) negates `⅟2 • (b̄₁⁻ - b̄₁⁺)` (`printedLeftInv_counterexample`). For `n ≥ 1`,
  passing between `bladeQuarter` (line 160) and `leftBladeQuarter` (line 477) also twists
  `A₀₁` and `A₁₀` by `parityAut`.
- Section 2.5 (`clifft.tex`, line 516): the prose describes `a^σ_ρ` as appearing at "column `ρ` and
  row `σ ⊕ ρ`", whereas by `e^ρ P_σ` (and as displayed in Equation (518) and line 531) `σ` is the
  column index and `σ ⊕ ρ` is the row index (`fastMatrixEquiv_posBlade_mul_minIdealProj`).
- Documentation details and counterexamples are summarized in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_06103

open scoped Matrix

/-! ### 1. Section 2.4: Left-spinor erratum counterexamples and repaired identities -/

section LeftSpinorErratum

noncomputable section

/-- Printed recursive left-spinor matrix formula from Section 2.4 of `clifft.tex`
(lines 480–484), extracted via `existsUnique_bladeQuarter`. -/
def printedLeftRec (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (x : SplitClifford R (n + 1) (n + 1)) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R :=
  let q := (existsUnique_bladeQuarter R n n x).choose
  assembleBlocks R (fastMatrixEquiv R n (q.1 + q.2.2.2)) (fastMatrixEquiv R n (q.2.1 - q.2.2.1))
    (fastMatrixEquiv R n (parityAut R n n (q.2.1 + q.2.2.1)))
    (fastMatrixEquiv R n (parityAut R n n (q.1 - q.2.2.2)))

/-- Defining formula for `printedLeftRec`. -/
theorem printedLeftRec_def (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (x : SplitClifford R (n + 1) (n + 1)) :
    printedLeftRec R n x =
      let q := (existsUnique_bladeQuarter R n n x).choose
      assembleBlocks R (fastMatrixEquiv R n (q.1 + q.2.2.2)) (fastMatrixEquiv R n (q.2.1 - q.2.2.1))
        (fastMatrixEquiv R n (parityAut R n n (q.2.1 + q.2.2.1)))
        (fastMatrixEquiv R n (parityAut R n n (q.1 - q.2.2.2))) := rfl

/-- Evaluation of `printedLeftRec` on `bladeQuarter R n n A00 A01 A10 A11`. -/
@[simp]
theorem printedLeftRec_bladeQuarter (R : Type*) [CommRing R] [Invertible (2 : R)] (n : ℕ)
    (A00 A01 A10 A11 : SplitClifford R n n) :
    printedLeftRec R n (bladeQuarter R n n A00 A01 A10 A11) =
      assembleBlocks R (fastMatrixEquiv R n (A00 + A11)) (fastMatrixEquiv R n (A01 - A10))
        (fastMatrixEquiv R n (parityAut R n n (A01 + A10)))
        (fastMatrixEquiv R n (parityAut R n n (A00 - A11))) := by
  rw [printedLeftRec_def]
  have hq := (existsUnique_bladeQuarter R n n (bladeQuarter R n n A00 A01 A10 A11)).choose_spec.2
    ⟨A00, A01, A10, A11⟩ rfl
  rcases hq with hq; rw [← hq]

end

/-- In any nontrivial ring with `2` invertible, `-1 ≠ 1`. -/
theorem neg_one_ne_one_of_invertible_two (R : Type*) [Ring R] [Nontrivial R] [Invertible (2 : R)] :
    (-1 : R) ≠ 1 := by
  intro h
  have h2 : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1 : R) := by rw [h]
      _ = 0 := add_neg_cancel 1
  have h1 : (1 : R) = 0 := by simpa [h2] using (invOf_mul_self (2 : R)).symm
  exact one_ne_zero h1

private def splitEmbedVec (R : Type*) [Zero R] (p q : ℕ) (v : Fin (p + q) → R)
    (i : Fin (max p q + max p q)) : R :=
  if _ : (i : ℕ) < max p q then if hp : (i : ℕ) < p then v ⟨i.val, by omega⟩ else 0
  else if hq : i.val - max p q < q then v ⟨p + (i.val - max p q), by omega⟩ else 0

private lemma sum_castLE_dite_sq {R : Type*} [CommRing R] {m M : ℕ} (hm : m ≤ M) (f : Fin m → R) :
    (∑ j : Fin M, (if h : (j : ℕ) < m then f ⟨j, h⟩ else 0) *
        (if h : (j : ℕ) < m then f ⟨j, h⟩ else 0)) = ∑ j : Fin m, f j * f j := by
  refine (Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm)
    (fun j ↦ f j * f j) (fun j ↦ (if h : (j : ℕ) < m then f ⟨j, h⟩ else 0) *
      (if h : (j : ℕ) < m then f ⟨j, h⟩ else 0)) ?_ ?_).symm
  · intro j hj; have hnot : ¬ (j : ℕ) < m := fun hlt ↦ hj ⟨⟨j, hlt⟩, Fin.ext rfl⟩
    rw [dite_eq_right hnot, zero_mul]
  · intro i; have hi : ((Fin.castLE hm i : Fin M) : ℕ) < m := i.isLt; rw [dite_eq_left hi]; rfl

private def splitEmbedSquareIsometry (R : Type*) [CommRing R] (p q : ℕ) :
    splitForm R p q →qᵢ splitForm R (max p q) (max p q) where
  toFun := splitEmbedVec R p q
  map_add' u v := funext fun i ↦ by
    by_cases hi : (i : ℕ) < max p q
    · by_cases hp : (i : ℕ) < p <;> simp [splitEmbedVec, hi, hp]
    · by_cases hq : i.val - max p q < q <;> simp [splitEmbedVec, hi, hq]
  map_smul' r v := funext fun i ↦ by
    by_cases hi : (i : ℕ) < max p q
    · by_cases hp : (i : ℕ) < p <;> simp [splitEmbedVec, hi, hp, smul_eq_mul]
    · by_cases hq : i.val - max p q < q <;> simp [splitEmbedVec, hi, hq, smul_eq_mul]
  map_app' v := by
    simp only [splitForm_apply, Fin.sum_univ_add, splitWeight_castAdd, splitWeight_natAdd,
      one_mul, neg_one_mul, Finset.sum_neg_distrib]
    have hc : ∀ x : Fin (max p q), splitEmbedVec R p q v (Fin.castAdd (max p q) x) =
        if hp : (x : ℕ) < p then v (Fin.castAdd q ⟨x.val, hp⟩) else 0 := fun x ↦ by
      have hx : ((Fin.castAdd (max p q) x : Fin (max p q + max p q)) : ℕ) < max p q := x.isLt
      rw [splitEmbedVec, dite_eq_left hx]; rfl
    have hn : ∀ x : Fin (max p q), splitEmbedVec R p q v (Fin.natAdd (max p q) x) =
        if hq : (x : ℕ) < q then v (Fin.natAdd p ⟨x.val, hq⟩) else 0 := fun x ↦ by
      have hx : ¬ ((Fin.natAdd (max p q) x : Fin (max p q + max p q)) : ℕ) < max p q := by
        rw [Fin.val_natAdd]; omega
      rw [splitEmbedVec, dite_eq_right hx]
      split_ifs with hq hq' hq'
      · exact congrArg v (Fin.ext (by simp))
      · rw [Fin.val_natAdd] at hq; omega
      · rw [Fin.val_natAdd] at hq; omega
      · rfl
    simp_rw [hc, hn]
    rw [sum_castLE_dite_sq (le_max_left p q) (fun j ↦ v (Fin.castAdd q j)),
      sum_castLE_dite_sq (le_max_right p q) (fun j ↦ v (Fin.natAdd p j))]

/-- In `SplitClifford R p q` with `Nontrivial R` and `Invertible (2 : R)`, `-1 ≠ 1`. -/
theorem neg_one_ne_one_splitClifford (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] (p q : ℕ) : (-1 : SplitClifford R p q) ≠ 1 := by
  intro h
  let φ : SplitClifford R p q →ₐ[R] SplitClifford R (max p q) (max p q) :=
    CliffordAlgebra.map (splitEmbedSquareIsometry R p q)
  have h1 : (fastMatrixEquiv R (max p q) (φ (-1))) 0 0 =
      (fastMatrixEquiv R (max p q) (φ 1)) 0 0 := by rw [h]
  simp only [map_neg, map_one, Matrix.neg_apply, Matrix.one_apply_eq] at h1
  exact neg_one_ne_one_of_invertible_two R h1

/-- Counterexample to the printed intermediate display `P_- a = P_+ A_{00} + ...` (line 168 of
`clifft.tex`): for `A00 = 1, A01 = A10 = A11 = 0`, `P_- * 1 ≠ P_+ * 1`. -/
theorem projNeg_bladeQuarter_printed_counterexample (R : Type*) [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] (p q : ℕ) :
    projNeg R p q * bladeQuarter R p q 1 0 0 0 ≠ projPos R p q * embedSplit R p q 1 := by
  intro h
  have h00 := congrArg (fun x ↦ stepMatrixEquiv R p q x 0 0) h
  simp only [bladeQuarter_def, map_zero, mul_zero, add_zero, map_one, mul_one,
    stepMatrixEquiv_projNeg, stepMatrixEquiv_projPos, Matrix.of_apply,
    Matrix.cons_val_zero] at h00
  exact zero_ne_one h00

private lemma posGen_zero_eq_bladeQuarter (R : Type*) [CommRing R] :
    posGen R 1 1 0 = bladeQuarter R 0 0 0 1 0 0 := by
  change posGen R 1 1 (Fin.last 0) = _; rw [bladeQuarter_def]; simp

private lemma negGen_zero_eq_bladeQuarter (R : Type*) [CommRing R] :
    negGen R 1 1 0 = bladeQuarter R 0 0 0 0 1 0 := by
  change negGen R 1 1 (Fin.last 0) = _; rw [bladeQuarter_def]; simp

private lemma posGen_mul_negGen_zero_eq_bladeQuarter (R : Type*) [CommRing R] :
    posGen R 1 1 0 * negGen R 1 1 0 = bladeQuarter R 0 0 0 0 0 (-1) := by
  change posGen R 1 1 (Fin.last 0) * negGen R 1 1 (Fin.last 0) = _
  rw [posGen_mul_negGen, bladeQuarter_def]; simp

/-- Evaluation of `printedLeftRec R 0` on `posGen R 1 1 0`. -/
theorem printedLeftRec_zero_posGen (R : Type*) [CommRing R] [Invertible (2 : R)] :
    printedLeftRec R 0 (posGen R 1 1 0) =
      assembleBlocks R (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) 0 0 1 *
        assembleBlocks R (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) 1 1 0 := by
  rw [posGen_zero_eq_bladeQuarter, printedLeftRec_bladeQuarter, assembleBlocks_mul]; simp

/-- Evaluation of `printedLeftRec R 0` on `negGen R 1 1 0`. -/
theorem printedLeftRec_zero_negGen (R : Type*) [CommRing R] [Invertible (2 : R)] :
    printedLeftRec R 0 (negGen R 1 1 0) =
      assembleBlocks R (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) R) (-1) 1 0 := by
  rw [negGen_zero_eq_bladeQuarter, printedLeftRec_bladeQuarter]; simp

/-- Counterexample on `SplitClifford R 1 1`: the printed recursive left-spinor formula fails
multiplicativity on `posGen R 1 1 0 * negGen R 1 1 0`. -/
theorem printedLeftRec_not_mul (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    printedLeftRec R 0 (posGen R 1 1 0 * negGen R 1 1 0) ≠
      printedLeftRec R 0 (posGen R 1 1 0) * printedLeftRec R 0 (negGen R 1 1 0) := by
  intro h
  have hz : (0 : Fin (2 ^ (0 + 1))) = blockIndexEquiv 0 (0, 0) := rfl
  have hl : (printedLeftRec R 0 (posGen R 1 1 0 * negGen R 1 1 0)) 0 0 = -1 := by
    rw [posGen_mul_negGen_zero_eq_bladeQuarter, printedLeftRec_bladeQuarter, hz,
      assembleBlocks_apply_blockIndexEquiv]; simp
  have hr : (printedLeftRec R 0 (posGen R 1 1 0) * printedLeftRec R 0 (negGen R 1 1 0))
      0 0 = 1 := by
    rw [printedLeftRec_zero_posGen, printedLeftRec_zero_negGen,
      assembleBlocks_mul, assembleBlocks_mul, hz, assembleBlocks_apply_blockIndexEquiv]; simp
  have h00 : (printedLeftRec R 0 (posGen R 1 1 0 * negGen R 1 1 0)) 0 0 =
      (printedLeftRec R 0 (posGen R 1 1 0) * printedLeftRec R 0 (negGen R 1 1 0)) 0 0 := by rw [h]
  rw [hl, hr] at h00; exact neg_one_ne_one_of_invertible_two R h00

/-- For `b1p = -1` and `b1m = 1`, `leftSpinor R p q 0 (-1) 0 1 = negGen R (p + 1) (q + 1)
(Fin.last q)`. -/
theorem leftSpinor_counterexample_eq_negGen (R : Type*) [CommRing R] [Invertible (2 : R)]
    (p q : ℕ) : leftSpinor R p q 0 (-1) 0 1 = negGen R (p + 1) (q + 1) (Fin.last q) := by
  apply (stepMatrixEquiv R p q).injective
  rw [stepMatrixEquiv_leftSpinor, stepMatrixEquiv_negGen_last]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `bladeQuarter R p q 0 0 1 0 = negGen R (p + 1) (q + 1) (Fin.last q)`. -/
theorem bladeQuarter_unit_ten_eq_negGen (R : Type*) [CommRing R] (p q : ℕ) :
    bladeQuarter R p q 0 0 1 0 = negGen R (p + 1) (q + 1) (Fin.last q) := by
  simp [bladeQuarter_def]

/-- Counterexample to the printed inverse coefficient formula (line 493): for `b1p = -1` and
`b1m = 1`, `⅟(2 : R) • (b1p - b1m) = -1 ≠ 1`. -/
theorem printedLeftInv_counterexample (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)]
    (p q : ℕ) :
    leftSpinor R p q 0 (-1) 0 1 = bladeQuarter R p q 0 0 1 0 ∧
      bladeQuarter R p q 0 0 1 0 = negGen R (p + 1) (q + 1) (Fin.last q) ∧
      ⅟(2 : R) • ((-1 : SplitClifford R p q) - 1) ≠ 1 := by
  refine ⟨?_, bladeQuarter_unit_ten_eq_negGen R p q, ?_⟩
  · rw [leftSpinor_counterexample_eq_negGen, bladeQuarter_unit_ten_eq_negGen]
  · have hval : ⅟(2 : R) • ((-1 : SplitClifford R p q) - 1) = -1 := by
      rw [show (-1 : SplitClifford R p q) - 1 = -(1 + 1) by abel, smul_neg,
        ← two_smul R (1 : SplitClifford R p q), smul_smul, invOf_mul_self, one_smul]
    rw [hval]; exact neg_one_ne_one_splitClifford R p q

section RepairedIdentities

/-- Left-coefficient blade-quarter decomposition `Ā₀₀ + Ā₀₁ e_p + Ā₁₀ ẽ_q + Ā₁₁ ẽ_q e_p`
with `SplitClifford R p q` quarters on the left of the hyperbolic generators. -/
def leftBladeQuarter (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 : SplitClifford R p q) : SplitClifford R (p + 1) (q + 1) :=
  embedSplit R p q A00 + embedSplit R p q A01 * posGen R (p + 1) (q + 1) (Fin.last p) +
    embedSplit R p q A10 * negGen R (p + 1) (q + 1) (Fin.last q) +
    embedSplit R p q A11 *
      (negGen R (p + 1) (q + 1) (Fin.last q) * posGen R (p + 1) (q + 1) (Fin.last p))

/-- Defining formula for `leftBladeQuarter`. -/
theorem leftBladeQuarter_def (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 : SplitClifford R p q) :
    leftBladeQuarter R p q A00 A01 A10 A11 =
      embedSplit R p q A00 + embedSplit R p q A01 * posGen R (p + 1) (q + 1) (Fin.last p) +
        embedSplit R p q A10 * negGen R (p + 1) (q + 1) (Fin.last q) +
        embedSplit R p q A11 *
          (negGen R (p + 1) (q + 1) (Fin.last q) * posGen R (p + 1) (q + 1) (Fin.last p)) := rfl

/-- Conversion from `leftBladeQuarter` to `bladeQuarter`. -/
theorem leftBladeQuarter_eq_bladeQuarter (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 : SplitClifford R p q) :
    leftBladeQuarter R p q A00 A01 A10 A11 =
      bladeQuarter R p q A00 (parityAut R p q A01) (parityAut R p q A10) A11 := by
  rw [leftBladeQuarter_def, bladeQuarter_def, embed_mul_posGen_last, embed_mul_negGen_last]
  congr 1; rw [← mul_assoc, embed_mul_negGen_last, mul_assoc, embed_mul_posGen_last,
    parityAut_parityAut, mul_assoc]

/-- Conversion from `bladeQuarter` to `leftBladeQuarter`. -/
theorem bladeQuarter_eq_leftBladeQuarter (R : Type*) [CommRing R] (p q : ℕ)
    (A00 A01 A10 A11 : SplitClifford R p q) :
    bladeQuarter R p q A00 A01 A10 A11 =
      leftBladeQuarter R p q A00 (parityAut R p q A01) (parityAut R p q A10) A11 := by
  rw [leftBladeQuarter_eq_bladeQuarter, parityAut_parityAut, parityAut_parityAut]

variable (R : Type*) [CommRing R] [Invertible (2 : R)] (p q : ℕ)

/-- Right-absorption `(ẽ_q * e_p) * P₊ = P₊`. -/
theorem negGen_last_mul_posGen_last_mul_projPos :
    (negGen R (p + 1) (q + 1) (Fin.last q) * posGen R (p + 1) (q + 1) (Fin.last p)) *
        projPos R p q = projPos R p q := (stepMatrixEquiv R p q).injective (by simp)

/-- Right-absorption `(ẽ_q * e_p) * P₋ = -P₋`. -/
theorem negGen_last_mul_posGen_last_mul_projNeg :
    (negGen R (p + 1) (q + 1) (Fin.last q) * posGen R (p + 1) (q + 1) (Fin.last p)) *
        projNeg R p q = -projNeg R p q := (stepMatrixEquiv R p q).injective (by simp)

/-- Matrix image of `leftBladeQuarter R p q A00 A01 A10 A11` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_leftBladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    stepMatrixEquiv R p q (leftBladeQuarter R p q A00 A01 A10 A11) =
      Matrix.of ![![A00 + A11, A01 + A10],
        ![parityAut R p q (A01 - A10), parityAut R p q (A00 - A11)]] := by
  rw [leftBladeQuarter_eq_bladeQuarter, stepMatrixEquiv_bladeQuarter, ← map_add,
    parityAut_parityAut, ← map_sub]

/-- Repaired right-projection of `leftBladeQuarter R p q A00 A01 A10 A11` onto `projPos R p q`. -/
theorem leftBladeQuarter_mul_projPos (A00 A01 A10 A11 : SplitClifford R p q) :
    leftBladeQuarter R p q A00 A01 A10 A11 * projPos R p q =
      embedSplit R p q (A00 + A11) * projPos R p q +
        embedSplit R p q (A01 - A10) * posGen R (p + 1) (q + 1) (Fin.last p) *
          projPos R p q := by
  apply (stepMatrixEquiv R p q).injective
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_add, map_sub]

/-- Repaired right-projection of `leftBladeQuarter R p q A00 A01 A10 A11` onto `projNeg R p q`. -/
theorem leftBladeQuarter_mul_projNeg (A00 A01 A10 A11 : SplitClifford R p q) :
    leftBladeQuarter R p q A00 A01 A10 A11 * projNeg R p q =
      embedSplit R p q (A00 - A11) * projNeg R p q +
        embedSplit R p q (A01 + A10) * posGen R (p + 1) (q + 1) (Fin.last p) *
          projNeg R p q := by
  apply (stepMatrixEquiv R p q).injective
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_add, map_sub]

/-- Repaired forward left-spinor butterfly for `leftBladeQuarter`. -/
theorem leftSpinor_of_leftBladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    leftBladeQuarter R p q A00 A01 A10 A11 =
      leftSpinor R p q (A00 + A11) (A01 - A10) (A00 - A11) (A01 + A10) :=
  (stepMatrixEquiv R p q).injective (by simp)

private lemma half_add_sub {A : Type*} [AddCommGroup A] [Module R A] (u v : A) :
    ⅟(2 : R) • ((u + v) + (u - v)) = u := by
  rw [show (u + v) + (u - v) = u + u by abel, ← two_smul R u, smul_smul, invOf_mul_self, one_smul]

private lemma half_sub_sub {A : Type*} [AddCommGroup A] [Module R A] (u v : A) :
    ⅟(2 : R) • ((u + v) - (u - v)) = v := by
  rw [show (u + v) - (u - v) = v + v by abel, ← two_smul R v, smul_smul, invOf_mul_self, one_smul]

/-- Repaired inverse left-spinor butterfly recovering `leftBladeQuarter` from `leftSpinor`. -/
theorem leftBladeQuarter_of_leftSpinor (b0p b1p b0m b1m : SplitClifford R p q) :
    leftSpinor R p q b0p b1p b0m b1m =
      leftBladeQuarter R p q (⅟(2 : R) • (b0p + b0m)) (⅟(2 : R) • (b1p + b1m))
        (⅟(2 : R) • (b1m - b1p)) (⅟(2 : R) • (b0p - b0m)) := by
  rw [leftSpinor_of_leftBladeQuarter, ← smul_add, ← smul_sub, ← smul_sub, ← smul_add,
    half_add_sub, show (b1p + b1m) - (b1m - b1p) = b1p + b1p by abel, ← two_smul R b1p,
    smul_smul, invOf_mul_self, one_smul, half_sub_sub,
    show (b1p + b1m) + (b1m - b1p) = b1m + b1m by abel, ← two_smul R b1m, smul_smul,
    invOf_mul_self, one_smul]

/-- Repaired recursive matrix representation of `leftBladeQuarter R n n A00 A01 A10 A11`. -/
@[simp]
theorem fastMatrixEquiv_leftBladeQuarter (n : ℕ) (A00 A01 A10 A11 : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1) (leftBladeQuarter R n n A00 A01 A10 A11) =
      assembleBlocks R (fastMatrixEquiv R n (A00 + A11)) (fastMatrixEquiv R n (A01 + A10))
        (fastMatrixEquiv R n (parityAut R n n (A01 - A10)))
        (fastMatrixEquiv R n (parityAut R n n (A00 - A11))) := by
  rw [fastMatrixEquiv_succ_apply, stepMatrixEquiv_leftBladeQuarter]; rfl

/-- Repaired right-projection of `bladeQuarter R p q A00 A01 A10 A11` onto `projPos R p q`. -/
theorem bladeQuarter_mul_projPos (A00 A01 A10 A11 : SplitClifford R p q) :
    bladeQuarter R p q A00 A01 A10 A11 * projPos R p q =
      embedSplit R p q (A00 + A11) * projPos R p q +
        embedSplit R p q (parityAut R p q (A01 - A10)) *
          posGen R (p + 1) (q + 1) (Fin.last p) * projPos R p q := by
  apply (stepMatrixEquiv R p q).injective
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_add, map_sub]

/-- Repaired right-projection of `bladeQuarter R p q A00 A01 A10 A11` onto `projNeg R p q`. -/
theorem bladeQuarter_mul_projNeg (A00 A01 A10 A11 : SplitClifford R p q) :
    bladeQuarter R p q A00 A01 A10 A11 * projNeg R p q =
      embedSplit R p q (A00 - A11) * projNeg R p q +
        embedSplit R p q (parityAut R p q (A01 + A10)) *
          posGen R (p + 1) (q + 1) (Fin.last p) * projNeg R p q := by
  apply (stepMatrixEquiv R p q).injective
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_add, map_sub]

/-- Repaired forward left-spinor butterfly for `bladeQuarter`. -/
theorem leftSpinor_of_bladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    bladeQuarter R p q A00 A01 A10 A11 =
      leftSpinor R p q (A00 + A11) (parityAut R p q (A01 - A10))
        (A00 - A11) (parityAut R p q (A01 + A10)) :=
  (stepMatrixEquiv R p q).injective (by simp)

/-- Repaired inverse left-spinor butterfly recovering `bladeQuarter` from `leftSpinor`. -/
theorem bladeQuarter_of_leftSpinor (b0p b1p b0m b1m : SplitClifford R p q) :
    leftSpinor R p q b0p b1p b0m b1m =
      bladeQuarter R p q (⅟(2 : R) • (b0p + b0m)) (⅟(2 : R) • parityAut R p q (b1p + b1m))
        (⅟(2 : R) • parityAut R p q (b1m - b1p)) (⅟(2 : R) • (b0p - b0m)) := by
  rw [leftBladeQuarter_of_leftSpinor, leftBladeQuarter_eq_bladeQuarter, map_smul, map_smul]

/-- Repaired left-spinor recursive matrix representation of `bladeQuarter R n n A00 A01 A10 A11`,
matching `fastMatrixEquiv_bladeQuarter`. -/
theorem fastMatrixEquiv_bladeQuarter_left (n : ℕ) (A00 A01 A10 A11 : SplitClifford R n n) :
    fastMatrixEquiv R (n + 1) (bladeQuarter R n n A00 A01 A10 A11) =
      assembleBlocks R (fastMatrixEquiv R n (A00 + A11))
        (fastMatrixEquiv R n (parityAut R n n (A01 + A10)))
        (fastMatrixEquiv R n (A01 - A10)) (fastMatrixEquiv R n (parityAut R n n (A00 - A11))) := by
  rw [leftSpinor_of_bladeQuarter, fastMatrixEquiv_leftSpinor, parityAut_parityAut]

end RepairedIdentities

end LeftSpinorErratum

/-! ### 2. Section 2.5: Minimal-ideal projectors and signed matrix entries -/

section MinimalIdealProjectors

section Projectors

private lemma assembleBlocks_single {R : Type*} [CommRing R] {n : ℕ}
    (B00 B01 B10 B11 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
    (b₁ b₂ : Fin 2) (r col : Fin (2 ^ n)) (a : R)
    (h00 : B00 = if b₁ = 0 ∧ b₂ = 0 then a • Matrix.single r col (1 : R) else 0)
    (h01 : B01 = if b₁ = 0 ∧ b₂ = 1 then a • Matrix.single r col (1 : R) else 0)
    (h10 : B10 = if b₁ = 1 ∧ b₂ = 0 then a • Matrix.single r col (1 : R) else 0)
    (h11 : B11 = if b₁ = 1 ∧ b₂ = 1 then a • Matrix.single r col (1 : R) else 0) :
    assembleBlocks R B00 B01 B10 B11 =
      a • Matrix.single (blockIndexEquiv n (b₁, r)) (blockIndexEquiv n (b₂, col)) (1 : R) := by
  ext i j; obtain ⟨⟨bi, ri⟩, rfl⟩ := (blockIndexEquiv n).surjective i
  obtain ⟨⟨bj, cj⟩, rfl⟩ := (blockIndexEquiv n).surjective j; subst h00 h01 h10 h11
  rcases Fin.exists_fin_two.mp ⟨bi, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨bj, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨b₁, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨b₂, rfl⟩ with rfl | rfl <;>
    simp [Matrix.single_apply, Fin.ext_iff] <;> omega

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Single-coordinate minimal-ideal projector factor
`⅟2 • (1 ± ẽ_i e_i)` for `i : Fin n` and sign bit `b : Bool` (`false` = `+`, `true` = `-`). -/
def minIdealProjFactor (n : ℕ) (i : Fin n) (b : Bool) : SplitClifford R n n :=
  ⅟(2 : R) • (1 + (if b then (-1 : R) else 1) • (negGen R n n i * posGen R n n i))

/-- Defining formula for `minIdealProjFactor`. -/
theorem minIdealProjFactor_def (n : ℕ) (i : Fin n) (b : Bool) :
    minIdealProjFactor R n i b =
      ⅟(2 : R) • (1 + (if b then (-1 : R) else 1) • (negGen R n n i * posGen R n n i)) := rfl

/-- Minimal-ideal projector `P_σ = ∏ i, ⅟2 • (1 + (-1)^{σ_i} ẽ_i e_i)` indexed by
`σ : Fin (2 ^ n)`. -/
def minIdealProj (n : ℕ) (σ : Fin (2 ^ n)) : SplitClifford R n n :=
  (List.ofFn fun i : Fin n ↦ minIdealProjFactor R n i (Nat.testBit σ.val i.val)).prod

/-- Defining formula for `minIdealProj`. -/
theorem minIdealProj_def (n : ℕ) (σ : Fin (2 ^ n)) :
    minIdealProj R n σ =
      (List.ofFn fun i : Fin n ↦ minIdealProjFactor R n i (Nat.testBit σ.val i.val)).prod := rfl

/-- In `Cl(0, 0)`, the unique minimal-ideal projector `P_0` is `1`. -/
@[simp]
theorem minIdealProj_zero (σ : Fin (2 ^ 0)) : minIdealProj R 0 σ = 1 := by
  rw [minIdealProj_def, List.ofFn_zero, List.prod_nil]

private lemma testBit_blockIndexEquiv_lt (n : ℕ) (b : Fin 2) (r : Fin (2 ^ n)) (k : Fin n) :
    Nat.testBit (blockIndexEquiv n (b, r) : ℕ) k.val = Nat.testBit r.val k.val := by
  rw [val_blockIndexEquiv]; have hk : k.val < n := k.isLt
  have hpow : 2 ^ n = 2 ^ k.val * (2 * 2 ^ (n - 1 - k.val)) := by
    conv_lhs => rw [show n = k.val + (1 + (n - 1 - k.val)) by omega, pow_add, pow_add, pow_one]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hpow, mul_assoc,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.val), Nat.add_mul_mod_self_left]

private lemma testBit_blockIndexEquiv_self (n : ℕ) (b : Fin 2) (r : Fin (2 ^ n)) :
    Nat.testBit (blockIndexEquiv n (b, r) : ℕ) n = decide (b = 1) := by
  rw [val_blockIndexEquiv]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt r.isLt, zero_add]
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> decide

private lemma embedSplit_minIdealProjFactor (n : ℕ) (i : Fin n) (b : Bool) :
    embedSplit R n n (minIdealProjFactor R n i b) =
      minIdealProjFactor R (n + 1) (Fin.castSucc i) b := by
  rw [minIdealProjFactor_def, minIdealProjFactor_def, map_smul, map_add, map_one,
    map_smul, map_mul, embedSplit_negGen, embedSplit_posGen]

/-- Recursive factorization of `minIdealProj R (n + 1) (blockIndexEquiv n (b, σ'))`. -/
theorem minIdealProj_succ (n : ℕ) (b : Fin 2) (σ' : Fin (2 ^ n)) :
    minIdealProj R (n + 1) (blockIndexEquiv n (b, σ')) =
      embedSplit R n n (minIdealProj R n σ') *
        (if b = 1 then projNeg R n n else projPos R n n) := by
  rw [minIdealProj_def, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton]
  have hpref : (List.ofFn fun i : Fin n ↦ minIdealProjFactor R (n + 1) (Fin.castSucc i)
      (Nat.testBit (blockIndexEquiv n (b, σ') : ℕ) (Fin.castSucc i : ℕ))).prod =
      embedSplit R n n (minIdealProj R n σ') := by
    rw [minIdealProj_def, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by
      rw [Function.comp_apply, Fin.val_castSucc, testBit_blockIndexEquiv_lt,
        embedSplit_minIdealProjFactor]))
  rw [hpref, Fin.val_last, testBit_blockIndexEquiv_self]
  congr 1; rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · simp [minIdealProjFactor_def, projPos_def]
  · simp [minIdealProjFactor_def, projNeg_def, ← sub_eq_add_neg]

/-- Recursive factorization of `minIdealProj R (n + 1) (blockIndexEquiv n (0, σ'))`. -/
theorem minIdealProj_succ_zero (n : ℕ) (σ' : Fin (2 ^ n)) :
    minIdealProj R (n + 1) (blockIndexEquiv n (0, σ')) =
      embedSplit R n n (minIdealProj R n σ') * projPos R n n := by rw [minIdealProj_succ]; simp

/-- Recursive factorization of `minIdealProj R (n + 1) (blockIndexEquiv n (1, σ'))`. -/
theorem minIdealProj_succ_one (n : ℕ) (σ' : Fin (2 ^ n)) :
    minIdealProj R (n + 1) (blockIndexEquiv n (1, σ')) =
      embedSplit R n n (minIdealProj R n σ') * projNeg R n n := by rw [minIdealProj_succ]; simp

/-- `parityAut` fixes every minimal-ideal projector `minIdealProj R n σ`. -/
@[simp]
theorem parityAut_minIdealProj (n : ℕ) (σ : Fin (2 ^ n)) :
    parityAut R n n (minIdealProj R n σ) = minIdealProj R n σ := by
  rw [minIdealProj_def, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by
    rw [Function.comp_apply, minIdealProjFactor_def, map_smul, map_add, map_one, map_smul,
      map_mul, parityAut_negGen, parityAut_posGen, neg_mul_neg]))

noncomputable section

/-- Each minimal-ideal projector `P_σ` maps to the `σ`-th diagonal matrix unit `E_{σ, σ}`. -/
@[simp]
theorem fastMatrixEquiv_minIdealProj (n : ℕ) (σ : Fin (2 ^ n)) :
    fastMatrixEquiv R n (minIdealProj R n σ) = Matrix.single σ σ (1 : R) := by
  induction n with
  | zero =>
    have hσ : σ = 0 := Fin.ext (by omega); subst hσ; ext i j
    have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega); subst hi hj; simp
  | succ n ih =>
    obtain ⟨⟨b, σ'⟩, rfl⟩ := (blockIndexEquiv n).surjective σ
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · rw [minIdealProj_succ_zero, map_mul, fastMatrixEquiv_embedSplit, fastMatrixEquiv_projPos,
        ih σ', assembleBlocks_mul]; simp only [mul_zero, add_zero, mul_one]
      rw [← one_smul R (Matrix.single σ' σ' (1 : R))]
      exact (assembleBlocks_single _ _ _ _ 0 0 σ' σ' (1 : R) rfl rfl rfl rfl).trans (one_smul R _)
    · rw [minIdealProj_succ_one, map_mul, fastMatrixEquiv_embedSplit, fastMatrixEquiv_projNeg,
        parityAut_minIdealProj, ih σ', assembleBlocks_mul]
      simp only [mul_zero, add_zero, mul_one, zero_add]
      rw [← one_smul R (Matrix.single σ' σ' (1 : R))]
      exact (assembleBlocks_single _ _ _ _ 1 1 σ' σ' (1 : R) rfl rfl rfl rfl).trans (one_smul R _)

/-- Every minimal-ideal projector `P_σ` is idempotent. -/
@[simp]
theorem minIdealProj_mul_self (n : ℕ) (σ : Fin (2 ^ n)) :
    minIdealProj R n σ * minIdealProj R n σ = minIdealProj R n σ :=
  (fastMatrixEquiv R n).injective (by simp)

/-- Distinct minimal-ideal projectors `P_σ` and `P_{σ'}` are orthogonal. -/
theorem minIdealProj_mul_of_ne (n : ℕ) {σ σ' : Fin (2 ^ n)} (h : σ ≠ σ') :
    minIdealProj R n σ * minIdealProj R n σ' = 0 := by
  apply (fastMatrixEquiv R n).injective
  rw [map_mul, fastMatrixEquiv_minIdealProj, fastMatrixEquiv_minIdealProj,
    Matrix.single_mul_single_of_ne (1 : R) σ σ σ' h (1 : R), map_zero]

/-- Minimal-ideal projectors form a partition of unity `∑ σ, P_σ = 1`. -/
@[simp]
theorem sum_minIdealProj (n : ℕ) : ∑ σ : Fin (2 ^ n), minIdealProj R n σ = 1 := by
  apply (fastMatrixEquiv R n).injective
  rw [map_sum, map_one]; simp_rw [fastMatrixEquiv_minIdealProj]
  ext i j; simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hemp : Finset.univ.filter (fun x : Fin (2 ^ n) ↦ x = i ∧ x = j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hxi, hxj⟩ ↦ hij (hxi.symm.trans hxj)
    simp [hij, hemp]

end

end Projectors

section PositiveBlades

/-- Standard positive Clifford blade `e^ρ = ∏ i, if testBit ρ i then e_i else 1`
for `ρ : Fin (2 ^ n)`. -/
def posBlade (R : Type*) [CommRing R] (n : ℕ) (ρ : Fin (2 ^ n)) : SplitClifford R n n :=
  (List.ofFn fun i : Fin n ↦ if Nat.testBit ρ.val i.val then posGen R n n i else 1).prod

/-- Defining formula for `posBlade`. -/
theorem posBlade_def (R : Type*) [CommRing R] (n : ℕ) (ρ : Fin (2 ^ n)) :
    posBlade R n ρ =
      (List.ofFn fun i : Fin n ↦ if Nat.testBit ρ.val i.val then posGen R n n i else 1).prod := rfl

/-- In `Cl(0, 0)`, the unique positive blade `e^0` is `1`. -/
@[simp]
theorem posBlade_zero (R : Type*) [CommRing R] (ρ : Fin (2 ^ 0)) : posBlade R 0 ρ = 1 := by
  rw [posBlade_def, List.ofFn_zero, List.prod_nil]

/-- Recursive factorization of `posBlade R (n + 1) (blockIndexEquiv n (b, ρ'))`. -/
theorem posBlade_succ (R : Type*) [CommRing R] (n : ℕ) (b : Fin 2) (ρ' : Fin (2 ^ n)) :
    posBlade R (n + 1) (blockIndexEquiv n (b, ρ')) =
      embedSplit R n n (posBlade R n ρ') *
        (if b = 1 then posGen R (n + 1) (n + 1) (Fin.last n) else 1) := by
  rw [posBlade_def, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  have hpref : (List.ofFn fun i : Fin n ↦
      if Nat.testBit (blockIndexEquiv n (b, ρ') : ℕ) (Fin.castSucc i : ℕ) then
        posGen R (n + 1) (n + 1) (Fin.castSucc i) else 1).prod =
      embedSplit R n n (posBlade R n ρ') := by
    rw [posBlade_def, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by
      rw [Function.comp_apply, Fin.val_castSucc, testBit_blockIndexEquiv_lt]
      by_cases hbit : Nat.testBit ρ'.val i.val = true <;> simp [hbit]))
  rw [hpref, Fin.val_last, testBit_blockIndexEquiv_self]
  congr 1; rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> simp

/-- Recursive factorization of `posBlade R (n + 1) (blockIndexEquiv n (0, ρ'))`. -/
theorem posBlade_succ_zero (R : Type*) [CommRing R] (n : ℕ) (ρ' : Fin (2 ^ n)) :
    posBlade R (n + 1) (blockIndexEquiv n (0, ρ')) = embedSplit R n n (posBlade R n ρ') := by
  rw [posBlade_succ]; simp

/-- Recursive factorization of `posBlade R (n + 1) (blockIndexEquiv n (1, ρ'))`. -/
theorem posBlade_succ_one (R : Type*) [CommRing R] (n : ℕ) (ρ' : Fin (2 ^ n)) :
    posBlade R (n + 1) (blockIndexEquiv n (1, ρ')) =
      embedSplit R n n (posBlade R n ρ') * posGen R (n + 1) (n + 1) (Fin.last n) := by
  rw [posBlade_succ]; simp

/-- Hamming weight (number of `1`-bits in the lower `n` bits) of `ρ : Fin (2 ^ n)`. -/
def bitWeight (n : ℕ) (ρ : Fin (2 ^ n)) : ℕ :=
  ∑ j : Fin n, if Nat.testBit ρ.val j.val then 1 else 0

/-- Defining formula for `bitWeight`. -/
theorem bitWeight_def (n : ℕ) (ρ : Fin (2 ^ n)) :
    bitWeight n ρ = ∑ j : Fin n, if Nat.testBit ρ.val j.val then 1 else 0 := rfl

/-- `bitWeight n 0 = 0`. -/
@[simp]
theorem bitWeight_zero_val (n : ℕ) : bitWeight n 0 = 0 := by simp [bitWeight_def]

/-- `bitWeight (n + 1)` splits into the lower `n`-bit Hamming weight plus the MSB `b`. -/
theorem bitWeight_succ (n : ℕ) (b : Fin 2) (ρ' : Fin (2 ^ n)) :
    bitWeight (n + 1) (blockIndexEquiv n (b, ρ')) = bitWeight n ρ' + b.val := by
  rw [bitWeight_def, Fin.sum_univ_castSucc]
  have hpref : (∑ j : Fin n,
      if Nat.testBit (blockIndexEquiv n (b, ρ') : ℕ) (Fin.castSucc j : ℕ) then 1 else 0) =
      bitWeight n ρ' := by
    rw [bitWeight_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_castSucc, testBit_blockIndexEquiv_lt]
  rw [hpref, Fin.val_last, testBit_blockIndexEquiv_self]
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> simp

/-- Action of `parityAut` on `posBlade R n ρ`: multiplies by `(-1) ^ bitWeight n ρ`. -/
@[simp]
theorem parityAut_posBlade (R : Type*) [CommRing R] (n : ℕ) (ρ : Fin (2 ^ n)) :
    parityAut R n n (posBlade R n ρ) = (-1 : R) ^ bitWeight n ρ • posBlade R n ρ := by
  induction n with
  | zero => have hρ : ρ = 0 := Fin.ext (by omega); subst hρ; simp
  | succ n ih =>
    obtain ⟨⟨b, ρ'⟩, rfl⟩ := (blockIndexEquiv n).surjective ρ
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · rw [posBlade_succ_zero, parityAut_embedSplit, ih ρ', map_smul, bitWeight_succ]; simp
    · rw [posBlade_succ_one, map_mul, parityAut_embedSplit, parityAut_posGen, ih ρ', map_smul,
        smul_mul_assoc, mul_neg, smul_neg, ← neg_smul,
        ← neg_one_mul ((-1 : R) ^ bitWeight n ρ'), ← pow_succ', bitWeight_succ]; rfl

/-- Sign exponent for the matrix entry of `posBlade R n ρ * minIdealProj R n σ`. -/
def bladeProjExp (n : ℕ) (ρ τ : Fin (2 ^ n)) : ℕ :=
  ∑ k : Fin n,
    (∑ j : Fin n, if j < k then (if Nat.testBit ρ.val j.val then 1 else 0) else 0) *
      (if Nat.testBit τ.val k.val then 1 else 0)

/-- Defining formula for `bladeProjExp`. -/
theorem bladeProjExp_def (n : ℕ) (ρ τ : Fin (2 ^ n)) :
    bladeProjExp n ρ τ =
      ∑ k : Fin n,
        (∑ j : Fin n, if j < k then (if Nat.testBit ρ.val j.val then 1 else 0) else 0) *
          (if Nat.testBit τ.val k.val then 1 else 0) := rfl

/-- Signed unit `(-1) ^ bladeProjExp n ρ τ` appearing in the matrix representation of
`e^ρ P_σ`. -/
def bladeProjSign (R : Type*) [Ring R] (n : ℕ) (ρ τ : Fin (2 ^ n)) : R :=
  (-1 : R) ^ bladeProjExp n ρ τ

/-- Defining formula for `bladeProjSign`. -/
theorem bladeProjSign_def (R : Type*) [Ring R] (n : ℕ) (ρ τ : Fin (2 ^ n)) :
    bladeProjSign R n ρ τ =
      (-1 : R) ^ (∑ k : Fin n,
        (∑ j : Fin n, if j < k then (if Nat.testBit ρ.val j.val then 1 else 0) else 0) *
          (if Nat.testBit τ.val k.val then 1 else 0)) := rfl

/-- In `Cl(0, 0)`, `bladeProjSign R 0 ρ τ = 1`. -/
@[simp]
theorem bladeProjSign_zero (R : Type*) [Ring R] (ρ τ : Fin (2 ^ 0)) :
    bladeProjSign R 0 ρ τ = 1 := by
  rw [bladeProjSign_def, Finset.univ_eq_empty, Finset.sum_empty, pow_zero]

/-- Every `bladeProjSign R n ρ τ` squares to `1`. -/
@[simp]
theorem bladeProjSign_mul_self (R : Type*) [CommRing R] (n : ℕ) (ρ τ : Fin (2 ^ n)) :
    bladeProjSign R n ρ τ * bladeProjSign R n ρ τ = 1 := by
  rw [bladeProjSign_def, ← pow_add, ← two_mul, pow_mul]; simp

private lemma bladeProjExp_succ (n : ℕ) (bρ bτ : Fin 2) (ρ' τ' : Fin (2 ^ n)) :
    bladeProjExp (n + 1) (blockIndexEquiv n (bρ, ρ')) (blockIndexEquiv n (bτ, τ')) =
      bladeProjExp n ρ' τ' + bitWeight n ρ' * bτ.val := by
  rw [bladeProjExp_def, Fin.sum_univ_castSucc]
  have hpref : (∑ k : Fin n, (∑ j : Fin (n + 1), if j < Fin.castSucc k then
        (if Nat.testBit (blockIndexEquiv n (bρ, ρ') : ℕ) j.val then 1 else 0) else 0) *
      (if Nat.testBit (blockIndexEquiv n (bτ, τ') : ℕ) (Fin.castSucc k : ℕ) then 1 else 0)) =
      bladeProjExp n ρ' τ' := by
    rw [bladeProjExp_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    · rw [Fin.sum_univ_castSucc, ite_eq_right (by simp [Fin.lt_def]), add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc, testBit_blockIndexEquiv_lt]
    · rw [Fin.val_castSucc, testBit_blockIndexEquiv_lt]
  have hlast : (∑ j : Fin (n + 1), if j < Fin.last n then
      (if Nat.testBit (blockIndexEquiv n (bρ, ρ') : ℕ) j.val then 1 else 0) else 0) *
      (if Nat.testBit (blockIndexEquiv n (bτ, τ') : ℕ) (Fin.last n : ℕ) then 1 else 0) =
      bitWeight n ρ' * bτ.val := by
    congr 1
    · rw [Fin.sum_univ_castSucc, bitWeight_def, ite_eq_right (lt_irrefl _), add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.castSucc_lt_last, ↓reduceIte, Fin.val_castSucc, testBit_blockIndexEquiv_lt]
    · rw [Fin.val_last, testBit_blockIndexEquiv_self]
      rcases Fin.exists_fin_two.mp ⟨bτ, rfl⟩ with rfl | rfl <;> simp
  rw [hpref, hlast]

private lemma bladeProjSign_succ_zero (R : Type*) [Ring R]
    (n : ℕ) (bρ : Fin 2) (ρ' τ' : Fin (2 ^ n)) :
    bladeProjSign R (n + 1) (blockIndexEquiv n (bρ, ρ')) (blockIndexEquiv n (0, τ')) =
      bladeProjSign R n ρ' τ' := by
  rw [bladeProjSign_def, ← bladeProjExp_def, bladeProjExp_succ]
  simp [bladeProjSign_def, bladeProjExp_def]

private lemma bladeProjSign_succ_one (R : Type*) [Ring R]
    (n : ℕ) (bρ : Fin 2) (ρ' τ' : Fin (2 ^ n)) :
    bladeProjSign R (n + 1) (blockIndexEquiv n (bρ, ρ')) (blockIndexEquiv n (1, τ')) =
      (-1 : R) ^ bitWeight n ρ' * bladeProjSign R n ρ' τ' := by
  rw [bladeProjSign_def, ← bladeProjExp_def, bladeProjExp_succ, Fin.val_one, mul_one,
    add_comm, pow_add, bladeProjSign_def, bladeProjExp_def]

private lemma testBit_eq_false_of_lt_two_pow {x k : ℕ} (hx : x < 2 ^ k) :
    Nat.testBit x k = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]; rfl

private lemma xor_blockIndexEquiv (n : ℕ) (b₁ b₂ : Fin 2) (r₁ r₂ : Fin (2 ^ n)) :
    ((blockIndexEquiv n (b₁, r₁) : ℕ) ^^^ (blockIndexEquiv n (b₂, r₂) : ℕ)) =
      (blockIndexEquiv n
        (⟨b₁.val ^^^ b₂.val, Nat.xor_lt_two_pow (n := 1) b₁.isLt b₂.isLt⟩,
         ⟨r₁.val ^^^ r₂.val, Nat.xor_lt_two_pow r₁.isLt r₂.isLt⟩) : ℕ) := by
  apply Nat.eq_of_testBit_eq; intro k
  rcases lt_trichotomy k n with hk | rfl | hk
  · let kf : Fin n := ⟨k, hk⟩
    change Nat.testBit ((blockIndexEquiv n (b₁, r₁) : ℕ) ^^^
        (blockIndexEquiv n (b₂, r₂) : ℕ)) kf.val =
      Nat.testBit (blockIndexEquiv n
        (⟨b₁.val ^^^ b₂.val, _⟩, ⟨r₁.val ^^^ r₂.val, _⟩) : ℕ) kf.val
    rw [Nat.testBit_xor, testBit_blockIndexEquiv_lt, testBit_blockIndexEquiv_lt,
      testBit_blockIndexEquiv_lt, ← Nat.testBit_xor]
  · rw [Nat.testBit_xor, testBit_blockIndexEquiv_self, testBit_blockIndexEquiv_self,
      testBit_blockIndexEquiv_self]
    rcases Fin.exists_fin_two.mp ⟨b₁, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b₂, rfl⟩ with rfl | rfl <;> rfl
  · have hpow : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le (Nat.xor_lt_two_pow
        (blockIndexEquiv n (b₁, r₁)).isLt (blockIndexEquiv n (b₂, r₂)).isLt) hpow),
      testBit_eq_false_of_lt_two_pow (lt_of_lt_of_le (Fin.isLt _) hpow)]

/-- MSB-block decomposition of bitwise XOR on `Fin (2 ^ (n + 1))`. -/
theorem fin_xor_blockIndexEquiv (n : ℕ) (b₁ b₂ : Fin 2) (r₁ r₂ : Fin (2 ^ n)) :
    (⟨(blockIndexEquiv n (b₁, r₁) : ℕ) ^^^ (blockIndexEquiv n (b₂, r₂) : ℕ),
        Nat.xor_lt_two_pow (blockIndexEquiv n (b₁, r₁)).isLt
          (blockIndexEquiv n (b₂, r₂)).isLt⟩ : Fin (2 ^ (n + 1))) =
      blockIndexEquiv n
        (⟨b₁.val ^^^ b₂.val, Nat.xor_lt_two_pow (n := 1) b₁.isLt b₂.isLt⟩,
         ⟨r₁.val ^^^ r₂.val, Nat.xor_lt_two_pow r₁.isLt r₂.isLt⟩) :=
  Fin.ext (xor_blockIndexEquiv n b₁ b₂ r₁ r₂)

private lemma nat_xor_xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_xor]

private lemma nat_xor_xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_xor]

private lemma ite_and_eq {α : Type*} [Zero α] {P Q R S : Prop} [Decidable P] [Decidable Q]
    [Decidable R] [Decidable S] (x : α) (h1 : P ↔ R) (h2 : Q ↔ S) :
    (if P ∧ Q then x else 0) = (if R ∧ S then x else 0) := by
  by_cases hp : P <;> by_cases hq : Q
  · simp [hp, hq, h1.mp hp, h2.mp hq]
  · have hns : ¬ S := fun hs ↦ hq (h2.mpr hs); simp [hp, hq, hns]
  · have hnr : ¬ R := fun hr ↦ hp (h1.mpr hr); simp [hp, hq, hnr]
  · have hnr : ¬ R := fun hr ↦ hp (h1.mpr hr); simp [hp, hq, hnr]

noncomputable section

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- Exact signed matrix unit formula for `posBlade R n ρ * minIdealProj R n σ`:
every `e^ρ P_σ` maps to `± E_{σ ⊕ ρ, σ}` in column `σ` and row `σ ⊕ ρ`. -/
@[simp]
theorem fastMatrixEquiv_posBlade_mul_minIdealProj (n : ℕ) (ρ σ : Fin (2 ^ n)) :
    fastMatrixEquiv R n (posBlade R n ρ * minIdealProj R n σ) =
      bladeProjSign R n ρ ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ •
        Matrix.single ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ σ (1 : R) := by
  induction n with
  | zero =>
    have hρ : ρ = 0 := Fin.ext (by omega); have hσ : σ = 0 := Fin.ext (by omega)
    subst hρ hσ; ext i j
    have hi : i = 0 := Fin.ext (by omega); have hj : j = 0 := Fin.ext (by omega); subst hi hj; simp
  | succ n ih =>
    obtain ⟨⟨bρ, ρ'⟩, rfl⟩ := (blockIndexEquiv n).surjective ρ
    obtain ⟨⟨bσ, σ'⟩, rfl⟩ := (blockIndexEquiv n).surjective σ
    simp only [fin_xor_blockIndexEquiv]
    rcases Fin.exists_fin_two.mp ⟨bρ, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨bσ, rfl⟩ with rfl | rfl
    · have hb : (⟨(0 : Fin 2).val ^^^ (0 : Fin 2).val,
          Nat.xor_lt_two_pow (n := 1) (0 : Fin 2).isLt (0 : Fin 2).isLt⟩ : Fin 2) = 0 := rfl
      rw [hb, posBlade_succ_zero, minIdealProj_succ_zero, bladeProjSign_succ_zero]
      simp only [map_mul, fastMatrixEquiv_embedSplit, fastMatrixEquiv_projPos,
        assembleBlocks_mul, mul_zero, add_zero, zero_mul, mul_one]
      rw [← map_mul, ih ρ' σ']; exact assembleBlocks_single _ _ _ _ 0 0 _ σ' _ rfl rfl rfl rfl
    · have hb : (⟨(1 : Fin 2).val ^^^ (0 : Fin 2).val,
          Nat.xor_lt_two_pow (n := 1) (1 : Fin 2).isLt (0 : Fin 2).isLt⟩ : Fin 2) = 1 := rfl
      rw [hb, posBlade_succ_zero, minIdealProj_succ_one, bladeProjSign_succ_one]
      simp only [map_mul, fastMatrixEquiv_embedSplit, fastMatrixEquiv_projNeg,
        parityAut_minIdealProj, assembleBlocks_mul, mul_zero, add_zero, zero_mul, mul_one, zero_add]
      rw [← map_mul, parityAut_posBlade, smul_mul_assoc, map_smul, ih ρ' σ', smul_smul]
      exact assembleBlocks_single _ _ _ _ 1 1 _ σ' _ rfl rfl rfl rfl
    · have hb : (⟨(0 : Fin 2).val ^^^ (1 : Fin 2).val,
          Nat.xor_lt_two_pow (n := 1) (0 : Fin 2).isLt (1 : Fin 2).isLt⟩ : Fin 2) = 1 := rfl
      rw [hb, posBlade_succ_one, minIdealProj_succ_zero, bladeProjSign_succ_one]
      simp only [map_mul, fastMatrixEquiv_embedSplit, fastMatrixEquiv_posGen_last,
        fastMatrixEquiv_projPos, assembleBlocks_mul, mul_zero, add_zero, zero_mul, mul_one,
        zero_add]
      rw [← map_mul, parityAut_posBlade, smul_mul_assoc, map_smul, ih ρ' σ', smul_smul]
      exact assembleBlocks_single _ _ _ _ 1 0 _ σ' _ rfl rfl rfl rfl
    · have hb : (⟨(1 : Fin 2).val ^^^ (1 : Fin 2).val,
          Nat.xor_lt_two_pow (n := 1) (1 : Fin 2).isLt (1 : Fin 2).isLt⟩ : Fin 2) = 0 := rfl
      rw [hb, posBlade_succ_one, minIdealProj_succ_one, bladeProjSign_succ_zero]
      simp only [map_mul, fastMatrixEquiv_embedSplit, fastMatrixEquiv_posGen_last,
        fastMatrixEquiv_projNeg, parityAut_minIdealProj, assembleBlocks_mul, mul_zero, add_zero,
        zero_mul, mul_one, zero_add]
      rw [← map_mul, ih ρ' σ']; exact assembleBlocks_single _ _ _ _ 0 1 _ σ' _ rfl rfl rfl rfl

/-- Entry evaluation of `fastMatrixEquiv R n (posBlade R n ρ * minIdealProj R n σ)`. -/
theorem fastMatrixEquiv_posBlade_mul_minIdealProj_apply (n : ℕ) (ρ σ i j : Fin (2 ^ n)) :
    (fastMatrixEquiv R n (posBlade R n ρ * minIdealProj R n σ)) i j =
      if (σ.val ^^^ ρ.val) = i.val ∧ σ = j then bladeProjSign R n ρ i else 0 := by
  simp only [fastMatrixEquiv_posBlade_mul_minIdealProj, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_boole]
  by_cases hij : (σ.val ^^^ ρ.val) = i.val ∧ σ = j
  · have hi : (⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ : Fin (2 ^ n)) = i :=
      Fin.ext hij.1
    subst hi; simp [hij.2]
  · have hne : ¬ ((⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ : Fin (2 ^ n)) = i ∧
        σ = j) := fun ⟨h1, h2⟩ ↦ hij ⟨congrArg Fin.val h1, h2⟩
    simp [hne, hij]

/-- Matrix representation of a standard positive blade `posBlade R n ρ`. -/
theorem fastMatrixEquiv_posBlade (n : ℕ) (ρ : Fin (2 ^ n)) :
    fastMatrixEquiv R n (posBlade R n ρ) =
      ∑ σ : Fin (2 ^ n),
        bladeProjSign R n ρ ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ •
          Matrix.single ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ σ (1 : R) := by
  calc
    fastMatrixEquiv R n (posBlade R n ρ) =
        fastMatrixEquiv R n (posBlade R n ρ * ∑ σ : Fin (2 ^ n), minIdealProj R n σ) := by
      rw [sum_minIdealProj, mul_one]
    _ = ∑ σ : Fin (2 ^ n), fastMatrixEquiv R n (posBlade R n ρ * minIdealProj R n σ) := by
      rw [Finset.mul_sum, map_sum]
    _ = _ := Finset.sum_congr rfl fun σ _ ↦ fastMatrixEquiv_posBlade_mul_minIdealProj R n ρ σ

private lemma fin_xor_cancel_right {n : ℕ} (σ ρ : Fin (2 ^ n)) :
    (⟨(σ.val ^^^ ρ.val) ^^^ ρ.val,
        Nat.xor_lt_two_pow (Nat.xor_lt_two_pow σ.isLt ρ.isLt) ρ.isLt⟩ : Fin (2 ^ n)) = σ :=
  Fin.ext (nat_xor_xor_cancel_right σ.val ρ.val)

/-- Exact signed matrix unit formula for right-ideal basis elements
`minIdealProj R n σ * posBlade R n ρ`, mapping to row `σ` and column `σ ⊕ ρ`. -/
@[simp]
theorem fastMatrixEquiv_minIdealProj_mul_posBlade (n : ℕ) (σ ρ : Fin (2 ^ n)) :
    fastMatrixEquiv R n (minIdealProj R n σ * posBlade R n ρ) =
      bladeProjSign R n ρ σ •
        Matrix.single σ ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ (1 : R) := by
  rw [map_mul, fastMatrixEquiv_minIdealProj, fastMatrixEquiv_posBlade, Finset.mul_sum]
  let τ : Fin (2 ^ n) := ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩
  rw [Finset.sum_eq_single τ]
  · rw [Matrix.mul_smul, fin_xor_cancel_right σ ρ, Matrix.single_mul_single_same, one_mul]
  · intro σ' _ hne
    have hrow : σ ≠ ⟨σ'.val ^^^ ρ.val, Nat.xor_lt_two_pow σ'.isLt ρ.isLt⟩ := by
      intro heq; apply hne
      have h2 := congrArg (· ^^^ ρ.val) (congrArg Fin.val heq)
      rw [nat_xor_xor_cancel_right] at h2; exact Fin.ext h2.symm
    rw [Matrix.mul_smul, Matrix.single_mul_single_of_ne (1 : R) σ σ
      ⟨σ'.val ^^^ ρ.val, Nat.xor_lt_two_pow σ'.isLt ρ.isLt⟩ hrow (1 : R), smul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ τ))

/-- Entry evaluation of `fastMatrixEquiv R n (minIdealProj R n σ * posBlade R n ρ)`. -/
theorem fastMatrixEquiv_minIdealProj_mul_posBlade_apply (n : ℕ) (σ ρ i j : Fin (2 ^ n)) :
    (fastMatrixEquiv R n (minIdealProj R n σ * posBlade R n ρ)) i j =
      if σ = i ∧ (σ.val ^^^ ρ.val) = j.val then bladeProjSign R n ρ σ else 0 := by
  simp only [fastMatrixEquiv_minIdealProj_mul_posBlade, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_boole]
  exact ite_and_eq (bladeProjSign R n ρ σ) Iff.rfl Fin.ext_iff

/-- Entry evaluation of the fast matrix representation of a left-ideal expansion
`∑ σ, ∑ ρ, c σ ρ • (posBlade R n ρ * minIdealProj R n σ)`. -/
theorem fastMatrixEquiv_leftIdealSum_apply (n : ℕ) (c : Fin (2 ^ n) → Fin (2 ^ n) → R)
    (i j : Fin (2 ^ n)) :
    (fastMatrixEquiv R n (∑ σ : Fin (2 ^ n), ∑ ρ : Fin (2 ^ n),
        c σ ρ • (posBlade R n ρ * minIdealProj R n σ))) i j =
      bladeProjSign R n ⟨j.val ^^^ i.val, Nat.xor_lt_two_pow j.isLt i.isLt⟩ i *
        c j ⟨j.val ^^^ i.val, Nat.xor_lt_two_pow j.isLt i.isLt⟩ := by
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    fastMatrixEquiv_posBlade_mul_minIdealProj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · let ρ₀ : Fin (2 ^ n) := ⟨j.val ^^^ i.val, Nat.xor_lt_two_pow j.isLt i.isLt⟩
    rw [Finset.sum_eq_single ρ₀]
    · rw [ite_eq_left ⟨nat_xor_xor_cancel_left j.val i.val, rfl⟩, mul_comm]
    · intro ρ _ hne
      have hne' : ¬ ((j.val ^^^ ρ.val) = i.val ∧ j = j) := by
        rintro ⟨h1, _⟩; apply hne
        have h2 := congrArg (j.val ^^^ ·) h1
        rw [nat_xor_xor_cancel_left] at h2; exact Fin.ext h2
      rw [ite_eq_right hne', mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ ρ₀))
  · intro σ _ hne
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_; rw [ite_eq_right (fun ⟨_, h⟩ ↦ hne h), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j))

/-- Every element `a : SplitClifford R n n` admits a left-ideal basis decomposition
`a = ∑ σ, ∑ ρ, c σ ρ • (posBlade R n ρ * minIdealProj R n σ)`. -/
theorem eq_leftIdealSum (n : ℕ) (a : SplitClifford R n n) :
    ∃ c : Fin (2 ^ n) → Fin (2 ^ n) → R,
      a = ∑ σ : Fin (2 ^ n), ∑ ρ : Fin (2 ^ n),
        c σ ρ • (posBlade R n ρ * minIdealProj R n σ) := by
  refine ⟨fun σ ρ ↦
    bladeProjSign R n ρ ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ *
      (fastMatrixEquiv R n a) ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩ σ, ?_⟩
  apply (fastMatrixEquiv R n).injective
  ext i j; rw [fastMatrixEquiv_leftIdealSum_apply]
  have hji : (⟨j.val ^^^ (j.val ^^^ i.val),
      Nat.xor_lt_two_pow j.isLt (Nat.xor_lt_two_pow j.isLt i.isLt)⟩ : Fin (2 ^ n)) = i :=
    Fin.ext (nat_xor_xor_cancel_left j.val i.val)
  dsimp only; rw [hji, ← mul_assoc, bladeProjSign_mul_self, one_mul]

/-- Entry evaluation of the fast matrix representation of a right-ideal expansion
`∑ σ, ∑ ρ, c σ ρ • (minIdealProj R n σ * posBlade R n ρ)`. -/
theorem fastMatrixEquiv_rightIdealSum_apply (n : ℕ) (c : Fin (2 ^ n) → Fin (2 ^ n) → R)
    (i j : Fin (2 ^ n)) :
    (fastMatrixEquiv R n (∑ σ : Fin (2 ^ n), ∑ ρ : Fin (2 ^ n),
        c σ ρ • (minIdealProj R n σ * posBlade R n ρ))) i j =
      bladeProjSign R n ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩ i *
        c i ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩ := by
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    fastMatrixEquiv_minIdealProj_mul_posBlade_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · let ρ₀ : Fin (2 ^ n) := ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩
    rw [Finset.sum_eq_single ρ₀]
    · rw [ite_eq_left ⟨rfl, nat_xor_xor_cancel_left i.val j.val⟩, mul_comm]
    · intro ρ _ hne
      have hne' : ¬ (i = i ∧ (i.val ^^^ ρ.val) = j.val) := by
        rintro ⟨_, h1⟩; apply hne
        have h2 := congrArg (i.val ^^^ ·) h1
        rw [nat_xor_xor_cancel_left] at h2; exact Fin.ext h2
      rw [ite_eq_right hne', mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ ρ₀))
  · intro σ _ hne
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_; rw [ite_eq_right (fun ⟨h, _⟩ ↦ hne h), mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Every element `a : SplitClifford R n n` admits a right-ideal basis decomposition
`a = ∑ σ, ∑ ρ, c σ ρ • (minIdealProj R n σ * posBlade R n ρ)`. -/
theorem eq_rightIdealSum (n : ℕ) (a : SplitClifford R n n) :
    ∃ c : Fin (2 ^ n) → Fin (2 ^ n) → R,
      a = ∑ σ : Fin (2 ^ n), ∑ ρ : Fin (2 ^ n),
        c σ ρ • (minIdealProj R n σ * posBlade R n ρ) := by
  refine ⟨fun σ ρ ↦
    bladeProjSign R n ρ σ *
      (fastMatrixEquiv R n a) σ ⟨σ.val ^^^ ρ.val, Nat.xor_lt_two_pow σ.isLt ρ.isLt⟩, ?_⟩
  apply (fastMatrixEquiv R n).injective
  ext i j; rw [fastMatrixEquiv_rightIdealSum_apply]
  have hij : (⟨i.val ^^^ (i.val ^^^ j.val),
      Nat.xor_lt_two_pow i.isLt (Nat.xor_lt_two_pow i.isLt j.isLt)⟩ : Fin (2 ^ n)) = j :=
    Fin.ext (nat_xor_xor_cancel_left i.val j.val)
  dsimp only; rw [hij, ← mul_assoc, bladeProjSign_mul_self, one_mul]

/-- Explicit `4 × 4` matrix of `SplitClifford R 2 2` in the left-ideal basis `{e^ρ P_σ}`,
matching Equation (518) of `clifft.tex` across all 16 entries. -/
theorem fastMatrixEquiv_two_leftIdealSum (c : Fin 4 → Fin 4 → R) :
    fastMatrixEquiv R 2 (∑ σ : Fin 4, ∑ ρ : Fin 4,
        c σ ρ • (posBlade R 2 ρ * minIdealProj R 2 σ)) =
      Matrix.of (m := Fin 4) (n := Fin 4)
        ![![c 0 0, c 1 1, c 2 2, c 3 3], ![c 0 1, c 1 0, c 2 3, c 3 2],
          ![c 0 2, -c 1 3, c 2 0, -c 3 1], ![-c 0 3, c 1 2, -c 2 1, c 3 0]] := by
  ext i j
  change (fastMatrixEquiv R 2 (∑ σ : Fin (2 ^ 2), ∑ ρ : Fin (2 ^ 2),
      c σ ρ • (posBlade R 2 ρ * minIdealProj R 2 σ))) i j = _
  rw [fastMatrixEquiv_leftIdealSum_apply R 2]
  fin_cases i <;> fin_cases j <;> simp [bladeProjSign_def, Nat.testBit]

end

end PositiveBlades

end MinimalIdealProjectors

end Papers.arxiv_2410_06103
