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

public import PaperLib.LinearAlgebra.CliffordAlgebra.HyperbolicMatrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic

/-!
# Split Clifford Algebras, Hyperbolic Periodicity, and Spinor Decompositions

Formalization of Sections 1, 2, 2.1, and the right-left spinor correspondence of Section 2.4 of
Gleb Rumyantsev, *"Fast matrix representation for Clifford algebras"* (`arXiv:2410.06103`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06103.splitWeight`, `Papers.arxiv_2410_06103.splitForm`,
  `Papers.arxiv_2410_06103.SplitClifford`, `Papers.arxiv_2410_06103.posVec`,
  `Papers.arxiv_2410_06103.negVec`, `Papers.arxiv_2410_06103.posGen`,
  `Papers.arxiv_2410_06103.negGen`:
  the signature `(p, q)` split quadratic form and Clifford algebra `Cl(p, q)` over a commutative
  ring `R`, standard coordinate basis vectors, and Clifford generators `e_k` (`e_k² = 1`) and
  `ẽ_k` (`ẽ_k² = -1`).
- `Papers.arxiv_2410_06103.parityAut`, `Papers.arxiv_2410_06103.imagFlipAut`,
  `Papers.arxiv_2410_06103.reversalOp`:
  the grade involution `α`, imaginary-axis reflection `β`, and Clifford reversal `A*`, together with
  their involutivity and pairwise commutation laws.
- `Papers.arxiv_2410_06103.splitStepIndexEquiv`, `Papers.arxiv_2410_06103.splitStepIsometry`,
  `Papers.arxiv_2410_06103.splitStepEquiv`, `Papers.arxiv_2410_06103.embedSplit`:
  hyperbolic splitting `Cl(p + 1, q + 1) ≃ₐ[R] Cl(Q_{p,q} ⊥ H)` and canonical subalgebra
  embedding `Cl(p, q) →ₐ[R] Cl(p + 1, q + 1)`.
- `Papers.arxiv_2410_06103.vector_mul_mem_adjoin_eq_parityAut`,
  `Papers.arxiv_2410_06103.posGen_last_mul_embed`,
  `Papers.arxiv_2410_06103.negGen_last_mul_embed`:
  parity-twisted commutation of orthogonal 1-vectors across generated subalgebras.
- `Papers.arxiv_2410_06103.projPos`, `Papers.arxiv_2410_06103.projNeg`,
  `Papers.arxiv_2410_06103.stepMatrixEquiv`:
  minimal-ideal orthogonal projectors `P₊, P₋` (for `[Invertible (2 : R)]`) and the explicit
  `2 × 2` matrix isomorphism `Cl(p + 1, q + 1) ≃ₐ[R] M₂(Cl(p, q))`.
- `Papers.arxiv_2410_06103.rightSpinor`, `Papers.arxiv_2410_06103.bladeQuarter`,
  `Papers.arxiv_2410_06103.leftSpinor`, `Papers.arxiv_2410_06103.leftSpinor_eq_rightSpinor`:
  right-spinor, blade-quarter, and left-spinor decompositions, forward/inverse butterfly
  transforms, and the right-to-left spinor correspondence.

## Source correspondence

- Section 1 (`clifft.tex`): `splitWeight`, `splitForm`, `SplitClifford`, `posVec`, `negVec`,
  `posGen`, `negGen`, `parityAut`, `imagFlipAut`, `reversalOp`.
- Section 2 (`clifft.tex`):
  - Lemma `\ref{thm:alphacommute}`: `vector_mul_mem_adjoin_eq_parityAut`,
    `posGen_last_mul_embed`, `negGen_last_mul_embed`.
  - Equations `(1)` and `\eqref{eqn:relations}`: `projPos`, `projNeg`, and their idempotence,
    orthogonality, partition of unity, and absorption relations.
- Section 2.1 (`clifft.tex`):
  - Equation `\eqref{eqn:rdec}` and lines 118–156: `rightSpinor`, `existsUnique_rightSpinor`,
    `projPos_mul_rightSpinor_mul`, `projNeg_mul_rightSpinor_mul`, `rightSpinor_mul_rightSpinor`,
    `stepMatrixEquiv`, `stepMatrixEquiv_rightSpinor`.
  - Equation `\eqref{eqn:rblades}` and lines 160–196: `bladeQuarter`, `existsUnique_bladeQuarter`,
    `projPos_mul_bladeQuarter`, `projNeg_mul_bladeQuarter`, `rightSpinor_of_bladeQuarter`,
    `bladeQuarter_of_rightSpinor`, `stepMatrixEquiv_bladeQuarter`.
- Section 2.4 (`clifft.tex`):
  - Equations `\eqref{eqn:ldec}`–`\eqref{eqn:lrcorrespondence}`: `leftSpinor`,
    `existsUnique_leftSpinor`, `leftSpinor_eq_rightSpinor`, `stepMatrixEquiv_leftSpinor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_06103

/-! ### 1. Signature `(p, q)` Clifford algebra and generators -/

section SplitWeight

/-- Signature weight on `Fin (p + q)`: `1` on the first `p` coordinates and `-1` on the last `q`. -/
def splitWeight (R : Type*) [Ring R] (p q : ℕ) (i : Fin (p + q)) : R :=
  if (i : ℕ) < p then 1 else -1

/-- Defining formula for `splitWeight`. -/
theorem splitWeight_def (R : Type*) [Ring R] (p q : ℕ) (i : Fin (p + q)) :
    splitWeight R p q i = if (i : ℕ) < p then 1 else -1 := rfl

/-- `splitWeight R p q i` equals `1` when `(i : ℕ) < p`. -/
@[simp]
theorem splitWeight_of_lt {R : Type*} [Ring R] {p q : ℕ} {i : Fin (p + q)} (hi : (i : ℕ) < p) :
    splitWeight R p q i = 1 := ite_eq_left hi

/-- `splitWeight R p q i` equals `-1` when `p ≤ (i : ℕ)`. -/
@[simp]
theorem splitWeight_of_le {R : Type*} [Ring R] {p q : ℕ} {i : Fin (p + q)} (hi : p ≤ (i : ℕ)) :
    splitWeight R p q i = -1 := ite_eq_right (not_lt.mpr hi)

variable (R : Type*) [Ring R] (p q : ℕ)

/-- `splitWeight R p q` equals `1` on `Fin.castAdd q k`. -/
theorem splitWeight_castAdd (k : Fin p) :
    splitWeight R p q (Fin.castAdd q k) = 1 := splitWeight_of_lt (by simp)

/-- `splitWeight R p q` equals `-1` on `Fin.natAdd p k`. -/
theorem splitWeight_natAdd (k : Fin q) :
    splitWeight R p q (Fin.natAdd p k) = -1 := splitWeight_of_le (by simp)

/-- Every signature weight squares to `1`. -/
@[simp]
theorem splitWeight_mul_self (i : Fin (p + q)) :
    splitWeight R p q i * splitWeight R p q i = 1 := by
  by_cases hi : (i : ℕ) < p
  · simp [hi]
  · simp [not_lt.mp hi]

/-- Every signature weight is a unit in `R`. -/
theorem splitWeight_isUnit (i : Fin (p + q)) : IsUnit (splitWeight R p q i) :=
  ⟨⟨splitWeight R p q i, splitWeight R p q i,
    splitWeight_mul_self R p q i, splitWeight_mul_self R p q i⟩, rfl⟩

/-- The `k`-th positive standard basis vector (`0 ≤ k < p`). -/
def posVec (k : Fin p) : Fin (p + q) → R := Pi.single (Fin.castAdd q k) 1

/-- Defining formula for `posVec`. -/
theorem posVec_def (k : Fin p) : posVec R p q k = Pi.single (Fin.castAdd q k) (1 : R) := rfl

/-- Coordinate evaluation of `posVec`. -/
theorem posVec_apply (k : Fin p) (i : Fin (p + q)) :
    posVec R p q k i = (Pi.single (Fin.castAdd q k) (1 : R) : Fin (p + q) → R) i := rfl

/-- The `k`-th negative standard basis vector (`0 ≤ k < q`). -/
def negVec (k : Fin q) : Fin (p + q) → R := Pi.single (Fin.natAdd p k) 1

/-- Defining formula for `negVec`. -/
theorem negVec_def (k : Fin q) : negVec R p q k = Pi.single (Fin.natAdd p k) (1 : R) := rfl

/-- Coordinate evaluation of `negVec`. -/
theorem negVec_apply (k : Fin q) (i : Fin (p + q)) :
    negVec R p q k i = (Pi.single (Fin.natAdd p k) (1 : R) : Fin (p + q) → R) i := rfl

end SplitWeight

noncomputable section

section SplitForm

variable (R : Type*) [CommRing R] (p q : ℕ)

/-- Diagonal quadratic form of signature `(p, q)` on `Fin (p + q) → R`. -/
def splitForm : QuadraticForm R (Fin (p + q) → R) :=
  QuadraticMap.weightedSumSquares R (splitWeight R p q)

/-- Defining formula for `splitForm`. -/
theorem splitForm_def :
    splitForm R p q = QuadraticMap.weightedSumSquares R (splitWeight R p q) := rfl

/-- Pointwise evaluation of `splitForm`. -/
theorem splitForm_apply (v : Fin (p + q) → R) :
    splitForm R p q v = ∑ i, splitWeight R p q i * (v i * v i) := by
  simp [splitForm_def, QuadraticMap.weightedSumSquares_apply]

/-- Evaluation of `splitForm R p q` on a coordinate singleton `Pi.single i x`. -/
@[simp high]
theorem splitForm_apply_single (i : Fin (p + q)) (x : R) :
    splitForm R p q (Pi.single i x) = splitWeight R p q i * (x * x) := by
  simp [splitForm_def, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]

/-- Distinct coordinate lines are orthogonal for `splitForm R p q`. -/
theorem isOrtho_splitForm_single {i j : Fin (p + q)} (hij : i ≠ j) (x y : R) :
    (splitForm R p q).IsOrtho (Pi.single i x) (Pi.single j y) := by
  rw [QuadraticMap.isOrtho_def]
  simp only [splitForm_apply, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

/-- Whenever `2` is invertible in `R`, `splitForm R p q` is nondegenerate. -/
theorem splitForm_nondegenerate [Invertible (2 : R)] : (splitForm R p q).Nondegenerate := by
  rw [splitForm_def]
  exact QuadraticMap.nondegenerate_weightedSumSquares fun i ↦
    (splitWeight_isUnit R p q i).isRegular

/-- Clifford algebra `Cl(p, q)` of signature `(p, q)` over a commutative ring `R`. -/
abbrev SplitClifford := CliffordAlgebra (splitForm R p q)

/-- `splitForm R p q` evaluates to `1` on `posVec R p q k`. -/
@[simp]
theorem splitForm_posVec (k : Fin p) : splitForm R p q (posVec R p q k) = 1 := by
  rw [posVec_def, splitForm_apply_single, splitWeight_castAdd, mul_one, mul_one]

/-- `splitForm R p q` evaluates to `-1` on `negVec R p q k`. -/
@[simp]
theorem splitForm_negVec (k : Fin q) : splitForm R p q (negVec R p q k) = -1 := by
  rw [negVec_def, splitForm_apply_single, splitWeight_natAdd, mul_one, mul_one]

/-- The `k`-th positive Clifford generator `e_k` (`0 ≤ k < p`), squaring to `1`. -/
def posGen (k : Fin p) : SplitClifford R p q :=
  CliffordAlgebra.ι (splitForm R p q) (posVec R p q k)

/-- Defining formula for `posGen`. -/
theorem posGen_def (k : Fin p) :
    posGen R p q k = CliffordAlgebra.ι (splitForm R p q) (posVec R p q k) := rfl

/-- The `k`-th negative Clifford generator `ẽ_k` (`0 ≤ k < q`), squaring to `-1`. -/
def negGen (k : Fin q) : SplitClifford R p q :=
  CliffordAlgebra.ι (splitForm R p q) (negVec R p q k)

/-- Defining formula for `negGen`. -/
theorem negGen_def (k : Fin q) :
    negGen R p q k = CliffordAlgebra.ι (splitForm R p q) (negVec R p q k) := rfl

/-- Every positive generator `e_k` squares to `1`. -/
@[simp]
theorem posGen_mul_self (k : Fin p) : posGen R p q k * posGen R p q k = 1 := by
  rw [posGen_def, CliffordAlgebra.ι_sq_scalar, splitForm_posVec, map_one]

/-- Every negative generator `ẽ_k` squares to `-1`. -/
@[simp]
theorem negGen_mul_self (k : Fin q) : negGen R p q k * negGen R p q k = -1 := by
  rw [negGen_def, CliffordAlgebra.ι_sq_scalar, splitForm_negVec, map_neg, map_one]

/-- Right-multiplication twice by `posGen R p q k` is the identity. -/
@[simp]
theorem mul_posGen_self (k : Fin p) (x : SplitClifford R p q) :
    x * posGen R p q k * posGen R p q k = x := by rw [mul_assoc, posGen_mul_self, mul_one]

/-- Right-multiplication twice by `negGen R p q k` negates `x`. -/
@[simp]
theorem mul_negGen_self (k : Fin q) (x : SplitClifford R p q) :
    x * negGen R p q k * negGen R p q k = -x := by rw [mul_assoc, negGen_mul_self, mul_neg_one]

/-- Distinct positive generators anticommute. -/
theorem posGen_mul_posGen_of_ne {j k : Fin p} (hjk : j ≠ k) :
    posGen R p q j * posGen R p q k = -(posGen R p q k * posGen R p q j) := by
  rw [posGen_def, posGen_def, posVec_def, posVec_def]
  refine CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (isOrtho_splitForm_single R p q ?_ 1 1)
  exact fun h ↦ hjk (Fin.ext (by simpa using congrArg Fin.val h))

/-- Distinct negative generators anticommute. -/
theorem negGen_mul_negGen_of_ne {j k : Fin q} (hjk : j ≠ k) :
    negGen R p q j * negGen R p q k = -(negGen R p q k * negGen R p q j) := by
  rw [negGen_def, negGen_def, negVec_def, negVec_def]
  refine CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (isOrtho_splitForm_single R p q ?_ 1 1)
  exact fun h ↦ hjk (Fin.ext (by simpa using congrArg Fin.val h))

/-- Any positive generator and any negative generator anticommute. -/
@[simp]
theorem posGen_mul_negGen (j : Fin p) (k : Fin q) :
    posGen R p q j * negGen R p q k = -(negGen R p q k * posGen R p q j) := by
  rw [posGen_def, negGen_def, posVec_def, negVec_def]
  refine CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (isOrtho_splitForm_single R p q (fun h ↦ ?_) 1 1)
  have hj : (Fin.castAdd q j : ℕ) < p := by simp
  have hk : p ≤ (Fin.natAdd p k : ℕ) := by simp
  omega

/-- Any negative generator and any positive generator anticommute. -/
theorem negGen_mul_posGen (j : Fin q) (k : Fin p) :
    negGen R p q j * posGen R p q k = -(posGen R p q k * negGen R p q j) := by
  rw [posGen_mul_negGen, neg_neg]

end SplitForm

/-- Over `ℝ`, `splitForm ℝ p q` agrees with `TauCeti.realCliffordForm p q`. -/
theorem splitForm_real_eq (p q : ℕ) : splitForm ℝ p q = TauCeti.realCliffordForm p q := by
  ext v
  rw [splitForm_apply, TauCeti.realCliffordForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · rw [splitWeight_of_lt hi, TauCeti.realCliffordWeight_of_lt hi]
  · have hle : p ≤ (i : ℕ) := not_lt.mp hi
    rw [splitWeight_of_le hle, TauCeti.realCliffordWeight_of_le hle]

/-! ### 2. Fundamental (anti)automorphisms `α`, `β`, and reversal `A*` -/

section Automorphisms

variable (R : Type*) [CommRing R] (p q : ℕ)

/-- Parity automorphism `α` on `SplitClifford R p q`, negating every `1`-vector. -/
def parityAut : SplitClifford R p q ≃ₐ[R] SplitClifford R p q :=
  CliffordAlgebra.involuteEquiv

/-- Defining formula for `parityAut`. -/
theorem parityAut_def :
    parityAut R p q = (CliffordAlgebra.involuteEquiv :
      SplitClifford R p q ≃ₐ[R] SplitClifford R p q) := rfl

/-- Application of `parityAut` agrees with `CliffordAlgebra.involute`. -/
theorem parityAut_apply (a : SplitClifford R p q) :
    parityAut R p q a = CliffordAlgebra.involute a := rfl

/-- Inverse application of `parityAut` agrees with `CliffordAlgebra.involute`. -/
theorem parityAut_symm_apply (a : SplitClifford R p q) :
    (parityAut R p q).symm a = CliffordAlgebra.involute a := rfl

/-- `parityAut` negates any Clifford generator `ι _ v`. -/
@[simp]
theorem parityAut_ι (v : Fin (p + q) → R) :
    parityAut R p q (CliffordAlgebra.ι (splitForm R p q) v) =
      -CliffordAlgebra.ι (splitForm R p q) v :=
  CliffordAlgebra.involute_ι v

/-- `parityAut` negates every positive generator `e_k`. -/
@[simp]
theorem parityAut_posGen (k : Fin p) :
    parityAut R p q (posGen R p q k) = -posGen R p q k := by rw [posGen_def, parityAut_ι]

/-- `parityAut` negates every negative generator `ẽ_k`. -/
@[simp]
theorem parityAut_negGen (k : Fin q) :
    parityAut R p q (negGen R p q k) = -negGen R p q k := by rw [negGen_def, parityAut_ι]

/-- `parityAut` is an involution. -/
@[simp]
theorem parityAut_parityAut (a : SplitClifford R p q) :
    parityAut R p q (parityAut R p q a) = a :=
  CliffordAlgebra.involute_involute a

/-- Orthogonal reflection negating the last `q` coordinates of `Fin (p + q) → R`. -/
def imagFlipIsometry : (splitForm R p q).IsometryEquiv (splitForm R p q) where
  toFun v i := splitWeight R p q i * v i
  invFun v i := splitWeight R p q i * v i
  left_inv v := funext fun i ↦ by dsimp only; rw [← mul_assoc, splitWeight_mul_self, one_mul]
  right_inv v := funext fun i ↦ by dsimp only; rw [← mul_assoc, splitWeight_mul_self, one_mul]
  map_add' u v := funext fun i ↦ by simp [mul_add]
  map_smul' r v := funext fun i ↦ by simp [smul_eq_mul, mul_left_comm]
  map_app' v := by
    simp only [splitForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      splitWeight R p q i * ((splitWeight R p q i * v i) * (splitWeight R p q i * v i))
        = (splitWeight R p q i * splitWeight R p q i) * (splitWeight R p q i * (v i * v i)) := by
            ring
      _ = splitWeight R p q i * (v i * v i) := by rw [splitWeight_mul_self, one_mul]

/-- Defining formula for `imagFlipIsometry`. -/
theorem imagFlipIsometry_def :
    imagFlipIsometry R p q =
      { toFun := fun v i ↦ splitWeight R p q i * v i
        invFun := fun v i ↦ splitWeight R p q i * v i
        left_inv := (imagFlipIsometry R p q).left_inv
        right_inv := (imagFlipIsometry R p q).right_inv
        map_add' := (imagFlipIsometry R p q).map_add'
        map_smul' := (imagFlipIsometry R p q).map_smul'
        map_app' := (imagFlipIsometry R p q).map_app' } := rfl

/-- Pointwise evaluation of `imagFlipIsometry`. -/
@[simp]
theorem imagFlipIsometry_apply (v : Fin (p + q) → R) (i : Fin (p + q)) :
    imagFlipIsometry R p q v i = splitWeight R p q i * v i := rfl

/-- Pointwise evaluation of `(imagFlipIsometry R p q).symm`. -/
@[simp]
theorem imagFlipIsometry_symm_apply (v : Fin (p + q) → R) (i : Fin (p + q)) :
    (imagFlipIsometry R p q).symm v i = splitWeight R p q i * v i := rfl

/-- `imagFlipIsometry` fixes `posVec R p q k`. -/
@[simp]
theorem imagFlipIsometry_posVec (k : Fin p) :
    imagFlipIsometry R p q (posVec R p q k) = posVec R p q k := by
  ext i
  rw [imagFlipIsometry_apply, posVec_apply, Pi.single_apply]
  split_ifs with h <;> simp [h]

/-- `imagFlipIsometry` negates `negVec R p q k`. -/
@[simp]
theorem imagFlipIsometry_negVec (k : Fin q) :
    imagFlipIsometry R p q (negVec R p q k) = -negVec R p q k := by
  ext i
  rw [Pi.neg_apply, imagFlipIsometry_apply, negVec_apply, Pi.single_apply]
  split_ifs with h <;> simp [h]

/-- Imaginary-axis reflection automorphism `β` on `SplitClifford R p q`. -/
def imagFlipAut : SplitClifford R p q ≃ₐ[R] SplitClifford R p q :=
  CliffordAlgebra.equivOfIsometry (imagFlipIsometry R p q)

/-- Defining formula for `imagFlipAut`. -/
theorem imagFlipAut_def :
    imagFlipAut R p q = CliffordAlgebra.equivOfIsometry (imagFlipIsometry R p q) := rfl

/-- Application formula for `imagFlipAut`. -/
theorem imagFlipAut_apply (a : SplitClifford R p q) :
    imagFlipAut R p q a = CliffordAlgebra.equivOfIsometry (imagFlipIsometry R p q) a := rfl

/-- Action of `imagFlipAut` on a Clifford generator `ι _ v`. -/
@[simp]
theorem imagFlipAut_ι (v : Fin (p + q) → R) :
    imagFlipAut R p q (CliffordAlgebra.ι (splitForm R p q) v) =
      CliffordAlgebra.ι (splitForm R p q) (imagFlipIsometry R p q v) := by
  rw [imagFlipAut_def, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  rfl

/-- `imagFlipAut` fixes every positive generator `e_k`. -/
@[simp]
theorem imagFlipAut_posGen (k : Fin p) :
    imagFlipAut R p q (posGen R p q k) = posGen R p q k := by
  rw [posGen_def, imagFlipAut_ι, imagFlipIsometry_posVec]

/-- `imagFlipAut` negates every negative generator `ẽ_k`. -/
@[simp]
theorem imagFlipAut_negGen (k : Fin q) :
    imagFlipAut R p q (negGen R p q k) = -negGen R p q k := by
  rw [negGen_def, imagFlipAut_ι, imagFlipIsometry_negVec, map_neg]

/-- `imagFlipAut` is an involution. -/
@[simp]
theorem imagFlipAut_imagFlipAut (a : SplitClifford R p q) :
    imagFlipAut R p q (imagFlipAut R p q a) = a := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    rw [imagFlipAut_ι, imagFlipAut_ι]
    congr 1
    ext i
    rw [imagFlipIsometry_apply, imagFlipIsometry_apply, ← mul_assoc, splitWeight_mul_self, one_mul]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Inverse application of `imagFlipAut` agrees with `imagFlipAut`. -/
@[simp]
theorem imagFlipAut_symm_apply (a : SplitClifford R p q) :
    (imagFlipAut R p q).symm a = imagFlipAut R p q a :=
  (imagFlipAut R p q).injective (by simp)

/-- Clifford reversal `A*` on `SplitClifford R p q`. -/
def reversalOp : SplitClifford R p q ≃ₗ[R] SplitClifford R p q :=
  CliffordAlgebra.reverseEquiv

/-- Defining formula for `reversalOp`. -/
theorem reversalOp_def :
    reversalOp R p q = (CliffordAlgebra.reverseEquiv :
      SplitClifford R p q ≃ₗ[R] SplitClifford R p q) := rfl

/-- Application of `reversalOp` agrees with `CliffordAlgebra.reverse`. -/
theorem reversalOp_apply (a : SplitClifford R p q) :
    reversalOp R p q a = CliffordAlgebra.reverse a := rfl

/-- Inverse application of `reversalOp` agrees with `CliffordAlgebra.reverse`. -/
theorem reversalOp_symm_apply (a : SplitClifford R p q) :
    (reversalOp R p q).symm a = CliffordAlgebra.reverse a := rfl

/-- `reversalOp` fixes `1`. -/
@[simp]
theorem reversalOp_one : reversalOp R p q 1 = 1 := CliffordAlgebra.reverse.map_one

/-- `reversalOp` fixes scalars `algebraMap R _ r`. -/
@[simp]
theorem reversalOp_algebraMap (r : R) :
    reversalOp R p q (algebraMap R (SplitClifford R p q) r) =
      algebraMap R (SplitClifford R p q) r :=
  CliffordAlgebra.reverse.commutes r

/-- `reversalOp` fixes any `1`-vector `ι _ v`. -/
@[simp]
theorem reversalOp_ι (v : Fin (p + q) → R) :
    reversalOp R p q (CliffordAlgebra.ι (splitForm R p q) v) =
      CliffordAlgebra.ι (splitForm R p q) v :=
  CliffordAlgebra.reverse_ι v

/-- `reversalOp` fixes every positive generator `e_k`. -/
@[simp]
theorem reversalOp_posGen (k : Fin p) : reversalOp R p q (posGen R p q k) = posGen R p q k :=
  reversalOp_ι R p q (posVec R p q k)

/-- `reversalOp` fixes every negative generator `ẽ_k`. -/
@[simp]
theorem reversalOp_negGen (k : Fin q) : reversalOp R p q (negGen R p q k) = negGen R p q k :=
  reversalOp_ι R p q (negVec R p q k)

/-- `reversalOp` reverses multiplication order. -/
@[simp]
theorem reversalOp_mul (a b : SplitClifford R p q) :
    reversalOp R p q (a * b) = reversalOp R p q b * reversalOp R p q a :=
  CliffordAlgebra.reverse.map_mul a b

/-- `reversalOp` is an involution. -/
@[simp]
theorem reversalOp_reversalOp (a : SplitClifford R p q) :
    reversalOp R p q (reversalOp R p q a) = a :=
  CliffordAlgebra.reverse_reverse a

/-- `parityAut` and `imagFlipAut` commute. -/
theorem parityAut_imagFlipAut (a : SplitClifford R p q) :
    parityAut R p q (imagFlipAut R p q a) = imagFlipAut R p q (parityAut R p q a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp [← map_neg]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `parityAut` and `reversalOp` commute. -/
theorem parityAut_reversalOp (a : SplitClifford R p q) :
    parityAut R p q (reversalOp R p q a) = reversalOp R p q (parityAut R p q a) :=
  (CliffordAlgebra.reverse_involute a).symm

/-- `imagFlipAut` and `reversalOp` commute. -/
theorem imagFlipAut_reversalOp (a : SplitClifford R p q) :
    imagFlipAut R p q (reversalOp R p q a) = reversalOp R p q (imagFlipAut R p q a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp
  | mul x y hx hy => simp only [map_mul, reversalOp_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

end Automorphisms

end

/-! ### 3. Hyperbolic splitting step, projectors, and matrix isomorphism -/

section HyperbolicIndex

variable (p q : ℕ)

/-- Canonical index equivalence splitting off the last positive and last negative coordinate from
`Fin ((p + 1) + (q + 1))` into `Fin (p + q) ⊕ Fin 2`. -/
def splitStepIndexEquiv : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q) ⊕ Fin 2 :=
  finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans <|
      (Equiv.sumSumSumComm (Fin p) (Fin 1) (Fin q) (Fin 1)).trans <|
        Equiv.sumCongr finSumFinEquiv finSumFinEquiv

/-- Defining formula for `splitStepIndexEquiv`. -/
theorem splitStepIndexEquiv_def :
    splitStepIndexEquiv p q =
      finSumFinEquiv.symm.trans
        ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
          ((Equiv.sumSumSumComm (Fin p) (Fin 1) (Fin q) (Fin 1)).trans
            (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))) := rfl

/-- `splitStepIndexEquiv` maps `Fin.castAdd (q + 1) (Fin.castSucc j)` to
`Sum.inl (Fin.castAdd q j)`. -/
@[simp]
theorem splitStepIndexEquiv_castAdd_castSucc (j : Fin p) :
    splitStepIndexEquiv p q (Fin.castAdd (q + 1) (Fin.castSucc j)) =
      Sum.inl (Fin.castAdd q j) := by
  rw [splitStepIndexEquiv_def]
  simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castSucc,
    finSumFinEquiv_apply_left]

/-- `splitStepIndexEquiv` maps `Fin.castAdd (q + 1) (Fin.last p)` to `Sum.inr 0`. -/
@[simp]
theorem splitStepIndexEquiv_castAdd_last :
    splitStepIndexEquiv p q (Fin.castAdd (q + 1) (Fin.last p)) = Sum.inr 0 := by
  rw [splitStepIndexEquiv_def, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  change Equiv.sumCongr finSumFinEquiv finSumFinEquiv
    (Equiv.sumSumSumComm (Fin p) (Fin 1) (Fin q) (Fin 1)
      (Sum.inl (finSumFinEquiv.symm (Fin.last p)))) = _
  rw [finSumFinEquiv_symm_last]
  change Sum.inr (finSumFinEquiv (Sum.inl (0 : Fin 1))) = _
  rw [finSumFinEquiv_apply_left]; rfl

/-- `splitStepIndexEquiv` maps `Fin.natAdd (p + 1) (Fin.castSucc j)` to
`Sum.inl (Fin.natAdd p j)`. -/
@[simp]
theorem splitStepIndexEquiv_natAdd_castSucc (j : Fin q) :
    splitStepIndexEquiv p q (Fin.natAdd (p + 1) (Fin.castSucc j)) =
      Sum.inl (Fin.natAdd p j) := by
  rw [splitStepIndexEquiv_def]
  simp [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castSucc,
    finSumFinEquiv_apply_right]

/-- `splitStepIndexEquiv` maps `Fin.natAdd (p + 1) (Fin.last q)` to `Sum.inr 1`. -/
theorem splitStepIndexEquiv_natAdd_last :
    splitStepIndexEquiv p q (Fin.natAdd (p + 1) (Fin.last q)) = Sum.inr 1 := by
  rw [splitStepIndexEquiv_def, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  change Equiv.sumCongr finSumFinEquiv finSumFinEquiv
    (Equiv.sumSumSumComm (Fin p) (Fin 1) (Fin q) (Fin 1)
      (Sum.inr (finSumFinEquiv.symm (Fin.last q)))) = _
  rw [finSumFinEquiv_symm_last]
  change Sum.inr (finSumFinEquiv (Sum.inr (0 : Fin 1))) = _
  rw [finSumFinEquiv_apply_right]; rfl

/-- `splitStepIndexEquiv` maps `Fin.last (p + 1 + q)` to `Sum.inr 1`. -/
@[simp]
theorem splitStepIndexEquiv_last :
    splitStepIndexEquiv p q (Fin.last (p + 1 + q)) = Sum.inr 1 := by
  rw [← Fin.natAdd_last]; exact splitStepIndexEquiv_natAdd_last p q

/-- Inverse of `splitStepIndexEquiv` on `Sum.inl (Fin.castAdd q j)`. -/
@[simp]
theorem splitStepIndexEquiv_symm_inl_castAdd (j : Fin p) :
    (splitStepIndexEquiv p q).symm (Sum.inl (Fin.castAdd q j)) =
      Fin.castAdd (q + 1) (Fin.castSucc j) := (splitStepIndexEquiv p q).injective (by simp)

/-- Inverse of `splitStepIndexEquiv` on `Sum.inl (Fin.natAdd p j)`. -/
@[simp]
theorem splitStepIndexEquiv_symm_inl_natAdd (j : Fin q) :
    (splitStepIndexEquiv p q).symm (Sum.inl (Fin.natAdd p j)) =
      Fin.natAdd (p + 1) (Fin.castSucc j) := (splitStepIndexEquiv p q).injective (by simp)

/-- Inverse of `splitStepIndexEquiv` on `Sum.inr 0`. -/
@[simp]
theorem splitStepIndexEquiv_symm_inr_zero :
    (splitStepIndexEquiv p q).symm (Sum.inr 0) =
      Fin.castAdd (q + 1) (Fin.last p) := (splitStepIndexEquiv p q).injective (by simp)

/-- Inverse of `splitStepIndexEquiv` on `Sum.inr 1`. -/
@[simp]
theorem splitStepIndexEquiv_symm_inr_one :
    (splitStepIndexEquiv p q).symm (Sum.inr 1) =
      Fin.natAdd (p + 1) (Fin.last q) := (splitStepIndexEquiv p q).injective (by simp)

end HyperbolicIndex

noncomputable section

section HyperbolicStep

variable (R : Type*) [CommRing R] (p q : ℕ)

private lemma splitWeight_symm_inl (i : Fin (p + q)) :
    splitWeight R (p + 1) (q + 1) ((splitStepIndexEquiv p q).symm (Sum.inl i)) =
      splitWeight R p q i := by
  induction i using Fin.addCases with
  | left j => rw [splitStepIndexEquiv_symm_inl_castAdd, splitWeight_castAdd, splitWeight_castAdd]
  | right j => rw [splitStepIndexEquiv_symm_inl_natAdd, splitWeight_natAdd, splitWeight_natAdd]

/-- Quadratic form isometry splitting `splitForm R (p + 1) (q + 1)` into
`(splitForm R p q).prod (QuadraticMap.splitHyperbolicForm R)`. -/
def splitStepIsometry :
    (splitForm R (p + 1) (q + 1)).IsometryEquiv
      ((splitForm R p q).prod (QuadraticMap.splitHyperbolicForm R)) where
  toFun v :=
    (fun i ↦ v ((splitStepIndexEquiv p q).symm (Sum.inl i)),
      fun k ↦ v ((splitStepIndexEquiv p q).symm (Sum.inr k)))
  invFun x i := Sum.elim x.1 x.2 (splitStepIndexEquiv p q i)
  left_inv v := funext fun i ↦ by
    rcases (splitStepIndexEquiv p q).symm.surjective i with ⟨j | k, h⟩ <;> simp [← h]
  right_inv x := by rcases x with ⟨u, w⟩; ext i <;> simp
  map_add' u v := by ext i <;> rfl
  map_smul' r v := by ext i <;> rfl
  map_app' v := by
    simp only [QuadraticMap.prod_apply, splitForm_apply, QuadraticMap.splitHyperbolicForm_apply]
    have hsum :
        (∑ i : Fin ((p + 1) + (q + 1)),
          splitWeight R (p + 1) (q + 1) i * (v i * v i)) =
        (∑ i : Fin (p + q), splitWeight R p q i *
          (v ((splitStepIndexEquiv p q).symm (Sum.inl i)) *
            v ((splitStepIndexEquiv p q).symm (Sum.inl i)))) +
        (v ((splitStepIndexEquiv p q).symm (Sum.inr 0)) *
          v ((splitStepIndexEquiv p q).symm (Sum.inr 0)) -
         v ((splitStepIndexEquiv p q).symm (Sum.inr 1)) *
          v ((splitStepIndexEquiv p q).symm (Sum.inr 1))) := by
      rw [← Equiv.sum_comp (splitStepIndexEquiv p q).symm
        (fun i ↦ splitWeight R (p + 1) (q + 1) i * (v i * v i)), Fintype.sum_sum_type,
        Fin.sum_univ_two]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [splitWeight_symm_inl]
      · rw [splitStepIndexEquiv_symm_inr_zero, splitStepIndexEquiv_symm_inr_one,
          splitWeight_castAdd, splitWeight_natAdd]
        ring
    exact hsum.symm

/-- Defining formula for `splitStepIsometry`. -/
theorem splitStepIsometry_def :
    splitStepIsometry R p q =
      { toFun := fun v ↦
          (fun i ↦ v ((splitStepIndexEquiv p q).symm (Sum.inl i)),
            fun k ↦ v ((splitStepIndexEquiv p q).symm (Sum.inr k)))
        invFun := fun x i ↦ Sum.elim x.1 x.2 (splitStepIndexEquiv p q i)
        left_inv := (splitStepIsometry R p q).left_inv
        right_inv := (splitStepIsometry R p q).right_inv
        map_add' := (splitStepIsometry R p q).map_add'
        map_smul' := (splitStepIsometry R p q).map_smul'
        map_app' := (splitStepIsometry R p q).map_app' } := rfl

/-- Forward coordinate evaluation of `splitStepIsometry`. -/
theorem splitStepIsometry_apply (v : Fin ((p + 1) + (q + 1)) → R) :
    splitStepIsometry R p q v =
      (fun i ↦ v ((splitStepIndexEquiv p q).symm (Sum.inl i)),
        fun k ↦ v ((splitStepIndexEquiv p q).symm (Sum.inr k))) := rfl

/-- Inverse coordinate evaluation of `splitStepIsometry`. -/
theorem splitStepIsometry_symm_apply (x : (Fin (p + q) → R) × (Fin 2 → R))
    (i : Fin ((p + 1) + (q + 1))) :
    (splitStepIsometry R p q).symm x i = Sum.elim x.1 x.2 (splitStepIndexEquiv p q i) := rfl

private lemma splitStepIsometry_single_inl (k : Fin (p + q)) :
    splitStepIsometry R p q (Pi.single ((splitStepIndexEquiv p q).symm (Sum.inl k)) (1 : R)) =
      (Pi.single k 1, 0) := by
  rw [splitStepIsometry_apply]; ext i <;> simp [Pi.single_apply]

private lemma splitStepIsometry_single_inr (k : Fin 2) :
    splitStepIsometry R p q (Pi.single ((splitStepIndexEquiv p q).symm (Sum.inr k)) (1 : R)) =
      (0, Pi.single k 1) := by
  rw [splitStepIsometry_apply]; ext i <;> simp [Pi.single_apply]

/-- Action of `splitStepIsometry` on `posVec R (p + 1) (q + 1) (Fin.castSucc j)`. -/
@[simp]
theorem splitStepIsometry_posVec_castSucc (j : Fin p) :
    splitStepIsometry R p q (posVec R (p + 1) (q + 1) (Fin.castSucc j)) =
      (posVec R p q j, 0) := by
  rw [posVec_def, posVec_def, ← splitStepIndexEquiv_symm_inl_castAdd]
  exact splitStepIsometry_single_inl R p q (Fin.castAdd q j)

/-- Action of `splitStepIsometry` on `posVec R (p + 1) (q + 1) (Fin.last p)`. -/
@[simp]
theorem splitStepIsometry_posVec_last :
    splitStepIsometry R p q (posVec R (p + 1) (q + 1) (Fin.last p)) = (0, ![1, 0]) := by
  rw [posVec_def, ← splitStepIndexEquiv_symm_inr_zero, splitStepIsometry_single_inr]
  exact Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp)

/-- Action of `splitStepIsometry` on `negVec R (p + 1) (q + 1) (Fin.castSucc j)`. -/
@[simp]
theorem splitStepIsometry_negVec_castSucc (j : Fin q) :
    splitStepIsometry R p q (negVec R (p + 1) (q + 1) (Fin.castSucc j)) =
      (negVec R p q j, 0) := by
  rw [negVec_def, negVec_def, ← splitStepIndexEquiv_symm_inl_natAdd]
  exact splitStepIsometry_single_inl R p q (Fin.natAdd p j)

/-- Action of `splitStepIsometry` on `negVec R (p + 1) (q + 1) (Fin.last q)`. -/
@[simp]
theorem splitStepIsometry_negVec_last :
    splitStepIsometry R p q (negVec R (p + 1) (q + 1) (Fin.last q)) = (0, ![0, 1]) := by
  rw [negVec_def, ← splitStepIndexEquiv_symm_inr_one, splitStepIsometry_single_inr]
  exact Prod.ext rfl (funext fun i ↦ by fin_cases i <;> simp)

/-- Algebra equivalence `SplitClifford R (p + 1) (q + 1) ≃ₐ[R]
CliffordAlgebra ((splitForm R p q).prod (QuadraticMap.splitHyperbolicForm R))`. -/
def splitStepEquiv :
    SplitClifford R (p + 1) (q + 1) ≃ₐ[R]
      CliffordAlgebra ((splitForm R p q).prod (QuadraticMap.splitHyperbolicForm R)) :=
  CliffordAlgebra.equivOfIsometry (splitStepIsometry R p q)

/-- Defining formula for `splitStepEquiv`. -/
theorem splitStepEquiv_def :
    splitStepEquiv R p q = CliffordAlgebra.equivOfIsometry (splitStepIsometry R p q) := rfl

/-- Application formula for `splitStepEquiv`. -/
theorem splitStepEquiv_apply (x : SplitClifford R (p + 1) (q + 1)) :
    splitStepEquiv R p q x =
      CliffordAlgebra.equivOfIsometry (splitStepIsometry R p q) x := rfl

/-- Action of `splitStepEquiv` on a Clifford generator `ι _ v`. -/
@[simp]
theorem splitStepEquiv_ι (v : Fin ((p + 1) + (q + 1)) → R) :
    splitStepEquiv R p q (CliffordAlgebra.ι (splitForm R (p + 1) (q + 1)) v) =
      CliffordAlgebra.ι ((splitForm R p q).prod (QuadraticMap.splitHyperbolicForm R))
        (splitStepIsometry R p q v) := by
  rw [splitStepEquiv_def, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]; rfl

/-- Action of `splitStepEquiv` on `posGen R (p + 1) (q + 1) (Fin.last p)`. -/
@[simp]
theorem splitStepEquiv_posGen_last :
    splitStepEquiv R p q (posGen R (p + 1) (q + 1) (Fin.last p)) =
      CliffordAlgebra.hyperbolicPosGen (splitForm R p q) := by
  rw [posGen_def, splitStepEquiv_ι, splitStepIsometry_posVec_last,
    CliffordAlgebra.hyperbolicPosGen_def]

/-- Action of `splitStepEquiv` on `negGen R (p + 1) (q + 1) (Fin.last q)`. -/
@[simp]
theorem splitStepEquiv_negGen_last :
    splitStepEquiv R p q (negGen R (p + 1) (q + 1) (Fin.last q)) =
      CliffordAlgebra.hyperbolicNegGen (splitForm R p q) := by
  rw [negGen_def, splitStepEquiv_ι, splitStepIsometry_negVec_last,
    CliffordAlgebra.hyperbolicNegGen_def]

/-- Isometric embedding of `Fin (p + q) → R` into `Fin ((p + 1) + (q + 1)) → R`. -/
def embedSplitIsometry : splitForm R p q →qᵢ splitForm R (p + 1) (q + 1) :=
  (splitStepIsometry R p q).symm.toIsometry.comp
    (.inl (splitForm R p q) (QuadraticMap.splitHyperbolicForm R))

/-- Defining formula for `embedSplitIsometry`. -/
theorem embedSplitIsometry_def :
    embedSplitIsometry R p q =
      (splitStepIsometry R p q).symm.toIsometry.comp
        (.inl (splitForm R p q) (QuadraticMap.splitHyperbolicForm R)) := rfl

/-- Coordinate evaluation of `embedSplitIsometry`. -/
@[simp]
theorem embedSplitIsometry_apply (v : Fin (p + q) → R) (i : Fin ((p + 1) + (q + 1))) :
    embedSplitIsometry R p q v i = Sum.elim v 0 (splitStepIndexEquiv p q i) := rfl

/-- `embedSplitIsometry` maps `posVec R p q j` to `posVec R (p + 1) (q + 1) (Fin.castSucc j)`. -/
@[simp]
theorem embedSplitIsometry_posVec (j : Fin p) :
    embedSplitIsometry R p q (posVec R p q j) =
      posVec R (p + 1) (q + 1) (Fin.castSucc j) := by
  apply (splitStepIsometry R p q).injective
  rw [embedSplitIsometry_def, QuadraticMap.Isometry.comp_apply]
  change splitStepIsometry R p q ((splitStepIsometry R p q).symm (posVec R p q j, 0)) =
    splitStepIsometry R p q (posVec R (p + 1) (q + 1) (Fin.castSucc j))
  rw [(splitStepIsometry R p q).apply_symm_apply, splitStepIsometry_posVec_castSucc]

/-- `embedSplitIsometry` maps `negVec R p q j` to `negVec R (p + 1) (q + 1) (Fin.castSucc j)`. -/
@[simp]
theorem embedSplitIsometry_negVec (j : Fin q) :
    embedSplitIsometry R p q (negVec R p q j) =
      negVec R (p + 1) (q + 1) (Fin.castSucc j) := by
  apply (splitStepIsometry R p q).injective
  rw [embedSplitIsometry_def, QuadraticMap.Isometry.comp_apply]
  change splitStepIsometry R p q ((splitStepIsometry R p q).symm (negVec R p q j, 0)) =
    splitStepIsometry R p q (negVec R (p + 1) (q + 1) (Fin.castSucc j))
  rw [(splitStepIsometry R p q).apply_symm_apply, splitStepIsometry_negVec_castSucc]

/-- Canonical subalgebra embedding `SplitClifford R p q →ₐ[R] SplitClifford R (p + 1) (q + 1)`. -/
def embedSplit : SplitClifford R p q →ₐ[R] SplitClifford R (p + 1) (q + 1) :=
  CliffordAlgebra.map (embedSplitIsometry R p q)

/-- Defining formula for `embedSplit`. -/
theorem embedSplit_def : embedSplit R p q = CliffordAlgebra.map (embedSplitIsometry R p q) := rfl

/-- Application formula for `embedSplit`. -/
theorem embedSplit_apply (a : SplitClifford R p q) :
    embedSplit R p q a = CliffordAlgebra.map (embedSplitIsometry R p q) a := rfl

/-- Action of `embedSplit` on a `1`-vector `ι _ v`. -/
@[simp]
theorem embedSplit_ι (v : Fin (p + q) → R) :
    embedSplit R p q (CliffordAlgebra.ι (splitForm R p q) v) =
      CliffordAlgebra.ι (splitForm R (p + 1) (q + 1)) (embedSplitIsometry R p q v) :=
  CliffordAlgebra.map_apply_ι (embedSplitIsometry R p q) v

/-- `embedSplit` maps `posGen R p q j` to `posGen R (p + 1) (q + 1) (Fin.castSucc j)`. -/
@[simp]
theorem embedSplit_posGen (j : Fin p) :
    embedSplit R p q (posGen R p q j) = posGen R (p + 1) (q + 1) (Fin.castSucc j) := by
  rw [posGen_def, embedSplit_ι, embedSplitIsometry_posVec, posGen_def]

/-- `embedSplit` maps `negGen R p q j` to `negGen R (p + 1) (q + 1) (Fin.castSucc j)`. -/
@[simp]
theorem embedSplit_negGen (j : Fin q) :
    embedSplit R p q (negGen R p q j) = negGen R (p + 1) (q + 1) (Fin.castSucc j) := by
  rw [negGen_def, embedSplit_ι, embedSplitIsometry_negVec, negGen_def]

/-- `splitStepEquiv` identifies `embedSplit R p q a` with `CliffordAlgebra.map (.inl _ _) a`. -/
@[simp]
theorem splitStepEquiv_embedSplit (a : SplitClifford R p q) :
    splitStepEquiv R p q (embedSplit R p q a) =
      CliffordAlgebra.map (.inl (splitForm R p q) (QuadraticMap.splitHyperbolicForm R)) a := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    simp only [embedSplit_ι, splitStepEquiv_ι, CliffordAlgebra.map_apply_ι,
      QuadraticMap.Isometry.inl_apply]
    congr 1; ext i <;> simp [splitStepIsometry_apply]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- Inverse of `splitStepEquiv` maps `CliffordAlgebra.map (.inl _ _) a` to `embedSplit R p q a`. -/
@[simp]
theorem splitStepEquiv_symm_map_inl (a : SplitClifford R p q) :
    (splitStepEquiv R p q).symm
        (CliffordAlgebra.map (.inl (splitForm R p q) (QuadraticMap.splitHyperbolicForm R)) a) =
      embedSplit R p q a :=
  (splitStepEquiv R p q).injective (by simp)

/-- `embedSplit` commutes with `parityAut`. -/
@[simp]
theorem parityAut_embedSplit (a : SplitClifford R p q) :
    parityAut R (p + 1) (q + 1) (embedSplit R p q a) =
      embedSplit R p q (parityAut R p q a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `embedSplit` commutes with `imagFlipAut`. -/
@[simp]
theorem imagFlipAut_embedSplit (a : SplitClifford R p q) :
    imagFlipAut R (p + 1) (q + 1) (embedSplit R p q a) =
      embedSplit R p q (imagFlipAut R p q a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    simp only [embedSplit_ι, imagFlipAut_ι]
    congr 1; ext i
    rcases (splitStepIndexEquiv p q).symm.surjective i with ⟨j | k, h⟩
    · rw [← h]; simp [splitWeight_symm_inl]
    · rw [← h]; fin_cases k <;> simp
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `embedSplit` commutes with `reversalOp`. -/
@[simp]
theorem reversalOp_embedSplit (a : SplitClifford R p q) :
    reversalOp R (p + 1) (q + 1) (embedSplit R p q a) =
      embedSplit R p q (reversalOp R p q a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp
  | mul x y hx hy => simp only [map_mul, reversalOp_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A `1`-vector `ι (splitForm R p q) e` orthogonal to a submodule `W` commutes past any
multivector in the subalgebra generated by `W` up to `parityAut` on the left. -/
theorem vector_mul_mem_adjoin_eq_parityAut
    (e : Fin (p + q) → R) (W : Submodule R (Fin (p + q) → R))
    (hW : ∀ w ∈ W, (splitForm R p q).IsOrtho e w) {a : SplitClifford R p q}
    (ha : a ∈ Algebra.adjoin R (CliffordAlgebra.ι (splitForm R p q) '' (W : Set _))) :
    CliffordAlgebra.ι (splitForm R p q) e * a =
      parityAut R p q a * CliffordAlgebra.ι (splitForm R p q) e := by
  rw [parityAut_apply]
  exact CliffordAlgebra.ι_mul_mem_adjoin_eq_involute_mul hW ha

/-- A `1`-vector `ι (splitForm R p q) e` orthogonal to a submodule `W` commutes past any
multivector in the subalgebra generated by `W` up to `parityAut` on the right. -/
theorem mem_adjoin_mul_vector_eq_mul_parityAut
    (e : Fin (p + q) → R) (W : Submodule R (Fin (p + q) → R))
    (hW : ∀ w ∈ W, (splitForm R p q).IsOrtho e w) {a : SplitClifford R p q}
    (ha : a ∈ Algebra.adjoin R (CliffordAlgebra.ι (splitForm R p q) '' (W : Set _))) :
    a * CliffordAlgebra.ι (splitForm R p q) e =
      CliffordAlgebra.ι (splitForm R p q) e * parityAut R p q a := by
  rw [parityAut_apply]
  exact CliffordAlgebra.mul_ι_mem_adjoin_eq_mul_involute hW ha

/-- The last positive generator `e_p` commutes past `embedSplit R p q a` up to `parityAut`. -/
theorem posGen_last_mul_embed (a : SplitClifford R p q) :
    posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q a =
      embedSplit R p q (parityAut R p q a) * posGen R (p + 1) (q + 1) (Fin.last p) := by
  apply (splitStepEquiv R p q).injective
  simp only [map_mul, splitStepEquiv_posGen_last, splitStepEquiv_embedSplit, parityAut_apply]
  exact CliffordAlgebra.hyperbolicPosGen_mul_map_inl (splitForm R p q) a

/-- The last negative generator `ẽ_q` commutes past `embedSplit R p q a` up to `parityAut`. -/
theorem negGen_last_mul_embed (a : SplitClifford R p q) :
    negGen R (p + 1) (q + 1) (Fin.last q) * embedSplit R p q a =
      embedSplit R p q (parityAut R p q a) * negGen R (p + 1) (q + 1) (Fin.last q) := by
  apply (splitStepEquiv R p q).injective
  simp only [map_mul, splitStepEquiv_negGen_last, splitStepEquiv_embedSplit, parityAut_apply]
  exact CliffordAlgebra.hyperbolicNegGen_mul_map_inl (splitForm R p q) a

/-- `embedSplit R p q a` commutes past `e_p` up to `parityAut`. -/
theorem embed_mul_posGen_last (a : SplitClifford R p q) :
    embedSplit R p q a * posGen R (p + 1) (q + 1) (Fin.last p) =
      posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q (parityAut R p q a) := by
  have h := posGen_last_mul_embed R p q (parityAut R p q a)
  rw [parityAut_parityAut] at h; exact h.symm

/-- `embedSplit R p q a` commutes past `ẽ_q` up to `parityAut`. -/
theorem embed_mul_negGen_last (a : SplitClifford R p q) :
    embedSplit R p q a * negGen R (p + 1) (q + 1) (Fin.last q) =
      negGen R (p + 1) (q + 1) (Fin.last q) * embedSplit R p q (parityAut R p q a) := by
  have h := negGen_last_mul_embed R p q (parityAut R p q a)
  rw [parityAut_parityAut] at h; exact h.symm

end HyperbolicStep

section Projectors

variable (R : Type*) [CommRing R] [Invertible (2 : R)] (p q : ℕ)

/-- Positive minimal-ideal orthogonal projector `P₊ = ⅟2 • (1 + ẽ_q e_p)`. -/
def projPos : SplitClifford R (p + 1) (q + 1) :=
  ⅟(2 : R) • (1 + negGen R (p + 1) (q + 1) (Fin.last q) *
    posGen R (p + 1) (q + 1) (Fin.last p))

/-- Negative minimal-ideal orthogonal projector `P₋ = ⅟2 • (1 - ẽ_q e_p)`. -/
def projNeg : SplitClifford R (p + 1) (q + 1) :=
  ⅟(2 : R) • (1 - negGen R (p + 1) (q + 1) (Fin.last q) *
    posGen R (p + 1) (q + 1) (Fin.last p))

/-- Defining formula for `projPos`. -/
theorem projPos_def :
    projPos R p q = ⅟(2 : R) • (1 + negGen R (p + 1) (q + 1) (Fin.last q) *
      posGen R (p + 1) (q + 1) (Fin.last p)) := rfl

/-- Defining formula for `projNeg`. -/
theorem projNeg_def :
    projNeg R p q = ⅟(2 : R) • (1 - negGen R (p + 1) (q + 1) (Fin.last q) *
      posGen R (p + 1) (q + 1) (Fin.last p)) := rfl

/-- `splitStepEquiv` maps `projPos R p q` to `CliffordAlgebra.hyperbolicProjPos`. -/
@[simp]
theorem splitStepEquiv_projPos :
    splitStepEquiv R p q (projPos R p q) =
      CliffordAlgebra.hyperbolicProjPos (splitForm R p q) := by
  rw [projPos_def, CliffordAlgebra.hyperbolicProjPos_def, map_smul, map_add, map_one, map_mul,
    splitStepEquiv_negGen_last, splitStepEquiv_posGen_last]

/-- `splitStepEquiv` maps `projNeg R p q` to `CliffordAlgebra.hyperbolicProjNeg`. -/
@[simp]
theorem splitStepEquiv_projNeg :
    splitStepEquiv R p q (projNeg R p q) =
      CliffordAlgebra.hyperbolicProjNeg (splitForm R p q) := by
  rw [projNeg_def, CliffordAlgebra.hyperbolicProjNeg_def, map_smul, map_sub, map_one, map_mul,
    splitStepEquiv_negGen_last, splitStepEquiv_posGen_last]

/-- `projPos R p q` is idempotent. -/
@[simp]
theorem projPos_mul_self : projPos R p q * projPos R p q = projPos R p q :=
  (splitStepEquiv R p q).injective (by simp)

/-- `projNeg R p q` is idempotent. -/
@[simp]
theorem projNeg_mul_self : projNeg R p q * projNeg R p q = projNeg R p q :=
  (splitStepEquiv R p q).injective (by simp)

/-- Right-multiplying twice by `projPos R p q` simplifies to multiplying once. -/
@[simp]
theorem mul_projPos_self (x : SplitClifford R (p + 1) (q + 1)) :
    x * projPos R p q * projPos R p q = x * projPos R p q := by rw [mul_assoc, projPos_mul_self]

/-- Right-multiplying twice by `projNeg R p q` simplifies to multiplying once. -/
@[simp]
theorem mul_projNeg_self (x : SplitClifford R (p + 1) (q + 1)) :
    x * projNeg R p q * projNeg R p q = x * projNeg R p q := by rw [mul_assoc, projNeg_mul_self]

/-- `projPos R p q` and `projNeg R p q` are mutually orthogonal. -/
@[simp]
theorem projPos_mul_projNeg : projPos R p q * projNeg R p q = 0 :=
  (splitStepEquiv R p q).injective (by simp)

/-- `projNeg R p q` and `projPos R p q` are mutually orthogonal. -/
@[simp]
theorem projNeg_mul_projPos : projNeg R p q * projPos R p q = 0 :=
  (splitStepEquiv R p q).injective (by simp)

/-- Right-multiplying by `projPos` then `projNeg` yields `0`. -/
@[simp]
theorem mul_projPos_mul_projNeg (x : SplitClifford R (p + 1) (q + 1)) :
    x * projPos R p q * projNeg R p q = 0 := by rw [mul_assoc, projPos_mul_projNeg, mul_zero]

/-- Right-multiplying by `projNeg` then `projPos` yields `0`. -/
@[simp]
theorem mul_projNeg_mul_projPos (x : SplitClifford R (p + 1) (q + 1)) :
    x * projNeg R p q * projPos R p q = 0 := by rw [mul_assoc, projNeg_mul_projPos, mul_zero]

/-- `projPos R p q` and `projNeg R p q` sum to `1`. -/
@[simp]
theorem projPos_add_projNeg : projPos R p q + projNeg R p q = 1 :=
  (splitStepEquiv R p q).injective (by simp)

/-- `projNeg R p q` and `projPos R p q` sum to `1`. -/
@[simp]
theorem projNeg_add_projPos : projNeg R p q + projPos R p q = 1 :=
  (splitStepEquiv R p q).injective (by simp)

/-- `projPos R p q` commutes with `embedSplit R p q a`. -/
theorem projPos_mul_embedSplit (a : SplitClifford R p q) :
    projPos R p q * embedSplit R p q a = embedSplit R p q a * projPos R p q := by
  apply (splitStepEquiv R p q).injective
  simp only [map_mul, splitStepEquiv_projPos, splitStepEquiv_embedSplit]
  exact CliffordAlgebra.hyperbolicProjPos_mul_map_inl (splitForm R p q) a

/-- `projNeg R p q` commutes with `embedSplit R p q a`. -/
theorem projNeg_mul_embedSplit (a : SplitClifford R p q) :
    projNeg R p q * embedSplit R p q a = embedSplit R p q a * projNeg R p q := by
  apply (splitStepEquiv R p q).injective
  simp only [map_mul, splitStepEquiv_projNeg, splitStepEquiv_embedSplit]
  exact CliffordAlgebra.hyperbolicProjNeg_mul_map_inl (splitForm R p q) a

/-- Intertwining `P₊ e_p = e_p P₋`. -/
theorem projPos_mul_posGen_last :
    projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) =
      posGen R (p + 1) (q + 1) (Fin.last p) * projNeg R p q := by
  apply (splitStepEquiv R p q).injective
  simp only [map_mul, splitStepEquiv_projPos, splitStepEquiv_projNeg, splitStepEquiv_posGen_last]
  exact CliffordAlgebra.hyperbolicProjPos_mul_hyperbolicPosGen (splitForm R p q)

/-- Intertwining `P₋ e_p = e_p P₊`. -/
theorem projNeg_mul_posGen_last :
    projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) =
      posGen R (p + 1) (q + 1) (Fin.last p) * projPos R p q := by
  apply (splitStepEquiv R p q).injective
  simp only [map_mul, splitStepEquiv_projNeg, splitStepEquiv_projPos, splitStepEquiv_posGen_last]
  exact CliffordAlgebra.hyperbolicProjNeg_mul_hyperbolicPosGen (splitForm R p q)

/-- Intertwining `e_p P₊ = P₋ e_p`. -/
theorem posGen_last_mul_projPos :
    posGen R (p + 1) (q + 1) (Fin.last p) * projPos R p q =
      projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) :=
  (projNeg_mul_posGen_last R p q).symm

/-- Intertwining `e_p P₋ = P₊ e_p`. -/
theorem posGen_last_mul_projNeg :
    posGen R (p + 1) (q + 1) (Fin.last p) * projNeg R p q =
      projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) :=
  (projPos_mul_posGen_last R p q).symm

/-- Right-absorption `P₊ ẽ_q = P₊ e_p`. -/
@[simp]
theorem projPos_mul_negGen_last :
    projPos R p q * negGen R (p + 1) (q + 1) (Fin.last q) =
      projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) :=
  (splitStepEquiv R p q).injective (by simp)

/-- Right-absorption `P₋ ẽ_q = - P₋ e_p`. -/
@[simp]
theorem projNeg_mul_negGen_last :
    projNeg R p q * negGen R (p + 1) (q + 1) (Fin.last q) =
      -(projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p)) :=
  (splitStepEquiv R p q).injective (by simp)

/-- Left-absorption `ẽ_q P₊ = - e_p P₊`. -/
@[simp]
theorem negGen_last_mul_projPos :
    negGen R (p + 1) (q + 1) (Fin.last q) * projPos R p q =
      -(posGen R (p + 1) (q + 1) (Fin.last p) * projPos R p q) :=
  (splitStepEquiv R p q).injective (by simp)

/-- Left-absorption `ẽ_q P₋ = e_p P₋`. -/
@[simp]
theorem negGen_last_mul_projNeg :
    negGen R (p + 1) (q + 1) (Fin.last q) * projNeg R p q =
      posGen R (p + 1) (q + 1) (Fin.last p) * projNeg R p q :=
  (splitStepEquiv R p q).injective (by simp)

/-- `parityAut` fixes `projPos R p q`. -/
@[simp]
theorem parityAut_projPos :
    parityAut R (p + 1) (q + 1) (projPos R p q) = projPos R p q := by
  rw [projPos_def, map_smul, map_add, map_one, map_mul, parityAut_negGen, parityAut_posGen,
    neg_mul_neg]

/-- `parityAut` fixes `projNeg R p q`. -/
@[simp]
theorem parityAut_projNeg :
    parityAut R (p + 1) (q + 1) (projNeg R p q) = projNeg R p q := by
  rw [projNeg_def, map_smul, map_sub, map_one, map_mul, parityAut_negGen, parityAut_posGen,
    neg_mul_neg]

/-- `imagFlipAut` swaps `projPos R p q` to `projNeg R p q`. -/
@[simp]
theorem imagFlipAut_projPos :
    imagFlipAut R (p + 1) (q + 1) (projPos R p q) = projNeg R p q := by
  rw [projPos_def, projNeg_def, map_smul, map_add, map_one, map_mul, imagFlipAut_negGen,
    imagFlipAut_posGen, neg_mul, ← sub_eq_add_neg]

/-- `imagFlipAut` swaps `projNeg R p q` to `projPos R p q`. -/
@[simp]
theorem imagFlipAut_projNeg :
    imagFlipAut R (p + 1) (q + 1) (projNeg R p q) = projPos R p q := by
  rw [projNeg_def, projPos_def, map_smul, map_sub, map_one, map_mul, imagFlipAut_negGen,
    imagFlipAut_posGen, neg_mul, sub_neg_eq_add]

/-- `reversalOp` swaps `projPos R p q` to `projNeg R p q`. -/
@[simp]
theorem reversalOp_projPos :
    reversalOp R (p + 1) (q + 1) (projPos R p q) = projNeg R p q := by
  rw [projPos_def, projNeg_def, map_smul, map_add, reversalOp_one, reversalOp_mul,
    reversalOp_posGen, reversalOp_negGen, posGen_mul_negGen, ← sub_eq_add_neg]

/-- `reversalOp` swaps `projNeg R p q` to `projPos R p q`. -/
@[simp]
theorem reversalOp_projNeg :
    reversalOp R (p + 1) (q + 1) (projNeg R p q) = projPos R p q := by
  rw [projNeg_def, projPos_def, map_smul, map_sub, reversalOp_one, reversalOp_mul,
    reversalOp_posGen, reversalOp_negGen, posGen_mul_negGen, sub_neg_eq_add]

/-- Explicit `R`-algebra equivalence `SplitClifford R (p + 1) (q + 1) ≃ₐ[R]
Matrix (Fin 2) (Fin 2) (SplitClifford R p q)`. -/
def stepMatrixEquiv :
    SplitClifford R (p + 1) (q + 1) ≃ₐ[R] Matrix (Fin 2) (Fin 2) (SplitClifford R p q) :=
  (splitStepEquiv R p q).trans (CliffordAlgebra.hyperbolicMatrixEquiv (splitForm R p q))

/-- Defining formula for `stepMatrixEquiv`. -/
theorem stepMatrixEquiv_def :
    stepMatrixEquiv R p q =
      (splitStepEquiv R p q).trans (CliffordAlgebra.hyperbolicMatrixEquiv (splitForm R p q)) :=
  rfl

/-- Application formula for `stepMatrixEquiv`. -/
theorem stepMatrixEquiv_apply (x : SplitClifford R (p + 1) (q + 1)) :
    stepMatrixEquiv R p q x =
      CliffordAlgebra.hyperbolicMatrixEquiv (splitForm R p q) (splitStepEquiv R p q x) := rfl

/-- Image of `embedSplit R p q a` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_embedSplit (a : SplitClifford R p q) :
    stepMatrixEquiv R p q (embedSplit R p q a) =
      Matrix.of ![![a, 0], ![0, parityAut R p q a]] := by
  rw [stepMatrixEquiv_apply, splitStepEquiv_embedSplit,
    CliffordAlgebra.hyperbolicMatrixEquiv_map_inl, parityAut_apply]

/-- Image of `posGen R (p + 1) (q + 1) (Fin.last p)` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_posGen_last :
    stepMatrixEquiv R p q (posGen R (p + 1) (q + 1) (Fin.last p)) =
      Matrix.of ![![0, 1], ![1, 0]] := by
  rw [stepMatrixEquiv_apply, splitStepEquiv_posGen_last,
    CliffordAlgebra.hyperbolicMatrixEquiv_posGen]

/-- Image of `negGen R (p + 1) (q + 1) (Fin.last q)` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_negGen_last :
    stepMatrixEquiv R p q (negGen R (p + 1) (q + 1) (Fin.last q)) =
      Matrix.of ![![0, 1], ![-1, 0]] := by
  rw [stepMatrixEquiv_apply, splitStepEquiv_negGen_last,
    CliffordAlgebra.hyperbolicMatrixEquiv_negGen]

/-- Image of `projPos R p q` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_projPos :
    stepMatrixEquiv R p q (projPos R p q) = Matrix.of ![![1, 0], ![0, 0]] := by
  rw [stepMatrixEquiv_apply, splitStepEquiv_projPos, CliffordAlgebra.hyperbolicMatrixEquiv_projPos]

/-- Image of `projNeg R p q` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_projNeg :
    stepMatrixEquiv R p q (projNeg R p q) = Matrix.of ![![0, 0], ![0, 1]] := by
  rw [stepMatrixEquiv_apply, splitStepEquiv_projNeg, CliffordAlgebra.hyperbolicMatrixEquiv_projNeg]

/-- Explicit inverse formula `(stepMatrixEquiv R p q).symm X`. -/
@[simp]
theorem stepMatrixEquiv_symm_apply (X : Matrix (Fin 2) (Fin 2) (SplitClifford R p q)) :
    (stepMatrixEquiv R p q).symm X =
      projPos R p q * embedSplit R p q (X 0 0) +
        projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
          embedSplit R p q (parityAut R p q (X 0 1)) +
        projNeg R p q * embedSplit R p q (parityAut R p q (X 1 1)) +
        projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
          embedSplit R p q (X 1 0) := by
  apply (stepMatrixEquiv R p q).injective
  rw [(stepMatrixEquiv R p q).apply_symm_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

end Projectors

/-! ### 4. Right-spinor, blade-quarter, and left-spinor decompositions -/

section BladeQuarterBase

variable (R : Type*) [CommRing R] (p q : ℕ)

/-- Blade-quarter decomposition `A₀₀ + e_p A₀₁ + ẽ_q A₁₀ + ẽ_q e_p A₁₁` of an element in
`SplitClifford R (p + 1) (q + 1)` into four `SplitClifford R p q` quarters. -/
def bladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    SplitClifford R (p + 1) (q + 1) :=
  embedSplit R p q A00 +
    posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q A01 +
    negGen R (p + 1) (q + 1) (Fin.last q) * embedSplit R p q A10 +
    negGen R (p + 1) (q + 1) (Fin.last q) * posGen R (p + 1) (q + 1) (Fin.last p) *
      embedSplit R p q A11

/-- Defining formula for `bladeQuarter`. -/
theorem bladeQuarter_def (A00 A01 A10 A11 : SplitClifford R p q) :
    bladeQuarter R p q A00 A01 A10 A11 =
      embedSplit R p q A00 +
        posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q A01 +
        negGen R (p + 1) (q + 1) (Fin.last q) * embedSplit R p q A10 +
        negGen R (p + 1) (q + 1) (Fin.last q) * posGen R (p + 1) (q + 1) (Fin.last p) *
          embedSplit R p q A11 := rfl

end BladeQuarterBase

section SpinorDecompositions

variable (R : Type*) [CommRing R] [Invertible (2 : R)] (p q : ℕ)

/-- Right-spinor decomposition `P₊ a₀⁺ + P₊ e_p a₁⁺ + P₋ a₀⁻ + P₋ e_p a₁⁻` of an element
in `SplitClifford R (p + 1) (q + 1)` into four `SplitClifford R p q` components. -/
def rightSpinor (a0p a1p a0m a1m : SplitClifford R p q) :
    SplitClifford R (p + 1) (q + 1) :=
  projPos R p q * embedSplit R p q a0p +
    projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q a1p +
    projNeg R p q * embedSplit R p q a0m +
    projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q a1m

/-- Defining formula for `rightSpinor`. -/
theorem rightSpinor_def (a0p a1p a0m a1m : SplitClifford R p q) :
    rightSpinor R p q a0p a1p a0m a1m =
      projPos R p q * embedSplit R p q a0p +
        projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q a1p +
        projNeg R p q * embedSplit R p q a0m +
        projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) * embedSplit R p q a1m := rfl

/-- Matrix image of `rightSpinor R p q a0p a1p a0m a1m` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_rightSpinor (a0p a1p a0m a1m : SplitClifford R p q) :
    stepMatrixEquiv R p q (rightSpinor R p q a0p a1p a0m a1m) =
      Matrix.of ![![a0p, parityAut R p q a1p], ![a1m, parityAut R p q a0m]] := by
  rw [rightSpinor_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every element of `SplitClifford R (p + 1) (q + 1)` admits a unique right-spinor
decomposition into four components in `SplitClifford R p q`. -/
theorem existsUnique_rightSpinor (x : SplitClifford R (p + 1) (q + 1)) :
    ∃! c : SplitClifford R p q × SplitClifford R p q ×
        SplitClifford R p q × SplitClifford R p q,
      x = rightSpinor R p q c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  let X := stepMatrixEquiv R p q x
  refine ⟨(X 0 0, parityAut R p q (X 0 1), parityAut R p q (X 1 1), X 1 0), ?_, ?_⟩
  · apply (stepMatrixEquiv R p q).injective
    rw [stepMatrixEquiv_rightSpinor, parityAut_parityAut, parityAut_parityAut]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨a0p, a1p, a0m, a1m⟩ rfl
    ext <;> simp [X]

/-- Explicit product formula for two elements in right-spinor form. -/
theorem rightSpinor_mul_rightSpinor
    (a0p a1p a0m a1m b0p b1p b0m b1m : SplitClifford R p q) :
    rightSpinor R p q a0p a1p a0m a1m * rightSpinor R p q b0p b1p b0m b1m =
      rightSpinor R p q
        (a0p * b0p + parityAut R p q a1p * b1m)
        (a1p * b0m + parityAut R p q a0p * b1p)
        (a0m * b0m + parityAut R p q a1m * b1p)
        (a1m * b0p + parityAut R p q a0m * b1m) := by
  apply (stepMatrixEquiv R p q).injective
  rw [map_mul, stepMatrixEquiv_rightSpinor, stepMatrixEquiv_rightSpinor,
    stepMatrixEquiv_rightSpinor]
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_add, map_mul, add_comm]

/-- Positive projection of the product of two elements in right-spinor form. -/
theorem projPos_mul_rightSpinor_mul
    (a0p a1p a0m a1m b0p b1p b0m b1m : SplitClifford R p q) :
    projPos R p q *
        (rightSpinor R p q a0p a1p a0m a1m * rightSpinor R p q b0p b1p b0m b1m) =
      projPos R p q * embedSplit R p q (a0p * b0p + parityAut R p q a1p * b1m) +
        projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
          embedSplit R p q (a1p * b0m + parityAut R p q a0p * b1p) := by
  rw [rightSpinor_mul_rightSpinor, rightSpinor_def, mul_add, mul_add, mul_add,
    ← mul_assoc, projPos_mul_self, ← mul_assoc (projPos R p q), ← mul_assoc (projPos R p q),
    projPos_mul_self, ← mul_assoc, projPos_mul_projNeg, zero_mul, add_zero,
    ← mul_assoc (projPos R p q), ← mul_assoc (projPos R p q), projPos_mul_projNeg, zero_mul,
    zero_mul, add_zero]

/-- Negative projection of the product of two elements in right-spinor form. -/
theorem projNeg_mul_rightSpinor_mul
    (a0p a1p a0m a1m b0p b1p b0m b1m : SplitClifford R p q) :
    projNeg R p q *
        (rightSpinor R p q a0p a1p a0m a1m * rightSpinor R p q b0p b1p b0m b1m) =
      projNeg R p q * embedSplit R p q (a0m * b0m + parityAut R p q a1m * b1p) +
        projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
          embedSplit R p q (a1m * b0p + parityAut R p q a0m * b1m) := by
  rw [rightSpinor_mul_rightSpinor, rightSpinor_def, mul_add, mul_add, mul_add,
    ← mul_assoc, projNeg_mul_projPos, zero_mul,
    ← mul_assoc (projNeg R p q), ← mul_assoc (projNeg R p q), projNeg_mul_projPos, zero_mul,
    zero_mul, zero_add, zero_add,
    ← mul_assoc, projNeg_mul_self, ← mul_assoc (projNeg R p q), ← mul_assoc (projNeg R p q),
    projNeg_mul_self]

/-- Matrix image of `bladeQuarter R p q A00 A01 A10 A11` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_bladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    stepMatrixEquiv R p q (bladeQuarter R p q A00 A01 A10 A11) =
      Matrix.of ![![A00 + A11, parityAut R p q (A01 + A10)],
        ![A01 - A10, parityAut R p q (A00 - A11)]] := by
  rw [bladeQuarter_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_add, map_sub, ← sub_eq_add_neg]

/-- Left-projection of `bladeQuarter R p q A00 A01 A10 A11` by `projPos R p q`. -/
theorem projPos_mul_bladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    projPos R p q * bladeQuarter R p q A00 A01 A10 A11 =
      projPos R p q * embedSplit R p q (A00 + A11) +
        projPos R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
          embedSplit R p q (A01 + A10) := by
  apply (stepMatrixEquiv R p q).injective
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_add]

/-- Left-projection of `bladeQuarter R p q A00 A01 A10 A11` by `projNeg R p q`. -/
theorem projNeg_mul_bladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    projNeg R p q * bladeQuarter R p q A00 A01 A10 A11 =
      projNeg R p q * embedSplit R p q (A00 - A11) +
        projNeg R p q * posGen R (p + 1) (q + 1) (Fin.last p) *
          embedSplit R p q (A01 - A10) := by
  apply (stepMatrixEquiv R p q).injective
  ext i j; fin_cases i <;> fin_cases j <;> simp [map_sub]

/-- Forward butterfly expressing `bladeQuarter R p q A00 A01 A10 A11` in right-spinor form. -/
theorem rightSpinor_of_bladeQuarter (A00 A01 A10 A11 : SplitClifford R p q) :
    bladeQuarter R p q A00 A01 A10 A11 =
      rightSpinor R p q (A00 + A11) (A01 + A10) (A00 - A11) (A01 - A10) :=
  (stepMatrixEquiv R p q).injective (by simp)

private lemma invOf_two_smul_add_sub {A : Type*} [AddCommGroup A] [Module R A] (u v : A) :
    ⅟(2 : R) • ((u + v) + (u - v)) = u := by
  rw [show (u + v) + (u - v) = u + u by abel, ← two_smul R u, smul_smul,
    invOf_mul_self, one_smul]

private lemma invOf_two_smul_sub_sub {A : Type*} [AddCommGroup A] [Module R A] (u v : A) :
    ⅟(2 : R) • ((u + v) - (u - v)) = v := by
  rw [show (u + v) - (u - v) = v + v by abel, ← two_smul R v, smul_smul,
    invOf_mul_self, one_smul]

/-- Inverse butterfly expressing `rightSpinor R p q a0p a1p a0m a1m` in blade-quarter form. -/
theorem bladeQuarter_of_rightSpinor (a0p a1p a0m a1m : SplitClifford R p q) :
    rightSpinor R p q a0p a1p a0m a1m =
      bladeQuarter R p q
        (⅟(2 : R) • (a0p + a0m))
        (⅟(2 : R) • (a1p + a1m))
        (⅟(2 : R) • (a1p - a1m))
        (⅟(2 : R) • (a0p - a0m)) := by
  rw [rightSpinor_of_bladeQuarter, ← smul_add, ← smul_add, ← smul_sub, ← smul_sub,
    invOf_two_smul_add_sub, invOf_two_smul_add_sub,
    invOf_two_smul_sub_sub, invOf_two_smul_sub_sub]

/-- Every element of `SplitClifford R (p + 1) (q + 1)` admits a unique blade-quarter
decomposition into four quarters in `SplitClifford R p q`. -/
theorem existsUnique_bladeQuarter (x : SplitClifford R (p + 1) (q + 1)) :
    ∃! q4 : SplitClifford R p q × SplitClifford R p q ×
        SplitClifford R p q × SplitClifford R p q,
      x = bladeQuarter R p q q4.1 q4.2.1 q4.2.2.1 q4.2.2.2 := by
  obtain ⟨⟨a0p, a1p, a0m, a1m⟩, rfl, huniq⟩ := existsUnique_rightSpinor R p q x
  refine ⟨(⅟(2 : R) • (a0p + a0m), ⅟(2 : R) • (a1p + a1m),
      ⅟(2 : R) • (a1p - a1m), ⅟(2 : R) • (a0p - a0m)),
    bladeQuarter_of_rightSpinor R p q a0p a1p a0m a1m, ?_⟩
  rintro ⟨A00, A01, A10, A11⟩ hA
  rw [rightSpinor_of_bladeQuarter] at hA
  have hcomp := huniq ⟨A00 + A11, A01 + A10, A00 - A11, A01 - A10⟩ hA
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨rfl, rfl, rfl, rfl⟩
  simp

/-- Left-spinor decomposition `b₀⁺ P₊ + b₁⁺ e_p P₊ + b₀⁻ P₋ + b₁⁻ e_p P₋` of an element in
`SplitClifford R (p + 1) (q + 1)` into four `SplitClifford R p q` components. -/
def leftSpinor (b0p b1p b0m b1m : SplitClifford R p q) :
    SplitClifford R (p + 1) (q + 1) :=
  embedSplit R p q b0p * projPos R p q +
    embedSplit R p q b1p * posGen R (p + 1) (q + 1) (Fin.last p) * projPos R p q +
    embedSplit R p q b0m * projNeg R p q +
    embedSplit R p q b1m * posGen R (p + 1) (q + 1) (Fin.last p) * projNeg R p q

/-- Defining formula for `leftSpinor`. -/
theorem leftSpinor_def (b0p b1p b0m b1m : SplitClifford R p q) :
    leftSpinor R p q b0p b1p b0m b1m =
      embedSplit R p q b0p * projPos R p q +
        embedSplit R p q b1p * posGen R (p + 1) (q + 1) (Fin.last p) * projPos R p q +
        embedSplit R p q b0m * projNeg R p q +
        embedSplit R p q b1m * posGen R (p + 1) (q + 1) (Fin.last p) * projNeg R p q := rfl

/-- Right-to-left spinor correspondence expressing `leftSpinor R p q b0p b1p b0m b1m` as
`rightSpinor R p q b0p (parityAut R p q b1m) b0m (parityAut R p q b1p)`. -/
theorem leftSpinor_eq_rightSpinor (b0p b1p b0m b1m : SplitClifford R p q) :
    leftSpinor R p q b0p b1p b0m b1m =
      rightSpinor R p q b0p (parityAut R p q b1m) b0m (parityAut R p q b1p) := by
  apply (stepMatrixEquiv R p q).injective
  rw [leftSpinor_def, stepMatrixEquiv_rightSpinor, parityAut_parityAut]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Left-to-right spinor correspondence expressing `rightSpinor R p q a0p a1p a0m a1m` as
`leftSpinor R p q a0p (parityAut R p q a1m) a0m (parityAut R p q a1p)`. -/
theorem rightSpinor_eq_leftSpinor (a0p a1p a0m a1m : SplitClifford R p q) :
    rightSpinor R p q a0p a1p a0m a1m =
      leftSpinor R p q a0p (parityAut R p q a1m) a0m (parityAut R p q a1p) := by
  rw [leftSpinor_eq_rightSpinor, parityAut_parityAut, parityAut_parityAut]

/-- Matrix image of `leftSpinor R p q b0p b1p b0m b1m` under `stepMatrixEquiv R p q`. -/
@[simp]
theorem stepMatrixEquiv_leftSpinor (b0p b1p b0m b1m : SplitClifford R p q) :
    stepMatrixEquiv R p q (leftSpinor R p q b0p b1p b0m b1m) =
      Matrix.of ![![b0p, b1m], ![parityAut R p q b1p, parityAut R p q b0m]] := by
  rw [leftSpinor_eq_rightSpinor, stepMatrixEquiv_rightSpinor, parityAut_parityAut]

/-- Every element of `SplitClifford R (p + 1) (q + 1)` admits a unique left-spinor
decomposition into four components in `SplitClifford R p q`. -/
theorem existsUnique_leftSpinor (x : SplitClifford R (p + 1) (q + 1)) :
    ∃! c : SplitClifford R p q × SplitClifford R p q ×
        SplitClifford R p q × SplitClifford R p q,
      x = leftSpinor R p q c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  obtain ⟨⟨a0p, a1p, a0m, a1m⟩, rfl, huniq⟩ := existsUnique_rightSpinor R p q x
  refine ⟨(a0p, parityAut R p q a1m, a0m, parityAut R p q a1p),
    rightSpinor_eq_leftSpinor R p q a0p a1p a0m a1m, ?_⟩
  rintro ⟨b0p, b1p, b0m, b1m⟩ hb
  rw [leftSpinor_eq_rightSpinor] at hb
  have hcomp := huniq ⟨b0p, parityAut R p q b1m, b0m, parityAut R p q b1p⟩ hb
  simp only [Prod.mk.injEq] at hcomp
  rcases hcomp with ⟨rfl, h1, rfl, h2⟩
  simp [← h1, ← h2]

end SpinorDecompositions

end

end Papers.arxiv_2410_06103
