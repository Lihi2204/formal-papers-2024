module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Mingxuan Yang, Yangbo Zhou, Chao
   Rong, "Square commutative groups", arXiv:2410.07645, https://arxiv.org/abs/2410.07645.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07645.Defs
public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square Commutativity of Baumslag–Solitar Groups (Section 5, Part 1)

This module formalizes the first part of Section 5 of Wu, Yang, Zhou, and Rong, *Square
commutative groups* (`arXiv:2410.07645`, L414–472):

- **Lemma 5.1 (Infinite order of the base generator)**: for $p, q \in \mathbb{Z}^*$, the matrix
  representation $\phi : \mathrm{BS}(p, q) \to \mathrm{GL}_2(\mathbb{Q})$ sending
  $a \mapsto \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
  $b \mapsto \begin{pmatrix} p/q & 0 \\ 0 & 1 \end{pmatrix}$ shows that `BaumslagSolitar.a q p`
  (and `BaumslagSolitar.a p q`) has infinite order (`¬ IsOfFinOrder` and `orderOf = 0`).
- **Proposition 5.2 (Square commutativity with a Baumslag–Solitar relation)**:
  1. If $G$ is square commutative and $a^p b = b a^q$, then $a^{2(p-q)} = 1$ when $p, q$ are odd,
     and $a^{p-q} = 1$ when $p$ or $q$ is even.
  2. If $G = \langle a, b \rangle$ satisfies $a^p b = b a^p$ for odd $p$, then $G$ is square
     commutative iff $G$ is abelian.
- **Order-12 counterexample (L457–461)**:
  $G_{12} = \langle a, b \mid a^4 = b^3 = e,\, ba = ab^2,\, ba^2 = a^2 b \rangle$ is isomorphic to
  `SplitMetacyclicGroup 3 4 2 _`, has cardinality $12$, satisfies $b a^2 = a^2 b$ and
  $(ab)^2 = (ba)^2$, yet $a b^2 \neq b^2 a$ and is not square commutative; quotienting shows
  $\mathrm{BS}(p, p)$ is not square commutative for any even $p$ (in particular $p = \pm 2$).
- **Proposition 5.3 (Classification of square commutative $\mathrm{BS}(p, q)$)**:
  counterexample $\mathrm{BS}(-1, -1) \simeq* \mathbb{Z} \times \mathbb{Z}$ and sharp classification
  `IsSquareCommutative (BaumslagSolitar q p)` iff
  `(p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1)` for $p, q \in \mathbb{Z}^*$ (and `p = 1 ∧ q = 1` when
  $p, q > 0$).
- **Order-16 counterexample (L468–472)**:
  $G_{16} = \langle a, b \mid a^4 = b^2 = e,\, ba = (ab)^3,\, ba^2 = a^2 b \rangle$ is isomorphic
  to the semidihedral group $SD_{16}$ (`SemidihedralGroup 0`), has cardinality $16$, satisfies
  $b a^2 = a^2 b$ and $a b^2 = b^2 a$, yet $(ab)^2 \neq (ba)^2$ and is not square commutative.

## Source correspondence

- `main.tex`:
  - L416: `baumslagSolitar_swap_rel` (`BaumslagSolitar q p` models $a^p b = b a^q$)
  - Lemma 5.1 (`\label{2.0}`, L418–440): `bsToGL2ℚ`, `not_isOfFinOrder_baumslagSolitar_a_swap`,
    `orderOf_baumslagSolitar_a_swap`, `not_isOfFinOrder_baumslagSolitar_a`,
    `orderOf_baumslagSolitar_a`
  - Proposition 5.2 (`\label{2.1}`, L442–455): `sqComm_rel_zpow_of_odd`, `sqComm_rel_zpow_of_even`,
    `sqComm_rel_zpow_cases`, `isSquareCommutative_iff_isMulCommutative_of_odd_rel`
  - L457–461: `order12Relators`, `Order12Presented`, `Order12Metacyclic`,
    `order12PresentedMulEquiv`, `natCard_order12Presented`,
    `not_isSquareCommutative_order12Presented`, `not_isSquareCommutative_bs_two_two`,
    `not_isSquareCommutative_bs_even_self`
  - Proposition 5.3 (`\label{2.1'}`, L464–466): `bsNegOneNegOneMulEquiv`,
    `isSquareCommutative_bs_neg_one_neg_one`, `isSquareCommutative_bs_swap_iff`,
    `isSquareCommutative_bs_iff`, `isSquareCommutative_bs_swap_iff_of_pos`,
    `isSquareCommutative_bs_iff_of_pos`
  - L468–472: `order16Relators`, `Order16Presented`, `order16PresentedMulEquiv`,
    `natCard_order16Presented`, `not_isSquareCommutative_semidihedral_zero`,
    `not_isSquareCommutative_order16Presented`

## Formalization notes

Proposition 5.3 (`main.tex` L465) states that under $p, q \in \mathbb{Z}^*$
(`main.tex` L416), $BS(p, q)$ is square commutative if and only if $p = q = 1$. This overlooks
$p = q = -1 \in \mathbb{Z}^*$, where $a^{-1} b = b a^{-1}$ implies $ab = ba$, so
`BaumslagSolitar (-1) (-1)` is isomorphic to `Multiplicative ℤ × Multiplicative ℤ` and hence
square commutative (`isSquareCommutative_bs_neg_one_neg_one`). The sharp repaired equivalence for
$p, q \in \mathbb{Z}^*$ is `(p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1)`.
-/

public section

namespace Papers.arxiv_2410_07645

/-! ### Canonical Relation and Matrix Representation (`\label{2.0}`) -/

/-- In `BaumslagSolitar q p`, the generators `a := BaumslagSolitar.a q p` and
`b := BaumslagSolitar.t q p` satisfy $a^p b = b a^q$. -/
theorem baumslagSolitar_swap_rel (p q : ℤ) :
    (BaumslagSolitar.a q p) ^ p * BaumslagSolitar.t q p =
      BaumslagSolitar.t q p * (BaumslagSolitar.a q p) ^ q := by
  have h := BaumslagSolitar.conj_t_a_zpow q p
  calc (BaumslagSolitar.a q p) ^ p * BaumslagSolitar.t q p
      = (BaumslagSolitar.t q p * (BaumslagSolitar.a q p) ^ q *
          (BaumslagSolitar.t q p)⁻¹) * BaumslagSolitar.t q p := by rw [← h]
    _ = BaumslagSolitar.t q p * (BaumslagSolitar.a q p) ^ q := by group

private def upperShearMatrix (r : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then r else if i = j then 1 else 0

private lemma upperShearMatrix_zero : upperShearMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperShearMatrix]

private lemma upperShearMatrix_mul (r s : ℚ) :
    upperShearMatrix r * upperShearMatrix s = upperShearMatrix (r + s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShearMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private def upperShearGL (r : ℚ) : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := upperShearMatrix r
  inv := upperShearMatrix (-r)
  val_inv := by rw [upperShearMatrix_mul, add_neg_cancel, upperShearMatrix_zero]
  inv_val := by rw [upperShearMatrix_mul, neg_add_cancel, upperShearMatrix_zero]

private lemma upperShearGL_zero : upperShearGL 0 = 1 := Units.ext upperShearMatrix_zero

private lemma upperShearGL_mul (r s : ℚ) :
    upperShearGL r * upperShearGL s = upperShearGL (r + s) :=
  Units.ext (upperShearMatrix_mul r s)

private lemma upperShearGL_inv (r : ℚ) : (upperShearGL r)⁻¹ = upperShearGL (-r) :=
  Units.ext rfl

private lemma upperShearGL_one_pow (n : ℕ) : (upperShearGL 1) ^ n = upperShearGL (n : ℚ) := by
  induction n with
  | zero => simp [upperShearGL_zero]
  | succ n ih => rw [pow_succ, ih, upperShearGL_mul, Nat.cast_succ]

private lemma upperShearGL_one_zpow (k : ℤ) : (upperShearGL 1) ^ k = upperShearGL (k : ℚ) := by
  cases k with
  | ofNat n => simp [upperShearGL_one_pow]
  | negSucc n => rw [zpow_negSucc, upperShearGL_one_pow, upperShearGL_inv, Int.cast_negSucc]

private def diagRatioMatrix (r : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then r else if i = 1 ∧ j = 1 then 1 else 0

private lemma diagRatioMatrix_one : diagRatioMatrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagRatioMatrix]

private lemma diagRatioMatrix_mul (r s : ℚ) :
    diagRatioMatrix r * diagRatioMatrix s = diagRatioMatrix (r * s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagRatioMatrix, Matrix.mul_apply]

private def diagRatioGL (r : ℚ) (hr : r ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := diagRatioMatrix r
  inv := diagRatioMatrix r⁻¹
  val_inv := by rw [diagRatioMatrix_mul, mul_inv_cancel₀ hr, diagRatioMatrix_one]
  inv_val := by rw [diagRatioMatrix_mul, inv_mul_cancel₀ hr, diagRatioMatrix_one]

private lemma diagRatioGL_conj_upperShear (r x : ℚ) (hr : r ≠ 0) :
    diagRatioGL r hr * upperShearGL x * (diagRatioGL r hr)⁻¹ = upperShearGL (r * x) := by
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagRatioGL, upperShearGL, diagRatioMatrix, upperShearMatrix, Matrix.mul_apply,
      Fin.sum_univ_two, hr]

/-- The matrix homomorphism $\phi : \mathrm{BS}(p, q) \to \mathrm{GL}_2(\mathbb{Q})$ sending
$a \mapsto \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
$b \mapsto \begin{pmatrix} p/q & 0 \\ 0 & 1 \end{pmatrix}$ for $p, q \in \mathbb{Z}^*$. -/
def bsToGL2ℚ {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    BaumslagSolitar q p →* Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  BaumslagSolitar.lift (upperShearGL 1)
    (diagRatioGL ((p : ℚ) / (q : ℚ))
      (div_ne_zero (Int.cast_ne_zero.mpr hp) (Int.cast_ne_zero.mpr hq)))
    (by
      have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
      have hr : (p : ℚ) / (q : ℚ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hp) hq'
      rw [upperShearGL_one_zpow, upperShearGL_one_zpow,
        diagRatioGL_conj_upperShear ((p : ℚ) / (q : ℚ)) (q : ℚ) hr, div_mul_cancel₀ _ hq'])

/-- Matrix value of `bsToGL2ℚ hp hq (BaumslagSolitar.a q p)`. -/
theorem bsToGL2ℚ_a_val {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (bsToGL2ℚ hp hq (BaumslagSolitar.a q p) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0 := by
  simp [bsToGL2ℚ, upperShearGL, upperShearMatrix]

/-- Matrix value of `bsToGL2ℚ hp hq (BaumslagSolitar.t q p)`. -/
theorem bsToGL2ℚ_t_val {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (bsToGL2ℚ hp hq (BaumslagSolitar.t q p) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (p : ℚ) / (q : ℚ) else if i = 1 ∧ j = 1 then 1 else 0 := by
  simp [bsToGL2ℚ, diagRatioGL, diagRatioMatrix]

/-- Matrix value of `bsToGL2ℚ hp hq ((BaumslagSolitar.a q p) ^ n)` for $n \in \mathbb{N}$. -/
theorem bsToGL2ℚ_a_pow_val {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    (bsToGL2ℚ hp hq ((BaumslagSolitar.a q p) ^ n) : Matrix (Fin 2) (Fin 2) ℚ) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (n : ℚ) else if i = j then 1 else 0 := by
  rw [map_pow, show bsToGL2ℚ hp hq (BaumslagSolitar.a q p) = upperShearGL 1 from
    BaumslagSolitar.lift_a _ _ _, upperShearGL_one_pow]
  rfl

/-- **Lemma 2.0** (`\label{2.0}`): For $p, q \in \mathbb{Z}^*$, the generator `a q p` of
`BaumslagSolitar q p` has infinite order (`¬ IsOfFinOrder`). -/
theorem not_isOfFinOrder_baumslagSolitar_a_swap {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬ IsOfFinOrder (BaumslagSolitar.a q p) := by
  rw [← orderOf_eq_zero_iff, orderOf_eq_zero_iff']
  intro n hn hpow
  have hent := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
    (congrArg (bsToGL2ℚ hp hq) hpow)
  rw [bsToGL2ℚ_a_pow_val hp hq n, map_one, Matrix.GeneralLinearGroup.coe_one] at hent
  simp only [Matrix.of_apply, Matrix.one_apply] at hent
  norm_num at hent
  exact hn.ne' hent

/-- **Lemma 2.0** (`\label{2.0}`): `orderOf (BaumslagSolitar.a q p) = 0` for $p, q \neq 0$. -/
theorem orderOf_baumslagSolitar_a_swap {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    orderOf (BaumslagSolitar.a q p) = 0 :=
  orderOf_eq_zero_iff.mpr (not_isOfFinOrder_baumslagSolitar_a_swap hp hq)

/-- Integer powers of `BaumslagSolitar.a q p` are injective for $p, q \neq 0$. -/
theorem injective_zpow_baumslagSolitar_a_swap {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    Function.Injective (fun k : ℤ ↦ (BaumslagSolitar.a q p) ^ k) :=
  injective_zpow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_baumslagSolitar_a_swap hp hq)

/-- **Lemma 2.0** (`\label{2.0}`): `orderOf (BaumslagSolitar.a p q) = 0` for $p, q \neq 0$. -/
theorem orderOf_baumslagSolitar_a {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    orderOf (BaumslagSolitar.a p q) = 0 := by
  rw [← BaumslagSolitar.swapMulEquiv_a p q]
  exact (orderOf_injective (BaumslagSolitar.swapMulEquiv p q).toMonoidHom
    (BaumslagSolitar.swapMulEquiv p q).injective (BaumslagSolitar.a q p)).trans
    (orderOf_baumslagSolitar_a_swap hp hq)

/-- **Lemma 2.0** (`\label{2.0}`): For $p, q \in \mathbb{Z}^*$, `BaumslagSolitar.a p q` in
`BaumslagSolitar p q` has infinite order. -/
theorem not_isOfFinOrder_baumslagSolitar_a {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬ IsOfFinOrder (BaumslagSolitar.a p q) :=
  orderOf_eq_zero_iff.mp (orderOf_baumslagSolitar_a hp hq)

/-- Integer powers of `BaumslagSolitar.a p q` are injective for $p, q \neq 0$. -/
theorem injective_zpow_baumslagSolitar_a {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    Function.Injective (fun k : ℤ ↦ (BaumslagSolitar.a p q) ^ k) :=
  injective_zpow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_baumslagSolitar_a hp hq)

/-! ### Proposition 2.1 (`\label{2.1}`) -/

private lemma commute_even_zpow_of_sqComm {G : Type*} [Group G] (hG : IsSquareCommutative G)
    (a b : G) {k : ℤ} (hk : Even k) : Commute (a ^ k) b := by
  obtain ⟨r, rfl⟩ := hk
  rw [show r + r = 2 * r by ring, zpow_mul, zpow_ofNat]
  exact Commute.zpow_left (hG.sq_comm_of_sqComm a b).2.1 r

/-- **Proposition 2.1(i)** (`\label{2.1}`, odd case): if $G$ is square commutative,
$a^p b = b a^q$, and $p, q$ are both odd, then $a^{2(p - q)} = 1$. -/
theorem sqComm_rel_zpow_of_odd {G : Type*} [Group G] (a b : G) {p q : ℤ}
    (hG : IsSquareCommutative G) (hrel : a ^ p * b = b * a ^ q) (hpq : Odd p ∧ Odd q) :
    a ^ (2 * (p - q)) = 1 := by
  have hcomm_p : Commute (a ^ (p - 1)) b :=
    commute_even_zpow_of_sqComm hG a b (hpq.1.sub_odd odd_one)
  have hp_split : a ^ p = a * a ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [zpow_add, zpow_one]
  have hab : a * b = b * a ^ (q - p + 1) := by
    have h1 : a * b * a ^ (p - 1) = b * a ^ q := by
      rw [mul_assoc, ← hcomm_p.eq, ← mul_assoc, ← hp_split, hrel]
    calc a * b = (a * b * a ^ (p - 1)) * (a ^ (p - 1))⁻¹ := by group
      _ = b * (a ^ q * a ^ (-(p - 1))) := by rw [h1, zpow_neg, mul_assoc]
      _ = b * a ^ (q - p + 1) := by rw [← zpow_add]; congr 2; ring
  have ha2b : a ^ 2 * b = b * a ^ 2 := (hG.sq_comm_of_sqComm a b).2.1
  have ha2b' : a ^ 2 * b = b * a ^ (2 * (q - p) + 2) := by
    calc a ^ 2 * b = a * (a * b) := by rw [sq, mul_assoc]
      _ = (a * b) * a ^ (q - p + 1) := by conv_lhs => rw [hab, ← mul_assoc]
      _ = b * a ^ (2 * (q - p) + 2) := by rw [hab, mul_assoc, ← zpow_add]; congr 2; ring
  have heq : a ^ (2 * (q - p) + 2) = a ^ (2 : ℤ) := by
    apply mul_left_cancel (a := b); rw [← ha2b', ha2b, zpow_ofNat]
  have hzero : a ^ (2 * (q - p)) = 1 := by
    apply mul_right_cancel (b := a ^ (2 : ℤ)); rw [← zpow_add, one_mul, heq]
  calc a ^ (2 * (p - q)) = (a ^ (2 * (q - p)))⁻¹ := by rw [← zpow_neg]; congr 1; ring
    _ = 1 := by rw [hzero, inv_one]

/-- **Proposition 2.1(i)** (`\label{2.1}`, even case): if $G$ is square commutative,
$a^p b = b a^q$, and at least one of $p, q$ is even, then $a^{p - q} = 1$. -/
theorem sqComm_rel_zpow_of_even {G : Type*} [Group G] (a b : G) {p q : ℤ}
    (hG : IsSquareCommutative G) (hrel : a ^ p * b = b * a ^ q) (hpq : Even p ∨ Even q) :
    a ^ (p - q) = 1 := by
  have hapq : a ^ p = a ^ q := by
    rcases hpq with hp | hq
    · apply mul_left_cancel (a := b)
      rw [← (commute_even_zpow_of_sqComm hG a b hp).eq, hrel]
    · apply mul_right_cancel (b := b)
      rw [hrel, (commute_even_zpow_of_sqComm hG a b hq).eq]
  rw [sub_eq_add_neg, zpow_add, zpow_neg, hapq, mul_inv_cancel]

/-- **Proposition 2.1(i)** (`\label{2.1}`): combined piecewise form for $a^p b = b a^q$ in a
square commutative group. -/
theorem sqComm_rel_zpow_cases {G : Type*} [Group G] (a b : G) {p q : ℤ}
    (hG : IsSquareCommutative G) (hrel : a ^ p * b = b * a ^ q) :
    (Odd p ∧ Odd q → a ^ (2 * (p - q)) = 1) ∧ (Even p ∨ Even q → a ^ (p - q) = 1) :=
  ⟨sqComm_rel_zpow_of_odd a b hG hrel, sqComm_rel_zpow_of_even a b hG hrel⟩

/-- **Proposition 2.1(ii)** (`\label{2.1}`): if $G = \langle a, b \rangle$ satisfies
$a^p b = b a^p$ for odd $p$, then $G$ is square commutative iff $G$ is abelian. -/
theorem isSquareCommutative_iff_isMulCommutative_of_odd_rel {G : Type*} [Group G] (a b : G)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) {p : ℤ} (hrel : a ^ p * b = b * a ^ p)
    (hp : Odd p) :
    IsSquareCommutative G ↔ IsMulCommutative G := by
  constructor
  · intro hG
    have hcomm := commute_even_zpow_of_sqComm hG a b (hp.sub_odd odd_one)
    have hp_split : a ^ p = a * a ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [zpow_add, zpow_one]
    have hab : a * b = b * a := by
      apply mul_right_cancel (b := a ^ (p - 1))
      rw [mul_assoc, ← hcomm.eq, ← mul_assoc, ← hp_split, hrel, hp_split, mul_assoc]
    refine (isMulCommutative_iff_generators_commute ({a, b} : Set G) hgen).mpr ?_
    rintro x (rfl | rfl) y (rfl | rfl)
    · rfl
    · exact hab
    · exact hab.symm
    · rfl
  · intro _; exact isSquareCommutative_of_isMulCommutative

/-! ### Semidirect-Product Lift Helper for Cyclic Factors -/

private lemma mulZMod_hom_ext {n : ℕ} {G : Type*} [Group G]
    {f g : Multiplicative (ZMod n) →* G}
    (h1 : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  apply MonoidHom.ext; intro x
  have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (ZMod.cast x.toAdd : ℤ) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
  rw [hx, map_zpow, map_zpow, h1]

private lemma zmultiplesHom_natCast_eq_zero {n : ℕ} {G : Type*} [Group G]
    (g : G) (hg : g ^ n = 1) :
    zmultiplesHom (Additive G) (Additive.ofMul g) (n : ℤ) = 0 := by
  rw [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, hg]; rfl

private def mulZModHom {n : ℕ} {G : Type*} [Group G] (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul g),
    zmultiplesHom_natCast_eq_zero g hg⟩).toMultiplicativeLeft

private lemma mulZModHom_ofAdd_one {n : ℕ} {G : Type*} [Group G] (g : G) (hg : g ^ n = 1) :
    mulZModHom g hg (Multiplicative.ofAdd 1) = g := by
  have h := congrArg Additive.toMul
    (ZMod.lift_coe n ⟨zmultiplesHom (Additive G) (Additive.ofMul g),
      zmultiplesHom_natCast_eq_zero g hg⟩ 1)
  simpa [mulZModHom] using h

private lemma semidirect_conj_cond {m d : ℕ} [NeZero d] {u : (ZMod m)ˣ} {hu : u ^ d = 1}
    {G : Type*} [Group G] (fL : Multiplicative (ZMod m) →* G)
    (fR : Multiplicative (ZMod d) →* G)
    (h1 : fL (SplitMetacyclicGroup.action m d u hu (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1)) =
        fR (Multiplicative.ofAdd 1) * fL (Multiplicative.ofAdd 1) *
          (fR (Multiplicative.ofAdd 1))⁻¹) :
    ∀ y : Multiplicative (ZMod d),
      fL.comp (SplitMetacyclicGroup.action m d u hu y).toMonoidHom =
        (MulAut.conj (fR y)).toMonoidHom.comp fL := by
  have hstep : ∀ x : Multiplicative (ZMod m),
      fL (SplitMetacyclicGroup.action m d u hu (Multiplicative.ofAdd 1) x) =
        fR (Multiplicative.ofAdd 1) * fL x * (fR (Multiplicative.ofAdd 1))⁻¹ := by
    have heq := mulZMod_hom_ext (f := fL.comp (SplitMetacyclicGroup.action m d u hu
      (Multiplicative.ofAdd 1)).toMonoidHom)
      (g := (MulAut.conj (fR (Multiplicative.ofAdd 1))).toMonoidHom.comp fL) h1
    exact fun x ↦ DFunLike.congr_fun heq x
  intro y
  have hy : y = (Multiplicative.ofAdd (1 : ZMod d)) ^ y.toAdd.val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  apply MonoidHom.ext; intro x
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [hy]
  generalize hn : y.toAdd.val = n; clear hy hn
  induction n generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ', map_mul, map_mul, MulAut.mul_apply, hstep, ih]; group

private lemma splitMetacyclic_eq_s_pow_mul_a_pow {m d : ℕ} [NeZero m] [NeZero d]
    {u : (ZMod m)ˣ} {hu : u ^ d = 1} (g : SplitMetacyclicGroup m d u hu) :
    ∃ i : Fin d, ∃ j : Fin m,
      g = (SplitMetacyclicGroup.s m d u hu) ^ (i : ℕ) *
        (SplitMetacyclicGroup.a m d u hu) ^ (j : ℕ) := by
  let r' := g.right
  let l' := SplitMetacyclicGroup.action m d u hu r'⁻¹ g.left
  refine ⟨⟨r'.toAdd.val, ZMod.val_lt _⟩, ⟨l'.toAdd.val, ZMod.val_lt _⟩, ?_⟩
  have hr : (SplitMetacyclicGroup.s m d u hu) ^ r'.toAdd.val = SemidirectProduct.inr r' := by
    rw [SplitMetacyclicGroup.s_def, ← map_pow]; congr 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hl : (SplitMetacyclicGroup.a m d u hu) ^ l'.toAdd.val = SemidirectProduct.inl l' := by
    rw [SplitMetacyclicGroup.a_def, ← map_pow]; congr 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hr, hl]
  have hconj : SemidirectProduct.inr (φ := SplitMetacyclicGroup.action m d u hu) r' *
      SemidirectProduct.inl l' *
      (SemidirectProduct.inr (φ := SplitMetacyclicGroup.action m d u hu) r')⁻¹ =
      SemidirectProduct.inl g.left := by
    rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut]; congr 1
    change (SplitMetacyclicGroup.action m d u hu r' *
      SplitMetacyclicGroup.action m d u hu r'⁻¹) g.left = g.left
    rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  calc g = SemidirectProduct.inl (φ := SplitMetacyclicGroup.action m d u hu) g.left *
          SemidirectProduct.inr r' := (SemidirectProduct.inl_left_mul_inr_right g).symm
    _ = (SemidirectProduct.inr (φ := SplitMetacyclicGroup.action m d u hu) r' *
          SemidirectProduct.inl l' *
          (SemidirectProduct.inr r')⁻¹) * SemidirectProduct.inr r' := by rw [hconj]
    _ = SemidirectProduct.inr r' * SemidirectProduct.inl l' := by group

/-! ### Order-12 Counterexample (`main.tex` L457–461) -/

/-- Relators $\{a^4, b^3, b a (a b^2)^{-1}, b a^2 (a^2 b)^{-1}\}$ of the order-12 group
$G_{12}$ (`main.tex` L457). -/
def order12Relators : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of 0) ^ 4,
    (FreeGroup.of 1) ^ 3,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 0 * (FreeGroup.of 1) ^ 2)⁻¹,
    FreeGroup.of 1 * (FreeGroup.of 0) ^ 2 * ((FreeGroup.of 0) ^ 2 * FreeGroup.of 1)⁻¹ }

/-- Finitely presented realization $G_{12} = \langle a, b \mid a^4 = b^3 = e,\,
ba = ab^2,\, ba^2 = a^2 b \rangle$. -/
abbrev Order12Presented : Type := PresentedGroup order12Relators

/-- The scaling unit $2 \in (\mathbb{Z}/3\mathbb{Z})^\times$. -/
def order12Unit : (ZMod 3)ˣ where
  val := 2
  inv := 2
  val_inv := by decide
  inv_val := by decide

/-- The scaling unit $2 \in (\mathbb{Z}/3\mathbb{Z})^\times$ satisfies $2^4 = 1$. -/
theorem order12Unit_pow_four : order12Unit ^ 4 = 1 := by
  ext; change ((2 : ZMod 3) ^ 4) = 1; decide

/-- Canonical split metacyclic realization `SplitMetacyclicGroup 3 4 2 _` of order $12$. -/
abbrev Order12Metacyclic : Type :=
  SplitMetacyclicGroup 3 4 order12Unit order12Unit_pow_four

private abbrev s12 : Order12Metacyclic :=
  SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four

private abbrev b12 : Order12Metacyclic :=
  SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four

private lemma order12Metacyclic_a_pow_four : s12 ^ 4 = 1 := by
  dsimp only [s12]
  rw [SplitMetacyclicGroup.s_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero, map_one]

private lemma order12Metacyclic_b_pow_three : b12 ^ 3 = 1 := by
  dsimp only [b12]
  rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero, map_one]

private lemma order12Metacyclic_b_sq_eq_inl :
    b12 ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 3)) := by
  dsimp only [b12]
  rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  have h2 : ((2 : ℕ) : ZMod 3) * 1 = 2 := by decide
  rw [h2]

private lemma order12Metacyclic_a_mul_b : s12 * b12 = b12 ^ 2 * s12 := by
  have hconj := SplitMetacyclicGroup.conj_s_inl 3 4 order12Unit order12Unit_pow_four 1
  rw [← SplitMetacyclicGroup.a_def,
    show ((order12Unit : ZMod 3) * 1) = 2 by decide, ← order12Metacyclic_b_sq_eq_inl] at hconj
  calc s12 * b12 = (s12 * b12 * s12⁻¹) * s12 := by group
    _ = b12 ^ 2 * s12 := by rw [hconj]

/-- Relation $b a = a b^2$ in `Order12Metacyclic`. -/
theorem order12Metacyclic_b_mul_a :
    SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four *
      SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four =
      SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four *
        (SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four) ^ 2 := by
  have hconj : s12 * b12 ^ 2 * s12⁻¹ = b12 := by
    rw [order12Metacyclic_b_sq_eq_inl, SplitMetacyclicGroup.conj_s_inl]
    dsimp only [b12]
    rw [SplitMetacyclicGroup.a_def, show ((order12Unit : ZMod 3) * 2) = 1 by decide]
  calc b12 * s12 = (s12 * b12 ^ 2 * s12⁻¹) * s12 := by rw [hconj]
    _ = s12 * b12 ^ 2 := by group

/-- Relation $b a^2 = a^2 b$ in `Order12Metacyclic`. -/
theorem order12Metacyclic_b_mul_a_sq :
    SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four *
      (SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four) ^ 2 =
      (SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four) ^ 2 *
        SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four := by
  calc b12 * s12 ^ 2 = (b12 * s12) * s12 := by rw [sq, mul_assoc]
    _ = s12 * (b12 ^ 2 * s12) := by rw [order12Metacyclic_b_mul_a, mul_assoc]
    _ = s12 * (s12 * b12) := by rw [order12Metacyclic_a_mul_b]
    _ = s12 ^ 2 * b12 := by rw [sq, mul_assoc]

/-- Relation $(a b)^2 = (b a)^2$ in `Order12Metacyclic`. -/
theorem order12Metacyclic_sq_comm :
    (SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four *
      SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four) ^ 2 =
      (SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four *
        SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four) ^ 2 := by
  have lhs : (s12 * b12) ^ 2 = s12 ^ 2 := by
    calc (s12 * b12) ^ 2 = s12 * (b12 * s12) * b12 := by simp only [sq, mul_assoc]
      _ = s12 * (s12 * b12 ^ 2) * b12 := by rw [order12Metacyclic_b_mul_a]
      _ = s12 ^ 2 * b12 ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = s12 ^ 2 := by rw [order12Metacyclic_b_pow_three, mul_one]
  have rhs : (b12 * s12) ^ 2 = s12 ^ 2 := by
    calc (b12 * s12) ^ 2 = b12 * (s12 * b12) * s12 := by simp only [sq, mul_assoc]
      _ = b12 * (b12 ^ 2 * s12) * s12 := by rw [order12Metacyclic_a_mul_b]
      _ = b12 ^ 3 * s12 ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = s12 ^ 2 := by rw [order12Metacyclic_b_pow_three, one_mul]
  exact lhs.trans rhs.symm

/-- Non-commutativity $a b^2 \neq b^2 a$ in `Order12Metacyclic`. -/
theorem order12Metacyclic_a_mul_b_sq_ne :
    SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four *
      (SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four) ^ 2 ≠
      (SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four) ^ 2 *
        SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four := by
  intro heq
  rw [← order12Metacyclic_b_mul_a, ← order12Metacyclic_a_mul_b] at heq
  have ha_eq : b12 = s12 * b12 * s12⁻¹ := by
    calc b12 = (b12 * s12) * s12⁻¹ := by group
      _ = (s12 * b12) * s12⁻¹ := by rw [heq]
  have hleft := congrArg (fun g : Order12Metacyclic ↦ Multiplicative.toAdd g.left) ha_eq
  dsimp only [b12] at hleft
  rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl] at hleft
  change (1 : ZMod 3) = (order12Unit : ZMod 3) * 1 at hleft
  rw [show (order12Unit : ZMod 3) = 2 from rfl] at hleft
  revert hleft; decide

/-- `Order12Metacyclic` is not square commutative. -/
theorem not_isSquareCommutative_order12Metacyclic : ¬ IsSquareCommutative Order12Metacyclic :=
  fun hG ↦ order12Metacyclic_a_mul_b_sq_ne (hG.sq_comm_of_sqComm s12 b12).2.2.symm

private lemma order12Presented_a_pow_four :
    (PresentedGroup.of 0 : Order12Presented) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := order12Relators) (x := (FreeGroup.of 0) ^ 4)
    (by simp only [order12Relators, Set.mem_insert_iff, Set.mem_singleton_iff, true_or])
  rw [map_pow] at h; exact h

private lemma order12Presented_b_pow_three :
    (PresentedGroup.of 1 : Order12Presented) ^ 3 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := order12Relators) (x := (FreeGroup.of 1) ^ 3)
    (by simp only [order12Relators, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
  rw [map_pow] at h; exact h

private lemma order12Presented_b_mul_a :
    (PresentedGroup.of 1 : Order12Presented) * PresentedGroup.of 0 =
      PresentedGroup.of 0 * (PresentedGroup.of 1) ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := order12Relators)
    (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 0 * (FreeGroup.of 1) ^ 2)⁻¹)
    (by simp only [order12Relators, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
  rw [map_mul, map_mul, map_inv, map_mul, map_pow] at h
  exact eq_of_mul_inv_eq_one h

private lemma order12Presented_b_mul_a_sq :
    (PresentedGroup.of 1 : Order12Presented) * (PresentedGroup.of 0) ^ 2 =
      (PresentedGroup.of 0) ^ 2 * PresentedGroup.of 1 := by
  have h := PresentedGroup.one_of_mem (rels := order12Relators)
    (x := FreeGroup.of 1 * (FreeGroup.of 0) ^ 2 * ((FreeGroup.of 0) ^ 2 * FreeGroup.of 1)⁻¹)
    (by simp only [order12Relators, Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
  rw [map_mul, map_mul, map_inv, map_mul, map_pow] at h
  exact eq_of_mul_inv_eq_one h

private def order12ToMeta : Order12Presented →* Order12Metacyclic :=
  PresentedGroup.toGroup (f := ![s12, b12]) fun r hr ↦ by
    simp only [order12Relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact order12Metacyclic_a_pow_four
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact order12Metacyclic_b_pow_three
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      change b12 * s12 * (s12 * b12 ^ 2)⁻¹ = 1
      rw [order12Metacyclic_b_mul_a, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      change b12 * s12 ^ 2 * (s12 ^ 2 * b12)⁻¹ = 1
      rw [order12Metacyclic_b_mul_a_sq, mul_inv_cancel]

private lemma order12ToMeta_of_zero : order12ToMeta (PresentedGroup.of 0) = s12 :=
  PresentedGroup.toGroup.of _ (x := 0)

private lemma order12ToMeta_of_one : order12ToMeta (PresentedGroup.of 1) = b12 :=
  PresentedGroup.toGroup.of _ (x := 1)

private def metaToOrder12 : Order12Metacyclic →* Order12Presented :=
  let fL := mulZModHom (PresentedGroup.of 1 : Order12Presented) order12Presented_b_pow_three
  let fR := mulZModHom (PresentedGroup.of 0 : Order12Presented) order12Presented_a_pow_four
  SemidirectProduct.lift fL fR (semidirect_conj_cond fL fR (by
    rw [SplitMetacyclicGroup.action_ofAdd_one]
    have h2 : (order12Unit : ZMod 3) * 1 = (1 : ZMod 3) + 1 := by
      rw [show (order12Unit : ZMod 3) = 2 from rfl]; decide
    rw [h2, ofAdd_add, map_mul, mulZModHom_ofAdd_one, mulZModHom_ofAdd_one]
    have hbab : (PresentedGroup.of 1 : Order12Presented) *
        PresentedGroup.of 0 * PresentedGroup.of 1 = PresentedGroup.of 0 := by
      rw [order12Presented_b_mul_a, mul_assoc, ← pow_succ, order12Presented_b_pow_three, mul_one]
    have hmul : (PresentedGroup.of 0 : Order12Presented) * PresentedGroup.of 1 =
        (PresentedGroup.of 1) ^ 2 * PresentedGroup.of 0 := by
      calc (PresentedGroup.of 0 : Order12Presented) * PresentedGroup.of 1
          = (PresentedGroup.of 1) ^ 3 * (PresentedGroup.of 0 * PresentedGroup.of 1) := by
            rw [order12Presented_b_pow_three, one_mul]
        _ = (PresentedGroup.of 1) ^ 2 *
              (PresentedGroup.of 1 * PresentedGroup.of 0 * PresentedGroup.of 1) := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = (PresentedGroup.of 1) ^ 2 * PresentedGroup.of 0 := by rw [hbab]
    calc (PresentedGroup.of 1 : Order12Presented) * PresentedGroup.of 1
        = (PresentedGroup.of 1) ^ 2 := (sq _).symm
      _ = ((PresentedGroup.of 1) ^ 2 * PresentedGroup.of 0) * (PresentedGroup.of 0)⁻¹ := by group
      _ = PresentedGroup.of 0 * PresentedGroup.of 1 * (PresentedGroup.of 0)⁻¹ := by rw [← hmul]))

private lemma metaToOrder12_inl_one :
    metaToOrder12 (SemidirectProduct.inl (Multiplicative.ofAdd 1)) = PresentedGroup.of 1 := by
  dsimp only [metaToOrder12]; rw [SemidirectProduct.lift_inl, mulZModHom_ofAdd_one]

private lemma metaToOrder12_inr_one :
    metaToOrder12 (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = PresentedGroup.of 0 := by
  dsimp only [metaToOrder12]; rw [SemidirectProduct.lift_inr, mulZModHom_ofAdd_one]

/-- Canonical isomorphism `Order12Presented ≃* Order12Metacyclic` identifying
$\langle a, b \mid a^4 = b^3 = e,\, ba = ab^2,\, ba^2 = a^2 b \rangle$ with
`SplitMetacyclicGroup 3 4 2 _`. -/
def order12PresentedMulEquiv : Order12Presented ≃* Order12Metacyclic :=
  MonoidHom.toMulEquiv order12ToMeta metaToOrder12
    (by
      apply PresentedGroup.ext; intro i; fin_cases i
      · change metaToOrder12 (order12ToMeta (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [order12ToMeta_of_zero]; dsimp only [s12]
        rw [SplitMetacyclicGroup.s_def, metaToOrder12_inr_one]
      · change metaToOrder12 (order12ToMeta (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [order12ToMeta_of_one]; dsimp only [b12]
        rw [SplitMetacyclicGroup.a_def, metaToOrder12_inl_one])
    (by
      apply SemidirectProduct.hom_ext
      · apply mulZMod_hom_ext
        change order12ToMeta (metaToOrder12 (SemidirectProduct.inl (Multiplicative.ofAdd 1))) =
          SemidirectProduct.inl (Multiplicative.ofAdd 1)
        rw [metaToOrder12_inl_one, order12ToMeta_of_one]; dsimp only [b12]
        rw [SplitMetacyclicGroup.a_def]
      · apply mulZMod_hom_ext
        change order12ToMeta (metaToOrder12 (SemidirectProduct.inr (Multiplicative.ofAdd 1))) =
          SemidirectProduct.inr (Multiplicative.ofAdd 1)
        rw [metaToOrder12_inr_one, order12ToMeta_of_zero]; dsimp only [s12]
        rw [SplitMetacyclicGroup.s_def])

@[simp] theorem order12PresentedMulEquiv_of_zero :
    order12PresentedMulEquiv (PresentedGroup.of 0) =
      SplitMetacyclicGroup.s 3 4 order12Unit order12Unit_pow_four := order12ToMeta_of_zero

@[simp] theorem order12PresentedMulEquiv_of_one :
    order12PresentedMulEquiv (PresentedGroup.of 1) =
      SplitMetacyclicGroup.a 3 4 order12Unit order12Unit_pow_four := order12ToMeta_of_one

/-- `Nat.card Order12Metacyclic = 12`. -/
theorem natCard_order12Metacyclic : Nat.card Order12Metacyclic = 12 := by
  rw [SplitMetacyclicGroup.nat_card]

/-- `Nat.card Order12Presented = 12`. -/
theorem natCard_order12Presented : Nat.card Order12Presented = 12 := by
  rw [Nat.card_congr order12PresentedMulEquiv.toEquiv, natCard_order12Metacyclic]

/-- Product-set decomposition $G_{12} = \{e, a, a^2, a^3\} \cdot \{e, b, b^2\}$ (`main.tex`
L458–460). -/
theorem order12Presented_eq_set_mul (g : Order12Presented) :
    ∃ i : Fin 4, ∃ j : Fin 3,
      g = (PresentedGroup.of 0) ^ (i : ℕ) * (PresentedGroup.of 1) ^ (j : ℕ) := by
  obtain ⟨i, j, hij⟩ := splitMetacyclic_eq_s_pow_mul_a_pow (order12PresentedMulEquiv g)
  refine ⟨i, j, ?_⟩
  apply order12PresentedMulEquiv.injective
  rw [map_mul, map_pow, map_pow, order12PresentedMulEquiv_of_zero,
    order12PresentedMulEquiv_of_one]
  exact hij

/-- `Order12Presented` satisfies $(ab)^2 = (ba)^2$, $ba^2 = a^2 b$, yet $ab^2 \neq b^2 a$. -/
theorem order12Presented_witness_properties :
    ((PresentedGroup.of 0 : Order12Presented) * PresentedGroup.of 1) ^ 2 =
        (PresentedGroup.of 1 * PresentedGroup.of 0) ^ 2 ∧
      (PresentedGroup.of 1 : Order12Presented) * (PresentedGroup.of 0) ^ 2 =
        (PresentedGroup.of 0) ^ 2 * PresentedGroup.of 1 ∧
      (PresentedGroup.of 0 : Order12Presented) * (PresentedGroup.of 1) ^ 2 ≠
        (PresentedGroup.of 1) ^ 2 * PresentedGroup.of 0 := by
  refine ⟨?_, order12Presented_b_mul_a_sq, ?_⟩
  · apply order12PresentedMulEquiv.injective
    rw [map_pow, map_pow, map_mul, map_mul, order12PresentedMulEquiv_of_zero,
      order12PresentedMulEquiv_of_one]
    exact order12Metacyclic_sq_comm
  · intro h
    have h' := congrArg order12PresentedMulEquiv h
    rw [map_mul, map_mul, map_pow, order12PresentedMulEquiv_of_zero,
      order12PresentedMulEquiv_of_one] at h'
    exact order12Metacyclic_a_mul_b_sq_ne h'

/-- `Order12Presented` is not square commutative. -/
theorem not_isSquareCommutative_order12Presented : ¬ IsSquareCommutative Order12Presented := by
  rw [isSquareCommutative_congr order12PresentedMulEquiv]
  exact not_isSquareCommutative_order12Metacyclic

/-- Quotient homomorphism `BaumslagSolitar p p →* Order12Metacyclic` for any even
$p \in \mathbb{Z}$, realizing `Order12Metacyclic` as a homomorphic image of
`BaumslagSolitar 2 2`. -/
def bsEvenToOrder12 (p : ℤ) (hp : Even p) : BaumslagSolitar p p →* Order12Metacyclic :=
  BaumslagSolitar.lift s12 b12 (by
    obtain ⟨k, rfl⟩ := hp
    have hcomm : Commute (s12 ^ (k + k)) b12 := by
      rw [show k + k = 2 * k by ring, zpow_mul, zpow_ofNat]
      exact Commute.zpow_left order12Metacyclic_b_mul_a_sq.symm k
    rw [← hcomm.eq, mul_inv_cancel_right])

private lemma bsEvenToOrder12_a (p : ℤ) (hp : Even p) :
    bsEvenToOrder12 p hp (BaumslagSolitar.a p p) = s12 := BaumslagSolitar.lift_a _ _ _

private lemma bsEvenToOrder12_t (p : ℤ) (hp : Even p) :
    bsEvenToOrder12 p hp (BaumslagSolitar.t p p) = b12 := BaumslagSolitar.lift_t _ _ _

/-- `bsEvenToOrder12 p hp` is surjective for every even $p \in \mathbb{Z}$. -/
theorem bsEvenToOrder12_surjective (p : ℤ) (hp : Even p) :
    Function.Surjective (bsEvenToOrder12 p hp) := by
  intro g
  obtain ⟨i, j, rfl⟩ := splitMetacyclic_eq_s_pow_mul_a_pow g
  refine ⟨(BaumslagSolitar.a p p) ^ (i : ℕ) * (BaumslagSolitar.t p p) ^ (j : ℕ), ?_⟩
  rw [map_mul, map_pow, map_pow, bsEvenToOrder12_a, bsEvenToOrder12_t]

/-- `BaumslagSolitar p p` is not square commutative for any even $p \in \mathbb{Z}$. -/
theorem not_isSquareCommutative_bs_even_self {p : ℤ} (hp : Even p) :
    ¬ IsSquareCommutative (BaumslagSolitar p p) := fun hBS ↦
  not_isSquareCommutative_order12Metacyclic
    (hBS.of_surjective (bsEvenToOrder12 p hp) (bsEvenToOrder12_surjective p hp))

/-- `BaumslagSolitar 2 2` is not square commutative. -/
theorem not_isSquareCommutative_bs_two_two : ¬ IsSquareCommutative (BaumslagSolitar 2 2) :=
  not_isSquareCommutative_bs_even_self ⟨1, rfl⟩

/-- `BaumslagSolitar (-2) (-2)` is not square commutative. -/
theorem not_isSquareCommutative_bs_neg_two_neg_two :
    ¬ IsSquareCommutative (BaumslagSolitar (-2) (-2)) :=
  not_isSquareCommutative_bs_even_self ⟨-1, rfl⟩

/-! ### Proposition 2.1' (`\label{2.1'}`), Counterexample, and Sharp Classification -/

/-- Isomorphism `BaumslagSolitar (-1) (-1) ≃* Multiplicative ℤ × Multiplicative ℤ` showing
that $BS(-1, -1)$ is abelian (`main.tex` L465 counterexample witness). -/
def bsNegOneNegOneMulEquiv :
    BaumslagSolitar (-1) (-1) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (BaumslagSolitar.negMulEquiv 1 1).trans BaumslagSolitar.oneOneMulEquiv

/-- `BaumslagSolitar 1 1` is square commutative. -/
theorem isSquareCommutative_bs_one_one : IsSquareCommutative (BaumslagSolitar 1 1) :=
  (isSquareCommutative_congr BaumslagSolitar.oneOneMulEquiv).mpr
    isSquareCommutative_of_isMulCommutative

/-- Counterexample to the literal Proposition 2.1' (`\label{2.1'}`, `main.tex` L465): for
$p = q = -1 \in \mathbb{Z}^*$, `BaumslagSolitar (-1) (-1)` is square commutative. -/
theorem isSquareCommutative_bs_neg_one_neg_one :
    IsSquareCommutative (BaumslagSolitar (-1) (-1)) :=
  (isSquareCommutative_congr bsNegOneNegOneMulEquiv).mpr
    isSquareCommutative_of_isMulCommutative

/-- Literal Proposition 2.1' (`\label{2.1'}`, `main.tex` L465) fails over
$p, q \in \mathbb{Z}^*$ because $p = q = -1$ is square commutative. -/
theorem not_prop2_1'_unrepaired :
    ¬ (∀ p q : ℤ, p ≠ 0 → q ≠ 0 →
      (IsSquareCommutative (BaumslagSolitar q p) ↔ p = 1 ∧ q = 1)) := by
  intro h
  have h1 := (h (-1) (-1) (by decide) (by decide)).mp isSquareCommutative_bs_neg_one_neg_one
  omega

/-- For $p, q \in \mathbb{Z}^*$ with $p \neq q$, `BaumslagSolitar q p` is not square
commutative. -/
theorem not_isSquareCommutative_bs_swap_of_ne {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hne : p ≠ q) : ¬ IsSquareCommutative (BaumslagSolitar q p) := by
  intro hBS
  have hinj := injective_zpow_baumslagSolitar_a_swap hp hq
  rcases Int.even_or_odd p with hpE | hpO <;> rcases Int.even_or_odd q with hqE | hqO
  · have hz := sqComm_rel_zpow_of_even (BaumslagSolitar.a q p) (BaumslagSolitar.t q p)
      hBS (baumslagSolitar_swap_rel p q) (Or.inl hpE)
    exact hne (sub_eq_zero.mp (hinj (by simpa only [zpow_zero] using hz)))
  · have hz := sqComm_rel_zpow_of_even (BaumslagSolitar.a q p) (BaumslagSolitar.t q p)
      hBS (baumslagSolitar_swap_rel p q) (Or.inl hpE)
    exact hne (sub_eq_zero.mp (hinj (by simpa only [zpow_zero] using hz)))
  · have hz := sqComm_rel_zpow_of_even (BaumslagSolitar.a q p) (BaumslagSolitar.t q p)
      hBS (baumslagSolitar_swap_rel p q) (Or.inr hqE)
    exact hne (sub_eq_zero.mp (hinj (by simpa only [zpow_zero] using hz)))
  · have hz := sqComm_rel_zpow_of_odd (BaumslagSolitar.a q p) (BaumslagSolitar.t q p)
      hBS (baumslagSolitar_swap_rel p q) ⟨hpO, hqO⟩
    have hz' : (BaumslagSolitar.a q p) ^ (2 * (p - q)) = (BaumslagSolitar.a q p) ^ (0 : ℤ) := by
      simpa only [zpow_zero] using hz
    have hmul := hinj hz'
    omega

/-- Quotient homomorphism `BaumslagSolitar p p →* DihedralGroup p.natAbs` sending
`a ↦ r 1` and `t ↦ sr 0`. -/
def bsSelfToDihedral (p : ℤ) : BaumslagSolitar p p →* DihedralGroup p.natAbs :=
  BaumslagSolitar.lift (DihedralGroup.r 1) (DihedralGroup.sr 0) (by
    have hrp : (DihedralGroup.r (1 : ZMod p.natAbs)) ^ p = 1 := by
      rw [DihedralGroup.r_one_zpow]
      have hdvd : (p.natAbs : ℤ) ∣ p := Int.natAbs_dvd.mpr dvd_rfl
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd p p.natAbs).mpr hdvd, DihedralGroup.r_zero]
    rw [hrp, mul_one, mul_inv_cancel])

private lemma bsSelfToDihedral_a (p : ℤ) :
    bsSelfToDihedral p (BaumslagSolitar.a p p) = DihedralGroup.r 1 :=
  BaumslagSolitar.lift_a _ _ _

private lemma bsSelfToDihedral_t (p : ℤ) :
    bsSelfToDihedral p (BaumslagSolitar.t p p) = DihedralGroup.sr 0 :=
  BaumslagSolitar.lift_t _ _ _

/-- `bsSelfToDihedral p` is surjective for every $p \in \mathbb{Z}$. -/
theorem bsSelfToDihedral_surjective (p : ℤ) : Function.Surjective (bsSelfToDihedral p) := by
  intro g
  cases g with
  | r i =>
    refine ⟨(BaumslagSolitar.a p p) ^ (ZMod.cast i : ℤ), ?_⟩
    rw [map_zpow, bsSelfToDihedral_a, DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast]
  | sr i =>
    refine ⟨BaumslagSolitar.t p p * (BaumslagSolitar.a p p) ^ (ZMod.cast i : ℤ), ?_⟩
    rw [map_mul, map_zpow, bsSelfToDihedral_t, bsSelfToDihedral_a, DihedralGroup.r_one_zpow,
      ZMod.intCast_zmod_cast, DihedralGroup.sr_mul_r, zero_add]

/-- When `p.natAbs ≠ 1` and `p.natAbs ≠ 2`, `BaumslagSolitar p p` is not abelian. -/
theorem not_isMulCommutative_bs_self {p : ℤ} (h1 : p.natAbs ≠ 1) (h2 : p.natAbs ≠ 2) :
    ¬ IsMulCommutative (BaumslagSolitar p p) := by
  intro hcomm
  have hd : IsMulCommutative (DihedralGroup p.natAbs) :=
    ⟨⟨fun x y ↦ by
      obtain ⟨x', rfl⟩ := bsSelfToDihedral_surjective p x
      obtain ⟨y', rfl⟩ := bsSelfToDihedral_surjective p y
      rw [← map_mul, ← map_mul, hcomm.1.comm]⟩⟩
  exact DihedralGroup.not_commutative h1 h2 hd

/-- **Proposition 2.1' (repaired sharp classification)** (`\label{2.1'}`): for
$p, q \in \mathbb{Z}^*$, `BaumslagSolitar q p` is square commutative iff
$(p, q) = (1, 1)$ or $(p, q) = (-1, -1)$. -/
theorem isSquareCommutative_bs_swap_iff {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsSquareCommutative (BaumslagSolitar q p) ↔
      (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  constructor
  · intro hBS
    by_cases hne : p ≠ q
    · exact False.elim (not_isSquareCommutative_bs_swap_of_ne hp hq hne hBS)
    · have hpq : p = q := not_ne_iff.mp hne
      subst hpq
      rcases Int.even_or_odd p with hpE | hpO
      · exact False.elim (not_isSquareCommutative_bs_even_self hpE hBS)
      · by_cases h1 : p = 1
        · subst h1; exact Or.inl ⟨rfl, rfl⟩
        · by_cases hm1 : p = -1
          · subst hm1; exact Or.inr ⟨rfl, rfl⟩
          · obtain ⟨k, rfl⟩ := hpO
            have hcomm : IsMulCommutative (BaumslagSolitar (2 * k + 1) (2 * k + 1)) :=
              (isSquareCommutative_iff_isMulCommutative_of_odd_rel
                (BaumslagSolitar.a (2 * k + 1) (2 * k + 1))
                (BaumslagSolitar.t (2 * k + 1) (2 * k + 1))
                (BaumslagSolitar.closure_a_t _ _)
                (baumslagSolitar_swap_rel _ _) ⟨k, by ring⟩).mp hBS
            exact False.elim (not_isMulCommutative_bs_self (by omega) (by omega) hcomm)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact isSquareCommutative_bs_one_one
    · exact isSquareCommutative_bs_neg_one_neg_one

/-- **Proposition 2.1' (repaired sharp classification)** (`\label{2.1'}`), original parameter
orientation `BaumslagSolitar p q`: square commutative iff `(p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1)`
for $p, q \in \mathbb{Z}^*$. -/
theorem isSquareCommutative_bs_iff {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsSquareCommutative (BaumslagSolitar p q) ↔
      (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  rw [← isSquareCommutative_congr (BaumslagSolitar.swapMulEquiv p q)]
  exact isSquareCommutative_bs_swap_iff hp hq

/-- Positive-parameter specialization of Proposition 2.1' (`\label{2.1'}`): for $p, q > 0$,
`BaumslagSolitar q p` is square commutative iff $p = 1 \wedge q = 1$. -/
theorem isSquareCommutative_bs_swap_iff_of_pos {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    IsSquareCommutative (BaumslagSolitar q p) ↔ p = 1 ∧ q = 1 := by
  rw [isSquareCommutative_bs_swap_iff hp.ne' hq.ne']; omega

/-- Positive-parameter specialization of Proposition 2.1' (`\label{2.1'}`) for
`BaumslagSolitar p q`. -/
theorem isSquareCommutative_bs_iff_of_pos {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    IsSquareCommutative (BaumslagSolitar p q) ↔ p = 1 ∧ q = 1 := by
  rw [isSquareCommutative_bs_iff hp.ne' hq.ne']; omega

/-! ### Order-16 Counterexample (`main.tex` L468–472, `SemidihedralGroup 0`) -/

/-- Relators $\{a^4, b^2, ba((ab)^3)^{-1}, ba^2(a^2 b)^{-1}\}$ of the order-16 group
$G_{16}$ (`main.tex` L468). -/
def order16Relators : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of 0) ^ 4,
    (FreeGroup.of 1) ^ 2,
    FreeGroup.of 1 * FreeGroup.of 0 * ((FreeGroup.of 0 * FreeGroup.of 1) ^ 3)⁻¹,
    FreeGroup.of 1 * (FreeGroup.of 0) ^ 2 * ((FreeGroup.of 0) ^ 2 * FreeGroup.of 1)⁻¹ }

/-- Finitely presented realization $G_{16} = \langle a, b \mid a^4 = b^2 = e,\,
ba = (ab)^3,\, ba^2 = a^2 b \rangle$. -/
abbrev Order16Presented : Type := PresentedGroup order16Relators

private abbrev x16 : SemidihedralGroup 0 :=
  SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
    (SemidihedralGroup.scaleUnit_sq 0)

private abbrev s16 : SemidihedralGroup 0 :=
  SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
    (SemidihedralGroup.scaleUnit_sq 0)

private lemma semi0_s_sq : s16 ^ 2 = 1 := by
  dsimp only [s16]
  rw [SplitMetacyclicGroup.s_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, ofAdd_zero, map_one]

private lemma semi0_x_pow_eight : x16 ^ 8 = 1 := by
  dsimp only [x16]
  rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  change SemidirectProduct.inl (Multiplicative.ofAdd (((2 ^ 3 : ℕ) : ZMod (2 ^ 3)) * 1)) = 1
  rw [ZMod.natCast_self, zero_mul, ofAdd_zero, map_one]

private lemma semi0_x_pow_three_eq_inl :
    x16 ^ 3 = SemidirectProduct.inl (Multiplicative.ofAdd (3 : ZMod (2 ^ 3))) := by
  dsimp only [x16]
  rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    show ((3 : ℕ) : ZMod (2 ^ 3)) * 1 = 3 by decide]

private lemma semi0_x_pow_four_eq_inl :
    x16 ^ 4 = SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod (2 ^ 3))) := by
  dsimp only [x16]
  rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    show ((4 : ℕ) : ZMod (2 ^ 3)) * 1 = 4 by decide]

private lemma semi0_s_conj_x : s16 * x16 * s16⁻¹ = x16 ^ 3 := by
  rw [semi0_x_pow_three_eq_inl]
  dsimp only [x16]
  rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl]
  have hv : ((SemidihedralGroup.scaleUnit 0 : (ZMod (2 ^ 3))ˣ) : ZMod (2 ^ 3)) * 1 = 3 := by
    rw [SemidihedralGroup.val_scaleUnit]; decide
  rw [hv]

private lemma semi0_s_conj_x_pow_four : s16 * x16 ^ 4 * s16⁻¹ = x16 ^ 4 := by
  rw [semi0_x_pow_four_eq_inl, SplitMetacyclicGroup.conj_s_inl]
  have hv : ((SemidihedralGroup.scaleUnit 0 : (ZMod (2 ^ 3))ˣ) : ZMod (2 ^ 3)) * 4 = 4 := by
    rw [SemidihedralGroup.val_scaleUnit]; decide
  rw [hv]

private lemma semi0_a_mul_b : (x16 * s16) * s16 = x16 := by
  rw [mul_assoc, ← sq, semi0_s_sq, mul_one]

/-- Relation $b a = (a b)^3$ in `SemidihedralGroup 0` under $a \mapsto x s$, $b \mapsto s$. -/
theorem semi0_b_mul_a :
    SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0) *
      (SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0) *
      SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0)) =
      ((SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0) *
        SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0)) *
      SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0)) ^ 3 := by
  change s16 * (x16 * s16) = ((x16 * s16) * s16) ^ 3
  rw [semi0_a_mul_b]
  calc s16 * (x16 * s16) = (s16 * x16 * s16⁻¹) * s16 ^ 2 := by rw [sq]; group
    _ = x16 ^ 3 := by rw [semi0_s_conj_x, semi0_s_sq, mul_one]

private lemma semi0_a_sq : (x16 * s16) ^ 2 = x16 ^ 4 := by
  calc (x16 * s16) ^ 2 = x16 * (s16 * (x16 * s16)) := by rw [sq, mul_assoc]
    _ = x16 ^ 4 := by rw [semi0_b_mul_a, semi0_a_mul_b, ← pow_succ']

private lemma semi0_a_pow_four : (x16 * s16) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, semi0_a_sq, ← pow_mul]; exact semi0_x_pow_eight

/-- Relation $b a^2 = a^2 b$ in `SemidihedralGroup 0` under $a \mapsto x s$, $b \mapsto s$. -/
theorem semi0_b_mul_a_sq :
    SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0) *
      (SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0) *
        SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0)) ^ 2 =
      (SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0) *
        SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0)) ^ 2 *
      SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0) := by
  change s16 * (x16 * s16) ^ 2 = (x16 * s16) ^ 2 * s16
  rw [semi0_a_sq]
  calc s16 * x16 ^ 4 = (s16 * x16 ^ 4 * s16⁻¹) * s16 := by group
    _ = x16 ^ 4 * s16 := by rw [semi0_s_conj_x_pow_four]

/-- Non-equality $(ab)^2 \neq (ba)^2$ in `SemidihedralGroup 0` for $a = x s$, $b = s$. -/
theorem semi0_sq_mul_ne :
    ((SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0) *
        SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0)) *
      SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0)) ^ 2 ≠
      (SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0) *
        (SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
            (SemidihedralGroup.scaleUnit_sq 0) *
          SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
            (SemidihedralGroup.scaleUnit_sq 0))) ^ 2 := by
  change ((x16 * s16) * s16) ^ 2 ≠ (s16 * (x16 * s16)) ^ 2
  rw [semi0_a_mul_b, semi0_b_mul_a, semi0_a_mul_b, ← pow_mul]
  intro heq
  have hleft := congrArg (fun g : SemidihedralGroup 0 ↦ Multiplicative.toAdd g.left) heq
  have hpow : ∀ n : ℕ, Multiplicative.toAdd (x16 ^ n).left = (n : ZMod (2 ^ 3)) * 1 := by
    intro n
    dsimp only [x16]
    rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]; rfl
  rw [hpow 2, hpow (3 * 2)] at hleft
  revert hleft; decide

/-- `SemidihedralGroup 0` ($SD_{16}$) is not square commutative. -/
theorem not_isSquareCommutative_semidihedral_zero :
    ¬ IsSquareCommutative (SemidihedralGroup 0) :=
  fun hG ↦ semi0_sq_mul_ne (hG.sq_mul_eq _ _)

private lemma order16Presented_a_pow_four :
    (PresentedGroup.of 0 : Order16Presented) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := order16Relators) (x := (FreeGroup.of 0) ^ 4)
    (by simp only [order16Relators, Set.mem_insert_iff, Set.mem_singleton_iff, true_or])
  rw [map_pow] at h; exact h

private lemma order16Presented_b_sq :
    (PresentedGroup.of 1 : Order16Presented) ^ 2 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := order16Relators) (x := (FreeGroup.of 1) ^ 2)
    (by simp only [order16Relators, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
  rw [map_pow] at h; exact h

private lemma order16Presented_b_mul_a :
    (PresentedGroup.of 1 : Order16Presented) * PresentedGroup.of 0 =
      (PresentedGroup.of 0 * PresentedGroup.of 1) ^ 3 := by
  have h := PresentedGroup.one_of_mem (rels := order16Relators)
    (x := FreeGroup.of 1 * FreeGroup.of 0 * ((FreeGroup.of 0 * FreeGroup.of 1) ^ 3)⁻¹)
    (by simp only [order16Relators, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])
  rw [map_mul, map_mul, map_inv, map_pow, map_mul] at h
  exact eq_of_mul_inv_eq_one h

private lemma order16Presented_b_mul_a_sq :
    (PresentedGroup.of 1 : Order16Presented) * (PresentedGroup.of 0) ^ 2 =
      (PresentedGroup.of 0) ^ 2 * PresentedGroup.of 1 := by
  have h := PresentedGroup.one_of_mem (rels := order16Relators)
    (x := FreeGroup.of 1 * (FreeGroup.of 0) ^ 2 * ((FreeGroup.of 0) ^ 2 * FreeGroup.of 1)⁻¹)
    (by simp only [order16Relators, Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
  rw [map_mul, map_mul, map_inv, map_mul, map_pow] at h
  exact eq_of_mul_inv_eq_one h

private lemma order16Presented_ab_pow_four :
    ((PresentedGroup.of 0 : Order16Presented) * PresentedGroup.of 1) ^ 4 =
      (PresentedGroup.of 0) ^ 2 := by
  calc ((PresentedGroup.of 0 : Order16Presented) * PresentedGroup.of 1) ^ 4
      = (PresentedGroup.of 0 * PresentedGroup.of 1) ^ 3 *
          (PresentedGroup.of 0 * PresentedGroup.of 1) := by rw [pow_succ]
    _ = (PresentedGroup.of 1 * (PresentedGroup.of 0) ^ 2) * PresentedGroup.of 1 := by
        rw [← order16Presented_b_mul_a, sq]; group
    _ = (PresentedGroup.of 0) ^ 2 * (PresentedGroup.of 1) ^ 2 := by
        rw [order16Presented_b_mul_a_sq, mul_assoc, ← sq]
    _ = (PresentedGroup.of 0) ^ 2 := by rw [order16Presented_b_sq, mul_one]

private lemma order16Presented_ab_pow_eight :
    ((PresentedGroup.of 0 : Order16Presented) * PresentedGroup.of 1) ^ (2 ^ 3) = 1 := by
  rw [show (2 ^ 3 : ℕ) = 4 * 2 by rfl, pow_mul, order16Presented_ab_pow_four, ← pow_mul,
    show 2 * 2 = 4 by rfl]
  exact order16Presented_a_pow_four

private def order16ToSemi : Order16Presented →* SemidihedralGroup 0 :=
  PresentedGroup.toGroup (f := ![x16 * s16, s16]) fun r hr ↦ by
    simp only [order16Relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact semi0_a_pow_four
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact semi0_s_sq
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      change (s16 * (x16 * s16)) * (((x16 * s16) * s16) ^ 3)⁻¹ = 1
      rw [semi0_b_mul_a, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      change (s16 * (x16 * s16) ^ 2) * ((x16 * s16) ^ 2 * s16)⁻¹ = 1
      rw [semi0_b_mul_a_sq, mul_inv_cancel]

private lemma order16ToSemi_of_zero : order16ToSemi (PresentedGroup.of 0) = x16 * s16 :=
  PresentedGroup.toGroup.of _ (x := 0)

private lemma order16ToSemi_of_one : order16ToSemi (PresentedGroup.of 1) = s16 :=
  PresentedGroup.toGroup.of _ (x := 1)

private def semiToOrder16 : SemidihedralGroup 0 →* Order16Presented :=
  let fL := mulZModHom
    ((PresentedGroup.of 0 : Order16Presented) * PresentedGroup.of 1)
    order16Presented_ab_pow_eight
  let fR := mulZModHom (PresentedGroup.of 1 : Order16Presented) order16Presented_b_sq
  SemidirectProduct.lift fL fR (semidirect_conj_cond fL fR (by
    rw [SplitMetacyclicGroup.action_ofAdd_one]
    have h3 : ((SemidihedralGroup.scaleUnit 0 : (ZMod (2 ^ 3))ˣ) : ZMod (2 ^ 3)) * 1 =
        (1 : ZMod (2 ^ 3)) + 1 + 1 := by
      rw [SemidihedralGroup.val_scaleUnit]; decide
    rw [h3, ofAdd_add, ofAdd_add, map_mul, map_mul, mulZModHom_ofAdd_one,
      mulZModHom_ofAdd_one]
    have hbinv : (PresentedGroup.of 1 : Order16Presented)⁻¹ = PresentedGroup.of 1 :=
      inv_eq_of_mul_eq_one_right (by rw [← sq]; exact order16Presented_b_sq)
    calc ((PresentedGroup.of 0 : Order16Presented) * PresentedGroup.of 1) *
          (PresentedGroup.of 0 * PresentedGroup.of 1) *
          (PresentedGroup.of 0 * PresentedGroup.of 1)
        = (PresentedGroup.of 0 * PresentedGroup.of 1) ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]
      _ = PresentedGroup.of 1 * PresentedGroup.of 0 := order16Presented_b_mul_a.symm
      _ = PresentedGroup.of 1 * (PresentedGroup.of 0 * PresentedGroup.of 1) *
            (PresentedGroup.of 1)⁻¹ := by
          rw [hbinv, mul_assoc, mul_assoc, ← sq (PresentedGroup.of 1), order16Presented_b_sq,
            mul_one]))

private lemma semiToOrder16_inl_one :
    semiToOrder16 (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      (PresentedGroup.of 0 : Order16Presented) * PresentedGroup.of 1 := by
  dsimp only [semiToOrder16]; rw [SemidirectProduct.lift_inl, mulZModHom_ofAdd_one]

private lemma semiToOrder16_inr_one :
    semiToOrder16 (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      (PresentedGroup.of 1 : Order16Presented) := by
  dsimp only [semiToOrder16]; rw [SemidirectProduct.lift_inr, mulZModHom_ofAdd_one]

/-- Canonical isomorphism `Order16Presented ≃* SemidihedralGroup 0` identifying
$\langle a, b \mid a^4 = b^2 = e,\, ba = (ab)^3,\, ba^2 = a^2 b \rangle$ with $SD_{16}$
(`a ↦ SplitMetacyclicGroup.a * SplitMetacyclicGroup.s`, `b ↦ SplitMetacyclicGroup.s`). -/
def order16PresentedMulEquiv : Order16Presented ≃* SemidihedralGroup 0 :=
  MonoidHom.toMulEquiv order16ToSemi semiToOrder16
    (by
      apply PresentedGroup.ext; intro i; fin_cases i
      · change semiToOrder16 (order16ToSemi (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [order16ToSemi_of_zero, map_mul]
        dsimp only [x16, s16]
        rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.s_def, semiToOrder16_inl_one,
          semiToOrder16_inr_one, mul_assoc, ← sq, order16Presented_b_sq, mul_one]
      · change semiToOrder16 (order16ToSemi (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [order16ToSemi_of_one]; dsimp only [s16]
        rw [SplitMetacyclicGroup.s_def, semiToOrder16_inr_one])
    (by
      apply SemidirectProduct.hom_ext
      · apply mulZMod_hom_ext
        change order16ToSemi (semiToOrder16 (SemidirectProduct.inl (Multiplicative.ofAdd 1))) =
          SemidirectProduct.inl (Multiplicative.ofAdd 1)
        rw [semiToOrder16_inl_one, map_mul, order16ToSemi_of_zero, order16ToSemi_of_one,
          semi0_a_mul_b]; dsimp only [x16]
        rw [SplitMetacyclicGroup.a_def]
      · apply mulZMod_hom_ext
        change order16ToSemi (semiToOrder16 (SemidirectProduct.inr (Multiplicative.ofAdd 1))) =
          SemidirectProduct.inr (Multiplicative.ofAdd 1)
        rw [semiToOrder16_inr_one, order16ToSemi_of_one]; dsimp only [s16]
        rw [SplitMetacyclicGroup.s_def])

@[simp] theorem order16PresentedMulEquiv_of_zero :
    order16PresentedMulEquiv (PresentedGroup.of 0) =
      SplitMetacyclicGroup.a (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0) *
        SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
          (SemidihedralGroup.scaleUnit_sq 0) :=
  order16ToSemi_of_zero

@[simp] theorem order16PresentedMulEquiv_of_one :
    order16PresentedMulEquiv (PresentedGroup.of 1) =
      SplitMetacyclicGroup.s (2 ^ 3) 2 (SemidihedralGroup.scaleUnit 0)
        (SemidihedralGroup.scaleUnit_sq 0) :=
  order16ToSemi_of_one

private lemma natCard_semidihedral_zero : Nat.card (SemidihedralGroup 0) = 16 := by
  rw [SemidihedralGroup.nat_card]; norm_num

/-- `Nat.card Order16Presented = 16`. -/
theorem natCard_order16Presented : Nat.card Order16Presented = 16 := by
  rw [Nat.card_congr order16PresentedMulEquiv.toEquiv, natCard_semidihedral_zero]

/-- Product-set decomposition $G_{16} = \{e, a, a^2, a^3\} \cdot \{e, ba\} \cdot \{e, b\}$
(`main.tex` L469–472). -/
theorem order16Presented_eq_set_mul (g : Order16Presented) :
    ∃ i : Fin 4, ∃ j k : Fin 2,
      g = (PresentedGroup.of 0) ^ (i : ℕ) *
        (PresentedGroup.of 1 * PresentedGroup.of 0) ^ (j : ℕ) *
        (PresentedGroup.of 1) ^ (k : ℕ) := by
  let a : Order16Presented := PresentedGroup.of 0
  let b : Order16Presented := PresentedGroup.of 1
  have hb2 : b ^ 2 = 1 := order16Presented_b_sq
  have hba : b * a = (a * b) ^ 3 := order16Presented_b_mul_a
  have hab4 : (a * b) ^ 4 = a ^ 2 := order16Presented_ab_pow_four
  have hred : ∀ r : Fin 8, ∃ i : Fin 4, ∃ j k : Fin 2,
      (a * b) ^ (r : ℕ) = a ^ (i : ℕ) * (b * a) ^ (j : ℕ) * b ^ (k : ℕ) := by
    intro r
    fin_cases r
    · exact ⟨0, 0, 0, by simp⟩
    · exact ⟨1, 0, 1, by simp⟩
    · exact ⟨1, 1, 1, by simp [sq, mul_assoc]⟩
    · exact ⟨0, 1, 0, by simp [hba]⟩
    · exact ⟨2, 0, 0, by simp [hab4]⟩
    · refine ⟨3, 0, 1, ?_⟩
      change (a * b) ^ 5 = a ^ 3 * (b * a) ^ 0 * b ^ 1
      rw [pow_zero, mul_one, pow_one, show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, hab4,
        show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, mul_assoc]
    · refine ⟨3, 1, 1, ?_⟩
      change (a * b) ^ 6 = a ^ 3 * (b * a) ^ 1 * b ^ 1
      calc (a * b) ^ 6 = (a * b) ^ 4 * ((a * b) * (a * b)) := by
            rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, sq]
        _ = a ^ 2 * (a * (b * a) * b) := by rw [hab4]; simp only [mul_assoc]
        _ = a ^ 3 * (b * a) ^ 1 * b ^ 1 := by
            rw [pow_one, pow_one, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one]
            simp only [mul_assoc]
    · refine ⟨2, 1, 0, ?_⟩
      change (a * b) ^ 7 = a ^ 2 * (b * a) ^ 1 * b ^ 0
      rw [pow_zero, mul_one, pow_one, hba, show (7 : ℕ) = 4 + 3 by rfl, pow_add, hab4]
  let h := order16PresentedMulEquiv g
  let r : Fin 8 := ⟨h.left.toAdd.val, ZMod.val_lt _⟩
  let c : Fin 2 := ⟨h.right.toAdd.val, ZMod.val_lt _⟩
  have hdecomp : h = x16 ^ (r : ℕ) * s16 ^ (c : ℕ) := by
    have hl : x16 ^ (r : ℕ) = SemidirectProduct.inl h.left := by
      dsimp only [x16]
      rw [SplitMetacyclicGroup.a_def, ← map_pow]; congr 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]; exact ZMod.natCast_zmod_val h.left.toAdd
    have hr : s16 ^ (c : ℕ) = SemidirectProduct.inr h.right := by
      dsimp only [s16]
      rw [SplitMetacyclicGroup.s_def, ← map_pow]; congr 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]; exact ZMod.natCast_zmod_val h.right.toAdd
    rw [hl, hr]; exact (SemidirectProduct.inl_left_mul_inr_right h).symm
  have hg : g = (a * b) ^ (r : ℕ) * b ^ (c : ℕ) := by
    apply order16PresentedMulEquiv.injective
    rw [map_mul, map_pow, map_pow, map_mul, order16PresentedMulEquiv_of_zero,
      order16PresentedMulEquiv_of_one, semi0_a_mul_b]
    exact hdecomp
  obtain ⟨i, j, k, hrc⟩ := hred r
  rw [hg, hrc]
  generalize hc0 : c = c0
  fin_cases c0
  · exact ⟨i, j, k, by simp [a, b]⟩
  · generalize hk0 : k = k0
    fin_cases k0
    · exact ⟨i, j, 1, by simp [a, b, mul_assoc]⟩
    · refine ⟨i, j, 0, ?_⟩
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one, pow_one, mul_assoc]
      rw [← sq, hb2, mul_one]

/-- `Order16Presented` satisfies $b a^2 = a^2 b$ and $a b^2 = b^2 a$, yet
$(ab)^2 \neq (ba)^2$. -/
theorem order16Presented_witness_properties :
    (PresentedGroup.of 1 : Order16Presented) * (PresentedGroup.of 0) ^ 2 =
        (PresentedGroup.of 0) ^ 2 * PresentedGroup.of 1 ∧
      (PresentedGroup.of 0 : Order16Presented) * (PresentedGroup.of 1) ^ 2 =
        (PresentedGroup.of 1) ^ 2 * PresentedGroup.of 0 ∧
      ((PresentedGroup.of 0 : Order16Presented) * PresentedGroup.of 1) ^ 2 ≠
        (PresentedGroup.of 1 * PresentedGroup.of 0) ^ 2 := by
  refine ⟨order16Presented_b_mul_a_sq, by rw [order16Presented_b_sq, mul_one, one_mul], ?_⟩
  intro h
  have h' := congrArg order16PresentedMulEquiv h
  rw [map_pow, map_pow, map_mul, map_mul, order16PresentedMulEquiv_of_zero,
    order16PresentedMulEquiv_of_one] at h'
  exact semi0_sq_mul_ne h'

/-- `Order16Presented` is not square commutative. -/
theorem not_isSquareCommutative_order16Presented : ¬ IsSquareCommutative Order16Presented := by
  rw [isSquareCommutative_congr order16PresentedMulEquiv]
  exact not_isSquareCommutative_semidihedral_zero

end Papers.arxiv_2410_07645
