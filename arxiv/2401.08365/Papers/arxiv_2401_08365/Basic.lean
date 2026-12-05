module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.Data.Int.Interval

/-!
# Signed Domains, Hyperoctahedral Odd Bijections, and Alphabet Orders

This module establishes the foundational carriers and alphabet relations for the formalization of
Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of Stirling numbers of type $B$*
(`arXiv:2401.08365`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_08365.pmSet`, `Papers.arxiv_2401_08365.pmNeg`,
  `Papers.arxiv_2401_08365.posMemPmSet`, `Papers.arxiv_2401_08365.negMemPmSet`,
  `Papers.arxiv_2401_08365.pmAbsFin`, `Papers.arxiv_2401_08365.pmEquivFinProdBool`:
  the signed finite set $[\pm n] = \{\pm 1, \dots, \pm n\} \subset \mathbb{Z}$, its fixed-point-free
  negation involution, absolute-index projection to `Fin n`, and bijection with `Fin n × Bool`.
- `Papers.arxiv_2401_08365.IsOddPmPerm`, `Papers.arxiv_2401_08365.oddPmPermSubgroup`,
  `Papers.arxiv_2401_08365.signedPermToPmPerm`,
  `Papers.arxiv_2401_08365.signedPermMulEquivOddPmPerm`,
  `Papers.arxiv_2401_08365.examCyclesPerm`: odd permutations $\pi(-i) = -\pi(i)$ of $[\pm n]$ and
  their canonical group isomorphism with `SignedPerm n`, together with the five-element window
  example $[-3, 2, -1, 5, -4]$.
- `Papers.arxiv_2401_08365.absZeroLE`, `Papers.arxiv_2401_08365.absZeroLT`,
  `Papers.arxiv_2401_08365.pairLexLE`, `Papers.arxiv_2401_08365.pairLexLT`,
  `Papers.arxiv_2401_08365.absLexLE`, `Papers.arxiv_2401_08365.absLexLT`:
  the linear order $0 \prec -1 \prec 1 \prec -2 \prec 2 \prec \cdots$ on $\mathbb{Z}$, the
  lexicographic order $\preceq_{\mathrm{lex}}$ on $\mathbb{N} \times \mathbb{N}$, and the
  absolute-lexicographic relation $\preceq_{\mathrm{abslex}}$ on $\mathbb{Z} \times \mathbb{Z}$.

## Source correspondence

- `main.tex`, lines 209–210: $[\pm n]$.
- `main.tex`, lines 256–269 (Section 2.3 Definition and
  `\label{exam cycles}`): signed permutations as odd bijections of $[\pm n]$ and window notation.
- `main.tex`, lines 338–340, lines 515–518, and
  lines 699–705: alphabet orders $\preceq$, $\preceq_{\mathrm{lex}}$, and
  $\preceq_{\mathrm{abslex}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### The signed set $[\pm n] = \{\pm 1, \dots, \pm n\}$ -/

/-- The signed finite domain $[\pm n] = \{\pm 1, \dots, \pm n\} \subset \mathbb{Z}$, defined as
`[-n, n] \ {0}`. -/
def pmSet (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0

theorem pmSet_def (n : ℕ) : pmSet n = (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 := by rfl

theorem mem_pmSet_iff_bounds {n : ℕ} {x : ℤ} :
    x ∈ pmSet n ↔ x ≠ 0 ∧ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  simp [pmSet]

@[simp]
theorem mem_pmSet {n : ℕ} {x : ℤ} :
    x ∈ pmSet n ↔ x ≠ 0 ∧ x.natAbs ≤ n := by
  rw [mem_pmSet_iff_bounds]
  omega

@[simp]
theorem pmSet_zero : pmSet 0 = ∅ := by
  ext x
  simp [mem_pmSet]

theorem neg_mem_pmSet {n : ℕ} {x : ℤ} : -x ∈ pmSet n ↔ x ∈ pmSet n := by
  rw [mem_pmSet, mem_pmSet, Int.natAbs_neg, neg_ne_zero]

theorem pos_succ_mem_pmSet {n : ℕ} (i : Fin n) : ((i.val : ℤ) + 1) ∈ pmSet n := by
  rw [mem_pmSet]
  omega

theorem neg_succ_mem_pmSet {n : ℕ} (i : Fin n) : -((i.val : ℤ) + 1) ∈ pmSet n := by
  rw [neg_mem_pmSet]
  exact pos_succ_mem_pmSet i

/-- The positive element $+(i + 1) \in [\pm n]$ associated with `i : Fin n`. -/
def posMemPmSet {n : ℕ} (i : Fin n) : pmSet n :=
  ⟨(i.val : ℤ) + 1, pos_succ_mem_pmSet i⟩

@[simp]
theorem val_posMemPmSet {n : ℕ} (i : Fin n) : (posMemPmSet i).1 = (i.val : ℤ) + 1 := by rfl

/-- The negative element $-(i + 1) \in [\pm n]$ associated with `i : Fin n`. -/
def negMemPmSet {n : ℕ} (i : Fin n) : pmSet n :=
  ⟨-((i.val : ℤ) + 1), neg_succ_mem_pmSet i⟩

@[simp]
theorem val_negMemPmSet {n : ℕ} (i : Fin n) : (negMemPmSet i).1 = -((i.val : ℤ) + 1) := by rfl

/-- Negation involution $x \mapsto -x$ on $[\pm n]$. -/
def pmNeg {n : ℕ} (x : pmSet n) : pmSet n :=
  ⟨-x.1, neg_mem_pmSet.mpr x.2⟩

theorem pmNeg_def {n : ℕ} (x : pmSet n) : pmNeg x = ⟨-x.1, neg_mem_pmSet.mpr x.2⟩ := by rfl

@[simp]
theorem val_pmNeg {n : ℕ} (x : pmSet n) : (pmNeg x).1 = -x.1 := by rfl

@[simp]
theorem pmNeg_pmNeg {n : ℕ} (x : pmSet n) : pmNeg (pmNeg x) = x := by
  ext
  simp

theorem pmNeg_involutive (n : ℕ) : Function.Involutive (@pmNeg n) :=
  pmNeg_pmNeg

theorem pmNeg_ne_self {n : ℕ} (x : pmSet n) : pmNeg x ≠ x := by
  intro h
  have hval : -x.1 = x.1 := by simpa [val_pmNeg] using congrArg Subtype.val h
  have hx0 : x.1 ≠ 0 := (mem_pmSet.mp x.2).1
  omega

@[simp]
theorem pmNeg_posMemPmSet {n : ℕ} (i : Fin n) : pmNeg (posMemPmSet i) = negMemPmSet i := by
  ext
  simp

@[simp]
theorem pmNeg_negMemPmSet {n : ℕ} (i : Fin n) : pmNeg (negMemPmSet i) = posMemPmSet i := by
  ext
  simp

/-- Zero-based absolute index `|x| - 1 : Fin n` of an element $x \in [\pm n]$. -/
def pmAbsFin {n : ℕ} (x : pmSet n) : Fin n :=
  ⟨x.1.natAbs - 1, by
    have hx := mem_pmSet.mp x.2
    omega⟩

theorem pmAbsFin_def {n : ℕ} (x : pmSet n) :
    pmAbsFin x = ⟨x.1.natAbs - 1, by have hx := mem_pmSet.mp x.2; omega⟩ := by rfl

@[simp]
theorem val_pmAbsFin {n : ℕ} (x : pmSet n) : (pmAbsFin x).val = x.1.natAbs - 1 := by rfl

theorem val_pmAbsFin_add_one {n : ℕ} (x : pmSet n) : (pmAbsFin x).val + 1 = x.1.natAbs := by
  have hx := mem_pmSet.mp x.2
  rw [val_pmAbsFin]
  omega

@[simp]
theorem pmAbsFin_pmNeg {n : ℕ} (x : pmSet n) : pmAbsFin (pmNeg x) = pmAbsFin x := by
  ext
  simp

@[simp]
theorem pmAbsFin_posMemPmSet {n : ℕ} (i : Fin n) : pmAbsFin (posMemPmSet i) = i := by
  ext
  rw [val_pmAbsFin, val_posMemPmSet]
  omega

@[simp]
theorem pmAbsFin_negMemPmSet {n : ℕ} (i : Fin n) : pmAbsFin (negMemPmSet i) = i := by
  rw [← pmNeg_posMemPmSet, pmAbsFin_pmNeg, pmAbsFin_posMemPmSet]

/-- Equivalence between $[\pm n]$ and `Fin n × Bool`, recording `(|x| - 1, decide (x < 0))`. -/
def pmEquivFinProdBool (n : ℕ) : pmSet n ≃ Fin n × Bool where
  toFun x := (pmAbsFin x, decide (x.1 < 0))
  invFun p := if p.2 then negMemPmSet p.1 else posMemPmSet p.1
  left_inv x := by
    ext
    have hx := mem_pmSet.mp x.2
    by_cases hneg : x.1 < 0
    · simp only [hneg, decide_true, ↓reduceIte, val_negMemPmSet, val_pmAbsFin]
      omega
    · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, val_posMemPmSet, val_pmAbsFin]
      omega
  right_inv p := by
    rcases p with ⟨i, (_ | _)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, pmAbsFin_posMemPmSet, val_posMemPmSet,
        Prod.mk.injEq, true_and, decide_eq_false_iff_not]
      omega
    · simp only [↓reduceIte, pmAbsFin_negMemPmSet, val_negMemPmSet, Prod.mk.injEq, true_and,
        decide_eq_true_eq]
      omega

@[simp]
theorem pmEquivFinProdBool_apply {n : ℕ} (x : pmSet n) :
    pmEquivFinProdBool n x = (pmAbsFin x, decide (x.1 < 0)) := by rfl

@[simp]
theorem pmEquivFinProdBool_symm_apply {n : ℕ} (p : Fin n × Bool) :
    (pmEquivFinProdBool n).symm p = if p.2 then negMemPmSet p.1 else posMemPmSet p.1 := by rfl

/-- The signed finite domain $[\pm n]$ has cardinality $2n$. -/
@[simp]
theorem card_pmSet (n : ℕ) : #(pmSet n) = 2 * n := by
  have hcard : Fintype.card (pmSet n) = Fintype.card (Fin n × Bool) :=
    Fintype.card_congr (pmEquivFinProdBool n)
  simpa [Fintype.card_prod, Nat.mul_comm] using hcard

/-! ### Signed permutations as odd bijections of $[\pm n]$ -/

/-- A permutation $\pi$ of $[\pm n]$ is odd if $\pi(-x) = -\pi(x)$ for every $x \in [\pm n]$. -/
def IsOddPmPerm {n : ℕ} (π : Equiv.Perm (pmSet n)) : Prop :=
  ∀ x : pmSet n, π (pmNeg x) = pmNeg (π x)

@[simp]
theorem isOddPmPerm_iff {n : ℕ} {π : Equiv.Perm (pmSet n)} :
    IsOddPmPerm π ↔ ∀ x : pmSet n, π (pmNeg x) = pmNeg (π x) := by rfl

/-- The subgroup of odd permutations of $[\pm n]$ commuting with negation. -/
def oddPmPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (pmSet n)) where
  carrier := {π | IsOddPmPerm π}
  one_mem' _ := rfl
  mul_mem' {π τ} hπ hτ x := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hτ x, hπ (τ x)]
  inv_mem' {π} hπ x := by
    apply π.injective
    have h1 : π (π⁻¹ (pmNeg x)) = pmNeg x := π.apply_symm_apply (pmNeg x)
    have h2 : π (pmNeg (π⁻¹ x)) = pmNeg (π (π⁻¹ x)) := hπ (π⁻¹ x)
    have h3 : π (π⁻¹ x) = x := π.apply_symm_apply x
    rw [h1, h2, h3]

@[simp]
theorem mem_oddPmPermSubgroup {n : ℕ} {π : Equiv.Perm (pmSet n)} :
    π ∈ oddPmPermSubgroup n ↔ IsOddPmPerm π := by rfl

private theorem signedVal_mem_pmSet {n : ℕ} (a : SignedPerm n) (i : Fin n) :
    a.signedVal i ∈ pmSet n := by
  rw [mem_pmSet]
  refine ⟨a.signedVal_ne_zero i, ?_⟩
  rw [a.natAbs_signedVal i]
  exact Nat.succ_le_of_lt (a.perm i).isLt

private def signedPermAct {n : ℕ} (a : SignedPerm n) (x : pmSet n) : pmSet n :=
  if x.1 < 0 then
    pmNeg ⟨a.signedVal (pmAbsFin x), signedVal_mem_pmSet a (pmAbsFin x)⟩
  else
    ⟨a.signedVal (pmAbsFin x), signedVal_mem_pmSet a (pmAbsFin x)⟩

private theorem val_signedPermAct {n : ℕ} (a : SignedPerm n) (x : pmSet n) :
    (signedPermAct a x).1 =
      (if x.1 < 0 then (-1 : ℤ) else 1) * a.signedVal (pmAbsFin x) := by
  by_cases hx : x.1 < 0 <;> simp [signedPermAct, hx]

private theorem signedPermAct_pmNeg {n : ℕ} (a : SignedPerm n) (x : pmSet n) :
    signedPermAct a (pmNeg x) = pmNeg (signedPermAct a x) := by
  ext
  have hx0 : x.1 ≠ 0 := (mem_pmSet.mp x.2).1
  rw [val_signedPermAct, val_pmNeg, val_pmNeg, val_signedPermAct, pmAbsFin_pmNeg]
  by_cases hx : x.1 < 0
  · have hpos : ¬ (-x.1 < 0) := by omega
    simp only [hx, hpos, ↓reduceIte]
    omega
  · have hneg : -x.1 < 0 := by omega
    simp only [hx, hneg, ↓reduceIte]
    omega

private theorem pmAbsFin_signedPermAct {n : ℕ} (a : SignedPerm n) (x : pmSet n) :
    pmAbsFin (signedPermAct a x) = a.perm (pmAbsFin x) := by
  ext
  by_cases hx : x.1 < 0 <;>
    simp [signedPermAct, hx, SignedPerm.natAbs_signedVal]

private theorem signedPermAct_mul {n : ℕ} (a b : SignedPerm n) (x : pmSet n) :
    signedPermAct (a * b) x = signedPermAct a (signedPermAct b x) := by
  ext
  rw [val_signedPermAct, val_signedPermAct, pmAbsFin_signedPermAct, a.signedVal_mul b]
  have hval : (signedPermAct b x).1 =
      (if x.1 < 0 then (-1 : ℤ) else 1) * b.signedVal (pmAbsFin x) :=
    val_signedPermAct b x
  by_cases hx : x.1 < 0 <;> by_cases hs : b.sign (pmAbsFin x) = true
  · have hpos : ¬ (signedPermAct b x).1 < 0 := by
      rw [hval, b.signedVal_def]
      simp only [hx, ↓reduceIte, hs]
      omega
    simp only [hx, hs, hpos, ↓reduceIte]
    omega
  · have hneg : (signedPermAct b x).1 < 0 := by
      rw [hval, b.signedVal_def]
      simp only [hx, ↓reduceIte, hs, Bool.false_eq_true]
      omega
    simp only [hx, hs, hneg, Bool.false_eq_true, ↓reduceIte]
    omega
  · have hneg : (signedPermAct b x).1 < 0 := by
      rw [hval, b.signedVal_def]
      simp only [hx, ↓reduceIte, hs]
      omega
    simp only [hx, hs, hneg, ↓reduceIte]
    omega
  · have hpos : ¬ (signedPermAct b x).1 < 0 := by
      rw [hval, b.signedVal_def]
      simp only [hx, ↓reduceIte, hs, Bool.false_eq_true]
      omega
    simp only [hx, hs, hpos, Bool.false_eq_true, ↓reduceIte]
    omega

private theorem signedPermAct_one {n : ℕ} (x : pmSet n) :
    signedPermAct (1 : SignedPerm n) x = x := by
  ext
  have hx := mem_pmSet.mp x.2
  rw [val_signedPermAct, SignedPerm.signedVal_one, val_pmAbsFin]
  by_cases hneg : x.1 < 0
  · simp only [hneg, ↓reduceIte]
    omega
  · simp only [hneg, ↓reduceIte]
    omega

/-- Action of a signed permutation `a : SignedPerm n` as an odd permutation of $[\pm n]$. -/
def signedPermToPmPerm {n : ℕ} (a : SignedPerm n) : Equiv.Perm (pmSet n) where
  toFun := signedPermAct a
  invFun := signedPermAct a⁻¹
  left_inv x := by
    rw [← signedPermAct_mul, inv_mul_cancel, signedPermAct_one]
  right_inv x := by
    rw [← signedPermAct_mul, mul_inv_cancel, signedPermAct_one]

theorem val_signedPermToPmPerm {n : ℕ} (a : SignedPerm n) (x : pmSet n) :
    (signedPermToPmPerm a x).1 =
      (if x.1 < 0 then (-1 : ℤ) else 1) * a.signedVal (pmAbsFin x) :=
  val_signedPermAct a x

@[simp]
theorem val_signedPermToPmPerm_posMemPmSet {n : ℕ} (a : SignedPerm n) (i : Fin n) :
    (signedPermToPmPerm a (posMemPmSet i)).1 = a.signedVal i := by
  have hpos : ¬ ((posMemPmSet i).1 < 0) := by
    rw [val_posMemPmSet]
    omega
  rw [val_signedPermToPmPerm, ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim),
    pmAbsFin_posMemPmSet, one_mul]

@[simp]
theorem signedPermToPmPerm_pmNeg {n : ℕ} (a : SignedPerm n) (x : pmSet n) :
    signedPermToPmPerm a (pmNeg x) = pmNeg (signedPermToPmPerm a x) :=
  signedPermAct_pmNeg a x

/-- Every image `signedPermToPmPerm a` is an odd permutation of $[\pm n]$. -/
theorem isOddPmPerm_signedPermToPmPerm {n : ℕ} (a : SignedPerm n) :
    IsOddPmPerm (signedPermToPmPerm a) :=
  signedPermToPmPerm_pmNeg a

@[simp]
theorem pmAbsFin_signedPermToPmPerm {n : ℕ} (a : SignedPerm n) (x : pmSet n) :
    pmAbsFin (signedPermToPmPerm a x) = a.perm (pmAbsFin x) :=
  pmAbsFin_signedPermAct a x

@[simp]
theorem signedPermToPmPerm_one (n : ℕ) :
    signedPermToPmPerm (1 : SignedPerm n) = 1 := by
  ext x
  exact congrArg Subtype.val (signedPermAct_one x)

@[simp]
theorem signedPermToPmPerm_mul {n : ℕ} (a b : SignedPerm n) :
    signedPermToPmPerm (a * b) = signedPermToPmPerm a * signedPermToPmPerm b := by
  ext x
  exact congrArg Subtype.val (signedPermAct_mul a b x)

@[simp]
theorem signedPermToPmPerm_inv {n : ℕ} (a : SignedPerm n) :
    signedPermToPmPerm a⁻¹ = (signedPermToPmPerm a)⁻¹ := by
  apply mul_left_cancel (a := signedPermToPmPerm a)
  rw [← signedPermToPmPerm_mul, mul_inv_cancel, signedPermToPmPerm_one, mul_inv_cancel]

private theorem oddPmPerm_abs_left_inv {n : ℕ} (π : oddPmPermSubgroup n) (i : Fin n) :
    pmAbsFin (π.1⁻¹ (posMemPmSet (pmAbsFin (π.1 (posMemPmSet i))))) = i := by
  have hodd_inv : IsOddPmPerm π.1⁻¹ := (oddPmPermSubgroup n).inv_mem π.2
  have hinv : π.1⁻¹ (π.1 (posMemPmSet i)) = posMemPmSet i := π.1.symm_apply_apply (posMemPmSet i)
  rcases eq_or_ne (π.1 (posMemPmSet i)).1 (((pmAbsFin (π.1 (posMemPmSet i))).val : ℤ) + 1)
    with hpos | hneg
  · have heq : posMemPmSet (pmAbsFin (π.1 (posMemPmSet i))) = π.1 (posMemPmSet i) := by
      ext
      rw [val_posMemPmSet, hpos]
    rw [heq, hinv, pmAbsFin_posMemPmSet]
  · have heq : posMemPmSet (pmAbsFin (π.1 (posMemPmSet i))) = pmNeg (π.1 (posMemPmSet i)) := by
      ext
      have hm := mem_pmSet.mp (π.1 (posMemPmSet i)).2
      have habs := val_pmAbsFin_add_one (π.1 (posMemPmSet i))
      rw [val_posMemPmSet, val_pmNeg]
      omega
    rw [heq, hodd_inv (π.1 (posMemPmSet i)), pmAbsFin_pmNeg, hinv, pmAbsFin_posMemPmSet]

private def oddPmPermToSignedPerm {n : ℕ} (π : oddPmPermSubgroup n) : SignedPerm n where
  perm :=
    { toFun := fun i ↦ pmAbsFin (π.1 (posMemPmSet i))
      invFun := fun i ↦ pmAbsFin (π.1⁻¹ (posMemPmSet i))
      left_inv := oddPmPerm_abs_left_inv π
      right_inv := oddPmPerm_abs_left_inv π⁻¹ }
  sign := fun i ↦ decide ((π.1 (posMemPmSet i)).1 < 0)

private theorem signedVal_oddPmPermToSignedPerm {n : ℕ} (π : oddPmPermSubgroup n) (i : Fin n) :
    (oddPmPermToSignedPerm π).signedVal i = (π.1 (posMemPmSet i)).1 := by
  rw [SignedPerm.signedVal_def]
  have hm := mem_pmSet.mp (π.1 (posMemPmSet i)).2
  have habs := val_pmAbsFin_add_one (π.1 (posMemPmSet i))
  have hperm : ((oddPmPermToSignedPerm π).perm i).val = (pmAbsFin (π.1 (posMemPmSet i))).val := rfl
  have hsign : (oddPmPermToSignedPerm π).sign i = decide ((π.1 (posMemPmSet i)).1 < 0) := rfl
  rw [hperm, hsign]
  by_cases hlt : (π.1 (posMemPmSet i)).1 < 0
  · simp only [hlt, decide_true, ↓reduceIte]
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- Canonical group isomorphism between `SignedPerm n` ($B_n$) and odd bijections of $[\pm n]$
satisfying $\pi(-i) = -\pi(i)$. -/
def signedPermMulEquivOddPmPerm (n : ℕ) : SignedPerm n ≃* oddPmPermSubgroup n where
  toFun a := ⟨signedPermToPmPerm a, isOddPmPerm_signedPermToPmPerm a⟩
  invFun := oddPmPermToSignedPerm
  left_inv a := by
    apply SignedPerm.eq_of_forall_signedVal
    intro i
    rw [signedVal_oddPmPermToSignedPerm]
    exact val_signedPermToPmPerm_posMemPmSet a i
  right_inv π := by
    ext x
    have hodd : IsOddPmPerm π.1 := π.2
    change (signedPermToPmPerm (oddPmPermToSignedPerm π) x).1 = (π.1 x).1
    rw [val_signedPermToPmPerm, signedVal_oddPmPermToSignedPerm]
    by_cases hx : x.1 < 0
    · have hxeq : x = pmNeg (posMemPmSet (pmAbsFin x)) := by
        ext
        have hm := mem_pmSet.mp x.2
        rw [val_pmNeg, val_posMemPmSet, val_pmAbsFin]
        omega
      conv_rhs => rw [hxeq, hodd (posMemPmSet (pmAbsFin x)), val_pmNeg]
      simp [hx]
    · have hxeq : x = posMemPmSet (pmAbsFin x) := by
        ext
        have hm := mem_pmSet.mp x.2
        rw [val_posMemPmSet, val_pmAbsFin]
        omega
      conv_rhs => rw [hxeq]
      simp [hx]
  map_mul' a b := by
    ext x
    simp [signedPermToPmPerm_mul]

@[simp]
theorem signedPermMulEquivOddPmPerm_apply_coe {n : ℕ} (a : SignedPerm n) :
    ((signedPermMulEquivOddPmPerm n a : oddPmPermSubgroup n) : Equiv.Perm (pmSet n)) =
      signedPermToPmPerm a := by rfl

/-- The signed permutation $\pi = [-3, 2, -1, 5, -4] \in B_5$ in window notation. -/
def examCyclesPerm : SignedPerm 5 where
  perm := Equiv.swap (0 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4
  sign := ![true, false, true, false, true]

/-- Verification of the window values `[-3, 2, -1, 5, -4]` of `examCyclesPerm`. -/
theorem examCyclesPerm_window :
    [examCyclesPerm.signedVal 0, examCyclesPerm.signedVal 1, examCyclesPerm.signedVal 2,
      examCyclesPerm.signedVal 3, examCyclesPerm.signedVal 4] = [-3, 2, -1, 5, -4] := by
  simp only [examCyclesPerm, SignedPerm.signedVal_def]
  decide

/-! ### Alphabet linear and quasi-linear orders -/

/-- The signed-integer linear order $0 \prec -1 \prec 1 \prec -2 \prec 2 \prec \cdots$ on
$\mathbb{Z}$: $x \preceq y$ iff $|x| < |y|$ or ($|x| = |y|$ and $x \le y$). -/
def absZeroLE (x y : ℤ) : Prop :=
  x.natAbs < y.natAbs ∨ (x.natAbs = y.natAbs ∧ x ≤ y)

/-- Strict version $x \prec y$ of `absZeroLE`. -/
def absZeroLT (x y : ℤ) : Prop :=
  absZeroLE x y ∧ x ≠ y

@[simp]
theorem absZeroLE_iff {x y : ℤ} :
    absZeroLE x y ↔ x.natAbs < y.natAbs ∨ (x.natAbs = y.natAbs ∧ x ≤ y) := by rfl

@[simp]
theorem absZeroLT_iff {x y : ℤ} :
    absZeroLT x y ↔ absZeroLE x y ∧ x ≠ y := by rfl

/-- Decidability of `absZeroLE`. -/
instance instDecidableRelAbsZeroLE : DecidableRel absZeroLE :=
  fun x y ↦ decidable_of_iff (x.natAbs < y.natAbs ∨ (x.natAbs = y.natAbs ∧ x ≤ y))
    absZeroLE_iff.symm

/-- Decidability of `absZeroLT`. -/
instance instDecidableRelAbsZeroLT : DecidableRel absZeroLT :=
  fun x y ↦ decidable_of_iff (absZeroLE x y ∧ x ≠ y) absZeroLT_iff.symm

/-- Reflexivity of `absZeroLE`. -/
theorem absZeroLE_refl (x : ℤ) : absZeroLE x x :=
  Or.inr ⟨rfl, le_refl x⟩

/-- Transitivity of `absZeroLE`. -/
theorem absZeroLE_trans {x y z : ℤ} (hxy : absZeroLE x y) (hyz : absZeroLE y z) :
    absZeroLE x z := by
  rw [absZeroLE_iff] at hxy hyz ⊢
  omega

/-- Antisymmetry of `absZeroLE`. -/
theorem absZeroLE_antisymm {x y : ℤ} (hxy : absZeroLE x y) (hyx : absZeroLE y x) : x = y := by
  rw [absZeroLE_iff] at hxy hyx
  omega

/-- Totality of `absZeroLE` on $\mathbb{Z}$. -/
theorem absZeroLE_total (x y : ℤ) : absZeroLE x y ∨ absZeroLE y x := by
  simp only [absZeroLE_iff]
  omega

/-- Initial chain check $0 \prec -1 \prec 1 \prec -2 \prec 2$ for `absZeroLT`. -/
theorem absZeroLT_chain_sample :
    absZeroLT 0 (-1) ∧ absZeroLT (-1) 1 ∧ absZeroLT 1 (-2) ∧ absZeroLT (-2) 2 := by
  simp

/-- Lexicographic order $\preceq_{\mathrm{lex}}$ on $\mathbb{N} \times \mathbb{N}$:
$(i, j) \preceq_{\mathrm{lex}} (i', j') \iff i < i' \lor (i = i' \land j \le j')$. -/
def pairLexLE (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Strict lexicographic order $\prec_{\mathrm{lex}}$ on $\mathbb{N} \times \mathbb{N}$. -/
def pairLexLT (p q : ℕ × ℕ) : Prop :=
  pairLexLE p q ∧ p ≠ q

@[simp]
theorem pairLexLE_iff {p q : ℕ × ℕ} :
    pairLexLE p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by rfl

@[simp]
theorem pairLexLT_iff {p q : ℕ × ℕ} :
    pairLexLT p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  simp only [pairLexLT, pairLexLE, ne_eq, Prod.mk.injEq]
  omega

/-- Decidability of `pairLexLE`. -/
instance instDecidableRelPairLexLE : DecidableRel pairLexLE :=
  fun p q ↦ decidable_of_iff (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) pairLexLE_iff.symm

/-- Decidability of `pairLexLT`. -/
instance instDecidableRelPairLexLT : DecidableRel pairLexLT :=
  fun p q ↦ decidable_of_iff (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) pairLexLT_iff.symm

/-- Reflexivity of `pairLexLE`. -/
theorem pairLexLE_refl (p : ℕ × ℕ) : pairLexLE p p :=
  Or.inr ⟨rfl, le_refl p.2⟩

/-- Transitivity of `pairLexLE`. -/
theorem pairLexLE_trans {p q r : ℕ × ℕ} (hpq : pairLexLE p q) (hqr : pairLexLE q r) :
    pairLexLE p r := by
  rw [pairLexLE_iff] at hpq hqr ⊢
  omega

/-- Antisymmetry of `pairLexLE`. -/
theorem pairLexLE_antisymm {p q : ℕ × ℕ} (hpq : pairLexLE p q) (hqp : pairLexLE q p) : p = q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  rw [pairLexLE_iff] at hpq hqp
  ext <;> omega

/-- Totality of `pairLexLE` on $\mathbb{N} \times \mathbb{N}$. -/
theorem pairLexLE_total (p q : ℕ × ℕ) : pairLexLE p q ∨ pairLexLE q p := by
  simp only [pairLexLE_iff]
  omega

/-- Transitivity of `pairLexLT`. -/
theorem pairLexLT_trans {p q r : ℕ × ℕ} (hpq : pairLexLT p q) (hqr : pairLexLT q r) :
    pairLexLT p r := by
  rw [pairLexLT_iff] at hpq hqr ⊢
  omega

/-- Irreflexivity of `pairLexLT`. -/
theorem pairLexLT_irrefl (p : ℕ × ℕ) : ¬ pairLexLT p p := by
  simp [pairLexLT_iff]

/-- Complement characterization of `pairLexLT` by `pairLexLE`. -/
theorem not_pairLexLT_iff {p q : ℕ × ℕ} : ¬ pairLexLT p q ↔ pairLexLE q p := by
  rw [pairLexLT_iff, pairLexLE_iff]
  omega

/-- Absolute-lexicographic relation $\preceq_{\mathrm{abslex}}$ on $\mathbb{Z} \times \mathbb{Z}$:
$(i, j) \preceq_{\mathrm{abslex}} (i', j') \iff |i| < |i'| \lor (|i| = |i'| \land |j| \le |j'|)$. -/
def absLexLE (p q : ℤ × ℤ) : Prop :=
  p.1.natAbs < q.1.natAbs ∨ (p.1.natAbs = q.1.natAbs ∧ p.2.natAbs ≤ q.2.natAbs)

/-- Strict absolute-lexicographic relation $\prec_{\mathrm{abslex}}$ on
$\mathbb{Z} \times \mathbb{Z}$: $p \preceq_{\mathrm{abslex}} q \land p \neq q$. -/
def absLexLT (p q : ℤ × ℤ) : Prop :=
  absLexLE p q ∧ p ≠ q

@[simp]
theorem absLexLE_iff {p q : ℤ × ℤ} :
    absLexLE p q ↔
      p.1.natAbs < q.1.natAbs ∨ (p.1.natAbs = q.1.natAbs ∧ p.2.natAbs ≤ q.2.natAbs) := by
  rfl

@[simp]
theorem absLexLT_iff {p q : ℤ × ℤ} :
    absLexLT p q ↔ absLexLE p q ∧ p ≠ q := by rfl

/-- Decidability of `absLexLE`. -/
instance instDecidableRelAbsLexLE : DecidableRel absLexLE :=
  fun p q ↦ decidable_of_iff
    (p.1.natAbs < q.1.natAbs ∨ (p.1.natAbs = q.1.natAbs ∧ p.2.natAbs ≤ q.2.natAbs))
    absLexLE_iff.symm

/-- Decidability of `absLexLT`. -/
instance instDecidableRelAbsLexLT : DecidableRel absLexLT :=
  fun p q ↦ decidable_of_iff (absLexLE p q ∧ p ≠ q) absLexLT_iff.symm

/-- Reduction of `absLexLE` to `pairLexLE` on absolute-value pairs. -/
theorem absLexLE_iff_pairLexLE (p q : ℤ × ℤ) :
    absLexLE p q ↔ pairLexLE (p.1.natAbs, p.2.natAbs) (q.1.natAbs, q.2.natAbs) := by
  simp [absLexLE_iff, pairLexLE_iff]

/-- On pairs with distinct absolute-value projections, `absLexLT` coincides with `pairLexLT` on
`(|i|, |j|)`. -/
theorem absLexLT_iff_pairLexLT_of_natAbs_ne {p q : ℤ × ℤ}
    (hne : (p.1.natAbs, p.2.natAbs) ≠ (q.1.natAbs, q.2.natAbs)) :
    absLexLT p q ↔ pairLexLT (p.1.natAbs, p.2.natAbs) (q.1.natAbs, q.2.natAbs) := by
  have hpq : p ≠ q := by
    intro h
    subst h
    exact hne rfl
  rw [absLexLT_iff, absLexLE_iff_pairLexLE, pairLexLT_iff, pairLexLE_iff]
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun h ↦ ⟨?_, hpq⟩⟩ <;> omega

/-- Non-antisymmetry of $\preceq_{\mathrm{abslex}}$ on the full signed pair alphabet:
$(-1, 1) \preceq_{\mathrm{abslex}} (1, 1)$ and $(1, 1) \preceq_{\mathrm{abslex}} (-1, 1)$ while
$(-1, 1) \neq (1, 1)$. -/
theorem absLexLE_not_antisymm_witness :
    absLexLE (-1, 1) (1, 1) ∧ absLexLE (1, 1) (-1, 1) ∧ ((-1 : ℤ), (1 : ℤ)) ≠ (1, 1) := by
  simp

end Papers.arxiv_2401_08365
