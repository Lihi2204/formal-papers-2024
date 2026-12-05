module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE,
   ANDREW SCOONES, JAMES WORRELL, "Transcendence for Pisot morphic words over an algebraic
   base", arXiv:2405.05279, https://arxiv.org/abs/2405.05279, DOI:
   https://doi.org/10.1017/etds.2026.10324. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Papers.arxiv_2405_05279.KBonacciCycleCover

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# `k`-Bonacci Mismatch Difference Polynomials, Monomial Determinant, and Non-Vanishing

Formalization of the integer difference polynomials `wordPairDiffPoly` and `kBonacciMismatchPoly`,
the polynomial recurrence matrix `kBonacciPolyMatrix`, its signed monomial determinant via the
unique cycle cover of `kBonacciMismatchGraph`, non-vanishing of the mismatch polynomial vector at
every `β⁻¹` with `β ∈ ℂ \ {0, 1}`, and the concrete real algebraic Tribonacci counterexample to the
uniform all-`n` non-vanishing formulation under standard Lean axioms.

## Main declarations

* `wordPairDiffPoly`, `wordPairDiffPoly_append`, `wordPairDiffPoly_coinc`, `wordPairDiffPoly_swap`,
  `sum_Icc_word_diff_eq_neg_mul_aeval_wordPairDiffPoly`: difference polynomial of a word pair over
  `Fin k`, concatenation/coincidence/swap laws, and evaluation identity on discrete word slices.
* `kBonacciMismatchPoly`, `kBonacciMismatchPoly_eq_iterate_subst`, `kBonacciMismatchPoly_swap`,
  `kBonacciMismatchPoly_zero_init`: mismatch difference polynomials `Q_{n, m}(X) ∈ ℤ[X]` and base
  evaluation `Q_{0, [-1, 0, 1]}(X) = X - 1`.
* `kBonacciPolyMatrix`, `kBonacciMismatchPoly_succ_eq_mulVec`,
  `adj_of_kBonacciPolyMatrix_ne_zero`, `exists_kBonacciPolyMatrix_cycleCover_eq_X_pow`,
  `exists_det_kBonacciPolyMatrix_eq_sign_X_pow`, `det_kBonacciPolyMatrix_two_zero`: the polynomial
  recurrence matrix `M_n`, exact recurrence `Q_{n + 1} = M_n Q_n`, incidence-graph support,
  monomial entries along `kBonacciCycleCover`, and signed monomial determinant `± X^E`.
* `exists_kBonacciMismatchPoly_aeval_ne_zero`, `exists_kBonacciMismatchPoly_aeval_inv_ne_zero`:
  non-vanishing of `(Q_{n, m}(\beta^{-1}))_{m}` for all `2 ≤ k`, `n : ℕ`, and `β ∈ ℂ \ {0, 1}`.
* `exists_real_algebraic_tribonacci_all_tiles_vanish`: existence of a real algebraic `β : ℂ` with
  `1 < ‖β‖` at which every Tribonacci mismatch polynomial `Q_{n, m}(\beta^{-1})` vanishes for some
  `n ∈ {2, 3, 4, 5}`.

## Source correspondence

Corresponds to `CobhamPisotarXiv.tex` (`arXiv:2405.05279`):
* `\label{sec:echo2}` (lines 1153–1219): `wordPairDiffPoly`, `kBonacciMismatchPoly`,
  `kBonacciPolyMatrix` at `k = 3`.
* `\label{prop:non-vanish}` (lines 1550–1604): `kBonacciMismatchPoly_succ_eq_mulVec`,
  `exists_det_kBonacciPolyMatrix_eq_sign_X_pow`, `exists_kBonacciMismatchPoly_aeval_inv_ne_zero`.

## Formalization Notes

* Statement discrepancy (`\label{sec:echo2}` & `\label{prop:non-vanish}`,
  `CobhamPisotarXiv.tex:1213, 1588`): the determinant formulas write `\det(M_n) = x^E`, omitting
  the permutation sign `\mathrm{sgn}(s) \in \{\pm 1\}` of the unique cycle cover `s` (for example,
  `(kBonacciPolyMatrix 2 0).det = - X ^ 2` by `det_kBonacciPolyMatrix_two_zero`). The sharp formula
  `C ε * X ^ E` with `ε ∈ {1, -1}` (`exists_det_kBonacciPolyMatrix_eq_sign_X_pow`) still ensures
  `\det(M_n)(\beta^{-1}) \neq 0` for all `\beta \neq 0`.
* Statement discrepancy (`\label{def:echoing2}`, `CobhamPisotarXiv.tex:1112` vs `1148, 1705`):
  `exists_real_algebraic_tribonacci_all_tiles_vanish` exhibits a real algebraic base `|β| > 1`
  (with `β⁻¹` a real root of `1 + X - X^4 + X^7 + X^8` in `[-4/5, 0)`) at which every Tribonacci
  mismatch tile `m : KBonacciMismatch 3` has `Q_{n, m}(\beta^{-1}) = 0` for some `n ∈ {2, 3, 4, 5}`,
  confirming that the infinitely-often quantifier in `IsStronglyEchoing` is essential.
-/

public section

open Finset Function InfiniteWord Polynomial SymbolicDynamics.Substitution

namespace Papers.arxiv_2405_05279

/-! ### 1. Word-Pair and Mismatch Difference Polynomials -/

section WordPairDiffPoly

/-- Integer difference polynomial `∑_{r = 0}^{|p.1| - 1} (p.1[r] - p.2[r]) X^r ∈ ℤ[X]` associated
to a pair of words `p : List (Fin k) × List (Fin k)`. -/
noncomputable def wordPairDiffPoly {k : ℕ} (p : List (Fin k) × List (Fin k)) : ℤ[X] :=
  ∑ r : Fin p.1.length,
    if hr : r.1 < p.2.length then
      Polynomial.monomial r.1 (((p.1[r.1] : ℕ) : ℤ) - ((p.2[r.1] : ℕ) : ℤ))
    else 0

theorem wordPairDiffPoly_def {k : ℕ} (p : List (Fin k) × List (Fin k)) :
    wordPairDiffPoly p =
      ∑ r : Fin p.1.length,
        if hr : r.1 < p.2.length then
          Polynomial.monomial r.1 (((p.1[r.1] : ℕ) : ℤ) - ((p.2[r.1] : ℕ) : ℤ))
        else 0 := by rfl

@[simp] theorem wordPairDiffPoly_nil_left {k : ℕ} (v : List (Fin k)) :
    wordPairDiffPoly ([], v) = 0 := by
  simp [wordPairDiffPoly]

/-- Head-tail recursion
`wordPairDiffPoly (a :: u, b :: v) = C (a - b) + X * wordPairDiffPoly (u, v)`. -/
@[simp] theorem wordPairDiffPoly_cons_cons {k : ℕ} (a b : Fin k) (u v : List (Fin k)) :
    wordPairDiffPoly (a :: u, b :: v) =
      Polynomial.C (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) +
        Polynomial.X * wordPairDiffPoly (u, v) := by
  rw [wordPairDiffPoly_def, wordPairDiffPoly_def]
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [Fin.val_succ, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
  split_ifs with hi
  · rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
    ring
  · simp

/-- Concatenation law for `wordPairDiffPoly` when the first pair has equal top and bottom lengths.
-/
theorem wordPairDiffPoly_append {k : ℕ} {p q : List (Fin k) × List (Fin k)}
    (hp : p.1.length = p.2.length) :
    wordPairDiffPoly (p.1 ++ q.1, p.2 ++ q.2) =
      wordPairDiffPoly p + Polynomial.X ^ p.1.length * wordPairDiffPoly q := by
  rcases p with ⟨u, v⟩
  dsimp only at hp ⊢
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ => simp at hp
  | cons a u ih =>
    cases v with
    | nil => simp at hp
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hp
      simp only [List.cons_append, List.length_cons, wordPairDiffPoly_cons_cons, ih v hp, pow_succ]
      ring

/-- Every single-letter coincidence `([a], [a])` has zero difference polynomial. -/
theorem wordPairDiffPoly_coinc {k : ℕ} (a : Fin k) :
    wordPairDiffPoly ([a], [a]) = 0 := by
  simp

/-- Equal top and bottom words yield zero difference polynomial. -/
@[simp] theorem wordPairDiffPoly_self {k : ℕ} (u : List (Fin k)) :
    wordPairDiffPoly (u, u) = 0 := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Swapping a length-balanced word pair negates `wordPairDiffPoly`. -/
theorem wordPairDiffPoly_swap {k : ℕ} {p : List (Fin k) × List (Fin k)}
    (hp : p.1.length = p.2.length) :
    wordPairDiffPoly p.swap = - wordPairDiffPoly p := by
  rcases p with ⟨u, v⟩
  dsimp only [Prod.swap] at hp ⊢
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ => simp at hp
  | cons a u ih =>
    cases v with
    | nil => simp at hp
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hp
      simp only [wordPairDiffPoly_cons_cons, ih v hp]
      have hsub : (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) = -(((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) := by ring
      rw [hsub, map_neg]
      ring

/-- Weighted mismatch sum over a discrete interval `Finset.Icc start (start + L - 1)` expressed via
`wordPairDiffPoly` on the corresponding `infSlice` pair. -/
theorem sum_Icc_word_diff_eq_neg_mul_aeval_wordPairDiffPoly {k : ℕ} (u : ℕ → Fin k)
    (start s L : ℕ) (hL : 1 ≤ L) (β : ℂ) :
    (∑ i ∈ Finset.Icc start (start + L - 1),
        (((u (i + s) : ℕ) : ℂ) - ((u i : ℕ) : ℂ)) * (β ^ i)⁻¹) =
      -((β⁻¹) ^ start *
        Polynomial.aeval β⁻¹
          (wordPairDiffPoly (infSlice u start L, infSlice (fun t ↦ u (t + s)) start L))) := by
  rw [wordPairDiffPoly_def, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hbij : (∑ i ∈ Finset.Icc start (start + L - 1),
        (((u (i + s) : ℕ) : ℂ) - ((u i : ℕ) : ℂ)) * (β ^ i)⁻¹) =
      ∑ r : Fin L, (((u (start + r.1 + s) : ℕ) : ℂ) - ((u (start + r.1) : ℕ) : ℂ)) *
        (β ^ (start + r.1))⁻¹ := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      (((u (start + r + s) : ℕ) : ℂ) - ((u (start + r) : ℕ) : ℂ)) * (β ^ (start + r))⁻¹)]
    refine Finset.sum_bij (fun i _ ↦ i - start)
      (fun i hi ↦ by have := Finset.mem_Icc.mp hi; exact Finset.mem_range.mpr (by omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun r hr ↦ ⟨start + r, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
      (fun i hi ↦ by
        have := Finset.mem_Icc.mp hi
        rw [Nat.add_sub_cancel' this.1])
  rw [hbij]
  have hlen1 : (infSlice u start L).length = L := length_infSlice u start L
  refine Fintype.sum_equiv (finCongr hlen1.symm) _ _ fun r ↦ ?_
  simp only [finCongr_apply, Fin.val_cast, length_infSlice, r.2, ↓reduceDIte, getElem_infSlice,
    Polynomial.aeval_monomial, eq_intCast, Int.cast_sub, Int.cast_natCast]
  rw [pow_add, mul_inv, inv_pow, inv_pow]
  ring

/-- Difference polynomial `Q_{n, m}(X) ∈ ℤ[X]` of the `n`-th lifted image of a mismatch tile
`m : KBonacciMismatch k`. -/
noncomputable def kBonacciMismatchPoly (k n : ℕ) (m : KBonacciMismatch k) : ℤ[X] :=
  wordPairDiffPoly
    ((((applyWord (kBonacciLift k))^[n] [.mismatch m]).map KBonacciTile.toPair).flatMap Prod.fst,
      (((applyWord (kBonacciLift k))^[n] [.mismatch m]).map KBonacciTile.toPair).flatMap Prod.snd)

theorem kBonacciMismatchPoly_def (k n : ℕ) (m : KBonacciMismatch k) :
    kBonacciMismatchPoly k n m =
      wordPairDiffPoly
        ((((applyWord (kBonacciLift k))^[n] [.mismatch m]).map KBonacciTile.toPair).flatMap
            Prod.fst,
          (((applyWord (kBonacciLift k))^[n] [.mismatch m]).map KBonacciTile.toPair).flatMap
            Prod.snd) := by rfl

/-- `kBonacciMismatchPoly k n m` equals `wordPairDiffPoly` applied directly to the `n`-fold
`kBonacciSubst k` image of `m.toPair`. -/
theorem kBonacciMismatchPoly_eq_iterate_subst (k n : ℕ) (m : KBonacciMismatch k) :
    kBonacciMismatchPoly k n m =
      wordPairDiffPoly ((applyWord (kBonacciSubst k))^[n] m.toPair.1,
        (applyWord (kBonacciSubst k))^[n] m.toPair.2) := by
  obtain ⟨hfst, hsnd⟩ := flatMap_iterate_kBonacciLift n [.mismatch m]
  simp only [List.map_singleton, List.flatMap_singleton, KBonacciTile.toPair_mismatch] at hfst hsnd
  rw [kBonacciMismatchPoly_def, hfst, hsnd]

private lemma length_iterate_kBonacciSubst_toPair_eq (k n : ℕ) (m : KBonacciMismatch k) :
    ((applyWord (kBonacciSubst k))^[n] m.toPair.1).length =
      ((applyWord (kBonacciSubst k))^[n] m.toPair.2).length := by
  have hbal : ∀ d : ℕ, IsBalancedPair ((mapPair (kBonacciSubst k))^[d] m.toPair) := fun d ↦ by
    induction d with
    | zero => simpa using isBalancedPair_toPair (.mismatch m)
    | succ d ih =>
      rw [iterate_succ_apply']
      exact IsBalancedPair.mapPair (isNonErasing_kBonacciSubst k) ih
  have h := (hbal n).length_eq
  rwa [mapPair_iterate] at h

/-- Swapping `m : KBonacciMismatch k` negates `kBonacciMismatchPoly k n m`. -/
@[simp] theorem kBonacciMismatchPoly_swap (k n : ℕ) (m : KBonacciMismatch k) :
    kBonacciMismatchPoly k n m.swap = - kBonacciMismatchPoly k n m := by
  rw [kBonacciMismatchPoly_eq_iterate_subst, kBonacciMismatchPoly_eq_iterate_subst, m.toPair_swap]
  exact wordPairDiffPoly_swap
    (p := ((applyWord (kBonacciSubst k))^[n] m.toPair.1,
      (applyWord (kBonacciSubst k))^[n] m.toPair.2))
    (length_iterate_kBonacciSubst_toPair_eq k n m)

/-- At `n = 0`, the initial mismatch tile `[-1, 0, 1]` has difference polynomial `X - 1`. -/
theorem kBonacciMismatchPoly_zero_init {k : ℕ} (hk : 2 ≤ k) :
    kBonacciMismatchPoly k 0 ⟨-1, 0, 1, by right; omega⟩ = Polynomial.X - 1 := by
  rw [kBonacciMismatchPoly_eq_iterate_subst, iterate_zero_apply, iterate_zero_apply]
  have hp := KBonacciMismatch.toPair_neg_one_zero (k := k) (c := 1) le_rfl (by omega)
  change wordPairDiffPoly (⟨-1, 0, (1 : ℕ), by right; omega⟩ : KBonacciMismatch k).toPair = _
  rw [hp]
  simp only [wordPairDiffPoly_cons_cons, wordPairDiffPoly_nil_left, mul_zero, add_zero]
  norm_num
  ring

end WordPairDiffPoly

/-! ### 2. Polynomial Recurrence Matrix, Monomial Determinant, and Non-Vanishing -/

section PolyMatrixAndDeterminant

/-- Polynomial recurrence matrix `M_n` (`kBonacciPolyMatrix k n`) indexed by `KBonacciMismatch k`,
whose `(u, v)` entry sums `X ^ offset` over positions in `kBonacciLift k (.mismatch u)` equal to
`.mismatch v`. -/
noncomputable def kBonacciPolyMatrix (k n : ℕ) :
    Matrix (KBonacciMismatch k) (KBonacciMismatch k) ℤ[X] :=
  Matrix.of fun u v ↦
    ∑ idx : Fin (kBonacciLift k (.mismatch u)).length,
      if (kBonacciLift k (.mismatch u))[idx.1] = .mismatch v then
        Polynomial.X ^
          ((((applyWord (kBonacciLift k))^[n]
              ((kBonacciLift k (.mismatch u)).take idx.1)).map KBonacciTile.toPair).flatMap
            Prod.fst).length
      else 0

theorem kBonacciPolyMatrix_def (k n : ℕ) :
    kBonacciPolyMatrix k n =
      Matrix.of fun u v ↦
        ∑ idx : Fin (kBonacciLift k (.mismatch u)).length,
          if (kBonacciLift k (.mismatch u))[idx.1] = .mismatch v then
            Polynomial.X ^
              ((((applyWord (kBonacciLift k))^[n]
                  ((kBonacciLift k (.mismatch u)).take idx.1)).map KBonacciTile.toPair).flatMap
                Prod.fst).length
          else 0 := by rfl

theorem kBonacciPolyMatrix_apply (k n : ℕ) (u v : KBonacciMismatch k) :
    kBonacciPolyMatrix k n u v =
      ∑ idx : Fin (kBonacciLift k (.mismatch u)).length,
        if (kBonacciLift k (.mismatch u))[idx.1] = .mismatch v then
          Polynomial.X ^
            ((((applyWord (kBonacciLift k))^[n]
                ((kBonacciLift k (.mismatch u)).take idx.1)).map KBonacciTile.toPair).flatMap
              Prod.fst).length
        else 0 := by rfl

private noncomputable def tileSinglePoly (k n : ℕ) : KBonacciTile k → ℤ[X]
  | .coinc _ => 0
  | .mismatch v => kBonacciMismatchPoly k n v

private noncomputable def tileWordPoly (k n : ℕ) (w : List (KBonacciTile k)) : ℤ[X] :=
  wordPairDiffPoly
    ((((applyWord (kBonacciLift k))^[n] w).map KBonacciTile.toPair).flatMap Prod.fst,
      (((applyWord (kBonacciLift k))^[n] w).map KBonacciTile.toPair).flatMap Prod.snd)

private lemma flatMap_toPair_length_eq {k : ℕ} :
    ∀ l : List (KBonacciTile k),
      ((l.map KBonacciTile.toPair).flatMap Prod.fst).length =
        ((l.map KBonacciTile.toPair).flatMap Prod.snd).length
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, List.flatMap_cons, List.length_append]
    rw [t.toPair_length_eq, flatMap_toPair_length_eq ts]

private lemma tileWordPoly_append (k n : ℕ) (w₁ w₂ : List (KBonacciTile k)) :
    tileWordPoly k n (w₁ ++ w₂) =
      tileWordPoly k n w₁ +
        Polynomial.X ^
            ((((applyWord (kBonacciLift k))^[n] w₁).map KBonacciTile.toPair).flatMap
              Prod.fst).length *
          tileWordPoly k n w₂ := by
  dsimp only [tileWordPoly]
  rw [applyWord_iterate_append, List.map_append, List.flatMap_append, List.flatMap_append]
  exact wordPairDiffPoly_append
    (p := ((((applyWord (kBonacciLift k))^[n] w₁).map KBonacciTile.toPair).flatMap Prod.fst,
      (((applyWord (kBonacciLift k))^[n] w₁).map KBonacciTile.toPair).flatMap Prod.snd))
    (q := ((((applyWord (kBonacciLift k))^[n] w₂).map KBonacciTile.toPair).flatMap Prod.fst,
      (((applyWord (kBonacciLift k))^[n] w₂).map KBonacciTile.toPair).flatMap Prod.snd))
    (flatMap_toPair_length_eq _)

private lemma tileWordPoly_singleton (k n : ℕ) (t : KBonacciTile k) :
    tileWordPoly k n [t] = tileSinglePoly k n t := by
  cases t with
  | coinc a =>
    dsimp only [tileWordPoly, tileSinglePoly]
    obtain ⟨hfst, hsnd⟩ := flatMap_iterate_kBonacciLift n [.coinc a]
    simp only [List.map_singleton, List.flatMap_singleton, KBonacciTile.toPair_coinc] at hfst hsnd
    rw [hfst, hsnd, wordPairDiffPoly_self]
  | mismatch v => rfl

private lemma tileWordPoly_eq_sum (k n : ℕ) :
    ∀ w : List (KBonacciTile k),
      tileWordPoly k n w =
        ∑ idx : Fin w.length,
          Polynomial.X ^
              ((((applyWord (kBonacciLift k))^[n] (w.take idx.1)).map KBonacciTile.toPair).flatMap
                Prod.fst).length *
            tileSinglePoly k n w[idx.1] := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simp [tileWordPoly]
  | append_singleton w t ih =>
    rw [tileWordPoly_append, tileWordPoly_singleton, ih]
    have hlen : (w ++ [t]).length = w.length + 1 := by simp
    rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc]
      rw [List.take_append_of_le_length idx.2.le, List.getElem_append_left idx.2]
    · simp only [finCongr_apply, Fin.val_cast, Fin.val_last]
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.getElem_append_right le_rfl]
      simp

/-- Matrix-vector polynomial recurrence `Q_{n + 1} = M_n Q_n` for `kBonacciMismatchPoly`. -/
theorem kBonacciMismatchPoly_succ_eq_mulVec (k n : ℕ) (u : KBonacciMismatch k) :
    kBonacciMismatchPoly k (n + 1) u =
      ((kBonacciPolyMatrix k n).mulVec (kBonacciMismatchPoly k n)) u := by
  have hlhs : kBonacciMismatchPoly k (n + 1) u =
      tileWordPoly k n (kBonacciLift k (.mismatch u)) := by
    dsimp only [kBonacciMismatchPoly, tileWordPoly]
    rw [iterate_succ_apply, applyWord_singleton]
  rw [hlhs, tileWordPoly_eq_sum, Matrix.mulVec, dotProduct]
  simp only [kBonacciPolyMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  cases h : (kBonacciLift k (.mismatch u))[idx.1] with
  | coinc a => simp [tileSinglePoly]
  | mismatch v₀ => simp [tileSinglePoly]

/-- Single-mismatch transition identity: if `kBonacciLift k (.mismatch u)` equals
`[.coinc 0, .mismatch v]`, then `Q_{n + 1, u}(X) = X ^ |φ^n(0)| * Q_{n, v}(X)`. -/
theorem kBonacciMismatchPoly_succ_of_single {k : ℕ} {u v : KBonacciMismatch k}
    (hlift : kBonacciLift k (.mismatch u) =
      [.coinc ⟨0, Nat.zero_lt_of_lt u.two_le⟩, .mismatch v]) (n : ℕ) :
    kBonacciMismatchPoly k (n + 1) u =
      Polynomial.X ^
          ((applyWord (kBonacciSubst k))^[n] [⟨0, Nat.zero_lt_of_lt u.two_le⟩]).length *
        kBonacciMismatchPoly k n v := by
  have hlhs : kBonacciMismatchPoly k (n + 1) u =
      tileWordPoly k n (kBonacciLift k (.mismatch u)) := by
    dsimp only [kBonacciMismatchPoly, tileWordPoly]
    rw [iterate_succ_apply, applyWord_singleton]
  rw [hlhs, hlift, show [.coinc ⟨0, Nat.zero_lt_of_lt u.two_le⟩, KBonacciTile.mismatch v] =
      [.coinc ⟨0, Nat.zero_lt_of_lt u.two_le⟩] ++ [.mismatch v] from rfl,
    tileWordPoly_append, tileWordPoly_singleton, tileWordPoly_singleton]
  dsimp only [tileSinglePoly]
  obtain ⟨hfst, _⟩ := flatMap_iterate_kBonacciLift n [.coinc ⟨0, Nat.zero_lt_of_lt u.two_le⟩]
  simp only [List.map_singleton, List.flatMap_singleton, KBonacciTile.toPair_coinc] at hfst
  rw [hfst, zero_add]

/-- Nonzero entries of `kBonacciPolyMatrix k n` correspond to directed edges of
`kBonacciMismatchGraph k`. -/
theorem adj_of_kBonacciPolyMatrix_ne_zero {k n : ℕ} {u v : KBonacciMismatch k}
    (hne : kBonacciPolyMatrix k n u v ≠ 0) :
    (kBonacciMismatchGraph k).Adj u v := by
  rw [kBonacciMismatchGraph_adj]
  by_contra hnotmem
  apply hne
  rw [kBonacciPolyMatrix_apply]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs with heq
  · exact absurd (heq ▸ List.getElem_mem idx.2) hnotmem
  · rfl

private lemma exists_unique_fin_of_count_eq_one {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {a : α}, l.count a = 1 →
      ∃ i₀ : Fin l.length, l[i₀.1] = a ∧ ∀ i : Fin l.length, l[i.1] = a → i = i₀
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_cons_self] at h
      have hcnt0 : xs.count x = 0 := by omega
      have hnotmem : x ∉ xs := List.count_eq_zero.mp hcnt0
      refine ⟨⟨0, by simp⟩, rfl, fun i hi ↦ ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi
        exact absurd (hi ▸ List.getElem_mem j.2) hnotmem
    · simp only [List.count_cons, beq_iff_eq, hxa, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨j₀, hj₀, huniq⟩ := exists_unique_fin_of_count_eq_one h
      refine ⟨j₀.succ, by simpa using hj₀, fun i hi ↦ ?_⟩
      cases i using Fin.cases with
      | zero => exact absurd hi hxa
      | succ j =>
        simp only [Fin.val_succ, List.getElem_cons_succ] at hi
        exact congrArg Fin.succ (huniq j hi)

/-- Along the central-tile bijection `kBonacciCycleCover k`, every entry
`kBonacciPolyMatrix k n u (kBonacciCycleCover k u)` is a pure monomial `X ^ e`. -/
theorem exists_kBonacciPolyMatrix_cycleCover_eq_X_pow {k : ℕ} (n : ℕ) (u : KBonacciMismatch k) :
    ∃ e : ℕ, kBonacciPolyMatrix k n u (kBonacciCycleCover k u) = Polynomial.X ^ e := by
  obtain ⟨idx₀, hidx₀, huniq⟩ :=
    exists_unique_fin_of_count_eq_one (count_kBonacciCycleCover_eq_one u)
  refine ⟨((((applyWord (kBonacciLift k))^[n]
      ((kBonacciLift k (.mismatch u)).take idx₀.1)).map KBonacciTile.toPair).flatMap
    Prod.fst).length, ?_⟩
  rw [kBonacciPolyMatrix_apply, Finset.sum_eq_single idx₀]
  · simp only [hidx₀, ↓reduceIte]
  · intro idx _ hne
    split_ifs with heq
    · exact absurd (huniq idx heq) hne
    · rfl
  · intro hnotmem
    exact absurd (Finset.mem_univ idx₀) hnotmem

/-- Signed monomial determinant formula: `(kBonacciPolyMatrix k n).det = C ε * X ^ E` for some
`ε ∈ {1, -1}` and `E : ℕ`. -/
theorem exists_det_kBonacciPolyMatrix_eq_sign_X_pow (k n : ℕ) :
    ∃ (ε : ℤ) (E : ℕ), (ε = 1 ∨ ε = -1) ∧
      (kBonacciPolyMatrix k n).det = Polynomial.C ε * Polynomial.X ^ E := by
  let sEquiv : Equiv.Perm (KBonacciMismatch k) :=
    Equiv.ofBijective (kBonacciCycleCover k) (bijective_kBonacciCycleCover k)
  let σ₀ : Equiv.Perm (KBonacciMismatch k) := sEquiv.symm
  choose eFn heFn using exists_kBonacciPolyMatrix_cycleCover_eq_X_pow (k := k) n
  have hdet : (kBonacciPolyMatrix k n).det =
      Equiv.Perm.sign σ₀ • ∏ u : KBonacciMismatch k, kBonacciPolyMatrix k n (σ₀ u) u := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_single σ₀ (fun σ _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ σ₀) h)
    have hprod0 : ∏ u : KBonacciMismatch k, kBonacciPolyMatrix k n (σ u) u = 0 := by
      by_contra hprod_ne
      have hfac_ne : ∀ u : KBonacciMismatch k, kBonacciPolyMatrix k n (σ u) u ≠ 0 := fun u hu0 ↦
        hprod_ne (Finset.prod_eq_zero (Finset.mem_univ u) hu0)
      have hcov : CycleCover (kBonacciMismatchGraph k) σ.symm :=
        cycleCover_iff.mpr ⟨σ.symm.bijective, fun v ↦ by
          simpa using adj_of_kBonacciPolyMatrix_ne_zero (hfac_ne (σ.symm v))⟩
      have heq_fn := unique_cycleCover_eq_kBonacciCycleCover hcov
      have hσ_symm : σ.symm = sEquiv := Equiv.ext fun v ↦ congrFun heq_fn v
      apply hne
      calc σ = σ.symm.symm := rfl
        _ = sEquiv.symm := congrArg Equiv.symm hσ_symm
    rw [hprod0, smul_zero]
  have hprod : (∏ u : KBonacciMismatch k, kBonacciPolyMatrix k n (σ₀ u) u) =
      Polynomial.X ^ (∑ v : KBonacciMismatch k, eFn v) := by
    rw [← Equiv.prod_comp sEquiv]
    have h1 : (∏ v : KBonacciMismatch k, kBonacciPolyMatrix k n (σ₀ (sEquiv v)) (sEquiv v)) =
        ∏ v : KBonacciMismatch k, Polynomial.X ^ eFn v := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hσs : σ₀ (sEquiv v) = v := sEquiv.symm_apply_apply v
      have hs : sEquiv v = kBonacciCycleCover k v := rfl
      rw [hσs, hs, heFn v]
    rw [h1, Finset.prod_pow_eq_pow_sum]
  let ε : ℤ := (Equiv.Perm.sign σ₀ : ℤ)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> [left; right] <;> simp [ε, h]
  refine ⟨ε, ∑ v : KBonacciMismatch k, eFn v, hε, ?_⟩
  rw [hdet, hprod, Units.smul_def, zsmul_eq_mul]
  change (ε : ℤ[X]) * _ = _
  rcases hε with h1 | h1 <;> simp [h1]

/-- Explicit determinant witness at `k = 2`, `n = 0`: `(kBonacciPolyMatrix 2 0).det = - X ^ 2`,
exhibiting the `-1` permutation sign of `kBonacciCycleCover 2`. -/
theorem det_kBonacciPolyMatrix_two_zero :
    (kBonacciPolyMatrix 2 0).det = - Polynomial.X ^ 2 := by
  let u₀ : KBonacciMismatch 2 := ⟨-1, 0, 1, by right; omega⟩
  let u₁ : KBonacciMismatch 2 := ⟨1, 0, -1, by left; omega⟩
  have hu_cases : ∀ v : KBonacciMismatch 2, v = u₀ ∨ v = u₁ := fun v ↦ by
    rcases v.hvalid with h | h
    · right; ext <;> simp [u₁] <;> omega
    · left; ext <;> simp [u₀] <;> omega
  have hu_ne : u₀ ≠ u₁ := by intro h; have := congrArg KBonacciMismatch.a h; simp [u₀, u₁] at this
  let e : Fin 2 ≃ KBonacciMismatch 2 :=
    { toFun := fun i ↦ if i = 0 then u₀ else u₁
      invFun := fun v ↦ if v = u₀ then 0 else 1
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [hu_ne.symm]
      right_inv := fun v ↦ by rcases hu_cases v with rfl | rfl <;> simp [hu_ne.symm] }
  have hl₀ : kBonacciLift 2 (.mismatch u₀) = [.coinc 0, .mismatch u₁] := by
    rw [kBonacciLift_mismatch_lt_eq u₀ ⟨by decide, by decide⟩ rfl]
    have hp : kBonacciPalPair 2 1 0 = [.mismatch u₁] := by
      rw [kBonacciPalPair_of_gt (by decide)]
      have h10 : (⟨(1 : Fin 2).1 - 1, by omega⟩ : Fin 2) = 0 := rfl
      rw [h10, kBonacciPalPair_self]; rfl
    change [KBonacciTile.coinc 0] ++ kBonacciPalPair 2 1 0 = _
    rw [hp]; rfl
  have hl₁ : kBonacciLift 2 (.mismatch u₁) = [.coinc 0, .mismatch u₀] := by
    have hsw : u₀.swap = u₁ := by ext <;> simp [u₀, u₁]
    have hsw' : u₁.swap = u₀ := by ext <;> simp [u₀, u₁]
    have h := kBonacciLift_swap (.mismatch u₀)
    rw [KBonacciTile.swap_mismatch, hsw, hl₀] at h
    simpa [hsw'] using h
  have hM00 : kBonacciPolyMatrix 2 0 u₀ u₀ = 0 := by
    by_contra hne
    have hadj := (kBonacciMismatchGraph_adj u₀ u₀).mp (adj_of_kBonacciPolyMatrix_ne_zero hne)
    rw [hl₀] at hadj; simp [hu_ne] at hadj
  have hM11 : kBonacciPolyMatrix 2 0 u₁ u₁ = 0 := by
    by_contra hne
    have hadj := (kBonacciMismatchGraph_adj u₁ u₁).mp (adj_of_kBonacciPolyMatrix_ne_zero hne)
    rw [hl₁] at hadj; simp [hu_ne.symm] at hadj
  have hM01 : kBonacciPolyMatrix 2 0 u₀ u₁ = Polynomial.X := by
    rw [kBonacciPolyMatrix_apply]
    have hlen : (kBonacciLift 2 (.mismatch u₀)).length = 2 := by rw [hl₀]; rfl
    rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_two]
    simp [hl₀]
  have hM10 : kBonacciPolyMatrix 2 0 u₁ u₀ = Polynomial.X := by
    rw [kBonacciPolyMatrix_apply]
    have hlen : (kBonacciLift 2 (.mismatch u₁)).length = 2 := by rw [hl₁]; rfl
    rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_two]
    simp [hl₁]
  rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]
  have he0 : e 0 = u₀ := rfl
  have he1 : e 1 = u₁ := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he0, he1,
    hM00, hM01, hM10, hM11]
  ring

/-- For every `2 ≤ k`, `n : ℕ`, and `z : ℂ` with `z ≠ 0` and `z ≠ 1`, at least one mismatch tile
`m : KBonacciMismatch k` satisfies `Polynomial.aeval z (kBonacciMismatchPoly k n m) ≠ 0`. -/
theorem exists_kBonacciMismatchPoly_aeval_ne_zero {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ∃ m : KBonacciMismatch k, Polynomial.aeval z (kBonacciMismatchPoly k n m) ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨⟨-1, 0, 1, by right; omega⟩, ?_⟩
    rw [kBonacciMismatchPoly_zero_init hk, map_sub, Polynomial.aeval_X, map_one]
    exact sub_ne_zero.mpr hz1
  | succ n ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    by_contra! hall
    let A : Matrix (KBonacciMismatch k) (KBonacciMismatch k) ℂ :=
      (kBonacciPolyMatrix k n).map (Polynomial.aeval z)
    let v : KBonacciMismatch k → ℂ := fun m ↦ Polynomial.aeval z (kBonacciMismatchPoly k n m)
    have hAv : A.mulVec v = 0 := by
      ext u
      have hrec := congrArg (Polynomial.aeval z) (kBonacciMismatchPoly_succ_eq_mulVec k n u)
      rw [hall u, Matrix.mulVec, dotProduct, map_sum] at hrec
      simpa [A, v, Matrix.mulVec, dotProduct, map_mul] using hrec.symm
    obtain ⟨ε, E, hε, hdetP⟩ := exists_det_kBonacciPolyMatrix_eq_sign_X_pow k n
    have hdetA : A.det ≠ 0 := by
      have hmap : A.det = Polynomial.aeval z (kBonacciPolyMatrix k n).det := by
        change ((Polynomial.aeval z).toRingHom.mapMatrix (kBonacciPolyMatrix k n)).det = _
        exact ((Polynomial.aeval z).toRingHom.map_det (kBonacciPolyMatrix k n)).symm
      rw [hmap, hdetP, map_mul, map_pow, Polynomial.aeval_C, eq_intCast, Polynomial.aeval_X]
      have hε_ne : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      exact mul_ne_zero hε_ne (pow_ne_zero E hz0)
    have hv0 : v = 0 := by
      rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdetA),
        ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
    exact hm₀ (congrFun hv0 m₀)

/-- Non-vanishing of the `k`-bonacci mismatch polynomial vector at `β⁻¹` for every `2 ≤ k`,
`n : ℕ`, and `β : ℂ` with `β ≠ 0` and `β ≠ 1`. -/
theorem exists_kBonacciMismatchPoly_aeval_inv_ne_zero {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) :
    ∃ m : KBonacciMismatch k, Polynomial.aeval β⁻¹ (kBonacciMismatchPoly k n m) ≠ 0 :=
  exists_kBonacciMismatchPoly_aeval_ne_zero hk n (inv_ne_zero hβ0) (inv_ne_one.mpr hβ1)

end PolyMatrixAndDeterminant

/-! ### 3. Tribonacci Counterexample to Uniform All-`n` Non-Vanishing -/

section TribonacciUniformCounterexample

private noncomputable def tribonacciRootPoly : ℤ[X] :=
  1 + Polynomial.X - Polynomial.X ^ 4 + Polynomial.X ^ 7 + Polynomial.X ^ 8

private lemma kBonacciMismatchPoly_tribonacci_two_a6 :
    kBonacciMismatchPoly 3 2 ⟨-1, 1, 2, by right; omega⟩ =
      Polynomial.X ^ 3 * (1 - Polynomial.X) * tribonacciRootPoly := by
  rw [kBonacciMismatchPoly_eq_iterate_subst, toPair_tribonacci_neg_one_one_two,
    ← tribonacciSubst_def]
  simp only [iterate_succ_apply', iterate_zero_apply, applyWord_cons, applyWord_nil,
    tribonacciSubst_zero, tribonacciSubst_one, tribonacciSubst_two, List.cons_append,
    List.nil_append, wordPairDiffPoly_cons_cons, wordPairDiffPoly_nil_left,
    tribonacciRootPoly]
  norm_num
  ring

private lemma tribonacci_single_lifts :
    kBonacciLift 3 (.mismatch ⟨0, 1, 2, by right; omega⟩) =
      [.coinc 0, .mismatch ⟨2, 1, -1, by left; omega⟩] ∧
    kBonacciLift 3 (.mismatch ⟨-1, 0, 1, by right; omega⟩) =
      [.coinc 0, .mismatch ⟨0, 1, 2, by right; omega⟩] ∧
    kBonacciLift 3 (.mismatch ⟨2, 0, -1, by left; omega⟩) =
      [.coinc 0, .mismatch ⟨-1, 0, 1, by right; omega⟩] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kBonacciLift_mismatch_lt_eq _ ⟨by decide, by decide⟩ rfl]
    have hp : kBonacciPalPair 3 2 1 = [.mismatch ⟨2, 1, -1, by left; omega⟩] := by
      rw [kBonacciPalPair_of_gt (by decide)]
      have h21 : (⟨(2 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 1 := rfl
      rw [h21, kBonacciPalPair_self]; rfl
    change [KBonacciTile.coinc 0] ++ kBonacciPalPair 3 2 1 = _
    rw [hp]; rfl
  · rw [kBonacciLift_mismatch_lt_lt _ ⟨by decide, by decide⟩ (by decide)]; rfl
  · rw [kBonacciLift_mismatch_gt_eq _ ⟨by decide, by decide⟩ rfl]
    have hp : kBonacciPalPair 3 0 1 = [.mismatch ⟨-1, 0, 1, by right; omega⟩] := by
      rw [kBonacciPalPair_of_lt (by decide)]
      have h10 : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
      rw [h10, kBonacciPalPair_self]; rfl
    change [KBonacciTile.coinc 0] ++ kBonacciPalPair 3 0 1 = _
    rw [hp]; rfl

/-- Real algebraic Tribonacci counterexample to uniform all-`n` non-vanishing: there exists a real
`ℚ`-algebraic complex number `β` with `1 < ‖β‖` such that every mismatch tile
`m : KBonacciMismatch 3` has `Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 n m) = 0` for some
`n ∈ {2, 3, 4, 5}`. -/
theorem exists_real_algebraic_tribonacci_all_tiles_vanish :
    ∃ β : ℂ, β.im = 0 ∧ IsAlgebraic ℚ β ∧ 1 < ‖β‖ ∧
      ∀ m : KBonacciMismatch 3, ∃ n ∈ ({2, 3, 4, 5} : Finset ℕ),
        Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 n m) = 0 := by
  let fR : ℝ[X] := Polynomial.map (algebraMap ℤ ℝ) tribonacciRootPoly
  have hfR_def : fR = 1 + Polynomial.X - Polynomial.X ^ 4 + Polynomial.X ^ 7 + Polynomial.X ^ 8 :=
    by simp [fR, tribonacciRootPoly]
  have hlo : fR.eval (-4 / 5 : ℝ) < 0 := by rw [hfR_def]; norm_num
  have hhi : (0 : ℝ) < fR.eval (0 : ℝ) := by rw [hfR_def]; norm_num
  have hmem0 : (0 : ℝ) ∈ Set.Icc (fR.eval (-4 / 5 : ℝ)) (fR.eval (0 : ℝ)) := ⟨hlo.le, hhi.le⟩
  obtain ⟨x₀, ⟨hx₀_ge, hx₀_le⟩, hx₀_eval⟩ :=
    intermediate_value_Icc (by norm_num : (-4 / 5 : ℝ) ≤ 0) fR.continuous.continuousOn hmem0
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by rw [h0] at hx₀_eval; linarith
  have hx₀_lt : x₀ < 0 := lt_of_le_of_ne hx₀_le hx₀_ne
  let β : ℂ := ((x₀⁻¹ : ℝ) : ℂ)
  have hβ_ne : β ≠ 0 := by
    simp only [β, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact hx₀_ne
  have hβ_inv : β⁻¹ = ((x₀ : ℝ) : ℂ) := by
    simp [β, ← Complex.ofReal_inv]
  have hR_inv : Polynomial.aeval β⁻¹ tribonacciRootPoly = 0 := by
    have hx₀_eq : (1 : ℝ) + x₀ - x₀ ^ 4 + x₀ ^ 7 + x₀ ^ 8 = 0 := by
      simpa [hfR_def] using hx₀_eval
    rw [hβ_inv, tribonacciRootPoly]
    simp only [map_add, map_sub, map_one, map_pow, Polynomial.aeval_X]
    exact_mod_cast hx₀_eq
  have hβ_norm : 1 < ‖β‖ := by
    rw [show ‖β‖ = |x₀⁻¹| by simp [β], abs_inv, abs_of_neg hx₀_lt]
    have hpos : 0 < -x₀ := by linarith
    have hle : -x₀ ≤ 4 / 5 := by linarith
    calc (1 : ℝ) < (4 / 5 : ℝ)⁻¹ := by norm_num
      _ ≤ (-x₀)⁻¹ := inv_anti₀ hpos hle
  have hβ_alg : IsAlgebraic ℚ β := by
    let fQ : ℚ[X] := 1 + Polynomial.X - Polynomial.X ^ 4 + Polynomial.X ^ 7 + Polynomial.X ^ 8
    have hfQ_ne : fQ ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0
      simp [fQ] at hc
    refine ⟨fQ, hfQ_ne, ?_⟩
    have hR0 : (1 : ℂ) + β⁻¹ - (β⁻¹) ^ 4 + (β⁻¹) ^ 7 + (β⁻¹) ^ 8 = 0 := by
      simpa [tribonacciRootPoly] using hR_inv
    simp only [fQ, map_add, map_sub, map_one, map_pow, Polynomial.aeval_X]
    calc (1 : ℂ) + β - β ^ 4 + β ^ 7 + β ^ 8
        = β ^ 8 * (1 + β⁻¹ - (β⁻¹) ^ 4 + (β⁻¹) ^ 7 + (β⁻¹) ^ 8) := by
          field_simp [hβ_ne]
          ring
      _ = 0 := by rw [hR0, mul_zero]
  refine ⟨β, Complex.ofReal_im _, hβ_alg, hβ_norm, ?_⟩
  let a6 : KBonacciMismatch 3 := ⟨-1, 1, 2, by right; omega⟩
  let a7 : KBonacciMismatch 3 := ⟨2, 1, -1, by left; omega⟩
  let a4 : KBonacciMismatch 3 := ⟨0, 1, 2, by right; omega⟩
  let a5 : KBonacciMismatch 3 := ⟨2, 1, 0, by left; omega⟩
  let a0 : KBonacciMismatch 3 := ⟨-1, 0, 1, by right; omega⟩
  let a1 : KBonacciMismatch 3 := ⟨1, 0, -1, by left; omega⟩
  let a3 : KBonacciMismatch 3 := ⟨2, 0, -1, by left; omega⟩
  let a2 : KBonacciMismatch 3 := ⟨-1, 0, 2, by right; omega⟩
  obtain ⟨hl4, hl0, hl3⟩ := tribonacci_single_lifts
  have hv6 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 2 a6) = 0 := by
    rw [kBonacciMismatchPoly_tribonacci_two_a6, map_mul, hR_inv, mul_zero]
  have hv7 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 2 a7) = 0 := by
    have hs : a6.swap = a7 := by ext <;> simp [a6, a7]
    rw [← hs, kBonacciMismatchPoly_swap, map_neg, hv6, neg_zero]
  have hv4 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 3 a4) = 0 := by
    rw [kBonacciMismatchPoly_succ_of_single hl4 2, map_mul, hv7, mul_zero]
  have hv5 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 3 a5) = 0 := by
    have hs : a4.swap = a5 := by ext <;> simp [a4, a5]
    rw [← hs, kBonacciMismatchPoly_swap, map_neg, hv4, neg_zero]
  have hv0 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 4 a0) = 0 := by
    rw [kBonacciMismatchPoly_succ_of_single hl0 3, map_mul, hv4, mul_zero]
  have hv1 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 4 a1) = 0 := by
    have hs : a0.swap = a1 := by ext <;> simp [a0, a1]
    rw [← hs, kBonacciMismatchPoly_swap, map_neg, hv0, neg_zero]
  have hv3 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 5 a3) = 0 := by
    rw [kBonacciMismatchPoly_succ_of_single hl3 4, map_mul, hv0, mul_zero]
  have hv2 : Polynomial.aeval β⁻¹ (kBonacciMismatchPoly 3 5 a2) = 0 := by
    have hs : a3.swap = a2 := by ext <;> simp [a3, a2]
    rw [← hs, kBonacciMismatchPoly_swap, map_neg, hv3, neg_zero]
  intro m
  rcases m.hvalid with ⟨hc, h1, h2, ha⟩ | ⟨ha, h1, h2, hc⟩
  · have hcases : (m.a = 1 ∧ m.b = 0 ∧ m.c = -1) ∨ (m.a = 2 ∧ m.b = 0 ∧ m.c = -1) ∨
        (m.a = 2 ∧ m.b = 1 ∧ m.c = -1) ∨ (m.a = 2 ∧ m.b = 1 ∧ m.c = 0) := by omega
    rcases hcases with ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩
    · refine ⟨4, by simp, ?_⟩
      rw [show m = a1 by ext <;> simp [a1, ha', hb', hc']]; exact hv1
    · refine ⟨5, by simp, ?_⟩
      rw [show m = a3 by ext <;> simp [a3, ha', hb', hc']]; exact hv3
    · refine ⟨2, by simp, ?_⟩
      rw [show m = a7 by ext <;> simp [a7, ha', hb', hc']]; exact hv7
    · refine ⟨3, by simp, ?_⟩
      rw [show m = a5 by ext <;> simp [a5, ha', hb', hc']]; exact hv5
  · have hcases : (m.a = -1 ∧ m.b = 0 ∧ m.c = 1) ∨ (m.a = -1 ∧ m.b = 0 ∧ m.c = 2) ∨
        (m.a = -1 ∧ m.b = 1 ∧ m.c = 2) ∨ (m.a = 0 ∧ m.b = 1 ∧ m.c = 2) := by omega
    rcases hcases with ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩
    · refine ⟨4, by simp, ?_⟩
      rw [show m = a0 by ext <;> simp [a0, ha', hb', hc']]; exact hv0
    · refine ⟨5, by simp, ?_⟩
      rw [show m = a2 by ext <;> simp [a2, ha', hb', hc']]; exact hv2
    · refine ⟨2, by simp, ?_⟩
      rw [show m = a6 by ext <;> simp [a6, ha', hb', hc']]; exact hv6
    · refine ⟨3, by simp, ?_⟩
      rw [show m = a4 by ext <;> simp [a4, ha', hb', hc']]; exact hv4

end TribonacciUniformCounterexample

end Papers.arxiv_2405_05279
