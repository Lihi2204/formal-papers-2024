module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ron Ofir and Michael Margaliot, "Multiplicative and additive compounds via Kronecker products and
Kronecker sums", arXiv:2401.02100, https://arxiv.org/abs/2401.02100. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.PiLex
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Lexicographical Sequence Indexing and Kronecker/Compound Bridges

This module formalizes the lexicographically ordered sequence spaces $R(n, k)$ (`Fin k → Fin n`)
and $Q(n, k)$ (`Fin k ↪o Fin n`), their 1-based lexicographical index maps $\mathrm{ind}^R_{n,k}$
and $\mathrm{ind}^Q_{n,k}$ (Appendix, `\eqref{eq:indR}`,
`\eqref{eq:indQ_rec}`, `\eqref{eq:indq1}`), the repaired non-recursive closed form for
$\mathrm{ind}^Q_{n,k}$ together with a counterexample to `\eqref{eq:indQ_nonrec}`, and the
canonical coordinate bridges to `Matrix.compound`, `Matrix.kronecker`, `Matrix.kroneckerSum`, and
`Matrix.kroneckerPower`.

## Main declarations

* `Papers.arxiv_2401_02100.indRZero`, `Papers.arxiv_2401_02100.indR`, `indR_eq_sum`:
  base-`n` lexicographical bijection `(Fin k → Fin n) ≃ Fin (n ^ k)` and 1-based index formula.
* `Papers.arxiv_2401_02100.indR_id_mul`: explicit formula `indR n n id * (n - 1)^2 = n^n - n` for
  `2 ≤ n`.
* `Papers.arxiv_2401_02100.indQZero`, `Papers.arxiv_2401_02100.indQ`, `indQ_one`, `indQ_rec`:
  lexicographical order bijection `(Fin k ↪o Fin n) ≃ Fin (n.choose k)` and recursive index
  formula.
* `Papers.arxiv_2401_02100.indQ_eq_sum`, `indQ_nonrec_two`, `indQ_nonrec_counterexample`:
  repaired non-recursive closed form for `indQ` and concrete $n = 4, k = 3$ counterexample to the
  stated closed form `\eqref{eq:indQ_nonrec}`.
* `Papers.arxiv_2401_02100.compoundLex`, `kroneckerLex`, `kroneckerPowerLex`,
  `kroneckerSumLex`, `kroneckerSumPower`, `kronVec`:
  lexicographically indexed multiplicative compound, Kronecker product, Kronecker power, Kronecker
  sum, `k`-th Kronecker sum, and Kronecker product of vectors.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (`\label{sec:main}` setup, L156–175): `indR`, `indQ`, and concrete `n = 3, k = 2`
  evaluations `indR_three_two_witness` and `indQ_three_two_witness`.
* Section 2.2–2.3 (`\eqref{eq:def_k_kron_sum}`, L437–600): `kroneckerLex`, `kroneckerPowerLex`,
  `kroneckerSumLex`, `kroneckerSumPower`, and `kronVec`.
* Appendix (`\label{lemma:index_R}`, `\eqref{eq:indR}`, `\eqref{eq:indq1}`, `\eqref{eq:indQ_rec}`,
  `\eqref{eq:indQ_nonrec}`): `indR_eq_sum`, `indR_id_mul`, `indQ_one`, `indQ_rec`,
  `indQ_eq_sum`, `indQ_nonrec_two`, `indQ_nonrec_counterexample`.

## Formalization Notes

* `\eqref{eq:indQ_nonrec}` in the Appendix writes `\sum_{\ell=1}^{j-1} i_\ell` and
  `\sum_{\ell=1}^j i_\ell` in place of `i_{j-1}` and `i_j`, and subtracts `i_j` for each `j`
  rather than `i_{k-1}` once. This agrees for `k = 2` (`indQ_nonrec_two`) but fails for
  `n = 4, k = 3` (`indQ_nonrec_counterexample`); the repaired formula is proved in `indQ_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02100

open scoped Matrix Kronecker

/-! ### 1. Base-`n` lexicographical indexing `R(n, k)` -/

section IndR

/-- Zero-based base-`n` lexicographical index of a `k`-tuple `u : Fin k → Fin n`. -/
def indRFun (n k : ℕ) (u : Fin k → Fin n) : ℕ :=
  ∑ ℓ : Fin k, (u ℓ : ℕ) * n ^ (k - 1 - ℓ)

/-- Definitional expansion of `Papers.arxiv_2401_02100.indRFun`. -/
theorem indRFun_def (n k : ℕ) (u : Fin k → Fin n) :
    indRFun n k u = ∑ ℓ : Fin k, (u ℓ : ℕ) * n ^ (k - 1 - ℓ) :=
  rfl

@[simp]
theorem indRFun_zero (n : ℕ) (u : Fin 0 → Fin n) : indRFun n 0 u = 0 := by
  simp [indRFun]

/-- Splitting off the leading coordinate of `indRFun`. -/
theorem indRFun_succ (n k : ℕ) (u : Fin (k + 1) → Fin n) :
    indRFun n (k + 1) u = (u 0 : ℕ) * n ^ k + indRFun n k (Fin.tail u) := by
  rw [indRFun, Fin.sum_univ_succ, indRFun]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Fin.val_succ, Fin.tail]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hk : k - (i.val + 1) = k - 1 - i.val := by omega
  rw [hk]

/-- Appending a trailing coordinate multiplies `indRFun` by `n` and adds the coordinate. -/
theorem indRFun_snoc (n k : ℕ) (u : Fin k → Fin n) (x : Fin n) :
    indRFun n (k + 1) (Fin.snoc u x) = indRFun n k u * n + (x : ℕ) := by
  rw [indRFun, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last, Nat.add_sub_cancel,
    Nat.sub_self, pow_zero, mul_one, indRFun, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.val_castSucc, mul_assoc, ← pow_succ]
  have h1 : k - i.val = (k - 1 - i.val) + 1 := by omega
  rw [h1]

theorem indRFun_lt (n k : ℕ) (u : Fin k → Fin n) : indRFun n k u < n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [indRFun_succ, pow_succ']
    have hu0 : (u 0 : ℕ) + 1 ≤ n := (u 0).isLt
    have htail : indRFun n k (Fin.tail u) < n ^ k := ih (Fin.tail u)
    calc
      (u 0 : ℕ) * n ^ k + indRFun n k (Fin.tail u)
        < (u 0 : ℕ) * n ^ k + n ^ k := Nat.add_lt_add_left htail _
      _ = ((u 0 : ℕ) + 1) * n ^ k := by ring
      _ ≤ n * n ^ k := Nat.mul_le_mul_right _ hu0

private lemma toLex_fin_succ_lt_iff {α : Type*} [LT α] {k : ℕ} (u v : Fin (k + 1) → α) :
    toLex u < toLex v ↔ u 0 < v 0 ∨ (u 0 = v 0 ∧ toLex (Fin.tail u) < toLex (Fin.tail v)) := by
  constructor
  · rintro ⟨i, hi_eq, hi_lt⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi_lt
    | succ i' =>
      refine Or.inr ⟨hi_eq 0 (Fin.succ_pos i'), i', fun j hj ↦ ?_, hi_lt⟩
      exact hi_eq j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · rintro (h0 | ⟨h0, j, hj_eq, hj_lt⟩)
    · exact ⟨0, fun j hj ↦ False.elim (Fin.not_lt_zero j hj), h0⟩
    · refine ⟨j.succ, fun i hi ↦ ?_, hj_lt⟩
      cases i using Fin.cases with
      | zero => exact h0
      | succ i' => exact hj_eq i' (Fin.succ_lt_succ_iff.mp hi)

theorem indRFun_strictMono (n k : ℕ) :
    StrictMono (fun u : Lex (Fin k → Fin n) ↦ indRFun n k (ofLex u)) := by
  induction k with
  | zero =>
    intro u v huv
    have : ofLex u = ofLex v := funext fun i ↦ Fin.elim0 i
    exact False.elim (huv.ne (ofLex_inj.mp this))
  | succ k ih =>
    intro u v huv
    have huv' : toLex (ofLex u) < toLex (ofLex v) := huv
    rw [toLex_fin_succ_lt_iff] at huv'
    dsimp only
    rw [indRFun_succ, indRFun_succ]
    rcases huv' with hlt | ⟨heq, htail⟩
    · have h1 : indRFun n k (Fin.tail (ofLex u)) < n ^ k := indRFun_lt n k _
      have h2 : (ofLex u 0 : ℕ) + 1 ≤ (ofLex v 0 : ℕ) := hlt
      calc
        (ofLex u 0 : ℕ) * n ^ k + indRFun n k (Fin.tail (ofLex u))
          < (ofLex u 0 : ℕ) * n ^ k + n ^ k := Nat.add_lt_add_left h1 _
        _ = ((ofLex u 0 : ℕ) + 1) * n ^ k := by ring
        _ ≤ (ofLex v 0 : ℕ) * n ^ k := Nat.mul_le_mul_right _ h2
        _ ≤ (ofLex v 0 : ℕ) * n ^ k + indRFun n k (Fin.tail (ofLex v)) := Nat.le_add_right _ _
    · have hu0v0 : (ofLex u 0 : ℕ) = (ofLex v 0 : ℕ) := congrArg Fin.val heq
      rw [hu0v0]
      exact Nat.add_lt_add_left (ih htail) _

/-- The canonical order isomorphism `Lex (Fin k → Fin n) ≃o Fin (n ^ k)` given by base-`n`
expansion. -/
noncomputable def indRZeroOrderIso (n k : ℕ) : Lex (Fin k → Fin n) ≃o Fin (n ^ k) :=
  let f : Lex (Fin k → Fin n) → Fin (n ^ k) := fun u ↦ ⟨indRFun n k (ofLex u), indRFun_lt n k _⟩
  have hf_strict : StrictMono f := fun _ _ h ↦ Fin.mk_lt_mk.mpr (indRFun_strictMono n k h)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_strict.injective, by
        rw [Fintype.card_congr toLex.symm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin]⟩
  RelIso.ofSurjective ⟨⟨f, hf_strict.injective⟩, fun {a b} ↦ hf_strict.le_iff_le⟩ hf_bij.2

/-- The 0-based lexicographical bijection `(Fin k → Fin n) ≃ Fin (n ^ k)`. -/
noncomputable def indRZero (n k : ℕ) : (Fin k → Fin n) ≃ Fin (n ^ k) :=
  toLex.trans (indRZeroOrderIso n k).toEquiv

/-- Definitional expansion of `Papers.arxiv_2401_02100.indRZero`. -/
theorem indRZero_def (n k : ℕ) :
    indRZero n k = toLex.trans (indRZeroOrderIso n k).toEquiv :=
  rfl

@[simp]
theorem indRZero_val (n k : ℕ) (u : Fin k → Fin n) :
    (indRZero n k u : ℕ) = indRFun n k u := by
  rfl

@[simp]
theorem indRZero_lt_iff (n k : ℕ) (u v : Fin k → Fin n) :
    indRZero n k u < indRZero n k v ↔ toLex u < toLex v :=
  (indRZeroOrderIso n k).lt_iff_lt

theorem indRZero_snoc (n k : ℕ) (u : Fin k → Fin n) (x : Fin n) :
    indRZero n (k + 1) (Fin.snoc u x) =
      Fin.cast (pow_succ n k).symm (finProdFinEquiv (indRZero n k u, x)) := by
  ext
  simp [indRFun_snoc, finProdFinEquiv, add_comm, mul_comm]

theorem indRZero_one (n : ℕ) (u : Fin 1 → Fin n) :
    indRZero n 1 u = Fin.cast (pow_one n).symm (u 0) := by
  ext
  simp [indRFun]

/-- The 1-based lexicographical index $\mathrm{ind}^R_{n,k}(u)$ of `u : Fin k → Fin n` in
$R(n, k)$. -/
noncomputable def indR (n k : ℕ) (u : Fin k → Fin n) : ℕ :=
  (indRZero n k u : ℕ) + 1

/-- Definitional expansion of `Papers.arxiv_2401_02100.indR`. -/
theorem indR_def (n k : ℕ) (u : Fin k → Fin n) :
    indR n k u = (indRZero n k u : ℕ) + 1 :=
  rfl

/-- **Appendix Lemma (`\label{lemma:index_R}`, `\eqref{eq:indR}`).** The 1-based lexicographical
index of `(i_1, ..., i_k)` (represented 0-based by `u : Fin k → Fin n` with `i_ℓ = u ℓ + 1`) in
$R(n, k)$ equals `∑ ℓ : Fin k, (u ℓ : ℕ) * n ^ (k - 1 - ℓ) + 1`. -/
theorem indR_eq_sum (n k : ℕ) (u : Fin k → Fin n) :
    indR n k u = (∑ ℓ : Fin k, (u ℓ : ℕ) * n ^ (k - 1 - ℓ)) + 1 := by
  rw [indR_def, indRZero_val, indRFun_def]

/-- **Appendix `\eqref{eq:indR}` specialization for `(1, ..., n)`.** For any `n ≥ 2`, the 1-based
lexicographical index of the identity sequence `(1, ..., n)` in $R(n, n)$ satisfies
`indR n n id * (n - 1) ^ 2 = n ^ n - n`, and hence `indR n n id = (n ^ n - n) / (n - 1) ^ 2`. -/
theorem indR_id_mul {n : ℕ} (hn : 2 ≤ n) :
    indR n n id * (n - 1) ^ 2 = n ^ n - n := by
  have hsum : ∑ ℓ : Fin n, (ℓ : ℕ) * n ^ (n - 1 - ℓ) =
      ∑ j ∈ Finset.range n, (n - 1 - j) * n ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (n - 1 - j) * n ^ j) n]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hlt : (ℓ : ℕ) < n := ℓ.isLt
    have h1 : n - (ℓ.val + 1) = n - 1 - ℓ.val := by omega
    have h2 : n - 1 - (n - 1 - ℓ.val) = ℓ.val := by omega
    rw [h1, h2]
  have hz : (∑ j ∈ Finset.range n, (n - 1 - j) * n ^ j + 1) * (n - 1) ^ 2 = n ^ n - n := by
    zify [show 1 ≤ n by omega, show n ≤ n ^ n from Nat.le_self_pow (by omega) n]
    have h1 : ((∑ j ∈ Finset.range n, (n - 1 - j) * n ^ j + 1 : ℕ) : ℤ) =
        ∑ j ∈ Finset.range n, ((n : ℤ) - 1 - (j : ℤ)) * (n : ℤ) ^ j + 1 := by
      push_cast
      refine congrArg (· + 1) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
      have hsub : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - (j : ℤ) := by omega
      rw [hsub]
    have h1' : (∑ x ∈ Finset.range n, ((n - 1 - x : ℕ) : ℤ) * (n : ℤ) ^ x + 1) =
        ∑ j ∈ Finset.range n, ((n : ℤ) - 1 - (j : ℤ)) * (n : ℤ) ^ j + 1 := by
      simpa using h1
    rw [h1']
    clear h1 h1'
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    clear hn
    have hgeom : (∑ j ∈ Finset.range (m + 2), ((m + 2 : ℤ) ^ j)) * ((m + 2 : ℤ) - 1) =
        (m + 2 : ℤ) ^ (m + 2) - 1 := by
      simpa [mul_comm] using geom_sum_mul (m + 2 : ℤ) (m + 2)
    have hS : (∑ j ∈ Finset.range (m + 2), (j : ℤ) * (m + 2 : ℤ) ^ j) *
        ((m + 2 : ℤ) - 1) ^ 2 =
        ((m + 1 : ℤ) * (m + 2 : ℤ) ^ (m + 3) - (m + 2 : ℤ) * (m + 2 : ℤ) ^ (m + 2) +
          (m + 2 : ℤ)) := by
      have hid : ∑ j ∈ Finset.range (m + 2), (j : ℤ) * (m + 2 : ℤ) ^ j *
          ((m + 2 : ℤ) - 1) =
          (m + 1 : ℤ) * (m + 2 : ℤ) ^ (m + 2) -
            ∑ j ∈ Finset.range (m + 1), (m + 2 : ℤ) ^ (j + 1) := by
        have htel (x : ℤ) (N : ℕ) :
            ∑ j ∈ Finset.range (N + 1), ((j : ℤ) * x ^ (j + 1) - (j : ℤ) * x ^ j) =
              (N : ℤ) * x ^ (N + 1) - ∑ j ∈ Finset.range N, x ^ (j + 1) := by
          clear hgeom
          induction N with
          | zero => simp
          | succ k ihk =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ (n := k)]
            have hih : ∑ j ∈ Finset.range (k + 1), ((j : ℤ) * x ^ (j + 1) - (j : ℤ) * x ^ j) =
                (k : ℤ) * x ^ (k + 1) - ∑ j ∈ Finset.range k, x ^ (j + 1) := ihk
            rw [Finset.sum_range_succ] at hih
            rw [hih, Finset.sum_range_succ]
            push_cast
            ring
        have htel' := htel (m + 2 : ℤ) (m + 1)
        push_cast at htel'
        rw [← htel']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      calc
        (∑ j ∈ Finset.range (m + 2), (j : ℤ) * (m + 2 : ℤ) ^ j) *
            ((m + 2 : ℤ) - 1) ^ 2
          = (∑ j ∈ Finset.range (m + 2),
              (j : ℤ) * (m + 2 : ℤ) ^ j * ((m + 2 : ℤ) - 1)) * ((m + 2 : ℤ) - 1) := by
            rw [← Finset.sum_mul]
            ring
        _ = ((m + 1 : ℤ) * (m + 2 : ℤ) ^ (m + 2) -
              ∑ j ∈ Finset.range (m + 1), (m + 2 : ℤ) ^ (j + 1)) * ((m + 2 : ℤ) - 1) := by
            rw [hid]
        _ = (m + 1 : ℤ) * (m + 2 : ℤ) ^ (m + 2) * ((m + 2 : ℤ) - 1) -
              (m + 2 : ℤ) * ((∑ j ∈ Finset.range (m + 1), (m + 2 : ℤ) ^ j) *
                ((m + 2 : ℤ) - 1)) := by
            simp_rw [pow_succ', ← Finset.mul_sum]
            ring
        _ = (m + 1 : ℤ) * (m + 2 : ℤ) ^ (m + 2) * ((m + 2 : ℤ) - 1) -
              (m + 2 : ℤ) * ((m + 2 : ℤ) ^ (m + 1) - 1) := by
            have hg : (∑ j ∈ Finset.range (m + 1), (m + 2 : ℤ) ^ j) * ((m + 2 : ℤ) - 1) =
                (m + 2 : ℤ) ^ (m + 1) - 1 := by
              simpa [mul_comm] using geom_sum_mul (m + 2 : ℤ) (m + 1)
            rw [hg]
        _ = (m + 1 : ℤ) * (m + 2 : ℤ) ^ (m + 3) -
              (m + 2 : ℤ) * (m + 2 : ℤ) ^ (m + 2) + (m + 2 : ℤ) := by
            ring
    have hlin : ∑ j ∈ Finset.range (m + 2),
        (((m + 2 : ℕ) : ℤ) - 1 - j) * ((m + 2 : ℕ) : ℤ) ^ j =
        (m + 1 : ℤ) * (∑ j ∈ Finset.range (m + 2), (m + 2 : ℤ) ^ j) -
          ∑ j ∈ Finset.range (m + 2), (j : ℤ) * (m + 2 : ℤ) ^ j := by
      have hterm : ∀ j ∈ Finset.range (m + 2),
          (((m + 2 : ℕ) : ℤ) - 1 - (j : ℤ)) * ((m + 2 : ℕ) : ℤ) ^ j =
            (m + 1 : ℤ) * (m + 2 : ℤ) ^ j - (j : ℤ) * (m + 2 : ℤ) ^ j := by
        intro j _
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin]
    push_cast
    calc
      ((m + 1 : ℤ) * ∑ j ∈ Finset.range (m + 2), (m + 2 : ℤ) ^ j -
          ∑ j ∈ Finset.range (m + 2), (j : ℤ) * (m + 2 : ℤ) ^ j + 1) *
          ((m + 2 : ℤ) - 1) ^ 2
        = (m + 1 : ℤ) * ((∑ j ∈ Finset.range (m + 2), (m + 2 : ℤ) ^ j) *
            ((m + 2 : ℤ) - 1)) * ((m + 2 : ℤ) - 1) -
          (∑ j ∈ Finset.range (m + 2), (j : ℤ) * (m + 2 : ℤ) ^ j) *
            ((m + 2 : ℤ) - 1) ^ 2 + ((m + 2 : ℤ) - 1) ^ 2 := by ring
      _ = (m + 1 : ℤ) * ((m + 2 : ℤ) ^ (m + 2) - 1) * ((m + 2 : ℤ) - 1) -
            ((m + 1 : ℤ) * (m + 2 : ℤ) ^ (m + 3) - (m + 2 : ℤ) * (m + 2 : ℤ) ^ (m + 2) +
              (m + 2 : ℤ)) + ((m + 2 : ℤ) - 1) ^ 2 := by rw [hgeom, hS]
      _ = (m + 2 : ℤ) ^ (m + 2) - (m + 2 : ℤ) := by ring
  rw [indR_eq_sum]
  dsimp only [id_eq]
  rw [hsum]
  exact hz

/-- Division form of `Papers.arxiv_2401_02100.indR_id_mul` for `2 ≤ n`. -/
theorem indR_id_eq_div {n : ℕ} (hn : 2 ≤ n) :
    indR n n id = (n ^ n - n) / (n - 1) ^ 2 := by
  have hpos : 0 < (n - 1) ^ 2 := Nat.pow_pos (by omega)
  rw [← indR_id_mul hn, Nat.mul_div_cancel _ hpos]

end IndR

/-! ### 2. Lexicographical indexing `Q(n, k)` of increasing sequences -/

section IndQ

/-- The canonical lexicographical bijection `(Fin k ↪o Fin n) ≃ Fin (n.choose k)` induced by
the lexicographical linear order on `(Fin k → Fin n)`. -/
noncomputable def indQZero (n k : ℕ) : (Fin k ↪o Fin n) ≃ Fin (n.choose k) :=
  let instLO : LinearOrder (Fin k ↪o Fin n) :=
    LinearOrder.lift' (fun α : Fin k ↪o Fin n ↦ toLex (α : Fin k → Fin n))
      (fun _ _ h ↦ RelEmbedding.ext (congr_fun (ofLex_inj.mp h)))
  (@Fintype.orderIsoFinOfCardEq (Fin k ↪o Fin n) instLO _ (n.choose k)
    (by rw [Fintype.card_congr Set.powersetCard.ofFinEmbEquiv, ← Nat.card_eq_fintype_card,
      Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin])).symm.toEquiv

/-- `indQZero n k` strictly preserves the lexicographical order on `Fin k ↪o Fin n`. -/
@[simp]
theorem indQZero_lt_iff (n k : ℕ) (α β : Fin k ↪o Fin n) :
    indQZero n k α < indQZero n k β ↔ toLex (α : Fin k → Fin n) < toLex (β : Fin k → Fin n) := by
  let instLO : LinearOrder (Fin k ↪o Fin n) :=
    LinearOrder.lift' (fun γ : Fin k ↪o Fin n ↦ toLex (γ : Fin k → Fin n))
      (fun _ _ h ↦ RelEmbedding.ext (congr_fun (ofLex_inj.mp h)))
  let iso : (Fin k ↪o Fin n) ≃o Fin (n.choose k) :=
    (@Fintype.orderIsoFinOfCardEq (Fin k ↪o Fin n) instLO _ (n.choose k)
      (by rw [Fintype.card_congr Set.powersetCard.ofFinEmbEquiv, ← Nat.card_eq_fintype_card,
        Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin])).symm
  exact iso.lt_iff_lt

/-- The 1-based lexicographical index $\mathrm{ind}^Q_{n,k}(\alpha)$ of an increasing sequence
$\alpha : \mathrm{Fin}\, k \hookrightarrow_o \mathrm{Fin}\, n$ in $Q(n, k)$. -/
noncomputable def indQ (n k : ℕ) (α : Fin k ↪o Fin n) : ℕ :=
  (indQZero n k α : ℕ) + 1

/-- Definitional expansion of `Papers.arxiv_2401_02100.indQ`. -/
theorem indQ_def (n k : ℕ) (α : Fin k ↪o Fin n) :
    indQ n k α = (indQZero n k α : ℕ) + 1 :=
  rfl

private lemma indQZero_val_eq_card_filter (n k : ℕ) (α : Fin k ↪o Fin n)
    [DecidablePred (fun β : Fin k ↪o Fin n ↦
      toLex (β : Fin k → Fin n) < toLex (α : Fin k → Fin n))] :
    (indQZero n k α : ℕ) =
      (Finset.univ.filter (fun β : Fin k ↪o Fin n ↦
        toLex (β : Fin k → Fin n) < toLex (α : Fin k → Fin n))).card := by
  have hbij :
      (Finset.univ.filter (fun β : Fin k ↪o Fin n ↦
        toLex (β : Fin k → Fin n) < toLex (α : Fin k → Fin n))).card =
      (Finset.univ.filter (fun r : Fin (n.choose k) ↦ r < indQZero n k α)).card := by
    refine Finset.card_bij (fun β _ ↦ indQZero n k β) ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      exact ⟨Finset.mem_univ _, (indQZero_lt_iff n k β α).mpr hβ.2⟩
    · intro β₁ _ β₂ _ h
      exact (indQZero n k).injective h
    · intro r hr
      rw [Finset.mem_filter] at hr
      refine ⟨(indQZero n k).symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (indQZero n k).apply_symm_apply r⟩
      rw [← indQZero_lt_iff, (indQZero n k).apply_symm_apply]
      exact hr.2
  have hset : Finset.univ.filter (fun r : Fin (n.choose k) ↦ r < indQZero n k α) =
      Finset.Iio (indQZero n k α) := by
    ext r
    simp
  rw [hbij, hset, Fin.card_Iio]

/-- **Appendix `\eqref{eq:indq1}`.** For $k = 1$, $\mathrm{ind}^Q_{n,1}(i_1) = i_1$ (in 0-based
coordinates, `(α 0 : ℕ) + 1`). -/
theorem indQ_one (n : ℕ) (α : Fin 1 ↪o Fin n) : indQ n 1 α = (α 0 : ℕ) + 1 := by
  classical
  rw [indQ_def, indQZero_val_eq_card_filter]
  congr 1
  have hcard_range : (Finset.range (α 0 : ℕ)).card = (α 0 : ℕ) := Finset.card_range _
  rw [← hcard_range]
  refine Finset.card_bij (fun β _ ↦ (β 0 : ℕ)) ?_ ?_ ?_
  · intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Finset.mem_range]
    have hlt := hβ.2
    rw [toLex_fin_succ_lt_iff] at hlt
    rcases hlt with h0 | ⟨_, htail⟩
    · exact h0
    · obtain ⟨i, _, _⟩ := htail
      exact Fin.elim0 i
  · intro β₁ _ β₂ _ h
    ext i
    fin_cases i
    exact h
  · intro m hm
    rw [Finset.mem_range] at hm
    have hmn : m < n := hm.trans (α 0).isLt
    let β : Fin 1 ↪o Fin n :=
      ⟨⟨fun _ ↦ ⟨m, hmn⟩, fun a b _ ↦ Subsingleton.elim a b⟩,
        fun {a b} ↦ by simp [Subsingleton.elim a b]⟩
    refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [toLex_fin_succ_lt_iff]
    exact Or.inl hm

/-- Shifting the tail of `α : Fin (k + 1) ↪o Fin n` by subtracting `(α 0 : ℕ) + 1` gives an order
embedding `Fin k ↪o Fin (n - (α 0 : ℕ) - 1)`. -/
def orderEmbTailShift {n k : ℕ} (α : Fin (k + 1) ↪o Fin n) :
    Fin k ↪o Fin (n - (α 0 : ℕ) - 1) where
  toFun j :=
    ⟨(α j.succ : ℕ) - (α 0 : ℕ) - 1, by
      have h1 : (α 0 : ℕ) < (α j.succ : ℕ) := α.strictMono (Fin.succ_pos j)
      have h2 : (α j.succ : ℕ) < n := (α j.succ).isLt
      omega⟩
  inj' a b h := by
    have ha : (α 0 : ℕ) < (α a.succ : ℕ) := α.strictMono (Fin.succ_pos a)
    have hb : (α 0 : ℕ) < (α b.succ : ℕ) := α.strictMono (Fin.succ_pos b)
    have hval := congrArg Fin.val h
    dsimp only at hval
    have hα : α a.succ = α b.succ := Fin.ext (by omega)
    exact Fin.succ_injective _ (α.injective hα)
  map_rel_iff' {a b} := by
    have ha : (α 0 : ℕ) < (α a.succ : ℕ) := α.strictMono (Fin.succ_pos a)
    have hb : (α 0 : ℕ) < (α b.succ : ℕ) := α.strictMono (Fin.succ_pos b)
    change ((α a.succ : ℕ) - (α 0 : ℕ) - 1 ≤ (α b.succ : ℕ) - (α 0 : ℕ) - 1) ↔ a ≤ b
    have hle : ((α a.succ : ℕ) - (α 0 : ℕ) - 1 ≤ (α b.succ : ℕ) - (α 0 : ℕ) - 1) ↔
        α a.succ ≤ α b.succ := by
      simp only [Fin.le_def]
      omega
    rw [hle, α.le_iff_le, Fin.succ_le_succ_iff]

@[simp]
theorem orderEmbTailShift_apply {n k : ℕ} (α : Fin (k + 1) ↪o Fin n) (j : Fin k) :
    (orderEmbTailShift α j : ℕ) = (α j.succ : ℕ) - (α 0 : ℕ) - 1 :=
  rfl

/-- Prepending `a₀ : Fin n` to `γ : Fin k ↪o Fin (n - a₀ - 1)` yields an order embedding
`Fin (k + 1) ↪o Fin n`. -/
private def orderEmbConsShift {n k : ℕ} (a₀ : Fin n) (γ : Fin k ↪o Fin (n - (a₀ : ℕ) - 1)) :
    Fin (k + 1) ↪o Fin n where
  toFun := Fin.cons a₀ (fun j ↦ ⟨(a₀ : ℕ) + 1 + (γ j : ℕ), by
    have hj : (γ j : ℕ) < n - (a₀ : ℕ) - 1 := (γ j).isLt
    omega⟩)
  inj' := by
    intro x y h
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ y' =>
        have hval := congrArg Fin.val h
        simp only [Fin.cons_zero, Fin.cons_succ] at hval
        omega
    | succ x' =>
      cases y using Fin.cases with
      | zero =>
        have hval := congrArg Fin.val h
        simp only [Fin.cons_zero, Fin.cons_succ] at hval
        omega
      | succ y' =>
        have hval := congrArg Fin.val h
        simp only [Fin.cons_succ] at hval
        have hγ : γ x' = γ y' := Fin.ext (by omega)
        exact congrArg Fin.succ (γ.injective hγ)
  map_rel_iff' {x y} := by
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => simp
      | succ y' =>
        change (a₀ : ℕ) ≤ (a₀ : ℕ) + 1 + (γ y' : ℕ) ↔ (0 : Fin (k + 1)) ≤ y'.succ
        simp only [Fin.zero_le, iff_true]
        omega
    | succ x' =>
      cases y using Fin.cases with
      | zero =>
        change (a₀ : ℕ) + 1 + (γ x' : ℕ) ≤ (a₀ : ℕ) ↔ x'.succ ≤ (0 : Fin (k + 1))
        simp only [not_le.mpr (Fin.succ_pos x'), iff_false, not_le]
        omega
      | succ y' =>
        change (a₀ : ℕ) + 1 + (γ x' : ℕ) ≤ (a₀ : ℕ) + 1 + (γ y' : ℕ) ↔ x'.succ ≤ y'.succ
        rw [Fin.succ_le_succ_iff]
        have hle : (a₀ : ℕ) + 1 + (γ x' : ℕ) ≤ (a₀ : ℕ) + 1 + (γ y' : ℕ) ↔ γ x' ≤ γ y' := by
          simp only [Fin.le_def]
          omega
        rw [hle, γ.le_iff_le]

private lemma card_orderEmb_ge (n k a₀ : ℕ) (ha₀ : a₀ ≤ n) :
    (Finset.univ.filter (fun β : Fin (k + 1) ↪o Fin n ↦ a₀ ≤ (β 0 : ℕ))).card =
      (n - a₀).choose (k + 1) := by
  have hcard : (n - a₀).choose (k + 1) = Fintype.card (Fin (k + 1) ↪o Fin (n - a₀)) := by
    rw [Fintype.card_congr Set.powersetCard.ofFinEmbEquiv, ← Nat.card_eq_fintype_card,
      Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard, Fintype.card]
  refine Finset.card_bij
    (fun β hβ ↦
      { toFun := fun j ↦ ⟨(β j : ℕ) - a₀, by
          have ha : a₀ ≤ (β j : ℕ) :=
            (Finset.mem_filter.mp hβ).2.trans (β.monotone (Fin.zero_le j))
          have hlt := (β j).isLt
          omega⟩
        inj' := fun j₁ j₂ hj ↦ by
          have ha : a₀ ≤ (β j₁ : ℕ) :=
            (Finset.mem_filter.mp hβ).2.trans (β.monotone (Fin.zero_le j₁))
          have hb : a₀ ≤ (β j₂ : ℕ) :=
            (Finset.mem_filter.mp hβ).2.trans (β.monotone (Fin.zero_le j₂))
          have hv := congrArg Fin.val hj
          dsimp only at hv
          exact β.injective (Fin.ext (by omega))
        map_rel_iff' := fun {j₁ j₂} ↦ by
          have ha : a₀ ≤ (β j₁ : ℕ) :=
            (Finset.mem_filter.mp hβ).2.trans (β.monotone (Fin.zero_le j₁))
          have hb : a₀ ≤ (β j₂ : ℕ) :=
            (Finset.mem_filter.mp hβ).2.trans (β.monotone (Fin.zero_le j₂))
          change ((β j₁ : ℕ) - a₀ ≤ (β j₂ : ℕ) - a₀) ↔ j₁ ≤ j₂
          have hle : ((β j₁ : ℕ) - a₀ ≤ (β j₂ : ℕ) - a₀) ↔ β j₁ ≤ β j₂ := by
            simp only [Fin.le_def]; omega
          rw [hle, β.le_iff_le] })
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro β₁ h₁ β₂ h₂ heq
    ext j
    have ha₁ : a₀ ≤ (β₁ j : ℕ) := (Finset.mem_filter.mp h₁).2.trans (β₁.monotone (Fin.zero_le j))
    have ha₂ : a₀ ≤ (β₂ j : ℕ) := (Finset.mem_filter.mp h₂).2.trans (β₂.monotone (Fin.zero_le j))
    have hv : (β₁ j : ℕ) - a₀ = (β₂ j : ℕ) - a₀ :=
      congrArg (fun γ : Fin (k + 1) ↪o Fin (n - a₀) ↦ (γ j : ℕ)) heq
    omega
  · intro γ _
    let β : Fin (k + 1) ↪o Fin n :=
      { toFun := fun j ↦ ⟨a₀ + (γ j : ℕ), by have := (γ j).isLt; omega⟩
        inj' := fun j₁ j₂ hj ↦ by
          have hv := congrArg Fin.val hj
          dsimp only at hv
          exact γ.injective (Fin.ext (by omega))
        map_rel_iff' := fun {j₁ j₂} ↦ by
          change (a₀ + (γ j₁ : ℕ) ≤ a₀ + (γ j₂ : ℕ)) ↔ j₁ ≤ j₂
          have hle : (a₀ + (γ j₁ : ℕ) ≤ a₀ + (γ j₂ : ℕ)) ↔ γ j₁ ≤ γ j₂ := by
            simp only [Fin.le_def]; omega
          rw [hle, γ.le_iff_le] }
    refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change a₀ ≤ a₀ + (γ 0 : ℕ)
      omega
    · ext j
      change (a₀ + (γ j : ℕ)) - a₀ = (γ j : ℕ)
      omega

private lemma card_orderEmb_lt (n k a₀ : ℕ) (ha₀ : a₀ ≤ n) :
    (Finset.univ.filter (fun β : Fin (k + 1) ↪o Fin n ↦ (β 0 : ℕ) < a₀)).card =
      n.choose (k + 1) - (n - a₀).choose (k + 1) := by
  have htot : (Finset.univ : Finset (Fin (k + 1) ↪o Fin n)).card = n.choose (k + 1) := by
    rw [Finset.card_univ, Fintype.card_congr Set.powersetCard.ofFinEmbEquiv,
      ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (k + 1) ↪o Fin n)))
    (p := fun β ↦ (β 0 : ℕ) < a₀)
  have hnot : (Finset.univ.filter (fun β : Fin (k + 1) ↪o Fin n ↦ ¬ (β 0 : ℕ) < a₀)).card =
      (n - a₀).choose (k + 1) := by
    simp_rw [not_lt]
    exact card_orderEmb_ge n k a₀ ha₀
  rw [htot, hnot] at hpart
  omega

/-- **Appendix Lemma (`\eqref{eq:indQ_rec}`).** For $k \ge 2$ (`k' + 2`) and any increasing sequence
$\alpha : \mathrm{Fin}\, (k' + 2) \hookrightarrow_o \mathrm{Fin}\, n$,
`indQ n (k' + 2) α = n.choose (k' + 2) - (n - (α 0 : ℕ)).choose (k' + 2) +
  indQ (n - (α 0 : ℕ) - 1) (k' + 1) (orderEmbTailShift α)`.
In 1-based notation with $i_1 = \alpha(0) + 1$, $n - \alpha(0) = n - i_1 + 1$ and
$n - \alpha(0) - 1 = n - i_1$. -/
theorem indQ_rec (n k : ℕ) (α : Fin (k + 2) ↪o Fin n) :
    indQ n (k + 2) α =
      n.choose (k + 2) - (n - (α 0 : ℕ)).choose (k + 2) +
        indQ (n - (α 0 : ℕ) - 1) (k + 1) (orderEmbTailShift α) := by
  classical
  rw [indQ_def, indQ_def, indQZero_val_eq_card_filter, indQZero_val_eq_card_filter]
  have hsplit :
      (Finset.univ.filter (fun β : Fin (k + 2) ↪o Fin n ↦
        toLex (β : Fin (k + 2) → Fin n) < toLex (α : Fin (k + 2) → Fin n))) =
      (Finset.univ.filter (fun β : Fin (k + 2) ↪o Fin n ↦ (β 0 : ℕ) < (α 0 : ℕ))) ∪
      (Finset.univ.filter (fun β : Fin (k + 2) ↪o Fin n ↦
        β 0 = α 0 ∧ toLex (Fin.tail (β : Fin (k + 2) → Fin n)) <
          toLex (Fin.tail (α : Fin (k + 2) → Fin n)))) := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact toLex_fin_succ_lt_iff (β : Fin (k + 2) → Fin n) (α : Fin (k + 2) → Fin n)
  have hdisj : Disjoint
      (Finset.univ.filter (fun β : Fin (k + 2) ↪o Fin n ↦ (β 0 : ℕ) < (α 0 : ℕ)))
      (Finset.univ.filter (fun β : Fin (k + 2) ↪o Fin n ↦
        β 0 = α 0 ∧ toLex (Fin.tail (β : Fin (k + 2) → Fin n)) <
          toLex (Fin.tail (α : Fin (k + 2) → Fin n)))) := by
    rw [Finset.disjoint_left]
    intro β h1 h2
    rw [Finset.mem_filter] at h1 h2
    have heq : (β 0 : ℕ) = (α 0 : ℕ) := congrArg Fin.val h2.2.1
    omega
  have h1 := card_orderEmb_lt n (k + 1) (α 0 : ℕ) (α 0).isLt.le
  have h2 :
      (Finset.univ.filter (fun β : Fin (k + 2) ↪o Fin n ↦
        β 0 = α 0 ∧ toLex (Fin.tail (β : Fin (k + 2) → Fin n)) <
          toLex (Fin.tail (α : Fin (k + 2) → Fin n)))).card =
      (Finset.univ.filter (fun γ : Fin (k + 1) ↪o Fin (n - (α 0 : ℕ) - 1) ↦
        toLex (γ : Fin (k + 1) → Fin (n - (α 0 : ℕ) - 1)) <
          toLex (orderEmbTailShift α : Fin (k + 1) → Fin (n - (α 0 : ℕ) - 1)))).card := by
    refine Finset.card_bij
      (fun β hβ ↦
        { toFun := fun j ↦
            ⟨(β j.succ : ℕ) - (α 0 : ℕ) - 1, by
              have h0 : (β 0 : ℕ) = (α 0 : ℕ) :=
                congrArg Fin.val (Finset.mem_filter.mp hβ).2.1
              have hlt : (β 0 : ℕ) < (β j.succ : ℕ) := β.strictMono (Fin.succ_pos j)
              have hlt2 : (β j.succ : ℕ) < n := (β j.succ).isLt
              omega⟩
          inj' := fun a b hab ↦ by
            have h0 : (β 0 : ℕ) = (α 0 : ℕ) :=
              congrArg Fin.val (Finset.mem_filter.mp hβ).2.1
            have ha : (α 0 : ℕ) < (β a.succ : ℕ) := h0 ▸ β.strictMono (Fin.succ_pos a)
            have hb : (α 0 : ℕ) < (β b.succ : ℕ) := h0 ▸ β.strictMono (Fin.succ_pos b)
            have hv := congrArg Fin.val hab
            dsimp only at hv
            exact Fin.succ_injective _ (β.injective (Fin.ext (by omega)))
          map_rel_iff' := fun {a b} ↦ by
            have h0 : (β 0 : ℕ) = (α 0 : ℕ) :=
              congrArg Fin.val (Finset.mem_filter.mp hβ).2.1
            have ha : (α 0 : ℕ) < (β a.succ : ℕ) := h0 ▸ β.strictMono (Fin.succ_pos a)
            have hb : (α 0 : ℕ) < (β b.succ : ℕ) := h0 ▸ β.strictMono (Fin.succ_pos b)
            change ((β a.succ : ℕ) - (α 0 : ℕ) - 1 ≤ (β b.succ : ℕ) - (α 0 : ℕ) - 1) ↔ a ≤ b
            have hle : ((β a.succ : ℕ) - (α 0 : ℕ) - 1 ≤ (β b.succ : ℕ) - (α 0 : ℕ) - 1) ↔
                β a.succ ≤ β b.succ := by
              simp only [Fin.le_def]; omega
            rw [hle, β.le_iff_le, Fin.succ_le_succ_iff] })
      ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨j, hj_eq, hj_lt⟩ := hβ.2.2
      refine ⟨j, fun i hi ↦ ?_, ?_⟩
      · have heqi : β i.succ = α i.succ := hj_eq i hi
        exact Fin.ext (by
          change (β i.succ : ℕ) - (α 0 : ℕ) - 1 = (α i.succ : ℕ) - (α 0 : ℕ) - 1
          rw [heqi])
      · have h0 : (β 0 : ℕ) = (α 0 : ℕ) := congrArg Fin.val hβ.2.1
        have hβj : (α 0 : ℕ) < (β j.succ : ℕ) := h0 ▸ β.strictMono (Fin.succ_pos j)
        have hαj : (α 0 : ℕ) < (α j.succ : ℕ) := α.strictMono (Fin.succ_pos j)
        change (β j.succ : ℕ) - (α 0 : ℕ) - 1 < (α j.succ : ℕ) - (α 0 : ℕ) - 1
        have hlt : (β j.succ : ℕ) < (α j.succ : ℕ) := hj_lt
        omega
    · intro β₁ h₁ β₂ h₂ heq
      ext x
      cases x using Fin.cases with
      | zero =>
        rw [(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1]
      | succ j =>
        have h0₁ : (β₁ 0 : ℕ) = (α 0 : ℕ) := congrArg Fin.val (Finset.mem_filter.mp h₁).2.1
        have h0₂ : (β₂ 0 : ℕ) = (α 0 : ℕ) := congrArg Fin.val (Finset.mem_filter.mp h₂).2.1
        have hb₁ : (α 0 : ℕ) < (β₁ j.succ : ℕ) := h0₁ ▸ β₁.strictMono (Fin.succ_pos j)
        have hb₂ : (α 0 : ℕ) < (β₂ j.succ : ℕ) := h0₂ ▸ β₂.strictMono (Fin.succ_pos j)
        have hv := congrArg (fun γ : Fin (k + 1) ↪o Fin (n - (α 0 : ℕ) - 1) ↦ (γ j : ℕ)) heq
        change (β₁ j.succ : ℕ) - (α 0 : ℕ) - 1 = (β₂ j.succ : ℕ) - (α 0 : ℕ) - 1 at hv
        omega
    · intro γ hγ
      rw [Finset.mem_filter] at hγ
      refine ⟨orderEmbConsShift (α 0) γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, ?_⟩
      · obtain ⟨j, hj_eq, hj_lt⟩ := hγ.2
        refine ⟨j, fun i hi ↦ ?_, ?_⟩
        · have hαi : (α 0 : ℕ) < (α i.succ : ℕ) := α.strictMono (Fin.succ_pos i)
          have heqi : γ i = orderEmbTailShift α i := hj_eq i hi
          have heqi_val : (γ i : ℕ) = (α i.succ : ℕ) - (α 0 : ℕ) - 1 := congrArg Fin.val heqi
          have hval : (orderEmbConsShift (α 0) γ i.succ : ℕ) = (α i.succ : ℕ) := by
            change (α 0 : ℕ) + 1 + (γ i : ℕ) = (α i.succ : ℕ)
            omega
          exact Fin.ext hval
        · have hαj : (α 0 : ℕ) < (α j.succ : ℕ) := α.strictMono (Fin.succ_pos j)
          have hγj : (γ j : ℕ) < (α j.succ : ℕ) - (α 0 : ℕ) - 1 := hj_lt
          change (α 0 : ℕ) + 1 + (γ j : ℕ) < (α j.succ : ℕ)
          omega
      · ext j
        change ((α 0 : ℕ) + 1 + (γ j : ℕ)) - (α 0 : ℕ) - 1 = (γ j : ℕ)
        omega
  have hsum :
      (Finset.univ.filter (fun β : Fin (k + 2) ↪o Fin n ↦
        toLex (β : Fin (k + 2) → Fin n) < toLex (α : Fin (k + 2) → Fin n))).card =
      n.choose (k + 2) - (n - (α 0 : ℕ)).choose (k + 2) +
        (Finset.univ.filter (fun γ : Fin (k + 1) ↪o Fin (n - (α 0 : ℕ) - 1) ↦
          toLex (γ : Fin (k + 1) → Fin (n - (α 0 : ℕ) - 1)) <
            toLex (orderEmbTailShift α : Fin (k + 1) → Fin (n - (α 0 : ℕ) - 1)))).card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj, h1, h2]
  rw [hsum]
  omega

private def indQSummand (k n : ℕ) (α : Fin (k + 1) ↪o Fin n) (j : Fin k) : ℕ :=
  (n - (if _ : (j : ℕ) = 0 then 0 else (α ⟨j - 1, by omega⟩ : ℕ) + 1)).choose (k + 1 - j) -
    (n - (α ⟨j, by omega⟩ : ℕ)).choose (k + 1 - j)

private lemma indQSummand_zero (k n : ℕ) (α : Fin (k + 2) ↪o Fin n) :
    indQSummand (k + 1) n α 0 = n.choose (k + 2) - (n - (α 0 : ℕ)).choose (k + 2) := by
  simp [indQSummand]

private lemma indQSummand_succ (k n : ℕ) (α : Fin (k + 2) ↪o Fin n) (x : Fin k) :
    indQSummand k (n - (α 0 : ℕ) - 1) (orderEmbTailShift α) x =
      indQSummand (k + 1) n α x.succ := by
  simp only [indQSummand]
  have hdeg : k + 1 - (x : ℕ) = k + 2 - ((x.succ : Fin (k + 1)) : ℕ) := by
    rw [Fin.val_succ]; omega
  rw [hdeg]
  have hright : n - (α 0 : ℕ) - 1 - (orderEmbTailShift α ⟨x, by omega⟩ : ℕ) =
      n - (α ⟨(x.succ : Fin (k + 1)), by omega⟩ : ℕ) := by
    rw [orderEmbTailShift_apply]
    have hx_lt : (α 0 : ℕ) < (α (⟨(x : ℕ), by omega⟩ : Fin (k + 1)).succ : ℕ) :=
      α.strictMono (Fin.succ_pos _)
    have heq : (⟨(x.succ : Fin (k + 1)), by omega⟩ : Fin (k + 2)) =
        (⟨(x : ℕ), by omega⟩ : Fin (k + 1)).succ := Fin.ext (by simp)
    rw [heq]
    omega
  have hleft :
      n - (α 0 : ℕ) - 1 -
        (if _ : (x : ℕ) = 0 then 0
         else (orderEmbTailShift α ⟨x - 1, by omega⟩ : ℕ) + 1) =
      n - (if _ : ((x.succ : Fin (k + 1)) : ℕ) = 0 then 0
           else (α ⟨((x.succ : Fin (k + 1)) : ℕ) - 1, by omega⟩ : ℕ) + 1) := by
    have hsucc_ne : ((x.succ : Fin (k + 1)) : ℕ) ≠ 0 := by simp
    simp only [hsucc_ne, ↓reduceDIte]
    have hmk_s : (⟨((x.succ : Fin (k + 1)) : ℕ) - 1, by omega⟩ : Fin (k + 2)) =
        ⟨(x : ℕ), by omega⟩ := Fin.ext (by simp)
    rw [hmk_s]
    split_ifs with hx
    · have hx0 : (⟨(x : ℕ), by omega⟩ : Fin (k + 2)) = 0 := Fin.ext hx
      rw [hx0]
      omega
    · rw [orderEmbTailShift_apply]
      have hx_lt : (α 0 : ℕ) < (α (⟨(x : ℕ) - 1, by omega⟩ : Fin (k + 1)).succ : ℕ) :=
        α.strictMono (Fin.succ_pos _)
      have hmk_t : (⟨(x : ℕ) - 1, by omega⟩ : Fin (k + 1)).succ = ⟨(x : ℕ), by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hmk_t] at hx_lt ⊢
      omega
  rw [hleft, hright]

private lemma indQZero_eq_sum_aux :
    ∀ (k : ℕ) (n : ℕ) (α : Fin (k + 1) ↪o Fin n),
      (indQZero n (k + 1) α : ℕ) =
        ∑ j : Fin k, indQSummand k n α j +
          ((α ⟨k, Nat.lt_succ_self k⟩ : ℕ) -
            if _ : k = 0 then 0 else (α ⟨k - 1, by omega⟩ : ℕ) + 1)
  | 0, n, α => by
    have h1 := indQ_one n α
    rw [indQ_def] at h1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, ↓reduceDIte, tsub_zero]
    have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
    rw [h0]
    exact Nat.succ.inj h1
  | k + 1, n, α => by
    have hrec := indQ_rec n k α
    rw [indQ_def, indQ_def] at hrec
    have ih := indQZero_eq_sum_aux k (n - (α 0 : ℕ) - 1) (orderEmbTailShift α)
    have hval : (indQZero n (k + 2) α : ℕ) =
        n.choose (k + 2) - (n - (α 0 : ℕ)).choose (k + 2) +
          (indQZero (n - (α 0 : ℕ) - 1) (k + 1) (orderEmbTailShift α) : ℕ) := by omega
    rw [hval, ih, Fin.sum_univ_succ, indQSummand_zero]
    have htail : ∑ x : Fin k, indQSummand k (n - (α 0 : ℕ) - 1) (orderEmbTailShift α) x =
        ∑ x : Fin k, indQSummand (k + 1) n α x.succ :=
      Finset.sum_congr rfl fun x _ ↦ indQSummand_succ k n α x
    have hlast :
        ((orderEmbTailShift α ⟨k, Nat.lt_succ_self k⟩ : ℕ) -
          if _ : k = 0 then 0 else (orderEmbTailShift α ⟨k - 1, by omega⟩ : ℕ) + 1) =
        ((α ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : ℕ) -
          if _ : k + 1 = 0 then 0 else (α ⟨k + 1 - 1, by omega⟩ : ℕ) + 1) := by
      have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hk_ne, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceDIte, tsub_zero, orderEmbTailShift_apply]
        have h00 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1).succ = ⟨1, Nat.lt_succ_self 1⟩ := rfl
        have h01 : (⟨0 + 1 - 1, by omega⟩ : Fin 2) = 0 := rfl
        have h01' : (⟨0 + 1, Nat.lt_succ_self 1⟩ : Fin 2) = ⟨1, Nat.lt_succ_self 1⟩ := rfl
        rw [h00, h01, h01']
        have hlt : (α 0 : ℕ) < (α ⟨1, Nat.lt_succ_self 1⟩ : ℕ) :=
          α.strictMono (Fin.lt_def.mpr (by simp))
        omega
      · simp only [hk0, ↓reduceDIte, orderEmbTailShift_apply]
        have hk_s : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
            ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext rfl
        have hk_p : (⟨k - 1, by omega⟩ : Fin (k + 1)).succ =
            ⟨k + 1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hk_s, hk_p]
        have hlt0 : (α 0 : ℕ) < (α ⟨k + 1 - 1, by omega⟩ : ℕ) :=
          α.strictMono (Fin.lt_def.mpr (by simp; omega))
        have hlt1 : (α ⟨k + 1 - 1, by omega⟩ : ℕ) < (α ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : ℕ) :=
          α.strictMono (Fin.lt_def.mpr (by simp))
        omega
    rw [htail, hlast]
    omega

/-- **Repaired non-recursive closed form for `\eqref{eq:indQ_nonrec}`.** For any $k \ge 2$
(`k' + 2`) and any increasing sequence
$\alpha : \mathrm{Fin}\, (k' + 2) \hookrightarrow_o \mathrm{Fin}\, n$
(with 1-based entries $i_\ell = \alpha(\ell - 1) + 1$ and $i_0 := 0$),
$\mathrm{ind}^Q_{n,k}(i_1,\dots,i_k) = (i_k - i_{k-1}) + \sum_{j=1}^{k-1}
\left(\binom{n - i_{j-1}}{k - j + 1} - \binom{n - i_j + 1}{k - j + 1}\right)$. -/
theorem indQ_eq_sum (n k : ℕ) (α : Fin (k + 2) ↪o Fin n) :
    indQ n (k + 2) α =
      ∑ j : Fin (k + 1),
        ((n - (if _ : (j : ℕ) = 0 then 0 else (α ⟨j - 1, by omega⟩ : ℕ) + 1)).choose
            (k + 2 - j) -
          (n - (α ⟨j, by omega⟩ : ℕ)).choose (k + 2 - j)) +
        ((α ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : ℕ) - (α ⟨k, by omega⟩ : ℕ)) := by
  rw [indQ_def, indQZero_eq_sum_aux (k + 1) n α]
  have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
  simp only [hk_ne, ↓reduceDIte]
  have hmk : (⟨k + 1 - 1, by omega⟩ : Fin (k + 2)) = ⟨k, by omega⟩ := Fin.ext (by simp)
  rw [hmk]
  have hlt : (α ⟨k, by omega⟩ : ℕ) < (α ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : ℕ) :=
    α.strictMono (Fin.mk_lt_mk.mpr (by omega))
  change ∑ j : Fin (k + 1), indQSummand (k + 1) n α j +
      ((α ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : ℕ) - ((α ⟨k, by omega⟩ : ℕ) + 1)) + 1 =
    ∑ j : Fin (k + 1), indQSummand (k + 1) n α j +
      ((α ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : ℕ) - (α ⟨k, by omega⟩ : ℕ))
  omega

/-- Literal integer-valued evaluation of the Appendix closed-form expression
`\eqref{eq:indQ_nonrec}`:
$i_k + \sum_{j=1}^{k-1} \left(\binom{n - \sum_{\ell=1}^{j-1} i_\ell}{k - j + 1} -
\binom{n - \sum_{\ell=1}^j i_\ell + 1}{k - j + 1} - i_j\right)$, with
$i_\ell = \alpha(\ell - 1) + 1$. -/
def indQNonrecStated (n k : ℕ) (α : Fin (k + 1) ↪o Fin n) : ℤ :=
  ((α ⟨k, Nat.lt_succ_self k⟩ : ℕ) + 1 : ℤ) +
    ∑ j : Fin k,
      (((n - ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (k + 1) ↦ (ℓ : ℕ) < j),
            ((α ℓ : ℕ) + 1)).choose (k + 1 - j) : ℤ) -
        ((n - ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (k + 1) ↦ (ℓ : ℕ) ≤ j),
            ((α ℓ : ℕ) + 1) + 1).choose (k + 1 - j) : ℤ) -
        ((α ⟨j, by omega⟩ : ℕ) + 1 : ℤ))

/-- The Appendix closed form `\eqref{eq:indQ_nonrec}` agrees with `indQ` for `k = 2`. -/
theorem indQ_nonrec_two (n : ℕ) (α : Fin 2 ↪o Fin n) :
    (indQ n 2 α : ℤ) = indQNonrecStated n 1 α := by
  have h := indQ_eq_sum n 0 α
  rw [Fin.sum_univ_one] at h
  simp only [Fin.val_zero, ↓reduceDIte, tsub_zero] at h
  have hlt : (α 0 : ℕ) < (α 1 : ℕ) := α.strictMono (by decide : (0 : Fin 2) < 1)
  have hle : (n - (α 0 : ℕ)).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  have h0_eq : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) = 0 := rfl
  have h1_eq : (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = 1 := rfl
  have hcast : (indQ n 2 α : ℤ) =
      ((n.choose 2 : ℤ) - ((n - (α 0 : ℕ)).choose 2 : ℤ)) +
        (((α 1 : ℕ) : ℤ) - ((α 0 : ℕ) : ℤ)) := by
    change (indQ n (0 + 2) α : ℤ) = _
    rw [h]
    simp only [h0_eq, h1_eq]
    zify [hlt.le, hle]
  rw [hcast, indQNonrecStated, Fin.sum_univ_one]
  have hf0 : Finset.univ.filter (fun ℓ : Fin 2 ↦ (ℓ : ℕ) < ((0 : Fin 1) : ℕ)) = ∅ := by
    ext ℓ; fin_cases ℓ <;> simp
  have hf1 : Finset.univ.filter (fun ℓ : Fin 2 ↦ (ℓ : ℕ) ≤ ((0 : Fin 1) : ℕ)) = {0} := by
    ext ℓ; fin_cases ℓ <;> simp
  have hsum0 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 2 ↦ (ℓ : ℕ) < ((0 : Fin 1) : ℕ)),
      ((α ℓ : ℕ) + 1) = 0 := by
    rw [hf0, Finset.sum_empty]
  have hsum1 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 2 ↦ (ℓ : ℕ) ≤ ((0 : Fin 1) : ℕ)),
      ((α ℓ : ℕ) + 1) = (α 0 : ℕ) + 1 := by
    rw [hf1, Finset.sum_singleton]
  have h0' : (⟨((0 : Fin 1) : ℕ), by omega⟩ : Fin 2) = 0 := rfl
  rw [hsum0, hsum1]
  simp only [Fin.val_zero, tsub_zero, h1_eq]
  change ((n.choose 2 : ℤ) - ((n - (α 0 : ℕ)).choose 2 : ℤ)) +
      (((α 1 : ℕ) : ℤ) - ((α 0 : ℕ) : ℤ)) =
    ((α 1 : ℕ) : ℤ) + 1 +
      ((n.choose 2 : ℤ) - ((n - ((α 0 : ℕ) + 1) + 1).choose 2 : ℤ) -
        (((α 0 : ℕ) : ℤ) + 1))
  have hn1 : n - ((α 0 : ℕ) + 1) + 1 = n - (α 0 : ℕ) := by
    have h0 : (α 0 : ℕ) + 1 ≤ n := (α 0).isLt
    omega
  rw [hn1]
  ring_nf

/-- **Counterexample to Appendix `\eqref{eq:indQ_nonrec}`.** For $n = 4, k = 3$ and the initial
increasing sequence $(1, 2, 3) \in Q(4, 3)$ (0-based `(0, 1, 2)`), `indQ 4 3 α₀ = 1` whereas
`\eqref{eq:indQ_nonrec}` evaluates to `2`. -/
theorem indQ_nonrec_counterexample :
    let α₀ : Fin 3 ↪o Fin 4 :=
      ⟨⟨Fin.castLE (by decide), Fin.castLE_injective (by decide)⟩, fun {a b} ↦ Iff.rfl⟩
    indQ 4 3 α₀ = 1 ∧ indQNonrecStated 4 2 α₀ = 2 := by
  intro α₀
  have h1 : indQ 4 3 α₀ = 1 := by
    change indQ 4 (1 + 2) α₀ = 1
    rw [indQ_eq_sum]
    simp only [α₀]
    decide
  have h2 : indQNonrecStated 4 2 α₀ = 2 := by
    rw [indQNonrecStated, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) < ((0 : Fin 2) : ℕ)) = ∅ := by
      ext ℓ; fin_cases ℓ <;> simp
    have hf1 : Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) ≤ ((0 : Fin 2) : ℕ)) = {0} := by
      ext ℓ; fin_cases ℓ <;> simp
    have hf2 : Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) < ((1 : Fin 2) : ℕ)) = {0} := by
      ext ℓ; fin_cases ℓ <;> simp
    have hf3 : Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) ≤ ((1 : Fin 2) : ℕ)) = {0, 1} := by
      ext ℓ; fin_cases ℓ <;> simp
    have hsum0 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) < ((0 : Fin 2) : ℕ)),
        ((α₀ ℓ : ℕ) + 1) = 0 := by rw [hf0, Finset.sum_empty]
    have hsum1 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) ≤ ((0 : Fin 2) : ℕ)),
        ((α₀ ℓ : ℕ) + 1) = 1 := by rw [hf1, Finset.sum_singleton]; decide
    have hsum2 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) < ((1 : Fin 2) : ℕ)),
        ((α₀ ℓ : ℕ) + 1) = 1 := by rw [hf2, Finset.sum_singleton]; decide
    have hsum3 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin 3 ↦ (ℓ : ℕ) ≤ ((1 : Fin 2) : ℕ)),
        ((α₀ ℓ : ℕ) + 1) = 3 := by
      rw [hf3, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; decide
    rw [hsum0, hsum1, hsum2, hsum3]
    simp only [Fin.val_zero, tsub_zero, Fin.val_one]
    norm_num [α₀]
  exact ⟨h1, h2⟩

/-- **Section 1 examples.** For $n = 3, k = 2$, $\mathrm{ind}^R_{3,2}(1,3) = 3$ and
$\mathrm{ind}^Q_{3,2}(1,3) = 2$. -/
theorem indR_indQ_three_two_witness :
    let u : Fin 2 → Fin 3 := ![0, 2]
    let α : Fin 2 ↪o Fin 3 :=
      ⟨⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    indR 3 2 u = 3 ∧ indQ 3 2 α = 2 := by
  intro u α
  refine ⟨?_, ?_⟩
  · rw [indR_eq_sum, Fin.sum_univ_two]
    simp [u]
  · change indQ 3 (0 + 2) α = 2
    rw [indQ_eq_sum, Fin.sum_univ_one]
    simp only [α]
    decide

end IndQ

/-! ### 3. Lexicographical matrix & vector bridges -/

section MatrixBridges

variable {R : Type*}

/-- Reindexing permutation on `Fin (n.choose k)` transferring `Set.powersetCard.finChooseEquiv`
(used by `Matrix.compound`) to the lexicographical enumeration `indQZero`. -/
noncomputable def lexCompoundEquiv (n k : ℕ) : Fin (n.choose k) ≃ Fin (n.choose k) :=
  (indQZero n k).symm.trans
    (Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv n k))

/-- Definitional expansion of `Papers.arxiv_2401_02100.lexCompoundEquiv`. -/
theorem lexCompoundEquiv_def (n k : ℕ) :
    lexCompoundEquiv n k =
      (indQZero n k).symm.trans
        (Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv n k)) :=
  rfl

/-- The lexicographically ordered $k$-multiplicative compound matrix $A^{(k)}$ of
`A : Matrix (Fin m) (Fin n) R`, obtained by reindexing `Matrix.compound k A`
along `lexCompoundEquiv`. -/
noncomputable def compoundLex [CommRing R] (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin (m.choose k)) (Fin (n.choose k)) R :=
  (Matrix.compound k A).submatrix (lexCompoundEquiv m k) (lexCompoundEquiv n k)

/-- Definitional expansion of `Papers.arxiv_2401_02100.compoundLex`. -/
theorem compoundLex_def [CommRing R] (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    compoundLex k A =
      (Matrix.compound k A).submatrix (lexCompoundEquiv m k) (lexCompoundEquiv n k) :=
  rfl

/-- Entrywise minor determinant formula for `compoundLex k A` in lexicographical order. -/
@[simp, grind =]
theorem compoundLex_apply [CommRing R] (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r : Fin (m.choose k)) (c : Fin (n.choose k)) :
    compoundLex k A r c =
      (A.submatrix ((indQZero m k).symm r) ((indQZero n k).symm c)).det := by
  rw [compoundLex_def, Matrix.submatrix_apply, Matrix.compound_apply]
  simp only [lexCompoundEquiv_def, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The `(m * p) × (n * q)` Kronecker product of `A : Matrix (Fin m) (Fin n) R` and
`B : Matrix (Fin p) (Fin q) R` indexed over `Fin (m * p)` and `Fin (n * q)` via `finProdFinEquiv`.
-/
def kroneckerLex [Mul R] {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) : Matrix (Fin (m * p)) (Fin (n * q)) R :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional expansion of `Papers.arxiv_2401_02100.kroneckerLex`. -/
theorem kroneckerLex_def [Mul R] {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) :
    kroneckerLex A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  rfl

@[simp, grind =]
theorem kroneckerLex_apply [Mul R] {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin p) (Fin q) R) (i : Fin m) (j : Fin p) (k : Fin n) (ℓ : Fin q) :
    kroneckerLex A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, ℓ)) = A i k * B j ℓ := by
  simp [kroneckerLex_def]

/-- The `k`-th Kronecker power $A^{\otimes k}$ of `A : Matrix (Fin m) (Fin n) R` in
lexicographical `Fin (m ^ k) × Fin (n ^ k)` indexing, bridged directly from
`Matrix.kroneckerPower`. -/
noncomputable def kroneckerPowerLex [CommMonoid R] (k : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m ^ k)) (Fin (n ^ k)) R :=
  (A.kroneckerPower (Fin k)).submatrix (indRZero m k).symm (indRZero n k).symm

/-- Definitional expansion of `Papers.arxiv_2401_02100.kroneckerPowerLex`. -/
theorem kroneckerPowerLex_def [CommMonoid R] (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    kroneckerPowerLex k A =
      (A.kroneckerPower (Fin k)).submatrix (indRZero m k).symm (indRZero n k).symm :=
  rfl

@[simp, grind =]
theorem kroneckerPowerLex_apply [CommMonoid R] (k : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (u : Fin k → Fin m) (v : Fin k → Fin n) :
    kroneckerPowerLex k A (indRZero m k u) (indRZero n k v) = ∏ ℓ : Fin k, A (u ℓ) (v ℓ) := by
  simp [kroneckerPowerLex_def]

/-- The `(m * n) × (m * n)` Kronecker sum `A ⊕ B = A ⊗ I_n + I_m ⊗ B` indexed over
`Fin (m * n)` via `finProdFinEquiv`. -/
def kroneckerSumLex [Semiring R] {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (Matrix.kroneckerSum A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional expansion of `Papers.arxiv_2401_02100.kroneckerSumLex`. -/
theorem kroneckerSumLex_def [Semiring R] {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) :
    kroneckerSumLex A B =
      (Matrix.kroneckerSum A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  rfl

/-- The `k`-th Kronecker sum $A^{\oplus k}$ (`\eqref{eq:def_k_kron_sum}`) of
`A : Matrix (Fin n) (Fin n) R`, summing the `k` tensor positions where `A` acts in factor `ℓ`
and `I_n` acts in all other factors, indexed lexicographically over `Fin (n ^ k)`. -/
noncomputable def kroneckerSumPower [Semiring R] (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n ^ k)) (Fin (n ^ k)) R :=
  (∑ ℓ : Fin k, Matrix.of fun u v : Fin k → Fin n ↦
    if ∀ j : Fin k, j ≠ ℓ → u j = v j then A (u ℓ) (v ℓ) else 0).submatrix
      (indRZero n k).symm (indRZero n k).symm

/-- Definitional expansion of `Papers.arxiv_2401_02100.kroneckerSumPower`. -/
theorem kroneckerSumPower_def [Semiring R] (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    kroneckerSumPower k A =
      (∑ ℓ : Fin k, Matrix.of fun u v : Fin k → Fin n ↦
        if ∀ j : Fin k, j ≠ ℓ → u j = v j then A (u ℓ) (v ℓ) else 0).submatrix
          (indRZero n k).symm (indRZero n k).symm :=
  rfl

@[simp, grind =]
theorem kroneckerSumPower_apply [Semiring R] (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (u v : Fin k → Fin n) :
    kroneckerSumPower k A (indRZero n k u) (indRZero n k v) =
      ∑ ℓ : Fin k, if ∀ j : Fin k, j ≠ ℓ → u j = v j then A (u ℓ) (v ℓ) else 0 := by
  simp [kroneckerSumPower_def, Matrix.sum_apply]

/-- Kronecker product of two vectors `x : Fin m → R` and `y : Fin n → R` in `Fin (m * n) → R`. -/
def kronProdVec [Mul R] {m n : ℕ} (x : Fin m → R) (y : Fin n → R) : Fin (m * n) → R :=
  fun idx ↦ let p := finProdFinEquiv.symm idx; x p.1 * y p.2

/-- Definitional expansion of `Papers.arxiv_2401_02100.kronProdVec`. -/
theorem kronProdVec_def [Mul R] {m n : ℕ} (x : Fin m → R) (y : Fin n → R) :
    kronProdVec x y = fun idx ↦ let p := finProdFinEquiv.symm idx; x p.1 * y p.2 :=
  rfl

@[simp, grind =]
theorem kronProdVec_apply [Mul R] {m n : ℕ} (x : Fin m → R) (y : Fin n → R)
    (i : Fin m) (j : Fin n) :
    kronProdVec x y (finProdFinEquiv (i, j)) = x i * y j := by
  simp [kronProdVec_def]

/-- `k`-fold Kronecker product $x^1 \otimes \dots \otimes x^k \in R^{n^k}$ of `k` vectors
`x : Fin k → (Fin n → R)` in lexicographical order `indRZero n k`. -/
noncomputable def kronVec [CommMonoid R] (k : ℕ) {n : ℕ} (x : Fin k → (Fin n → R)) :
    Fin (n ^ k) → R :=
  fun idx ↦ ∏ ℓ : Fin k, x ℓ ((indRZero n k).symm idx ℓ)

/-- Definitional expansion of `Papers.arxiv_2401_02100.kronVec`. -/
theorem kronVec_def [CommMonoid R] (k : ℕ) {n : ℕ} (x : Fin k → (Fin n → R)) :
    kronVec k x = fun idx ↦ ∏ ℓ : Fin k, x ℓ ((indRZero n k).symm idx ℓ) :=
  rfl

@[simp, grind =]
theorem kronVec_apply [CommMonoid R] (k : ℕ) {n : ℕ} (x : Fin k → (Fin n → R))
    (u : Fin k → Fin n) :
    kronVec k x (indRZero n k u) = ∏ ℓ : Fin k, x ℓ (u ℓ) := by
  simp [kronVec_def]

/-- Appending a vector `y` to `kronVec k x` matches `kronProdVec (kronVec k x) y` via `pow_succ`.
-/
theorem kronVec_snoc [CommMonoid R] (k : ℕ) {n : ℕ} (x : Fin k → (Fin n → R)) (y : Fin n → R)
    (u : Fin k → Fin n) (j : Fin n) :
    kronVec (k + 1) (Fin.snoc x y)
        (Fin.cast (pow_succ n k).symm (finProdFinEquiv (indRZero n k u, j))) =
      kronProdVec (kronVec k x) y (finProdFinEquiv (indRZero n k u, j)) := by
  rw [← indRZero_snoc, kronVec_apply, Fin.prod_univ_castSucc, Fin.snoc_last,
    Fin.snoc_last (α := fun _ ↦ Fin n), kronProdVec_apply, kronVec_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

end MatrixBridges

end Papers.arxiv_2401_02100
