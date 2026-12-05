module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Dilcher Combinatorial Coefficients, Recurrences, and Summation Formulas

This module formalizes the combinatorial sequences $A(j, r, t)$, $C(k, r, t)$, and Dilcher's
sequence $a(k, t) = C(k, 1, t)$, together with their falling-Pochhammer coefficient
characterization, polynomial binomial expansion, triangular recurrences, row-sum formulas, and
specialization at $r = 1$ (including the $j = 1$ boundary counterexample for the row sum of signed
Stirling numbers of the first kind).

## Main declarations

- `dilcherA`, `dilcherC`, `dilcherSeq`: the rational combinatorial coefficients $A(j, r, t)$,
  $C(k, r, t)$, and Dilcher's sequence $a(k, t) = C(k, 1, t)$, with `_def`, boundary, vanishing,
  and $r = 1$ lemmas.
- `dilcherA_eq_coeff_descPochhammer`, `choose_sub_add_one_eq_sum_dilcherA`,
  `natChoose_sub_add_one_eq_sum_dilcherA`: polynomial coefficient representation of $A(j, r, t)$
  via shifted falling Pochhammer polynomials and binomial polynomial expansions.
- `dilcherA_one_one`, `dilcherA_recurrence`, `dilcherC_one_one`, `dilcherC_recurrence`,
  `dilcherA_self`, `dilcherC_self`, `dilcherSeq_one_one`, `dilcherSeq_recurrence`: recurrences,
  diagonal values, and $r = 1$ specializations.
- `sum_neg_one_pow_choose_mul_choose`, `sum_dilcherA`, `sum_dilcherC`: alternating binomial
  summation identity and row-sum formulas for $A(j, r, t)$ and $C(k, r, t)$.
- `counterexample_sum_signedStirlingFirst_one`, `sum_Icc_signedStirlingFirst_eq_zero`,
  `sum_Icc_dilcherSeq_eq_one`: row sums of signed Stirling numbers of the first kind and of
  Dilcher's sequence $a(k, t)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.01877`):

- `\label{A(j,r,i)}`, `\label{define C(k,r,t)}`: `dilcherA`, `dilcherC`, `dilcherSeq`, and
  boundary/specialization lemmas.
- `\label{Binomial and A(j,r,t) relation}`: `dilcherA_eq_coeff_descPochhammer`,
  `choose_sub_add_one_eq_sum_dilcherA`, `natChoose_sub_add_one_eq_sum_dilcherA`.
- `\label{recurrence relation of C(k,r,t) and A(j,r,t)}`
  (`\label{recurrence relation of A(j,r,t)}`, `\label{recurrence relation of C(k,r,t)}`,
  `\label{Dilcher recursion}`): `dilcherA_one_one`, `dilcherA_recurrence`, `dilcherC_one_one`,
  `dilcherC_recurrence`, `dilcherA_self`, `dilcherC_self`, `dilcherSeq_one_one`,
  `dilcherSeq_recurrence`.
- `\label{summation formula for A[j,r,t) and C(k,r,t)}`
  (`\label{summation formula for A(j,r,t)}`, `\label{summation formula for C(j,r,t)}`):
  `sum_neg_one_pow_choose_mul_choose`, `sum_dilcherA`, `sum_dilcherC`.
- Unlabeled corollary following `\label{summation formula for A[j,r,t) and C(k,r,t)}`
  (`\label{Intersting identity of Dilcher}`): `counterexample_sum_signedStirlingFirst_one`,
  `sum_Icc_signedStirlingFirst_eq_zero`, `sum_Icc_dilcherSeq_eq_one`.

## Formalization notes

In `main.tex` (line 502), the corollary following
`\label{summation formula for A[j,r,t) and C(k,r,t)}` states $\sum_{t=1}^j s(j, t) = 0$ for all
natural numbers $j \in \mathbb{N}$ (meaning $j \ge 1$). At $j = 1$, however,
$\sum_{t=1}^1 s(1, t) = s(1, 1) = 1 \neq 0$, because the empty product in the $A(j, r, t)$ row-sum
formula evaluates to $1$ rather than $0$ at $j = 1$ (only for $j \ge 2$ does the factor $r - 1$
appear and vanish at $r = 1$). We record the $j = 1$ counterexample in
`counterexample_sum_signedStirlingFirst_one` and prove the repaired statement for all $j \ge 2$ in
`sum_Icc_signedStirlingFirst_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Polynomial

/-! ### Private helper lemmas -/

private lemma descPochhammer_int_smeval_eq_rat_eval (n : ℕ) (x : ℚ) :
    (descPochhammer ℤ n).smeval x = (descPochhammer ℚ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, pow_one, pow_zero, nsmul_one]

private lemma choose_rat_eq_div_descPochhammer (x : ℚ) (n : ℕ) :
    Ring.choose x n = (descPochhammer ℚ n).eval x / (n.factorial : ℚ) := by
  rw [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_int_smeval_eq_rat_eval, div_eq_inv_mul]

private lemma choose_neg_rat (x : ℚ) (n : ℕ) :
    Ring.choose (-x) n = (-1 : ℚ) ^ n * Ring.choose (x + (n : ℚ) - 1) n := by
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.negOnePow_def]; norm_cast

private lemma prod_neg_range (n : ℕ) (f : ℕ → ℚ) :
    ∏ m ∈ Finset.range n, (-f m) = (-1 : ℚ) ^ n * ∏ m ∈ Finset.range n, f m := by
  rw [Finset.prod_neg, Finset.card_range]

/-! ### Definitions and basic properties -/

/-- The rational combinatorial coefficient
$A(j, r, t) = \sum_{l = t}^{j} \frac{s(j, l)}{j!} \binom{l}{t} (1 - r)^{l - t}$,
where $s(j, l)$ denotes the signed Stirling number of the first kind. -/
def dilcherA (j r t : ℕ) : ℚ :=
  ∑ l ∈ Finset.Icc t j,
    (Nat.signedStirlingFirst j l : ℚ) / (j.factorial : ℚ) *
      (l.choose t : ℚ) * (1 - (r : ℚ)) ^ (l - t)

/-- Unfolding identity for `dilcherA`. -/
theorem dilcherA_def (j r t : ℕ) :
    dilcherA j r t =
      ∑ l ∈ Finset.Icc t j,
        (Nat.signedStirlingFirst j l : ℚ) / (j.factorial : ℚ) *
          (l.choose t : ℚ) * (1 - (r : ℚ)) ^ (l - t) := rfl

/-- The rational combinatorial coefficient
$C(k, r, t) = \sum_{j = \max(1, t)}^{k} \binom{k - 1}{j - 1} A(j, r, t)$,
unifying the $t \ge 1$ and $t = 0$ definitions of $C(k, r, t)$. -/
def dilcherC (k r t : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc (max 1 t) k, ((k - 1).choose (j - 1) : ℚ) * dilcherA j r t

/-- Unfolding identity for `dilcherC`. -/
theorem dilcherC_def (k r t : ℕ) :
    dilcherC k r t =
      ∑ j ∈ Finset.Icc (max 1 t) k, ((k - 1).choose (j - 1) : ℚ) * dilcherA j r t := rfl

/-- Dilcher's rational sequence $a(k, t) = C(k, 1, t)$. -/
def dilcherSeq (k t : ℕ) : ℚ := dilcherC k 1 t

/-- Unfolding identity for `dilcherSeq`. -/
theorem dilcherSeq_def (k t : ℕ) : dilcherSeq k t = dilcherC k 1 t := rfl

/-- For $j < t$, the coefficient $A(j, r, t)$ vanishes. -/
theorem dilcherA_eq_zero_of_lt {j t : ℕ} (h : j < t) (r : ℕ) : dilcherA j r t = 0 := by
  rw [dilcherA_def, Finset.Icc_eq_empty (Nat.not_le.mpr h), Finset.sum_empty]

/-- For $k < t$, the coefficient $C(k, r, t)$ vanishes. -/
theorem dilcherC_eq_zero_of_lt {k t : ℕ} (h : k < t) (r : ℕ) : dilcherC k r t = 0 := by
  rw [dilcherC_def, Finset.Icc_eq_empty (Nat.not_le.mpr (lt_of_lt_of_le h (le_max_right 1 t))),
    Finset.sum_empty]

/-- Specialization $A(j, 1, t) = s(j, t) / j!$ at $r = 1$. -/
@[simp]
theorem dilcherA_one_mid (j t : ℕ) :
    dilcherA j 1 t = (Nat.signedStirlingFirst j t : ℚ) / (j.factorial : ℚ) := by
  rw [dilcherA_def]
  by_cases htj : t ≤ j
  · rw [Finset.sum_eq_single t]
    · simp
    · intro l hl hne
      simp [zero_pow (by have := (Finset.mem_Icc.mp hl).1; omega : l - t ≠ 0)]
    · exact fun ht ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, htj⟩) ht
  · have hlt : j < t := by omega
    rw [Finset.Icc_eq_empty (Nat.not_le.mpr hlt), Finset.sum_empty,
      Nat.signedStirlingFirst_eq_zero_of_lt hlt]
    simp

/-- Explicit sum representation of $C(k, r, 0)$ over $1 \le j \le k$. -/
theorem dilcherC_zero_right (k r : ℕ) :
    dilcherC k r 0 = ∑ j ∈ Finset.Icc 1 k, ((k - 1).choose (j - 1) : ℚ) * dilcherA j r 0 := by
  simp [dilcherC_def]

/-- Shifted-index sum representation of $C(k, r, t)$ for $1 \le t \le k$:
$C(k, r, t) = \sum_{j = 0}^{k - t} \binom{k - 1}{j + t - 1} A(j + t, r, t)$. -/
theorem dilcherC_eq_sum_Icc {k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) (r : ℕ) :
    dilcherC k r t =
      ∑ j ∈ Finset.Icc 0 (k - t), ((k - 1).choose (j + t - 1) : ℚ) * dilcherA (j + t) r t := by
  rw [dilcherC_def, max_eq_right ht]; symm
  refine Finset.sum_nbij (· + t) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun m hm ↦ ⟨m - t, ?_, ?_⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Icc] at hj ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hm; dsimp; omega

/-- Explicit Stirling-number sum formula for Dilcher's sequence $a(k, t)$ when $1 \le t \le k$. -/
theorem dilcherSeq_eq_sum {k t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    dilcherSeq k t =
      ∑ j ∈ Finset.Icc 0 (k - t),
        ((k - 1).choose (j + t - 1) : ℚ) *
          ((Nat.signedStirlingFirst (j + t) t : ℚ) / ((j + t).factorial : ℚ)) := by
  rw [dilcherSeq_def, dilcherC_eq_sum_Icc ht htk 1]; simp_rw [dilcherA_one_mid]

/-! ### Polynomial coefficient representation and binomial expansion -/

/-- The coefficient $A(j, r, t)$ is the $t$-th coefficient of the shifted normalized falling
Pochhammer polynomial $\frac{1}{j!} (X + 1 - r)^{\underline{j}}$ in $\mathbb{Q}[X]$. -/
theorem dilcherA_eq_coeff_descPochhammer (j r t : ℕ) :
    dilcherA j r t =
      ((1 / (j.factorial : ℚ)) •
        (descPochhammer ℚ j).comp (Polynomial.X + Polynomial.C (1 - (r : ℚ)))).coeff t := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst ℚ j, Polynomial.sum_comp,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.range (j + 1),
      (1 / (j.factorial : ℚ)) *
          ((Polynomial.C (Nat.signedStirlingFirst j l : ℚ) * (Polynomial.X : ℚ[X]) ^ l).comp
            (Polynomial.X + Polynomial.C (1 - (r : ℚ)))).coeff t =
        if t ≤ l then
          (Nat.signedStirlingFirst j l : ℚ) / (j.factorial : ℚ) *
            (l.choose t : ℚ) * (1 - (r : ℚ)) ^ (l - t)
        else 0 := fun l _ ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff]
    have hsummand : ∀ m ∈ Finset.range (l + 1),
        (Polynomial.X ^ m * Polynomial.C (1 - (r : ℚ)) ^ (l - m) *
          (l.choose m : ℚ[X])).coeff t =
        if t = m then (l.choose t : ℚ) * (1 - (r : ℚ)) ^ (l - t) else 0 := fun m _ ↦ by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        mul_comm (Polynomial.X ^ m), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with htm
      · subst htm; ring
      · ring
    rw [Finset.sum_congr rfl hsummand, Finset.sum_ite_eq]
    by_cases htl : t ≤ l
    · simp only [Finset.mem_range, Nat.lt_succ_of_le htl, ite_true, htl]; ring
    · simp only [Finset.mem_range, Nat.lt_succ_iff, htl, ite_false]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, dilcherA_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega

/-- Shifted binomial expansion $\binom{x - r + 1}{j} = \sum_{t = 0}^{j} A(j, r, t) x^t$ over
$\mathbb{Q}$ for all $j, r \in \mathbb{N}$ and $x \in \mathbb{Q}$. -/
theorem choose_sub_add_one_eq_sum_dilcherA (j r : ℕ) (x : ℚ) :
    Ring.choose (x - (r : ℚ) + 1) j = ∑ t ∈ Finset.range (j + 1), dilcherA j r t * x ^ t := by
  let p : ℚ[X] :=
    (1 / (j.factorial : ℚ)) •
      (descPochhammer ℚ j).comp (Polynomial.X + Polynomial.C (1 - (r : ℚ)))
  have hp_deg : p.natDegree ≤ j :=
    (Polynomial.natDegree_smul_le _ _).trans <| Polynomial.natDegree_comp_le.trans <| by
      rw [descPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
  have hp_eval : p.eval x = Ring.choose (x - (r : ℚ) + 1) j := by
    rw [choose_rat_eq_div_descPochhammer]
    simp only [p, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, div_eq_inv_mul, mul_one]
    rw [show x + (1 - (r : ℚ)) = x - (r : ℚ) + 1 by ring]
  rw [← hp_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_deg)]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [dilcherA_eq_coeff_descPochhammer]

/-- Natural-number specialization of the shifted binomial expansion: for $r \le n + 1$,
$\binom{n + 1 - r}{j} = \sum_{t = 0}^{j} A(j, r, t) n^t$. -/
theorem natChoose_sub_add_one_eq_sum_dilcherA {n r : ℕ} (h : r ≤ n + 1) (j : ℕ) :
    ((n + 1 - r).choose j : ℚ) = ∑ t ∈ Finset.range (j + 1), dilcherA j r t * (n : ℚ) ^ t := by
  have hcast : ((n + 1 - r : ℕ) : ℚ) = (n : ℚ) - (r : ℚ) + 1 := by
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]; ring
  rw [← Ring.choose_natCast (R := ℚ), hcast]
  exact choose_sub_add_one_eq_sum_dilcherA j r (n : ℚ)

/-! ### Recurrences and diagonal evaluations -/

/-- Base evaluation $A(1, r, 1) = 1$. -/
theorem dilcherA_one_one (r : ℕ) : dilcherA 1 r 1 = 1 := by simp [dilcherA_def]

/-- Diagonal evaluation $A(k, r, k) = 1 / k!$ for all $k, r \in \mathbb{N}$. -/
@[simp]
theorem dilcherA_self (k r : ℕ) : dilcherA k r k = 1 / (k.factorial : ℚ) := by simp [dilcherA_def]

/-- Recurrence relation
$A(j, r, t) = (j + 1) A(j + 1, r, t + 1) + (r + j - 1) A(j, r, t + 1)$ for all $j \ge 1$ and
$r, t \in \mathbb{N}$. -/
theorem dilcherA_recurrence {j : ℕ} (hj : 1 ≤ j) (r t : ℕ) :
    dilcherA j r t =
      ((j + 1 : ℕ) : ℚ) * dilcherA (j + 1) r (t + 1) +
        ((r : ℚ) + (j : ℚ) - 1) * dilcherA j r (t + 1) := by
  have hj1 : ((j : ℚ) + 1) ≠ 0 := by
    have : (1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
    linarith
  have hpoly :
      ((j + 1 : ℕ) : ℚ) •
          ((1 / ((j + 1).factorial : ℚ)) •
            (descPochhammer ℚ (j + 1)).comp (Polynomial.X + Polynomial.C (1 - (r : ℚ)))) =
        ((1 / (j.factorial : ℚ)) •
          (descPochhammer ℚ j).comp (Polynomial.X + Polynomial.C (1 - (r : ℚ)))) *
            (Polynomial.X - Polynomial.C ((r : ℚ) + (j : ℚ) - 1)) := by
    rw [descPochhammer_succ_right, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, smul_smul, ← smul_mul_assoc]
    have hcoeff : ((j + 1 : ℕ) : ℚ) * (1 / ((j + 1).factorial : ℚ)) = 1 / (j.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast
      have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    have hlin : Polynomial.X + Polynomial.C (1 - (r : ℚ)) - (j : ℚ[X]) =
        Polynomial.X - Polynomial.C ((r : ℚ) + (j : ℚ) - 1) := by
      rw [← Polynomial.C_eq_natCast, add_sub_assoc, ← map_sub,
        show (1 - (r : ℚ) - (j : ℚ)) = -((r : ℚ) + (j : ℚ) - 1) by ring, map_neg,
        ← sub_eq_add_neg]
    rw [hcoeff, hlin]
  have h := congrArg (fun p : ℚ[X] ↦ p.coeff (t + 1)) hpoly
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← dilcherA_eq_coeff_descPochhammer,
    mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
    ← dilcherA_eq_coeff_descPochhammer, ← dilcherA_eq_coeff_descPochhammer] at h
  linarith

/-- Base evaluation $C(1, r, 1) = 1$. -/
theorem dilcherC_one_one (r : ℕ) : dilcherC 1 r 1 = 1 := by simp [dilcherC_def]

/-- Diagonal evaluation $C(k, r, k) = 1 / k!$ for all $k \ge 1$ and $r \in \mathbb{N}$. -/
@[simp]
theorem dilcherC_self {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    dilcherC k r k = 1 / (k.factorial : ℚ) := by
  rw [dilcherC_def, max_eq_right hk, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self]
  simp

private lemma dilcherC_recurrence_coeff {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (hmk : m ≤ k + 1)
    (r : ℕ) :
    ((k : ℚ) + 1) * (k.choose (m - 1) : ℚ) =
      ((k : ℚ) + 1 - (r : ℚ)) * ((k - 1).choose (m - 1) : ℚ) +
        ((k - 1).choose (m - 2) : ℚ) * (m : ℚ) +
        ((k - 1).choose (m - 1) : ℚ) * ((r : ℚ) + (m : ℚ) - 1) := by
  have hpascal : (k.choose (m - 1) : ℚ) =
      ((k - 1).choose (m - 2) : ℚ) + ((k - 1).choose (m - 1) : ℚ) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    simpa [Nat.add_sub_cancel] using (by exact_mod_cast Nat.choose_succ_succ k' m' :
      ((k' + 1).choose (m' + 1) : ℚ) = (k'.choose m' : ℚ) + (k'.choose (m' + 1) : ℚ))
  have habs : ((k - 1).choose (m - 1) : ℚ) * ((m : ℚ) - 1) =
      ((k - 1).choose (m - 2) : ℚ) * ((k : ℚ) - ((m : ℚ) - 1)) := by
    have hnat : (k - 1).choose (m - 1) * (m - 1) = (k - 1).choose (m - 2) * (k - (m - 1)) := by
      by_cases hle : m - 1 ≤ k - 1
      · have h1 := Nat.choose_succ_right_eq (k - 1) (m - 2)
        rwa [show (m - 2) + 1 = m - 1 by omega, show (k - 1) - (m - 2) = k - (m - 1) by omega] at h1
      · rw [show m = k + 1 by omega, Nat.add_sub_cancel, Nat.sub_self, mul_zero,
          Nat.choose_eq_zero_of_lt (by omega : k - 1 < k), zero_mul]
    have hq : (((k - 1).choose (m - 1) * (m - 1) : ℕ) : ℚ) =
        (((k - 1).choose (m - 2) * (k - (m - 1)) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : m - 1 ≤ k),
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hq
  rw [hpascal]; linarith

private lemma dilcherC_eq_sum_Icc_one (k r s : ℕ) :
    dilcherC k r s = ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℚ) * dilcherA m r s := by
  rw [dilcherC_def]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (le_max_left 1 s) le_rfl) fun m hm hnot ↦ ?_
  simp only [Finset.mem_Icc] at hm hnot
  rw [dilcherA_eq_zero_of_lt (by omega : m < s), mul_zero]

/-- Recurrence relation
$C(k + 1, r, t + 1) = \frac{k + 1 - r}{k + 1} C(k, r, t + 1) + \frac{1}{k + 1} C(k, r, t)$
for all $k \ge 1$ and $r, t \in \mathbb{N}$. -/
theorem dilcherC_recurrence {k : ℕ} (hk : 1 ≤ k) (r t : ℕ) :
    dilcherC (k + 1) r (t + 1) =
      ((k : ℚ) + 1 - (r : ℚ)) / ((k : ℚ) + 1) * dilcherC k r (t + 1) +
        (1 / ((k : ℚ) + 1)) * dilcherC k r t := by
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  suffices h :
      ((k : ℚ) + 1) * dilcherC (k + 1) r (t + 1) =
        ((k : ℚ) + 1 - (r : ℚ)) * dilcherC k r (t + 1) + dilcherC k r t by
    field_simp [hk1]; linarith
  rw [dilcherC_eq_sum_Icc_one (k + 1), Nat.add_sub_cancel, dilcherC_eq_sum_Icc_one k,
    dilcherC_eq_sum_Icc_one k]
  have hrec :
      ∑ m ∈ Finset.Icc 1 k, ((k - 1).choose (m - 1) : ℚ) * dilcherA m r t =
        (∑ m ∈ Finset.Icc 1 k,
            ((k - 1).choose (m - 1) : ℚ) * (((m + 1 : ℕ) : ℚ) * dilcherA (m + 1) r (t + 1))) +
          ∑ m ∈ Finset.Icc 1 k,
            ((k - 1).choose (m - 1) : ℚ) * (((r : ℚ) + (m : ℚ) - 1) * dilcherA m r (t + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [dilcherA_recurrence (Finset.mem_Icc.mp hm).1 r t, mul_add]
  have hshift :
      ∑ m ∈ Finset.Icc 1 k,
          ((k - 1).choose (m - 1) : ℚ) * (((m + 1 : ℕ) : ℚ) * dilcherA (m + 1) r (t + 1)) =
        ∑ m ∈ Finset.Icc 2 (k + 1),
          ((k - 1).choose (m - 2) : ℚ) * ((m : ℚ) * dilcherA m r (t + 1)) := by
    refine Finset.sum_nbij (· + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun m hm ↦ ⟨m - 1, ?_, ?_⟩) (fun m hm ↦ ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hm; dsimp; omega
    · simp only [Finset.mem_Icc] at hm; rw [show m + 1 - 2 = m - 1 by omega]
  have h_ext : ∀ f : ℕ → ℚ, f (k + 1) = 0 →
      ∑ m ∈ Finset.Icc 1 k, f m = ∑ m ∈ Finset.Icc 1 (k + 1), f m := fun f hf ↦
    Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.le_succ k)) fun m hm hnot ↦ by
      simp only [Finset.mem_Icc] at hm hnot; rw [show m = k + 1 by omega, hf]
  have hsplit : ∀ g : ℕ → ℚ,
      ∑ m ∈ Finset.Icc 1 (k + 1), g m = g 1 + ∑ m ∈ Finset.Icc 2 (k + 1), g m := fun g ↦ by
    have herase : (Finset.Icc 1 (k + 1)).erase 1 = Finset.Icc 2 (k + 1) := by
      ext m; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ (by simp : (1 : ℕ) ∈ Finset.Icc 1 (k + 1)), herase]
  have htop : ((k - 1).choose k : ℚ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by omega : k - 1 < k), Nat.cast_zero]
  rw [hrec, Finset.mul_sum, Finset.mul_sum, hshift,
    h_ext (fun m ↦ ((k : ℚ) + 1 - (r : ℚ)) *
      (((k - 1).choose (m - 1) : ℚ) * dilcherA m r (t + 1))) (by simp [htop]),
    h_ext (fun m ↦ ((k - 1).choose (m - 1) : ℚ) *
      (((r : ℚ) + (m : ℚ) - 1) * dilcherA m r (t + 1))) (by simp [htop]),
    hsplit, hsplit, hsplit]
  have hm1 :
      ((k : ℚ) + 1) * ((k.choose 0 : ℚ) * dilcherA 1 r (t + 1)) =
        ((k : ℚ) + 1 - (r : ℚ)) * (((k - 1).choose 0 : ℚ) * dilcherA 1 r (t + 1)) +
          ((k - 1).choose 0 : ℚ) * (((r : ℚ) + (1 : ℕ) - 1) * dilcherA 1 r (t + 1)) := by
    simp only [Nat.choose_zero_right, Nat.cast_one]; ring
  have hrest :
      ∑ m ∈ Finset.Icc 2 (k + 1),
          ((k : ℚ) + 1) * ((k.choose (m - 1) : ℚ) * dilcherA m r (t + 1)) =
        (∑ m ∈ Finset.Icc 2 (k + 1),
            ((k : ℚ) + 1 - (r : ℚ)) * (((k - 1).choose (m - 1) : ℚ) * dilcherA m r (t + 1))) +
          ((∑ m ∈ Finset.Icc 2 (k + 1),
              ((k - 1).choose (m - 2) : ℚ) * ((m : ℚ) * dilcherA m r (t + 1))) +
            ∑ m ∈ Finset.Icc 2 (k + 1),
              ((k - 1).choose (m - 1) : ℚ) * (((r : ℚ) + (m : ℚ) - 1) * dilcherA m r (t + 1))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmul := congrArg (· * dilcherA m r (t + 1))
      (dilcherC_recurrence_coeff hk (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 r)
    linarith
  simp only [Nat.sub_self] at hm1 ⊢; linarith

/-- Base evaluation $a(1, 1) = 1$ for Dilcher's sequence. -/
@[simp]
theorem dilcherSeq_one_one : dilcherSeq 1 1 = 1 := dilcherC_one_one 1

/-- Recurrence relation $a(k + 1, t + 1) = \frac{k}{k + 1} a(k, t + 1) + \frac{1}{k + 1} a(k, t)$
for Dilcher's sequence for all $k \ge 1$ and $t \in \mathbb{N}$. -/
theorem dilcherSeq_recurrence {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    dilcherSeq (k + 1) (t + 1) =
      (k : ℚ) / ((k : ℚ) + 1) * dilcherSeq k (t + 1) +
        (1 / ((k : ℚ) + 1)) * dilcherSeq k t := by
  simpa [dilcherSeq_def] using dilcherC_recurrence hk 1 t

/-! ### Summation formulas -/

/-- Alternating binomial identity
$\sum_{j = 0}^{a} (-1)^j \binom{a}{j} \binom{b + j}{j} = (-1)^a \binom{b}{a}$ for all
$a \in \mathbb{N}$ and $b \in \mathbb{Q}$. -/
theorem sum_neg_one_pow_choose_mul_choose (a : ℕ) (b : ℚ) :
    ∑ j ∈ Finset.range (a + 1),
        (-1 : ℚ) ^ j * (a.choose j : ℚ) * Ring.choose (b + (j : ℚ)) j =
      (-1 : ℚ) ^ a * Ring.choose b a := by
  have hcv := Ring.add_choose_eq (R := ℚ) (r := (a : ℚ)) (s := -b - 1) a (Commute.all _ _)
  have hneg : ∀ m : ℕ, Ring.choose (-b - 1) m = (-1 : ℚ) ^ m * Ring.choose (b + (m : ℚ)) m :=
    fun m ↦ by
      rw [show (-b - 1 : ℚ) = -(b + 1) by ring, choose_neg_rat,
        show b + 1 + (m : ℚ) - 1 = b + (m : ℚ) by ring]
  have hlhs : Ring.choose ((a : ℚ) + (-b - 1)) a = (-1 : ℚ) ^ a * Ring.choose b a := by
    rw [show (a : ℚ) + (-b - 1) = -(b + 1 - (a : ℚ)) by ring, choose_neg_rat,
      show b + 1 - (a : ℚ) + (a : ℚ) - 1 = b by ring]
  rw [hlhs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ Ring.choose (a : ℚ) i * Ring.choose (-b - 1) j)] at hcv
  rw [hcv, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Nat.add_sub_cancel, Ring.choose_natCast,
    Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), hneg]; ring

/-- Row-sum formula
$\sum_{t = 1}^{j} A(j, r, t) = \frac{(-1)^{j - 1}}{(j - 1)!} \prod_{m = 0}^{j - 2} (r - 1 + m)$
for all $j \ge 1$ and $r \in \mathbb{N}$. -/
theorem sum_dilcherA {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    ∑ t ∈ Finset.Icc 1 j, dilcherA j r t =
      (-1 : ℚ) ^ (j - 1) / ((j - 1).factorial : ℚ) *
        ∏ m ∈ Finset.range (j - 1), ((r : ℚ) - 1 + (m : ℚ)) := by
  have h01 :
      ∑ t ∈ Finset.Icc 1 j, dilcherA j r t =
        (∑ t ∈ Finset.range (j + 1), dilcherA j r t * (1 : ℚ) ^ t) -
          (∑ t ∈ Finset.range (j + 1), dilcherA j r t * (0 : ℚ) ^ t) := by
    have hrange : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 j := by simp
    rw [hrange, Finset.sum_insert h0not, Finset.sum_insert h0not]
    have hzero : ∑ t ∈ Finset.Icc 1 j, dilcherA j r t * (0 : ℚ) ^ t = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        simp [zero_pow (by have := (Finset.mem_Icc.mp ht).1; omega : t ≠ 0)]
    simp [hzero]
  rw [h01, ← choose_sub_add_one_eq_sum_dilcherA j r 1,
    ← choose_sub_add_one_eq_sum_dilcherA j r 0]
  have hpas : Ring.choose ((1 : ℚ) - (r : ℚ) + 1) j - Ring.choose ((0 : ℚ) - (r : ℚ) + 1) j =
      Ring.choose (1 - (r : ℚ)) (j - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [show (1 : ℚ) - (r : ℚ) + 1 = (1 - (r : ℚ)) + 1 by ring,
      show (0 : ℚ) - (r : ℚ) + 1 = 1 - (r : ℚ) by ring, Ring.choose_succ_succ]; simp
  rw [hpas, choose_rat_eq_div_descPochhammer, descPochhammer_eval_eq_prod_range]
  have hprod :
      ∏ m ∈ Finset.range (j - 1), (1 - (r : ℚ) - (m : ℚ)) =
        (-1 : ℚ) ^ (j - 1) * ∏ m ∈ Finset.range (j - 1), ((r : ℚ) - 1 + (m : ℚ)) := by
    rw [← prod_neg_range]
    exact Finset.prod_congr rfl fun m _ ↦ by ring
  rw [hprod]; ring

/-- Row-sum formula
$\sum_{t = 1}^{k} C(k, r, t) = \frac{(-1)^{k - 1}}{(k - 1)!} \prod_{m = 0}^{k - 2} (r - 2 - m)$
for all $k \ge 1$ and $r \in \mathbb{N}$. -/
theorem sum_dilcherC {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∑ t ∈ Finset.Icc 1 k, dilcherC k r t =
      (-1 : ℚ) ^ (k - 1) / ((k - 1).factorial : ℚ) *
        ∏ m ∈ Finset.range (k - 1), ((r : ℚ) - 2 - (m : ℚ)) := by
  have hswap :
      ∑ t ∈ Finset.Icc 1 k, dilcherC k r t =
        ∑ j ∈ Finset.Icc 1 k,
          ((k - 1).choose (j - 1) : ℚ) * ∑ t ∈ Finset.Icc 1 j, dilcherA j r t := by
    calc
      ∑ t ∈ Finset.Icc 1 k, dilcherC k r t
          = ∑ t ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k,
              if t ≤ j then ((k - 1).choose (j - 1) : ℚ) * dilcherA j r t else 0 :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [dilcherC_def, max_eq_right (Finset.mem_Icc.mp ht).1, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp only [Finset.mem_Icc, Finset.mem_filter]
          have := (Finset.mem_Icc.mp ht).1; omega
      _ = ∑ j ∈ Finset.Icc 1 k,
            ((k - 1).choose (j - 1) : ℚ) * ∑ t ∈ Finset.Icc 1 j, dilcherA j r t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext t; simp only [Finset.mem_filter, Finset.mem_Icc]
        have := (Finset.mem_Icc.mp hj).2; omega
  have hprod_choose : ∀ m : ℕ,
      ((m.factorial : ℚ))⁻¹ * ∏ i ∈ Finset.range m, ((r : ℚ) - 1 + (i : ℚ)) =
        Ring.choose ((r : ℚ) - 2 + (m : ℚ)) m := fun m ↦ by
    rw [choose_rat_eq_div_descPochhammer, div_eq_inv_mul, descPochhammer_eval_eq_prod_range,
      ← Finset.prod_range_reflect]
    congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
  have hrew :
      ∑ j ∈ Finset.Icc 1 k,
          ((k - 1).choose (j - 1) : ℚ) * ∑ t ∈ Finset.Icc 1 j, dilcherA j r t =
        ∑ m ∈ Finset.range ((k - 1) + 1),
          (-1 : ℚ) ^ m * ((k - 1).choose m : ℚ) * Ring.choose ((r : ℚ) - 2 + (m : ℚ)) m := by
    refine Finset.sum_nbij (· - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun m hm ↦ ⟨m + 1, ?_, rfl⟩) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; dsimp at h; omega
    · simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · rw [sum_dilcherA (Finset.mem_Icc.mp hj).1 r, ← hprod_choose (j - 1)]; ring
  rw [hswap, hrew, sum_neg_one_pow_choose_mul_choose (k - 1) ((r : ℚ) - 2),
    choose_rat_eq_div_descPochhammer, descPochhammer_eval_eq_prod_range]; ring

/-! ### Specializations at $r = 1$ and the $j = 1$ boundary counterexample -/

/-- Counterexample at $j = 1$ showing that $\sum_{t = 1}^{1} s(1, t) = 1 \neq 0$, refuting the
unrestricted $j \ge 1$ claim in the corollary following the row-sum theorem. -/
theorem counterexample_sum_signedStirlingFirst_one :
    (∑ t ∈ Finset.Icc 1 1, Nat.signedStirlingFirst 1 t) = 1 ∧
      (∑ t ∈ Finset.Icc 1 1, Nat.signedStirlingFirst 1 t) ≠ 0 := by simp

/-- Repaired row-sum identity $\sum_{t = 1}^{j} s(j, t) = 0$ for signed Stirling numbers of the
first kind for all $j \ge 2$. -/
theorem sum_Icc_signedStirlingFirst_eq_zero {j : ℕ} (hj : 2 ≤ j) :
    ∑ t ∈ Finset.Icc 1 j, Nat.signedStirlingFirst j t = 0 := by
  have hq : ((∑ t ∈ Finset.Icc 1 j, Nat.signedStirlingFirst j t : ℤ) : ℚ) = 0 := by
    have hsum := sum_dilcherA (by omega : 1 ≤ j) 1
    have hprod_zero : ∏ m ∈ Finset.range (j - 1), (((1 : ℕ) : ℚ) - 1 + (m : ℚ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < j - 1)) (by simp)
    rw [hprod_zero, mul_zero] at hsum
    simp_rw [dilcherA_one_mid, div_eq_mul_inv] at hsum
    rw [← Finset.sum_mul] at hsum
    have hinv : ((j.factorial : ℚ))⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    simpa using (mul_eq_zero.mp hsum).resolve_right hinv
  exact_mod_cast hq

/-- Dilcher's row-sum identity $\sum_{t = 1}^{k} a(k, t) = 1$ for all $k \ge 1$. -/
theorem sum_Icc_dilcherSeq_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc 1 k, dilcherSeq k t = 1 := by
  simp_rw [dilcherSeq_def]
  rw [sum_dilcherC hk 1]
  have hprod :
      ∏ m ∈ Finset.range (k - 1), (((1 : ℕ) : ℚ) - 2 - (m : ℚ)) =
        (-1 : ℚ) ^ (k - 1) * ((k - 1).factorial : ℚ) := by
    have hneg :
        ∏ m ∈ Finset.range (k - 1), (((1 : ℕ) : ℚ) - 2 - (m : ℚ)) =
          (-1 : ℚ) ^ (k - 1) * ∏ m ∈ Finset.range (k - 1), ((m + 1 : ℕ) : ℚ) := by
      rw [← prod_neg_range]
      exact Finset.prod_congr rfl fun m _ ↦ by push_cast; ring
    rw [hneg]; congr 1
    have hfac_nat : ∏ m ∈ Finset.range (k - 1), (m + 1) = (k - 1).factorial := by
      induction (k - 1) with
      | zero => simp
      | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
    exact_mod_cast hfac_nat
  rw [hprod]
  have hfac : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1) = 1 := by rw [← mul_pow]; simp
  calc
    (-1 : ℚ) ^ (k - 1) / ((k - 1).factorial : ℚ) *
        ((-1 : ℚ) ^ (k - 1) * ((k - 1).factorial : ℚ))
        = ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ (k - 1)) *
            (((k - 1).factorial : ℚ) / ((k - 1).factorial : ℚ)) := by ring
    _ = 1 := by rw [hpow, div_self hfac, one_mul]

end Papers.arxiv_2405_01877
