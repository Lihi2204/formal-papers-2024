module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.Defs
public import PaperLib.Algebra.LinearRecurrence.Basic

/-!
# Basis Sequences and Wolfram's Lemma for Constant-Coefficient Linear Recurrences

This module formalizes Section 7 of S. R. Mane, *Solutions for
$k$-generalized Fibonacci numbers using Fuss-Catalan numbers* (`arXiv:2410.07922v4`), excluding
Proposition 7.1, which combines Sections 4 and 7.

## Main declarations

* `Papers.arxiv_2410_07922.genRecurrence`,
  `Papers.arxiv_2410_07922.isSolution_genRecurrence_iff`,
  `Papers.arxiv_2410_07922.charPoly_genRecurrence`,
  `Papers.arxiv_2410_07922.genRecurrence_one_eq_fibRecurrence`: general $k$-th order
  constant-coefficient linear recurrence.
* `Papers.arxiv_2410_07922.basisGenSeq`, `Papers.arxiv_2410_07922.basisFibSeq`,
  `Papers.arxiv_2410_07922.genSeq`, `Papers.arxiv_2410_07922.genSeq_eq_sum_basisGenSeq`,
  `Papers.arxiv_2410_07922.genRecurrence_eq_sum_basisGenSeq`,
  `Papers.arxiv_2410_07922.fibRecurrence_eq_sum_basisFibSeq`: one-sided basis sequences on
  $\mathbb{N}$ and initial-tuple expansions (`W(n, k, \gamma)`, `B(n, k, \gamma)`).
* `Papers.arxiv_2410_07922.basisGenSeq_eq_sum_last`,
  `Papers.arxiv_2410_07922.wolfram_basis_eq`,
  `Papers.arxiv_2410_07922.basisFibSeq_eq_sum_fibSeq`: Wolfram's Lemma 2.2.
* `Papers.arxiv_2410_07922.precompDelta`,
  `Papers.arxiv_2410_07922.genSeq_eq_sum_precompDelta`,
  `Papers.arxiv_2410_07922.genRecurrence_mkSol_eq_sum_precompDelta`: precomputed $\delta$-sum.
* `Papers.arxiv_2410_07922.basisGenSeqInt`,
  `Papers.arxiv_2410_07922.basisGenSeqInt_eq_sum_last`,
  `Papers.arxiv_2410_07922.basisFibSeqInt`,
  `Papers.arxiv_2410_07922.basisFibSeqInt_last_eq_fibSeqInt`,
  `Papers.arxiv_2410_07922.basisFibSeqInt_eq_sum_fibSeqInt`: two-sided extensions to $\mathbb{Z}$.
* `Papers.arxiv_2410_07922.wolfram_basis_nonconstant_counterexample`: erratum counterexample.

## Source correspondence

* `\label{sec:basis_seq}`: `basisFibSeq`, `basisFibSeq_last_eq_fibSeq`, `basisFibSeqInt`,
  `basisFibSeqInt_last_eq_fibSeqInt`, `fibRecurrence_eq_sum_basisFibSeq`
* `\label{eq:W_rec_orig}`, `\label{eq:W_basis_orig}`: `genRecurrence_rev_eq`, `wolfram_basis_eq`
* `\label{eq:W_rec}`: `genRecurrence`, `isSolution_genRecurrence_iff`, `charPoly_genRecurrence`,
  `basisGenSeq`, `genSeq`, `genSeq_eq_sum_basisGenSeq`, `genRecurrence_eq_sum_basisGenSeq`
* `\label{eq:W_basis}`: `basisGenSeq_eq_sum_last`, `basisGenSeqInt`, `basisGenSeqInt_eq_sum_last`
* `\label{eq:Fnk_basis}`: `basisFibSeq_eq_sum_fibSeq`, `basisFibSeqInt_eq_sum_fibSeqInt`
* Precomputed $\delta$-expansion (eq. (7.10)): `precompDelta`, `genSeq_eq_sum_precompDelta`,
  `genRecurrence_mkSol_eq_sum_precompDelta`

## Formalization Notes

1. Statement discrepancy in Wolfram Lemma 2.2 (`\label{eq:W_basis_orig}` vs. line 603 of
   `arXiv:2410.07922v4`): line 603 remarks that the coefficients $a_j$ in `\label{eq:W_rec_orig}`
   can depend on $n$, whereas `\label{eq:W_basis_orig}` requires constant coefficients;
   `wolfram_basis_nonconstant_counterexample` exhibits a counterexample at $k = 2, i = 0, n = 3$
   over $\mathbb{Z}$ with $a_0(n) = 1$, $a_1(n) = n$.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2410_07922

/-! ### 1. General constant-coefficient recurrence -/

section GenRecurrence

/-- The general $k$-th order constant-coefficient linear recurrence
$f(n) = \sum_{j=1}^k \beta_j f(n - j)$ (`\label{eq:W_rec}` of `arXiv:2410.07922v4`), where
`β ⟨j, _⟩` represents $\beta_{j+1}$. -/
@[expose]
def genRecurrence {k : ℕ} {R : Type*} [CommSemiring R] (β : Fin k → R) : LinearRecurrence R where
  order := k
  coeffs i := β i.rev

/-- Definitional unfolding of `genRecurrence`. -/
theorem genRecurrence_def {k : ℕ} {R : Type*} [CommSemiring R] (β : Fin k → R) :
    genRecurrence β = ⟨k, fun i ↦ β i.rev⟩ := rfl

/-- The order of `genRecurrence β` is `k`. -/
@[simp, grind =]
theorem genRecurrence_order {k : ℕ} {R : Type*} [CommSemiring R] (β : Fin k → R) :
    (genRecurrence β).order = k := rfl

/-- The `i`-th Mathlib recurrence coefficient of `genRecurrence β` is `β i.rev`. -/
@[simp, grind =]
theorem genRecurrence_coeffs {k : ℕ} {R : Type*} [CommSemiring R] (β : Fin k → R) (i : Fin k) :
    (genRecurrence β).coeffs i = β i.rev := rfl

/-- Characterization of solutions to `genRecurrence β`:
$u(n + k) = \sum_{j=0}^{k-1} \beta_j \, u(n + k - 1 - j)$. -/
@[simp]
theorem isSolution_genRecurrence_iff {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (u : ℕ → R) :
    (genRecurrence β).IsSolution u ↔
      ∀ n, u (n + k) = ∑ j : Fin k, β j * u (n + k - 1 - j) := by
  change (∀ n, u (n + k) = ∑ i : Fin k, β i.rev * u (n + i.1)) ↔ _
  refine forall_congr' fun n ↦ ?_
  have hsum :
      ∑ i : Fin k, β i.rev * u (n + i.1) = ∑ j : Fin k, β j * u (n + k - 1 - j.1) := by
    refine Fintype.sum_equiv Fin.revPerm
      (fun i ↦ β i.rev * u (n + i.1)) (fun j ↦ β j * u (n + k - 1 - j.1)) fun i ↦ ?_
    simp only [Fin.revPerm_apply]
    congr 1; apply congrArg u
    have hi := i.isLt; rw [Fin.val_rev]; omega
  rw [hsum]

/-- Relating `genRecurrence` to the reversed indexing
$f(n) = \sum_{j=1}^k a_{k-j} f(n - j)$ (`\label{eq:W_rec_orig}` of `arXiv:2410.07922v4`). -/
theorem genRecurrence_rev_eq {k : ℕ} {R : Type*} [CommSemiring R] (a : Fin k → R) :
    genRecurrence (fun j ↦ a j.rev) = ⟨k, a⟩ := by
  simp only [genRecurrence_def, Fin.rev_rev]

/-- Characteristic polynomial of `genRecurrence β`:
$X^k - \sum_{j=0}^{k-1} \beta_j X^{k - 1 - j}$. -/
@[simp]
theorem charPoly_genRecurrence {k : ℕ} {R : Type*} [CommRing R] (β : Fin k → R) :
    (genRecurrence β).charPoly =
      X ^ k - ∑ j : Fin k, C (β j) * X ^ (k - 1 - j.1) := by
  change (monomial k (1 : R) - ∑ i : Fin k, monomial i.1 (β i.rev)) = _
  simp_rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hi := i.isLt; congr 2; omega

/-- When all $\beta_j = 1$, `genRecurrence` specializes to `fibRecurrence`. -/
@[simp]
theorem genRecurrence_one_eq_fibRecurrence (k : ℕ) (R : Type*) [CommSemiring R] :
    genRecurrence (fun _ : Fin k ↦ (1 : R)) = fibRecurrence k R := by
  rw [genRecurrence_def, fibRecurrence_def]

end GenRecurrence

/-! ### 2. Basis sequences on `ℕ` and linear combinations -/

section BasisNat

/-- The $i$-th basis sequence $W_i : \mathbb{N} \to R$ (`0 ≤ i < k`) solving `genRecurrence β`
with initial values $W_i(j) = \delta_{ij}$ (`\label{eq:W_rec}` of `arXiv:2410.07922v4`). -/
@[expose]
noncomputable def basisGenSeq {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (i : Fin k) : ℕ → R :=
  (genRecurrence β).mkSol (Pi.single i 1)

/-- Definitional unfolding of `basisGenSeq`. -/
theorem basisGenSeq_def {k : ℕ} {R : Type*} [CommSemiring R] (β : Fin k → R) (i : Fin k) :
    basisGenSeq β i = (genRecurrence β).mkSol (Pi.single i 1) := rfl

/-- The $i$-th basis sequence $B_{k,i} : \mathbb{N} \to R$ (`0 ≤ i < k`) for `fibRecurrence k R`
with initial values $B_{k,i}(j) = \delta_{ij}$ (`\label{sec:basis_seq}` of `arXiv:2410.07922v4`). -/
@[expose]
noncomputable def basisFibSeq (k : ℕ) (R : Type*) [CommSemiring R] (i : Fin k) : ℕ → R :=
  (fibRecurrence k R).mkSol (Pi.single (Fin.cast (fibRecurrence_order k R).symm i) 1)

/-- Definitional unfolding of `basisFibSeq`. -/
theorem basisFibSeq_def (k : ℕ) (R : Type*) [CommSemiring R] (i : Fin k) :
    basisFibSeq k R i =
      (fibRecurrence k R).mkSol (Pi.single (Fin.cast (fibRecurrence_order k R).symm i) 1) :=
  rfl

/-- Solution $W(n, k, \gamma)$ of `genRecurrence β` with initial $k$-tuple `γ : Fin k → R`. -/
@[expose]
noncomputable def genSeq {k : ℕ} {R : Type*} [CommSemiring R] (β γ : Fin k → R) : ℕ → R :=
  (genRecurrence β).mkSol γ

/-- Definitional unfolding of `genSeq`. -/
theorem genSeq_def {k : ℕ} {R : Type*} [CommSemiring R] (β γ : Fin k → R) :
    genSeq β γ = (genRecurrence β).mkSol γ := rfl

/-- Specialization of `basisGenSeq` at $\beta_1 = \dots = \beta_k = 1$ equals `basisFibSeq`. -/
@[simp]
theorem basisGenSeq_one_eq_basisFibSeq (k : ℕ) (R : Type*) [CommSemiring R] (i : Fin k) :
    basisGenSeq (fun _ : Fin k ↦ (1 : R)) i = basisFibSeq k R i := by
  rw [basisFibSeq_def]
  refine (fibRecurrence k R).eq_mk_of_is_sol_of_eq_init' ?_ fun j ↦ ?_
  · rw [← genRecurrence_one_eq_fibRecurrence k R, basisGenSeq_def]
    exact (genRecurrence (fun _ : Fin k ↦ (1 : R))).is_sol_mkSol (Pi.single i 1)
  · have hj_lt : (j : ℕ) < k := lt_of_lt_of_eq j.isLt (fibRecurrence_order k R)
    have h1 := (genRecurrence (fun _ : Fin k ↦ (1 : R))).mkSol_eq_init
      ((Pi.single i (1 : R) : Fin k → R)) ⟨j, hj_lt⟩
    change basisGenSeq (fun _ : Fin k ↦ (1 : R)) i (j : ℕ) =
      (Pi.single i (1 : R) : Fin k → R) ⟨j, hj_lt⟩ at h1
    rw [h1]
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_cast]

/-- For `0 < k`, the last Fibonacci basis sequence coincides with `fibSeq k R`. -/
theorem basisFibSeq_last_eq_fibSeq {k : ℕ} (hk : 0 < k) (R : Type*) [CommSemiring R] :
    basisFibSeq k R ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = fibSeq k R := by
  rw [basisFibSeq_def, fibSeq_def hk R]

/-- Each `basisGenSeq β i` is a solution of `genRecurrence β`. -/
theorem basisGenSeq_isSolution {k : ℕ} {R : Type*} [CommSemiring R] (β : Fin k → R) (i : Fin k) :
    (genRecurrence β).IsSolution (basisGenSeq β i) :=
  (genRecurrence β).is_sol_mkSol _

/-- Recurrence relation satisfied by `basisGenSeq β i` on $\mathbb{N}$. -/
theorem basisGenSeq_add_order {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (i : Fin k) (n : ℕ) :
    basisGenSeq β i (n + k) = ∑ j : Fin k, β j * basisGenSeq β i (n + k - 1 - j) :=
  (isSolution_genRecurrence_iff β (basisGenSeq β i)).mp (basisGenSeq_isSolution β i) n

/-- Initial values of `basisGenSeq`: `basisGenSeq β i j = if j = i then 1 else 0`. -/
@[simp]
theorem basisGenSeq_init {k : ℕ} {R : Type*} [CommSemiring R] (β : Fin k → R) (i j : Fin k) :
    basisGenSeq β i j = if j = i then 1 else 0 := by
  rw [basisGenSeq_def, (genRecurrence β).mkSol_eq_init (Pi.single i (1 : R)) j]
  split_ifs with hij
  · subst hij; exact Pi.single_eq_same (ι := Fin k) (M := fun _ : Fin k ↦ R) j 1
  · exact Pi.single_eq_of_ne (ι := Fin k) (M := fun _ : Fin k ↦ R) hij 1

/-- Initial values of `basisFibSeq`: `basisFibSeq k R i j = if j = i then 1 else 0`. -/
@[simp]
theorem basisFibSeq_init (k : ℕ) (R : Type*) [CommSemiring R] (i j : Fin k) :
    basisFibSeq k R i j = if j = i then 1 else 0 := by
  rw [← basisGenSeq_one_eq_basisFibSeq]
  exact basisGenSeq_init (fun _ : Fin k ↦ (1 : R)) i j

/-- Linear-combination expansion $W(n, k, \gamma) = \sum_{i=0}^{k-1} \gamma_i W_i(n)$. -/
theorem genSeq_eq_sum_basisGenSeq {k : ℕ} {R : Type*} [CommSemiring R]
    (β γ : Fin k → R) (n : ℕ) :
    genSeq β γ n = ∑ i : Fin k, γ i * basisGenSeq β i n := by
  let v : ℕ → R := fun m ↦ ∑ i : Fin k, γ i * basisGenSeq β i m
  have hv_mem : v ∈ (genRecurrence β).solSpace := by
    have hv_eq : v = ∑ i : Fin k, γ i • basisGenSeq β i := by ext m; simp [v, Finset.sum_apply]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (γ i)
      (((genRecurrence β).is_sol_iff_mem_solSpace _).mp (basisGenSeq_isSolution β i))
  have hv_init : ∀ j : Fin (genRecurrence β).order, v j = γ j := fun j ↦ by
    have h (i : Fin k) : basisGenSeq β i (j : ℕ) = if (⟨j.1, j.isLt⟩ : Fin k) = i then 1 else 0 :=
      basisGenSeq_init β i ⟨j.1, j.isLt⟩
    simpa [v, h] using congrArg γ (Fin.ext rfl : (⟨j.1, j.isLt⟩ : Fin k) = j)
  exact ((genRecurrence β).eq_mk_of_is_sol_of_eq_init
    (((genRecurrence β).is_sol_iff_mem_solSpace v).mpr hv_mem) hv_init n).symm

/-- Any solution `u` of `genRecurrence β` agreeing with `γ` on `Fin k` equals
$\sum_{i=0}^{k-1} \gamma_i W_i(n)$. -/
theorem genRecurrence_eq_sum_basisGenSeq {k : ℕ} {R : Type*} [CommSemiring R]
    {β : Fin k → R} {u : ℕ → R} (hu : (genRecurrence β).IsSolution u)
    (γ : Fin k → R) (hinit : ∀ j : Fin k, u j = γ j) (n : ℕ) :
    u n = ∑ i : Fin k, γ i * basisGenSeq β i n := by
  rw [(genRecurrence β).eq_mk_of_is_sol_of_eq_init hu hinit n]
  exact genSeq_eq_sum_basisGenSeq β γ n

/-- Any solution `u` of `fibRecurrence k R` agreeing with `γ` on `Fin k` expands as
$B(n, k, \gamma) = \sum_{i=0}^{k-1} \gamma_i B_{k,i}(n)$. -/
theorem fibRecurrence_eq_sum_basisFibSeq {k : ℕ} {R : Type*} [CommSemiring R]
    {u : ℕ → R} (hu : (fibRecurrence k R).IsSolution u)
    (γ : Fin k → R) (hinit : ∀ j : Fin k, u j = γ j) (n : ℕ) :
    u n = ∑ i : Fin k, γ i * basisFibSeq k R i n := by
  rw [← genRecurrence_one_eq_fibRecurrence] at hu
  simpa [basisGenSeq_one_eq_basisFibSeq] using genRecurrence_eq_sum_basisGenSeq hu γ hinit n

end BasisNat

/-! ### 3. Wolfram's Lemma 2.2 and precomputed $\delta$-expansion -/

section WolframLemma

private lemma basisGenSeq_last_eq_zero_of_lt {k : ℕ} {R : Type*} [CommSemiring R]
    (hk : 0 < k) (β : Fin k → R) {m : ℕ} (hm : m < k - 1) :
    basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ m = 0 := by
  have hne : (⟨m, by omega⟩ : Fin k) ≠ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  simpa [hne] using basisGenSeq_init β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨m, by omega⟩

/-- **Wolfram's Lemma 2.2** (`\label{eq:W_basis}` of `arXiv:2410.07922v4`):
over any commutative semiring `R`, for any `i : Fin k` and all `n : ℕ` with `i.1 + 1 ≤ n`,
$W_i(n) = \sum_{s=0}^i \beta_{k + s - i} W_{k-1}(n - s - 1)$. -/
theorem basisGenSeq_eq_sum_last {k : ℕ} {R : Type*} [CommSemiring R]
    (β : Fin k → R) (i : Fin k) {n : ℕ} (hn : i.1 + 1 ≤ n) :
    basisGenSeq β i n =
      ∑ s : Fin (i.1 + 1),
        β ⟨k - 1 - i.1 + s.1, by have := s.isLt; have := i.isLt; omega⟩ *
          basisGenSeq β ⟨k - 1, Nat.sub_lt i.pos Nat.zero_lt_one⟩ (n - s.1 - 1) := by
  have hk : 0 < k := i.pos; have hi_lt : i.1 < k := i.isLt
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let c : ℕ → R := fun s ↦ if hs : s ≤ i.1 then β ⟨k - 1 - i.1 + s, by omega⟩ else 0
  suffices hgoal :
      basisGenSeq β i n = ∑ s ∈ Finset.range (i.1 + 1), c s * basisGenSeq β last (n - s - 1) by
    refine hgoal.trans (Eq.symm ?_)
    have h1 :
        ∑ s : Fin (i.1 + 1),
            β ⟨k - 1 - i.1 + s.1, by have := s.isLt; omega⟩ * basisGenSeq β last (n - s.1 - 1) =
          ∑ s : Fin (i.1 + 1), c s.1 * basisGenSeq β last (n - s.1 - 1) :=
      Finset.sum_congr rfl fun s _ ↦ by simp [c, Nat.lt_succ_iff.mp s.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun s ↦ c s * basisGenSeq β last (n - s - 1)) (i.1 + 1)]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · have hne : (⟨n, hnk⟩ : Fin k) ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [show basisGenSeq β i n = 0 by simpa [hne] using basisGenSeq_init β i ⟨n, hnk⟩, eq_comm]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [basisGenSeq_last_eq_zero_of_lt hk β (by omega), mul_zero]
    · set m : ℕ := n - k
      have hmk : m + k = n := Nat.sub_add_cancel (Nat.le_of_not_lt hnk)
      conv_lhs => rw [← hmk, basisGenSeq_add_order]
      let G : Fin k → R := fun j ↦
        ∑ s ∈ Finset.range (min (i.1 + 1) m), c s * basisGenSeq β last (m + k - 1 - j.1 - s - 1)
      let H : Fin k → R := fun j ↦ if m + k - 1 - j.1 = i.1 then 1 else 0
      have hdecomp (j : Fin k) : basisGenSeq β i (m + k - 1 - j.1) = G j + H j := by
        by_cases hge : i.1 + 1 ≤ m + k - 1 - j.1
        · rw [show H j = 0 from ite_eq_right (fun h ↦ by omega), add_zero,
            ih (m + k - 1 - j.1) (by omega) hge]
          dsimp only [G]
          have htail :
              ∑ s ∈ Finset.Ico (min (i.1 + 1) m) (i.1 + 1),
                c s * basisGenSeq β last (m + k - 1 - j.1 - s - 1) = 0 :=
            Finset.sum_eq_zero fun s hs ↦ by
              have hs1 := (Finset.mem_Ico.mp hs).1; have hs2 := (Finset.mem_Ico.mp hs).2
              rw [basisGenSeq_last_eq_zero_of_lt hk β (by omega), mul_zero]
          rw [← Finset.sum_range_add_sum_Ico _ (Nat.min_le_left (i.1 + 1) m), htail, add_zero]
        · have hG : G j = 0 := Finset.sum_eq_zero fun s hs ↦ by
            have := Finset.mem_range.mp hs
            rw [basisGenSeq_last_eq_zero_of_lt hk β (by omega), mul_zero]
          rw [hG, zero_add]
          simpa [H, Fin.ext_iff] using basisGenSeq_init β i ⟨m + k - 1 - j.1, by omega⟩
      simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
      have hGsum :
          ∑ j : Fin k, β j * G j =
            ∑ s ∈ Finset.range (min (i.1 + 1) m), c s * basisGenSeq β last (n - s - 1) := by
        simp_rw [G, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have := Finset.mem_range.mp hs
        have hrec := basisGenSeq_add_order β last (m - s - 1)
        conv_lhs at hrec => rw [show m - s - 1 + k = n - s - 1 by omega]
        rw [hrec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := j.isLt
        rw [show m + k - 1 - j.1 - s - 1 = m - s - 1 + k - 1 - j.1 by omega]; ring
      rw [hGsum, ← Finset.sum_range_add_sum_Ico _ (Nat.min_le_left (i.1 + 1) m)]
      congr 1
      by_cases hmi : m ≤ i.1
      · have hmin : min (i.1 + 1) m = m := Nat.min_eq_right (by omega)
        have heq_idx : m + k - 1 - (k - 1 - i.1 + m) = i.1 := by omega
        have hHsum : ∑ j : Fin k, β j * H j = c m := by
          rw [Finset.sum_eq_single ⟨k - 1 - i.1 + m, by omega⟩]
          · simp [H, c, hmi, heq_idx]
          · intro j _ hj_ne
            have hj_val : j.1 ≠ k - 1 - i.1 + m := fun h ↦ hj_ne (Fin.ext h)
            simp [H, show m + k - 1 - j.1 ≠ i.1 by omega]
          · intro hm_mem; exact False.elim (hm_mem (Finset.mem_univ _))
        rw [hHsum, hmin, Finset.sum_eq_single m]
        · have h1 : basisGenSeq β last (k - 1) = 1 := by
            simpa [last] using basisGenSeq_init β last last
          rw [show n - m - 1 = k - 1 by omega, h1, mul_one]
        · intro s hs _
          have := (Finset.mem_Ico.mp hs).1; have := (Finset.mem_Ico.mp hs).2
          rw [basisGenSeq_last_eq_zero_of_lt hk β (by omega), mul_zero]
        · intro hm_mem; exact False.elim (hm_mem (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
      · rw [Nat.min_eq_left (by omega), Finset.Ico_self, Finset.sum_empty]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [H, show m + k - 1 - j.1 ≠ i.1 by omega]

/-- Wolfram's Lemma 2.2 in the original indexing (`\label{eq:W_basis_orig}` of
`arXiv:2410.07922v4`): for a constant-coefficient recurrence `⟨k, a⟩ : LinearRecurrence R`,
$\mathscr{W}_i(n) = \sum_{j=0}^i a_{i-j} \mathscr{W}_{k-1}(n - j - 1)$ for all $n \ge i + 1$. -/
theorem wolfram_basis_eq {k : ℕ} {R : Type*} [CommSemiring R]
    (a : Fin k → R) (i : Fin k) {n : ℕ} (hn : i.1 + 1 ≤ n) :
    (⟨k, a⟩ : LinearRecurrence R).mkSol (Pi.single i 1) n =
      ∑ j : Fin (i.1 + 1),
        a ⟨i.1 - j.1, by have := j.isLt; have := i.isLt; omega⟩ *
          (⟨k, a⟩ : LinearRecurrence R).mkSol
            (Pi.single ⟨k - 1, Nat.sub_lt i.pos Nat.zero_lt_one⟩ 1) (n - j.1 - 1) := by
  have transfer (m : Fin k) :
      (⟨k, a⟩ : LinearRecurrence R).mkSol (Pi.single m 1) = basisGenSeq (fun r ↦ a r.rev) m :=
    (genRecurrence (fun r ↦ a r.rev)).eq_mk_of_is_sol_of_eq_init'
      (by rw [genRecurrence_rev_eq a]; exact (⟨k, a⟩ : LinearRecurrence R).is_sol_mkSol _)
      (fun j ↦ (⟨k, a⟩ : LinearRecurrence R).mkSol_eq_init (Pi.single m 1) j)
  rw [transfer i, transfer ⟨k - 1, Nat.sub_lt i.pos Nat.zero_lt_one⟩]
  refine (basisGenSeq_eq_sum_last (fun r ↦ a r.rev) i hn).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj := j.isLt; have hi := i.isLt
  congr 1; apply congrArg a; ext; simp only [Fin.val_rev]; omega

/-- Specialization of Wolfram's lemma to `fibRecurrence` (`\label{eq:Fnk_basis}` of
`arXiv:2410.07922v4`): for any $i < k$ and $n \ge i + 1$,
$B_{k,i}(n) = \sum_{s=0}^i F_k(n - s - 1)$. -/
theorem basisFibSeq_eq_sum_fibSeq {k : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin k) {n : ℕ} (hn : i.1 + 1 ≤ n) :
    basisFibSeq k R i n = ∑ s ∈ Finset.range (i.1 + 1), fibSeq k R (n - s - 1) := by
  rw [← basisGenSeq_one_eq_basisFibSeq]
  refine (basisGenSeq_eq_sum_last (fun _ : Fin k ↦ (1 : R)) i hn).trans ?_
  simp only [one_mul, basisGenSeq_one_eq_basisFibSeq, basisFibSeq_last_eq_fibSeq i.pos R]
  exact Fin.sum_univ_eq_sum_range (fun s ↦ fibSeq k R (n - s - 1)) (i.1 + 1)

/-- Precomputed coefficients $\delta_i$ ($0 \le i < k$) for expressing $W(n, k, \gamma)$ solely
in terms of shifts of $W_{k-1}$ (`arXiv:2410.07922v4`, Section 7): $\delta_0 = \gamma_{k-1}$ and
$\delta_i = \sum_{s=0}^{k-i-1} \beta_{s+i+1}\gamma_{k-2-s}$ for $1 \le i < k$. -/
@[expose]
def precompDelta {k : ℕ} {R : Type*} [CommSemiring R] (β γ : Fin k → R) (i : Fin k) : R :=
  if i.1 = 0 then γ ⟨k - 1, Nat.sub_lt i.pos Nat.zero_lt_one⟩
  else ∑ s : Fin (k - i.1),
    β ⟨s.1 + i.1, by have := s.isLt; omega⟩ *
      γ ⟨k - 2 - s.1, by have := s.isLt; have := i.isLt; omega⟩

/-- Evaluation of `precompDelta` at `0`. -/
@[simp]
theorem precompDelta_zero {k : ℕ} {R : Type*} [CommSemiring R] (hk : 0 < k) (β γ : Fin k → R) :
    precompDelta β γ ⟨0, hk⟩ = γ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  simp [precompDelta]

/-- Evaluation of `precompDelta` at a positive index `0 < i.1`. -/
theorem precompDelta_of_pos {k : ℕ} {R : Type*} [CommSemiring R]
    (β γ : Fin k → R) {i : Fin k} (hi : 0 < i.1) :
    precompDelta β γ i =
      ∑ s : Fin (k - i.1),
        β ⟨s.1 + i.1, by have := s.isLt; omega⟩ *
          γ ⟨k - 2 - s.1, by have := s.isLt; have := i.isLt; omega⟩ := by
  simp [precompDelta, hi.ne']

private lemma sum_fin_succ_eq_sum_filter {k' : ℕ} {R : Type*} [AddCommMonoid R]
    (m : Fin k') (f : Fin k' → R) :
    ∑ s : Fin (m.1 + 1), f ⟨s.1, by have := s.isLt; have := m.isLt; omega⟩ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin k' ↦ s.1 ≤ m.1), f s :=
  Finset.sum_nbij'
    (fun s ↦ ⟨s.1, by have := s.isLt; have := m.isLt; omega⟩)
    (fun s ↦ ⟨min s.1 m.1, by omega⟩)
    (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp s.isLt⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun s _ ↦ by ext; dsimp only; exact Nat.min_eq_left (Nat.lt_succ_iff.mp s.isLt))
    (fun s hs ↦ by ext; dsimp only; exact Nat.min_eq_left (Finset.mem_filter.mp hs).2)
    (fun _ _ ↦ rfl)

/-- Expansion of $W(n, k, \gamma)$ in terms of shifts of $W_{k-1}$ and `precompDelta β γ`
(`arXiv:2410.07922v4`, eq. (7.10)): for $k \ge 1$ and $n \ge k - 1$,
$W(n, k, \gamma) = \sum_{i=0}^{k-1} \delta_i W_{k-1}(n - i)$. -/
theorem genSeq_eq_sum_precompDelta {k : ℕ} {R : Type*} [CommSemiring R]
    (hk : 0 < k) (β γ : Fin k → R) {n : ℕ} (hn : k - 1 ≤ n) :
    genSeq β γ n =
      ∑ i : Fin k,
        precompDelta β γ i *
          basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n - i.1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hk' : k' ≤ n := by simpa using hn
  rw [genSeq_eq_sum_basisGenSeq, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : (⟨k'.succ - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin (k' + 1)) = Fin.last k' :=
    Fin.ext rfl
  have hdelta0 : precompDelta β γ (0 : Fin (k' + 1)) = γ (Fin.last k') := by
    rw [show (0 : Fin (k' + 1)) = ⟨0, hk⟩ from rfl, precompDelta_zero hk β γ, hlast]
  rw [hlast, hdelta0, Fin.val_zero, Nat.sub_zero,
    add_comm (γ (Fin.last k') * basisGenSeq β (Fin.last k') n)]
  congr 1
  have hL :
      ∑ m : Fin k', γ m.castSucc * basisGenSeq β m.castSucc n =
        ∑ m : Fin k', ∑ s : Fin k',
          if s.1 ≤ m.1 then
            β ⟨min (k' - m.1 + s.1) k', by omega⟩ * γ m.castSucc *
              basisGenSeq β (Fin.last k') (n - s.1 - 1)
          else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := m.isLt
    rw [basisGenSeq_eq_sum_last β m.castSucc (by simp only [Fin.val_castSucc]; omega),
      Finset.mul_sum]
    have h1 :
        ∑ s : Fin (m.castSucc.1 + 1),
            γ m.castSucc *
              (β ⟨k' + 1 - 1 - m.castSucc.1 + s.1, by have := s.isLt; omega⟩ *
                basisGenSeq β ⟨k' + 1 - 1, Nat.sub_lt m.castSucc.pos Nat.zero_lt_one⟩
                  (n - s.1 - 1)) =
          ∑ s : Fin (m.1 + 1),
            β ⟨min (k' - m.1 + s.1) k', by omega⟩ * γ m.castSucc *
              basisGenSeq β (Fin.last k') (n - s.1 - 1) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs := s.isLt
      have hidx : (⟨k' + 1 - 1 - m.castSucc.1 + s.1, by omega⟩ : Fin (k' + 1)) =
          ⟨min (k' - m.1 + s.1) k', by omega⟩ := by
        ext; simp only [Fin.val_castSucc] at hs ⊢; omega
      rw [hidx, show (⟨k' + 1 - 1, Nat.sub_lt m.castSucc.pos Nat.zero_lt_one⟩ : Fin (k' + 1)) =
        Fin.last k' from Fin.ext (by simp)]; ring
    rw [h1, sum_fin_succ_eq_sum_filter m (fun s ↦
      β ⟨min (k' - m.1 + s.1) k', by omega⟩ * γ m.castSucc *
        basisGenSeq β (Fin.last k') (n - s.1 - 1))]
    rw [Finset.sum_filter]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs := s.isLt
  have hs_pos : 0 < (s.succ : Fin (k' + 1)).1 := by simp
  rw [precompDelta_of_pos β γ hs_pos, Finset.sum_mul,
    show n - (s.succ : Fin (k' + 1)).1 = n - s.1 - 1 by simp only [Fin.val_succ]; omega,
    ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun m ↦ ⟨k' - 1 - max m.1 s.1, by simp only [Fin.val_succ]; omega⟩)
    (fun t ↦ ⟨k' - 1 - t.1, by have := t.isLt; simp only [Fin.val_succ] at *; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun t _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := t.isLt; simp only [Fin.val_succ] at *; omega⟩)
    (fun m hm ↦ by
      have hm_ge := (Finset.mem_filter.mp hm).2
      ext; dsimp only; rw [Nat.max_eq_left hm_ge]; omega)
    (fun t _ ↦ by
      have ht := t.isLt; simp only [Fin.val_succ] at ht
      ext; dsimp only; rw [Nat.max_eq_left (by omega : s.1 ≤ k' - 1 - t.1)]; omega)
    (fun m hm ↦ by
      have hm_ge := (Finset.mem_filter.mp hm).2; have hm_lt := m.isLt
      have hmax : max m.1 s.1 = m.1 := Nat.max_eq_left hm_ge
      have hidx1 : (⟨min (k' - m.1 + s.1) k', by omega⟩ : Fin (k' + 1)) =
          ⟨k' - 1 - max m.1 s.1 + (s.succ : Fin (k' + 1)).1, by
            simp only [Fin.val_succ]; omega⟩ := by
        ext; simp only [Fin.val_succ, hmax]; omega
      have hidx2 : m.castSucc = ⟨k' + 1 - 2 - (k' - 1 - max m.1 s.1), by omega⟩ := by
        ext; simp only [Fin.val_castSucc, hmax]; omega
      rw [hidx1, hidx2])

/-- Variant of `genSeq_eq_sum_precompDelta` stated directly on `(genRecurrence β).mkSol γ`. -/
theorem genRecurrence_mkSol_eq_sum_precompDelta {k : ℕ} {R : Type*} [CommSemiring R]
    (hk : 0 < k) (β γ : Fin k → R) {n : ℕ} (hn : k - 1 ≤ n) :
    (genRecurrence β).mkSol γ n =
      ∑ i : Fin k,
        precompDelta β γ i *
          basisGenSeq β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n - i.1) := by
  rw [← genSeq_def]
  exact genSeq_eq_sum_precompDelta hk β γ hn

end WolframLemma

/-! ### 4. Two-sided extensions to `ℤ` -/

section TwoSided

/-- Two-sided basis sequence $W_i : \mathbb{Z} \to R$ extending `basisGenSeq β i` to negative
integer indices when $\beta_k$ is a unit (`IsUnit (β ⟨k - 1, _⟩)`). -/
noncomputable def basisGenSeqInt {k : ℕ} {R : Type*} [CommRing R]
    (hk : 0 < k) (β : Fin k → R)
    (hunit : IsUnit (β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) (i : Fin k) (n : ℤ) : R :=
  if hn : 0 ≤ n then basisGenSeq β i n.toNat
  else
    have hdec0 : (-(n + (k : ℤ))).toNat < (-n).toNat := by omega
    ((hunit.unit⁻¹ : Rˣ) : R) *
      (basisGenSeqInt hk β hunit i (n + (k : ℤ)) -
        ∑ j : Fin (k - 1),
          have hdec1 : (-(n + ((k - 1 - j.1 : ℕ) : ℤ))).toNat < (-n).toNat := by
            have := j.isLt; omega
          β ⟨j.1, by have := j.isLt; omega⟩ *
            basisGenSeqInt hk β hunit i (n + ((k - 1 - j.1 : ℕ) : ℤ)))
termination_by (-n).toNat

/-- On nonnegative integers `n : ℕ`, `basisGenSeqInt` agrees with `basisGenSeq`. -/
@[simp, grind =]
theorem basisGenSeqInt_natCast {k : ℕ} {R : Type*} [CommRing R]
    (hk : 0 < k) (β : Fin k → R)
    (hunit : IsUnit (β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) (i : Fin k) (n : ℕ) :
    basisGenSeqInt hk β hunit i n = basisGenSeq β i n := by
  rw [basisGenSeqInt]; simp

private lemma sum_univ_castSucc_rec {k' : ℕ} {R : Type*} [CommRing R]
    (β : Fin (k' + 1) → R) (u : Rˣ)
    (hu : β ⟨k', Nat.lt_succ_self k'⟩ = u) (f : ℤ → R) (n : ℤ) :
    ∑ j : Fin (k' + 1), β j * f (n + ((k' + 1 : ℕ) : ℤ) - 1 - j) =
      (∑ j : Fin k', β j.castSucc * f (n + ((k' - j.1 : ℕ) : ℤ))) + (u : R) * f n := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (Fin.last k' : Fin (k' + 1)) = ⟨k', Nat.lt_succ_self k'⟩ := rfl
  have harg0 : n + ((k' + 1 : ℕ) : ℤ) - 1 - ((Fin.last k' : Fin (k' + 1)) : ℤ) = n := by
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]; ring
  rw [harg0, hlast, hu]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := j.isLt
  rw [show n + ((k' + 1 : ℕ) : ℤ) - 1 - (j.castSucc : ℤ) = n + ((k' - j.1 : ℕ) : ℤ) by
    simp only [Fin.val_castSucc]; omega]

/-- The two-sided basis sequence `basisGenSeqInt` satisfies the recurrence
$W_i(n + k) = \sum_{j=0}^{k-1} \beta_j W_i(n + k - 1 - j)$ for all $n \in \mathbb{Z}$. -/
theorem basisGenSeqInt_rec {k : ℕ} {R : Type*} [CommRing R]
    (hk : 0 < k) (β : Fin k → R)
    (hunit : IsUnit (β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) (i : Fin k) (n : ℤ) :
    basisGenSeqInt hk β hunit i (n + k) =
      ∑ j : Fin k, β j * basisGenSeqInt hk β hunit i (n + k - 1 - j) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (m : ℤ) + (k : ℤ) = ((m + k : ℕ) : ℤ) by push_cast; ring,
      basisGenSeqInt_natCast, basisGenSeq_add_order]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := j.isLt
    rw [show ((m + k : ℕ) : ℤ) - 1 - (j : ℤ) = ((m + k - 1 - j.1 : ℕ) : ℤ) by omega,
      basisGenSeqInt_natCast]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hu : β ⟨k', Nat.lt_succ_self k'⟩ = (hunit.unit : R) := hunit.unit_spec.symm
    rw [sum_univ_castSucc_rec β hunit.unit hu _ n]
    have hdef :
        basisGenSeqInt hk β hunit i n =
          ((hunit.unit⁻¹ : Rˣ) : R) *
            (basisGenSeqInt hk β hunit i (n + (k' + 1 : ℕ)) -
              ∑ j : Fin k',
                β j.castSucc * basisGenSeqInt hk β hunit i (n + ((k' - j.1 : ℕ) : ℤ))) := by
      conv_lhs => rw [basisGenSeqInt]; simp only [hn, ↓reduceDIte]
      rfl
    have hu_mul : (hunit.unit : R) * ((hunit.unit⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hdef, ← mul_assoc, hu_mul, one_mul]; ring

private lemma eq_of_twoSidedRec_of_ge {k : ℕ} {R : Type*} [CommRing R]
    (hk : 0 < k) (β : Fin k → R)
    (hunit : IsUnit (β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩))
    {f g : ℤ → R}
    (hf : ∀ n : ℤ, f (n + k) = ∑ j : Fin k, β j * f (n + k - 1 - j))
    (hg : ∀ n : ℤ, g (n + k) = ∑ j : Fin k, β j * g (n + k - 1 - j))
    (N : ℤ) (hge : ∀ n : ℤ, N ≤ n → f n = g n) :
    ∀ n : ℤ, f n = g n := by
  have hbound : ∀ d : ℕ, ∀ n : ℤ, (N - n).toNat ≤ d → f n = g n := by
    intro d
    induction d with
    | zero => exact fun n hd ↦ hge n (by omega)
    | succ d ih =>
      intro n hd
      by_cases hNn : N ≤ n
      · exact hge n hNn
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        have hu : β ⟨k', Nat.lt_succ_self k'⟩ = (hunit.unit : R) := hunit.unit_spec.symm
        have hfk := (hf n).trans (sum_univ_castSucc_rec β hunit.unit hu f n)
        have hgk := (hg n).trans (sum_univ_castSucc_rec β hunit.unit hu g n)
        have hsum_fg :
            ∑ j : Fin k', β j.castSucc * f (n + ((k' - j.1 : ℕ) : ℤ)) =
              ∑ j : Fin k', β j.castSucc * g (n + ((k' - j.1 : ℕ) : ℤ)) :=
          Finset.sum_congr rfl fun j _ ↦ by have := j.isLt; rw [ih _ (by omega)]
        have hnk : f (n + ((k' + 1 : ℕ) : ℤ)) = g (n + ((k' + 1 : ℕ) : ℤ)) := ih _ (by omega)
        rw [hnk, hsum_fg, hgk] at hfk
        have humul : (hunit.unit : R) * f n = (hunit.unit : R) * g n := (add_left_cancel hfk).symm
        have hu_inv : ((hunit.unit⁻¹ : Rˣ) : R) * (hunit.unit : R) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc
          f n = ((hunit.unit⁻¹ : Rˣ) : R) * ((hunit.unit : R) * f n) := by
            rw [← mul_assoc, hu_inv, one_mul]
          _ = ((hunit.unit⁻¹ : Rˣ) : R) * ((hunit.unit : R) * g n) := by rw [humul]
          _ = g n := by rw [← mul_assoc, hu_inv, one_mul]
  exact fun n ↦ hbound (N - n).toNat n le_rfl

/-- **Wolfram's Lemma 2.2 on $\mathbb{Z}$** (`\label{eq:W_basis}` of `arXiv:2410.07922v4`):
when $\beta_k$ is a unit, the two-sided basis sequences satisfy
$W_i(n) = \sum_{s=0}^i \beta_{k+s-i} W_{k-1}(n - s - 1)$ for every integer $n \in \mathbb{Z}$. -/
theorem basisGenSeqInt_eq_sum_last {k : ℕ} {R : Type*} [CommRing R]
    (hk : 0 < k) (β : Fin k → R)
    (hunit : IsUnit (β ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) (i : Fin k) (n : ℤ) :
    basisGenSeqInt hk β hunit i n =
      ∑ s : Fin (i.1 + 1),
        β ⟨k - 1 - i.1 + s.1, by have := s.isLt; have := i.isLt; omega⟩ *
          basisGenSeqInt hk β hunit ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ (n - s.1 - 1) := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  let g : ℤ → R := fun m ↦
    ∑ s : Fin (i.1 + 1),
      β ⟨k - 1 - i.1 + s.1, by have := s.isLt; have := i.isLt; omega⟩ *
        basisGenSeqInt hk β hunit last (m - s.1 - 1)
  have hg : ∀ m : ℤ, g (m + k) = ∑ j : Fin k, β j * g (m + k - 1 - j) := by
    intro m; dsimp only [g]
    have hrec_s (s : Fin (i.1 + 1)) :
        basisGenSeqInt hk β hunit last (m + k - s.1 - 1) =
          ∑ j : Fin k, β j * basisGenSeqInt hk β hunit last (m + k - 1 - j - s.1 - 1) := by
      rw [show m + k - s.1 - 1 = (m - s.1 - 1) + k by ring, basisGenSeqInt_rec]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 2; ring
    simp_rw [hrec_s, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hge : ∀ m : ℤ, ((i.1 + 1 : ℕ) : ℤ) ≤ m → basisGenSeqInt hk β hunit i m = g m := by
    intro m hm
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    rw [basisGenSeqInt_natCast, basisGenSeq_eq_sum_last β i (by omega)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs := s.isLt
    rw [show (m' : ℤ) - s.1 - 1 = ((m' - s.1 - 1 : ℕ) : ℤ) by omega, basisGenSeqInt_natCast]
  exact eq_of_twoSidedRec_of_ge hk β hunit (basisGenSeqInt_rec hk β hunit i) hg
    ((i.1 + 1 : ℕ) : ℤ) hge n

/-- Two-sided basis sequence $B_{k,i} : \mathbb{Z} \to R$ for the $k$-generalized Fibonacci
recurrence (`\label{sec:basis_seq}` of `arXiv:2410.07922v4`). -/
@[expose]
noncomputable def basisFibSeqInt (k : ℕ) (R : Type*) [CommRing R] (hk : 0 < k)
    (i : Fin k) (n : ℤ) : R :=
  basisGenSeqInt hk (fun _ ↦ 1) isUnit_one i n

/-- Definitional unfolding of `basisFibSeqInt`. -/
theorem basisFibSeqInt_def (k : ℕ) (R : Type*) [CommRing R] (hk : 0 < k)
    (i : Fin k) (n : ℤ) :
    basisFibSeqInt k R hk i n = basisGenSeqInt hk (fun _ ↦ 1) isUnit_one i n := rfl

/-- On nonnegative integers `n : ℕ`, `basisFibSeqInt` agrees with `basisFibSeq`. -/
@[simp, grind =]
theorem basisFibSeqInt_natCast (k : ℕ) (R : Type*) [CommRing R] (hk : 0 < k)
    (i : Fin k) (n : ℕ) :
    basisFibSeqInt k R hk i n = basisFibSeq k R i n := by
  rw [basisFibSeqInt_def, basisGenSeqInt_natCast, basisGenSeq_one_eq_basisFibSeq]

private lemma fibSeqInt_add_order_local {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] (n : ℤ) :
    fibSeqInt k R (n + k) = ∑ i : Fin k, fibSeqInt k R (n + i) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (m : ℤ) + (k : ℤ) = ((m + k : ℕ) : ℤ) by push_cast; ring,
      fibSeqInt_natCast, fibSeq_add_order hk R m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (m : ℤ) + (i : ℤ) = ((m + i.1 : ℕ) : ℤ) by push_cast; ring, fibSeqInt_natCast]
  · have hdef := fibSeqInt_of_not_nonneg hk R hn
    rw [← Finset.sum_range (fun i ↦ fibSeqInt k R (n + (i : ℤ))), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [Nat.cast_zero, add_zero]
    rw [hdef]
    ring

/-- For `0 < k`, the last two-sided Fibonacci basis sequence coincides with `fibSeqInt k R` on
all of $\mathbb{Z}$. -/
theorem basisFibSeqInt_last_eq_fibSeqInt (k : ℕ) (R : Type*) [CommRing R] (hk : 0 < k)
    (n : ℤ) :
    basisFibSeqInt k R hk ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ n = fibSeqInt k R n := by
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hfib_rec :
      ∀ m : ℤ, fibSeqInt k R (m + k) =
        ∑ j : Fin k, (1 : R) * fibSeqInt k R (m + k - 1 - j) := fun m ↦ by
    rw [fibSeqInt_add_order_local hk R m]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, one_mul]
    apply congrArg (fibSeqInt k R)
    have hj := j.isLt; rw [Fin.val_rev]; omega
  have hge : ∀ m : ℤ, 0 ≤ m → basisFibSeqInt k R hk last m = fibSeqInt k R m := fun m hm ↦ by
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [basisFibSeqInt_natCast, basisFibSeq_last_eq_fibSeq hk R, fibSeqInt_natCast]
  exact eq_of_twoSidedRec_of_ge hk (fun _ ↦ 1) isUnit_one
    (fun m ↦ basisGenSeqInt_rec hk (fun _ ↦ 1) isUnit_one last m) hfib_rec 0 hge n

/-- Two-sided specialization of Wolfram's lemma to `fibRecurrence` (`\label{eq:Fnk_basis}` of
`arXiv:2410.07922v4`): for all $n \in \mathbb{Z}$,
$B_{k,i}(n) = \sum_{s=0}^i F_k(n - s - 1)$. -/
theorem basisFibSeqInt_eq_sum_fibSeqInt (k : ℕ) (R : Type*) [CommRing R] (hk : 0 < k)
    (i : Fin k) (n : ℤ) :
    basisFibSeqInt k R hk i n =
      ∑ s ∈ Finset.range (i.1 + 1), fibSeqInt k R (n - s - 1) := by
  rw [basisFibSeqInt_def]
  refine (basisGenSeqInt_eq_sum_last hk (fun _ : Fin k ↦ (1 : R)) isUnit_one i n).trans ?_
  simp only [one_mul, ← basisFibSeqInt_def, basisFibSeqInt_last_eq_fibSeqInt k R hk]
  exact Fin.sum_univ_eq_sum_range (fun s ↦ fibSeqInt k R (n - s - 1)) (i.1 + 1)

end TwoSided

/-! ### 5. Verified errata witnesses -/

section ErrataWitnesses

private def varCoeffRecSol {k : ℕ} {R : Type*} [CommSemiring R]
    (a : ℕ → Fin k → R) (init : Fin k → R) : ℕ → R
  | n =>
    if h : n < k then init ⟨n, h⟩
    else
      ∑ j : Fin k,
        have hlt : n - k + j.1 < n := by omega
        a n j * varCoeffRecSol a init (n - k + j.1)

private lemma varCoeffRecSol_lt {k : ℕ} {R : Type*} [CommSemiring R]
    (a : ℕ → Fin k → R) (init : Fin k → R) {n : ℕ} (hn : n < k) :
    varCoeffRecSol a init n = init ⟨n, hn⟩ := by
  rw [varCoeffRecSol]; simp [hn]

private lemma varCoeffRecSol_ge {k : ℕ} {R : Type*} [CommSemiring R]
    (a : ℕ → Fin k → R) (init : Fin k → R) {n : ℕ} (hn : k ≤ n) :
    varCoeffRecSol a init n = ∑ j : Fin k, a n j * varCoeffRecSol a init (n - k + j.1) := by
  rw [varCoeffRecSol]; simp [Nat.not_lt.mpr hn]

/-- Concrete counterexample showing that `\label{eq:W_basis_orig}` fails when the coefficients
$a_j$ depend on $n$ (line 603 remark vs. line 613 of `arXiv:2410.07922v4`): for $k = 2$,
$a_0(n) = 1$, $a_1(n) = n$ over $\mathbb{Z}$, $\mathscr{W}_0(3) = 3 \ne 2 = a_0(m)\mathscr{W}_1(2)$
for every $m \in \mathbb{N}$. -/
theorem wolfram_basis_nonconstant_counterexample :
    ∃ (a : ℕ → Fin 2 → ℤ) (w0 w1 : ℕ → ℤ),
      (w0 0 = 1 ∧ w0 1 = 0) ∧
      (w1 0 = 0 ∧ w1 1 = 1) ∧
      (∀ n ≥ 2, w0 n = a n 1 * w0 (n - 1) + a n 0 * w0 (n - 2)) ∧
      (∀ n ≥ 2, w1 n = a n 1 * w1 (n - 1) + a n 0 * w1 (n - 2)) ∧
      (∀ m : ℕ, w0 3 ≠ a m 0 * w1 (3 - 0 - 1)) := by
  let a : ℕ → Fin 2 → ℤ := fun n ↦ ![1, (n : ℤ)]
  let w0 : ℕ → ℤ := varCoeffRecSol a (Pi.single 0 1)
  let w1 : ℕ → ℤ := varCoeffRecSol a (Pi.single 1 1)
  have hw00 : varCoeffRecSol a (Pi.single 0 1) 0 = 1 := by
    simp [varCoeffRecSol_lt a _ (by omega : 0 < 2)]
  have hw01 : varCoeffRecSol a (Pi.single 0 1) 1 = 0 := by
    simp [varCoeffRecSol_lt a _ (by omega : 1 < 2)]
  have hw10 : varCoeffRecSol a (Pi.single 1 1) 0 = 0 := by
    simp [varCoeffRecSol_lt a _ (by omega : 0 < 2)]
  have hw11 : varCoeffRecSol a (Pi.single 1 1) 1 = 1 := by
    simp [varCoeffRecSol_lt a _ (by omega : 1 < 2)]
  have hstep (init : Fin 2 → ℤ) (n : ℕ) (hn : 2 ≤ n) :
      varCoeffRecSol a init n =
        a n 1 * varCoeffRecSol a init (n - 1) + a n 0 * varCoeffRecSol a init (n - 2) := by
    rw [varCoeffRecSol_ge a _ hn, Fin.sum_univ_two]
    have h1 : n - 2 + 1 = n - 1 := by omega
    simp only [Fin.val_zero, add_zero, Fin.val_one, h1]; ring
  refine ⟨a, w0, w1, ⟨hw00, hw01⟩, ⟨hw10, hw11⟩, hstep _, hstep _, fun m ↦ ?_⟩
  have hw02 : varCoeffRecSol a (Pi.single 0 1) 2 = 1 := by
    rw [hstep _ 2 le_rfl]; simp [a, hw00, hw01]
  have hw03 : varCoeffRecSol a (Pi.single 0 1) 3 = 3 := by
    rw [hstep _ 3 (by omega)]; simp [a, hw01, hw02]
  have hw12 : varCoeffRecSol a (Pi.single 1 1) 2 = 2 := by
    rw [hstep _ 2 le_rfl]; simp [a, hw10, hw11]
  change varCoeffRecSol a (Pi.single 0 1) 3 ≠ a m 0 * varCoeffRecSol a (Pi.single 1 1) (3 - 0 - 1)
  simp [a, hw03, hw12]

end ErrataWitnesses

end Papers.arxiv_2410_07922
