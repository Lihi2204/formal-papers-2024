module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16407.PowerSumSystem
public import Papers.arxiv_2405_16407.Birationality
public import Papers.arxiv_2405_16407.MomentMatrixCompletion
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Generic Unlabeled Sensing Recovery via Birationality and Moment Matrix Completion

This module connects the birationality theorem (`Papers.«arxiv-2405.16407».Birationality`), the
power-sum unlabeled sensing system (`Papers.«arxiv-2405.16407».PowerSumSystem`), and the rank-one
moment matrix completion theory (`Papers.«arxiv-2405.16407».MomentMatrixCompletion`) for
`arXiv:2405.16407v1` under standard Lean axioms.

For `0 < n` and `n + 1 ≤ m` over a field `K` of characteristic zero:
1. We construct the explicit algebraic map
   `f(A*, ξ*) = (A*, p₁(A* ξ*), ..., p_{n+1}(A* ξ*))` as a polynomial map on `(A, x)` together
   with its Zariski-dense image locus and explicit two-sided rational inverse on a principal
   nonempty Zariski-dense open locus `U₂` (`exists_nonzero_denom_and_inverse_poly`,
   `unique_solution_of_eval_denom_ne_zero`, `fMap_open_bijection_and_remark`).
2. Over `K = ℝ`, whenever `(A*, ξ*)` lies in the explicit Zariski-open locus where all coordinate
   denominators `d_j` are nonzero at `(A*, ξ*)` and `y*` is any permutation of `A* ξ*`, the
   `(n + 1)`-equation power-sum system `Q_{n+1} = {q₁ = 0, ..., q_{n+1} = 0}` has the unique
   solution `ξ*`, its real zero locus is `{ξ*}`, and rank-one moment matrix completion (`OptI`)
   recovers `ξ*` uniquely at relaxation order `t ≥ (n + 2) / 2`
   (`usp_powerSum_unique_and_moment_recovery`, `usp_powerSum_minOrder_moment_recovery`).

## Main declarations

* `Papers.«arxiv-2405.16407».exists_nonzero_denom_and_inverse_poly`:
  explicit nonzero denominators `d_j ∈ K[A, z₁, ..., z_{n+1}]` and numerators
  `p_j ∈ K[A, z₁, ..., z_{n+1}]` satisfying `d_j(A, p(Ax)) * x_j = p_j(A, p(Ax))` in
  `K[A, x]`.
* `Papers.«arxiv-2405.16407».unique_solution_of_eval_denom_ne_zero`:
  for any `(A*, ξ*)` with `d_j(A*, p(A* ξ*)) ≠ 0` for all `j` and any permutation `y*` of
  `A* ξ*`, `ξ*` is the unique solution of `IsPowerSumSolution A* y* (n + 1)` over `K`, and every
  `x` satisfying `p_k(A* x) = p_k(A* ξ*)` for `1 ≤ k ≤ n + 1` equals `ξ*`.
* `Papers.«arxiv-2405.16407».exists_open_locus_unique_recovery`:
  there exists a single nonzero polynomial `D ∈ K[A, x]` such that at every `(A*, ξ*)` with
  `D(A*, ξ*) ≠ 0` and every permutation `y*` of `A* ξ*`, `Q_{n+1}` has `ξ*` as its unique
  solution (and over an infinite field such points `(A*, ξ*)` exist).
* `Papers.«arxiv-2405.16407».fMap_birational_open_locus` and
  `Papers.«arxiv-2405.16407».fMap_open_bijection_and_remark`:
  Zariski-dense open bijection `U₁ ≃ U₂` with two-sided rational inverse and unique recovery from
  `(A*, p₁(y*), ..., p_{n+1}(y*)) ∈ U₂`.
* `Papers.«arxiv-2405.16407».systemHalfDegree_uspPoly_le`,
  `Papers.«arxiv-2405.16407».usp_powerSum_unique_and_moment_recovery`, and
  `Papers.«arxiv-2405.16407».usp_powerSum_minOrder_moment_recovery`:
  complete end-to-end recovery over `ℝ` at minimum relaxation order `t = (n + 2) / 2`.

## Source correspondence

* Theorem 1 (`\label{thm:1}`), Remark following Theorem 1, Theorem 3 (`\label{sec:moment}`),
  and Algorithm 3 minimum relaxation order `⌈(n + 1) / 2⌉` (`\label{alg:num}`,
  `\label{conclusion}`) of `arxiv.tex`.
-/

namespace Papers.arxiv_2405_16407

open MvPolynomial
open scoped Matrix

public section GenericRecovery

/-- Substitution homomorphism `K[A, z₁, ..., z_{n+1}] →ₐ[K] K[A, x]` sending
`z_k ↦ p_k(Ax)`. -/
@[expose] noncomputable def fSubstHom {m n : ℕ} (K : Type*) [CommRing K] :
    MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K →ₐ[K] PolyRing m n K :=
  MvPolynomial.aeval (pFamSucc (m := m) (n := n) K)

lemma fSubstHom_def {m n : ℕ} (K : Type*) [CommRing K] :
    fSubstHom (m := m) (n := n) K = MvPolynomial.aeval (pFamSucc (m := m) (n := n) K) := rfl

private lemma range_fSubstHom {m n : ℕ} (K : Type*) [CommRing K] :
    (fSubstHom (m := m) (n := n) K).range =
      Algebra.adjoin K (Set.range (pFamSucc (m := m) (n := n) K)) :=
  (Algebra.adjoin_range_eq_range_aeval K (pFamSucc (m := m) (n := n) K)).symm

/-- Evaluating `fSubstHom K P` at `(A, x)` equals evaluating `P` at
`(A, p₁(Ax), ..., p_{n+1}(Ax))`. -/
lemma eval_fSubstHom {m n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K)
    (P : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K) :
    eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) x) (fSubstHom K P) =
      eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2)
        (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (A *ᵥ x) i ^ (k.1 + 1))) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | mul_X u v hu =>
    simp only [map_mul, hu]
    congr 1
    rcases v with ⟨i, j⟩ | k
    · simp [fSubstHom]
    · simp only [fSubstHom, aeval_X, pFamSucc_inr, eval_X, Sum.elim_inr]
      rw [axPowerSum_def]
      simp only [map_sum, map_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [axEntry_def]
      simp [Matrix.mulVec, dotProduct]

/-- For `0 < n` and `n + 1 ≤ m` over a field `K` of characteristic zero, there exist polynomials
`den_j, num_j ∈ K[A, z₁, ..., z_{n+1}]` such that `den_j(A, p₁(Ax), ..., p_{n+1}(Ax)) ≠ 0` and
`den_j(A, p(Ax)) * x_j = num_j(A, p(Ax))` in `K[A, x]`. -/
theorem exists_nonzero_denom_and_inverse_poly {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] (j : Fin n) :
    ∃ den num : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K,
      fSubstHom K den ≠ 0 ∧
      fSubstHom K den * X (.inr j) = fSubstHom K num := by
  obtain ⟨d, hd_ne, hd_mem, hmul_mem⟩ := exists_denom_mul_X_mem_adjoin_n_succ hn hmn K j
  rw [← range_fSubstHom] at hd_mem hmul_mem
  obtain ⟨den, rfl⟩ := hd_mem
  obtain ⟨num, hnum⟩ := hmul_mem
  exact ⟨den, num, hd_ne, hnum.symm⟩

/-- Pointwise uniqueness from rational inversion: if `(A, ξ)` satisfies
`d_j(A, p(Aξ)) ≠ 0` for all `j : Fin n` with the birational denominators `d_j`, then any
`x : Fin n → K` having the same first `n + 1` power sums `p_k(Ax) = p_k(Aξ)` (`1 ≤ k ≤ n + 1`)
must equal `ξ`. -/
theorem eq_of_powerSums_eq_and_denom_ne_zero {m n : ℕ} (K : Type*) [Field K]
    (den num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
    (hrel : ∀ j : Fin n, fSubstHom K (den j) * X (.inr j) = fSubstHom K (num j))
    (A : Matrix (Fin m) (Fin n) K) (ξ x : Fin n → K)
    (hden : ∀ j : Fin n,
      eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) (fSubstHom K (den j)) ≠ 0)
    (hpsum : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
      (∑ i : Fin m, (A *ᵥ x) i ^ k) = ∑ i : Fin m, (A *ᵥ ξ) i ^ k) :
    x = ξ := by
  ext j
  let ptξ : Var m n → K := Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ
  let ptx : Var m n → K := Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) x
  have hz_eq :
      (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2)
        (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (A *ᵥ x) i ^ (k.1 + 1))) =
      (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2)
        (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (A *ᵥ ξ) i ^ (k.1 + 1))) := by
    ext v
    rcases v with p | k
    · simp
    · exact hpsum (k.1 + 1) (Nat.succ_pos k.1) k.2
  have hev_den : eval ptx (fSubstHom K (den j)) = eval ptξ (fSubstHom K (den j)) := by
    rw [eval_fSubstHom, eval_fSubstHom, hz_eq]
  have hev_num : eval ptx (fSubstHom K (num j)) = eval ptξ (fSubstHom K (num j)) := by
    rw [eval_fSubstHom, eval_fSubstHom, hz_eq]
  have hx_mul := congrArg (eval ptx) (hrel j)
  have hξ_mul := congrArg (eval ptξ) (hrel j)
  simp only [map_mul, eval_X, ptξ, ptx, Sum.elim_inr] at hx_mul hξ_mul
  rw [hev_den, hev_num] at hx_mul
  exact mul_left_cancel₀ (hden j) (hx_mul.trans hξ_mul.symm)

/-- Uniqueness for `Q_{n+1}` on the explicit denominator-nonzero locus: if `(A*, ξ*)` satisfies
`d_j(A*, p(A* ξ*)) ≠ 0` for all `j` and `y* = permuteVec π (A* ξ*)` (or `A* ξ* = permuteVec π y*`),
then `ξ*` is the unique solution of `IsPowerSumSolution A* y* (n + 1)`. -/
theorem unique_solution_of_eval_denom_ne_zero {m n : ℕ} (K : Type*) [Field K]
    (den num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
    (hrel : ∀ j : Fin n, fSubstHom K (den j) * X (.inr j) = fSubstHom K (num j))
    (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) (ξ : Fin n → K)
    (husp : IsUSPSolution A y ξ)
    (hden : ∀ j : Fin n,
      eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) (fSubstHom K (den j)) ≠ 0) :
    ∀ x : Fin n → K, IsPowerSumSolution A y (n + 1) x ↔ x = ξ := by
  intro x
  constructor
  · intro hx
    have hξ := isPowerSumSolution_of_isUSPSolution husp (n + 1)
    rw [isPowerSumSolution_iff] at hx hξ
    refine eq_of_powerSums_eq_and_denom_ne_zero K den num hrel A ξ x hden fun k hk1 hk2 ↦ ?_
    exact (hx k hk1 hk2).trans (hξ k hk1 hk2).symm
  · rintro rfl
    exact isPowerSumSolution_of_isUSPSolution husp (n + 1)

/-- Single-polynomial Zariski-open uniqueness locus: for `0 < n` and `n + 1 ≤ m` over a
characteristic-zero field `K`, there exists a nonzero polynomial `D ∈ K[A, x]` such that for every
`(A*, ξ*)` with `D(A*, ξ*) ≠ 0` and every vector `y*` with `IsUSPSolution A* y* ξ*`, `ξ*` is the
unique solution of the `(n + 1)`-equation power sum system `Q_{n+1}`. -/
theorem exists_open_locus_unique_recovery {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ D : PolyRing m n K, D ≠ 0 ∧
      ∀ (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) (ξ : Fin n → K),
        IsUSPSolution A y ξ →
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0 →
        ∀ x : Fin n → K, IsPowerSumSolution A y (n + 1) x ↔ x = ξ := by
  classical
  choose den num hden_ne hrel using exists_nonzero_denom_and_inverse_poly hn hmn K
  let D : PolyRing m n K := ∏ j : Fin n, fSubstHom K (den j)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j
  refine ⟨D, hD_ne, fun A y ξ husp hD_eval ↦ ?_⟩
  have hden_j : ∀ j : Fin n,
      eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) (fSubstHom K (den j)) ≠ 0 := by
    intro j hj
    apply hD_eval
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  exact unique_solution_of_eval_denom_ne_zero K den num hrel A y ξ husp hden_j

/-- Over any field of characteristic zero (such as `ℚ`, `ℝ`, or `ℂ`), the Zariski-open uniqueness
locus `D(A*, ξ*) ≠ 0` from `exists_open_locus_unique_recovery` is nonempty. -/
theorem exists_sample_point_in_open_locus {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ D : PolyRing m n K, D ≠ 0 ∧
      (∃ (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K),
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0) ∧
      ∀ (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K) (ξ : Fin n → K),
        IsUSPSolution A y ξ →
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0 →
        ∀ x : Fin n → K, IsPowerSumSolution A y (n + 1) x ↔ x = ξ := by
  have _ : Infinite K := CharZero.infinite K
  obtain ⟨D, hD_ne, hD_spec⟩ := exists_open_locus_unique_recovery (m := m) (n := n) hn hmn K
  have hnot_all : ¬ ∀ pt : Var m n → K, eval pt D = 0 := by
    intro hzero
    exact hD_ne (MvPolynomial.funext hzero)
  push Not at hnot_all
  obtain ⟨pt, hpt⟩ := hnot_all
  let A : Matrix (Fin m) (Fin n) K := Matrix.of fun i j ↦ pt (.inl (i, j))
  let ξ : Fin n → K := fun j ↦ pt (.inr j)
  have hpt_eq : Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ = pt := by
    ext v; rcases v with ⟨i, j⟩ | j <;> rfl
  refine ⟨D, hD_ne, ⟨A, ξ, by rwa [hpt_eq]⟩, hD_spec⟩

/-- End-to-end generic unlabeled sensing recovery over `ℝ`:
For `0 < n` and `n + 1 ≤ m`, there exists a nonzero polynomial `D ∈ ℝ[A, x]` defining a nonempty
Zariski-open locus `D(A*, ξ*) ≠ 0` on which, for any permuted measurement vector `y* = π⁻¹(A* ξ*)`
(i.e. `IsUSPSolution A* y* ξ*`) and any moment relaxation order `t ≥ systemHalfDegree g`,
1. `Q_{n+1} = {q₁ = 0, ..., q_{n+1} = 0}` has `ξ*` as its unique real solution;
2. `zeroLocus ℝ (Ideal.span (Set.range g)) = {ξ*}` for `g_k = q_{k+1}`;
3. `OptI g t = {diracTruncMoment ξ* t}` is a singleton and `1 ≤ t`; and
4. every coordinate `ξ* j` is recovered directly from the first row of `truncMomentMatrix ŷ`. -/
theorem usp_powerSum_unique_and_moment_recovery {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m) :
    ∃ D : PolyRing m n ℝ, D ≠ 0 ∧
      (∃ (A : Matrix (Fin m) (Fin n) ℝ) (ξ : Fin n → ℝ),
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0) ∧
      ∀ (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ξ : Fin n → ℝ) (t : ℕ),
        IsUSPSolution A y ξ →
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0 →
        systemHalfDegree (fun k : Fin (n + 1) ↦ uspPoly A y (k.1 + 1)) ≤ t →
        let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun k ↦ uspPoly A y (k.1 + 1)
        (∀ x : Fin n → ℝ, IsPowerSumSolution A y (n + 1) x ↔ x = ξ) ∧
          zeroLocus ℝ (Ideal.span (Set.range g)) = {ξ} ∧
          OptI g t = {diracTruncMoment ξ t} ∧
          1 ≤ t ∧
          ∀ (ht1 : 1 ≤ t), ∀ yHat ∈ OptI g t, ∀ j : Fin n,
            ξ j = truncMomentMatrix yHat ⟨0, by simp⟩ ⟨Finsupp.single j 1, by simp [ht1]⟩ := by
  obtain ⟨D, hD_ne, hD_inh, hD_spec⟩ :=
    exists_sample_point_in_open_locus (m := m) (n := n) hn hmn ℝ
  refine ⟨D, hD_ne, hD_inh, fun A y ξ t husp hD_eval ht ↦ ?_⟩
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun k ↦ uspPoly A y (k.1 + 1)
  have huniq_Q : ∀ x : Fin n → ℝ, IsPowerSumSolution A y (n + 1) x ↔ x = ξ :=
    hD_spec A y ξ husp hD_eval
  have hvar : zeroLocus ℝ (Ideal.span (Set.range g)) = {ξ} := by
    ext x
    rw [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range,
      Set.mem_singleton_iff, ← huniq_Q x, isPowerSumSolution_iff]
    constructor
    · intro hx k hk1 hk2
      have hk := hx ⟨k - 1, by omega⟩
      dsimp only [g] at hk
      rw [show k - 1 + 1 = k by omega] at hk
      change eval x (uspPoly A y k) = 0 at hk
      rwa [eval_uspPoly, sub_eq_zero] at hk
    · intro hx k
      dsimp only [g]
      change eval x (uspPoly A y (k.1 + 1)) = 0
      rw [eval_uspPoly, sub_eq_zero]
      exact hx (k.1 + 1) (Nat.succ_pos k.1) k.2
  have hfin : (zeroLocus ℝ (Ideal.span (Set.range g))).Finite := by
    rw [hvar]; exact Set.finite_singleton ξ
  have ht1 : 1 ≤ t :=
    (one_le_systemHalfDegree_of_ne_bot ⟨ξ, by rw [hvar]; rfl⟩
      (ne_bot_of_finite_zeroLocus hn hfin)).trans ht
  obtain ⟨hopt, hrec⟩ := unique_optI_of_unique_zeroLocus hvar ht
  exact ⟨huniq_Q, hvar, hopt, ht1, fun _ yHat hyHat j ↦ hrec yHat hyHat j⟩

private lemma totalDegree_uspLinearForm_le {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) :
    (uspLinearForm A i).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (uspLinearForm A i) 0]
  rw [uspLinearForm_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- Each power-sum polynomial `uspPoly A y k` has total degree at most `k`. -/
theorem totalDegree_uspPoly_le {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (y : Fin m → R) (k : ℕ) :
    (uspPoly A y k).totalDegree ≤ k := by
  rw [uspPoly_def, sub_eq_add_neg, ← map_neg C]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, max_eq_left (Nat.zero_le _)]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_pow _ k).trans ?_
  calc k * (uspLinearForm A i).totalDegree ≤ k * 1 :=
        Nat.mul_le_mul_left k (totalDegree_uspLinearForm_le A i)
    _ = k := mul_one k

/-- The system half-degree of `{q₁, ..., q_r}` is bounded above by `(r + 1) / 2` (`⌈r / 2⌉`),
so for `Q_{n+1}` (`r = n + 1`) the minimum relaxation order `t = (n + 2) / 2 = ⌈(n + 1) / 2⌉`
suffices. -/
theorem systemHalfDegree_uspPoly_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (r : ℕ) :
    systemHalfDegree (fun k : Fin r ↦ uspPoly A y (k.1 + 1)) ≤ (r + 1) / 2 := by
  refine Finset.sup_le fun k _ ↦ ?_
  rw [Optimization.SumOfSquares.polyHalfDegree_le_iff]
  exact (totalDegree_uspPoly_le A y (k.1 + 1)).trans (by omega)

/-- Minimum-order end-to-end recovery over `ℝ`: for `0 < n` and `n + 1 ≤ m`, on the nonempty
Zariski-open locus `D(A*, ξ*) ≠ 0`, any relaxation order `t ≥ (n + 2) / 2` (`⌈(n + 1) / 2⌉`),
including `t = (n + 2) / 2`, recovers `ξ*` uniquely via `OptI`. -/
theorem usp_powerSum_minOrder_moment_recovery {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m) :
    ∃ D : PolyRing m n ℝ, D ≠ 0 ∧
      (∃ (A : Matrix (Fin m) (Fin n) ℝ) (ξ : Fin n → ℝ),
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0) ∧
      ∀ (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (ξ : Fin n → ℝ) (t : ℕ),
        IsUSPSolution A y ξ →
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ) D ≠ 0 →
        ∀ (ht_min : (n + 2) / 2 ≤ t),
        let g : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun k ↦ uspPoly A y (k.1 + 1)
        (∀ x : Fin n → ℝ, IsPowerSumSolution A y (n + 1) x ↔ x = ξ) ∧
          zeroLocus ℝ (Ideal.span (Set.range g)) = {ξ} ∧
          OptI g t = {diracTruncMoment ξ t} ∧
          ∀ yHat ∈ OptI g t, ∀ j : Fin n,
            ξ j = truncMomentMatrix yHat ⟨0, by simp⟩ ⟨Finsupp.single j 1, by
              have ht1 : 1 ≤ t := by omega
              simp [ht1]⟩ := by
  obtain ⟨D, hD_ne, hD_inh, hD_spec⟩ :=
    usp_powerSum_unique_and_moment_recovery (m := m) (n := n) hn hmn
  refine ⟨D, hD_ne, hD_inh, fun A y ξ t husp hD_eval ht_min ↦ ?_⟩
  have hhalf : systemHalfDegree (fun k : Fin (n + 1) ↦ uspPoly A y (k.1 + 1)) ≤ t :=
    (systemHalfDegree_uspPoly_le A y (n + 1)).trans (by simpa [Nat.add_assoc] using ht_min)
  obtain ⟨huniq_Q, hvar, hopt, _, hrec⟩ := hD_spec A y ξ t husp hD_eval hhalf
  exact ⟨huniq_Q, hvar, hopt, hrec (by omega)⟩

/-- The polynomial map `f(A*, ξ*) = (A*, p₁(A* ξ*), ..., p_{n+1}(A* ξ*))` over a ring `K`. -/
def fMap {m n : ℕ} {K : Type*} [CommRing K] (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K) :
    Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) :=
  (A, fun k ↦ ∑ i : Fin m, (A *ᵥ ξ) i ^ (k.1 + 1))

@[simp] lemma fMap_apply {m n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K) :
    fMap A ξ = (A, fun k ↦ ∑ i : Fin m, (A *ᵥ ξ) i ^ (k.1 + 1)) := by
  rfl

/-- Birationality of `f(A*, ξ*) = (A*, p₁(A* ξ*), ..., p_{n+1}(A* ξ*))` on Zariski principal
open sets for `0 < n` and `n + 1 ≤ m` over any characteristic-zero field `K`: there exist a
polynomial `H` with nonzero pullback in `K[A, x]` and numerator polynomials `num_j` giving a
nonempty Zariski-open injectivity and rational-inversion locus. -/
theorem fMap_birational_open_locus {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ (H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K),
      fSubstHom K H ≠ 0 ∧
      (∀ j : Fin n, fSubstHom K H * X (.inr j) = fSubstHom K (num j)) ∧
      (∃ (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K),
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2)
          (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (A *ᵥ ξ) i ^ (k.1 + 1))) H ≠ 0) ∧
      (∀ (A₁ A₂ : Matrix (Fin m) (Fin n) K) (ξ₁ ξ₂ : Fin n → K),
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A₁ p.1 p.2) (fMap A₁ ξ₁).2) H ≠ 0 →
        fMap A₁ ξ₁ = fMap A₂ ξ₂ → A₁ = A₂ ∧ ξ₁ = ξ₂) ∧
      (∀ (A : Matrix (Fin m) (Fin n) K) (ξ : Fin n → K),
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) (fMap A ξ).2) H ≠ 0 →
        ∀ j : Fin n,
          ξ j = eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) (fMap A ξ).2) (num j) /
            eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) (fMap A ξ).2) H) := by
  classical
  have _ : Infinite K := CharZero.infinite K
  choose den num₀ hden_ne hrel₀ using exists_nonzero_denom_and_inverse_poly hn hmn K
  let H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K := ∏ j : Fin n, den j
  let prod_other : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K :=
    fun j ↦ ∏ i ∈ Finset.univ.erase j, den i
  let num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K :=
    fun j ↦ prod_other j * num₀ j
  have hH_split : ∀ j : Fin n, H = prod_other j * den j := fun j ↦ by
    dsimp only [H, prod_other]
    rw [← Finset.prod_erase_mul Finset.univ den (Finset.mem_univ j)]
  have hfH_ne : fSubstHom K H ≠ 0 := by
    dsimp only [H]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j
  have hrel : ∀ j : Fin n, fSubstHom K H * X (.inr j) = fSubstHom K (num j) := fun j ↦ by
    rw [hH_split j, map_mul, mul_assoc, hrel₀ j]
    simp [num, map_mul]
  have hnot_all : ¬ ∀ pt : Var m n → K, eval pt (fSubstHom K H) = 0 := by
    intro hzero
    exact hfH_ne (MvPolynomial.funext hzero)
  push Not at hnot_all
  obtain ⟨pt, hpt⟩ := hnot_all
  let A₀ : Matrix (Fin m) (Fin n) K := Matrix.of fun i j ↦ pt (.inl (i, j))
  let ξ₀ : Fin n → K := fun j ↦ pt (.inr j)
  have hpt_eq : Sum.elim (fun p : Fin m × Fin n ↦ A₀ p.1 p.2) ξ₀ = pt := by
    ext v; rcases v with ⟨i, j⟩ | j <;> rfl
  have hA₀_eval : eval (Sum.elim (fun p : Fin m × Fin n ↦ A₀ p.1 p.2)
      (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (A₀ *ᵥ ξ₀) i ^ (k.1 + 1))) H ≠ 0 := by
    rw [← eval_fSubstHom, hpt_eq]
    exact hpt
  refine ⟨H, num, hfH_ne, hrel, ⟨A₀, ξ₀, hA₀_eval⟩, ?_, ?_⟩
  · intro A₁ A₂ ξ₁ ξ₂ hH₁ hf_eq
    have hA : A₁ = A₂ := congrArg Prod.fst hf_eq
    subst hA
    have hp : ∀ k : ℕ, 1 ≤ k → k ≤ n + 1 →
        (∑ i : Fin m, (A₁ *ᵥ ξ₂) i ^ k) = ∑ i : Fin m, (A₁ *ᵥ ξ₁) i ^ k := by
      intro k hk1 hk2
      have hfz := congrFun (congrArg Prod.snd hf_eq) ⟨k - 1, by omega⟩
      dsimp only [fMap] at hfz
      rw [show k - 1 + 1 = k by omega] at hfz
      exact hfz.symm
    have hden_all : ∀ j : Fin n,
        eval (Sum.elim (fun p : Fin m × Fin n ↦ A₁ p.1 p.2) ξ₁) (fSubstHom K H) ≠ 0 := by
      intro _
      rwa [eval_fSubstHom]
    have hξ := eq_of_powerSums_eq_and_denom_ne_zero K (fun _ ↦ H) num hrel A₁ ξ₁ ξ₂ hden_all hp
    exact ⟨rfl, hξ.symm⟩
  · intro A ξ hH_eval j
    have hev := congrArg (eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) ξ)) (hrel j)
    simp only [map_mul, eval_X, Sum.elim_inr] at hev
    rw [eval_fSubstHom, eval_fSubstHom] at hev
    change (eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) (fMap A ξ).2) H) * ξ j =
      eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2) (fMap A ξ).2) (num j) at hev
    exact (eq_div_iff hH_eval).mpr (by rw [mul_comm]; exact hev)

/-- Zariski-dense open bijection `U₁ ≃ U₂` with explicit two-sided rational inverse `gInv` and
unique `Q_{n+1}` recovery for every `(A*, y*)` satisfying `(A*, p₁(y*), ..., p_{n+1}(y*)) ∈ U₂`. -/
theorem fMap_open_bijection_and_remark {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] [CharZero K] :
    ∃ (H : MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K)
      (num : Fin n → MvPolynomial ((Fin m × Fin n) ⊕ Fin (n + 1)) K),
      let fU : Matrix (Fin m) (Fin n) K × (Fin n → K) →
          Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) := fun p ↦ fMap p.1 p.2
      let flat1 : Matrix (Fin m) (Fin n) K × (Fin n → K) → Var m n → K :=
        fun p ↦ Sum.elim (fun ij : Fin m × Fin n ↦ p.1 ij.1 ij.2) p.2
      let flat2 : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) →
          ((Fin m × Fin n) ⊕ Fin (n + 1) → K) :=
        fun q ↦ Sum.elim (fun ij : Fin m × Fin n ↦ q.1 ij.1 ij.2) q.2
      let U2 : Set (Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K)) :=
        {q ∈ Set.range fU | eval (flat2 q) H ≠ 0}
      let U1 : Set (Matrix (Fin m) (Fin n) K × (Fin n → K)) := fU ⁻¹' U2
      let gInv : Matrix (Fin m) (Fin n) K × (Fin (n + 1) → K) →
          Matrix (Fin m) (Fin n) K × (Fin n → K) := fun q ↦
        (q.1, fun j ↦ eval (flat2 q) (num j) / eval (flat2 q) H)
      U1.Nonempty ∧ U2.Nonempty ∧
        MvPolynomial.zariskiClosure K (flat1 '' U1) = Set.univ ∧
        MvPolynomial.zariskiClosure K (flat2 '' U2) =
          MvPolynomial.zariskiClosure K (flat2 '' Set.range fU) ∧
        Set.BijOn fU U1 U2 ∧
        (∀ p ∈ U1, gInv (fU p) = p) ∧ (∀ q ∈ U2, fU (gInv q) = q) ∧
        ∀ (A : Matrix (Fin m) (Fin n) K) (y : Fin m → K),
          (A, fun k : Fin (n + 1) ↦ ∑ i : Fin m, y i ^ (k.1 + 1)) ∈ U2 →
          ∃! ξ : Fin n → K, (A, ξ) ∈ U1 ∧
            ∀ x : Fin n → K, IsPowerSumSolution A y (n + 1) x ↔ x = ξ := by
  have _ : Infinite K := CharZero.infinite K
  obtain ⟨H, num, hfH_ne, _, ⟨A₀, ξ₀, hA₀⟩, hinj, hinv⟩ := fMap_birational_open_locus hn hmn K
  refine ⟨H, num, ?_⟩
  intro fU flat1 flat2 U2 U1 gInv
  have hp₀ : (A₀, ξ₀) ∈ U1 := ⟨⟨(A₀, ξ₀), rfl⟩, hA₀⟩
  have hq₀ : fU (A₀, ξ₀) ∈ U2 := hp₀
  have hdense1 : MvPolynomial.zariskiClosure K (flat1 '' U1) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true, MvPolynomial.mem_zariskiClosure_iff]
    intro P hP
    have hmul_zero : ∀ pt : Var m n → K, eval pt (P * fSubstHom K H) = 0 := by
      intro pt
      rw [map_mul]
      by_cases hH_pt : eval pt (fSubstHom K H) = 0
      · rw [hH_pt, mul_zero]
      · let A : Matrix (Fin m) (Fin n) K := Matrix.of fun i j ↦ pt (.inl (i, j))
        let ξ : Fin n → K := fun j ↦ pt (.inr j)
        have hpt_eq : flat1 (A, ξ) = pt := by
          ext w; rcases w with ⟨i, j⟩ | j <;> rfl
        have hmemU1 : (A, ξ) ∈ U1 := by
          refine ⟨⟨(A, ξ), rfl⟩, ?_⟩
          change eval (Sum.elim (fun p : Fin m × Fin n ↦ A p.1 p.2)
            (fun k : Fin (n + 1) ↦ ∑ i : Fin m, (A *ᵥ ξ) i ^ (k.1 + 1))) H ≠ 0
          rw [← eval_fSubstHom]
          change eval (flat1 (A, ξ)) (fSubstHom K H) ≠ 0
          rwa [hpt_eq]
        have hP_pt : eval pt P = 0 := by
          simpa [aeval_eq_eval, hpt_eq] using hP (flat1 (A, ξ)) ⟨(A, ξ), hmemU1, rfl⟩
        rw [hP_pt, zero_mul]
    have hprod_eq : P * fSubstHom K H = 0 := MvPolynomial.funext hmul_zero
    have hP0 : P = 0 := (mul_eq_zero.mp hprod_eq).resolve_right hfH_ne
    simp [hP0]
  have hdense2 : MvPolynomial.zariskiClosure K (flat2 '' U2) =
      MvPolynomial.zariskiClosure K (flat2 '' Set.range fU) := by
    apply le_antisymm
    · exact (MvPolynomial.zariskiClosure K).monotone
        (Set.image_mono fun _ hq ↦ hq.1)
    · intro z hz
      rw [MvPolynomial.mem_zariskiClosure_iff] at hz ⊢
      intro Q hQ
      apply hz Q
      rintro _ ⟨_, ⟨⟨A, ξ⟩, rfl⟩, rfl⟩
      have hpull_U1 : ∀ v ∈ flat1 '' U1, aeval v (fSubstHom K Q) = 0 := by
        rintro _ ⟨⟨A', ξ'⟩, hU1', rfl⟩
        rw [aeval_eq_eval, eval_fSubstHom]
        simpa [aeval_eq_eval, flat2, fU, fMap] using
          hQ (flat2 (fU (A', ξ'))) ⟨fU (A', ξ'), hU1', rfl⟩
      have hmem_cl : flat1 (A, ξ) ∈ MvPolynomial.zariskiClosure K (flat1 '' U1) := by
        rw [hdense1]; trivial
      have hev0 := (MvPolynomial.mem_zariskiClosure_iff.mp hmem_cl) (fSubstHom K Q) hpull_U1
      rw [aeval_eq_eval, eval_fSubstHom] at hev0
      simpa [aeval_eq_eval, flat2, fU, fMap] using hev0
  have hbij : Set.BijOn fU U1 U2 := by
    refine ⟨fun _ hp ↦ hp, ?_, ?_⟩
    · rintro ⟨A₁, ξ₁⟩ ⟨_, hH₁⟩ ⟨A₂, ξ₂⟩ _ h_eq
      exact Prod.ext (hinj A₁ A₂ ξ₁ ξ₂ hH₁ h_eq).1 (hinj A₁ A₂ ξ₁ ξ₂ hH₁ h_eq).2
    · rintro q ⟨⟨p, rfl⟩, hqH⟩
      exact ⟨p, ⟨⟨p, rfl⟩, hqH⟩, rfl⟩
  have hleft : ∀ p ∈ U1, gInv (fU p) = p := by
    rintro ⟨A, ξ⟩ ⟨_, hH⟩
    refine Prod.ext rfl (funext fun j ↦ ?_)
    exact (hinv A ξ hH j).symm
  have hright : ∀ q ∈ U2, fU (gInv q) = q := by
    rintro q ⟨⟨p, rfl⟩, hqH⟩
    have hp : p ∈ U1 := ⟨⟨p, rfl⟩, hqH⟩
    rw [hleft p hp]
  refine ⟨⟨(A₀, ξ₀), hp₀⟩, ⟨fU (A₀, ξ₀), hq₀⟩, hdense1, hdense2, hbij, hleft, hright, ?_⟩
  intro A y hyU2
  rcases hyU2 with ⟨⟨⟨A₁, ξ⟩, hf_eq⟩, hyH⟩
  have hA : A₁ = A := congrArg Prod.fst hf_eq
  subst hA
  have hξU1 : (A₁, ξ) ∈ U1 := by
    refine ⟨⟨(A₁, ξ), rfl⟩, ?_⟩
    dsimp only [fU] at hf_eq ⊢
    rwa [hf_eq]
  have hQ : ∀ x : Fin n → K, IsPowerSumSolution A₁ y (n + 1) x ↔ x = ξ := by
    intro x
    have hpy : ∀ k : Fin (n + 1),
        ∑ i : Fin m, (A₁ *ᵥ ξ) i ^ (k.1 + 1) = ∑ i : Fin m, y i ^ (k.1 + 1) :=
      fun k ↦ congrFun (congrArg Prod.snd hf_eq) k
    constructor
    · intro hx
      rw [isPowerSumSolution_iff] at hx
      have hfx : fMap A₁ x = fMap A₁ ξ := by
        refine Prod.ext rfl (funext fun k ↦ ?_)
        dsimp only [fMap]
        rw [hx (k.1 + 1) (Nat.succ_pos k.1) k.2, ← hpy k]
      exact (hinj A₁ A₁ ξ x hξU1.2 hfx.symm).2.symm
    · rintro rfl
      rw [isPowerSumSolution_iff]
      intro k hk1 hk2
      have hk := hpy ⟨k - 1, by omega⟩
      dsimp only at hk
      rwa [show k - 1 + 1 = k by omega] at hk
  exact ⟨ξ, ⟨hξU1, hQ⟩, fun ξ' ⟨_, hQ'⟩ ↦ (hQ ξ').mp ((hQ' ξ').mpr rfl)⟩

end GenericRecovery

end Papers.arxiv_2405_16407
