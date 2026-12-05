module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07570.LanguageCompleteness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Relational Completeness for Finitely Weighted KAT (`lem:Rel`, `thm:Rel`, Appendix A.2)

This module formalizes Section 5 (`main.tex:396-443`) and Appendix A.2 (`main.tex:670-694`) of
Igor Sedlár, *Completeness of Finitely Weighted Kleene Algebra With Tests* (`arXiv:2407.07570`):
possibly infinite `Q × Q` matrices `Mat Q S`, Lemma 3 (`lem:Rel`), weighted transition systems
`WeightedTransitionSystem`, the Cayley embedding `cay` and Cayley system `cayleySystem`, the path
weight characterization (Appendix A.2 Claim, `main.tex:689-691`), the main Cayley homomorphism
Claim (`main.tex:438-440`), Theorem 3 (`thm:Rel`, `main.tex:426-429`), the non-idempotent
counterexample on `TruncThree`, and joint non-vacuity witnesses on `FinTropical 2` and
`FinLukasiewicz 2`.

## Main definitions

* `Mat Q S`: possibly infinite `Q × Q` matrices with entries in `S` (`main.tex:416`).
* `Mat.kleeneSAlgebraWithTestsOfIdem`: **Lemma 3 (`lem:Rel`, `main.tex:418-420`)** for any state
  type `Q` and finite additively idempotent copo-semiring `S` (in particular any finite
  `CopiSemiring S`).
* `WeightedTransitionSystem α Φ S Q` and `WeightedTransitionSystem.eval` (**Definition 10**,
  `main.tex:402-416`).
* `cay`, `cayleySystem`: Pratt/Kozen–Smith weighted Cayley construction (`main.tex:431-440`).
* `Mat.pathWeight`: weight `∏_{i < n} A_{x_i, x_{i+1}}` of a length-`n` path in `A`
  (`main.tex:120, 690`).

## Main results

* `cay_injective`: injectivity of the Cayley embedding `cay` (`main.tex:437`).
* `cay_stdGuardedLang_eq_cayleySystem_eval` (**Main Claim**, `main.tex:438-440`):
  `cay (𝒢(e)) = M(e)` for every `e : KATExp α Φ S`.
* `stdGuardedLang_pow_eq_finSup_pathWeight` (**Appendix A.2 Claim**, `main.tex:689-691`):
  `(𝒢(e)^n)(u) = ⨆_{x ∈ [w,v], |x| = n} M(e)(x)` whenever `v = w ⋄ u`.
* `relational_completeness` (**Theorem 3**, `thm:Rel`, `main.tex:426-429`): for every finite
  copi-semiring `S` and finite `α, Φ`, `KAT(S) ⊨ e ≈ f` if and only if `M(e) = M(f)` for every
  `S`-transition system `M` on a countable non-empty state set `Q`.
* `truncThree_mat_counterexample_non_idem`: counterexample showing additive idempotence of `S`
  is necessary for Lemma 3 under Definition 1.
* `witness_esik_kuich_finLukasiewicz`, `witness_language_and_relational_finTropical`,
  `witness_skiRental_nontrivial`: non-degenerate joint non-vacuity witnesses on `FinLukasiewicz 2`
  and `FinTropical 2`.
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

universe u v w z

/-! ### Possibly Infinite `Q × Q` Matrices `Mat Q S` and Lemma 3 (`lem:Rel`, `main.tex:407-420`) -/

/-- A (possibly infinite) `Q × Q` matrix with entries in `S` (`main.tex:416`). -/
@[ext]
structure Mat (Q S : Type*) where
  /-- Matrix entry `A_{i, j}` at row `i` and column `j`. -/
  entry : Q → Q → S

namespace Mat

section Operations

variable {Q S : Type*}

/-- Zero `Q × Q` matrix (`main.tex:413`). -/
@[expose] def zero [Zero S] : Mat Q S := ⟨fun _ _ ↦ 0⟩

/-- Identity `Q × Q` matrix (`main.tex:413, 416`). -/
noncomputable def one [Zero S] [One S] : Mat Q S :=
  ⟨fun i j ↦ by classical exact if i = j then 1 else 0⟩

/-- Entrywise matrix addition (`main.tex:409`). -/
@[expose] def add [Add S] (A B : Mat Q S) : Mat Q S :=
  ⟨fun i j ↦ A.entry i j + B.entry i j⟩

/-- Possibly infinite matrix multiplication `(A · B)_{i, j} = ⨆_{k ∈ Q} A_{i, k} · B_{k, j}`
via `finSup` (`main.tex:119, 410`). -/
noncomputable def mul [AddCommMonoid S] [Mul S] [Finite S] (A B : Mat Q S) : Mat Q S :=
  ⟨fun i j ↦ finSup fun k : Q ↦ A.entry i k * B.entry k j⟩

/-- Right scalar action `(A ⊙ s)_{i, j} = A_{i, j} · s` (`main.tex:412`). -/
@[expose] def smulRight [Mul S] (A : Mat Q S) (s : S) : Mat Q S :=
  ⟨fun i j ↦ A.entry i j * s⟩

/-- Scalar diagonal matrix `M(s)` with `s` on the main diagonal and `0` elsewhere
(`main.tex:416`). -/
noncomputable def diagScalar [Zero S] (s : S) : Mat Q S :=
  ⟨fun i j ↦ by classical exact if i = j then s else 0⟩

/-- Diagonal `{0, 1}` test matrix `M(P)` for a subset `P ⊆ Q` (`main.tex:407`). -/
noncomputable def diagTest [Zero S] [One S] (P : Set Q) : Mat Q S :=
  ⟨fun i j ↦ by classical exact if i = j ∧ i ∈ P then 1 else 0⟩

/-- Predicate identifying diagonal `{0, 1}` test matrices in `Mat Q S` (`main.tex:407`). -/
@[expose] def IsTest [Zero S] [One S] (A : Mat Q S) : Prop :=
  ∃ P : Set Q, A = diagTest P

/-- Diagonal Boolean complement `Ā` swapping `0 ↔ 1` on the main diagonal and keeping off-diagonal
entries `0` (`main.tex:414, 416`). -/
noncomputable def testCompl [Zero S] [One S] (A : Mat Q S) : Mat Q S :=
  ⟨fun i j ↦ by classical exact if i = j ∧ A.entry i i = 0 then 1 else 0⟩

/-- `n`-th power of a matrix `A : Mat Q S`. -/
noncomputable def powMat [CopoSemiring S] [Finite S] (A : Mat Q S) : ℕ → Mat Q S
  | 0 => one
  | n + 1 => mul (powMat A n) A

/-- Kleene star `(A∗)_{i, j} = ⨆_{n : ℕ} (A ^ n)_{i, j}` (`main.tex:125, 411`). -/
noncomputable def kstar [CopoSemiring S] [Finite S] (A : Mat Q S) : Mat Q S :=
  ⟨fun i j ↦ finSup fun n : ℕ ↦ (powMat A n).entry i j⟩

/-- Weight `A(x) = ∏_{i < n} A_{x_i, x_{i+1}}` of a length-`n` path `x : Fin (n + 1) → Q` in `A`
(`main.tex:125, 690`). -/
def pathWeight [CommSemiring S] (A : Mat Q S) (n : ℕ) (x : Fin (n + 1) → Q) : S :=
  ∏ i : Fin n, A.entry (x i.castSucc) (x i.succ)

@[simp] theorem zero_entry [Zero S] (i j : Q) : (zero : Mat Q S).entry i j = 0 := by rfl

theorem one_entry [Zero S] [One S] (i j : Q) :
    (one : Mat Q S).entry i j = by classical exact if i = j then 1 else 0 := by rfl

@[simp] theorem add_entry [Add S] (A B : Mat Q S) (i j : Q) :
    (add A B).entry i j = A.entry i j + B.entry i j := by rfl

theorem mul_entry [AddCommMonoid S] [Mul S] [Finite S] (A B : Mat Q S) (i j : Q) :
    (mul A B).entry i j = finSup fun k : Q ↦ A.entry i k * B.entry k j := by rfl

@[simp] theorem smulRight_entry [Mul S] (A : Mat Q S) (s : S) (i j : Q) :
    (smulRight A s).entry i j = A.entry i j * s := by rfl

theorem diagTest_entry [Zero S] [One S] (P : Set Q) (i j : Q) :
    (diagTest (S := S) P).entry i j = by classical exact if i = j ∧ i ∈ P then 1 else 0 := by rfl

theorem diagScalar_entry [Zero S] (s : S) (i j : Q) :
    (diagScalar (Q := Q) s).entry i j = by classical exact if i = j then s else 0 := by rfl

theorem testCompl_entry [Zero S] [One S] (A : Mat Q S) (i j : Q) :
    (testCompl A).entry i j = by classical exact if i = j ∧ A.entry i i = 0 then 1 else 0 := by
  rfl

theorem kstar_entry [CopoSemiring S] [Finite S] (A : Mat Q S) (i j : Q) :
    (kstar A).entry i j = finSup fun n : ℕ ↦ (powMat A n).entry i j := by rfl

theorem diagTest_empty [Zero S] [One S] : diagTest (Q := Q) (S := S) ∅ = zero := by
  classical
  ext i j
  simp only [diagTest_entry, Set.mem_empty_iff_false, and_false, ↓reduceIte, zero_entry]

theorem diagTest_univ [Zero S] [One S] : diagTest (Q := Q) (S := S) Set.univ = one := by
  classical
  ext i j
  simp only [diagTest_entry, Set.mem_univ, and_true, one_entry]

theorem diagTest_add [CopoSemiring S] (hidem : ∀ a : S, a + a = a) (P₁ P₂ : Set Q) :
    add (diagTest (S := S) P₁) (diagTest P₂) = diagTest (P₁ ∪ P₂) := by
  classical
  ext i j
  simp only [add_entry, diagTest_entry, Set.mem_union]
  by_cases hij : i = j
  · subst hij
    by_cases h1 : i ∈ P₁ <;> by_cases h2 : i ∈ P₂ <;>
      simp only [h1, h2, true_and, or_true, or_false, ↓reduceIte, add_zero, zero_add, hidem 1]
  · simp only [hij, false_and, ↓reduceIte, add_zero]

theorem testCompl_diagTest [CopoSemiring S] (P : Set Q) :
    testCompl (diagTest (S := S) P) = diagTest Pᶜ := by
  classical
  by_cases h10 : (1 : S) = 0
  · have hzero : ∀ x : S, x = 0 := fun x ↦ by rw [← mul_one x, h10, mul_zero]
    ext i j
    rw [hzero ((testCompl (diagTest P)).entry i j), hzero ((diagTest Pᶜ).entry i j)]
  · ext i j
    simp only [testCompl_entry, diagTest_entry, Set.mem_compl_iff]
    by_cases hij : i = j
    · subst hij
      by_cases hP : i ∈ P
      · simp only [hP, true_and, ↓reduceIte, h10, not_true_eq_false]
      · simp only [hP, true_and, ↓reduceIte, not_false_eq_true]
    · simp only [hij, false_and, ↓reduceIte]

end Operations

section AlgebraicLaws

variable {Q S : Type*} [CopoSemiring S] [Finite S]

private lemma finSup_comm {ι κ : Type*} (hidem : ∀ a : S, a + a = a) (f : ι → κ → S) :
    finSup (fun i ↦ finSup fun j ↦ f i j) = finSup (fun j ↦ finSup fun i ↦ f i j) := by
  refine le_antisymm ?_ ?_
  · refine finSup_le hidem fun i ↦ finSup_le hidem fun j ↦ ?_
    exact (le_finSup (fun i' ↦ f i' j) i).trans (le_finSup (fun j' ↦ finSup fun i' ↦ f i' j') j)
  · refine finSup_le hidem fun j ↦ finSup_le hidem fun i ↦ ?_
    exact (le_finSup (fun j' ↦ f i j') j).trans (le_finSup (fun i' ↦ finSup fun j' ↦ f i' j') i)

theorem mul_assoc_mat (hidem : ∀ a : S, a + a = a) (A B C : Mat Q S) :
    mul (mul A B) C = mul A (mul B C) := by
  ext i j
  simp only [mul_entry, finSup_mul hidem, mul_finSup hidem, mul_assoc]
  exact finSup_comm hidem fun l k ↦ A.entry i k * (B.entry k l * C.entry l j)

theorem one_mul_mat (hidem : ∀ a : S, a + a = a) (A : Mat Q S) :
    mul one A = A := by
  classical
  ext i j
  rw [mul_entry]
  refine le_antisymm ?_ ?_
  · refine finSup_le hidem fun k ↦ ?_
    rw [one_entry]
    split_ifs with h
    · subst h; rw [one_mul]
    · rw [zero_mul]; exact CopoSemiring.zero_le _
  · have h := le_finSup (fun k ↦ (one : Mat Q S).entry i k * A.entry k j) i
    simpa only [one_entry, ↓reduceIte, one_mul] using h

theorem mul_one_mat (hidem : ∀ a : S, a + a = a) (A : Mat Q S) :
    mul A one = A := by
  classical
  ext i j
  rw [mul_entry]
  refine le_antisymm ?_ ?_
  · refine finSup_le hidem fun k ↦ ?_
    rw [one_entry]
    split_ifs with h
    · subst h; rw [mul_one]
    · rw [mul_zero]; exact CopoSemiring.zero_le _
  · have h := le_finSup (fun k ↦ A.entry i k * (one : Mat Q S).entry k j) j
    simpa only [one_entry, ↓reduceIte, mul_one] using h

/-- `A ⊙ s = A · M(s)` (`main.tex:412, 416`). -/
theorem smulRight_eq_mul_diagScalar (hidem : ∀ a : S, a + a = a) (A : Mat Q S) (s : S) :
    smulRight A s = mul A (diagScalar s) := by
  classical
  ext i j
  rw [smulRight_entry, mul_entry]
  refine le_antisymm ?_ ?_
  · have h := le_finSup (fun k ↦ A.entry i k * (diagScalar s).entry k j) j
    simpa only [diagScalar_entry, ↓reduceIte] using h
  · refine finSup_le hidem fun k ↦ ?_
    rw [diagScalar_entry]
    split_ifs with h
    · subst h; exact le_rfl
    · rw [mul_zero]; exact CopoSemiring.zero_le _

theorem diagTest_mul (hidem : ∀ a : S, a + a = a) (P₁ P₂ : Set Q) :
    mul (diagTest (S := S) P₁) (diagTest P₂) = diagTest (P₁ ∩ P₂) := by
  classical
  ext i j
  rw [mul_entry, diagTest_entry]
  refine le_antisymm ?_ ?_
  · refine finSup_le hidem fun k ↦ ?_
    simp only [diagTest_entry, Set.mem_inter_iff]
    by_cases h1 : i = k ∧ i ∈ P₁
    · by_cases h2 : k = j ∧ k ∈ P₂
      · rcases h1 with ⟨rfl, h1⟩
        rcases h2 with ⟨rfl, h2⟩
        simp only [h1, h2, true_and, ↓reduceIte, one_mul, le_refl]
      · simp only [h1, h2, ↓reduceIte, mul_zero, CopoSemiring.zero_le]
    · simp only [h1, ↓reduceIte, zero_mul, CopoSemiring.zero_le]
  · split_ifs with h
    · obtain ⟨rfl, h1, h2⟩ := h
      have hle := le_finSup (fun k ↦ (diagTest (S := S) P₁).entry i k *
        (diagTest (S := S) P₂).entry k i) i
      simpa only [diagTest_entry, h1, h2, and_self, ↓reduceIte, one_mul] using hle
    · exact CopoSemiring.zero_le _

theorem powMat_succ_left (hidem : ∀ a : S, a + a = a) (A : Mat Q S) (n : ℕ) :
    powMat A (n + 1) = mul A (powMat A n) := by
  induction n with
  | zero =>
    change mul one A = mul A one
    rw [one_mul_mat hidem, mul_one_mat hidem]
  | succ n ih =>
    change mul (powMat A (n + 1)) A = mul A (mul (powMat A n) A)
    rw [ih, mul_assoc_mat hidem]

end AlgebraicLaws

/-- **Lemma 3 (`lem:Rel`, `main.tex:418-420`)**: For any state set `Q` and any finite additively
idempotent copo-semiring `S` (in particular any finite copi-semiring `S`), `Mat Q S` is a Kleene
`S`-algebra with tests. -/
@[instance_reducible]
noncomputable def kleeneSAlgebraWithTestsOfIdem {Q S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) : KleeneSAlgebraWithTests S (Mat Q S) where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc _ _ _ := by ext i j; exact add_assoc _ _ _
  zero_add _ := by ext i j; exact zero_add _
  add_zero _ := by ext i j; exact add_zero _
  add_comm _ _ := by ext i j; exact add_comm _ _
  nsmul k A := ⟨fun i j ↦ k • A.entry i j⟩
  nsmul_zero _ := by ext i j; exact zero_nsmul _
  nsmul_succ _ _ := by ext i j; exact succ_nsmul _ _
  left_distrib A B C := by
    ext i j
    change (mul A (add B C)).entry i j = (add (mul A B) (mul A C)).entry i j
    simp only [mul_entry, add_entry, mul_add, finSup_add hidem]
  right_distrib A B C := by
    ext i j
    change (mul (add A B) C).entry i j = (add (mul A C) (mul B C)).entry i j
    simp only [mul_entry, add_entry, add_mul, finSup_add hidem]
  zero_mul A := by
    ext i j
    change (mul zero A).entry i j = (zero : Mat Q S).entry i j
    simp only [mul_entry, zero_entry, zero_mul, finSup_zero hidem]
  mul_zero A := by
    ext i j
    change (mul A zero).entry i j = (zero : Mat Q S).entry i j
    simp only [mul_entry, zero_entry, mul_zero, finSup_zero hidem]
  mul_assoc := mul_assoc_mat hidem
  one_mul := one_mul_mat hidem
  mul_one := mul_one_mat hidem
  npow n A := powMat A n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  le A B := ∀ i j, A.entry i j ≤ B.entry i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ i j := (h₁ i j).trans (h₂ i j)
  le_antisymm _ _ h₁ h₂ := by ext i j; exact le_antisymm (h₁ i j) (h₂ i j)
  sup := add
  le_sup_left A B i j := copo_le_add_right (A.entry i j) (B.entry i j)
  le_sup_right A B i j := copo_le_add_left (A.entry i j) (B.entry i j)
  sup_le _ _ _ ha hb i j := copo_add_le_of_idem hidem (ha i j) (hb i j)
  bot := zero
  bot_le _ _ _ := CopoSemiring.zero_le _
  add_eq_sup _ _ := rfl
  kstar := kstar
  one_le_kstar A i j := by
    change (one : Mat Q S).entry i j ≤ (kstar A).entry i j
    rw [kstar_entry]
    exact le_finSup (fun n : ℕ ↦ (powMat A n).entry i j) 0
  mul_kstar_le_kstar A i j := by
    change (mul A (kstar A)).entry i j ≤ (kstar A).entry i j
    rw [mul_entry, kstar_entry]
    refine finSup_le hidem fun k ↦ ?_
    rw [kstar_entry, mul_finSup hidem]
    refine finSup_le hidem fun n ↦ ?_
    calc A.entry i k * (powMat A n).entry k j
        ≤ (mul A (powMat A n)).entry i j :=
          le_finSup (fun m ↦ A.entry i m * (powMat A n).entry m j) k
      _ = (powMat A (n + 1)).entry i j := by rw [powMat_succ_left hidem]
      _ ≤ finSup (fun m : ℕ ↦ (powMat A m).entry i j) :=
          le_finSup (fun m : ℕ ↦ (powMat A m).entry i j) (n + 1)
  kstar_mul_le_kstar A i j := by
    change (mul (kstar A) A).entry i j ≤ (kstar A).entry i j
    rw [mul_entry, kstar_entry]
    refine finSup_le hidem fun k ↦ ?_
    rw [kstar_entry, finSup_mul hidem]
    refine finSup_le hidem fun n ↦ ?_
    calc (powMat A n).entry i k * A.entry k j
        ≤ (mul (powMat A n) A).entry i j :=
          le_finSup (fun m ↦ (powMat A n).entry i m * A.entry m j) k
      _ = (powMat A (n + 1)).entry i j := rfl
      _ ≤ finSup (fun m : ℕ ↦ (powMat A m).entry i j) :=
          le_finSup (fun m : ℕ ↦ (powMat A m).entry i j) (n + 1)
  mul_kstar_le_self A Z h i j := by
    have hpow : ∀ n : ℕ, ∀ a b, (mul Z (powMat A n)).entry a b ≤ Z.entry a b := by
      intro n
      induction n with
      | zero => intro a b; rw [powMat, mul_one_mat hidem]
      | succ n ih =>
        intro a b
        calc (mul Z (powMat A (n + 1))).entry a b
            = (mul (mul Z (powMat A n)) A).entry a b := by rw [powMat, mul_assoc_mat hidem]
          _ ≤ (mul Z A).entry a b := by
            rw [mul_entry, mul_entry]
            exact finSup_mono hidem fun m ↦ copo_mul_le_mul (ih a m) le_rfl
          _ ≤ Z.entry a b := h a b
    change (mul Z (kstar A)).entry i j ≤ Z.entry i j
    rw [mul_entry]
    refine finSup_le hidem fun k ↦ ?_
    rw [kstar_entry, mul_finSup hidem]
    refine finSup_le hidem fun n ↦ ?_
    have h1 : Z.entry i k * (powMat A n).entry k j ≤ (mul Z (powMat A n)).entry i j :=
      le_finSup (fun m ↦ Z.entry i m * (powMat A n).entry m j) k
    exact h1.trans (hpow n i j)
  kstar_mul_le_self A Z h i j := by
    have hpow : ∀ n : ℕ, ∀ a b, (mul (powMat A n) Z).entry a b ≤ Z.entry a b := by
      intro n
      induction n with
      | zero => intro a b; rw [powMat, one_mul_mat hidem]
      | succ n ih =>
        intro a b
        calc (mul (powMat A (n + 1)) Z).entry a b
            = (mul A (mul (powMat A n) Z)).entry a b := by
                rw [powMat_succ_left hidem, mul_assoc_mat hidem]
          _ ≤ (mul A Z).entry a b := by
            rw [mul_entry, mul_entry]
            exact finSup_mono hidem fun m ↦ copo_mul_le_mul le_rfl (ih m b)
          _ ≤ Z.entry a b := h a b
    change (mul (kstar A) Z).entry i j ≤ Z.entry i j
    rw [mul_entry]
    refine finSup_le hidem fun k ↦ ?_
    rw [kstar_entry, finSup_mul hidem]
    refine finSup_le hidem fun n ↦ ?_
    have h1 : (powMat A n).entry i k * Z.entry k j ≤ (mul (powMat A n) Z).entry i j :=
      le_finSup (fun m ↦ (powMat A n).entry i m * Z.entry m j) k
    exact h1.trans (hpow n i j)
  sact := smulRight
  sact_add_left _ _ _ := by ext i j; exact add_mul _ _ _
  sact_zero_left _ := by ext i j; exact zero_mul _
  sact_add_right _ _ _ := by ext i j; exact mul_add _ _ _
  sact_zero_right _ := by ext i j; exact mul_zero _
  sact_one _ := by ext i j; exact mul_one _
  sact_mul _ _ _ := by ext i j; exact (mul_assoc _ _ _).symm
  mul_sact_eq_mul_right A B s := by
    ext i j
    change (mul A B).entry i j * s = (mul A (smulRight B s)).entry i j
    simp only [mul_entry, smulRight_entry, finSup_mul hidem]
    congr 1; funext k; exact mul_assoc _ _ _
  mul_sact_eq_mul_left A B s := by
    ext i j
    change (mul A B).entry i j * s = (mul (smulRight A s) B).entry i j
    simp only [mul_entry, smulRight_entry, finSup_mul hidem]
    congr 1; funext k
    rw [mul_assoc, mul_comm (B.entry k j) s, ← mul_assoc]
  one_sact_star_le s i j := by
    classical
    change (smulRight (one : Mat Q S) (copoStar s)).entry i j ≤
      (kstar (smulRight (one : Mat Q S) s)).entry i j
    rw [smulRight_entry, one_entry, kstar_entry]
    have hpow : ∀ n : ℕ, powMat (smulRight (one : Mat Q S) s) n = smulRight one (s ^ n) := by
      intro n
      induction n with
      | zero => ext a b; simp only [powMat, smulRight_entry, pow_zero, mul_one]
      | succ n ih =>
        rw [powMat, ih, pow_succ]
        ext a b
        rw [mul_entry, smulRight_entry]
        refine le_antisymm ?_ ?_
        · refine finSup_le hidem fun k ↦ ?_
          simp only [smulRight_entry, one_entry]
          by_cases h1 : a = k
          · subst h1
            by_cases h2 : a = b
            · subst h2; simp only [↓reduceIte, one_mul, le_refl]
            · simp only [h2, ↓reduceIte, zero_mul, mul_zero, CopoSemiring.zero_le]
          · simp only [h1, ↓reduceIte, zero_mul, CopoSemiring.zero_le]
        · by_cases hab : a = b
          · subst hab
            have hle := le_finSup (fun k ↦ (smulRight (one : Mat Q S) (s ^ n)).entry a k *
              (smulRight (one : Mat Q S) s).entry k a) a
            simpa only [smulRight_entry, one_entry, ↓reduceIte, one_mul] using hle
          · simp only [one_entry, hab, ↓reduceIte, zero_mul, CopoSemiring.zero_le]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, one_mul]
      rw [← finSup_pow_eq_copoStar hidem s]
      refine finSup_mono hidem fun n ↦ ?_
      rw [hpow n, smulRight_entry, one_entry]
      simp only [↓reduceIte, one_mul, le_refl]
    · simp only [hij, ↓reduceIte, zero_mul, CopoSemiring.zero_le]
  isTest := IsTest
  testCompl := testCompl
  isTest_zero := ⟨∅, diagTest_empty.symm⟩
  isTest_one := ⟨Set.univ, diagTest_univ.symm⟩
  isTest_add := by
    rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
    exact ⟨P₁ ∪ P₂, diagTest_add hidem P₁ P₂⟩
  isTest_mul := by
    rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
    exact ⟨P₁ ∩ P₂, diagTest_mul hidem P₁ P₂⟩
  isTest_compl := by
    rintro _ ⟨P, rfl⟩
    exact ⟨Pᶜ, testCompl_diagTest P⟩
  test_le_one := by
    classical
    rintro _ ⟨P, rfl⟩ i j
    change (diagTest P).entry i j ≤ (one : Mat Q S).entry i j
    simp only [diagTest_entry, one_entry]
    by_cases hij : i = j
    · subst hij
      by_cases hP : i ∈ P
      · simp only [hP, true_and, ↓reduceIte, le_refl]
      · simp only [hP, true_and, ↓reduceIte, CopoSemiring.zero_le]
    · simp only [hij, false_and, ↓reduceIte, le_refl]
  test_mul_idem := by
    rintro _ ⟨P, rfl⟩
    change mul (diagTest P) (diagTest P) = diagTest P
    rw [diagTest_mul hidem, Set.inter_self]
  test_mul_compl := by
    rintro _ ⟨P, rfl⟩
    change mul (diagTest P) (testCompl (diagTest P)) = zero
    rw [testCompl_diagTest, diagTest_mul hidem, Set.inter_compl_self, diagTest_empty]
  test_add_compl := by
    rintro _ ⟨P, rfl⟩
    change add (diagTest P) (testCompl (diagTest P)) = one
    rw [testCompl_diagTest, diagTest_add hidem, Set.union_compl_self, diagTest_univ]

/-- Canonical `KleeneSAlgebraWithTests` instance on `Mat Q S` for any finite copi-semiring `S`
(**Lemma 3**, `lem:Rel`, `main.tex:418-420`). -/
noncomputable instance instKleeneSAlgebraWithTestsOfCopi {Q S' : Type*} [CopiSemiring S']
    [Fintype S'] : KleeneSAlgebraWithTests S' (Mat Q S') :=
  kleeneSAlgebraWithTestsOfIdem CopiSemiring.add_idem

theorem isTest_diagTest {Q S : Type*} [CopoSemiring S] [Fintype S] (hidem : ∀ a : S, a + a = a)
    (P : Set Q) :
    let _inst : KleeneSAlgebraWithTests S (Mat Q S) := kleeneSAlgebraWithTestsOfIdem hidem
    KleeneSAlgebraWithTests.isTest (S := S) (diagTest (S := S) P) :=
  ⟨P, rfl⟩

section PathWeightLaws

variable {Q S : Type*} [CopoSemiring S] [Finite S]

/-- Path-weight expansion of matrix powers `(A^n)_{w, v} = ⨆_{x ∈ [w, v], |x| = n} A(x)`
(`main.tex:120, 690`). -/
theorem powMat_entry_eq_finSup_pathWeight (hidem : ∀ a : S, a + a = a) (A : Mat Q S) (n : ℕ)
    (w v : Q) :
    (powMat A n).entry w v =
      finSup fun x : { x : Fin (n + 1) → Q // x 0 = w ∧ x (Fin.last n) = v } ↦
        A.pathWeight n x.1 := by
  classical
  induction n generalizing v with
  | zero =>
    rw [powMat, one_entry]
    refine le_antisymm ?_ ?_
    · split_ifs with hwv
      · subst hwv
        let x₀ : { x : Fin 1 → Q // x 0 = w ∧ x (Fin.last 0) = w } := ⟨fun _ ↦ w, rfl, rfl⟩
        have h := le_finSup (fun x : { x : Fin 1 → Q // x 0 = w ∧ x (Fin.last 0) = w } ↦
          A.pathWeight 0 x.1) x₀
        simpa only [pathWeight, Finset.univ_eq_empty, Finset.prod_empty] using h
      · exact CopoSemiring.zero_le _
    · refine finSup_le hidem fun x ↦ ?_
      have hwv : w = v := x.2.1.symm.trans x.2.2
      simp only [hwv, ↓reduceIte, pathWeight, Finset.univ_eq_empty, Finset.prod_empty, le_refl]
  | succ n ih =>
    rw [powMat, mul_entry]
    refine le_antisymm ?_ ?_
    · refine finSup_le hidem fun k ↦ ?_
      rw [ih k, finSup_mul hidem]
      refine finSup_le hidem fun x ↦ ?_
      let x' : Fin (n + 2) → Q := fun i ↦ if h : i.val < n + 1 then x.1 ⟨i.val, h⟩ else v
      have hx'0 : x' 0 = w := by
        simp only [x', Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
        exact x.2.1
      have hx'last : x' (Fin.last (n + 1)) = v := by
        simp only [x', Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      have hprod : A.pathWeight (n + 1) x' = A.pathWeight n x.1 * A.entry k v := by
        rw [pathWeight, pathWeight, Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : x' i.castSucc.castSucc = x.1 i.castSucc := by
            have hlt : i.castSucc.castSucc.val < n + 1 := by simp only [Fin.val_castSucc]; omega
            simp only [x', hlt, ↓reduceDIte]
            rfl
          have h2 : x' i.castSucc.succ = x.1 i.succ := by
            have hlt : i.castSucc.succ.val < n + 1 := by
              simp only [Fin.val_succ, Fin.val_castSucc]; omega
            simp only [x', hlt, ↓reduceDIte]
            rfl
          rw [h1, h2]
        · have h1 : x' (Fin.last n).castSucc = k := by
            have hlt : (Fin.last n).castSucc.val < n + 1 := by
              simp only [Fin.val_castSucc, Fin.val_last]; omega
            simp only [x', hlt, ↓reduceDIte]
            exact x.2.2
          have h2 : x' (Fin.last n).succ = v := hx'last
          rw [h1, h2]
      rw [← hprod]
      exact le_finSup (fun y : { y : Fin (n + 2) → Q // y 0 = w ∧ y (Fin.last (n + 1)) = v } ↦
        A.pathWeight (n + 1) y.1) ⟨x', hx'0, hx'last⟩
    · refine finSup_le hidem fun x ↦ ?_
      let k := x.1 (Fin.last n).castSucc
      let x₀ : Fin (n + 1) → Q := fun i ↦ x.1 i.castSucc
      have hx₀0 : x₀ 0 = w := x.2.1
      have hx₀last : x₀ (Fin.last n) = k := rfl
      have hprod : A.pathWeight (n + 1) x.1 = A.pathWeight n x₀ * A.entry k v := by
        rw [pathWeight, pathWeight, Fin.prod_univ_castSucc]
        have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [hlast, x.2.2]
        rfl
      rw [hprod]
      have h1 : A.pathWeight n x₀ ≤ (powMat A n).entry w k := by
        rw [ih k]
        exact le_finSup (fun y : { y : Fin (n + 1) → Q // y 0 = w ∧ y (Fin.last n) = k } ↦
          A.pathWeight n y.1) ⟨x₀, hx₀0, hx₀last⟩
      exact (copo_mul_le_mul h1 le_rfl).trans
        (le_finSup (fun m ↦ (powMat A n).entry w m * A.entry m v) k)

end PathWeightLaws

end Mat

/-- Counterexample showing additive idempotence of `S` is necessary for **Lemma 3 (`lem:Rel`)**
under Definition 1: on the finite non-idempotent copo-semiring `TruncThree`, `(1 + 1) ≠ 1` in
`Mat Unit TruncThree`. -/
theorem truncThree_mat_counterexample_non_idem :
    Mat.add (Mat.one : Mat Unit TruncThree) Mat.one ≠ Mat.one := by
  intro h
  have hc := congrArg (fun M : Mat Unit TruncThree ↦ M.entry () ()) h
  simp only [Mat.add_entry, Mat.one_entry, ↓reduceIte] at hc
  exact TruncThree.one_add_one_ne_one hc

/-! ### Weighted Transition Systems (`Definition 10`, `main.tex:402-417`) -/

/-- **Definition 10 (`main.tex:402-406`)**: An `S`-transition system for `(α, Φ)` on state space
`Q`, assigning a `Q × Q` matrix `rel a` to each action `a : α` and a `{0, 1}`-diagonal test matrix
(specified by `sat p : Q → Bool`, `main.tex:407`) to each atomic test `p : Φ`. -/
@[ext]
structure WeightedTransitionSystem (α Φ S Q : Type*) where
  /-- Weighted transition relation `rel_M : α → S^{Q × Q}` (`main.tex:404`). -/
  rel : α → Mat Q S
  /-- Atomic test satisfaction `sat_M : Φ → Q → Bool` (`main.tex:405, 407`). -/
  sat : Φ → Q → Bool

/-- Extending an `S`-transition system `M` to all `(α, Φ, S)`-expressions (`main.tex:408-415`). -/
noncomputable def WeightedTransitionSystem.eval {α Φ S Q : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (M : WeightedTransitionSystem α Φ S Q) (e : KATExp α Φ S) :
    Mat Q S :=
  let _inst : KleeneSAlgebraWithTests S (Mat Q S) := Mat.kleeneSAlgebraWithTestsOfIdem hidem
  evalKAT M.rel (fun p ↦ Mat.diagTest { q : Q | M.sat p q = true }) e

theorem WeightedTransitionSystem.eval_eq_evalKAT {α Φ S Q : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (M : WeightedTransitionSystem α Φ S Q) (e : KATExp α Φ S) :
    M.eval hidem e =
      let _inst : KleeneSAlgebraWithTests S (Mat Q S) := Mat.kleeneSAlgebraWithTestsOfIdem hidem
      evalKAT M.rel (fun p ↦ Mat.diagTest { q : Q | M.sat p q = true }) e := by
  rfl

/-- Universe-polymorphic soundness of `KAT(S)` over all `S`-transition systems on arbitrary state
sets `Q`. -/
theorem eval_eq_of_stdGuardedLang_eq {α : Type u} {Φ : Type v} {S : Type w} {Q : Type z}
    [Finite α] [Finite Φ] [CopiSemiring S] [Fintype S] {e f : KATExp α Φ S}
    (hG : stdGuardedLang CopiSemiring.add_idem e = stdGuardedLang CopiSemiring.add_idem f)
    (M : WeightedTransitionSystem α Φ S Q) :
    M.eval CopiSemiring.add_idem e = M.eval CopiSemiring.add_idem f := by
  let _inst : KleeneSAlgebraWithTests S (Mat Q S) :=
    Mat.kleeneSAlgebraWithTestsOfIdem CopiSemiring.add_idem
  rw [WeightedTransitionSystem.eval_eq_evalKAT, WeightedTransitionSystem.eval_eq_evalKAT]
  exact evalKAT_eq_of_stdGuardedLang_eq hG M.rel
    (fun p ↦ Mat.isTest_diagTest CopiSemiring.add_idem { q : Q | M.sat p q = true })

/-! ### Cayley Embedding `cay`, Cayley System, and Appendix A.2 (`main.tex:431-442, 670-694`) -/

section Cayley

/-- **Cayley embedding (`main.tex:431-436`)**: maps a guarded series `r : GuardedSeries α Φ S`
to the `GuardedString α Φ × GuardedString α Φ` matrix `cay(r)_{w, v} = r(u)` if `v = w ⋄ u`,
and `0` otherwise. -/
noncomputable def cay {α Φ S : Type*} [Zero S] (r : GuardedSeries α Φ S) :
    Mat (GuardedString α Φ) S :=
  ⟨fun w v ↦ by
    classical
    exact if h : ∃ u : GuardedString α Φ, w.fusion u = some v then
      r.coeff (Classical.choose h)
    else 0⟩

/-- Right-factor uniqueness for guarded-string fusion: `w ⋄ u₁ = some v` and `w ⋄ u₂ = some v`
force `u₁ = u₂`. -/
theorem fusion_right_unique {α Φ : Type*} {w u₁ u₂ v : GuardedString α Φ}
    (h₁ : w.fusion u₁ = some v) (h₂ : w.fusion u₂ = some v) : u₁ = u₂ := by
  have e₁ := (GuardedString.eq_takePrefix_dropSuffix_of_fusion h₁).2.2
  have e₂ := (GuardedString.eq_takePrefix_dropSuffix_of_fusion h₂).2.2
  exact e₁.trans e₂.symm

/-- When `w ⋄ u = some v`, `(cay r).entry w v = r.coeff u`. -/
theorem cay_entry_of_fusion {α Φ S : Type*} [Zero S] (r : GuardedSeries α Φ S)
    {w u v : GuardedString α Φ} (h : w.fusion u = some v) :
    (cay r).entry w v = r.coeff u := by
  classical
  have hex : ∃ u' : GuardedString α Φ, w.fusion u' = some v := ⟨u, h⟩
  simp only [cay, hex, ↓reduceDIte]
  exact congrArg r.coeff (fusion_right_unique (Classical.choose_spec hex) h)

/-- When no `u` satisfies `w ⋄ u = some v`, `(cay r).entry w v = 0`. -/
theorem cay_entry_of_not_fusion {α Φ S : Type*} [Zero S] (r : GuardedSeries α Φ S)
    {w v : GuardedString α Φ} (h : ∀ u : GuardedString α Φ, w.fusion u ≠ some v) :
    (cay r).entry w v = 0 := by
  classical
  have hnex : ¬∃ u : GuardedString α Φ, w.fusion u = some v := by
    rintro ⟨u, hu⟩; exact h u hu
  simp only [cay, hnex, ↓reduceDIte]

private lemma fusion_ofAtom_head {α Φ : Type*} (u : GuardedString α Φ) :
    (GuardedString.ofAtom u.head).fusion u = some u := by
  simpa only [GuardedString.takePrefix_zero, GuardedString.dropSuffix_zero] using
    GuardedString.fusion_takePrefix_dropSuffix u 0

private lemma fusion_ofAtom_tail {α Φ : Type*} (w : GuardedString α Φ) :
    w.fusion (GuardedString.ofAtom w.tail) = some w := by
  simpa only [GuardedString.takePrefix_length, GuardedString.dropSuffix_length] using
    GuardedString.fusion_takePrefix_dropSuffix w w.steps.length

private lemma eq_of_fusion_steps_nil {α Φ : Type*} {w u v : GuardedString α Φ}
    (h : w.fusion u = some v) (hu : u.steps = []) : w = v := by
  obtain ⟨hle, hw, hds⟩ := GuardedString.eq_takePrefix_dropSuffix_of_fusion h
  have hlen : v.steps.length ≤ w.steps.length := by
    have h0 := congrArg (fun τ ↦ τ.steps.length) hds
    simp only [hu, List.length_nil, GuardedString.dropSuffix_steps, List.length_drop] at h0
    omega
  have heq : w.steps.length = v.steps.length := le_antisymm hle hlen
  rw [hw, heq, GuardedString.takePrefix_length]

private lemma fusion_assoc_some {α Φ : Type*} {w u₁ u₂ u v : GuardedString α Φ}
    (h₁ : w.fusion u₁ = some u) (h₂ : u.fusion u₂ = some v) :
    ∃ w' : GuardedString α Φ, u₁.fusion u₂ = some w' ∧ w.fusion w' = some v := by
  obtain ⟨hle₂, hu_eq, hu₂_eq⟩ := GuardedString.eq_takePrefix_dropSuffix_of_fusion h₂
  obtain ⟨hle₁, hw_eq, hu₁_eq⟩ := GuardedString.eq_takePrefix_dropSuffix_of_fusion h₁
  let w' := v.dropSuffix w.steps.length
  have hw_v : w = v.takePrefix w.steps.length := by
    conv_lhs => rw [hw_eq, hu_eq]
    exact GuardedString.takePrefix_takePrefix v hle₁
  have hu₁_w' : u₁ = w'.takePrefix (u.steps.length - w.steps.length) := by
    conv_lhs => rw [hu₁_eq, hu_eq]
    exact GuardedString.dropSuffix_takePrefix v hle₁
  have hu₂_w' : u₂ = w'.dropSuffix (u.steps.length - w.steps.length) := by
    rw [hu₂_eq]
    change v.dropSuffix u.steps.length = (v.dropSuffix w.steps.length).dropSuffix _
    rw [GuardedString.dropSuffix_dropSuffix,
      show w.steps.length + (u.steps.length - w.steps.length) = u.steps.length by omega]
  refine ⟨w', ?_, ?_⟩
  · rw [hu₁_w', hu₂_w']
    exact GuardedString.fusion_takePrefix_dropSuffix w' (u.steps.length - w.steps.length)
  · rw [hw_v]
    exact GuardedString.fusion_takePrefix_dropSuffix v w.steps.length

/-- **Injectivity of `cay` (`main.tex:437`)**: `cay r₁ = cay r₂ → r₁ = r₂`. -/
theorem cay_injective {α Φ S : Type*} [Zero S] :
    Function.Injective (cay (α := α) (Φ := Φ) (S := S)) := by
  intro r₁ r₂ h
  ext u
  have hc := congrArg (fun M : Mat (GuardedString α Φ) S ↦
    M.entry (GuardedString.ofAtom u.head) u) h
  rwa [cay_entry_of_fusion r₁ (fusion_ofAtom_head u),
    cay_entry_of_fusion r₂ (fusion_ofAtom_head u)] at hc

section CayHomBasic

variable {α Φ S : Type*} [CopoSemiring S]

theorem cay_zero : cay (0 : GuardedSeries α Φ S) = Mat.zero := by
  classical
  ext w v
  by_cases hex : ∃ u, w.fusion u = some v
  · obtain ⟨u, hu⟩ := hex
    rw [cay_entry_of_fusion _ hu, GuardedSeries.zero_coeff, Mat.zero_entry]
  · rw [cay_entry_of_not_fusion _ (fun u hu ↦ hex ⟨u, hu⟩), Mat.zero_entry]

theorem cay_one : cay (1 : GuardedSeries α Φ S) = Mat.one := by
  classical
  ext w v
  rw [Mat.one_entry]
  by_cases hwv : w = v
  · subst hwv
    rw [cay_entry_of_fusion _ (fusion_ofAtom_tail w), GuardedSeries.one_coeff]
    simp only [GuardedString.ofAtom_steps, ↓reduceIte]
  · simp only [hwv, ↓reduceIte]
    by_cases hex : ∃ u, w.fusion u = some v
    · obtain ⟨u, hu⟩ := hex
      rw [cay_entry_of_fusion _ hu, GuardedSeries.one_coeff]
      have hne : u.steps ≠ [] := fun hnil ↦ hwv (eq_of_fusion_steps_nil hu hnil)
      simp only [hne, ↓reduceIte]
    · exact cay_entry_of_not_fusion _ (fun u hu ↦ hex ⟨u, hu⟩)

theorem cay_add (r₁ r₂ : GuardedSeries α Φ S) :
    cay (r₁ + r₂) = Mat.add (cay r₁) (cay r₂) := by
  classical
  ext w v
  rw [Mat.add_entry]
  by_cases hex : ∃ u, w.fusion u = some v
  · obtain ⟨u, hu⟩ := hex
    rw [cay_entry_of_fusion _ hu, cay_entry_of_fusion _ hu, cay_entry_of_fusion _ hu,
      GuardedSeries.add_coeff]
  · have hno : ∀ u, w.fusion u ≠ some v := fun u hu ↦ hex ⟨u, hu⟩
    rw [cay_entry_of_not_fusion _ hno, cay_entry_of_not_fusion _ hno,
      cay_entry_of_not_fusion _ hno, add_zero]

theorem cay_smulRight (r : GuardedSeries α Φ S) (s : S) :
    cay (r.smulRight s) = Mat.smulRight (cay r) s := by
  classical
  ext w v
  rw [Mat.smulRight_entry]
  by_cases hex : ∃ u, w.fusion u = some v
  · obtain ⟨u, hu⟩ := hex
    rw [cay_entry_of_fusion _ hu, cay_entry_of_fusion _ hu, GuardedSeries.smulRight_coeff]
  · have hno : ∀ u, w.fusion u ≠ some v := fun u hu ↦ hex ⟨u, hu⟩
    rw [cay_entry_of_not_fusion _ hno, cay_entry_of_not_fusion _ hno, zero_mul]

/-- `cay` maps a guarded test series `testSeries K` to the diagonal test matrix
`diagTest { σ | σ.tail ∈ K }` (`main.tex:437, 693`). -/
theorem cay_testSeries (K : Set (Atom Φ)) :
    cay (GuardedSeries.testSeries (α := α) (S := S) K) =
      Mat.diagTest { σ : GuardedString α Φ | σ.tail ∈ K } := by
  classical
  have hcoeff : ∀ σ : GuardedString α Φ,
      (GuardedSeries.testSeries (α := α) (S := S) K).coeff σ =
        if σ.head ∈ K then (1 : GuardedSeries α Φ S).coeff σ else 0 := by
    intro σ
    rw [← mul_one (GuardedSeries.testSeries (α := α) (S := S) K)]
    exact GuardedSeries.testSeries_mul_coeff K 1 σ
  ext w v
  rw [Mat.diagTest_entry]
  by_cases hwv : w = v
  · subst hwv
    rw [cay_entry_of_fusion _ (fusion_ofAtom_tail w), hcoeff, GuardedSeries.one_coeff]
    simp only [GuardedString.ofAtom_head, GuardedString.ofAtom_steps, Set.mem_ofPred_eq, true_and,
      ↓reduceIte]
  · simp only [hwv, false_and, ↓reduceIte]
    by_cases hex : ∃ u, w.fusion u = some v
    · obtain ⟨u, hu⟩ := hex
      rw [cay_entry_of_fusion _ hu, hcoeff, GuardedSeries.one_coeff]
      have hne : u.steps ≠ [] := fun hnil ↦ hwv (eq_of_fusion_steps_nil hu hnil)
      simp only [hne, ↓reduceIte, ite_self]
    · exact cay_entry_of_not_fusion _ (fun u hu ↦ hex ⟨u, hu⟩)

end CayHomBasic

section CayHomFin

variable {α Φ S : Type*} [CopoSemiring S] [Finite S]

/-- `cay` preserves multiplication (`main.tex:677-685`). -/
theorem cay_mul (hidem : ∀ a : S, a + a = a) (r₁ r₂ : GuardedSeries α Φ S) :
    cay (r₁ * r₂) = Mat.mul (cay r₁) (cay r₂) := by
  classical
  ext w v
  rw [Mat.mul_entry]
  by_cases hex : ∃ w' : GuardedString α Φ, w.fusion w' = some v
  · obtain ⟨w', hw'⟩ := hex
    rw [cay_entry_of_fusion _ hw', GuardedSeries.mul_coeff]
    obtain ⟨hle_w, hw_v, hw'_v⟩ := GuardedString.eq_takePrefix_dropSuffix_of_fusion hw'
    refine le_antisymm ?_ ?_
    · refine copo_sum_le_of_idem hidem fun k _ ↦ ?_
      let u : GuardedString α Φ := v.takePrefix (w.steps.length + k)
      have hwu : w.fusion (w'.takePrefix k) = some u := by
        have h1 : w = u.takePrefix w.steps.length := by
          simp only [u]
          rw [GuardedString.takePrefix_takePrefix v (Nat.le_add_right _ _)]
          exact hw_v
        have h2 : w'.takePrefix k = u.dropSuffix w.steps.length := by
          simp only [u]
          rw [GuardedString.dropSuffix_takePrefix v (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, hw'_v]
        rw [h1, h2]
        exact GuardedString.fusion_takePrefix_dropSuffix u w.steps.length
      have huv : u.fusion (w'.dropSuffix k) = some v := by
        have h2 : w'.dropSuffix k = v.dropSuffix (w.steps.length + k) := by
          rw [hw'_v, GuardedString.dropSuffix_dropSuffix]
        rw [h2]
        exact GuardedString.fusion_takePrefix_dropSuffix v (w.steps.length + k)
      have hle := le_finSup (fun m ↦ (cay r₁).entry w m * (cay r₂).entry m v) u
      rw [cay_entry_of_fusion r₁ hwu, cay_entry_of_fusion r₂ huv] at hle
      exact hle
    · refine finSup_le hidem fun u ↦ ?_
      by_cases h1 : ∃ u₁, w.fusion u₁ = some u
      · obtain ⟨u₁, hu₁⟩ := h1
        by_cases h2 : ∃ u₂, u.fusion u₂ = some v
        · obtain ⟨u₂, hu₂⟩ := h2
          rw [cay_entry_of_fusion r₁ hu₁, cay_entry_of_fusion r₂ hu₂]
          obtain ⟨w'', hu₁₂, hww''⟩ := fusion_assoc_some hu₁ hu₂
          have hweq : w'' = w' := fusion_right_unique hww'' hw'
          subst w''
          obtain ⟨hlen, htp, hds⟩ := GuardedString.eq_takePrefix_dropSuffix_of_fusion hu₁₂
          rw [htp, hds]
          exact copo_single_le_sum
            (f := fun k ↦ r₁.coeff (w'.takePrefix k) * r₂.coeff (w'.dropSuffix k))
            (Finset.mem_range.2 (Nat.lt_succ_of_le hlen))
        · rw [cay_entry_of_not_fusion r₂ (fun u₂ hu₂ ↦ h2 ⟨u₂, hu₂⟩), mul_zero]
          exact CopoSemiring.zero_le _
      · rw [cay_entry_of_not_fusion r₁ (fun u₁ hu₁ ↦ h1 ⟨u₁, hu₁⟩), zero_mul]
        exact CopoSemiring.zero_le _
  · have hno : ∀ w', w.fusion w' ≠ some v := fun w' hw' ↦ hex ⟨w', hw'⟩
    rw [cay_entry_of_not_fusion _ hno]
    symm
    refine le_antisymm (finSup_le hidem fun u ↦ ?_) (CopoSemiring.zero_le _)
    by_cases h1 : ∃ u₁, w.fusion u₁ = some u
    · obtain ⟨u₁, hu₁⟩ := h1
      by_cases h2 : ∃ u₂, u.fusion u₂ = some v
      · obtain ⟨u₂, hu₂⟩ := h2
        obtain ⟨w', _, hww'⟩ := fusion_assoc_some hu₁ hu₂
        exact absurd hww' (hno w')
      · rw [cay_entry_of_not_fusion r₂ (fun u₂ hu₂ ↦ h2 ⟨u₂, hu₂⟩), mul_zero]
    · rw [cay_entry_of_not_fusion r₁ (fun u₁ hu₁ ↦ h1 ⟨u₁, hu₁⟩), zero_mul]

/-- `cay` preserves powers (`main.tex:687-691`). -/
theorem cay_pow (hidem : ∀ a : S, a + a = a) (r : GuardedSeries α Φ S) (n : ℕ) :
    cay (r ^ n) = Mat.powMat (cay r) n := by
  induction n with
  | zero => rw [pow_zero, Mat.powMat, cay_one]
  | succ n ih => rw [pow_succ, Mat.powMat, cay_mul hidem, ih]

end CayHomFin

/-- `cay` preserves Kleene star (`main.tex:686-691`). -/
theorem cay_kstar {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (r : GuardedSeries α Φ S) :
    cay (GuardedSeries.kstar r) = Mat.kstar (cay r) := by
  classical
  ext w v
  rw [Mat.kstar_entry]
  by_cases hex : ∃ u : GuardedString α Φ, w.fusion u = some v
  · obtain ⟨u, hu⟩ := hex
    rw [cay_entry_of_fusion _ hu, GuardedSeries.kstar_coeff]
    congr 1; funext n
    rw [← cay_pow hidem r n, cay_entry_of_fusion _ hu]
  · have hno : ∀ u, w.fusion u ≠ some v := fun u hu ↦ hex ⟨u, hu⟩
    rw [cay_entry_of_not_fusion _ hno]
    have hfun : (fun n : ℕ ↦ (Mat.powMat (cay r) n).entry w v) = fun _ ↦ 0 := by
      funext n
      rw [← cay_pow hidem r n, cay_entry_of_not_fusion _ hno]
    rw [hfun, finSup_zero hidem]

/-- **Cayley `S`-transition system (`main.tex:437, 671`)**: state set `GuardedString α Φ`,
`rel_M(a) = cay(𝒢(a))`, and `sat_M(p)(σ) = σ.tail p` (so `M(p) = cay(𝒢(p))`). -/
noncomputable def cayleySystem {α Φ S : Type*} [CopoSemiring S] :
    WeightedTransitionSystem α Φ S (GuardedString α Φ) where
  rel a := cay (stdGuardedAct a)
  sat p σ := σ.tail p

/-- **Main Claim (`main.tex:438-440`, proved in Appendix A.2 `main.tex:670-694`)**:
For every `(α, Φ, S)`-expression `e`, `cay(𝒢(e)) = M(e)` in the Cayley system `cayleySystem`. -/
theorem cay_stdGuardedLang_eq_cayleySystem_eval {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) :
    cay (stdGuardedLang hidem e) = cayleySystem.eval hidem e := by
  let _instG : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  let _instM : KleeneSAlgebraWithTests S (Mat (GuardedString α Φ) S) :=
    Mat.kleeneSAlgebraWithTestsOfIdem hidem
  have hM_zero : (0 : Mat (GuardedString α Φ) S) = Mat.zero := rfl
  have hM_one : (1 : Mat (GuardedString α Φ) S) = Mat.one := rfl
  have hM_add : ∀ A B : Mat (GuardedString α Φ) S, A + B = Mat.add A B := fun _ _ ↦ rfl
  have hM_mul : ∀ A B : Mat (GuardedString α Φ) S, A * B = Mat.mul A B := fun _ _ ↦ rfl
  have hM_sact : ∀ (A : Mat (GuardedString α Φ) S) (s : S), A ⊙ s = Mat.smulRight A s :=
    fun _ _ ↦ rfl
  have hM_star : ∀ A : Mat (GuardedString α Φ) S, A∗ = Mat.kstar A := fun _ ↦ rfl
  have htest : ∀ b : TestExp Φ,
      cay (evalTest S (stdGuardedTest (α := α) (S := S)) b) =
        evalTest S (fun p ↦ Mat.diagTest { σ : GuardedString α Φ | cayleySystem.sat (α := α)
          (S := S) p σ = true }) b := by
    intro b
    induction b with
    | atom p =>
      rw [evalTest_atom, evalTest_atom, stdGuardedTest_eq]
      exact cay_testSeries { G : Atom Φ | G p = true }
    | compl b ih =>
      rw [evalTest_compl, evalTest_compl, ← ih]
      have hhP : ∀ p : Φ,
          KleeneSAlgebraWithTests.isTest (S := S) (stdGuardedTest (α := α) (S := S) p) :=
        fun p ↦ isTest_stdGuardedTest (α := α) (S := S) p
      obtain ⟨K, hK⟩ := isTest_evalTest S hhP b
      rw [hK]
      change cay (GuardedSeries.testCompl (GuardedSeries.testSeries K)) =
        Mat.testCompl (cay (GuardedSeries.testSeries K))
      rw [GuardedSeries.testCompl_testSeries, cay_testSeries, cay_testSeries,
        Mat.testCompl_diagTest]
      rfl
    | add b c ihb ihc =>
      rw [evalTest_add, evalTest_add, ← ihb, ← ihc, hM_add]
      exact cay_add _ _
    | mul b c ihb ihc =>
      rw [evalTest_mul, evalTest_mul, ← ihb, ← ihc, hM_mul]
      exact cay_mul hidem _ _
    | zero => rw [evalTest_zero, evalTest_zero, hM_zero]; exact cay_zero
    | one => rw [evalTest_one, evalTest_one, hM_one]; exact cay_one
  rw [stdGuardedLang_eq_evalKAT, WeightedTransitionSystem.eval_eq_evalKAT]
  change cay (evalKAT (stdGuardedAct (α := α) (Φ := Φ) (S := S))
      (stdGuardedTest (α := α) (S := S)) e) =
    evalKAT cayleySystem.rel
      (fun p ↦ Mat.diagTest { σ : GuardedString α Φ |
        cayleySystem.sat (α := α) (S := S) p σ = true }) e
  induction e with
  | act a => rw [evalKAT_act, evalKAT_act]; rfl
  | test b => rw [evalKAT_test, evalKAT_test]; exact htest b
  | sact e s ih =>
    rw [evalKAT_sact, evalKAT_sact, ← ih, hM_sact]
    exact cay_smulRight _ s
  | add e f ihe ihf =>
    rw [evalKAT_add, evalKAT_add, ← ihe, ← ihf, hM_add]
    exact cay_add _ _
  | mul e f ihe ihf =>
    rw [evalKAT_mul, evalKAT_mul, ← ihe, ← ihf, hM_mul]
    exact cay_mul hidem _ _
  | star e ih =>
    rw [evalKAT_star, evalKAT_star, ← ih, hM_star]
    exact cay_kstar hidem _

/-- **Appendix A.2 Claim (`main.tex:689-691`)**: For all `n : ℕ`, `e : KATExp α Φ S`, and
`w, u, v ∈ Gs(α, Φ)` with `v = w ⋄ u`, `(𝒢(e)^n)(u) = ⨆_{x ∈ [w, v], |x| = n} M(e)(x)` in the
Cayley transition system `M = cayleySystem`. -/
theorem stdGuardedLang_pow_eq_finSup_pathWeight {α Φ S : Type*} [CopoSemiring S] [Fintype S]
    (hidem : ∀ a : S, a + a = a) (n : ℕ) (e : KATExp α Φ S)
    {w u v : GuardedString α Φ} (hfus : w.fusion u = some v) :
    ((stdGuardedLang hidem e) ^ n).coeff u =
      finSup fun x : { x : Fin (n + 1) → GuardedString α Φ // x 0 = w ∧ x (Fin.last n) = v } ↦
        (cayleySystem.eval hidem e).pathWeight n x.1 := by
  rw [← cay_entry_of_fusion _ hfus, cay_pow hidem,
    cay_stdGuardedLang_eq_cayleySystem_eval hidem e, Mat.powMat_entry_eq_finSup_pathWeight hidem]

end Cayley

/-! ### Theorem 3: Relational Completeness (`thm:Rel`, `main.tex:426-429`) -/

/-- **Theorem 3 (`thm:Rel`, `main.tex:426-429`)**: Relational completeness for finitely weighted
Kleene algebra with tests: for every finite copi-semiring `S` and finite `α, Φ`,
`KAT(S) ⊨ e ≈ f` if and only if `M(e) = M(f)` for every `S`-transition system `M` over a
countable non-empty state set `Q`. -/
theorem relational_completeness {α : Type u} {Φ : Type v} {S : Type w}
    [Finite α] [Finite Φ] [CopiSemiring S] [Fintype S] (e f : KATExp α Φ S) :
    KATValid S e f ↔
      ∀ (Q : Type (max u v)) [Nonempty Q] [Countable Q]
        (M : WeightedTransitionSystem α Φ S Q),
        M.eval CopiSemiring.add_idem e = M.eval CopiSemiring.add_idem f := by
  constructor
  · intro hvalid Q _ _ M
    let _inst : KleeneSAlgebraWithTests S (Mat Q S) :=
      Mat.kleeneSAlgebraWithTestsOfIdem CopiSemiring.add_idem
    rw [WeightedTransitionSystem.eval_eq_evalKAT, WeightedTransitionSystem.eval_eq_evalKAT]
    exact hvalid (Mat Q S) M.rel (fun p ↦ Mat.diagTest { q : Q | M.sat p q = true })
      (fun p ↦ Mat.isTest_diagTest CopiSemiring.add_idem { q : Q | M.sat p q = true })
  · intro hrel
    rw [stdGuardedLang_completeness]
    have hcnt : Countable α := Finite.to_countable
    have hM := hrel (GuardedString α Φ) cayleySystem
    rw [← cay_stdGuardedLang_eq_cayleySystem_eval, ← cay_stdGuardedLang_eq_cayleySystem_eval] at hM
    exact cay_injective hM

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses (`FinLukasiewicz 2` and `FinTropical 2`) -/

section Witnesses

/-- Non-vacuity witness for **Theorem 1 (`thm:EK`)** on the 3-element finite Łukasiewicz
copi-semiring `FinLukasiewicz 2` (which has zero divisors): the denesting law
`(a + b)∗ ≈ a∗ · (b · a∗)∗` holds in `RationalSeries Bool (FinLukasiewicz 2)` and in `KA(S)`,
while `a` and `b` are separated. -/
theorem witness_esik_kuich_finLukasiewicz :
    let e : KAExp Bool (FinLukasiewicz 2) := .star (.add (.char true) (.char false))
    let f : KAExp Bool (FinLukasiewicz 2) :=
      .mul (.star (.char true)) (.star (.mul (.char false) (.star (.char true))))
    (KAValid (FinLukasiewicz 2) e f ∧ RationalSeriesValid CopiSemiring.add_idem e f) ∧
    ¬KAValid (FinLukasiewicz 2) (.char true) (.char false) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro X _ h
    simp only [evalKA_star, evalKA_add, evalKA_mul, evalKA_char]
    exact kstar_add (h true) (h false)
  · rw [← esik_kuich_completeness_of_copi]
    intro X _ h
    simp only [evalKA_star, evalKA_add, evalKA_mul, evalKA_char]
    exact kstar_add (h true) (h false)
  · intro hvalid
    rw [esik_kuich_stdLang_completeness_of_copi] at hvalid
    have hc := congrArg (fun p : FPS Bool (FinLukasiewicz 2) ↦ p.coeff [true]) hvalid
    simp only [stdLang_char, FPS.single_coeff, List.cons.injEq, Bool.true_eq_false, and_true,
      ↓reduceIte] at hc
    have hval := congrArg (fun x : FinLukasiewicz 2 ↦ x.val.val) hc
    change (2 : ℕ) = 0 at hval
    omega

/-- Non-vacuity witness for **Theorem 2 (`thm:Lan`)**, **Corollary 2 (`coro:Lan`)**, and
**Theorem 3 (`thm:Rel`)** on the 3-element truncated tropical copi-semiring `FinTropical 2`:
while-loop unrolling `wpWhile b e ≈ wpIte b (e · wpWhile b e) wpSkip` holds across all weighted
KAT models, rational guarded series, and transition systems, while `a` and `b` are separated. -/
theorem witness_language_and_relational_finTropical :
    let b : TestExp Bool := .atom true
    let e : KATExp Bool Bool (FinTropical 2) := .act true
    let lhs := wpWhile b e
    let rhs := wpIte b (.mul e (wpWhile b e)) wpSkip
    (KATValid (FinTropical 2) lhs rhs ∧
      RationalGuardedSeriesValid CopiSemiring.add_idem lhs rhs ∧
      stdGuardedLang CopiSemiring.add_idem lhs = stdGuardedLang CopiSemiring.add_idem rhs ∧
      ∀ (Q : Type) [Nonempty Q] [Countable Q]
        (M : WeightedTransitionSystem Bool Bool (FinTropical 2) Q),
        M.eval CopiSemiring.add_idem lhs = M.eval CopiSemiring.add_idem rhs) ∧
    ¬KATValid (FinTropical 2) (.act true : KATExp Bool Bool (FinTropical 2)) (.act false) := by
  have hvalid : KATValid (FinTropical 2)
      (wpWhile (.atom true) (.act true))
      (wpIte (.atom true) (.mul (.act true) (wpWhile (.atom true) (.act true))) wpSkip) := by
    intro X _ hA hP hhP
    rw [evalKAT_wpWhile, evalKAT_wpIte, evalKAT_mul, evalKAT_wpWhile, evalKAT_wpSkip,
      evalKAT_act, evalTest_atom, mul_one]
    have hunroll : (hP true * hA true)∗ = 1 + hP true * hA true * (hP true * hA true)∗ := by
      let a := hP true * hA true
      refine le_antisymm ?_ (add_le one_le_kstar mul_kstar_le_kstar)
      refine kstar_le_of_mul_le_right le_self_add ?_
      rw [mul_add, mul_one]
      have h1 : a ≤ a * a∗ := by
        simpa only [mul_one] using mul_le_mul_right (one_le_kstar (a := a)) a
      have h2 : a * (a * a∗) ≤ a * a∗ := mul_le_mul_right mul_kstar_le_kstar a
      exact (add_le h1 h2).trans le_add_self
    calc (hP true * hA true)∗ * KleeneSAlgebraWithTests.testCompl (S := FinTropical 2) (hP true)
        = (1 + hP true * hA true * (hP true * hA true)∗) *
            KleeneSAlgebraWithTests.testCompl (S := FinTropical 2) (hP true) := by rw [← hunroll]
      _ = KleeneSAlgebraWithTests.testCompl (S := FinTropical 2) (hP true) +
            hP true * (hA true * ((hP true * hA true)∗ *
              KleeneSAlgebraWithTests.testCompl (S := FinTropical 2) (hP true))) := by
          rw [add_mul, one_mul, mul_assoc, mul_assoc]
      _ = hP true * (hA true * ((hP true * hA true)∗ *
            KleeneSAlgebraWithTests.testCompl (S := FinTropical 2) (hP true))) +
          KleeneSAlgebraWithTests.testCompl (S := FinTropical 2) (hP true) := add_comm _ _
  refine ⟨⟨hvalid, (language_completeness _ _).1 hvalid, (stdGuardedLang_completeness _ _).1 hvalid,
    (relational_completeness _ _).1 hvalid⟩, ?_⟩
  intro hsep
  rw [stdGuardedLang_completeness] at hsep
  let G₀ : Atom Bool := fun _ ↦ true
  have hc := congrArg (fun r : GuardedSeries Bool Bool (FinTropical 2) ↦
    r.coeff ⟨G₀, [(true, G₀)]⟩) hsep
  simp only [stdGuardedLang_act, stdGuardedAct_coeff] at hc
  have h1 : ∃ H : Atom Bool, [(true, G₀)] = [(true, H)] := ⟨G₀, rfl⟩
  have h2 : ¬∃ H : Atom Bool, [(true, G₀)] = [(false, H)] := by
    rintro ⟨H, hH⟩
    simp only [List.cons.injEq, Prod.mk.injEq, Bool.true_eq_false, false_and] at hH
  simp only [h1, h2, ↓reduceIte] at hc
  have hrank := congrArg FinTropical.rank hc
  change (3 : ℕ) = 0 at hrank
  omega

/-- Non-vacuity witness on the ski-rental expression `skiRentalExp` (`Example 3`, `main.tex:216`)
over `FinTropical 2`: `skiRentalExp` is well-typed and semantically nontrivial (nonzero in the
standard guarded language model). -/
theorem witness_skiRental_nontrivial :
    stdGuardedLang CopiSemiring.add_idem
      (skiRentalExp (α := Bool) (Φ := Bool) (S := FinTropical 2)
        true true false (.fin ⟨1, by omega⟩) (.fin ⟨2, by omega⟩)) ≠ 0 := by
  intro hzero
  let G₀ : Atom Bool := fun _ ↦ false
  have hc := congrArg (fun r : GuardedSeries Bool Bool (FinTropical 2) ↦
    r.coeff (GuardedString.ofAtom G₀)) hzero
  rw [GuardedSeries.zero_coeff] at hc
  let _inst : KleeneSAlgebraWithTests (FinTropical 2) (GuardedSeries Bool Bool (FinTropical 2)) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem CopiSemiring.add_idem
  let b := stdGuardedTest (α := Bool) (S := FinTropical 2) true
  let bc := KleeneSAlgebraWithTests.testCompl (S := FinTropical 2) b
  let body := (stdGuardedAct (Φ := Bool) (S := FinTropical 2) true ⊙
      (FinTropical.fin (n := 2) ⟨1, by decide⟩)) +
    (stdGuardedAct (Φ := Bool) (S := FinTropical 2) true ⊙
      (FinTropical.fin (n := 2) ⟨2, by decide⟩)) *
      stdGuardedAct (Φ := Bool) (S := FinTropical 2) false
  have heq : stdGuardedLang CopiSemiring.add_idem
        (skiRentalExp (α := Bool) (Φ := Bool) (S := FinTropical 2)
          true true false (.fin ⟨1, by omega⟩) (.fin ⟨2, by omega⟩)) =
      (b * body)∗ * bc := by
    rw [stdGuardedLang_eq_evalKAT, evalKAT_skiRentalExp]
  have h1 : bc ≤ (b * body)∗ * bc := by
    have hstar : (1 : GuardedSeries Bool Bool (FinTropical 2)) ≤ (b * body)∗ := one_le_kstar
    have hm : 1 * bc ≤ (b * body)∗ * bc := mul_le_mul_left hstar bc
    simpa only [one_mul] using hm
  have hbc : bc.coeff (GuardedString.ofAtom G₀) = 1 := by
    have hcomp : bc = GuardedSeries.testSeries { G : Atom Bool | G true = true }ᶜ := by
      change GuardedSeries.testCompl (stdGuardedTest (α := Bool) (S := FinTropical 2) true) = _
      rw [stdGuardedTest_eq]
      exact GuardedSeries.testCompl_testSeries _
    rw [hcomp, ← mul_one (GuardedSeries.testSeries _), GuardedSeries.testSeries_mul_coeff,
      GuardedSeries.one_coeff]
    simp only [GuardedString.ofAtom_head, GuardedString.ofAtom_steps, Set.mem_compl_iff,
      Set.mem_ofPred_eq, G₀, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
  have hle : (1 : FinTropical 2) ≤ 0 := by
    have h2 := h1 (GuardedString.ofAtom G₀)
    rw [hbc, ← heq, hc] at h2
    exact h2
  change (3 : ℕ) ≤ 0 at hle
  omega

end Witnesses

end Papers.arxiv_2407_07570
