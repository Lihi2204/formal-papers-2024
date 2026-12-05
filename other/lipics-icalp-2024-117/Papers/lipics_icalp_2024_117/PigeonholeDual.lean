module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Potechin and Aaron Zhang, "Bounds on
   the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle",
   lipics-icalp-2024-117, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import Mathlib.Analysis.Real.Sqrt
public import Papers.lipics_icalp_2024_117.TotalCoeffSize

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pigeonhole Principle Axioms and Dual Construction

This module formalizes the first part of Section 3 of *Bounds on the Total Coefficient Size of
Nullstellensatz Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`):

- **Definition 13**: The pigeonhole principle `PHP_n` (`phpAxioms n`, built directly from
  `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n` via `Clause.toPCRPoly`) and the functional pigeonhole
  principle `FPHP_n` (`fphpAxioms n`).
- **Definition 22**: Uniform expectation `phpExpect`, inner product `phpInner`, L² norm `phpNorm`,
  Cauchy–Schwarz inequality, and lifting functional duals to Boolean-cube duals (`liftFuncDual`).
- **Definitions 14–15, Lemma 16 & Corollary 17**: The injectivity indicators `J_S`
  (`injIndicator`), dual solution `D = ∑_{S ⊊ [n+1]} c_S J_S` (`phpDual`), expectation formulas
  for `J_S` and `J_S J_T`, the marginal identity `𝔼(D p) = 𝔼(J_{[n+1]\setminus\{i\}} p)`, and
  `𝔼(D) = n! / n^n`.
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

private theorem nat_factorial_cast_eq {a b : ℕ} (h : a = b + 1) :
    (a.factorial : ℝ) = (a : ℝ) * (b.factorial : ℝ) := by
  subst h
  rw [Nat.factorial_succ]
  push_cast
  ring

/-! ### Definition 13: Pigeonhole Principle (`PHP_n`) and Functional PHP (`FPHP_n`) -/

/-- Variables of `PHP_n`: pairs `(i, j)` of a pigeon `i : Fin (n + 1)` and a hole `j : Fin n`. -/
abbrev PHPVar (n : ℕ) : Type := Fin (n + 1) × Fin n

/-- A functional assignment placing each of the `n + 1` pigeons into exactly one of the `n`
holes. -/
abbrev FuncAssign (n : ℕ) : Type := Fin (n + 1) → Fin n

/-- The pigeon axiom `\prod_{j=1}^n \bar{x}_{i, j}` for pigeon `i` (Definition 13). -/
@[expose] noncomputable def phpPigeonAxiom (n : ℕ) (i : Fin (n + 1)) :
    MvPolynomial (Literal (PHPVar n)) ℝ :=
  ∏ j : Fin n, negVar (i, j)

theorem phpPigeonAxiom_eq_prod (n : ℕ) (i : Fin (n + 1)) :
    phpPigeonAxiom n i = ∏ j : Fin n, negVar (i, j) := rfl

/-- The hole axiom `x_{i₁, j} x_{i₂, j}` for pigeons `i₁, i₂` and hole `j` (Definition 13). -/
@[expose] noncomputable def phpHoleAxiom (n : ℕ) (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    MvPolynomial (Literal (PHPVar n)) ℝ :=
  posVar (i₁, j) * posVar (i₂, j)

theorem phpHoleAxiom_eq_mul (n : ℕ) (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    phpHoleAxiom n i₁ i₂ j = posVar (i₁, j) * posVar (i₂, j) := rfl

/-- The functionality axiom `x_{i, j₁} x_{i, j₂}` asserting pigeon `i` does not occupy both holes
`j₁` and `j₂`. -/
@[expose] noncomputable def phpFuncAxiom (n : ℕ) (i : Fin (n + 1)) (j₁ j₂ : Fin n) :
    MvPolynomial (Literal (PHPVar n)) ℝ :=
  posVar (i, j₁) * posVar (i, j₂)

/-- `Clause.toPCRPoly` of `CNF.pigeonClause n i` is exactly `phpPigeonAxiom n i`. -/
theorem toPCRPoly_pigeonClause (n : ℕ) (i : Fin (n + 1)) :
    (CNF.pigeonClause n i).toPCRPoly ℝ = phpPigeonAxiom n i := by
  classical
  rw [Clause.toPCRPoly, phpPigeonAxiom]
  have hfin : (CNF.pigeonClause n i).toFinset =
      Finset.univ.image (fun j : Fin n ↦ (((i, j) : PHPVar n), true)) := by
    ext l
    simp [CNF.pigeonClause, eq_comm]
  rw [hfin, Finset.prod_image (fun a _ b _ h ↦ by injection h with h1 _; exact (Prod.mk.inj h1).2)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rfl

/-- `Clause.toPCRPoly` of `CNF.holeClause i₁ i₂ j` (for `i₁ ≠ i₂`) is exactly
`phpHoleAxiom n i₁ i₂ j`. -/
theorem toPCRPoly_holeClause {n : ℕ} {i₁ i₂ : Fin (n + 1)} (h : i₁ ≠ i₂) (j : Fin n) :
    (CNF.holeClause i₁ i₂ j).toPCRPoly ℝ = phpHoleAxiom n i₁ i₂ j := by
  classical
  rw [Clause.toPCRPoly, phpHoleAxiom]
  have hne : (((i₁, j) : PHPVar n), false) ≠ (((i₂, j) : PHPVar n), false) := by
    intro heq
    exact h (Prod.mk.inj (Prod.mk.inj heq).1).1
  simp [CNF.holeClause, Finset.prod_pair hne, posVar_eq_X, Std.Sat.Literal.negate]

/-- The list of `PHP_n` axioms obtained directly from `Cslib.Logic.PL.CNF.pigeonhole (n + 1) n`
via `Clause.toPCRPoly`. -/
noncomputable def phpAxiomList (n : ℕ) : List (MvPolynomial (Literal (PHPVar n)) ℝ) :=
  (CNF.pigeonhole (n + 1) n).map (fun c ↦ c.toPCRPoly ℝ)

/-- The `PHP_n` axiom family (Definition 13). -/
noncomputable def phpAxioms (n : ℕ) :
    Fin (phpAxiomList n).length → MvPolynomial (Literal (PHPVar n)) ℝ :=
  fun k ↦ (phpAxiomList n).get k

/-- The list of functionality axioms `x_{i, j₁} x_{i, j₂}` (`j₁ < j₂`). -/
noncomputable def phpFuncAxiomList (n : ℕ) : List (MvPolynomial (Literal (PHPVar n)) ℝ) :=
  (List.finRange (n + 1)).flatMap fun i ↦
    (List.finRange n).flatMap fun j₁ ↦
      ((List.finRange n).filter (j₁ < ·)).map fun j₂ ↦
        phpFuncAxiom n i j₁ j₂

/-- The list of axioms of the functional pigeonhole principle `FPHP_n`. -/
noncomputable def fphpAxiomList (n : ℕ) : List (MvPolynomial (Literal (PHPVar n)) ℝ) :=
  phpAxiomList n ++ phpFuncAxiomList n

/-- The `FPHP_n` axiom family (Theorem 1 remark on functional PHP). -/
noncomputable def fphpAxioms (n : ℕ) :
    Fin (fphpAxiomList n).length → MvPolynomial (Literal (PHPVar n)) ℝ :=
  fun k ↦ (fphpAxiomList n).get k

theorem phpAxioms_mem_list (n : ℕ) (k : Fin (phpAxiomList n).length) :
    phpAxioms n k ∈ phpAxiomList n :=
  List.get_mem _ k

theorem exists_phpAxioms_eq_of_mem {n : ℕ} {p : MvPolynomial (Literal (PHPVar n)) ℝ}
    (hp : p ∈ phpAxiomList n) :
    ∃ k : Fin (phpAxiomList n).length, phpAxioms n k = p :=
  List.get_of_mem hp

theorem fphpAxioms_mem_list (n : ℕ) (k : Fin (fphpAxiomList n).length) :
    fphpAxioms n k ∈ fphpAxiomList n :=
  List.get_mem _ k

/-- Membership characterization for `phpAxiomList n`. -/
theorem mem_phpAxiomList_iff {n : ℕ} {p : MvPolynomial (Literal (PHPVar n)) ℝ} :
    p ∈ phpAxiomList n ↔
      (∃ i : Fin (n + 1), p = phpPigeonAxiom n i) ∨
      (∃ i₁ i₂ : Fin (n + 1), ∃ j : Fin n, i₁ < i₂ ∧ p = phpHoleAxiom n i₁ i₂ j) := by
  simp only [phpAxiomList, List.mem_map, CNF.mem_pigeonhole]
  constructor
  · rintro ⟨c, (⟨i, rfl⟩ | ⟨i₁, i₂, j, hij, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, toPCRPoly_pigeonClause n i⟩
    · exact Or.inr ⟨i₁, i₂, j, hij, toPCRPoly_holeClause hij.ne j⟩
  · rintro (⟨i, rfl⟩ | ⟨i₁, i₂, j, hij, rfl⟩)
    · exact ⟨CNF.pigeonClause n i, Or.inl ⟨i, rfl⟩, toPCRPoly_pigeonClause n i⟩
    · exact ⟨CNF.holeClause i₁ i₂ j, Or.inr ⟨i₁, i₂, j, hij, rfl⟩, toPCRPoly_holeClause hij.ne j⟩

/-- Membership characterization for `fphpAxiomList n`. -/
theorem mem_fphpAxiomList_iff {n : ℕ} {p : MvPolynomial (Literal (PHPVar n)) ℝ} :
    p ∈ fphpAxiomList n ↔
      p ∈ phpAxiomList n ∨
      (∃ i : Fin (n + 1), ∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ p = phpFuncAxiom n i j₁ j₂) := by
  simp only [fphpAxiomList, List.mem_append, phpFuncAxiomList, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨i, j₁, j₂, hlt, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j₁, j₂, hlt, rfl⟩
  · rintro (h | ⟨i, j₁, j₂, hlt, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j₁, j₂, hlt, rfl⟩

/-- Every `NSProof` of `phpAxioms n` lifts to an `NSProof` of `fphpAxioms n` with the same total
coefficient size. -/
theorem exists_fphp_nsProof_of_php {n : ℕ} (P : NSProof (PHPVar n) (phpAxioms n)) :
    ∃ Q : NSProof (PHPVar n) (fphpAxioms n), Q.totalCoeffSize = P.totalCoeffSize := by
  have hlen : (phpAxiomList n).length ≤ (fphpAxiomList n).length := by
    simp [fphpAxiomList]
  let q' : Fin (fphpAxiomList n).length → MvPolynomial (Literal (PHPVar n)) ℝ := fun k ↦
    if hk : k.val < (phpAxiomList n).length then P.q ⟨k.val, hk⟩ else 0
  have hsum : ∑ k : Fin (fphpAxiomList n).length, fphpAxioms n k * q' k =
      ∑ k : Fin (phpAxiomList n).length, phpAxioms n k * P.q k := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin (fphpAxiomList n).length ↦
        k.val < (phpAxiomList n).length)) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.1 hk).2⟩ :
          Fin (phpAxiomList n).length)) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun b _ ↦ ⟨⟨b.val, lt_of_lt_of_le b.isLt hlen⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
        (fun k hk ↦ ?_)
      have hklt : k.val < (phpAxiomList n).length := (Finset.mem_filter.1 hk).2
      simp only [q', hklt, ↓reduceDIte, fphpAxioms, phpAxioms]
      congr 1
      change (phpAxiomList n ++ phpFuncAxiomList n)[k.val]'(by simpa [fphpAxiomList] using k.isLt) =
        (phpAxiomList n)[k.val]'hklt
      exact List.getElem_append_left hklt
    · intro k _ hk
      have hnot : ¬ k.val < (phpAxiomList n).length := by
        simpa [Finset.mem_filter] using hk
      simp [q', hnot]
  refine ⟨⟨q', P.g, P.h, by rw [hsum]; exact P.identity⟩, ?_⟩
  rw [NSProof.totalCoeffSize_eq_sum, NSProof.totalCoeffSize_eq_sum]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin (fphpAxiomList n).length ↦
      k.val < (phpAxiomList n).length)) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun k hk ↦ (⟨k.val, (Finset.mem_filter.1 hk).2⟩ :
        Fin (phpAxiomList n).length)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
      (fun b _ ↦ ⟨⟨b.val, lt_of_lt_of_le b.isLt hlen⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
      (fun k hk ↦ ?_)
    have hklt : k.val < (phpAxiomList n).length := (Finset.mem_filter.1 hk).2
    simp [q', hklt]
  · intro k _ hk
    have hnot : ¬ k.val < (phpAxiomList n).length := by
      simpa [Finset.mem_filter] using hk
    simp [q', hnot]

/-! ### Functional assignments, expectation, inner product, and L² norm (Definition 22) -/

/-- Evaluation of `posVar (i, j)` at `Algebraic.pigeonIndicator f`. -/
theorem eval_posVar_pigeonIndicator {n : ℕ} (f : FuncAssign n) (i : Fin (n + 1)) (j : Fin n) :
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) (posVar (i, j)) =
      if f i = j then 1 else 0 := by
  simp only [eval_posVar, Algebraic.pigeonIndicator, decide_eq_true_eq]
  by_cases h : f i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Evaluation of `negVar (i, j)` at `Algebraic.pigeonIndicator f`. -/
theorem eval_negVar_pigeonIndicator {n : ℕ} (f : FuncAssign n) (i : Fin (n + 1)) (j : Fin n) :
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) (negVar (i, j)) =
      if f i = j then 0 else 1 := by
  simp only [eval_negVar, Algebraic.pigeonIndicator, decide_eq_true_eq]
  by_cases h : f i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Every pigeon axiom vanishes on every functional assignment. -/
theorem eval_phpPigeonAxiom_pigeonIndicator {n : ℕ} (f : FuncAssign n) (i : Fin (n + 1)) :
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) (phpPigeonAxiom n i) = 0 := by
  rw [phpPigeonAxiom, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (f i)) (by rw [eval_negVar_pigeonIndicator]; simp)

/-- Every functionality axiom `x_{i, j₁} x_{i, j₂}` (`j₁ ≠ j₂`) vanishes on every functional
assignment. -/
theorem eval_phpFuncAxiom_pigeonIndicator {n : ℕ} (f : FuncAssign n) (i : Fin (n + 1))
    {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) :
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f))
      (phpFuncAxiom n i j₁ j₂) = 0 := by
  rw [phpFuncAxiom, map_mul, eval_posVar_pigeonIndicator, eval_posVar_pigeonIndicator]
  by_cases h1 : f i = j₁
  · simp [h1, h]
  · simp [h1]

/-- Evaluation of a hole axiom on a functional assignment. -/
theorem eval_phpHoleAxiom_pigeonIndicator {n : ℕ} (f : FuncAssign n)
    (i₁ i₂ : Fin (n + 1)) (j : Fin n) :
    eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) (phpHoleAxiom n i₁ i₂ j) =
      if f i₁ = j ∧ f i₂ = j then 1 else 0 := by
  rw [phpHoleAxiom, map_mul, eval_posVar_pigeonIndicator, eval_posVar_pigeonIndicator]
  by_cases h1 : f i₁ = j <;> by_cases h2 : f i₂ = j <;> simp [h1, h2]

/-- Uniform expectation `𝔼(F)` over all `n^{n+1}` functional assignments `f : Fin (n+1) → Fin n`
(Section 3). -/
@[expose] noncomputable def phpExpect (n : ℕ) (F : FuncAssign n → ℝ) : ℝ :=
  ((n : ℝ) ^ (n + 1))⁻¹ * ∑ f : FuncAssign n, F f

theorem phpExpect_eq_inv_mul_sum (n : ℕ) (F : FuncAssign n → ℝ) :
    phpExpect n F = ((n : ℝ) ^ (n + 1))⁻¹ * ∑ f : FuncAssign n, F f := rfl

theorem phpExpect_eq_zero_of_forall_zero (n : ℕ) {F : FuncAssign n → ℝ} (h : ∀ f, F f = 0) :
    phpExpect n F = 0 := by
  simp [phpExpect, h]

/-- Inner product `⟨F, G⟩ = 𝔼(F G)` on functions of functional assignments (Definition 22). -/
@[expose] noncomputable def phpInner (n : ℕ) (F G : FuncAssign n → ℝ) : ℝ :=
  phpExpect n (fun f ↦ F f * G f)

theorem phpInner_eq_expect (n : ℕ) (F G : FuncAssign n → ℝ) :
    phpInner n F G = phpExpect n (fun f ↦ F f * G f) := rfl

theorem phpInner_self_eq_expect_sq (n : ℕ) (F : FuncAssign n → ℝ) :
    phpInner n F F = phpExpect n (fun f ↦ F f ^ 2) := by
  simp [phpInner, sq]

/-- L² norm `‖F‖ = √(𝔼(F²))` on functions of functional assignments (Definition 22). -/
@[expose] noncomputable def phpNorm (n : ℕ) (F : FuncAssign n → ℝ) : ℝ :=
  Real.sqrt (phpInner n F F)

theorem phpNorm_eq_sqrt (n : ℕ) (F : FuncAssign n → ℝ) :
    phpNorm n F = Real.sqrt (phpInner n F F) := rfl

theorem phpNorm_pos_of_inner_pos {n : ℕ} {F : FuncAssign n → ℝ} (h : 0 < phpInner n F F) :
    0 < phpNorm n F :=
  Real.sqrt_pos.2 h

theorem phpExpect_add (n : ℕ) (F G : FuncAssign n → ℝ) :
    phpExpect n (fun f ↦ F f + G f) = phpExpect n F + phpExpect n G := by
  simp [phpExpect, Finset.sum_add_distrib, mul_add]

theorem phpExpect_mul_const_left (n : ℕ) (c : ℝ) (F : FuncAssign n → ℝ) :
    phpExpect n (fun f ↦ c * F f) = c * phpExpect n F := by
  simp only [phpExpect, ← Finset.mul_sum]
  ring

theorem phpExpect_sum {ι : Type*} (n : ℕ) (s : Finset ι) (F : ι → FuncAssign n → ℝ) :
    phpExpect n (fun f ↦ ∑ i ∈ s, F i f) = ∑ i ∈ s, phpExpect n (F i) := by
  simp only [phpExpect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem phpExpect_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    phpExpect n (fun _ ↦ c) = c := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [phpExpect, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  field_simp [hn0]

theorem phpInner_self_nonneg (n : ℕ) (F : FuncAssign n → ℝ) :
    0 ≤ phpInner n F F := by
  refine mul_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg n) _)) ?_
  exact Finset.sum_nonneg fun f _ ↦ mul_self_nonneg (F f)

theorem phpNorm_sq (n : ℕ) (F : FuncAssign n → ℝ) :
    phpNorm n F ^ 2 = phpExpect n (fun f ↦ F f ^ 2) := by
  have hsq : phpInner n F F = phpExpect n (fun f ↦ F f ^ 2) := by
    simp only [phpInner, sq]
  rw [phpNorm, Real.sq_sqrt (phpInner_self_nonneg n F), hsq]

/-- Cauchy–Schwarz inequality `|⟨F, G⟩| ≤ ‖F‖ · ‖G‖` for `phpInner` and `phpNorm`. -/
theorem abs_phpInner_le_mul_phpNorm (n : ℕ) (F G : FuncAssign n → ℝ) :
    |phpInner n F G| ≤ phpNorm n F * phpNorm n G := by
  have hcs : (∑ f : FuncAssign n, F f * G f) ^ 2 ≤
      (∑ f : FuncAssign n, F f ^ 2) * (∑ f : FuncAssign n, G f ^ 2) := by
    have hnn : (0 : ℝ) ≤
        ∑ x : FuncAssign n, ∑ y : FuncAssign n, (F x * G y - F y * G x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : ∑ x : FuncAssign n, ∑ y : FuncAssign n, (F x * G y) ^ 2 =
        (∑ x : FuncAssign n, F x ^ 2) * (∑ y : FuncAssign n, G y ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ x : FuncAssign n, ∑ y : FuncAssign n, (F y * G x) ^ 2 =
        (∑ x : FuncAssign n, F x ^ 2) * (∑ y : FuncAssign n, G y ^ 2) := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : ∑ x : FuncAssign n, ∑ y : FuncAssign n, (2 * (F x * G y) * (F y * G x)) =
        2 * (∑ x : FuncAssign n, F x * G x) ^ 2 := by
      have hterm : ∀ x y : FuncAssign n,
          2 * (F x * G y) * (F y * G x) = 2 * ((F x * G x) * (F y * G y)) := fun _ _ ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hexp : ∑ x : FuncAssign n, ∑ y : FuncAssign n, (F x * G y - F y * G x) ^ 2 =
        2 * ((∑ x : FuncAssign n, F x ^ 2) * (∑ y : FuncAssign n, G y ^ 2) -
          (∑ x : FuncAssign n, F x * G x) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h1, h2, h3]
      ring
    linarith
  have hsq : (phpInner n F G) ^ 2 ≤ (phpNorm n F * phpNorm n G) ^ 2 := by
    rw [mul_pow, phpNorm_sq, phpNorm_sq]
    simp only [phpInner, phpExpect, mul_pow]
    calc
      (((n : ℝ) ^ (n + 1))⁻¹) ^ 2 * (∑ f : FuncAssign n, F f * G f) ^ 2
          ≤ (((n : ℝ) ^ (n + 1))⁻¹) ^ 2 *
              ((∑ f : FuncAssign n, F f ^ 2) * (∑ f : FuncAssign n, G f ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (((n : ℝ) ^ (n + 1))⁻¹ * ∑ f : FuncAssign n, F f ^ 2) *
            (((n : ℝ) ^ (n + 1))⁻¹ * ∑ f : FuncAssign n, G f ^ 2) := by ring
  have hrhs_nonneg : 0 ≤ phpNorm n F * phpNorm n G :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_abs (phpInner n F G), abs_nonneg (phpInner n F G)]

/-- Lift a function `F` on functional assignments to a Boolean-cube dual assignment supported on
`Algebraic.pigeonIndicator` (normalized by `n^{-(n+1)}`). -/
noncomputable def liftFuncDual (n : ℕ) (F : FuncAssign n → ℝ) : (PHPVar n → Bool) → ℝ :=
  fun x ↦
    if h : ∃ f : FuncAssign n, Algebraic.pigeonIndicator f = x then
      ((n : ℝ) ^ (n + 1))⁻¹ * F (Classical.choose h)
    else 0

private theorem pigeonIndicator_inj {n : ℕ} :
    Function.Injective (Algebraic.pigeonIndicator : FuncAssign n → PHPVar n → Bool) := by
  intro f g h
  funext i
  have hfi := congrFun h (i, f i)
  simp only [Algebraic.pigeonIndicator, decide_true] at hfi
  exact of_decide_eq_true hfi.symm

/-- `dualEval` of `liftFuncDual n F` equals the functional expectation `phpExpect n (F · p)`. -/
theorem dualEval_liftFuncDual (n : ℕ) (F : FuncAssign n → ℝ)
    (p : MvPolynomial (Literal (PHPVar n)) ℝ) :
    dualEval (liftFuncDual n F) p =
      phpExpect n (fun f ↦ F f *
        eval (Literal.toPolyAssignment ℝ (Algebraic.pigeonIndicator f)) p) := by
  classical
  rw [dualEval_eq_sum, phpExpect, Finset.mul_sum]
  let S : Finset (PHPVar n → Bool) := Finset.univ.image Algebraic.pigeonIndicator
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image (fun a _ b _ h ↦ pigeonIndicator_inj h)]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hex : ∃ g : FuncAssign n, Algebraic.pigeonIndicator g = Algebraic.pigeonIndicator f :=
      ⟨f, rfl⟩
    have hch : Classical.choose hex = f := pigeonIndicator_inj (Classical.choose_spec hex)
    simp only [liftFuncDual, hex, ↓reduceDIte, hch]
    ring
  · intro x _ hx
    have hnot : ¬ ∃ f : FuncAssign n, Algebraic.pigeonIndicator f = x := by
      rintro ⟨f, rfl⟩
      exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ f))
    simp [liftFuncDual, hnot]

/-! ### Definitions 14–15, Lemma 16 & Corollary 17: `J_S` and the dual `D` -/

/-- Indicator function `J_S` on functional assignments: `1` if all pigeons in `S` map to distinct
holes, and `0` otherwise (Definition 14). -/
@[expose] def injIndicator (n : ℕ) (S : Finset (Fin (n + 1))) (f : FuncAssign n) : ℝ :=
  if Set.InjOn f S then 1 else 0

theorem injIndicator_eq_ite (n : ℕ) (S : Finset (Fin (n + 1))) (f : FuncAssign n) :
    injIndicator n S f = if Set.InjOn f S then 1 else 0 := rfl

/-- Coefficient `c_S = (-1)^{n - |S|} (n - |S|)! / n^{n - |S|}` of `J_S` in `D`
(Definition 15). -/
@[expose] noncomputable def dualCoeff (n : ℕ) (S : Finset (Fin (n + 1))) : ℝ :=
  ((-1 : ℝ) ^ (n - S.card) * ((n - S.card).factorial : ℝ)) / (n : ℝ) ^ (n - S.card)

theorem dualCoeff_eq (n : ℕ) (S : Finset (Fin (n + 1))) :
    dualCoeff n S =
      ((-1 : ℝ) ^ (n - S.card) * ((n - S.card).factorial : ℝ)) / (n : ℝ) ^ (n - S.card) := rfl

/-- The dual solution `D = ∑_{S ⊊ [n+1]} c_S J_S` on functional assignments (Definition 15). -/
@[expose] noncomputable def phpDual (n : ℕ) (f : FuncAssign n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S ≠ Finset.univ),
    dualCoeff n S * injIndicator n S f

theorem phpDual_eq_sum (n : ℕ) (f : FuncAssign n) :
    phpDual n f =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S ≠ Finset.univ),
        dualCoeff n S * injIndicator n S f := rfl

/-- Core 1-step counting lemma: if `i ∉ B` and `g` does not depend on pigeon `i`, then inserting
pigeon `i` into `B` multiplies `𝔼(J_B · g)` by `(n - |B|) / n`. -/
theorem phpExpect_injIndicator_insert {n : ℕ} (hn : 1 ≤ n) {B : Finset (Fin (n + 1))}
    {i : Fin (n + 1)} (hi : i ∉ B) (g : FuncAssign n → ℝ)
    (hg : ∀ f₁ f₂ : FuncAssign n, (∀ i' ≠ i, f₁ i' = f₂ i') → g f₁ = g f₂) :
    phpExpect n (fun f ↦ injIndicator n (insert i B) f * g f) =
      (((n - B.card : ℕ) : ℝ) / (n : ℝ)) *
        phpExpect n (fun f ↦ injIndicator n B f * g f) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsum : (n : ℝ) * ∑ f : FuncAssign n, injIndicator n (insert i B) f * g f =
      ((n - B.card : ℕ) : ℝ) * ∑ f : FuncAssign n, injIndicator n B f * g f := by
    let e : (Fin n × ({i' : Fin (n + 1) // i' ≠ i} → Fin n)) ≃ FuncAssign n :=
      (Equiv.piSplitAt i (fun _ ↦ Fin n)).symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun fRest _ ↦ ?_
    have he_i (j : Fin n) : e (j, fRest) i = j := by simp [e]
    have he_ne (j : Fin n) {i' : Fin (n + 1)} (h : i' ≠ i) : e (j, fRest) i' = fRest ⟨i', h⟩ := by
      simp [e, h]
    have hg_const (j₁ j₂ : Fin n) : g (e (j₁, fRest)) = g (e (j₂, fRest)) :=
      hg _ _ fun i' hne ↦ by rw [he_ne j₁ hne, he_ne j₂ hne]
    have hinj_B (j₁ j₂ : Fin n) :
        Set.InjOn (e (j₁, fRest)) B ↔ Set.InjOn (e (j₂, fRest)) B := by
      refine ⟨fun h a ha b hb hab ↦ ?_, fun h a ha b hb hab ↦ ?_⟩
      · have ha' : a ≠ i := fun h0 ↦ hi (h0 ▸ ha)
        have hb' : b ≠ i := fun h0 ↦ hi (h0 ▸ hb)
        exact h ha hb (by rwa [he_ne j₁ ha', he_ne j₁ hb', ← he_ne j₂ ha', ← he_ne j₂ hb'])
      · have ha' : a ≠ i := fun h0 ↦ hi (h0 ▸ ha)
        have hb' : b ≠ i := fun h0 ↦ hi (h0 ▸ hb)
        exact h ha hb (by rwa [he_ne j₂ ha', he_ne j₂ hb', ← he_ne j₁ ha', ← he_ne j₁ hb'])
    let j₀ : Fin n := ⟨0, hn⟩
    by_cases hB : Set.InjOn (e (j₀, fRest)) B
    · have hB_all (j : Fin n) : Set.InjOn (e (j, fRest)) B := (hinj_B j₀ j).1 hB
      have hcard_img : (B.image (e (j₀, fRest))).card = B.card :=
        Finset.card_image_of_injOn hB
      have hmem_img (j : Fin n) :
          Set.InjOn (e (j, fRest)) ↑(insert i B) ↔ j ∉ B.image (e (j₀, fRest)) := by
        rw [Finset.coe_insert]
        constructor
        · intro hins hmem
          rcases Finset.mem_image.1 hmem with ⟨b, hb, hbj⟩
          have hbi : b ≠ i := fun h0 ↦ hi (h0 ▸ hb)
          have heq : e (j, fRest) b = e (j, fRest) i := by
            rw [he_ne j hbi, ← he_ne j₀ hbi, hbj, he_i j]
          exact hbi (hins (Set.mem_insert_of_mem i hb) (Set.mem_insert i _) heq)
        · intro hjnot a ha b hb hab
          rcases Set.mem_insert_iff.1 ha with ha_eq | ha <;>
            rcases Set.mem_insert_iff.1 hb with hb_eq | hb
          · rw [ha_eq, hb_eq]
          · exfalso
            have hbi : b ≠ i := fun h0 ↦ hi (h0 ▸ hb)
            refine hjnot (Finset.mem_image.2 ⟨b, hb, ?_⟩)
            rw [he_ne j₀ hbi, ← he_ne j hbi, ← hab, ha_eq, he_i j]
          · exfalso
            have hai : a ≠ i := fun h0 ↦ hi (h0 ▸ ha)
            refine hjnot (Finset.mem_image.2 ⟨a, ha, ?_⟩)
            rw [he_ne j₀ hai, ← he_ne j hai, hab, hb_eq, he_i j]
          · exact hB_all j ha hb hab
      have hcard_compl :
          (Finset.univ.filter (fun j : Fin n ↦ j ∉ B.image (e (j₀, fRest)))).card =
            n - B.card := by
        have hcompl :
            Finset.univ.filter (fun j : Fin n ↦ j ∉ B.image (e (j₀, fRest))) =
              Finset.univ \ B.image (e (j₀, fRest)) := by
          ext j; simp
        rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hcard_img]
      have hlhs :
          ∑ j : Fin n, injIndicator n (insert i B) (e (j, fRest)) * g (e (j, fRest)) =
            ((n - B.card : ℕ) : ℝ) * g (e (j₀, fRest)) := by
        have hterm : ∀ j : Fin n,
            injIndicator n (insert i B) (e (j, fRest)) * g (e (j, fRest)) =
              if j ∉ B.image (e (j₀, fRest)) then g (e (j₀, fRest)) else 0 := by
          intro j
          simp only [injIndicator, hg_const j j₀, hmem_img j]
          split_ifs <;> simp
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hcard_compl, nsmul_eq_mul]
      have hrhs :
          ∑ j : Fin n, injIndicator n B (e (j, fRest)) * g (e (j, fRest)) =
            (n : ℝ) * g (e (j₀, fRest)) := by
        have hterm : ∀ j : Fin n,
            injIndicator n B (e (j, fRest)) * g (e (j, fRest)) = g (e (j₀, fRest)) := by
          intro j
          simp [injIndicator, hB_all j, hg_const j j₀]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hlhs, hrhs]
      ring
    · have hnotB (j : Fin n) : ¬ Set.InjOn (e (j, fRest)) B := fun h ↦ hB ((hinj_B j j₀).1 h)
      have hnotIns (j : Fin n) : ¬ Set.InjOn (e (j, fRest)) ↑(insert i B) :=
        fun h ↦ hnotB j (h.mono (Finset.coe_subset.2 (Finset.subset_insert i B)))
      simp only [injIndicator, hnotB, hnotIns, ↓reduceIte, zero_mul, Finset.sum_const_zero,
        mul_zero]
  rw [phpExpect, phpExpect]
  have hdiv : ∑ f : FuncAssign n, injIndicator n (insert i B) f * g f =
      (((n - B.card : ℕ) : ℝ) / (n : ℝ)) *
        ∑ f : FuncAssign n, injIndicator n B f * g f := by
    field_simp [hn0]
    linarith
  rw [hdiv]
  ring

/-- Expectation of `J_S` (Definition 14): for `|S| ≤ n`,
`𝔼(J_S) = n! / ((n - |S|)! · n^{|S|})`. -/
theorem phpExpect_injIndicator {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n + 1)))
    (hS : S.card ≤ n) :
    phpExpect n (injIndicator n S) =
      (n.factorial : ℝ) / (((n - S.card).factorial : ℝ) * (n : ℝ) ^ S.card) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  induction S using Finset.induction_on with
  | empty =>
    have h1 : injIndicator n ∅ = fun _ ↦ (1 : ℝ) := by
      funext f; simp [injIndicator]
    rw [h1, phpExpect_const hn]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    simp [hfac]
  | insert i B hi ih =>
    have hB : B.card ≤ n := by
      rw [Finset.card_insert_of_notMem hi] at hS
      omega
    have hB_lt : B.card < n := by
      rw [Finset.card_insert_of_notMem hi] at hS
      omega
    have hstep := phpExpect_injIndicator_insert hn hi (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl)
    simp only [mul_one] at hstep
    rw [hstep, ih hB, Finset.card_insert_of_notMem hi]
    have hfac_eq := nat_factorial_cast_eq (show n - B.card = (n - (B.card + 1)) + 1 by omega)
    have hpos1 : ((n - B.card : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show n - B.card ≠ 0 by omega)
    have hpos2 : ((n - (B.card + 1)).factorial : ℝ) ≠ 0 := by positivity
    rw [hfac_eq, pow_succ]
    field_simp [hn0, hpos1, hpos2]

/-- Joint expectation `𝔼(J_S J_T)` (Lemma 26 proof): for `|S| ≤ n` and `|T| ≤ n`,
`𝔼(J_S J_T) = (n! / ((n - |S|)! n^{|S|})) · ((n - |S ∩ T|)! / ((n - |T|)! n^{|T \ S|}))`. -/
theorem phpExpect_injIndicator_mul {n : ℕ} (hn : 1 ≤ n)
    (S T : Finset (Fin (n + 1))) (hS : S.card ≤ n) (hT : T.card ≤ n) :
    phpExpect n (fun f ↦ injIndicator n S f * injIndicator n T f) =
      ((n.factorial : ℝ) / (((n - S.card).factorial : ℝ) * (n : ℝ) ^ S.card)) *
        (((n - (S ∩ T).card).factorial : ℝ) /
          (((n - T.card).factorial : ℝ) * (n : ℝ) ^ (T \ S).card)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have haux : ∀ U : Finset (Fin (n + 1)), Disjoint S U →
      ((S ∩ T) ∪ U).card ≤ n →
      phpExpect n (fun f ↦ injIndicator n S f * injIndicator n ((S ∩ T) ∪ U) f) =
        ((n.factorial : ℝ) / (((n - S.card).factorial : ℝ) * (n : ℝ) ^ S.card)) *
          (((n - (S ∩ T).card).factorial : ℝ) /
            (((n - ((S ∩ T) ∪ U).card).factorial : ℝ) * (n : ℝ) ^ U.card)) := by
    intro U hdisj hUle
    induction U using Finset.induction_on with
    | empty =>
      have heq : (fun f ↦ injIndicator n S f * injIndicator n ((S ∩ T) ∪ ∅) f) =
          injIndicator n S := by
        funext f
        simp only [Finset.union_empty, injIndicator]
        by_cases h : Set.InjOn f S
        · have hsub : Set.InjOn f ↑(S ∩ T) := h.mono (Finset.coe_subset.2 Finset.inter_subset_left)
          simp only [h, hsub, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, zero_mul]
      rw [heq, phpExpect_injIndicator hn S hS]
      have hfac : ((n - (S ∩ T).card).factorial : ℝ) ≠ 0 := by positivity
      simp [hfac]
    | insert a U ha ih =>
      have haS : a ∉ S := Finset.disjoint_right.1 hdisj (Finset.mem_insert_self a U)
      have hdisj' : Disjoint S U :=
        Finset.disjoint_of_subset_right (Finset.subset_insert a U) hdisj
      have haB : a ∉ (S ∩ T) ∪ U := by
        simp only [Finset.mem_union, Finset.mem_inter, not_or, not_and]
        exact ⟨fun h ↦ (haS h).elim, ha⟩
      have hUunion : (S ∩ T) ∪ insert a U = insert a ((S ∩ T) ∪ U) := by
        ext x; simp
      have hcard_ins : ((S ∩ T) ∪ insert a U).card = ((S ∩ T) ∪ U).card + 1 := by
        rw [hUunion, Finset.card_insert_of_notMem haB]
      have hUle' : ((S ∩ T) ∪ U).card ≤ n := by omega
      have hUlt' : ((S ∩ T) ∪ U).card < n := by omega
      have hcomm : (fun f ↦ injIndicator n S f * injIndicator n ((S ∩ T) ∪ insert a U) f) =
          (fun f ↦ injIndicator n (insert a ((S ∩ T) ∪ U)) f * injIndicator n S f) := by
        funext f; rw [hUunion, mul_comm]
      have hg : ∀ f₁ f₂ : FuncAssign n, (∀ i' ≠ a, f₁ i' = f₂ i') →
          injIndicator n S f₁ = injIndicator n S f₂ := by
        intro f₁ f₂ hf
        have hEqOn : Set.EqOn f₁ f₂ S := fun x hx ↦ hf x (fun h0 ↦ haS (h0 ▸ hx))
        have hiff : Set.InjOn f₁ S ↔ Set.InjOn f₂ S :=
          ⟨fun h x hx y hy hxy ↦ h hx hy (by rwa [hEqOn hx, hEqOn hy]),
           fun h x hx y hy hxy ↦ h hx hy (by rwa [← hEqOn hx, ← hEqOn hy])⟩
        simp only [injIndicator, hiff]
      rw [hcomm, phpExpect_injIndicator_insert hn haB _ hg]
      have hcomm' : (fun f ↦ injIndicator n ((S ∩ T) ∪ U) f * injIndicator n S f) =
          (fun f ↦ injIndicator n S f * injIndicator n ((S ∩ T) ∪ U) f) := by
        funext f; ring
      rw [hcomm', ih hdisj' hUle', Finset.card_insert_of_notMem ha, hcard_ins]
      have hfac_eq := nat_factorial_cast_eq
        (show n - ((S ∩ T) ∪ U).card = (n - (((S ∩ T) ∪ U).card + 1)) + 1 by omega)
      have hpos1 : ((n - ((S ∩ T) ∪ U).card : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show n - ((S ∩ T) ∪ U).card ≠ 0 by omega)
      have hpos2 : ((n - (((S ∩ T) ∪ U).card + 1)).factorial : ℝ) ≠ 0 := by positivity
      have hpos3 : ((n - S.card).factorial : ℝ) ≠ 0 := by positivity
      rw [hfac_eq, pow_succ]
      field_simp [hn0, hpos1, hpos2, hpos3]
  have hunion : (S ∩ T) ∪ (T \ S) = T := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  have hres := haux (T \ S) Finset.disjoint_sdiff (by rwa [hunion])
  rwa [hunion] at hres

/-- **Lemma 16**: if `p` does not depend on pigeon `i`, then
`𝔼(D p) = 𝔼(J_{[n+1]\setminus\{i\}} p)`. -/
theorem lemma16_phpExpect_phpDual_mul {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1))
    (p : FuncAssign n → ℝ)
    (hp : ∀ f₁ f₂ : FuncAssign n, (∀ i' ≠ i, f₁ i' = f₂ i') → p f₁ = p f₂) :
    phpExpect n (fun f ↦ phpDual n f * p f) =
      phpExpect n (fun f ↦ injIndicator n (Finset.univ.erase i) f * p f) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let proper : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ S ≠ Finset.univ)
  let base : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter (fun T : Finset (Fin (n + 1)) ↦ i ∉ T ∧ T ≠ Finset.univ.erase i)
  have hrewrite : phpExpect n (fun f ↦ phpDual n f * p f) =
      ∑ S ∈ proper, dualCoeff n S * phpExpect n (fun f ↦ injIndicator n S f * p f) := by
    have hfun : (fun f ↦ phpDual n f * p f) =
        fun f ↦ ∑ S ∈ proper, dualCoeff n S * (injIndicator n S f * p f) := by
      funext f
      simp only [phpDual, proper, Finset.sum_mul, mul_assoc]
    rw [hfun, phpExpect_sum]
    refine Finset.sum_congr rfl fun S _ ↦ phpExpect_mul_const_left n _ _
  rw [hrewrite]
  let topSet : Finset (Fin (n + 1)) := Finset.univ.erase i
  have hpart : proper = insert topSet (base ∪ base.image (insert i)) := by
    ext S
    simp only [proper, topSet, base, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne
      by_cases htop : S = Finset.univ.erase i
      · exact Or.inl htop
      · right
        by_cases hi : i ∈ S
        · right
          refine ⟨S.erase i, ⟨Finset.notMem_erase i S, ?_⟩, Finset.insert_erase hi⟩
          intro her
          apply hne
          rw [← Finset.insert_erase hi, her, Finset.insert_erase (Finset.mem_univ i)]
        · exact Or.inl ⟨hi, htop⟩
    · rintro (rfl | ⟨hi, _⟩ | ⟨T, ⟨hiT, hTne⟩, rfl⟩)
      · intro h
        have hmem : i ∈ Finset.univ.erase i := by rw [h]; exact Finset.mem_univ i
        exact (Finset.notMem_erase i Finset.univ) hmem
      · intro h
        exact hi (by rw [h]; exact Finset.mem_univ i)
      · intro h
        apply hTne
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hx hxi
          subst hxi
          exact hiT hx
        · intro hne_i
          have hx : x ∈ insert i T := by rw [h]; exact Finset.mem_univ x
          exact (Finset.mem_insert.1 hx).resolve_left hne_i
  have hdisj_bi : Disjoint base (base.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro S hS hSim
    rcases Finset.mem_image.1 hSim with ⟨T, _, rfl⟩
    exact (Finset.mem_filter.1 hS).2.1 (Finset.mem_insert_self i T)
  have htop_not : topSet ∉ base ∪ base.image (insert i) := by
    intro hmem
    rcases Finset.mem_union.1 hmem with hbase | himg
    · exact (Finset.mem_filter.1 hbase).2.2 rfl
    · rcases Finset.mem_image.1 himg with ⟨T, _, hT⟩
      have hi : i ∈ topSet := hT ▸ Finset.mem_insert_self i T
      exact (Finset.notMem_erase i Finset.univ) hi
  rw [hpart, Finset.sum_insert htop_not, Finset.sum_union hdisj_bi]
  have hinj_ins : ∀ T₁ ∈ base, ∀ T₂ ∈ base, insert i T₁ = insert i T₂ → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 : i ∉ T₁ := (Finset.mem_filter.1 hT₁).2.1
    have h2 : i ∉ T₂ := (Finset.mem_filter.1 hT₂).2.1
    have h1' := congrArg (fun S ↦ Finset.erase S i) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h1'
  rw [Finset.sum_image hinj_ins, ← Finset.sum_add_distrib]
  have hcancel : ∀ T ∈ base,
      dualCoeff n T * phpExpect n (fun f ↦ injIndicator n T f * p f) +
        dualCoeff n (insert i T) *
          phpExpect n (fun f ↦ injIndicator n (insert i T) f * p f) = 0 := by
    intro T hT
    rcases (Finset.mem_filter.1 hT).2 with ⟨hiT, hTne⟩
    have hTsub : T ⊂ Finset.univ.erase i :=
      ssubset_iff_subset_ne.2 ⟨fun x hx ↦ Finset.mem_erase.2 ⟨fun h0 ↦ hiT (h0 ▸ hx),
        Finset.mem_univ x⟩, hTne⟩
    have hTlt : T.card < n := by
      have hlt := Finset.card_lt_card hTsub
      have her : (Finset.univ.erase i).card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      omega
    rw [phpExpect_injIndicator_insert hn hiT p hp]
    have hcoeff : dualCoeff n (insert i T) * (((n - T.card : ℕ) : ℝ) / (n : ℝ)) =
        - dualCoeff n T := by
      rw [dualCoeff, dualCoeff, Finset.card_insert_of_notMem hiT]
      have hsub : n - T.card = (n - (T.card + 1)) + 1 := by omega
      have hfac_eq := nat_factorial_cast_eq hsub
      rw [hfac_eq, hsub, pow_succ (-1 : ℝ), pow_succ (n : ℝ)]
      have hpow : (n : ℝ) ^ (n - (T.card + 1)) ≠ 0 := by positivity
      field_simp [hn0, hpow]
    calc
      dualCoeff n T * phpExpect n (fun f ↦ injIndicator n T f * p f) +
          dualCoeff n (insert i T) *
            ((((n - T.card : ℕ) : ℝ) / (n : ℝ)) *
              phpExpect n (fun f ↦ injIndicator n T f * p f))
          = (dualCoeff n T + dualCoeff n (insert i T) * (((n - T.card : ℕ) : ℝ) / (n : ℝ))) *
              phpExpect n (fun f ↦ injIndicator n T f * p f) := by ring
      _ = 0 := by rw [hcoeff, add_neg_cancel, zero_mul]
  rw [Finset.sum_eq_zero hcancel, add_zero]
  have hctop : dualCoeff n topSet = 1 := by
    have hcard : topSet.card = n := by
      simp [topSet, Finset.card_erase_of_mem]
    simp [dualCoeff, hcard]
  rw [hctop, one_mul]

/-- **Corollary 17**: `𝔼(D) = n! / n^n`. -/
theorem corollary17_phpExpect_phpDual {n : ℕ} (hn : 1 ≤ n) :
    phpExpect n (phpDual n) = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  have h1 := lemma16_phpExpect_phpDual_mul hn (0 : Fin (n + 1)) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  simp only [mul_one] at h1
  rw [h1]
  have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
    simp [Finset.card_erase_of_mem]
  rw [phpExpect_injIndicator hn _ (le_of_eq hcard), hcard]
  simp

end Papers.lipics_icalp_2024_117
