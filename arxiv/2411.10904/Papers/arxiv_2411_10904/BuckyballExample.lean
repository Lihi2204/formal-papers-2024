module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2411_10904.ColoringVectors
public import Papers.arxiv_2411_10904.Defs
public import Papers.arxiv_2411_10904.InvariantPolydiagonal
public import Papers.arxiv_2411_10904.PolydiagonalBasis
public import Papers.arxiv_2411_10904.SignedAutExamples
public import Papers.arxiv_2411_10904.TaggedPartitions

import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buckyball Graph Example and Quotient Digraph Classification

Formalization of Example 7.3 and Figures `fig:w1012`,
`fig:QuotientDigraph`, and `fig:1012subs` from Neuberger, Sieben, and Swift, *Invariant
Polydiagonal Subspaces of Matrices and Constraint Programming* (`arXiv:2411.10904`), proved under
standard Lean axioms.

## Source correspondence & errata

- Example 7.3 (`poly.tex:801-835`) and Figures `fig:w1012` (`poly.tex:712-731`),
  `fig:QuotientDigraph` (`poly.tex:733-781`), `fig:1012subs` (`poly.tex:785-799`).
- Source erratum (`poly.tex:831`): prose says "the lattice of the six $M_c$-invariant subspaces",
  whereas Figure `fig:QuotientDigraph` has seven nodes and `poly.tex:833-834` accounts for four
  AIS plus three fixed-point subspaces (`erratum_buckyQuotient_count_seven_not_six`).
-/

public section

namespace Papers.arxiv_2411_10904

open Matrix SimpleGraph

/-! ### Part A: The $6 \times 6$ Quotient Digraph Matrix $M_c$ and Complete Classification -/

/-- Integer adjacency matrix $M_c \in \mathbb{Z}^{6 \times 6}$ of $G_c$ (`poly.tex:742-751`). -/
def buckyQuotientMatrixInt : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 1, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0; 0, 2, 0, 0, 1, 0;
     0, 1, 0, 1, 0, 1; 0, 0, 1, 0, 0, 2; 0, 0, 0, 1, 1, 1]
theorem buckyQuotientMatrixInt_def :
    buckyQuotientMatrixInt =
      !![2, 1, 0, 0, 0, 0; 1, 0, 1, 1, 0, 0; 0, 2, 0, 0, 1, 0;
         0, 1, 0, 1, 0, 1; 0, 0, 1, 0, 0, 2; 0, 0, 0, 1, 1, 1] := by rfl

/-- Real adjacency matrix $M_c \in \mathbb{R}^{6 \times 6}$ of the quotient digraph $G_c$. -/
def buckyQuotientMatrix : Matrix (Fin 6) (Fin 6) ℝ := buckyQuotientMatrixInt.map Int.cast
theorem buckyQuotientMatrix_def :
    buckyQuotientMatrix = buckyQuotientMatrixInt.map Int.cast := by rfl
@[simp] theorem buckyQuotientMatrix_apply (i j : Fin 6) :
    buckyQuotientMatrix i j = (buckyQuotientMatrixInt i j : ℝ) := by rfl

/-- Coloring vector $(0, 0, 0, 0, 0, 0)$ of Figure `fig:QuotientDigraph`. -/
def buckyQCol0 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, 0]
/-- Coloring vector $(0, 0, 1, -1, 1, 0)$ of Figure `fig:QuotientDigraph`. -/
def buckyQCol1 : Fin 6 → ℤ := ![0, 0, 1, -1, 1, 0]
/-- Coloring vector $(1, -1, -1, -1, 1, 1)$ of Figure `fig:QuotientDigraph`. -/
def buckyQCol2 : Fin 6 → ℤ := ![1, -1, -1, -1, 1, 1]
/-- Coloring vector $(1, 1, 1, 1, 1, 1)$ of Figure `fig:QuotientDigraph`. -/
def buckyQCol3 : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 1]
/-- Coloring vector $(1, 2, 2, 2, 1, 1)$ of Figure `fig:QuotientDigraph`. -/
def buckyQCol4 : Fin 6 → ℤ := ![1, 2, 2, 2, 1, 1]
/-- Coloring vector $(1, 2, 3, 1, 2, 1)$ of Figure `fig:QuotientDigraph`. -/
def buckyQCol5 : Fin 6 → ℤ := ![1, 2, 3, 1, 2, 1]
/-- Coloring vector $(1, 2, 3, 4, 5, 6)$ of Figure `fig:QuotientDigraph`. -/
def buckyQCol6 : Fin 6 → ℤ := ![1, 2, 3, 4, 5, 6]
theorem buckyQCol0_def : buckyQCol0 = ![0, 0, 0, 0, 0, 0] := by rfl
theorem buckyQCol1_def : buckyQCol1 = ![0, 0, 1, -1, 1, 0] := by rfl
theorem buckyQCol2_def : buckyQCol2 = ![1, -1, -1, -1, 1, 1] := by rfl
theorem buckyQCol3_def : buckyQCol3 = ![1, 1, 1, 1, 1, 1] := by rfl
theorem buckyQCol4_def : buckyQCol4 = ![1, 2, 2, 2, 1, 1] := by rfl
theorem buckyQCol5_def : buckyQCol5 = ![1, 2, 3, 1, 2, 1] := by rfl
theorem buckyQCol6_def : buckyQCol6 = ![1, 2, 3, 4, 5, 6] := by rfl

/-- The seven $M_c$-invariant coloring vectors of Figure `fig:QuotientDigraph`. -/
def buckyQuotientColoringSet : Finset (Fin 6 → ℤ) :=
  {buckyQCol0, buckyQCol1, buckyQCol2, buckyQCol3, buckyQCol4, buckyQCol5, buckyQCol6}
theorem buckyQuotientColoringSet_def :
    buckyQuotientColoringSet =
      {buckyQCol0, buckyQCol1, buckyQCol2, buckyQCol3, buckyQCol4, buckyQCol5, buckyQCol6} := by rfl
@[simp] theorem mem_buckyQuotientColoringSet_iff (c : Fin 6 → ℤ) :
    c ∈ buckyQuotientColoringSet ↔
      c = buckyQCol0 ∨ c = buckyQCol1 ∨ c = buckyQCol2 ∨ c = buckyQCol3 ∨
        c = buckyQCol4 ∨ c = buckyQCol5 ∨ c = buckyQCol6 := by
  simp [buckyQuotientColoringSet_def]
/-- The seven coloring vectors of Figure `fig:QuotientDigraph` are pairwise distinct. -/
theorem buckyQuotientColoringSet_card : buckyQuotientColoringSet.card = 7 := by
  rw [buckyQuotientColoringSet_def]; decide

/-! #### Equivalence of $M$-invariance and `SatisfiesCSP` -/

/-- Specialization of the CSP characterization to the quotient digraph matrix $M_c$. -/
theorem buckyQuotient_invariant_iff_satisfiesCSP (c : Fin 6 → ℤ) :
    IsColoringVec c ∧ IsMatrixInvariant buckyQuotientMatrix (colorPolydiagonalSubspace c) ↔
      SatisfiesCSP buckyQuotientMatrixInt c :=
  (satisfiesCSP_iff_isColoringVec_and_isMatrixInvariant buckyQuotientMatrixInt c).symm

/-! #### Complete pruned classification of all $M_c$-invariant coloring vectors -/
private def sdInt (k a : ℤ) : ℤ := if k = a then 1 else if k = -a then -1 else 0
private def enumRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo + 1).toNat).map fun (t : ℕ) ↦ lo + (t : ℤ)
private theorem mem_enumRange {lo hi x : ℤ} (h1 : lo ≤ x) (h2 : x ≤ hi) : x ∈ enumRange lo hi := by
  have hlt : (x - lo).toNat < (hi - lo + 1).toNat := by omega
  rw [enumRange]; exact List.mem_map.mpr ⟨(x - lo).toNat, List.mem_range.mpr hlt, by omega⟩
private def checkRow01 (c0 c1 c2 c3 : ℤ) : Bool :=
  ([1, 2] : List ℤ).all fun k ↦
    let w0 := 2 * sdInt k c0 + sdInt k c1; let w1 := sdInt k c0 + sdInt k c2 + sdInt k c3
    (c0 != 0 || w0 == 0) && (c1 != 0 || w1 == 0) &&
      (c0 != c1 || w0 == w1) && (c0 != -c1 || w0 == -w1)
private def checkRow012 (c0 c1 c2 c3 c4 : ℤ) : Bool :=
  ([1, 2, 3] : List ℤ).all fun k ↦
    let w0 := 2 * sdInt k c0 + sdInt k c1; let w1 := sdInt k c0 + sdInt k c2 + sdInt k c3
    let w2 := 2 * sdInt k c1 + sdInt k c4
    (c2 != 0 || w2 == 0) && (c2 != c0 || w2 == w0) && (c2 != -c0 || w2 == -w0) &&
      (c2 != c1 || w2 == w1) && (c2 != -c1 || w2 == -w1)
private def checkMcAll (c0 c1 c2 c3 c4 c5 : ℤ) : Bool :=
  ([1, 2, 3, 4, 5] : List ℤ).all fun k ↦
    let cv : Fin 6 → ℤ := ![c0, c1, c2, c3, c4, c5]
    let wv : Fin 6 → ℤ :=
      ![2 * sdInt k c0 + sdInt k c1, sdInt k c0 + sdInt k c2 + sdInt k c3,
        2 * sdInt k c1 + sdInt k c4, sdInt k c1 + sdInt k c3 + sdInt k c5,
        sdInt k c2 + 2 * sdInt k c5, sdInt k c3 + sdInt k c4 + sdInt k c5]
    (List.finRange 6).all fun i ↦
      (cv i != 0 || wv i == 0) && (List.finRange 6).all fun j ↦
        (cv i != cv j || wv i == wv j) && (cv i != -cv j || wv i == -wv j)
private def isOneOfSeven (c0 c1 c2 c3 c4 c5 : ℤ) : Bool :=
  (c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0 && c5 == 0) ||
  (c0 == 0 && c1 == 0 && c2 == 1 && c3 == -1 && c4 == 1 && c5 == 0) ||
  (c0 == 1 && c1 == -1 && c2 == -1 && c3 == -1 && c4 == 1 && c5 == 1) ||
  (c0 == 1 && c1 == 1 && c2 == 1 && c3 == 1 && c4 == 1 && c5 == 1) ||
  (c0 == 1 && c1 == 2 && c2 == 2 && c3 == 2 && c4 == 1 && c5 == 1) ||
  (c0 == 1 && c1 == 2 && c2 == 3 && c3 == 1 && c4 == 2 && c5 == 1) ||
  (c0 == 1 && c1 == 2 && c2 == 3 && c3 == 4 && c4 == 5 && c5 == 6)
private theorem buckyQ_pruned_search :
    ([0, 1] : List ℤ).all (fun c0 ↦
      (enumRange (-c0) (c0 + 1)).all (fun c1 ↦
        let m2 := max c0 c1
        (enumRange (-m2) (m2 + 1)).all (fun c2 ↦
          let m3 := max m2 c2
          (enumRange (-m3) (m3 + 1)).all (fun c3 ↦
            !checkRow01 c0 c1 c2 c3 ||
              let m4 := max m3 c3
              (enumRange (-m4) (m4 + 1)).all (fun c4 ↦
                !checkRow012 c0 c1 c2 c3 c4 ||
                  let m5 := max m4 c4
                  (enumRange (-m5) (m5 + 1)).all (fun c5 ↦
                    !checkMcAll c0 c1 c2 c3 c4 c5 || isOneOfSeven c0 c1 c2 c3 c4 c5)))))) =
      true := by decide
private theorem buckyQ_mulVec_eq (c : Fin 6 → ℤ) (k : ℤ) (i : Fin 6) :
    buckyQuotientMatrixInt.mulVec (basisVecInt c k) i =
      (![2 * sdInt k (c 0) + sdInt k (c 1), sdInt k (c 0) + sdInt k (c 2) + sdInt k (c 3),
         2 * sdInt k (c 1) + sdInt k (c 4), sdInt k (c 1) + sdInt k (c 3) + sdInt k (c 5),
         sdInt k (c 2) + 2 * sdInt k (c 5), sdInt k (c 3) + sdInt k (c 4) + sdInt k (c 5)] :
        Fin 6 → ℤ) i := by
  have hsd : ∀ a : ℤ, signedDeltaInt k a = sdInt k a := fun a ↦ by rw [signedDeltaInt_def, sdInt]
  fin_cases i <;> simp [buckyQuotientMatrixInt, Matrix.mulVec, dotProduct, Fin.sum_univ_six, hsd]
private theorem buckyQ_csp_props (c : Fin 6 → ℤ)
    (hcsp : SatisfiesCSP buckyQuotientMatrixInt c) {k : ℤ} (hk : k ∈ ([1, 2, 3, 4, 5] : List ℤ)) :
    let w := buckyQuotientMatrixInt.mulVec (basisVecInt c k)
    (∀ i : Fin 6, c i = 0 → w i = 0) ∧ (∀ i j : Fin 6, c i = c j → w i = w j) ∧
    (∀ i j : Fin 6, c i = -c j → w i = -w j) := by
  have h := ((satisfiesCSP_iff _ _).mp hcsp).2.2 k (Finset.mem_Ico.mpr (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega))
  refine ⟨h.1, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (h.2.1 j i hlt hij.symm).symm
    · rfl
    · exact h.2.1 i j hgt hij
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := h.2.2 j i hlt (by omega); omega
    · have := h.1 i (by omega); omega
    · exact h.2.2 i j hgt hij
private theorem bool_imp_eq {a b x y : ℤ} (h : a = b → x = y) : (a != b || x == y) = true := by
  by_cases hab : a = b <;> simp [hab, h]
private theorem checkMcAll_of_satisfiesCSP {c : Fin 6 → ℤ}
    (hcsp : SatisfiesCSP buckyQuotientMatrixInt c) :
    checkMcAll (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) = true := by
  rw [checkMcAll, List.all_eq_true]; intro k hk; have hp := buckyQ_csp_props c hcsp hk
  have hcv : (![c 0, c 1, c 2, c 3, c 4, c 5] : Fin 6 → ℤ) = c := by funext i; fin_cases i <;> rfl
  rw [hcv, List.all_eq_true]; intro i _; simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨bool_imp_eq fun h ↦ by rw [← buckyQ_mulVec_eq]; exact hp.1 i h, fun j _ ↦
    ⟨bool_imp_eq fun h ↦ by rw [← buckyQ_mulVec_eq, ← buckyQ_mulVec_eq]; exact hp.2.1 i j h,
     bool_imp_eq fun h ↦ by rw [← buckyQ_mulVec_eq, ← buckyQ_mulVec_eq]; exact hp.2.2 i j h⟩⟩
private theorem checkRow01_of_satisfiesCSP {c : Fin 6 → ℤ}
    (hcsp : SatisfiesCSP buckyQuotientMatrixInt c) :
    checkRow01 (c 0) (c 1) (c 2) (c 3) = true := by
  rw [checkRow01, List.all_eq_true]; intro k hk
  have hp := buckyQ_csp_props c hcsp (k := k) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  have hw0 : 2 * sdInt k (c 0) + sdInt k (c 1) =
      buckyQuotientMatrixInt.mulVec (basisVecInt c k) 0 := (buckyQ_mulVec_eq c k 0).symm
  have hw1 : sdInt k (c 0) + sdInt k (c 2) + sdInt k (c 3) =
      buckyQuotientMatrixInt.mulVec (basisVecInt c k) 1 := (buckyQ_mulVec_eq c k 1).symm
  simp only [Bool.and_eq_true, hw0, hw1]
  exact ⟨⟨⟨bool_imp_eq (hp.1 0), bool_imp_eq (hp.1 1)⟩, bool_imp_eq (hp.2.1 0 1)⟩,
    bool_imp_eq (hp.2.2 0 1)⟩
private theorem checkRow012_of_satisfiesCSP {c : Fin 6 → ℤ}
    (hcsp : SatisfiesCSP buckyQuotientMatrixInt c) :
    checkRow012 (c 0) (c 1) (c 2) (c 3) (c 4) = true := by
  rw [checkRow012, List.all_eq_true]; intro k hk
  have hp := buckyQ_csp_props c hcsp (k := k) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)
  have hw0 : 2 * sdInt k (c 0) + sdInt k (c 1) =
      buckyQuotientMatrixInt.mulVec (basisVecInt c k) 0 := (buckyQ_mulVec_eq c k 0).symm
  have hw1 : sdInt k (c 0) + sdInt k (c 2) + sdInt k (c 3) =
      buckyQuotientMatrixInt.mulVec (basisVecInt c k) 1 := (buckyQ_mulVec_eq c k 1).symm
  have hw2 : 2 * sdInt k (c 1) + sdInt k (c 4) =
      buckyQuotientMatrixInt.mulVec (basisVecInt c k) 2 := (buckyQ_mulVec_eq c k 2).symm
  simp only [Bool.and_eq_true, hw0, hw1, hw2]
  exact ⟨⟨⟨⟨bool_imp_eq (hp.1 2), bool_imp_eq (hp.2.1 2 0)⟩, bool_imp_eq (hp.2.2 2 0)⟩,
    bool_imp_eq (hp.2.1 2 1)⟩, bool_imp_eq (hp.2.2 2 1)⟩
private theorem satisfiesCSP_buckyQ_of_alt (c : Fin 6 → ℤ) (halt : IsColoringVecAlt c)
    (hinv : ∀ k ∈ Finset.Ico (1 : ℤ) 6,
      let w := buckyQuotientMatrixInt.mulVec (fun i ↦ sdInt k (c i))
      (∀ i : Fin 6, c i = 0 → w i = 0) ∧ (∀ i j : Fin 6, j < i → c i = c j → w i = w j) ∧
      (∀ i j : Fin 6, j < i → c i = -c j → w i = -w j)) :
    SatisfiesCSP buckyQuotientMatrixInt c := by
  have hc : IsColoringVec c := (isColoringVec_iff_isColoringVecAlt c).mpr halt
  rw [satisfiesCSP_iff]
  refine ⟨hc.component_bounds, ((isColoringVec_iff c).mp hc).2, fun k hk ↦ ?_⟩
  have heq : basisVecInt c k = fun i ↦ sdInt k (c i) := by
    funext i; rw [basisVecInt_apply, signedDeltaInt_def, sdInt]
  rw [heq]; exact hinv k hk

/-- Complete classification of `SatisfiesCSP buckyQuotientMatrixInt c`: there are exactly seven
solutions, matching Figure `fig:QuotientDigraph`. -/
theorem buckyQuotient_satisfiesCSP_iff (c : Fin 6 → ℤ) :
    SatisfiesCSP buckyQuotientMatrixInt c ↔ c ∈ buckyQuotientColoringSet := by
  constructor
  · intro hcsp
    have hc : IsColoringVec c := (isColoringVec_iff_bounds_and_prefixMax c).mpr
      ⟨((satisfiesCSP_iff _ _).mp hcsp).1, ((satisfiesCSP_iff _ _).mp hcsp).2.1⟩
    have hc0m : c 0 ∈ ([0, 1] : List ℤ) := by
      rcases hc.first_eq_zero_or_one (i := 0) rfl with h | h <;> simp [h]
    have hpm1 : prefixMax c 1 (by decide) = c 0 := prefixMax_one (i₀ := 0) (i₁ := 1) rfl rfl
    have hpm2 : prefixMax c 2 (by decide) = max (c 0) (c 1) := by
      rw [prefixMax_step (i := 1) (i' := 2) (by decide) (by decide) rfl, hpm1]
    have hpm3 : prefixMax c 3 (by decide) = max (max (c 0) (c 1)) (c 2) := by
      rw [prefixMax_step (i := 2) (i' := 3) (by decide) (by decide) rfl, hpm2]
    have hpm4 : prefixMax c 4 (by decide) = max (max (max (c 0) (c 1)) (c 2)) (c 3) := by
      rw [prefixMax_step (i := 3) (i' := 4) (by decide) (by decide) rfl, hpm3]
    have hpm5 : prefixMax c 5 (by decide) =
        max (max (max (max (c 0) (c 1)) (c 2)) (c 3)) (c 4) := by
      rw [prefixMax_step (i := 4) (i' := 5) (by decide) (by decide) rfl, hpm4]
    have mkMem : ∀ (i : Fin 6) (hi : 0 < i.val) (m : ℤ), prefixMax c i hi = m →
        c i ∈ enumRange (-m) (m + 1) := fun i hi m hm ↦ mem_enumRange
      (by have := hc.neg_prefixMax_le i hi; omega) (by have := hc.le_one_add_prefixMax i hi; omega)
    have hs := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp buckyQ_pruned_search (c 0) hc0m) (c 1) (mkMem 1 (by decide) _ hpm1))
      (c 2) (mkMem 2 (by decide) _ hpm2)) (c 3) (mkMem 3 (by decide) _ hpm3)
    rw [checkRow01_of_satisfiesCSP hcsp, Bool.not_true, Bool.false_or] at hs
    have hs5 := List.all_eq_true.mp hs (c 4) (mkMem 4 (by decide) _ hpm4)
    rw [checkRow012_of_satisfiesCSP hcsp, Bool.not_true, Bool.false_or] at hs5
    have hs6 := List.all_eq_true.mp hs5 (c 5) (mkMem 5 (by decide) _ hpm5)
    rw [checkMcAll_of_satisfiesCSP hcsp, Bool.not_true, Bool.false_or] at hs6
    simp only [isOneOfSeven, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs6
    rw [mem_buckyQuotientColoringSet_iff]
    have eq6 : ∀ {v : Fin 6 → ℤ},
        ((((c 0 = v 0 ∧ c 1 = v 1) ∧ c 2 = v 2) ∧ c 3 = v 3) ∧ c 4 = v 4) ∧ c 5 = v 5 → c = v :=
      fun ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ ↦ by funext i; fin_cases i <;> assumption
    rcases hs6 with (((((h | h) | h) | h) | h) | h) | h
    · exact Or.inl (eq6 h)
    · exact Or.inr (Or.inl (eq6 h))
    · exact Or.inr (Or.inr (Or.inl (eq6 h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (eq6 h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq6 h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq6 h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq6 h))))))
  · intro hmem; rw [mem_buckyQuotientColoringSet_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact satisfiesCSP_buckyQ_of_alt _ ((isColoringVecAlt_iff _).mpr (by decide)) (by decide)

/-- Complete classification of $M_c$-invariant polydiagonal coloring vectors. -/
theorem buckyQuotient_invariant_iff (c : Fin 6 → ℤ) :
    IsColoringVec c ∧ IsMatrixInvariant buckyQuotientMatrix (colorPolydiagonalSubspace c) ↔
      c ∈ buckyQuotientColoringSet := by
  rw [buckyQuotient_invariant_iff_satisfiesCSP, buckyQuotient_satisfiesCSP_iff]

/-- Source erratum (`poly.tex:831`): there are exactly $7$ (not $6$) $M_c$-invariant polydiagonal
subspaces, matching Figure `fig:QuotientDigraph` and `poly.tex:833-834`. -/
theorem erratum_buckyQuotient_count_seven_not_six :
    Nat.card {c : Fin 6 → ℤ //
      IsColoringVec c ∧ IsMatrixInvariant buckyQuotientMatrix (colorPolydiagonalSubspace c)} = 7 ∧
    Nat.card {c : Fin 6 → ℤ //
      IsColoringVec c ∧ IsMatrixInvariant buckyQuotientMatrix
        (colorPolydiagonalSubspace c)} ≠ 6 := by
  have heq :
      Nat.card {c : Fin 6 → ℤ //
        IsColoringVec c ∧ IsMatrixInvariant buckyQuotientMatrix (colorPolydiagonalSubspace c)} =
        buckyQuotientColoringSet.card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight buckyQuotient_invariant_iff),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [heq, buckyQuotientColoringSet_card]; exact ⟨rfl, by decide⟩

/-! #### Synchrony vs. anti-synchrony classification and Hasse diagram -/
private theorem isColoringVec_buckyQCol (c : Fin 6 → ℤ) (hc : c ∈ buckyQuotientColoringSet) :
    IsColoringVec c := ((buckyQuotient_invariant_iff c).mpr hc).1

/-- The four shaded coloring vectors (`buckyQCol3`–`buckyQCol6`) are synchrony coloring vectors,
while `buckyQCol0`–`buckyQCol2` are not. -/
theorem buckyQCol_synchrony_classification :
    IsSynchronyColoringVec buckyQCol3 ∧ IsSynchronyColoringVec buckyQCol4 ∧
    IsSynchronyColoringVec buckyQCol5 ∧ IsSynchronyColoringVec buckyQCol6 ∧
    ¬ IsSynchronyColoringVec buckyQCol0 ∧ ¬ IsSynchronyColoringVec buckyQCol1 ∧
    ¬ IsSynchronyColoringVec buckyQCol2 := by
  have hpos := fun c (hc : c ∈ buckyQuotientColoringSet) ↦
    isSynchronyColoringVec_iff_all_pos (isColoringVec_buckyQCol c hc)
  refine ⟨(hpos _ (by simp)).mpr (by decide), (hpos _ (by simp)).mpr (by decide),
    (hpos _ (by simp)).mpr (by decide), (hpos _ (by simp)).mpr (by decide),
    fun h ↦ absurd ((hpos _ (by simp)).mp h 0) (by decide),
    fun h ↦ absurd ((hpos _ (by simp)).mp h 0) (by decide),
    fun h ↦ absurd ((hpos _ (by simp)).mp h 1) (by decide)⟩

/-- The four shaded vectors define synchrony subspaces; the three unshaded ones define
anti-synchrony subspaces. -/
theorem buckyQCol_subspace_types :
    IsSynchronySubspace (colorPolydiagonalSubspace buckyQCol3) ∧
    IsSynchronySubspace (colorPolydiagonalSubspace buckyQCol4) ∧
    IsSynchronySubspace (colorPolydiagonalSubspace buckyQCol5) ∧
    IsSynchronySubspace (colorPolydiagonalSubspace buckyQCol6) ∧
    IsAntiSynchronySubspace (colorPolydiagonalSubspace buckyQCol0) ∧
    IsAntiSynchronySubspace (colorPolydiagonalSubspace buckyQCol1) ∧
    IsAntiSynchronySubspace (colorPolydiagonalSubspace buckyQCol2) := by
  have hs := fun c (hc : c ∈ buckyQuotientColoringSet) ↦
    isSynchronySubspace_colorPolydiagonalSubspace_iff (isColoringVec_buckyQCol c hc)
  have ha := fun c (hc : c ∈ buckyQuotientColoringSet) ↦
    isAntiSynchronySubspace_colorPolydiagonalSubspace_iff (isColoringVec_buckyQCol c hc)
  exact ⟨(hs _ (by simp)).mpr (by decide), (hs _ (by simp)).mpr (by decide),
    (hs _ (by simp)).mpr (by decide), (hs _ (by simp)).mpr (by decide),
    (ha _ (by simp)).mpr (by decide), (ha _ (by simp)).mpr (by decide),
    (ha _ (by simp)).mpr (by decide)⟩
private theorem colorPolydiagonalSubspace_le_of_coloringPreorder {n : ℕ} {c₁ c₂ : Fin n → ℤ}
    (h : ColoringPreorder c₂ c₁) :
    colorPolydiagonalSubspace c₁ ≤ colorPolydiagonalSubspace c₂ := fun _ hv ↦ by
  rw [mem_colorPolydiagonalSubspace_iff_three_conds] at hv ⊢; rw [coloringPreorder_iff] at h
  exact ⟨fun i j hne hij ↦ hv.1 i j hne (h.1 i j hne hij),
    fun i j hne hij ↦ hv.2.1 i j hne (h.2.1 i j hne hij), fun i hi ↦ hv.2.2 i (h.2.2 i hi)⟩

/-- All nine order relations of the Hasse diagram in Figure `fig:QuotientDigraph`
(`poly.tex:762-770`) expressed in the coloring preorder. -/
theorem buckyQuotient_hasse_preorder :
    ColoringPreorder buckyQCol1 buckyQCol0 ∧ ColoringPreorder buckyQCol2 buckyQCol0 ∧
    ColoringPreorder buckyQCol3 buckyQCol0 ∧ ColoringPreorder buckyQCol6 buckyQCol1 ∧
    ColoringPreorder buckyQCol4 buckyQCol2 ∧ ColoringPreorder buckyQCol4 buckyQCol3 ∧
    ColoringPreorder buckyQCol5 buckyQCol3 ∧ ColoringPreorder buckyQCol6 buckyQCol4 ∧
    ColoringPreorder buckyQCol6 buckyQCol5 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- All nine subspace inclusions corresponding to Figure `fig:QuotientDigraph`. -/
theorem buckyQuotient_hasse_subspaces :
    colorPolydiagonalSubspace buckyQCol0 ≤ colorPolydiagonalSubspace buckyQCol1 ∧
    colorPolydiagonalSubspace buckyQCol0 ≤ colorPolydiagonalSubspace buckyQCol2 ∧
    colorPolydiagonalSubspace buckyQCol0 ≤ colorPolydiagonalSubspace buckyQCol3 ∧
    colorPolydiagonalSubspace buckyQCol1 ≤ colorPolydiagonalSubspace buckyQCol6 ∧
    colorPolydiagonalSubspace buckyQCol2 ≤ colorPolydiagonalSubspace buckyQCol4 ∧
    colorPolydiagonalSubspace buckyQCol3 ≤ colorPolydiagonalSubspace buckyQCol4 ∧
    colorPolydiagonalSubspace buckyQCol3 ≤ colorPolydiagonalSubspace buckyQCol5 ∧
    colorPolydiagonalSubspace buckyQCol4 ≤ colorPolydiagonalSubspace buckyQCol6 ∧
    colorPolydiagonalSubspace buckyQCol5 ≤ colorPolydiagonalSubspace buckyQCol6 := by
  rcases buckyQuotient_hasse_preorder with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  let f := @colorPolydiagonalSubspace_le_of_coloringPreorder 6
  exact ⟨f h1, f h2, f h3, f h4, f h5, f h6, f h7, f h8, f h9⟩

/-! #### Triviality of $\mathrm{Aut}(G_c)$ and fixed-point subspaces on $\mathbb{R}^6$ -/

/-- Weighted digraph automorphism predicate $M_{\varphi(i),\varphi(j)} = M_{i,j}$. -/
def IsWeightedDigraphAut {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (φ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, M (φ i) (φ j) = M i j
theorem isWeightedDigraphAut_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (φ : Equiv.Perm (Fin n)) :
    IsWeightedDigraphAut M φ = (∀ i j : Fin n, M (φ i) (φ j) = M i j) := by rfl
@[simp] theorem isWeightedDigraphAut_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (φ : Equiv.Perm (Fin n)) :
    IsWeightedDigraphAut M φ ↔ ∀ i j : Fin n, M (φ i) (φ j) = M i j := Iff.rfl

/-- The automorphism group $\mathrm{Aut}(G_c)$ of the quotient digraph is trivial
(`poly.tex:832`). -/
theorem buckyQuotient_aut_trivial (φ : Equiv.Perm (Fin 6))
    (h : IsWeightedDigraphAut buckyQuotientMatrixInt φ) : φ = 1 := by
  have hne : ∀ {i j : Fin 6}, i ≠ j → φ j = j → φ i ≠ j := fun hij hj e ↦
    hij (φ.injective (e.trans hj.symm))
  have h0 : φ 0 = 0 :=
    (by decide : ∀ a : Fin 6, buckyQuotientMatrixInt a a = 2 → a = 0) _ ((h 0 0).trans (by decide))
  have h1 : φ 1 = 1 := (by decide : ∀ a : Fin 6, buckyQuotientMatrixInt 0 a = 1 → a = 1) _
    (by rw [← h0]; exact (h 0 1).trans (by decide))
  have h3 : φ 3 = 3 := (by decide : ∀ a : Fin 6,
    buckyQuotientMatrixInt 1 a = 1 ∧ buckyQuotientMatrixInt a a = 1 → a = 3) _
    ⟨by rw [← h1]; exact (h 1 3).trans (by decide), (h 3 3).trans (by decide)⟩
  have h2 : φ 2 = 2 := (by decide : ∀ a : Fin 6,
    buckyQuotientMatrixInt 1 a = 1 ∧ a ≠ 0 ∧ a ≠ 3 → a = 2) _
    ⟨by rw [← h1]; exact (h 1 2).trans (by decide), hne (by decide) h0, hne (by decide) h3⟩
  have h4 : φ 4 = 4 := (by decide : ∀ a : Fin 6, buckyQuotientMatrixInt 2 a = 1 → a = 4) _
    (by rw [← h2]; exact (h 2 4).trans (by decide))
  have h5 : φ 5 = 5 := (by decide : ∀ a : Fin 6,
    a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4 → a = 5) _
    ⟨hne (by decide) h0, hne (by decide) h1, hne (by decide) h2,
     hne (by decide) h3, hne (by decide) h4⟩
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]

/-- The only fixed-point subspaces of $\mathrm{Aut}(G_c) \times \mathbb{Z}^* \cong \mathbb{Z}_2$ on
$\mathbb{R}^6$ are $\{0\}$ and $\mathbb{R}^6$ (`poly.tex:832-833`). -/
theorem buckyQuotient_fixSubspace_eq_zero_or_top
    (Θ : Set (Equiv.Perm (Fin 6) × ℤˣ))
    (hΘ : ∀ g ∈ Θ, IsWeightedDigraphAut buckyQuotientMatrixInt g.1) :
    {x : Fin 6 → ℝ | ∀ g ∈ Θ, (fun i ↦ ((g.2 : ℤ) : ℝ) * x (g.1 i)) = x} =
      (colorPolydiagonalSubspace buckyQCol0 : Set (Fin 6 → ℝ)) ∨
    {x : Fin 6 → ℝ | ∀ g ∈ Θ, (fun i ↦ ((g.2 : ℤ) : ℝ) * x (g.1 i)) = x} =
      (colorPolydiagonalSubspace buckyQCol6 : Set (Fin 6 → ℝ)) := by
  by_cases hneg : ∃ g ∈ Θ, g.2 = -1
  · left; obtain ⟨g, hgΘ, hg2⟩ := hneg
    have hg1 : g.1 = 1 := buckyQuotient_aut_trivial g.1 (hΘ g hgΘ)
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_colorPolydiagonalSubspace_iff_three_conds]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, h0⟩ g' _ ↦ by
      ext i; rw [h0 i (by fin_cases i <;> rfl),
        h0 (g'.1 i) (by generalize g'.1 i = j; fin_cases j <;> rfl), mul_zero]⟩
    have hx0 : ∀ i : Fin 6, x i = 0 := fun i ↦ by
      have hi := congrFun (hx g hgΘ) i
      simp only [hg1, hg2, Equiv.Perm.one_apply, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, neg_one_mul] at hi; linarith
    exact ⟨fun i j _ _ ↦ by rw [hx0 i, hx0 j], fun i j _ _ ↦ by rw [hx0 i, hx0 j, neg_zero],
      fun i _ ↦ hx0 i⟩
  · right; push Not at hneg; ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_colorPolydiagonalSubspace_iff_three_conds]
    refine ⟨fun _ ↦ ⟨fun i j hne hij ↦ by exfalso; revert i j hne hij; decide,
      fun i j hne hij ↦ by exfalso; revert i j hne hij; decide,
      fun i hi ↦ by exfalso; revert i hi; decide⟩, fun _ g hgΘ ↦ ?_⟩
    have hg1 : g.1 = 1 := buckyQuotient_aut_trivial g.1 (hΘ g hgΘ)
    have hg2 : g.2 = 1 := (Int.units_eq_one_or g.2).resolve_right (hneg g hgΘ)
    ext i; simp [hg1, hg2]

/-! ### Part B: The 60-Vertex Buckyball Graph, $I_h$, $D_{3d}$, $W$, and the 4 AIS -/

/-- The 5-cycle $a = (0\,1\,2\,3\,4) \in A_5$. -/
def buckyA : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1,
    by simp [Equiv.Perm.mem_alternatingGroup]⟩
/-- The involution $b = (1\,2)(3\,4) \in A_5$. -/
def buckyB : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 1 2 * Equiv.swap 3 4, by simp [Equiv.Perm.mem_alternatingGroup]⟩
/-- The involution $h = (1\,4)(2\,3) \in A_5$ inducing the antipodal inversion $x \mapsto x h$. -/
def buckyH : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 1 4 * Equiv.swap 2 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
theorem buckyA_def : buckyA =
    ⟨Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1,
      by simp [Equiv.Perm.mem_alternatingGroup]⟩ := by rfl
theorem buckyB_def : buckyB =
    ⟨Equiv.swap 1 2 * Equiv.swap 3 4, by simp [Equiv.Perm.mem_alternatingGroup]⟩ := by rfl
theorem buckyH_def : buckyH =
    ⟨Equiv.swap 1 4 * Equiv.swap 2 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩ := by rfl
private theorem buckyB_mul_self : buckyB * buckyB = 1 := by apply Subtype.ext; decide
private theorem buckyB_inv : buckyB⁻¹ = buckyB := inv_eq_of_mul_eq_one_right buckyB_mul_self
private theorem buckyH_mul_self : buckyH * buckyH = 1 := by apply Subtype.ext; decide
private theorem buckyH_inv : buckyH⁻¹ = buckyH := inv_eq_of_mul_eq_one_right buckyH_mul_self
private theorem buckyH_conj_A : buckyH * buckyA * buckyH = buckyA⁻¹ := by apply Subtype.ext; decide
private theorem buckyH_conj_A_inv : buckyH * buckyA⁻¹ * buckyH = buckyA := by
  apply Subtype.ext; decide
private theorem buckyH_conj_B : buckyH * buckyB * buckyH = buckyB := by apply Subtype.ext; decide
/-- The 60-vertex Buckyball graph realized as $\mathrm{Cay}(A_5, \{a, a^{-1}, b\})$. -/
def buckyballGraphA5 : SimpleGraph (alternatingGroup (Fin 5)) where
  Adj x y := x⁻¹ * y = buckyA ∨ x⁻¹ * y = buckyA⁻¹ ∨ x⁻¹ * y = buckyB
  symm := ⟨fun x y h ↦ by
    rw [show y⁻¹ * x = (x⁻¹ * y)⁻¹ by group]
    rcases h with h | h | h
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inl (by rw [h, inv_inv])
    · exact Or.inr (Or.inr (by rw [h, buckyB_inv]))⟩
  loopless := ⟨fun x h ↦ by
    rw [inv_mul_cancel] at h
    rcases h with h | h | h <;> exact absurd (congrArg Subtype.val h) (by decide)⟩
@[simp] theorem buckyballGraphA5_adj_iff (x y : alternatingGroup (Fin 5)) :
    buckyballGraphA5.Adj x y ↔ y = x * buckyA ∨ y = x * buckyA⁻¹ ∨ y = x * buckyB := by
  change (x⁻¹ * y = buckyA ∨ x⁻¹ * y = buckyA⁻¹ ∨ x⁻¹ * y = buckyB) ↔ _
  simp only [inv_mul_eq_iff_eq_mul]
instance instDecidableRelBuckyballGraphA5Adj : DecidableRel buckyballGraphA5.Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x⁻¹ * y = buckyA ∨ x⁻¹ * y = buckyA⁻¹ ∨ x⁻¹ * y = buckyB))
private theorem buckyballGraphA5_neighborFinset (x : alternatingGroup (Fin 5)) :
    buckyballGraphA5.neighborFinset x = {x * buckyA, x * buckyA⁻¹, x * buckyB} := by
  ext y; simp [SimpleGraph.mem_neighborFinset, buckyballGraphA5_adj_iff]
private theorem bucky_gens_ne (x : alternatingGroup (Fin 5)) :
    x * buckyA ≠ x * buckyA⁻¹ ∧ x * buckyA ≠ x * buckyB ∧ x * buckyA⁻¹ ≠ x * buckyB :=
  ⟨fun h ↦ absurd (congrArg Subtype.val (mul_left_cancel h)) (by decide),
   fun h ↦ absurd (congrArg Subtype.val (mul_left_cancel h)) (by decide),
   fun h ↦ absurd (congrArg Subtype.val (mul_left_cancel h)) (by decide)⟩
private theorem buckyballGraphA5_card_neighborFinset (x : alternatingGroup (Fin 5)) :
    (buckyballGraphA5.neighborFinset x).card = 3 := by
  rw [buckyballGraphA5_neighborFinset]; obtain ⟨h1, h2, h3⟩ := bucky_gens_ne x
  simp [Finset.card_insert_of_notMem, h1, h2, h3]

/-! #### Generation of $A_5$ and automorphism group $I_h \cong A_5 \times \mathbb{Z}_2$ -/
private theorem card_A5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup]; decide
private theorem closure_buckyA_buckyB_eq_top :
    Subgroup.closure ({buckyA, buckyB} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  set H := Subgroup.closure ({buckyA, buckyB} : Set (alternatingGroup (Fin 5)))
  have haH : buckyA ∈ H := Subgroup.subset_closure (by simp)
  have hbH : buckyB ∈ H := Subgroup.subset_closure (by simp)
  have hdvd : ∀ (x : H) (p : ℕ) [Fact p.Prime], x ^ p = 1 → x ≠ 1 → p ∣ Nat.card H :=
    fun x p _ hp hne ↦ by have hd := orderOf_dvd_natCard x; rwa [orderOf_eq_prime hp hne] at hd
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have ha1 : buckyA ≠ 1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hab1 : buckyA * buckyB ≠ 1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hb1 : buckyB ≠ 1 := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h5 := hdvd ⟨buckyA, haH⟩ 5 (Subtype.ext (show buckyA ^ 5 = 1 by apply Subtype.ext; decide))
    (fun h ↦ ha1 (congrArg Subtype.val h))
  have h3 := hdvd ⟨buckyA * buckyB, H.mul_mem haH hbH⟩ 3
    (Subtype.ext (show (buckyA * buckyB) ^ 3 = 1 by apply Subtype.ext; decide))
    (fun h ↦ hab1 (congrArg Subtype.val h))
  have h2 := hdvd ⟨buckyB, hbH⟩ 2 (Subtype.ext (by rw [pow_two]; exact buckyB_mul_self))
    (fun h ↦ hb1 (congrArg Subtype.val h))
  have h30 : 30 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3) h5
  have hmul : H.index * Nat.card H = 60 := by
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card, card_A5]
  have hidx : H.index = 1 ∨ H.index = 2 := by
    rcases h30 with ⟨k, hk⟩; have hpos : 0 < Nat.card H := Nat.card_pos
    have hk1 : 1 ≤ k := by omega
    have hprod : H.index * k = 2 := by nlinarith
    have hle : H.index ≤ 2 := by nlinarith
    have hne0 : H.index ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
    omega
  rcases hidx with h1 | h2'
  · exact Subgroup.index_eq_one.mp h1
  · have : H.Normal := Subgroup.normal_of_index_eq_two h2'
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (by simp) (N := H)
      with hbot | htop
    · exfalso; rw [hbot] at haH; exact ha1 haH
    · exact htop
private def buckySymmA5Fun (p : alternatingGroup (Fin 5) × ℤˣ) (x : alternatingGroup (Fin 5)) :
    alternatingGroup (Fin 5) :=
  if p.2 = 1 then p.1 * x else p.1 * x * buckyH
private theorem buckySymmA5Fun_adj_iff (p : alternatingGroup (Fin 5) × ℤˣ)
    (x y : alternatingGroup (Fin 5)) :
    buckyballGraphA5.Adj (buckySymmA5Fun p x) (buckySymmA5Fun p y) ↔
      buckyballGraphA5.Adj x y := by
  rcases Int.units_eq_one_or p.2 with hp | hp
  · simp only [buckySymmA5Fun, hp, ↓reduceIte]
    change ((p.1 * x)⁻¹ * (p.1 * y) = buckyA ∨ (p.1 * x)⁻¹ * (p.1 * y) = buckyA⁻¹ ∨
      (p.1 * x)⁻¹ * (p.1 * y) = buckyB) ↔ _
    rw [show (p.1 * x)⁻¹ * (p.1 * y) = x⁻¹ * y by group]; rfl
  · simp only [buckySymmA5Fun, hp, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
    change ((p.1 * x * buckyH)⁻¹ * (p.1 * y * buckyH) = buckyA ∨
      (p.1 * x * buckyH)⁻¹ * (p.1 * y * buckyH) = buckyA⁻¹ ∨
      (p.1 * x * buckyH)⁻¹ * (p.1 * y * buckyH) = buckyB) ↔
      (x⁻¹ * y = buckyA ∨ x⁻¹ * y = buckyA⁻¹ ∨ x⁻¹ * y = buckyB)
    have hconj : (p.1 * x * buckyH)⁻¹ * (p.1 * y * buckyH) = buckyH * (x⁻¹ * y) * buckyH := by
      calc (p.1 * x * buckyH)⁻¹ * (p.1 * y * buckyH)
          = buckyH⁻¹ * (x⁻¹ * y) * buckyH := by group
        _ = buckyH * (x⁻¹ * y) * buckyH := by rw [buckyH_inv]
    have hiff : ∀ t s : alternatingGroup (Fin 5),
        buckyH * t * buckyH = s ↔ t = buckyH * s * buckyH := fun t s ↦
      ⟨fun h ↦ by rw [← h, ← mul_assoc, ← mul_assoc, buckyH_mul_self, one_mul, mul_assoc,
        buckyH_mul_self, mul_one],
       fun h ↦ by rw [h, ← mul_assoc, ← mul_assoc, buckyH_mul_self, one_mul, mul_assoc,
        buckyH_mul_self, mul_one]⟩
    rw [hconj, hiff _ buckyA, hiff _ buckyA⁻¹, hiff _ buckyB,
      buckyH_conj_A, buckyH_conj_A_inv, buckyH_conj_B]
    exact ⟨by rintro (h | h | h); exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)],
      by rintro (h | h | h); exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]⟩
private def buckySymmA5Hom :
    (alternatingGroup (Fin 5) × ℤˣ) →* (buckyballGraphA5 ≃g buckyballGraphA5) where
  toFun p :=
    { toFun := buckySymmA5Fun p, invFun := buckySymmA5Fun (p.1⁻¹, p.2)
      left_inv := fun x ↦ by
        rcases Int.units_eq_one_or p.2 with h | h <;>
          simp [buckySymmA5Fun, h, mul_assoc, buckyH_mul_self]
      right_inv := fun x ↦ by
        rcases Int.units_eq_one_or p.2 with h | h <;>
          simp [buckySymmA5Fun, h, mul_assoc, buckyH_mul_self]
      map_rel_iff' := buckySymmA5Fun_adj_iff p _ _ }
  map_one' := by apply RelIso.ext; intro x; simp [buckySymmA5Fun]
  map_mul' p q := by
    apply RelIso.ext; intro x
    rcases Int.units_eq_one_or p.2 with hp | hp <;> rcases Int.units_eq_one_or q.2 with hq | hq <;>
      simp [buckySymmA5Fun, hp, hq, mul_assoc, buckyH_mul_self]
private theorem buckySymmA5Hom_apply (g : alternatingGroup (Fin 5)) (ε : ℤˣ)
    (x : alternatingGroup (Fin 5)) :
    buckySymmA5Hom (g, ε) x = if ε = 1 then g * x else g * x * buckyH := by rfl
private theorem buckySymmA5Hom_injective : Function.Injective buckySymmA5Hom := by
  rw [injective_iff_map_eq_one]; rintro ⟨g, ε⟩ h
  have h1 : buckySymmA5Hom (g, ε) 1 = 1 := by rw [h]; rfl
  have ha : buckySymmA5Hom (g, ε) buckyA = buckyA := by rw [h]; rfl
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [buckySymmA5Hom_apply, ↓reduceIte, mul_one] at h1; exact Prod.ext h1 rfl
  · exfalso
    simp only [buckySymmA5Hom_apply, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, mul_one] at h1 ha
    have hg : g = buckyH := by
      have := congrArg (· * buckyH) h1; simpa [mul_assoc, buckyH_mul_self] using this
    rw [hg, buckyH_conj_A] at ha; exact absurd (congrArg Subtype.val ha) (by decide)
private def buckyGen (i : Fin 3) : alternatingGroup (Fin 5) :=
  match i with | 0 => buckyA | 1 => buckyA⁻¹ | 2 => buckyB
private theorem buckyballGraphA5_adj_iff_exists_gen (x y : alternatingGroup (Fin 5)) :
    buckyballGraphA5.Adj x y ↔ ∃ i : Fin 3, y = x * buckyGen i := by
  rw [buckyballGraphA5_adj_iff]
  exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]⟩
private def hasWalk4 (u v : alternatingGroup (Fin 5)) : Prop :=
  ∃ w₁ w₂ w₃, buckyballGraphA5.Adj u w₁ ∧ buckyballGraphA5.Adj w₁ w₂ ∧
    buckyballGraphA5.Adj w₂ w₃ ∧ buckyballGraphA5.Adj w₃ v
private theorem hasWalk4_map (φ : buckyballGraphA5 ≃g buckyballGraphA5)
    {u v : alternatingGroup (Fin 5)} (h : hasWalk4 u v) : hasWalk4 (φ u) (φ v) := by
  obtain ⟨w₁, w₂, w₃, h1, h2, h3, h4⟩ := h
  exact ⟨φ w₁, φ w₂, φ w₃, φ.map_rel_iff.mpr h1, φ.map_rel_iff.mpr h2,
    φ.map_rel_iff.mpr h3, φ.map_rel_iff.mpr h4⟩
private theorem not_hasWalk4_one_buckyB : ¬ hasWalk4 1 buckyB := by
  rintro ⟨w₁, w₂, w₃, h1, h2, h3, h4⟩
  rw [buckyballGraphA5_adj_iff_exists_gen] at h1 h2 h3 h4
  obtain ⟨i₁, rfl⟩ := h1; obtain ⟨i₂, rfl⟩ := h2; obtain ⟨i₃, rfl⟩ := h3; obtain ⟨i₄, h4⟩ := h4
  have hv : (1 * buckyGen i₁ * buckyGen i₂ * buckyGen i₃ * buckyGen i₄).1 = buckyB.1 :=
    congrArg Subtype.val h4.symm
  revert i₁ i₂ i₃ i₄ hv; decide
private theorem aut_buckyA5_mul_buckyB (φ : buckyballGraphA5 ≃g buckyballGraphA5)
    (u : alternatingGroup (Fin 5)) : φ (u * buckyB) = φ u * buckyB := by
  have hadj := (buckyballGraphA5_adj_iff _ _).mp
    (φ.map_rel_iff.mpr ((buckyballGraphA5_adj_iff u _).mpr (Or.inr (Or.inr rfl))))
  have hcontra : ∀ s, φ (u * buckyB) = φ u * s → hasWalk4 1 s → False := fun s hs hw1 ↦ by
    have hw : hasWalk4 (φ u) (φ (u * buckyB)) := by
      rw [hs]; simpa [buckySymmA5Hom_apply] using hasWalk4_map (buckySymmA5Hom (φ u, 1)) hw1
    have hw' := hasWalk4_map (buckySymmA5Hom (u⁻¹, 1)) (hasWalk4_map φ.symm hw)
    simp only [RelIso.symm_apply_apply, buckySymmA5Hom_apply, ↓reduceIte,
      inv_mul_cancel, inv_mul_cancel_left] at hw'
    exact not_hasWalk4_one_buckyB hw'
  rcases hadj with h | h | h
  · exfalso
    refine hcontra buckyA h ⟨buckyA⁻¹, buckyA⁻¹ * buckyA⁻¹, buckyA * buckyA, ?_, ?_, ?_, ?_⟩
    all_goals rw [buckyballGraphA5_adj_iff]; right; left; apply Subtype.ext; decide
  · exfalso
    refine hcontra buckyA⁻¹ h ⟨buckyA, buckyA * buckyA, buckyA * buckyA * buckyA, ?_, ?_, ?_, ?_⟩
    all_goals rw [buckyballGraphA5_adj_iff]; left; apply Subtype.ext; decide
  · exact h
private theorem not_common_nbr_ab_ba :
    ¬ ∃ w, buckyballGraphA5.Adj (buckyA * buckyB) w ∧ buckyballGraphA5.Adj (buckyB * buckyA) w := by
  rintro ⟨w, h1, h2⟩; rw [buckyballGraphA5_adj_iff_exists_gen] at h1 h2
  obtain ⟨i₁, rfl⟩ := h1; obtain ⟨i₂, h2⟩ := h2
  have hv : (buckyA * buckyB * buckyGen i₁).1 = (buckyB * buckyA * buckyGen i₂).1 :=
    congrArg Subtype.val h2
  revert i₁ i₂ hv; decide
private theorem aut_buckyA5_eq_one_of_fix_one_a (η : buckyballGraphA5 ≃g buckyballGraphA5)
    (h1 : η 1 = 1) (ha : η buckyA = buckyA) : η = 1 := by
  let S : Set (alternatingGroup (Fin 5)) := {u | η u = u ∧ η (u * buckyA) = u * buckyA}
  have hstepA : ∀ u ∈ S, u * buckyA ∈ S := fun u ⟨hu, hua⟩ ↦ ⟨hua, by
    have hadj0 := η.map_rel_iff.mpr
      ((buckyballGraphA5_adj_iff (u * buckyA) (u * buckyA * buckyA)).mpr (Or.inl rfl))
    rw [hua] at hadj0
    rcases (buckyballGraphA5_adj_iff _ _).mp hadj0 with h | h | h
    · exact h
    · exfalso
      have heq : η (u * buckyA * buckyA) = η u := by simpa [hu, mul_assoc] using h
      have h2 : buckyA * buckyA = 1 := by
        have := congrArg (u⁻¹ * ·) (η.injective heq); simpa [mul_assoc] using this
      exact absurd (congrArg Subtype.val h2) (by decide)
    · exfalso; have heq : η (u * buckyA * buckyA) = η (u * buckyA * buckyB) := by
        rw [aut_buckyA5_mul_buckyB, hua]; exact h
      exact absurd (congrArg Subtype.val (mul_left_cancel (η.injective heq))) (by decide)⟩
  have hstepB : ∀ u ∈ S, u * buckyB ∈ S := fun u ⟨hu, hua⟩ ↦ by
    have hub : η (u * buckyB) = u * buckyB := by rw [aut_buckyA5_mul_buckyB, hu]
    refine ⟨hub, ?_⟩
    have hadj0 := η.map_rel_iff.mpr
      ((buckyballGraphA5_adj_iff (u * buckyB) (u * buckyB * buckyA)).mpr (Or.inl rfl))
    rw [hub] at hadj0
    rcases (buckyballGraphA5_adj_iff _ _).mp hadj0 with h | h | h
    · exact h
    · exfalso
      have hcomm : u * buckyA * buckyB * buckyA = u * buckyB * buckyA⁻¹ * buckyB := by
        have : buckyA * buckyB * buckyA = buckyB * buckyA⁻¹ * buckyB := by apply Subtype.ext; decide
        rw [mul_assoc u, mul_assoc u, this]; group
      have hadj1 : buckyballGraphA5.Adj (u * buckyA * buckyB) (u * buckyA * buckyB * buckyA) :=
        (buckyballGraphA5_adj_iff _ _).mpr (Or.inl rfl)
      have hadj2 : buckyballGraphA5.Adj (u * buckyB * buckyA⁻¹) (u * buckyA * buckyB * buckyA) := by
        rw [hcomm]; exact (buckyballGraphA5_adj_iff _ _).mpr (Or.inr (Or.inr rfl))
      have hη1 : buckyballGraphA5.Adj (u * buckyA * buckyB)
          (η.symm (u * buckyA * buckyB * buckyA)) := by
        have huab : η (u * buckyA * buckyB) = u * buckyA * buckyB := by
          rw [aut_buckyA5_mul_buckyB, hua]
        have := η.symm.map_rel_iff.mpr hadj1; rwa [(η.symm_apply_eq).mpr huab.symm] at this
      have hη2 : buckyballGraphA5.Adj (u * buckyB * buckyA)
          (η.symm (u * buckyA * buckyB * buckyA)) := by
        have := η.symm.map_rel_iff.mpr hadj2; rwa [(η.symm_apply_eq).mpr h.symm] at this
      have htr1 := (buckySymmA5Hom (u⁻¹, 1)).map_rel_iff.mpr hη1
      have htr2 := (buckySymmA5Hom (u⁻¹, 1)).map_rel_iff.mpr hη2
      simp only [buckySymmA5Hom_apply, ↓reduceIte, ← mul_assoc, inv_mul_cancel, one_mul]
        at htr1 htr2
      exact not_common_nbr_ab_ba ⟨_, htr1, htr2⟩
    · exfalso
      have heq : η (u * buckyB * buckyA) = η u := by
        rw [h, hu, mul_assoc, buckyB_mul_self, mul_one]
      have := congrArg (u⁻¹ * ·) (η.injective heq)
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel] at this
      exact absurd (congrArg Subtype.val this) (by decide)
  have hstepAinv : ∀ u ∈ S, u * buckyA⁻¹ ∈ S := fun u hu ↦ by
    have : buckyA⁻¹ = buckyA * buckyA * buckyA * buckyA := by apply Subtype.ext; decide
    rw [this, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact hstepA _ (hstepA _ (hstepA _ (hstepA _ hu)))
  have hcl : ∀ g ∈ Subgroup.closure ({buckyA, buckyB} : Set (alternatingGroup (Fin 5))),
      (∀ u ∈ S, u * g ∈ S) ∧ (∀ u ∈ S, u * g⁻¹ ∈ S) := fun g hg ↦
    Subgroup.closure_induction
      (by rintro x (rfl | rfl)
          · exact ⟨hstepA, hstepAinv⟩
          · exact ⟨hstepB, fun u hu ↦ by rw [buckyB_inv]; exact hstepB u hu⟩)
      ⟨fun u hu ↦ by simpa using hu, fun u hu ↦ by simpa using hu⟩
      (fun x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦
        ⟨fun u hu ↦ by rw [← mul_assoc]; exact hy1 _ (hx1 u hu),
         fun u hu ↦ by rw [_root_.mul_inv_rev, ← mul_assoc]; exact hx2 _ (hy2 u hu)⟩)
      (fun x _ ⟨hx1, hx2⟩ ↦ ⟨hx2, fun u hu ↦ by rw [inv_inv]; exact hx1 u hu⟩) hg
  apply RelIso.ext; intro x
  have hxmem : x ∈ Subgroup.closure ({buckyA, buckyB} : Set (alternatingGroup (Fin 5))) := by
    rw [closure_buckyA_buckyB_eq_top]; trivial
  simpa using ((hcl x hxmem).1 1 ⟨h1, by simpa using ha⟩).1
private theorem buckySymmA5Hom_surjective : Function.Surjective buckySymmA5Hom := by
  intro φ; let g := φ 1; let ψ := buckySymmA5Hom (g⁻¹, 1) * φ
  have hψ1 : ψ 1 = 1 := by
    change buckySymmA5Hom (g⁻¹, 1) (φ 1) = 1; simp [buckySymmA5Hom_apply, g]
  have hψa0 := ψ.map_rel_iff.mpr ((buckyballGraphA5_adj_iff 1 buckyA).mpr (Or.inl (by simp)))
  rw [hψ1] at hψa0
  rcases (buckyballGraphA5_adj_iff 1 (ψ buckyA)).mp hψa0 with h | h | h
  · refine ⟨(g, 1), ?_⟩
    have hψ : ψ = 1 := aut_buckyA5_eq_one_of_fix_one_a ψ hψ1 (by simpa using h)
    calc buckySymmA5Hom (g, 1) = buckySymmA5Hom (g, 1) * ψ := by rw [hψ, mul_one]
      _ = (buckySymmA5Hom (g, 1) * buckySymmA5Hom (g⁻¹, 1)) * φ := by simp [ψ, mul_assoc]
      _ = φ := by
            rw [← map_mul, show (g, (1 : ℤˣ)) * (g⁻¹, 1) = 1 by ext <;> simp, map_one, one_mul]
  · refine ⟨(g * buckyH, -1), ?_⟩
    let η := buckySymmA5Hom (buckyH, -1) * ψ
    have hη1 : η 1 = 1 := by
      change buckySymmA5Hom (buckyH, -1) (ψ 1) = 1
      simp [buckySymmA5Hom_apply, hψ1, buckyH_mul_self]
    have hηa : η buckyA = buckyA := by
      change buckySymmA5Hom (buckyH, -1) (ψ buckyA) = buckyA
      have h' : ψ buckyA = buckyA⁻¹ := by simpa using h
      rw [buckySymmA5Hom_apply, ite_eq_right_iff.mpr (fun he ↦ absurd he (by decide)), h',
        buckyH_conj_A_inv]
    have hη : η = 1 := aut_buckyA5_eq_one_of_fix_one_a η hη1 hηa
    calc buckySymmA5Hom (g * buckyH, -1) = buckySymmA5Hom (g * buckyH, -1) * η := by
            rw [hη, mul_one]
      _ = (buckySymmA5Hom (g * buckyH, -1) * buckySymmA5Hom (buckyH, -1) *
            buckySymmA5Hom (g⁻¹, 1)) * φ := by simp [η, ψ, mul_assoc]
      _ = φ := by
            rw [← map_mul, ← map_mul,
              show (g * buckyH, (-1 : ℤˣ)) * (buckyH, -1) * (g⁻¹, 1) = 1 by
                ext <;> simp [mul_assoc, buckyH_mul_self], map_one, one_mul]
  · exfalso
    have hψa : ψ buckyA = buckyB := by simpa using h
    have hb : ψ buckyB = buckyB := by simpa [hψ1] using aut_buckyA5_mul_buckyB ψ 1
    exact absurd (congrArg Subtype.val (ψ.injective (hψa.trans hb.symm))) (by decide)

/-! #### Orbits of $D_{3d}$, `Fin 60` indexing, and the 60-vertex Buckyball graph -/

/-- Orbit index in `Fin 6` of $\{u, v\} \subseteq \mathrm{Fin}\ 5$ under $h = (1\,4)(2\,3)$. -/
def buckyOrbitOfPair (u v : Fin 5) : Fin 6 :=
  if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) then 0
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 1
  else if (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) then 2
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then 3
  else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 4
  else 5

/-- Orbit index in `Fin 6` of $x \in A_5$ under $D_{3d}$, via $\{x^{-1}(2), x^{-1}(4)\}$. -/
def buckyOrbitA5 (x : alternatingGroup (Fin 5)) : Fin 6 := buckyOrbitOfPair (x⁻¹.1 2) (x⁻¹.1 4)
theorem buckyOrbitA5_def (x : alternatingGroup (Fin 5)) :
    buckyOrbitA5 x = buckyOrbitOfPair (x⁻¹.1 2) (x⁻¹.1 4) := by rfl
private theorem buckyOrbitOfPair_symm (u v : Fin 5) :
    buckyOrbitOfPair u v = buckyOrbitOfPair v u := by revert u v; decide
private theorem buckyOrbitOfPair_buckyH (u v : Fin 5) :
    buckyOrbitOfPair (buckyH.1 u) (buckyH.1 v) = buckyOrbitOfPair u v := by revert u v; decide
private theorem buckyOrbitOfPair_eq_iff (u₁ v₁ u₂ v₂ : Fin 5) (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    buckyOrbitOfPair u₁ v₁ = buckyOrbitOfPair u₂ v₂ ↔
      ((u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) ∨
      ((buckyH.1 u₁ = u₂ ∧ buckyH.1 v₁ = v₂) ∨ (buckyH.1 u₁ = v₂ ∧ buckyH.1 v₁ = u₂)) := by
  revert u₁ v₁ u₂ v₂ h₁ h₂; decide
private theorem buckyOrbitOfPair_nbr_count (u v : Fin 5) (huv : u ≠ v) (j : Fin 6) :
    (if buckyOrbitOfPair (buckyA⁻¹.1 u) (buckyA⁻¹.1 v) = j then (1 : ℤ) else 0) +
    (if buckyOrbitOfPair (buckyA.1 u) (buckyA.1 v) = j then 1 else 0) +
    (if buckyOrbitOfPair (buckyB.1 u) (buckyB.1 v) = j then 1 else 0) =
      buckyQuotientMatrixInt (buckyOrbitOfPair u v) j := by revert u v huv j; decide

/-- Explicit representatives in $A_5$ for each of the six $D_{3d}$-orbits. -/
def buckyOrbitRep (k : Fin 6) : alternatingGroup (Fin 5) :=
  match k with
  | 0 => 1
  | 1 => ⟨Equiv.swap 0 4 * Equiv.swap 1 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  | 2 => ⟨Equiv.swap 1 2 * Equiv.swap 0 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  | 3 => ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  | 4 => ⟨Equiv.swap 3 4 * Equiv.swap 0 1, by simp [Equiv.Perm.mem_alternatingGroup]⟩
  | 5 => ⟨Equiv.swap 1 4 * Equiv.swap 0 3, by simp [Equiv.Perm.mem_alternatingGroup]⟩
@[simp] theorem buckyOrbitA5_buckyOrbitRep (k : Fin 6) : buckyOrbitA5 (buckyOrbitRep k) = k := by
  fin_cases k <;> decide
private theorem buckyOrbitRep_injective : Function.Injective buckyOrbitRep := fun _ _ h ↦ by
  simpa using congrArg buckyOrbitA5 h
private def buckyRepSet : Finset (alternatingGroup (Fin 5)) := Finset.univ.image buckyOrbitRep
private theorem buckyCompl_card :
    Fintype.card {x : alternatingGroup (Fin 5) // x ∉ buckyRepSet} = 54 := by
  rw [Fintype.card_subtype_compl, card_A5, Fintype.card_coe, buckyRepSet,
    Finset.card_image_of_injective _ buckyOrbitRep_injective]; simp

/-- Equivalence `Fin 60 ≃ alternatingGroup (Fin 5)` placing the six orbit reps at $0,\dots,5$. -/
noncomputable def buckyEquiv : Fin 60 ≃ alternatingGroup (Fin 5) :=
  let eRep : Fin 6 ≃ {x : alternatingGroup (Fin 5) // x ∈ buckyRepSet} :=
    Equiv.ofBijective
      (fun k ↦ ⟨buckyOrbitRep k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      ⟨fun _ _ h ↦ buckyOrbitRep_injective (congrArg Subtype.val h),
        fun ⟨_, hx⟩ ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨k, rfl⟩⟩
  (finSumFinEquiv (m := 6) (n := 54)).symm.trans
    ((Equiv.sumCongr eRep (Fintype.equivFinOfCardEq buckyCompl_card).symm).trans
      (Equiv.sumCompl (· ∈ buckyRepSet)))
@[simp] theorem buckyEquiv_castAdd (k : Fin 6) :
    buckyEquiv (Fin.castAdd 54 k) = buckyOrbitRep k := by
  change (Equiv.sumCompl (· ∈ buckyRepSet))
    (Equiv.sumCongr _ _ ((finSumFinEquiv (m := 6) (n := 54)).symm (Fin.castAdd 54 k))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]; rfl

/-- The 60-vertex Buckyball graph $G$ on `Fin 60`. -/
noncomputable def buckyballGraph : SimpleGraph (Fin 60) := buckyballGraphA5.comap buckyEquiv
theorem buckyballGraph_def : buckyballGraph = buckyballGraphA5.comap buckyEquiv := by rfl
@[simp] theorem buckyballGraph_adj_iff (u v : Fin 60) :
    buckyballGraph.Adj u v ↔ buckyballGraphA5.Adj (buckyEquiv u) (buckyEquiv v) := Iff.rfl
noncomputable instance instDecidableRelBuckyballGraphAdj : DecidableRel buckyballGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (buckyballGraphA5.Adj (buckyEquiv u) (buckyEquiv v)))

/-- Graph isomorphism between `buckyballGraph` and `buckyballGraphA5`. -/
noncomputable def buckyballGraphIso : buckyballGraph ≃g buckyballGraphA5 where
  toEquiv := buckyEquiv; map_rel_iff' := Iff.rfl
@[simp] theorem buckyballGraphIso_apply (i : Fin 60) : buckyballGraphIso i = buckyEquiv i := by rfl

/-- The 60-vertex Buckyball graph $G$ is 3-regular. -/
theorem buckyballGraph_isRegularOfDegree_three : buckyballGraph.IsRegularOfDegree 3 := by
  intro v; rw [SimpleGraph.degree]
  have hcard : (buckyballGraph.neighborFinset v).card =
      (buckyballGraphA5.neighborFinset (buckyEquiv v)).card := by
    refine Finset.card_nbij buckyEquiv
      (fun _ hu ↦ by simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢; exact hu)
      (fun _ _ _ _ h ↦ buckyEquiv.injective h)
      (fun y hy ↦ ⟨buckyEquiv.symm y, ?_, buckyEquiv.apply_symm_apply y⟩)
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
    simpa [buckyballGraph_adj_iff] using hy
  rw [hcard, buckyballGraphA5_card_neighborFinset]

/-- The group homomorphism $I_h \cong A_5 \times \mathbb{Z}_2 \to \mathrm{Aut}(G)$. -/
noncomputable def buckySymmHom :
    (alternatingGroup (Fin 5) × ℤˣ) →* (buckyballGraph ≃g buckyballGraph) where
  toFun p := (buckyballGraphIso.trans (buckySymmA5Hom p)).trans buckyballGraphIso.symm
  map_one' := by apply RelIso.ext; intro i; simp [buckyballGraphIso]
  map_mul' p q := by apply RelIso.ext; intro i; simp [buckyballGraphIso]
theorem buckySymmHom_apply (g : alternatingGroup (Fin 5)) (ε : ℤˣ) (i : Fin 60) :
    buckySymmHom (g, ε) i =
      buckyEquiv.symm (if ε = 1 then g * buckyEquiv i else g * buckyEquiv i * buckyH) := by rfl
private theorem buckySymmHom_apply_eq (p : alternatingGroup (Fin 5) × ℤˣ) (i : Fin 60) :
    buckySymmHom p i = buckyEquiv.symm (buckySymmA5Hom p (buckyEquiv i)) := by rfl

/-- `buckySymmHom` is injective. -/
theorem buckySymmHom_injective : Function.Injective buckySymmHom := by
  intro p q h; apply buckySymmA5Hom_injective; apply RelIso.ext; intro x
  simpa [buckySymmHom_apply_eq] using
    congrArg (fun φ : buckyballGraph ≃g buckyballGraph ↦ buckyEquiv (φ (buckyEquiv.symm x))) h

/-- `buckySymmHom` is surjective. -/
theorem buckySymmHom_surjective : Function.Surjective buckySymmHom := by
  intro φ
  obtain ⟨p, hp⟩ :=
    buckySymmA5Hom_surjective ((buckyballGraphIso.symm.trans φ).trans buckyballGraphIso)
  refine ⟨p, RelIso.ext fun i ↦ ?_⟩
  have hi := congrArg (fun ψ : buckyballGraphA5 ≃g buckyballGraphA5 ↦ ψ (buckyEquiv i)) hp
  change buckySymmA5Hom p (buckyEquiv i) = buckyEquiv (φ (buckyEquiv.symm (buckyEquiv i))) at hi
  rw [Equiv.symm_apply_apply] at hi; rw [buckySymmHom_apply_eq, hi, Equiv.symm_apply_apply]

/-- Group isomorphism $I_h \cong A_5 \times \mathbb{Z}_2 \cong \mathrm{Aut}(G)$ (`poly.tex:808`). -/
noncomputable def buckySymmMulEquiv :
    (alternatingGroup (Fin 5) × ℤˣ) ≃* (buckyballGraph ≃g buckyballGraph) :=
  MulEquiv.ofBijective buckySymmHom ⟨buckySymmHom_injective, buckySymmHom_surjective⟩
@[simp] theorem buckySymmMulEquiv_apply (p : alternatingGroup (Fin 5) × ℤˣ) :
    buckySymmMulEquiv p = buckySymmHom p := by rfl

/-- $|\mathrm{Aut}(G)| = 120$ (`poly.tex:805-808`). -/
theorem card_aut_buckyballGraph : Nat.card (buckyballGraph ≃g buckyballGraph) = 120 := by
  rw [← Nat.card_congr buckySymmMulEquiv.toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, card_A5, Nat.card_eq_fintype_card]; decide

/-- $|\Gamma| = |\mathrm{Aut}(G) \times \mathbb{Z}^*| = 240$ (`poly.tex:808-809`). -/
theorem card_signedAut_buckyballGraph : Nat.card (SignedAut buckyballGraph) = 240 := by
  change Nat.card ((buckyballGraph ≃g buckyballGraph) × ℤˣ) = 240
  rw [Nat.card_prod, card_aut_buckyballGraph, Nat.card_eq_fintype_card]; decide

/-! #### Subgroup $D_{3d} \cong D_3 \times \mathbb{Z}_2$, subspace $W$, and $D_c^+ M D_c = M_c$ -/

/-- The 6-element dihedral subgroup $D_3 \le A_5$ stabilizing $\{2, 4\} \subset \mathrm{Fin}\ 5$. -/
def buckyD3 : Subgroup (alternatingGroup (Fin 5)) where
  carrier := {g | (g.1 2 = 2 ∨ g.1 2 = 4) ∧ (g.1 4 = 2 ∨ g.1 4 = 4)}
  one_mem' := by simp
  mul_mem' := by
    rintro g₁ g₂ ⟨h12, h14⟩ ⟨h22, h24⟩
    exact ⟨by rcases h22 with h | h <;> simp [h, h12, h14],
      by rcases h24 with h | h <;> simp [h, h12, h14]⟩
  inv_mem' := by
    rintro g ⟨h2, h4⟩
    have hne : g.1 2 ≠ g.1 4 := fun h ↦ by have := g.1.injective h; revert this; decide
    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
    · exact absurd (h2.trans h4.symm) hne
    · exact ⟨Or.inl ((g.1.symm_apply_eq).mpr h2.symm), Or.inr ((g.1.symm_apply_eq).mpr h4.symm)⟩
    · exact ⟨Or.inr ((g.1.symm_apply_eq).mpr h4.symm), Or.inl ((g.1.symm_apply_eq).mpr h2.symm)⟩
    · exact absurd (h2.trans h4.symm) hne
@[simp] theorem mem_buckyD3_iff (g : alternatingGroup (Fin 5)) :
    g ∈ buckyD3 ↔ (g.1 2 = 2 ∨ g.1 2 = 4) ∧ (g.1 4 = 2 ∨ g.1 4 = 4) := Iff.rfl
private theorem buckyD3_inv_pair_iff (g : alternatingGroup (Fin 5)) :
    g ∈ buckyD3 ↔ (g⁻¹.1 2 = 2 ∧ g⁻¹.1 4 = 4) ∨ (g⁻¹.1 2 = 4 ∧ g⁻¹.1 4 = 2) := by
  refine ⟨fun hg ↦ ?_, fun h ↦ ?_⟩
  · have hinv := (mem_buckyD3_iff _).mp (buckyD3.inv_mem hg)
    have hne : g⁻¹.1 2 ≠ g⁻¹.1 4 := fun h ↦ by have := g⁻¹.1.injective h; revert this; decide
    rcases hinv.1 with h2 | h2 <;> rcases hinv.2 with h4 | h4
    · exact absurd (h2.trans h4.symm) hne
    · exact Or.inl ⟨h2, h4⟩
    · exact Or.inr ⟨h2, h4⟩
    · exact absurd (h2.trans h4.symm) hne
  · rcases h with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · simpa using buckyD3.inv_mem (show g⁻¹ ∈ buckyD3 from ⟨Or.inl h2, Or.inr h4⟩)
    · simpa using buckyD3.inv_mem (show g⁻¹ ∈ buckyD3 from ⟨Or.inr h2, Or.inl h4⟩)

/-- The dihedral subgroup $D_3 \le A_5$ has order 6. -/
theorem card_buckyD3 : Nat.card buckyD3 = 6 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq : (Finset.univ.filter (fun g : alternatingGroup (Fin 5) ↦ g ∈ buckyD3)).card =
      (Finset.univ.filter (fun p : Equiv.Perm (Fin 5) ↦
        Equiv.Perm.sign p = 1 ∧ (p 2 = 2 ∨ p 2 = 4) ∧ (p 4 = 2 ∨ p 4 = 4))).card := by
    refine Finset.card_nbij Subtype.val (fun g hg ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_buckyD3_iff] at hg ⊢
      exact ⟨Equiv.Perm.mem_alternatingGroup.mp g.2, hg⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, Equiv.Perm.mem_alternatingGroup.mpr hp.1⟩,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩), rfl⟩
  rw [heq]; decide

/-- The 12-element subgroup $D_{3d} \cong D_3 \times \mathbb{Z}_2 \le \Gamma$ (`fig:w1012`). -/
noncomputable def buckyD3dSubgroup : Subgroup (SignedAut buckyballGraph) :=
  (buckyD3.prod (⊤ : Subgroup ℤˣ)).map
    ((MonoidHom.inl (buckyballGraph ≃g buckyballGraph) ℤˣ).comp buckySymmHom)
@[simp] theorem mem_buckyD3dSubgroup_iff (s : SignedAut buckyballGraph) :
    s ∈ buckyD3dSubgroup ↔ ∃ g ∈ buckyD3, ∃ ε : ℤˣ, s = (buckySymmHom (g, ε), 1) := by
  simp only [buckyD3dSubgroup, Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_top, and_true,
    MonoidHom.comp_apply, MonoidHom.inl_apply, Prod.exists]
  exact ⟨fun ⟨g, ε, hg, h⟩ ↦ ⟨g, hg, ε, h.symm⟩, fun ⟨g, hg, ε, h⟩ ↦ ⟨g, ε, hg, h.symm⟩⟩

private def buckyD3Rot : buckyD3 :=
  ⟨⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 3,
    by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by rw [mem_buckyD3_iff]; decide⟩
private def buckyD3Refl : buckyD3 :=
  ⟨⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 4,
    by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, by rw [mem_buckyD3_iff]; decide⟩
private def dihedral3ToBuckyD3Hom : DihedralGroup 3 →* buckyD3 where
  toFun
    | DihedralGroup.r i => buckyD3Rot ^ i.val
    | DihedralGroup.sr i => buckyD3Refl * buckyD3Rot ^ i.val
  map_one' := rfl
  map_mul' x y := by
    apply Subtype.ext; apply Subtype.ext
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide
private theorem dihedral3ToBuckyD3Hom_bijective :
    Function.Bijective dihedral3ToBuckyD3Hom := by
  classical
  have hinj : Function.Injective dihedral3ToBuckyD3Hom := by
    intro x y h
    have hv : (dihedral3ToBuckyD3Hom x).1.1 = (dihedral3ToBuckyD3Hom y).1.1 :=
      congrArg (fun z : buckyD3 ↦ z.1.1) h
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      first | rfl | (exfalso; revert hv; decide)
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, card_buckyD3]⟩

/-- Group isomorphism `buckyD3 ≃* DihedralGroup 3` (`fig:w1012`, `poly.tex:726-727`). -/
noncomputable def buckyD3MulEquiv : buckyD3 ≃* DihedralGroup 3 :=
  (MulEquiv.ofBijective dihedral3ToBuckyD3Hom dihedral3ToBuckyD3Hom_bijective).symm

/-- Group isomorphism `buckyD3dSubgroup ≃* DihedralGroup 3 × ℤˣ`, realizing
$D_{3d} \cong D_3 \times \mathbb{Z}_2$ (`fig:w1012`, `poly.tex:726-727`). -/
noncomputable def buckyD3dMulEquiv : buckyD3dSubgroup ≃* DihedralGroup 3 × ℤˣ :=
  let prodHom : buckyD3 × ℤˣ →* buckyD3dSubgroup :=
    { toFun := fun p ↦ ⟨(buckySymmHom (p.1.1, p.2), 1),
        (mem_buckyD3dSubgroup_iff _).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩
      map_one' := Subtype.ext (Prod.ext (map_one buckySymmHom) rfl)
      map_mul' := fun p q ↦ Subtype.ext (Prod.ext
        (map_mul buckySymmHom (p.1.1, p.2) (q.1.1, q.2)) (by simp)) }
  let prodBij : Function.Bijective prodHom :=
    ⟨fun ⟨⟨g₁, _⟩, ε₁⟩ ⟨⟨g₂, _⟩, ε₂⟩ h ↦ by
      have hp : (g₁, ε₁) = (g₂, ε₂) := buckySymmHom_injective (congrArg (fun x ↦ x.1.1) h)
      exact Prod.ext (Subtype.ext (Prod.mk.inj hp).1) (Prod.mk.inj hp).2,
    fun ⟨s, hs⟩ ↦ by
      obtain ⟨g, hg, ε, rfl⟩ := (mem_buckyD3dSubgroup_iff s).mp hs; exact ⟨(⟨g, hg⟩, ε), rfl⟩⟩
  (MulEquiv.ofBijective prodHom prodBij).symm.trans
    (buckyD3MulEquiv.prodCongr (MulEquiv.refl ℤˣ))

/-- The subgroup $D_{3d}$ has order 12. -/
theorem card_buckyD3dSubgroup : Nat.card buckyD3dSubgroup = 12 := by
  rw [Nat.card_congr buckyD3dMulEquiv.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    DihedralGroup.card, Nat.card_eq_fintype_card]; decide

/-- The 6-color synchrony coloring vector $c \in \mathbb{Z}^{60}$ of $W$ (`fig:w1012`). -/
noncomputable def buckyWCol : Fin 60 → ℤ := fun i ↦ ((buckyOrbitA5 (buckyEquiv i)).val : ℤ) + 1
theorem buckyWCol_def : buckyWCol = fun i ↦ ((buckyOrbitA5 (buckyEquiv i)).val : ℤ) + 1 := by rfl
@[simp] theorem buckyWCol_apply (i : Fin 60) :
    buckyWCol i = ((buckyOrbitA5 (buckyEquiv i)).val : ℤ) + 1 := by rfl
theorem buckyWCol_castAdd (k : Fin 6) : buckyWCol (Fin.castAdd 54 k) = (k.val : ℤ) + 1 := by
  simp [buckyWCol_apply]

/-- `buckyWCol` is a synchrony coloring vector on `Fin 60`. -/
theorem isSynchronyColoringVec_buckyWCol : IsSynchronyColoringVec buckyWCol := by
  rw [isSynchronyColoringVec_iff]
  refine ⟨fun i hi ↦ by
    rw [show i = Fin.castAdd 54 (0 : Fin 6) from Fin.ext hi, buckyWCol_castAdd]; rfl,
    fun i hi ↦ ⟨by rw [buckyWCol_apply]; omega, ?_⟩⟩
  by_cases h6 : i.val < 6
  · have hle := le_prefixMax (c := buckyWCol) hi
      (show (Fin.castAdd 54 ⟨i.val - 1, by omega⟩ : Fin 60) < i by change i.val - 1 < i.val; omega)
    have hi_eq : buckyWCol i = (i.val : ℤ) + 1 := by
      have h := buckyWCol_castAdd ⟨i.val, h6⟩
      rwa [show Fin.castAdd 54 (⟨i.val, h6⟩ : Fin 6) = i from Fin.ext rfl] at h
    rw [buckyWCol_castAdd] at hle; dsimp only at hle; omega
  · have hle := le_prefixMax (c := buckyWCol) hi
      (show (Fin.castAdd 54 (5 : Fin 6) : Fin 60) < i by change 5 < i.val; omega)
    rw [buckyWCol_castAdd] at hle; rw [buckyWCol_apply]
    have := (buckyOrbitA5 (buckyEquiv i)).isLt; omega

/-- `buckyWCol` is a coloring vector on `Fin 60`. -/
theorem isColoringVec_buckyWCol : IsColoringVec buckyWCol :=
  ((isSynchronyColoringVec_iff_isColoringVec_and_isSynchrony buckyWCol).mp
    isSynchronyColoringVec_buckyWCol).1

/-- The subspace $W = \Delta_{\mathcal{P}_c}$ has dimension $6$. -/
theorem colorDim_buckyWCol : colorDim buckyWCol = 6 := by
  have hset : colorSet buckyWCol = Finset.Icc 1 6 := by
    ext k; simp only [mem_colorSet_iff, Finset.mem_Icc]
    refine ⟨fun ⟨_, i, hi⟩ ↦ by
        rw [buckyWCol_apply] at hi
        have := (buckyOrbitA5 (buckyEquiv i)).isLt; rw [abs_of_nonneg (by omega)] at hi; omega,
      fun ⟨hk1, hk6⟩ ↦ ⟨by omega, Fin.castAdd 54 ⟨(k - 1).toNat, by omega⟩, by
        rw [buckyWCol_castAdd]; dsimp only; rw [abs_of_nonneg (by omega)]; omega⟩⟩
  rw [colorDim_def, hset, Int.card_Icc]; decide
private theorem buckyOrbitA5_buckySymmA5Hom (g : alternatingGroup (Fin 5)) (ε : ℤˣ)
    (x : alternatingGroup (Fin 5)) :
    buckyOrbitA5 (buckySymmA5Hom (g, ε) x) =
      buckyOrbitOfPair (x⁻¹.1 (g⁻¹.1 2)) (x⁻¹.1 (g⁻¹.1 4)) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp [buckySymmA5Hom_apply, buckyOrbitA5_def, _root_.mul_inv_rev]
  · simp only [buckySymmA5Hom_apply, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, buckyOrbitA5_def]
    have h2 : (g * x * buckyH)⁻¹.1 2 = buckyH.1 (x⁻¹.1 (g⁻¹.1 2)) := by
      simp [_root_.mul_inv_rev, buckyH_inv, mul_assoc]
    have h4 : (g * x * buckyH)⁻¹.1 4 = buckyH.1 (x⁻¹.1 (g⁻¹.1 4)) := by
      simp [_root_.mul_inv_rev, buckyH_inv, mul_assoc]
    rw [h2, h4, buckyOrbitOfPair_buckyH]
private theorem buckyOrbitA5_buckySymmA5Hom_of_mem_D3 {g : alternatingGroup (Fin 5)}
    (hg : g ∈ buckyD3) (ε : ℤˣ) (x : alternatingGroup (Fin 5)) :
    buckyOrbitA5 (buckySymmA5Hom (g, ε) x) = buckyOrbitA5 x := by
  rw [buckyOrbitA5_buckySymmA5Hom, buckyOrbitA5_def]
  rcases (buckyD3_inv_pair_iff g).mp hg with ⟨hg2, hg4⟩ | ⟨hg2, hg4⟩
  · rw [hg2, hg4]
  · rw [hg2, hg4, buckyOrbitOfPair_symm]
private theorem exists_D3d_map_of_buckyOrbitA5_eq {x y : alternatingGroup (Fin 5)}
    (h : buckyOrbitA5 x = buckyOrbitA5 y) :
    ∃ g ∈ buckyD3, ∃ ε : ℤˣ, buckySymmA5Hom (g, ε) x = y := by
  rw [buckyOrbitA5_def, buckyOrbitA5_def] at h
  have hxne : x⁻¹.1 2 ≠ x⁻¹.1 4 := fun e ↦ by have := x⁻¹.1.injective e; revert this; decide
  have hyne : y⁻¹.1 2 ≠ y⁻¹.1 4 := fun e ↦ by have := y⁻¹.1.injective e; revert this; decide
  rw [buckyOrbitOfPair_eq_iff _ _ _ _ hxne hyne] at h
  have hyinv : ∀ a : Fin 5, y.1 (y⁻¹.1 a) = a := fun a ↦ by simp
  have mkPos : ∀ {a b : Fin 5}, a = 2 ∨ a = 4 → b = 2 ∨ b = 4 →
      x⁻¹.1 2 = y⁻¹.1 a → x⁻¹.1 4 = y⁻¹.1 b →
      ∃ g ∈ buckyD3, ∃ ε : ℤˣ, buckySymmA5Hom (g, ε) x = y := fun ha hb h2 h4 ↦
    ⟨y * x⁻¹, ⟨by change y.1 (x⁻¹.1 2) = 2 ∨ y.1 (x⁻¹.1 2) = 4; rw [h2, hyinv]; exact ha,
               by change y.1 (x⁻¹.1 4) = 2 ∨ y.1 (x⁻¹.1 4) = 4; rw [h4, hyinv]; exact hb⟩,
      1, by simp [buckySymmA5Hom_apply]⟩
  have mkNeg : ∀ {a b : Fin 5}, a = 2 ∨ a = 4 → b = 2 ∨ b = 4 →
      buckyH.1 (x⁻¹.1 2) = y⁻¹.1 a → buckyH.1 (x⁻¹.1 4) = y⁻¹.1 b →
      ∃ g ∈ buckyD3, ∃ ε : ℤˣ, buckySymmA5Hom (g, ε) x = y := fun ha hb h2 h4 ↦
    ⟨y * buckyH * x⁻¹,
      ⟨by change y.1 (buckyH.1 (x⁻¹.1 2)) = 2 ∨ y.1 (buckyH.1 (x⁻¹.1 2)) = 4
          rw [h2, hyinv]; exact ha,
       by change y.1 (buckyH.1 (x⁻¹.1 4)) = 2 ∨ y.1 (buckyH.1 (x⁻¹.1 4)) = 4
          rw [h4, hyinv]; exact hb⟩,
      -1, by simp only [buckySymmA5Hom_apply, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
             calc y * buckyH * x⁻¹ * x * buckyH = y * (buckyH * buckyH) := by group
               _ = y := by rw [buckyH_mul_self, mul_one]⟩
  rcases h with (⟨h2, h4⟩ | ⟨h2, h4⟩) | (⟨h2, h4⟩ | ⟨h2, h4⟩)
  · exact mkPos (Or.inl rfl) (Or.inr rfl) h2 h4
  · exact mkPos (Or.inr rfl) (Or.inl rfl) h2 h4
  · exact mkNeg (Or.inl rfl) (Or.inr rfl) h2 h4
  · exact mkNeg (Or.inr rfl) (Or.inl rfl) h2 h4

/-- $W = \Delta_{\mathcal{P}_c}$ equals $\mathrm{Fix}(D_{3d})$ (`fig:w1012`, `poly.tex:726-727`). -/
theorem colorPolydiagonalSubspace_buckyWCol_eq_fixSubspace :
    colorPolydiagonalSubspace buckyWCol =
      fixSubspace buckyballGraph (buckyD3dSubgroup : Set (SignedAut buckyballGraph)) := by
  ext x; rw [mem_colorPolydiagonalSubspace_iff, mem_fixSubspace_iff]
  refine ⟨fun ⟨hx1, _⟩ s hs ↦ ?_, fun hx ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ by
    simp only [buckyWCol_apply] at hij; omega⟩⟩
  · obtain ⟨g, hg, ε, rfl⟩ := (mem_buckyD3dSubgroup_iff s).mp hs
    ext i; simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul]
    exact hx1 _ _ (by simp only [buckyWCol_apply, buckySymmHom_apply_eq, Equiv.apply_symm_apply,
      buckyOrbitA5_buckySymmA5Hom_of_mem_D3 hg ε])
  · have horb : buckyOrbitA5 (buckyEquiv i) = buckyOrbitA5 (buckyEquiv j) := by
      simp only [buckyWCol_apply] at hij; exact Fin.ext (by omega)
    obtain ⟨g, hg, ε, hmap⟩ := exists_D3d_map_of_buckyOrbitA5_eq horb
    have hfix := congrFun (hx (buckySymmHom (g, ε), 1)
      ((mem_buckyD3dSubgroup_iff _).mpr ⟨g, hg, ε, rfl⟩)) i
    simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul, buckySymmHom_apply_eq,
      hmap, Equiv.symm_apply_apply] at hfix
    exact hfix.symm

/-- $W$ is invariant under the adjacency matrix $M$ of the Buckyball graph. -/
theorem isMatrixInvariant_buckyWCol :
    IsMatrixInvariant (buckyballGraph.adjMatrix ℝ) (colorPolydiagonalSubspace buckyWCol) := by
  rw [colorPolydiagonalSubspace_buckyWCol_eq_fixSubspace]
  exact isMatrixInvariant_adjMatrix_fixSubspace buckyballGraph _
private theorem sum_neighborFinset_buckyOrbit_eq (i : Fin 60) (j : Fin 6) :
    (∑ k ∈ buckyballGraph.neighborFinset i,
        if buckyOrbitA5 (buckyEquiv k) = j then (1 : ℝ) else 0) =
      buckyQuotientMatrix (buckyOrbitA5 (buckyEquiv i)) j := by
  have hbij : (∑ k ∈ buckyballGraph.neighborFinset i,
        if buckyOrbitA5 (buckyEquiv k) = j then (1 : ℝ) else 0) =
      ∑ y ∈ buckyballGraphA5.neighborFinset (buckyEquiv i),
        if buckyOrbitA5 y = j then (1 : ℝ) else 0 := by
    refine Finset.sum_nbij buckyEquiv
      (fun _ hk ↦ by simp only [SimpleGraph.mem_neighborFinset] at hk ⊢; exact hk)
      (fun _ _ _ _ h ↦ buckyEquiv.injective h)
      (fun y hy ↦ ⟨buckyEquiv.symm y, ?_, buckyEquiv.apply_symm_apply y⟩) (fun _ _ ↦ rfl)
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢
    simpa [buckyballGraph_adj_iff] using hy
  rw [hbij, buckyballGraphA5_neighborFinset]; set x := buckyEquiv i
  obtain ⟨h1, h2, h3⟩ := bucky_gens_ne x
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]), Finset.sum_singleton]
  have hxne : x⁻¹.1 2 ≠ x⁻¹.1 4 := fun h ↦ by have := x⁻¹.1.injective h; revert this; decide
  have ha1 : buckyOrbitA5 (x * buckyA) =
      buckyOrbitOfPair (buckyA⁻¹.1 (x⁻¹.1 2)) (buckyA⁻¹.1 (x⁻¹.1 4)) := by
    simp [buckyOrbitA5_def, _root_.mul_inv_rev]
  have ha2 : buckyOrbitA5 (x * buckyA⁻¹) =
      buckyOrbitOfPair (buckyA.1 (x⁻¹.1 2)) (buckyA.1 (x⁻¹.1 4)) := by
    simp [buckyOrbitA5_def, _root_.mul_inv_rev]
  have hb : buckyOrbitA5 (x * buckyB) =
      buckyOrbitOfPair (buckyB.1 (x⁻¹.1 2)) (buckyB.1 (x⁻¹.1 4)) := by
    simp [buckyOrbitA5_def, _root_.mul_inv_rev, buckyB_inv]
  rw [ha1, ha2, hb, buckyQuotientMatrix_apply, buckyOrbitA5_def,
    ← buckyOrbitOfPair_nbr_count _ _ hxne j]
  simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_assoc]

/-- Exact quotient matrix identity $M D_c = D_c M_c$ (reindexed along `colorDim buckyWCol = 6`). -/
theorem adjMatrix_mul_basisMatrix_buckyWCol :
    buckyballGraph.adjMatrix ℝ * basisMatrix buckyWCol =
      basisMatrix buckyWCol *
        buckyQuotientMatrix.reindex (finCongr colorDim_buckyWCol.symm)
          (finCongr colorDim_buckyWCol.symm) := by
  ext i j; let j6 : Fin 6 := j.cast colorDim_buckyWCol
  have hL : (buckyballGraph.adjMatrix ℝ * basisMatrix buckyWCol) i j =
      buckyQuotientMatrix (buckyOrbitA5 (buckyEquiv i)) j6 := by
    rw [Matrix.mul_apply, ← dotProduct, SimpleGraph.adjMatrix_dotProduct,
      ← sum_neighborFinset_buckyOrbit_eq i j6]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [basisMatrix_apply, basisVec_apply, buckyWCol_apply, signedDelta_def]
    by_cases h : buckyOrbitA5 (buckyEquiv k) = j6
    · have hval : (j.val : ℤ) + 1 = ((buckyOrbitA5 (buckyEquiv k)).val : ℤ) + 1 := by rw [h]; rfl
      simp [h, hval]
    · have h1 : (j.val : ℤ) + 1 ≠ ((buckyOrbitA5 (buckyEquiv k)).val : ℤ) + 1 :=
        fun heq ↦ h (Fin.ext (by dsimp [j6]; omega))
      simp only [h, h1, ↓reduceIte]; exact ite_eq_right_iff.mpr fun _ ↦ by omega
  rw [hL, Matrix.mul_apply]
  let k0 : Fin (colorDim buckyWCol) := (buckyOrbitA5 (buckyEquiv i)).cast colorDim_buckyWCol.symm
  rw [Finset.sum_eq_single k0]
  · have hD : basisMatrix buckyWCol i k0 = 1 := by
      simp [k0, basisMatrix_apply, basisVec_apply, buckyWCol_apply, signedDelta_def]
    rw [hD, one_mul]; simp [k0, j6, Matrix.reindex_apply]
  · intro k _ hkne
    have hD : basisMatrix buckyWCol i k = 0 := by
      simp only [basisMatrix_apply, basisVec_apply, buckyWCol_apply, signedDelta_def]
      have h1 : (k.val : ℤ) + 1 ≠ ((buckyOrbitA5 (buckyEquiv i)).val : ℤ) + 1 :=
        fun heq ↦ hkne (Fin.ext (by dsimp [k0]; omega))
      simp only [h1, ↓reduceIte]; exact ite_eq_right_iff.mpr fun _ ↦ by omega
    rw [hD, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ k0) hnot

/-- The quotient digraph adjacency matrix satisfies $D_c^+ M D_c = M_c$ (`poly.tex:830-831`),
reindexed along `colorDim buckyWCol = 6`. -/
theorem basisMatrixPinv_mul_adjMatrix_mul_basisMatrix_buckyWCol :
    (basisMatrixPinv buckyWCol * buckyballGraph.adjMatrix ℝ * basisMatrix buckyWCol).reindex
        (finCongr colorDim_buckyWCol) (finCongr colorDim_buckyWCol) =
      buckyQuotientMatrix := by
  have hmul : basisMatrixPinv buckyWCol * buckyballGraph.adjMatrix ℝ * basisMatrix buckyWCol =
      buckyQuotientMatrix.reindex (finCongr colorDim_buckyWCol.symm)
        (finCongr colorDim_buckyWCol.symm) := by
    rw [Matrix.mul_assoc, adjMatrix_mul_basisMatrix_buckyWCol, ← Matrix.mul_assoc,
      basisMatrixPinv_mul_basisMatrix isColoringVec_buckyWCol, Matrix.one_mul]
  rw [hmul]; ext i j; simp [Matrix.reindex_apply]

/-! #### Lifting the 7 quotient subspaces: 4 AIS (`fig:1012subs`) and 3 fixed-point subspaces -/

/-- Lift a quotient coloring vector $q \in \mathbb{Z}^6$ to the 60-vertex Buckyball graph. -/
noncomputable def liftBuckyQCol (q : Fin 6 → ℤ) : Fin 60 → ℤ :=
  fun i ↦ q (buckyOrbitA5 (buckyEquiv i))
theorem liftBuckyQCol_def (q : Fin 6 → ℤ) :
    liftBuckyQCol q = fun i ↦ q (buckyOrbitA5 (buckyEquiv i)) := by rfl
@[simp] theorem liftBuckyQCol_apply (q : Fin 6 → ℤ) (i : Fin 60) :
    liftBuckyQCol q i = q (buckyOrbitA5 (buckyEquiv i)) := by rfl
theorem liftBuckyQCol_castAdd (q : Fin 6 → ℤ) (k : Fin 6) :
    liftBuckyQCol q (Fin.castAdd 54 k) = q k := by simp [liftBuckyQCol_apply]

/-- Every lifted quotient polydiagonal subspace is contained in $W$. -/
theorem colorPolydiagonalSubspace_liftBuckyQCol_le_W (q : Fin 6 → ℤ) :
    colorPolydiagonalSubspace (liftBuckyQCol q) ≤ colorPolydiagonalSubspace buckyWCol := by
  intro v hv; rw [mem_colorPolydiagonalSubspace_iff] at hv ⊢
  refine ⟨fun i j hij ↦ hv.1 i j ?_, fun i j hij ↦ by simp [buckyWCol_apply] at hij; omega⟩
  have horb : buckyOrbitA5 (buckyEquiv i) = buckyOrbitA5 (buckyEquiv j) := by
    simp only [buckyWCol_apply] at hij; exact Fin.ext (by omega)
  simp only [liftBuckyQCol_apply, horb]

/-- Every $M_c$-invariant quotient coloring vector lifts to an $M$-invariant subspace in $W$. -/
theorem isMatrixInvariant_liftBuckyQCol {q : Fin 6 → ℤ}
    (hq : IsMatrixInvariant buckyQuotientMatrix (colorPolydiagonalSubspace q)) :
    IsMatrixInvariant (buckyballGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace (liftBuckyQCol q)) := by
  rw [isMatrixInvariant_iff] at hq ⊢; intro v hv
  let u : Fin 6 → ℝ := fun k ↦ v (Fin.castAdd 54 k)
  have hu_mem : u ∈ colorPolydiagonalSubspace q := by
    rw [mem_colorPolydiagonalSubspace_iff] at hv ⊢
    exact ⟨fun k₁ k₂ hk ↦ hv.1 (Fin.castAdd 54 k₁) (Fin.castAdd 54 k₂) (by simpa using hk),
      fun k₁ k₂ hk ↦ hv.2 (Fin.castAdd 54 k₁) (Fin.castAdd 54 k₂) (by simpa using hk)⟩
  have hv_eq : ∀ i : Fin 60, v i = u (buckyOrbitA5 (buckyEquiv i)) := fun i ↦
    ((mem_colorPolydiagonalSubspace_iff _ _).mp
      (colorPolydiagonalSubspace_liftBuckyQCol_le_W q hv)).1
      i (Fin.castAdd 54 (buckyOrbitA5 (buckyEquiv i))) (by simp [buckyWCol_apply])
  have hMv : (buckyballGraph.adjMatrix ℝ).mulVec v =
      fun i ↦ (buckyQuotientMatrix.mulVec u) (buckyOrbitA5 (buckyEquiv i)) := by
    ext i; rw [SimpleGraph.adjMatrix_mulVec_apply, Matrix.mulVec, dotProduct]
    have h1 : ∑ k ∈ buckyballGraph.neighborFinset i, v k =
        ∑ k ∈ buckyballGraph.neighborFinset i,
          ∑ j : Fin 6, (if buckyOrbitA5 (buckyEquiv k) = j then (1 : ℝ) else 0) * u j :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.sum_eq_single (buckyOrbitA5 (buckyEquiv k))]
        · simp [hv_eq k]
        · intro j _ hj; simp [Ne.symm hj]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, sum_neighborFinset_buckyOrbit_eq]
  rw [hMv]; have hMu := (mem_colorPolydiagonalSubspace_iff q _).mp (hq u hu_mem)
  rw [mem_colorPolydiagonalSubspace_iff]
  exact ⟨fun _ _ hij ↦ hMu.1 _ _ hij, fun _ _ hij ↦ hMu.2 _ _ hij⟩

/-- Every coloring vector $q \in \mathbb{Z}^6$ lifts to a coloring vector on `Fin 60`. -/
theorem isColoringVec_liftBuckyQCol {q : Fin 6 → ℤ} (hq : IsColoringVec q) :
    IsColoringVec (liftBuckyQCol q) := by
  rw [isColoringVec_iff]
  refine ⟨fun i hi ↦ by
    rw [show i = Fin.castAdd 54 (0 : Fin 6) from Fin.ext hi, liftBuckyQCol_castAdd]
    exact hq.first_eq_zero_or_one rfl, fun i hi ↦ ?_⟩
  by_cases h6 : i.val < 6
  · have hpm : prefixMax (liftBuckyQCol q) i hi = prefixMax q ⟨i.val, h6⟩ hi := by
      apply le_antisymm
      · rw [prefixMax_le_iff]; intro j hj
        have hj6 : j.val < 6 := lt_trans hj h6
        have hj' := liftBuckyQCol_castAdd q ⟨j.val, hj6⟩
        rw [show Fin.castAdd 54 (⟨j.val, hj6⟩ : Fin 6) = j from Fin.ext rfl] at hj'
        rw [hj']
        exact le_prefixMax (c := q) hi (show (⟨j.val, hj6⟩ : Fin 6) < ⟨i.val, h6⟩ from hj)
      · rw [prefixMax_le_iff]; intro j hj
        simpa only [liftBuckyQCol_castAdd] using
          le_prefixMax (c := liftBuckyQCol q) hi (show (Fin.castAdd 54 j : Fin 60) < i from hj)
    have hi_eq : liftBuckyQCol q i = q ⟨i.val, h6⟩ := by
      have h := liftBuckyQCol_castAdd q ⟨i.val, h6⟩
      rwa [show Fin.castAdd 54 (⟨i.val, h6⟩ : Fin 6) = i from Fin.ext rfl] at h
    rw [hpm, hi_eq]
    exact ⟨hq.neg_prefixMax_le ⟨i.val, h6⟩ hi, hq.le_one_add_prefixMax ⟨i.val, h6⟩ hi⟩
  · set k := buckyOrbitA5 (buckyEquiv i)
    have hle_hi : q k ≤ prefixMax (liftBuckyQCol q) i hi := by
      simpa only [liftBuckyQCol_castAdd] using le_prefixMax (c := liftBuckyQCol q) hi
        (show (Fin.castAdd 54 k : Fin 60) < i by change k.val < i.val; have := k.isLt; omega)
    have hle_lo : -prefixMax (liftBuckyQCol q) i hi ≤ q k := by
      rcases le_or_gt 0 (q k) with hnn | hneg
      · have h0le := le_prefixMax (c := liftBuckyQCol q) hi
          (show (Fin.castAdd 54 (0 : Fin 6) : Fin 60) < i from hi)
        have hq0 := hq.zero_le_first (i := 0) rfl
        simp only [liftBuckyQCol_castAdd] at h0le; omega
      · obtain ⟨j, _, hj⟩ :=
          hq.exists_lt_eq_of_eq_neg (i := k) (k := -q k) (by omega) (by omega)
        have := le_prefixMax (c := liftBuckyQCol q) hi
          (show (Fin.castAdd 54 j : Fin 60) < i by change j.val < i.val; have := j.isLt; omega)
        simp only [liftBuckyQCol_castAdd, hj] at this; omega
    exact ⟨hle_lo, by change q k ≤ _; omega⟩
private def witP1 : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 1 2
private def witP2 : Equiv.Perm (Fin 5) := Equiv.swap 2 4 * Equiv.swap 2 3
private def witP3 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 0 2
private theorem bucky_three_witness_check (q : Fin 6 → ℤ)
    (hq : q = buckyQCol1 ∨ q = buckyQCol2 ∨ q = buckyQCol4 ∨ q = buckyQCol5 ∨ q = buckyQCol6)
    (u v : Fin 5) (huv : u ≠ v) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hw1 : σ * q (buckyOrbitOfPair (witP1 u) (witP1 v)) =
      q (buckyOrbitOfPair (witP1 2) (witP1 4)))
    (hw2 : σ * q (buckyOrbitOfPair (witP2 u) (witP2 v)) =
      q (buckyOrbitOfPair (witP2 2) (witP2 4)))
    (hw3 : σ * q (buckyOrbitOfPair (witP3 u) (witP3 v)) =
      q (buckyOrbitOfPair (witP3 2) (witP3 4))) :
    ((u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)) ∧ σ = 1 := by
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> rcases hσ with rfl | rfl <;>
    (revert u v huv hw1 hw2 hw3; decide)
/-- Each of the five non-trivial, non-constant lifted subspaces contained in $W$ (namely $W$ itself
and the four AIS of Figure `fig:1012subs`) has point stabilizer equal to $D_{3d}$
(`poly.tex:726-727, 795-796`). -/
theorem pStab_liftBuckyQCol_eq_buckyD3d {q : Fin 6 → ℤ}
    (hq : q = buckyQCol1 ∨ q = buckyQCol2 ∨ q = buckyQCol4 ∨ q = buckyQCol5 ∨ q = buckyQCol6) :
    pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol q)) =
      (buckyD3dSubgroup : Set (SignedAut buckyballGraph)) := by
  ext s; constructor
  · intro hs; rw [mem_pStab_iff] at hs; obtain ⟨⟨g, ε⟩, hφ⟩ := buckySymmHom_surjective s.1
    have hfix := hs (fun i : Fin 60 ↦ (liftBuckyQCol q i : ℝ))
      ((mem_colorPolydiagonalSubspace_iff _ _).mpr
        ⟨fun _ _ hij ↦ by exact_mod_cast hij, fun _ _ hij ↦ by exact_mod_cast hij⟩)
    have hpoint : ∀ x : alternatingGroup (Fin 5),
        (s.2 : ℤ) * q (buckyOrbitOfPair (x⁻¹.1 (g⁻¹.1 2)) (x⁻¹.1 (g⁻¹.1 4))) =
          q (buckyOrbitOfPair (x⁻¹.1 2) (x⁻¹.1 4)) := fun x ↦ by
      have hi := congrFun hfix (buckyEquiv.symm x)
      simp only [signedAutAct_apply, ← hφ, buckySymmHom_apply_eq, Equiv.apply_symm_apply,
        liftBuckyQCol_apply] at hi
      have hcast : ((s.2 : ℤ) * q (buckyOrbitA5 (buckySymmA5Hom (g, ε) x)) : ℤ) =
          q (buckyOrbitA5 x) := by exact_mod_cast hi
      rw [buckyOrbitA5_buckySymmA5Hom, buckyOrbitA5_def] at hcast; exact hcast
    have hne : g⁻¹.1 2 ≠ g⁻¹.1 4 := fun h ↦ by have := g⁻¹.1.injective h; revert this; decide
    have hσ : (s.2 : ℤ) = 1 ∨ (s.2 : ℤ) = -1 := by
      rcases Int.units_eq_one_or s.2 with h | h <;> simp [h]
    obtain ⟨hgpair, hs2⟩ := bucky_three_witness_check q hq _ _ hne _ hσ
      (hpoint ⟨witP1⁻¹, by simp [witP1, Equiv.Perm.mem_alternatingGroup]⟩)
      (hpoint ⟨witP2⁻¹, by simp [witP2, Equiv.Perm.mem_alternatingGroup]⟩)
      (hpoint ⟨witP3⁻¹, by simp [witP3, Equiv.Perm.mem_alternatingGroup]⟩)
    exact (mem_buckyD3dSubgroup_iff s).mpr
      ⟨g, (buckyD3_inv_pair_iff g).mpr hgpair, ε, Prod.ext hφ.symm (Units.ext hs2)⟩
  · intro hs; rw [mem_pStab_iff]; intro v hv
    have hvW := colorPolydiagonalSubspace_liftBuckyQCol_le_W q hv
    rw [colorPolydiagonalSubspace_buckyWCol_eq_fixSubspace, mem_fixSubspace_iff] at hvW
    exact hvW s hs

/-- The point stabilizer of $W$ is $D_{3d} \cong D_3 \times \mathbb{Z}_2$
(`fig:w1012`, `poly.tex:726-727`). -/
theorem pStab_buckyWCol_eq_buckyD3d :
    pStab buckyballGraph (colorPolydiagonalSubspace buckyWCol) =
      (buckyD3dSubgroup : Set (SignedAut buckyballGraph)) := by
  have h6eq : liftBuckyQCol buckyQCol6 = buckyWCol := by
    funext i; rw [liftBuckyQCol_apply, buckyWCol_apply]
    generalize buckyOrbitA5 (buckyEquiv i) = k; fin_cases k <;> rfl
  rw [← h6eq]
  exact pStab_liftBuckyQCol_eq_buckyD3d (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- All four AIS of Figure `fig:1012subs` have the same point stabilizer as $W$
(`poly.tex:795-796`). -/
theorem pStab_buckyAIS_eq_pStab_buckyWCol :
    pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol1)) =
      pStab buckyballGraph (colorPolydiagonalSubspace buckyWCol) ∧
    pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol2)) =
      pStab buckyballGraph (colorPolydiagonalSubspace buckyWCol) ∧
    pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol4)) =
      pStab buckyballGraph (colorPolydiagonalSubspace buckyWCol) ∧
    pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol5)) =
      pStab buckyballGraph (colorPolydiagonalSubspace buckyWCol) := by
  rw [pStab_buckyWCol_eq_buckyD3d]
  exact ⟨pStab_liftBuckyQCol_eq_buckyD3d (Or.inl rfl),
    pStab_liftBuckyQCol_eq_buckyD3d (Or.inr (Or.inl rfl)),
    pStab_liftBuckyQCol_eq_buckyD3d (Or.inr (Or.inr (Or.inl rfl))),
    pStab_liftBuckyQCol_eq_buckyD3d (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
private theorem isAnomalousInvariantSubspace_liftBuckyQCol_of_lt {q : Fin 6 → ℤ}
    (hq : q = buckyQCol1 ∨ q = buckyQCol2 ∨ q = buckyQCol4 ∨ q = buckyQCol5)
    (hnot : (fun i : Fin 60 ↦ (buckyWCol i : ℝ)) ∉
      colorPolydiagonalSubspace (liftBuckyQCol q)) :
    IsAnomalousInvariantSubspace buckyballGraph (buckyballGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace (liftBuckyQCol q)) := by
  have hmem : q ∈ buckyQuotientColoringSet := by rcases hq with rfl | rfl | rfl | rfl <;> simp
  have hq5 : q = buckyQCol1 ∨ q = buckyQCol2 ∨ q = buckyQCol4 ∨ q = buckyQCol5 ∨ q = buckyQCol6 :=
    by rcases hq with h | h | h | h <;> simp [h]
  rw [isAnomalousInvariantSubspace_iff, isPolydiagonalSubspace_iff]
  refine ⟨⟨taggedPartitionOfVec (liftBuckyQCol q),
      (polydiagonalSubspace_taggedPartitionOfVec _).symm⟩,
    isMatrixInvariant_liftBuckyQCol ((buckyQuotient_invariant_iff q).mpr hmem).2, ?_⟩
  rw [pStab_liftBuckyQCol_eq_buckyD3d hq5, ← colorPolydiagonalSubspace_buckyWCol_eq_fixSubspace]
  intro heq; apply hnot; rw [← heq, mem_colorPolydiagonalSubspace_iff]
  exact ⟨fun _ _ hij ↦ by exact_mod_cast hij, fun _ _ hij ↦ by exact_mod_cast hij⟩

/-- First AIS of Figure `fig:1012subs` (lifted from $(0,0,1,-1,1,0)$). -/
theorem isAnomalousInvariantSubspace_buckyAIS1 :
    IsAnomalousInvariantSubspace buckyballGraph (buckyballGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol1)) :=
  isAnomalousInvariantSubspace_liftBuckyQCol_of_lt (Or.inl rfl) fun hm ↦ by
    have h0 := ((mem_colorPolydiagonalSubspace_iff_three_conds _ _).mp hm).2.2
      (Fin.castAdd 54 0) (by rw [liftBuckyQCol_castAdd]; rfl)
    rw [buckyWCol_castAdd] at h0; norm_num at h0

/-- Second AIS of Figure `fig:1012subs` (lifted from $(1,-1,-1,-1,1,1)$). -/
theorem isAnomalousInvariantSubspace_buckyAIS2 :
    IsAnomalousInvariantSubspace buckyballGraph (buckyballGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol2)) :=
  isAnomalousInvariantSubspace_liftBuckyQCol_of_lt (Or.inr (Or.inl rfl)) fun hm ↦ by
    have h0 := ((mem_colorPolydiagonalSubspace_iff _ _).mp hm).2 (Fin.castAdd 54 0)
      (Fin.castAdd 54 1) (by rw [liftBuckyQCol_castAdd, liftBuckyQCol_castAdd]; rfl)
    rw [buckyWCol_castAdd, buckyWCol_castAdd] at h0; norm_num at h0

/-- Third AIS of Figure `fig:1012subs` (lifted from $(1,2,2,2,1,1)$). -/
theorem isAnomalousInvariantSubspace_buckyAIS3 :
    IsAnomalousInvariantSubspace buckyballGraph (buckyballGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol4)) :=
  isAnomalousInvariantSubspace_liftBuckyQCol_of_lt (Or.inr (Or.inr (Or.inl rfl))) fun hm ↦ by
    have h0 := ((mem_colorPolydiagonalSubspace_iff _ _).mp hm).1 (Fin.castAdd 54 0)
      (Fin.castAdd 54 4) (by rw [liftBuckyQCol_castAdd, liftBuckyQCol_castAdd]; rfl)
    rw [buckyWCol_castAdd, buckyWCol_castAdd] at h0; norm_num at h0

/-- Fourth AIS of Figure `fig:1012subs` (lifted from $(1,2,3,1,2,1)$). -/
theorem isAnomalousInvariantSubspace_buckyAIS4 :
    IsAnomalousInvariantSubspace buckyballGraph (buckyballGraph.adjMatrix ℝ)
      (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol5)) :=
  isAnomalousInvariantSubspace_liftBuckyQCol_of_lt (Or.inr (Or.inr (Or.inr rfl))) fun hm ↦ by
    have h0 := ((mem_colorPolydiagonalSubspace_iff _ _).mp hm).1 (Fin.castAdd 54 0)
      (Fin.castAdd 54 3) (by rw [liftBuckyQCol_castAdd, liftBuckyQCol_castAdd]; rfl)
    rw [buckyWCol_castAdd, buckyWCol_castAdd] at h0; norm_num at h0

/-- The remaining three subspaces contained in $W$—the trivial subspace $\{0\}$, the constant
subspace, and $W$ itself—are fixed-point subspaces (`poly.tex:834`). -/
theorem buckyFixedPoint_subspaces :
    fixSubspace buckyballGraph
        (pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol0))) =
      colorPolydiagonalSubspace (liftBuckyQCol buckyQCol0) ∧
    fixSubspace buckyballGraph
        (pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol3))) =
      colorPolydiagonalSubspace (liftBuckyQCol buckyQCol3) ∧
    fixSubspace buckyballGraph
        (pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol6))) =
      colorPolydiagonalSubspace (liftBuckyQCol buckyQCol6) := by
  have h6eq : liftBuckyQCol buckyQCol6 = buckyWCol := by
    funext i; rw [liftBuckyQCol_apply, buckyWCol_apply]
    generalize buckyOrbitA5 (buckyEquiv i) = k; fin_cases k <;> rfl
  refine ⟨le_antisymm ?_ (le_fixSubspace_pStab _ _),
    le_antisymm ?_ (le_fixSubspace_pStab _ _), ?_⟩
  · intro x hx; rw [mem_fixSubspace_iff] at hx
    have hneg : ((1 : buckyballGraph ≃g buckyballGraph), (-1 : ℤˣ)) ∈
        pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol0)) := by
      rw [mem_pStab_iff]; intro y hy; ext i
      have hy0 : y i = 0 := ((mem_colorPolydiagonalSubspace_iff_three_conds _ _).mp hy).2.2 i
        (by rw [liftBuckyQCol_apply]; generalize buckyOrbitA5 (buckyEquiv i) = k
            fin_cases k <;> rfl)
      simp [signedAutAct_apply, hy0]
    have hx0 : ∀ i : Fin 60, x i = 0 := fun i ↦ by
      have hi := congrFun (hx _ hneg) i
      simp only [signedAutAct_apply, RelIso.coe_one, id_eq, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_one_mul] at hi; linarith
    rw [mem_colorPolydiagonalSubspace_iff]
    exact ⟨fun i j _ ↦ by rw [hx0 i, hx0 j], fun i j _ ↦ by rw [hx0 i, hx0 j, neg_zero]⟩
  · intro x hx; rw [mem_fixSubspace_iff] at hx
    have h1 : ∀ k : Fin 6, buckyQCol3 k = 1 := fun k ↦ by fin_cases k <;> rfl
    have hconst : ∀ g : alternatingGroup (Fin 5), (buckySymmHom (g, 1), (1 : ℤˣ)) ∈
        pStab buckyballGraph (colorPolydiagonalSubspace (liftBuckyQCol buckyQCol3)) := fun g ↦ by
      rw [mem_pStab_iff]; intro y hy; ext i
      simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul]
      exact ((mem_colorPolydiagonalSubspace_iff _ _).mp hy).1 _ _
        (by simp only [liftBuckyQCol_apply, h1])
    rw [mem_colorPolydiagonalSubspace_iff]
    refine ⟨fun i j _ ↦ ?_, fun i j hij ↦ by simp only [liftBuckyQCol_apply, h1] at hij; omega⟩
    have hfix := congrFun (hx _ (hconst (buckyEquiv j * (buckyEquiv i)⁻¹))) i
    simp only [signedAutAct_apply, Units.val_one, Int.cast_one, one_mul, buckySymmHom_apply,
      ↓reduceIte, inv_mul_cancel_right, Equiv.symm_apply_apply] at hfix
    exact hfix.symm
  · rw [pStab_liftBuckyQCol_eq_buckyD3d (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      ← colorPolydiagonalSubspace_buckyWCol_eq_fixSubspace, h6eq]

end Papers.arxiv_2411_10904
