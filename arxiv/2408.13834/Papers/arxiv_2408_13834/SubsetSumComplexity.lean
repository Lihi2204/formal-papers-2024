module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The Subset Sum Problem and Its Unconditional $\mathrm{NP}$-Hardness

This module formalizes the Subset Sum decision problem on tuples $(t_1, \dots, t_n, t)$ used in
Section 2 of Chunlei Liu, *"An NP-hard generalization of Nim"* (`arXiv:2408.13834v1`), together
with its canonical binary encoding and unconditional $\mathrm{NP}$-hardness via a polynomial-time
base-8 Karp reduction from 3-SAT:

1. **Subset Sum decision languages and binary tuple encoding**:
   - `Papers.arxiv_2408_13834.encodeSubsetSumTuple`: prefix-free binary encoding of a Subset Sum
     tuple $(t_1, \dots, t_n, t)$ represented as `(ts, t) : List ℕ × ℕ` via
     `Computability.encodeBinaryNatList (t :: ts)`.
   - `Papers.arxiv_2408_13834.subsetSumLanguage` and
     `Papers.arxiv_2408_13834.posSubsetSumLanguage`: the Subset Sum decision problem asking
     whether a tuple $(t_1, \dots, t_n, t)$ admits a subset $I \subseteq \{1, \dots, n\}$ with
     $\sum_{i \in I} t_i = t$ (and its positive-weight subproblem with $n \ge 1$ and $t_i \ge 1$).
2. **Unconditional $\mathrm{NP}$-hardness of Subset Sum**:
   - `Papers.arxiv_2408_13834.threeSATToSubsetSum`: polynomial-time base-8 Karp reduction from
     `Computability.threeSATLanguage` to `posSubsetSumLanguage` and `subsetSumLanguage`.
   - `Papers.arxiv_2408_13834.posSubsetSumLanguage_isNPHard` and
     `Papers.arxiv_2408_13834.subsetSumLanguage_isNPHard`: unconditional $\mathrm{NP}$-hardness
     of Subset Sum under `encodeSubsetSumTuple`.

## Main declarations

- `Papers.arxiv_2408_13834.encodeSubsetSumTuple`,
  `Papers.arxiv_2408_13834.subsetSumLanguage`, `Papers.arxiv_2408_13834.posSubsetSumLanguage`,
  `Papers.arxiv_2408_13834.mem_subsetSumLanguage_iff_exists_maskedSum`
- `Papers.arxiv_2408_13834.threeSATToSubsetSum`,
  `Papers.arxiv_2408_13834.threeSATToSubsetSum_mem_subsetSumLanguage_iff`,
  `Papers.arxiv_2408_13834.threeSATToSubsetSum_mem_posSubsetSumLanguage_iff`,
  `Papers.arxiv_2408_13834.computableInPolyTime_threeSATToSubsetSum`
- `Papers.arxiv_2408_13834.polyTimeManyOneReducible_threeSAT_posSubsetSum`,
  `Papers.arxiv_2408_13834.polyTimeManyOneReducible_threeSAT_subsetSum`,
  `Papers.arxiv_2408_13834.posSubsetSumLanguage_isNPHard`,
  `Papers.arxiv_2408_13834.subsetSumLanguage_isNPHard`

## Source correspondence

- `main.tex` (`arXiv:2408.13834v1`), lines 306–328 (Corollary 2.5
  and proof of Theorem 1.7 citing Cook [Co71] and Karp [Ka72] for the Subset Sum Problem).
-/

public section

namespace Papers.arxiv_2408_13834

open Computability Function Set

/-! ### 1. The Subset Sum decision language and binary tuple encoding -/

section SubsetSumLanguage

/-- Canonical binary encoding of a Subset Sum tuple $(t_1, \dots, t_n, t)$ represented as
`p = (ts, t) : List ℕ × ℕ`, via prefix-free binary integer-list encoding of `t :: ts`. -/
@[expose]
def encodeSubsetSumTuple (p : List ℕ × ℕ) : List Bool :=
  encodeBinaryNatList (p.2 :: p.1)

/-- Definitional unfolding of `encodeSubsetSumTuple`. -/
lemma encodeSubsetSumTuple_def (p : List ℕ × ℕ) :
    encodeSubsetSumTuple p = encodeBinaryNatList (p.2 :: p.1) := rfl

/-- `encodeSubsetSumTuple` is injective. -/
theorem encodeSubsetSumTuple_injective : Function.Injective encodeSubsetSumTuple := by
  intro ⟨ts₁, t₁⟩ ⟨ts₂, t₂⟩ h
  have hcons := encodeBinaryNatList_injective h
  cases hcons
  rfl

/-- The **Subset Sum Problem** (`subsetSumLanguage`): the set of tuples
`p = (ts, t) : List ℕ × ℕ` for which there exists an index subset
$I \subseteq \mathrm{Fin}\,(\mathrm{ts.length})$ whose entries sum to $t$. -/
@[expose]
def subsetSumLanguage : Set (List ℕ × ℕ) :=
  {p : List ℕ × ℕ | ∃ I : Finset (Fin p.1.length), ∑ i ∈ I, p.1[i] = p.2}

/-- Definitional unfolding of `subsetSumLanguage`. -/
lemma subsetSumLanguage_def :
    subsetSumLanguage =
      {p : List ℕ × ℕ | ∃ I : Finset (Fin p.1.length), ∑ i ∈ I, p.1[i] = p.2} := rfl

/-- Membership characterization for `subsetSumLanguage`. -/
@[simp, grind =]
theorem mem_subsetSumLanguage_iff {p : List ℕ × ℕ} :
    p ∈ subsetSumLanguage ↔ ∃ I : Finset (Fin p.1.length), ∑ i ∈ I, p.1[i] = p.2 := .rfl

/-- The positive-instance **Subset Sum Problem** (`posSubsetSumLanguage`): tuples
`p = (ts, t) : List ℕ × ℕ` with $n = \mathrm{ts.length} \ge 1$ and $t_i \ge 1$ for all
$t_i \in \mathrm{ts}$ that belong to `subsetSumLanguage`. -/
@[expose]
def posSubsetSumLanguage : Set (List ℕ × ℕ) :=
  {p : List ℕ × ℕ | 1 ≤ p.1.length ∧ (∀ d ∈ p.1, 1 ≤ d) ∧ p ∈ subsetSumLanguage}

/-- Definitional unfolding of `posSubsetSumLanguage`. -/
lemma posSubsetSumLanguage_def :
    posSubsetSumLanguage =
      {p : List ℕ × ℕ | 1 ≤ p.1.length ∧ (∀ d ∈ p.1, 1 ≤ d) ∧ p ∈ subsetSumLanguage} := rfl

/-- Membership characterization for `posSubsetSumLanguage`. -/
@[simp, grind =]
theorem mem_posSubsetSumLanguage_iff {p : List ℕ × ℕ} :
    p ∈ posSubsetSumLanguage ↔
      1 ≤ p.1.length ∧ (∀ d ∈ p.1, 1 ≤ d) ∧ p ∈ subsetSumLanguage := .rfl

private lemma maskedSum_eq_sum_fin (ds : List ℕ) (mask : List Bool) (side : Bool)
    (h : mask.length = ds.length) :
    maskedSum ds mask side =
      ∑ i : Fin ds.length, if mask.getD i.1 false = side then ds[i] else 0 := by
  induction ds generalizing mask with
  | nil => simp
  | cons d ds ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have hs : (∑ i : Fin (d :: ds).length,
          if (b :: bs).getD i.1 false = side then (d :: ds)[i] else 0) =
          (if b = side then d else 0) +
            ∑ i : Fin ds.length, if bs.getD i.1 false = side then ds[i] else 0 :=
        Fin.sum_univ_succ (n := ds.length) (fun i : Fin (ds.length + 1) ↦
          if (b :: bs).getD i.1 false = side then (d :: ds)[i] else 0)
      rw [maskedSum_cons, hs, ih bs (by simpa using h)]

/-- Equivalence between the `Finset (Fin p.1.length)` formulation of `subsetSumLanguage` and the
Boolean mask formulation via `Computability.maskedSum`. -/
theorem mem_subsetSumLanguage_iff_exists_maskedSum {p : List ℕ × ℕ} :
    p ∈ subsetSumLanguage ↔
      ∃ mask : List Bool, mask.length = p.1.length ∧ maskedSum p.1 mask true = p.2 := by
  rcases p with ⟨ds, t⟩
  rw [mem_subsetSumLanguage_iff]
  constructor
  · rintro ⟨I, hI⟩
    let mask : List Bool := (List.finRange ds.length).map fun i ↦ decide (i ∈ I)
    have hlen : mask.length = ds.length := by simp [mask]
    have hget : ∀ i : Fin ds.length, mask.getD i.1 false = decide (i ∈ I) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [mask])]
      simp [mask]
    refine ⟨mask, hlen, ?_⟩
    rw [maskedSum_eq_sum_fin ds mask true hlen, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin ds.length ↦ mask.getD i.1 false = true) = I := by
      ext i
      rw [Finset.mem_filter, hget i]
      simp
    rw [hfilt, hI]
  · rintro ⟨mask, hlen, hsum⟩
    let I : Finset (Fin ds.length) :=
      Finset.univ.filter fun i : Fin ds.length ↦ mask.getD i.1 false = true
    refine ⟨I, ?_⟩
    rw [← hsum, maskedSum_eq_sum_fin ds mask true hlen, ← Finset.sum_filter]

end SubsetSumLanguage

/-! ### 2. Polynomial-time Karp reduction from 3-SAT to Subset Sum -/

section ThreeSATToSubsetSum

private def octalBits (r : ℕ) : List Bool :=
  [decide (r % 2 = 1), decide ((r / 2) % 2 = 1), decide ((r / 4) % 2 = 1)]

private def encodeOctalDigit (r : ℕ) : List Bool :=
  [true, decide (r % 2 = 1), true, decide ((r / 2) % 2 = 1), true, decide ((r / 4) % 2 = 1)]

private def base8Top (k : ℕ) (f : ℕ → ℕ) : ℕ :=
  8 ^ k + ∑ d ∈ Finset.range k, f d * 8 ^ d

private lemma encodeBinaryNat_eq_cons_of_ne_zero (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

private lemma encodeBinaryNat_mul_eight_add (q r : ℕ) (hq : q ≠ 0) (hr : r < 8) :
    encodeBinaryNat (8 * q + r) = octalBits r ++ encodeBinaryNat q := by
  rw [encodeBinaryNat_eq_cons_of_ne_zero (8 * q + r) (by omega),
    show (8 * q + r) % 2 = r % 2 by omega,
    show (8 * q + r) / 2 = 4 * q + r / 2 by omega,
    encodeBinaryNat_eq_cons_of_ne_zero (4 * q + r / 2) (by omega),
    show (4 * q + r / 2) % 2 = (r / 2) % 2 by omega,
    show (4 * q + r / 2) / 2 = 2 * q + r / 4 by omega,
    encodeBinaryNat_eq_cons_of_ne_zero (2 * q + r / 4) (by omega),
    show (2 * q + r / 4) % 2 = (r / 4) % 2 by omega,
    show (2 * q + r / 4) / 2 = q by omega]
  rfl

private lemma encodeBinaryNat_base8Top (k : ℕ) (f : ℕ → ℕ) (hf : ∀ d < k, f d < 8) :
    encodeBinaryNat (base8Top k f) =
      (List.range k).flatMap (fun d ↦ octalBits (f d)) ++ [true] := by
  induction k generalizing f with
  | zero =>
    simp only [base8Top, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero, List.range_zero,
      List.flatMap_nil, List.nil_append, encodeBinaryNat_def, Nat.one_bits]
  | succ k ih =>
    have hsplit : base8Top (k + 1) f = 8 * base8Top k (fun d ↦ f (d + 1)) + f 0 := by
      simp only [base8Top, pow_succ', Finset.sum_range_succ', pow_zero, mul_one, mul_add,
        Finset.mul_sum]
      have hcongr : ∑ x ∈ Finset.range k, f (x + 1) * (8 * 8 ^ x) =
          ∑ x ∈ Finset.range k, 8 * (f (x + 1) * 8 ^ x) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      omega
    have hpos : base8Top k (fun d ↦ f (d + 1)) ≠ 0 := by
      have : 0 < 8 ^ k := by positivity
      dsimp only [base8Top]; omega
    rw [hsplit, encodeBinaryNat_mul_eight_add _ _ hpos (hf 0 (Nat.zero_lt_succ k)),
      ih (fun d ↦ f (d + 1)) (fun d hd ↦ hf (d + 1) (by omega))]
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      clear ih hsplit hpos hf
      induction k with
      | zero => rfl
      | succ k ihk =>
        calc List.range (k + 2)
            = List.range (k + 1) ++ [k + 1] := List.range_succ
          _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ihk]
          _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
          _ = 0 :: (List.range (k + 1)).map (· + 1) := by
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [hrange, List.flatMap_cons, List.flatMap_map, List.append_assoc]

private lemma encodeBinaryNatList_append (l₁ l₂ : List ℕ) :
    encodeBinaryNatList (l₁ ++ l₂) = encodeBinaryNatList l₁ ++ encodeBinaryNatList l₂ := by
  rw [encodeBinaryNatList_def, encodeBinaryNatList_def, encodeBinaryNatList_def,
    List.flatMap_append]

private lemma encodeBinaryNatList_flatMap {α : Type*} (l : List α) (g : α → List ℕ) :
    encodeBinaryNatList (l.flatMap g) = l.flatMap (fun x ↦ encodeBinaryNatList (g x)) := by
  rw [encodeBinaryNatList_def, List.flatMap_assoc]
  exact List.flatMap_congr fun _ _ ↦ (encodeBinaryNatList_def _).symm

private lemma encodeBinaryNatList_singleton_base8Top (k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ d < k, f d < 8) :
    encodeBinaryNatList [base8Top k f] =
      (List.range k).flatMap (fun d ↦ encodeOctalDigit (f d)) ++ [true, true, false, false] := by
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil,
    encodeBinaryNat_base8Top k f hf, List.flatMap_append, List.flatMap_assoc, List.append_assoc]
  rfl

/-- Polynomial-time base-8 Karp reduction mapping a 3-SAT instance `Φ : ThreeSATInstance` to a
positive Subset Sum tuple `(ts, t) : List ℕ × ℕ`. -/
@[expose]
def threeSATToSubsetSum (Φ : ThreeSATInstance) : List ℕ × ℕ :=
  let n := Φ.numVars
  let m := Φ.clauses.length
  let occurs (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
    (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
    (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
    (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
  let varWt (i : ℕ) (pol : Bool) : ℕ :=
    8 ^ (m + i) + ∑ j ∈ Finset.range m, if occurs i pol j then 8 ^ j else 0
  let xs : List ℕ :=
    ((List.range n).flatMap fun i ↦ [varWt i true, varWt i false]) ++
    ((List.range m).flatMap fun j ↦ [8 ^ j, 8 ^ j])
  let b2 : ℕ := 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n),
    (if d < m then 3 else 1) * 8 ^ d
  (xs ++ [8 ^ (m + n)], b2)

/-- Definitional unfolding of `threeSATToSubsetSum`. -/
lemma threeSATToSubsetSum_def (Φ : ThreeSATInstance) :
    threeSATToSubsetSum Φ =
      let n := Φ.numVars; let m := Φ.clauses.length
      let occurs (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
        (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
        (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
        (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
      let varWt (i : ℕ) (pol : Bool) : ℕ :=
        8 ^ (m + i) + ∑ j ∈ Finset.range m, if occurs i pol j then 8 ^ j else 0
      let xs : List ℕ :=
        ((List.range n).flatMap fun i ↦ [varWt i true, varWt i false]) ++
        ((List.range m).flatMap fun j ↦ [8 ^ j, 8 ^ j])
      let b2 : ℕ := 8 ^ (m + n) + ∑ d ∈ Finset.range (m + n), (if d < m then 3 else 1) * 8 ^ d
      (xs ++ [8 ^ (m + n)], b2) := rfl

private def litOccurs (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) (j : ℕ) : Bool :=
  (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
  (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
  (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
private def litCount (Φ : ThreeSATInstance) (j : ℕ) : ℕ :=
  ((List.range Φ.numVars).filter fun i ↦ litOccurs Φ i true j).length +
  ((List.range Φ.numVars).filter fun i ↦ litOccurs Φ i false j).length
private def varItem (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) : ℕ :=
  8 ^ (Φ.clauses.length + i) +
    ∑ j ∈ Finset.range Φ.clauses.length, if litOccurs Φ i pol j then 8 ^ j else 0
private def varItems (Φ : ThreeSATInstance) : List ℕ :=
  (List.range Φ.numVars).flatMap fun i ↦ [varItem Φ i true, varItem Φ i false]
private def slackItems (Φ : ThreeSATInstance) : List ℕ :=
  (List.range Φ.clauses.length).flatMap fun j ↦ [8 ^ j, 8 ^ j]
private def balItem1 (Φ : ThreeSATInstance) : ℕ :=
  base8Top (Φ.clauses.length + Φ.numVars)
    (fun d ↦ if d < Φ.clauses.length then litCount Φ d - 1 else 1)
private def balItem2 (Φ : ThreeSATInstance) : ℕ :=
  base8Top (Φ.clauses.length + Φ.numVars) (fun d ↦ if d < Φ.clauses.length then 3 else 1)
private lemma threeSATToPartition_eq (Φ : ThreeSATInstance) :
    threeSATToPartition Φ = varItems Φ ++ slackItems Φ ++ [balItem1 Φ, balItem2 Φ] := rfl
private lemma threeSATToSubsetSum_eq (Φ : ThreeSATInstance) :
    threeSATToSubsetSum Φ =
      (varItems Φ ++ slackItems Φ ++ [8 ^ (Φ.clauses.length + Φ.numVars)], balItem2 Φ) := rfl

private lemma varItem_eq_base8Top (Φ : ThreeSATInstance) (i : ℕ) (pol : Bool) :
    varItem Φ i pol = base8Top (Φ.clauses.length + i)
      (fun d ↦ if decide (d < Φ.clauses.length) && litOccurs Φ i pol d then 1 else 0) := by
  simp only [varItem, base8Top, Finset.sum_range_add]
  congr 1
  have hzero : ∑ x ∈ Finset.range i,
      (if decide (Φ.clauses.length + x < Φ.clauses.length) &&
          litOccurs Φ i pol (Φ.clauses.length + x) then 1 else 0) *
        8 ^ (Φ.clauses.length + x) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      simp [show ¬ Φ.clauses.length + x < Φ.clauses.length by omega]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by
    have hjm := Finset.mem_range.mp hj
    cases litOccurs Φ i pol j <;> simp [hjm]

private lemma litOccurs_true_iff {Φ : ThreeSATInstance} {i j : ℕ} {pol : Bool}
    (hj : j < Φ.clauses.length) :
    litOccurs Φ i pol j = true ↔
      ((Φ.clauses[j]'hj).1.1.val = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1.val = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1.val = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp [litOccurs, hj, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

private lemma length_filter_range_eq_sum (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases hp : p n <;> simp [hp]

private lemma litCount_eq_sum (Φ : ThreeSATInstance) (j : ℕ) :
    litCount Φ j = ∑ i ∈ Finset.range Φ.numVars,
      ((if litOccurs Φ i true j = true then 1 else 0) +
       (if litOccurs Φ i false j = true then 1 else 0)) := by
  rw [litCount, length_filter_range_eq_sum, length_filter_range_eq_sum, Finset.sum_add_distrib]

private lemma litCount_bounds (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length) :
    1 ≤ litCount Φ j ∧ litCount Φ j ≤ 3 := by
  let c := Φ.clauses[j]'hj
  have hlo : 1 ≤ litCount Φ j := by
    have hmem : c.1.1.val ∈ Finset.range Φ.numVars := Finset.mem_range.mpr c.1.1.isLt
    have hocc : litOccurs Φ c.1.1.val c.1.2 j = true :=
      (litOccurs_true_iff hj).mpr (Or.inl ⟨rfl, rfl⟩)
    rw [litCount_eq_sum]
    have hterm : 1 ≤ (if litOccurs Φ c.1.1.val true j = true then 1 else 0) +
        (if litOccurs Φ c.1.1.val false j = true then 1 else 0) := by
      cases hc : c.1.2 <;> rw [hc] at hocc <;> simp [hocc]
    exact hterm.trans (Finset.single_le_sum (f := fun i ↦
        (if litOccurs Φ i true j = true then 1 else 0) +
        (if litOccurs Φ i false j = true then 1 else 0))
      (fun _ _ ↦ Nat.zero_le _) hmem)
  have hhi : litCount Φ j ≤ 3 := by
    let S : Finset (ℕ × Bool) :=
      {(c.1.1.val, c.1.2), (c.2.1.1.val, c.2.1.2), (c.2.2.1.val, c.2.2.2)}
    let P (pol : Bool) : Finset (ℕ × Bool) :=
      ((Finset.range Φ.numVars).filter fun i ↦ litOccurs Φ i pol j = true).image (·, pol)
    have hcard_eq (pol : Bool) :
        ((List.range Φ.numVars).filter fun i ↦ litOccurs Φ i pol j).length = (P pol).card := by
      rw [length_filter_range_eq_sum,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_filter]
    have hsub (pol : Bool) : P pol ⊆ S := by
      intro ⟨i, b⟩ h
      rcases Finset.mem_image.mp h with ⟨i', hi', hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hocc := (litOccurs_true_iff hj).mp (Finset.mem_filter.mp hi').2
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hocc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)
    have hdisj : Disjoint (P true) (P false) := Finset.disjoint_left.mpr fun x hxT hxF ↦ by
      rcases Finset.mem_image.mp hxT with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hxF with ⟨_, _, h⟩
      exact Bool.noConfusion (Prod.mk.inj h).2
    have hScard : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    rw [litCount, hcard_eq true, hcard_eq false, ← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (hsub true) (hsub false))).trans hScard
  exact ⟨hlo, hhi⟩

private lemma sum_flatMap_pair (k : ℕ) (g h : ℕ → ℕ) :
    ((List.range k).flatMap fun r ↦ [g r, h r]).sum =
      ∑ r ∈ Finset.range k, (g r + h r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma xs_sum_eq (Φ : ThreeSATInstance) :
    (varItems Φ ++ slackItems Φ).sum =
      ∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then litCount Φ d + 2 else 2) * 8 ^ d := by
  have hV : (varItems Φ).sum =
      (∑ i ∈ Finset.range Φ.numVars, 2 * 8 ^ (Φ.clauses.length + i)) +
        ∑ j ∈ Finset.range Φ.clauses.length, litCount Φ j * 8 ^ j := by
    rw [varItems, sum_flatMap_pair]
    have hterm (i : ℕ) : varItem Φ i true + varItem Φ i false =
        2 * 8 ^ (Φ.clauses.length + i) + ∑ j ∈ Finset.range Φ.clauses.length,
          ((if litOccurs Φ i true j = true then 1 else 0) +
           (if litOccurs Φ i false j = true then 1 else 0)) * 8 ^ j := by
      have hsum :
          (∑ j ∈ Finset.range Φ.clauses.length, if litOccurs Φ i true j then 8 ^ j else 0) +
          (∑ j ∈ Finset.range Φ.clauses.length, if litOccurs Φ i false j then 8 ^ j else 0) =
          ∑ j ∈ Finset.range Φ.clauses.length,
            ((if litOccurs Φ i true j = true then 1 else 0) +
             (if litOccurs Φ i false j = true then 1 else 0)) * 8 ^ j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases litOccurs Φ i true j <;> cases litOccurs Φ i false j <;> simp; ring
      rw [varItem, varItem, ← hsum]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← litCount_eq_sum]
  have hS : (slackItems Φ).sum = ∑ j ∈ Finset.range Φ.clauses.length, 2 * 8 ^ j := by
    rw [slackItems, sum_flatMap_pair]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [List.sum_append, hV, hS, Finset.sum_range_add]
  have hlo : (∑ j ∈ Finset.range Φ.clauses.length, litCount Φ j * 8 ^ j) +
      (∑ j ∈ Finset.range Φ.clauses.length, 2 * 8 ^ j) =
      ∑ d ∈ Finset.range Φ.clauses.length,
        (if d < Φ.clauses.length then litCount Φ d + 2 else 2) * 8 ^ d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdm : d < Φ.clauses.length := Finset.mem_range.mp hd
    rw [ite_eq_left hdm, add_mul]
  have hhi : ∑ i ∈ Finset.range Φ.numVars, 2 * 8 ^ (Φ.clauses.length + i) =
      ∑ i ∈ Finset.range Φ.numVars,
        (if Φ.clauses.length + i < Φ.clauses.length then
          litCount Φ (Φ.clauses.length + i) + 2 else 2) * 8 ^ (Φ.clauses.length + i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hnot : ¬ Φ.clauses.length + i < Φ.clauses.length := by omega
      rw [ite_eq_right hnot]
  rw [← hlo, ← hhi]
  ring

private lemma sum_base8_lt_pow (k : ℕ) (f : ℕ → ℕ) (hf : ∀ d < k, f d < 8) :
    ∑ d ∈ Finset.range k, f d * 8 ^ d < 8 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih fun d hd ↦ hf d (by omega)
    have h2 : f k ≤ 7 := by have := hf k (Nat.lt_succ_self k); omega
    have h3 : f k * 8 ^ k ≤ 7 * 8 ^ k := Nat.mul_le_mul_right _ h2
    omega

private lemma xs_sum_lt_pow (Φ : ThreeSATInstance) :
    (varItems Φ ++ slackItems Φ).sum < 8 ^ (Φ.clauses.length + Φ.numVars) := by
  rw [xs_sum_eq]
  refine sum_base8_lt_pow _ _ fun d _ ↦ ?_
  split_ifs with hdm
  · have := (litCount_bounds Φ hdm).2; omega
  · decide

private lemma balItems_sum_eq (Φ : ThreeSATInstance) :
    balItem1 Φ + balItem2 Φ =
      2 * 8 ^ (Φ.clauses.length + Φ.numVars) + (varItems Φ ++ slackItems Φ).sum := by
  simp only [balItem1, balItem2, base8Top, xs_sum_eq]
  have hcomb :
      (∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then litCount Φ d - 1 else 1) * 8 ^ d) +
      (∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then 3 else 1) * 8 ^ d) =
      ∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
        (if d < Φ.clauses.length then litCount Φ d + 2 else 2) * 8 ^ d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs with hdm
    · have hlo := (litCount_bounds Φ hdm).1
      rw [← add_mul]; congr 1; omega
    · ring
  omega

private lemma maskedSum_append (l₁ l₂ : List ℕ) (m₁ m₂ : List Bool) (side : Bool)
    (h₁ : m₁.length = l₁.length) :
    maskedSum (l₁ ++ l₂) (m₁ ++ m₂) side = maskedSum l₁ m₁ side + maskedSum l₂ m₂ side := by
  induction l₁ generalizing m₁ with
  | nil =>
    cases m₁ with
    | nil => simp
    | cons _ _ => simp at h₁
  | cons x xs ih =>
    cases m₁ with
    | nil => simp at h₁
    | cons b bs =>
      simp only [List.cons_append, maskedSum_cons, ih bs (by simpa using h₁), Nat.add_assoc]

private lemma maskedSum_le_sum (l : List ℕ) (m : List Bool) (side : Bool) :
    maskedSum l m side ≤ l.sum := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | nil => simp
    | cons b bs =>
      simp only [maskedSum_cons, List.sum_cons]
      have := ih bs
      split_ifs <;> omega

private lemma maskedSum_map_not (l : List ℕ) (m : List Bool) :
    maskedSum l (m.map Bool.not) true = maskedSum l m false := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | nil => simp
    | cons b bs =>
      cases b <;> simp [ih bs]

/-- Exact soundness and completeness of `threeSATToSubsetSum`:
`threeSATToSubsetSum Φ ∈ subsetSumLanguage ↔ Φ ∈ threeSATLanguage`. -/
theorem threeSATToSubsetSum_mem_subsetSumLanguage_iff (Φ : ThreeSATInstance) :
    threeSATToSubsetSum Φ ∈ subsetSumLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [← threeSATToPartition_mem_partitionLanguage_iff,
    mem_subsetSumLanguage_iff_exists_maskedSum, mem_partitionLanguage_iff,
    threeSATToSubsetSum_eq, threeSATToPartition_eq]
  dsimp only
  set xs := varItems Φ ++ slackItems Φ
  set P := 8 ^ (Φ.clauses.length + Φ.numVars)
  set T := ∑ d ∈ Finset.range (Φ.clauses.length + Φ.numVars),
    (if d < Φ.clauses.length then 3 else 1) * 8 ^ d
  have hbal2 : balItem2 Φ = P + T := rfl
  have hbal_sum : balItem1 Φ + balItem2 Φ = 2 * P + xs.sum := balItems_sum_eq Φ
  have hbal1 : balItem1 Φ + T = P + xs.sum := by omega
  have hxs_lt : xs.sum < P := xs_sum_lt_pow Φ
  constructor
  · rintro ⟨mask, hlen, hsum⟩
    let m := mask.take xs.length
    have hm_len : m.length = xs.length := by simp [m, hlen]
    have htail_len : (mask.drop xs.length).length = 1 := by simp [hlen]
    have hmask_eq : mask = m ++ mask.drop xs.length := (List.take_append_drop xs.length mask).symm
    rcases hmTail : mask.drop xs.length with _ | ⟨bP, _ | ⟨_, _⟩⟩
    · rw [hmTail] at htail_len; simp at htail_len
    · rw [hmTail] at hmask_eq
      rw [hmask_eq, maskedSum_append xs [P] m [bP] true hm_len,
        maskedSum_cons, maskedSum_nil, add_zero] at hsum
      have hm_le : maskedSum xs m true ≤ xs.sum := maskedSum_le_sum xs m true
      have hbP : bP = true := by
        cases bP
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
          omega
        · rfl
      simp only [hbP, ↓reduceIte] at hsum
      have hm_T : maskedSum xs m true = T := by omega
      have hcomp := maskedSum_true_add_false xs m hm_len
      refine ⟨m ++ [true, false], by simp [hm_len], ?_⟩
      rw [maskedSum_append xs [balItem1 Φ, balItem2 Φ] m [true, false] true hm_len,
        maskedSum_append xs [balItem1 Φ, balItem2 Φ] m [true, false] false hm_len,
        maskedSum_cons, maskedSum_cons, maskedSum_nil,
        maskedSum_cons, maskedSum_cons, maskedSum_nil]
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add]
      omega
    · rw [hmTail] at htail_len; simp only [List.length_cons] at htail_len; omega
  · rintro ⟨mask, hlen, hmeq⟩
    let m := mask.take xs.length
    have hm_len : m.length = xs.length := by simp [m, hlen]
    have hbal_len : (mask.drop xs.length).length = 2 := by simp [hlen]
    have hmask_eq : mask = m ++ mask.drop xs.length := (List.take_append_drop xs.length mask).symm
    rcases hmBal : mask.drop xs.length with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨_, _⟩⟩⟩
    · rw [hmBal] at hbal_len; simp at hbal_len
    · rw [hmBal] at hbal_len; simp at hbal_len
    · rw [hmBal] at hmask_eq
      have htot := maskedSum_true_add_false (xs ++ [balItem1 Φ, balItem2 Φ]) mask hlen
      rw [List.sum_append, List.sum_cons, List.sum_cons, List.sum_nil, add_zero] at htot
      have hhalf (sd : Bool) :
          maskedSum (xs ++ [balItem1 Φ, balItem2 Φ]) mask sd = P + xs.sum := by
        cases sd <;> omega
      have hsplit (sd : Bool) :
          maskedSum (xs ++ [balItem1 Φ, balItem2 Φ]) mask sd =
            maskedSum xs m sd + (if b₁ = sd then balItem1 Φ else 0) +
              (if b₂ = sd then balItem2 Φ else 0) := by
        rw [hmask_eq, maskedSum_append xs [balItem1 Φ, balItem2 Φ] m [b₁, b₂] sd hm_len,
          maskedSum_cons, maskedSum_cons, maskedSum_nil, add_zero, Nat.add_assoc]
      have hb_ne : b₁ ≠ b₂ := by
        intro heq; subst heq
        have h1 := hsplit b₁; rw [hhalf b₁] at h1; simp only [↓reduceIte] at h1
        omega
      have hm_b1 : maskedSum xs m b₁ = T := by
        have h1 := hsplit b₁; rw [hhalf b₁] at h1
        simp only [↓reduceIte, show ¬ b₂ = b₁ from hb_ne.symm] at h1
        omega
      let m' : List Bool := if b₁ then m else m.map Bool.not
      have hm'_len : m'.length = xs.length := by
        dsimp only [m']; split_ifs <;> simp [hm_len]
      have hm'_T : maskedSum xs m' true = T := by
        dsimp only [m']
        cases b₁
        · simp [maskedSum_map_not, ← hm_b1]
        · simp [← hm_b1]
      refine ⟨m' ++ [true], by simp [hm'_len], ?_⟩
      rw [maskedSum_append xs [P] m' [true] true hm'_len]
      simp [hm'_T, hbal2, add_comm]
    · rw [hmBal] at hbal_len; simp only [List.length_cons] at hbal_len; omega

/-- Every tuple produced by `threeSATToSubsetSum Φ` has `1 ≤ ts.length` and strictly positive
weights `1 ≤ d`, so `threeSATToSubsetSum Φ ∈ posSubsetSumLanguage ↔ Φ ∈ threeSATLanguage`. -/
theorem threeSATToSubsetSum_mem_posSubsetSumLanguage_iff (Φ : ThreeSATInstance) :
    threeSATToSubsetSum Φ ∈ posSubsetSumLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_posSubsetSumLanguage_iff, threeSATToSubsetSum_mem_subsetSumLanguage_iff]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
  · rw [threeSATToSubsetSum_eq, List.length_append]
    simp
  · intro d hd
    rw [threeSATToSubsetSum_eq] at hd
    dsimp only at hd
    rw [List.mem_append, List.mem_append] at hd
    rcases hd with (hd | hd) | hd
    · simp only [varItems, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ⟨i, _, rfl | rfl⟩
      · have : 0 < 8 ^ (Φ.clauses.length + i) := by positivity
        dsimp only [varItem]; omega
      · have : 0 < 8 ^ (Φ.clauses.length + i) := by positivity
        dsimp only [varItem]; omega
    · simp only [slackItems, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ⟨j, _, rfl | rfl⟩ <;> exact Nat.one_le_pow j 8 (by decide)
    · simp only [List.mem_singleton] at hd
      rw [hd]
      exact Nat.one_le_pow _ 8 (by decide)

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pcons {f : α → Bool} {g : α → List Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_cons
private lemma of_encode_eq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ by simpa [heq x] using M.outputsFun x }⟩

private lemma poly_encodeOctalDigit [Finite αΓ] {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeOctalDigit (f x)) := by
  let b0 := peq (pmod hf (pconst 2)) (pconst 1)
  let b1 := peq (pmod (pdiv hf (pconst 2)) (pconst 2)) (pconst 1)
  let b2 := peq (pmod (pdiv hf (pconst 4)) (pconst 2)) (pconst 1)
  exact pcons (pconst true) (pcons b0 (pcons (pconst true) (pcons b1
    (pcons (pconst true) (pcons b2 (pconst (eb := (id : List Bool → List Bool)) []))))))

private lemma poly_litOccurs [Finite αΓ] {fΦ : α → ThreeSATInstance} {fi fj : α → ℕ} (pol : Bool)
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBool (fun x ↦ litOccurs (fΦ x) (fi x) pol (fj x)) := by
  let hΦj := hΦ.prodMk hj
  let h1 := (peq (hΦj.comp computableInPolyTime_clauseLit1Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit1Pol).beq_bool (pconst pol))
  let h2 := (peq (hΦj.comp computableInPolyTime_clauseLit2Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit2Pol).beq_bool (pconst pol))
  let h3 := (peq (hΦj.comp computableInPolyTime_clauseLit3Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit3Pol).beq_bool (pconst pol))
  exact (h1.or h2).or h3

/-- `threeSATToSubsetSum` is computable in polynomial time from `encodeThreeSAT` to
`encodeSubsetSumTuple`. -/
theorem computableInPolyTime_threeSATToSubsetSum :
    ComputableInPolyTime encodeThreeSAT encodeSubsetSumTuple threeSATToSubsetSum := by
  let eid := (id : List Bool → List Bool)
  let encΦi := encodeProdList encodeThreeSAT unaryUnit
  let hVarEnc (pol : Bool) : ComputableInPolyTime encΦi eid (fun p : ThreeSATInstance × ℕ ↦
      (List.range (p.1.clauses.length + p.2)).flatMap
        (fun d ↦ encodeOctalDigit
          (if decide (d < p.1.clauses.length) && litOccurs p.1 p.2 pol d then 1 else 0)) ++
      [true, true, false, false]) := by
    have hcond := (plt psnd ((pfst.comp pfst).comp computableInPolyTime_numClauses_threeSAT)).and
      (poly_litOccurs pol (pfst.comp pfst) (pfst.comp psnd) psnd)
    have hdig := ComputableInPolyTime.ite hcond (pconst (eb := unaryUnit) 1) (pconst 0)
    have hbd := padd (pfst.comp computableInPolyTime_numClauses_threeSAT) psnd
    exact papp (hbd.build_flatMap_bool (poly_encodeOctalDigit hdig))
      (pconst [true, true, false, false])
  have hPart1 := computableInPolyTime_numVars_threeSAT.build_flatMap_bool
    (papp (hVarEnc true) (hVarEnc false))
  have hSlackOne : ComputableInPolyTime encΦi eid (fun p : ThreeSATInstance × ℕ ↦
      (List.range p.2).flatMap (fun _ ↦ encodeOctalDigit 0) ++ [true, true, false, false]) :=
    papp (psnd.build_flatMap_bool (pconst (eb := eid) (encodeOctalDigit 0)))
      (pconst [true, true, false, false])
  have hPart2 := computableInPolyTime_numClauses_threeSAT.build_flatMap_bool
    (papp hSlackOne hSlackOne)
  have hD := padd computableInPolyTime_numClauses_threeSAT computableInPolyTime_numVars_threeSAT
  have hTop := papp (hD.build_flatMap_bool (pconst (eb := eid) (encodeOctalDigit 0)))
    (pconst [true, true, false, false])
  have hBal2 := papp (hD.build_flatMap_bool (poly_encodeOctalDigit (ComputableInPolyTime.ite
      (plt psnd (pfst.comp computableInPolyTime_numClauses_threeSAT))
      (pconst 3) (pconst 1))))
    (pconst [true, true, false, false])
  refine of_encode_eq (papp hBal2 (papp (papp hPart1 hPart2) hTop)) fun Φ ↦ ?_
  rw [encodeSubsetSumTuple_def, threeSATToSubsetSum_eq]
  change encodeBinaryNatList
      ([balItem2 Φ] ++ ((varItems Φ ++ slackItems Φ) ++ [8 ^ (Φ.clauses.length + Φ.numVars)])) = _
  rw [encodeBinaryNatList_append, encodeBinaryNatList_append, encodeBinaryNatList_append]
  congr 1
  · rw [balItem2,
      encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega)]
    congr 1
    exact List.flatMap_congr fun d _ ↦ by by_cases hdm : d < Φ.clauses.length <;> simp [hdm]
  · congr 1
    · congr 1
      · rw [varItems, encodeBinaryNatList_flatMap]
        refine List.flatMap_congr fun i _ ↦ ?_
        rw [show [varItem Φ i true, varItem Φ i false] =
            [varItem Φ i true] ++ [varItem Φ i false] from rfl,
          encodeBinaryNatList_append,
          varItem_eq_base8Top Φ i true, varItem_eq_base8Top Φ i false,
          encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega),
          encodeBinaryNatList_singleton_base8Top _ _ (fun _ _ ↦ by split_ifs <;> omega)]
      · rw [slackItems, encodeBinaryNatList_flatMap]
        refine List.flatMap_congr fun j _ ↦ ?_
        have h8 : 8 ^ j = base8Top j (fun _ ↦ 0) := by simp [base8Top]
        rw [show [8 ^ j, 8 ^ j] = [8 ^ j] ++ [8 ^ j] from rfl, encodeBinaryNatList_append, h8,
          encodeBinaryNatList_singleton_base8Top j (fun _ ↦ 0) (fun _ _ ↦ by decide)]
    · have h8top : 8 ^ (Φ.clauses.length + Φ.numVars) =
          base8Top (Φ.clauses.length + Φ.numVars) (fun _ ↦ 0) := by simp [base8Top]
      rw [h8top, encodeBinaryNatList_singleton_base8Top _ (fun _ ↦ 0) (fun _ _ ↦ by decide)]

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `posSubsetSumLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_posSubsetSum :
    PolyTimeManyOneReducible encodeThreeSAT encodeSubsetSumTuple
      threeSATLanguage posSubsetSumLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToSubsetSum, computableInPolyTime_threeSATToSubsetSum,
     fun Φ ↦ (threeSATToSubsetSum_mem_posSubsetSumLanguage_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `subsetSumLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_subsetSum :
    PolyTimeManyOneReducible encodeThreeSAT encodeSubsetSumTuple
      threeSATLanguage subsetSumLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToSubsetSum, computableInPolyTime_threeSATToSubsetSum,
     fun Φ ↦ (threeSATToSubsetSum_mem_subsetSumLanguage_iff Φ).symm⟩

/-- `posSubsetSumLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSubsetSumTuple`. -/
theorem posSubsetSumLanguage_isNPHard : IsNPHard encodeSubsetSumTuple posSubsetSumLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_posSubsetSum

/-- `subsetSumLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSubsetSumTuple`. -/
theorem subsetSumLanguage_isNPHard : IsNPHard encodeSubsetSumTuple subsetSumLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_subsetSum

end PolyCombinators

end ThreeSATToSubsetSum

end Papers.arxiv_2408_13834
