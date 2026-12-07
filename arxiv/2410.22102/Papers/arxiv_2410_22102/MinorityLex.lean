module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CSP.Affine
public import Papers.arxiv_2410_22102.Encoding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Boolean Minority — GF(2) RREF and Reduced `lex` Gröbner Basis

This module formalizes Boolean parity compilation, executable reduced-row-echelon-form (RREF)
Gaussian elimination over `GF(2)`, and Section 3.1 (`sec:GBlex`) of Arpitha P. Bharathi and
Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual Discriminator*
(`arXiv:2410.22102`):

1. Compilation of any Boolean minority-closed constraint language `Γ` into affine parity equations
   over `GF(2)` via `Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem`, followed by
   executable RREF Gaussian elimination (`gf2RREFPivots`, `pivotsToVarExpr`).
2. Regular-arithmetic lifting `regLift` / `regLiftESym` (`eq:mod2regexpansion`) and RREF
   polynomials `rrefPoly` (`eq:R'_i`), Example 3.2 (`ex:min1`), Lemma 3.3 (`lemma:Groebnerlex`,
   both for arbitrary pivot sets `lemma_groebner_lex_rref` and leading pivots `lemma_groebner_lex`),
   and Example 3.4 (`example_groebner_lex_three_vars`).

## Main definitions

* `Papers.arxiv_2410_22102.gf2RREFPivots`, `Papers.arxiv_2410_22102.pivotsToVarExpr`,
  `Papers.arxiv_2410_22102.compileMinorityEqs`: executable `GF(2)` RREF compilation.
* `Papers.arxiv_2410_22102.whChar`, `Papers.arxiv_2410_22102.regLift`,
  `Papers.arxiv_2410_22102.regLiftESym`, `Papers.arxiv_2410_22102.rrefPoly`,
  `Papers.arxiv_2410_22102.lexBasisOfRREF`: Section 3.1 regular-arithmetic polynomials and `lex`
  Gröbner basis `G₁`.

## Main results

* `Papers.arxiv_2410_22102.gf2RREFPivots_spec`: exact soundness and completeness of `GF(2)` RREF.
* `Papers.arxiv_2410_22102.regLift_eq_regLiftESym`: identity between the Walsh–Hadamard and
  elementary-symmetric forms of (`eq:mod2regexpansion`).
* `Papers.arxiv_2410_22102.lemma_groebner_lex_rref` and
  `Papers.arxiv_2410_22102.lemma_groebner_lex`: Lemma 3.3 (`lemma:Groebnerlex`).
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open scoped _root_.MonomialOrder

/-! ### Boolean parity compilation and executable GF(2) RREF Gaussian elimination -/

section GF2RREF

/-- A parity equation `⨁_{j : mask[j]} x_j = rhs` represented by a Boolean mask and RHS bit. -/
abbrev BVRow : Type := List Bool × Bool

/-- Coordinatewise XOR of two Boolean masks. -/
@[expose]
def xorBits (a b : List Bool) : List Bool :=
  (a.zip b).map fun p ↦ xor p.1 p.2

/-- Map-over-zip characterization of `xorBits`. -/
theorem xorBits_eq_map_zip (a b : List Bool) :
    xorBits a b = (a.zip b).map fun p ↦ xor p.1 p.2 := rfl

/-- The all-`false` mask of length `n`. -/
@[expose]
def zeroBits (n : ℕ) : List Bool :=
  List.replicate n false

/-- `zeroBits n` equals `List.replicate n false`. -/
theorem zeroBits_eq_replicate (n : ℕ) : zeroBits n = List.replicate n false := rfl

/-- The `j`-th standard unit mask of length `n`. -/
@[expose]
def unitBits (n j : ℕ) : List Bool :=
  (List.range n).map fun k ↦ decide (k = j)

/-- Range-map characterization of `unitBits n j`. -/
theorem unitBits_eq_map_range (n j : ℕ) :
    unitBits n j = (List.range n).map fun k ↦ decide (k = j) := rfl

/-- Evaluate the parity `⨁_{k : mask[k] = true} x k` of a Boolean mask at `x : ℕ → Bool`. -/
@[expose]
def evalBits (mask : List Bool) (x : ℕ → Bool) : Bool :=
  (mask.zipIdx.map fun p ↦ p.1 && x p.2).foldl xor false

/-- First index `p` with `mask[p] = true`, or `none` if `mask` is all-`false`. -/
@[expose]
def firstTrueIdx (mask : List Bool) : Option ℕ :=
  (mask.zipIdx.find? fun p ↦ p.1).map Prod.snd

private theorem foldl_xor_init (l : List Bool) (init : Bool) :
    l.foldl xor init = xor init (l.foldl xor false) := by
  induction l generalizing init with
  | nil => simp
  | cons b _ ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init b), ih b, Bool.xor_assoc]

private theorem evalBits_go (mask : List Bool) (k : ℕ) (x : ℕ → Bool) :
    ((mask.zipIdx k).map fun p ↦ p.1 && x p.2).foldl xor false =
      match mask with
      | [] => false
      | b :: bs =>
          xor (b && x k) (((bs.zipIdx (k + 1)).map fun p ↦ p.1 && x p.2).foldl xor false) := by
  cases mask with
  | nil => rfl
  | cons _ _ =>
    simp only [List.zipIdx_cons, List.map_cons, List.foldl_cons, Bool.false_xor]
    exact foldl_xor_init _ _

/-- Length of `xorBits a b` when both masks have length `n`. -/
theorem length_xorBits {a b : List Bool} {n : ℕ} (ha : a.length = n) (hb : b.length = n) :
    (xorBits a b).length = n := by
  simp [xorBits, ha, hb]

/-- Bit lookup in `xorBits a b`. -/
theorem getD_xorBits {a b : List Bool} (hlen : a.length = b.length) (k : ℕ) :
    (xorBits a b).getD k false = xor (a.getD k false) (b.getD k false) := by
  induction a generalizing b k with
  | nil =>
    cases b with
    | nil => simp [xorBits]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      cases k with
      | zero => simp [xorBits]
      | succ k => simpa [xorBits] using ih (Nat.succ.inj hlen) k

/-- Parity linearity: `evalBits (xorBits a b) x = xor (evalBits a x) (evalBits b x)`. -/
theorem evalBits_xorBits {a b : List Bool} (hlen : a.length = b.length) (x : ℕ → Bool) :
    evalBits (xorBits a b) x = xor (evalBits a x) (evalBits b x) := by
  have haux : ∀ (u v : List Bool) (k : ℕ), u.length = v.length →
      (((xorBits u v).zipIdx k).map fun p ↦ p.1 && x p.2).foldl xor false =
        xor (((u.zipIdx k).map fun p ↦ p.1 && x p.2).foldl xor false)
            (((v.zipIdx k).map fun p ↦ p.1 && x p.2).foldl xor false) := by
    intro u; induction u with
    | nil => intro v _ h; cases v <;> simp_all [xorBits]
    | cons a as ih =>
      intro v k h; cases v with
      | nil => simp at h
      | cons b bs =>
        have hstep := ih bs (k + 1) (Nat.succ.inj h)
        have hcons : xorBits (a :: as) (b :: bs) = xor a b :: xorBits as bs := rfl
        rw [hcons, evalBits_go (xor a b :: xorBits as bs) k x,
          evalBits_go (a :: as) k x, evalBits_go (b :: bs) k x]; dsimp only; rw [hstep]
        generalize (((as.zipIdx (k + 1)).map fun p ↦ p.1 && x p.2).foldl xor false) = ra
        generalize (((bs.zipIdx (k + 1)).map fun p ↦ p.1 && x p.2).foldl xor false) = rb
        cases a <;> cases b <;> cases x k <;> cases ra <;> cases rb <;> rfl
  exact haux a b 0 hlen

/-- Evaluating `zeroBits n` always gives `false`. -/
@[simp]
theorem evalBits_zeroBits (n : ℕ) (x : ℕ → Bool) : evalBits (zeroBits n) x = false := by
  have haux : ∀ m k, (((List.replicate m false).zipIdx k).map fun p ↦ p.1 && x p.2).foldl
      xor false = false := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      intro k; rw [List.replicate_succ, evalBits_go (false :: List.replicate m false) k x]
      dsimp only; rw [ih (k + 1)]; rfl
  exact haux n 0

/-- Bit lookup in `unitBits n j`. -/
theorem getD_unitBits (n j k : ℕ) :
    (unitBits n j).getD k false = decide (k < n ∧ k = j) := by
  by_cases hk : k < n
  · simp [unitBits, List.getD_eq_getElem?_getD, hk]
  · have hnone : (unitBits n j)[k]? = none := List.getElem?_eq_none (by simp [unitBits]; omega)
    simp [List.getD_eq_getElem?_getD, hnone, hk]

/-- Evaluating `unitBits n j` for `j < n` returns `x j`. -/
theorem evalBits_unitBits {n j : ℕ} (hj : j < n) (x : ℕ → Bool) :
    evalBits (unitBits n j) x = x j := by
  have haux : ∀ (l : List ℕ) (k : ℕ), (∀ (idx : ℕ) (hi : idx < l.length), l[idx]'hi = k + idx) →
      (((l.map fun u ↦ decide (u = j)).zipIdx k).map fun p ↦ p.1 && x p.2).foldl xor false =
        if j ∈ l then x j else false := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      intro k hidx; obtain rfl : a = k := hidx 0 (by simp)
      have has_idx : ∀ (idx : ℕ) (hi : idx < as.length), as[idx]'hi = (a + 1) + idx :=
        fun idx hi ↦ by
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hidx (idx + 1) (Nat.succ_lt_succ hi)
      have hnot : a = j → j ∉ as := by
        rintro rfl hmem; obtain ⟨idx, hi, _⟩ := List.getElem_of_mem hmem
        have := has_idx idx hi; omega
      rw [List.map_cons, evalBits_go (decide (a = j) :: as.map fun u ↦ decide (u = j)) a x]
      dsimp only; rw [ih (a + 1) has_idx]
      by_cases hkj : a = j
      · subst hkj; simp [hnot rfl]
      · simp [hkj, Ne.symm hkj]
  simpa [evalBits, unitBits, List.mem_range, hj] using haux (List.range n) 0 (fun _ _ ↦ by simp)

/-- Specification of `firstTrueIdx mask`. -/
theorem firstTrueIdx_spec (mask : List Bool) :
    (firstTrueIdx mask = none →
      ∀ k, mask.getD k false = false ∧ evalBits mask = fun _ ↦ false) ∧
    (∀ p, firstTrueIdx mask = some p →
      p < mask.length ∧ mask.getD p false = true ∧ ∀ j < p, mask.getD j false = false) := by
  have haux : ∀ (m : List Bool) (off : ℕ),
      ((m.zipIdx off).find? (fun q : Bool × ℕ ↦ q.1) = none →
        (∀ idx, m.getD idx false = false) ∧
        ∀ x : ℕ → Bool, (((m.zipIdx off).map fun q ↦ q.1 && x q.2).foldl xor false) = false) ∧
      (∀ b p, (m.zipIdx off).find? (fun q : Bool × ℕ ↦ q.1) = some (b, p) →
        off ≤ p ∧ p - off < m.length ∧ m.getD (p - off) false = true ∧
        ∀ j < p - off, m.getD j false = false) := by
    intro m
    induction m with
    | nil =>
      intro off
      refine ⟨fun _ ↦ ⟨fun _ ↦ by simp, fun _ ↦ rfl⟩, fun _ _ h ↦ by simp at h⟩
    | cons a as ih =>
      intro off
      cases a
      · obtain ⟨hn, hs⟩ := ih (off + 1)
        refine ⟨fun h ↦ ?_, fun b p h ↦ ?_⟩
        · simp only [List.zipIdx_cons, List.find?_cons] at h
          refine ⟨fun idx ↦ ?_, fun x ↦ ?_⟩
          · cases idx with
            | zero => rfl
            | succ idx => exact (hn h).1 idx
          · rw [evalBits_go (false :: as) off x]
            dsimp only
            rw [(hn h).2 x]
            rfl
        · simp only [List.zipIdx_cons, List.find?_cons] at h
          obtain ⟨hle, hlt, htrue, hprev⟩ := hs b p h
          have hpos : p - off = (p - (off + 1)) + 1 := by omega
          refine ⟨by omega, by simp; omega, ?_, fun j hj ↦ ?_⟩
          · rw [hpos]; exact htrue
          · cases j with
            | zero => rfl
            | succ j => exact hprev j (by omega)
      · simp only [List.zipIdx_cons, List.find?_cons]
        refine ⟨fun h ↦ by simp at h, fun b p h ↦ ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨le_rfl, by simp, by simp, fun j hj ↦ by simp at hj⟩
  obtain ⟨hn, hs⟩ := haux mask 0
  refine ⟨fun h k ↦ ?_, fun p h ↦ ?_⟩
  · simp only [firstTrueIdx, Option.map_eq_none_iff] at h
    exact ⟨(hn h).1 k, funext (hn h).2⟩
  · simp only [firstTrueIdx, Option.map_eq_some_iff] at h
    obtain ⟨⟨b, p'⟩, hf, rfl⟩ := h
    obtain ⟨_, hlt, htrue, hprev⟩ := hs b p' hf
    simpa using ⟨hlt, htrue, hprev⟩

/-- Eliminate existing RREF pivots from a single candidate parity row `row`. -/
@[expose]
def gf2ReduceByPivots (n : ℕ) (pivots : List (ℕ × BVRow)) (row : BVRow) : BVRow :=
  pivots.foldl
    (fun cur piv ↦
      if cur.1.getD piv.1 false then
        (xorBits (xorBits cur.1 (unitBits n piv.1)) piv.2.1, xor cur.2 piv.2.2)
      else cur)
    row

/-- Insert one parity equation `row` into an incremental RREF pivot table over `n` variables. -/
@[expose]
def gf2InsertRow (n : ℕ) (st : Option (List (ℕ × BVRow))) (row : BVRow) :
    Option (List (ℕ × BVRow)) :=
  match st with
  | none => none
  | some pivots =>
      let red := gf2ReduceByPivots n pivots row
      match firstTrueIdx red.1 with
      | none => if red.2 then none else some pivots
      | some p =>
          let supp := xorBits red.1 (unitBits n p)
          let α := red.2
          let pivots' := pivots.map fun qr ↦
            if qr.2.1.getD p false then
              (qr.1, (xorBits (xorBits qr.2.1 (unitBits n p)) supp, xor qr.2.2 α))
            else qr
          some ((p, (supp, α)) :: pivots')

/-- Action of `gf2InsertRow n` on a consistent pivot table `some pivots`. -/
theorem gf2InsertRow_some (n : ℕ) (pivots : List (ℕ × BVRow)) (row : BVRow) :
    gf2InsertRow n (some pivots) row =
      let red := gf2ReduceByPivots n pivots row
      match firstTrueIdx red.1 with
      | none => if red.2 then none else some pivots
      | some p =>
          let supp := xorBits red.1 (unitBits n p)
          let α := red.2
          let pivots' := pivots.map fun qr ↦
            if qr.2.1.getD p false then
              (qr.1, (xorBits (xorBits qr.2.1 (unitBits n p)) supp, xor qr.2.2 α))
            else qr
          some ((p, (supp, α)) :: pivots') := rfl

/-- Compute the RREF pivot table of a list of parity equations on `n` variables (`none` iff
inconsistent). -/
@[expose]
def gf2RREFPivots (n : ℕ) (eqs : List BVRow) : Option (List (ℕ × BVRow)) :=
  eqs.foldl (gf2InsertRow n) (some [])

/-- Convert an RREF pivot table into the length-`n` variable-expression table `varExpr`, mapping
each pivot `p` to `(supp_p, α_p)` and each free variable `j` to `(unitBits n j, false)`. -/
@[expose]
def pivotsToVarExpr (n : ℕ) (pivots : List (ℕ × BVRow)) : List BVRow :=
  (List.range n).map fun i ↦
    match pivots.find? (fun pr ↦ decide (pr.1 = i)) with
    | some pr => pr.2
    | none => (unitBits n i, false)

/-- Range-map characterization of `pivotsToVarExpr`. -/
theorem pivotsToVarExpr_eq_map_range (n : ℕ) (pivots : List (ℕ × BVRow)) :
    pivotsToVarExpr n pivots =
      (List.range n).map fun i ↦
        match pivots.find? (fun pr ↦ decide (pr.1 = i)) with
        | some pr => pr.2
        | none => (unitBits n i, false) := rfl

/-- Well-formedness invariant of an RREF pivot table on `n` variables. -/
structure IsRREFPivotTable (n : ℕ) (pivots : List (ℕ × BVRow)) : Prop where
  /-- Distinct pivot indices. -/
  nodup : (pivots.map Prod.fst).Nodup
  /-- Every pivot index is `< n`. -/
  pivot_lt : ∀ pr ∈ pivots, pr.1 < n
  /-- Every support mask has length `n`. -/
  supp_len : ∀ pr ∈ pivots, pr.2.1.length = n
  /-- Every true entry `j` of a pivot `p`'s support satisfies `p < j`. -/
  supp_gt : ∀ pr ∈ pivots, ∀ j ≤ pr.1, pr.2.1.getD j false = false
  /-- No pivot variable occurs in any pivot's support mask (full RREF). -/
  supp_no_pivot : ∀ pr ∈ pivots, ∀ q ∈ pivots, pr.2.1.getD q.1 false = false

/-- An assignment `x : ℕ → Bool` satisfies an RREF pivot table if `x p = α_p ⊕ ⨁_{j ∈ supp_p} x_j`
for every `(p, (supp_p, α_p)) ∈ pivots`. -/
@[expose]
def SatisfiesPivots (pivots : List (ℕ × BVRow)) (x : ℕ → Bool) : Prop :=
  ∀ pr ∈ pivots, x pr.1 = xor pr.2.2 (evalBits pr.2.1 x)

private theorem gf2ReduceByPivots_spec {n : ℕ} {pivots : List (ℕ × BVRow)}
    (hpiv : IsRREFPivotTable n pivots) {row : BVRow} (hrow : row.1.length = n) :
    let red := gf2ReduceByPivots n pivots row
    red.1.length = n ∧
      (∀ q ∈ pivots, red.1.getD q.1 false = false) ∧
      (∀ x : ℕ → Bool, SatisfiesPivots pivots x →
        (evalBits red.1 x = red.2 ↔ evalBits row.1 x = row.2)) := by
  have haux : ∀ (rem : List (ℕ × BVRow)) (cur : BVRow),
      (∀ pr ∈ rem, pr ∈ pivots) → cur.1.length = n →
      (∀ q ∈ pivots, q ∉ rem → cur.1.getD q.1 false = false) →
      let red := gf2ReduceByPivots n rem cur
      red.1.length = n ∧
        (∀ q ∈ pivots, red.1.getD q.1 false = false) ∧
        (∀ x : ℕ → Bool, SatisfiesPivots pivots x →
          (evalBits red.1 x = red.2 ↔ evalBits cur.1 x = cur.2)) := by
    intro rem
    induction rem with
    | nil =>
      intro cur _ hlen hclr
      exact ⟨hlen, fun q hq ↦ hclr q hq (by simp), fun _ _ ↦ Iff.rfl⟩
    | cons pr prs ih =>
      intro cur hsub hlen hclr
      have hpr_mem : pr ∈ pivots := hsub pr List.mem_cons_self
      have hpr_lt : pr.1 < n := hpiv.pivot_lt pr hpr_mem
      have hpr_len : pr.2.1.length = n := hpiv.supp_len pr hpr_mem
      have hu_len : (unitBits n pr.1).length = n := by simp [unitBits]
      let nxt : BVRow :=
        if cur.1.getD pr.1 false then
          (xorBits (xorBits cur.1 (unitBits n pr.1)) pr.2.1, xor cur.2 pr.2.2)
        else cur
      have hnxt_len : nxt.1.length = n := by
        dsimp only [nxt]
        split_ifs
        · exact length_xorBits (length_xorBits hlen hu_len) hpr_len
        · exact hlen
      have hnxt_clr : ∀ q ∈ pivots, q ∉ prs → nxt.1.getD q.1 false = false := by
        intro q hq hqnot
        dsimp only [nxt]
        split_ifs with hc
        · rw [getD_xorBits ((length_xorBits hlen hu_len).trans hpr_len.symm),
            getD_xorBits (hlen.trans hu_len.symm), hpiv.supp_no_pivot pr hpr_mem q hq,
            Bool.xor_false, getD_unitBits]
          by_cases hqp : q.1 = pr.1
          · rw [hqp, hc]; simp [hpr_lt]
          · have hqne : q ≠ pr := fun h ↦ hqp (congrArg Prod.fst h)
            have hqnot' : q ∉ pr :: prs := fun h ↦ (List.mem_cons.1 h).elim hqne hqnot
            rw [hclr q hq hqnot']
            simp [hqp]
        · by_cases hqp : q = pr
          · subst hqp
            exact Bool.eq_false_iff.2 hc
          · exact hclr q hq fun h ↦ (List.mem_cons.1 h).elim hqp hqnot
      have hnxt_eq : ∀ x : ℕ → Bool, SatisfiesPivots pivots x →
          (evalBits nxt.1 x = nxt.2 ↔ evalBits cur.1 x = cur.2) := by
        intro x hsat
        dsimp only [nxt]
        split_ifs
        · dsimp only
          rw [evalBits_xorBits ((length_xorBits hlen hu_len).trans hpr_len.symm),
            evalBits_xorBits (hlen.trans hu_len.symm), evalBits_unitBits hpr_lt,
            hsat pr hpr_mem]
          generalize evalBits cur.1 x = a
          generalize cur.2 = b
          generalize pr.2.2 = c
          generalize evalBits pr.2.1 x = d
          cases a <;> cases b <;> cases c <;> cases d <;> decide
        · exact Iff.rfl
      obtain ⟨h1, h2, h3⟩ := ih nxt (fun r hr ↦ hsub r (List.mem_cons_of_mem pr hr))
        hnxt_len hnxt_clr
      exact ⟨h1, h2, fun x hsat ↦ (h3 x hsat).trans (hnxt_eq x hsat)⟩
  exact haux pivots row (fun _ h ↦ h) hrow fun _ hq hnot ↦ absurd hq hnot

private theorem gf2InsertRow_spec {n : ℕ} {pivots : List (ℕ × BVRow)}
    (hpiv : IsRREFPivotTable n pivots) {row : BVRow} (hrow : row.1.length = n) :
    match gf2InsertRow n (some pivots) row with
    | none => ¬ ∃ x : ℕ → Bool, SatisfiesPivots pivots x ∧ evalBits row.1 x = row.2
    | some pivots' =>
        IsRREFPivotTable n pivots' ∧
          pivots'.length ≤ pivots.length + 1 ∧
          ∀ x : ℕ → Bool, SatisfiesPivots pivots' x ↔
            (SatisfiesPivots pivots x ∧ evalBits row.1 x = row.2) := by
  obtain ⟨hred_len, hred_clr, hred_iff⟩ := gf2ReduceByPivots_spec hpiv hrow
  set red := gf2ReduceByPivots n pivots row with hred_def
  obtain ⟨hft_none, hft_some⟩ := firstTrueIdx_spec red.1
  dsimp only [gf2InsertRow]
  rw [← hred_def]
  cases hft : firstTrueIdx red.1 with
  | none =>
    have hev0 : ∀ x, evalBits red.1 x = false := fun x ↦ congrFun (hft_none hft 0).2 x
    cases hr2 : red.2
    · simp only [Bool.false_eq_true, ite_false]
      refine ⟨hpiv, Nat.le_succ _, fun x ↦ ⟨fun hs ↦ ⟨hs, ?_⟩, And.left⟩⟩
      exact (hred_iff x hs).1 (by rw [hev0, hr2])
    · simp only [ite_true]
      rintro ⟨x, hs, hrx⟩
      have := (hred_iff x hs).2 hrx
      rw [hev0, hr2] at this
      cases this
  | some p =>
    dsimp only
    obtain ⟨hp_lt', hp_true, hp_prev⟩ := hft_some p hft
    have hp_lt : p < n := hred_len ▸ hp_lt'
    have hp_not_piv : p ∉ pivots.map Prod.fst := by
      intro hmem
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hmem
      have := hred_clr q hq
      rw [hp_true] at this
      cases this
    have hu_len : (unitBits n p).length = n := by simp [unitBits]
    let supp := xorBits red.1 (unitBits n p)
    let α := red.2
    have hsupp_len : supp.length = n := length_xorBits hred_len hu_len
    have hsupp_gt : ∀ j ≤ p, supp.getD j false = false := by
      intro j hj
      rw [getD_xorBits (hred_len.trans hu_len.symm), getD_unitBits]
      rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [hp_prev j hlt]; simp [ne_of_lt hlt]
      · rw [hp_true]; simp [hp_lt]
    have hsupp_nopiv : ∀ q ∈ pivots, supp.getD q.1 false = false := by
      intro q hq
      have hqp : q.1 ≠ p := fun h ↦ hp_not_piv (h ▸ List.mem_map_of_mem hq)
      rw [getD_xorBits (hred_len.trans hu_len.symm), hred_clr q hq, getD_unitBits]
      simp [hqp]
    let upd : ℕ × BVRow → ℕ × BVRow := fun qr ↦
      if qr.2.1.getD p false then
        (qr.1, (xorBits (xorBits qr.2.1 (unitBits n p)) supp, xor qr.2.2 α))
      else qr
    have hfst_map : (pivots.map upd).map Prod.fst = pivots.map Prod.fst := by
      rw [List.map_map]
      refine List.map_congr_left fun qr _ ↦ ?_
      dsimp only [Function.comp_def, upd]
      split_ifs <;> rfl
    have hrref' : IsRREFPivotTable n ((p, (supp, α)) :: pivots.map upd) := by
      refine ⟨List.nodup_cons.2 ⟨by rwa [hfst_map], hfst_map ▸ hpiv.nodup⟩, ?_, ?_, ?_, ?_⟩
      · intro pr hpr
        rcases List.mem_cons.1 hpr with rfl | hpr'
        · exact hp_lt
        · obtain ⟨qr, hqr, rfl⟩ := List.mem_map.1 hpr'
          have : (upd qr).1 = qr.1 := by dsimp [upd]; split_ifs <;> rfl
          rw [this]; exact hpiv.pivot_lt qr hqr
      · intro pr hpr
        rcases List.mem_cons.1 hpr with rfl | hpr'
        · exact hsupp_len
        · obtain ⟨qr, hqr, rfl⟩ := List.mem_map.1 hpr'
          dsimp only [upd]
          split_ifs
          · exact length_xorBits (length_xorBits (hpiv.supp_len qr hqr) hu_len) hsupp_len
          · exact hpiv.supp_len qr hqr
      · intro pr hpr j hj
        rcases List.mem_cons.1 hpr with rfl | hpr'
        · exact hsupp_gt j hj
        · obtain ⟨qr, hqr, rfl⟩ := List.mem_map.1 hpr'
          have hupd1 : (upd qr).1 = qr.1 := by dsimp [upd]; split_ifs <;> rfl
          rw [hupd1] at hj
          dsimp only [upd]
          split_ifs with hqp
          · have hqr_lt_p : qr.1 < p := by
              by_contra hge
              have := hpiv.supp_gt qr hqr p (not_lt.1 hge)
              rw [hqp] at this; cases this
            have hjl : qr.2.1.length = n := hpiv.supp_len qr hqr
            rw [getD_xorBits ((length_xorBits hjl hu_len).trans hsupp_len.symm),
              getD_xorBits (hjl.trans hu_len.symm), hpiv.supp_gt qr hqr j hj,
              hsupp_gt j (hj.trans hqr_lt_p.le), getD_unitBits]
            have hjp : j ≠ p := ne_of_lt (lt_of_le_of_lt hj hqr_lt_p)
            simp [hjp]
          · exact hpiv.supp_gt qr hqr j hj
      · intro pr hpr q hq
        have hq_cases : q.1 = p ∨ ∃ q₀ ∈ pivots, q.1 = q₀.1 := by
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact Or.inl rfl
          · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq'
            exact Or.inr ⟨q₀, hq₀, by dsimp [upd]; split_ifs <;> rfl⟩
        rcases List.mem_cons.1 hpr with rfl | hpr'
        · rcases hq_cases with hqp | ⟨q₀, hq₀, hqq⟩
          · rw [hqp]; exact hsupp_gt p le_rfl
          · rw [hqq]; exact hsupp_nopiv q₀ hq₀
        · obtain ⟨qr, hqr, rfl⟩ := List.mem_map.1 hpr'
          have hjl : qr.2.1.length = n := hpiv.supp_len qr hqr
          dsimp only [upd]
          split_ifs with hqp
          · rw [getD_xorBits ((length_xorBits hjl hu_len).trans hsupp_len.symm),
              getD_xorBits (hjl.trans hu_len.symm), getD_unitBits]
            rcases hq_cases with hqeq | ⟨q₀, hq₀, hqq⟩
            · rw [hqeq, hqp, hsupp_gt p le_rfl]; simp [hp_lt]
            · have hne : q₀.1 ≠ p := fun h ↦ hp_not_piv (h ▸ List.mem_map_of_mem hq₀)
              rw [hqq, hpiv.supp_no_pivot qr hqr q₀ hq₀, hsupp_nopiv q₀ hq₀]
              simp [hne]
          · rcases hq_cases with hqeq | ⟨q₀, hq₀, hqq⟩
            · rw [hqeq]; exact Bool.eq_false_iff.2 hqp
            · rw [hqq]; exact hpiv.supp_no_pivot qr hqr q₀ hq₀
    refine ⟨hrref', by simp, fun x ↦ ?_⟩
    have hp_eq : x p = xor α (evalBits supp x) ↔ evalBits red.1 x = red.2 := by
      have hev : evalBits supp x = xor (evalBits red.1 x) (x p) := by
        rw [evalBits_xorBits (hred_len.trans hu_len.symm), evalBits_unitBits hp_lt]
      rw [hev]
      dsimp only [α]
      generalize x p = a
      generalize red.2 = b
      generalize evalBits red.1 x = c
      cases a <;> cases b <;> cases c <;> decide
    have hupd_eq : ∀ qr ∈ pivots, x p = xor α (evalBits supp x) →
        (x (upd qr).1 = xor (upd qr).2.2 (evalBits (upd qr).2.1 x) ↔
          x qr.1 = xor qr.2.2 (evalBits qr.2.1 x)) := by
      intro qr hqr hxp
      have hjl : qr.2.1.length = n := hpiv.supp_len qr hqr
      dsimp only [upd]
      split_ifs
      · rw [evalBits_xorBits ((length_xorBits hjl hu_len).trans hsupp_len.symm),
          evalBits_xorBits (hjl.trans hu_len.symm), evalBits_unitBits hp_lt, hxp]
        dsimp only
        generalize x qr.1 = a
        generalize qr.2.2 = b
        generalize α = c
        generalize evalBits qr.2.1 x = d
        generalize evalBits supp x = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
      · exact Iff.rfl
    constructor
    · intro hsat'
      have hxp : x p = xor α (evalBits supp x) := hsat' (p, (supp, α)) List.mem_cons_self
      have hsat : SatisfiesPivots pivots x := fun qr hqr ↦
        (hupd_eq qr hqr hxp).1 (hsat' (upd qr) (List.mem_cons_of_mem _ (List.mem_map_of_mem hqr)))
      exact ⟨hsat, (hred_iff x hsat).1 (hp_eq.1 hxp)⟩
    · rintro ⟨hsat, hrx⟩
      have hxp : x p = xor α (evalBits supp x) := hp_eq.2 ((hred_iff x hsat).2 hrx)
      intro pr hpr
      rcases List.mem_cons.1 hpr with rfl | hpr'
      · exact hxp
      · obtain ⟨qr, hqr, rfl⟩ := List.mem_map.1 hpr'
        exact (hupd_eq qr hqr hxp).2 (hsat qr hqr)

/-- Full soundness of `gf2RREFPivots n eqs`: returns `none` iff no `x : ℕ → Bool` satisfies `eqs`,
and returns `some pivots` with `IsRREFPivotTable n pivots`, `pivots.length ≤ n`, and exact
solution equivalence otherwise. -/
theorem gf2RREFPivots_spec (n : ℕ) (eqs : List BVRow) (heqs : ∀ e ∈ eqs, e.1.length = n) :
    (gf2RREFPivots n eqs = none →
      ¬ ∃ x : ℕ → Bool, ∀ e ∈ eqs, evalBits e.1 x = e.2) ∧
    (∀ pivots, gf2RREFPivots n eqs = some pivots →
      IsRREFPivotTable n pivots ∧ pivots.length ≤ n ∧
      ∀ x : ℕ → Bool, SatisfiesPivots pivots x ↔ ∀ e ∈ eqs, evalBits e.1 x = e.2) := by
  have hcard : ∀ pivots : List (ℕ × BVRow), IsRREFPivotTable n pivots → pivots.length ≤ n := by
    intro pivots hp
    classical
    have hnd := hp.nodup
    have hsub : (pivots.map Prod.fst).toFinset ⊆ Finset.range n := fun i hi ↦ by
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      exact Finset.mem_range.2 (hp.pivot_lt pr hpr)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at hle
    exact hle
  have haux : ∀ (rest : List BVRow) (st : Option (List (ℕ × BVRow))),
      (∀ e ∈ rest, e.1.length = n) →
      (∀ pivots, st = some pivots → IsRREFPivotTable n pivots) →
      (rest.foldl (gf2InsertRow n) st = none →
        ¬ ∃ x : ℕ → Bool, (∃ p, st = some p ∧ SatisfiesPivots p x) ∧
          ∀ e ∈ rest, evalBits e.1 x = e.2) ∧
      (∀ pivots', rest.foldl (gf2InsertRow n) st = some pivots' →
        ∃ pivots, st = some pivots ∧ IsRREFPivotTable n pivots' ∧
          ∀ x : ℕ → Bool, SatisfiesPivots pivots' x ↔
            (SatisfiesPivots pivots x ∧ ∀ e ∈ rest, evalBits e.1 x = e.2)) := by
    intro rest
    induction rest with
    | nil =>
      intro st _ hst
      cases st with
      | none => exact ⟨by simp, fun _ h ↦ by simp at h⟩
      | some p =>
        refine ⟨fun h ↦ by simp at h, fun p' h ↦ ?_⟩
        simp only [List.foldl_nil, Option.some.injEq] at h
        subst h
        exact ⟨p, rfl, hst p rfl, fun _ ↦ by simp⟩
    | cons e es ih =>
      intro st hrest hst
      cases st with
      | none =>
        have hnone : ∀ l : List BVRow, l.foldl (gf2InsertRow n) none = none := by
          intro l; induction l <;> simp_all [gf2InsertRow]
        exact ⟨by simp, fun _ h ↦ by rw [List.foldl_cons, gf2InsertRow, hnone] at h; cases h⟩
      | some p =>
        have hp : IsRREFPivotTable n p := hst p rfl
        have hstep := gf2InsertRow_spec hp (hrest e List.mem_cons_self)
        have hes : ∀ e' ∈ es, e'.1.length = n :=
          fun e' he' ↦ hrest e' (List.mem_cons_of_mem e he')
        cases h1 : gf2InsertRow n (some p) e with
        | none =>
          rw [h1] at hstep
          have hnone : ∀ l : List BVRow, l.foldl (gf2InsertRow n) none = none := by
            intro l; induction l <;> simp_all [gf2InsertRow]
          refine ⟨fun _ ⟨x, ⟨p₀, hp₀, hsp⟩, hall⟩ ↦ ?_,
            fun _ h ↦ by rw [List.foldl_cons, h1, hnone] at h; cases h⟩
          cases hp₀
          exact hstep ⟨x, hsp, hall e List.mem_cons_self⟩
        | some p₁ =>
          rw [h1] at hstep
          obtain ⟨hp₁, _, hiff₁⟩ := hstep
          obtain ⟨hnone, hsome⟩ := ih (some p₁) hes (fun q hq ↦ by cases hq; exact hp₁)
          rw [List.foldl_cons, h1]
          refine ⟨fun hn ⟨x, ⟨p₀, hp₀, hsp⟩, hall⟩ ↦ ?_, fun p' hp' ↦ ?_⟩
          · cases hp₀
            exact hnone hn ⟨x, ⟨p₁, rfl, (hiff₁ x).2 ⟨hsp, hall e List.mem_cons_self⟩⟩,
              fun e' he' ↦ hall e' (List.mem_cons_of_mem e he')⟩
          · obtain ⟨q, hq, hp'r, hiff₂⟩ := hsome p' hp'
            cases hq
            refine ⟨p, rfl, hp'r, fun x ↦ ?_⟩
            rw [hiff₂ x, hiff₁ x]
            simp [and_assoc]
  have h0 : IsRREFPivotTable n [] := ⟨.nil, by simp, by simp, by simp, by simp⟩
  obtain ⟨hn, hs⟩ := haux eqs (some []) heqs (fun q hq ↦ by cases hq; exact h0)
  refine ⟨fun h ⟨x, hx⟩ ↦ hn h ⟨x, ⟨[], rfl, by simp [SatisfiesPivots]⟩, hx⟩,
    fun pivots h ↦ ?_⟩
  obtain ⟨w, hw, hpiv, hiff⟩ := hs pivots h
  cases hw
  exact ⟨hpiv, hcard pivots hpiv, fun x ↦ (hiff x).trans (by simp [SatisfiesPivots])⟩

/-- Partial assignment extension used in `IsRREFPivotTable.extendFree`. -/
abbrev extendFreeAssign {n : ℕ} (pivots : List (ℕ × BVRow)) (y : Fin n → Bool)
    (i : ℕ) : Bool :=
  match pivots.find? (fun pr ↦ decide (pr.1 = i)) with
  | none => if h : i < n then y ⟨i, h⟩ else false
  | some pr =>
      xor pr.2.2 (evalBits pr.2.1 (fun j ↦ if h : j < n then y ⟨j, h⟩ else false))

/-- Every partial assignment on the non-pivot (free) variables of an RREF pivot table extends to a
unique assignment `x : Fin n → Bool` satisfying all pivot equations. -/
theorem IsRREFPivotTable.extendFree {n : ℕ} {pivots : List (ℕ × BVRow)}
    (hpiv : IsRREFPivotTable n pivots) (y : Fin n → Bool) :
    SatisfiesPivots pivots (extendFreeAssign pivots y) ∧
      ∀ j : Fin n, j.val ∉ pivots.map Prod.fst → extendFreeAssign pivots y j.val = y j := by
  let x : ℕ → Bool := extendFreeAssign pivots y
  have hfree : ∀ j : Fin n, j.val ∉ pivots.map Prod.fst → x j.val = y j := by
    intro j hj
    have hnone : pivots.find? (fun pr ↦ decide (pr.1 = j.val)) = none :=
      List.find?_eq_none.2 fun pr hpr ↦ by
        simp only [decide_eq_true_eq]
        exact fun h ↦ hj (h ▸ List.mem_map_of_mem hpr)
    simp [x, extendFreeAssign, hnone, j.2]
  have hfind_uniq : ∀ (l : List (ℕ × BVRow)), l.Pairwise (fun a b ↦ a.1 ≠ b.1) →
      ∀ pr ∈ l, l.find? (fun q ↦ decide (q.1 = pr.1)) = some pr := by
    intro l hl pr hpr
    induction l with
    | nil => cases hpr
    | cons a as ih =>
      obtain ⟨ha, has⟩ := List.pairwise_cons.1 hl
      rcases List.mem_cons.1 hpr with rfl | hprs
      · simp
      · have hne : a.1 ≠ pr.1 := ha pr hprs
        simp [hne, ih has hprs]
  let yExt : ℕ → Bool := fun j ↦ if h : j < n then y ⟨j, h⟩ else false
  have hev_eq : ∀ (mask : List Bool), mask.length = n →
      (∀ q ∈ pivots, mask.getD q.1 false = false) →
      evalBits mask x = evalBits mask yExt := by
    intro mask hml hnop
    have haux : ∀ (m : List Bool) (k : ℕ),
        (∀ idx, m.getD idx false = mask.getD (k + idx) false) →
        k + m.length = n →
        (((m.zipIdx k).map fun p ↦ p.1 && x p.2).foldl xor false) =
          (((m.zipIdx k).map fun p ↦ p.1 && yExt p.2).foldl xor false) := by
      intro m; induction m with
      | nil => simp
      | cons b bs ih =>
        intro k hget hklen
        have hb : b = mask.getD k false := by simpa using hget 0
        have hkn : k < n := by simp at hklen; omega
        rw [evalBits_go (b :: bs) k x, evalBits_go (b :: bs) k yExt]; dsimp only
        rw [ih (k + 1)
          (fun idx ↦ by simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hget (idx + 1))
          (by simp at hklen ⊢; omega)]
        congr 1
        cases b
        · simp
        · have hkfree : k ∉ pivots.map Prod.fst := fun hmem ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hmem
            rw [hnop q hq] at hb; cases hb
          simp [yExt, hkn, hfree ⟨k, hkn⟩ hkfree]
    exact haux mask 0 (by simp) (by simpa using hml)
  refine ⟨fun pr hpr ↦ ?_, hfree⟩
  have hf := hfind_uniq pivots (List.pairwise_map.1 hpiv.nodup) pr hpr
  have hxp : x pr.1 = xor pr.2.2 (evalBits pr.2.1 yExt) := by simp [x, extendFreeAssign, yExt, hf]
  change x pr.1 = xor pr.2.2 (evalBits pr.2.1 x)
  rw [hxp, hev_eq pr.2.1 (hpiv.supp_len pr hpr) (hpiv.supp_no_pivot pr hpr)]

private theorem relation_parity_of_minorityClosed {Γ : Language booleanDomain}
    (hΓ : Γ.IsMinorityClosed) {R : Relation booleanDomain} (hR : R ∈ Γ) :
    Cslib.Logic.IsPolymorphism (Cslib.parity 3)
      {a : Fin R.arity → Bool | (fun j ↦ booleanDomainEquivBool.symm (a j)) ∈ R.tuples} := by
  have hcl : R.PreservedBy booleanMinorityOp :=
    (Language.isMinorityClosed_boolean_iff Γ).1 hΓ R hR
  rw [Cslib.Logic.PL.isPolymorphism_parity_iff]
  intro a₀ ha₀ a₁ ha₁ a₂ ha₂
  have hm := hcl (fun r j ↦ booleanDomainEquivBool.symm (![a₀, a₁, a₂] r j))
    (fun r ↦ by fin_cases r <;> assumption)
  have hfn : (fun j ↦ booleanDomainEquivBool.symm ((a₀ + a₁ + a₂) j)) =
      (fun i ↦ booleanMinorityOp fun j ↦ booleanDomainEquivBool.symm (![a₀, a₁, a₂] j i)) := by
    funext j
    have hv : (fun k : Fin 3 ↦ booleanDomainEquivBool.symm (![a₀, a₁, a₂] k j)) =
        fun k ↦ booleanDomainEquivBool.symm (![a₀ j, a₁ j, a₂ j] k) := by
      funext k; fin_cases k <;> rfl
    rw [hv, booleanMinorityOp_symm]
    simp only [Pi.add_apply]; congr 1
  change (fun j ↦ booleanDomainEquivBool.symm ((a₀ + a₁ + a₂) j)) ∈ R.tuples
  rwa [hfn]

/-- Fixed affine parity templates for every relation `R ∈ Γ` of a Boolean minority-closed language
`Γ`, obtained directly from `Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem`. -/
noncomputable def minorityAffineTemplate {Γ : Language booleanDomain}
    (hΓ : Γ.IsMinorityClosed) (R : Relation booleanDomain) :
    Cslib.Logic.PL.AffineSystem (Fin R.arity) := by
  classical
  exact if hR : R ∈ Γ then
    Classical.choose ((Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem _).1
      (relation_parity_of_minorityClosed hΓ hR))
  else []

/-- Soundness of `minorityAffineTemplate`: a tuple `t : Fin R.arity → booleanDomain` lies in
`R.tuples` iff its Boolean image satisfies `minorityAffineTemplate hΓ R`. -/
theorem minorityAffineTemplate_holds_iff {Γ : Language booleanDomain}
    (hΓ : Γ.IsMinorityClosed) {R : Relation booleanDomain} (hR : R ∈ Γ)
    (t : Fin R.arity → booleanDomain) :
    (minorityAffineTemplate hΓ R).Holds (fun j ↦ booleanDomainEquivBool (t j)) ↔
      t ∈ R.tuples := by
  classical
  have hspec := Classical.choose_spec
    ((Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem _).1
      (relation_parity_of_minorityClosed hΓ hR))
  have hdef : minorityAffineTemplate hΓ R =
      Classical.choose ((Cslib.Logic.PL.isPolymorphism_parity_iff_exists_affineSystem _).1
        (relation_parity_of_minorityClosed hΓ hR)) := by
    simp [minorityAffineTemplate, hR]
  have hmem := hspec (fun j ↦ booleanDomainEquivBool (t j))
  rw [← hdef] at hmem
  simpa using hmem.symm

/-- Fixed raw parity templates `List (List ℕ × Bool)` indexed by relation index `idx < Γ.card`. -/
@[expose]
noncomputable def minorityRawTemplates {Γ : Language booleanDomain}
    (hΓ : Γ.IsMinorityClosed) : List (List (List ℕ × Bool)) :=
  (langList Γ).map fun R ↦
    (minorityAffineTemplate hΓ R).map fun e ↦ (e.vars.map Fin.val, e.rhs)

/-- Instantiate one local parity equation `(localVars, rhs)` on a constraint `scope` to a `BVRow`
of length `n`. -/
@[expose]
def instantiateParityEq (n : ℕ) (scope : List ℕ) (eq : List ℕ × Bool) : BVRow :=
  (eq.1.foldl (fun acc loc ↦ xorBits acc (unitBits n (scope.getD loc 0))) (zeroBits n), eq.2)

/-- Compile a `RawInstance` into a list of `BVRow` parity equations over `n = ri.1` variables. -/
@[expose]
def compileMinorityEqs (templates : List (List (List ℕ × Bool))) (ri : RawInstance) :
    List BVRow :=
  ri.2.flatMap fun rc ↦
    (templates.getD rc.1 []).map (instantiateParityEq ri.1 rc.2)

/-- Soundness of `compileMinorityEqs`: every output row has mask length `C.numVars`, and a Boolean
assignment `φ : Fin C.numVars → booleanDomain` is in `C.solutions` iff its Boolean encoding
satisfies all compiled `BVRow` equations. -/
theorem compileMinorityEqs_spec {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (C : Instance Γ) :
    (∀ e ∈ compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C),
        e.1.length = C.numVars) ∧
      ∀ φ : Fin C.numVars → booleanDomain,
        (∀ e ∈ compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C),
          evalBits e.1 (fun i ↦ if h : i < C.numVars then booleanDomainEquivBool (φ ⟨i, h⟩)
            else false) = e.2) ↔ φ ∈ C.solutions := by
  set n := C.numVars
  have hbool_add : ∀ a b : Bool, a + b = xor a b := fun a b ↦ by cases a <;> cases b <;> rfl
  have hfold_len : ∀ (locs scope : List ℕ) (acc : List Bool), acc.length = n →
      (locs.foldl (fun a loc ↦ xorBits a (unitBits n (scope.getD loc 0))) acc).length = n := by
    intro locs scope; induction locs with
    | nil => intro acc h; exact h
    | cons _ _ ih => intro acc h; exact ih _ (length_xorBits h (by simp [unitBits]))
  have hfold_ev : ∀ {k : ℕ} (vs : List (Fin k)) (sc : Fin k → Fin n) (x : ℕ → Bool)
      (acc : List Bool), acc.length = n →
      evalBits ((vs.map Fin.val).foldl
        (fun a loc ↦
          xorBits a (unitBits n (((List.finRange k).map fun j ↦ (sc j).val).getD loc 0)))
        acc) x =
      xor (evalBits acc x) ((vs.map fun j ↦ x (sc j).val).sum) := by
    intro k vs sc x; induction vs with
    | nil => intro acc _; simp [show (0 : Bool) = false from rfl]
    | cons v vs ih =>
      intro acc hacc
      have hsc : ((List.finRange k).map fun j ↦ (sc j).val).getD v.val 0 = (sc v).val := by
        simp [List.getD_eq_getElem?_getD, v.2]
      have hu_len : (unitBits n (sc v).val).length = n := by simp [unitBits]
      simp only [List.map_cons, List.foldl_cons, hsc, List.sum_cons]
      rw [ih _ (length_xorBits hacc hu_len), evalBits_xorBits (hacc.trans hu_len.symm),
        evalBits_unitBits (sc v).2, hbool_add, Bool.xor_assoc]
  refine ⟨fun e he ↦ ?_, fun φ ↦ ?_⟩
  · simp only [compileMinorityEqs, List.mem_flatMap, List.mem_map] at he
    obtain ⟨rc, _, eq, _, rfl⟩ := he
    exact hfold_len eq.1 rc.2 (zeroBits n) (by simp [zeroBits])
  · let x : ℕ → Bool := fun i ↦
      if h : i < C.numVars then booleanDomainEquivBool (φ ⟨i, h⟩) else false
    rw [Instance.mem_solutions_iff]
    have hfst : (instanceToRaw Γ C).1 = n := rfl
    simp only [compileMinorityEqs, List.mem_flatMap, List.mem_map,
      mem_instanceToRaw_constraints Γ C, hfst]
    have htmpl : ∀ c : Constraint Γ n,
        (minorityRawTemplates hΓ).getD (relIndex Γ c.rel) [] =
          (minorityAffineTemplate hΓ c.rel).map fun e ↦ (e.vars.map Fin.val, e.rhs) := by
      intro c
      have hmem : c.rel ∈ langList Γ := Finset.mem_toList.2 c.rel_mem
      have hlt : relIndex Γ c.rel < (langList Γ).length := List.idxOf_lt_length_of_mem hmem
      have hget : (langList Γ)[relIndex Γ c.rel]'hlt = c.rel := List.getElem_idxOf hlt
      rw [minorityRawTemplates, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, hget]
    constructor
    · intro hall c hc
      change (fun j ↦ φ (c.scope j)) ∈ c.rel.tuples
      rw [← minorityAffineTemplate_holds_iff hΓ c.rel_mem]
      intro e he
      have h1 := hall
        (instantiateParityEq n ((List.finRange c.rel.arity).map fun j ↦ (c.scope j).val)
          (e.vars.map Fin.val, e.rhs))
        ⟨constraintToRaw Γ c, ⟨c, hc, rfl⟩, (e.vars.map Fin.val, e.rhs),
          by rw [constraintToRaw_eq_pair, htmpl c]; exact List.mem_map_of_mem he,
          by rw [constraintToRaw_eq_pair]⟩
      dsimp only [instantiateParityEq] at h1
      change evalBits _ x = e.rhs at h1
      rw [hfold_ev e.vars c.scope x (zeroBits n) (by simp [zeroBits]), evalBits_zeroBits,
        Bool.false_xor] at h1
      have hmap : (e.vars.map fun j ↦ x (c.scope j).val) =
          e.vars.map fun j ↦ booleanDomainEquivBool (φ (c.scope j)) :=
        List.map_congr_left fun j _ ↦ by simp [x, (c.scope j).2]
      rwa [hmap] at h1
    · rintro hsol _ ⟨_, ⟨c, hc, rfl⟩, _, heq_mem, rfl⟩
      rw [constraintToRaw_eq_pair] at heq_mem ⊢
      rw [htmpl c] at heq_mem
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 heq_mem
      have hholds := ((minorityAffineTemplate_holds_iff hΓ c.rel_mem _).2 (hsol c hc)) e he
      dsimp only [instantiateParityEq]
      change evalBits _ x = e.rhs
      rw [hfold_ev e.vars c.scope x (zeroBits n) (by simp [zeroBits]), evalBits_zeroBits,
        Bool.false_xor]
      have hmap : (e.vars.map fun j ↦ x (c.scope j).val) =
          e.vars.map fun j ↦ booleanDomainEquivBool (φ (c.scope j)) :=
        List.map_congr_left fun j _ ↦ by simp [x, (c.scope j).2]
      rw [hmap]
      exact hholds

end GF2RREF

/-! ### Section 3.1: Regular-arithmetic lift and the reduced `lex` Gröbner basis (`sec:GBlex`) -/

section LexGroebnerBasis

/-- Convert a Boolean `b : Bool` to `{0, 1} ⊂ ℚ`. -/
@[expose]
def boolToRat (b : Bool) : ℚ := if b then 1 else 0

/-- `boolToRat false = 0`. -/
theorem boolToRat_false : boolToRat false = 0 := rfl

/-- `boolToRat true = 1`. -/
theorem boolToRat_true : boolToRat true = 1 := rfl

/-- Convert a Boolean `b : Bool` to its `±1` Walsh–Hadamard sign `(-1)^b = 1 - 2 * boolToRat b`. -/
@[expose]
def boolSign (b : Bool) : ℚ := if b then -1 else 1

/-- `boolSign false = 1`. -/
theorem boolSign_false : boolSign false = 1 := rfl

/-- `boolSign true = -1`. -/
theorem boolSign_true : boolSign true = -1 := rfl

/-- Equation (`eq:mod2arith`, `main.tex:669`): for any `a, b : Bool`,
`boolToRat (xor a b) = boolToRat a + boolToRat b - 2 * boolToRat a * boolToRat b`. -/
theorem boolToRat_xor (a b : Bool) :
    boolToRat (xor a b) = boolToRat a + boolToRat b - 2 * boolToRat a * boolToRat b := by
  cases a <;> cases b <;> norm_num [boolToRat]

/-- Walsh–Hadamard identity `1 - 2 * boolToRat b = boolSign b`. -/
theorem one_sub_two_mul_boolToRat (b : Bool) :
    1 - 2 * boolToRat b = boolSign b := by
  cases b <;> norm_num [boolToRat, boolSign]

/-- Multiplicativity of `boolSign`: `boolSign (xor a b) = boolSign a * boolSign b`. -/
theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]

/-- Walsh–Hadamard character polynomial `χ_S(X) := ∏ j ∈ S, (1 - 2 X_j)` in `ℚ[X]`. -/
@[expose]
noncomputable def whChar {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin n) ℚ :=
  ∏ j ∈ S, (1 - 2 * X j)

/-- `whChar ∅ = 1`. -/
theorem whChar_empty (n : ℕ) : whChar (∅ : Finset (Fin n)) = 1 := Finset.prod_empty

/-- Product expansion of `whChar S`. -/
theorem whChar_eq_prod {n : ℕ} (S : Finset (Fin n)) :
    whChar S = ∏ j ∈ S, (1 - 2 * X j) := rfl

/-- Support finset `{j : Fin n | mask[j] = true}` of a Boolean mask. -/
@[expose]
def maskSupport (n : ℕ) (mask : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ mask.getD j.val false

/-- Membership in `maskSupport n mask`. -/
theorem mem_maskSupport_iff {n : ℕ} {mask : List Bool} {j : Fin n} :
    j ∈ maskSupport n mask ↔ mask.getD j.val false = true := by
  simp [maskSupport]

/-- Regular-arithmetic lift `M(f)` (`eq:mod2regexpansion`, `main.tex:640–646`) in factored
Walsh–Hadamard form: `(1 - (-1)^α ∏_{j ∈ S} (1 - 2 X_j)) / 2`. -/
@[expose]
noncomputable def regLift {n : ℕ} (S : Finset (Fin n)) (α : Bool) : MvPolynomial (Fin n) ℚ :=
  C (1 / 2 : ℚ) * (1 - C (boolSign α) * whChar S)

/-- Factored Walsh–Hadamard formula for `regLift S α`. -/
theorem regLift_eq_whChar {n : ℕ} (S : Finset (Fin n)) (α : Bool) :
    regLift S α = C (1 / 2 : ℚ) * (1 - C (boolSign α) * whChar S) := rfl

/-- Regular-arithmetic lift `M(f)` written verbatim in the paper's elementary-symmetric sum form
(`eq:mod2regexpansion`, `main.tex:640–646`). -/
@[expose]
noncomputable def regLiftESym {n : ℕ} (S : Finset (Fin n)) (α : Bool) : MvPolynomial (Fin n) ℚ :=
  if α then
    1 + ∑ T ∈ S.powerset.filter Finset.Nonempty,
      C ((-1 : ℚ) ^ T.card * (2 : ℚ) ^ (T.card - 1)) * ∏ j ∈ T, X j
  else
    ∑ T ∈ S.powerset.filter Finset.Nonempty,
      C ((-1 : ℚ) ^ (T.card - 1) * (2 : ℚ) ^ (T.card - 1)) * ∏ j ∈ T, X j

/-- Exact algebraic identity between `regLift S α` and the paper's elementary-symmetric expansion
`regLiftESym S α` (`eq:mod2regexpansion`, `main.tex:640–646`). -/
theorem regLift_eq_regLiftESym {n : ℕ} (S : Finset (Fin n)) (α : Bool) :
    regLift S α = regLiftESym S α := by
  classical
  have hprod : whChar S = ∑ T ∈ S.powerset, C ((-2 : ℚ) ^ T.card) * ∏ j ∈ T, X j := by
    induction S using Finset.induction with
    | empty => simp [whChar]
    | @insert a s has ih =>
      rw [whChar, Finset.prod_insert has, ← whChar, ih, Finset.sum_powerset_insert has]
      have hstep : (1 - 2 * (X a : MvPolynomial (Fin n) ℚ)) *
          ∑ T ∈ s.powerset, C ((-2 : ℚ) ^ T.card) * ∏ j ∈ T, X j =
          (∑ T ∈ s.powerset, C ((-2 : ℚ) ^ T.card) * ∏ j ∈ T, X j) +
          ∑ T ∈ s.powerset, (-2 * X a) * (C ((-2 : ℚ) ^ T.card) * ∏ j ∈ T, X j) := by
        rw [sub_eq_add_neg, add_mul, one_mul, Finset.mul_sum]; simp [neg_mul]
      rw [hstep]; congr 1; refine Finset.sum_congr rfl fun T hT ↦ ?_
      have haT : a ∉ T := fun h ↦ has (Finset.mem_powerset.1 hT h)
      rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT, pow_succ, map_mul,
        show (C (-2 : ℚ) : MvPolynomial (Fin n) ℚ) = -2 by rw [map_neg, map_ofNat]]
      ring
  let sumNE : MvPolynomial (Fin n) ℚ :=
    ∑ T ∈ S.powerset.filter Finset.Nonempty, C ((-2 : ℚ) ^ T.card) * ∏ j ∈ T, X j
  have hsplit : ∑ T ∈ S.powerset, C ((-2 : ℚ) ^ T.card) * ∏ j ∈ T, (X j : MvPolynomial (Fin n) ℚ) =
      1 + sumNE := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S),
      show S.powerset.erase ∅ = S.powerset.filter Finset.Nonempty by
        ext T; simp [Finset.nonempty_iff_ne_empty, and_comm]]
    simp [sumNE]
  have hpow : ∀ k ≥ 1, (-2 : ℚ) ^ k = -2 * ((-1 : ℚ) ^ (k - 1) * (2 : ℚ) ^ (k - 1)) := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + m - 1 = m by omega, show (-2 : ℚ) =
      -1 * 2 by ring, mul_pow, pow_add, pow_add]; ring
  rw [regLift, hprod, hsplit, regLiftESym]
  cases α
  · have h1 : (1 : MvPolynomial (Fin n) ℚ) - C (boolSign false) * (1 + sumNE) = -sumNE := by
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte, map_one, one_mul]; ring
    rw [h1, ite_eq_right Bool.false_ne_true, mul_neg]; dsimp only [sumNE]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hcoef' : -(1 / 2 : ℚ) * (-2 : ℚ) ^ T.card =
        (-1 : ℚ) ^ (T.card - 1) * (2 : ℚ) ^ (T.card - 1) := by
      rw [hpow T.card (Finset.mem_filter.1 hT).2.card_pos]; ring
    rw [← neg_mul, ← mul_assoc, ← map_neg, ← map_mul, hcoef']
  · have h1 : (1 : MvPolynomial (Fin n) ℚ) - C (boolSign true) * (1 + sumNE) = C 2 + sumNE := by
      simp only [boolSign, ↓reduceIte, map_neg, map_one, neg_mul, one_mul, map_ofNat]; ring
    rw [h1, ite_eq_left rfl, mul_add,
      show C (1 / 2 : ℚ) * (C 2 : MvPolynomial (Fin n) ℚ) = 1 by rw [← map_mul]; norm_num]
    congr 1; dsimp only [sumNE]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hpos : 1 ≤ T.card := (Finset.mem_filter.1 hT).2.card_pos
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hpos
    have hcoef : (1 / 2 : ℚ) * (-2 : ℚ) ^ T.card = (-1 : ℚ) ^ T.card * (2 : ℚ) ^ (T.card - 1) := by
      rw [hpow T.card hpos, hm, show 1 + m - 1 = m by omega, pow_add]; ring
    rw [← mul_assoc, ← map_mul, hcoef]

/-- Evaluating `whChar (maskSupport n mask)` on a Boolean assignment gives `boolSign (evalBits …)`.
-/
theorem eval_whChar_maskSupport {n : ℕ} {mask : List Bool} (hlen : mask.length = n)
    (b : Fin n → Bool) :
    eval (fun i ↦ boolToRat (b i)) (whChar (maskSupport n mask)) =
      boolSign (evalBits mask (fun i ↦ if h : i < n then b ⟨i, h⟩ else false)) := by
  let xb : ℕ → Bool := fun i ↦ if h : i < n then b ⟨i, h⟩ else false
  have hev_prod : boolSign (evalBits mask xb) =
      ∏ j : Fin n, if mask.getD j.val false then boolSign (b j) else 1 := by
    have haux : ∀ (m : List Bool) (k : ℕ), k + m.length = n →
        boolSign (((m.zipIdx k).map fun p ↦ p.1 && xb p.2).foldl xor false) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val),
            if m.getD (j.val - k) false then boolSign (b j) else 1 := by
      intro m; induction m with
      | nil =>
        intro k hk
        have hemp : Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val) = ∅ := by
          ext j; simp [show k = n by simpa using hk, not_le_of_gt j.2]
        simp [hemp, boolSign]
      | cons a as ih =>
        intro k hk
        have hkn : k < n := by simp at hk; omega
        rw [evalBits_go (a :: as) k xb]; dsimp only
        rw [boolSign_xor, ih (k + 1) (by simp at hk ⊢; omega)]
        have hins : Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val) =
            insert ⟨k, hkn⟩ (Finset.univ.filter fun j : Fin n ↦ k + 1 ≤ j.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hins, Finset.prod_insert (by simp)]; congr 1
        · cases a <;> simp [xb, hkn, boolSign]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjk : k + 1 ≤ j.val := (Finset.mem_filter.1 hj).2
          rw [show j.val - k = (j.val - (k + 1)) + 1 by omega]; rfl
    simpa [evalBits, xb] using haux mask 0 (by simpa using hlen)
  rw [hev_prod, whChar, map_prod, maskSupport, ← Finset.prod_filter_mul_prod_filter_not
    Finset.univ (fun j : Fin n ↦ mask.getD j.val false = true)
    (fun j ↦ if mask.getD j.val false = true then boolSign (b j) else 1)]
  have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ mask.getD j.val false = true),
      if mask.getD j.val false = true then boolSign (b j) else 1) = 1 :=
    Finset.prod_eq_one fun j hj ↦ ite_eq_right (Finset.mem_filter.1 hj).2
  rw [h2, mul_one]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have htrue : mask.getD j.val false = true := (Finset.mem_filter.1 hj).2
  rw [ite_eq_left htrue, map_sub, map_one, map_mul, map_ofNat, eval_X, one_sub_two_mul_boolToRat]

/-- Evaluating `regLift (maskSupport n mask) α` on a Boolean assignment `b : Fin n → Bool` computes
the exact parity `boolToRat (xor α (evalBits mask …))`. -/
theorem eval_regLift_maskSupport {n : ℕ} {mask : List Bool} (hlen : mask.length = n)
    (α : Bool) (b : Fin n → Bool) :
    eval (fun i ↦ boolToRat (b i)) (regLift (maskSupport n mask) α) =
      boolToRat (xor α (evalBits mask (fun i ↦ if h : i < n then b ⟨i, h⟩ else false))) := by
  rw [regLift, map_mul, eval_C, map_sub, map_one, map_mul, eval_C,
    eval_whChar_maskSupport hlen, ← boolSign_xor]
  cases xor α (evalBits mask (fun i ↦ if h : i < n then b ⟨i, h⟩ else false)) <;>
    norm_num [boolSign, boolToRat]

/-- Every monomial in `(regLift S α).support` is multilinear (exponent `≤ 1` in every variable)
and supported strictly inside `S`. -/
theorem support_regLift_le_one {n : ℕ} {S : Finset (Fin n)} {α : Bool}
    {c : Fin n →₀ ℕ} (hc : c ∈ (regLift S α).support) (i : Fin n) :
    c i ≤ if i ∈ S then 1 else 0 := by
  classical
  rw [regLift_eq_regLiftESym] at hc
  have hprod_mon : ∀ T : Finset (Fin n), (∏ j ∈ T, (X j : MvPolynomial (Fin n) ℚ)) =
      monomial (∑ j ∈ T, Finsupp.single j 1) 1 := fun T ↦ by
    induction T using Finset.induction with
    | empty => rfl
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, X, monomial_mul_monomial, mul_one]
  have hsum_supp : ∀ (k : Finset (Fin n) → ℚ),
      c ∈ (∑ T ∈ S.powerset.filter Finset.Nonempty,
        C (k T) * ∏ j ∈ T, (X j : MvPolynomial (Fin n) ℚ)).support →
      c i ≤ if i ∈ S then 1 else 0 := fun k hcs ↦ by
    obtain ⟨T, hT, hcT⟩ := Finset.mem_biUnion.1 (support_sum hcs)
    rw [hprod_mon T, C_mul_monomial, mul_one] at hcT
    have hsum_app : ∀ U : Finset (Fin n),
        (∑ j ∈ U, Finsupp.single j (1 : ℕ)) i = ∑ j ∈ U, Finsupp.single j 1 i := fun U ↦ by
      induction U using Finset.induction with
      | empty => simp
      | @insert a u hau ih =>
        rw [Finset.sum_insert hau, Finsupp.add_apply, ih, Finset.sum_insert hau]
    rw [Finset.mem_singleton.1 (support_monomial_subset hcT), hsum_app T]
    have hTS : T ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
    by_cases hiT : i ∈ T
    · rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [hji]) (fun h ↦ absurd hiT h)]
      simp [hTS hiT]
    · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ i from fun h ↦ hiT (h ▸ hj)]]
      exact Nat.zero_le _
  dsimp only [regLiftESym] at hc
  cases α
  · exact hsum_supp _ hc
  · rcases Finset.mem_union.1 (support_add hc) with h1 | h2
    · rw [show (1 : MvPolynomial (Fin n) ℚ) = monomial 0 1 from rfl] at h1
      rw [Finset.mem_singleton.1 (support_monomial_subset h1)]; simp
    · exact hsum_supp _ h2

/-- Equation (`eq:R'_i`, `main.tex:637`): the regular-arithmetic polynomial `R'_p := X p - M(f_p)`.
-/
@[expose]
noncomputable def rrefPoly {n : ℕ} (p : Fin n) (S : Finset (Fin n)) (α : Bool) :
    MvPolynomial (Fin n) ℚ :=
  X p - regLift S α

/-- When every `j ∈ S` satisfies `p < j` (`X p >_lex X j`), `rrefPoly p S α` is nonzero and monic
in `MonomialOrder.lex` with leading monomial `X p` (`Finsupp.single p 1`). -/
theorem lex_degree_rrefPoly {n : ℕ} (p : Fin n) (S : Finset (Fin n)) (α : Bool)
    (hS : ∀ j ∈ S, p < j) :
    rrefPoly p S α ≠ 0 ∧
      _root_.MonomialOrder.lex.degree (rrefPoly p S α) = Finsupp.single p 1 ∧
      _root_.MonomialOrder.lex.Monic (rrefPoly p S α) := by
  let m := _root_.MonomialOrder.lex (σ := Fin n)
  have htail : ∀ c ∈ (regLift S α).support, c ≺[m] Finsupp.single p 1 := by
    intro c hc
    have hzero : ∀ k ≤ p, c k = 0 := fun k hk ↦ by
      have hle := support_regLift_le_one hc k
      have hkS : k ∉ S := fun h ↦ not_lt_of_ge hk (hS k h)
      simpa [hkS] using hle
    rw [_root_.MonomialOrder.lex_lt_iff]
    refine ⟨p, fun k hk ↦ ?_, by simp [hzero p le_rfl]⟩
    simp [ofLex_toLex, hzero k hk.le, Finsupp.single_eq_of_ne (ne_of_lt hk)]
  have hcoeff : (rrefPoly p S α).coeff (Finsupp.single p 1) = 1 := by
    have hnot : Finsupp.single p 1 ∉ (regLift S α).support :=
      fun hc ↦ lt_irrefl _ (htail _ hc)
    simp [rrefPoly, coeff_X, notMem_support_iff.1 hnot]
  have hne : rrefPoly p S α ≠ 0 := fun h ↦ by simp [h] at hcoeff
  have hdeg : m.degree (rrefPoly p S α) = Finsupp.single p 1 := by
    refine m.toSyn.injective (le_antisymm ?_
      (m.le_degree (mem_support_iff.2 (by simp [hcoeff]))))
    refine m.degree_le_iff.2 fun c hc ↦ ?_
    rcases Finset.mem_union.1 (support_sub (σ := Fin n) _ _ hc) with hX | hR
    · have hcX : c = Finsupp.single p 1 := by
        by_contra h; exact (mem_support_iff.1 hX) (by simp [coeff_X, Ne.symm h])
      simp [hcX]
    · exact (htail c hR).le
  exact ⟨hne, hdeg, by rw [_root_.MonomialOrder.Monic, _root_.MonomialOrder.leadingCoeff,
    hdeg, hcoeff]⟩

/-- The Boolean domain polynomial `X j ^ 2 - X j = domainPolynomial booleanDomain j`. -/
@[expose]
noncomputable def boolSquarePoly {n : ℕ} (j : Fin n) : MvPolynomial (Fin n) ℚ :=
  X j ^ 2 - X j

/-- `boolSquarePoly j` coincides with `domainPolynomial booleanDomain j`. -/
theorem boolSquarePoly_eq_domainPolynomial {n : ℕ} (j : Fin n) :
    boolSquarePoly j = domainPolynomial booleanDomain j :=
  (domainPolynomial_booleanDomain j).symm

/-- `boolSquarePoly j` is nonzero and `lex`-monic with leading exponent `Finsupp.single j 2`. -/
theorem lex_degree_boolSquarePoly {n : ℕ} (j : Fin n) :
    boolSquarePoly j ≠ 0 ∧
      _root_.MonomialOrder.lex.degree (boolSquarePoly j) = Finsupp.single j 2 ∧
      _root_.MonomialOrder.lex.Monic (boolSquarePoly j) := by
  have h := degree_domainPoly _root_.MonomialOrder.lex booleanDomain j
  change _root_.MonomialOrder.lex.degree (domainPolynomial booleanDomain j) = _ ∧
    _root_.MonomialOrder.lex.Monic (domainPolynomial booleanDomain j) at h
  rw [card_booleanDomain, ← boolSquarePoly_eq_domainPolynomial] at h
  have hne : boolSquarePoly j ≠ 0 := fun h0 ↦ by
    have hm := h.2
    rw [h0, _root_.MonomialOrder.Monic, _root_.MonomialOrder.leadingCoeff] at hm
    simp at hm
  exact ⟨hne, h.1, h.2⟩

/-- Example 3.2 (`ex:min1`, `main.tex:649–655`): for `R₁ := x₀ ⊕ x₁ ⊕ x₂ = 0`, the regular-
arithmetic polynomial is `R'₁ = x₀ - x₁ - x₂ + 2 x₁ x₂`, has the exact same `{0, 1}` solutions,
and satisfies `lex.degree R'₁ = Finsupp.single 0 1` (`LM_lex(R'₁) = x₀`). -/
theorem example_min1 :
    rrefPoly 0 ({1, 2} : Finset (Fin 3)) false = X 0 - X 1 - X 2 + 2 * X 1 * X 2 ∧
      _root_.MonomialOrder.lex.degree (rrefPoly 0 ({1, 2} : Finset (Fin 3)) false) =
        Finsupp.single 0 1 ∧
      ∀ b : Fin 3 → Bool,
        eval (fun i ↦ boolToRat (b i)) (rrefPoly 0 ({1, 2} : Finset (Fin 3)) false) = 0 ↔
          xor (b 0) (xor (b 1) (b 2)) = false := by
  let R1' : MvPolynomial (Fin 3) ℚ := rrefPoly 0 ({1, 2} : Finset (Fin 3)) false
  change R1' = X 0 - X 1 - X 2 + 2 * X 1 * X 2 ∧
    _root_.MonomialOrder.lex.degree R1' = Finsupp.single 0 1 ∧
    ∀ b : Fin 3 → Bool,
      eval (fun i ↦ boolToRat (b i)) R1' = 0 ↔ xor (b 0) (xor (b 1) (b 2)) = false
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hpoly : R1' = X 0 - X 1 - X 2 + 2 * X 1 * X 2 := by
    have h2 : C (1 / 2 : ℚ) * (2 : MvPolynomial (Fin 3) ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    have h4 : C (1 / 2 : ℚ) * (4 : MvPolynomial (Fin 3) ℚ) = 2 := by
      rw [← map_ofNat C 4, ← map_mul, ← map_ofNat C 2]; norm_num
    dsimp only [R1', rrefPoly, regLift, whChar, boolSign]
    rw [ite_eq_right Bool.false_ne_true, map_one, one_mul, Finset.prod_pair h12]
    calc X (0 : Fin 3) - C (1 / 2 : ℚ) * (1 - (1 - 2 * X 1) * (1 - 2 * X 2))
        = X 0 - (C (1 / 2 : ℚ) * 2) * X 1 - (C (1 / 2 : ℚ) * 2) * X 2 +
            (C (1 / 2 : ℚ) * 4) * X 1 * X 2 := by ring
      _ = X 0 - X 1 - X 2 + 2 * X 1 * X 2 := by rw [h2, h4]; ring
  have hdeg : _root_.MonomialOrder.lex.degree R1' = Finsupp.single 0 1 :=
    (lex_degree_rrefPoly 0 {1, 2} false fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> decide).2.1
  refine ⟨hpoly, hdeg, fun b ↦ ?_⟩
  rw [hpoly]
  simp only [map_add, map_sub, map_mul, map_ofNat, eval_X]
  generalize b 0 = b0
  generalize b 1 = b1
  generalize b 2 = b2
  cases b0 <;> cases b1 <;> cases b2 <;> norm_num [boolToRat]

/-- The candidate reduced `lex` Gröbner basis `G₁` (`eq:GrobBasisLex`, `main.tex:662`) associated
to an RREF system `(P, S, α)`: `{X p - M(f_p) | p ∈ P} ∪ {X j² - X j | j ∉ P}`. -/
@[expose]
noncomputable def lexBasisOfRREF {n : ℕ} (P : Finset (Fin n))
    (S : Fin n → Finset (Fin n)) (α : Fin n → Bool) : Set (MvPolynomial (Fin n) ℚ) :=
  (fun p ↦ rrefPoly p (S p) (α p)) '' (P : Set (Fin n)) ∪
    (fun j ↦ boolSquarePoly j) '' ((Pᶜ : Finset (Fin n)) : Set (Fin n))

private theorem disjoint_support_single_of_ne {n : ℕ} {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (e₁ e₂ : ℕ) :
    Disjoint (Finsupp.single i₁ e₁).support (Finsupp.single i₂ e₂).support := by
  refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ ?_
  have h1 : k = i₁ := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hk₁) (Finsupp.single_eq_of_ne h)
  have h2 : k = i₂ := by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hk₂) (Finsupp.single_eq_of_ne h)
  exact hne (h1.symm.trans h2)

/-- **Lemma 3.3 (`lemma:Groebnerlex`, `main.tex:659–665`, full RREF form).** For any satisfiable
Boolean CSP instance `C` whose solutions are defined by an RREF system `{x_p ⊕ (⨁_{j ∈ S p} x_j)
⊕ α_p = 0 | p ∈ P}` with `p < j` and `j ∉ P` for all `j ∈ S p`, the set
`G₁ = lexBasisOfRREF P S α` is the unique reduced monic `lex` Gröbner basis of
`C.combinatorialIdeal`. -/
theorem lemma_groebner_lex_rref {Γ : Language booleanDomain} (C : Instance Γ)
    (P' : Finset (Fin C.numVars))
    (S : Fin C.numVars → Finset (Fin C.numVars)) (α : Fin C.numVars → Bool)
    (hgt : ∀ p ∈ P', ∀ j ∈ S p, p < j)
    (hfree : ∀ p ∈ P', ∀ j ∈ S p, j ∉ P')
    (hsol : ∀ φ : Fin C.numVars → booleanDomain,
      φ ∈ C.solutions ↔
        ∀ p ∈ P', eval (fun i ↦ (φ i : ℚ)) (rrefPoly p (S p) (α p)) = 0) :
    _root_.MonomialOrder.lex.IsReducedGroebnerBasis
      (lexBasisOfRREF P' S α) C.combinatorialIdeal := by
  classical
  let m := _root_.MonomialOrder.lex (σ := Fin C.numVars)
  set G₁ := lexBasisOfRREF P' S α
  have hvar_deg : ∀ g ∈ G₁, ∃ i : Fin C.numVars, ∃ e : ℕ, 1 ≤ e ∧
      g ≠ 0 ∧ m.Monic g ∧ m.degree g = Finsupp.single i e ∧
      ((i ∈ P' ∧ e = 1 ∧ g = rrefPoly i (S i) (α i)) ∨
       (i ∉ P' ∧ e = 2 ∧ g = boolSquarePoly i)) := by
    rintro g (⟨p, hp, rfl⟩ | ⟨j, hj, rfl⟩)
    · obtain ⟨hne, hdeg, hmon⟩ := lex_degree_rrefPoly p (S p) (α p) (hgt p hp)
      exact ⟨p, 1, le_rfl, hne, hmon, hdeg, Or.inl ⟨hp, rfl, rfl⟩⟩
    · have hj' : j ∉ P' := by simpa using hj
      obtain ⟨hne, hdeg, hmon⟩ := lex_degree_boolSquarePoly j
      exact ⟨j, 2, by omega, hne, hmon, hdeg, Or.inr ⟨hj', rfl, rfl⟩⟩
  have hGB_span : m.IsGroebnerBasis G₁ (Ideal.span G₁) := by
    refine (buchberger_criterion m rfl).2 fun g₁ hg₁ g₂ hg₂ hne ↦ ?_
    obtain ⟨i₁, e₁, _, _, _, hd₁, hc₁⟩ := hvar_deg g₁ hg₁
    obtain ⟨i₂, e₂, _, _, _, hd₂, hc₂⟩ := hvar_deg g₂ hg₂
    have hi_ne : i₁ ≠ i₂ := by
      rintro rfl
      rcases hc₁ with ⟨h1, _, rfl⟩ | ⟨h1, _, rfl⟩ <;>
        rcases hc₂ with ⟨h2, _, rfl⟩ | ⟨h2, _, rfl⟩
      · exact hne rfl
      · exact h2 h1
      · exact h1 h2
      · exact hne rfl
    refine isRemainder_sPolynomial_zero_of_disjoint hg₁ hg₂ ?_
    rw [hd₁, hd₂]
    exact disjoint_support_single_of_ne hi_ne e₁ e₂
  have hred_prop : ∀ g ∈ G₁, ∀ c ∈ g.support, ∀ h ∈ G₁, h ≠ g → ¬ m.degree h ≤ c := by
    intro g hg c hc h hh hne hle
    obtain ⟨ig, _, _, _, _, _, hcg⟩ := hvar_deg g hg
    obtain ⟨ih, eh, _, _, _, hdh, hch⟩ := hvar_deg h hh
    rw [hdh] at hle
    have hcih : eh ≤ c ih := by simpa using hle ih
    rcases hcg with ⟨hig, _, rfl⟩ | ⟨hig, _, rfl⟩
    · rcases Finset.mem_union.1 (support_sub (σ := Fin C.numVars) _ _ hc) with hX | hR
      · have hceq : c = Finsupp.single ig 1 := by
          by_contra h; exact (mem_support_iff.1 hX) (by simp [coeff_X, Ne.symm h])
        subst hceq
        rcases hch with ⟨_, rfl, rfl⟩ | ⟨hih, rfl, _⟩
        · have heq : ih = ig := by
            by_contra hne'
            rw [Finsupp.single_eq_of_ne hne'] at hcih
            omega
          exact hne (by rw [heq])
        · by_cases heq : ih = ig
          · exact hih (heq ▸ hig)
          · rw [Finsupp.single_eq_of_ne heq] at hcih; omega
      · have hbound := support_regLift_le_one hR ih
        rcases hch with ⟨hih, rfl, _⟩ | ⟨_, rfl, _⟩
        · have hnotS : ih ∉ S ig := fun hs ↦ hfree ig hig ih hs hih
          simp [hnotS] at hbound; omega
        · by_cases hs : ih ∈ S ig <;> simp [hs] at hbound <;> omega
    · dsimp only [boolSquarePoly] at hc
      rcases Finset.mem_union.1 (support_sub (σ := Fin C.numVars) _ _ hc) with hX2 | hX1
      · rw [X_pow_eq_monomial] at hX2
        have hceq : c = Finsupp.single ig 2 := Finset.mem_singleton.1 (support_monomial_subset hX2)
        subst hceq
        have heq : ih = ig := by
          by_contra hne'
          rw [Finsupp.single_eq_of_ne hne'] at hcih
          rcases hch with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
        subst heq
        rcases hch with ⟨hih, _, _⟩ | ⟨_, _, rfl⟩
        · exact hig hih
        · exact hne rfl
      · have hceq : c = Finsupp.single ig 1 := by
          by_contra h; exact (mem_support_iff.1 hX1) (by simp [coeff_X, Ne.symm h])
        subst hceq
        rcases hch with ⟨hih, rfl, _⟩ | ⟨_, rfl, _⟩
        · have heq : ih = ig := by
            by_contra hne'
            rw [Finsupp.single_eq_of_ne hne'] at hcih
            omega
          exact hig (heq ▸ hih)
        · by_cases heq : ih = ig
          · subst heq; simp at hcih
          · rw [Finsupp.single_eq_of_ne heq] at hcih; omega
  have hspan_eq : Ideal.span G₁ = C.combinatorialIdeal := by
    have hdom_free : ∀ j ∉ P', domainPolynomial booleanDomain j ∈ Ideal.span G₁ := fun j hj ↦ by
      rw [← boolSquarePoly_eq_domainPolynomial]
      exact Ideal.subset_span (Set.mem_union_right _ ⟨j, by simpa using hj, rfl⟩)
    have hloc : zeroLocus ℚ (Ideal.span G₁) = C.solutionPoints := by
      ext x
      rw [zeroLocus_span, Instance.mem_solutionPoints_iff]
      constructor
      · intro hx
        have hxB : ∀ i : Fin C.numVars, x i ∈ booleanDomain := by
          intro i
          by_cases hi : i ∈ P'
          · have hr : eval x (rrefPoly i (S i) (α i)) = 0 := by
              simpa using hx _ (Set.mem_union_left _ ⟨i, hi, rfl⟩)
            have hxi : x i = eval x (regLift (S i) (α i)) := by
              rw [rrefPoly, map_sub, eval_X] at hr
              exact sub_eq_zero.1 hr
            have hfree_B : ∀ j ∈ S i, x j = 0 ∨ x j = 1 := fun j hj ↦ by
              have hsq : eval x (domainPolynomial booleanDomain j) = 0 := by
                rw [← boolSquarePoly_eq_domainPolynomial]
                simpa using hx _ (Set.mem_union_right _ ⟨j, by simpa using hfree i hi j hj, rfl⟩)
              exact mem_booleanDomain_iff.1 ((eval_domainPoly_eq_zero_iff _ _ _).1 hsq)
            have hwh : eval x (whChar (S i)) = 1 ∨ eval x (whChar (S i)) = -1 := by
              simp only [whChar, map_prod]
              have hfac : ∀ j ∈ S i, eval x (1 - 2 * X j) = 1 ∨ eval x (1 - 2 * X j) = -1 := by
                intro j hj
                rw [map_sub, map_one, map_mul, map_ofNat, eval_X]
                rcases hfree_B j hj with h0 | h1
                · left; norm_num [h0]
                · right; norm_num [h1]
              have hprod_pm : ∀ U : Finset (Fin C.numVars),
                  (∀ j ∈ U, eval x (1 - 2 * X j) = 1 ∨ eval x (1 - 2 * X j) = -1) →
                  (∏ j ∈ U, eval x (1 - 2 * X j)) = 1 ∨
                    (∏ j ∈ U, eval x (1 - 2 * X j)) = -1 := by
                intro U
                induction U using Finset.induction with
                | empty => intro _; left; simp
                | @insert a s has ih =>
                  intro hf
                  rw [Finset.prod_insert has]
                  rcases hf a (Finset.mem_insert_self a s) with ha | ha <;>
                    rcases ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) with hs | hs <;>
                    rw [ha, hs] <;> norm_num
              exact hprod_pm (S i) hfac
            rw [mem_booleanDomain_iff, hxi, regLift, map_mul, eval_C, map_sub, map_one,
              map_mul, eval_C]
            cases hα : α i <;> rcases hwh with hw | hw <;> rw [hw] <;> norm_num [boolSign]
          · have hsq : eval x (domainPolynomial booleanDomain i) = 0 := by
              rw [← boolSquarePoly_eq_domainPolynomial]
              simpa using hx _ (Set.mem_union_right _ ⟨i, by simpa using hi, rfl⟩)
            exact (eval_domainPoly_eq_zero_iff _ _ _).1 hsq
        let φ : Fin C.numVars → booleanDomain := fun i ↦ ⟨x i, hxB i⟩
        refine ⟨φ, (hsol φ).2 fun p hp ↦ ?_, rfl⟩
        simpa [φ] using hx _ (Set.mem_union_left _ ⟨p, hp, rfl⟩)
      · rintro ⟨φ, hφ, rfl⟩ g (⟨p, hp, rfl⟩ | ⟨j, _, rfl⟩)
        · simpa using (hsol φ).1 hφ p hp
        · dsimp only
          rw [boolSquarePoly_eq_domainPolynomial]
          simp
    have hdom_all : ∀ i : Fin C.numVars, domainPolynomial booleanDomain i ∈ Ideal.span G₁ := by
      intro i
      by_cases hi : i ∈ P'
      · set M := regLift (S i) (α i)
        have hM_sq : M ^ 2 - M ∈ Ideal.span G₁ := by
          have hwh_sq : (whChar (S i)) ^ 2 - 1 ∈ Ideal.span G₁ := by
            have hfac_mem :
                ∀ j ∈ S i, (1 - 2 * (X j : MvPolynomial (Fin C.numVars) ℚ)) ^ 2 - 1 ∈
                  Ideal.span G₁ := by
              intro j hj
              have hmem := hdom_free j (hfree i hi j hj)
              rw [← boolSquarePoly_eq_domainPolynomial, boolSquarePoly] at hmem
              have hid : (1 - 2 * (X j : MvPolynomial (Fin C.numVars) ℚ)) ^ 2 - 1 =
                  4 * (X j ^ 2 - X j) := by ring
              rw [hid]
              exact (Ideal.span G₁).mul_mem_left _ hmem
            rw [whChar]
            have hprod_mem : ∀ U : Finset (Fin C.numVars),
                (∀ j ∈ U, (1 - 2 * (X j : MvPolynomial (Fin C.numVars) ℚ)) ^ 2 - 1 ∈
                  Ideal.span G₁) →
                (∏ j ∈ U, (1 - 2 * X j)) ^ 2 - 1 ∈ Ideal.span G₁ := by
              intro U
              induction U using Finset.induction with
              | empty => intro _; simp
              | @insert a s has ih =>
                intro hf; rw [Finset.prod_insert has, mul_pow]
                have hdecomp :
                    (1 - 2 * (X a : MvPolynomial (Fin C.numVars) ℚ)) ^ 2 *
                      (∏ j ∈ s, (1 - 2 * X j)) ^ 2 - 1 =
                    (∏ j ∈ s, (1 - 2 * X j)) ^ 2 * ((1 - 2 * X a) ^ 2 - 1) +
                      ((∏ j ∈ s, (1 - 2 * X j)) ^ 2 - 1) := by ring
                rw [hdecomp]
                exact (Ideal.span G₁).add_mem
                  ((Ideal.span G₁).mul_mem_left _ (hf a (Finset.mem_insert_self a s)))
                  (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
            exact hprod_mem (S i) hfac_mem
          let cR : ℚ → MvPolynomial (Fin C.numVars) ℚ := MvPolynomial.C
          have hsign_sq : cR (boolSign (α i)) ^ 2 = 1 := by
            dsimp only [cR]; rw [← map_pow]
            cases α i <;> norm_num [boolSign]
          have hM_id : M ^ 2 - M = cR (1 / 4 : ℚ) * ((whChar (S i)) ^ 2 - 1) := by
            have h12 : cR (1 / 2 : ℚ) ^ 2 = cR (1 / 4 : ℚ) := by
              dsimp only [cR]; rw [← map_pow]; norm_num
            have h14 : cR (1 / 4 : ℚ) * 2 = cR (1 / 2 : ℚ) := by
              dsimp only [cR]; rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
            have hsub : cR (1 / 4 : ℚ) - cR (1 / 2 : ℚ) = -cR (1 / 4 : ℚ) := by
              dsimp only [cR]; rw [← map_sub, ← map_neg]; norm_num
            change (cR (1 / 2) * (1 - cR (boolSign (α i)) * whChar (S i))) ^ 2 -
              cR (1 / 2) * (1 - cR (boolSign (α i)) * whChar (S i)) = _
            calc _ = cR (1 / 4) * cR (boolSign (α i)) ^ 2 * whChar (S i) ^ 2 +
                  (cR (1 / 4) - cR (1 / 2)) +
                  (cR (1 / 2) - cR (1 / 4) * 2) * cR (boolSign (α i)) * whChar (S i) := by
                    rw [← h12]; ring
              _ = cR (1 / 4) * (whChar (S i) ^ 2 - 1) := by
                    rw [h14, sub_self, zero_mul, zero_mul, add_zero, hsign_sq, mul_one, hsub]; ring
          rw [hM_id]; exact (Ideal.span G₁).mul_mem_left _ hwh_sq
        have hR_mem : X i - M ∈ Ideal.span G₁ :=
          Ideal.subset_span (Set.mem_union_left _ ⟨i, hi, rfl⟩)
        rw [← boolSquarePoly_eq_domainPolynomial, boolSquarePoly]
        have hdecomp : X i ^ 2 - X i = (X i + M - 1) * (X i - M) + (M ^ 2 - M) := by ring
        rw [hdecomp]
        exact (Ideal.span G₁).add_mem ((Ideal.span G₁).mul_mem_left _ hR_mem) hM_sq
      · exact hdom_free i hi
    exact C.eq_combinatorialIdeal_of_zeroLocus_eq (Ideal.span G₁) hdom_all hloc
  refine ⟨hspan_eq ▸ hGB_span, fun g hg ↦ (hvar_deg g hg).choose_spec.choose_spec.2.1,
    fun g hg ↦ (hvar_deg g hg).choose_spec.choose_spec.2.2.1, hred_prop⟩

/-- **Lemma 3.3 (`lemma:Groebnerlex`, `eq:GrobBasisLex`, `main.tex:659–665`, leading-pivots form).**
When the RREF equations have leading variables `x₀, …, x_{r-1}` (`r ≤ n`) and supports contained in
the free variables `{x_r, …, x_{n-1}}`, the set
`G₁ = {R'₀, …, R'_{r-1}, x_r² - x_r, …, x_{n-1}² - x_{n-1}}` is the reduced monic `lex` Gröbner
basis of `C.combinatorialIdeal`. -/
theorem lemma_groebner_lex {Γ : Language booleanDomain} (C : Instance Γ) (r : ℕ)
    (S : Fin C.numVars → Finset (Fin C.numVars)) (α : Fin C.numVars → Bool)
    (hsupp : ∀ i : Fin C.numVars, i.val < r → ∀ j ∈ S i, r ≤ j.val)
    (hsol : ∀ φ : Fin C.numVars → booleanDomain,
      φ ∈ C.solutions ↔
        ∀ i : Fin C.numVars, i.val < r →
          eval (fun k ↦ (φ k : ℚ)) (rrefPoly i (S i) (α i)) = 0) :
    _root_.MonomialOrder.lex.IsReducedGroebnerBasis
      (lexBasisOfRREF (Finset.univ.filter fun i : Fin C.numVars ↦ i.val < r) S α)
      C.combinatorialIdeal := by
  let P : Finset (Fin C.numVars) := Finset.univ.filter fun i ↦ i.val < r
  refine lemma_groebner_lex_rref C P S α
    (fun p hp j hj ↦ Fin.lt_def.2 (lt_of_lt_of_le (Finset.mem_filter.1 hp).2
      (hsupp p (Finset.mem_filter.1 hp).2 j hj)))
    (fun p hp j hj hjP ↦ not_lt_of_ge (hsupp p (Finset.mem_filter.1 hp).2 j hj)
      (Finset.mem_filter.1 hjP).2)
    (fun φ ↦ (hsol φ).trans ⟨fun h p hp ↦ h p (Finset.mem_filter.1 hp).2,
      fun h i hi ↦ h i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)⟩)

end LexGroebnerBasis

end Papers.arxiv_2410_22102
