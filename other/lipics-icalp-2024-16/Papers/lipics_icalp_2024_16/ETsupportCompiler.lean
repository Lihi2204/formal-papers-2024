module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   and Pulkit Sinha, "NP-Hardness of Testing Equivalence to Sparse Polynomials and to
   Constant-Support Polynomials", lipics-icalp-2024-16, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.16. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_16.ETsparseCompiler
public import Papers.lipics_icalp_2024_16.ETsupportForward
public import Papers.lipics_icalp_2024_16.ETsupportReverse

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Exponent Sparse Compiler and Theorem 16 (`ETsupport` / `ETsupportStep`)

This module provides the binary-exponent polynomial-time compiler for `etSuppPoly` and proves
Theorem 16 of `lipics-icalp-2024-16`:

* `litSqTerms` and `compileETSupport p σ ψ`, along with exact algebraic evaluation
  `compileETSupport_toMvPoly : (compileETSupport (ringChar F) σ ψ).toMvPoly F = etSuppPoly F σ ψ`.
* Polynomial-time computability (`computableInPolyTime_kSubsets`, `computableInPolyTime_supExp`,
  `computableInPolyTime_compileETSupport`) targeting `encSparsePolyBinary`.
* Theorem 16 (`theorem16_ETsupport`, `theorem16_ETsupportStep`): for any constant `σ ≥ 6` and any
  field `F` with `ringChar F = 0 ∨ σ + 1 < ringChar F`, both `ETsupport F` (under `encETsupport`)
  and `ETsupportStep F σ` (under `encSparsePolyBinary`) are `NP`-hard.
-/

public section

namespace Papers.lipics_icalp_2024_16

open Cslib Cslib.Complexity MvPolynomial Turing.MultiTapeTM

section SupportCompiler

/-- Quadratic expansion terms for `(X yVar - (if pol then 0 else 1) * X xVar) ^ 2`. -/
@[expose] def litSqTerms (yVar xVar : ℕ) (pol : Bool) : List (ℤ × List (ℕ × ℕ)) :=
  if pol then [((1 : ℤ), [(yVar, 2)])]
  else [((1 : ℤ), [(yVar, 2)]), ((-2 : ℤ), [(yVar, 1), (xVar, 1)]), ((1 : ℤ), [(xVar, 2)])]

/-- Evaluating `litSqTerms` matches `(X y - C (if pol then 0 else 1) * X x) ^ 2`. -/
theorem SparsePoly.toMvPoly_litSqTerms (F : Type*) [CommRing F] {n yVar xVar : ℕ}
    (hy : yVar < n) (hx : xVar < n) (pol : Bool) :
    (SparsePoly.mk n (litSqTerms yVar xVar pol)).toMvPoly F =
      (X ⟨yVar, hy⟩ - C (if pol then (0 : F) else 1) * X ⟨xVar, hx⟩) ^ 2 := by
  cases pol <;>
    simp [litSqTerms, SparsePoly.toMvPoly_spec, hy, hx, sub_sq] ; ring

/-- Binary-exponent sparse-polynomial compiler for the Section 5 reduction gadget `etSuppPoly`. -/
@[expose] def compileETSupport (p σ : ℕ) (ψ : Normalized3CNF) : SparsePoly :=
  let n := ψ.numVars
  let m := ψ.clauses.length
  let ps := supPList σ n
  let qs := supQList σ n
  let rTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range m).flatMap fun k ↦
      let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
      let l1 := litSqTerms (σ - 5 + n + min c.l1.1 (n - 1)) (σ - 5 + min c.l1.1 (n - 1)) c.l1.2
      let l2 := litSqTerms (σ - 5 + n + min c.l2.1 (n - 1)) (σ - 5 + min c.l2.1 (n - 1)) c.l2.2
      let l3 := litSqTerms (σ - 5 + n + min c.l3.1 (n - 1)) (σ - 5 + min c.l3.1 (n - 1)) c.l3.2
      let zExp := (List.range (σ - 5)).map fun t ↦ (t, supExp p σ k)
      mulTermLists (mulTermLists (mulTermLists l1 l2) l3) [((1 : ℤ), zExp)]
  let pTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range ps.length).map fun j ↦
      ((1 : ℤ), (ps.getD j []).map fun v ↦ (v, supExp p σ (m + j)))
  let qTerms : List (ℤ × List (ℕ × ℕ)) :=
    (List.range qs.length).map fun j ↦
      let d := supExp p σ (m + ps.length + j)
      let zHead := if Even σ then [] else [(0, d)]
      let pairList := (qs.getD j []).flatMap fun i ↦ [(σ - 5 + i, d), (σ - 5 + n + i, d)]
      ((1 : ℤ), zHead ++ pairList)
  ⟨supNumVars σ n, rTerms ++ pTerms ++ qTerms⟩

/-- Exact evaluation theorem: `(compileETSupport (ringChar F) σ ψ).toMvPoly F` equals
`etSuppPoly F σ ψ` when `6 ≤ σ` and `1 ≤ ψ.numVars`. -/
theorem compileETSupport_toMvPoly (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    {ψ : Normalized3CNF} (hn : 1 ≤ ψ.numVars) :
    (compileETSupport (ringChar F) σ ψ).toMvPoly F = etSuppPoly F σ ψ := by
  let n := ψ.numVars
  let nv := supNumVars σ n
  have hnv_z : ∀ t : ℕ, t < σ - 5 → t < nv := fun t ht ↦ by
    dsimp [nv]; rw [supNumVars_spec]; omega
  have hsum_range : ∀ (m : ℕ) (f : ℕ → MvPolynomial (Fin nv) F),
      ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := fun m f ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ]
  have hflatMap : ∀ {α : Type} (l : List α) (g : α → List (ℤ × List (ℕ × ℕ))),
      (SparsePoly.mk nv (l.flatMap g)).toMvPoly F =
        (l.map fun x ↦ (SparsePoly.mk nv (g x)).toMvPoly F).sum := fun l g ↦ by
    induction l with
    | nil => simp [SparsePoly.toMvPoly_spec]
    | cons a l ih =>
      rw [List.flatMap_cons, SparsePoly.toMvPoly_append, ih, List.map_cons, List.sum_cons]
  have hprod_pow : ∀ {α : Type} (l : List α) (g : α → MvPolynomial (Fin nv) F) (d : ℕ),
      (l.map fun x ↦ g x ^ d).prod = (l.map g).prod ^ d := fun l g d ↦ by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, mul_pow]
  dsimp only [compileETSupport]
  rw [SparsePoly.toMvPoly_append, SparsePoly.toMvPoly_append]
  have hr : (SparsePoly.mk nv ((List.range ψ.clauses.length).flatMap fun k ↦
      let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
      let l1 := litSqTerms (σ - 5 + n + min c.l1.1 (n - 1)) (σ - 5 + min c.l1.1 (n - 1)) c.l1.2
      let l2 := litSqTerms (σ - 5 + n + min c.l2.1 (n - 1)) (σ - 5 + min c.l2.1 (n - 1)) c.l2.2
      let l3 := litSqTerms (σ - 5 + n + min c.l3.1 (n - 1)) (σ - 5 + min c.l3.1 (n - 1)) c.l3.2
      let zExp := (List.range (σ - 5)).map fun t ↦ (t, supExp (ringChar F) σ k)
      mulTermLists (mulTermLists (mulTermLists l1 l2) l3) [((1 : ℤ), zExp)])).toMvPoly F =
      supRSum F σ ψ := by
    rw [hflatMap, hsum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [supClausePoly_spec]
    have hn0 : ψ.numVars ≠ 0 := by omega
    simp only [hn0, ↓reduceDIte]
    rw [SparsePoly.toMvPoly_mulTermLists, SparsePoly.toMvPoly_mulTermLists,
      SparsePoly.toMvPoly_mulTermLists]
    set c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
    have hy1 : σ - 5 + n + min c.l1.1 (n - 1) < nv := by
      dsimp [nv]; rw [supNumVars_spec]; omega
    have hx1 : σ - 5 + min c.l1.1 (n - 1) < nv := by
      dsimp [nv]; rw [supNumVars_spec]; omega
    have hy2 : σ - 5 + n + min c.l2.1 (n - 1) < nv := by
      dsimp [nv]; rw [supNumVars_spec]; omega
    have hx2 : σ - 5 + min c.l2.1 (n - 1) < nv := by
      dsimp [nv]; rw [supNumVars_spec]; omega
    have hy3 : σ - 5 + n + min c.l3.1 (n - 1) < nv := by
      dsimp [nv]; rw [supNumVars_spec]; omega
    have hx3 : σ - 5 + min c.l3.1 (n - 1) < nv := by
      dsimp [nv]; rw [supNumVars_spec]; omega
    have hl1 := SparsePoly.toMvPoly_litSqTerms F hy1 hx1 c.l1.2
    have hl2 := SparsePoly.toMvPoly_litSqTerms F hy2 hx2 c.l2.2
    have hl3 := SparsePoly.toMvPoly_litSqTerms F hy3 hx3 c.l3.2
    have hz : (SparsePoly.mk nv
        [((1 : ℤ), (List.range (σ - 5)).map fun t ↦ (t, supExp (ringChar F) σ k))]).toMvPoly F =
        (∏ t : Fin (σ - 5), X (supVarZ σ ψ.numVars t)) ^ supExp (ringChar F) σ k := by
      rw [SparsePoly.toMvPoly_spec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, map_one,
        one_mul, add_zero, List.map_map, Function.comp_def]
      have hmap : ((List.range (σ - 5)).map fun t ↦
          if h : t < nv then (X ⟨t, h⟩ : MvPolynomial (Fin nv) F) ^ supExp (ringChar F) σ k
          else 1) =
          (List.range (σ - 5)).map fun t ↦
            (if h : t < σ - 5 then (X (supVarZ σ n ⟨t, h⟩) : MvPolynomial (Fin nv) F)
            else 1) ^ supExp (ringChar F) σ k := by
        refine List.map_congr_left fun t ht ↦ ?_
        have hlt : t < σ - 5 := List.mem_range.mp ht
        simp only [hlt, hnv_z t hlt, ↓reduceDIte]
        rfl
      have hprod_fin : ∀ (m : ℕ) (g : ℕ → MvPolynomial (Fin nv) F),
          ((List.range m).map g).prod = ∏ t : Fin m, g t.1 := by
        intro m g
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
            List.prod_singleton, Fin.prod_univ_castSucc]
          rfl
      have hfin : (∏ t : Fin (σ - 5), (X (supVarZ σ n t) : MvPolynomial (Fin nv) F)) =
          ((List.range (σ - 5)).map fun t ↦
            if h : t < σ - 5 then (X (supVarZ σ n ⟨t, h⟩) : MvPolynomial (Fin nv) F)
            else 1).prod := by
        rw [hprod_fin]
        exact Finset.prod_congr rfl fun t _ ↦ by simp [t.isLt]
      rw [hmap, hprod_pow, ← hfin]
    rw [hl1, hl2, hl3, hz]
    have hxy :
        (X ⟨σ - 5 + n + min c.l1.1 (n - 1), hy1⟩ : MvPolynomial (Fin nv) F) =
          X (supVarY σ n ⟨min c.l1.1 (n - 1), by omega⟩) ∧
        (X ⟨σ - 5 + min c.l1.1 (n - 1), hx1⟩ : MvPolynomial (Fin nv) F) =
          X (supVarX σ n ⟨min c.l1.1 (n - 1), by omega⟩) ∧
        (X ⟨σ - 5 + n + min c.l2.1 (n - 1), hy2⟩ : MvPolynomial (Fin nv) F) =
          X (supVarY σ n ⟨min c.l2.1 (n - 1), by omega⟩) ∧
        (X ⟨σ - 5 + min c.l2.1 (n - 1), hx2⟩ : MvPolynomial (Fin nv) F) =
          X (supVarX σ n ⟨min c.l2.1 (n - 1), by omega⟩) ∧
        (X ⟨σ - 5 + n + min c.l3.1 (n - 1), hy3⟩ : MvPolynomial (Fin nv) F) =
          X (supVarY σ n ⟨min c.l3.1 (n - 1), by omega⟩) ∧
        (X ⟨σ - 5 + min c.l3.1 (n - 1), hx3⟩ : MvPolynomial (Fin nv) F) =
          X (supVarX σ n ⟨min c.l3.1 (n - 1), by omega⟩) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2.1, hxy.2.2.2.2.1, hxy.2.2.2.2.2]
    dsimp only [n, nv, c]
    ring
  have hp : (SparsePoly.mk nv ((List.range (supPList σ n).length).map fun j ↦
      ((1 : ℤ), ((supPList σ n).getD j []).map fun v ↦
        (v, supExp (ringChar F) σ (ψ.clauses.length + j))))).toMvPoly F =
      supPSum F σ ψ := by
    rw [SparsePoly.toMvPoly_spec, supPSum_spec]
    rw [List.map_map, hsum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    dsimp only [Function.comp_def]
    rw [supPPoly_spec]
    simp only [Int.cast_one, map_one, one_mul, List.map_map, Function.comp_def]
    have hmem : (supPList σ n).getD j [] ∈ supPList σ n := by
      rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj
    obtain ⟨_, _, hlt⟩ := (mem_kSubsets _ _ _).mp hmem
    have hmap : (((supPList σ n).getD j []).map fun x ↦
        if h : x < nv then (X ⟨x, h⟩ : MvPolynomial (Fin nv) F) ^
          supExp (ringChar F) σ (ψ.clauses.length + j)
        else 1) =
        ((supPList σ n).getD j []).map fun v ↦
          (if h : v < (σ - 5) + n then (X (supVarZX σ n ⟨v, h⟩) : MvPolynomial (Fin nv) F)
          else 1) ^ supExp (ringChar F) σ (ψ.clauses.length + j) := by
      refine List.map_congr_left fun v hv ↦ ?_
      have hvt : v < (σ - 5) + n := hlt v hv
      have hvn : v < nv := by dsimp [nv]; rw [supNumVars_spec]; omega
      simp only [hvt, hvn, ↓reduceDIte]
      rfl
    rw [hmap, hprod_pow]
  have hq : (SparsePoly.mk nv ((List.range (supQList σ n).length).map fun j ↦
      let d := supExp (ringChar F) σ (ψ.clauses.length + (supPList σ n).length + j)
      let zHead := if Even σ then [] else [(0, d)]
      let pairList :=
        ((supQList σ n).getD j []).flatMap fun i ↦ [(σ - 5 + i, d), (σ - 5 + n + i, d)]
      ((1 : ℤ), zHead ++ pairList))).toMvPoly F =
      supQSum F σ ψ := by
    rw [SparsePoly.toMvPoly_spec, supQSum_spec]
    rw [List.map_map, hsum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    dsimp only [Function.comp_def]
    rw [supQPoly_spec]
    simp only [Int.cast_one, map_one, one_mul, List.map_append, List.prod_append]
    have hmem : (supQList σ n).getD j [] ∈ supQList σ n := by
      rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj
    obtain ⟨_, _, hlt⟩ := (mem_kSubsets _ _ _).mp hmem
    let d := supExp (ringChar F) σ (ψ.clauses.length + (supPList σ n).length + j)
    have hpair : ((((supQList σ n).getD j []).flatMap fun i ↦
        [(σ - 5 + i, d), (σ - 5 + n + i, d)]).map fun ve ↦
          if h : ve.1 < nv then (X ⟨ve.1, h⟩ : MvPolynomial (Fin nv) F) ^ ve.2 else 1).prod =
        (((supQList σ n).getD j []).map fun i ↦
          if h : i < n then (X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i,
            h⟩) : MvPolynomial (Fin nv) F)
          else 1).prod ^ d := by
      have hgen : ∀ l : List ℕ, (∀ i ∈ l, i < n) →
          ((l.flatMap fun i ↦ [(σ - 5 + i, d), (σ - 5 + n + i, d)]).map fun ve ↦
            if h : ve.1 < nv then (X ⟨ve.1, h⟩ : MvPolynomial (Fin nv) F) ^ ve.2 else 1).prod =
          (l.map fun i ↦
            if h : i < n then (X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i,
              h⟩) : MvPolynomial (Fin nv) F)
            else 1).prod ^ d := by
        intro l hltl
        induction l with
        | nil => simp
        | cons a tl ih =>
          have ha : a < n := hltl a List.mem_cons_self
          have hax : σ - 5 + a < nv := by dsimp [nv]; rw [supNumVars_spec]; omega
          have hay : σ - 5 + n + a < nv := by dsimp [nv]; rw [supNumVars_spec]; omega
          have hrhs : ((a :: tl).map fun i ↦
              if h : i < n then (X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i,
                h⟩) : MvPolynomial (Fin nv) F)
              else 1).prod ^ d =
              (X (supVarX σ n ⟨a, ha⟩) * X (supVarY σ n ⟨a, ha⟩) : MvPolynomial (Fin nv) F) ^ d *
              (tl.map fun i ↦
                if h : i < n then (X (supVarX σ n ⟨i, h⟩) * X (supVarY σ n ⟨i,
                  h⟩) : MvPolynomial (Fin nv) F)
                else 1).prod ^ d := by
            simp [ha, mul_pow]
          rw [List.flatMap_cons, List.map_append, List.prod_append,
            ih (fun x hx ↦ hltl x (List.mem_cons_of_mem a hx)), hrhs]
          congr 1
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            hax, hay, ↓reduceDIte, mul_pow]
          rfl
      exact hgen _ hlt
    rw [hpair]
    by_cases he : Even σ
    · simp only [he, ↓reduceIte, List.map_nil, List.prod_nil, one_mul]
      rfl
    · have hz0 : 0 < σ - 5 := by
        have hm : σ % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ he (Nat.even_iff.mpr h)
        omega
      have hz0_nv : 0 < nv := by dsimp [nv]; rw [supNumVars_spec]; omega
      simp only [he, hz0, hz0_nv, ↓reduceIte, ↓reduceDIte, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, mul_pow]
      rfl
  rw [hr, hp, hq]
  rfl

/-! ### Polynomial-Time Computability -/

/-- Encoding of binary-exponent term lists `List (ℤ × List (ℕ × ℕ))`. -/
abbrev encTermListBinary : List (ℤ × List (ℕ × ℕ)) ↪ List Bool :=
  encList (encPair encIntBin (encList (encPair encUnary encNat)))

@[fun_prop]
theorem computableInPolyTime_kSubsets : ∀ k : ℕ,
    ComputableInPolyTime (fun m : ℕ ↦ kSubsets m k) encUnary (encList (encList encUnary))
  | 0 => ComputableInPolyTime.const [[]]
  | k + 1 =>
    ComputableInPolyTime.flatMapWithInput (by fun_prop)
      (ComputableInPolyTime.mapWithInput
        ((computableInPolyTime_kSubsets k).comp (ComputableInPolyTime.snd encUnary encUnary))
        (by fun_prop))

@[fun_prop]
theorem computableInPolyTime_supExp (p σ : ℕ) :
    ComputableInPolyTime (supExp p σ) encUnary encNat := by
  by_cases hp : p ≤ 1
  · have hu : ComputableInPolyTime (fun idx : ℕ ↦ σ + 1 + idx) encUnary encUnary := by fun_prop
    exact (computableInPolyTime_unaryToNat.comp hu).of_enc_eq fun idx ↦ by
      simp [supExp_def_eq, hp]
  · have hpow : ComputableInPolyTime (fun idx : ℕ ↦ p ^ (2 + idx) - 1) encUnary encNat :=
      ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const p) (by fun_prop))
        (ComputableInPolyTime.const 1)
    exact hpow.of_enc_eq fun idx ↦ by simp [supExp_def_eq, hp]

@[fun_prop]
theorem computableInPolyTime_litSqTerms {α : Type} {input : α ↪ List Bool}
    {yVar xVar : α → ℕ} {pol : α → Bool}
    (hy : ComputableInPolyTime yVar input encUnary)
    (hx : ComputableInPolyTime xVar input encUnary)
    (hpol : ComputableInPolyTime pol input encBool) :
    ComputableInPolyTime (fun a ↦ litSqTerms (yVar a) (xVar a) (pol a))
      input encTermListBinary := by
  have hthen : ComputableInPolyTime (fun a ↦ [((1 : ℤ), [(yVar a, 2)])])
      input encTermListBinary := by fun_prop
  have helse : ComputableInPolyTime
      (fun a ↦ [((1 : ℤ), [(yVar a, 2)]), ((-2 : ℤ), [(yVar a, 1), (xVar a, 1)]),
        ((1 : ℤ), [(xVar a, 2)])])
      input encTermListBinary := by fun_prop
  exact (ComputableInPolyTime.ite' hpol hthen helse).of_enc_eq fun a ↦ by
    unfold litSqTerms
    cases h : pol a <;> simp

@[fun_prop]
theorem computableInPolyTime_mulTermListsBinary {α : Type} {input : α ↪ List Bool}
    {f₁ f₂ : α → List (ℤ × List (ℕ × ℕ))}
    (hf₁ : ComputableInPolyTime f₁ input encTermListBinary)
    (hf₂ : ComputableInPolyTime f₂ input encTermListBinary) :
    ComputableInPolyTime (fun a ↦ mulTermLists (f₁ a) (f₂ a)) input encTermListBinary := by
  simp_rw [mulTermLists_spec]
  refine ComputableInPolyTime.flatMapWithInput hf₁ ?_
  have hf₂' : ComputableInPolyTime (fun q : α × (ℤ × List (ℕ × ℕ)) ↦ f₂ q.1)
      (encPair input (encPair encIntBin (encList (encPair encUnary encNat))))
      encTermListBinary :=
    hf₂.comp (by fun_prop)
  refine ComputableInPolyTime.mapWithInput hf₂' ?_
  have hc : ComputableInPolyTime
      (fun r : (α × (ℤ × List (ℕ × ℕ))) × (ℤ × List (ℕ × ℕ)) ↦ r.1.2.1 * r.2.1)
      (encPair (encPair input (encPair encIntBin (encList (encPair encUnary encNat))))
        (encPair encIntBin (encList (encPair encUnary encNat)))) encIntBin :=
    ComputableInPolyTime.intBin_mul' (by fun_prop) (by fun_prop)
  have he : ComputableInPolyTime
      (fun r : (α × (ℤ × List (ℕ × ℕ))) × (ℤ × List (ℕ × ℕ)) ↦ r.1.2.2 ++ r.2.2)
      (encPair (encPair input (encPair encIntBin (encList (encPair encUnary encNat))))
        (encPair encIntBin (encList (encPair encUnary encNat))))
      (encList (encPair encUnary encNat)) := by fun_prop
  exact hc.prod he

/-- `compileETSupport p σ` is computable in polynomial time targeting `encSparsePolyBinary`. -/
@[fun_prop]
theorem computableInPolyTime_compileETSupport (p σ : ℕ) :
    ComputableInPolyTime (compileETSupport p σ) encNormalized3CNF encSparsePolyBinary := by
  have hr : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦
        (List.range ψ.clauses.length).flatMap fun k ↦
          let c := ψ.clauses.getD k ⟨(0, false), (0, false), (0, false)⟩
          let l1 := litSqTerms (σ - 5 + ψ.numVars + min c.l1.1 (ψ.numVars - 1))
            (σ - 5 + min c.l1.1 (ψ.numVars - 1)) c.l1.2
          let l2 := litSqTerms (σ - 5 + ψ.numVars + min c.l2.1 (ψ.numVars - 1))
            (σ - 5 + min c.l2.1 (ψ.numVars - 1)) c.l2.2
          let l3 := litSqTerms (σ - 5 + ψ.numVars + min c.l3.1 (ψ.numVars - 1))
            (σ - 5 + min c.l3.1 (ψ.numVars - 1)) c.l3.2
          let zExp := (List.range (σ - 5)).map fun t ↦ (t, supExp p σ k)
          mulTermLists (mulTermLists (mulTermLists l1 l2) l3) [((1 : ℤ), zExp)])
      encNormalized3CNF encTermListBinary := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    have hc : ComputableInPolyTime
        (fun qk : Normalized3CNF × ℕ ↦
          qk.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)
        (encPair encNormalized3CNF encUnary) encClause3 :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop)
        (⟨(0, false), (0, false), (0, false)⟩ : Clause3)
    have hlit : ∀ (proj : Clause3 → ℕ × Bool),
        ComputableInPolyTime proj encClause3 (encPair encUnary encBool) →
        ComputableInPolyTime
          (fun qk : Normalized3CNF × ℕ ↦
            let l := proj (qk.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)
            litSqTerms (σ - 5 + qk.1.numVars + min l.1 (qk.1.numVars - 1))
              (σ - 5 + min l.1 (qk.1.numVars - 1)) l.2)
          (encPair encNormalized3CNF encUnary) encTermListBinary := by
      intro proj hproj
      have hl : ComputableInPolyTime
          (fun qk : Normalized3CNF × ℕ ↦
            proj (qk.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩))
          (encPair encNormalized3CNF encUnary) (encPair encUnary encBool) := hproj.comp hc
      have hv : ComputableInPolyTime
          (fun qk : Normalized3CNF × ℕ ↦
            (proj (qk.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).1)
          (encPair encNormalized3CNF encUnary) encUnary :=
        (ComputableInPolyTime.fst encUnary encBool).comp hl
      have hpol : ComputableInPolyTime
          (fun qk : Normalized3CNF × ℕ ↦
            (proj (qk.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).2)
          (encPair encNormalized3CNF encUnary) encBool :=
        (ComputableInPolyTime.snd encUnary encBool).comp hl
      have hmin : ComputableInPolyTime
          (fun qk : Normalized3CNF × ℕ ↦
            min (proj (qk.1.clauses.getD qk.2 ⟨(0, false), (0, false), (0, false)⟩)).1
              (qk.1.numVars - 1))
          (encPair encNormalized3CNF encUnary) encUnary :=
        ComputableInPolyTime.unary_min' hv (by fun_prop)
      exact computableInPolyTime_litSqTerms (by fun_prop) (by fun_prop) hpol
    have hl1 := hlit Clause3.l1 computableInPolyTime_clause_l1
    have hl2 := hlit Clause3.l2 computableInPolyTime_clause_l2
    have hl3 := hlit Clause3.l3 computableInPolyTime_clause_l3
    have hzExp : ComputableInPolyTime
        (fun qk : Normalized3CNF × ℕ ↦
          ((1 : ℤ), (List.range (σ - 5)).map fun t ↦ (t, supExp p σ qk.2)))
        (encPair encNormalized3CNF encUnary)
        (encPair encIntBin (encList (encPair encUnary encNat))) := by
      have hzlist : ComputableInPolyTime
          (fun qk : Normalized3CNF × ℕ ↦
            (List.range (σ - 5)).map fun t ↦ (t, supExp p σ qk.2))
          (encPair encNormalized3CNF encUnary) (encList (encPair encUnary encNat)) :=
        ComputableInPolyTime.mapWithInput (by fun_prop)
          ((ComputableInPolyTime.snd _ encUnary).prod
            ((computableInPolyTime_supExp p σ).comp (by fun_prop)))
      exact (ComputableInPolyTime.const (1 : ℤ)).prod hzlist
    have hzTerm : ComputableInPolyTime
        (fun qk : Normalized3CNF × ℕ ↦
          [((1 : ℤ), (List.range (σ - 5)).map fun t ↦ (t, supExp p σ qk.2))])
        (encPair encNormalized3CNF encUnary) encTermListBinary :=
      ComputableInPolyTime.cons' hzExp (ComputableInPolyTime.const [])
    exact computableInPolyTime_mulTermListsBinary
      (computableInPolyTime_mulTermListsBinary
        (computableInPolyTime_mulTermListsBinary hl1 hl2) hl3)
      hzTerm
  have hps : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ supPList σ ψ.numVars)
      encNormalized3CNF (encList (encList encUnary)) := by
    simp_rw [supPList_spec]; fun_prop
  have hps_len : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ (supPList σ ψ.numVars).length)
      encNormalized3CNF encUnary :=
    (ComputableInPolyTime.length (encList encUnary)).comp hps
  have hp : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦
        (List.range (supPList σ ψ.numVars).length).map fun j ↦
          ((1 : ℤ), ((supPList σ ψ.numVars).getD j []).map fun v ↦
            (v, supExp p σ (ψ.clauses.length + j))))
      encNormalized3CNF encTermListBinary := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hps_len) ?_
    have hget : ComputableInPolyTime
        (fun qj : Normalized3CNF × ℕ ↦ (supPList σ qj.1.numVars).getD qj.2 [])
        (encPair encNormalized3CNF encUnary) (encList encUnary) :=
      ComputableInPolyTime.listGetDWithInput (hps.comp (by fun_prop)) (by fun_prop) []
    have hmapv : ComputableInPolyTime
        (fun qj : Normalized3CNF × ℕ ↦
          ((supPList σ qj.1.numVars).getD qj.2 []).map fun v ↦
            (v, supExp p σ (qj.1.clauses.length + qj.2)))
        (encPair encNormalized3CNF encUnary) (encList (encPair encUnary encNat)) :=
      ComputableInPolyTime.mapWithInput hget
        ((ComputableInPolyTime.snd _ encUnary).prod
          ((computableInPolyTime_supExp p σ).comp (by fun_prop)))
    exact (ComputableInPolyTime.const (1 : ℤ)).prod hmapv
  have hqs : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ supQList σ ψ.numVars)
      encNormalized3CNF (encList (encList encUnary)) := by
    simp_rw [supQList_spec]; fun_prop
  have hqs_len : ComputableInPolyTime (fun ψ : Normalized3CNF ↦ (supQList σ ψ.numVars).length)
      encNormalized3CNF encUnary :=
    (ComputableInPolyTime.length (encList encUnary)).comp hqs
  have hq : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦
        (List.range (supQList σ ψ.numVars).length).map fun j ↦
          let d := supExp p σ (ψ.clauses.length + (supPList σ ψ.numVars).length + j)
          let zHead := if Even σ then [] else [(0, d)]
          let pairList := ((supQList σ ψ.numVars).getD j []).flatMap fun i ↦
            [(σ - 5 + i, d), (σ - 5 + ψ.numVars + i, d)]
          ((1 : ℤ), zHead ++ pairList))
      encNormalized3CNF encTermListBinary := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hqs_len) ?_
    have hget : ComputableInPolyTime
        (fun qj : Normalized3CNF × ℕ ↦ (supQList σ qj.1.numVars).getD qj.2 [])
        (encPair encNormalized3CNF encUnary) (encList encUnary) :=
      ComputableInPolyTime.listGetDWithInput (hqs.comp (by fun_prop)) (by fun_prop) []
    have hd : ComputableInPolyTime
        (fun qj : Normalized3CNF × ℕ ↦
          supExp p σ (qj.1.clauses.length + (supPList σ qj.1.numVars).length + qj.2))
        (encPair encNormalized3CNF encUnary) encNat :=
      (computableInPolyTime_supExp p σ).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add' (by fun_prop) (hps_len.comp (by fun_prop)))
          (by fun_prop))
    have hzHead : ComputableInPolyTime
        (fun qj : Normalized3CNF × ℕ ↦
          if Even σ then [] else
            [(0, supExp p σ (qj.1.clauses.length + (supPList σ qj.1.numVars).length + qj.2))])
        (encPair encNormalized3CNF encUnary) (encList (encPair encUnary encNat)) := by
      by_cases he : Even σ
      · simpa [he] using (ComputableInPolyTime.const ([] : List (ℕ × ℕ)))
      · have hpair0 : ComputableInPolyTime
            (fun qj : Normalized3CNF × ℕ ↦
              [(0, supExp p σ (qj.1.clauses.length + (supPList σ qj.1.numVars).length + qj.2))])
            (encPair encNormalized3CNF encUnary) (encList (encPair encUnary encNat)) :=
          ComputableInPolyTime.cons' ((ComputableInPolyTime.const 0).prod hd)
            (ComputableInPolyTime.const [])
        simpa [he] using hpair0
    have hpairs : ComputableInPolyTime
        (fun qj : Normalized3CNF × ℕ ↦
          ((supQList σ qj.1.numVars).getD qj.2 []).flatMap fun i ↦
            [(σ - 5 + i, supExp p σ (qj.1.clauses.length + (supPList σ qj.1.numVars).length +
              qj.2)),
             (σ - 5 + qj.1.numVars + i,
               supExp p σ (qj.1.clauses.length + (supPList σ qj.1.numVars).length + qj.2))])
        (encPair encNormalized3CNF encUnary) (encList (encPair encUnary encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput hget ?_
      have hd' : ComputableInPolyTime
          (fun r : (Normalized3CNF × ℕ) × ℕ ↦
            supExp p σ (r.1.1.clauses.length + (supPList σ r.1.1.numVars).length + r.1.2))
          (encPair (encPair encNormalized3CNF encUnary) encUnary) encNat :=
        hd.comp (by fun_prop)
      have hx1 : ComputableInPolyTime (fun r : (Normalized3CNF × ℕ) × ℕ ↦ σ - 5 + r.2)
          (encPair (encPair encNormalized3CNF encUnary) encUnary) encUnary := by fun_prop
      have hx2 : ComputableInPolyTime
          (fun r : (Normalized3CNF × ℕ) × ℕ ↦ σ - 5 + r.1.1.numVars + r.2)
          (encPair (encPair encNormalized3CNF encUnary) encUnary) encUnary := by fun_prop
      have h1 : ComputableInPolyTime
          (fun r : (Normalized3CNF × ℕ) × ℕ ↦
            (σ - 5 + r.2,
              supExp p σ (r.1.1.clauses.length + (supPList σ r.1.1.numVars).length + r.1.2)))
          (encPair (encPair encNormalized3CNF encUnary) encUnary) (encPair encUnary encNat) :=
        hx1.prod hd'
      have h2 : ComputableInPolyTime
          (fun r : (Normalized3CNF × ℕ) × ℕ ↦
            (σ - 5 + r.1.1.numVars + r.2,
              supExp p σ (r.1.1.clauses.length + (supPList σ r.1.1.numVars).length + r.1.2)))
          (encPair (encPair encNormalized3CNF encUnary) encUnary) (encPair encUnary encNat) :=
        hx2.prod hd'
      exact ComputableInPolyTime.cons' h1
        (ComputableInPolyTime.cons' h2 (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.const (1 : ℤ)).prod (ComputableInPolyTime.listAppend' hzHead hpairs)
  have hterms : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (compileETSupport p σ ψ).terms)
      encNormalized3CNF encTermListBinary :=
    ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hr hp) hq
  have hmk : ComputableInPolyTime
      (fun ψ : Normalized3CNF ↦ (supNumVars σ ψ.numVars, (compileETSupport p σ ψ).terms))
      encNormalized3CNF (encPair encUnary encTermListBinary) :=
    (by simp_rw [supNumVars_spec]; fun_prop :
      ComputableInPolyTime (fun ψ : Normalized3CNF ↦ supNumVars σ ψ.numVars)
        encNormalized3CNF encUnary).prod hterms
  exact ((ComputableInPolyTime.of_eq (f := SparsePoly.equivProd.symm)
    fun _ ↦ by simp [encSparsePolyBinary_spec, SparsePoly.equivProd_symm_spec]).comp hmk).of_enc_eq
      fun _ ↦ rfl

end SupportCompiler

/-! ### Theorem 16 (`ETsupport` and `ETsupportStep`) -/

section Theorem16

/-- Theorem 16 (`ETsupport`), reduction form: for any constant `σ ≥ 6` and any field `F` with
`ringChar F = 0 ∨ σ + 1 < ringChar F`, `ThreeSAT` reduces in polynomial time to `ETsupport F`
under `encETsupport`. -/
theorem theorem16_ETsupport_reducible (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) :
    PolyTimeReducible encCNF encETsupport ThreeSAT (ETsupport F) := by
  refine polyTimeReducible_ThreeSAT_EUThreeSAT.trans ⟨fun φ ↦
      (compileETSupport (ringChar F) σ (normalize3CNF (σ + 4) φ), σ), ?_, ?_⟩
  · have hnorm : ComputableInPolyTime (normalize3CNF (σ + 4)) encCNF encNormalized3CNF := by
      fun_prop
    have hpoly : ComputableInPolyTime
        (fun φ ↦ compileETSupport (ringChar F) σ (normalize3CNF (σ + 4) φ))
        encCNF encSparsePolyBinary :=
      (computableInPolyTime_compileETSupport (ringChar F) σ).comp hnorm
    exact hpoly.prod (ComputableInPolyTime.const σ)
  · intro φ
    let ψ := normalize3CNF (σ + 4) φ
    have hwf : ψ.WellFormed (σ + 4) := normalize3CNF_wellFormed (σ + 4) φ
    have hsatisf_iff : ψ.Satisfiable ↔ φ ∈ EUThreeSAT := normalize3CNF_satisfiable_iff (σ + 4) φ
    change φ ∈ EUThreeSAT ↔ _
    rw [← hsatisf_iff]
    dsimp only
    change ψ.Satisfiable ↔ (compileETSupport (ringChar F) σ ψ, σ) ∈ ETsupport F
    have hn1 : 1 ≤ ψ.numVars := by have := hwf.1; omega
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨supForwardMatrix F σ ψ.numVars u, ?_⟩
      rw [compileETSupport_toMvPoly F hσ hn1]
      exact etSuppPoly_forward F hσ hchar (hwf.2.1 |> fun h3 ↦ ⟨hwf.1.trans' (by omega), h3,
        hwf.2.2⟩) hu
    · rintro ⟨A, hsupp⟩
      rw [compileETSupport_toMvPoly F hσ hn1] at hsupp
      exact etSuppPoly_reverse F hσ hchar hwf A hsupp

/-- Theorem 16 (`ETsupport`): for every constant `σ ≥ 6` and every field `F` with
`ringChar F = 0 ∨ σ + 1 < ringChar F`, `ETsupport F` is `NP`-hard under `encETsupport`. -/
theorem theorem16_ETsupport (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) :
    NPHard encETsupport (ETsupport F) :=
  ThreeSAT_npHard.trans (theorem16_ETsupport_reducible F hσ hchar)

/-- Theorem 16 (`(σ + 1)-to-σ ETsupport`), reduction form: for any constant `σ ≥ 6` and any field
`F` with `ringChar F = 0 ∨ σ + 1 < ringChar F`, `ThreeSAT` reduces in polynomial time to
`ETsupportStep F σ` under `encSparsePolyBinary`. -/
theorem theorem16_ETsupportStep_reducible (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) :
    PolyTimeReducible encCNF encSparsePolyBinary ThreeSAT (ETsupportStep F σ) := by
  refine polyTimeReducible_ThreeSAT_EUThreeSAT.trans ⟨fun φ ↦
      compileETSupport (ringChar F) σ (normalize3CNF (σ + 4) φ), ?_, ?_⟩
  · have hnorm : ComputableInPolyTime (normalize3CNF (σ + 4)) encCNF encNormalized3CNF := by
      fun_prop
    exact (computableInPolyTime_compileETSupport (ringChar F) σ).comp hnorm
  · intro φ
    let ψ := normalize3CNF (σ + 4) φ
    have hwf : ψ.WellFormed (σ + 4) := normalize3CNF_wellFormed (σ + 4) φ
    have hsatisf_iff : ψ.Satisfiable ↔ φ ∈ EUThreeSAT := normalize3CNF_satisfiable_iff (σ + 4) φ
    change φ ∈ EUThreeSAT ↔ _
    rw [← hsatisf_iff]
    dsimp only
    change ψ.Satisfiable ↔ compileETSupport (ringChar F) σ ψ ∈ ETsupportStep F σ
    have hn1 : 1 ≤ ψ.numVars := by have := hwf.1; omega
    have hobs48 : polySupport ((compileETSupport (ringChar F) σ ψ).toMvPoly F) = σ + 1 := by
      rw [compileETSupport_toMvPoly F hσ hn1]
      exact etSuppPoly_polySupport_eq F hσ hchar hwf
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨hobs48, supForwardMatrix F σ ψ.numVars u, ?_⟩
      rw [compileETSupport_toMvPoly F hσ hn1]
      exact etSuppPoly_forward F hσ hchar ⟨hwf.2.1, hwf.2.1, hwf.2.2⟩ hu
    · rintro ⟨_, A, hsupp⟩
      rw [compileETSupport_toMvPoly F hσ hn1] at hsupp
      exact etSuppPoly_reverse F hσ hchar hwf A hsupp

/-- Theorem 16 (`(σ + 1)-to-σ ETsupport`): for every constant `σ ≥ 6` and every field `F` with
`ringChar F = 0 ∨ σ + 1 < ringChar F`, `ETsupportStep F σ` is `NP`-hard under
`encSparsePolyBinary`. -/
theorem theorem16_ETsupportStep (F : Type*) [Field F] {σ : ℕ} (hσ : 6 ≤ σ)
    (hchar : ringChar F = 0 ∨ σ + 1 < ringChar F) :
    NPHard encSparsePolyBinary (ETsupportStep F σ) :=
  ThreeSAT_npHard.trans (theorem16_ETsupportStep_reducible F hσ hchar)

end Theorem16

end Papers.lipics_icalp_2024_16
