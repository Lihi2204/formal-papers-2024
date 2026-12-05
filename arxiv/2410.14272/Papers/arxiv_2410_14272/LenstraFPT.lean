module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.LenstraFPTAux
public import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lenstra's Fixed-Dimension ILP Theorem (`thm:lenstra`, `main.tex:286-289`)

This module proves **Theorem 7 (`thm:lenstra`, `main.tex:286-289`)**: integer linear programming
feasibility (`Cslib.Complexity.IntegerProgram.Feasible`) is fixed-parameter tractable when
parameterized by the number of variables (`IntegerProgram.numVars`), and the constructive solver
`lenstraSolve` finds a verified integer solution whenever one exists in FPT time.

## Main results

* `Papers.arxiv_2410_14272.lenstraSolve_spec`: `lenstraSolve P` returns a verified integer
  solution of `P` if and only if `P ∈ IntegerProgram.Feasible`.
* `Papers.arxiv_2410_14272.computableInFPTTime_lenstraSolve`: `lenstraSolve` runs in
  fixed-parameter tractable time parameterized by `P.numVars`.
* `Papers.arxiv_2410_14272.integerProgram_feasible_mem_FPT`:
  `IntegerProgram.Feasible ∈ FPT IntegerProgram.enc IntegerProgram.numVars`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Cslib.Algorithms.StackRecursion Cslib.Algorithms.StackRecursion.Scheme
open Cslib.GenericRAM Matrix Turing.MultiTapeTM ComputableInPolyTime

/-! ### Depth-indexed entry-exponent growth and node/stack invariants -/

/-- One-step worst-case exponent update in ambient dimension `p₀`. -/
private def stepNodeExp (p₀ B E0 E : ℕ) : ℕ :=
  let W := (2 * p₀ + 2 * E + E0 + 4) + (2 * p₀ + E + B + 2) + 1
  let BQ := (60 * W + 6 * p₀ + 20) + 98 * W + p₀ + 10
  E + 2 * latticeEntryExp p₀ BQ BQ + p₀ + 2

/-- Depth-`k` worst-case entry-magnitude exponent bound across the recursion tree. -/
private def depthNodeExp (p₀ B E0 : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => stepNodeExp p₀ B E0 (depthNodeExp p₀ B E0 k)

private def stepFactor (p₀ : ℕ) : ℕ :=
  12 * (p₀ + 2) ^ 7 * (640 * p₀ + 1290) + p₀ + 4

private theorem latticeEntryExp_mono {p₁ p₂ BQ₁ BQ₂ Bc₁ Bc₂ : ℕ}
    (hp : p₁ ≤ p₂) (hQ : BQ₁ ≤ BQ₂) (hc : Bc₁ ≤ Bc₂) :
    latticeEntryExp p₁ BQ₁ Bc₁ ≤ latticeEntryExp p₂ BQ₂ Bc₂ := by
  rw [latticeEntryExp_eq, latticeEntryExp_eq]
  have hpow : (p₁ + 2) ^ 7 ≤ (p₂ + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
  have hmul : 5 * (p₁ + 2) ^ 7 * (BQ₁ + 5) ≤ 5 * (p₂ + 2) ^ 7 * (BQ₂ + 5) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 5 hpow) (by omega)
  omega

private theorem stepNodeExp_mono {p₀ B E0 E₁ E₂ : ℕ} (h : E₁ ≤ E₂) :
    stepNodeExp p₀ B E0 E₁ ≤ stepNodeExp p₀ B E0 E₂ := by
  unfold stepNodeExp
  dsimp only
  set W₁ := (2 * p₀ + 2 * E₁ + E0 + 4) + (2 * p₀ + E₁ + B + 2) + 1
  set W₂ := (2 * p₀ + 2 * E₂ + E0 + 4) + (2 * p₀ + E₂ + B + 2) + 1
  set BQ₁ := (60 * W₁ + 6 * p₀ + 20) + 98 * W₁ + p₀ + 10
  set BQ₂ := (60 * W₂ + 6 * p₀ + 20) + 98 * W₂ + p₀ + 10
  have hBQ : BQ₁ ≤ BQ₂ := by dsimp only [BQ₁, BQ₂, W₁, W₂]; omega
  have hlat := latticeEntryExp_mono (p₁ := p₀) (p₂ := p₀) le_rfl hBQ hBQ
  omega

private theorem le_stepNodeExp (p₀ B E0 E : ℕ) : E ≤ stepNodeExp p₀ B E0 E := by
  unfold stepNodeExp; dsimp only; omega

private theorem depthNodeExp_mono (p₀ B E0 : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    depthNodeExp p₀ B E0 k₁ ≤ depthNodeExp p₀ B E0 k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_stepNodeExp p₀ B E0 _)

private theorem stepNodeExp_linear (p₀ B E0 E : ℕ) :
    stepNodeExp p₀ B E0 E + (B + E0 + 1) ≤ stepFactor p₀ * (E + B + E0 + 1) := by
  set S := E + B + E0 + 1
  set W := (2 * p₀ + 2 * E + E0 + 4) + (2 * p₀ + E + B + 2) + 1
  set BQ := (60 * W + 6 * p₀ + 20) + 98 * W + p₀ + 10
  have hS : 1 ≤ S := by omega
  have hW : W ≤ (4 * p₀ + 7) * S := by
    have : 4 * p₀ + 3 * E + B + E0 + 7 ≤ (4 * p₀ + 7) * (E + B + E0 + 1) := by nlinarith
    dsimp only [W, S]; omega
  have hBQ : BQ ≤ (640 * p₀ + 1140) * S := by
    have h1 : 158 * W ≤ 158 * ((4 * p₀ + 7) * S) := Nat.mul_le_mul_left 158 hW
    have h2 : 158 * ((4 * p₀ + 7) * S) + 7 * p₀ + 30 ≤ (640 * p₀ + 1140) * S := by nlinarith
    have hBQ_eq : BQ = 158 * W + 7 * p₀ + 30 := by dsimp only [BQ]; ring
    rw [hBQ_eq]
    exact (Nat.add_le_add_right (Nat.add_le_add_right h1 (7 * p₀)) 30).trans h2
  have hBQ150 : BQ + 150 ≤ (640 * p₀ + 1290) * S := by nlinarith
  have hpow7 : 1 ≤ (p₀ + 2) ^ 7 := Nat.pow_pos (by omega)
  have hlat : latticeEntryExp p₀ BQ BQ ≤ 6 * (p₀ + 2) ^ 7 * (640 * p₀ + 1290) * S := by
    rw [latticeEntryExp_eq]
    have h1 : BQ + 2 * p₀ + 140 ≤ (p₀ + 2) ^ 7 * (BQ + 150) := by
      have hp7 : p₀ + 2 ≤ (p₀ + 2) ^ 7 := Nat.le_self_pow (by omega) _
      have h2p : 2 * p₀ + 140 ≤ 150 * (p₀ + 2) ^ 7 := by omega
      have hBQm : BQ ≤ (p₀ + 2) ^ 7 * BQ := Nat.le_mul_of_pos_left BQ hpow7
      have hdist : (p₀ + 2) ^ 7 * (BQ + 150) = (p₀ + 2) ^ 7 * BQ + 150 * (p₀ + 2) ^ 7 := by ring
      omega
    have h2 : 5 * (p₀ + 2) ^ 7 * (BQ + 5) + (BQ + 2 * p₀ + 140) ≤
        6 * (p₀ + 2) ^ 7 * (BQ + 150) := by
      have h5 : 5 * (p₀ + 2) ^ 7 * (BQ + 5) ≤ 5 * (p₀ + 2) ^ 7 * (BQ + 150) :=
        Nat.mul_le_mul_left _ (by omega)
      have h6 : 6 * (p₀ + 2) ^ 7 * (BQ + 150) =
          5 * (p₀ + 2) ^ 7 * (BQ + 150) + (p₀ + 2) ^ 7 * (BQ + 150) := by ring
      omega
    have h3 : 6 * (p₀ + 2) ^ 7 * (BQ + 150) ≤ 6 * (p₀ + 2) ^ 7 * ((640 * p₀ + 1290) * S) :=
      Nat.mul_le_mul_left _ hBQ150
    have hring : 6 * (p₀ + 2) ^ 7 * ((640 * p₀ + 1290) * S) =
        6 * (p₀ + 2) ^ 7 * (640 * p₀ + 1290) * S := by ring
    omega
  change E + 2 * latticeEntryExp p₀ BQ BQ + p₀ + 2 + (B + E0 + 1) ≤ stepFactor p₀ * S
  have h2lat : 2 * latticeEntryExp p₀ BQ BQ ≤ 12 * (p₀ + 2) ^ 7 * (640 * p₀ + 1290) * S := by
    have hring : 2 * (6 * (p₀ + 2) ^ 7 * (640 * p₀ + 1290) * S) =
        12 * (p₀ + 2) ^ 7 * (640 * p₀ + 1290) * S := by ring
    omega
  have hsf : stepFactor p₀ * S =
      (12 * (p₀ + 2) ^ 7 * (640 * p₀ + 1290)) * S + (p₀ + 4) * S := by
    unfold stepFactor; ring
  have htail : E + (B + E0 + 1) + p₀ + 2 ≤ (p₀ + 4) * S := by dsimp only [S]; nlinarith
  omega

private theorem depthNodeExp_le_mul (p₀ B E0 k : ℕ) :
    depthNodeExp p₀ B E0 k + (B + E0 + 1) ≤ (stepFactor p₀) ^ k * (B + E0 + 2) := by
  induction k with
  | zero =>
    simp [depthNodeExp]; omega
  | succ k ih =>
    rw [depthNodeExp, pow_succ']
    calc stepNodeExp p₀ B E0 (depthNodeExp p₀ B E0 k) + (B + E0 + 1)
        ≤ stepFactor p₀ * (depthNodeExp p₀ B E0 k + B + E0 + 1) := stepNodeExp_linear _ _ _ _
      _ ≤ stepFactor p₀ * ((stepFactor p₀) ^ k * (B + E0 + 2)) := by
          apply Nat.mul_le_mul_left
          omega
      _ = stepFactor p₀ * (stepFactor p₀) ^ k * (B + E0 + 2) := by ring

/-- Validity invariant for a `LenstraNode` generated while solving `P`. -/
private def LenstraNodeValid (P : IntegerProgram) (nd : LenstraNode) : Prop :=
  nd.origDim = P.numVars ∧
  nd.dim ≤ nd.origDim ∧
  nd.origConstraints = P.constraints ++ boxInequalities P.numVars (rootBoxExp P) ∧
  nd.origBitExp = progBitSum P ∧
  nd.boxExp = rootBoxExp P ∧
  nd.x0.length = nd.origDim ∧
  IsTableShape nd.origDim nd.dim nd.basisB ∧
  IsTableShape nd.dim nd.origDim nd.leftInvLB ∧
  toIntMatRect nd.dim nd.origDim nd.leftInvLB *
    toIntMatRect nd.origDim nd.dim nd.basisB = 1 ∧
  (∀ r < nd.origDim, (nd.x0.getD r 0).natAbs ≤ 2 ^ nd.nodeExp) ∧
  (∀ r j, r < nd.origDim → j < nd.dim → (rowEntry nd.basisB r j).natAbs ≤ 2 ^ nd.nodeExp) ∧
  (∀ j r, j < nd.dim → r < nd.origDim → (rowEntry nd.leftInvLB j r).natAbs ≤ 2 ^ nd.nodeExp) ∧
  nd.nodeExp ≤ depthNodeExp P.numVars (progBitSum P) (rootBoxExp P) (nd.origDim - nd.dim)

/-- Stack-machine invariant for `lenstraScheme` on instance `P`. -/
private def LenstraInv (P : IntegerProgram) :
    Invariant LenstraNode LenstraAcc (Option (List ℤ)) where
  node nd := LenstraNodeValid P nd
  frame nd acc :=
    LenstraNodeValid P nd ∧
    2 ≤ nd.dim ∧
    acc.done = false ∧
    acc.result = none ∧
    IsUnimodular nd.dim acc.basisU ∧
    IsTableShape nd.dim nd.dim acc.dualV ∧
    toIntMat nd.dim acc.basisU * (toIntMat nd.dim acc.dualV)ᵀ = 1 ∧
    (toIntMat nd.dim acc.basisU)ᵀ * toIntMat nd.dim acc.dualV = 1 ∧
    let B_Q := ellipsoidBoundExp (ellipsoidInputOfNode nd)
    let E_L := latticeEntryExp nd.dim B_Q B_Q
    (∀ i j, i < nd.dim → j < nd.dim → (rowEntry acc.basisU i j).natAbs ≤ 2 ^ E_L) ∧
    (∀ i j, i < nd.dim → j < nd.dim → (rowEntry acc.dualV i j).natAbs ≤ 2 ^ E_L) ∧
    acc.cur.natAbs ≤ 2 ^ E_L ∧
    acc.kHi.natAbs ≤ 2 ^ E_L ∧
    acc.childExp = nd.nodeExp + 2 * E_L + nd.dim + 2
  value y := ∀ w, y = some w → w.length = P.numVars ∧ checkOrig (lenstraRoot P) w = true

private theorem checkOrig_eq_root {P : IntegerProgram} {nd : LenstraNode}
    (hnd : LenstraNodeValid P nd) (x : List ℤ) :
    checkOrig nd x = checkOrig (lenstraRoot P) x := by
  rw [checkOrig_eq, checkOrig_eq, hnd.1, hnd.2.2.1]
  rfl

private theorem lenstraRoot_valid (P : IntegerProgram) : LenstraNodeValid P (lenstraRoot P) := by
  set p := P.numVars
  have hid_sh : IsTableShape p p (identityIntTable p) :=
    ⟨by simp [identityIntTable_eq, tabulateTable], fun row hrow => by
      simp only [identityIntTable_eq, tabulateTable, List.mem_map, List.mem_range] at hrow
      obtain ⟨_, _, rfl⟩ := hrow; simp⟩
  have hid_ent : ∀ i j, i < p → j < p →
      rowEntry (identityIntTable p) i j = if i = j then 1 else 0 := fun i j hi hj => by
    rw [identityIntTable_eq]
    rw [rowEntry_tabulateTable_of_lt _ hi hj]
  have hid_mul : toIntMatRect p p (identityIntTable p) *
      toIntMatRect p p (identityIntTable p) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, toIntMatRect_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin p,
        rowEntry (identityIntTable p) i.val k.val * rowEntry (identityIntTable p) k.val j.val =
          if k = i then (if i = j then 1 else 0) else 0 := fun k => by
      rw [hid_ent i.val k.val i.isLt k.isLt, hid_ent k.val j.val k.isLt j.isLt]
      by_cases hki : k = i
      · subst hki
        by_cases hij : k = j
        · subst hij; simp
        · have hne : k.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [hij, hne]
      · have hne : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        simp [hki, hne]
    simp_rw [hterm]
    simp
  have hid_bd : ∀ i j, i < p → j < p → (rowEntry (identityIntTable p) i j).natAbs ≤ 2 ^ 1 :=
    fun i j hi hj => by rw [hid_ent i j hi hj]; split_ifs <;> decide
  refine ⟨rfl, le_rfl, rfl, rfl, rfl, by simp, hid_sh, hid_sh, hid_mul,
    fun r hr => by simp [List.getD_eq_getElem?_getD], hid_bd, hid_bd, ?_⟩
  simp [depthNodeExp]

/-! ### Tree-size recurrence and inductive evaluation derivation -/

private theorem lenstraTreeBoundStep_fst (n : ℕ) :
    (lenstraTreeBoundStep^[n] (0, 1)).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set st := lenstraTreeBoundStep^[n] (0, 1)
    rw [lenstraTreeBoundStep_eq]
    dsimp only
    split_ifs <;> simp [ih]

private theorem lenstraTreeBound_zero : lenstraTreeBound 0 = 1 := rfl

private theorem lenstraTreeBound_one : lenstraTreeBound 1 = 1 := rfl

private theorem lenstraTreeBound_succ_of_pos {d : ℕ} (hd : 1 ≤ d) :
    lenstraTreeBound (d + 1) = 1 + (4 * (d + 1) * 2 ^ (d + 1) + 2) * lenstraTreeBound d := by
  rw [lenstraTreeBound_eq]
  rw [Function.iterate_succ_apply']
  set st := lenstraTreeBoundStep^[d] (0, 1)
  have hst : st.1 = d := lenstraTreeBoundStep_fst d
  change (lenstraTreeBoundStep st).2 = 1 + (4 * (d + 1) * 2 ^ (d + 1) + 2) * st.2
  rw [lenstraTreeBoundStep_eq]
  dsimp only
  rw [hst]
  have hgt : ¬(d + 1 ≤ 1) := by omega
  simp [hgt]

private theorem lenstraTreeBound_ge_one (d : ℕ) : 1 ≤ lenstraTreeBound d := by
  cases d with
  | zero => simp [lenstraTreeBound_zero]
  | succ d =>
    cases d with
    | zero => simp [lenstraTreeBound_one]
    | succ d =>
      rw [lenstraTreeBound_succ_of_pos (by omega)]
      omega

/-- Inductive evaluation and exactness proof for `lenstraScheme` on any valid node of dimension
`d`. -/
private theorem lenstra_eval_of_valid (P : IntegerProgram) (d : ℕ) :
    ∀ nd : LenstraNode, nd.dim = d → LenstraNodeValid P nd →
      ∃ y N H,
        lenstraScheme.Eval (LenstraInv P) nd y N H ∧
        N ≤ lenstraTreeBound d ∧
        H ≤ d ∧
        ((∃ w, y = some w ∧ checkOrig nd w = true) ↔ nodeFeasible nd) := by
  induction d with
  | zero =>
    intro nd hd hnd
    have hisLeaf : lenstraScheme.isLeaf nd = true := by simp [hd]
    have hleaf_eq : lenstraScheme.leaf nd = solveILP0 nd := by simp [hd]
    have hspec := solveILP0_spec nd hd hnd.2.2.2.2.2.1
    have hval : (LenstraInv P).value (lenstraScheme.leaf nd) := by
      intro w hw
      rw [hleaf_eq] at hw
      have h1 := hspec.1 w hw
      exact ⟨hnd.1 ▸ h1.1, (checkOrig_eq_root hnd w) ▸ h1.2⟩
    refine ⟨lenstraScheme.leaf nd, 1, 0, Eval.leaf hnd hisLeaf hval,
      by simp [lenstraTreeBound_zero], le_rfl, ?_⟩
    rw [hleaf_eq]
    exact hspec.2
  | succ d' ih =>
    cases d' with
    | zero =>
      intro nd hd hnd
      have hisLeaf : lenstraScheme.isLeaf nd = true := by simp [hd]
      have hleaf_eq : lenstraScheme.leaf nd = solveILP1 nd := by simp [hd]
      have hspec := solveILP1_spec P nd hd hnd.1 hnd.2.2.1 hnd.2.2.2.2.1
        hnd.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.2.1
      have hval : (LenstraInv P).value (lenstraScheme.leaf nd) := by
        intro w hw
        rw [hleaf_eq] at hw
        have h1 := hspec.1 w hw
        exact ⟨hnd.1 ▸ h1.1, (checkOrig_eq_root hnd w) ▸ h1.2⟩
      refine ⟨lenstraScheme.leaf nd, 1, 0, Eval.leaf hnd hisLeaf hval,
        by simp [lenstraTreeBound_one], by omega, ?_⟩
      rw [hleaf_eq]
      exact hspec.2
    | succ d'' =>
      set d := d'' + 2
      intro nd hd hnd
      have hd2 : 2 ≤ nd.dim := by omega
      have hisLeaf : lenstraScheme.isLeaf nd = false := by simp [hd]; omega
      set inp := ellipsoidInputOfNode nd
      have hinp_dim : inp.dim = nd.dim := rfl
      have houter := outer_ball_of_node P nd hnd.1 hnd.2.1 hnd.2.2.1 hnd.2.2.2.2.1
        hnd.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.2.1
      cases hellip : shallowCutEllipsoid inp with
      | none =>
        have hstart : lenstraScheme.start nd = LenstraAcc.mk true none 1 0 [] [] 0 := by
          simp [lenstraScheme_start_eq, inp, hellip]
        have hnext : lenstraScheme.next nd (lenstraScheme.start nd) = none := by
          rw [hstart]; simp
        have hfin : lenstraScheme.finish nd (lenstraScheme.start nd) = none := by
          rw [hstart]; simp
        have hval : (LenstraInv P).value none := fun _ h => by cases h
        refine ⟨none, 1, 1, ?_, lenstraTreeBound_ge_one d, by omega, ?_⟩
        · have hev := Eval.call hnd hisLeaf (Loop.done hnext) (by rw [hfin]; exact hval)
          rw [hfin] at hev; exact hev
        · constructor
          · rintro ⟨_, h, _⟩; cases h
          · rintro ⟨y₀, hy₀⟩
            have hinner := inner_ball_of_node P nd hnd.2.1 hnd.2.2.1 hnd.2.2.2.1
              hnd.2.2.2.2.2.2.2.2.2.2.1 hy₀
            obtain ⟨Qint, cint, hsome, _⟩ := shallowCutEllipsoid_complete inp hd2 houter hinner
            rw [hellip] at hsome; cases hsome
      | some Qc =>
        rcases Qc with ⟨Qint, cint⟩
        set S := 2 ^ ellipsoidPrec inp
        have hS_pos : 0 < S := Nat.two_pow_pos _
        obtain ⟨hQ_sh, hc_len, hQ_bd0, hc_bd0, hQ_pd, hshrunk⟩ :=
          shallowCutEllipsoid_sound inp hd2 hellip
        set B_Q := ellipsoidBoundExp inp
        have hQ_bd : ∀ i j, i < nd.dim → j < nd.dim → (rowEntry Qint i j).natAbs ≤ 2 ^ B_Q := by
          intro i j hi hj
          have hi' : i < Qint.length := by rw [hQ_sh.1]; exact hi
          have hrow_mem : Qint[i] ∈ Qint := List.getElem_mem hi'
          have hj' : j < Qint[i].length := by rw [hQ_sh.2 _ hrow_mem]; exact hj
          have hent : rowEntry Qint i j = Qint[i][j] := by
            unfold rowEntry
            rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
          rw [hent]
          exact hQ_bd0 _ hrow_mem _ (List.getElem_mem hj')
        have hc_bd : ∀ i, i < nd.dim → (cint.getD i 0).natAbs ≤ 2 ^ B_Q := by
          intro i hi
          have hi' : i < cint.length := by rw [hc_len]; exact hi
          rw [List.getD_eq_getElem _ _ hi']
          exact hc_bd0 _ (List.getElem_mem hi')
        set latInp := LatticeInput.mk nd.dim S Qint cint
        set out := latticeReduceAndRound latInp
        have hlat := latticeReduceAndRound_spec latInp hd2 hS_pos hQ_pd hQ_bd hc_bd
        obtain ⟨hz_len, hU_uni, hV_sh, hUVT, hUTV, hk_diff, htri, hU_bd, hV_bd, hkLo_bd, hkHi_bd⟩ :=
          hlat
        change out.kHi - out.kLo = ((4 * nd.dim * 2 ^ nd.dim + 1 : ℕ) : ℤ) at hk_diff
        change out.kLo.natAbs ≤ 2 ^ latticeEntryExp nd.dim B_Q B_Q at hkLo_bd
        change out.kHi.natAbs ≤ 2 ^ latticeEntryExp nd.dim B_Q B_Q at hkHi_bd
        set xCand := liftVec nd out.candidate
        by_cases hchk : checkOrig nd xCand = true
        · have hstart : lenstraScheme.start nd = LenstraAcc.mk true (some xCand) 1 0 [] [] 0 := by
            simp [lenstraScheme_start_eq, inp, hellip, S, latInp, out, xCand, hchk]
          have hnext : lenstraScheme.next nd (lenstraScheme.start nd) = none := by
            rw [hstart]; simp
          have hfin : lenstraScheme.finish nd (lenstraScheme.start nd) = some xCand := by
            rw [hstart]; simp
          have hval : (LenstraInv P).value (some xCand) := by
            intro w hw; cases hw
            exact ⟨hnd.1 ▸ liftVec_length _ _, (checkOrig_eq_root hnd xCand) ▸ hchk⟩
          refine ⟨some xCand, 1, 1, ?_, lenstraTreeBound_ge_one d, by omega, ?_⟩
          · have hev := Eval.call hnd hisLeaf (Loop.done hnext) (by rw [hfin]; exact hval)
            rw [hfin] at hev; exact hev
          · exact ⟨fun _ => nodeFeasible_of_checkOrig_liftVec hchk,
              fun _ => ⟨xCand, rfl, hchk⟩⟩
        · have hchkF : checkOrig nd xCand = false := Bool.eq_false_iff.mpr hchk
          -- Babai candidate failed, so the shrunk-ellipsoid branch of the trichotomy is impossible
          have hslab : ∀ y : Fin nd.dim → ℤ,
              (fun i => (y i : ℝ)) ∈
                ellipsoid (toRealMat nd.dim S Qint) (toRealVec nd.dim S cint) →
              out.kLo ≤ toIntMat nd.dim out.dualV ⟨nd.dim - 1, by omega⟩ ⬝ᵥ y ∧
                toIntMat nd.dim out.dualV ⟨nd.dim - 1, by omega⟩ ⬝ᵥ y ≤ out.kHi := by
            rcases htri with hz_in | hgood
            · exfalso
              set Q := toRealMat nd.dim S Qint
              set c := toRealVec nd.dim S cint
              set zR : Fin nd.dim → ℝ := fun i => (out.candidate.getD i.val 0 : ℝ)
              have hinv_s : ((1 / (4 * (nd.dim : ℝ))) ^ 2 • Q)⁻¹ =
                  (16 * (nd.dim : ℝ) ^ 2) • Q⁻¹ := by
                refine inv_eq_left_inv ?_
                rw [smul_mul_smul_comm,
                  Matrix.nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hQ_pd.isUnit)]
                have hpR : (nd.dim : ℝ) ≠ 0 := by positivity
                have h1 : (16 * (nd.dim : ℝ) ^ 2) * (1 / (4 * (nd.dim : ℝ))) ^ 2 = 1 := by
                  field_simp [hpR]; ring
                rw [h1, one_smul]
              rw [mem_ellipsoid, hinv_s, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hz_in
              have hquad : (zR - c) ⬝ᵥ (Q⁻¹ *ᵥ (zR - c)) ≤ 1 / (16 * (nd.dim : ℝ) ^ 2) := by
                rw [le_div_iff₀ (by positivity)]
                linarith
              have hfat : zR ∈ fattenedPolytope nd.dim (reduceConstraints nd) := hshrunk zR hquad
              have hz_ok := (mem_fattenedPolytope_int_iff nd
                (fun i => out.candidate.getD i.val 0)).mp hfat
              exact hchk ((checkOrig_liftVec_iff nd out.candidate).mpr hz_ok)
            · exact hgood
          set E_L := latticeEntryExp nd.dim B_Q B_Q
          set cExp := nd.nodeExp + 2 * E_L + nd.dim + 2
          have hstart : lenstraScheme.start nd =
              LenstraAcc.mk false none out.kLo out.kHi out.basisU out.dualV cExp := by
            simp [lenstraScheme_start_eq, inp, hellip, S, latInp, out, xCand, hchkF, B_Q, E_L, cExp]
          -- Bound `cExp ≤ depthNodeExp P.numVars (progBitSum P) (rootBoxExp P) (origDim - (d - 1))`
          have hcExp_le : cExp ≤ depthNodeExp P.numVars (progBitSum P) (rootBoxExp P)
              (nd.origDim - (nd.dim - 1)) := by
            have hdepth_eq : nd.origDim - (nd.dim - 1) = (nd.origDim - nd.dim) + 1 := by
              have := hnd.2.1; omega
            rw [hdepth_eq, depthNodeExp]
            have hBQ_le : B_Q ≤
                (60 * ((2 * P.numVars + 2 * nd.nodeExp + rootBoxExp P + 4) +
                  (2 * P.numVars + nd.nodeExp + progBitSum P + 2) + 1) + 6 * P.numVars + 20) +
                98 * ((2 * P.numVars + 2 * nd.nodeExp + rootBoxExp P + 4) +
                  (2 * P.numVars + nd.nodeExp + progBitSum P + 2) + 1) + P.numVars + 10 := by
              have h1 := hnd.1; have h2 := hnd.2.1; have h3 := hnd.2.2.2.1; have h4 := hnd.2.2.2.2.1
              simp only [B_Q, ellipsoidBoundExp_eq, ellipsoidPrec_eq, ellipsoidW_eq, inp,
                ellipsoidInputOfNode_dim, ellipsoidInputOfNode_expR, ellipsoidInputOfNode_expMin]
              omega
            have hEL_le := latticeEntryExp_mono (hnd.1 ▸ hnd.2.1) hBQ_le hBQ_le
            have hstep1 :
                cExp ≤ stepNodeExp P.numVars (progBitSum P) (rootBoxExp P) nd.nodeExp := by
              dsimp only [cExp, stepNodeExp]
              have h1 := hnd.1; have h2 := hnd.2.1
              omega
            exact hstep1.trans (stepNodeExp_mono hnd.2.2.2.2.2.2.2.2.2.2.2.2)
          -- Inner loop over remaining hyperplanes `rem` (`cur = kHi + 1 - rem`)
          have hloop : ∀ (rem : ℕ),
              let cur : ℤ := out.kHi + 1 - (rem : ℤ)
              out.kLo ≤ cur →
              ∃ b n h,
                lenstraScheme.Loop (LenstraInv P) nd
                  (LenstraAcc.mk false none cur out.kHi out.basisU out.dualV cExp) b n h ∧
                n ≤ rem * lenstraTreeBound (d - 1) ∧
                h ≤ d - 1 ∧
                (LenstraInv P).value (lenstraScheme.finish nd b) ∧
                ((∃ w, lenstraScheme.finish nd b = some w ∧ checkOrig nd w = true) ↔
                  ∃ k : ℤ, cur ≤ k ∧ k ≤ out.kHi ∧
                    nodeFeasible (makeChild nd
                      (LenstraAcc.mk false none k out.kHi out.basisU out.dualV cExp))) := by
            intro rem
            induction rem with
            | zero =>
              intro cur _
              set acc0 := LenstraAcc.mk false none cur out.kHi out.basisU out.dualV cExp
              have hnext : lenstraScheme.next nd acc0 = none := by
                simp [acc0, cur]
              refine ⟨acc0, 0, 0, Loop.done hnext, by simp, Nat.zero_le _,
                fun _ h => by simp [acc0] at h, ?_⟩
              constructor
              · rintro ⟨_, h, _⟩; simp [acc0] at h
              · rintro ⟨k, hk1, hk2, _⟩; dsimp only [cur] at hk1; omega
            | succ rem ih_rem =>
              intro cur hlo_le
              set acc := LenstraAcc.mk false none cur out.kHi out.basisU out.dualV cExp
              have hcur_le : cur ≤ out.kHi := by dsimp only [cur]; push_cast; omega
              have hcur_abs : cur.natAbs ≤ 2 ^ E_L := by
                have h1 : -((2 ^ E_L : ℕ) : ℤ) ≤ out.kLo := by
                  have := hkLo_bd; omega
                have h2 : out.kHi ≤ ((2 ^ E_L : ℕ) : ℤ) := by
                  have := hkHi_bd; omega
                omega
              have hframe : (LenstraInv P).frame nd acc :=
                ⟨hnd, hd2, rfl, rfl, hU_uni, hV_sh, hUVT, hUTV,
                  hU_bd, hV_bd, hcur_abs, hkHi_bd, rfl⟩
              have hnext : lenstraScheme.next nd acc = some (makeChild nd acc) := by
                simp [acc, show ¬(out.kHi < cur) by omega]
              set ch := makeChild nd acc
              have hch_spec := makeChild_spec nd acc hd2 hnd.2.2.2.2.2.2.2.2.1 hUVT hUTV
                hnd.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.2.1
                hcur_abs hU_bd hV_bd rfl
              have hch_valid : LenstraNodeValid P ch :=
                ⟨hch_spec.1.trans hnd.1, by rw [hch_spec.2.1, hch_spec.1]; have := hnd.2.1; omega,
                  hch_spec.2.2.1.trans hnd.2.2.1, hch_spec.2.2.2.1.trans hnd.2.2.2.1,
                  hch_spec.2.2.2.2.1.trans hnd.2.2.2.2.1,
                  hch_spec.2.2.2.2.2.1.trans hch_spec.1.symm,
                  hch_spec.1.symm ▸ hch_spec.2.1.symm ▸ hch_spec.2.2.2.2.2.2.1,
                  hch_spec.1.symm ▸ hch_spec.2.1.symm ▸ hch_spec.2.2.2.2.2.2.2.1,
                  hch_spec.2.2.2.2.2.2.2.2.1, hch_spec.2.2.2.2.2.2.2.2.2.1,
                  hch_spec.2.2.2.2.2.2.2.2.2.2.1, hch_spec.2.2.2.2.2.2.2.2.2.2.2.1,
                  by simpa [ch, acc, cExp] using hcExp_le⟩
              obtain ⟨y_ch, N_ch, H_ch, hev_ch, hN_ch, hH_ch, hiff_ch⟩ :=
                ih ch (by rw [hch_spec.2.1, hd]; omega) hch_valid
              cases hy_ch : y_ch with
              | some w =>
                subst hy_ch
                have hchk_ch : checkOrig ch w = true := by
                  have hv := hev_ch.2.1 w rfl
                  rw [checkOrig_eq_root hch_valid w]; exact hv.2
                have hchk_nd : checkOrig nd w = true := by
                  rw [checkOrig_eq_root hnd w, ← checkOrig_eq_root hch_valid w]; exact hchk_ch
                have habs : lenstraScheme.absorb nd acc (some w) =
                    { acc with done := true, result := some w } := rfl
                have hnext_done : lenstraScheme.next nd (lenstraScheme.absorb nd acc (some w)) =
                    none := by rw [habs]; simp
                have hloop_all := Loop.child hframe hnext hev_ch (Loop.done hnext_done)
                refine ⟨lenstraScheme.absorb nd acc (some w), N_ch + 0, max H_ch 0, hloop_all,
                  ?_, ?_, ?_, ?_⟩
                · have h1 : N_ch ≤ lenstraTreeBound (d - 1) := by
                    simpa [d] using hN_ch
                  have h2 : lenstraTreeBound (d - 1) ≤ (rem + 1) * lenstraTreeBound (d - 1) :=
                    Nat.le_mul_of_pos_left _ (Nat.succ_pos rem)
                  omega
                · exact max_le (by omega) (Nat.zero_le _)
                · intro w' hw'
                  rw [habs] at hw'
                  simp only [lenstraScheme_finish] at hw'; cases hw'
                  exact hev_ch.2.1 w rfl
                · constructor
                  · intro _
                    exact ⟨cur, le_rfl, hcur_le, hiff_ch.mp ⟨w, rfl, hchk_ch⟩⟩
                  · intro _
                    exact ⟨w, by rw [habs]; simp, hchk_nd⟩
              | none =>
                subst hy_ch
                have hch_infeas : ¬nodeFeasible ch := by
                  intro hf
                  obtain ⟨w, hw, _⟩ := hiff_ch.mpr hf
                  cases hw
                have habs : lenstraScheme.absorb nd acc none =
                    LenstraAcc.mk false none (out.kHi + 1 - (rem : ℤ)) out.kHi
                      out.basisU out.dualV cExp := by
                  simp only [lenstraScheme_absorb, acc]
                  congr 1; dsimp only [cur]; push_cast; ring
                have hlo_next : out.kLo ≤ out.kHi + 1 - (rem : ℤ) := by
                  dsimp only [cur] at hlo_le; push_cast at hlo_le; omega
                obtain ⟨b2, n2, h2, hloop2, hn2, hh2, hval2, hiff2⟩ := ih_rem hlo_next
                have hloop_all := Loop.child hframe hnext hev_ch (habs ▸ hloop2)
                refine ⟨b2, N_ch + n2, max H_ch h2, hloop_all, ?_, ?_, hval2, ?_⟩
                · have h1 : N_ch ≤ lenstraTreeBound (d - 1) := by simpa [d] using hN_ch
                  rw [Nat.succ_mul]
                  omega
                · exact max_le (by omega) hh2
                · rw [hiff2]
                  constructor
                  · rintro ⟨k, hk1, hk2, hfk⟩
                    exact ⟨k, by dsimp only [cur]; push_cast; omega, hk2, hfk⟩
                  · rintro ⟨k, hk1, hk2, hfk⟩
                    by_cases hkeq : k = cur
                    · subst hkeq; exact absurd hfk hch_infeas
                    · exact ⟨k, by dsimp only [cur] at hk1 hkeq; push_cast at hk1 hkeq; omega,
                        hk2, hfk⟩
          -- Run the loop starting from `rem0 = 4 * d * 2 ^ d + 2` (so `cur = kLo`)
          set rem0 : ℕ := 4 * d * 2 ^ d + 2
          have hcur0 : out.kHi + 1 - (rem0 : ℤ) = out.kLo := by
            have h1 : out.kHi - out.kLo = ((4 * d * 2 ^ d + 1 : ℕ) : ℤ) := by
              simpa [hd] using hk_diff
            dsimp only [rem0]; push_cast at h1 ⊢; omega
          obtain ⟨b, n, h, hloop_res, hn_le, hh_le, hval_fin, hiff_fin⟩ :=
            hloop rem0 (by rw [hcur0])
          have hloop_start :
              lenstraScheme.Loop (LenstraInv P) nd (lenstraScheme.start nd) b n h := by
            rw [hstart, ← hcur0]; exact hloop_res
          have hev := Eval.call hnd hisLeaf hloop_start hval_fin
          have hN_le : n + 1 ≤ lenstraTreeBound d := by
            have hd1 : 1 ≤ d - 1 := by dsimp only [d]; omega
            have hstep := lenstraTreeBound_succ_of_pos hd1
            have hd_eq : d - 1 + 1 = d := by dsimp only [d]; omega
            rw [hd_eq] at hstep
            rw [hstep]
            dsimp only [rem0] at hn_le
            omega
          refine ⟨lenstraScheme.finish nd b, n + 1, h + 1, hev, hN_le, by omega, ?_⟩
          rw [hiff_fin, hcur0]
          constructor
          · rintro ⟨k, hk1, hk2, hf⟩
            set accK := LenstraAcc.mk false none k out.kHi out.basisU out.dualV cExp
            obtain ⟨y_ch, hy_ch⟩ := hf
            have hk_abs : k.natAbs ≤ 2 ^ E_L := by
              have h1 : -((2 ^ E_L : ℕ) : ℤ) ≤ out.kLo := by have := hkLo_bd; omega
              have h2 : out.kHi ≤ ((2 ^ E_L : ℕ) : ℤ) := by have := hkHi_bd; omega
              omega
            have hspecK := makeChild_spec nd accK hd2 hnd.2.2.2.2.2.2.2.2.1 hUVT hUTV
              hnd.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.2.1
              hk_abs hU_bd hV_bd rfl
            let yLift : Fin nd.dim → ℤ := fun c =>
              accK.cur * rowEntry accK.basisU (nd.dim - 1) c.val +
                ∑ j : Fin (makeChild nd accK).dim, rowEntry accK.basisU j.val c.val * y_ch j
            refine ⟨yLift, fun c hc => ?_⟩
            have hc' := hy_ch c hc
            have hsum : ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
                (nd.x0.getD r.val 0 + ∑ l : Fin nd.dim, rowEntry nd.basisB r.val l.val * yLift l) =
                ∑ r : Fin (makeChild nd accK).origDim, c.coeffs.getD r.val 0 *
                  ((makeChild nd accK).x0.getD r.val 0 +
                    ∑ j : Fin (makeChild nd accK).dim,
                      rowEntry (makeChild nd accK).basisB r.val j.val * y_ch j) :=
              Finset.sum_congr rfl fun r _ => by rw [hspecK.2.2.2.2.2.2.2.2.2.2.2.2.1 y_ch r]
            rw [hsum]; exact hc'
          · rintro ⟨y₀, hy₀⟩
            have hinner := inner_ball_of_node P nd hnd.2.1 hnd.2.2.1 hnd.2.2.2.1
              hnd.2.2.2.2.2.2.2.2.2.2.1 hy₀
            obtain ⟨Qint', cint', hsome', hsub⟩ :=
              shallowCutEllipsoid_complete inp hd2 houter hinner
            rw [hellip] at hsome'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome')
            have hy₀_E : (fun i => (y₀ i : ℝ)) ∈
                ellipsoid (toRealMat nd.dim S Qint) (toRealVec nd.dim S cint) :=
              hsub ((mem_fattenedPolytope_int_iff nd y₀).mpr hy₀)
            obtain ⟨hk1, hk2⟩ := hslab y₀ hy₀_E
            set k : ℤ := toIntMat nd.dim out.dualV ⟨nd.dim - 1, by omega⟩ ⬝ᵥ y₀
            set accK := LenstraAcc.mk false none k out.kHi out.basisU out.dualV cExp
            have hk_abs : k.natAbs ≤ 2 ^ E_L := by
              have h1 : -((2 ^ E_L : ℕ) : ℤ) ≤ out.kLo := by have := hkLo_bd; omega
              have h2 : out.kHi ≤ ((2 ^ E_L : ℕ) : ℤ) := by have := hkHi_bd; omega
              omega
            have hspecK := makeChild_spec nd accK hd2 hnd.2.2.2.2.2.2.2.2.1 hUVT hUTV
              hnd.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.1 hnd.2.2.2.2.2.2.2.2.2.2.2.1
              hk_abs hU_bd hV_bd rfl
            obtain ⟨w, hw⟩ := hspecK.2.2.2.2.2.2.2.2.2.2.2.2.2 y₀ rfl
            refine ⟨k, hk1, hk2, w, fun c hc => ?_⟩
            have hsum : ∑ r : Fin (makeChild nd accK).origDim, c.coeffs.getD r.val 0 *
                ((makeChild nd accK).x0.getD r.val 0 +
                  ∑ j : Fin (makeChild nd accK).dim,
                    rowEntry (makeChild nd accK).basisB r.val j.val * w j) =
                ∑ r : Fin nd.origDim, c.coeffs.getD r.val 0 *
                  (nd.x0.getD r.val 0 + ∑ l : Fin nd.dim, rowEntry nd.basisB r.val l.val * y₀ l) :=
              Finset.sum_congr rfl fun r _ => by rw [hw r]
            rw [hsum]; exact hy₀ c hc

/-! ### Correctness of `lenstraSolve` -/

/-- **Correctness of `lenstraSolve`**: returns a verified integer solution of `P` if and only if
`P ∈ IntegerProgram.Feasible`. -/
theorem lenstraSolve_spec (P : IntegerProgram) :
    (∃ w, lenstraSolve P = some w ∧ IntegerProgram.check (P, w) = true) ↔
      P ∈ IntegerProgram.Feasible := by
  obtain ⟨y, N, H, hev, hN, _, hiff⟩ :=
    lenstra_eval_of_valid P P.numVars (lenstraRoot P) rfl (lenstraRoot_valid P)
  have hfuel : 2 * N - 1 ≤ lenstraFuel P := by
    rw [lenstraFuel_eq]; omega
  have hrun : lenstraScheme.run lenstraFuel lenstraRoot P = some y :=
    lenstraScheme.run_eq_some hev hfuel
  have hsolve : lenstraSolve P = y := by
    rw [lenstraSolve_eq, hrun]; rfl
  have hroot_feas : nodeFeasible (lenstraRoot P) ↔ P ∈ IntegerProgram.Feasible := by
    rw [feasible_iff_augmented, nodeFeasible_iff]
    dsimp only [lenstraRoot_origDim, lenstraRoot_dim, lenstraRoot_origConstraints, lenstraRoot_x0,
      lenstraRoot_basisB]
    constructor <;> rintro ⟨x, hx⟩ <;> refine ⟨x, fun c hc => ?_⟩
    · have h := hx c hc
      have hsum : ∀ r : Fin P.numVars,
          (List.replicate P.numVars (0 : ℤ)).getD r.val 0 +
            ∑ j : Fin P.numVars, rowEntry (identityIntTable P.numVars) r.val j.val * x j = x r :=
        fun r => by
          have h0 : (List.replicate P.numVars (0 : ℤ)).getD r.val 0 = 0 := by
            simp [List.getD_eq_getElem?_getD]
          rw [h0, zero_add]
          have hterm : ∀ j : Fin P.numVars,
              rowEntry (identityIntTable P.numVars) r.val j.val * x j =
                if j = r then x r else 0 := fun j => by
            rw [identityIntTable_eq]
            rw [rowEntry_tabulateTable_of_lt _ r.isLt j.isLt]
            by_cases hjr : j = r
            · subst hjr; simp
            · have hne : r.val ≠ j.val := fun hv => hjr (Fin.ext hv.symm)
              simp [hjr, hne]
          simp_rw [hterm]; simp
      have hEq : (∑ r : Fin P.numVars, c.coeffs.getD r.val 0 *
          ((List.replicate P.numVars (0 : ℤ)).getD r.val 0 +
            ∑ j : Fin P.numVars, rowEntry (identityIntTable P.numVars) r.val j.val * x j)) =
          ∑ r : Fin P.numVars, c.coeffs.getD r.val 0 * x r :=
        Finset.sum_congr rfl fun r _ => by rw [hsum r]
      exact hEq ▸ h
    · have hsum : ∀ r : Fin P.numVars,
          (List.replicate P.numVars (0 : ℤ)).getD r.val 0 +
            ∑ j : Fin P.numVars, rowEntry (identityIntTable P.numVars) r.val j.val * x j = x r :=
        fun r => by
          have h0 : (List.replicate P.numVars (0 : ℤ)).getD r.val 0 = 0 := by
            simp [List.getD_eq_getElem?_getD]
          rw [h0, zero_add]
          have hterm : ∀ j : Fin P.numVars,
              rowEntry (identityIntTable P.numVars) r.val j.val * x j =
                if j = r then x r else 0 := fun j => by
            rw [identityIntTable_eq]
            rw [rowEntry_tabulateTable_of_lt _ r.isLt j.isLt]
            by_cases hjr : j = r
            · subst hjr; simp
            · have hne : r.val ≠ j.val := fun hv => hjr (Fin.ext hv.symm)
              simp [hjr, hne]
          simp_rw [hterm]; simp
      have hEq : (∑ r : Fin P.numVars, c.coeffs.getD r.val 0 *
          ((List.replicate P.numVars (0 : ℤ)).getD r.val 0 +
            ∑ j : Fin P.numVars, rowEntry (identityIntTable P.numVars) r.val j.val * x j)) =
          ∑ r : Fin P.numVars, c.coeffs.getD r.val 0 * x r :=
        Finset.sum_congr rfl fun r _ => by rw [hsum r]
      exact hEq.symm ▸ hx c hc
  rw [hsolve, ← hroot_feas, ← hiff]
  constructor
  · rintro ⟨w, hw, _⟩
    have hv := hev.2.1 w hw
    exact ⟨w, hw, hv.2⟩
  · rintro ⟨w, hw, hchk⟩
    refine ⟨w, hw, ?_⟩
    rw [checkOrig_eq] at hchk
    simp only [lenstraRoot_origDim, lenstraRoot_origConstraints] at hchk
    unfold IntegerProgram.check at hchk ⊢
    simp only [List.all_eq_true, List.mem_append] at hchk ⊢
    intro c hc
    exact hchk c (Or.inl hc)

/-! ### Encoding-length bounds and FPT running-time proof -/

private theorem length_encIntBin_le_of_natAbs {z : ℤ} {E : ℕ} (h : z.natAbs ≤ 2 ^ E) :
    (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have hs := Nat.size_le_size h
  rw [Nat.size_pow] at hs
  omega

private theorem length_encList_intBin_le {xs : List ℤ} {n E : ℕ}
    (hlen : xs.length ≤ n) (hbd : ∀ i < xs.length, (xs.getD i 0).natAbs ≤ 2 ^ E) :
    (encList encIntBin xs).length ≤ n * (2 * (E + 2) + 1) := by
  have hmem : ∀ z ∈ xs, (encIntBin z).length ≤ E + 2 := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have := hbd i hi
    rw [List.getD_eq_getElem _ _ hi] at this
    exact length_encIntBin_le_of_natAbs this
  exact (length_encList_le encIntBin xs hmem).trans (Nat.mul_le_mul_right _ hlen)

private theorem length_encIntTable_le {M : List (List ℤ)} {r c E : ℕ}
    (hsh : IsTableShape r c M)
    (hbd : ∀ i j, i < r → j < c → (rowEntry M i j).natAbs ≤ 2 ^ E) :
    (encIntTable M).length ≤ r * (2 * (c * (2 * (E + 2) + 1)) + 1) := by
  have hrow : ∀ row ∈ M, (encList encIntBin row).length ≤ c * (2 * (E + 2) + 1) := fun row hrm => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrm
    have hir : i < r := hsh.1 ▸ hi
    have hcl : M[i].length = c := hsh.2 _ hrm
    refine length_encList_intBin_le hcl.le fun j hj => ?_
    have hjc : j < c := hcl ▸ hj
    have h1 := hbd i j hir hjc
    unfold rowEntry at h1
    rwa [List.getD_eq_getElem _ _ hi] at h1
  exact (length_encList_le (encList encIntBin) M hrow).trans
    (Nat.mul_le_mul_right _ hsh.1.le)

private theorem length_encLenstraNode_le (nd : LenstraNode) :
    (encLenstraNode nd).length ≤
      256 * (nd.origDim + nd.dim +
        (encList IntegerProgram.encInequality nd.origConstraints).length +
        nd.origBitExp + nd.boxExp + (encList encIntBin nd.x0).length +
        (encIntTable nd.basisB).length + (encIntTable nd.leftInvLB).length +
        nd.nodeExp + 1) := by
  rw [encLenstraNode_apply]
  simp only [encLenstraNodeFields, length_encPair, encUnary_apply, List.length_replicate]
  omega

private theorem length_encLenstraAcc_le (acc : LenstraAcc) :
    (encLenstraAcc acc).length ≤
      256 * ((encOption (encList encIntBin) acc.result).length +
        (encIntBin acc.cur).length + (encIntBin acc.kHi).length +
        (encIntTable acc.basisU).length + (encIntTable acc.dualV).length +
        acc.childExp + 1) := by
  rw [encLenstraAcc_apply]
  simp only [encLenstraAccFields, length_encPair, encBool_apply, List.length_singleton,
    encUnary_apply, List.length_replicate]
  omega

private theorem computableInPolyTime_optionJoin :
    ComputableInPolyTime (Option.join (α := List ℤ))
      (encOption (encOption (encList encIntBin))) (encOption (encList encIntBin)) :=
  (optionElimWithInput (body := fun _ (y : Option (List ℤ)) => y)
    id' (const none) (snd _ _)).of_enc_eq fun x => by
      congr 1; cases x <;> rfl

private theorem enc_table_arith_bound {p C0 fE Lpow E : ℕ} (hL1 : 1 ≤ Lpow)
    (hE : E ≤ fE * C0 * Lpow) :
    p * (2 * (p * (2 * (E + 2) + 1)) + 1) ≤ 6 * ((C0 + 1) * (p + 2) ^ 2 * (fE + 4) * Lpow) := by
  have h1 : 2 * (E + 2) + 1 ≤ 2 * (C0 + 1) * (fE + 4) * Lpow := by
    have h2E : 2 * E ≤ 2 * (fE * C0 * Lpow) := Nat.mul_le_mul_left 2 hE
    have h5 : 5 ≤ 5 * Lpow := Nat.le_mul_of_pos_right 5 hL1
    have hbig : 2 * (fE * C0) + 5 ≤ 2 * (C0 + 1) * (fE + 4) := by nlinarith
    have hmul := Nat.mul_le_mul_right Lpow hbig
    have hring : (2 * (fE * C0) + 5) * Lpow = 2 * (fE * C0 * Lpow) + 5 * Lpow := by ring
    omega
  have h2 : p * (2 * (p * (2 * (E + 2) + 1)) + 1) ≤
      (2 * p * p + p) * (2 * (C0 + 1) * (fE + 4) * Lpow) := by
    have ha : p * (2 * (E + 2) + 1) ≤ p * (2 * (C0 + 1) * (fE + 4) * Lpow) :=
      Nat.mul_le_mul_left p h1
    have hb : 1 ≤ 2 * (C0 + 1) * (fE + 4) * Lpow := by
      have : 1 ≤ 2 * (C0 + 1) * (fE + 4) := by nlinarith
      exact Nat.mul_pos this hL1
    have hc : 2 * (p * (2 * (E + 2) + 1)) + 1 ≤
        (2 * p + 1) * (2 * (C0 + 1) * (fE + 4) * Lpow) := by
      have hr : (2 * p + 1) * (2 * (C0 + 1) * (fE + 4) * Lpow) =
          2 * (p * (2 * (C0 + 1) * (fE + 4) * Lpow)) + 2 * (C0 + 1) * (fE + 4) * Lpow := by ring
      omega
    have hd := Nat.mul_le_mul_left p hc
    have hr2 : p * ((2 * p + 1) * (2 * (C0 + 1) * (fE + 4) * Lpow)) =
        (2 * p * p + p) * (2 * (C0 + 1) * (fE + 4) * Lpow) := by ring
    omega
  have h3 : 2 * p * p + p ≤ 3 * (p + 2) ^ 2 := by nlinarith
  calc p * (2 * (p * (2 * (E + 2) + 1)) + 1)
      ≤ (2 * p * p + p) * (2 * (C0 + 1) * (fE + 4) * Lpow) := h2
    _ ≤ (3 * (p + 2) ^ 2) * (2 * (C0 + 1) * (fE + 4) * Lpow) := Nat.mul_le_mul_right _ h3
    _ = 6 * ((C0 + 1) * (p + 2) ^ 2 * (fE + 4) * Lpow) := by ring

private theorem enc_list_arith_bound {p C0 fE Lpow E : ℕ} (hL1 : 1 ≤ Lpow)
    (hE : E ≤ fE * C0 * Lpow) :
    p * (2 * (E + 2) + 1) ≤ 2 * ((C0 + 1) * (p + 2) ^ 2 * (fE + 4) * Lpow) := by
  have h1 : 2 * (E + 2) + 1 ≤ 2 * (C0 + 1) * (fE + 4) * Lpow := by
    have h2E : 2 * E ≤ 2 * (fE * C0 * Lpow) := Nat.mul_le_mul_left 2 hE
    have h5 : 5 ≤ 5 * Lpow := Nat.le_mul_of_pos_right 5 hL1
    have hbig : 2 * (fE * C0) + 5 ≤ 2 * (C0 + 1) * (fE + 4) := by nlinarith
    have hmul := Nat.mul_le_mul_right Lpow hbig
    have hring : (2 * (fE * C0) + 5) * Lpow = 2 * (fE * C0 * Lpow) + 5 * Lpow := by ring
    omega
  have hp : p ≤ (p + 2) ^ 2 := by nlinarith
  calc p * (2 * (E + 2) + 1)
      ≤ (p + 2) ^ 2 * (2 * (C0 + 1) * (fE + 4) * Lpow) := Nat.mul_le_mul hp h1
    _ = 2 * ((C0 + 1) * (p + 2) ^ 2 * (fE + 4) * Lpow) := by ring

private theorem enc_scalar_arith_bound {p C0 fE Lpow : ℕ} :
    C0 * Lpow ≤ (C0 + 1) * (p + 2) ^ 2 * (fE + 4) * Lpow ∧
    fE * C0 * Lpow ≤ (C0 + 1) * (p + 2) ^ 2 * (fE + 4) * Lpow ∧
    Lpow ≤ (C0 + 1) * (p + 2) ^ 2 * (fE + 4) * Lpow := by
  have hp2 : 1 ≤ (p + 2) ^ 2 := Nat.pow_pos (by omega)
  have hpf : 1 ≤ (p + 2) ^ 2 * (fE + 4) := Nat.mul_pos hp2 (by omega)
  have h1 : C0 ≤ (C0 + 1) * (p + 2) ^ 2 * (fE + 4) := by
    have : C0 ≤ (C0 + 1) * ((p + 2) ^ 2 * (fE + 4)) := by nlinarith
    linarith [show (C0 + 1) * ((p + 2) ^ 2 * (fE + 4)) =
      (C0 + 1) * (p + 2) ^ 2 * (fE + 4) by ring]
  have h2 : fE * C0 ≤ (C0 + 1) * (p + 2) ^ 2 * (fE + 4) := by
    have : fE * C0 ≤ (C0 + 1) * (fE + 4) := by nlinarith
    calc fE * C0 ≤ (C0 + 1) * (fE + 4) := this
      _ = (C0 + 1) * 1 * (fE + 4) := by ring
      _ ≤ (C0 + 1) * (p + 2) ^ 2 * (fE + 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp2)
  have h3 : 1 ≤ (C0 + 1) * (p + 2) ^ 2 * (fE + 4) := by
    have := Nat.mul_pos (Nat.succ_pos C0) hpf
    linarith [show (C0 + 1) * ((p + 2) ^ 2 * (fE + 4)) =
      (C0 + 1) * (p + 2) ^ 2 * (fE + 4) by ring]
  exact ⟨Nat.mul_le_mul_right Lpow h1, Nat.mul_le_mul_right Lpow h2,
    by simpa using Nat.mul_le_mul_right Lpow h3⟩

/-- **Constructive FPT complexity of `lenstraSolve`**: runs in time
`F(P.numVars) * (|enc P| + 1)^c` for a function `F` and universal constant `c`. -/
theorem computableInFPTTime_lenstraSolve :
    ComputableInFPTTime lenstraSolve IntegerProgram.enc (encOption (encList encIntBin))
      IntegerProgram.numVars := by
  set leafCert := NativeCertificate.ofPolyTime computableInPolyTime_lenstraLeaf
  set fuelCert := NativeCertificate.ofPolyTime computableInPolyTime_lenstraFuel
  set rootCert := NativeCertificate.ofPolyTime computableInPolyTime_lenstraRoot
  set runCert := lenstraScheme.certificate lenstraScheme_polyTime leafCert fuelCert rootCert
  obtain ⟨K, hK⟩ := lenstraScheme.certificate_le lenstraScheme_polyTime leafCert
  obtain ⟨pLeaf, hpLeaf, hLeafMono, hLeafLe⟩ :=
    exists_mono_poly_cert computableInPolyTime_lenstraLeaf
  obtain ⟨pFuel, hpFuel, _, hFuelLe⟩ := exists_mono_poly_cert computableInPolyTime_lenstraFuel
  obtain ⟨pRoot, hpRoot, _, hRootLe⟩ := exists_mono_poly_cert computableInPolyTime_lenstraRoot
  obtain ⟨cL, dL, hLeafPoly⟩ := (PolyBounded.of_polynomiallyBounded id hpLeaf).exists_le
  obtain ⟨cFu, dFu, hFuelPoly⟩ := (PolyBounded.of_polynomiallyBounded id hpFuel).exists_le
  obtain ⟨cRo, dRo, hRootPoly⟩ := (PolyBounded.of_polynomiallyBounded id hpRoot).exists_le
  obtain ⟨cB, dB, hBPoly⟩ := computableInPolyTime_progBitSum.polyBounded.exists_le
  obtain ⟨cE0, dE0, hE0Poly⟩ := computableInPolyTime_rootBoxExp.polyBounded.exists_le
  obtain ⟨cRL, dRL, hRLPoly⟩ := computableInPolyTime_lenstraRoot.polyBounded_length.exists_le
  -- Uniform FPT bound `F(P) = fF(P.numVars) * (L + 1) ^ cF` on all good states' elements
  let c0 := max (max dB dE0) (max dRL 1)
  let C0 := cB + cE0 + cRL + 4
  let fExp : ℕ → ℕ := fun p => (stepFactor p) ^ (p + 1)
  let fF : ℕ → ℕ := fun p => 32768 * (C0 + 1) * (p + 2) ^ 2 * (fExp p + 4)
  let cF : ℕ := c0 + 2
  have hF_bound : ∀ P : IntegerProgram,
      let L := (IntegerProgram.enc P).length
      let F := fF P.numVars * (L + 1) ^ cF
      (∀ nd, (LenstraInv P).node nd → (encLenstraNode nd).length ≤ F) ∧
      (∀ nd acc, (LenstraInv P).frame nd acc →
        (encPair encLenstraNode encLenstraAcc (nd, acc)).length ≤ F) ∧
      (∀ y, (LenstraInv P).value y → (encOption (encList encIntBin) y).length ≤ F) := by
    intro P L F
    set p := P.numVars
    set U := (C0 + 1) * (p + 2) ^ 2 * (fExp p + 4) * (L + 1) ^ cF
    have hF_eq : F = 32768 * U := by dsimp only [F, fF, U, p]; ring
    have hp_le : p ≤ L := by
      have := IntegerProgram.enc_numVars_length_le P
      simpa only [encUnary_apply, List.length_replicate] using this
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hpow_le : (L + 1) ^ c0 ≤ (L + 1) ^ cF := Nat.pow_le_pow_right hL1 (by omega)
    have h1_le : 1 ≤ (L + 1) ^ cF := Nat.one_le_pow _ _ hL1
    have hB_le : progBitSum P ≤ cB * (L + 1) ^ c0 :=
      (hBPoly P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega)))
    have hE0_le : rootBoxExp P ≤ cE0 * (L + 1) ^ c0 :=
      (hE0Poly P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega)))
    have hRL_le : (encLenstraNode (lenstraRoot P)).length ≤ cRL * (L + 1) ^ c0 :=
      (hRLPoly P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by omega)))
    have hCs_le : (encList IntegerProgram.encInequality
        (P.constraints ++ boxInequalities p (rootBoxExp P))).length ≤ cRL * (L + 1) ^ c0 :=
      (encLenstraNode_origConstraints_length_le (lenstraRoot P)).trans hRL_le
    have hBE0_le : progBitSum P + rootBoxExp P + 2 ≤ C0 * (L + 1) ^ c0 := by
      have h1 : 1 ≤ (L + 1) ^ c0 := Nat.one_le_pow _ _ hL1
      have hc : (cB + cE0 + 2) * (L + 1) ^ c0 ≤ C0 * (L + 1) ^ c0 :=
        Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
      have hdist : (cB + cE0 + 2) * (L + 1) ^ c0 =
          cB * (L + 1) ^ c0 + cE0 * (L + 1) ^ c0 + 2 * (L + 1) ^ c0 := by ring
      omega
    have hEmax : ∀ k ≤ p + 1,
        depthNodeExp p (progBitSum P) (rootBoxExp P) k ≤
          fExp p * C0 * (L + 1) ^ c0 := fun k hk => by
      have h1 := depthNodeExp_le_mul p (progBitSum P) (rootBoxExp P) k
      have hsf_pos : 1 ≤ stepFactor p := by unfold stepFactor; omega
      have h2 : (stepFactor p) ^ k ≤ fExp p := Nat.pow_le_pow_right hsf_pos hk
      have h3 : (stepFactor p) ^ k * (progBitSum P + rootBoxExp P + 2) ≤
          fExp p * (C0 * (L + 1) ^ c0) := Nat.mul_le_mul h2 hBE0_le
      have hring : fExp p * (C0 * (L + 1) ^ c0) = fExp p * C0 * (L + 1) ^ c0 := by ring
      omega
    obtain ⟨hC0_U, hE_U, hLpow_U⟩ :=
      enc_scalar_arith_bound (p := p) (C0 := C0) (fE := fExp p) (Lpow := (L + 1) ^ cF)
    have hp_U : p ≤ U := by
      have h1 : p ≤ (L + 1) ^ cF :=
        hp_le.trans ((Nat.le_succ L).trans (Nat.le_self_pow (by omega) _))
      exact h1.trans hLpow_U
    have h1_U : 1 ≤ U := h1_le.trans hLpow_U
    have hnode_le : ∀ nd, LenstraNodeValid P nd → (encLenstraNode nd).length ≤ 8192 * U := by
      intro nd hnd
      have hdim : nd.dim ≤ p := hnd.2.1.trans_eq hnd.1
      have hE_le : nd.nodeExp ≤ fExp p * C0 * (L + 1) ^ c0 :=
        hnd.2.2.2.2.2.2.2.2.2.2.2.2.trans (hEmax _ (by have := hnd.1; dsimp only [p]; omega))
      set E := fExp p * C0 * (L + 1) ^ c0
      have hE' : E ≤ fExp p * C0 * (L + 1) ^ cF := Nat.mul_le_mul_left _ hpow_le
      have hx0_len : (encList encIntBin nd.x0).length ≤ 2 * U :=
        (length_encList_intBin_le (n := p) (by rw [hnd.2.2.2.2.2.1, hnd.1]) fun i hi =>
          (hnd.2.2.2.2.2.2.2.2.2.1 i (by rw [← hnd.2.2.2.2.2.1]; exact hi)).trans
            (Nat.pow_le_pow_right (by omega) hE_le)).trans
              (enc_list_arith_bound (p := p) h1_le hE')
      have hB_len : (encIntTable nd.basisB).length ≤ 6 * U := by
        have h1 := length_encIntTable_le hnd.2.2.2.2.2.2.1 fun i j hi hj =>
          (hnd.2.2.2.2.2.2.2.2.2.2.1 i j hi hj).trans (Nat.pow_le_pow_right (by omega) hE_le)
        rw [hnd.1] at h1
        exact (h1.trans (Nat.mul_le_mul_left p (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hdim)) 1))).trans
            (enc_table_arith_bound (p := p) h1_le hE')
      have hLB_len : (encIntTable nd.leftInvLB).length ≤ 6 * U := by
        have h1 := length_encIntTable_le hnd.2.2.2.2.2.2.2.1 fun i j hi hj =>
          (hnd.2.2.2.2.2.2.2.2.2.2.2.1 i j hi hj).trans (Nat.pow_le_pow_right (by omega) hE_le)
        rw [hnd.1] at h1
        exact (h1.trans (Nat.mul_le_mul_right _ hdim)).trans
          (enc_table_arith_bound (p := p) h1_le hE')
      have hCs_U : (encList IntegerProgram.encInequality
          (P.constraints ++ boxInequalities p (rootBoxExp P))).length ≤ U :=
        hCs_le.trans ((Nat.mul_le_mul_right _ (by dsimp only [C0]; omega : cRL ≤ C0)).trans
          ((Nat.mul_le_mul_left _ hpow_le).trans hC0_U))
      have hBE_U : progBitSum P + rootBoxExp P + 2 ≤ U :=
        hBE0_le.trans ((Nat.mul_le_mul_left _ hpow_le).trans hC0_U)
      have hE_le_U : nd.nodeExp ≤ U := hE_le.trans (hE'.trans hE_U)
      have hbase := length_encLenstraNode_le nd
      rw [hnd.1, hnd.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2.1] at hbase
      change (encLenstraNode nd).length ≤
        256 * (p + nd.dim +
          (encList IntegerProgram.encInequality
            (P.constraints ++ boxInequalities p (rootBoxExp P))).length +
          progBitSum P + rootBoxExp P + (encList encIntBin nd.x0).length +
          (encIntTable nd.basisB).length + (encIntTable nd.leftInvLB).length +
          nd.nodeExp + 1) at hbase
      omega
    refine ⟨fun nd hnd => by rw [hF_eq]; have := hnode_le nd hnd; omega, ?_, ?_⟩
    · intro nd acc hfr
      obtain ⟨hnd, _, _, hres, hU_uni, hV_sh, _, _, hU_bd, hV_bd, hcur_bd, hkHi_bd, hcExp⟩ := hfr
      have hdim : nd.dim ≤ p := hnd.2.1.trans_eq hnd.1
      have hnd_len := hnode_le nd hnd
      set B_Q := ellipsoidBoundExp (ellipsoidInputOfNode nd)
      set E_L := latticeEntryExp nd.dim B_Q B_Q
      have hcExp_le : acc.childExp ≤ fExp p * C0 * (L + 1) ^ c0 := by
        have h1 : acc.childExp ≤ stepNodeExp p (progBitSum P) (rootBoxExp P) nd.nodeExp := by
          rw [hcExp]
          have hBQ_le : B_Q ≤
              (60 * ((2 * p + 2 * nd.nodeExp + rootBoxExp P + 4) +
                (2 * p + nd.nodeExp + progBitSum P + 2) + 1) + 6 * p + 20) +
              98 * ((2 * p + 2 * nd.nodeExp + rootBoxExp P + 4) +
                (2 * p + nd.nodeExp + progBitSum P + 2) + 1) + p + 10 := by
            have h1 := hnd.1; have h3 := hnd.2.2.2.1; have h4 := hnd.2.2.2.2.1
            simp only [B_Q, ellipsoidBoundExp_eq, ellipsoidPrec_eq, ellipsoidW_eq,
              ellipsoidInputOfNode_dim, ellipsoidInputOfNode_expR, ellipsoidInputOfNode_expMin, p]
              at hdim ⊢
            omega
          have hEL_le := latticeEntryExp_mono hdim hBQ_le hBQ_le
          dsimp only [stepNodeExp, E_L]
          omega
        have h2 : stepNodeExp p (progBitSum P) (rootBoxExp P) nd.nodeExp ≤
            depthNodeExp p (progBitSum P) (rootBoxExp P) ((nd.origDim - nd.dim) + 1) := by
          rw [depthNodeExp]
          exact stepNodeExp_mono hnd.2.2.2.2.2.2.2.2.2.2.2.2
        exact (h1.trans h2).trans (hEmax _ (by have := hnd.1; dsimp only [p]; omega))
      set E := fExp p * C0 * (L + 1) ^ c0
      have hE' : E ≤ fExp p * C0 * (L + 1) ^ cF := Nat.mul_le_mul_left _ hpow_le
      have hEL_E : E_L ≤ E := by omega
      have hU_len : (encIntTable acc.basisU).length ≤ 6 * U := by
        have h1 := length_encIntTable_le hU_uni.1 fun i j hi hj =>
          (hU_bd i j hi hj).trans (Nat.pow_le_pow_right (by omega) hEL_E)
        exact (h1.trans (Nat.mul_le_mul hdim (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hdim)) 1))).trans
            (enc_table_arith_bound (p := p) h1_le hE')
      have hV_len : (encIntTable acc.dualV).length ≤ 6 * U := by
        have h1 := length_encIntTable_le hV_sh fun i j hi hj =>
          (hV_bd i j hi hj).trans (Nat.pow_le_pow_right (by omega) hEL_E)
        exact (h1.trans (Nat.mul_le_mul hdim (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hdim)) 1))).trans
            (enc_table_arith_bound (p := p) h1_le hE')
      have hcur_len : (encIntBin acc.cur).length ≤ E + 2 :=
        length_encIntBin_le_of_natAbs (hcur_bd.trans (Nat.pow_le_pow_right (by omega) hEL_E))
      have hkHi_len : (encIntBin acc.kHi).length ≤ E + 2 :=
        length_encIntBin_le_of_natAbs (hkHi_bd.trans (Nat.pow_le_pow_right (by omega) hEL_E))
      have hres_len : (encOption (encList encIntBin) acc.result).length = 0 := by
        rw [hres, encOption_none]; rfl
      have hE_le_U : E ≤ U := hE'.trans hE_U
      have hacc_base := length_encLenstraAcc_le acc
      have hacc_le : (encLenstraAcc acc).length ≤ 8192 * U := by omega
      rw [length_encPair, hF_eq]
      dsimp only
      omega
    · intro y hy
      cases y with
      | none =>
        rw [encOption_none, List.length_nil]
        exact Nat.zero_le _
      | some w =>
        obtain ⟨hw_len, hw_chk⟩ := hy w rfl
        have hw_box : ∀ r : Fin p, |w.getD r.val 0| ≤ ((2 ^ rootBoxExp P : ℕ) : ℤ) := by
          refine (boxInequalities_int_iff p (rootBoxExp P) (fun r => w.getD r.val 0)).mp ?_
          intro c hc
          have hchk := (checkOrig_eq_true_iff (lenstraRoot P) w).mp hw_chk
          exact hchk c (List.mem_append_right _ hc)
        have hw_bd : ∀ i < w.length, (w.getD i 0).natAbs ≤ 2 ^ rootBoxExp P := fun i hi => by
          have h1 := hw_box ⟨i, by dsimp only [p]; omega⟩
          rw [Int.abs_eq_natAbs] at h1
          exact_mod_cast h1
        have hw_enc := length_encList_intBin_le (n := p) hw_len.le hw_bd
        have hE0_E : rootBoxExp P ≤ fExp p * C0 * (L + 1) ^ cF := by
          have hf_pos : 1 ≤ fExp p := Nat.pow_pos (by unfold stepFactor; omega)
          have h1 : rootBoxExp P ≤ C0 * (L + 1) ^ cF :=
            hE0_le.trans ((Nat.mul_le_mul_right _ (by dsimp only [C0]; omega : cE0 ≤ C0)).trans
              (Nat.mul_le_mul_left _ hpow_le))
          calc rootBoxExp P ≤ C0 * (L + 1) ^ cF := h1
            _ = 1 * (C0 * (L + 1) ^ cF) := (Nat.one_mul _).symm
            _ ≤ fExp p * (C0 * (L + 1) ^ cF) := Nat.mul_le_mul_right _ hf_pos
            _ = fExp p * C0 * (L + 1) ^ cF := by ring
        have hw_U : (encList encIntBin w).length ≤ 2 * U :=
          hw_enc.trans (enc_list_arith_bound (p := p) h1_le hE0_E)
        rw [encOption_some, List.length_cons, hF_eq]
        omega
  -- Apply `lenstraScheme.certificate_le` to obtain an FPT bound on `runCert`
  let cTot : ℕ := max (max (K * cF) (dL * cF)) (max dFu (max dRo 2))
  let fTot : ℕ → ℕ := fun p =>
    (cFu + cRo + 2) +
    (2 * lenstraTreeBound p + 1) *
      (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
        ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2)
  have hrun_fpt : ComputableInFPTTime (lenstraScheme.run lenstraFuel lenstraRoot)
      IntegerProgram.enc (encOption (encOption (encList encIntBin))) IntegerProgram.numVars := by
    have hbd : ∀ P : IntegerProgram,
        runCert.time P ≤ fTot P.numVars * ((IntegerProgram.enc P).length + 1) ^ cTot ∧
        runCert.space P ≤ fTot P.numVars * ((IntegerProgram.enc P).length + 1) ^ cTot := by
      intro P
      set p := P.numVars
      set L := (IntegerProgram.enc P).length
      set F := fF p * (L + 1) ^ cF
      have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
      obtain ⟨hnd_bd, hfr_bd, hval_bd⟩ := hF_bound P
      obtain ⟨y, N, H, hev, _, hH_le, _⟩ :=
        lenstra_eval_of_valid P p (lenstraRoot P) rfl (lenstraRoot_valid P)
      have hcert := hK fuelCert rootCert (LenstraInv P) F (pLeaf F) (pLeaf F)
        (fun nd hnd => ⟨hnd_bd nd hnd, fun _ =>
          ⟨(hLeafLe nd).1.trans (hLeafMono (hnd_bd nd hnd)),
           (hLeafLe nd).2.trans (hLeafMono (hnd_bd nd hnd))⟩⟩)
        hfr_bd hval_bd P y N H hev
      have h1_cTot : 1 ≤ (L + 1) ^ cTot := Nat.one_le_pow _ _ hL1
      have hF1 : F + 1 ≤ (fF p + 1) * (L + 1) ^ cF := by
        have h1 : 1 ≤ (L + 1) ^ cF := Nat.one_le_pow _ _ hL1
        dsimp only [F]; nlinarith
      have hHK : K * ((H + 1) * (F + 1)) ^ K ≤
          K * ((p + 1) * (fF p + 1)) ^ K * (L + 1) ^ cTot := by
        have h1 : (H + 1) * (F + 1) ≤ (p + 1) * (fF p + 1) * (L + 1) ^ cF := by
          have := Nat.mul_le_mul (Nat.add_le_add_right hH_le 1) hF1
          simpa only [Nat.mul_assoc] using this
        calc K * ((H + 1) * (F + 1)) ^ K
            ≤ K * ((p + 1) * (fF p + 1) * (L + 1) ^ cF) ^ K :=
              Nat.mul_le_mul_left K (Nat.pow_le_pow_left h1 K)
          _ = K * ((p + 1) * (fF p + 1)) ^ K * ((L + 1) ^ cF) ^ K := by
              rw [Nat.mul_pow, Nat.mul_assoc]
          _ = K * ((p + 1) * (fF p + 1)) ^ K * (L + 1) ^ (cF * K) := by rw [← Nat.pow_mul]
          _ ≤ K * ((p + 1) * (fF p + 1)) ^ K * (L + 1) ^ cTot :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by rw [Nat.mul_comm]; omega))
      have hLeaf_bd : pLeaf F ≤ cL * (fF p + 1) ^ dL * (L + 1) ^ cTot := by
        calc pLeaf F ≤ cL * (F + 1) ^ dL := hLeafPoly F
          _ ≤ cL * ((fF p + 1) * (L + 1) ^ cF) ^ dL :=
              Nat.mul_le_mul_left cL (Nat.pow_le_pow_left hF1 dL)
          _ = cL * (fF p + 1) ^ dL * (L + 1) ^ (cF * dL) := by
              rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_mul]
          _ ≤ cL * (fF p + 1) ^ dL * (L + 1) ^ cTot :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by rw [Nat.mul_comm]; omega))
      have hFuT : fuelCert.time P ≤ cFu * (L + 1) ^ cTot :=
        (hFuelLe P).1.trans ((hFuelPoly L).trans
          (Nat.mul_le_mul_left cFu (Nat.pow_le_pow_right hL1 (by omega))))
      have hFuS : fuelCert.space P ≤ cFu * (L + 1) ^ cTot :=
        (hFuelLe P).2.trans ((hFuelPoly L).trans
          (Nat.mul_le_mul_left cFu (Nat.pow_le_pow_right hL1 (by omega))))
      have hRoT : rootCert.time P ≤ cRo * (L + 1) ^ cTot :=
        (hRootLe P).1.trans ((hRootPoly L).trans
          (Nat.mul_le_mul_left cRo (Nat.pow_le_pow_right hL1 (by omega))))
      have hRoS : rootCert.space P ≤ cRo * (L + 1) ^ cTot :=
        (hRootLe P).2.trans ((hRootPoly L).trans
          (Nat.mul_le_mul_left cRo (Nat.pow_le_pow_right hL1 (by omega))))
      have h2L : 2 * L ≤ 2 * (L + 1) ^ cTot :=
        Nat.mul_le_mul_left 2 ((Nat.le_succ L).trans (Nat.le_self_pow (by omega) _))
      have hclk : ((encNat (lenstraFuel P)).length + 1) ^ 2 ≤
          ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2 * (L + 1) ^ cTot :=
        Nat.le_mul_of_pos_right _ h1_cTot
      have hclk1 : (encNat (lenstraFuel P)).length ≤
          ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2 * (L + 1) ^ cTot := by
        have h1 : (encNat (lenstraFuel P)).length ≤ ((encNat (lenstraFuel P)).length + 1) ^ 2 := by
          nlinarith
        exact h1.trans hclk
      have hbody : K * ((H + 1) * (F + 1)) ^ K + pLeaf F +
          ((encNat (lenstraFuel P)).length + 1) ^ 2 ≤
          (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
            ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot := by
        have hdist :
            (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
              ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot =
            K * ((p + 1) * (fF p + 1)) ^ K * (L + 1) ^ cTot +
            cL * (fF p + 1) ^ dL * (L + 1) ^ cTot +
            ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2 * (L + 1) ^ cTot := by ring
        omega
      have hT : runCert.time P ≤ fTot p * (L + 1) ^ cTot := by
        have hmul := Nat.mul_le_mul_left (lenstraFuel P + 1) hbody
        have hfuel_eq : lenstraFuel P = 2 * lenstraTreeBound p := rfl
        rw [hfuel_eq, ← Nat.mul_assoc] at hmul
        have hadd : (cFu + cRo + 2) * (L + 1) ^ cTot +
            (2 * lenstraTreeBound p + 1) *
              (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
                ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot =
            fTot p * (L + 1) ^ cTot := by dsimp only [fTot]; ring
        have hpre :
            fuelCert.time P + rootCert.time P + 2 * L ≤ (cFu + cRo + 2) * (L + 1) ^ cTot := by
          have hdist : (cFu + cRo + 2) * (L + 1) ^ cTot =
              cFu * (L + 1) ^ cTot + cRo * (L + 1) ^ cTot + 2 * (L + 1) ^ cTot := by ring
          omega
        have hct : runCert.time P ≤ fuelCert.time P + rootCert.time P + 2 * L +
            (lenstraFuel P + 1) * (K * ((H + 1) * (F + 1)) ^ K + pLeaf F +
              ((encNat (lenstraFuel P)).length + 1) ^ 2) := hcert.1
        rw [hfuel_eq] at hct
        omega
      have hS : runCert.space P ≤ fTot p * (L + 1) ^ cTot := by
        have hpre : fuelCert.space P + rootCert.space P + 2 * L ≤
            (cFu + cRo + 2) * (L + 1) ^ cTot := by
          have hdist : (cFu + cRo + 2) * (L + 1) ^ cTot =
              cFu * (L + 1) ^ cTot + cRo * (L + 1) ^ cTot + 2 * (L + 1) ^ cTot := by ring
          omega
        have hbodyS : K * ((H + 1) * (F + 1)) ^ K + pLeaf F + (encNat (lenstraFuel P)).length ≤
            (2 * lenstraTreeBound p + 1) *
              (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
                ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot := by
          have h1 : K * ((H + 1) * (F + 1)) ^ K + pLeaf F + (encNat (lenstraFuel P)).length ≤
              (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
                ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot := by
            have hdist :
                (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
                  ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot =
                K * ((p + 1) * (fF p + 1)) ^ K * (L + 1) ^ cTot +
                cL * (fF p + 1) ^ dL * (L + 1) ^ cTot +
                ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2 * (L + 1) ^ cTot := by ring
            omega
          have hpos : 1 ≤ 2 * lenstraTreeBound p + 1 := Nat.succ_pos _
          calc _ ≤ _ := h1
            _ = 1 * _ := (Nat.one_mul _).symm
            _ ≤ (2 * lenstraTreeBound p + 1) *
                ((K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
                  ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot) :=
                Nat.mul_le_mul_right _ hpos
            _ = _ := by ring
        have hadd : (cFu + cRo + 2) * (L + 1) ^ cTot +
            (2 * lenstraTreeBound p + 1) *
              (K * ((p + 1) * (fF p + 1)) ^ K + cL * (fF p + 1) ^ dL +
                ((encNat (2 * lenstraTreeBound p)).length + 1) ^ 2) * (L + 1) ^ cTot =
            fTot p * (L + 1) ^ cTot := by dsimp only [fTot]; ring
        have hcs : runCert.space P ≤ fuelCert.space P + rootCert.space P + 2 * L +
            K * ((H + 1) * (F + 1)) ^ K + pLeaf F + (encNat (lenstraFuel P)).length := hcert.2
        omega
      exact ⟨hT, hS⟩
    exact (runCert.computes.mono_le (fun P => (hbd P).1) (fun P => (hbd P).2)).computableInFPTTime
  exact (computableInPolyTime_optionJoin.computableInFPTTime (fun _ => 0)).comp hrun_fpt
    (h := fun _ => 0) (fun _ => le_rfl)

/-- **Soundness of `lenstraSolve`**: every returned witness passes `IntegerProgram.check`. -/
theorem lenstraSolve_sound {P : IntegerProgram} {w : List ℤ} (h : lenstraSolve P = some w) :
    IntegerProgram.check (P, w) = true := by
  obtain ⟨y, N, H, hev, hN, _, _⟩ :=
    lenstra_eval_of_valid P P.numVars (lenstraRoot P) rfl (lenstraRoot_valid P)
  have hrun : lenstraScheme.run lenstraFuel lenstraRoot P = some y :=
    lenstraScheme.run_eq_some hev (by rw [lenstraFuel_eq]; omega)
  have hy : y = some w := by rw [lenstraSolve_eq, hrun] at h; exact h
  have hv := (hev.2.1 w hy).2
  rw [checkOrig_eq] at hv
  simp only [lenstraRoot_origDim, lenstraRoot_origConstraints] at hv
  unfold IntegerProgram.check at hv ⊢
  simp only [List.all_eq_true, List.mem_append] at hv ⊢
  exact fun c hc => hv c (Or.inl hc)

/-- **Theorem 7 (`thm:lenstra`, `main.tex:286-289`, Lenstra 1983)**: Integer linear programming
feasibility is fixed-parameter tractable when parameterized by the number of variables. -/
theorem integerProgram_feasible_mem_FPT :
    IntegerProgram.Feasible ∈ FPT IntegerProgram.enc IntegerProgram.numVars := by
  rw [mem_FPT_iff_computableInFPTTime]
  refine ⟨fun P => (lenstraSolve P).isSome, ?_, fun P => ?_⟩
  · have hisSome : ComputableInPolyTime (Option.isSome (α := List ℤ))
        (encOption (encList encIntBin)) encBool := optionIsSome id'
    exact (hisSome.computableInFPTTime (fun _ => 0)).comp computableInFPTTime_lenstraSolve
      (h := fun _ => 0) (fun _ => le_rfl)
  · constructor
    · intro hP
      obtain ⟨w, hw, _⟩ := (lenstraSolve_spec P).mpr hP
      simp [hw]
    · intro hsome
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      exact (lenstraSolve_spec P).mp ⟨w, hw, lenstraSolve_sound hw⟩

end Papers.arxiv_2410_14272
