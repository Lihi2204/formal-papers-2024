module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.BooleanAnalysis.Hadamard
import CslibFrontier.Foundations.BooleanAnalysis.HadamardTester
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PCPBounds
import Papers.arxiv_2403_02543.PCPHadamardCodec
import Papers.arxiv_2403_02543.PCPNEXPOuter
import Papers.arxiv_2403_02543.PCPOuterCore

/-!
# Three-Query Boolean Hadamard Composition for `NEXP`

This module composes the seven-query outer low-degree PCP for `NEXP`
(`exists_outer_pcp_of_mem_NEXP`) with a three-query Boolean Hadamard inner verifier. For each outer
random string `ρ`, the outer verdict predicate on the seven `W`-bit returned symbols is compiled
uniformly into a De Morgan circuit (`Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily`),
arithmetized as a system of sparse quadratic equations over `𝔽₂`, and checked in three bit queries
per test using BLR linearity testing, a Tseitin-split tensor test, the Hadamard equation test, and
seven input-consistency checks.

## Main results

* `Papers.arxiv_2403_02543.NEXP_subset_PCPAlphaPoly_three_bool`:
  `NEXP encBits ⊆ PCPAlphaPoly 1 (1 - 1 / 1280000) 3 encBool encBits`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Part 1: 16-Branch 3-Query Hadamard Verifier Configuration -/

/-- Fixed-instance configuration for the 16-branch 3-query Hadamard verifier. -/
private structure HadamardCfg where
  R : ℕ
  W : ℕ
  G : ℕ
  M : ℕ
  queriesOut : List Bool → List ℕ
  codeOut : List Bool → List (Op × List ℕ) × List ℕ

private def innerBranchIdx (s0 s1 s2 s3 : Bool) : ℕ :=
  s0.toNat * 8 + s1.toNat * 4 + s2.toNat * 2 + s3.toNat

private def innerQueriesCfg (cfg : HadamardCfg) (coins : List Bool) : List ℕ :=
  let ρ := coins.take cfg.R
  let s0 := coins.getD cfg.R false
  let s1 := coins.getD (cfg.R + 1) false
  let s2 := coins.getD (cfg.R + 2) false
  let s3 := coins.getD (cfg.R + 3) false
  let rest := coins.drop (cfg.R + 4)
  let M2 := cfg.M * cfg.M
  let y := rest.take cfg.M
  let z := (rest.drop cfg.M).take cfg.M
  let t := (rest.drop (2 * cfg.M)).take M2
  let t' := (rest.drop (2 * cfg.M + M2)).take M2
  let k := (rest.drop (2 * cfg.M + 2 * M2)).take (cfg.G + 1)
  let α := (rest.drop (2 * cfg.M + 2 * M2 + (cfg.G + 1))).take cfg.W
  let b := innerBranchIdx s0 s1 s2 s3
  if b == 1 then
    [encBitAddr 2 0 ρ t, encBitAddr 2 0 ρ t', encBitAddr 2 0 ρ (t.zipWith Bool.xor t')]
  else if b == 2 then
    let cd := cfg.codeOut ρ
    let Ak := combCoeffVec (7 * cfg.W) cfg.G cfg.M cd.1 (cd.2.getD 0 0) k
    [encBitAddr 2 0 ρ t, encBitAddr 2 0 ρ (Ak.zipWith Bool.xor t), encBitAddr 2 0 ρ t]
  else if b == 3 then
    [encBitAddr 1 0 ρ y, encBitAddr 1 0 ρ z, encBitAddr 3 0 ρ (y ++ z ++ t)]
  else if b == 4 then
    let yz := tensorBits cfg.M y z
    [encBitAddr 2 0 ρ t, encBitAddr 2 0 ρ (yz.zipWith Bool.xor t), encBitAddr 3 0 ρ (y ++ z ++ t)]
  else if decide (5 ≤ b) && decide (b < 12) then
    let j := b - 5
    let qj := (cfg.queriesOut ρ).getD j 0
    let emb := embedSliceBits cfg.M cfg.W j α
    [encBitAddr 0 qj α [], encBitAddr 1 0 ρ y, encBitAddr 1 0 ρ (emb.zipWith Bool.xor y)]
  else
    [encBitAddr 1 0 ρ y, encBitAddr 1 0 ρ z, encBitAddr 1 0 ρ (y.zipWith Bool.xor z)]

private theorem length_innerQueriesCfg (cfg : HadamardCfg) (coins : List Bool) :
    (innerQueriesCfg cfg coins).length = 3 := by
  unfold innerQueriesCfg
  dsimp only
  split_ifs <;> rfl

private def innerVerdictCfg (cfg : HadamardCfg) (coins : List Bool) (ans : List Bool) : Bool :=
  let ρ := coins.take cfg.R
  let s0 := coins.getD cfg.R false
  let s1 := coins.getD (cfg.R + 1) false
  let s2 := coins.getD (cfg.R + 2) false
  let s3 := coins.getD (cfg.R + 3) false
  let rest := coins.drop (cfg.R + 4)
  let M2 := cfg.M * cfg.M
  let k := (rest.drop (2 * cfg.M + 2 * M2)).take (cfg.G + 1)
  let a0 := ans.getD 0 false
  let a1 := ans.getD 1 false
  let a2 := ans.getD 2 false
  let b := innerBranchIdx s0 s1 s2 s3
  if b == 1 then (a0 ^^ a1) == a2
  else if b == 2 then (a0 ^^ a1) == combRhsBit cfg.G (cfg.codeOut ρ).1 k
  else if b == 3 then (a0 && a1) == a2
  else if b == 4 then (a0 ^^ a1) == a2
  else if decide (5 ≤ b) && decide (b < 12) then a0 == (a1 ^^ a2)
  else (a0 ^^ a1) == a2

/-- Coin-splitting equivalence for the inner verifier: decomposes `R + 4 + L_inner` coin bits into
outer coins `ρ`, 4 selector bits `sel`, and the six independent masks `(y, z, t, t', k, α)`. -/
private abbrev InnerMasks (M G W : ℕ) : Type :=
  (Fin M → Bool) × (Fin M → Bool) × (Fin (M * M) → Bool) ×
    (Fin (M * M) → Bool) × (Fin (G + 1) → Bool) × (Fin W → Bool)

private def innerCoinsEquiv (R M G W : ℕ) :
    (Fin (R + 4 + (2 * M + 2 * (M * M) + (G + 1) + W)) → Bool) ≃
      (Fin R → Bool) × (Fin 4 → Bool) × InnerMasks M G W where
  toFun r :=
    let off := R + 4
    let M2 := M * M
    (fun i => r ⟨i.val, by omega⟩,
     fun i => r ⟨R + i.val, by omega⟩,
     (fun i => r ⟨off + i.val, by omega⟩,
      fun i => r ⟨off + M + i.val, by omega⟩,
      fun i => r ⟨off + 2 * M + i.val, by omega⟩,
      fun i => r ⟨off + 2 * M + M2 + i.val, by omega⟩,
      fun i => r ⟨off + 2 * M + 2 * M2 + i.val, by omega⟩,
      fun i => r ⟨off + 2 * M + 2 * M2 + (G + 1) + i.val, by omega⟩))
  invFun q i :=
    let off := R + 4
    let M2 := M * M
    if h1 : i.val < R then q.1 ⟨i.val, h1⟩
    else if h2 : i.val < off then q.2.1 ⟨i.val - R, by omega⟩
    else if h3 : i.val < off + M then q.2.2.1 ⟨i.val - off, by omega⟩
    else if h4 : i.val < off + 2 * M then q.2.2.2.1 ⟨i.val - (off + M), by omega⟩
    else if h5 : i.val < off + 2 * M + M2 then q.2.2.2.2.1 ⟨i.val - (off + 2 * M), by omega⟩
    else if h6 : i.val < off + 2 * M + 2 * M2 then
      q.2.2.2.2.2.1 ⟨i.val - (off + 2 * M + M2), by omega⟩
    else if h7 : i.val < off + 2 * M + 2 * M2 + (G + 1) then
      q.2.2.2.2.2.2.1 ⟨i.val - (off + 2 * M + 2 * M2), by omega⟩
    else q.2.2.2.2.2.2.2 ⟨i.val - (off + 2 * M + 2 * M2 + (G + 1)), by omega⟩
  left_inv r := by
    funext i; dsimp only
    split_ifs <;> congr 1 <;> ext <;> dsimp only <;> omega
  right_inv q := by
    refine Prod.ext (funext fun i => by simp [i.isLt])
      (Prod.ext (funext fun i => by
        have h1 : ¬ R + i.val < R := by omega
        have h2 : R + i.val < R + 4 := by omega
        simp [h1, h2])
      (Prod.ext (funext fun i => by
        have h1 : ¬ R + 4 + i.val < R := by omega
        have h2 : ¬ R + 4 + i.val < R + 4 := by omega
        have h3 : R + 4 + i.val < R + 4 + M := by omega
        simp [h1, h2, h3])
      (Prod.ext (funext fun i => by
        have h1 : ¬ R + 4 + M + i.val < R := by omega
        have h2 : ¬ R + 4 + M + i.val < R + 4 := by omega
        have h3 : ¬ R + 4 + M + i.val < R + 4 + M := by omega
        have h4 : R + 4 + M + i.val < R + 4 + 2 * M := by omega
        simp [h1, h2, h3, h4])
      (Prod.ext (funext fun i => by
        have h1 : ¬ R + 4 + 2 * M + i.val < R := by omega
        have h2 : ¬ R + 4 + 2 * M + i.val < R + 4 := by omega
        have h3 : ¬ R + 4 + 2 * M + i.val < R + 4 + M := by omega
        have h4 : ¬ R + 4 + 2 * M + i.val < R + 4 + 2 * M := by omega
        have h5 : R + 4 + 2 * M + i.val < R + 4 + 2 * M + M * M := by omega
        simp [h1, h2, h3, h4, h5])
      (Prod.ext (funext fun i => by
        have h1 : ¬ R + 4 + 2 * M + M * M + i.val < R := by omega
        have h2 : ¬ R + 4 + 2 * M + M * M + i.val < R + 4 := by omega
        have h3 : ¬ R + 4 + 2 * M + M * M + i.val < R + 4 + M := by omega
        have h4 : ¬ R + 4 + 2 * M + M * M + i.val < R + 4 + 2 * M := by omega
        have h5 : ¬ R + 4 + 2 * M + M * M + i.val < R + 4 + 2 * M + M * M := by omega
        have h6 : R + 4 + 2 * M + M * M + i.val < R + 4 + 2 * M + 2 * (M * M) := by omega
        simp [h1, h2, h3, h4, h5, h6])
      (Prod.ext (funext fun i => by
        have h1 : ¬ R + 4 + 2 * M + 2 * (M * M) + i.val < R := by omega
        have h2 : ¬ R + 4 + 2 * M + 2 * (M * M) + i.val < R + 4 := by omega
        have h3 : ¬ R + 4 + 2 * M + 2 * (M * M) + i.val < R + 4 + M := by omega
        have h4 : ¬ R + 4 + 2 * M + 2 * (M * M) + i.val < R + 4 + 2 * M := by omega
        have h5 : ¬ R + 4 + 2 * M + 2 * (M * M) + i.val < R + 4 + 2 * M + M * M := by omega
        have h6 : ¬ R + 4 + 2 * M + 2 * (M * M) + i.val < R + 4 + 2 * M + 2 * (M * M) := by omega
        have h7 : R + 4 + 2 * M + 2 * (M * M) + i.val < R + 4 + 2 * M + 2 * (M * M) + (G + 1) := by
          omega
        simp [h1, h2, h3, h4, h5, h6, h7])
      (funext fun i => by
        have h1 : ¬ R + 4 + 2 * M + 2 * (M * M) + (G + 1) + i.val < R := by omega
        have h2 : ¬ R + 4 + 2 * M + 2 * (M * M) + (G + 1) + i.val < R + 4 := by omega
        have h3 : ¬ R + 4 + 2 * M + 2 * (M * M) + (G + 1) + i.val < R + 4 + M := by omega
        have h4 : ¬ R + 4 + 2 * M + 2 * (M * M) + (G + 1) + i.val < R + 4 + 2 * M := by omega
        have h5 : ¬ R + 4 + 2 * M + 2 * (M * M) + (G + 1) + i.val < R + 4 + 2 * M + M * M := by
          omega
        have h6 : ¬ R + 4 + 2 * M + 2 * (M * M) + (G + 1) + i.val < R + 4 + 2 * M + 2 * (M * M) :=
          by omega
        have h7 : ¬ R + 4 + 2 * M + 2 * (M * M) + (G + 1) + i.val <
            R + 4 + 2 * M + 2 * (M * M) + (G + 1) := by omega
        simp [h1, h2, h3, h4, h5, h6, h7])))))))

private theorem slice_ofFn_eq {N : ℕ} (r : Fin N → Bool) (off len : ℕ) (h : off + len ≤ N) :
    ((List.ofFn r).drop off).take len = List.ofFn fun i : Fin len => r ⟨off + i.val, by omega⟩ := by
  refine List.ext_getElem (by simp; omega) fun j hj _ => by
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

private def selOfNat (n : ℕ) : Fin 4 → Bool :=
  fun i => match i with
    | ⟨0, _⟩ => decide ((n / 8) % 2 = 1)
    | ⟨1, _⟩ => decide ((n / 4) % 2 = 1)
    | ⟨2, _⟩ => decide ((n / 2) % 2 = 1)
    | ⟨3, _⟩ => decide (n % 2 = 1)

private theorem innerBranchIdx_selOfNat {n : ℕ} (hn : n < 16) :
    innerBranchIdx (selOfNat n 0) (selOfNat n 1) (selOfNat n 2) (selOfNat n 3) = n := by
  interval_cases n <;> decide

/-! ### Part 2: Per-Coin Evaluation, Branch Extraction, Completeness, and Soundness -/

/-- Decoded tables extracted from a bit oracle `pf : ℕ → Bool` on instance width `(R, W, M)`. -/
private def fTable {R M : ℕ} (pf : ℕ → Bool) (ρ : Fin R → Bool) : (Fin M → Bool) → Bool :=
  fun v => pf (encBitAddr 1 0 (List.ofFn ρ) (List.ofFn v))

private def gTable {R M : ℕ} (pf : ℕ → Bool) (ρ : Fin R → Bool) : (Fin M × Fin M → Bool) → Bool :=
  fun v => pf (encBitAddr 2 0 (List.ofFn ρ)
    (List.ofFn (v ∘ (finProdFinEquiv (m := M) (n := M)).symm)))

private def uTable {R M : ℕ} (pf : ℕ → Bool) (ρ : Fin R → Bool)
    (y z : Fin M → Bool) (t : Fin (M * M) → Bool) : Bool :=
  pf (encBitAddr 3 0 (List.ofFn ρ) (List.ofFn y ++ List.ofFn z ++ List.ofFn t))

private def hTable {W : ℕ} (pf : ℕ → Bool) (idx : ℕ) : (Fin W → Bool) → Bool :=
  fun a => pf (encBitAddr 0 idx (List.ofFn a) [])

/-- Evaluate the concrete 16-branch verdict directly on `(innerCoinsEquiv R M G W).symm (ρ, sel,
y, z, t, t', k, α)` in terms of `fTable`, `gTable`, `uTable`, and `hTable`. -/
private theorem innerAccept_on_tuple {R W G M : ℕ}
    (queriesOut : List Bool → List ℕ)
    (circuits : List Bool → Circuit signature (7 * W) 1)
    (hsize : ∀ ρ : Fin R → Bool, (circuits (List.ofFn ρ)).size ≤ G)
    (pf : ℕ → Bool)
    (ρ : Fin R → Bool) (sel : Fin 4 → Bool)
    (y z : Fin M → Bool) (t t' : Fin (M * M) → Bool)
    (k : Fin (G + 1) → Bool) (α : Fin W → Bool) :
    let cfg : HadamardCfg := ⟨R, W, G, M, queriesOut, fun ρ => (circuits ρ).code⟩
    let r := (innerCoinsEquiv R M G W).symm (ρ, sel, (y, z, t, t', k, α))
    let b := innerBranchIdx (sel 0) (sel 1) (sel 2) (sel 3)
    let c := circuits (List.ofFn ρ)
    let A := circEqCoeff (7 * W) G M c.code.1 (c.outputs 0).toNat
    let rhs := circEqRhs G c.code.1
    innerVerdictCfg cfg (List.ofFn r) ((innerQueriesCfg cfg (List.ofFn r)).map pf) =
      if b == 1 then (gTable pf ρ (t ∘ finProdFinEquiv) ^^ gTable pf ρ (t' ∘ finProdFinEquiv)) ==
        gTable pf ρ ((t + t') ∘ finProdFinEquiv)
      else if b == 2 then
        Cslib.BitString.selfCorrect (gTable pf ρ) (fun p => hadamardCode k fun e => A e p)
          (t ∘ finProdFinEquiv) == hadamardCode k rhs
      else if b == 3 then (fTable pf ρ y && fTable pf ρ z) == uTable pf ρ y z t
      else if b == 4 then
        Cslib.BitString.selfCorrect (gTable pf ρ) (tensor y z) (t ∘ finProdFinEquiv) ==
          uTable pf ρ y z t
      else if decide (5 ≤ b) && decide (b < 12) then
        hTable pf ((queriesOut (List.ofFn ρ)).getD (b - 5) 0) α ==
          Cslib.BitString.selfCorrect (fTable pf ρ) (embedSliceFn (b - 5) α) y
      else (fTable pf ρ y ^^ fTable pf ρ z) == fTable pf ρ (y + z) := by
  intro cfg r b c A rhs
  have hq : innerCoinsEquiv R M G W r = (ρ, sel, (y, z, t, t', k, α)) :=
    (innerCoinsEquiv R M G W).apply_symm_apply _
  have hρ_eq : (List.ofFn r).take R = List.ofFn ρ := by
    have h1 := slice_ofFn_eq r 0 R (by omega)
    have h2 : (fun i : Fin R => r ⟨i.val, by omega⟩) = ρ := by
      simpa [innerCoinsEquiv] using congrArg Prod.fst hq
    simpa [h2] using h1
  have hs_eq (j : Fin 4) : (List.ofFn r).getD (R + j.val) false = sel j := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    exact congrFun (congrArg (fun p => p.2.1) hq) j
  have hs0 : (List.ofFn r).getD R false = sel 0 := by simpa using hs_eq 0
  have hs1 : (List.ofFn r).getD (R + 1) false = sel 1 := hs_eq 1
  have hs2 : (List.ofFn r).getD (R + 2) false = sel 2 := hs_eq 2
  have hs3 : (List.ofFn r).getD (R + 3) false = sel 3 := hs_eq 3
  have hdrop : ∀ off len (h : R + 4 + off + len ≤ R + 4 + (2 * M + 2 * (M * M) + (G + 1) + W)),
      (((List.ofFn r).drop (R + 4)).drop off).take len =
        List.ofFn fun i : Fin len => r ⟨R + 4 + off + i.val, by omega⟩ := fun off len h => by
    rw [List.drop_drop]; exact slice_ofFn_eq r (R + 4 + off) len h
  have hy_eq : ((List.ofFn r).drop (R + 4)).take M = List.ofFn y := by
    have h1 := hdrop 0 M (by omega)
    have h2 : (fun i : Fin M => r ⟨R + 4 + i.val, by omega⟩) = y := by
      simpa [innerCoinsEquiv] using congrArg (fun p => p.2.2.1) hq
    simpa [h2] using h1
  have hz_eq : (((List.ofFn r).drop (R + 4)).drop M).take M = List.ofFn z := by
    rw [hdrop M M (by omega)]
    congr 1; exact congrArg (fun p => p.2.2.2.1) hq
  have ht_eq : (((List.ofFn r).drop (R + 4)).drop (2 * M)).take (M * M) = List.ofFn t := by
    rw [hdrop (2 * M) (M * M) (by omega)]
    congr 1; exact congrArg (fun p => p.2.2.2.2.1) hq
  have ht'_eq : (((List.ofFn r).drop (R + 4)).drop (2 * M + M * M)).take (M * M) =
    List.ofFn t' := by
    rw [hdrop (2 * M + M * M) (M * M) (by omega)]
    have h2 : (fun i : Fin (M * M) => r ⟨R + 4 + (2 * M + M * M) + i.val, by omega⟩) =
        (innerCoinsEquiv R M G W r).2.2.2.2.2.1 := by
      funext i; dsimp only [innerCoinsEquiv]; congr 1; ext; dsimp only; omega
    rw [h2, hq]
  have hk_eq : (((List.ofFn r).drop (R + 4)).drop (2 * M + 2 * (M * M))).take (G + 1) =
      List.ofFn k := by
    rw [hdrop (2 * M + 2 * (M * M)) (G + 1) (by omega)]
    have h2 : (fun i : Fin (G + 1) => r ⟨R + 4 + (2 * M + 2 * (M * M)) + i.val, by omega⟩) =
        (innerCoinsEquiv R M G W r).2.2.2.2.2.2.1 := by
      funext i; dsimp only [innerCoinsEquiv]; congr 1; ext; dsimp only; omega
    rw [h2, hq]
  have hα_eq : (((List.ofFn r).drop (R + 4)).drop (2 * M + 2 * (M * M) + (G + 1))).take W =
      List.ofFn α := by
    rw [hdrop (2 * M + 2 * (M * M) + (G + 1)) W (by omega)]
    have h2 : (fun i : Fin W => r ⟨R + 4 + (2 * M + 2 * (M * M) + (G + 1)) + i.val, by omega⟩) =
        (innerCoinsEquiv R M G W r).2.2.2.2.2.2.2 := by
      funext i; dsimp only [innerCoinsEquiv]; congr 1; ext; dsimp only; omega
    rw [h2, hq]
  have hcomp_symm (v : Fin (M * M) → Bool) :
      (v ∘ finProdFinEquiv) ∘ (finProdFinEquiv (m := M) (n := M)).symm = v := by
    funext i; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  have houtW_eq : c.code.2.getD 0 0 = (c.outputs 0).toNat := by
    have hc2 : c.code.2 = List.ofFn fun j : Fin 1 => (c.outputs j).toNat := rfl
    rw [hc2, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  have hcsize : c.code.1.length ≤ G := by rw [c.length_code_fst]; exact hsize ρ
  unfold innerVerdictCfg innerQueriesCfg
  dsimp only [cfg]
  simp only [hρ_eq, hs0, hs1, hs2, hs3, hy_eq, hz_eq, ht_eq, ht'_eq, hk_eq, hα_eq]
  change (if b == 1 then _ else if b == 2 then _ else if b == 3 then _ else if b == 4 then _
    else if decide (5 ≤ b) && decide (b < 12) then _ else _) = _
  split_ifs with h1 h2 h3 h4 h5
  · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      zipWith_xor_ofFn, gTable, hcomp_symm]
  · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      houtW_eq, combCoeffVec_ofFn hcsize, zipWith_xor_ofFn, combRhsBit_eq_hadamardCode hcsize,
      Cslib.BitString.selfCorrect, gTable, hcomp_symm, A, rhs, c]
    have hfun : (fun idx : Fin (M * M) =>
        hadamardCode k (fun e => circEqCoeff (7 * W) G M (circuits (List.ofFn ρ)).code.1
          ((circuits (List.ofFn ρ)).outputs 0).toNat e
          ((finProdFinEquiv (m := M) (n := M)).symm idx))) + t =
        ((fun p => hadamardCode k fun e => circEqCoeff (7 * W) G M (circuits (List.ofFn ρ)).code.1
          ((circuits (List.ofFn ρ)).outputs 0).toNat e p) + (t ∘ finProdFinEquiv)) ∘
          (finProdFinEquiv (m := M) (n := M)).symm := by
      funext i
      simp only [Pi.add_apply, Function.comp_apply, finProdFinEquiv.apply_symm_apply]
    rw [hfun, Bool.xor_comm]
  · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, fTable,
    uTable]
  · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      tensorBits_ofFn, zipWith_xor_ofFn, Cslib.BitString.selfCorrect, gTable, uTable, hcomp_symm]
    have hfun : (fun idx : Fin (M * M) =>
        tensor y z ((finProdFinEquiv (m := M) (n := M)).symm idx)) + t =
        (tensor y z + (t ∘ finProdFinEquiv)) ∘ (finProdFinEquiv (m := M) (n := M)).symm := by
      funext i
      simp only [Pi.add_apply, Function.comp_apply, finProdFinEquiv.apply_symm_apply]
    rw [hfun, Bool.xor_comm]
  · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      embedSliceBits_ofFn, zipWith_xor_ofFn, Cslib.BitString.selfCorrect, hTable, fTable]
    rw [Bool.xor_comm]
  · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      zipWith_xor_ofFn, fTable]

/-- Pure algebraic per-`ρ` soundness deduction: if all 16 inner branches pass with probability at
least `1 - 1 / 80` on tables `(fρ, gρ, uρ, Hq)`, then the globally decoded outer proof `pfOut` is
accepted by `verdictOutρ`. -/
private theorem inner_good_rho_accepts {W G M : ℕ} (hM : 7 * W + G = M)
    (queriesOutρ : List ℕ) (hlenQ : queriesOutρ.length = 7)
    (verdictOutρ : List (List Bool) → Bool)
    (c : Circuit signature (7 * W) 1) (hcsize : c.size ≤ G)
    (hsem : ∀ xIn : Fin (7 * W) → Bool,
      c.eval interpretation xIn 0 =
        verdictOutρ (List.ofFn fun j : Fin 7 =>
          List.ofFn fun i : Fin W => xIn ⟨j.val * W + i.val, by
            have := j.isLt; have := i.isLt; nlinarith⟩))
    (fρ : (Fin M → Bool) → Bool)
    (gρ : (Fin M × Fin M → Bool) → Bool)
    (uρ : (Fin M → Bool) → (Fin M → Bool) → (Fin (M * M) → Bool) → Bool)
    (Hq : ℕ → (Fin W → Bool) → Bool)
    (pfOut : ℕ → List Bool)
    (hpfOut_decode : ∀ (idx : ℕ) (s : Fin W → Bool),
      (hammingDist (Hq idx) (hadamardCode s) : ℝ) / 2 ^ W < 1 / 4 →
      pfOut idx = List.ofFn s)
    (h0 : 1 - 1 / 80 ≤ blrAcceptance fρ)
    (h1 : 1 - 1 / 80 ≤ blrAcceptance gρ)
    (h2 : 1 - 1 / 80 ≤ equationTestAcceptance gρ
      (circEqCoeff (7 * W) G M c.code.1 (c.outputs 0).toNat)
      (circEqRhs G c.code.1))
    (h3 : 1 - 1 / 80 ≤ 𝔼 y, 𝔼 z, 𝔼 t : Fin (M * M) → Bool,
      if (fρ y && fρ z) = uρ y z t then (1 : ℝ) else 0)
    (h4 : 1 - 1 / 80 ≤ 𝔼 y, 𝔼 z, 𝔼 t : Fin (M * M) → Bool,
      if Cslib.BitString.selfCorrect gρ (tensor y z) (t ∘ finProdFinEquiv) = uρ y z t then
        (1 : ℝ)
      else 0)
    (hcons : ∀ j : Fin 7, 1 - 1 / 80 ≤ 𝔼 α : Fin W → Bool, 𝔼 y : Fin M → Bool,
      if Hq (queriesOutρ.getD j.val 0) α = Cslib.BitString.selfCorrect fρ (embedSliceFn j.val α) y
      then (1 : ℝ) else 0) :
    verdictOutρ (queriesOutρ.map pfOut) = true := by
  obtain ⟨xρ, hxρ⟩ := exists_hammingDist_hadamardCode_le_of_le_blrAcceptance h0
  obtain ⟨wρ, hwρ⟩ := exists_hammingDist_hadamardCode_le_of_le_blrAcceptance h1
  let eM2 : (Fin (M * M) → Bool) ≃ (Fin M × Fin M → Bool) :=
    Equiv.arrowCongr (finProdFinEquiv (m := M) (n := M)).symm (Equiv.refl Bool)
  have hten3 : 1 - 2 / 80 ≤ tensorTest3Acceptance fρ gρ := by
    have hrew : tensorTest3Acceptance fρ gρ =
        𝔼 y, 𝔼 z, 𝔼 t : Fin (M * M) → Bool,
          if Cslib.BitString.selfCorrect gρ (tensor y z) (t ∘ finProdFinEquiv) = (fρ y && fρ z)
          then (1 : ℝ) else 0 := by
      rw [tensorTest3Acceptance_eq]
      refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun z _ => ?_
      exact (Fintype.expect_equiv eM2 _ _ fun _ => rfl).symm
    have hcomb :
        (𝔼 y, 𝔼 z, 𝔼 t : Fin (M * M) → Bool,
          if (fρ y && fρ z) = uρ y z t then (1 : ℝ) else 0) +
        (𝔼 y, 𝔼 z, 𝔼 t : Fin (M * M) → Bool,
          if Cslib.BitString.selfCorrect gρ (tensor y z) (t ∘ finProdFinEquiv) =
            uρ y z t then (1 : ℝ) else 0) - 1 =
        𝔼 y, 𝔼 z, 𝔼 t : Fin (M * M) → Bool,
          ((if (fρ y && fρ z) = uρ y z t then (1 : ℝ) else 0) +
           (if Cslib.BitString.selfCorrect gρ (tensor y z) (t ∘ finProdFinEquiv) = uρ y z t
            then (1 : ℝ) else 0) - 1) := by
      simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const]
    have hle : (𝔼 y, 𝔼 z, 𝔼 t : Fin (M * M) → Bool,
          ((if (fρ y && fρ z) = uρ y z t then (1 : ℝ) else 0) +
           (if Cslib.BitString.selfCorrect gρ (tensor y z) (t ∘ finProdFinEquiv) = uρ y z t
            then (1 : ℝ) else 0) - 1)) ≤ tensorTest3Acceptance fρ gρ := by
      rw [hrew]
      refine Finset.expect_le_expect fun y _ => Finset.expect_le_expect fun z _ =>
        Finset.expect_le_expect fun t _ => ?_
      split_ifs <;> first | (exfalso; grind) | norm_num
    linarith
  have hw_eq : wρ = tensor xρ xρ := eq_tensor_of_lt_tensorTest3Acceptance hxρ hwρ (by linarith)
  subst hw_eq
  have hcirc_eqs : ∀ e : Fin (G + 1),
      hadamardCode (tensor xρ xρ) (circEqCoeff (7 * W) G M c.code.1 (c.outputs 0).toNat e) =
        circEqRhs G c.code.1 e :=
    hadamardCode_eq_of_lt_equationTestAcceptance hwρ (by linarith)
  have hcirc_acc := circuit_eval_eq_true_of_forall_circEq c hcsize hM hcirc_eqs
  rw [hsem] at hcirc_acc
  have hslice_eq (j : Fin 7) :
      pfOut (queriesOutρ.getD j.val 0) =
        List.ofFn fun i : Fin W => xρ ⟨j.val * W + i.val, by
          have := j.isLt; have := i.isLt; nlinarith⟩ := by
    have hjM : (j.val + 1) * W ≤ M := by have := j.isLt; nlinarith
    have hdist := hammingDist_le_of_consistency (by simpa using hxρ)
      (hadamardCode_embedSliceFn hjM xρ) (hcons j)
    exact hpfOut_decode (queriesOutρ.getD j.val 0) _ (by linarith)
  have hmap_eq : queriesOutρ.map pfOut =
      List.ofFn fun j : Fin 7 =>
        List.ofFn fun i : Fin W => xρ ⟨j.val * W + i.val, by
          have := j.isLt; have := i.isLt; nlinarith⟩ := by
    refine List.ext_getElem (by simp [hlenQ]) fun j hj _ => ?_
    have hj7 : j < 7 := by simpa [hlenQ] using hj
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← List.getD_eq_getElem _ 0 (by rw [hlenQ]; exact hj7)]
    exact hslice_eq ⟨j, hj7⟩
  rw [hmap_eq]
  exact hcirc_acc

/-- Extract the per-branch expectation identities for a single outer coin string `ρ` from a lower
bound `1 - 1 / 80` on every branch `0 ≤ n < 16`. -/
private theorem inner_good_rho_of_branch_ge {R W G M : ℕ} (hM : 7 * W + G = M)
    (queriesOut : List Bool → List ℕ)
    (verdictOut : List Bool → List (List Bool) → Bool)
    (circuits : List Bool → Circuit signature (7 * W) 1)
    (hsize : ∀ ρ : Fin R → Bool, (circuits (List.ofFn ρ)).size ≤ G)
    (hlenQ : ∀ ρ : List Bool, (queriesOut ρ).length = 7)
    (hsem : ∀ (ρ : Fin R → Bool) (xIn : Fin (7 * W) → Bool),
      (circuits (List.ofFn ρ)).eval interpretation xIn 0 =
        verdictOut (List.ofFn ρ) (List.ofFn fun j : Fin 7 =>
          List.ofFn fun i : Fin W => xIn ⟨j.val * W + i.val, by
            have := j.isLt; have := i.isLt; nlinarith⟩))
    (pf : ℕ → Bool) (pfOut : ℕ → List Bool)
    (hpfOut_decode : ∀ (idx : ℕ) (s : Fin W → Bool),
      (hammingDist (hTable pf idx) (hadamardCode s) : ℝ) / 2 ^ W < 1 / 4 →
      pfOut idx = List.ofFn s)
    (ρ : Fin R → Bool)
    (hbranch : ∀ n : ℕ, n < 16 →
      let cfg : HadamardCfg := ⟨R, W, G, M, queriesOut, fun ρ => (circuits ρ).code⟩
      1 - 1 / 80 ≤ 𝔼 m : InnerMasks M G W,
        if innerVerdictCfg cfg (List.ofFn ((innerCoinsEquiv R M G W).symm (ρ, selOfNat n, m)))
            ((innerQueriesCfg cfg
              (List.ofFn ((innerCoinsEquiv R M G W).symm (ρ, selOfNat n, m)))).map pf) = true
        then (1 : ℝ) else 0) :
    verdictOut (List.ofFn ρ) ((queriesOut (List.ofFn ρ)).map pfOut) = true := by
  let eM2 : (Fin (M * M) → Bool) ≃ (Fin M × Fin M → Bool) :=
    Equiv.arrowCongr (finProdFinEquiv (m := M) (n := M)).symm (Equiv.refl Bool)
  have hP_eval (n : ℕ) (hn : n < 16) :
      1 - 1 / 80 ≤
        𝔼 y : Fin M → Bool, 𝔼 z : Fin M → Bool, 𝔼 t : Fin (M * M) → Bool,
          𝔼 t' : Fin (M * M) → Bool, 𝔼 k : Fin (G + 1) → Bool, 𝔼 α : Fin W → Bool,
          let c := circuits (List.ofFn ρ)
          let A := circEqCoeff (7 * W) G M c.code.1 (c.outputs 0).toNat
          let rhs := circEqRhs G c.code.1
          if (if n == 1 then
                (gTable pf ρ (t ∘ finProdFinEquiv) ^^ gTable pf ρ (t' ∘ finProdFinEquiv)) ==
                  gTable pf ρ ((t + t') ∘ finProdFinEquiv)
              else if n == 2 then
                Cslib.BitString.selfCorrect (gTable pf ρ) (fun p => hadamardCode k fun e => A e p)
                  (t ∘ finProdFinEquiv) == hadamardCode k rhs
              else if n == 3 then (fTable pf ρ y && fTable pf ρ z) == uTable pf ρ y z t
              else if n == 4 then
                Cslib.BitString.selfCorrect (gTable pf ρ) (tensor y z)
                  (t ∘ finProdFinEquiv) == uTable pf ρ y z t
              else if decide (5 ≤ n) && decide (n < 12) then
                hTable pf ((queriesOut (List.ofFn ρ)).getD (n - 5) 0) α ==
                  Cslib.BitString.selfCorrect (fTable pf ρ) (embedSliceFn (n - 5) α) y
              else (fTable pf ρ y ^^ fTable pf ρ z) == fTable pf ρ (y + z)) = true
          then (1 : ℝ) else 0 := by
    have hb := hbranch n hn
    simp only [Fintype.expect_prod_type] at hb
    refine hb.trans_eq ?_
    refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun z _ =>
      Finset.expect_congr rfl fun t _ => Finset.expect_congr rfl fun t' _ =>
      Finset.expect_congr rfl fun k _ => Finset.expect_congr rfl fun α _ => ?_
    have hev := innerAccept_on_tuple queriesOut circuits hsize pf ρ (selOfNat n) y z t t' k α
    rw [innerBranchIdx_selOfNat hn] at hev
    rw [hev]
  refine inner_good_rho_accepts hM (queriesOut (List.ofFn ρ)) (hlenQ _)
    (verdictOut (List.ofFn ρ)) (circuits (List.ofFn ρ)) (hsize ρ) (hsem ρ)
    (fTable pf ρ) (gTable pf ρ) (uTable pf ρ) (hTable pf) pfOut hpfOut_decode ?_ ?_ ?_ ?_ ?_ ?_
  · have h0 := hP_eval 0 (by omega)
    have h01 : ((0 : ℕ) == 1) = false := rfl
    have h02 : ((0 : ℕ) == 2) = false := rfl
    have h03 : ((0 : ℕ) == 3) = false := rfl
    have h04 : ((0 : ℕ) == 4) = false := rfl
    have h05 : (decide (5 ≤ 0) && decide (0 < 12)) = false := rfl
    simp only [h01, h02, h03, h04, h05, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
      Fintype.expect_const] at h0
    exact h0
  · have h1 := hP_eval 1 (by omega)
    have h11 : ((1 : ℕ) == 1) = true := rfl
    simp only [h11, ↓reduceIte, beq_iff_eq, Fintype.expect_const] at h1
    refine h1.trans_eq ?_
    unfold blrAcceptance
    refine Fintype.expect_equiv eM2 _ _ fun t => ?_
    exact Fintype.expect_equiv eM2 _ _ fun t' => rfl
  · have h2 := hP_eval 2 (by omega)
    have h21 : ((2 : ℕ) == 1) = false := rfl
    have h22 : ((2 : ℕ) == 2) = true := rfl
    simp only [h21, h22, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Fintype.expect_const] at h2
    refine h2.trans_eq ?_
    unfold equationTestAcceptance
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun k _ => ?_
    exact Fintype.expect_equiv eM2 _ _ fun _ => rfl
  · have h3 := hP_eval 3 (by omega)
    have h31 : ((3 : ℕ) == 1) = false := rfl
    have h32 : ((3 : ℕ) == 2) = false := rfl
    have h33 : ((3 : ℕ) == 3) = true := rfl
    simp only [h31, h32, h33, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
      Fintype.expect_const] at h3
    exact h3
  · have h4 := hP_eval 4 (by omega)
    have h41 : ((4 : ℕ) == 1) = false := rfl
    have h42 : ((4 : ℕ) == 2) = false := rfl
    have h43 : ((4 : ℕ) == 3) = false := rfl
    have h44 : ((4 : ℕ) == 4) = true := rfl
    simp only [h41, h42, h43, h44, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
      Fintype.expect_const] at h4
    exact h4
  · intro j
    have hbj := hP_eval (5 + j.val) (by omega)
    have hne1 : (5 + j.val == 1) = false := by simp; omega
    have hne2 : (5 + j.val == 2) = false := by simp; omega
    have hne3 : (5 + j.val == 3) = false := by simp; omega
    have hne4 : (5 + j.val == 4) = false := by simp; omega
    have hge5 : (decide (5 ≤ 5 + j.val) && decide (5 + j.val < 12)) = true := by simp; omega
    have hsub5 : 5 + j.val - 5 = j.val := by omega
    simp only [hne1, hne2, hne3, hne4, hge5, hsub5, Bool.false_eq_true, ↓reduceIte, beq_iff_eq,
      Fintype.expect_const] at hbj
    rw [Finset.expect_comm] at hbj
    exact hbj

/-- Soundness of the 16-branch 3-query Hadamard inner verifier on a single instance `a ∉ A`. -/
private theorem inner_sound_of_outer_sound {R W G M R_in : ℕ} (hM : 7 * W + G = M)
    (hR_in : R_in = R + 4 + (2 * M + 2 * (M * M) + (G + 1) + W))
    (queriesOut : List Bool → List ℕ)
    (verdictOut : List Bool → List (List Bool) → Bool)
    (circuits : List Bool → Circuit signature (7 * W) 1)
    (hsize : ∀ ρ : Fin R → Bool, (circuits (List.ofFn ρ)).size ≤ G)
    (hlenQ : ∀ ρ : List Bool, (queriesOut ρ).length = 7)
    (hsem : ∀ (ρ : Fin R → Bool) (xIn : Fin (7 * W) → Bool),
      (circuits (List.ofFn ρ)).eval interpretation xIn 0 =
        verdictOut (List.ofFn ρ) (List.ofFn fun j : Fin 7 =>
          List.ofFn fun i : Fin W => xIn ⟨j.val * W + i.val, by
            have := j.isLt; have := i.isLt; nlinarith⟩))
    (hsound_out : ∀ pfOut : ℕ → List Bool, (∀ i, (pfOut i).length = W) →
      (((Finset.univ : Finset (Fin R → Bool)).filter fun ρ =>
        verdictOut (List.ofFn ρ) ((queriesOut (List.ofFn ρ)).map pfOut) = true).card : ℝ) /
        (2 : ℝ) ^ R ≤ 799 / 800)
    (pf : ℕ → Bool) :
    let cfg : HadamardCfg := ⟨R, W, G, M, queriesOut, fun ρ => (circuits ρ).code⟩
    (((Finset.univ : Finset (Fin R_in → Bool)).filter fun r =>
        innerVerdictCfg cfg (List.ofFn r) ((innerQueriesCfg cfg (List.ofFn r)).map pf) =
          true).card :
        ℝ) / (2 : ℝ) ^ R_in ≤ 1 - 1 / 1280000 := by
  classical
  subst hR_in
  intro cfg
  set R_in := R + 4 + (2 * M + 2 * (M * M) + (G + 1) + W)
  by_contra hgt
  push Not at hgt
  let P_branch (ρ : Fin R → Bool) (sel : Fin 4 → Bool) : ℝ :=
    𝔼 m : InnerMasks M G W,
      if innerVerdictCfg cfg (List.ofFn ((innerCoinsEquiv R M G W).symm (ρ, sel, m)))
          ((innerQueriesCfg cfg (List.ofFn ((innerCoinsEquiv R M G W).symm (ρ, sel, m)))).map pf) =
            true
      then (1 : ℝ) else 0
  let P_ρ (ρ : Fin R → Bool) : ℝ := 𝔼 sel : Fin 4 → Bool, P_branch ρ sel
  have hacc_eq :
      (((Finset.univ : Finset (Fin R_in → Bool)).filter fun r =>
        innerVerdictCfg cfg (List.ofFn r) ((innerQueriesCfg cfg (List.ofFn r)).map pf) =
          true).card :
        ℝ) / (2 : ℝ) ^ R_in = 𝔼 ρ : Fin R → Bool, P_ρ ρ := by
    have h1 : (((Finset.univ : Finset (Fin R_in → Bool)).filter fun r =>
          innerVerdictCfg cfg (List.ofFn r) ((innerQueriesCfg cfg (List.ofFn r)).map pf) =
            true).card :
          ℝ) / (2 : ℝ) ^ R_in =
        𝔼 r : Fin R_in → Bool,
          if innerVerdictCfg cfg (List.ofFn r) ((innerQueriesCfg cfg (List.ofFn r)).map pf) = true
          then (1 : ℝ) else 0 := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [h1]
    have h2 := Fintype.expect_equiv (innerCoinsEquiv R M G W).symm
      (fun q => if innerVerdictCfg cfg (List.ofFn ((innerCoinsEquiv R M G W).symm q))
          ((innerQueriesCfg cfg (List.ofFn ((innerCoinsEquiv R M G W).symm q))).map pf) = true
        then (1 : ℝ) else 0)
      (fun r => if innerVerdictCfg cfg (List.ofFn r)
          ((innerQueriesCfg cfg (List.ofFn r)).map pf) = true
        then (1 : ℝ) else 0)
      (fun _ => rfl)
    rw [← h2]
    simp only [P_ρ, P_branch, Fintype.expect_prod_type]
  rw [hacc_eq] at hgt
  have hP_le1 (ρ : Fin R → Bool) (sel : Fin 4 → Bool) : P_branch ρ sel ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun _ _ => by split_ifs <;> norm_num
  have hPρ_le1 (ρ : Fin R → Bool) : P_ρ ρ ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun sel _ => hP_le1 ρ sel
  let Good : Finset (Fin R → Bool) := Finset.univ.filter fun ρ => 1 - 1 / 1280 ≤ P_ρ ρ
  have hGood_dense : (999 / 1000 : ℝ) < (Good.card : ℝ) / (2 : ℝ) ^ R := by
    have hfail : 𝔼 ρ : Fin R → Bool, (1 - P_ρ ρ) < 1 / 1280000 := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]; linarith
    have hmarkov : (1 / 1280 : ℝ) * (𝔼 ρ : Fin R → Bool, if ρ ∉ Good then (1 : ℝ) else 0) ≤
        𝔼 ρ : Fin R → Bool, (1 - P_ρ ρ) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun ρ _ => ?_
      by_cases hρ : ρ ∈ Good
      · simp only [hρ, not_true_eq_false, ↓reduceIte, mul_zero]
        linarith [hPρ_le1 ρ]
      · simp only [hρ, not_false_eq_true, ↓reduceIte, mul_one]
        have hnot : ¬ (1 - 1 / 1280 ≤ P_ρ ρ) := fun h =>
          hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
    have hbad_eq : (𝔼 ρ : Fin R → Bool, if ρ ∉ Good then (1 : ℝ) else 0) =
        1 - (Good.card : ℝ) / (2 : ℝ) ^ R := by
      have hsub (ρ : Fin R → Bool) : (if ρ ∉ Good then (1 : ℝ) else 0) =
          1 - if ρ ∈ Good then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      simp_rw [hsub]
      rw [Finset.expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
        Finset.sum_boole, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      have hfg : Finset.univ.filter (fun ρ => ρ ∈ Good) = Good := by ext ρ; simp
      rw [hfg]
    rw [hbad_eq] at hmarkov
    linarith
  have hbranch_ge {ρ : Fin R → Bool} (hρ : ρ ∈ Good) (n : ℕ) :
      1 - 1 / 80 ≤ P_branch ρ (selOfNat n) := by
    have hρ' : 1 - 1 / 1280 ≤ P_ρ ρ := (Finset.mem_filter.mp hρ).2
    have h16 : (1 - P_branch ρ (selOfNat n)) / 16 ≤ 1 - P_ρ ρ := by
      rw [show (1 : ℝ) - P_ρ ρ = 𝔼 sel : Fin 4 → Bool, (1 - P_branch ρ sel) by
        rw [Finset.expect_sub_distrib, Fintype.expect_const]]
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hcard16 : ((2 ^ 4 : ℕ) : ℝ) = 16 := by norm_num
      rw [hcard16]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact Finset.single_le_sum (f := fun sel => 1 - P_branch ρ sel)
        (fun sel _ => by linarith [hP_le1 ρ sel]) (Finset.mem_univ (selOfNat n))
    linarith
  let pfOut (idx : ℕ) : List Bool :=
    if h : ∃ s : Fin W → Bool,
        (hammingDist (hTable pf idx) (hadamardCode s) : ℝ) / 2 ^ W < 1 / 4 then
      List.ofFn h.choose
    else List.replicate W false
  have hpfOut_len (idx : ℕ) : (pfOut idx).length = W := by
    dsimp only [pfOut]; split_ifs <;> simp
  have hpfOut_decode (idx : ℕ) (s : Fin W → Bool)
      (hs : (hammingDist (hTable pf idx) (hadamardCode s) : ℝ) / 2 ^ W < 1 / 4) :
      pfOut idx = List.ofFn s := by
    have hex : ∃ s' : Fin W → Bool,
        (hammingDist (hTable pf idx) (hadamardCode s') : ℝ) / 2 ^ W < 1 / 4 := ⟨s, hs⟩
    dsimp only [pfOut]; simp only [hex, ↓reduceDIte]
    have huniq : hex.choose = s := by
      refine eq_of_hammingDist_hadamardCode_le (δ := max
        ((hammingDist (hTable pf idx) (hadamardCode hex.choose) : ℝ) / 2 ^ Fintype.card (Fin W))
        ((hammingDist (hTable pf idx) (hadamardCode s) : ℝ) / 2 ^ Fintype.card (Fin W))) ?_
        (le_max_left _ _) (le_max_right _ _)
      rw [Fintype.card_fin]
      exact max_lt hex.choose_spec hs
    rw [huniq]
  have hGood_accept : ∀ ρ ∈ Good,
      verdictOut (List.ofFn ρ) ((queriesOut (List.ofFn ρ)).map pfOut) = true :=
    fun ρ hρ => inner_good_rho_of_branch_ge hM queriesOut verdictOut circuits hsize hlenQ hsem pf
      pfOut hpfOut_decode ρ (fun n _ => hbranch_ge hρ n)
  have hsub : Good ⊆ Finset.univ.filter fun ρ : Fin R → Bool =>
      verdictOut (List.ofFn ρ) ((queriesOut (List.ofFn ρ)).map pfOut) = true :=
    fun ρ hρ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGood_accept ρ hρ⟩
  have hle_out := hsound_out pfOut hpfOut_len
  have hcard_le : (Good.card : ℝ) / (2 : ℝ) ^ R ≤
      ((Finset.univ.filter fun ρ : Fin R → Bool =>
        verdictOut (List.ofFn ρ) ((queriesOut (List.ofFn ρ)).map pfOut) = true).card : ℝ) /
        (2 : ℝ) ^ R :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  linarith

/-- Completeness of the 16-branch 3-query Hadamard inner verifier on a single instance `a ∈ A`. -/
private theorem inner_complete_of_outer_complete {R W G M : ℕ} (hM : 7 * W + G = M)
    (queriesOut : List Bool → List ℕ)
    (verdictOut : List Bool → List (List Bool) → Bool)
    (circuits : List Bool → Circuit signature (7 * W) 1)
    (hsize : ∀ ρ : Fin R → Bool, (circuits (List.ofFn ρ)).size ≤ G)
    (hlenQ : ∀ ρ : List Bool, (queriesOut ρ).length = 7)
    (hsem : ∀ (ρ : Fin R → Bool) (xIn : Fin (7 * W) → Bool),
      (circuits (List.ofFn ρ)).eval interpretation xIn 0 =
        verdictOut (List.ofFn ρ) (List.ofFn fun j : Fin 7 =>
          List.ofFn fun i : Fin W => xIn ⟨j.val * W + i.val, by
            have := j.isLt; have := i.isLt; nlinarith⟩))
    (pfOut : ℕ → List Bool) (hpfLen : ∀ i, (pfOut i).length = W)
    (hpfAcc : ∀ ρ : List Bool, ρ.length = R → verdictOut ρ ((queriesOut ρ).map pfOut) = true) :
    let cfg : HadamardCfg := ⟨R, W, G, M, queriesOut, fun ρ => (circuits ρ).code⟩
    let R_in := R + 4 + (2 * M + 2 * (M * M) + (G + 1) + W)
    ∃ pf : ℕ → Bool, ∀ coins : List Bool, coins.length = R_in →
      innerVerdictCfg cfg coins ((innerQueriesCfg cfg coins).map pf) = true := by
  classical
  intro cfg R_in
  let xTrace (ρ : List Bool) : Fin M → Bool :=
    let xIn : Fin (7 * W) → Bool := fun pos =>
      if W = 0 then false
      else (pfOut ((queriesOut ρ).getD (pos.val / W) 0)).getD (pos.val % W) false
    let tr := evalCode interpretation false (List.ofFn xIn) (circuits ρ).code.1
    fun i => tr.getD i.val false
  let pf : ℕ → Bool := fun addr =>
    if h0 : ∃ (q : ℕ) (α : Fin W → Bool), addr = encBitAddr 0 q (List.ofFn α) [] then
      hadamardCode (fun i : Fin W => (pfOut h0.choose).getD i.val false) h0.choose_spec.choose
    else if h1 : ∃ (ρ : Fin R → Bool) (y : Fin M → Bool),
        addr = encBitAddr 1 0 (List.ofFn ρ) (List.ofFn y) then
      hadamardCode (xTrace (List.ofFn h1.choose)) h1.choose_spec.choose
    else if h2 : ∃ (ρ : Fin R → Bool) (t : Fin (M * M) → Bool),
        addr = encBitAddr 2 0 (List.ofFn ρ) (List.ofFn t) then
      hadamardCode (tensor (xTrace (List.ofFn h2.choose)) (xTrace (List.ofFn h2.choose)))
        (h2.choose_spec.choose ∘ finProdFinEquiv)
    else if h3 : ∃ (ρ : Fin R → Bool) (y z : Fin M → Bool) (t : Fin (M * M) → Bool),
        addr = encBitAddr 3 0 (List.ofFn ρ) (List.ofFn y ++ List.ofFn z ++ List.ofFn t) then
      hadamardCode (xTrace (List.ofFn h3.choose)) h3.choose_spec.choose &&
        hadamardCode (xTrace (List.ofFn h3.choose)) h3.choose_spec.choose_spec.choose
    else false
  have hpf0 (q : ℕ) (α : Fin W → Bool) :
      hTable pf q α = hadamardCode (fun i : Fin W => (pfOut q).getD i.val false) α := by
    have hex : ∃ (q' : ℕ) (α' : Fin W → Bool),
        encBitAddr 0 q (List.ofFn α) [] = encBitAddr 0 q' (List.ofFn α') [] := ⟨q, α, rfl⟩
    dsimp only [hTable, pf]; simp only [hex, ↓reduceDIte]
    obtain ⟨_, hq, hα, _⟩ := encBitAddr_injective hex.choose_spec.choose_spec
    refine congrArg₂ hadamardCode ?_ (List.ofFn_injective hα).symm
    funext i; rw [← hq]
  have hpf1 (ρ : Fin R → Bool) (y : Fin M → Bool) :
      fTable pf ρ y = hadamardCode (xTrace (List.ofFn ρ)) y := by
    have hn0 : ¬ ∃ (q' : ℕ) (α' : Fin W → Bool),
        encBitAddr 1 0 (List.ofFn ρ) (List.ofFn y) = encBitAddr 0 q' (List.ofFn α') [] := by
      rintro ⟨q', α', h⟩; exact absurd (encBitAddr_injective h).1 (by decide)
    have hex : ∃ (ρ' : Fin R → Bool) (y' : Fin M → Bool),
        encBitAddr 1 0 (List.ofFn ρ) (List.ofFn y) =
          encBitAddr 1 0 (List.ofFn ρ') (List.ofFn y') := ⟨ρ, y, rfl⟩
    dsimp only [fTable, pf]; simp only [hn0, hex, ↓reduceDIte]
    obtain ⟨_, _, hρ', hy'⟩ := encBitAddr_injective hex.choose_spec.choose_spec
    exact congrArg₂ hadamardCode (by rw [← List.ofFn_injective hρ']) (List.ofFn_injective hy').symm
  have hpf2 (ρ : Fin R → Bool) (v : Fin M × Fin M → Bool) :
      gTable pf ρ v = hadamardCode (tensor (xTrace (List.ofFn ρ)) (xTrace (List.ofFn ρ))) v := by
    have hn0 : ¬ ∃ (q' : ℕ) (α' : Fin W → Bool),
        encBitAddr 2 0 (List.ofFn ρ)
          (List.ofFn (v ∘ (finProdFinEquiv (m := M) (n := M)).symm)) =
          encBitAddr 0 q' (List.ofFn α') [] := by
      rintro ⟨q', α', h⟩; exact absurd (encBitAddr_injective h).1 (by decide)
    have hn1 : ¬ ∃ (ρ' : Fin R → Bool) (y' : Fin M → Bool),
        encBitAddr 2 0 (List.ofFn ρ)
          (List.ofFn (v ∘ (finProdFinEquiv (m := M) (n := M)).symm)) =
          encBitAddr 1 0 (List.ofFn ρ') (List.ofFn y') := by
      rintro ⟨ρ', y', h⟩; exact absurd (encBitAddr_injective h).1 (by decide)
    have hex : ∃ (ρ' : Fin R → Bool) (t' : Fin (M * M) → Bool),
        encBitAddr 2 0 (List.ofFn ρ)
          (List.ofFn (v ∘ (finProdFinEquiv (m := M) (n := M)).symm)) =
          encBitAddr 2 0 (List.ofFn ρ') (List.ofFn t') :=
      ⟨ρ, v ∘ (finProdFinEquiv (m := M) (n := M)).symm, rfl⟩
    dsimp only [gTable, pf]; simp only [hn0, hn1, hex, ↓reduceDIte]
    obtain ⟨_, _, hρ', ht'⟩ := encBitAddr_injective hex.choose_spec.choose_spec
    refine congrArg₂ hadamardCode (by rw [← List.ofFn_injective hρ']) ?_
    rw [← List.ofFn_injective ht']
    funext p; exact congrArg v (finProdFinEquiv.symm_apply_apply p)
  have hpf3 (ρ : Fin R → Bool) (y z : Fin M → Bool) (t : Fin (M * M) → Bool) :
      uTable pf ρ y z t =
        (hadamardCode (xTrace (List.ofFn ρ)) y && hadamardCode (xTrace (List.ofFn ρ)) z) := by
    have hn0 : ¬ ∃ (q' : ℕ) (α' : Fin W → Bool),
        encBitAddr 3 0 (List.ofFn ρ) (List.ofFn y ++ List.ofFn z ++ List.ofFn t) =
          encBitAddr 0 q' (List.ofFn α') [] := by
      rintro ⟨q', α', h⟩; exact absurd (encBitAddr_injective h).1 (by decide)
    have hn1 : ¬ ∃ (ρ' : Fin R → Bool) (y' : Fin M → Bool),
        encBitAddr 3 0 (List.ofFn ρ) (List.ofFn y ++ List.ofFn z ++ List.ofFn t) =
          encBitAddr 1 0 (List.ofFn ρ') (List.ofFn y') := by
      rintro ⟨ρ', y', h⟩; exact absurd (encBitAddr_injective h).1 (by decide)
    have hn2 : ¬ ∃ (ρ' : Fin R → Bool) (t' : Fin (M * M) → Bool),
        encBitAddr 3 0 (List.ofFn ρ) (List.ofFn y ++ List.ofFn z ++ List.ofFn t) =
          encBitAddr 2 0 (List.ofFn ρ') (List.ofFn t') := by
      rintro ⟨ρ', t', h⟩; exact absurd (encBitAddr_injective h).1 (by decide)
    have hex : ∃ (ρ' : Fin R → Bool) (y' z' : Fin M → Bool) (t' : Fin (M * M) → Bool),
        encBitAddr 3 0 (List.ofFn ρ) (List.ofFn y ++ List.ofFn z ++ List.ofFn t) =
          encBitAddr 3 0 (List.ofFn ρ') (List.ofFn y' ++ List.ofFn z' ++ List.ofFn t') :=
      ⟨ρ, y, z, t, rfl⟩
    dsimp only [uTable, pf]; simp only [hn0, hn1, hn2, hex, ↓reduceDIte]
    obtain ⟨_, _, hρ', hyzt⟩ :=
      encBitAddr_injective hex.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hyz_eq, _⟩ := List.append_inj hyzt (by simp)
    obtain ⟨hy_eq, hz_eq⟩ := List.append_inj hyz_eq (by simp)
    exact congrArg₂ Bool.and
      (congrArg₂ hadamardCode (by rw [← List.ofFn_injective hρ']) (List.ofFn_injective hy_eq).symm)
      (congrArg₂ hadamardCode (by rw [← List.ofFn_injective hρ']) (List.ofFn_injective hz_eq).symm)
  refine ⟨pf, fun coins hcoins => ?_⟩
  let r : Fin R_in → Bool := fun i => coins[i.val]'(hcoins.symm ▸ i.isLt)
  have hcoins_eq : coins = List.ofFn r :=
    List.ext_getElem (by simp [hcoins]) fun j _ _ => by simp [r]
  obtain ⟨ρ, sel, y, z, t, t', k, α, hr_eq⟩ :
      ∃ (ρ : Fin R → Bool) (sel : Fin 4 → Bool) (y z : Fin M → Bool)
        (t t' : Fin (M * M) → Bool) (k : Fin (G + 1) → Bool) (α : Fin W → Bool),
        r = (innerCoinsEquiv R M G W).symm (ρ, sel, (y, z, t, t', k, α)) := by
    let q := innerCoinsEquiv R M G W r
    exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
      q.2.2.2.2.2.2.2, ((innerCoinsEquiv R M G W).symm_apply_apply r).symm⟩
  rw [hcoins_eq, hr_eq]
  rw [innerAccept_on_tuple queriesOut circuits hsize pf ρ sel y z t t' k α]
  have htrace_props :
      let xIn : Fin (7 * W) → Bool := fun pos =>
        if W = 0 then false
        else (pfOut ((queriesOut (List.ofFn ρ)).getD (pos.val / W) 0)).getD (pos.val % W) false
      (∀ i : Fin (7 * W), xTrace (List.ofFn ρ) ⟨i.val, by omega⟩ = xIn i) ∧
      ∀ e : Fin (G + 1),
        hadamardCode (tensor (xTrace (List.ofFn ρ)) (xTrace (List.ofFn ρ)))
          (circEqCoeff (7 * W) G M (circuits (List.ofFn ρ)).code.1
            ((circuits (List.ofFn ρ)).outputs 0).toNat e) =
          circEqRhs G (circuits (List.ofFn ρ)).code.1 e := by
    intro xIn
    have heval_true : (circuits (List.ofFn ρ)).eval interpretation xIn 0 = true := by
      rw [hsem ρ xIn]
      have hmap_eq : (List.ofFn fun j : Fin 7 => List.ofFn fun i : Fin W =>
          xIn ⟨j.val * W + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩) =
          (queriesOut (List.ofFn ρ)).map pfOut := by
        refine List.ext_getElem (by simp [hlenQ]) fun j hj _ => ?_
        have hj7 : j < 7 := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map]
        refine List.ext_getElem (by simp [hpfLen]) fun i hi _ => ?_
        have hiW : i < W := by simpa using hi
        have hWne : W ≠ 0 := by omega
        have hdiv : (j * W + i) / W = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hiW, zero_add]
        have hmod : (j * W + i) % W = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiW]
        simp only [List.getElem_ofFn, xIn, hWne, ↓reduceIte, hdiv, hmod]
        rw [List.getD_eq_getElem _ 0 (by rw [hlenQ]; exact hj7),
          List.getD_eq_getElem _ false (by rw [hpfLen]; exact hiW)]
      rw [hmap_eq]
      exact hpfAcc (List.ofFn ρ) (by simp)
    exact forall_circEq_of_circuit_eval_eq_true (circuits (List.ofFn ρ)) (hsize ρ) hM heval_true
  have hcancel {ι : Type} (a b : ι → Bool) : b + (a + b) = a := by
    funext p; change (b p ^^ (a p ^^ b p)) = a p; cases a p <;> cases b p <;> decide
  split_ifs with h1 h2 h3 h4 h5
  · simp only [hpf2, beq_iff_eq]
    have hadd : (t + t') ∘ finProdFinEquiv = (t ∘ finProdFinEquiv) + (t' ∘ finProdFinEquiv) := rfl
    rw [hadd, hadamardCode_add]
  · simp only [Cslib.BitString.selfCorrect, hpf2, beq_iff_eq]
    rw [← hadamardCode_add, hcancel]
    have htr := htrace_props.2
    have heq_t : hadamardCode (tensor (xTrace (List.ofFn ρ)) (xTrace (List.ofFn ρ)))
        (fun p => hadamardCode k fun e =>
          circEqCoeff (7 * W) G M (circuits (List.ofFn ρ)).code.1
            ((circuits (List.ofFn ρ)).outputs 0).toNat e p) =
        hadamardCode k (fun e =>
          hadamardCode (tensor (xTrace (List.ofFn ρ)) (xTrace (List.ofFn ρ)))
            (circEqCoeff (7 * W) G M (circuits (List.ofFn ρ)).code.1
              ((circuits (List.ofFn ρ)).outputs 0).toNat e)) := by
      simp only [hadamardCode_apply, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
      simp only [mul_assoc, mul_comm]
    rw [heq_t]
    congr 1; funext e; exact htr e
  · simp only [hpf1, hpf3, beq_self_eq_true]
  · simp only [Cslib.BitString.selfCorrect, hpf2, hpf3, beq_iff_eq]
    rw [← hadamardCode_add, hcancel, hadamardCode_tensor_tensor]
  · have hb_lt7 : innerBranchIdx (sel 0) (sel 1) (sel 2) (sel 3) - 5 < 7 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h5; omega
    have hjM : (innerBranchIdx (sel 0) (sel 1) (sel 2) (sel 3) - 5 + 1) * W ≤ M := by nlinarith
    simp only [Cslib.BitString.selfCorrect, hpf1, hpf0, beq_iff_eq]
    rw [← hadamardCode_add, hcancel, hadamardCode_embedSliceFn hjM]
    congr 1
    funext i
    have hWne : W ≠ 0 := by have := i.isLt; omega
    have hdiv : ((innerBranchIdx (sel 0) (sel 1) (sel 2) (sel 3) - 5) * W + i.val) / W =
        innerBranchIdx (sel 0) (sel 1) (sel 2) (sel 3) - 5 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt i.isLt, zero_add]
    have hmod : ((innerBranchIdx (sel 0) (sel 1) (sel 2) (sel 3) - 5) * W + i.val) % W = i.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hpos_lt : (innerBranchIdx (sel 0) (sel 1) (sel 2) (sel 3) - 5) * W + i.val < 7 * W := by
      have := i.isLt; nlinarith
    have hx := htrace_props.1 ⟨_, hpos_lt⟩
    simpa [hWne, hdiv, hmod] using hx.symm
  · simp only [hpf1, beq_iff_eq, hadamardCode_add]

/-! ### Part 3: Polynomial-Time Certificates for the Inner Verifier -/

private theorem computableInPolyTime_innerQueriesCfg
    {R_f W_f G_f M_f : List Bool → ℕ}
    {qOut : List Bool × List Bool → List ℕ}
    {codeOut : List Bool × List Bool → List (Op × List ℕ) × List ℕ}
    (hR : ComputableInPolyTime R_f encBits encUnary)
    (hW : ComputableInPolyTime W_f encBits encUnary)
    (hG : ComputableInPolyTime G_f encBits encUnary)
    (hM : ComputableInPolyTime M_f encBits encUnary)
    (hqOut : ComputableInPolyTime qOut (encPair encBits encBits) (encList encNat))
    (hcodeOut : ComputableInPolyTime codeOut (encPair encBits encBits) encCode) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        innerQueriesCfg ⟨R_f p.1, W_f p.1, G_f p.1, M_f p.1,
          fun ρ => qOut (p.1, ρ), fun ρ => codeOut (p.1, ρ)⟩ p.2)
      (encPair encBits encBits) (encList encNat) := by
  let encQ := encPair encBits encBits
  have ha : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encQ encBits := fst _ _
  have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encQ encBits := snd _ _
  have hRa := hR.comp ha; have hWa := hW.comp ha; have hGa := hG.comp ha; have hMa := hM.comp ha
  have hM2 := unary_mul' hMa hMa
  have hρ := bitsTakeWithInput hc hRa
  have hs0 := bitsGetDWithInput hc hRa false
  have hs1 := bitsGetDWithInput hc (unary_add' hRa (const 1)) false
  have hs2 := bitsGetDWithInput hc (unary_add' hRa (const 2)) false
  have hs3 := bitsGetDWithInput hc (unary_add' hRa (const 3)) false
  have hrest := bitsDropWithInput hc (unary_add' hRa (const 4))
  have hy := bitsTakeWithInput hrest hMa
  have hz := bitsTakeWithInput (bitsDropWithInput hrest hMa) hMa
  have h2M := unary_mul' (const 2) hMa
  have ht := bitsTakeWithInput (bitsDropWithInput hrest h2M) hM2
  have ht' := bitsTakeWithInput (bitsDropWithInput hrest (unary_add' h2M hM2)) hM2
  have h2M2M2 := unary_add' h2M (unary_mul' (const 2) hM2)
  have hk := bitsTakeWithInput (bitsDropWithInput hrest h2M2M2) (unary_add' hGa (const 1))
  have hα := bitsTakeWithInput
    (bitsDropWithInput hrest (unary_add' h2M2M2 (unary_add' hGa (const 1)))) hWa
  have hb_pt : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        innerBranchIdx (p.2.getD (R_f p.1) false) (p.2.getD (R_f p.1 + 1) false)
          (p.2.getD (R_f p.1 + 2) false) (p.2.getD (R_f p.1 + 3) false)) encQ encUnary := by
    have htn : ComputableInPolyTime Bool.toNat encBool encUnary := of_finite _
    unfold innerBranchIdx
    exact unary_add' (unary_add' (unary_add'
      (unary_mul' (htn.comp hs0) (const 8)) (unary_mul' (htn.comp hs1) (const 4)))
      (unary_mul' (htn.comp hs2) (const 2))) (htn.comp hs3)
  have hlist3 {f0 f1 f2 : List Bool × List Bool → ℕ}
      (h0 : ComputableInPolyTime f0 encQ encNat) (h1 : ComputableInPolyTime f1 encQ encNat)
      (h2 : ComputableInPolyTime f2 encQ encNat) :
      ComputableInPolyTime (fun q => [f0 q, f1 q, f2 q]) encQ (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (h0.prod ((ComputableInPolyTime.cons encNat).comp
        (h1.prod ((ComputableInPolyTime.cons encNat).comp (h2.prod (const []))))))
  have hcd := hcodeOut.comp (ha.prod hρ)
  have hgates := (fst (encList encGate) (encList encNat)).comp hcd
  have houtW := listGetDWithInput ((snd (encList encGate) (encList encNat)).comp hcd) (const 0) 0
  have hbr0 := hlist3
    (computableInPolyTime_encBitAddr 1 (const 0) hρ hy)
    (computableInPolyTime_encBitAddr 1 (const 0) hρ hz)
    (computableInPolyTime_encBitAddr 1 (const 0) hρ (bitsZipWithInput Bool.xor hy hz))
  have hbr1 := hlist3
    (computableInPolyTime_encBitAddr 2 (const 0) hρ ht)
    (computableInPolyTime_encBitAddr 2 (const 0) hρ ht')
    (computableInPolyTime_encBitAddr 2 (const 0) hρ (bitsZipWithInput Bool.xor ht ht'))
  have hAk := computableInPolyTime_combCoeffVec (unary_mul' (const 7) hWa) hGa hMa hgates houtW hk
  have hbr2 := hlist3
    (computableInPolyTime_encBitAddr 2 (const 0) hρ ht)
    (computableInPolyTime_encBitAddr 2 (const 0) hρ (bitsZipWithInput Bool.xor hAk ht))
    (computableInPolyTime_encBitAddr 2 (const 0) hρ ht)
  have hyzt := bitsAppend (bitsAppend hy hz) ht
  have hbr3 := hlist3
    (computableInPolyTime_encBitAddr 1 (const 0) hρ hy)
    (computableInPolyTime_encBitAddr 1 (const 0) hρ hz)
    (computableInPolyTime_encBitAddr 3 (const 0) hρ hyzt)
  have hyz := computableInPolyTime_tensorBits hMa hy hz
  have hbr4 := hlist3
    (computableInPolyTime_encBitAddr 2 (const 0) hρ ht)
    (computableInPolyTime_encBitAddr 2 (const 0) hρ (bitsZipWithInput Bool.xor hyz ht))
    (computableInPolyTime_encBitAddr 3 (const 0) hρ hyzt)
  have hqs := hqOut.comp (ha.prod hρ)
  have hbrJ (j : ℕ) := hlist3
    (computableInPolyTime_encBitAddr 0 (listGetDWithInput hqs (const j) 0) hα (const []))
    (computableInPolyTime_encBitAddr 1 (const 0) hρ hy)
    (computableInPolyTime_encBitAddr 1 (const 0) hρ
      (bitsZipWithInput Bool.xor (computableInPolyTime_embedSliceBits j hMa hWa hα) hy))
  have hres :=
    (ComputableInPolyTime.unary_beq hb_pt (const 1)).ite' hbr1
    ((ComputableInPolyTime.unary_beq hb_pt (const 2)).ite' hbr2
    ((ComputableInPolyTime.unary_beq hb_pt (const 3)).ite' hbr3
    ((ComputableInPolyTime.unary_beq hb_pt (const 4)).ite' hbr4
    ((ComputableInPolyTime.unary_beq hb_pt (const 5)).ite' (hbrJ 0)
    ((ComputableInPolyTime.unary_beq hb_pt (const 6)).ite' (hbrJ 1)
    ((ComputableInPolyTime.unary_beq hb_pt (const 7)).ite' (hbrJ 2)
    ((ComputableInPolyTime.unary_beq hb_pt (const 8)).ite' (hbrJ 3)
    ((ComputableInPolyTime.unary_beq hb_pt (const 9)).ite' (hbrJ 4)
    ((ComputableInPolyTime.unary_beq hb_pt (const 10)).ite' (hbrJ 5)
    ((ComputableInPolyTime.unary_beq hb_pt (const 11)).ite' (hbrJ 6) hbr0))))))))))
  exact hres.of_enc_eq fun p => by
    unfold innerQueriesCfg
    dsimp only
    set b := innerBranchIdx (p.2.getD (R_f p.1) false) (p.2.getD (R_f p.1 + 1) false)
      (p.2.getD (R_f p.1 + 2) false) (p.2.getD (R_f p.1 + 3) false)
    have hb_lt : b < 16 := by
      dsimp only [b, innerBranchIdx]
      cases p.2.getD (R_f p.1) false <;> cases p.2.getD (R_f p.1 + 1) false <;>
        cases p.2.getD (R_f p.1 + 2) false <;> cases p.2.getD (R_f p.1 + 3) false <;> decide
    interval_cases b <;> rfl

private theorem computableInPolyTime_innerVerdictCfg
    {R_f W_f G_f M_f : List Bool → ℕ}
    {qOut : List Bool × List Bool → List ℕ}
    {codeOut : List Bool × List Bool → List (Op × List ℕ) × List ℕ}
    (hR : ComputableInPolyTime R_f encBits encUnary)
    (hG : ComputableInPolyTime G_f encBits encUnary)
    (hM : ComputableInPolyTime M_f encBits encUnary)
    (hcodeOut : ComputableInPolyTime codeOut (encPair encBits encBits) encCode) :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        innerVerdictCfg ⟨R_f p.1.1, W_f p.1.1, G_f p.1.1, M_f p.1.1,
          fun ρ => qOut (p.1.1, ρ), fun ρ => codeOut (p.1.1, ρ)⟩ p.1.2 p.2)
      (encPair (encPair encBits encBits) (encList encBool)) encBool := by
  let encV := encPair (encPair encBits encBits) (encList encBool)
  have ha : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.1)
      encV encBits := (fst encBits encBits).comp (fst _ _)
  have hc : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.1.2)
      encV encBits := (snd encBits encBits).comp (fst _ _)
  have hans : ComputableInPolyTime (fun p : (List Bool × List Bool) × List Bool => p.2)
      encV (encList encBool) := snd _ _
  have hRa := hR.comp ha; have hGa := hG.comp ha; have hMa := hM.comp ha
  have hM2 := unary_mul' hMa hMa
  have hρ := bitsTakeWithInput hc hRa
  have hs0 := bitsGetDWithInput hc hRa false
  have hs1 := bitsGetDWithInput hc (unary_add' hRa (const 1)) false
  have hs2 := bitsGetDWithInput hc (unary_add' hRa (const 2)) false
  have hs3 := bitsGetDWithInput hc (unary_add' hRa (const 3)) false
  have hrest := bitsDropWithInput hc (unary_add' hRa (const 4))
  have h2M2M2 := unary_add' (unary_mul' (const 2) hMa) (unary_mul' (const 2) hM2)
  have hk := bitsTakeWithInput (bitsDropWithInput hrest h2M2M2) (unary_add' hGa (const 1))
  have hb_pt : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool =>
        innerBranchIdx (p.1.2.getD (R_f p.1.1) false) (p.1.2.getD (R_f p.1.1 + 1) false)
          (p.1.2.getD (R_f p.1.1 + 2) false) (p.1.2.getD (R_f p.1.1 + 3) false)) encV encUnary := by
    have htn : ComputableInPolyTime Bool.toNat encBool encUnary := of_finite _
    unfold innerBranchIdx
    exact unary_add' (unary_add' (unary_add'
      (unary_mul' (htn.comp hs0) (const 8)) (unary_mul' (htn.comp hs1) (const 4)))
      (unary_mul' (htn.comp hs2) (const 2))) (htn.comp hs3)
  have ha0 := listGetDWithInput hans (const 0) false
  have ha1 := listGetDWithInput hans (const 1) false
  have ha2 := listGetDWithInput hans (const 2) false
  have hxor {fa fb : (List Bool × List Bool) × List Bool → Bool}
      (h1 : ComputableInPolyTime fa encV encBool) (h2 : ComputableInPolyTime fb encV encBool) :
      ComputableInPolyTime (fun p => fa p ^^ fb p) encV encBool :=
    (of_finite (encOut := encBool) (fun q : Bool × Bool => q.1 ^^ q.2)).comp (h1.prod h2)
  have hbeq {fa fb : (List Bool × List Bool) × List Bool → Bool}
      (h1 : ComputableInPolyTime fa encV encBool) (h2 : ComputableInPolyTime fb encV encBool) :
      ComputableInPolyTime (fun p => fa p == fb p) encV encBool :=
    (of_finite (encOut := encBool) (fun q : Bool × Bool => q.1 == q.2)).comp (h1.prod h2)
  have hgates := (fst (encList encGate) (encList encNat)).comp (hcodeOut.comp (ha.prod hρ))
  have hrhs := computableInPolyTime_combRhsBit hGa hgates hk
  have hcond5 := bool_and' (unary_le' (const 5) hb_pt) (unary_lt' hb_pt (const 12))
  have hres :=
    (ComputableInPolyTime.unary_beq hb_pt (const 1)).ite' (hbeq (hxor ha0 ha1) ha2)
    ((ComputableInPolyTime.unary_beq hb_pt (const 2)).ite' (hbeq (hxor ha0 ha1) hrhs)
    ((ComputableInPolyTime.unary_beq hb_pt (const 3)).ite' (hbeq (bool_and' ha0 ha1) ha2)
    ((ComputableInPolyTime.unary_beq hb_pt (const 4)).ite' (hbeq (hxor ha0 ha1) ha2)
    (hcond5.ite' (hbeq ha0 (hxor ha1 ha2)) (hbeq (hxor ha0 ha1) ha2)))))
  exact hres.of_enc_eq fun _ => rfl

/-! ### Part 4: Main Theorem `NEXP ⊆ PCP_{1, 1 - 1/1280000}[poly(n), 3]_{Bool}` -/

/-- Compile the outer PCP verdict predicate uniformly into a P-uniform family of De Morgan
circuits with a polynomial upper bound `G_max` on circuit size. -/
private theorem exists_outer_verdict_circuits {A : Set (List Bool)} (outer : OuterPCP A) :
    ∃ (circuits : ∀ p : List Bool × List Bool, Circuit signature (7 * outer.W_out p.1.length) 1)
      (G_max : ℕ → ℕ),
      ComputableInPolyTime (fun p : List Bool × List Bool => (circuits p).code)
        (encPair encBits encBits) encCode ∧
      ComputableInPolyTime G_max encUnary encUnary ∧
      (∀ (a : List Bool) (ρ : Fin (outer.R_out a.length) → Bool),
        (circuits (a, List.ofFn ρ)).size ≤ G_max a.length) ∧
      (∀ (a : List Bool) (ρ : Fin (outer.R_out a.length) → Bool)
          (xIn : Fin (7 * outer.W_out a.length) → Bool),
        (circuits (a, List.ofFn ρ)).eval interpretation xIn 0 =
          outer.verdict ((a, List.ofFn ρ), List.ofFn fun j : Fin 7 =>
            List.ofFn fun i : Fin (outer.W_out a.length) => xIn ⟨j.val * outer.W_out a.length +
              i.val, by have := j.isLt; have := i.isLt; nlinarith⟩)) := by
  let encP := encPair encBits encBits
  let verdictFlat (q : (List Bool × List Bool) × List Bool) : List Bool :=
    let W := outer.W_out q.1.1.length
    let syms := (List.range 7).map fun j => (q.2.drop (j * W)).take W
    [outer.verdict (q.1, syms)]
  have hnIn_pt : ComputableInPolyTime
      (fun p : List Bool × List Bool => 7 * outer.W_out p.1.length) encP encUnary :=
    unary_mul' (const 7) (outer.W_out_pt.comp (length_bits_comp (fst encBits encBits)))
  have hmOut_pt : ComputableInPolyTime (fun _ : List Bool × List Bool => 1) encP encUnary :=
    const 1
  have hflat_pt : ComputableInPolyTime verdictFlat (encPair encP encBits) encBits := by
    have hp := fst encP encBits
    have hbits := snd encP encBits
    have hW := outer.W_out_pt.comp (length_bits_comp ((fst encBits encBits).comp hp))
    have hsyms : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool =>
        (List.range 7).map fun j => (q.2.drop (j * outer.W_out q.1.1.length)).take
          (outer.W_out q.1.1.length)) (encPair encP encBits) (encList encBits) := by
      refine mapWithInput (encA := encUnary) (const (encOut := encList encUnary) (List.range 7)) ?_
      have hq := fst (encPair encP encBits) encUnary
      have hj := snd (encPair encP encBits) encUnary
      exact bitsTakeWithInput
        (bitsDropWithInput (hbits.comp hq) (unary_mul' hj (hW.comp hq))) (hW.comp hq)
    have hv := outer.verdict_pt.comp (hp.prod hsyms)
    exact (listToBits.comp
      ((ComputableInPolyTime.cons encBool).comp (hv.prod (const [])))).of_enc_eq fun _ => rfl
  obtain ⟨circuits, hcirc_code_pt, hcirc_sem⟩ :=
    CircuitValue.exists_uniformCircuitFamily hnIn_pt hmOut_pt hflat_pt
  have hsize_pt : ComputableInPolyTime (fun p : List Bool × List Bool => (circuits p).size)
      encP encUnary := by
    have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => ((circuits p).code.1).length)
        encP encUnary :=
      (by fun_prop : ComputableInPolyTime (fun l : List (Op × List ℕ) => l.length)
        (encList encGate) encUnary).comp
        ((fst (encList encGate) (encList encNat)).comp hcirc_code_pt)
    exact hlen.of_enc_eq fun p => by rw [Circuit.length_code_fst]
  obtain ⟨cG, dG, hcG⟩ := hsize_pt.polyBounded_length.exists_le
  let G_max (m : ℕ) : ℕ := cG * (2 * m + 1 + outer.R_out m + 1) ^ dG
  have hG_pt : ComputableInPolyTime G_max encUnary encUnary :=
    unary_mul' (const cG) ((unary_pow dG).comp
      (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) id') (const 1)) outer.R_out_pt)
        (const 1)))
  refine ⟨circuits, G_max, hcirc_code_pt, hG_pt, fun a ρ => ?_, fun a ρ xIn => ?_⟩
  · have h1 := hcG (a, List.ofFn ρ)
    have hlen_p : (encP (a, List.ofFn ρ)).length = 2 * a.length + 1 + outer.R_out a.length := by
      simp [encP, encPair_apply, encBits_apply, length_frame]
    simpa only [encUnary_apply, List.length_replicate, hlen_p, G_max] using h1
  · have hs := hcirc_sem (a, List.ofFn ρ) xIn 0
    simp only [verdictFlat, Fin.val_zero, List.getD_cons_zero] at hs
    rw [hs]
    congr 2
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj7 : j < 7 := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hjW : j * outer.W_out a.length + outer.W_out a.length ≤ 7 * outer.W_out a.length := by
      nlinarith
    refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

private def hadamardCfgOf {A : Set (List Bool)} (outer : OuterPCP A)
    (circuits : ∀ p : List Bool × List Bool, Circuit signature (7 * outer.W_out p.1.length) 1)
    (G_max M_var : ℕ → ℕ) (a : List Bool) : HadamardCfg :=
  ⟨outer.R_out a.length, outer.W_out a.length, G_max a.length, M_var a.length,
    fun ρ => outer.queries (a, ρ), fun ρ => (circuits (a, ρ)).code⟩

private def hadamardVerifier {A : Set (List Bool)} (outer : OuterPCP A)
    (circuits : ∀ p : List Bool × List Bool, Circuit signature (7 * outer.W_out p.1.length) 1)
    (G_max M_var R_in : ℕ → ℕ) : PCPAlphaVerifier (List Bool) Bool where
  coins a := R_in a.length
  queries p := innerQueriesCfg (hadamardCfgOf outer circuits G_max M_var p.1) p.2
  verdict p := innerVerdictCfg (hadamardCfgOf outer circuits G_max M_var p.1.1) p.1.2 p.2

private theorem hadamardVerifier_polyTime {A : Set (List Bool)} (outer : OuterPCP A)
    (circuits : ∀ p : List Bool × List Bool, Circuit signature (7 * outer.W_out p.1.length) 1)
    (G_max M_var R_in : ℕ → ℕ)
    (hcirc_code_pt : ComputableInPolyTime (fun p : List Bool × List Bool => (circuits p).code)
      (encPair encBits encBits) encCode)
    (hG_pt : ComputableInPolyTime G_max encUnary encUnary)
    (hM_pt : ComputableInPolyTime M_var encUnary encUnary)
    (hR_in_pt : ComputableInPolyTime R_in encUnary encUnary) :
    (hadamardVerifier outer circuits G_max M_var R_in).PolyTime encBits encBool :=
  { coins := (unary_to_binary.comp (hR_in_pt.comp length_bits)).of_enc_eq fun _ => rfl
    queries := (computableInPolyTime_innerQueriesCfg
      (outer.R_out_pt.comp length_bits) (outer.W_out_pt.comp length_bits)
      (hG_pt.comp length_bits) (hM_pt.comp length_bits)
      outer.queries_pt hcirc_code_pt).of_enc_eq fun p =>
        congrArg (fun c => encList encNat (innerQueriesCfg c p.2))
          (show HadamardCfg.mk (outer.R_out p.1.length) (outer.W_out p.1.length)
              (G_max p.1.length) (M_var p.1.length) (fun ρ => outer.queries (p.1, ρ))
              (fun ρ => (circuits (p.1, ρ)).code) =
            hadamardCfgOf outer circuits G_max M_var p.1 from rfl)
    verdict := (computableInPolyTime_innerVerdictCfg
      (W_f := fun a => outer.W_out a.length) (qOut := outer.queries)
      (outer.R_out_pt.comp length_bits) (hG_pt.comp length_bits) (hM_pt.comp length_bits)
      hcirc_code_pt).of_enc_eq fun p =>
        congrArg (fun c => encBool (innerVerdictCfg c p.1.2 p.2))
          (show HadamardCfg.mk (outer.R_out p.1.1.length) (outer.W_out p.1.1.length)
              (G_max p.1.1.length) (M_var p.1.1.length) (fun ρ => outer.queries (p.1.1, ρ))
              (fun ρ => (circuits (p.1.1, ρ)).code) =
            hadamardCfgOf outer circuits G_max M_var p.1.1 from rfl) }

private theorem hadamardVerifier_complete {A : Set (List Bool)} (outer : OuterPCP A)
    (circuits : ∀ p : List Bool × List Bool, Circuit signature (7 * outer.W_out p.1.length) 1)
    (G_max M_var R_in : ℕ → ℕ)
    (hM_eq : ∀ m, 7 * outer.W_out m + G_max m = M_var m)
    (hR_eq : ∀ m, R_in m = outer.R_out m + 4 +
      (2 * M_var m + 2 * (M_var m * M_var m) + (G_max m + 1) + outer.W_out m))
    (hcirc_size_le : ∀ (a : List Bool) (ρ : Fin (outer.R_out a.length) → Bool),
      (circuits (a, List.ofFn ρ)).size ≤ G_max a.length)
    (hcirc_sem' : ∀ (a : List Bool) (ρ : Fin (outer.R_out a.length) → Bool)
        (xIn : Fin (7 * outer.W_out a.length) → Bool),
      (circuits (a, List.ofFn ρ)).eval interpretation xIn 0 =
        outer.verdict ((a, List.ofFn ρ), List.ofFn fun j : Fin 7 =>
          List.ofFn fun i : Fin (outer.W_out a.length) => xIn ⟨j.val * outer.W_out a.length +
            i.val, by have := j.isLt; have := i.isLt; nlinarith⟩))
    (a : List Bool) (ha : a ∈ A) :
    ∃ pf : ℕ → Bool, 1 ≤ (hadamardVerifier outer circuits G_max M_var R_in).acceptProb a pf := by
  obtain ⟨pfOut, hpfLen, hpfAcc⟩ := outer.complete a ha
  obtain ⟨pf, hpf⟩ := inner_complete_of_outer_complete (hM_eq a.length)
    (fun ρ => outer.queries (a, ρ)) (fun ρ syms => outer.verdict ((a, ρ), syms))
    (fun ρ => circuits (a, ρ)) (hcirc_size_le a) (outer.length_queries a)
    (hcirc_sem' a) pfOut hpfLen hpfAcc
  refine ⟨pf, ((hadamardVerifier outer circuits G_max M_var R_in).one_le_acceptProb_iff a pf).mpr
    fun coins hcoins => ?_⟩
  exact hpf coins (hR_eq a.length ▸ hcoins)

private theorem hadamardVerifier_sound {A : Set (List Bool)} (outer : OuterPCP A)
    (circuits : ∀ p : List Bool × List Bool, Circuit signature (7 * outer.W_out p.1.length) 1)
    (G_max M_var R_in : ℕ → ℕ)
    (hM_eq : ∀ m, 7 * outer.W_out m + G_max m = M_var m)
    (hR_eq : ∀ m, R_in m = outer.R_out m + 4 +
      (2 * M_var m + 2 * (M_var m * M_var m) + (G_max m + 1) + outer.W_out m))
    (hcirc_size_le : ∀ (a : List Bool) (ρ : Fin (outer.R_out a.length) → Bool),
      (circuits (a, List.ofFn ρ)).size ≤ G_max a.length)
    (hcirc_sem' : ∀ (a : List Bool) (ρ : Fin (outer.R_out a.length) → Bool)
        (xIn : Fin (7 * outer.W_out a.length) → Bool),
      (circuits (a, List.ofFn ρ)).eval interpretation xIn 0 =
        outer.verdict ((a, List.ofFn ρ), List.ofFn fun j : Fin 7 =>
          List.ofFn fun i : Fin (outer.W_out a.length) => xIn ⟨j.val * outer.W_out a.length +
            i.val, by have := j.isLt; have := i.isLt; nlinarith⟩))
    (a : List Bool) (haNot : a ∉ A) (pf : ℕ → Bool) :
    (hadamardVerifier outer circuits G_max M_var R_in).acceptProb a pf ≤ 1 - 1 / 1280000 := by
  have hsound := inner_sound_of_outer_sound (hM_eq a.length) (hR_eq a.length)
    (fun ρ => outer.queries (a, ρ)) (fun ρ syms => outer.verdict ((a, ρ), syms))
    (fun ρ => circuits (a, ρ)) (hcirc_size_le a) (outer.length_queries a)
    (hcirc_sem' a) (outer.sound a haNot) pf
  rw [PCPAlphaVerifier.acceptProb_eq, acceptCount_eq_card_fin]
  exact hsound

/-- **Three-query Boolean PCP for `NEXP`**: every language in `NEXP encBits` has a polynomial-time
nonadaptive PCP verifier making `3` Boolean oracle queries per execution with perfect completeness
and soundness at most `1 - 1 / 1280000`. -/
theorem NEXP_subset_PCPAlphaPoly_three_bool :
    NEXP encBits ⊆ PCPAlphaPoly 1 (1 - 1 / 1280000) 3 encBool encBits := by
  intro A hA
  obtain ⟨outer⟩ := exists_outer_pcp_of_mem_NEXP hA
  obtain ⟨circuits, G_max, hcirc_code_pt, hG_pt, hcirc_size_le, hcirc_sem'⟩ :=
    exists_outer_verdict_circuits outer
  let M_var (m : ℕ) : ℕ := 7 * outer.W_out m + G_max m
  let R_in (m : ℕ) : ℕ := outer.R_out m + 4 +
    (2 * M_var m + 2 * (M_var m * M_var m) + (G_max m + 1) + outer.W_out m)
  have hM_pt : ComputableInPolyTime M_var encUnary encUnary :=
    unary_add' (unary_mul' (const 7) outer.W_out_pt) hG_pt
  have hR_in_pt : ComputableInPolyTime R_in encUnary encUnary :=
    unary_add' (unary_add' outer.R_out_pt (const 4))
      (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hM_pt)
        (unary_mul' (const 2) (unary_mul' hM_pt hM_pt))) (unary_add' hG_pt (const 1)))
        outer.W_out_pt)
  obtain ⟨kR, dR, hkR⟩ := hR_in_pt.polyBounded_length.exists_le
  refine ⟨hadamardVerifier outer circuits G_max M_var R_in, kR, dR,
    hadamardVerifier_polyTime outer circuits G_max M_var R_in hcirc_code_pt hG_pt hM_pt hR_in_pt,
    ?_, ?_,
    hadamardVerifier_complete outer circuits G_max M_var R_in (fun _ => rfl) (fun _ => rfl)
      hcirc_size_le hcirc_sem',
    hadamardVerifier_sound outer circuits G_max M_var R_in (fun _ => rfl) (fun _ => rfl)
      hcirc_size_le hcirc_sem'⟩
  · intro a
    simpa only [hadamardVerifier, encUnary_apply, List.length_replicate, encBits_apply] using
      hkR a.length
  · intro a ρ _
    exact (length_innerQueriesCfg (hadamardCfgOf outer circuits G_max M_var a) ρ).le

end Papers.arxiv_2403_02543
