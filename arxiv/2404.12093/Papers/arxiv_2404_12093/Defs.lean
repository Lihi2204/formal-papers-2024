module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Kateryna Kuznetsova, Dzianis Kanonik, Oleksandr Domin, "Evaluating the Security of
   Merkle Trees in the Internet of Things: An Analysis of Data Falsification Probabilities",
   arXiv:2404.12093, https://arxiv.org/abs/2404.12093, DOI:
   https://doi.org/10.3390/cryptography8030033. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.MerkleTree.Prog
public import CslibFrontier.Languages.Probabilistic.Semantics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Interval

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Merkle Tree Data Falsification Probabilities

Core mathematical definitions for the formalization of Kuznetsov, Rusnak, Yezhov, Kuznetsova,
Kanonik, and Domin, *"Evaluating the Security of Merkle Trees in the Internet of Things: An
Analysis of Data Falsification Probabilities"* (`arXiv:2404.12093`,
DOI `10.3390/cryptography8030033`).

This module builds directly on `Cslib.Crypto` Merkle tree and oracle-program carriers
(`Cslib.Crypto.merkleRoot`, `Cslib.Crypto.merklePath`, `Cslib.Crypto.merkleRootOfPath`,
`Cslib.Crypto.merkleVerify`, `Cslib.Crypto.merkleRootOfPathProg`), `Cslib.RandomOracle.answer`,
and `Cslib.BitString.uniformList` to define:

## Main definitions

* `Papers.arxiv_2404_12093.pairHashInput`: injective bit-string pairing representing `N_i ‖ N_j`
  via `Turing.MultiTapeTM.encPair encBits encBits`.
* `Papers.arxiv_2404_12093.merkleDupParents`, `merkleDupLevel`, `merkleDupRoot`,
  `merkleDupPath`: odd-duplicating binary Merkle tree and authentication path (Section III.A).
* `Papers.arxiv_2404_12093.merkleFalsificationProg`, `singleROFalsificationProb`: the
  falsification event `R = R'` (Eq. (1)) and its probability under a single lazy `b`-bit uniform
  random oracle (Eq. (2)) via `Cslib.Crypto.merkleRootOfPathProg`.
* `Papers.arxiv_2404_12093.LevelMerkleHashSpec`, `levelMerkleRootOfPathProg`,
  `levelMerkleFalsificationProg`, `levelROFalsificationProb`: level-domain-separated Merkle path
  reconstruction and falsification probability under per-level independent uniform `b`-bit random
  oracles (Section IV).
* `Papers.arxiv_2404_12093.exactFalsificationSum`, `exactFalsificationProb`: the stepwise
  geometric series and closed-form exact falsification probability Formula (3).
* `Papers.arxiv_2404_12093.approxFalsificationProb`, `approxDiscrepancy`: the exponential
  approximation Formula (4) and the absolute discrepancy analyzed in Section V (Table 1).
-/

public section

namespace Papers.arxiv_2404_12093

open Cslib Cslib.Crypto Cslib.BitString Cslib.RandomOracle Turing.MultiTapeTM

/-! ### Canonical bit-string pairing and upstream Merkle tree recalls -/

/-- Prefix-free injective pairing of two child digests `(left, right)`, modeling concatenation
`N_i ‖ N_j` in Section III.A without framing ambiguity via `encPair encBits encBits`. -/
@[expose] def pairHashInput (left right : List Bool) : List Bool :=
  encPair encBits encBits (left, right)

/-- `pairHashInput` is injective in both arguments. -/
theorem pairHashInput_injective {a b c d : List Bool}
    (h : pairHashInput a b = pairHashInput c d) : a = c ∧ b = d :=
  Prod.mk.inj ((encPair encBits encBits).injective h)

/-- Length of `pairHashInput left right` is `2 * left.length + 1 + right.length`. -/
theorem length_pairHashInput (left right : List Bool) :
    (pairHashInput left right).length = 2 * left.length + 1 + right.length := by
  simp [pairHashInput]

/-- Bridge between `pairHashInput` and `Turing.MultiTapeTM.encPair encBits encBits`. -/
theorem pairHashInput_eq_encPair (left right : List Bool) :
    pairHashInput left right = encPair encBits encBits (left, right) := rfl

/-- Upstream power-of-two-padded Merkle root for an unkeyed hash `h`
(`Cslib.Crypto.merkleRoot`). -/
abbrev merkleRootOfHash (h : List Bool → List Bool) (leaves : List (List Bool)) : List Bool :=
  Cslib.Crypto.merkleRoot (fun _ => h) [] leaves

/-- Upstream authentication path of position `i` for an unkeyed hash `h`
(`Cslib.Crypto.merklePath`). -/
abbrev merklePathOfHash (h : List Bool → List Bool) (leaves : List (List Bool)) (i : ℕ) :
    List (List Bool) :=
  Cslib.Crypto.merklePath (fun _ => h) [] leaves i

/-- Upstream root reconstruction from `leaf`, position `i`, and sibling `path` for an unkeyed hash
`h` (`Cslib.Crypto.merkleRootOfPath`). -/
abbrev merkleRootOfPathHash (h : List Bool → List Bool) (leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) : List Bool :=
  Cslib.Crypto.merkleRootOfPath (fun _ => h) [] leaf i path

/-- Upstream Merkle verifier for an unkeyed hash `h` (`Cslib.Crypto.merkleVerify`). -/
abbrev merkleVerifyOfHash (h : List Bool → List Bool) (d : ℕ) (root : List Bool) (i : ℕ)
    (leaf : List Bool) (path : List (List Bool)) : Bool :=
  Cslib.Crypto.merkleVerify (fun _ => h) [] d root i leaf path

/-! ### Section III.A: Odd-duplicating binary Merkle tree -/

/-- One parent layer of an odd-duplicating binary Merkle tree (Section III.A): adjacent pairs
`(x, y)` hash to `h (pairHashInput x y)`, and an odd trailing node `x` is duplicated and hashed
with itself as `h (pairHashInput x x)`. -/
@[expose] def merkleDupParents (h : List Bool → List Bool) :
    List (List Bool) → List (List Bool)
  | [] => []
  | [x] => [h (pairHashInput x x)]
  | x :: y :: rest => h (pairHashInput x y) :: merkleDupParents h rest

/-- Level `j` of the odd-duplicating Merkle tree over data blocks `leaves`, counted from the hashed
leaves `leaves.map h` at level `0`. -/
@[expose] def merkleDupLevel (h : List Bool → List Bool) (leaves : List (List Bool)) (j : ℕ) :
    List (List Bool) :=
  (merkleDupParents h)^[j] (leaves.map h)

/-- The Merkle root of the odd-duplicating binary Merkle tree over `leaves` (Section III.A). -/
@[expose] def merkleDupRoot (h : List Bool → List Bool) (leaves : List (List Bool)) : List Bool :=
  (merkleDupLevel h leaves (Nat.clog 2 leaves.length)).headD []

/-- The index of the sibling of position `pos` within a level of length `len` under odd-length
duplication: an even trailing node at `pos + 1 = len` pairs with a duplicate of itself. -/
@[expose] def merkleDupSibling (len pos : ℕ) : ℕ :=
  if pos % 2 = 0 then if pos + 1 < len then pos + 1 else pos else pos - 1

/-- The sibling authentication path `P(D_i) = [N_{sib_1}, ..., N_{sib_m}]` of position `i` in the
odd-duplicating Merkle tree over `leaves`, where `m = Nat.clog 2 leaves.length` (Section III.A). -/
@[expose] def merkleDupPath (h : List Bool → List Bool) (leaves : List (List Bool)) (i : ℕ) :
    List (List Bool) :=
  (List.range (Nat.clog 2 leaves.length)).map fun t =>
    let level := merkleDupLevel h leaves t
    level.getD (merkleDupSibling level.length (i / 2 ^ t)) []

/-! ### Section III.C & IV: Single-oracle and level-separated random-oracle experiments -/

/-- Single-oracle Merkle falsification program (Eq. (1)): under a shared unkeyed hash oracle
`MerkleHashSpec`, reconstruct both the original root `R` (from `leaf₁`) and the substituted root
`R'` (from `leaf₂`) at position `i` along the fixed sibling `path`, returning `true` iff `R = R'`.
-/
@[expose] def merkleFalsificationProg (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) : OracleComp MerkleHashSpec Bool := do
  let r₁ ← merkleRootOfPathProg leaf₁ i path
  let r₂ ← merkleRootOfPathProg leaf₂ i path
  return decide (r₁ = r₂)

/-- Falsification probability `P(R = R')` (Eq. (1)) under a single lazy uniform `b`-bit random
oracle `H : List Bool → {0, 1}^b` (`RandomOracle.answer` with `BitString.uniformList b`). -/
@[expose] noncomputable def singleROFalsificationProb (b : ℕ) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) : ℝ :=
  (((OracleComp.runWith
      (RandomOracle.answer (fun _ : List Bool => uniformList b))
      (merkleFalsificationProg leaf₁ leaf₂ i path)
      (fun _ => none)).map Prod.fst) true).toReal

/-- Oracle specification for a level-domain-separated Merkle hash function
`(level, input) ↦ digest`. -/
abbrev LevelMerkleHashSpec : OracleSpec (ℕ × List Bool) := fun _ => List Bool

/-- Auxiliary level-indexed ascension along `path` starting from digest `node` at level `lvl` and
remaining position index `pos`. -/
@[expose] def levelMerkleAscendProg (lvl : ℕ) (node : List Bool) (pos : ℕ) :
    List (List Bool) → OracleComp LevelMerkleHashSpec (List Bool)
  | [] => pure node
  | sibling :: rest => do
    let pair := if pos % 2 = 0 then pairHashInput node sibling else pairHashInput sibling node
    let parent ← OracleComp.query (spec := LevelMerkleHashSpec) (lvl + 1, pair)
    levelMerkleAscendProg (lvl + 1) parent (pos / 2) rest

/-- Level-domain-separated oracle-program reconstruction of a Merkle root from `leaf`, position
`i`, and sibling `path`: level `0` queries `(0, leaf)`, and step `k ∈ {1, ..., path.length}`
queries `(k, pair)`. -/
@[expose] def levelMerkleRootOfPathProg (leaf : List Bool) (i : ℕ) (path : List (List Bool)) :
    OracleComp LevelMerkleHashSpec (List Bool) := do
  let leafHash ← OracleComp.query (spec := LevelMerkleHashSpec) (0, leaf)
  levelMerkleAscendProg 0 leafHash i path

/-- Level-domain-separated Merkle falsification program (Section IV): reconstruct `R` from `leaf₁`
and `R'` from `leaf₂` at position `i` along the fixed sibling `path`, returning `true` iff
`R = R'`. -/
@[expose] def levelMerkleFalsificationProg (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) : OracleComp LevelMerkleHashSpec Bool := do
  let r₁ ← levelMerkleRootOfPathProg leaf₁ i path
  let r₂ ← levelMerkleRootOfPathProg leaf₂ i path
  return decide (r₁ = r₂)

/-- Falsification probability `P(R = R')` (Eq. (1)) under a level-domain-separated lazy uniform
`b`-bit random oracle `(level, input) ↦ uniformList b`, formalizing the independent per-level
collision model of Section IV for arbitrary bit length `b`, path length `m`, position `i`, and
sibling list `path`. -/
@[expose] noncomputable def levelROFalsificationProb (b : ℕ) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) : ℝ :=
  (((OracleComp.runWith
      (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b))
      (levelMerkleFalsificationProg leaf₁ leaf₂ i path)
      (fun _ => none)).map Prod.fst) true).toReal

/-! ### Section IV & V: Exact formula (3), approximate formula (4), and discrepancy -/

/-- The general stepwise falsification probability summation from Section IV (before summing the
geometric progression):
`1 / 2 ^ b + ∑ k ∈ Icc 1 m, (1 - 1 / 2 ^ b) ^ k * (1 / 2 ^ b)`. -/
@[expose] noncomputable def exactFalsificationSum (b m : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ b + ∑ k ∈ Finset.Icc 1 m, (1 - 1 / (2 : ℝ) ^ b) ^ k * (1 / (2 : ℝ) ^ b)

/-- The exact closed-form falsification probability Formula (3) of Section IV:
`P_falsification(b, m) = 1 / 2 ^ b + (1 - 1 / 2 ^ b) * (1 - (1 - 1 / 2 ^ b) ^ m)`. -/
@[expose] noncomputable def exactFalsificationProb (b m : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ b + (1 - 1 / (2 : ℝ) ^ b) * (1 - (1 - 1 / (2 : ℝ) ^ b) ^ m)

/-- The exponential approximation Formula (4) of Section IV:
`P_approx(b, m) = 1 / 2 ^ b + exp (-1 / 2 ^ b) - exp ((-m - 1) / 2 ^ b)`. -/
@[expose] noncomputable def approxFalsificationProb (b m : ℕ) : ℝ :=
  1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b) - Real.exp ((-(m : ℝ) - 1) / (2 : ℝ) ^ b)

/-- The absolute discrepancy `|P_exact(b, m) - P_approx(b, m)|` between Formulas (3) and (4),
tabulated in Section V (Table 1). -/
@[expose] noncomputable def approxDiscrepancy (b m : ℕ) : ℝ :=
  |exactFalsificationProb b m - approxFalsificationProb b m|

/-! ### Basic semantic equations -/

@[simp]
theorem merkleDupParents_nil (h : List Bool → List Bool) : merkleDupParents h [] = [] := rfl

@[simp]
theorem merkleDupParents_singleton (h : List Bool → List Bool) (x : List Bool) :
    merkleDupParents h [x] = [h (pairHashInput x x)] := rfl

@[simp]
theorem merkleDupParents_cons_cons (h : List Bool → List Bool) (x y : List Bool)
    (rest : List (List Bool)) :
    merkleDupParents h (x :: y :: rest) =
      h (pairHashInput x y) :: merkleDupParents h rest := rfl

@[simp]
theorem merkleDupLevel_zero (h : List Bool → List Bool) (leaves : List (List Bool)) :
    merkleDupLevel h leaves 0 = leaves.map h := rfl

/-- Level `j + 1` of the odd-duplicating tree is the parent layer of level `j`. -/
theorem merkleDupLevel_succ (h : List Bool → List Bool) (leaves : List (List Bool)) (j : ℕ) :
    merkleDupLevel h leaves (j + 1) = merkleDupParents h (merkleDupLevel h leaves j) := by
  rw [merkleDupLevel, Function.iterate_succ_apply', ← merkleDupLevel]

/-- The odd-duplicating Merkle root is the head of the top level `Nat.clog 2 leaves.length`. -/
theorem merkleDupRoot_eq_headD (h : List Bool → List Bool) (leaves : List (List Bool)) :
    merkleDupRoot h leaves =
      (merkleDupLevel h leaves (Nat.clog 2 leaves.length)).headD [] := rfl

/-- The upstream Merkle root is the head of the top level `Nat.clog 2 leaves.length`. -/
theorem merkleRootOfHash_eq_headD (h : List Bool → List Bool) (leaves : List (List Bool)) :
    merkleRootOfHash h leaves =
      (merkleLevel (fun _ => h) [] leaves (Nat.clog 2 leaves.length)).headD [] := rfl

/-- On an empty path, root reconstruction simply hashes the leaf. -/
@[simp]
theorem merkleRootOfPathHash_nil (h : List Bool → List Bool) (leaf : List Bool) (i : ℕ) :
    merkleRootOfPathHash h leaf i [] = h leaf := by
  simp [merkleRootOfPathHash, merkleRootOfPath, merkleInputs]

/-- Appending one sibling to a path extends `merkleRootOfPathHash` by one ordered hash step. -/
theorem merkleRootOfPathHash_concat (h : List Bool → List Bool) (leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) (sibling : List Bool) :
    merkleRootOfPathHash h leaf i (path ++ [sibling]) =
      h (if (i / 2 ^ path.length) % 2 = 0 then
          pairHashInput (merkleRootOfPathHash h leaf i path) sibling
        else
          pairHashInput sibling (merkleRootOfPathHash h leaf i path)) := by
  simpa [merkleRootOfPathHash, pairHashInput] using
    merkleRootOfPath_concat (H := fun _ => h) (k := []) leaf i path sibling

/-- Sibling index of an even position under odd-length duplication. -/
theorem merkleDupSibling_even {len pos : ℕ} (heven : pos % 2 = 0) :
    merkleDupSibling len pos = if pos + 1 < len then pos + 1 else pos := by
  simp [merkleDupSibling, heven]

/-- Sibling index of an odd position under odd-length duplication. -/
theorem merkleDupSibling_odd {len pos : ℕ} (hodd : pos % 2 = 1) :
    merkleDupSibling len pos = pos - 1 := by
  simp [merkleDupSibling, hodd]

/-- Length of `merkleDupPath` equals `Nat.clog 2 leaves.length`. -/
@[simp]
theorem length_merkleDupPath (h : List Bool → List Bool) (leaves : List (List Bool)) (i : ℕ) :
    (merkleDupPath h leaves i).length = Nat.clog 2 leaves.length := by
  simp [merkleDupPath]

/-- Entry `j` of `merkleDupPath` is the odd-duplicating sibling of `i / 2 ^ j` at level `j`. -/
theorem getElem_merkleDupPath (h : List Bool → List Bool) (leaves : List (List Bool)) (i j : ℕ)
    (hj : j < (merkleDupPath h leaves i).length) :
    (merkleDupPath h leaves i)[j] =
      (merkleDupLevel h leaves j).getD
        (merkleDupSibling (merkleDupLevel h leaves j).length (i / 2 ^ j)) [] := by
  simp [merkleDupPath]

/-- Base step of `levelMerkleAscendProg` on an empty sibling list. -/
@[simp]
theorem levelMerkleAscendProg_nil (lvl : ℕ) (node : List Bool) (pos : ℕ) :
    levelMerkleAscendProg lvl node pos [] = pure node := rfl

/-- Cons step of `levelMerkleAscendProg` querying level `lvl + 1`. -/
theorem levelMerkleAscendProg_cons (lvl : ℕ) (node : List Bool) (pos : ℕ) (sibling : List Bool)
    (rest : List (List Bool)) :
    levelMerkleAscendProg lvl node pos (sibling :: rest) =
      (OracleComp.query (spec := LevelMerkleHashSpec)
          (lvl + 1, if pos % 2 = 0 then pairHashInput node sibling
            else pairHashInput sibling node) >>=
        fun parent => levelMerkleAscendProg (lvl + 1) parent (pos / 2) rest) := rfl

/-- Every query emitted by `levelMerkleAscendProg lvl node pos path` has level at most
`lvl + path.length`. -/
theorem queriesSatisfy_levelMerkleAscendProg (lvl : ℕ) (node : List Bool) (pos : ℕ)
    (path : List (List Bool)) :
    (levelMerkleAscendProg lvl node pos path).QueriesSatisfy
      (fun q : ℕ × List Bool => q.1 ≤ lvl + path.length) := by
  induction path generalizing lvl node pos with
  | nil =>
    exact OracleComp.QueriesSatisfy.pure node
  | cons s rest ih =>
    rw [levelMerkleAscendProg_cons, List.length_cons]
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (by omega)) fun parent =>
      ?_
    have h := ih (lvl + 1) parent (pos / 2)
    exact OracleComp.QueriesSatisfy.mono h (fun q hq => by omega)

/-- Every query emitted by `levelMerkleRootOfPathProg leaf i path` has level at most
`path.length`. -/
theorem queriesSatisfy_levelMerkleRootOfPathProg (leaf : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    (levelMerkleRootOfPathProg leaf i path).QueriesSatisfy
      (fun q : ℕ × List Bool => q.1 ≤ path.length) := by
  unfold levelMerkleRootOfPathProg
  refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (Nat.zero_le _))
    fun leafHash => ?_
  simpa only [Nat.zero_add] using queriesSatisfy_levelMerkleAscendProg 0 leafHash i path

/-- Characterization of `levelROFalsificationProb` via the joint distribution of `(R, R')`. -/
theorem levelROFalsificationProb_eq_runWith_pair (b : ℕ) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    levelROFalsificationProb b leaf₁ leaf₂ i path =
      (((OracleComp.runWith
          (RandomOracle.answer (fun _ : ℕ × List Bool => uniformList b))
          (do
            let r₁ ← levelMerkleRootOfPathProg leaf₁ i path
            let r₂ ← levelMerkleRootOfPathProg leaf₂ i path
            return (r₁, r₂))
          (fun _ => none)).map fun z => decide (z.1.1 = z.1.2)) true).toReal := by
  unfold levelROFalsificationProb levelMerkleFalsificationProg
  congr 2
  simp [OracleComp.runWith_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Characterization of `singleROFalsificationProb` via the joint distribution of `(R, R')`. -/
theorem singleROFalsificationProb_eq_runWith_pair (b : ℕ) (leaf₁ leaf₂ : List Bool) (i : ℕ)
    (path : List (List Bool)) :
    singleROFalsificationProb b leaf₁ leaf₂ i path =
      (((OracleComp.runWith
          (RandomOracle.answer (fun _ : List Bool => uniformList b))
          (do
            let r₁ ← merkleRootOfPathProg leaf₁ i path
            let r₂ ← merkleRootOfPathProg leaf₂ i path
            return (r₁, r₂))
          (fun _ => none)).map fun z => decide (z.1.1 = z.1.2)) true).toReal := by
  unfold singleROFalsificationProb merkleFalsificationProg
  congr 2
  simp [OracleComp.runWith_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem levelMerkleAscendProg_concat (lvl : ℕ) (node : List Bool) (pos : ℕ)
    (path : List (List Bool)) (sibling : List Bool) :
    levelMerkleAscendProg lvl node pos (path ++ [sibling]) =
      (levelMerkleAscendProg lvl node pos path >>= fun cur =>
        let pair := if (pos / 2 ^ path.length) % 2 = 0 then
            pairHashInput cur sibling
          else
            pairHashInput sibling cur
        OracleComp.query (spec := LevelMerkleHashSpec) (lvl + path.length + 1, pair)) := by
  induction path generalizing lvl node pos with
  | nil =>
    simp [levelMerkleAscendProg]
    congr 1
    simp [Nat.div_one]
  | cons s rest ih =>
    simp only [List.cons_append, levelMerkleAscendProg, List.length_cons, bind_assoc]
    congr 1
    funext parent
    rw [ih (lvl + 1) parent (pos / 2)]
    congr 1
    funext cur
    have hdiv : pos / 2 / 2 ^ rest.length = pos / 2 ^ (rest.length + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hlvl : lvl + 1 + rest.length + 1 = lvl + (rest.length + 1) + 1 := by omega
    rw [hdiv, hlvl]

theorem levelMerkleRootOfPathProg_nil (leaf : List Bool) (i : ℕ) :
    levelMerkleRootOfPathProg leaf i [] =
      OracleComp.query (spec := LevelMerkleHashSpec) (0, leaf) := by
  simp [levelMerkleRootOfPathProg]

theorem levelMerkleRootOfPathProg_concat (leaf : List Bool) (i : ℕ) (path : List (List Bool))
    (sibling : List Bool) :
    levelMerkleRootOfPathProg leaf i (path ++ [sibling]) =
      (levelMerkleRootOfPathProg leaf i path >>= fun cur =>
        let pair := if (i / 2 ^ path.length) % 2 = 0 then
            pairHashInput cur sibling
          else
            pairHashInput sibling cur
        OracleComp.query (spec := LevelMerkleHashSpec) (path.length + 1, pair)) := by
  simp only [levelMerkleRootOfPathProg, levelMerkleAscendProg_concat, bind_assoc]
  congr 1
  funext leafHash
  congr 1
  funext cur
  rw [Nat.zero_add]

/-- Evaluating the level-domain-separated program `levelMerkleRootOfPathProg` against a
level-independent pure hash `fun (_, x) => h x` reproduces `Cslib.Crypto.merkleRootOfPath`. -/
theorem evalPure_levelMerkleRootOfPathProg (h : List Bool → List Bool) (leaf : List Bool)
    (i : ℕ) (path : List (List Bool)) :
    OracleComp.evalPure (fun p : ℕ × List Bool => h p.2)
      (levelMerkleRootOfPathProg leaf i path) =
      merkleRootOfPathHash h leaf i path := by
  induction path using List.reverseRecOn with
  | nil =>
    simp [levelMerkleRootOfPathProg_nil, merkleRootOfPathHash, merkleRootOfPath, merkleInputs]
  | append_singleton path sibling ih =>
    rw [levelMerkleRootOfPathProg_concat, OracleComp.evalPure_bind, ih, OracleComp.evalPure_query]
    simpa [merkleRootOfPathHash, pairHashInput] using
      (merkleRootOfPath_concat (H := fun _ => h) (k := []) leaf i path sibling).symm

@[simp]
theorem exactFalsificationSum_zero (b : ℕ) :
    exactFalsificationSum b 0 = 1 / (2 : ℝ) ^ b := by
  simp [exactFalsificationSum]

theorem exactFalsificationSum_succ (b m : ℕ) :
    exactFalsificationSum b (m + 1) =
      exactFalsificationSum b m + (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1) * (1 / (2 : ℝ) ^ b) := by
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
    simp
  simp only [exactFalsificationSum, hIcc, Finset.sum_insert hnotmem]
  ring

@[simp]
theorem exactFalsificationProb_zero (b : ℕ) :
    exactFalsificationProb b 0 = 1 / (2 : ℝ) ^ b := by
  simp [exactFalsificationProb]

/-- Factored form of `exactFalsificationSum` pulling the common factor `1 / 2 ^ b` outside the
sum over `k ∈ Icc 1 m`. -/
theorem exactFalsificationSum_eq_add_sum_mul (b m : ℕ) :
    exactFalsificationSum b m =
      1 / (2 : ℝ) ^ b + (∑ k ∈ Finset.Icc 1 m, (1 - 1 / (2 : ℝ) ^ b) ^ k) * (1 / (2 : ℝ) ^ b) := by
  rw [exactFalsificationSum, Finset.sum_mul]

/-- Compact complementary-probability form of Formula (3):
`exactFalsificationProb b m = 1 - (1 - 1 / 2 ^ b) ^ (m + 1)`. -/
theorem exactFalsificationProb_eq_one_sub_pow (b m : ℕ) :
    exactFalsificationProb b m = 1 - (1 - 1 / (2 : ℝ) ^ b) ^ (m + 1) := by
  rw [exactFalsificationProb, pow_succ']
  ring

@[simp]
theorem approxFalsificationProb_zero (b : ℕ) :
    approxFalsificationProb b 0 = 1 / (2 : ℝ) ^ b := by
  simp [approxFalsificationProb]

/-- Algebraic rewrite of Formula (4) expressing `exp ((-m - 1) / 2 ^ b)` as
`(exp (-1 / 2 ^ b)) ^ (m + 1)`. -/
theorem approxFalsificationProb_eq_sub_pow (b m : ℕ) :
    approxFalsificationProb b m =
      1 / (2 : ℝ) ^ b + Real.exp (-1 / (2 : ℝ) ^ b) - (Real.exp (-1 / (2 : ℝ) ^ b)) ^ (m + 1) := by
  rw [approxFalsificationProb, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

@[simp]
theorem approxDiscrepancy_zero (b : ℕ) :
    approxDiscrepancy b 0 = 0 := by
  simp [approxDiscrepancy]

/-- Symmetry characterization of `approxDiscrepancy` as `|P_approx(b, m) - P_exact(b, m)|`. -/
theorem approxDiscrepancy_eq_abs_sub (b m : ℕ) :
    approxDiscrepancy b m = |approxFalsificationProb b m - exactFalsificationProb b m| := by
  rw [approxDiscrepancy, abs_sub_comm]

/-- Nonnegativity of `approxDiscrepancy`. -/
theorem approxDiscrepancy_nonneg (b m : ℕ) : 0 ≤ approxDiscrepancy b m := by
  rw [approxDiscrepancy]
  exact abs_nonneg _

end Papers.arxiv_2404_12093
