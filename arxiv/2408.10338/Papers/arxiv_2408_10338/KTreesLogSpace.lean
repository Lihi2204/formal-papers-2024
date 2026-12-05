module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.KTreesLogSpaceBase

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import Mathlib.Tactic.Linarith

/-!
# LogSpace Colouring Extension, Node Labels, and Recognition for `k`-Trees (§4.2)

This module builds the deterministic logarithmic-space colouring extension, node-label generator,
and `k`-tree recognition predicate on top of `KTreesLogSpaceBase`:

* **Unique `(k + 1)`-colouring extension & node labelling (`kTreeVertColor`, `kTreeNodeLabelAt`,
  `kTreeColorList`)**: fuel-bounded ancestor walk in `O(log |G|)` space
  (`kTreeColorList_guarded_computableInLogSpace`).
* **Deterministic LogSpace `k`-tree recognition (`isKTreeBool`,
  `isKTreeBool_computableInLogSpace`)**: exact tree-decomposition check using `isTreeBool` and
  `treeParentIdx`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

private theorem budget_and {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

private theorem budget_or {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2) (budget_prod ha hb)

private theorem budget_not {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a : α → Bool} (ha : ComputableInSpace a encIn encBool Bs) :
    ComputableInSpace (fun x => !a x) encIn encBool Bs :=
  budget_finite (encC := encBool) Bool.not ha

private theorem budget_natPow_const {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f encIn encNat Bs) :
    ∀ m : ℕ, ComputableInSpace (fun x => (f x) ^ m) encIn encNat Bs
  | 0 => (budget_const (encB := encNat) 1).of_enc_eq fun _ => by simp
  | m + 1 => (budget_natMul (budget_natPow_const hf m) hf).of_enc_eq fun x => by
      simp [pow_succ]

/-! ### Part 3: Lemma 10 — Unique `(k + 1)`-Colouring Extension and Node Labels in `L` -/

/-- `j`-th base-`m` digit of permutation code `permCode`. -/
@[expose]
def permDigit (m permCode j : ℕ) : ℕ :=
  (permCode / m ^ j) % m

/-- Check whether `permCode` encodes a permutation of `{0, ..., m - 1}`
(digits pairwise distinct). -/
@[expose]
def permDigitsDistinctAux : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | i + 1, m, permCode, j =>
      permDigitsDistinctAux i m permCode j &&
        decide (permDigit m permCode i ≠ permDigit m permCode j)

/-- Returns `true` iff the first `n` base-`m` digits of `permCode` are pairwise distinct. -/
@[expose]
def permDigitsDistinct : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j + 1, m, permCode =>
      permDigitsDistinct j m permCode && permDigitsDistinctAux j m permCode j

/-- Returns `true` iff `permCode < m ^ m` encodes a permutation of `{0, …, m - 1}` in base `m`. -/
@[expose]
def isPermCode (m permCode : ℕ) : Bool :=
  decide (permCode < m ^ m) && permDigitsDistinct m m permCode

/-- Formula for `isPermCode m permCode`. -/
theorem isPermCode_eq (m permCode : ℕ) :
    isPermCode m permCode = (decide (permCode < m ^ m) && permDigitsDistinct m m permCode) := by
  rfl

/-- Position `j < m` of vertex index `v` inside base-`L` clique code `c`
(returning `m` if absent). -/
@[expose]
def tupleDigitPos : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | m + 1, L, c, v =>
      if tupleDigit L c m = v then m else tupleDigitPos m L c v

/-- First digit of `m₁`-tuple `c₁` NOT contained in `m₂`-tuple `c₂` (used for `gpNode \ pNode`). -/
@[expose]
def tupleUniqueDiff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | m₁ + 1, m₂, L, c₁, c₂ =>
      let d := tupleDigit L c₁ m₁
      if !tupleContains m₂ L c₂ d then d else tupleUniqueDiff m₁ m₂ L c₁ c₂

/-- Capped vertex ID `min (𝒯.vertices.getD u 0) (2 * G.vertices.length ^ (k + 1) + 2)` (equals
`𝒯.vertices.getD u 0` unconditionally when `𝒯 = kTreeCliqueTreeGraph k G`). -/
@[expose]
def kTreeVertIdCap (k : ℕ) (G 𝒯 : Graph) (u : ℕ) : ℕ :=
  min (𝒯.vertices.getD u 0) (2 * G.vertices.length ^ (k + 1) + 2)

/-- Formula for `kTreeVertIdCap k G 𝒯 u`. -/
theorem kTreeVertIdCap_eq (k : ℕ) (G 𝒯 : Graph) (u : ℕ) :
    kTreeVertIdCap k G 𝒯 u =
      min (𝒯.vertices.getD u 0) (2 * G.vertices.length ^ (k + 1) + 2) := by
  rfl

/-- Membership of vertex index `v` in the clique bag of node `u` of
`𝒯 = kTreeCliqueTreeGraph k G`. -/
@[expose]
def kTreeNodeContains (k : ℕ) (G 𝒯 : Graph) (u v : ℕ) : Bool :=
  let vid := kTreeVertIdCap k G 𝒯 u
  let L := G.vertices.length
  if vid % 2 = 0 then tupleContains (k + 1) L (vid / 2) v
  else tupleContains k L (vid / 2) v

/-- Formula for `kTreeNodeContains k G 𝒯 u v`. -/
theorem kTreeNodeContains_eq (k : ℕ) (G 𝒯 : Graph) (u v : ℕ) :
    kTreeNodeContains k G 𝒯 u v =
      (let vid := kTreeVertIdCap k G 𝒯 u
       if vid % 2 = 0 then tupleContains (k + 1) G.vertices.length (vid / 2) v
       else tupleContains k G.vertices.length (vid / 2) v) := by
  rfl

/-- Single fuel-bounded upward colour-tracing step (`main.tex:636-641`): walks `(curNode, curVert)`
toward root `r₀`, keeping the colour of `curVert` invariant. -/
@[expose]
def kTreeColorStep (k : ℕ) (G 𝒯 : Graph) (r₀ : ℕ) (st : ℕ × (ℕ × ℕ)) : Option (ℕ × (ℕ × ℕ)) :=
  let rem := st.1
  let cur := st.2.1
  let v := st.2.2
  if rem = 0 ∨ cur = r₀ then none
  else
    let p := treeParentIdx 𝒯 r₀ cur
    if kTreeNodeContains k G 𝒯 p v then
      some (rem - 1, (p, v))
    else if p = r₀ then
      none
    else
      let gp := treeParentIdx 𝒯 r₀ p
      let w := tupleUniqueDiff (k + 1) k G.vertices.length
        ((kTreeVertIdCap k G 𝒯 gp) / 2) ((kTreeVertIdCap k G 𝒯 p) / 2)
      some (rem - 1, (gp, w))

/-- Formula for `kTreeColorStep k G 𝒯 r₀ st`. -/
theorem kTreeColorStep_eq (k : ℕ) (G 𝒯 : Graph) (r₀ : ℕ) (st : ℕ × (ℕ × ℕ)) :
    kTreeColorStep k G 𝒯 r₀ st =
      (let rem := st.1; let cur := st.2.1; let v := st.2.2
       if rem = 0 ∨ cur = r₀ then none
       else
         let p := treeParentIdx 𝒯 r₀ cur
         if kTreeNodeContains k G 𝒯 p v then some (rem - 1, (p, v))
         else if p = r₀ then none
         else
           let gp := treeParentIdx 𝒯 r₀ p
           let w := tupleUniqueDiff (k + 1) k G.vertices.length
             ((kTreeVertIdCap k G 𝒯 gp) / 2) ((kTreeVertIdCap k G 𝒯 p) / 2)
           some (rem - 1, (gp, w))) := by
  rfl

/-- Fuel-bounded trajectory runner for `kTreeColorStep` (`n` steps max). -/
@[expose]
def kTreeColorTrace (k : ℕ) (G 𝒯 : Graph) (r₀ : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | rem + 1, st =>
      match kTreeColorStep k G 𝒯 r₀ (rem + 1, st) with
      | none => st
      | some (_, st') => kTreeColorTrace k G 𝒯 r₀ rem st'

/-- Base case of `kTreeColorTrace` at fuel `0`. -/
theorem kTreeColorTrace_zero (k : ℕ) (G 𝒯 : Graph) (r₀ : ℕ) (st : ℕ × ℕ) :
    kTreeColorTrace k G 𝒯 r₀ 0 st = st := by
  rfl

/-- Recursive step of `kTreeColorTrace` at fuel `rem + 1`. -/
theorem kTreeColorTrace_succ (k : ℕ) (G 𝒯 : Graph) (r₀ rem : ℕ) (st : ℕ × ℕ) :
    kTreeColorTrace k G 𝒯 r₀ (rem + 1) st =
      match kTreeColorStep k G 𝒯 r₀ (rem + 1, st) with
      | none => st
      | some (_, st') => kTreeColorTrace k G 𝒯 r₀ rem st' := by
  rfl

/-- **Lemma 10 (LogSpace colour evaluation, `main.tex:636-653`)**: colour in `{0, ..., k}` assigned
to vertex `v ∈ bag(u)` by the unique proper `(k + 1)`-colouring extending `permCode` on `r₀`. -/
@[expose]
def kTreeVertColor (k : ℕ) (G 𝒯 : Graph) (r₀ permCode u v : ℕ) : ℕ :=
  let final := kTreeColorTrace k G 𝒯 r₀ 𝒯.vertices.length (u, v)
  if final.1 = r₀ then
    let rvid := kTreeVertIdCap k G 𝒯 r₀
    let pos :=
      if rvid % 2 = 0 then tupleDigitPos (k + 1) G.vertices.length (rvid / 2) final.2
      else tupleDigitPos k G.vertices.length (rvid / 2) final.2
    if pos < k + 1 then permDigit (k + 1) permCode pos else 0
  else
    permDigit (k + 1) permCode k

/-- Formula for `kTreeVertColor k G 𝒯 r₀ permCode u v`. -/
theorem kTreeVertColor_eq (k : ℕ) (G 𝒯 : Graph) (r₀ permCode u v : ℕ) :
    kTreeVertColor k G 𝒯 r₀ permCode u v =
      (let final := kTreeColorTrace k G 𝒯 r₀ 𝒯.vertices.length (u, v)
       if final.1 = r₀ then
         let rvid := kTreeVertIdCap k G 𝒯 r₀
         let pos :=
           if rvid % 2 = 0 then tupleDigitPos (k + 1) G.vertices.length (rvid / 2) final.2
           else tupleDigitPos k G.vertices.length (rvid / 2) final.2
         if pos < k + 1 then permDigit (k + 1) permCode pos else 0
       else permDigit (k + 1) permCode k) := by
  rfl

/-- Check whether color `c` appears among the colours of the `m` vertices in `k`-clique `u`. -/
@[expose]
def kTreeCliqueUsesColor : ℕ → ℕ → Graph → Graph → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | m + 1, k, G, 𝒯, r₀, permCode, u, c =>
      let vid := kTreeVertIdCap k G 𝒯 u
      let d := tupleDigit G.vertices.length (vid / 2) m
      kTreeCliqueUsesColor m k G 𝒯 r₀ permCode u c ||
        decide (kTreeVertColor k G 𝒯 r₀ permCode u d = c)

/-- Base case of `kTreeCliqueUsesColor` at `0`. -/
theorem kTreeCliqueUsesColor_zero (k : ℕ) (G 𝒯 : Graph) (r₀ permCode u c : ℕ) :
    kTreeCliqueUsesColor 0 k G 𝒯 r₀ permCode u c = false := by
  rfl

/-- Recursive step of `kTreeCliqueUsesColor` at `m + 1`. -/
theorem kTreeCliqueUsesColor_succ (m k : ℕ) (G 𝒯 : Graph) (r₀ permCode u c : ℕ) :
    kTreeCliqueUsesColor (m + 1) k G 𝒯 r₀ permCode u c =
      (let vid := kTreeVertIdCap k G 𝒯 u
       let d := tupleDigit G.vertices.length (vid / 2) m
       kTreeCliqueUsesColor m k G 𝒯 r₀ permCode u c ||
         decide (kTreeVertColor k G 𝒯 r₀ permCode u d = c)) := by
  rfl

/-- Find the unique missing colour `< bound` not used on `k`-clique `u`. -/
@[expose]
def kTreeMissingColorSearch : ℕ → ℕ → Graph → Graph → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, _ => 0
  | c + 1, k, G, 𝒯, r₀, permCode, u =>
      if !kTreeCliqueUsesColor k k G 𝒯 r₀ permCode u c then c
      else kTreeMissingColorSearch c k G 𝒯 r₀ permCode u

/-- Base case of `kTreeMissingColorSearch` at `0`. -/
theorem kTreeMissingColorSearch_zero (k : ℕ) (G 𝒯 : Graph) (r₀ permCode u : ℕ) :
    kTreeMissingColorSearch 0 k G 𝒯 r₀ permCode u = 0 := by
  rfl

/-- Recursive step of `kTreeMissingColorSearch` at `c + 1`. -/
theorem kTreeMissingColorSearch_succ (c k : ℕ) (G 𝒯 : Graph) (r₀ permCode u : ℕ) :
    kTreeMissingColorSearch (c + 1) k G 𝒯 r₀ permCode u =
      if !kTreeCliqueUsesColor k k G 𝒯 r₀ permCode u c then c
      else kTreeMissingColorSearch c k G 𝒯 r₀ permCode u := by
  rfl

/-- Node label of vertex `u` in `𝒯` (`k + 1` for `(k + 1)`-cliques; missing colour `< k + 1` for
`k`-cliques; matches `kTreeNodeLabel` in `KTreesCore`). -/
@[expose]
def kTreeNodeLabelAt (k : ℕ) (G 𝒯 : Graph) (r₀ permCode u : ℕ) : ℕ :=
  if (kTreeVertIdCap k G 𝒯 u) % 2 = 0 then k + 1
  else kTreeMissingColorSearch (k + 1) k G 𝒯 r₀ permCode u

/-- Formula for `kTreeNodeLabelAt k G 𝒯 r₀ permCode u`. -/
theorem kTreeNodeLabelAt_eq (k : ℕ) (G 𝒯 : Graph) (r₀ permCode u : ℕ) :
    kTreeNodeLabelAt k G 𝒯 r₀ permCode u =
      if (kTreeVertIdCap k G 𝒯 u) % 2 = 0 then k + 1
      else kTreeMissingColorSearch (k + 1) k G 𝒯 r₀ permCode u := by
  rfl

/-- Full node-label list aligned with `(kTreeCliqueTreeGraph k G).vertices` for permutation code
`permCode`. -/
@[expose]
def kTreeColorList (k : ℕ) (G : Graph) (permCode : ℕ) : List ℕ :=
  let 𝒯 := kTreeCliqueTreeGraph k G
  let r₀ := treeCenterIdx 𝒯
  (List.range 𝒯.vertices.length).map (kTreeNodeLabelAt k G 𝒯 r₀ permCode)

/-- Formula for `kTreeColorList k G permCode`. -/
theorem kTreeColorList_eq (k : ℕ) (G : Graph) (permCode : ℕ) :
    kTreeColorList k G permCode =
      (let 𝒯 := kTreeCliqueTreeGraph k G
       let r₀ := treeCenterIdx 𝒯
       (List.range 𝒯.vertices.length).map (kTreeNodeLabelAt k G 𝒯 r₀ permCode)) := by
  rfl

private theorem budget_tupleDigitPos {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fL fc fv : α → ℕ} (hL : ComputableInSpace fL encA encNat S)
    (hc : ComputableInSpace fc encA encNat S)
    (hv : ComputableInSpace fv encA encNat S) :
    ∀ m : ℕ, ComputableInSpace (fun x => tupleDigitPos m (fL x) (fc x) (fv x)) encA encNat S
  | 0 => budget_const 0
  | m + 1 =>
      (budget_ite (budget_natEq (budget_tupleDigit hL hc m) hv) (budget_const m)
        (budget_tupleDigitPos hL hc hv m)).of_enc_eq fun x => by
        by_cases h : tupleDigit (fL x) (fc x) m = fv x <;> simp [tupleDigitPos, h]

private theorem budget_tupleUniqueDiff {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fL fc₁ fc₂ : α → ℕ} (hL : ComputableInSpace fL encA encNat S)
    (hc₁ : ComputableInSpace fc₁ encA encNat S)
    (hc₂ : ComputableInSpace fc₂ encA encNat S) :
    ∀ m₁ m₂ : ℕ,
      ComputableInSpace (fun x => tupleUniqueDiff m₁ m₂ (fL x) (fc₁ x) (fc₂ x)) encA encNat S
  | 0, _ => budget_const 0
  | m₁ + 1, m₂ =>
      (budget_ite (budget_not (budget_tupleContains hL hc₂ (budget_tupleDigit hL hc₁ m₁) m₂))
        (budget_tupleDigit hL hc₁ m₁)
        (budget_tupleUniqueDiff hL hc₁ hc₂ m₁ m₂)).of_enc_eq fun x => by
        cases h : tupleContains m₂ (fL x) (fc₂ x) (tupleDigit (fL x) (fc₁ x) m₁) <;>
          simp [tupleUniqueDiff, h]

private theorem budget_permDigit {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fp : α → ℕ} (m : ℕ) (hp : ComputableInSpace fp encA encNat S) (j : ℕ) :
    ComputableInSpace (fun x => permDigit m (fp x) j) encA encNat S :=
  budget_natMod (budget_natDiv hp (budget_const (m ^ j))) (budget_const m)

private theorem budget_permDigit_dyn {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fp fj : α → ℕ} (m : ℕ) (hp : ComputableInSpace fp encA encNat S)
    (hj : ComputableInSpace fj encA encNat S) :
    ∀ bound : ℕ,
      ComputableInSpace
        (fun x => if fj x < bound then permDigit m (fp x) (fj x) else 0)
        encA encNat S
  | 0 => (budget_const (encB := encNat) 0).of_enc_eq fun _ => by simp
  | b + 1 =>
      (budget_ite (budget_natEq hj (budget_const b)) (budget_permDigit m hp b)
        (budget_permDigit_dyn m hp hj b)).of_enc_eq fun x => by
        by_cases h1 : fj x = b
        · simp [h1]
        · by_cases h2 : fj x < b
          · simp [h1, h2, show fj x < b + 1 by omega]
          · simp [h1, h2, show ¬(fj x < b + 1) by omega]

private theorem budget_permDigitsDistinctAux {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fp : α → ℕ} (m : ℕ) (hp : ComputableInSpace fp encA encNat S) (j : ℕ) :
    ∀ i : ℕ, ComputableInSpace (fun x => permDigitsDistinctAux i m (fp x) j) encA encBool S
  | 0 => budget_const true
  | i + 1 => budget_and (budget_permDigitsDistinctAux m hp j i)
      ((budget_not (budget_natEq (budget_permDigit m hp i) (budget_permDigit m hp j))).of_enc_eq
        fun x => by by_cases h : permDigit m (fp x) i = permDigit m (fp x) j <;> simp [h])

private theorem budget_permDigitsDistinct {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fp : α → ℕ} (m : ℕ) (hp : ComputableInSpace fp encA encNat S) :
    ∀ j : ℕ, ComputableInSpace (fun x => permDigitsDistinct j m (fp x)) encA encBool S
  | 0 => budget_const true
  | j + 1 => budget_and (budget_permDigitsDistinct m hp j)
      (budget_permDigitsDistinctAux m hp j j)

/-- Checking `isPermCode m p` is computable in space `O(|p|)` for fixed `m`. -/
theorem budget_isPermCode {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fp : α → ℕ} (m : ℕ) (hp : ComputableInSpace fp encA encNat S) :
    ComputableInSpace (fun x => isPermCode m (fp x)) encA encBool S :=
  budget_and (budget_natLt hp (budget_const (m ^ m))) (budget_permDigitsDistinct m hp m)

private theorem kTreeVertIdCap_inSpace (k : ℕ) :
    ComputableInSpace (fun p : ℕ × (Graph × Graph) => kTreeVertIdCap k p.2.1 p.2.2 p.1)
      (encPair encNat (encPair encGraph encGraph)) encNat
      fun p => (encNat p.1).length + Nat.log2 (encPair encGraph encGraph p.2).length := by
  let encGG := encPair encGraph encGraph
  let encP := encPair encNat encGG
  let S : ℕ × (Graph × Graph) → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGG p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP : (fun p : ℕ × (Graph × Graph) => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGG p; dsimp only [encP, S]; omega⟩
  have hLG : ComputableInSpace (fun p : ℕ × (Graph × Graph) => p.2.1.vertices.length)
      encP encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP
      ⟨cv, fun p => by
        have h1 := hcv p.2.1
        have h2 : Nat.log2 (encGraph p.2.1).length ≤ Nat.log2 (encGG p.2).length :=
          nat_log2_mono (by dsimp only [encGG]; simp only [length_encPair]; omega)
        dsimp only [S]; nlinarith⟩
  have hB := budget_natAdd (budget_natMul (budget_const 2) (budget_natPow_const hLG (k + 1)))
    (budget_const 2)
  have hget : ComputableInLogSpace (fun p : ℕ × (Graph × Graph) => p.2.2.vertices.getD p.1 0)
      encP encNat :=
    graphVertGetD_computableInLogSpace.comp'
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encGraph encGraph).comp' (ComputableInLogSpace.snd _ _)))
  exact natMinBound_inSpace hget hB hlogP

private theorem lift_kTreeVertIdCap {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gGG : α → Graph × Graph} {fu : α → ℕ} (k : ℕ)
    (hgGG : ComputableInLogSpace gGG encA (encPair encGraph encGraph))
    (hlogGG : (fun x => Nat.log2 (encPair encGraph encGraph (gGG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hu : ComputableInSpace fu encA encNat S) :
    ComputableInSpace (fun x => kTreeVertIdCap k (gGG x).1 (gGG x).2 (fu x)) encA encNat S := by
  obtain ⟨cG, hcG⟩ := hlogGG
  obtain ⟨cA, hcA⟩ := hlogA
  exact (ComputableInSpace.bindWith (Sg := S) hu
    (((kTreeVertIdCap_inSpace k).comp_logSpace_context
      (f := fun q : ℕ × α => (q.1, gGG q.2))
      (S := fun x => (cG + cA + 2) * (S x + 1))
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        (hgGG.comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun q => by
        have h1 := hcG q.2
        have h2 : cG * (S q.2 + 1) ≤ (cG + cA + 2) * (S q.2 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only at h1 ⊢; omega⟩
      (fun x => by
        have h1 := hcA x
        have h2 : cA * (S x + 1) ≤ (cG + cA + 2) * (S x + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only at h1 ⊢; omega)).weaken ⟨cG + cA + 4, fun q => by
          dsimp only; nlinarith⟩)).weaken
    ⟨2 * cA + 8, fun x => by
      have h1 := hcA x
      have h2 : (2 * cA + 8) * (S x + 1) = 2 * (cA * (S x + 1)) + 8 * (S x + 1) := by ring
      dsimp only at h1 ⊢; omega⟩

private theorem lift_treeParentIdx {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gT : α → Graph} {fr fu : α → ℕ}
    (hgT : ComputableInLogSpace gT encA encGraph)
    (hlogT : (fun x => Nat.log2 (encGraph (gT x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hr : ComputableInSpace fr encA encNat S)
    (hu : ComputableInSpace fu encA encNat S) :
    ComputableInSpace (fun x => treeParentIdx (gT x) (fr x) (fu x)) encA encNat S := by
  obtain ⟨cT, hcT⟩ := hlogT
  obtain ⟨cA, hcA⟩ := hlogA
  exact (ComputableInSpace.bindWith (Sg := S) (budget_prod hr hu)
    ((treeParentIdx_inSpace.comp_logSpace_context
      (f := fun q : (ℕ × ℕ) × α => (q.1, gT q.2))
      (S := fun x => (cT + cA + 2) * (S x + 1))
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        (hgT.comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun q => by
        have h1 := hcT q.2
        have h2 : cT * (S q.2 + 1) ≤ (cT + cA + 2) * (S q.2 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only at h1 ⊢; omega⟩
      (fun x => by
        have h1 := hcA x
        have h2 : cA * (S x + 1) ≤ (cT + cA + 2) * (S x + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only at h1 ⊢; omega)).weaken ⟨cT + cA + 4, fun q => by
          dsimp only; nlinarith⟩)).weaken
    ⟨2 * cA + 8, fun x => by
      have h1 := hcA x
      have h2 : (2 * cA + 8) * (S x + 1) = 2 * (cA * (S x + 1)) + 8 * (S x + 1) := by ring
      dsimp only at h1 ⊢; omega⟩

private theorem budget_kTreeNodeContains {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gGG : α → Graph × Graph} {fu fv : α → ℕ} (k : ℕ)
    (hgGG : ComputableInLogSpace gGG encA (encPair encGraph encGraph))
    (hlogGG : (fun x => Nat.log2 (encPair encGraph encGraph (gGG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hLG : ComputableInSpace (fun x => (gGG x).1.vertices.length) encA encNat S)
    (hu : ComputableInSpace fu encA encNat S)
    (hv : ComputableInSpace fv encA encNat S) :
    ComputableInSpace (fun x => kTreeNodeContains k (gGG x).1 (gGG x).2 (fu x) (fv x))
      encA encBool S := by
  have hvid := lift_kTreeVertIdCap k hgGG hlogGG hlogA hu
  have hhalf := budget_natDiv hvid (budget_const 2)
  refine (budget_ite (budget_natEq (budget_natMod hvid (budget_const 2)) (budget_const 0))
    (budget_tupleContains hLG hhalf hv (k + 1))
    (budget_tupleContains hLG hhalf hv k)).of_enc_eq fun x => ?_
  unfold kTreeNodeContains
  by_cases h : kTreeVertIdCap k (gGG x).1 (gGG x).2 (fu x) % 2 = 0 <;> simp [h]

private theorem tupleUniqueDiff_le_max {m₁ m₂ L c₁ c₂ : ℕ} :
    tupleUniqueDiff m₁ m₂ L c₁ c₂ ≤ max L c₁ := by
  induction m₁ with
  | zero => exact Nat.zero_le _
  | succ m₁ ih =>
    unfold tupleUniqueDiff
    dsimp only
    split_ifs
    · rw [tupleDigit_eq]
      rcases Nat.eq_zero_or_pos L with rfl | hpos
      · simp only [Nat.mod_zero]
        exact (Nat.div_le_self _ _).trans (le_max_right _ _)
      · exact (Nat.mod_lt _ hpos).le.trans (le_max_left _ _)
    · exact ih

private theorem tupleUniqueDiff_kTreeCap_le {k : ℕ} {G 𝒯 : Graph} {u p : ℕ} :
    tupleUniqueDiff (k + 1) k G.vertices.length
      (kTreeVertIdCap k G 𝒯 u / 2) (kTreeVertIdCap k G 𝒯 p / 2) ≤ G.vertices.length + 1 := by
  rcases Nat.eq_zero_or_pos G.vertices.length with h0 | hpos
  · have hcap : kTreeVertIdCap k G 𝒯 u ≤ 2 := by
      unfold kTreeVertIdCap
      refine (min_le_right _ _).trans ?_
      rw [h0, zero_pow (Nat.succ_ne_zero k)]
      omega
    have hle := @tupleUniqueDiff_le_max (k + 1) k 0 (kTreeVertIdCap k G 𝒯 u / 2)
      (kTreeVertIdCap k G 𝒯 p / 2)
    rw [h0]
    omega
  · have hind : ∀ m₁, tupleUniqueDiff m₁ k G.vertices.length
        (kTreeVertIdCap k G 𝒯 u / 2) (kTreeVertIdCap k G 𝒯 p / 2) ≤ G.vertices.length := by
      intro m₁
      induction m₁ with
      | zero => exact Nat.zero_le _
      | succ m₁ ih =>
        unfold tupleUniqueDiff; dsimp only; split_ifs
        · exact (Nat.mod_lt _ hpos).le
        · exact ih
    exact (hind (k + 1)).trans (Nat.le_succ _)

private theorem treeParentIdx_le_max (𝒯 : Graph) (r u : ℕ) :
    treeParentIdx 𝒯 r u ≤ max r 𝒯.vertices.length := by
  rw [treeParentIdx_eq]
  split_ifs
  · exact le_max_left _ _
  · cases hf : ((List.range 𝒯.vertices.length).find? fun p =>
        graphIsFirstVert 𝒯 p && graphAdjIdx 𝒯 u p &&
          treeEdgeTourContains 𝒯 u p r) with
    | none => simp
    | some p =>
      have hp := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]
      exact hp.le.trans (le_max_right _ _)

/-- Computing `kTreeVertColor k G 𝒯 r₀ permCode u v` on the combined context uses space
`O(|u| + |v| + |r₀| + |permCode| + log |G| + log |𝒯|)`. -/
private theorem kTreeVertColor_inSpace (k : ℕ) :
    ComputableInSpace
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) =>
        kTreeVertColor k p.2.1 p.2.2 p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2)
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encPair encGraph encGraph))
      encNat
      fun p => (encPair (encPair encNat encNat) (encPair encNat encNat) p.1).length +
        Nat.log2 (encPair encGraph encGraph p.2).length := by
  let encA := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encGG := encPair encGraph encGraph
  let encP := encPair encA encGG
  let encSt := encPair encNat (encPair encNat encNat)
  let S₁ : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) → ℕ :=
    fun p => (encA p.1).length + Nat.log2 (encGG p.2).length
  let S₂ : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) → ℕ :=
    fun q => (encSt q.1).length + S₁ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG_GG (gg : Graph × Graph) :
      Nat.log2 (encGraph gg.1).length ≤ Nat.log2 (encGG gg).length :=
    nat_log2_mono (by dsimp only [encGG]; simp only [length_encPair]; omega)
  have hlogT_GG (gg : Graph × Graph) :
      Nat.log2 (encGraph gg.2).length ≤ Nat.log2 (encGG gg).length :=
    nat_log2_mono (by dsimp only [encGG]; simp only [length_encPair]; omega)
  have hlogP₁ : (fun p => Nat.log2 (encP p).length) ≼ S₁ :=
    ⟨4, fun p => by have := log2_encPair_le encA encGG p; dsimp only [encP, S₁]; omega⟩
  have hlogP₂ : (fun q => Nat.log2 (encPair encSt encP q).length) ≼ S₂ :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encSt encP q
      have h2 := log2_encPair_le encA encGG q.2
      dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hr₀₁ : ComputableInSpace (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) => p.1.1.1)
      encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.fst _ _).comp' (ComputableInLogSpace.fst _ _))) hlogP₁
      ⟨1, fun p => by dsimp only [encA, S₁]; simp only [length_encPair]; omega⟩
  have hperm₁ : ComputableInSpace (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) => p.1.1.2)
      encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.fst _ _).comp' (ComputableInLogSpace.fst _ _))) hlogP₁
      ⟨1, fun p => by dsimp only [encA, S₁]; simp only [length_encPair]; omega⟩
  have hu₁ : ComputableInSpace (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) => p.1.2.1)
      encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))) hlogP₁
      ⟨1, fun p => by dsimp only [encA, S₁]; simp only [length_encPair]; omega⟩
  have hv₁ : ComputableInSpace (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) => p.1.2.2)
      encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.fst _ _))) hlogP₁
      ⟨1, fun p => by dsimp only [encA, S₁]; simp only [length_encPair]; omega⟩
  have hLG₁ : ComputableInSpace (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) =>
      p.2.1.vertices.length) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₁
      ⟨cv, fun p => by have := hcv p.2.1; have := hlogG_GG p.2; dsimp only [S₁]; nlinarith⟩
  have hLT₁ : ComputableInSpace (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) =>
      p.2.2.vertices.length) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd encGraph encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₁
      ⟨cv, fun p => by have := hcv p.2.2; have := hlogT_GG p.2; dsimp only [S₁]; nlinarith⟩
  -- Step function `kTreeColorStep` in `S₂`
  have hreg₂ : ComputableInSpace (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) =>
      q.1) (encPair encSt encP) encSt S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have hrem₂ := fst' hreg₂
  have hcur₂ := fst' (snd' hreg₂)
  have hv₂ := snd' (snd' hreg₂)
  have hr₀₂ : ComputableInSpace (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) =>
      q.2.1.1.1) (encPair encSt encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.fst _ _).comp'
          ((ComputableInLogSpace.fst encA encGG).comp' (ComputableInLogSpace.snd _ _)))) hlogP₂
      ⟨1, fun q => by dsimp only [encA, S₁, S₂]; simp only [length_encPair]; omega⟩
  have hgGG₂ : ComputableInLogSpace
      (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) => q.2.2)
      (encPair encSt encP) encGG :=
    (ComputableInLogSpace.snd encA encGG).comp' (ComputableInLogSpace.snd _ _)
  have hgT₂ : ComputableInLogSpace
      (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) => q.2.2.2)
      (encPair encSt encP) encGraph :=
    (ComputableInLogSpace.snd encGraph encGraph).comp' hgGG₂
  have hlogGG₂ : (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) =>
      Nat.log2 (encGG q.2.2).length) ≼ S₂ :=
    ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hlogT₂ : (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) =>
      Nat.log2 (encGraph q.2.2.2).length) ≼ S₂ :=
    ⟨1, fun q => by have := hlogT_GG q.2.2; dsimp only [S₁, S₂]; omega⟩
  have hLG₂ : ComputableInSpace
      (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) => q.2.2.1.vertices.length)
      (encPair encSt encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph encGraph).comp' hgGG₂)) hlogP₂
      ⟨cv, fun q => by have := hcv q.2.2.1; have := hlogG_GG q.2.2; dsimp only [S₁, S₂]; nlinarith⟩
  have hp₂ := lift_treeParentIdx hgT₂ hlogT₂ hlogP₂ hr₀₂ hcur₂
  have hgp₂ := lift_treeParentIdx hgT₂ hlogT₂ hlogP₂ hr₀₂ hp₂
  have hcont₂ := budget_kTreeNodeContains k hgGG₂ hlogGG₂ hlogP₂ hLG₂ hp₂ hv₂
  have hvidGP₂ := lift_kTreeVertIdCap k hgGG₂ hlogGG₂ hlogP₂ hgp₂
  have hvidP₂ := lift_kTreeVertIdCap k hgGG₂ hlogGG₂ hlogP₂ hp₂
  have hw₂ := budget_tupleUniqueDiff hLG₂ (budget_natDiv hvidGP₂ (budget_const 2))
    (budget_natDiv hvidP₂ (budget_const 2)) (k + 1) k
  have hstep : ComputableInSpace
      (fun q : (ℕ × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph)) =>
        kTreeColorStep k q.2.2.1 q.2.2.2 q.2.1.1.1 q.1)
      (encPair encSt encP) (encOption encSt) S₂ := by
    refine (budget_ite (budget_or (budget_natEq hrem₂ (budget_const 0)) (budget_natEq hcur₂ hr₀₂))
      (budget_const (encB := encOption encSt) none)
      (budget_ite hcont₂
        (budget_optionSome (budget_prod (budget_natPred hrem₂) (budget_prod hp₂ hv₂)))
        (budget_ite (budget_natEq hp₂ hr₀₂)
          (budget_const (encB := encOption encSt) none)
          (budget_optionSome
            (budget_prod (budget_natPred hrem₂) (budget_prod hgp₂ hw₂)))))).of_enc_eq
      fun q => ?_
    unfold kTreeColorStep
    by_cases h1 : q.1.1 = 0 ∨ q.1.2.1 = q.2.1.1.1
    · rcases h1 with h | h <;> simp [h]
    · push Not at h1
      simp only [h1.1, h1.2, or_self, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      cases hc : kTreeNodeContains k q.2.2.1 q.2.2.2 (treeParentIdx q.2.2.2 q.2.1.1.1 q.1.2.1)
        q.1.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : treeParentIdx q.2.2.2 q.2.1.1.1 q.1.2.1 = q.2.1.1.1 <;> simp [h2]
      · simp
  -- Fuel-bounded trajectory lemma
  have htraj_ex : ∀ p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph),
      ∃ (N : ℕ) (traj : ℕ → ℕ × (ℕ × ℕ)),
        traj 0 = (p.2.2.vertices.length, (p.1.2.1, p.1.2.2)) ∧
        (∀ j < N, kTreeColorStep k p.2.1 p.2.2 p.1.1.1 (traj j) = some (traj (j + 1))) ∧
        kTreeColorStep k p.2.1 p.2.2 p.1.1.1 (traj N) = none ∧
        (traj N).2 = kTreeColorTrace k p.2.1 p.2.2 p.1.1.1 p.2.2.vertices.length (p.1.2.1,
          p.1.2.2) ∧
        (∀ j ≤ N, (traj j).1 ≤ p.2.2.vertices.length ∧
          (traj j).2.1 ≤ max (max p.1.1.1 p.1.2.1) p.2.2.vertices.length ∧
          (traj j).2.2 ≤ max p.1.2.2 (p.2.1.vertices.length + 1)) := by
    intro p
    have hind : ∀ (rem : ℕ) (st : ℕ × ℕ),
        rem ≤ p.2.2.vertices.length →
        st.1 ≤ max (max p.1.1.1 p.1.2.1) p.2.2.vertices.length →
        st.2 ≤ max p.1.2.2 (p.2.1.vertices.length + 1) →
        ∃ (N : ℕ) (traj : ℕ → ℕ × (ℕ × ℕ)),
          traj 0 = (rem, st) ∧
          (∀ j < N, kTreeColorStep k p.2.1 p.2.2 p.1.1.1 (traj j) = some (traj (j + 1))) ∧
          kTreeColorStep k p.2.1 p.2.2 p.1.1.1 (traj N) = none ∧
          (traj N).2 = kTreeColorTrace k p.2.1 p.2.2 p.1.1.1 rem st ∧
          (∀ j ≤ N, (traj j).1 ≤ p.2.2.vertices.length ∧
            (traj j).2.1 ≤ max (max p.1.1.1 p.1.2.1) p.2.2.vertices.length ∧
            (traj j).2.2 ≤ max p.1.2.2 (p.2.1.vertices.length + 1)) := by
      intro rem
      induction rem with
      | zero =>
        intro st hrem h1 h2
        exact ⟨0, fun _ => (0, st), rfl, fun _ h => by omega, by simp [kTreeColorStep], rfl,
          fun _ _ => ⟨hrem, h1, h2⟩⟩
      | succ rem ih =>
        intro st hrem h1 h2
        cases hs : kTreeColorStep k p.2.1 p.2.2 p.1.1.1 (rem + 1, st) with
        | none =>
          refine ⟨0, fun _ => (rem + 1, st), rfl, fun _ h => by omega, hs, ?_,
            fun _ _ => ⟨hrem, h1, h2⟩⟩
          simp [kTreeColorTrace, hs]
        | some nxt =>
          have hnxt_spec : nxt.1 = rem ∧
              nxt.2.1 ≤ max (max p.1.1.1 p.1.2.1) p.2.2.vertices.length ∧
              nxt.2.2 ≤ max p.1.2.2 (p.2.1.vertices.length + 1) := by
            unfold kTreeColorStep at hs
            dsimp only at hs
            by_cases hstop : st.1 = p.1.1.1
            · simp [hstop] at hs
            · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, hstop,
                ↓reduceIte] at hs
              by_cases hcont : kTreeNodeContains k p.2.1 p.2.2
                  (treeParentIdx p.2.2 p.1.1.1 st.1) st.2 = true
              · simp only [hcont, ↓reduceIte, Option.some.injEq] at hs
                subst hs
                dsimp only
                have hpar := treeParentIdx_le_max p.2.2 p.1.1.1 st.1
                exact ⟨by omega, by omega, h2⟩
              · simp only [hcont, Bool.false_eq_true, ↓reduceIte] at hs
                by_cases hpr : treeParentIdx p.2.2 p.1.1.1 st.1 = p.1.1.1
                · simp [hpr] at hs
                · simp only [hpr, ↓reduceIte, Option.some.injEq] at hs
                  subst hs
                  dsimp only
                  have hpar :=
                    treeParentIdx_le_max p.2.2 p.1.1.1 (treeParentIdx p.2.2 p.1.1.1 st.1)
                  have hw := @tupleUniqueDiff_kTreeCap_le k p.2.1 p.2.2
                    (treeParentIdx p.2.2 p.1.1.1 (treeParentIdx p.2.2 p.1.1.1 st.1))
                    (treeParentIdx p.2.2 p.1.1.1 st.1)
                  exact ⟨by omega, by omega, hw.trans (le_max_right _ _)⟩
          obtain ⟨N', traj', h0', hst', hstop', hval', hbd'⟩ :=
            ih nxt.2 (by omega) hnxt_spec.2.1 hnxt_spec.2.2
          refine ⟨N' + 1, fun j => match j with | 0 => (rem + 1, st) | j + 1 => traj' j, rfl,
            fun j hj => ?_, hstop', ?_, fun j hj => ?_⟩
          · cases j with
            | zero =>
              have hpair : traj' 0 = nxt := by rw [h0', ← hnxt_spec.1]
              dsimp only; rw [hpair]; exact hs
            | succ j => exact hst' j (by omega)
          · simp only [kTreeColorTrace, hs]; exact hval'
          · cases j with
            | zero => exact ⟨hrem, h1, h2⟩
            | succ j => exact hbd' j (by omega)
    exact hind p.2.2.vertices.length (p.1.2.1, p.1.2.2) le_rfl
      ((le_max_right _ _).trans (le_max_left _ _)) (le_max_left _ _)
  choose N traj h0 hst hstop hval hbd using htraj_ex
  have hinit := budget_prod hLT₁ (budget_prod hu₁ hv₁)
  have hloop := ComputableInSpace.loopWith (S := S₁) traj N hinit hstep h0 hst hstop
    (B := fun p => (16 * cv + 24) * (S₁ p + 1))
    (fun p j hj => by
      obtain ⟨hrem, hcur, hv⟩ := hbd p j hj
      have hlen_rem : (encNat (traj p j).1).length ≤ cv * (Nat.log2 (encGG p.2).length + 1) := by
        have h1 := length_encNat_mono hrem
        have h2 := hcv p.2.2
        have h3 := hlogT_GG p.2
        nlinarith
      have hlen_cur : (encNat (traj p j).2.1).length ≤
          (encA p.1).length + cv * (Nat.log2 (encGG p.2).length + 1) := by
        have hr_le : (encNat p.1.1.1).length ≤ (encA p.1).length := by
          dsimp only [encA]; simp only [length_encPair]; omega
        have hu_le : (encNat p.1.2.1).length ≤ (encA p.1).length := by
          dsimp only [encA]; simp only [length_encPair]; omega
        rcases le_max_iff.mp hcur with h | h
        · rcases le_max_iff.mp h with hr | hu
          · exact ((length_encNat_mono hr).trans hr_le).trans (Nat.le_add_right _ _)
          · exact ((length_encNat_mono hu).trans hu_le).trans (Nat.le_add_right _ _)
        · have h1 := length_encNat_mono h
          have h2 := hcv p.2.2
          have h3 := hlogT_GG p.2
          nlinarith
      have hlen_v : (encNat (traj p j).2.2).length ≤
          (encA p.1).length + cv * (Nat.log2 (encGG p.2).length + 1) + 1 := by
        have hv_le : (encNat p.1.2.2).length ≤ (encA p.1).length := by
          dsimp only [encA]; simp only [length_encPair]; omega
        rcases le_max_iff.mp hv with h | h
        · have := (length_encNat_mono h).trans hv_le; omega
        · have h1 := length_encNat_mono h
          have hsucc : (encNat (p.2.1.vertices.length + 1)).length ≤
              (encNat p.2.1.vertices.length).length + 1 := by
            rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len,
              Nat.size_le]
            have := Nat.lt_size_self p.2.1.vertices.length
            rw [pow_succ]; omega
          have h2 := hcv p.2.1
          have h3 := hlogG_GG p.2
          nlinarith
      have hst_len : (encSt (traj p j)).length =
          2 * (encNat (traj p j).1).length + 1 +
            (2 * (encNat (traj p j).2.1).length + 1 + (encNat (traj p j).2.2).length) := by
        dsimp only [encSt]; simp only [length_encPair]
      have hmul : (16 * cv + 24) * (S₁ p + 1) = 16 * (cv * (S₁ p + 1)) + 24 * (S₁ p + 1) := by ring
      have hcv_le : cv * (Nat.log2 (encGG p.2).length + 1) ≤ cv * (S₁ p + 1) :=
        Nat.mul_le_mul_left cv (by dsimp only [S₁]; omega)
      dsimp only [S₂]
      rw [hst_len]
      dsimp only [S₁] at hmul hcv_le ⊢
      omega)
  have hfinal : ComputableInSpace
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) =>
        kTreeColorTrace k p.2.1 p.2.2 p.1.1.1 p.2.2.vertices.length (p.1.2.1, p.1.2.2))
      encP (encPair encNat encNat) S₁ :=
    ((snd' hloop).of_enc_eq fun p => by rw [hval p]).weaken
      ⟨16 * cv + 32, fun p => by
        have hlog := log2_encPair_le encA encGG p
        have h1 : (16 * cv + 32) * (S₁ p + 1) = (16 * cv + 24) * (S₁ p + 1) + 8 * (S₁ p + 1) := by
          ring
        dsimp only [encP, S₁] at hlog h1 ⊢; omega⟩
  have hfinNode := fst' hfinal
  have hfinVert := snd' hfinal
  have hgGG₁ : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) => p.2) encP encGG :=
    ComputableInLogSpace.snd _ _
  have hlogGG₁ : (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (Graph × Graph) =>
      Nat.log2 (encGG p.2).length) ≼ S₁ :=
    ⟨1, fun _ => by dsimp only [S₁]; omega⟩
  have hrvid := lift_kTreeVertIdCap k hgGG₁ hlogGG₁ hlogP₁ hr₀₁
  have hpos := budget_ite (budget_natEq (budget_natMod hrvid (budget_const 2)) (budget_const 0))
    (budget_tupleDigitPos hLG₁ (budget_natDiv hrvid (budget_const 2)) hfinVert (k + 1))
    (budget_tupleDigitPos hLG₁ (budget_natDiv hrvid (budget_const 2)) hfinVert k)
  refine (budget_ite (budget_natEq hfinNode hr₀₁)
    (budget_permDigit_dyn (k + 1) hperm₁ hpos (k + 1))
    (budget_permDigit (k + 1) hperm₁ k)).of_enc_eq fun p => ?_
  unfold kTreeVertColor
  by_cases h1 : (kTreeColorTrace k p.2.1 p.2.2 p.1.1.1 p.2.2.vertices.length (p.1.2.1, p.1.2.2)).1 =
      p.1.1.1
  · simp only [h1, decide_true, ↓reduceIte]
    by_cases h2 : kTreeVertIdCap k p.2.1 p.2.2 p.1.1.1 % 2 = 0 <;> simp [h2]
  · simp [h1]

private theorem kTreeNodeLabelAt_inSpace (k : ℕ) :
    ComputableInSpace
      (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) =>
        kTreeNodeLabelAt k p.2.1 p.2.2 p.1.2.1 p.1.2.2 p.1.1)
      (encPair (encPair encNat (encPair encNat encNat)) (encPair encGraph encGraph)) encNat
      fun p => (encPair encNat (encPair encNat encNat) p.1).length +
        Nat.log2 (encPair encGraph encGraph p.2).length := by
  let encA := encPair encNat (encPair encNat encNat)
  let encGG := encPair encGraph encGraph
  let encP := encPair encA encGG
  let S : (ℕ × (ℕ × ℕ)) × (Graph × Graph) → ℕ :=
    fun p => (encA p.1).length + Nat.log2 (encGG p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG_GG (gg : Graph × Graph) :
      Nat.log2 (encGraph gg.1).length ≤ Nat.log2 (encGG gg).length :=
    nat_log2_mono (by dsimp only [encGG]; simp only [length_encPair]; omega)
  have hlogP : (fun p => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encA encGG p; dsimp only [encP, S]; omega⟩
  have hlogGG : (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) => Nat.log2 (encGG p.2).length) ≼ S :=
    ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hgGG : ComputableInLogSpace (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) => p.2) encP encGG :=
    ComputableInLogSpace.snd _ _
  have hu : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) => p.1.1) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat _).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [encA, S]; simp only [length_encPair]; omega⟩
  have hr₀ : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) => p.1.2.1)
      encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.snd encNat _).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encA, S]; simp only [length_encPair]; omega⟩
  have hperm : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) => p.1.2.2)
      encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.snd encNat _).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encA, S]; simp only [length_encPair]; omega⟩
  have hLG : ComputableInSpace (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) => p.2.1.vertices.length)
      encP encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP
      ⟨cv, fun p => by have := hcv p.2.1; have := hlogG_GG p.2; dsimp only [S]; nlinarith⟩
  have hvid := lift_kTreeVertIdCap k hgGG hlogGG hlogP hu
  have hcolOf : ∀ (fv : (ℕ × (ℕ × ℕ)) × (Graph × Graph) → ℕ),
      ComputableInSpace fv encP encNat S →
      ComputableInSpace
        (fun p => kTreeVertColor k p.2.1 p.2.2 p.1.2.1 p.1.2.2 p.1.1 (fv p)) encP encNat S :=
    fun fv hfv =>
      (ComputableInSpace.bindWith (Sg :=
        S) (budget_prod (budget_prod hr₀ hperm) (budget_prod hu hfv))
        (((kTreeVertColor_inSpace k).comp_logSpace_context
          (f := fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × (Graph × Graph)) => (q.1, q.2.2))
          (S := fun p => 6 * S p + 8)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encA encGG).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun _ => by dsimp only [S, encGG]; omega⟩
          (fun p => by have := log2_encPair_le encA encGG p; dsimp only [encP, S]; omega)).weaken
          ⟨8, fun _ => by dsimp only [S]; omega⟩)).weaken
        ⟨12, fun p => by have := log2_encPair_le encA encGG p; dsimp only [encP, S]; omega⟩
  have huses : ∀ (m c : ℕ),
      ComputableInSpace
        (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) =>
          kTreeCliqueUsesColor m k p.2.1 p.2.2 p.1.2.1 p.1.2.2 p.1.1 c) encP encBool S := by
    intro m c
    induction m with
    | zero => exact budget_const false
    | succ m ih =>
      exact budget_or ih
        (budget_natEq
          (hcolOf _ (budget_tupleDigit hLG (budget_natDiv hvid (budget_const 2)) m))
          (budget_const c))
  have hsearch : ∀ bound : ℕ,
      ComputableInSpace
        (fun p : (ℕ × (ℕ × ℕ)) × (Graph × Graph) =>
          kTreeMissingColorSearch bound k p.2.1 p.2.2 p.1.2.1 p.1.2.2 p.1.1) encP encNat S := by
    intro bound
    induction bound with
    | zero => exact budget_const 0
    | succ c ih =>
      exact (budget_ite (budget_not (huses k c)) (budget_const c) ih).of_enc_eq fun p => by
        cases h : kTreeCliqueUsesColor k k p.2.1 p.2.2 p.1.2.1 p.1.2.2 p.1.1 c <;>
          simp [kTreeMissingColorSearch, h]
  refine (budget_ite (budget_natEq (budget_natMod hvid (budget_const 2)) (budget_const 0))
    (budget_const (k + 1)) (hsearch (k + 1))).of_enc_eq fun p => ?_
  unfold kTreeNodeLabelAt
  by_cases h : kTreeVertIdCap k p.2.1 p.2.2 p.1.1 % 2 = 0 <;> simp [h]

/-- **Lemma 10 (LogSpace bound, `main.tex:647-653`)**: streaming the full node-label list
`kTreeColorList k G permCode` for any valid-range permutation code `permCode < (k + 1) ^ (k + 1)`
is computable in deterministic logarithmic space. -/
theorem kTreeColorList_guarded_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace
      (fun p : ℕ × Graph => if p.1 < (k + 1) ^ (k + 1) then kTreeColorList k p.2 p.1 else [])
      (encPair encNat encGraph) (encList encNat) := by
  let encP := encPair encNat encGraph
  let encGG := encPair encGraph encGraph
  let P : ℕ × Graph → Bool := fun p => decide (p.1 < (k + 1) ^ (k + 1))
  have hP : ComputableInLogSpace P encP encBool :=
    natLt_bound_computableInLogSpace (budget_const ((k + 1) ^ (k + 1)))
  let SubP := {p : ℕ × Graph // P p = true}
  let encSubP : SubP ↪ List Bool := (Function.Embedding.subtype (fun p => P p = true)).trans encP
  have h𝒯Sub : ComputableInLogSpace (fun x : SubP => kTreeCliqueTreeGraph k x.1.2)
      encSubP encGraph :=
    (kTreeCliqueTreeGraph_computableInLogSpace k).comp'
      ((ComputableInLogSpace.snd encNat encGraph).restrict _)
  obtain ⟨cT, hcT⟩ := log2_enc_length_le_of_logSpace h𝒯Sub
  have hlogT_sub (x : SubP) :
      Nat.log2 (encGraph (kTreeCliqueTreeGraph k x.1.2)).length ≤
        cT * (Nat.log2 (encSubP x).length + 1) := by
    have h1 := hcT x
    have hle : Nat.log2 (encGraph (kTreeCliqueTreeGraph k x.1.2)).length ≤
        (encNat (encGraph (kTreeCliqueTreeGraph k x.1.2)).length).length := by
      rcases Nat.eq_zero_or_pos (encGraph (kTreeCliqueTreeGraph k x.1.2)).length with h0 | hpos
      · rw [h0]; simp
      · have hlt : Nat.log2 (encGraph (kTreeCliqueTreeGraph k x.1.2)).length <
            (encGraph (kTreeCliqueTreeGraph k x.1.2)).length.size := by
          by_contra hge
          have hpow : 2 ^ (encGraph (kTreeCliqueTreeGraph k x.1.2)).length.size ≤
              2 ^ Nat.log2 (encGraph (kTreeCliqueTreeGraph k x.1.2)).length :=
            Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
          have hlt1 := Nat.lt_size_self (encGraph (kTreeCliqueTreeGraph k x.1.2)).length
          have hle2 := Nat.log2_self_le hpos.ne'
          omega
        simp only [encNat_apply, Nat.size_eq_bits_len]; omega
    exact hle.trans h1
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hLTSub : ComputableInSpace (fun x : SubP => (kTreeCliqueTreeGraph k x.1.2).vertices.length)
      encSubP encNat fun x => Nat.log2 (encSubP x).length :=
    (graphVertsLen_inSpace.computableInLogSpace.comp' h𝒯Sub).inSpace_of_length_log
      ⟨cv * (cT + 1), fun x => by
        have h1 := hcv (kTreeCliqueTreeGraph k x.1.2)
        have h2 := hlogT_sub x
        have h3 : cv * (Nat.log2 (encGraph (kTreeCliqueTreeGraph k x.1.2)).length + 1) ≤
            cv * ((cT + 1) * (Nat.log2 (encSubP x).length + 1)) := by
          refine Nat.mul_le_mul_left cv ?_
          have hexp : (cT + 1) * (Nat.log2 (encSubP x).length + 1) =
              cT * (Nat.log2 (encSubP x).length + 1) + (Nat.log2 (encSubP x).length + 1) := by ring
          omega
        have h4 : cv * ((cT + 1) * (Nat.log2 (encSubP x).length + 1)) =
            cv * (cT + 1) * (Nat.log2 (encSubP x).length + 1) := (Nat.mul_assoc _ _ _).symm
        dsimp only at h1 ⊢; omega⟩
  let Q : ℕ × SubP → Bool :=
    fun q => decide (q.1 < (kTreeCliqueTreeGraph k q.2.1.2).vertices.length)
  have hQ : ComputableInLogSpace Q (encPair encNat encSubP) encBool :=
    natLt_bound_computableInLogSpace hLTSub
  let SubQ := {q : ℕ × SubP // Q q = true}
  let encSubQ : SubQ ↪ List Bool :=
    (Function.Embedding.subtype (fun q => Q q = true)).trans (encPair encNat encSubP)
  have hlogSubP_Q (y : SubQ) : Nat.log2 (encSubP y.1.2).length ≤ Nat.log2 (encSubQ y).length :=
    nat_log2_mono (by
      change (encSubP y.1.2).length ≤ (encPair encNat encSubP y.1).length
      simp only [length_encPair]; omega)
  let mkArg : SubQ → (ℕ × (ℕ × ℕ)) × (Graph × Graph) := fun y =>
    let 𝒯 := kTreeCliqueTreeGraph k y.1.2.1.2
    ((y.1.1, (treeCenterIdx 𝒯, y.1.2.1.1)), (y.1.2.1.2, 𝒯))
  have h𝒯Q : ComputableInLogSpace (fun y : SubQ => kTreeCliqueTreeGraph k y.1.2.1.2)
      encSubQ encGraph :=
    h𝒯Sub.comp' ((ComputableInLogSpace.snd encNat encSubP).restrict _)
  have hmkArg : ComputableInLogSpace mkArg encSubQ
      (encPair (encPair encNat (encPair encNat encNat)) encGG) :=
    ComputableInLogSpace.pair
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encSubP).restrict _)
        (ComputableInLogSpace.pair
          (treeCenterIdx_inSpace.computableInLogSpace.comp' h𝒯Q)
          (((ComputableInLogSpace.fst encNat encGraph).restrict _).comp'
            ((ComputableInLogSpace.snd encNat encSubP).restrict _))))
      (ComputableInLogSpace.pair
        (((ComputableInLogSpace.snd encNat encGraph).restrict _).comp'
          ((ComputableInLogSpace.snd encNat encSubP).restrict _))
        h𝒯Q)
  obtain ⟨cL, hcL⟩ := hLTSub.length_le
  obtain ⟨cr, hcr⟩ := treeCenterIdx_inSpace.length_le
  obtain ⟨cGG, hcGG⟩ := log2_enc_length_le_of_logSpace
    (ComputableInLogSpace.pair
      (((ComputableInLogSpace.snd encNat encGraph).restrict _).comp'
        ((ComputableInLogSpace.snd encNat encSubP).restrict _)) h𝒯Q)
  have hlabSub : ComputableInLogSpace
      ((fun q : ℕ × SubP =>
        kTreeNodeLabelAt k q.2.1.2 (kTreeCliqueTreeGraph k q.2.1.2)
          (treeCenterIdx (kTreeCliqueTreeGraph k q.2.1.2)) q.2.1.1 q.1) ∘ Subtype.val)
      encSubQ encNat := by
    refine (((kTreeNodeLabelAt_inSpace k).comp_logSpace hmkArg).weaken
      ⟨2 * cL + 2 * cr * (cT + 1) + (encNat ((k + 1) ^ (k + 1))).length + cGG + 12,
        fun y => ?_⟩).computableInLogSpace
    set Lq := Nat.log2 (encSubQ y).length
    have hlogP_le : Nat.log2 (encSubP y.1.2).length ≤ Lq := hlogSubP_Q y
    have hu_le : (encNat y.1.1).length ≤ cL * (Lq + 1) := by
      have h1 : (encNat y.1.1).length ≤
          (encNat (kTreeCliqueTreeGraph k y.1.2.1.2).vertices.length).length :=
        length_encNat_mono (of_decide_eq_true y.2).le
      have h2 := hcL y.1.2
      have h3 : cL * (Nat.log2 (encSubP y.1.2).length + 1) ≤ cL * (Lq + 1) :=
        Nat.mul_le_mul_left cL (by omega)
      exact h1.trans (h2.trans h3)
    have hr_le : (encNat (treeCenterIdx (kTreeCliqueTreeGraph k y.1.2.1.2))).length ≤
        cr * (cT + 1) * (Lq + 1) := by
      have h1 := hcr (kTreeCliqueTreeGraph k y.1.2.1.2)
      have h2 := hlogT_sub y.1.2
      have h3 : Nat.log2 (encGraph (kTreeCliqueTreeGraph k y.1.2.1.2)).length + 1 ≤
          (cT + 1) * (Lq + 1) := by
        have h4 : cT * (Nat.log2 (encSubP y.1.2).length + 1) ≤ cT * (Lq + 1) :=
          Nat.mul_le_mul_left cT (by omega)
        have hexp : (cT + 1) * (Lq + 1) = cT * (Lq + 1) + (Lq + 1) := by ring
        omega
      have h4 := Nat.mul_le_mul_left cr h3
      rw [← Nat.mul_assoc] at h4
      exact h1.trans h4
    have hp_le : (encNat y.1.2.1.1).length ≤ (encNat ((k + 1) ^ (k + 1))).length :=
      length_encNat_mono (of_decide_eq_true y.1.2.2).le
    have hGG_le : Nat.log2 (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length ≤
        cGG * (Lq + 1) := by
      have h1 := hcGG y
      have hpos : 0 < (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length := by
        dsimp only [encGG]; simp only [length_encPair]; omega
      have hlt : Nat.log2 (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length <
          (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length.size := by
        by_contra hge
        have hpow : 2 ^ (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length.size ≤
            2 ^ Nat.log2 (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length :=
          Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
        have hlt1 := Nat.lt_size_self (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length
        have hle2 := Nat.log2_self_le hpos.ne'
        omega
      have hsz : Nat.log2 (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length ≤
          (encNat (encGG (y.1.2.1.2, kTreeCliqueTreeGraph k y.1.2.1.2)).length).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; omega
      exact hsz.trans h1
    dsimp only [mkArg]
    simp only [encGG, length_encPair] at hGG_le ⊢
    set Pconst := (encNat ((k + 1) ^ (k + 1))).length
    have hPconst_le : Pconst ≤ Pconst * (Lq + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hexp : (2 * cL + 2 * cr * (cT + 1) + Pconst + cGG + 12) * (Lq + 1) =
        2 * (cL * (Lq + 1)) + 2 * (cr * (cT + 1) * (Lq + 1)) + Pconst * (Lq + 1) +
          cGG * (Lq + 1) + 12 * (Lq + 1) := by ring
    omega
  have hlabG : ComputableInLogSpace
      (fun q : ℕ × SubP =>
        if Q q then
          kTreeNodeLabelAt k q.2.1.2 (kTreeCliqueTreeGraph k q.2.1.2)
            (treeCenterIdx (kTreeCliqueTreeGraph k q.2.1.2)) q.2.1.1 q.1
        else 0)
      (encPair encNat encSubP) encNat :=
    ComputableInLogSpace.ite_subtype hQ hlabSub ((ComputableInLogSpace.const 0).restrict _)
  have htrue : ComputableInLogSpace
      ((fun p : ℕ × Graph => kTreeColorList k p.2 p.1) ∘ Subtype.val) encSubP (encList encNat) := by
    refine (mapRange_computableInLogSpace hLTSub hlabG).congr_fun fun x => ?_
    dsimp only [Function.comp_apply, kTreeColorList]
    refine List.map_congr_left fun u hu => ?_
    have hQt : Q (u, x) = true := decide_eq_true (List.mem_range.mp hu)
    simp [hQt]
  refine (ComputableInLogSpace.ite_subtype hP htrue
    ((ComputableInLogSpace.const []).restrict _)).congr_fun fun p => ?_
  by_cases h : p.1 < (k + 1) ^ (k + 1) <;> simp [P, h]

/-! ### Part 4: Deterministic Logarithmic-Space `k`-Tree Recognition (`isKTreeBool`) -/

/-- Check whether `G.induced` is a complete graph (all distinct first-occurrence pairs adjacent). -/
@[expose]
def isCompleteGraphBool (G : Graph) : Bool :=
  let L := G.vertices.length
  !(List.range (L * L)).any fun idx =>
    let u := idx / L
    let v := idx % L
    graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && !graphAdjIdx G u v

/-- Formula for `isCompleteGraphBool G`. -/
theorem isCompleteGraphBool_eq (G : Graph) :
    isCompleteGraphBool G =
      (let L := G.vertices.length
       !(List.range (L * L)).any fun idx =>
         let u := idx / L
         let v := idx % L
         graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && !graphAdjIdx G u v) := by
  rfl

/-- Tree-decomposition verification body for `isKTreeBool k G` given `(G, 𝒯)`. -/
@[expose]
def isKTreeBodyBool (k : ℕ) (G 𝒯 : Graph) : Bool :=
  let L := G.vertices.length
  let nT := 𝒯.vertices.length
  isTreeBool 𝒯 &&
  !(List.range L).any (fun v =>
    graphIsFirstVert G v &&
    !(List.range nT).any fun x =>
      graphIsFirstVert 𝒯 x && decide (kTreeVertIdCap k G 𝒯 x % 2 = 0) &&
        kTreeNodeContains k G 𝒯 x v) &&
  !(List.range (L * L)).any (fun idx =>
    let u := idx / L
    let v := idx % L
    graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v &&
    !(List.range nT).any fun x =>
      graphIsFirstVert 𝒯 x && decide (kTreeVertIdCap k G 𝒯 x % 2 = 0) &&
        kTreeNodeContains k G 𝒯 x u && kTreeNodeContains k G 𝒯 x v) &&
  !(List.range L).any fun v =>
    graphIsFirstVert G v &&
    decide (2 ≤ (List.range nT).countP fun x =>
      graphIsFirstVert 𝒯 x && kTreeNodeContains k G 𝒯 x v &&
      (decide (x = 0) || !kTreeNodeContains k G 𝒯 (treeParentIdx 𝒯 0 x) v))

/-- Formula for `isKTreeBodyBool k G 𝒯`. -/
theorem isKTreeBodyBool_eq (k : ℕ) (G 𝒯 : Graph) :
    isKTreeBodyBool k G 𝒯 =
      (let L := G.vertices.length
       let nT := 𝒯.vertices.length
       isTreeBool 𝒯 &&
       !(List.range L).any (fun v =>
         graphIsFirstVert G v &&
         !(List.range nT).any fun x =>
           graphIsFirstVert 𝒯 x && decide (kTreeVertIdCap k G 𝒯 x % 2 = 0) &&
             kTreeNodeContains k G 𝒯 x v) &&
       !(List.range (L * L)).any (fun idx =>
         let u := idx / L
         let v := idx % L
         graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v &&
         !(List.range nT).any fun x =>
           graphIsFirstVert 𝒯 x && decide (kTreeVertIdCap k G 𝒯 x % 2 = 0) &&
             kTreeNodeContains k G 𝒯 x u && kTreeNodeContains k G 𝒯 x v) &&
       !(List.range L).any fun v =>
         graphIsFirstVert G v &&
         decide (2 ≤ (List.range nT).countP fun x =>
           graphIsFirstVert 𝒯 x && kTreeNodeContains k G 𝒯 x v &&
           (decide (x = 0) || !kTreeNodeContains k G 𝒯 (treeParentIdx 𝒯 0 x) v))) := by
  rfl

/-- Deterministic LogSpace recognizer for `k`-trees (`G.induced.IsInductiveKTree k`, `1 ≤ k`). -/
@[expose]
def isKTreeBool (k : ℕ) (G : Graph) : Bool :=
  if k = 0 then false
  else
    let n := numFirstVerts G
    if n < k then false
    else if n = k then isCompleteGraphBool G
    else isKTreeBodyBool k G (kTreeCliqueTreeGraph k G)

/-- Formula for `isKTreeBool k G`. -/
theorem isKTreeBool_eq (k : ℕ) (G : Graph) :
    isKTreeBool k G =
      if k = 0 then false
      else
        let n := numFirstVerts G
        if n < k then false
        else if n = k then isCompleteGraphBool G
        else isKTreeBodyBool k G (kTreeCliqueTreeGraph k G) := by
  rfl

private theorem isCompleteGraphBool_inSpace :
    ComputableInSpace isCompleteGraphBool encGraph encBool
      fun G => Nat.log2 (encGraph G).length := by
  let encP := encPair encNat encGraph
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP : (fun p : ℕ × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S]; omega⟩
  have hlogG : (fun p : ℕ × Graph => Nat.log2 (encGraph p.2).length) ≼ S :=
    ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hgG : ComputableInLogSpace (fun p : ℕ × Graph => p.2) encP encGraph :=
    ComputableInLogSpace.snd _ _
  have hidx : ComputableInSpace (fun p : ℕ × Graph => p.1) encP encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hL : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length) encP encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' hgG) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩
  have hu := budget_natDiv hidx hL
  have hv := budget_natMod hidx hL
  have hpred := budget_and
    (budget_and (budget_and (lift_graphIsFirstVert hgG hlogG hlogP hu)
      (lift_graphIsFirstVert hgG hlogG hlogP hv)) (budget_natLt hu hv))
    (budget_not (lift_graphAdjIdx hgG hlogG hlogP hu hv))
  exact budget_not ((ComputableInSpace.anyWith
    (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace) hpred).weaken
    (S₁ := fun G => Nat.log2 (encGraph G).length) ⟨2, fun _ => by dsimp only; omega⟩)

private theorem isKTreeBodyBool_inSpace (k : ℕ) :
    ComputableInSpace (fun p : Graph × Graph => isKTreeBodyBool k p.1 p.2)
      (encPair encGraph encGraph) encBool
      fun p => Nat.log2 (encPair encGraph encGraph p).length := by
  let encGG := encPair encGraph encGraph
  let encP₁ := encPair encNat encGG
  let encP₂ := encPair encNat encP₁
  let S₀ : Graph × Graph → ℕ := fun p => Nat.log2 (encGG p).length
  let S₁ : ℕ × (Graph × Graph) → ℕ := fun p => (encNat p.1).length + S₀ p.2
  let S₂ : ℕ × (ℕ × (Graph × Graph)) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG_GG (gg : Graph × Graph) : Nat.log2 (encGraph gg.1).length ≤ S₀ gg :=
    nat_log2_mono (by dsimp only [encGG]; simp only [length_encPair]; omega)
  have hlogT_GG (gg : Graph × Graph) : Nat.log2 (encGraph gg.2).length ≤ S₀ gg :=
    nat_log2_mono (by dsimp only [encGG]; simp only [length_encPair]; omega)
  have hlog₁ : (fun p => Nat.log2 (encP₁ p).length) ≼ S₁ :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGG p; dsimp only [encP₁, S₀, S₁]; omega⟩
  have hlog₂ : (fun q => Nat.log2 (encP₂ q).length) ≼ S₂ :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat encP₁ q
      have h2 := log2_encPair_le encNat encGG q.2
      dsimp only [encP₁, encP₂, S₀, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hLG₀ : ComputableInSpace (fun p : Graph × Graph => p.1.vertices.length) encGG encNat S₀ :=
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.fst encGraph encGraph)).inSpace_of_length_log
      ⟨cv, fun p => by
        have h1 := hcv p.1
        have h2 := hlogG_GG p
        dsimp only [S₀] at h1 h2 ⊢
        nlinarith⟩
  have hLG₁ : ComputableInSpace (fun p : ℕ × (Graph × Graph) => p.2.1.vertices.length)
      encP₁ encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph encGraph).comp' (ComputableInLogSpace.snd _ _))) hlog₁
      ⟨cv, fun p => by
        have h1 := hcv p.2.1
        have h2 := hlogG_GG p.2
        dsimp only [S₀, S₁] at h1 h2 ⊢
        nlinarith⟩
  have hLT₁ : ComputableInSpace (fun p : ℕ × (Graph × Graph) => p.2.2.vertices.length)
      encP₁ encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd encGraph encGraph).comp' (ComputableInLogSpace.snd _ _))) hlog₁
      ⟨cv, fun p => by
        have h1 := hcv p.2.2
        have h2 := hlogT_GG p.2
        dsimp only [S₀, S₁] at h1 h2 ⊢
        nlinarith⟩
  have hLG₂ : ComputableInSpace (fun q : ℕ × (ℕ × (Graph × Graph)) => q.2.2.1.vertices.length)
      encP₂ encNat S₂ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph encGraph).comp'
          ((ComputableInLogSpace.snd encNat encGG).comp' (ComputableInLogSpace.snd _ _)))) hlog₂
      ⟨cv, fun q => by
        have h1 := hcv q.2.2.1
        have h2 := hlogG_GG q.2.2
        dsimp only [S₀, S₁, S₂] at h1 h2 ⊢
        nlinarith⟩
  have hgGG₂ : ComputableInLogSpace (fun q : ℕ × (ℕ × (Graph × Graph)) => q.2.2) encP₂ encGG :=
    (ComputableInLogSpace.snd encNat encGG).comp' (ComputableInLogSpace.snd _ _)
  have hgG₁ : ComputableInLogSpace (fun p : ℕ × (Graph × Graph) => p.2.1) encP₁ encGraph :=
    (ComputableInLogSpace.fst encGraph encGraph).comp' (ComputableInLogSpace.snd _ _)
  have hgT₂ : ComputableInLogSpace (fun q : ℕ × (ℕ × (Graph × Graph)) => q.2.2.2) encP₂ encGraph :=
    (ComputableInLogSpace.snd encGraph encGraph).comp' hgGG₂
  have hlogG₁ : (fun p : ℕ × (Graph × Graph) => Nat.log2 (encGraph p.2.1).length) ≼ S₁ :=
    ⟨1, fun p => by have h := hlogG_GG p.2; dsimp only [S₀, S₁] at h ⊢; omega⟩
  have hlogGG₂ : (fun q : ℕ × (ℕ × (Graph × Graph)) => Nat.log2 (encGG q.2.2).length) ≼ S₂ :=
    ⟨1, fun _ => by dsimp only [S₀, S₁, S₂]; omega⟩
  have hlogT₂ : (fun q : ℕ × (ℕ × (Graph × Graph)) => Nat.log2 (encGraph q.2.2.2).length) ≼ S₂ :=
    ⟨1, fun q => by have h := hlogT_GG q.2.2; dsimp only [S₀, S₁, S₂] at h ⊢; omega⟩
  have hi₁ : ComputableInSpace (fun p : ℕ × (Graph × Graph) => p.1) encP₁ encNat S₁ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlog₁
      ⟨1, fun _ => by dsimp only [S₁]; omega⟩
  have hx₂ : ComputableInSpace (fun q : ℕ × (ℕ × (Graph × Graph)) => q.1) encP₂ encNat S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlog₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have hi₂ : ComputableInSpace (fun q : ℕ × (ℕ × (Graph × Graph)) => q.2.1) encP₂ encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encGG).comp' (ComputableInLogSpace.snd _ _)) hlog₂
      ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
  -- Conjunct 1: `isTreeBool 𝒯`
  have hc1 : ComputableInSpace (fun p : Graph × Graph => isTreeBool p.2) encGG encBool S₀ :=
    (isTreeBool_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.snd encGraph encGraph)).inSpace_of_length_log ⟨1, fun _ => by simp⟩
  -- Conjunct 2: vertex cover by even nodes of `𝒯`
  have hfirstX := lift_graphIsFirstVert hgT₂ hlogT₂ hlog₂ hx₂
  have hvidX := lift_kTreeVertIdCap k hgGG₂ hlogGG₂ hlog₂ hx₂
  have hevenX := budget_natEq (budget_natMod hvidX (budget_const 2)) (budget_const 0)
  have hcontXV := budget_kTreeNodeContains k hgGG₂ hlogGG₂ hlog₂ hLG₂ hx₂ hi₂
  have hanyX2 : ComputableInSpace _ encP₁ encBool S₁ :=
    (ComputableInSpace.anyWith hLT₁
      (budget_and (budget_and hfirstX hevenX) hcontXV)).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGG p; dsimp only [encP₁, S₀, S₁]; omega⟩
  have hc2 : ComputableInSpace _ encGG encBool S₀ :=
    budget_not ((ComputableInSpace.anyWith hLG₀
      (budget_and (lift_graphIsFirstVert hgG₁ hlogG₁ hlog₁ hi₁) (budget_not hanyX2))).weaken
      (S₁ := S₀) ⟨2, fun _ => by dsimp only [S₀]; omega⟩)
  -- Conjunct 3: edge cover by even nodes of `𝒯`
  have hu₁ := budget_natDiv hi₁ hLG₁
  have hv₁ := budget_natMod hi₁ hLG₁
  have hu₂ := budget_natDiv hi₂ hLG₂
  have hv₂ := budget_natMod hi₂ hLG₂
  have hcontXU := budget_kTreeNodeContains k hgGG₂ hlogGG₂ hlog₂ hLG₂ hx₂ hu₂
  have hcontXV2 := budget_kTreeNodeContains k hgGG₂ hlogGG₂ hlog₂ hLG₂ hx₂ hv₂
  have hanyX3 : ComputableInSpace _ encP₁ encBool S₁ :=
    (ComputableInSpace.anyWith hLT₁
      (budget_and (budget_and (budget_and hfirstX hevenX) hcontXU) hcontXV2)).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGG p; dsimp only [encP₁, S₀, S₁]; omega⟩
  have hbadEdge := budget_and
    (budget_and (budget_and (budget_and (lift_graphIsFirstVert hgG₁ hlogG₁ hlog₁ hu₁)
      (lift_graphIsFirstVert hgG₁ hlogG₁ hlog₁ hv₁)) (budget_natLt hu₁ hv₁))
      (lift_graphAdjIdx hgG₁ hlogG₁ hlog₁ hu₁ hv₁))
    (budget_not hanyX3)
  have hc3 : ComputableInSpace _ encGG encBool S₀ :=
    budget_not ((ComputableInSpace.anyWith (budget_natMul hLG₀ hLG₀) hbadEdge).weaken
      (S₁ := S₀) ⟨2, fun _ => by dsimp only [S₀]; omega⟩)
  -- Conjunct 4: fiber connectedness (`countP ≤ 1` of minimal fiber nodes)
  have hparX := lift_treeParentIdx hgT₂ hlogT₂ hlog₂ (budget_const 0) hx₂
  have hcontPar := budget_kTreeNodeContains k hgGG₂ hlogGG₂ hlog₂ hLG₂ hparX hi₂
  have hminNode := budget_and (budget_and hfirstX hcontXV)
    (budget_or (budget_natEq hx₂ (budget_const 0)) (budget_not hcontPar))
  have hcntMin : ComputableInSpace _ encP₁ encNat S₁ :=
    (ComputableInSpace.countWith hLT₁ hminNode).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGG p; dsimp only [encP₁, S₀, S₁]; omega⟩
  have hge2 : ComputableInSpace
      (fun p : ℕ × (Graph × Graph) =>
        decide (2 ≤ (List.range p.2.2.vertices.length).countP fun x =>
          graphIsFirstVert p.2.2 x && kTreeNodeContains k p.2.1 p.2.2 x p.1 &&
          (decide (x = 0) || !kTreeNodeContains k p.2.1 p.2.2 (treeParentIdx p.2.2 0 x) p.1)))
      encP₁ encBool S₁ :=
    (budget_natLt (budget_const 1) hcntMin).of_enc_eq fun p => by
      simp [show ∀ n : ℕ, (1 < n) ↔ (2 ≤ n) from fun _ => by omega]
  have hc4 : ComputableInSpace _ encGG encBool S₀ :=
    budget_not ((ComputableInSpace.anyWith hLG₀
      (budget_and (lift_graphIsFirstVert hgG₁ hlogG₁ hlog₁ hi₁) hge2)).weaken
      (S₁ := S₀) ⟨2, fun _ => by dsimp only [S₀]; omega⟩)
  exact budget_and (budget_and (budget_and hc1 hc2) hc3) hc4

/-- Computing `isKTreeBool k G` is computable in deterministic logarithmic space for fixed `k`. -/
theorem isKTreeBool_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace (isKTreeBool k) encGraph encBool := by
  by_cases hk0 : k = 0
  · refine (ComputableInLogSpace.const false).congr_fun fun G => ?_
    simp [isKTreeBool, hk0]
  · have hlt : ComputableInLogSpace (fun G : Graph => decide (numFirstVerts G < k))
        encGraph encBool :=
      (budget_natLt numFirstVerts_inSpace (budget_const k)).computableInLogSpace
    have heq : ComputableInLogSpace (fun G : Graph => decide (numFirstVerts G = k))
        encGraph encBool :=
      (budget_natEq numFirstVerts_inSpace (budget_const k)).computableInLogSpace
    have hbody : ComputableInLogSpace
        (fun G : Graph => isKTreeBodyBool k G (kTreeCliqueTreeGraph k G)) encGraph encBool :=
      (isKTreeBodyBool_inSpace k).computableInLogSpace.comp'
        (ComputableInLogSpace.pair .id (kTreeCliqueTreeGraph_computableInLogSpace k))
    refine (ComputableInLogSpace.ite_subtype hlt
      ((ComputableInLogSpace.const false).restrict _)
      ((ComputableInLogSpace.ite_subtype heq
        (isCompleteGraphBool_inSpace.computableInLogSpace.restrict _)
        (hbody.restrict _)).restrict _)).congr_fun fun G => ?_
    unfold isKTreeBool
    simp only [hk0, ↓reduceIte]
    by_cases h1 : numFirstVerts G < k <;> by_cases h2 : numFirstVerts G = k <;> simp [h1, h2]

end Papers.arxiv_2408_10338

