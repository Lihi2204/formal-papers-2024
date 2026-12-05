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

public import Papers.arxiv_2408_10338.BlockGraphsLogSpace
public import Papers.arxiv_2408_10338.KTreesCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import Mathlib.Tactic.Linarith

/-!
# Base LogSpace Constructions for `k`-Trees: Clique Tree & Tree Centre (§4.2)

This module builds all deterministic logarithmic-space primitives required for Lemma 9, Lemma 10,
and Theorem 4 (`ADKK12`, `main.tex:573-688`) for any fixed parameter `k : ℕ`:

* **Canonical clique-incidence tree (`kTreeCliqueTreeGraph k`)**: base-`L` encoding of strictly
  increasing `k`- and `(k + 1)`-cliques (`isValidCliqueCode`, `kCliqueDegGeTwo`) streamed via
  `filterMap_option_logSpace` in `O(log |G|)` space (`kTreeCliqueTreeGraph_computableInLogSpace`).
* **Tree depth & unique centre (`treeDepthIdx`, `isTreeCenterIdx`, `treeCenterIdx`)**: computed in
  `O(log |𝒯|)` space via Euler-tour subtree containment (`treeIsInSubtreeIdx_inSpace`).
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

/-! ### Part 1: Base-`L` Tuple Primitives and `kTreeCliqueTreeGraph` (Lemma 9 LogSpace) -/

/-- `j`-th base-`L` digit of code `c` (`(c / L ^ j) % L`). -/
@[expose]
def tupleDigit (L c j : ℕ) : ℕ :=
  (c / L ^ j) % L

/-- Formula for `tupleDigit L c j`. -/
theorem tupleDigit_eq (L c j : ℕ) : tupleDigit L c j = (c / L ^ j) % L := by
  rfl

/-- Check whether every digit `0 ≤ j < m` of `c` is a first-occurrence vertex index of `G`. -/
@[expose]
def tupleAllFirstVert : ℕ → Graph → ℕ → Bool
  | 0, _, _ => true
  | m + 1, G, c =>
      tupleAllFirstVert m G c && graphIsFirstVert G (tupleDigit G.vertices.length c m)

/-- Check whether digits `0 < 1 < ... < m - 1` of `c` are strictly increasing. -/
@[expose]
def tupleStrictMono : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | 1, _, _ => true
  | m + 2, L, c =>
      tupleStrictMono (m + 1) L c && decide (tupleDigit L c m < tupleDigit L c (m + 1))

/-- Check whether vertex index `w` is adjacent in `G` to digits `0, ..., m - 1` of `c`. -/
@[expose]
def allAdjToTuple : ℕ → Graph → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | m + 1, G, c, w =>
      allAdjToTuple m G c w && graphAdjIdx G w (tupleDigit G.vertices.length c m)

/-- Check whether digits `0, ..., m - 1` of `c` are pairwise adjacent in `G`. -/
@[expose]
def tuplePairwiseAdj : ℕ → Graph → ℕ → Bool
  | 0, _, _ => true
  | m + 1, G, c =>
      tuplePairwiseAdj m G c && allAdjToTuple m G c (tupleDigit G.vertices.length c m)

/-- `c` encodes a strictly increasing `m`-tuple of first-occurrence vertex indices forming a clique
of `G.induced`. -/
@[expose]
def isValidCliqueCode (m : ℕ) (G : Graph) (c : ℕ) : Bool :=
  let L := G.vertices.length
  decide (c < L ^ m) && tupleAllFirstVert m G c && tupleStrictMono m L c &&
    tuplePairwiseAdj m G c

/-- Formula for `isValidCliqueCode m G c`. -/
theorem isValidCliqueCode_eq (m : ℕ) (G : Graph) (c : ℕ) :
    isValidCliqueCode m G c =
      (decide (c < G.vertices.length ^ m) && tupleAllFirstVert m G c &&
        tupleStrictMono m G.vertices.length c && tuplePairwiseAdj m G c) := by
  rfl

/-- Check whether vertex index `v` appears among digits `0, ..., m - 1` of `c`. -/
@[expose]
def tupleContains : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | m + 1, L, c, v => tupleContains m L c v || decide (tupleDigit L c m = v)

/-- Check whether every digit `0, ..., m₁ - 1` of `c₁` appears among digits `0, ..., m₂ - 1` of
`c₂`. -/
@[expose]
def tupleSubset : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | m₁ + 1, m₂, L, c₁, c₂ =>
      tupleSubset m₁ m₂ L c₁ c₂ && tupleContains m₂ L c₂ (tupleDigit L c₁ m₁)

/-- Check whether the `k`-clique encoded by `c` extends to at least two `(k + 1)`-cliques of `G`. -/
@[expose]
def kCliqueDegGeTwo (k : ℕ) (G : Graph) (c : ℕ) : Bool :=
  let L := G.vertices.length
  decide (2 ≤ (List.range L).countP fun w =>
    graphIsFirstVert G w && !tupleContains k L c w && allAdjToTuple k G c w)

/-- Formula for `kCliqueDegGeTwo k G c`. -/
theorem kCliqueDegGeTwo_eq (k : ℕ) (G : Graph) (c : ℕ) :
    kCliqueDegGeTwo k G c =
      decide (2 ≤ (List.range G.vertices.length).countP fun w =>
        graphIsFirstVert G w && !tupleContains k G.vertices.length c w &&
          allAdjToTuple k G c w) := by
  rfl

/-- Vertex-ID stream for `kTreeCliqueTreeGraph k G` (`r < L^(k+1) + L^k`): even IDs `2c` for
`(k + 1)`-cliques, odd IDs `2c + 1` for degree-`≥ 2` `k`-cliques. -/
@[expose]
def kTreeVertAt (k : ℕ) (G : Graph) (r : ℕ) : Option ℕ :=
  let L := G.vertices.length
  let Lk1 := L ^ (k + 1)
  if r < Lk1 then
    if isValidCliqueCode (k + 1) G r then some (2 * r) else none
  else
    let c := r - Lk1
    if isValidCliqueCode k G c && kCliqueDegGeTwo k G c then some (2 * c + 1) else none

/-- Formula for `kTreeVertAt k G r`. -/
theorem kTreeVertAt_eq (k : ℕ) (G : Graph) (r : ℕ) :
    kTreeVertAt k G r =
      if r < G.vertices.length ^ (k + 1) then
        if isValidCliqueCode (k + 1) G r then some (2 * r) else none
      else
        let c := r - G.vertices.length ^ (k + 1)
        if isValidCliqueCode k G c && kCliqueDegGeTwo k G c then some (2 * c + 1) else none := by
  rfl

/-- Edge stream for `kTreeCliqueTreeGraph k G` (`eidx < L^(k+1) * L^k`): joins `(k + 1)`-clique
`2 * c₁` to degree-`≥ 2` `k`-clique `2 * c₀ + 1` whenever `c₀ ⊆ c₁`. -/
@[expose]
def kTreeEdgeAt (k : ℕ) (G : Graph) (eidx : ℕ) : Option (ℕ × ℕ) :=
  let L := G.vertices.length
  let Lk := L ^ k
  let c₁ := eidx / Lk
  let c₀ := eidx % Lk
  if isValidCliqueCode (k + 1) G c₁ && isValidCliqueCode k G c₀ &&
      kCliqueDegGeTwo k G c₀ && tupleSubset k (k + 1) L c₀ c₁ then
    some (2 * c₁, 2 * c₀ + 1)
  else none

/-- Formula for `kTreeEdgeAt k G eidx`. -/
theorem kTreeEdgeAt_eq (k : ℕ) (G : Graph) (eidx : ℕ) :
    kTreeEdgeAt k G eidx =
      (let L := G.vertices.length
       let Lk := L ^ k
       let c₁ := eidx / Lk
       let c₀ := eidx % Lk
       if isValidCliqueCode (k + 1) G c₁ && isValidCliqueCode k G c₀ &&
           kCliqueDegGeTwo k G c₀ && tupleSubset k (k + 1) L c₀ c₁ then
         some (2 * c₁, 2 * c₀ + 1)
       else none) := by
  rfl

/-- **Lemma 9 (`ADKK12`, LogSpace construction, `main.tex:575-588`)**: canonical clique-incidence
graph `𝒯` built in deterministic logarithmic space for fixed `k`. -/
@[expose]
def kTreeCliqueTreeGraph (k : ℕ) (G : Graph) : Graph :=
  let L := G.vertices.length
  ⟨(List.range (L ^ (k + 1) + L ^ k)).filterMap (kTreeVertAt k G),
   (List.range (L ^ (k + 1) * L ^ k)).filterMap (kTreeEdgeAt k G)⟩

/-- Vertex list of `kTreeCliqueTreeGraph k G`. -/
theorem kTreeCliqueTreeGraph_vertices_eq (k : ℕ) (G : Graph) :
    (kTreeCliqueTreeGraph k G).vertices =
      (List.range (G.vertices.length ^ (k + 1) + G.vertices.length ^ k)).filterMap
        (kTreeVertAt k G) := by
  rfl

/-- Edge list of `kTreeCliqueTreeGraph k G`. -/
theorem kTreeCliqueTreeGraph_edges_eq (k : ℕ) (G : Graph) :
    (kTreeCliqueTreeGraph k G).edges =
      (List.range (G.vertices.length ^ (k + 1) * G.vertices.length ^ k)).filterMap
        (kTreeEdgeAt k G) := by
  rfl

/-- Generic budget-lift for `graphIsFirstVert` on any context `(x, G)` with budget `S`. -/
theorem lift_graphIsFirstVert {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gG : α → Graph} {f : α → ℕ}
    (hgG : ComputableInLogSpace gG encA encGraph)
    (hlogG : (fun x => Nat.log2 (encGraph (gG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hf : ComputableInSpace f encA encNat S) :
    ComputableInSpace (fun x => graphIsFirstVert (gG x) (f x)) encA encBool S := by
  obtain ⟨cG, hcG⟩ := hlogG
  obtain ⟨cA, hcA⟩ := hlogA
  exact (ComputableInSpace.bindWith (Sg := S) hf
    ((graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun q : ℕ × α => (q.1, gG q.2))
      (S := fun x => (cG + cA + 2) * (S x + 1))
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        (hgG.comp' (ComputableInLogSpace.snd _ _)))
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

/-- Generic budget-lift for `graphAdjIdx` on any context `(x, G)` with budget `S`. -/
theorem lift_graphAdjIdx {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gG : α → Graph} {u v : α → ℕ}
    (hgG : ComputableInLogSpace gG encA encGraph)
    (hlogG : (fun x => Nat.log2 (encGraph (gG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hu : ComputableInSpace u encA encNat S)
    (hv : ComputableInSpace v encA encNat S) :
    ComputableInSpace (fun x => graphAdjIdx (gG x) (u x) (v x)) encA encBool S := by
  obtain ⟨cG, hcG⟩ := hlogG
  obtain ⟨cA, hcA⟩ := hlogA
  exact (ComputableInSpace.bindWith (Sg := S) (budget_prod hu hv)
    ((graphAdjIdx_inSpace.comp_logSpace_context
      (f := fun q : (ℕ × ℕ) × α => (q.1, gG q.2))
      (S := fun x => (cG + cA + 2) * (S x + 1))
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        (hgG.comp' (ComputableInLogSpace.snd _ _)))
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

/-- Computing `tupleDigit` within space budget `S`. -/
theorem budget_tupleDigit {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fL fc : α → ℕ} (hL : ComputableInSpace fL encA encNat S)
    (hc : ComputableInSpace fc encA encNat S) (j : ℕ) :
    ComputableInSpace (fun x => tupleDigit (fL x) (fc x) j) encA encNat S :=
  budget_natMod (budget_natDiv hc (budget_natPow_const hL j)) hL

private theorem budget_tupleAllFirstVert {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gG : α → Graph} {fc : α → ℕ}
    (hgG : ComputableInLogSpace gG encA encGraph)
    (hlogG : (fun x => Nat.log2 (encGraph (gG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hL : ComputableInSpace (fun x => (gG x).vertices.length) encA encNat S)
    (hc : ComputableInSpace fc encA encNat S) :
    ∀ m : ℕ, ComputableInSpace (fun x => tupleAllFirstVert m (gG x) (fc x)) encA encBool S
  | 0 => budget_const true
  | m + 1 => budget_and (budget_tupleAllFirstVert hgG hlogG hlogA hL hc m)
      (lift_graphIsFirstVert hgG hlogG hlogA (budget_tupleDigit hL hc m))

private theorem budget_tupleStrictMono {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fL fc : α → ℕ} (hL : ComputableInSpace fL encA encNat S)
    (hc : ComputableInSpace fc encA encNat S) :
    ∀ m : ℕ, ComputableInSpace (fun x => tupleStrictMono m (fL x) (fc x)) encA encBool S
  | 0 => budget_const true
  | 1 => budget_const true
  | m + 2 => budget_and (budget_tupleStrictMono hL hc (m + 1))
      (budget_natLt (budget_tupleDigit hL hc m) (budget_tupleDigit hL hc (m + 1)))

private theorem budget_allAdjToTuple {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gG : α → Graph} {fc fw : α → ℕ}
    (hgG : ComputableInLogSpace gG encA encGraph)
    (hlogG : (fun x => Nat.log2 (encGraph (gG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hL : ComputableInSpace (fun x => (gG x).vertices.length) encA encNat S)
    (hc : ComputableInSpace fc encA encNat S)
    (hw : ComputableInSpace fw encA encNat S) :
    ∀ m : ℕ, ComputableInSpace (fun x => allAdjToTuple m (gG x) (fc x) (fw x)) encA encBool S
  | 0 => budget_const true
  | m + 1 => budget_and (budget_allAdjToTuple hgG hlogG hlogA hL hc hw m)
      (lift_graphAdjIdx hgG hlogG hlogA hw (budget_tupleDigit hL hc m))

private theorem budget_tuplePairwiseAdj {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gG : α → Graph} {fc : α → ℕ}
    (hgG : ComputableInLogSpace gG encA encGraph)
    (hlogG : (fun x => Nat.log2 (encGraph (gG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hL : ComputableInSpace (fun x => (gG x).vertices.length) encA encNat S)
    (hc : ComputableInSpace fc encA encNat S) :
    ∀ m : ℕ, ComputableInSpace (fun x => tuplePairwiseAdj m (gG x) (fc x)) encA encBool S
  | 0 => budget_const true
  | m + 1 => budget_and (budget_tuplePairwiseAdj hgG hlogG hlogA hL hc m)
      (budget_allAdjToTuple hgG hlogG hlogA hL hc (budget_tupleDigit hL hc m) m)

private theorem budget_isValidCliqueCode {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {gG : α → Graph} {fc : α → ℕ}
    (hgG : ComputableInLogSpace gG encA encGraph)
    (hlogG : (fun x => Nat.log2 (encGraph (gG x)).length) ≼ S)
    (hlogA : (fun x => Nat.log2 (encA x).length) ≼ S)
    (hL : ComputableInSpace (fun x => (gG x).vertices.length) encA encNat S)
    (hc : ComputableInSpace fc encA encNat S) (m : ℕ) :
    ComputableInSpace (fun x => isValidCliqueCode m (gG x) (fc x)) encA encBool S :=
  budget_and
    (budget_and
      (budget_and (budget_natLt hc (budget_natPow_const hL m))
        (budget_tupleAllFirstVert hgG hlogG hlogA hL hc m))
      (budget_tupleStrictMono hL hc m))
    (budget_tuplePairwiseAdj hgG hlogG hlogA hL hc m)

/-- Computing `tupleContains` within space budget `S`. -/
theorem budget_tupleContains {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fL fc fv : α → ℕ} (hL : ComputableInSpace fL encA encNat S)
    (hc : ComputableInSpace fc encA encNat S)
    (hv : ComputableInSpace fv encA encNat S) :
    ∀ m : ℕ, ComputableInSpace (fun x => tupleContains m (fL x) (fc x) (fv x)) encA encBool S
  | 0 => budget_const false
  | m + 1 => budget_or (budget_tupleContains hL hc hv m)
      (budget_natEq (budget_tupleDigit hL hc m) hv)

private theorem budget_tupleSubset {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {fL fc₁ fc₂ : α → ℕ} (hL : ComputableInSpace fL encA encNat S)
    (hc₁ : ComputableInSpace fc₁ encA encNat S)
    (hc₂ : ComputableInSpace fc₂ encA encNat S) :
    ∀ m₁ m₂ : ℕ,
      ComputableInSpace (fun x => tupleSubset m₁ m₂ (fL x) (fc₁ x) (fc₂ x)) encA encBool S
  | 0, _ => budget_const true
  | m₁ + 1, m₂ => budget_and (budget_tupleSubset hL hc₁ hc₂ m₁ m₂)
      (budget_tupleContains hL hc₂ (budget_tupleDigit hL hc₁ m₁) m₂)

private theorem kCliqueDegGeTwo_inSpace (k : ℕ) :
    ComputableInSpace (fun p : ℕ × Graph => kCliqueDegGeTwo k p.2 p.1)
      (encPair encNat encGraph) encBool
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair encNat encGraph
  let S₁ : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × (ℕ × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP₁ : (fun p : ℕ × Graph => Nat.log2 (encP p).length) ≼ S₁ :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega⟩
  have hlogP₂ : (fun q : ℕ × (ℕ × Graph) => Nat.log2 (encPair encNat encP q).length) ≼ S₂ :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat encP q
      have h2 := log2_encPair_le encNat encGraph q.2
      dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hlogG₂ : (fun q : ℕ × (ℕ × Graph) => Nat.log2 (encGraph q.2.2).length) ≼ S₂ :=
    ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hL₁ : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP₁
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S₁]; nlinarith⟩
  have hw₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.1) (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have hc₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.1) (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _)) hlogP₂
      ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hL₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.2.vertices.length)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₂
      ⟨cv, fun q => by have := hcv q.2.2; dsimp only [S₁, S₂]; nlinarith⟩
  have hgG₂ : ComputableInLogSpace (fun q : ℕ × (ℕ × Graph) => q.2.2)
      (encPair encNat encP) encGraph :=
    (ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)
  have hpred := budget_and
    (budget_and (lift_graphIsFirstVert hgG₂ hlogG₂ hlogP₂ hw₂)
      (budget_not (budget_tupleContains hL₂ hc₂ hw₂ k)))
    (budget_allAdjToTuple hgG₂ hlogG₂ hlogP₂ hL₂ hc₂ hw₂ k)
  have hcnt : ComputableInSpace _ encP encNat S₁ :=
    (ComputableInSpace.countWith hL₁ hpred).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega⟩
  exact (budget_natLt (budget_const 1) hcnt).of_enc_eq fun p => by
    unfold kCliqueDegGeTwo
    simp [show ∀ n : ℕ, (1 < n) ↔ (2 ≤ n) from fun _ => by omega]

/-- **Lemma 9 (`ADKK12`, LogSpace bound, `main.tex:584-588`)**: for every fixed `k : ℕ`,
constructing `kTreeCliqueTreeGraph k G` is computable in deterministic logarithmic space. -/
theorem kTreeCliqueTreeGraph_computableInLogSpace (k : ℕ) :
    ComputableInLogSpace (kTreeCliqueTreeGraph k) encGraph encGraph := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  let encP := encPair encNat encGraph
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hlogP : (fun p : ℕ × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S]; omega⟩
  have hlogG : (fun p : ℕ × Graph => Nat.log2 (encGraph p.2).length) ≼ S :=
    ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hgG : ComputableInLogSpace (fun p : ℕ × Graph => p.2) encP encGraph :=
    ComputableInLogSpace.snd _ _
  have hr : ComputableInSpace (fun p : ℕ × Graph => p.1) encP encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hL : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length) encP encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩
  have hdegOf : ∀ {f : ℕ × Graph → ℕ},
      ComputableInSpace f encP encNat S →
      ComputableInSpace (fun p => kCliqueDegGeTwo k p.2 (f p)) encP encBool S :=
    fun {f} hf =>
      (ComputableInSpace.bindWith (Sg := S) hf
        (((kCliqueDegGeTwo_inSpace k).comp_logSpace_context
          (f := fun q : ℕ × (ℕ × Graph) => (q.1, q.2.2))
          (S := fun p => 2 * S p + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun _ => by dsimp only [S]; omega⟩
          (fun p => by have :=
            log2_encPair_le encNat encGraph p; dsimp only [encP, S]; omega)).weaken
          ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
        ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S]; omega⟩
  have hLk1 := budget_natPow_const hL (k + 1)
  have hLk := budget_natPow_const hL k
  have hcV := budget_natSub hr hLk1
  have hvAt : ComputableInSpace (fun p : ℕ × Graph => kTreeVertAt k p.2 p.1)
      encP (encOption encNat) S := by
    refine (budget_ite (budget_natLt hr hLk1)
      (budget_ite (budget_isValidCliqueCode hgG hlogG hlogP hL hr (k + 1))
        (budget_optionSome (budget_natMul (budget_const 2) hr))
        (budget_const none))
      (budget_ite (budget_and (budget_isValidCliqueCode hgG hlogG hlogP hL hcV k) (hdegOf hcV))
        (budget_optionSome (budget_natSucc (budget_natMul (budget_const 2) hcV)))
        (budget_const none))).of_enc_eq fun p => ?_
    unfold kTreeVertAt
    by_cases h : p.1 < p.2.vertices.length ^ (k + 1) <;> simp [h]
  have hc1 := budget_natDiv hr hLk
  have hc0 := budget_natMod hr hLk
  have heAt : ComputableInSpace (fun p : ℕ × Graph => kTreeEdgeAt k p.2 p.1)
      encP (encOption (encPair encNat encNat)) S := by
    refine (budget_ite
      (budget_and
        (budget_and
          (budget_and (budget_isValidCliqueCode hgG hlogG hlogP hL hc1 (k + 1))
            (budget_isValidCliqueCode hgG hlogG hlogP hL hc0 k))
          (hdegOf hc0))
        (budget_tupleSubset hL hc0 hc1 k (k + 1)))
      (budget_optionSome
        (budget_prod (budget_natMul (budget_const 2) hc1)
          (budget_natSucc (budget_natMul (budget_const 2) hc0))))
      (budget_const none)).of_enc_eq fun p => rfl
  have hmV := budget_natAdd (budget_natPow_const graphVertsLen_inSpace (k + 1))
    (budget_natPow_const graphVertsLen_inSpace k)
  have hmE := budget_natMul (budget_natPow_const graphVertsLen_inSpace (k + 1))
    (budget_natPow_const graphVertsLen_inSpace k)
  exact graph_mk_computableInLogSpace
    (filterMap_option_logSpace hmV hvAt) (filterMap_option_logSpace hmE heAt)

/-! ### Part 2: LogSpace Tree Depth and Unique Centre (`treeDepthIdx`, `treeCenterIdx`) -/

/-- Distance from root `r` to vertex `v` in a tree `𝒯`, computed as the number of strict ancestors
of `v` (`treeIsInSubtreeIdx 𝒯 r u v = true` with `u ≠ v`). -/
@[expose]
def treeDepthIdx (𝒯 : Graph) (r v : ℕ) : ℕ :=
  (List.range 𝒯.vertices.length).countP fun u =>
    graphIsFirstVert 𝒯 u && decide (u ≠ v) && treeIsInSubtreeIdx 𝒯 r u v

/-- Formula for `treeDepthIdx 𝒯 r v`. -/
theorem treeDepthIdx_eq (𝒯 : Graph) (r v : ℕ) :
    treeDepthIdx 𝒯 r v =
      (List.range 𝒯.vertices.length).countP fun u =>
        graphIsFirstVert 𝒯 u && decide (u ≠ v) && treeIsInSubtreeIdx 𝒯 r u v := by
  rfl

/-- Local eccentricity minimality test: `u` is a first-occurrence vertex of `𝒯` with no vertex `w`
having strictly smaller eccentricity (`ecc(w) < ecc(u) ↔ ∃ v₂, ∀ v₁, d(w, v₁) < d(u, v₂)`). -/
@[expose]
def isTreeCenterIdx (𝒯 : Graph) (u : ℕ) : Bool :=
  let n := 𝒯.vertices.length
  graphIsFirstVert 𝒯 u &&
    !(List.range n).any fun w =>
      graphIsFirstVert 𝒯 w &&
      (List.range n).any fun v₂ =>
        graphIsFirstVert 𝒯 v₂ &&
        !(List.range n).any fun v₁ =>
          graphIsFirstVert 𝒯 v₁ && !decide (treeDepthIdx 𝒯 w v₁ < treeDepthIdx 𝒯 u v₂)

/-- Formula for `isTreeCenterIdx 𝒯 u`. -/
theorem isTreeCenterIdx_eq (𝒯 : Graph) (u : ℕ) :
    isTreeCenterIdx 𝒯 u =
      (let n := 𝒯.vertices.length
       graphIsFirstVert 𝒯 u &&
         !(List.range n).any fun w =>
           graphIsFirstVert 𝒯 w &&
           (List.range n).any fun v₂ =>
             graphIsFirstVert 𝒯 v₂ &&
             !(List.range n).any fun v₁ =>
               graphIsFirstVert 𝒯 v₁ && !decide (treeDepthIdx 𝒯 w v₁ < treeDepthIdx 𝒯 u v₂)) := by
  rfl

/-- First index `u < 𝒯.vertices.length` satisfying `isTreeCenterIdx 𝒯 u = true` (or `0` if none). -/
@[expose]
def treeCenterIdx (𝒯 : Graph) : ℕ :=
  ((List.range 𝒯.vertices.length).filter (isTreeCenterIdx 𝒯)).headD 0

/-- Formula for `treeCenterIdx 𝒯`. -/
theorem treeCenterIdx_eq (𝒯 : Graph) :
    treeCenterIdx 𝒯 = ((List.range 𝒯.vertices.length).filter (isTreeCenterIdx 𝒯)).headD 0 := by
  rfl

/-- Computing `treeDepthIdx 𝒯 r v` uses space `O(|r| + |v| + log |𝒯|)`. -/
theorem treeDepthIdx_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => treeDepthIdx p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encU := encPair encNat encNat
  let encP := encPair encU encGraph
  let S₁ : (ℕ × ℕ) × Graph → ℕ := fun p => (encU p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × ((ℕ × ℕ) × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP₁ : (fun p : (ℕ × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S₁ :=
    ⟨4, fun p => by have := log2_encPair_le encU encGraph p; dsimp only [encP, S₁]; omega⟩
  have hlogP₂ : (fun q : ℕ × ((ℕ × ℕ) × Graph) => Nat.log2 (encPair encNat encP q).length) ≼ S₂ :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat encP q
      have h2 := log2_encPair_le encU encGraph q.2
      dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hlogG₂ : (fun q : ℕ × ((ℕ × ℕ) × Graph) => Nat.log2 (encGraph q.2.2).length) ≼ S₂ :=
    ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hL₁ : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.vertices.length) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP₁
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S₁]; nlinarith⟩
  have hu₂ : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.1)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have hv₂ : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.1.2)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.fst encU encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₂
      ⟨1, fun q => by dsimp only [encU, S₁, S₂]; simp only [length_encPair]; omega⟩
  have hgG₂ : ComputableInLogSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.2)
      (encPair encNat encP) encGraph :=
    (ComputableInLogSpace.snd encU encGraph).comp' (ComputableInLogSpace.snd _ _)
  have hfirstU := lift_graphIsFirstVert hgG₂ hlogG₂ hlogP₂ hu₂
  have hne : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => decide (q.1 ≠ q.2.1.2))
      (encPair encNat encP) encBool S₂ :=
    (budget_not (budget_natEq hu₂ hv₂)).of_enc_eq fun q => by
      by_cases h : q.1 = q.2.1.2 <;> simp [h]
  have hsub : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => treeIsInSubtreeIdx q.2.2 q.2.1.1 q.1 q.2.1.2)
      (encPair encNat encP) encBool S₂ :=
    (treeIsInSubtreeIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × ((ℕ × ℕ) × Graph) => (((q.2.1.1, q.1), q.2.1.2), q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair
            ((ComputableInLogSpace.fst encNat encNat).comp'
              ((ComputableInLogSpace.fst encU encGraph).comp' (ComputableInLogSpace.snd _ _)))
            (ComputableInLogSpace.fst _ _))
          ((ComputableInLogSpace.snd encNat encNat).comp'
            ((ComputableInLogSpace.fst encU encGraph).comp' (ComputableInLogSpace.snd _ _))))
        ((ComputableInLogSpace.snd encU encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨6, fun q => by dsimp only [encU, S₁]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encU encGraph p; dsimp only [encP, S₁]; omega)).weaken
      ⟨8, fun _ => by dsimp only [encU, S₁, S₂]; omega⟩
  exact (ComputableInSpace.countWith hL₁ (budget_and (budget_and hfirstU hne) hsub)).weaken
    ⟨6, fun p => by
      have := log2_encPair_le encU encGraph p
      dsimp only [encP, S₁, encU] at this ⊢; omega⟩

/-- Computing `isTreeCenterIdx 𝒯 u` uses space `O(|u| + log |𝒯|)`. -/
theorem isTreeCenterIdx_inSpace :
    ComputableInSpace (fun p : ℕ × Graph => isTreeCenterIdx p.2 p.1)
      (encPair encNat encGraph) encBool
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP₁ := encPair encNat encGraph
  let encP₂ := encPair encNat encP₁
  let encP₃ := encPair encNat encP₂
  let encP₄ := encPair encNat encP₃
  let S₁ : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × (ℕ × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  let S₃ : ℕ × (ℕ × (ℕ × Graph)) → ℕ := fun q => (encNat q.1).length + S₂ q.2
  let S₄ : ℕ × (ℕ × (ℕ × (ℕ × Graph))) → ℕ := fun q => (encNat q.1).length + S₃ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlog₁ : (fun p : ℕ × Graph => Nat.log2 (encP₁ p).length) ≼ S₁ :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP₁, S₁]; omega⟩
  have hlog₂ : (fun q : ℕ × (ℕ × Graph) => Nat.log2 (encP₂ q).length) ≼ S₂ :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat encP₁ q
      have h2 := log2_encPair_le encNat encGraph q.2
      dsimp only [encP₁, encP₂, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hlog₃ : (fun q : ℕ × (ℕ × (ℕ × Graph)) => Nat.log2 (encP₃ q).length) ≼ S₃ :=
    ⟨8, fun q => by
      have h1 := log2_encPair_le encNat encP₂ q
      have h2 := log2_encPair_le encNat encP₁ q.2
      have h3 := log2_encPair_le encNat encGraph q.2.2
      dsimp only [encP₁, encP₂, encP₃, S₁, S₂, S₃] at h1 h2 h3 ⊢; omega⟩
  have hlog₄ : (fun q : ℕ × (ℕ × (ℕ × (ℕ × Graph))) => Nat.log2 (encP₄ q).length) ≼ S₄ :=
    ⟨12, fun q => by
      have h1 := log2_encPair_le encNat encP₃ q
      have h2 := log2_encPair_le encNat encP₂ q.2
      have h3 := log2_encPair_le encNat encP₁ q.2.2
      have h4 := log2_encPair_le encNat encGraph q.2.2.2
      dsimp only [encP₁, encP₂, encP₃, encP₄, S₁, S₂, S₃, S₄] at h1 h2 h3 h4 ⊢; omega⟩
  have hgG₂ : ComputableInLogSpace (fun q : ℕ × (ℕ × Graph) => q.2.2) encP₂ encGraph :=
    (ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)
  have hgG₃ : ComputableInLogSpace (fun q : ℕ × (ℕ × (ℕ × Graph)) => q.2.2.2) encP₃ encGraph :=
    hgG₂.comp' (ComputableInLogSpace.snd _ _)
  have hgG₄ : ComputableInLogSpace (fun q : ℕ × (ℕ × (ℕ × (ℕ × Graph))) => q.2.2.2.2)
      encP₄ encGraph :=
    hgG₃.comp' (ComputableInLogSpace.snd _ _)
  have hL₁ : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length) encP₁ encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlog₁
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S₁]; nlinarith⟩
  have hL₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.2.vertices.length) encP₂ encNat S₂ :=
    computableInLogSpace_to_inSpace (graphVertsLen_inSpace.computableInLogSpace.comp' hgG₂) hlog₂
      ⟨cv, fun q => by have := hcv q.2.2; dsimp only [S₁, S₂]; nlinarith⟩
  have hL₃ : ComputableInSpace (fun q : ℕ × (ℕ × (ℕ × Graph)) => q.2.2.2.vertices.length)
      encP₃ encNat S₃ :=
    computableInLogSpace_to_inSpace (graphVertsLen_inSpace.computableInLogSpace.comp' hgG₃) hlog₃
      ⟨cv, fun q => by have := hcv q.2.2.2; dsimp only [S₁, S₂, S₃]; nlinarith⟩
  have hv1₄ : ComputableInSpace (fun q : ℕ × (ℕ × (ℕ × (ℕ × Graph))) => q.1) encP₄ encNat S₄ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlog₄
      ⟨1, fun _ => by dsimp only [S₄]; omega⟩
  have hfirstV1 := lift_graphIsFirstVert hgG₄ ⟨1, fun _ => by dsimp only [S₁, S₂, S₃, S₄]; omega⟩
    hlog₄ hv1₄
  have hd1 : ComputableInSpace
      (fun q : ℕ × (ℕ × (ℕ × (ℕ × Graph))) => treeDepthIdx q.2.2.2.2 q.2.2.1 q.1)
      encP₄ encNat S₄ :=
    (treeDepthIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × (ℕ × (ℕ × Graph))) => ((q.2.2.1, q.1), q.2.2.2.2))
      (S := fun p => 2 * S₃ p + 8)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encP₁).comp'
            ((ComputableInLogSpace.snd encNat encP₂).comp' (ComputableInLogSpace.snd _ _)))
          (ComputableInLogSpace.fst _ _))
        hgG₄)
      ⟨4, fun q => by dsimp only [S₁, S₂, S₃]; simp only [length_encPair]; omega⟩
      (fun p => by
        have h1 := log2_encPair_le encNat encP₂ p
        have h2 := log2_encPair_le encNat encP₁ p.2
        have h3 := log2_encPair_le encNat encGraph p.2.2
        dsimp only [encP₁, encP₂, encP₃, S₁, S₂, S₃] at h1 h2 h3 ⊢; omega)).weaken
      ⟨12, fun _ => by dsimp only [S₁, S₂, S₃, S₄]; omega⟩
  have hd2 : ComputableInSpace
      (fun q : ℕ × (ℕ × (ℕ × (ℕ × Graph))) => treeDepthIdx q.2.2.2.2 q.2.2.2.1 q.2.1)
      encP₄ encNat S₄ :=
    (treeDepthIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × (ℕ × (ℕ × Graph))) => ((q.2.2.2.1, q.2.1), q.2.2.2.2))
      (S := fun p => 2 * S₃ p + 8)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encGraph).comp'
            ((ComputableInLogSpace.snd encNat encP₁).comp'
              ((ComputableInLogSpace.snd encNat encP₂).comp' (ComputableInLogSpace.snd _ _))))
          ((ComputableInLogSpace.fst encNat encP₂).comp' (ComputableInLogSpace.snd _ _)))
        hgG₄)
      ⟨4, fun q => by dsimp only [S₁, S₂, S₃]; simp only [length_encPair]; omega⟩
      (fun p => by
        have h1 := log2_encPair_le encNat encP₂ p
        have h2 := log2_encPair_le encNat encP₁ p.2
        have h3 := log2_encPair_le encNat encGraph p.2.2
        dsimp only [encP₁, encP₂, encP₃, S₁, S₂, S₃] at h1 h2 h3 ⊢; omega)).weaken
      ⟨12, fun _ => by dsimp only [S₁, S₂, S₃, S₄]; omega⟩
  have hanyV1 : ComputableInSpace _ encP₃ encBool S₃ :=
    (ComputableInSpace.anyWith hL₃
      (budget_and hfirstV1 (budget_not (budget_natLt hd1 hd2)))).weaken
      ⟨6, fun p => by
        have h1 := log2_encPair_le encNat encP₂ p
        have h2 := log2_encPair_le encNat encP₁ p.2
        have h3 := log2_encPair_le encNat encGraph p.2.2
        dsimp only [encP₁, encP₂, encP₃, S₁, S₂, S₃] at h1 h2 h3 ⊢; omega⟩
  have hv2₃ : ComputableInSpace (fun q : ℕ × (ℕ × (ℕ × Graph)) => q.1) encP₃ encNat S₃ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlog₃
      ⟨1, fun _ => by dsimp only [S₃]; omega⟩
  have hfirstV2 := lift_graphIsFirstVert hgG₃ ⟨1, fun _ => by dsimp only [S₁, S₂, S₃]; omega⟩
    hlog₃ hv2₃
  have hanyV2 : ComputableInSpace _ encP₂ encBool S₂ :=
    (ComputableInSpace.anyWith hL₂ (budget_and hfirstV2 (budget_not hanyV1))).weaken
      ⟨6, fun p => by
        have h1 := log2_encPair_le encNat encP₁ p
        have h2 := log2_encPair_le encNat encGraph p.2
        dsimp only [encP₁, encP₂, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hw₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.1) encP₂ encNat S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlog₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have hfirstW := lift_graphIsFirstVert hgG₂ ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩ hlog₂ hw₂
  have hanyW : ComputableInSpace _ encP₁ encBool S₁ :=
    (ComputableInSpace.anyWith hL₁ (budget_and hfirstW hanyV2)).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP₁, S₁]; omega⟩
  exact budget_and graphIsFirstVert_inSpace (budget_not hanyW)

/-- Computing `treeCenterIdx 𝒯` uses deterministic logarithmic space `O(log |𝒯|)`. -/
theorem treeCenterIdx_inSpace :
    ComputableInSpace treeCenterIdx encGraph encNat fun 𝒯 => Nat.log2 (encGraph 𝒯).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hlogP : (fun p : ℕ × Graph => Nat.log2 (encPair encNat encGraph p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega⟩
  have hu : ComputableInSpace (fun p : ℕ × Graph => p.1) (encPair encNat encGraph) encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hL : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length)
      (encPair encNat encGraph) encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S]; nlinarith⟩
  let step : ℕ × Graph → Option ℕ := fun p =>
    if p.1 < p.2.vertices.length then
      if isTreeCenterIdx p.2 p.1 then none else some (p.1 + 1)
    else none
  have hstep : ComputableInSpace step (encPair encNat encGraph) (encOption encNat) S := by
    refine (budget_ite (budget_natLt hu hL)
      (budget_ite isTreeCenterIdx_inSpace (budget_const none)
        (budget_optionSome (budget_natSucc hu)))
      (budget_const none)).of_enc_eq fun p => ?_
    unfold step
    by_cases h : p.1 < p.2.vertices.length <;> simp [h]
  -- Trajectory `traj 𝒯 j = j` stops at first `j < L` with `isTreeCenterIdx 𝒯 j = true` (or `L`)!
  have hex : ∀ 𝒯 : Graph, ∃ N : ℕ,
      N ≤ 𝒯.vertices.length ∧
      (∀ j < N, step (j, 𝒯) = some (j + 1)) ∧
      step (N, 𝒯) = none ∧
      (if N < 𝒯.vertices.length then N else 0) = treeCenterIdx 𝒯 := by
    intro 𝒯
    by_cases hex' : ∃ j, j < 𝒯.vertices.length ∧ isTreeCenterIdx 𝒯 j = true
    · classical
      set N := Nat.find hex'
      have hN : N < 𝒯.vertices.length ∧ isTreeCenterIdx 𝒯 N = true := Nat.find_spec hex'
      have hbefore : ∀ j < N, isTreeCenterIdx 𝒯 j = false := fun j hj =>
        Bool.eq_false_iff.mpr fun ht => Nat.find_min hex' hj ⟨by omega, ht⟩
      refine ⟨N, hN.1.le,
        fun j hj => by simp [step, show j < 𝒯.vertices.length by omega, hbefore j hj],
        by simp [step, hN.1, hN.2], ?_⟩
      simp only [hN.1, ↓reduceIte, treeCenterIdx]
      have hsplit : List.range 𝒯.vertices.length =
        List.range N ++ (N :: (List.range (𝒯.vertices.length - N - 1)).map (· + (N + 1))) := by
        have h1 : 𝒯.vertices.length = N + (1 + (𝒯.vertices.length - N - 1)) := by omega
        conv_lhs => rw [h1, List.range_add, List.range_add]
        simp [List.range_one, Nat.add_comm]
      rw [hsplit, List.filter_append]
      have hemp : (List.range N).filter (isTreeCenterIdx 𝒯) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hbefore x (List.mem_range.mp hx)]
      rw [hemp, List.nil_append, List.filter_cons, hN.2]
      simp
    · push Not at hex'
      have hall : ∀ j < 𝒯.vertices.length, isTreeCenterIdx 𝒯 j = false := fun j hj =>
        Bool.eq_false_iff.mpr (hex' j hj)
      refine ⟨𝒯.vertices.length, le_rfl, fun j hj => by simp [step, hj, hall j hj],
        by simp [step], ?_⟩
      simp only [lt_irrefl, ↓reduceIte, treeCenterIdx]
      have hemp : (List.range 𝒯.vertices.length).filter (isTreeCenterIdx 𝒯) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hall x (List.mem_range.mp hx)]
      rw [hemp]; rfl
  choose N hNle hst hstop hres using hex
  have hloop := ComputableInSpace.loopWith
    (S := fun 𝒯 => Nat.log2 (encGraph 𝒯).length)
    (fun _ j => j) N (budget_const 0) hstep (fun _ => rfl) hst hstop
    (B := fun 𝒯 => (cv + 1) * (Nat.log2 (encGraph 𝒯).length + 1))
    (fun 𝒯 j hj => by
      have h1 : (encNat j).length ≤ (encNat 𝒯.vertices.length).length :=
        length_encNat_mono (hj.trans (hNle 𝒯))
      have h2 := hcv 𝒯
      have h3 : (cv + 1) * (Nat.log2 (encGraph 𝒯).length + 1) =
          cv * (Nat.log2 (encGraph 𝒯).length + 1) + (Nat.log2 (encGraph 𝒯).length + 1) := by ring
      dsimp only [S] at h2 ⊢; omega)
  have hloop' : ComputableInSpace N encGraph encNat fun 𝒯 => Nat.log2 (encGraph 𝒯).length :=
    hloop.weaken ⟨cv + 4, fun 𝒯 => by
      have h1 : (cv + 4) * (Nat.log2 (encGraph 𝒯).length + 1) =
          (cv + 1) * (Nat.log2 (encGraph 𝒯).length + 1) +
            3 * (Nat.log2 (encGraph 𝒯).length + 1) := by ring
      dsimp only; omega⟩
  exact (budget_ite (budget_natLt hloop' graphVertsLen_inSpace) hloop' (budget_const 0)).of_enc_eq
    fun 𝒯 => by rw [← hres 𝒯]; by_cases h : N 𝒯 < 𝒯.vertices.length <;> simp [h]


end Papers.arxiv_2408_10338
