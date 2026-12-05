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

public import Papers.arxiv_2408_10338.BlockGraphsCore
public import Papers.arxiv_2408_10338.TreeCanonLogSpace

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith

/-!
# Deterministic Logarithmic-Space Constructions for Block Graphs and Remark 1 (§4.1)

This module supplies the deterministic logarithmic-space constructions underlying Section 4.1:

* **Lemma 7 (`lem:labBlock`, `main.tex:500-513`)**: local cut-vertex test `isCutVertIdx`,
  edge-block membership `inEdgeBlockIdx`, canonical block representative `isCanonBlockRep`,
  block size `edgeBlockSize`, explicit labelled block-cut graph `blockCutTreeGraph`, and
  `blockCutTreeGraph_computableInLogSpace`.
* **LogSpace block-graph recognition**: `isBlockGraphBool` and `isBlockGraphBool_inSpace` using
  the local diamond-free characterization together with `isTreeBool (blockCutTreeGraph G).1`.
* **Remark 1 (`main.tex:550-560`)**: `twoCliqueSumGraphOf`, `padFourGraph`, `paddedTwoCliqueSum`,
  and their deterministic logarithmic-space computability theorems.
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

/-! ### Part 1: Local LogSpace Predicates for Cut Vertices and Blocks (Lemma 7) -/

/-- Local cut-vertex test (`main.tex:506-508`): vertex `c` is a first-occurrence vertex having two
non-adjacent neighbors. -/
@[expose]
def isCutVertIdx (G : Graph) (c : ℕ) : Bool :=
  let L := G.vertices.length
  graphIsFirstVert G c &&
    (List.range (L * L)).any fun idx =>
      let u := idx / L
      let v := idx % L
      graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) &&
        graphAdjIdx G c u && graphAdjIdx G c v && !graphAdjIdx G u v

/-- Closed common neighborhood membership test for edge `{u, v}`: `x ∈ {u, v} ∪ (N(u) ∩ N(v))`. -/
@[expose]
def inEdgeBlockIdx (G : Graph) (u v x : ℕ) : Bool :=
  graphIsFirstVert G x &&
    (decide (x = u) || decide (x = v) || (graphAdjIdx G u x && graphAdjIdx G v x))

/-- Canonical edge representative of a block: `(u, v)` are the two smallest first-occurrence vertex
indices in the closed common neighborhood of edge `{u, v}`. -/
@[expose]
def isCanonBlockRep (G : Graph) (u v : ℕ) : Bool :=
  graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v &&
    !(List.range G.vertices.length).any fun x =>
      inEdgeBlockIdx G u v x && decide (x ≠ u) && decide (x < v)

/-- Clique size `|C(u, v)|` of the closed common neighborhood of edge `{u, v}`. -/
@[expose]
def edgeBlockSize (G : Graph) (u v : ℕ) : ℕ :=
  (List.range G.vertices.length).countP (inEdgeBlockIdx G u v)

/-- Vertex-ID emission at combined stream index `k < L + L * L` (`k < L` for cut vertices `2k+1`,
`k ≥ L` for canonical blocks `2(k - L)`). -/
@[expose]
def blockCutVertAt (G : Graph) (k : ℕ) : Option ℕ :=
  let L := G.vertices.length
  if k < L then
    if isCutVertIdx G k then some (2 * k + 1) else none
  else
    let idx := k - L
    let u := idx / L
    let v := idx % L
    if isCanonBlockRep G u v then some (2 * idx) else none

/-- Color emission aligned 1-to-1 with `blockCutVertAt G k`. -/
@[expose]
def blockCutColorAt (G : Graph) (k : ℕ) : Option ℕ :=
  let L := G.vertices.length
  if k < L then
    if isCutVertIdx G k then some 1 else none
  else
    let idx := k - L
    let u := idx / L
    let v := idx % L
    if isCanonBlockRep G u v then some (edgeBlockSize G u v) else none

/-- Edge emission at stream index `eidx < L * (L * L)` joining cut vertex `2c+1` to block
`2 * bidx` when `c ∈ C(u, v)`. -/
@[expose]
def blockCutEdgeAt (G : Graph) (eidx : ℕ) : Option (ℕ × ℕ) :=
  let L := G.vertices.length
  let L2 := L * L
  let c := eidx / L2
  let bidx := eidx % L2
  let u := bidx / L
  let v := bidx % L
  if isCutVertIdx G c && isCanonBlockRep G u v && inEdgeBlockIdx G u v c then
    some (2 * c + 1, 2 * bidx)
  else none

/-- **Lemma 7 (`lem:labBlock`, `main.tex:500-513`)**: explicit labelled block-cut graph constructed
in deterministic logarithmic space (`0`-vertex → empty, `1`-vertex → single node labelled `1`,
`≥ 2`-vertex → cut vertices labelled `1` and canonical edge-blocks labelled by clique size). -/
@[expose]
def blockCutTreeGraph (G : Graph) : Graph × List ℕ :=
  let n := numFirstVerts G
  if n = 0 then (⟨[], []⟩, [])
  else if n = 1 then (⟨[0], []⟩, [1])
  else
    let L := G.vertices.length
    let vs := (List.range (L + L * L)).filterMap (blockCutVertAt G)
    let cs := (List.range (L + L * L)).filterMap (blockCutColorAt G)
    let es := (List.range (L * (L * L))).filterMap (blockCutEdgeAt G)
    (⟨vs, es⟩, cs)

/-- Characterization of `isCutVertIdx G c` by non-adjacent neighbors in `[0, L)`. -/
theorem isCutVertIdx_eq (G : Graph) (c : ℕ) :
    isCutVertIdx G c =
      (let L := G.vertices.length
       graphIsFirstVert G c &&
         (List.range (L * L)).any fun idx =>
           let u := idx / L; let v := idx % L
           graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) &&
             graphAdjIdx G c u && graphAdjIdx G c v && !graphAdjIdx G u v) := by
  rfl

/-- Characterization of `inEdgeBlockIdx G u v x`. -/
theorem inEdgeBlockIdx_eq (G : Graph) (u v x : ℕ) :
    inEdgeBlockIdx G u v x =
      (graphIsFirstVert G x &&
        (decide (x = u) || decide (x = v) || (graphAdjIdx G u x && graphAdjIdx G v x))) := by
  rfl

/-- Characterization of `isCanonBlockRep G u v`. -/
theorem isCanonBlockRep_eq (G : Graph) (u v : ℕ) :
    isCanonBlockRep G u v =
      (graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v &&
        !(List.range G.vertices.length).any fun x =>
          inEdgeBlockIdx G u v x && decide (x ≠ u) && decide (x < v)) := by
  rfl

/-- Characterization of `edgeBlockSize G u v`. -/
theorem edgeBlockSize_eq (G : Graph) (u v : ℕ) :
    edgeBlockSize G u v = (List.range G.vertices.length).countP (inEdgeBlockIdx G u v) := by
  rfl

/-- Formula for `blockCutVertAt G k`. -/
theorem blockCutVertAt_eq (G : Graph) (k : ℕ) :
    blockCutVertAt G k =
      (let L := G.vertices.length
       if k < L then if isCutVertIdx G k then some (2 * k + 1) else none
       else let idx := k - L; let u := idx / L; let v := idx % L
         if isCanonBlockRep G u v then some (2 * idx) else none) := by
  rfl

/-- Formula for `blockCutColorAt G k`. -/
theorem blockCutColorAt_eq (G : Graph) (k : ℕ) :
    blockCutColorAt G k =
      (let L := G.vertices.length
       if k < L then if isCutVertIdx G k then some 1 else none
       else let idx := k - L; let u := idx / L; let v := idx % L
         if isCanonBlockRep G u v then some (edgeBlockSize G u v) else none) := by
  rfl

/-- Formula for `blockCutEdgeAt G eidx`. -/
theorem blockCutEdgeAt_eq (G : Graph) (eidx : ℕ) :
    blockCutEdgeAt G eidx =
      (let L := G.vertices.length; let L2 := L * L
       let c := eidx / L2; let bidx := eidx % L2
       let u := bidx / L; let v := bidx % L
       if isCutVertIdx G c && isCanonBlockRep G u v && inEdgeBlockIdx G u v c then
         some (2 * c + 1, 2 * bidx)
       else none) := by
  rfl

/-- Formula for `blockCutTreeGraph G`. -/
theorem blockCutTreeGraph_eq (G : Graph) :
    blockCutTreeGraph G =
      (let n := numFirstVerts G
       if n = 0 then (⟨[], []⟩, [])
       else if n = 1 then (⟨[0], []⟩, [1])
       else
         let L := G.vertices.length
         (⟨(List.range (L + L * L)).filterMap (blockCutVertAt G),
           (List.range (L * (L * L))).filterMap (blockCutEdgeAt G)⟩,
          (List.range (L + L * L)).filterMap (blockCutColorAt G))) := by
  rfl

private theorem natGraph_log2_le :
    (fun p : ℕ × Graph => Nat.log2 (encPair encNat encGraph p).length) ≼
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
  ⟨4, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only; omega⟩

private theorem natNatGraph_log2_le :
    (fun q : ℕ × (ℕ × Graph) =>
        Nat.log2 (encPair encNat (encPair encNat encGraph) q).length) ≼
      fun q => (encNat q.1).length + ((encNat q.2.1).length + Nat.log2 (encGraph q.2.2).length) :=
  ⟨4, fun q => by
    have h1 := log2_encPair_le encNat (encPair encNat encGraph) q
    have h2 := log2_encPair_le encNat encGraph q.2
    dsimp only at h1 h2 ⊢; omega⟩

private theorem natGraph_vertsLen_inSpace :
    ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length)
      (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  exact computableInLogSpace_to_inSpace
    (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _))
    natGraph_log2_le ⟨cv, fun p => by have := hcv p.2; dsimp only; nlinarith⟩

private theorem isCutVertIdx_inSpace :
    ComputableInSpace (fun p : ℕ × Graph => isCutVertIdx p.2 p.1)
      (encPair encNat encGraph) encBool
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encP := encPair encNat encGraph
  let S₁ : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × (ℕ × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP₂ : (fun q : ℕ × (ℕ × Graph) => Nat.log2 (encPair encNat encP q).length) ≼ S₂ :=
    natNatGraph_log2_le
  have hL₁ : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length) encP encNat S₁ :=
    natGraph_vertsLen_inSpace
  have hidx : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.1) (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have hc : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.1) (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _)) hlogP₂
      ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hL₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.2.vertices.length)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₂
      ⟨cv, fun q => by have := hcv q.2.2; dsimp only [S₁, S₂]; nlinarith⟩
  have hu := budget_natDiv hidx hL₂
  have hv := budget_natMod hidx hL₂
  have hfirstOf : ∀ {f : ℕ × (ℕ × Graph) → ℕ},
      ComputableInSpace f (encPair encNat encP) encNat S₂ →
      ComputableInSpace (fun q => graphIsFirstVert q.2.2 (f q)) (encPair encNat encP) encBool S₂ :=
    fun {f} hf =>
      (ComputableInSpace.bindWith (Sg := S₂) hf
        ((graphIsFirstVert_inSpace.comp_logSpace_context
          (f := fun z : ℕ × (ℕ × (ℕ × Graph)) => (z.1, z.2.2.2))
          (S := fun q => 2 * S₂ q + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encNat encGraph).comp'
              ((ComputableInLogSpace.snd encNat encP).comp' (ComputableInLogSpace.snd _ _))))
          ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
          (fun q => by
            have h1 := log2_encPair_le encNat encP q
            have h2 := log2_encPair_le encNat encGraph q.2
            dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega)).weaken
          ⟨4, fun _ => by dsimp only [S₁, S₂]; omega⟩)).weaken
        ⟨10, fun q => by
          have h1 := log2_encPair_le encNat encP q
          have h2 := log2_encPair_le encNat encGraph q.2
          dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hadjOf : ∀ {f g : ℕ × (ℕ × Graph) → ℕ},
      ComputableInSpace f (encPair encNat encP) encNat S₂ →
      ComputableInSpace g (encPair encNat encP) encNat S₂ →
      ComputableInSpace (fun q => graphAdjIdx q.2.2 (f q) (g q))
        (encPair encNat encP) encBool S₂ :=
    fun {f g} hf hg =>
      (ComputableInSpace.bindWith (Sg := S₂) (budget_prod hf hg)
        ((graphAdjIdx_inSpace.comp_logSpace_context
          (f := fun z : (ℕ × ℕ) × (ℕ × (ℕ × Graph)) => (z.1, z.2.2.2))
          (S := fun q => 2 * S₂ q + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encNat encGraph).comp'
              ((ComputableInLogSpace.snd encNat encP).comp' (ComputableInLogSpace.snd _ _))))
          ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
          (fun q => by
            have h1 := log2_encPair_le encNat encP q
            have h2 := log2_encPair_le encNat encGraph q.2
            dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega)).weaken
          ⟨4, fun _ => by dsimp only [S₁, S₂]; omega⟩)).weaken
        ⟨10, fun q => by
          have h1 := log2_encPair_le encNat encP q
          have h2 := log2_encPair_le encNat encGraph q.2
          dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hpred :=
    budget_and
      (budget_and
        (budget_and (budget_and (budget_and (hfirstOf hu) (hfirstOf hv)) (budget_natLt hu hv))
          (hadjOf hc hu))
        (hadjOf hc hv))
      (budget_not (hadjOf hu hv))
  have hany : ComputableInSpace _ encP encBool S₁ :=
    (ComputableInSpace.anyWith (budget_natMul hL₁ hL₁) hpred).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega⟩
  exact budget_and graphIsFirstVert_inSpace hany

private theorem inEdgeBlockIdx_inSpace :
    ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => inEdgeBlockIdx p.2 p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair (encPair encNat encNat) encNat) encGraph) encBool
      fun p => (encPair (encPair encNat encNat) encNat p.1).length +
        Nat.log2 (encGraph p.2).length := by
  let encT := encPair (encPair encNat encNat) encNat
  let encP := encPair encT encGraph
  let S : ((ℕ × ℕ) × ℕ) × Graph → ℕ := fun p => (encT p.1).length + Nat.log2 (encGraph p.2).length
  have hlogP : (fun p : ((ℕ × ℕ) × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S :=
    ⟨4, fun p => by have := log2_encPair_le encT encGraph p; dsimp only [encP, S]; omega⟩
  have hu : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.1.1) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have hv : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.1.2) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _))) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have hx : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => p.1.2) encP encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP
      ⟨1, fun p => by dsimp only [encT, S]; simp only [length_encPair]; omega⟩
  have hfirstX : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => graphIsFirstVert p.2 p.1.2)
      encP encBool S :=
    (graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => (p.1.2, p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
      ⟨1, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only [encT, S]; omega⟩
  have hadjUX : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => graphAdjIdx p.2 p.1.1.1 p.1.2)
      encP encBool S :=
    (graphAdjIdx_inSpace.comp_logSpace_context
      (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => ((p.1.1.1, p.1.2), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _)))
          ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encT, S]; omega⟩
  have hadjVX : ComputableInSpace (fun p : ((ℕ × ℕ) × ℕ) × Graph => graphAdjIdx p.2 p.1.1.2 p.1.2)
      encP encBool S :=
    (graphAdjIdx_inSpace.comp_logSpace_context
      (f := fun p : ((ℕ × ℕ) × ℕ) × Graph => ((p.1.1.2, p.1.2), p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.snd encNat encNat).comp'
            ((ComputableInLogSpace.fst _ encNat).comp' (ComputableInLogSpace.fst _ _)))
          ((ComputableInLogSpace.snd _ encNat).comp' (ComputableInLogSpace.fst _ _)))
        (ComputableInLogSpace.snd _ _))
      ⟨4, fun p => by dsimp only [encT]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only [encT, S]; omega⟩
  exact budget_and hfirstX
    (budget_or (budget_or (budget_natEq hx hu) (budget_natEq hx hv)) (budget_and hadjUX hadjVX))

private theorem isCanonBlockRep_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => isCanonBlockRep p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encBool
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
  have hu₁ : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.1) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP₁
      ⟨1, fun p => by dsimp only [encU, S₁]; simp only [length_encPair]; omega⟩
  have hv₁ : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.1.2) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _)) hlogP₁
      ⟨1, fun p => by dsimp only [encU, S₁]; simp only [length_encPair]; omega⟩
  have hL₁ : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.vertices.length) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP₁
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S₁]; nlinarith⟩
  have hfirstU : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => graphIsFirstVert p.2 p.1.1)
      encP encBool S₁ :=
    (graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun p : (ℕ × ℕ) × Graph => (p.1.1, p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
      ⟨1, fun p => by dsimp only [encU]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only [encU, S₁]; omega⟩
  have hfirstV : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => graphIsFirstVert p.2 p.1.2)
      encP encBool S₁ :=
    (graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun p : (ℕ × ℕ) × Graph => (p.1.2, p.2))
      (S := fun G => Nat.log2 (encGraph G).length)
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
      ⟨1, fun p => by dsimp only [encU]; simp only [length_encPair]; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only [encU, S₁]; omega⟩
  have hx₂ : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.1)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have hu₂ : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.1.1)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encNat).comp'
        ((ComputableInLogSpace.fst encU encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₂
      ⟨1, fun q => by dsimp only [encU, S₁, S₂]; simp only [length_encPair]; omega⟩
  have hv₂ : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => q.2.1.2)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.snd encNat encNat).comp'
        ((ComputableInLogSpace.fst encU encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₂
      ⟨1, fun q => by dsimp only [encU, S₁, S₂]; simp only [length_encPair]; omega⟩
  have hin : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => inEdgeBlockIdx q.2.2 q.2.1.1 q.2.1.2 q.1)
      (encPair encNat encP) encBool S₂ :=
    (inEdgeBlockIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × ((ℕ × ℕ) × Graph) => ((q.2.1, q.1), q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encU encGraph).comp' (ComputableInLogSpace.snd _ _))
          (ComputableInLogSpace.fst _ _))
        ((ComputableInLogSpace.snd encU encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encU, S₁]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encU encGraph p; dsimp only [encP, S₁]; omega)).weaken
      ⟨6, fun _ => by dsimp only [encU, S₁, S₂]; omega⟩
  have hneU : ComputableInSpace (fun q : ℕ × ((ℕ × ℕ) × Graph) => decide (q.1 ≠ q.2.1.1))
      (encPair encNat encP) encBool S₂ :=
    (budget_not (budget_natEq hx₂ hu₂)).of_enc_eq fun q => by by_cases h : q.1 =
      q.2.1.1 <;> simp [h]
  have hany : ComputableInSpace _ encP encBool S₁ :=
    (ComputableInSpace.anyWith hL₁
      (budget_and (budget_and hin hneU) (budget_natLt hx₂ hv₂))).weaken
      ⟨6, fun p => by have := log2_encPair_le encU encGraph p; dsimp only [encP, S₁]; omega⟩
  exact budget_and (budget_and (budget_and (budget_and hfirstU hfirstV) (budget_natLt hu₁ hv₁))
    graphAdjIdx_inSpace) (budget_not hany)

private theorem edgeBlockSize_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × Graph => edgeBlockSize p.2 p.1.1 p.1.2)
      (encPair (encPair encNat encNat) encGraph) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length := by
  let encU := encPair encNat encNat
  let encP := encPair encU encGraph
  let S₁ : (ℕ × ℕ) × Graph → ℕ := fun p => (encU p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × ((ℕ × ℕ) × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP₁ : (fun p : (ℕ × ℕ) × Graph => Nat.log2 (encP p).length) ≼ S₁ :=
    ⟨4, fun p => by have := log2_encPair_le encU encGraph p; dsimp only [encP, S₁]; omega⟩
  have hL₁ : ComputableInSpace (fun p : (ℕ × ℕ) × Graph => p.2.vertices.length) encP encNat S₁ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP₁
      ⟨cv, fun p => by have := hcv p.2; dsimp only [S₁]; nlinarith⟩
  have hin : ComputableInSpace
      (fun q : ℕ × ((ℕ × ℕ) × Graph) => inEdgeBlockIdx q.2.2 q.2.1.1 q.2.1.2 q.1)
      (encPair encNat encP) encBool S₂ :=
    (inEdgeBlockIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × ((ℕ × ℕ) × Graph) => ((q.2.1, q.1), q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encU encGraph).comp' (ComputableInLogSpace.snd _ _))
          (ComputableInLogSpace.fst _ _))
        ((ComputableInLogSpace.snd encU encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [encU, S₁]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encU encGraph p; dsimp only [encP, S₁]; omega)).weaken
      ⟨6, fun _ => by dsimp only [encU, S₁, S₂]; omega⟩
  exact (ComputableInSpace.countWith hL₁ hin).weaken
    ⟨6, fun p => by have :=
      log2_encPair_le encU encGraph p; dsimp only [encP, S₁, encU] at this ⊢; omega⟩

/-- Reusable LogSpace filter-map helper for graph-indexed streams bounded by `m G`. -/
theorem filterMap_option_logSpace {β : Type} {encB : β ↪ List Bool}
    {m : Graph → ℕ} {g : ℕ × Graph → Option β}
    (hm : ComputableInSpace m encGraph encNat fun G => Nat.log2 (encGraph G).length)
    (hg : ComputableInSpace g (encPair encNat encGraph) (encOption encB)
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length) :
    ComputableInLogSpace (fun G => (List.range (m G)).filterMap fun i => g (i, G))
      encGraph (encList encB) := by
  let P : ℕ × Graph → Bool := fun p => decide (p.1 < m p.2)
  have hP : ComputableInLogSpace P (encPair encNat encGraph) encBool :=
    natLt_bound_computableInLogSpace hm
  have htrue := (inSpace_restrict_of_encNat_le hm hg (pred := fun p => P p = true)
    fun p hp => length_encNat_mono (of_decide_eq_true hp).le).computableInLogSpace
  have hg' : ComputableInLogSpace (fun p : ℕ × Graph => if P p then g p else none)
      (encPair encNat encGraph) (encOption encB) :=
    ComputableInLogSpace.ite_subtype hP htrue
      ((ComputableInLogSpace.const (none : Option β)).restrict _)
  refine (filterMapRange_computableInLogSpace hm hg').congr_fun fun G => ?_
  refine List.filterMap_congr fun i hi => ?_
  have hPt : P (i, G) = true := decide_eq_true (List.mem_range.mp hi)
  simp [hPt]

private theorem natGraph_fst_inSpace :
    ComputableInSpace (fun p : ℕ × Graph => p.1) (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
  computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) natGraph_log2_le
    ⟨1, fun _ => by dsimp only; omega⟩

private theorem natGraph_bind1_inSpace {γ : Type} {encC : γ ↪ List Bool}
    {g : ℕ × Graph → γ}
    (hg : ComputableInSpace g (encPair encNat encGraph) encC
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length)
    {f : ℕ × Graph → ℕ}
    (hf : ComputableInSpace f (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length) :
    ComputableInSpace (fun p : ℕ × Graph => g (f p, p.2)) (encPair encNat encGraph) encC
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
  (ComputableInSpace.bindWith
    (Sg := fun p : ℕ × Graph => (encNat p.1).length + Nat.log2 (encGraph p.2).length) hf
    ((hg.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => (q.1, q.2.2))
      (S := fun p : ℕ × Graph => 2 * ((encNat p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun _ => by dsimp only; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; omega)).weaken
      ⟨4, fun _ => by dsimp only; omega⟩)).weaken
    ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only; omega⟩

private theorem natGraph_bind2_inSpace {γ : Type} {encC : γ ↪ List Bool}
    {g : (ℕ × ℕ) × Graph → γ}
    (hg : ComputableInSpace g (encPair (encPair encNat encNat) encGraph) encC
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length)
    {u v : ℕ × Graph → ℕ}
    (hu : ComputableInSpace u (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length)
    (hv : ComputableInSpace v (encPair encNat encGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length) :
    ComputableInSpace (fun p : ℕ × Graph => g ((u p, v p), p.2)) (encPair encNat encGraph) encC
      fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length :=
  (ComputableInSpace.bindWith
    (Sg := fun p : ℕ × Graph => (encNat p.1).length + Nat.log2 (encGraph p.2).length)
    (budget_prod hu hv)
    ((hg.comp_logSpace_context
      (f := fun q : (ℕ × ℕ) × (ℕ × Graph) => (q.1, q.2.2))
      (S := fun p : ℕ × Graph => 2 * ((encNat p.1).length + Nat.log2 (encGraph p.2).length) + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun _ => by dsimp only; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; omega)).weaken
      ⟨4, fun _ => by dsimp only; omega⟩)).weaken
    ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only; omega⟩

/-- **Lemma 7 (`lem:labBlock`, LogSpace bound, `main.tex:500-513`)**: constructing the labelled
block-cut tree `blockCutTreeGraph G` is computable in deterministic logarithmic space. -/
theorem blockCutTreeGraph_computableInLogSpace :
    ComputableInLogSpace blockCutTreeGraph encGraph encColoredGraph := by
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hk := natGraph_fst_inSpace
  have hL := natGraph_vertsLen_inSpace
  have hctx2 : ∀ {γ : Type} {encC : γ ↪ List Bool} {f : (ℕ × ℕ) × Graph → γ},
      ComputableInSpace f (encPair (encPair encNat encNat) encGraph) encC
        (fun p => (encPair encNat encNat p.1).length + Nat.log2 (encGraph p.2).length) →
      ∀ {u v : ℕ × Graph → ℕ},
        ComputableInSpace u (encPair encNat encGraph) encNat S →
        ComputableInSpace v (encPair encNat encGraph) encNat S →
        ComputableInSpace (fun p => f ((u p, v p), p.2)) (encPair encNat encGraph) encC S :=
    fun {_ _ _} hf {_ _} hu hv => natGraph_bind2_inSpace hf hu hv
  have hidxV := budget_natSub hk hL
  have huV := budget_natDiv hidxV hL
  have hvV := budget_natMod hidxV hL
  have hrepV := hctx2 isCanonBlockRep_inSpace huV hvV
  have hszV := hctx2 edgeBlockSize_inSpace huV hvV
  have hvertAt : ComputableInSpace (fun p : ℕ × Graph => blockCutVertAt p.2 p.1)
      (encPair encNat encGraph) (encOption encNat) S := by
    refine (budget_ite (budget_natLt hk hL)
      (budget_ite isCutVertIdx_inSpace
        (budget_optionSome (budget_natSucc (budget_natMul (budget_const 2) hk)))
        (budget_const none))
      (budget_ite hrepV
        (budget_optionSome (budget_natMul (budget_const 2) hidxV))
        (budget_const none))).of_enc_eq fun p => ?_
    unfold blockCutVertAt
    by_cases hlt : p.1 < p.2.vertices.length <;> simp [hlt]
  have hcolAt : ComputableInSpace (fun p : ℕ × Graph => blockCutColorAt p.2 p.1)
      (encPair encNat encGraph) (encOption encNat) S := by
    refine (budget_ite (budget_natLt hk hL)
      (budget_ite isCutVertIdx_inSpace (budget_optionSome (budget_const 1)) (budget_const none))
      (budget_ite hrepV (budget_optionSome hszV) (budget_const none))).of_enc_eq fun p => ?_
    unfold blockCutColorAt
    by_cases hlt : p.1 < p.2.vertices.length <;> simp [hlt]
  have hL2 := budget_natMul hL hL
  have hcE := budget_natDiv hk hL2
  have hbE := budget_natMod hk hL2
  have huE := budget_natDiv hbE hL
  have hvE := budget_natMod hbE hL
  have hcutE : ComputableInSpace
      (fun p : ℕ × Graph => isCutVertIdx p.2 (p.1 / (p.2.vertices.length * p.2.vertices.length)))
      (encPair encNat encGraph) encBool S :=
    (ComputableInSpace.bindWith (Sg := S) hcE
      ((isCutVertIdx_inSpace.comp_logSpace_context
        (f := fun q : ℕ × (ℕ × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega⟩
  have hrepE := hctx2 isCanonBlockRep_inSpace huE hvE
  have hinE : ComputableInSpace
      (fun p : ℕ × Graph =>
        inEdgeBlockIdx p.2
          ((p.1 % (p.2.vertices.length * p.2.vertices.length)) / p.2.vertices.length)
          ((p.1 % (p.2.vertices.length * p.2.vertices.length)) % p.2.vertices.length)
          (p.1 / (p.2.vertices.length * p.2.vertices.length)))
      (encPair encNat encGraph) encBool S :=
    (ComputableInSpace.bindWith (Sg := S) (budget_prod (budget_prod huE hvE) hcE)
      ((inEdgeBlockIdx_inSpace.comp_logSpace_context
        (f := fun q : ((ℕ × ℕ) × ℕ) × (ℕ × Graph) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega)).weaken
        ⟨4, fun _ => by dsimp only [S]; omega⟩)).weaken
      ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [S]; omega⟩
  have hedgeAt : ComputableInSpace (fun p : ℕ × Graph => blockCutEdgeAt p.2 p.1)
      (encPair encNat encGraph) (encOption (encPair encNat encNat)) S := by
    refine (budget_ite (budget_and (budget_and hcutE hrepE) hinE)
      (budget_optionSome
        (budget_prod (budget_natSucc (budget_natMul (budget_const 2) hcE))
          (budget_natMul (budget_const 2) hbE)))
      (budget_const none)).of_enc_eq fun p => rfl
  have hmV := budget_natAdd graphVertsLen_inSpace
    (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace)
  have hmE := budget_natMul graphVertsLen_inSpace
    (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace)
  have hvs := filterMap_option_logSpace hmV hvertAt
  have hcs := filterMap_option_logSpace hmV hcolAt
  have hes := filterMap_option_logSpace hmE hedgeAt
  have hmain : ComputableInLogSpace
      (fun G : Graph =>
        let L := G.vertices.length
        (⟨(List.range (L + L * L)).filterMap (blockCutVertAt G),
          (List.range (L * (L * L))).filterMap (blockCutEdgeAt G)⟩,
         (List.range (L + L * L)).filterMap (blockCutColorAt G)))
      encGraph encColoredGraph :=
    ComputableInLogSpace.pair (graph_mk_computableInLogSpace hvs hes) hcs
  have hn0 : ComputableInLogSpace (fun G : Graph => decide (numFirstVerts G =
    0)) encGraph encBool :=
    (budget_natEq numFirstVerts_inSpace (budget_const 0)).computableInLogSpace
  have hn1 : ComputableInLogSpace (fun G : Graph => decide (numFirstVerts G =
    1)) encGraph encBool :=
    (budget_natEq numFirstVerts_inSpace (budget_const 1)).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype hn0
    ((ComputableInLogSpace.const ((⟨[], []⟩ : Graph), ([] : List ℕ))).restrict _)
    ((ComputableInLogSpace.ite_subtype hn1
      ((ComputableInLogSpace.const ((⟨[0], []⟩ : Graph), ([1] : List ℕ))).restrict _)
      (hmain.restrict _)).restrict _)).congr_fun fun G => ?_
  unfold blockCutTreeGraph
  by_cases h0 : numFirstVerts G = 0 <;> by_cases h1 : numFirstVerts G = 1 <;> simp [h0, h1]

/-! ### Part 2: Deterministic Logarithmic-Space Block-Graph Recognition -/

/-- Every first-occurrence vertex of `G` has at least one neighbor. -/
@[expose]
def allVertsHaveNeighbor (G : Graph) : Bool :=
  !(List.range G.vertices.length).any fun u =>
    graphIsFirstVert G u &&
      !(List.range G.vertices.length).any fun v =>
        graphIsFirstVert G v && graphAdjIdx G u v

/-- Every edge `{u, v}` has a clique closed common neighborhood `C(u, v)` (diamond-free). -/
@[expose]
def allEdgeBlocksAreCliques (G : Graph) : Bool :=
  let L := G.vertices.length
  !(List.range (L * L)).any fun eidx =>
    let u := eidx / L
    let v := eidx % L
    graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v &&
      (List.range (L * L)).any fun pidx =>
        let x := pidx / L
        let y := pidx % L
        inEdgeBlockIdx G u v x && inEdgeBlockIdx G u v y && decide (x < y) &&
          !graphAdjIdx G x y

/-- Deterministic LogSpace recognizer for finite block graphs (`IsBlockGraph G.induced`). -/
@[expose]
def isBlockGraphBool (G : Graph) : Bool :=
  let n := numFirstVerts G
  if n = 0 then false
  else if n = 1 then true
  else
    allVertsHaveNeighbor G && allEdgeBlocksAreCliques G &&
      isTreeBool (blockCutTreeGraph G).1

/-- Formula for `allVertsHaveNeighbor G`. -/
theorem allVertsHaveNeighbor_eq (G : Graph) :
    allVertsHaveNeighbor G =
      !(List.range G.vertices.length).any fun u =>
        graphIsFirstVert G u &&
          !(List.range G.vertices.length).any fun v =>
            graphIsFirstVert G v && graphAdjIdx G u v := by
  rfl

/-- Formula for `allEdgeBlocksAreCliques G`. -/
theorem allEdgeBlocksAreCliques_eq (G : Graph) :
    allEdgeBlocksAreCliques G =
      (let L := G.vertices.length
       !(List.range (L * L)).any fun eidx =>
         let u := eidx / L; let v := eidx % L
         graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v &&
           (List.range (L * L)).any fun pidx =>
             let x := pidx / L; let y := pidx % L
             inEdgeBlockIdx G u v x && inEdgeBlockIdx G u v y && decide (x < y) &&
               !graphAdjIdx G x y) := by
  rfl

/-- Formula for `isBlockGraphBool G`. -/
theorem isBlockGraphBool_eq (G : Graph) :
    isBlockGraphBool G =
      (let n := numFirstVerts G
       if n = 0 then false
       else if n = 1 then true
       else allVertsHaveNeighbor G && allEdgeBlocksAreCliques G &&
         isTreeBool (blockCutTreeGraph G).1) := by
  rfl

private theorem allVertsHaveNeighbor_inSpace :
    ComputableInSpace allVertsHaveNeighbor encGraph encBool
      fun G => Nat.log2 (encGraph G).length := by
  let encP := encPair encNat encGraph
  let S₁ : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × (ℕ × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  have hL₁ : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length) encP encNat S₁ :=
    natGraph_vertsLen_inSpace
  have hfirstV : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => graphIsFirstVert q.2.2 q.1)
      (encPair encNat encP) encBool S₂ :=
    (graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => (q.1, q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun _ => by dsimp only [S₁]; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega)).weaken
      ⟨4, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hadjUV : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => graphAdjIdx q.2.2 q.2.1 q.1)
      (encPair encNat encP) encBool S₂ :=
    (graphAdjIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × Graph) => ((q.2.1, q.1), q.2.2))
      (S := fun p => 2 * S₁ p + 4)
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.pair
          ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _))
          (ComputableInLogSpace.fst _ _))
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨4, fun q => by dsimp only [S₁]; simp only [length_encPair]; omega⟩
      (fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega)).weaken
      ⟨6, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hanyV : ComputableInSpace _ encP encBool S₁ :=
    (ComputableInSpace.anyWith hL₁ (budget_and hfirstV hadjUV)).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega⟩
  exact budget_not ((ComputableInSpace.anyWith graphVertsLen_inSpace
    (budget_and graphIsFirstVert_inSpace (budget_not hanyV))).weaken
    (S₁ := fun G => Nat.log2 (encGraph G).length) ⟨2, fun _ => by dsimp only; omega⟩)

private theorem allEdgeBlocksAreCliques_inSpace :
    ComputableInSpace allEdgeBlocksAreCliques encGraph encBool
      fun G => Nat.log2 (encGraph G).length := by
  let encP := encPair encNat encGraph
  let S₁ : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  let S₂ : ℕ × (ℕ × Graph) → ℕ := fun q => (encNat q.1).length + S₁ q.2
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogP₁ : (fun p : ℕ × Graph => Nat.log2 (encP p).length) ≼ S₁ := natGraph_log2_le
  have hlogP₂ : (fun q : ℕ × (ℕ × Graph) => Nat.log2 (encPair encNat encP q).length) ≼ S₂ :=
    natNatGraph_log2_le
  have heidx₁ : ComputableInSpace (fun p : ℕ × Graph => p.1) encP encNat S₁ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₁
      ⟨1, fun _ => by dsimp only [S₁]; omega⟩
  have hL₁ : ComputableInSpace (fun p : ℕ × Graph => p.2.vertices.length) encP encNat S₁ :=
    natGraph_vertsLen_inSpace
  have hu₁ := budget_natDiv heidx₁ hL₁
  have hv₁ := budget_natMod heidx₁ hL₁
  have hfirst1 : ∀ {f : ℕ × Graph → ℕ},
      ComputableInSpace f encP encNat S₁ →
      ComputableInSpace (fun p => graphIsFirstVert p.2 (f p)) encP encBool S₁ :=
    fun {f} hf =>
      (ComputableInSpace.bindWith (Sg := S₁) hf
        ((graphIsFirstVert_inSpace.comp_logSpace_context
          (f := fun z : ℕ × (ℕ × Graph) => (z.1, z.2.2))
          (S := fun p => 2 * S₁ p + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun _ => by dsimp only [S₁]; omega⟩
          (fun p => by have :=
            log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega)).weaken
          ⟨4, fun _ => by dsimp only [S₁]; omega⟩)).weaken
        ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega⟩
  have hadj1 : ComputableInSpace
      (fun p : ℕ × Graph => graphAdjIdx p.2 (p.1 / p.2.vertices.length) (p.1 % p.2.vertices.length))
      encP encBool S₁ :=
    (ComputableInSpace.bindWith (Sg := S₁) (budget_prod hu₁ hv₁)
      ((graphAdjIdx_inSpace.comp_logSpace_context
        (f := fun z : (ℕ × ℕ) × (ℕ × Graph) => (z.1, z.2.2))
        (S := fun p => 2 * S₁ p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S₁]; omega⟩
        (fun p => by have :=
          log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega)).weaken
        ⟨4, fun _ => by dsimp only [S₁]; omega⟩)).weaken
      ⟨10, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega⟩
  have hpidx₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.1)
    (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP₂
      ⟨1, fun _ => by dsimp only [S₂]; omega⟩
  have heidx₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.1)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encGraph).comp' (ComputableInLogSpace.snd _ _)) hlogP₂
      ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
  have hL₂ : ComputableInSpace (fun q : ℕ × (ℕ × Graph) => q.2.2.vertices.length)
      (encPair encNat encP) encNat S₂ :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.snd encNat encGraph).comp' (ComputableInLogSpace.snd _ _))) hlogP₂
      ⟨cv, fun q => by have := hcv q.2.2; dsimp only [S₁, S₂]; nlinarith⟩
  have hu₂ := budget_natDiv heidx₂ hL₂
  have hv₂ := budget_natMod heidx₂ hL₂
  have hx₂ := budget_natDiv hpidx₂ hL₂
  have hy₂ := budget_natMod hpidx₂ hL₂
  have hinOf : ∀ {f : ℕ × (ℕ × Graph) → ℕ},
      ComputableInSpace f (encPair encNat encP) encNat S₂ →
      ComputableInSpace
        (fun q => inEdgeBlockIdx q.2.2 (q.2.1 / q.2.2.vertices.length)
          (q.2.1 % q.2.2.vertices.length) (f q))
        (encPair encNat encP) encBool S₂ :=
    fun {f} hf =>
      (ComputableInSpace.bindWith (Sg := S₂) (budget_prod (budget_prod hu₂ hv₂) hf)
        ((inEdgeBlockIdx_inSpace.comp_logSpace_context
          (f := fun z : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × Graph)) => (z.1, z.2.2.2))
          (S := fun q => 2 * S₂ q + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encNat encGraph).comp'
              ((ComputableInLogSpace.snd encNat encP).comp' (ComputableInLogSpace.snd _ _))))
          ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
          (fun q => by
            have h1 := log2_encPair_le encNat encP q
            have h2 := log2_encPair_le encNat encGraph q.2
            dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega)).weaken
          ⟨4, fun _ => by dsimp only [S₁, S₂]; omega⟩)).weaken
        ⟨10, fun q => by
          have h1 := log2_encPair_le encNat encP q
          have h2 := log2_encPair_le encNat encGraph q.2
          dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hadjXY : ComputableInSpace
      (fun q : ℕ × (ℕ × Graph) =>
        graphAdjIdx q.2.2 (q.1 / q.2.2.vertices.length) (q.1 % q.2.2.vertices.length))
      (encPair encNat encP) encBool S₂ :=
    (ComputableInSpace.bindWith (Sg := S₂) (budget_prod hx₂ hy₂)
      ((graphAdjIdx_inSpace.comp_logSpace_context
        (f := fun z : (ℕ × ℕ) × (ℕ × (ℕ × Graph)) => (z.1, z.2.2.2))
        (S := fun q => 2 * S₂ q + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encGraph).comp'
            ((ComputableInLogSpace.snd encNat encP).comp' (ComputableInLogSpace.snd _ _))))
        ⟨1, fun _ => by dsimp only [S₁, S₂]; omega⟩
        (fun q => by
          have h1 := log2_encPair_le encNat encP q
          have h2 := log2_encPair_le encNat encGraph q.2
          dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega)).weaken
        ⟨4, fun _ => by dsimp only [S₁, S₂]; omega⟩)).weaken
      ⟨10, fun q => by
        have h1 := log2_encPair_le encNat encP q
        have h2 := log2_encPair_le encNat encGraph q.2
        dsimp only [encP, S₁, S₂] at h1 h2 ⊢; omega⟩
  have hbadPair := budget_and
    (budget_and (budget_and (hinOf hx₂) (hinOf hy₂)) (budget_natLt hx₂ hy₂))
    (budget_not hadjXY)
  have hanyPair : ComputableInSpace _ encP encBool S₁ :=
    (ComputableInSpace.anyWith (budget_natMul hL₁ hL₁) hbadPair).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encGraph p; dsimp only [encP, S₁]; omega⟩
  have hbadEdge := budget_and
    (budget_and (budget_and (budget_and (hfirst1 hu₁) (hfirst1 hv₁)) (budget_natLt hu₁ hv₁)) hadj1)
    hanyPair
  exact budget_not ((ComputableInSpace.anyWith
    (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace) hbadEdge).weaken
    (S₁ := fun G => Nat.log2 (encGraph G).length) ⟨2, fun _ => by dsimp only; omega⟩)

/-- Computing `isBlockGraphBool G` uses deterministic logarithmic space. -/
theorem isBlockGraphBool_inSpace :
    ComputableInSpace isBlockGraphBool encGraph encBool
      fun G => Nat.log2 (encGraph G).length := by
  have htreeLog : ComputableInLogSpace (fun G : Graph => isTreeBool (blockCutTreeGraph G).1)
      encGraph encBool :=
    isTreeBool_inSpace.computableInLogSpace.comp'
      ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
        blockCutTreeGraph_computableInLogSpace)
  have htree := htreeLog.inSpace_of_length_log ⟨1, fun _ => by simp⟩
  refine (budget_ite (budget_natEq numFirstVerts_inSpace (budget_const 0)) (budget_const false)
    (budget_ite (budget_natEq numFirstVerts_inSpace (budget_const 1)) (budget_const true)
      (budget_and (budget_and allVertsHaveNeighbor_inSpace allEdgeBlocksAreCliques_inSpace)
        htree))).of_enc_eq fun G => ?_
  unfold isBlockGraphBool
  by_cases h0 : numFirstVerts G = 0 <;> by_cases h1 : numFirstVerts G = 1 <;> simp [h0, h1]

/-! ### Part 3: Remark 1 LogSpace Constructions (`twoCliqueSumGraphOf`, `padFourGraph`) -/

/-- Vertex-ID emission for `padFourGraph G`: `0, 1, 2, 3` (four fresh isolated vertices) followed
by `i + 4` for each first-occurrence vertex index `i < L`. -/
@[expose]
def padFourVertAt (G : Graph) (k : ℕ) : Option ℕ :=
  if k < 4 then some k
  else if graphIsFirstVert G (k - 4) then some k
  else none

/-- Edge emission for `padFourGraph G`: shifted edges `(i + 4, j + 4)` for `i < j` adjacent. -/
@[expose]
def padFourEdgeAt (G : Graph) (idx : ℕ) : Option (ℕ × ℕ) :=
  let L := G.vertices.length
  let i := idx / L
  let j := idx % L
  if graphIsFirstVert G i && graphIsFirstVert G j && decide (i < j) && graphAdjIdx G i j then
    some (i + 4, j + 4)
  else none

/-- Adds 4 fresh isolated vertices to `G` (re-indexing existing vertices to first-occurrence
positions shifted by `4`), ensuring `|V(padFourGraph G)| ≥ 4`. -/
@[expose]
def padFourGraph (G : Graph) : Graph :=
  let L := G.vertices.length
  ⟨(List.range (L + 4)).filterMap (padFourVertAt G),
   (List.range (L * L)).filterMap (padFourEdgeAt G)⟩

/-- Vertex-ID emission for the `2`-clique-sum gadget `G*` (`main.tex:555-560`): even IDs `2k`
for original vertices (`k < L`) and odd IDs `2 * idx + 1` for edge-subdivision vertices. -/
@[expose]
def twoCliqueSumVertAt (G : Graph) (k : ℕ) : Option ℕ :=
  let L := G.vertices.length
  if k < L then
    if graphIsFirstVert G k then some (2 * k) else none
  else
    let idx := k - L
    let u := idx / L
    let v := idx % L
    if graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v then
      some (2 * idx + 1)
    else none

/-- Edge emission for `G*`: clique edges `(2u, 2v)` for `k < L^2`, and attachment edges
`(2 * idx + 1, 2u)` and `(2 * idx + 1, 2v)` for `L^2 ≤ k < 3 * L^2`. -/
@[expose]
def twoCliqueSumEdgeAt (G : Graph) (k : ℕ) : Option (ℕ × ℕ) :=
  let L := G.vertices.length
  let L2 := L * L
  if k < L2 then
    let u := k / L
    let v := k % L
    if graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) then
      some (2 * u, 2 * v)
    else none
  else
    let eidx := k - L2
    let idx := eidx / 2
    let side := eidx % 2
    let u := idx / L
    let v := idx % L
    if graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v then
      some (2 * idx + 1, if side = 0 then 2 * u else 2 * v)
    else none

/-- Explicit LogSpace implementation of the Remark 1 gadget `G ↦ G*` (`main.tex:555-560`). -/
@[expose]
def twoCliqueSumGraphOf (G : Graph) : Graph :=
  let L := G.vertices.length
  ⟨(List.range (L + L * L)).filterMap (twoCliqueSumVertAt G),
   (List.range (L * L + 2 * (L * L))).filterMap (twoCliqueSumEdgeAt G)⟩

/-- Universally sound LogSpace reduction map for Remark 1: pad by 4 isolated vertices so
`|V| ≥ 4`, then apply `twoCliqueSumGraphOf`. -/
@[expose]
def paddedTwoCliqueSum (G : Graph) : Graph :=
  twoCliqueSumGraphOf (padFourGraph G)

/-- Formula for `padFourVertAt G k`. -/
theorem padFourVertAt_eq (G : Graph) (k : ℕ) :
    padFourVertAt G k =
      if k < 4 then some k else if graphIsFirstVert G (k - 4) then some k else none := by
  rfl

/-- Formula for `padFourEdgeAt G idx`. -/
theorem padFourEdgeAt_eq (G : Graph) (idx : ℕ) :
    padFourEdgeAt G idx =
      (let L := G.vertices.length; let i := idx / L; let j := idx % L
       if graphIsFirstVert G i && graphIsFirstVert G j && decide (i < j) && graphAdjIdx G i j then
         some (i + 4, j + 4)
       else none) := by
  rfl

/-- Formula for `twoCliqueSumVertAt G k`. -/
theorem twoCliqueSumVertAt_eq (G : Graph) (k : ℕ) :
    twoCliqueSumVertAt G k =
      (let L := G.vertices.length
       if k < L then if graphIsFirstVert G k then some (2 * k) else none
       else let idx := k - L; let u := idx / L; let v := idx % L
         if graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v then
           some (2 * idx + 1)
         else none) := by
  rfl

/-- Formula for `twoCliqueSumEdgeAt G k`. -/
theorem twoCliqueSumEdgeAt_eq (G : Graph) (k : ℕ) :
    twoCliqueSumEdgeAt G k =
      (let L := G.vertices.length; let L2 := L * L
       if k < L2 then
         let u := k / L; let v := k % L
         if graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) then
           some (2 * u, 2 * v)
         else none
       else
         let eidx := k - L2; let idx := eidx / 2; let side := eidx % 2
         let u := idx / L; let v := idx % L
         if graphIsFirstVert G u && graphIsFirstVert G v && decide (u < v) && graphAdjIdx G u v then
           some (2 * idx + 1, if side = 0 then 2 * u else 2 * v)
         else none) := by
  rfl

/-- Formula for `paddedTwoCliqueSum G`. -/
theorem paddedTwoCliqueSum_eq (G : Graph) :
    paddedTwoCliqueSum G = twoCliqueSumGraphOf (padFourGraph G) := by
  rfl

/-- `padFourGraph` is computable in deterministic logarithmic space. -/
theorem padFourGraph_computableInLogSpace :
    ComputableInLogSpace padFourGraph encGraph encGraph := by
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hk := natGraph_fst_inSpace
  have hL := natGraph_vertsLen_inSpace
  have hfirstOf : ∀ {f : ℕ × Graph → ℕ},
      ComputableInSpace f (encPair encNat encGraph) encNat S →
      ComputableInSpace (fun p => graphIsFirstVert p.2 (f p)) (encPair encNat encGraph) encBool S :=
    fun {_} hf => natGraph_bind1_inSpace graphIsFirstVert_inSpace hf
  have hadjOf : ∀ {f g : ℕ × Graph → ℕ},
      ComputableInSpace f (encPair encNat encGraph) encNat S →
      ComputableInSpace g (encPair encNat encGraph) encNat S →
      ComputableInSpace (fun p => graphAdjIdx p.2 (f p) (g p))
        (encPair encNat encGraph) encBool S :=
    fun {_ _} hf hg => natGraph_bind2_inSpace graphAdjIdx_inSpace hf hg
  have hvAt : ComputableInSpace (fun p : ℕ × Graph => padFourVertAt p.2 p.1)
      (encPair encNat encGraph) (encOption encNat) S := by
    refine (budget_ite (budget_natLt hk (budget_const 4)) (budget_optionSome hk)
      (budget_ite (hfirstOf (budget_natSub hk (budget_const 4))) (budget_optionSome hk)
        (budget_const none))).of_enc_eq fun p => ?_
    unfold padFourVertAt
    by_cases h : p.1 < 4 <;> simp [h]
  have hi := budget_natDiv hk hL
  have hj := budget_natMod hk hL
  have heAt : ComputableInSpace (fun p : ℕ × Graph => padFourEdgeAt p.2 p.1)
      (encPair encNat encGraph) (encOption (encPair encNat encNat)) S := by
    refine (budget_ite
      (budget_and (budget_and (budget_and (hfirstOf hi) (hfirstOf hj)) (budget_natLt hi hj))
        (hadjOf hi hj))
      (budget_optionSome
        (budget_prod (budget_natAdd hi (budget_const 4)) (budget_natAdd hj (budget_const 4))))
      (budget_const none)).of_enc_eq fun p => rfl
  exact graph_mk_computableInLogSpace
    (filterMap_option_logSpace (budget_natAdd graphVertsLen_inSpace (budget_const 4)) hvAt)
    (filterMap_option_logSpace (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace) heAt)

/-- `twoCliqueSumGraphOf` is computable in deterministic logarithmic space. -/
theorem twoCliqueSumGraphOf_computableInLogSpace :
    ComputableInLogSpace twoCliqueSumGraphOf encGraph encGraph := by
  let S : ℕ × Graph → ℕ := fun p => (encNat p.1).length + Nat.log2 (encGraph p.2).length
  have hk := natGraph_fst_inSpace
  have hL := natGraph_vertsLen_inSpace
  have hfirstOf : ∀ {f : ℕ × Graph → ℕ},
      ComputableInSpace f (encPair encNat encGraph) encNat S →
      ComputableInSpace (fun p => graphIsFirstVert p.2 (f p)) (encPair encNat encGraph) encBool S :=
    fun {_} hf => natGraph_bind1_inSpace graphIsFirstVert_inSpace hf
  have hadjOf : ∀ {f g : ℕ × Graph → ℕ},
      ComputableInSpace f (encPair encNat encGraph) encNat S →
      ComputableInSpace g (encPair encNat encGraph) encNat S →
      ComputableInSpace (fun p => graphAdjIdx p.2 (f p) (g p))
        (encPair encNat encGraph) encBool S :=
    fun {_ _} hf hg => natGraph_bind2_inSpace graphAdjIdx_inSpace hf hg
  have hidxV := budget_natSub hk hL
  have huV := budget_natDiv hidxV hL
  have hvV := budget_natMod hidxV hL
  have hvAt : ComputableInSpace (fun p : ℕ × Graph => twoCliqueSumVertAt p.2 p.1)
      (encPair encNat encGraph) (encOption encNat) S := by
    refine (budget_ite (budget_natLt hk hL)
      (budget_ite graphIsFirstVert_inSpace
        (budget_optionSome (budget_natMul (budget_const 2) hk))
        (budget_const none))
      (budget_ite
        (budget_and (budget_and (budget_and (hfirstOf huV) (hfirstOf hvV)) (budget_natLt huV hvV))
          (hadjOf huV hvV))
        (budget_optionSome (budget_natSucc (budget_natMul (budget_const 2) hidxV)))
        (budget_const none))).of_enc_eq fun p => ?_
    unfold twoCliqueSumVertAt
    by_cases h : p.1 < p.2.vertices.length <;> simp [h]
  have hL2 := budget_natMul hL hL
  have hu1 := budget_natDiv hk hL
  have hv1 := budget_natMod hk hL
  have heidx := budget_natSub hk hL2
  have hidxE := budget_natDiv heidx (budget_const 2)
  have hside := budget_natMod heidx (budget_const 2)
  have hu2 := budget_natDiv hidxE hL
  have hv2 := budget_natMod hidxE hL
  have heAt : ComputableInSpace (fun p : ℕ × Graph => twoCliqueSumEdgeAt p.2 p.1)
      (encPair encNat encGraph) (encOption (encPair encNat encNat)) S := by
    refine (budget_ite (budget_natLt hk hL2)
      (budget_ite (budget_and (budget_and (hfirstOf hu1) (hfirstOf hv1)) (budget_natLt hu1 hv1))
        (budget_optionSome
          (budget_prod (budget_natMul (budget_const 2) hu1) (budget_natMul (budget_const 2) hv1)))
        (budget_const none))
      (budget_ite
        (budget_and (budget_and (budget_and (hfirstOf hu2) (hfirstOf hv2)) (budget_natLt hu2 hv2))
          (hadjOf hu2 hv2))
        (budget_optionSome
          (budget_prod (budget_natSucc (budget_natMul (budget_const 2) hidxE))
            (budget_ite (budget_natEq hside (budget_const 0))
              (budget_natMul (budget_const 2) hu2) (budget_natMul (budget_const 2) hv2))))
        (budget_const none))).of_enc_eq fun p => ?_
    unfold twoCliqueSumEdgeAt
    dsimp only
    by_cases h : p.1 < p.2.vertices.length * p.2.vertices.length
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      set idx := (p.1 - p.2.vertices.length * p.2.vertices.length) / 2
      set side := (p.1 - p.2.vertices.length * p.2.vertices.length) % 2
      by_cases hs : side = 0 <;> simp [hs]
  have hmV := budget_natAdd graphVertsLen_inSpace
    (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace)
  have hmE := budget_natAdd (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace)
    (budget_natMul (budget_const 2) (budget_natMul graphVertsLen_inSpace graphVertsLen_inSpace))
  exact graph_mk_computableInLogSpace
    (filterMap_option_logSpace hmV hvAt) (filterMap_option_logSpace hmE heAt)

/-- `paddedTwoCliqueSum` is computable in deterministic logarithmic space. -/
theorem paddedTwoCliqueSum_computableInLogSpace :
    ComputableInLogSpace paddedTwoCliqueSum encGraph encGraph :=
  twoCliqueSumGraphOf_computableInLogSpace.comp' padFourGraph_computableInLogSpace

end Papers.arxiv_2408_10338
