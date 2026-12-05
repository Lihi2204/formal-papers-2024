/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meike Weiß, Alice C. Niemeyer, "Strong
   Embeddings of 3-Connected Cubic Planar Graphs on Surfaces of non-negative Euler
   Characteristic", arXiv:2407.17972, https://arxiv.org/abs/2407.17972, DOI:
   https://doi.org/10.46298/dmtcs.16872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17972.StrongKleinA3A6

import Mathlib.Tactic.FinCases

/-!
# Strong Re-Embeddings on the Klein Bottle ($A_5$ and Complete Characterization)

Completes Section 3.4 of Weiß–Niemeyer (`arXiv:2407.17972`) under standard Lean axioms:

1. **Lemma `lemma:Bstrong` ($A_5$ case and combined disjunction)**: establishes
   `IsStrongSphericalTarget kleinA5` using automorphism normalization at the cut-vertex `3`
   (`Sym({0,1,2}) × Sym({4,5,6})`) together with `strongTarget_of_checkCfg`, yielding
   `isStrong_reembed_of_kleinA5` and `isStrong_reembed_of_kleinA3_or_A5_or_A6`.
2. **Complete Klein-bottle strongness characterization
   (`reembed_isOnKleinBottle_and_isStrong_iff_isStrongKleinBottle`)**: `EmbeddingScheme.reembed M T`
   is a strong embedding on the Klein bottle if and only if `twistedSubgraph hM h3 T` satisfies
   `Subgraph.IsStrongKleinBottle`.

## Main declarations

* `Papers.«arxiv-2407.17972».isStrongSphericalTarget_kleinA5`,
  `Papers.«arxiv-2407.17972».isStrong_reembed_of_kleinA5`: Lemma `lemma:Bstrong` ($A_5$ case).
* `Papers.«arxiv-2407.17972».isStrong_reembed_of_kleinA3_or_A5_or_A6`: Lemma `lemma:Bstrong`
  (`\label{lemma:Bstrong}`, lines 480–535).
* `Papers.«arxiv-2407.17972».reembed_isOnKleinBottle_and_isStrong_iff_isStrongKleinBottle`:
  Section 3.4 complete Klein-bottle strongness equivalence.

## Source map

* Lemma `lemma:Bstrong`, `Strong_Graph_Embeddings.tex`
  (`\label{lemma:Bstrong}`, lines 480–535).
* Theorem `theorem:main` (item 3, re-embedding level),
  `Strong_Graph_Embeddings.tex` (`\label{theorem:main}`,
  lines 375–385).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_17972

open SimpleGraph Equiv Equiv.Perm TauCeti

private inductive C2 where | d0 | d1
  deriving DecidableEq

private inductive C6 where | d0 | d1 | d2 | d3 | d4 | d5
  deriving DecidableEq

/-! ### 5. $A_5$ Strongness -/

private inductive D24 where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9 | d10 | d11 | d12 | d13 | d14 | d15 | d16
  | d17 | d18 | d19 | d20 | d21 | d22 | d23
  deriving DecidableEq
private def rkD24 : D24 → ℕ
  | .d0 => 0 | .d1 => 1 | .d2 => 2 | .d3 => 3 | .d4 => 4 | .d5 => 5 | .d6 => 6 | .d7 => 7
  | .d8 => 8 | .d9 => 9 | .d10 => 10 | .d11 => 11 | .d12 => 12 | .d13 => 13 | .d14 => 14
  | .d15 => 15 | .d16 => 16 | .d17 => 17 | .d18 => 18 | .d19 => 19 | .d20 => 20 | .d21 => 21
  | .d22 => 22 | .d23 => 23
private def fstA5 : D24 → Fin 7
  | .d0 => 0 | .d1 => 0 | .d2 => 0 | .d3 => 1 | .d4 => 1 | .d5 => 1 | .d6 => 2 | .d7 => 2
  | .d8 => 2 | .d9 => 3 | .d10 => 3 | .d11 => 3 | .d12 => 3 | .d13 => 3 | .d14 => 3 | .d15 => 4
  | .d16 => 4 | .d17 => 4 | .d18 => 5 | .d19 => 5 | .d20 => 5 | .d21 => 6 | .d22 => 6 | .d23 => 6
private def sndA5 : D24 → Fin 7
  | .d0 => 1 | .d1 => 2 | .d2 => 3 | .d3 => 0 | .d4 => 2 | .d5 => 3 | .d6 => 0 | .d7 => 1
  | .d8 => 3 | .d9 => 0 | .d10 => 1 | .d11 => 2 | .d12 => 4 | .d13 => 5 | .d14 => 6 | .d15 => 3
  | .d16 => 5 | .d17 => 6 | .d18 => 3 | .d19 => 4 | .d20 => 6 | .d21 => 3 | .d22 => 4 | .d23 => 5
private def symA5 : D24 → D24
  | .d0 => .d3 | .d1 => .d6 | .d2 => .d9 | .d3 => .d0 | .d4 => .d7 | .d5 => .d10 | .d6 => .d1
  | .d7 => .d4 | .d8 => .d11 | .d9 => .d2 | .d10 => .d5 | .d11 => .d8 | .d12 => .d15
  | .d13 => .d18 | .d14 => .d21 | .d15 => .d12 | .d16 => .d19 | .d17 => .d22 | .d18 => .d13
  | .d19 => .d16 | .d20 => .d23 | .d21 => .d14 | .d22 => .d17 | .d23 => .d20
private def prodToD24 : Fin 7 → Fin 7 → D24
  | 0, 1 => .d0 | 0, 2 => .d1 | 0, 3 => .d2 | 1, 0 => .d3 | 1, 2 => .d4 | 1, 3 => .d5
  | 2, 0 => .d6 | 2, 1 => .d7 | 2, 3 => .d8 | 3, 0 => .d9 | 3, 1 => .d10 | 3, 2 => .d11
  | 3, 4 => .d12 | 3, 5 => .d13 | 3, 6 => .d14 | 4, 3 => .d15 | 4, 5 => .d16 | 4, 6 => .d17
  | 5, 3 => .d18 | 5, 4 => .d19 | 5, 6 => .d20 | 6, 3 => .d21 | 6, 4 => .d22 | 6, 5 => .d23
  | _, _ => .d0
private def allD24 : List D24 :=
  [
  .d0, .d1, .d2, .d3, .d4, .d5, .d6, .d7, .d8, .d9, .d10, .d11, .d12, .d13, .d14, .d15, .d16,
  .d17, .d18, .d19, .d20, .d21, .d22, .d23]
private def rotA5_v0 : C2 → D24 → D24
  | .d0, .d0 => .d1 | .d0, .d1 => .d2 | .d0, .d2 => .d0 | .d1, .d0 => .d2 | .d1, .d2 => .d1
  | .d1, .d1 => .d0 | _, d => d
private def invA5_v0 : C2 → D24 → D24
  | .d0, .d0 => .d2 | .d0, .d1 => .d0 | .d0, .d2 => .d1 | .d1, .d0 => .d1 | .d1, .d2 => .d0
  | .d1, .d1 => .d2 | _, d => d
private def rotA5_v1 : C2 → D24 → D24
  | .d0, .d3 => .d4 | .d0, .d4 => .d5 | .d0, .d5 => .d3 | .d1, .d3 => .d5 | .d1, .d5 => .d4
  | .d1, .d4 => .d3 | _, d => d
private def invA5_v1 : C2 → D24 → D24
  | .d0, .d3 => .d5 | .d0, .d4 => .d3 | .d0, .d5 => .d4 | .d1, .d3 => .d4 | .d1, .d5 => .d3
  | .d1, .d4 => .d5 | _, d => d
private def rotA5_v2 : C2 → D24 → D24
  | .d0, .d6 => .d7 | .d0, .d7 => .d8 | .d0, .d8 => .d6 | .d1, .d6 => .d8 | .d1, .d8 => .d7
  | .d1, .d7 => .d6 | _, d => d
private def invA5_v2 : C2 → D24 → D24
  | .d0, .d6 => .d8 | .d0, .d7 => .d6 | .d0, .d8 => .d7 | .d1, .d6 => .d7 | .d1, .d8 => .d6
  | .d1, .d7 => .d8 | _, d => d
private def rotA5_v4 : C2 → D24 → D24
  | .d0, .d15 => .d16 | .d0, .d16 => .d17 | .d0, .d17 => .d15 | .d1, .d15 => .d17
  | .d1, .d17 => .d16 | .d1, .d16 => .d15 | _, d => d
private def invA5_v4 : C2 → D24 → D24
  | .d0, .d15 => .d17 | .d0, .d16 => .d15 | .d0, .d17 => .d16 | .d1, .d15 => .d16
  | .d1, .d17 => .d15 | .d1, .d16 => .d17 | _, d => d
private def rotA5_v5 : C2 → D24 → D24
  | .d0, .d18 => .d19 | .d0, .d19 => .d20 | .d0, .d20 => .d18 | .d1, .d18 => .d20
  | .d1, .d20 => .d19 | .d1, .d19 => .d18 | _, d => d
private def invA5_v5 : C2 → D24 → D24
  | .d0, .d18 => .d20 | .d0, .d19 => .d18 | .d0, .d20 => .d19 | .d1, .d18 => .d19
  | .d1, .d20 => .d18 | .d1, .d19 => .d20 | _, d => d
private def rotA5_v6 : C2 → D24 → D24
  | .d0, .d21 => .d22 | .d0, .d22 => .d23 | .d0, .d23 => .d21 | .d1, .d21 => .d23
  | .d1, .d23 => .d22 | .d1, .d22 => .d21 | _, d => d
private def invA5_v6 : C2 → D24 → D24
  | .d0, .d21 => .d23 | .d0, .d22 => .d21 | .d0, .d23 => .d22 | .d1, .d21 => .d22
  | .d1, .d23 => .d21 | .d1, .d22 => .d23 | _, d => d
private def rotA5_v3 : C6 → D24 → D24
  | .d0, .d11 => .d12 | .d0, .d12 => .d9 | .d0, .d9 => .d10 | .d0, .d10 => .d13
  | .d0, .d13 => .d14 | .d0, .d14 => .d11 | .d1, .d11 => .d12 | .d1, .d12 => .d9
  | .d1, .d9 => .d13 | .d1, .d13 => .d10 | .d1, .d10 => .d14 | .d1, .d14 => .d11
  | .d2, .d11 => .d12 | .d2, .d12 => .d9 | .d2, .d9 => .d13 | .d2, .d13 => .d14
  | .d2, .d14 => .d10 | .d2, .d10 => .d11 | .d3, .d11 => .d12 | .d3, .d12 => .d13
  | .d3, .d13 => .d9 | .d3, .d9 => .d10 | .d3, .d10 => .d14 | .d3, .d14 => .d11
  | .d4, .d11 => .d12 | .d4, .d12 => .d13 | .d4, .d13 => .d9 | .d4, .d9 => .d14
  | .d4, .d14 => .d10 | .d4, .d10 => .d11 | .d5, .d11 => .d12 | .d5, .d12 => .d13
  | .d5, .d13 => .d14 | .d5, .d14 => .d9 | .d5, .d9 => .d10 | .d5, .d10 => .d11 | _, d => d
private def invA5_v3 : C6 → D24 → D24
  | .d0, .d11 => .d14 | .d0, .d12 => .d11 | .d0, .d9 => .d12 | .d0, .d10 => .d9
  | .d0, .d13 => .d10 | .d0, .d14 => .d13 | .d1, .d11 => .d14 | .d1, .d12 => .d11
  | .d1, .d9 => .d12 | .d1, .d13 => .d9 | .d1, .d10 => .d13 | .d1, .d14 => .d10
  | .d2, .d11 => .d10 | .d2, .d12 => .d11 | .d2, .d9 => .d12 | .d2, .d13 => .d9
  | .d2, .d14 => .d13 | .d2, .d10 => .d14 | .d3, .d11 => .d14 | .d3, .d12 => .d11
  | .d3, .d13 => .d12 | .d3, .d9 => .d13 | .d3, .d10 => .d9 | .d3, .d14 => .d10
  | .d4, .d11 => .d10 | .d4, .d12 => .d11 | .d4, .d13 => .d12 | .d4, .d9 => .d13
  | .d4, .d14 => .d9 | .d4, .d10 => .d14 | .d5, .d11 => .d10 | .d5, .d12 => .d11
  | .d5, .d13 => .d12 | .d5, .d14 => .d13 | .d5, .d9 => .d14 | .d5, .d10 => .d9 | _, d => d

private def adjBA5 (u v : Fin 7) : Bool := decide (kleinA5.Adj u v)

private def rotA5 (x0 x1 x2 x4 x5 x6 : C2) (x3 : C6) (d : D24) : D24 :=
  match fstA5 d with
  | 0 => rotA5_v0 x0 d | 1 => rotA5_v1 x1 d | 2 => rotA5_v2 x2 d
  | 3 => rotA5_v3 x3 d
  | 4 => rotA5_v4 x4 d | 5 => rotA5_v5 x5 d | 6 => rotA5_v6 x6 d

private def invA5 (x0 x1 x2 x4 x5 x6 : C2) (x3 : C6) (d : D24) : D24 :=
  match fstA5 d with
  | 0 => invA5_v0 x0 d | 1 => invA5_v1 x1 d | 2 => invA5_v2 x2 d
  | 3 => invA5_v3 x3 d
  | 4 => invA5_v4 x4 d | 5 => invA5_v5 x5 d | 6 => invA5_v6 x6 d

private def batchA5 (x0 : C2) (x3 : C6) : Bool :=
  [C2.d0, C2.d1].all fun x1 ↦ [C2.d0, C2.d1].all fun x2 ↦
    [C2.d0, C2.d1].all fun x4 ↦ [C2.d0, C2.d1].all fun x5 ↦ [C2.d0, C2.d1].all fun x6 ↦
      checkCfg rkD24 allD24 24 fstA5 sndA5 symA5 adjBA5 7
        (rotA5 x0 x1 x2 x4 x5 x6 x3) (invA5 x0 x1 x2 x4 x5 x6 x3)
private lemma batchA5_0_0 : batchA5 .d0 .d0 = true := rfl
private lemma batchA5_0_1 : batchA5 .d0 .d1 = true := rfl
private lemma batchA5_0_2 : batchA5 .d0 .d2 = true := rfl
private lemma batchA5_0_3 : batchA5 .d0 .d3 = true := rfl
private lemma batchA5_0_4 : batchA5 .d0 .d4 = true := rfl
private lemma batchA5_0_5 : batchA5 .d0 .d5 = true := rfl
private lemma batchA5_1_0 : batchA5 .d1 .d0 = true := rfl
private lemma batchA5_1_1 : batchA5 .d1 .d1 = true := rfl
private lemma batchA5_1_2 : batchA5 .d1 .d2 = true := rfl
private lemma batchA5_1_3 : batchA5 .d1 .d3 = true := rfl
private lemma batchA5_1_4 : batchA5 .d1 .d4 = true := rfl
private lemma batchA5_1_5 : batchA5 .d1 .d5 = true := rfl

private lemma checkCfg_a5_all (x0 x1 x2 x4 x5 x6 : C2) (x3 : C6) :
    checkCfg rkD24 allD24 24 fstA5 sndA5 symA5 adjBA5 7
      (rotA5 x0 x1 x2 x4 x5 x6 x3) (invA5 x0 x1 x2 x4 x5 x6 x3) = true := by
  have hb : batchA5 x0 x3 = true := by
    cases x0 <;> cases x3
    · exact batchA5_0_0
    · exact batchA5_0_1
    · exact batchA5_0_2
    · exact batchA5_0_3
    · exact batchA5_0_4
    · exact batchA5_0_5
    · exact batchA5_1_0
    · exact batchA5_1_1
    · exact batchA5_1_2
    · exact batchA5_1_3
    · exact batchA5_1_4
    · exact batchA5_1_5
  dsimp only [batchA5] at hb
  rw [List.all_eq_true] at hb
  have h1 := hb x1 (by cases x1 <;> simp); rw [List.all_eq_true] at h1
  have h2 := h1 x2 (by cases x2 <;> simp); rw [List.all_eq_true] at h2
  have h4 := h2 x4 (by cases x4 <;> simp); rw [List.all_eq_true] at h4
  have h5 := h4 x5 (by cases x5 <;> simp); rw [List.all_eq_true] at h5
  exact h5 x6 (by cases x6 <;> simp)

private lemma d24_adj (x : D24) : kleinA5.Adj (fstA5 x) (sndA5 x) := by
  cases x <;> decide

private lemma d24_prod_inv : ∀ u v : Fin 7, kleinA5.Adj u v →
    fstA5 (prodToD24 u v) = u ∧ sndA5 (prodToD24 u v) = v := by
  decide

private lemma prodToD24_inv (x : D24) : prodToD24 (fstA5 x) (sndA5 x) = x := by
  cases x <;> rfl

private def dartEquivA5 : kleinA5.Dart ≃ D24 where
  toFun d := prodToD24 d.fst d.snd
  invFun x := ⟨(fstA5 x, sndA5 x), d24_adj x⟩
  left_inv d := Dart.ext _ _ (Prod.ext (d24_prod_inv d.fst d.snd d.adj).1
    (d24_prod_inv d.fst d.snd d.adj).2)
  right_inv := prodToD24_inv

private lemma rkD24_inj (x y : D24) (h : rkD24 x = rkD24 y) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

private lemma allD24_nodup : allD24.Nodup := by decide

private lemma allD24_mem (x : D24) : x ∈ allD24 := by cases x <;> simp [allD24]

private lemma invA5_left (x0 x1 x2 x4 x5 x6 : C2) (x3 : C6) (d : D24) :
    invA5 x0 x1 x2 x4 x5 x6 x3 (rotA5 x0 x1 x2 x4 x5 x6 x3 d) = d := by
  cases d <;> [cases x0; cases x0; cases x0; cases x1; cases x1; cases x1;
    cases x2; cases x2; cases x2;
    cases x3; cases x3; cases x3; cases x3; cases x3; cases x3;
    cases x4; cases x4; cases x4; cases x5; cases x5; cases x5;
    cases x6; cases x6; cases x6] <;> rfl

/-- Transport of all-twisted edge-simplicity and the ABC condition along an isomorphism
`α : K ≃g K`. -/
private lemma strongAt_of_mapIso {W : Type*} {K : SimpleGraph W} (α : K ≃g K)
    (ρ : RotationMap K)
    (hstrong' : ∀ r : K.Dart × Bool,
      (EmbeddingScheme.reembed (ρ.mapIso α) Set.univ).IsEdgeSimpleFace r ∧
      ∀ i₁ i₂ : Fin ((EmbeddingScheme.reembed (ρ.mapIso α) Set.univ).faceWalkLen r), i₁ ≠ i₂ →
        let r₁ := (EmbeddingScheme.reembed (ρ.mapIso α) Set.univ).faceWalkState r i₁.1
        let r₂ := (EmbeddingScheme.reembed (ρ.mapIso α) Set.univ).faceWalkState r i₂.1
        (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
        (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
        modelCornerFace (ρ.mapIso α) r₁ ≠ modelCornerFace (ρ.mapIso α) r₂) :
    ∀ r : K.Dart × Bool,
      (EmbeddingScheme.reembed ρ Set.univ).IsEdgeSimpleFace r ∧
      ∀ i₁ i₂ : Fin ((EmbeddingScheme.reembed ρ Set.univ).faceWalkLen r), i₁ ≠ i₂ →
        let r₁ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₁.1
        let r₂ := (EmbeddingScheme.reembed ρ Set.univ).faceWalkState r i₂.1
        (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
        (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
        modelCornerFace ρ r₁ ≠ modelCornerFace ρ r₂ := by
  let E₀ := EmbeddingScheme.reembed ρ Set.univ
  let ρ' := ρ.mapIso α
  let E' := EmbeddingScheme.reembed ρ' Set.univ
  let ed := RotationMap.isoDartEquiv α
  let es : K.Dart × Bool ≃ K.Dart × Bool :=
    { toFun := fun q ↦ (ed q.1, q.2)
      invFun := fun q ↦ (ed.symm q.1, q.2)
      left_inv := fun ⟨d, b⟩ ↦ Prod.ext (ed.symm_apply_apply d) rfl
      right_inv := fun ⟨d, b⟩ ↦ Prod.ext (ed.apply_symm_apply d) rfl }
  have hed_symm : ∀ d : K.Dart, ed d.symm = (ed d).symm := fun _ ↦ Dart.ext _ _ rfl
  have hstep : ∀ q, es (E₀.faceStep q) = E'.faceStep (es q) := by
    rintro ⟨d, _ | _⟩
    · change (ed ((E₀.faceStep (d, false)).1), (E₀.faceStep (d, false)).2) =
        E'.faceStep (ed d, false)
      rw [E₀.faceStep_apply d false, E'.faceStep_apply (ed d) false,
        EmbeddingScheme.reembed_rotMap, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_false, EmbeddingScheme.signedRot_false, ← hed_symm d,
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _),
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ' Set.univ _).mpr (Set.mem_univ _)]
      exact Prod.ext (mapIso_rot_inv_apply α ρ d.symm).symm rfl
    · change (ed ((E₀.faceStep (d, true)).1), (E₀.faceStep (d, true)).2) =
        E'.faceStep (ed d, true)
      have hrot : ρ'.rot (ed d).symm = ed (ρ.rot d.symm) := by
        rw [← hed_symm d]
        change ed (ρ.rot (ed.symm (ed d.symm))) = _
        rw [ed.symm_apply_apply]
      rw [E₀.faceStep_apply d true, E'.faceStep_apply (ed d) true,
        EmbeddingScheme.reembed_rotMap, EmbeddingScheme.reembed_rotMap,
        EmbeddingScheme.signedRot_true, EmbeddingScheme.signedRot_true, hrot,
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ Set.univ _).mpr (Set.mem_univ _),
        (EmbeddingScheme.reembed_sig_eq_false_iff ρ' Set.univ _).mpr (Set.mem_univ _)]
  have hiter : ∀ (k : ℕ) (q), es ((E₀.faceStep^[k]) q) = (E'.faceStep^[k]) (es q) := fun k q ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
  have hstate : ∀ (q) (k : ℕ), es (E₀.faceWalkState q k) = E'.faceWalkState (es q) k :=
    fun q k ↦ by
      change es ((E₀.faceStep ^ k) q) = (E'.faceStep ^ k) (es q)
      rw [Perm.coe_pow, Perm.coe_pow, hiter]
  have hlen : ∀ q, E₀.faceWalkLen q = E'.faceWalkLen (es q) := fun q ↦ by
    change Function.minimalPeriod E₀.faceStep q = Function.minimalPeriod E'.faceStep (es q)
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← hiter n q, es.injective.eq_iff]
  intro r
  refine ⟨?_, fun i₁ i₂ hne ↦ ?_⟩
  · rw [EmbeddingScheme.isEdgeSimpleFace_def]
    intro i₁ i₂ hed; dsimp only at hed
    have hspec := (hstrong' (es r)).1
    rw [EmbeddingScheme.isEdgeSimpleFace_def] at hspec
    have hedge' : E'.faceWalkEdge (es r) i₁.1 = E'.faceWalkEdge (es r) i₂.1 := by
      have hs1 : (E'.faceWalkState (es r) i₁.1).1 = ed (E₀.faceWalkState r i₁.1).1 :=
        (congrArg Prod.fst (hstate r i₁.1)).symm
      have hs2 : (E'.faceWalkState (es r) i₂.1).1 = ed (E₀.faceWalkState r i₂.1).1 :=
        (congrArg Prod.fst (hstate r i₂.1)).symm
      change ((E'.faceWalkState (es r) i₁.1).1).edge = ((E'.faceWalkState (es r) i₂.1).1).edge
      rw [hs1, hs2]
      change Sym2.map α (E₀.faceWalkEdge r i₁.1) = Sym2.map α (E₀.faceWalkEdge r i₂.1)
      rw [hed]
    exact Fin.cast_injective (hlen r) (hspec hedge')
  · have hne' : i₁.cast (hlen r) ≠ i₂.cast (hlen r) :=
      fun h ↦ hne (Fin.cast_injective (hlen r) h)
    have hor := (hstrong' (es r)).2 (i₁.cast (hlen r)) (i₂.cast (hlen r)) hne'
    dsimp only [Fin.val_cast] at hor
    change (let r₁ := E'.faceWalkState (es r) i₁.1
      let r₂ := E'.faceWalkState (es r) i₂.1
      (r₁.1.snd ≠ r₂.1.snd ∧ K.Adj r₁.1.snd r₂.1.snd) ∨
      (r₁.1.snd = r₂.1.snd ∧ r₁.2 = r₂.2 ∧ r₁.1 ≠ r₂.1) ∨
      modelCornerFace ρ' r₁ ≠ modelCornerFace ρ' r₂) at hor
    rw [← hstate r i₁.1, ← hstate r i₂.1] at hor
    set q₁ := E₀.faceWalkState r i₁.1
    set q₂ := E₀.faceWalkState r i₂.1
    rcases hor with ⟨hv_ne, hv_adj⟩ | ⟨hv_eq, hs_eq, hd_ne⟩ | hcf_ne
    · exact Or.inl ⟨fun h ↦ hv_ne (congrArg α h), α.map_rel_iff.mp hv_adj⟩
    · exact Or.inr (Or.inl ⟨α.injective hv_eq, hs_eq, fun hd ↦ hd_ne (congrArg ed hd)⟩)
    · refine Or.inr (Or.inr fun hcf ↦ hcf_ne ?_)
      rcases q₁ with ⟨d₁, _ | _⟩ <;> rcases q₂ with ⟨d₂, _ | _⟩
      · change ρ'.faceOf (ed d₁).symm = ρ'.faceOf (ed d₂).symm
        rw [← hed_symm d₁, ← hed_symm d₂]
        exact (mapIso_faceOf_eq_iff α ρ d₁.symm d₂.symm).mpr hcf
      · change ρ'.faceOf (ed d₁).symm = ρ'.faceOf (ed d₂)
        rw [← hed_symm d₁]
        exact (mapIso_faceOf_eq_iff α ρ d₁.symm d₂).mpr hcf
      · change ρ'.faceOf (ed d₁) = ρ'.faceOf (ed d₂).symm
        rw [← hed_symm d₂]
        exact (mapIso_faceOf_eq_iff α ρ d₁ d₂.symm).mpr hcf
      · exact (mapIso_faceOf_eq_iff α ρ d₁ d₂).mpr hcf

private def kleinA5_aut_of_permLR (φ : Perm (Fin 7)) (h3 : φ 3 = 3)
    (hL : ∀ u : Fin 7, u.1 ≤ 3 ↔ (φ u).1 ≤ 3) : kleinA5 ≃g kleinA5 where
  toEquiv := φ
  map_rel_iff' {u v} := by
    have hge : ∀ w : Fin 7, 3 ≤ (φ w).1 ↔ 3 ≤ w.1 := fun w ↦ by
      by_cases hw3 : w = 3
      · subst hw3; rw [h3]
      · have hne' : φ w ≠ 3 := fun h ↦ hw3 (φ.injective (h.trans h3.symm))
        have hw_val : w.1 ≠ 3 := Fin.val_ne_of_ne hw3
        have hφ_val : (φ w).1 ≠ 3 := Fin.val_ne_of_ne hne'
        have hiff := hL w
        omega
    change (φ u ≠ φ v ∧ (((φ u).1 ≤ 3 ∧ (φ v).1 ≤ 3) ∨ (3 ≤ (φ u).1 ∧ 3 ≤ (φ v).1))) ↔
      (u ≠ v ∧ ((u.1 ≤ 3 ∧ v.1 ≤ 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1)))
    rw [φ.injective.ne_iff, ← hL u, ← hL v, hge u, hge v]


private lemma mkPermLR {l0 l1 l2 r0 r1 r2 : Fin 7}
    (hnd : [l2, r0, l0, l1, r1, r2].Nodup)
    (hnot3 : ∀ w ∈ [l2, r0, l0, l1, r1, r2], w ≠ (3 : Fin 7))
    (hl0 : l0.1 < 3) (hl1 : l1.1 < 3) (hl2 : l2.1 < 3)
    (hr0 : ¬ r0.1 < 3) (hr1 : ¬ r1.1 < 3) (hr2 : ¬ r2.1 < 3) :
    ∃ φ : Fin 7 → Fin 7,
      Function.Injective φ ∧ φ 3 = 3 ∧ (∀ u : Fin 7, u.1 ≤ 3 ↔ (φ u).1 ≤ 3) ∧
      φ l0 = 0 ∧ φ l1 = 1 ∧ φ l2 = 2 ∧ φ r0 = 4 ∧ φ r1 = 5 ∧ φ r2 = 6 := by
  let g : Fin 7 → Fin 7
    | 0 => l0 | 1 => l1 | 2 => l2 | 3 => 3 | 4 => r0 | 5 => r1 | 6 => r2
  have hg_inj : Function.Injective g := by
    have hnd7 : [l0, l1, l2, (3 : Fin 7), r0, r1, r2].Nodup := by
      have hp : [l0, l1, l2, (3 : Fin 7), r0, r1, r2].Perm
          ((3 : Fin 7) :: [l2, r0, l0, l1, r1, r2]) :=
        (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans <|
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans <|
        (List.Perm.swap _ _ _).trans <|
        List.Perm.cons _ <|
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans <|
        (List.Perm.swap _ _ _).trans <|
        (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))).trans <|
        List.Perm.cons _ (List.Perm.swap _ _ _)
      exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm ↦ hnot3 3 hm rfl, hnd⟩)
    have hget : ∀ i : Fin 7, [l0, l1, l2, (3 : Fin 7), r0, r1, r2][i.1] = g i := by
      intro i; fin_cases i <;> rfl
    intro i j hij
    have hidx := (List.nodup_iff_injective_getElem.mp hnd7)
      (a₁ := ⟨i.1, by simp⟩) (a₂ := ⟨j.1, by simp⟩) ((hget i).trans (hij.trans (hget j).symm))
    exact Fin.ext (congrArg Fin.val hidx)
  let e : Fin 7 ≃ Fin 7 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have he_symm : ∀ i : Fin 7, e.symm (g i) = i := e.left_inv
  refine ⟨e.symm, e.symm.injective, he_symm 3, fun u ↦ ?_,
    he_symm 0, he_symm 1, he_symm 2, he_symm 4, he_symm 5, he_symm 6⟩
  obtain ⟨i, rfl⟩ := e.surjective u
  rw [e.symm_apply_apply]
  change (g i).1 ≤ 3 ↔ i.1 ≤ 3
  have hr0' : 3 < r0.1 := by have := hnot3 r0 (by simp); have := Fin.val_ne_of_ne this; omega
  have hr1' : 3 < r1.1 := by have := hnot3 r1 (by simp); have := Fin.val_ne_of_ne this; omega
  have hr2' : 3 < r2.1 := by have := hnot3 r2 (by simp); have := Fin.val_ne_of_ne this; omega
  fin_cases i <;> dsimp only [g] <;> omega

/-- Given a 6-element Nodup permutation `[w0, w1, w2, w3, w4, w5]` of `[0, 1, 2, 4, 5, 6]` in
`Fin 7` with `w0 < 3` and `3 < w1`, there is a `Perm (Fin 7)` fixing `3` and preserving `≤ 3`
that maps `[w0, w1, w2, w3, w4, w5]` to one of the 6 canonical shuffles starting `[2, 4, ...]`. -/
private lemma exists_permLR_to_shuffle (w0 w1 w2 w3 w4 w5 : Fin 7)
    (hnd : [w0, w1, w2, w3, w4, w5].Nodup)
    (hnot3 : ∀ w ∈ [w0, w1, w2, w3, w4, w5], w ≠ (3 : Fin 7))
    (hw0 : w0.1 < 3) (hw1 : 3 < w1.1) :
    ∃ (φ : Fin 7 → Fin 7) (c3 : C6),
      Function.Injective φ ∧ φ 3 = 3 ∧ (∀ u : Fin 7, u.1 ≤ 3 ↔ (φ u).1 ≤ 3) ∧
      [φ w0, φ w1, φ w2, φ w3, φ w4, φ w5] =
        match c3 with
        | .d0 => [2, 4, 0, 1, 5, 6]
        | .d1 => [2, 4, 0, 5, 1, 6]
        | .d2 => [2, 4, 0, 5, 6, 1]
        | .d3 => [2, 4, 5, 0, 1, 6]
        | .d4 => [2, 4, 5, 0, 6, 1]
        | .d5 => [2, 4, 5, 6, 0, 1] := by
  -- Split `[w2, w3, w4, w5]` by `< 3` vs `> 3`: exactly 2 are `< 3` and 2 are `> 3`!
  have hcountL :
      ([w0, w1, w2, w3, w4, w5].filter (fun x : Fin 7 ↦ decide (x.1 < 3))).length = 3 := by
    have hmem6 : ∀ z : Fin 7, z ≠ 3 → z ∈ ([0, 1, 2, 4, 5, 6] : List (Fin 7)) := by decide
    have hmemF : ∀ z : Fin 7, z ≠ 3 → z ∈ ({0, 1, 2, 4, 5, 6} : Finset (Fin 7)) := by decide
    have hperm : [w0, w1, w2, w3, w4, w5].Perm [0, 1, 2, 4, 5, 6] := by
      rw [List.perm_ext_iff_of_nodup hnd (by decide)]
      intro x
      constructor
      · intro hx; exact hmem6 x (hnot3 x hx)
      · intro hx
        by_contra hnot
        have hlen_le : ([x, w0, w1, w2, w3, w4, w5].toFinset).card ≤ 6 := by
          have hsub :
              [x, w0, w1, w2, w3, w4, w5].toFinset ⊆ ({0, 1, 2, 4, 5, 6} : Finset (Fin 7)) := by
            intro z hz; rw [List.mem_toFinset, List.mem_cons] at hz
            rcases hz with rfl | hz
            · simpa using hx
            · exact hmemF z (hnot3 z hz)
          exact (Finset.card_le_card hsub).trans (by decide)
        rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnot, hnd⟩)] at hlen_le
        simp at hlen_le
    rw [hperm.filter _ |>.length_eq]; decide
  have hw0_t : decide (w0.1 < 3) = true := decide_eq_true hw0
  have hw1_f : decide (w1.1 < 3) = false := decide_eq_false (by omega)
  simp only [List.filter_cons, hw0_t, hw1_f, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    at hcountL
  -- Case split on the 4 Booleans `b2, b3, b4, b5`: exactly 6 of the 16 have sum 2!
  by_cases b2 : w2.1 < 3 <;> by_cases b3 : w3.1 < 3 <;>
    by_cases b4 : w4.1 < 3 <;> by_cases b5 : w5.1 < 3 <;>
    simp only [decide_eq_true_iff, b2, b3, b4, b5, ↓reduceIte, List.filter_nil,
      List.length_cons, List.length_nil] at hcountL
  all_goals try omega
  -- Remaining 6 goals correspond to `.d0` .. `.d5`!
  -- Helper: define `φ` sending `(l0, l1, w0) ↦ (0, 1, 2)`, `3 ↦ 3`, `(w1, r1, r2) ↦ (4, 5, 6)`!
  · have hp : [w0, w1, w2, w3, w4, w5].Perm [w0, w1, w2, w3, w4, w5] := List.Perm.refl _
    obtain ⟨φ, hφ_inj, hφ3, hφL, h0, h1, h2, h4, h5, h6⟩ :=
      mkPermLR (hp.nodup_iff.mp hnd) (fun z hz ↦ hnot3 z (hp.symm.subset hz))
        b2 b3 hw0 (by omega) b4 b5
    exact ⟨φ, .d0, hφ_inj, hφ3, hφL, by simp [h0, h1, h2, h4, h5, h6]⟩
  · have hp : [w0, w1, w2, w3, w4, w5].Perm [w0, w1, w2, w4, w3, w5] := by
      rw [List.perm_ext_iff_of_nodup hnd]
      · intro z; simp; tauto
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        tauto
    obtain ⟨φ, hφ_inj, hφ3, hφL, h0, h1, h2, h4, h5, h6⟩ :=
      mkPermLR (hp.nodup_iff.mp hnd) (fun z hz ↦ hnot3 z (hp.symm.subset hz))
        b2 b4 hw0 (by omega) b3 b5
    exact ⟨φ, .d1, hφ_inj, hφ3, hφL, by simp [h0, h1, h2, h4, h5, h6]⟩
  · have hp : [w0, w1, w2, w3, w4, w5].Perm [w0, w1, w2, w5, w3, w4] := by
      rw [List.perm_ext_iff_of_nodup hnd]
      · intro z; simp; tauto
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        tauto
    obtain ⟨φ, hφ_inj, hφ3, hφL, h0, h1, h2, h4, h5, h6⟩ :=
      mkPermLR (hp.nodup_iff.mp hnd) (fun z hz ↦ hnot3 z (hp.symm.subset hz))
        b2 b5 hw0 (by omega) b3 b4
    exact ⟨φ, .d2, hφ_inj, hφ3, hφL, by simp [h0, h1, h2, h4, h5, h6]⟩
  · have hp : [w0, w1, w2, w3, w4, w5].Perm [w0, w1, w3, w4, w2, w5] := by
      rw [List.perm_ext_iff_of_nodup hnd]
      · intro z; simp; tauto
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        tauto
    obtain ⟨φ, hφ_inj, hφ3, hφL, h0, h1, h2, h4, h5, h6⟩ :=
      mkPermLR (hp.nodup_iff.mp hnd) (fun z hz ↦ hnot3 z (hp.symm.subset hz))
        b3 b4 hw0 (by omega) b2 b5
    exact ⟨φ, .d3, hφ_inj, hφ3, hφL, by simp [h0, h1, h2, h4, h5, h6]⟩
  · have hp : [w0, w1, w2, w3, w4, w5].Perm [w0, w1, w3, w5, w2, w4] := by
      rw [List.perm_ext_iff_of_nodup hnd]
      · intro z; simp; tauto
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        tauto
    obtain ⟨φ, hφ_inj, hφ3, hφL, h0, h1, h2, h4, h5, h6⟩ :=
      mkPermLR (hp.nodup_iff.mp hnd) (fun z hz ↦ hnot3 z (hp.symm.subset hz))
        b3 b5 hw0 (by omega) b2 b4
    exact ⟨φ, .d4, hφ_inj, hφ3, hφL, by simp [h0, h1, h2, h4, h5, h6]⟩
  · have hp : [w0, w1, w2, w3, w4, w5].Perm [w0, w1, w4, w5, w2, w3] := by
      rw [List.perm_ext_iff_of_nodup hnd]
      · intro z; simp; tauto
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
        tauto
    obtain ⟨φ, hφ_inj, hφ3, hφL, h0, h1, h2, h4, h5, h6⟩ :=
      mkPermLR (hp.nodup_iff.mp hnd) (fun z hz ↦ hnot3 z (hp.symm.subset hz))
        b4 b5 hw0 (by omega) b2 b3
    exact ⟨φ, .d5, hφ_inj, hφ3, hφL, by simp [h0, h1, h2, h4, h5, h6]⟩

/-- `kleinA5` satisfies `IsStrongSphericalTarget`. -/
theorem isStrongSphericalTarget_kleinA5 : IsStrongSphericalTarget kleinA5 := by
  have hconn : kleinA5.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hr3 : ∀ w : Fin 7, kleinA5.Reachable 3 w := fun w ↦ by
      fin_cases w
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Reachable.refl 3
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
    exact (hr3 u).symm.trans (hr3 v)
  have hcardE : Nat.card kleinA5.edgeSet = 12 := by
    rw [Nat.card_eq_fintype_card, ← kleinA5.edgeFinset_card]; decide
  have hcardD : Fintype.card kleinA5.Dart = 24 := by
    have h2 := RotationMap.two_mul_card_edgeSet_eq_card_dart kleinA5
    rw [← Nat.card_eq_fintype_card]; omega
  have hfst : ∀ d : kleinA5.Dart, d.fst = fstA5 (dartEquivA5 d) :=
    fun d ↦ (d24_prod_inv d.fst d.snd d.adj).1.symm
  have hsnd : ∀ d : kleinA5.Dart, d.snd = sndA5 (dartEquivA5 d) :=
    fun d ↦ (d24_prod_inv d.fst d.snd d.adj).2.symm
  have hsym : ∀ d : kleinA5.Dart, dartEquivA5 d.symm = symA5 (dartEquivA5 d) := fun d ↦ by
    obtain ⟨x, rfl⟩ := dartEquivA5.symm.surjective d
    rw [dartEquivA5.apply_symm_apply]
    cases x <;> rfl
  have _ : Nonempty kleinA5.Dart := ⟨⟨(0, 1), by decide⟩⟩
  intro ρ₀ hρ₀
  -- Step 1: Normalize vertex 3 via a `kleinA5` automorphism `α` fixing `3` and preserving `≤ 3`.
  let d30 : kleinA5.Dart := ⟨(3, 0), by decide⟩
  let d34 : kleinA5.Dart := ⟨(3, 4), by decide⟩
  have hex_jump : ∃ z₀ : kleinA5.Dart, z₀.fst = 3 ∧ z₀.snd.1 < 3 ∧ 3 < (ρ₀.rot z₀).snd.1 := by
    by_contra hall; push Not at hall
    have hall' : ∀ z : kleinA5.Dart, z.fst = 3 → z.snd.1 < 3 → (ρ₀.rot z).snd.1 < 3 := by
      intro z hz hzs
      have hle := hall z hz hzs
      have hne3 : (ρ₀.rot z).snd ≠ 3 := by
        have hadj := (ρ₀.rot z).adj; rw [ρ₀.fst_rot, hz] at hadj; exact hadj.ne.symm
      have hv_ne : (ρ₀.rot z).snd.1 ≠ 3 := Fin.val_ne_of_ne hne3
      omega
    have hiterL : ∀ n : ℕ, ((ρ₀.rot^[n]) d30).fst = 3 ∧ ((ρ₀.rot^[n]) d30).snd.1 < 3 := fun n ↦ by
      induction n with
      | zero => exact ⟨rfl, show d30.snd.1 < 3 by decide⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨(ρ₀.fst_rot _).trans ih.1, hall' _ ih.1 ih.2⟩
    obtain ⟨m, hm⟩ := (ρ₀.sameCycle_rot (show d30.fst = d34.fst from rfl)).exists_nat_pow_eq
    rw [Perm.coe_pow] at hm
    have hlt := (hiterL m).2
    rw [hm] at hlt; simp [d34] at hlt
  obtain ⟨z₀, hz₀_fst, hz₀_snd, hrz₀_snd⟩ := hex_jump
  let L3 : List kleinA5.Dart :=
    [⟨(3, 0), by decide⟩, ⟨(3, 1), by decide⟩, ⟨(3, 2), by decide⟩,
     ⟨(3, 4), by decide⟩, ⟨(3, 5), by decide⟩, ⟨(3, 6), by decide⟩]
  have hL3_nd : L3.Nodup := by decide
  have hL3_mem : ∀ d : kleinA5.Dart, d ∈ L3 ↔ d.fst = 3 := fun d ↦ by
    rcases d with ⟨⟨u, v⟩, hadj⟩
    revert hadj; fin_cases u <;> fin_cases v <;> decide
  have hp6 : Function.minimalPeriod ρ₀.rot z₀ = 6 := by
    refine perm_minimalPeriod_eq_list_length ρ₀.rot hL3_nd ((hL3_mem z₀).mpr hz₀_fst)
      (fun x hx ↦ (hL3_mem _).mpr ((ρ₀.fst_rot x).trans ((hL3_mem x).mp hx)))
      (fun y hy ↦ ρ₀.sameCycle_rot (hz₀_fst.trans ((hL3_mem y).mp hy).symm))
  let z (i : ℕ) : kleinA5.Dart := (ρ₀.rot^[i]) z₀
  have hz_fst : ∀ i : ℕ, (z i).fst = 3 := fun i ↦ by
    induction i with
    | zero => exact hz₀_fst
    | succ i ih => dsimp only [z]; rw [Function.iterate_succ_apply', ρ₀.fst_rot]; exact ih
  have hz_not3 : ∀ i : ℕ, (z i).snd ≠ 3 := fun i ↦ by
    have hadj := (z i).adj; rw [hz_fst i] at hadj; exact hadj.ne.symm
  have hw_nd : [(z 0).snd, (z 1).snd, (z 2).snd, (z 3).snd, (z 4).snd, (z 5).snd].Nodup := by
    have hmap : [(z 0).snd, (z 1).snd, (z 2).snd, (z 3).snd, (z 4).snd, (z 5).snd] =
        ([0, 1, 2, 3, 4, 5].map fun i : ℕ ↦ (z i).snd) := rfl
    rw [hmap, List.nodup_map_iff_inj_on (by decide)]
    intro i hi j hj hij
    have hi6 : i < 6 := by simp at hi; omega
    have hj6 : j < 6 := by simp at hj; omega
    have hzd : z i = z j := Dart.ext _ _ (Prod.ext ((hz_fst i).trans (hz_fst j).symm) hij)
    exact Function.iterate_injOn_Iio_minimalPeriod (f := ρ₀.rot) (x := z₀)
      (hp6 ▸ hi6) (hp6 ▸ hj6) hzd
  have hw_not3 : ∀ w ∈ [(z 0).snd, (z 1).snd, (z 2).snd, (z 3).snd, (z 4).snd, (z 5).snd],
      w ≠ (3 : Fin 7) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hz_not3 _
  obtain ⟨φ_fn, x3, hφ_inj, hφ3, hφL, hφ_list⟩ :=
    exists_permLR_to_shuffle (z 0).snd (z 1).snd (z 2).snd (z 3).snd (z 4).snd (z 5).snd
      hw_nd hw_not3 hz₀_snd hrz₀_snd
  let φ_perm : Perm (Fin 7) := Equiv.ofBijective φ_fn (Finite.injective_iff_bijective.mp hφ_inj)
  let α : kleinA5 ≃g kleinA5 := kleinA5_aut_of_permLR φ_perm hφ3 hφL
  refine strongAt_of_mapIso α ρ₀ ?_
  let ρ := ρ₀.mapIso α
  have hρ : ρ.IsSpherical := hρ₀.mapIso α
  let f : Perm D24 := dartEquivA5.permCongr ρ.rot
  have hf_fst : ∀ x : D24, fstA5 (f x) = fstA5 x := fun x ↦ by
    change fstA5 (dartEquivA5 (ρ.rot (dartEquivA5.symm x))) = _
    rw [← hfst, ρ.fst_rot]; rfl
  have hf_sc : ∀ x y : D24, fstA5 x = fstA5 y → f.SameCycle x y := fun x y hxy ↦ by
    obtain ⟨k, hk⟩ := ρ.sameCycle_rot (show (dartEquivA5.symm x).fst = (dartEquivA5.symm y).fst
      from hxy)
    refine ⟨k, ?_⟩
    have hm := Equiv.Perm.ext_iff.mp (map_zpow dartEquivA5.permCongrHom ρ.rot k) x
    simp only [f, Equiv.permCongrHom_coe, Equiv.permCongr_apply, hk,
      dartEquivA5.apply_symm_apply] at hm ⊢
    exact hm.symm
  have hlist_fst : ∀ (u : Fin 7) (L : List D24),
      (∀ w : D24, w ∈ L ↔ fstA5 w = u) →
      (∀ x ∈ L, f x ∈ L) ∧ (∀ x ∈ L, ∀ y ∈ L, f.SameCycle x y) := fun u L hL ↦
    ⟨fun x hx ↦ (hL _).mpr ((hf_fst x).trans ((hL x).mp hx)),
     fun x hx y hy ↦ hf_sc x y (((hL x).mp hx).trans ((hL y).mp hy).symm)⟩
  -- Check that `f` at vertex `3` equals `rotA5_v3 x3`!
  have hv3 : ∀ x ∈ [D24.d9, .d10, .d11, .d12, .d13, .d14], f x = rotA5_v3 x3 x := by
    let edα := RotationMap.isoDartEquiv α
    have hf_edα : ∀ i : ℕ,
        f (dartEquivA5 (edα (z i))) = dartEquivA5 (edα (z (i + 1))) := fun i ↦ by
      change dartEquivA5 (ρ.rot (dartEquivA5.symm (dartEquivA5 (edα (z i))))) = _
      rw [dartEquivA5.symm_apply_apply]
      change dartEquivA5 (edα (ρ₀.rot (edα.symm (edα (z i))))) = _
      rw [edα.symm_apply_apply]
      change dartEquivA5 (edα (ρ₀.rot ((ρ₀.rot^[i]) z₀))) = _
      rw [← Function.iterate_succ_apply' ρ₀.rot i z₀]
    have hz6 : z 6 = z 0 := by
      change (ρ₀.rot^[6]) z₀ = z₀; rw [← hp6]; exact Function.iterate_minimalPeriod
    have hedα_eq : ∀ i : ℕ, dartEquivA5 (edα (z i)) = prodToD24 3 (φ_fn (z i).snd) := fun i ↦ by
      change prodToD24 (φ_fn (z i).fst) (φ_fn (z i).snd) = _
      rw [hz_fst i, hφ3]
    simp only [hedα_eq] at hf_edα
    have hs5 : f (prodToD24 3 (φ_fn (z 5).snd)) = prodToD24 3 (φ_fn (z 0).snd) := by
      have h := hf_edα 5; rwa [show (5 : ℕ) + 1 = 6 from rfl, hz6] at h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    cases x3 <;>
      simp only [List.cons.injEq, and_true] at hφ_list <;>
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hφ_list <;>
      have s0 := hf_edα 0 <;> have s1 := hf_edα 1 <;> have s2 := hf_edα 2 <;>
      have s3 := hf_edα 3 <;> have s4 := hf_edα 4 <;>
      rw [e0, e1] at s0 <;> rw [e1, e2] at s1 <;> rw [e2, e3] at s2 <;>
      rw [e3, e4] at s3 <;> rw [e4, e5] at s4 <;> rw [e5, e0] at hs5 <;>
      dsimp only [prodToD24] at s0 s1 s2 s3 s4 hs5 <;>
      (rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4 | exact hs5)
  have hv0 : ∃ c : C2, ∀ x ∈ [D24.d0, .d1, .d2], f x = rotA5_v0 c x := by
    have hmem : ∀ w : D24, w ∈ [D24.d0, .d1, .d2] ↔ fstA5 w = 0 := fun w ↦ by cases w <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 0 [D24.d0, .d1, .d2] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d0 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x0, hx0⟩ := hv0
  have hv1 : ∃ c : C2, ∀ x ∈ [D24.d3, .d4, .d5], f x = rotA5_v1 c x := by
    have hmem : ∀ w : D24, w ∈ [D24.d3, .d4, .d5] ↔ fstA5 w = 1 := fun w ↦ by cases w <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 1 [D24.d3, .d4, .d5] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d3 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x1, hx1⟩ := hv1
  have hv2 : ∃ c : C2, ∀ x ∈ [D24.d6, .d7, .d8], f x = rotA5_v2 c x := by
    have hmem : ∀ w : D24, w ∈ [D24.d6, .d7, .d8] ↔ fstA5 w = 2 := fun w ↦ by cases w <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 2 [D24.d6, .d7, .d8] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d6 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x2, hx2⟩ := hv2
  have hv4 : ∃ c : C2, ∀ x ∈ [D24.d15, .d16, .d17], f x = rotA5_v4 c x := by
    have hmem : ∀ w : D24, w ∈ [D24.d15, .d16, .d17] ↔ fstA5 w = 4 := fun w ↦ by cases w <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 4 [D24.d15, .d16, .d17] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d15 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x4, hx4⟩ := hv4
  have hv5 : ∃ c : C2, ∀ x ∈ [D24.d18, .d19, .d20], f x = rotA5_v5 c x := by
    have hmem : ∀ w : D24, w ∈ [D24.d18, .d19, .d20] ↔ fstA5 w = 5 := fun w ↦ by cases w <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 5 [D24.d18, .d19, .d20] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d18 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x5, hx5⟩ := hv5
  have hv6 : ∃ c : C2, ∀ x ∈ [D24.d21, .d22, .d23], f x = rotA5_v6 c x := by
    have hmem : ∀ w : D24, w ∈ [D24.d21, .d22, .d23] ↔ fstA5 w = 6 := fun w ↦ by cases w <;> decide
    obtain ⟨hcl, hsc⟩ := hlist_fst 6 [D24.d21, .d22, .d23] hmem
    rcases exists_three_cycle_order f (by decide) hcl (hsc .d21 (by simp)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨.d0, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h1; exact h2]
    · refine ⟨.d1, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> [exact h0; exact h2; exact h1]
  obtain ⟨x6, hx6⟩ := hv6
  have hf_eq : ∀ w : D24, f w = rotA5 x0 x1 x2 x4 x5 x6 x3 w := fun w ↦ by
    cases w
    · exact hx0 _ (by simp)
    · exact hx0 _ (by simp)
    · exact hx0 _ (by simp)
    · exact hx1 _ (by simp)
    · exact hx1 _ (by simp)
    · exact hx1 _ (by simp)
    · exact hx2 _ (by simp)
    · exact hx2 _ (by simp)
    · exact hx2 _ (by simp)
    · exact hv3 _ (by simp)
    · exact hv3 _ (by simp)
    · exact hv3 _ (by simp)
    · exact hv3 _ (by simp)
    · exact hv3 _ (by simp)
    · exact hv3 _ (by simp)
    · exact hx4 _ (by simp)
    · exact hx4 _ (by simp)
    · exact hx4 _ (by simp)
    · exact hx5 _ (by simp)
    · exact hx5 _ (by simp)
    · exact hx5 _ (by simp)
    · exact hx6 _ (by simp)
    · exact hx6 _ (by simp)
    · exact hx6 _ (by simp)
  have hrot : ∀ d : kleinA5.Dart,
      dartEquivA5 (ρ.rot d) = rotA5 x0 x1 x2 x4 x5 x6 x3 (dartEquivA5 d) := fun d ↦ by
    rw [← hf_eq (dartEquivA5 d)]
    change _ = dartEquivA5 (ρ.rot (dartEquivA5.symm (dartEquivA5 d)))
    rw [dartEquivA5.symm_apply_apply]
  have hinv : ∀ d : kleinA5.Dart,
      dartEquivA5 (ρ.rot⁻¹ d) = invA5 x0 x1 x2 x4 x5 x6 x3 (dartEquivA5 d) := fun d ↦ by
    have h1 := hrot (ρ.rot⁻¹ d)
    rw [show ρ.rot (ρ.rot⁻¹ d) = d from ρ.rot.right_inv d] at h1
    have h2 := congrArg (invA5 x0 x1 x2 x4 x5 x6 x3) h1
    rw [invA5_left] at h2
    exact h2.symm
  exact strongTarget_of_checkCfg hconn kleinA5_no_isolated hcardE hcardD (by decide)
    rkD24 rkD24_inj allD24 allD24_nodup allD24_mem dartEquivA5
    fstA5 sndA5 symA5 adjBA5 hfst hsnd hsym (fun _ _ ↦ decide_eq_true_iff) ρ hρ
    (rotA5 x0 x1 x2 x4 x5 x6 x3) (invA5 x0 x1 x2 x4 x5 x6 x3) hrot hinv
    (checkCfg_a5_all x0 x1 x2 x4 x5 x6 x3)

/-- If `twistedSubgraph hM h3 T` is isomorphic to $A_5$, then `EmbeddingScheme.reembed M T` is
strong. -/
theorem isStrong_reembed_of_kleinA5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V))
    (hIso : Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA5)) :
    (EmbeddingScheme.reembed M T).IsStrong :=
  isStrong_reembed_of_isStrongSphericalTarget hM h3 hcubic T hIso isStrongSphericalTarget_kleinA5

/-! ### 6. Combined Lemma `lemma:Bstrong` and Klein-Bottle Strongness Characterization -/

/-- **Lemma `lemma:Bstrong`**: if `twistedSubgraph hM h3 T` is isomorphic to $A_3$, $A_5$, or
$A_6$, then `EmbeddingScheme.reembed M T` is strong. -/
theorem isStrong_reembed_of_kleinA3_or_A5_or_A6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical) (h3 : G.IsVertexConnected 3)
    (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V))
    (h : Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA3) ∨
      Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA5) ∨
      Nonempty ((twistedSubgraph hM h3 T).coe ≃g kleinA6)) :
    (EmbeddingScheme.reembed M T).IsStrong := by
  rcases h with h3i | h5i | h6i
  · exact isStrong_reembed_of_kleinA3 hM h3 hcubic T h3i
  · exact isStrong_reembed_of_kleinA5 hM h3 hcubic T h5i
  · exact isStrong_reembed_of_kleinA6 hM h3 hcubic T h6i

/-- Complete Klein-bottle strongness characterization: `EmbeddingScheme.reembed M T` is a strong
embedding on the Klein bottle if and only if `twistedSubgraph hM h3 T` satisfies
`Subgraph.IsStrongKleinBottle` ($A_3$, $A_5$, $A_6$, or strong $K_{2,2m-1}$ for $m \ge 2$). -/
theorem reembed_isOnKleinBottle_and_isStrong_iff_isStrongKleinBottle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : RotationMap G} (hM : M.IsSpherical)
    (h3 : G.IsVertexConnected 3) (hcubic : G.IsRegularOfDegree 3) (T : Set (Sym2 V)) :
    (EmbeddingScheme.reembed M T).IsOnKleinBottle ∧
        (EmbeddingScheme.reembed M T).IsStrong ↔
      Subgraph.IsStrongKleinBottle (twistedSubgraph hM h3 T) := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite M.Face := Quotient.finite _
  have _ : Finite (twistedSubgraph hM h3 T).verts := Subtype.finite
  have _ : Fintype (twistedSubgraph hM h3 T).verts := Fintype.ofFinite _
  rw [reembed_isOnKleinBottle_iff_isEnamiKleinBottle hM h3 T]
  constructor
  · rintro ⟨hEnami, hStrong⟩
    rw [Subgraph.isEnamiKleinBottle_iff] at hEnami
    rw [Subgraph.isStrongKleinBottle_iff]
    rcases hEnami with ⟨m, hm, h2m⟩ | ⟨m, hm, h11⟩ | h1 | h2 | h3i | h4 | h5i | h6i
    · rcases eq_or_lt_of_le hm with rfl | hm2
      · exact (not_isStrong_reembed_of_completeBipartiteGraph_two_one hM h3 T h2m hStrong).elim
      · exact Or.inr (Or.inr (Or.inr ⟨m, hm2,
          (isStrong_reembed_iff_isStrongK2m hM h3 hcubic T (by omega) h2m).mp hStrong⟩))
    · exact (not_isStrong_of_degree_one_or_K11m hM h3 T
        (Or.inr ⟨2 * m, by omega, h11⟩) hStrong).elim
    · exact (not_isStrong_reembed_of_kleinA1 hM h3 T h1 hStrong).elim
    · exact (not_isStrong_reembed_of_kleinA2 hM h3 T h2 hStrong).elim
    · exact Or.inl h3i
    · exact (not_isStrong_reembed_of_kleinA4 hM h3 T h4 hStrong).elim
    · exact Or.inr (Or.inl h5i)
    · exact Or.inr (Or.inr (Or.inl h6i))
  · intro hK
    refine ⟨hK.isEnamiKleinBottle, ?_⟩
    rw [Subgraph.isStrongKleinBottle_iff] at hK
    rcases hK with h3i | h5i | h6i | ⟨m, hm2, h2m⟩
    · exact isStrong_reembed_of_kleinA3 hM h3 hcubic T h3i
    · exact isStrong_reembed_of_kleinA5 hM h3 hcubic T h5i
    · exact isStrong_reembed_of_kleinA6 hM h3 hcubic T h6i
    · exact isStrong_reembed_of_isStrongK2m hM h3 hcubic T (by omega) h2m

end Papers.arxiv_2407_17972
