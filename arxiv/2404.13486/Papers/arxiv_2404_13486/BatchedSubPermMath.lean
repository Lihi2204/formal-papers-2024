module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.LCSReduction
public import Papers.arxiv_2404_13486.MPCToolsExt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Foundations for Batched Block-Diagonal Sub-Permutation Multiplication and LIS Tree Merge

This module establishes the pure combinatorial identities backing the `O_δ(log n)`-round MPC
semi-local and global LIS algorithms (`\label{cor:main_semilocal_lis}`, `\label{thm:main_lis}`,
`main.tex:231-234, 247-250, 676-681`):

1. **Contiguous block partitions (`BlockPartition`)** of `Fin n` and block-diagonal prefix-rank
   extensions (`extendLeftBlockDiag`, `extendRightBlockDiag`) reducing parallel `boxdot` across
   arbitrary disjoint blocks `A_t, B_t : Fin s_t ≃. Fin s_t` (`∑ s_t = n`) to a single `n × n`
   unit-Monge multiplication `permBoxdot` (`permBoxdot_extendBlockDiag_recover`).
2. **Binary-tree value-bucket decomposition (`lisLevelPartition`, `lisLevelEmb`, `lisLevelMat`)**
   for any permutation `π : Equiv.Perm (Fin n)`:
   - Base level `d = 0`: every singleton bucket has empty restricted sub-permutation
     (`lisLevelMat_zero`).
   - Inductive step `d → d + 1`: merging adjacent buckets `2p` and `2p + 1` via `boxdot` of
     lifted upper-triangular matrices yields `lisLevelMat π (d + 1) p` (`lisLevelMat_succ`).
   - Top level `n ≤ 2 ^ d`: single bucket `0` of size `n` yields `intervalLISMat π 0 n _`
     (`lisLevelMat_top`).

## Main definitions

- `BlockPartition`, `blockStart`, `globalIdx`, `blockOf`, `localIdx`
- `extendLeftBlockDiag`, `extendRightBlockDiag`
- `lisBucketCount`, `lisLevelPosList`, `lisLevelEmb`, `lisLevelMat`

## Main results

- `permBoxdot_extendBlockDiag_recover`: exact per-block recovery of `boxdot (A t) (B t)` from a
  single global `permBoxdot` call.
- `lisLevelMat_zero`, `lisLevelMat_succ`, `lisLevelMat_top`: complete base/step/top invariants
  for the bottom-up binary-tree semi-local LIS merge.
-/

public section

namespace Papers.arxiv_2404_13486

section BlockPartitions

/-- Contiguous partition of `Fin n` into blocks of sizes `sizes : List ℕ` summing to `n`. -/
@[ext]
structure BlockPartition (n : ℕ) where
  /-- Sizes of the contiguous blocks in order. -/
  sizes : List ℕ
  /-- The block sizes sum to `n`. -/
  hsum : sizes.sum = n

/-- Starting global index of block `t` in `P : BlockPartition n`. -/
def BlockPartition.blockStart {n : ℕ} (P : BlockPartition n) (t : Fin P.sizes.length) : ℕ :=
  (P.sizes.take t.val).sum

/-- `blockStart P t + P.sizes[t.val] ≤ n`. -/
theorem BlockPartition.blockStart_add_size_le {n : ℕ} (P : BlockPartition n)
    (t : Fin P.sizes.length) :
    P.blockStart t + P.sizes[t.val] ≤ n := by
  unfold BlockPartition.blockStart
  have hsp : P.sizes.take t.val ++ P.sizes.drop t.val = P.sizes :=
    List.take_append_drop t.val P.sizes
  have hdrop : P.sizes.drop t.val = P.sizes[t.val] :: P.sizes.drop (t.val + 1) :=
    List.drop_eq_getElem_cons t.isLt
  have hsum_eq : P.sizes.sum = (P.sizes.take t.val).sum + P.sizes[t.val] +
      (P.sizes.drop (t.val + 1)).sum := by
    conv_lhs => rw [← hsp, hdrop]
    rw [List.sum_append, List.sum_cons, Nat.add_assoc]
  have hn_eq : P.sizes.sum = n := P.hsum
  omega

/-- Global index `Fin n` corresponding to block `t` and local offset `r : Fin P.sizes[t.val]`. -/
def BlockPartition.globalIdx {n : ℕ} (P : BlockPartition n) (t : Fin P.sizes.length)
    (r : Fin P.sizes[t.val]) : Fin n :=
  ⟨P.blockStart t + r.val,
    lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (P.blockStart_add_size_le t)⟩

/-- Value of `P.globalIdx t r`. -/
theorem BlockPartition.globalIdx_val {n : ℕ} (P : BlockPartition n) (t : Fin P.sizes.length)
    (r : Fin P.sizes[t.val]) :
    (P.globalIdx t r).val = P.blockStart t + r.val := by rfl

/-- `blockStart` is monotone: if `t₁ < t₂`, then `blockStart t₁ + sizes[t₁] ≤ blockStart t₂`. -/
theorem BlockPartition.blockStart_add_le_of_lt {n : ℕ} (P : BlockPartition n)
    {t₁ t₂ : Fin P.sizes.length} (hlt : t₁ < t₂) :
    P.blockStart t₁ + P.sizes[t₁.val] ≤ P.blockStart t₂ := by
  unfold BlockPartition.blockStart
  have h1 : P.sizes.take (t₁.val + 1) = P.sizes.take t₁.val ++ [P.sizes[t₁.val]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t₁.isLt, Option.toList_some]
  have h2 : (P.sizes.take (t₁.val + 1)).sum ≤ (P.sizes.take t₂.val).sum := by
    have hsp : (P.sizes.take t₂.val).take (t₁.val + 1) ++
        (P.sizes.take t₂.val).drop (t₁.val + 1) = P.sizes.take t₂.val :=
      List.take_append_drop _ _
    have htk : (P.sizes.take t₂.val).take (t₁.val + 1) = P.sizes.take (t₁.val + 1) := by
      rw [List.take_take, Nat.min_eq_left (by exact hlt)]
    rw [← hsp, htk, List.sum_append]; omega
  rw [h1, List.sum_append, List.sum_singleton] at h2
  exact h2

/-- Every `x : Fin n` lies in a unique block `t` with
`blockStart t ≤ x < blockStart t + sizes[t]`. -/
theorem BlockPartition.existsUnique_block {n : ℕ} (P : BlockPartition n) (x : Fin n) :
    ∃! t : Fin P.sizes.length,
      P.blockStart t ≤ x.val ∧ x.val < P.blockStart t + P.sizes[t.val] := by
  have hex : ∀ (L : List ℕ) (k : ℕ), k < L.sum →
      ∃ t : Fin L.length, (L.take t.val).sum ≤ k ∧ k < (L.take t.val).sum + L[t.val] := by
    intro L
    induction L with
    | nil => intro k hk; simp at hk
    | cons s tl ih =>
      intro k hk
      simp only [List.sum_cons] at hk
      by_cases hks : k < s
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, by simpa using hks⟩
      · rcases ih (k - s) (by omega) with ⟨t, ht1, ht2⟩
        refine ⟨⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩, ?_, ?_⟩
        · change ((s :: tl).take (t.val + 1)).sum ≤ k
          simp only [List.take_succ_cons, List.sum_cons]; omega
        · change k < ((s :: tl).take (t.val + 1)).sum + (s :: tl)[t.val + 1]
          simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]; omega
  rcases hex P.sizes x.val (P.hsum.symm ▸ x.isLt) with ⟨t, ht1, ht2⟩
  change P.blockStart t ≤ x.val at ht1
  change x.val < P.blockStart t + P.sizes[t.val] at ht2
  refine ⟨t, ⟨ht1, ht2⟩, fun t' ⟨ht'1, ht'2⟩ ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have := P.blockStart_add_le_of_lt hlt; omega
  · rfl
  · have := P.blockStart_add_le_of_lt hgt; omega

/-- Unique block index containing `x : Fin n`. -/
noncomputable def BlockPartition.blockOf {n : ℕ} (P : BlockPartition n) (x : Fin n) :
    Fin P.sizes.length :=
  Classical.choose (P.existsUnique_block x).exists

/-- Local offset of `x : Fin n` within its unique block `P.blockOf x`. -/
noncomputable def BlockPartition.localIdx {n : ℕ} (P : BlockPartition n) (x : Fin n) :
    Fin P.sizes[(P.blockOf x).val] :=
  ⟨x.val - P.blockStart (P.blockOf x), by
    have h := Classical.choose_spec (P.existsUnique_block x).exists
    change P.blockStart (P.blockOf x) ≤ x.val ∧
      x.val < P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] at h
    omega⟩

/-- Specification of `P.blockOf` and `P.localIdx`. -/
theorem BlockPartition.blockOf_spec {n : ℕ} (P : BlockPartition n) (x : Fin n) :
    P.blockStart (P.blockOf x) ≤ x.val ∧
    x.val < P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] ∧
    P.globalIdx (P.blockOf x) (P.localIdx x) = x := by
  have h : P.blockStart (P.blockOf x) ≤ x.val ∧
      x.val < P.blockStart (P.blockOf x) + P.sizes[(P.blockOf x).val] :=
    Classical.choose_spec (P.existsUnique_block x).exists
  refine ⟨h.1, h.2, Fin.ext ?_⟩
  change P.blockStart (P.blockOf x) + (x.val - P.blockStart (P.blockOf x)) = x.val
  omega

/-- `P.blockOf (P.globalIdx t r) = t`. -/
theorem BlockPartition.blockOf_globalIdx {n : ℕ} (P : BlockPartition n) (t : Fin P.sizes.length)
    (r : Fin P.sizes[t.val]) :
    P.blockOf (P.globalIdx t r) = t := by
  refine (P.existsUnique_block (P.globalIdx t r)).unique
    (Classical.choose_spec (P.existsUnique_block (P.globalIdx t r)).exists) ?_
  simp only [BlockPartition.globalIdx_val]
  exact ⟨Nat.le_add_right .., Nat.add_lt_add_left r.isLt _⟩

/-- `P.globalIdx` is injective on `(t, r)`. -/
theorem BlockPartition.globalIdx_inj {n : ℕ} (P : BlockPartition n)
    {t₁ t₂ : Fin P.sizes.length} {r₁ : Fin P.sizes[t₁.val]} {r₂ : Fin P.sizes[t₂.val]}
    (h : P.globalIdx t₁ r₁ = P.globalIdx t₂ r₂) :
    t₁ = t₂ ∧ r₁.val = r₂.val := by
  have ht : t₁ = t₂ := by
    rw [← P.blockOf_globalIdx t₁ r₁, ← P.blockOf_globalIdx t₂ r₂, h]
  subst ht
  have hv := congrArg Fin.val h
  simp only [BlockPartition.globalIdx_val] at hv
  exact ⟨rfl, by omega⟩

/-- Block-diagonal permutation on `Fin n` assembled from per-block permutations `σ`. -/
def blockDiagPermOf {n : ℕ} (P : BlockPartition n)
    (σ : ∀ t : Fin P.sizes.length, Equiv.Perm (Fin P.sizes[t.val])) : Equiv.Perm (Fin n) :=
  let blocks : List (Σ k : ℕ, Equiv.Perm (Fin k)) :=
    (List.finRange P.sizes.length).map fun t ↦ ⟨P.sizes[t.val], σ t⟩
  have hmap : blocks.map Sigma.fst = P.sizes := by
    dsimp only [blocks]; rw [List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  Equiv.permCongr (finCongr ((congrArg List.sum hmap).trans P.hsum)) (blockDiagPermList blocks)

/-- Action of `blockDiagPermOf P σ` on `P.globalIdx t r` equals `P.globalIdx t (σ t r)`. -/
theorem blockDiagPermOf_globalIdx {n : ℕ} (P : BlockPartition n)
    (σ : ∀ t : Fin P.sizes.length, Equiv.Perm (Fin P.sizes[t.val]))
    (t : Fin P.sizes.length) (r : Fin P.sizes[t.val]) :
    blockDiagPermOf P σ (P.globalIdx t r) = P.globalIdx t (σ t r) := by
  let blocks : List (Σ k : ℕ, Equiv.Perm (Fin k)) :=
    (List.finRange P.sizes.length).map fun t ↦ ⟨P.sizes[t.val], σ t⟩
  have hmap : blocks.map Sigma.fst = P.sizes := by
    dsimp only [blocks]; rw [List.map_map]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  have hsum : (blocks.map Sigma.fst).sum = n := (congrArg List.sum hmap).trans P.hsum
  have hbl_len : blocks.length = P.sizes.length := by simp [blocks]
  let tB : Fin blocks.length := ⟨t.val, hbl_len.symm ▸ t.isLt⟩
  have hgetB : blocks[tB.val] = ⟨P.sizes[t.val], σ t⟩ := by
    have hfr : (List.finRange P.sizes.length)[t.val]'(by simp) = t := Fin.ext (by simp)
    dsimp only [blocks, tB]; simp only [List.getElem_map]; rw [hfr]
  have hoff : ((blocks.take tB.val).map Sigma.fst).sum = P.blockStart t := by
    have htk : (blocks.take tB.val).map Sigma.fst = (blocks.map Sigma.fst).take tB.val :=
      List.map_take ..
    rw [htk, hmap]; rfl
  apply Fin.ext
  change (blockDiagPermList blocks
      ⟨P.blockStart t + r.val, hsum.symm ▸ (P.globalIdx t r).isLt⟩).val =
    P.blockStart t + (σ t r).val
  have happ := blockDiagPermList_apply_block blocks tB
    (⟨r.val, by rw [hgetB]; exact r.isLt⟩ : Fin blocks[tB.val].1)
  dsimp only at happ
  have harg : (⟨P.blockStart t + r.val, hsum.symm ▸ (P.globalIdx t r).isLt⟩ :
      Fin (blocks.map Sigma.fst).sum) =
      ⟨((blocks.take tB.val).map Sigma.fst).sum + r.val,
        by rw [hoff, hsum]; exact (P.globalIdx t r).isLt⟩ :=
    Fin.ext (by dsimp only [Fin.val_mk]; rw [hoff])
  rw [harg, happ, hoff]
  have hval : ∀ (b : Σ k : ℕ, Equiv.Perm (Fin k)) (heq : b = ⟨P.sizes[t.val], σ t⟩)
      (hr : r.val < b.1), (b.2 ⟨r.val, hr⟩).val = (σ t r).val := by
    intro b heq hr; subst heq; rfl
  rw [hval blocks[tB.val] hgetB]

/-- Multi-block distributivity of `permBoxdot` for `blockDiagPermOf`. -/
theorem permBoxdot_blockDiagPermOf {n : ℕ} (P : BlockPartition n)
    (σA σB : ∀ t : Fin P.sizes.length, Equiv.Perm (Fin P.sizes[t.val])) :
    permBoxdot (blockDiagPermOf P σA) (blockDiagPermOf P σB) =
      blockDiagPermOf P (fun t ↦ permBoxdot (σA t) (σB t)) := by
  let blocksA : List (Σ k : ℕ, Equiv.Perm (Fin k)) :=
    (List.finRange P.sizes.length).map fun t ↦ ⟨P.sizes[t.val], σA t⟩
  let blocksB : List (Σ k : ℕ, Equiv.Perm (Fin k)) :=
    (List.finRange P.sizes.length).map fun t ↦ ⟨P.sizes[t.val], σB t⟩
  have hA : blocksA.map Sigma.fst = P.sizes := by
    dsimp only [blocksA]; rw [List.map_map]
    refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hB : blocksB.map Sigma.fst = P.sizes := by
    dsimp only [blocksB]; rw [List.map_map]
    refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hpb := permBoxdot_blockDiagPermList P.sizes blocksA blocksB hA hB
  let blocksC : List (Σ k : ℕ, Equiv.Perm (Fin k)) :=
    (List.finRange P.sizes.length).map fun t ↦ ⟨P.sizes[t.val], permBoxdot (σA t) (σB t)⟩
  have hC_eq : ((blocksA.zip blocksB).map fun p ↦
      if heq : p.1.1 = p.2.1 then ⟨p.1.1, permBoxdot p.1.2 (heq ▸ p.2.2)⟩ else p.1) = blocksC := by
    have hzip : blocksA.zip blocksB =
        (List.finRange P.sizes.length).map fun t ↦
          ((⟨P.sizes[t.val], σA t⟩ : Σ k : ℕ, Equiv.Perm (Fin k)),
            (⟨P.sizes[t.val], σB t⟩ : Σ k : ℕ, Equiv.Perm (Fin k))) := by
      dsimp only [blocksA, blocksB]
      generalize List.finRange P.sizes.length = l
      induction l with | nil => rfl | cons a tl ih => simp [ih]
    rw [hzip, List.map_map]
    refine List.map_congr_left fun t _ ↦ by simp
  ext x
  have hx := hpb ⟨x.val, P.hsum.symm ▸ x.isLt⟩
  dsimp only at hx
  have hcast : ∀ {N M : ℕ} (hEq : N = M) (σ τ : Equiv.Perm (Fin N)) (y : Fin M),
      (permBoxdot (Equiv.permCongr (finCongr hEq) σ)
        (Equiv.permCongr (finCongr hEq) τ) y).val =
      (permBoxdot σ τ ⟨y.val, hEq ▸ y.isLt⟩).val := fun hEq _ _ _ ↦ by subst hEq; rfl
  have hEqA : blockDiagPermOf P σA =
      Equiv.permCongr (finCongr P.hsum)
        (Equiv.permCongr (finCongr (congrArg List.sum hA)) (blockDiagPermList blocksA)) := by
    ext y; rfl
  have hEqB : blockDiagPermOf P σB =
      Equiv.permCongr (finCongr P.hsum)
        (Equiv.permCongr (finCongr (congrArg List.sum hB)) (blockDiagPermList blocksB)) := by
    ext y; rfl
  rw [hEqA, hEqB, hcast P.hsum, hx]
  have hblocksC : ∀ (l₁ l₂ : List (Σ k : ℕ, Equiv.Perm (Fin k))) (heq : l₁ = l₂) (idx : ℕ)
      (h1 : idx < (l₁.map Sigma.fst).sum) (h2 : idx < (l₂.map Sigma.fst).sum),
      (blockDiagPermList l₁ ⟨idx, h1⟩).val = (blockDiagPermList l₂ ⟨idx, h2⟩).val := by
    intro l₁ l₂ heq _ _ _; subst heq; rfl
  exact hblocksC _ blocksC hC_eq x.val _ _

/-- Per-block left permutation extension assembled into a single `Equiv.Perm (Fin n)`. -/
noncomputable def extendLeftBlockDiag {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    Equiv.Perm (Fin n) :=
  blockDiagPermOf P fun t ↦
    extendLeftSubPerm (compactLeftSubPerm (A t)) fun i ↦
      ⟨((subPermNonzeros (A t))[i.val]).2, (compactLeft_spec (A t)).2.2 i⟩

/-- Evaluation of `extendLeftBlockDiag P A` on a block-local index `P.globalIdx t r'`. -/
theorem extendLeftBlockDiag_globalIdx {n : ℕ} (P : BlockPartition n)
    (A : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    (t : Fin P.sizes.length) (r' : Fin P.sizes[t.val]) :
    extendLeftBlockDiag P A (P.globalIdx t r') =
      P.globalIdx t (extendLeftSubPerm (compactLeftSubPerm (A t))
        (fun i ↦ ⟨((subPermNonzeros (A t))[i.val]).2, (compactLeft_spec (A t)).2.2 i⟩) r') := by
  unfold extendLeftBlockDiag; exact blockDiagPermOf_globalIdx P _ t r'

/-- Per-block right permutation extension assembled into a single `Equiv.Perm (Fin n)`. -/
noncomputable def extendRightBlockDiag {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val]) :
    Equiv.Perm (Fin n) :=
  blockDiagPermOf P fun t ↦
    extendRightSubPerm (compactRightSubPerm (B t)) fun j ↦
      ⟨((subPermNonzerosCol (B t))[j.val]).2, (compactRight_spec (B t)).2.2 j⟩

/-- Evaluation of `extendRightBlockDiag P B` on a block-local index `P.globalIdx t r'`. -/
theorem extendRightBlockDiag_globalIdx {n : ℕ} (P : BlockPartition n)
    (B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    (t : Fin P.sizes.length) (r' : Fin P.sizes[t.val]) :
    extendRightBlockDiag P B (P.globalIdx t r') =
      P.globalIdx t (extendRightSubPerm (compactRightSubPerm (B t))
        (fun j ↦ ⟨((subPermNonzerosCol (B t))[j.val]).2, (compactRight_spec (B t)).2.2 j⟩) r') := by
  unfold extendRightBlockDiag; exact blockDiagPermOf_globalIdx P _ t r'

/-- **Per-block sub-permutation `boxdot` recovery via one global `permBoxdot`**:
for every block `t` and every `r, c : Fin P.sizes[t.val]`, `(boxdot (A t) (B t)) r = some c` iff
there exist compacted indices `i < kA_t` and `j < kB_t` such that `compactLeftEmb (A t) i = r`,
`compactRightEmb (B t) j = c`, and the single global `permBoxdot` of `extendLeftBlockDiag P A`
and `extendRightBlockDiag P B` maps `globalIdx P t ⟨s_t - kA_t + i, _⟩` to `globalIdx P t ⟨j, _⟩`.
-/
theorem permBoxdot_extendBlockDiag_recover {n : ℕ} (P : BlockPartition n)
    (A B : ∀ t : Fin P.sizes.length, Fin P.sizes[t.val] ≃. Fin P.sizes[t.val])
    (t : Fin P.sizes.length) (r c : Fin P.sizes[t.val]) :
    let kA := (subPermNonzeros (A t)).length
    let kB := (subPermNonzerosCol (B t)).length
    boxdot (A t) (B t) r = some c ↔
      ∃ (i : Fin kA) (j : Fin kB),
        compactLeftEmb (A t) i = r ∧
        compactRightEmb (B t) j = c ∧
        permBoxdot (extendLeftBlockDiag P A) (extendRightBlockDiag P B)
          (P.globalIdx t ⟨i.val + (P.sizes[t.val] - kA), by
            have := le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..); omega⟩) =
          P.globalIdx t ⟨j.val, lt_of_lt_of_le j.isLt
            (le_trans (subPermNonzerosCol_spec (B t)).2.2.2 (min_le_left ..))⟩ := by
  intro kA kB
  let A' := compactLeftSubPerm (A t)
  let B' := compactRightSubPerm (B t)
  let hA_tot : ∀ i : Fin kA, ∃ x : Fin P.sizes[t.val], A' i = some x := fun i ↦
    ⟨((subPermNonzeros (A t))[i.val]).2, (compactLeft_spec (A t)).2.2 i⟩
  let hB_tot : ∀ j : Fin kB, ∃ x : Fin P.sizes[t.val], B' x = some j := fun j ↦
    ⟨((subPermNonzerosCol (B t))[j.val]).2, (compactRight_spec (B t)).2.2 j⟩
  have hkA : kA ≤ P.sizes[t.val] := le_trans (subPermNonzeros_spec (A t)).2.2.2 (min_le_left ..)
  have hkB : kB ≤ P.sizes[t.val] := le_trans (subPermNonzerosCol_spec (B t)).2.2.2 (min_le_left ..)
  have hcomp := boxdot_compact (compactLeftEmb (A t)) (compactRightEmb (B t)) (A t) (B t) A' B'
    (compactLeft_spec (A t)).1 (compactLeft_spec (A t)).2.1
    (compactRight_spec (B t)).1 (compactRight_spec (B t)).2.1 r c
  have hext := boxdot_extendToPerm (A := A') (B := B')
    (σA := extendLeftSubPerm A' hA_tot) (σB := extendRightSubPerm B' hB_tot) hkA hkB
    (extendLeftSubPerm_spec A' hA_tot).2.1 (extendRightSubPerm_spec B' hB_tot).2.2
  rw [hcomp]
  constructor
  · rintro ⟨i, j, hr, hc, hbd⟩
    refine ⟨i, j, hr, hc, ?_⟩
    rw [extendLeftBlockDiag, extendRightBlockDiag, permBoxdot_blockDiagPermOf,
      blockDiagPermOf_globalIdx]
    exact congrArg (P.globalIdx t) ((hext i j).mpr hbd)
  · rintro ⟨i, j, hr, hc, hperm⟩
    rw [extendLeftBlockDiag, extendRightBlockDiag, permBoxdot_blockDiagPermOf,
      blockDiagPermOf_globalIdx] at hperm
    have hloc : permBoxdot (extendLeftSubPerm A' hA_tot) (extendRightSubPerm B' hB_tot)
        ⟨i.val + (P.sizes[t.val] - kA), by omega⟩ = ⟨j.val, by omega⟩ :=
      Fin.ext (P.globalIdx_inj hperm).2
    exact ⟨i, j, hr, hc, (hext i j).mp hloc⟩

end BlockPartitions

section LISTreeAlgebra

/-- Number of value buckets at tree level `d` for a length-`n` permutation. -/
def lisBucketCount (n d : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) / 2 ^ d + 1

/-- Definitional formula for `lisBucketCount n d`. -/
theorem lisBucketCount_eq (n d : ℕ) :
    lisBucketCount n d = if n = 0 then 0 else (n - 1) / 2 ^ d + 1 := by
  unfold lisBucketCount; rfl

/-- Strictly increasing list of positions `r : Fin n` whose value `(π r).val` falls in bucket `t`
at level `d` (i.e. `(π r).val / 2 ^ d = t`). -/
def lisLevelPosList {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun r ↦ decide ((π r).val / 2 ^ d = t)

/-- Division characterization of membership in `lisLevelPosList π d t`. -/
theorem mem_lisLevelPosList_div_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ) (r : Fin n) :
    r ∈ lisLevelPosList π d t ↔ (π r).val / 2 ^ d = t := by
  unfold lisLevelPosList; simp

/-- Value bucket `t` matches the interval `[min n (t * 2 ^ d), min n ((t + 1) * 2 ^ d))`. -/
theorem mem_lisLevelPosList_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ) (r : Fin n) :
    r ∈ lisLevelPosList π d t ↔
      min n (t * 2 ^ d) ≤ (π r).val ∧ (π r).val < min n ((t + 1) * 2 ^ d) := by
  unfold lisLevelPosList
  rw [List.mem_filter]
  simp only [List.mem_finRange, true_and, decide_eq_true_eq]
  have h2d : 0 < 2 ^ d := Nat.two_pow_pos d
  have hlt : (π r).val < n := (π r).isLt
  constructor
  · intro hdiv
    have h1 : t * 2 ^ d ≤ (π r).val := by rw [← hdiv, mul_comm]; exact Nat.mul_div_le ..
    have h2 : (π r).val < (t + 1) * 2 ^ d := by
      have := Nat.lt_div_mul_add (a := (π r).val) h2d
      rw [hdiv] at this; linarith
    exact ⟨le_trans (min_le_right ..) h1, lt_min hlt h2⟩
  · rintro ⟨h1, h2⟩
    have h2' : (π r).val < (t + 1) * 2 ^ d := lt_of_lt_of_le h2 (min_le_right ..)
    have h1' : t * 2 ^ d ≤ (π r).val := by
      by_cases htn : t * 2 ^ d ≤ n
      · rwa [min_eq_right htn] at h1
      · rw [min_eq_left (le_of_not_ge htn)] at h1; omega
    have hge : t ≤ (π r).val / 2 ^ d := (Nat.le_div_iff_mul_le h2d).mpr h1'
    have hle : (π r).val / 2 ^ d < t + 1 := (Nat.div_lt_iff_lt_mul h2d).mpr h2'
    omega

/-- Strict monotonicity of `lisLevelPosList π d t`. -/
theorem lisLevelPosList_pairwise_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ) :
    (lisLevelPosList π d t).Pairwise (· < ·) := by
  unfold lisLevelPosList
  exact (List.pairwise_iff_getElem.mpr fun a b _ _ hab ↦ by simpa using hab).filter _

/-- Order embedding `Fin (lisLevelPosList π d t).length ↪o Fin n` listing bucket-`t` positions. -/
def lisLevelEmb {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ) :
    Fin (lisLevelPosList π d t).length ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ (lisLevelPosList π d t)[i.val])
    (fun a b hab ↦ List.pairwise_iff_getElem.mp (lisLevelPosList_pairwise_lt π d t)
      a.val b.val a.isLt b.isLt hab)

/-- Evaluation formula for `lisLevelEmb π d t`. -/
theorem lisLevelEmb_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ)
    (i : Fin (lisLevelPosList π d t).length) :
    lisLevelEmb π d t i = (lisLevelPosList π d t)[i.val]'i.isLt := by
  unfold lisLevelEmb; rfl

/-- Range characterization of `lisLevelEmb π d t`. -/
theorem mem_range_lisLevelEmb_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ) (r : Fin n) :
    r ∈ Set.range (lisLevelEmb π d t) ↔ r ∈ lisLevelPosList π d t := by
  constructor
  · rintro ⟨i, rfl⟩; exact List.getElem_mem i.isLt
  · intro h; rw [List.mem_iff_getElem] at h; rcases h with ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

/-- Restrict a sub-permutation `F : Fin n ≃. Fin n` along an order embedding `emb : Fin s ↪o Fin n`
(when `F` fixes every element outside `Set.range emb`). -/
def restrictSubPerm {n s : ℕ} (emb : Fin s ↪o Fin n) (F : Fin n ≃. Fin n) : Fin s ≃. Fin s where
  toFun r' := (F (emb r')).bind fun c ↦ Fin.find? fun c' ↦ decide (emb c' = c)
  invFun c' := (F.symm (emb c')).bind fun r ↦ Fin.find? fun r' ↦ decide (emb r' = r)
  inv r' c' := by
    have hfind : ∀ x y, Fin.find? (fun z : Fin s ↦ decide (emb z = x)) = some y ↔ emb y = x :=
      fun x y ↦ by
        rw [fin_find?_eq_some_iff_of_unique _ (fun a b ha hb ↦
          emb.injective ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)),
          decide_eq_true_eq]
    simp only [Option.bind_eq_some_iff, hfind]
    constructor
    · rintro ⟨r, hr, hrEq⟩; exact ⟨emb c', F.eq_some_iff.mp (hrEq ▸ hr), rfl⟩
    · rintro ⟨c, hc, hcEq⟩; exact ⟨emb r', F.eq_some_iff.mpr (hcEq ▸ hc), rfl⟩

/-- Agreement of `restrictSubPerm emb F` with `F` on `Set.range emb`. -/
theorem restrictSubPerm_apply_iff {n s : ℕ} (emb : Fin s ↪o Fin n) (F : Fin n ≃. Fin n)
    (r' c' : Fin s) :
    F (emb r') = some (emb c') ↔ restrictSubPerm emb F r' = some c' := by
  have hfind : ∀ x y, Fin.find? (fun z : Fin s ↦ decide (emb z = x)) = some y ↔ emb y = x :=
    fun x y ↦ by
      rw [fin_find?_eq_some_iff_of_unique _ (fun a b ha hb ↦
        emb.injective ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)),
        decide_eq_true_eq]
  change F (emb r') = some (emb c') ↔
    ((F (emb r')).bind fun c ↦ Fin.find? fun z ↦ decide (emb z = c)) = some c'
  rw [Option.bind_eq_some_iff]
  constructor
  · intro h; exact ⟨emb c', h, (hfind _ _).mpr rfl⟩
  · rintro ⟨c, hc, hfc⟩; rw [← (hfind c c').mp hfc] at hc; exact hc

/-- Lift a sub-permutation `F : Fin s₁ ≃. Fin s₁` along an order embedding `emb : Fin s₁ ↪o Fin s₂`
by acting as `id` outside `Set.range emb`. -/
def liftSubPerm {s₁ s₂ : ℕ} (emb : Fin s₁ ↪o Fin s₂) (F : Fin s₁ ≃. Fin s₁) : Fin s₂ ≃. Fin s₂ where
  toFun r := match Fin.find? fun r' : Fin s₁ ↦ decide (emb r' = r) with
    | some r' => (F r').map emb
    | none => some r
  invFun c := match Fin.find? fun c' : Fin s₁ ↦ decide (emb c' = c) with
    | some c' => (F.symm c').map emb
    | none => some c
  inv r c := by
    have hfind : ∀ x y, Fin.find? (fun z : Fin s₁ ↦ decide (emb z = x)) = some y ↔ emb y = x :=
      fun x y ↦ by
        rw [fin_find?_eq_some_iff_of_unique _ (fun a b ha hb ↦
          emb.injective ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)),
          decide_eq_true_eq]
    cases hfc : Fin.find? (fun z : Fin s₁ ↦ decide (emb z = c)) with
    | none =>
      have hc_not : c ∉ Set.range emb := by
        rintro ⟨c', hc'⟩; have := (hfind c c').mpr hc'; rw [hfc] at this; cases this
      cases hfr : Fin.find? (fun z : Fin s₁ ↦ decide (emb z = r)) with
      | none => simp [eq_comm]
      | some r' =>
        simp only [Option.some.injEq, Option.map_eq_some_iff]
        constructor
        · intro hrc; subst hrc; exact absurd ⟨r', (hfind c r').mp hfr⟩ hc_not
        · rintro ⟨c', _, hc'⟩; exact absurd ⟨c', hc'⟩ hc_not
    | some c' =>
      have hc' := (hfind c c').mp hfc
      cases hfr : Fin.find? (fun z : Fin s₁ ↦ decide (emb z = r)) with
      | none =>
        have hr_not : r ∉ Set.range emb := by
          rintro ⟨r', hr'⟩; have := (hfind r r').mpr hr'; rw [hfr] at this; cases this
        simp only [Option.map_eq_some_iff, Option.some.injEq]
        constructor
        · rintro ⟨r', _, hr'⟩; exact absurd ⟨r', hr'⟩ hr_not
        · intro hrc; subst hrc; exact absurd ⟨c', hc'⟩ hr_not
      | some r' =>
        have hr' := (hfind r r').mp hfr
        simp only [Option.map_eq_some_iff]
        constructor
        · rintro ⟨r'', hr'', heq⟩
          have hrr : r'' = r' := emb.injective (heq.trans hr'.symm)
          subst hrr; exact ⟨c', F.eq_some_iff.mp hr'', hc'⟩
        · rintro ⟨c'', hc'', heq⟩
          have hcc : c'' = c' := emb.injective (heq.trans hc'.symm)
          subst hcc; exact ⟨r', F.eq_some_iff.mpr hc'', hr'⟩

/-- Action of `liftSubPerm emb F` outside `Set.range emb`. -/
theorem liftSubPerm_out {s₁ s₂ : ℕ} (emb : Fin s₁ ↪o Fin s₂) (F : Fin s₁ ≃. Fin s₁)
    (r : Fin s₂) (hr : r ∉ Set.range emb) :
    liftSubPerm emb F r = some r := by
  have hnone : Fin.find? (fun z : Fin s₁ ↦ decide (emb z = r)) = none := by
    cases hf : Fin.find? (fun z : Fin s₁ ↦ decide (emb z = r)) with
    | none => rfl
    | some r' =>
      have := (fin_find?_eq_some_iff_of_unique _ (fun a b ha hb ↦
        emb.injective ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)) r').mp hf
      exact absurd ⟨r', of_decide_eq_true this⟩ hr
  change (match Fin.find? (fun z : Fin s₁ ↦ decide (emb z = r)) with
    | some r' => (F r').map emb | none => some r) = some r
  rw [hnone]

/-- Action of `liftSubPerm emb F` on `emb r'`. -/
theorem liftSubPerm_in {s₁ s₂ : ℕ} (emb : Fin s₁ ↪o Fin s₂) (F : Fin s₁ ≃. Fin s₁)
    (r' : Fin s₁) :
    liftSubPerm emb F (emb r') = (F r').map emb := by
  have hsome : Fin.find? (fun z : Fin s₁ ↦ decide (emb z = emb r')) = some r' :=
    (fin_find?_eq_some_iff_of_unique _ (fun a b ha hb ↦
      emb.injective ((of_decide_eq_true ha).trans (of_decide_eq_true hb).symm)) r').mpr
      (decide_eq_true rfl)
  change (match Fin.find? (fun z : Fin s₁ ↦ decide (emb z = emb r')) with
    | some x => (F x).map emb | none => some (emb r')) = (F r').map emb
  rw [hsome]

/-- Restricted sub-permutation matrix for bucket `t` at level `d` of the LIS binary tree. -/
def lisLevelMat {n : ℕ} (π : Equiv.Perm (Fin n)) (d t : ℕ) :
    Fin (lisLevelPosList π d t).length ≃. Fin (lisLevelPosList π d t).length :=
  let lo := min n (t * 2 ^ d)
  let hi := min n ((t + 1) * 2 ^ d)
  restrictSubPerm (lisLevelEmb π d t)
    (intervalLISMat π lo (hi - lo) (by
      have h1 : lo ≤ hi := min_le_min_left n (Nat.mul_le_mul_right _ (Nat.le_succ t))
      have h2 : hi ≤ n := min_le_left ..
      omega))

/-- Base case (`d = 0`): every bucket `t < n` has size `1` (containing `π.symm t`) and empty
restricted matrix `lisLevelMat π 0 t = ⊥`. -/
theorem lisLevelMat_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (t : Fin n) :
    lisLevelPosList π 0 t.val = [π.symm t] ∧
    ∀ r' : Fin (lisLevelPosList π 0 t.val).length, lisLevelMat π 0 t.val r' = none := by
  have hpos : lisLevelPosList π 0 t.val = [π.symm t] := by
    unfold lisLevelPosList
    have hiff : ∀ r : Fin n,
        decide ((π r).val / 2 ^ 0 = t.val) = decide (r = π.symm t) := fun r ↦ by
      simp only [pow_zero, Nat.div_one]
      by_cases hr : r = π.symm t
      · subst hr; simp
      · have hne : (π r).val ≠ t.val := fun h ↦ hr (by
          have : π r = t := Fin.ext h
          exact (Equiv.eq_symm_apply π).mpr this)
        simp [hr, hne]
    simp_rw [hiff]
    have hsingle : ∀ l : List (Fin n), l.Nodup → π.symm t ∈ l →
        (l.filter fun r ↦ decide (r = π.symm t)) = [π.symm t] := by
      intro l hnd hm
      induction l with
      | nil => simp at hm
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd; rw [List.filter_cons]
        by_cases ha : a = π.symm t
        · simp only [ha, decide_true, ↓reduceIte]
          have hnil : (tl.filter fun r ↦ decide (r = π.symm t)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; simp [show x ≠ π.symm t from fun h ↦ hnd.1 (ha ▸ h ▸ hx)]
          rw [hnil]
        · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm ha))
    exact hsingle (List.finRange n) (List.nodup_finRange n) (List.mem_finRange _)
  refine ⟨hpos, fun r' ↦ ?_⟩
  have hr_eq : lisLevelEmb π 0 t.val r' = π.symm t := by
    have hmem : lisLevelEmb π 0 t.val r' ∈ lisLevelPosList π 0 t.val := List.getElem_mem r'.isLt
    have hmem' : lisLevelEmb π 0 t.val r' ∈ [π.symm t] := hpos ▸ hmem
    exact List.mem_singleton.mp hmem'
  cases h : lisLevelMat π 0 t.val r' with
  | none => rfl
  | some c' =>
    have hc_eq : lisLevelEmb π 0 t.val c' = π.symm t := by
      have hmem : lisLevelEmb π 0 t.val c' ∈ lisLevelPosList π 0 t.val := List.getElem_mem c'.isLt
      have hmem' : lisLevelEmb π 0 t.val c' ∈ [π.symm t] := hpos ▸ hmem
      exact List.mem_singleton.mp hmem'
    have hint := (restrictSubPerm_apply_iff (lisLevelEmb π 0 t.val) _ r' c').mpr h
    rw [hr_eq, hc_eq] at hint
    have hlo : min n (t.val * 2 ^ 0) = t.val := by simp [le_of_lt t.isLt]
    have hhi : min n ((t.val + 1) * 2 ^ 0) = t.val + 1 := by simp [t.isLt]
    have hlen : min n ((t.val + 1) * 2 ^ 0) - min n (t.val * 2 ^ 0) = 1 := by omega
    have hmat : ∀ (lo len : ℕ) (h1 : lo + len ≤ n), lo = t.val → len = 1 →
        intervalLISMat π lo len h1 (π.symm t) = none := by
      intro lo len h1 hlo' hlen'; subst hlo'; subst hlen'
      rw [intervalLISMat_one π t.val h1, elemLISMat_apply]
      have hteq : (⟨t.val, by omega⟩ : Fin n) = t := Fin.ext rfl
      rw [hteq]; simp only [↓reduceIte]
    have hnone := hmat _ _ (by omega) hlo hlen
    rw [hnone] at hint; cases hint

/-- **Inductive tree-merge step (`d → d + 1`)**: for any parent bucket `p` at level `d + 1`,
`lisLevelMat π (d + 1) p` equals the `boxdot` product of the left-lifted child `2 * p` and the
right-lifted child `2 * p + 1` inside `Fin (lisLevelPosList π (d + 1) p).length`. -/
theorem lisLevelMat_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (d p : ℕ)
    (embL : Fin (lisLevelPosList π d (2 * p)).length ↪o Fin (lisLevelPosList π (d + 1) p).length)
    (embR : Fin (lisLevelPosList π d (2 * p + 1)).length ↪o
      Fin (lisLevelPosList π (d + 1) p).length)
    (hL_comp : ∀ i, lisLevelEmb π (d + 1) p (embL i) = lisLevelEmb π d (2 * p) i)
    (hR_comp : ∀ j, lisLevelEmb π (d + 1) p (embR j) = lisLevelEmb π d (2 * p + 1) j) :
    lisLevelMat π (d + 1) p =
      boxdot (liftSubPerm embL (lisLevelMat π d (2 * p)))
        (liftSubPerm embR (lisLevelMat π d (2 * p + 1))) := by
  have hcongr : ∀ {lo₁ lo₂ len₁ len₂ : ℕ} (h1 : lo₁ + len₁ ≤ n) (h2 : lo₂ + len₂ ≤ n),
      lo₁ = lo₂ → len₁ = len₂ → intervalLISMat π lo₁ len₁ h1 = intervalLISMat π lo₂ len₂ h2 :=
    fun _ _ hlo hlen ↦ by subst hlo; subst hlen; rfl
  let lo := min n (p * 2 ^ (d + 1))
  let mid := min n ((2 * p + 1) * 2 ^ d)
  let hi := min n ((p + 1) * 2 ^ (d + 1))
  have hlo_eq : min n ((2 * p) * 2 ^ d) = lo := by
    dsimp only [lo]; congr 1; rw [pow_succ]; ring
  have hhi_eq : min n ((2 * p + 1 + 1) * 2 ^ d) = hi := by
    dsimp only [hi]; congr 1; rw [pow_succ]; ring
  have hlm : lo ≤ mid := min_le_min_left n (by
    rw [pow_succ]; nlinarith [Nat.two_pow_pos d])
  have hmh : mid ≤ hi := min_le_min_left n (by
    rw [pow_succ]; nlinarith [Nat.two_pow_pos d])
  have hlh : lo ≤ hi := le_trans hlm hmh
  have hhi_le : hi ≤ n := min_le_left ..
  let len1 := mid - lo
  let len2 := hi - mid
  have hlen_add : len1 + len2 = hi - lo := by dsimp only [len1, len2]; omega
  have hmid_eq : lo + len1 = mid := by dsimp only [len1]; omega
  have hmh_hi : mid + len2 = hi := by dsimp only [len2]; omega
  let FL := intervalLISMat π lo len1 (by dsimp only [len1]; omega)
  let FR := intervalLISMat π mid len2 (by dsimp only [len2]; omega)
  let FP := intervalLISMat π lo (hi - lo) (by omega)
  have hadd : FP = boxdot FL FR := by
    have h := intervalLISMat_add π lo len1 len2 (by omega)
    have hFR_eq : intervalLISMat π (lo + len1) len2 (by omega) = FR :=
      hcongr _ _ hmid_eq rfl
    have hFP_eq : intervalLISMat π lo (len1 + len2) (by omega) = FP :=
      hcongr _ _ rfl hlen_add
    rw [← hFP_eq, ← h, hFR_eq]
  have hFL_child : intervalLISMat π (min n ((2 * p) * 2 ^ d))
      (min n ((2 * p + 1) * 2 ^ d) - min n ((2 * p) * 2 ^ d)) (by omega) = FL :=
    hcongr _ _ hlo_eq (by dsimp only [len1, mid]; rw [hlo_eq])
  have hFR_child : intervalLISMat π (min n ((2 * p + 1) * 2 ^ d))
      (min n ((2 * p + 1 + 1) * 2 ^ d) - min n ((2 * p + 1) * 2 ^ d)) (by omega) = FR :=
    hcongr _ _ rfl (by dsimp only [len2, mid]; rw [hhi_eq])
  let embP := lisLevelEmb π (d + 1) p
  let AL := liftSubPerm embL (lisLevelMat π d (2 * p))
  let BR := liftSubPerm embR (lisLevelMat π d (2 * p + 1))
  have hFL_out : ∀ r : Fin n, r ∉ Set.range embP → FL r = some r := fun r hr ↦ by
    apply intervalLISMat_eq_some_of_not_mem
    intro hmem; apply hr; rw [mem_range_lisLevelEmb_iff, mem_lisLevelPosList_iff]
    exact ⟨hmem.1, by omega⟩
  have hFR_out : ∀ r : Fin n, r ∉ Set.range embP → FR r = some r := fun r hr ↦ by
    apply intervalLISMat_eq_some_of_not_mem
    intro hmem; apply hr; rw [mem_range_lisLevelEmb_iff, mem_lisLevelPosList_iff]
    exact ⟨le_trans hlm hmem.1, by omega⟩
  have hFL_in : ∀ r' c', FL (embP r') = some (embP c') ↔ AL r' = some c' := by
    intro r' c'
    by_cases hrL : r' ∈ Set.range embL
    · rcases hrL with ⟨i, rfl⟩
      rw [hL_comp i]
      have hAL_eq : AL (embL i) = (lisLevelMat π d (2 * p) i).map embL := liftSubPerm_in embL _ i
      rw [hAL_eq, Option.map_eq_some_iff]
      constructor
      · intro h
        have hc_in : embP c' ∈ Set.range (lisLevelEmb π d (2 * p)) := by
          by_contra hnot
          have hfx := intervalLISMat_eq_some_of_not_mem π lo len1 (by omega) (embP c') (by
            intro hm; apply hnot; rw [mem_range_lisLevelEmb_iff, mem_lisLevelPosList_iff, hlo_eq]
            exact ⟨hm.1, by omega⟩)
          have hEq := FL.inj h hfx
          exact hnot ⟨i, hEq⟩
        rcases hc_in with ⟨j, hj⟩
        have hcj : embL j = c' := embP.injective ((hL_comp j).trans hj)
        refine ⟨j, ?_, hcj⟩
        unfold lisLevelMat
        rw [← restrictSubPerm_apply_iff (lisLevelEmb π d (2 * p)), hFL_child]
        exact hj.symm ▸ h
      · rintro ⟨j, hj, rfl⟩
        rw [hL_comp j]
        unfold lisLevelMat at hj
        have h1 := (restrictSubPerm_apply_iff (lisLevelEmb π d (2 * p)) _ i j).mpr hj
        rwa [hFL_child] at h1
    · rw [liftSubPerm_out embL _ r' hrL]
      have hnotL : embP r' ∉ Set.range (lisLevelEmb π d (2 * p)) := by
        rintro ⟨i, hi⟩; exact hrL ⟨i, embP.injective ((hL_comp i).trans hi)⟩
      have hfx := intervalLISMat_eq_some_of_not_mem π lo len1 (by omega) (embP r') (by
        intro hm; apply hnotL; rw [mem_range_lisLevelEmb_iff, mem_lisLevelPosList_iff, hlo_eq]
        exact ⟨hm.1, by omega⟩)
      rw [hfx]; simp [embP.injective.eq_iff]
  have hFR_in : ∀ r' c', FR (embP r') = some (embP c') ↔ BR r' = some c' := by
    intro r' c'
    by_cases hrR : r' ∈ Set.range embR
    · rcases hrR with ⟨i, rfl⟩
      rw [hR_comp i]
      have hBR_eq : BR (embR i) = (lisLevelMat π d (2 * p + 1) i).map embR :=
        liftSubPerm_in embR _ i
      rw [hBR_eq, Option.map_eq_some_iff]
      constructor
      · intro h
        have hc_in : embP c' ∈ Set.range (lisLevelEmb π d (2 * p + 1)) := by
          by_contra hnot
          have hfx := intervalLISMat_eq_some_of_not_mem π mid len2 (by omega) (embP c') (by
            intro hm; apply hnot; rw [mem_range_lisLevelEmb_iff, mem_lisLevelPosList_iff, hhi_eq]
            exact ⟨hm.1, by omega⟩)
          have hEq := FR.inj h hfx
          exact hnot ⟨i, hEq⟩
        rcases hc_in with ⟨j, hj⟩
        have hcj : embR j = c' := embP.injective ((hR_comp j).trans hj)
        refine ⟨j, ?_, hcj⟩
        unfold lisLevelMat
        rw [← restrictSubPerm_apply_iff (lisLevelEmb π d (2 * p + 1)), hFR_child]
        exact hj.symm ▸ h
      · rintro ⟨j, hj, rfl⟩
        rw [hR_comp j]
        unfold lisLevelMat at hj
        have h1 := (restrictSubPerm_apply_iff (lisLevelEmb π d (2 * p + 1)) _ i j).mpr hj
        rwa [hFR_child] at h1
    · rw [liftSubPerm_out embR _ r' hrR]
      have hnotR : embP r' ∉ Set.range (lisLevelEmb π d (2 * p + 1)) := by
        rintro ⟨i, hi⟩; exact hrR ⟨i, embP.injective ((hR_comp i).trans hi)⟩
      have hfx := intervalLISMat_eq_some_of_not_mem π mid len2 (by omega) (embP r') (by
        intro hm; apply hnotR; rw [mem_range_lisLevelEmb_iff, mem_lisLevelPosList_iff, hhi_eq]
        exact ⟨hm.1, by omega⟩)
      rw [hfx]; simp [embP.injective.eq_iff]
  have hres := boxdot_upperTriangular_restrict embP FL FR AL BR
    (isUpperTriangular_intervalLISMat π lo len1 (by omega))
    (isUpperTriangular_intervalLISMat π mid len2 (by omega))
    hFL_out hFR_out hFL_in hFR_in
  ext r' c'
  change lisLevelMat π (d + 1) p r' = some c' ↔ boxdot AL BR r' = some c'
  unfold lisLevelMat
  rw [← restrictSubPerm_apply_iff embP FP r' c', hadd]
  exact hres.2 r' c'

/-- Top-level base case (`1 ≤ n`, `n ≤ 2 ^ d`): bucket `0` contains all `List.finRange n` and
`lisLevelMat π d 0` recovers `intervalLISMat π 0 n (by omega)`. -/
theorem lisLevelMat_top {n d : ℕ} (hn : 1 ≤ n) (hd : n ≤ 2 ^ d) (π : Equiv.Perm (Fin n)) :
    lisBucketCount n d = 1 ∧
    lisLevelPosList π d 0 = List.finRange n ∧
    ∀ r c : Fin n,
      intervalLISMat π 0 n (by omega) r = some c ↔
        lisLevelMat π d 0 ⟨r.val, by
          have : (lisLevelPosList π d 0).length = n := by
            unfold lisLevelPosList
            have hEq : (List.finRange n).filter (fun x ↦ decide ((π x).val / 2 ^ d = 0)) =
                List.finRange n := List.filter_eq_self.mpr fun x _ ↦
              decide_eq_true (Nat.div_eq_of_lt (lt_of_lt_of_le (π x).isLt hd))
            rw [hEq, List.length_finRange]
          omega⟩ = some ⟨c.val, by
          have : (lisLevelPosList π d 0).length = n := by
            unfold lisLevelPosList
            have hEq : (List.finRange n).filter (fun x ↦ decide ((π x).val / 2 ^ d = 0)) =
                List.finRange n := List.filter_eq_self.mpr fun x _ ↦
              decide_eq_true (Nat.div_eq_of_lt (lt_of_lt_of_le (π x).isLt hd))
            rw [hEq, List.length_finRange]
          omega⟩ := by
  have hbc : lisBucketCount n d = 1 := by
    unfold lisBucketCount
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hdiv : (n - 1) / 2 ^ d = 0 := Nat.div_eq_of_lt (by omega)
    rw [hdiv]
  have hpos : lisLevelPosList π d 0 = List.finRange n := by
    unfold lisLevelPosList
    exact List.filter_eq_self.mpr fun x _ ↦
      decide_eq_true (Nat.div_eq_of_lt (lt_of_lt_of_le (π x).isLt hd))
  refine ⟨hbc, hpos, fun r c ↦ ?_⟩
  have hr_emb :
      lisLevelEmb π d 0 ⟨r.val, by rw [hpos, List.length_finRange]; exact r.isLt⟩ = r := by
    change (lisLevelPosList π d 0)[r.val]'(by rw [hpos, List.length_finRange]; exact r.isLt) = r
    simp [hpos]
  have hc_emb :
      lisLevelEmb π d 0 ⟨c.val, by rw [hpos, List.length_finRange]; exact c.isLt⟩ = c := by
    change (lisLevelPosList π d 0)[c.val]'(by rw [hpos, List.length_finRange]; exact c.isLt) = c
    simp [hpos]
  have hlo : min n (0 * 2 ^ d) = 0 := by simp
  have hhi : min n ((0 + 1) * 2 ^ d) = n := by simp [hd]
  have hmat : intervalLISMat π (min n (0 * 2 ^ d))
      (min n ((0 + 1) * 2 ^ d) - min n (0 * 2 ^ d)) (by omega) =
      intervalLISMat π 0 n (by omega) := by
    have hcongr : ∀ {lo₁ lo₂ len₁ len₂ : ℕ} (h1 : lo₁ + len₁ ≤ n) (h2 : lo₂ + len₂ ≤ n),
        lo₁ = lo₂ → len₁ = len₂ → intervalLISMat π lo₁ len₁ h1 = intervalLISMat π lo₂ len₂ h2 :=
      fun _ _ hlo' hlen' ↦ by subst hlo'; subst hlen'; rfl
    exact hcongr _ _ hlo (by omega)
  unfold lisLevelMat
  rw [← restrictSubPerm_apply_iff (lisLevelEmb π d 0) _ _ _, hr_emb, hc_emb, hmat]

end LISTreeAlgebra

end Papers.arxiv_2404_13486
