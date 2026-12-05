module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wlodek Bryc, "Stationary Distribution of
   open Asymmetric Simple Exclusion Processes on an Interval as a marginal of a two-layer
   ensemble", arXiv:2408.06535, https://arxiv.org/abs/2408.06535, DOI:
   https://doi.org/10.30757/ALEA.v22-04. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06535.Defs
public import Papers.arxiv_2408_06535.OpenASEP
public import Papers.arxiv_2408_06535.QPoly
public import PaperLib.Combinatorics.LatticePath.Motzkin

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Second Proof of Theorem 1 via Motzkin Paths and DEPA Matrices (`arXiv:2408.06535`)

Independent formalization of Section 1.2 (`L480-490`) and Section 3 (`\label{sec:2ndproof}`,
`L1864-1948`) of Wlodek Bryc, *"Stationary distribution of open asymmetric simple exclusion
processes on an interval as a marginal of a two-layer ensemble"* (`arXiv:2408.06535`, ALEA 22,
131-148, 2025), using only `Defs`, `OpenASEP`, and `QPoly` (independent of
`BoundaryIdentities` and `BasicWeight`). Uses standard Lean axioms.

## Main declarations

* `WalkPath`, `card_walkPath`, `nondecreasingWalkOfComposition`, `surjective_pathComposition`,
  `pathComposition_blocks_getElem`: walk space `\calS_L` (`3^L`) and surjection onto compositions.
* `not_bijective_top_rwPath`, `IsCompatibleWalk`, `twoLayerEquivCompatibleWalk`, `horizCount`,
  `card_compatibleTop_eq_two_pow`: Erratum #2 refutation, compatibility bijection, and `2^{H(γ)}`.
* `walkProb`, `condTopProb`, `walkProb_eq_sum_twoLayerProb`,
  `sum_walkProb_mul_condTopProb_eq_twoLayerTopProb`: two-step randomization equivalence.
* `GenMotzkinPath`, `genMotzkinPathEquiv`, `motzkinPathWeight`, `tsum_motzkinPathWeight_shift_eq`,
  `tsum_motzkinPathWeight_eq`, `motzkinTopProb_eq_twoLayerTopProb`: generalized Motzkin paths.
* `depaBasicWeight`, `isBasicWeightSolution_depaBasicWeight`, `theorem1_secondProof_fan`,
  `theorem1_secondProof`: DEPA matrix proof (`a * b < 1`) and extension to all `a, b ≥ 0`.
* `exists_neg_twoLayerWeight_of_b_neg`: sign-change counterexample (`a = 0, b < 0`).
-/

public section

namespace Papers.arxiv_2408_06535

open scoped BigOperators Polynomial

/-! ### 1. Walk paths `\calS_L`, surjectivity onto `Composition (L + 1)`, and empirical measure -/

/-- Set `\calS_L` of nearest-neighbor integer walk paths of length `L` starting at `0`. -/
abbrev WalkPath (L : ℕ) : Type :=
  {γ : Fin (L + 1) → ℤ // γ 0 = 0 ∧ IsNearestNeighborPath γ}

private def motzkinStepDelta : Combinatorics.MotzkinStep → ℤ
  | .up => 1 | .level => 0 | .down => -1

private def deltaToMotzkinStep (d : ℤ) : Combinatorics.MotzkinStep :=
  if d = 1 then .up else if d = 0 then .level else .down

private lemma motzkinStepDelta_deltaToMotzkinStep {d : ℤ} (hd : |d| ≤ 1) :
    motzkinStepDelta (deltaToMotzkinStep d) = d := by
  rw [abs_le] at hd; rcases (show d = 1 ∨ d = 0 ∨ d = -1 by omega) with rfl | rfl | rfl <;> decide

private lemma deltaToMotzkinStep_motzkinStepDelta (s : Combinatorics.MotzkinStep) :
    deltaToMotzkinStep (motzkinStepDelta s) = s := by cases s <;> decide

private def walkOfSteps {L : ℕ} (f : Fin L → Combinatorics.MotzkinStep) (k : Fin (L + 1)) : ℤ :=
  ∑ j : Fin L, if (j : ℕ) < k then motzkinStepDelta (f j) else 0

private lemma walkOfSteps_succ {L : ℕ} (f : Fin L → Combinatorics.MotzkinStep) (i : Fin L) :
    walkOfSteps f i.succ = walkOfSteps f i.castSucc + motzkinStepDelta (f i) := by
  simp only [walkOfSteps, Fin.val_succ, Fin.val_castSucc]
  rw [show motzkinStepDelta (f i) =
    ∑ j : Fin L, if j = i then motzkinStepDelta (f j) else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · have hne : (j : ℕ) ≠ i := fun h ↦ hji (Fin.ext h); split_ifs <;> omega

private lemma eq_walkOfSteps_of_walkPath {L : ℕ} (γ : WalkPath L) (k : Fin (L + 1)) :
    γ.1 k = walkOfSteps (fun i ↦ deltaToMotzkinStep (γ.1 i.succ - γ.1 i.castSucc)) k := by
  induction k using Fin.induction with
  | zero => simp [walkOfSteps, γ.2.1]
  | succ i ih =>
    rw [walkOfSteps_succ, ← ih,
      motzkinStepDelta_deltaToMotzkinStep ((isNearestNeighborPath_iff.mp γ.2.2) i)]; omega

/-- Bijection between `WalkPath L` (`\calS_L`) and `Fin L → Combinatorics.MotzkinStep`. -/
def walkPathEquivSteps (L : ℕ) : WalkPath L ≃ (Fin L → Combinatorics.MotzkinStep) where
  toFun γ i := deltaToMotzkinStep (γ.1 i.succ - γ.1 i.castSucc)
  invFun f := ⟨walkOfSteps f, by simp [walkOfSteps], isNearestNeighborPath_iff.mpr fun i ↦ by
    rw [walkOfSteps_succ, add_sub_cancel_left]; cases f i <;> decide⟩
  left_inv γ := Subtype.ext (funext fun k ↦ (eq_walkOfSteps_of_walkPath γ k).symm)
  right_inv f := by ext i; simp [walkOfSteps_succ, deltaToMotzkinStep_motzkinStepDelta]

instance instFintypeWalkPath (L : ℕ) : Fintype (WalkPath L) :=
  Fintype.ofEquiv (Fin L → Combinatorics.MotzkinStep) (walkPathEquivSteps L).symm

/-- Cardinality `#\calS_L = 3^L` (`main.tex:480`). -/
theorem card_walkPath (L : ℕ) : Fintype.card (WalkPath L) = 3 ^ L := by
  rw [Fintype.card_congr (walkPathEquivSteps L), Fintype.card_fun, Fintype.card_fin,
    show Fintype.card Combinatorics.MotzkinStep = 3 from by decide]

/-- Canonical walk path associated to a two-layer configuration `(τ, ξ)`. -/
def walkPathOfRW {L : ℕ} (τ ξ : Config L) : WalkPath L :=
  ⟨rwPath τ ξ, rwPath_zero τ ξ, isNearestNeighborPath_rwPath τ ξ⟩

@[simp, grind =]
theorem walkPathOfRW_coe {L : ℕ} (τ ξ : Config L) :
    (walkPathOfRW τ ξ).1 = rwPath τ ξ := by rw [walkPathOfRW]

private lemma composition_index_zero {L : ℕ} (σ : Composition (L + 1)) : (σ.index 0 : ℕ) = 0 := by
  by_contra hne
  have hpos := σ.length_pos_of_pos (Nat.succ_pos L); have h1 := σ.one_le_blocks' hpos
  have hle1 := σ.monotone_sizeUpTo (Nat.pos_of_ne_zero hne)
  have hle0 : σ.sizeUpTo (σ.index 0) ≤ (0 : Fin (L + 1)) := σ.sizeUpTo_index_le 0
  have hsz1 := σ.sizeUpTo_succ hpos; rw [σ.sizeUpTo_zero, zero_add, Nat.zero_add] at hsz1
  rw [hsz1] at hle1; change σ.sizeUpTo (σ.index 0) ≤ 0 at hle0; omega

private lemma composition_index_succ_le {L : ℕ} (σ : Composition (L + 1)) (i : Fin L) :
    (σ.index i.succ : ℕ) = (σ.index i.castSucc : ℕ) ∨
      (σ.index i.succ : ℕ) = (σ.index i.castSucc : ℕ) + 1 := by
  have hmono : (σ.index i.castSucc : ℕ) ≤ (σ.index i.succ : ℕ) := by
    by_contra hlt
    have h1 := σ.monotone_sizeUpTo (show (σ.index i.succ : ℕ) + 1 ≤ σ.index i.castSucc by omega)
    have h2 := σ.sizeUpTo_index_le i.castSucc; have h3 := σ.lt_sizeUpTo_index_succ i.succ
    simp only [Fin.val_succ, Fin.val_castSucc] at h2 h3; omega
  have hsucc : (σ.index i.succ : ℕ) ≤ (σ.index i.castSucc : ℕ) + 1 := by
    by_contra hgt
    have hlt_len : (σ.index i.castSucc : ℕ) + 1 < σ.length := by
      have := (σ.index i.succ).isLt; omega
    have h1 := σ.monotone_sizeUpTo
      (show (σ.index i.castSucc : ℕ) + 1 + 1 ≤ σ.index i.succ by omega)
    have h2 := σ.sizeUpTo_index_le i.succ; have h3 := σ.lt_sizeUpTo_index_succ i.castSucc
    have h4 := σ.sizeUpTo_succ hlt_len; have hpos_b := σ.one_le_blocks' hlt_len
    simp only [Fin.val_succ, Fin.val_castSucc] at h2 h3; rw [h4] at h1; omega
  omega

/-- Unique nondecreasing walk path corresponding to a composition `σ` (`main.tex:483-486`). -/
def nondecreasingWalkOfComposition {L : ℕ} (σ : Composition (L + 1)) : WalkPath L :=
  ⟨fun j ↦ (σ.index j : ℤ), by simp [composition_index_zero],
    isNearestNeighborPath_iff.mpr fun i ↦ by
      rw [abs_le]; rcases composition_index_succ_le σ i with h | h <;> omega⟩

theorem nondecreasingWalkOfComposition_apply {L : ℕ} (σ : Composition (L + 1))
    (j : Fin (L + 1)) : (nondecreasingWalkOfComposition σ).1 j = (σ.index j : ℤ) :=
  by rw [nondecreasingWalkOfComposition]

private lemma rwPathMin_nondecreasingWalk {L : ℕ} (σ : Composition (L + 1)) :
    rwPathMin (nondecreasingWalkOfComposition σ).1 = 0 := by
  refine le_antisymm ?_ ?_
  · have h0 := rwPathMin_le (nondecreasingWalkOfComposition σ).1 0
    rwa [(nondecreasingWalkOfComposition σ).2.1] at h0
  · rw [rwPathMin_def]; exact Finset.le_inf' _ _ fun k _ ↦ by
      rw [nondecreasingWalkOfComposition_apply]; exact Int.natCast_nonneg _

private lemma rwPathMax_nondecreasingWalk {L : ℕ} (σ : Composition (L + 1)) :
    rwPathMax (nondecreasingWalkOfComposition σ).1 = ((σ.length - 1 : ℕ) : ℤ) := by
  have hlen_pos : 0 < σ.length := σ.length_pos_of_pos (Nat.succ_pos L)
  have hlast : (σ.index (Fin.last L) : ℕ) = σ.length - 1 := by
    have hle : (σ.index (Fin.last L) : ℕ) ≤ σ.length - 1 :=
      Nat.le_pred_of_lt (σ.index (Fin.last L)).isLt
    suffices hge : σ.length - 1 ≤ (σ.index (Fin.last L) : ℕ) by omega
    by_contra hlt
    have h1 := σ.monotone_sizeUpTo
      (show (σ.index (Fin.last L) : ℕ) + 1 ≤ σ.length - 1 by omega)
    have hlt_len : σ.length - 1 < σ.length := Nat.sub_lt hlen_pos Nat.one_pos
    have h2 := σ.sizeUpTo_succ hlt_len; rw [Nat.sub_add_cancel hlen_pos, σ.sizeUpTo_length] at h2
    have h4 := σ.one_le_blocks' hlt_len; have h5 := σ.lt_sizeUpTo_index_succ (Fin.last L)
    simp only [Fin.val_succ, Fin.val_last] at h5; omega
  refine le_antisymm ?_ ?_
  · rw [rwPathMax_def]; exact Finset.sup'_le _ _ fun k _ ↦ by
      rw [nondecreasingWalkOfComposition_apply]; have hk := (σ.index k).isLt; omega
  · have hle := le_rwPathMax (nondecreasingWalkOfComposition σ).1 (Fin.last L)
    rwa [nondecreasingWalkOfComposition_apply, hlast] at hle

/-- Empirical measure identity (`main.tex:487-490`): the `i`-th part of `σ(γ)` equals
`heightCount γ (min γ + i)`. -/
theorem pathComposition_blocks_getElem {L : ℕ} (γ : WalkPath L) {i : ℕ}
    (hi : i < (pathComposition γ.1 γ.2.2).blocks.length) :
    (pathComposition γ.1 γ.2.2).blocks[i] = heightCount γ.1 (rwPathMin γ.1 + (i : ℤ)) := by
  have hi' : i < (pathBlocks γ.1).length := by simpa [pathComposition_blocks] using hi
  have hir : i < (rwPathMax γ.1 - rwPathMin γ.1).toNat + 1 := by
    simpa [pathBlocks_length] using hi'
  simp only [pathComposition_blocks, pathBlocks_def, List.getElem_map, List.getElem_range]

/-- Recovering `σ` from `nondecreasingWalkOfComposition σ`. -/
theorem pathComposition_nondecreasingWalkOfComposition {L : ℕ} (σ : Composition (L + 1)) :
    pathComposition (nondecreasingWalkOfComposition σ).1
      (nondecreasingWalkOfComposition σ).2.2 = σ := by
  have hlen_pos : 0 < σ.length := σ.length_pos_of_pos (Nat.succ_pos L)
  ext1; refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · have hlen_def : σ.length = σ.blocks.length := rfl
    simp only [pathComposition_blocks, pathBlocks_length, rwPathMax_nondecreasingWalk,
      rwPathMin_nondecreasingWalk, sub_zero, Int.toNat_natCast]; rw [← hlen_def]; omega
  · rw [pathComposition_blocks_getElem _ hi1, rwPathMin_nondecreasingWalk, zero_add,
      heightCount_def]
    have hcard : (Finset.univ.filter fun j : Fin (L + 1) ↦
        (nondecreasingWalkOfComposition σ).1 j = (i : ℤ)) =
        Finset.univ.map (σ.embedding ⟨i, hi2⟩).toEmbedding := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding, nondecreasingWalkOfComposition_apply]
      exact ⟨fun hj ↦ (σ.mem_range_embedding_iff').mpr (Fin.ext (by
          symm; change (σ.index j : ℕ) = i; omega)),
        fun ⟨k, hk⟩ ↦ by
          have hidx : σ.index j = ⟨i, hi2⟩ := by rw [← hk, σ.index_embedding]
          simp [hidx]⟩
    rw [hcard, Finset.card_map, Finset.card_univ, Fintype.card_fin]; rfl

/-- Surjectivity of `γ ↦ σ(γ)` from `WalkPath L` onto `Composition (L + 1)`
(`main.tex:481-486`). -/
theorem surjective_pathComposition (L : ℕ) :
    Function.Surjective (fun γ : WalkPath L ↦ pathComposition γ.1 γ.2.2) :=
  fun σ ↦ ⟨nondecreasingWalkOfComposition σ, pathComposition_nondecreasingWalkOfComposition σ⟩

/-! ### 2. Case 1 Erratum #2 (`L1870`), compatibility bijection, and `H(\gamma)` -/

/-- Cardinality inequality `4^L < 6^L` showing `(τ, ξ) ↦ (τ, γ(τ, ξ))` cannot be surjective onto
`Config L × WalkPath L` for `1 ≤ L`. -/
theorem card_top_rwPath_lt {L : ℕ} (hL : 1 ≤ L) :
    Fintype.card (Config L × Config L) < Fintype.card (Config L × WalkPath L) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_walkPath, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by norm_num) (Nat.pos_iff_ne_zero.mp hL)) (pow_pos (by norm_num) L)

/-- **Refutation of source bijection claim (`main.tex:1870`)**: for every `1 ≤ L`, the mapping
`(τ, ξ) ↦ (τ, γ(τ, ξ))` from `Config L × Config L` to `Config L × WalkPath L` is not
bijective (since `(τ_0 = 0, γ_1 - γ_0 = 1)` is impossible). -/
theorem not_bijective_top_rwPath {L : ℕ} (hL : 1 ≤ L) :
    ¬ Function.Bijective (fun p : Config L × Config L ↦
      (p.1, (⟨rwPath p.1 p.2, rwPath_zero _ _, isNearestNeighborPath_rwPath _ _⟩ :
        WalkPath L))) := by
  intro hbij
  let γ : WalkPath L := ⟨fun k ↦ if (k : ℕ) = 0 then 0 else 1, by simp,
    isNearestNeighborPath_iff.mpr fun i ↦ by rcases i with ⟨i, _⟩; cases i <;> simp⟩
  obtain ⟨⟨τ, ξ⟩, hp⟩ := hbij.2 (fun _ ↦ false, γ)
  have hτ : τ = fun _ ↦ false := congrArg Prod.fst hp
  have hγ : rwPath τ ξ = γ.1 := congrArg (fun x ↦ x.2.1) hp
  let i0 : Fin L := ⟨0, hL⟩; have hsucc := rwPath_succ τ ξ i0
  have h1 : rwPath τ ξ i0.succ = 1 := by rw [hγ]; simp [γ, i0]
  have h0 : rwPath τ ξ i0.castSucc = 0 := by rw [hγ]; simp [γ, i0]
  rw [h1, h0, hτ, bitInt_false] at hsucc; cases hξ0 : ξ i0 <;> simp [hξ0] at hsucc

/-- Sharp compatibility condition between a top-layer configuration `τ` and a walk path `γ`:
every `+1` step forces `τ i = true` and every `-1` step forces `τ i = false`. -/
def IsCompatibleWalk {L : ℕ} (τ : Config L) (γ : WalkPath L) : Prop :=
  ∀ i : Fin L, (γ.1 i.succ - γ.1 i.castSucc = 1 → τ i = true) ∧
    (γ.1 i.succ - γ.1 i.castSucc = -1 → τ i = false)

theorem isCompatibleWalk_def {L : ℕ} (τ : Config L) (γ : WalkPath L) :
    IsCompatibleWalk τ γ = (∀ i : Fin L, (γ.1 i.succ - γ.1 i.castSucc = 1 → τ i = true) ∧
      (γ.1 i.succ - γ.1 i.castSucc = -1 → τ i = false)) := by rw [IsCompatibleWalk]

@[simp, grind =]
theorem isCompatibleWalk_iff {L : ℕ} {τ : Config L} {γ : WalkPath L} :
    IsCompatibleWalk τ γ ↔ ∀ i : Fin L, (γ.1 i.succ - γ.1 i.castSucc = 1 → τ i = true) ∧
      (γ.1 i.succ - γ.1 i.castSucc = -1 → τ i = false) := by rw [IsCompatibleWalk]

instance instDecidableIsCompatibleWalk {L : ℕ} (τ : Config L) (γ : WalkPath L) :
    Decidable (IsCompatibleWalk τ γ) :=
  decidable_of_iff (∀ i : Fin L, (γ.1 i.succ - γ.1 i.castSucc = 1 → τ i = true) ∧
    (γ.1 i.succ - γ.1 i.castSucc = -1 → τ i = false)) isCompatibleWalk_iff.symm

private lemma isCompatibleWalk_walkPathOfRW {L : ℕ} (τ ξ : Config L) :
    IsCompatibleWalk τ (walkPathOfRW τ ξ) := by
  rw [isCompatibleWalk_iff]; intro i; rw [walkPathOfRW_coe, rwPath_succ, add_sub_cancel_left]
  cases hτ : τ i <;> cases hξ : ξ i <;> simp

private def bottomOfCompatibleWalk {L : ℕ} (τ : Config L) (γ : WalkPath L) : Config L :=
  fun i ↦ if γ.1 i.succ = γ.1 i.castSucc then τ i else !(τ i)

private lemma bottomOfCompatibleWalk_walkPathOfRW {L : ℕ} (τ ξ : Config L) :
    bottomOfCompatibleWalk τ (walkPathOfRW τ ξ) = ξ := by
  ext i; dsimp only [bottomOfCompatibleWalk]; split_ifs with h <;>
    (rw [walkPathOfRW_coe, rwPath_succ, add_eq_left] at h;
     cases hτ : τ i <;> cases hξ : ξ i <;> simp_all)

private lemma rwPath_bottomOfCompatibleWalk {L : ℕ} {τ : Config L} {γ : WalkPath L}
    (h : IsCompatibleWalk τ γ) (k : Fin (L + 1)) :
    rwPath τ (bottomOfCompatibleWalk τ γ) k = γ.1 k := by
  induction k using Fin.induction with
  | zero => rw [rwPath_zero, γ.2.1]
  | succ i ih =>
    rw [rwPath_succ, ih]
    rcases abs_le.mp ((isNearestNeighborPath_iff.mp γ.2.2) i) with ⟨hs1, hs2⟩
    have hi := (isCompatibleWalk_iff.mp h) i; dsimp only [bottomOfCompatibleWalk]
    by_cases heq : γ.1 i.succ = γ.1 i.castSucc
    · simp [heq]
    · rcases (show γ.1 i.succ - γ.1 i.castSucc = 1 ∨
          γ.1 i.succ - γ.1 i.castSucc = -1 by omega) with h1 | hm1
      · simp [heq, hi.1 h1]; omega
      · simp [heq, hi.2 hm1]; omega

/-- Sharp bijection replacing the source claim (`main.tex:1870`): `Config L × Config L` is
equivalent to compatible pairs `(τ, γ) ∈ Config L × WalkPath L`. -/
def twoLayerEquivCompatibleWalk (L : ℕ) :
    Config L × Config L ≃ {p : Config L × WalkPath L // IsCompatibleWalk p.1 p.2} where
  toFun p := ⟨(p.1, walkPathOfRW p.1 p.2), isCompatibleWalk_walkPathOfRW p.1 p.2⟩
  invFun q := (q.1.1, bottomOfCompatibleWalk q.1.1 q.1.2)
  left_inv p := Prod.ext rfl (bottomOfCompatibleWalk_walkPathOfRW p.1 p.2)
  right_inv q :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun k ↦ rwPath_bottomOfCompatibleWalk q.2 k)))

theorem twoLayerEquivCompatibleWalk_apply {L : ℕ} (p : Config L × Config L) :
    (twoLayerEquivCompatibleWalk L p).1 = (p.1, walkPathOfRW p.1 p.2) :=
  by rw [twoLayerEquivCompatibleWalk]; rfl

theorem twoLayerEquivCompatibleWalk_symm_apply {L : ℕ}
    (q : {p : Config L × WalkPath L // IsCompatibleWalk p.1 p.2}) :
    (twoLayerEquivCompatibleWalk L).symm q =
      (q.1.1, fun i ↦ if q.1.2.1 i.succ = q.1.2.1 i.castSucc then q.1.1 i else !(q.1.1 i)) := by
  rw [twoLayerEquivCompatibleWalk]; rfl

/-- Number of horizontal steps `H(γ) = #{i : Fin L | γ_{i+1} = γ_i}` (`\eqref{def:H}`). -/
def horizCount {L : ℕ} (γ : Fin (L + 1) → ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin L ↦ γ i.succ = γ i.castSucc).card

theorem horizCount_def {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    horizCount γ = (Finset.univ.filter fun i : Fin L ↦ γ i.succ = γ i.castSucc).card := by
  rw [horizCount]

private def compatibleTopEquivHoriz {L : ℕ} (γ : WalkPath L) :
    {τ : Config L // IsCompatibleWalk τ γ} ≃
      ({i : Fin L // γ.1 i.succ = γ.1 i.castSucc} → Bool) where
  toFun τ i := τ.1 i.1
  invFun f := ⟨fun i ↦ if h : γ.1 i.succ = γ.1 i.castSucc then f ⟨i, h⟩
      else if γ.1 i.succ - γ.1 i.castSucc = 1 then true else false,
    isCompatibleWalk_iff.mpr fun i ↦
      ⟨fun h1 ↦ by simp [show γ.1 i.succ ≠ γ.1 i.castSucc by omega, h1], fun hm1 ↦ by
        simp [show γ.1 i.succ ≠ γ.1 i.castSucc by omega,
          show γ.1 i.succ - γ.1 i.castSucc ≠ 1 by omega]⟩⟩
  left_inv τ := by
    ext i; dsimp only; by_cases h : γ.1 i.succ = γ.1 i.castSucc
    · simp [h]
    · rw [dite_eq_right h]; rcases abs_le.mp ((isNearestNeighborPath_iff.mp γ.2.2) i) with ⟨_, _⟩
      have hi := (isCompatibleWalk_iff.mp τ.2) i
      rcases (show γ.1 i.succ - γ.1 i.castSucc = 1 ∨
          γ.1 i.succ - γ.1 i.castSucc = -1 by omega) with h1 | hm1
      · simp [h1, hi.1 h1]
      · simp [show γ.1 i.succ - γ.1 i.castSucc ≠ 1 by omega, hi.2 hm1]
  right_inv f := by ext i; simp [i.2]

/-- Fiber cardinality `#{τ : Config L | IsCompatibleWalk τ γ} = 2^{H(γ)}` (`\eqref{def:H}`,
`\eqref{taus}`). -/
theorem card_compatibleTop_eq_two_pow {L : ℕ} (γ : WalkPath L) :
    Fintype.card {τ : Config L // IsCompatibleWalk τ γ} = 2 ^ horizCount γ.1 := by
  rw [Fintype.card_congr (compatibleTopEquivHoriz γ), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype, horizCount_def]

/-! ### 3. Two-step randomization (`\eqref{P:gamma}`, `\eqref{taus}`) -/

/-- Path-indexed unnormalized weight `a^{-\min(γ)} b^{γ_L - \min(γ)} w_{σ(γ)}(ab)`. -/
noncomputable def walkWeight (q a b : ℝ) {L : ℕ} (γ : WalkPath L) : ℝ :=
  a ^ (-rwPathMin γ.1).toNat * b ^ (γ.1 (Fin.last L) - rwPathMin γ.1).toNat *
    (wPoly q (pathComposition γ.1 γ.2.2)).eval (a * b)

theorem walkWeight_def (q a b : ℝ) {L : ℕ} (γ : WalkPath L) :
    walkWeight q a b γ = a ^ (-rwPathMin γ.1).toNat *
      b ^ (γ.1 (Fin.last L) - rwPathMin γ.1).toNat *
      (wPoly q (pathComposition γ.1 γ.2.2)).eval (a * b) := by rw [walkWeight]

theorem walkWeight_walkPathOfRW (q a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    walkWeight q a b (walkPathOfRW τ ξ) = twoLayerWeight q a b τ ξ := by
  rw [walkWeight_def, twoLayerWeight_def]
  have hcoe : (walkPathOfRW τ ξ).1 = rwPath τ ξ := walkPathOfRW_coe τ ξ
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by rw [hcoe]) (by rw [hcoe]))
    (congrArg (fun σ ↦ (wPoly q σ).eval (a * b)) (Composition.ext
      (by simp [pathComposition_blocks, twoLayerComposition_blocks, pathBlocks_def])))

/-- Marginal probability law `\PP(γ)` on `\calS_L` (`\eqref{P:gamma}`). -/
noncomputable def walkProb (q a b : ℝ) {L : ℕ} (γ : WalkPath L) : ℝ :=
  (2 : ℝ) ^ horizCount γ.1 * walkWeight q a b γ / partitionFun q a b L

theorem walkProb_def (q a b : ℝ) {L : ℕ} (γ : WalkPath L) :
    walkProb q a b γ = (2 : ℝ) ^ horizCount γ.1 * walkWeight q a b γ / partitionFun q a b L := by
  rw [walkProb]

theorem walkProb_eq_div {q a b : ℝ} (ha : 0 < a) (hb : 0 < b) {L : ℕ} (γ : WalkPath L) :
    walkProb q a b γ =
      ((2 : ℝ) ^ horizCount γ.1 * (b ^ γ.1 (Fin.last L) / (a * b) ^ rwPathMin γ.1 *
        (wPoly q (pathComposition γ.1 γ.2.2)).eval (a * b))) / partitionFun q a b L := by
  rw [walkProb_def, walkWeight_def]; congr 2
  set m : ℤ := rwPathMin γ.1; set e : ℤ := γ.1 (Fin.last L)
  have hm : m ≤ 0 := by have h0 := rwPathMin_le γ.1 0; rwa [γ.2.1] at h0
  have hme : m ≤ e := rwPathMin_le γ.1 (Fin.last L)
  have h1 : (a ^ (-m).toNat : ℝ) = a ^ (0 - m) := by
    rw [zero_sub, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have h2 : (b ^ (e - m).toNat : ℝ) = b ^ (e - m) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [h1, h2, mul_zpow a b m, zpow_sub₀ ha.ne' 0 m, zpow_zero, zpow_sub₀ hb.ne' e m]; ring

/-- Conditional probability `P(τ | γ)` (`\eqref{taus}`): `2^{-H(γ)}` if `IsCompatibleWalk τ γ`,
`0` otherwise. -/
noncomputable def condTopProb {L : ℕ} (γ : WalkPath L) (τ : Config L) : ℝ :=
  if IsCompatibleWalk τ γ then (2 : ℝ) ^ (-(horizCount γ.1 : ℤ)) else 0

theorem condTopProb_def {L : ℕ} (γ : WalkPath L) (τ : Config L) :
    condTopProb γ τ =
      if IsCompatibleWalk τ γ then (2 : ℝ) ^ (-(horizCount γ.1 : ℤ)) else 0 := by rw [condTopProb]

theorem sum_condTopProb {L : ℕ} (γ : WalkPath L) : ∑ τ : Config L, condTopProb γ τ = 1 := by
  simp_rw [condTopProb_def]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, card_compatibleTop_eq_two_pow]; push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

private def compatPairEquivSigma (L : ℕ) :
    {p : Config L × WalkPath L // IsCompatibleWalk p.1 p.2} ≃
      Σ γ : WalkPath L, {τ : Config L // IsCompatibleWalk τ γ} :=
  ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, fun s ↦ ⟨(s.2.1, s.1), s.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def compatWalkOfTopEquiv (L : ℕ) (τ : Config L) :
    Config L ≃ {γ : WalkPath L // IsCompatibleWalk τ γ} where
  toFun ξ := ⟨walkPathOfRW τ ξ, isCompatibleWalk_walkPathOfRW τ ξ⟩
  invFun γ := bottomOfCompatibleWalk τ γ.1
  left_inv ξ := bottomOfCompatibleWalk_walkPathOfRW τ ξ
  right_inv γ := Subtype.ext (Subtype.ext (funext fun k ↦ rwPath_bottomOfCompatibleWalk γ.2 k))

theorem partitionFun_eq_sum_walkWeight (q a b : ℝ) (L : ℕ) :
    partitionFun q a b L = ∑ γ : WalkPath L, (2 : ℝ) ^ horizCount γ.1 * walkWeight q a b γ := by
  rw [partitionFun_def, ← Fintype.sum_prod_type']
  have h1 := Fintype.sum_equiv (twoLayerEquivCompatibleWalk L)
    (fun p : Config L × Config L ↦ twoLayerWeight q a b p.1 p.2)
    (fun q' ↦ walkWeight q a b q'.1.2)
    fun p ↦ by rw [twoLayerEquivCompatibleWalk_apply, walkWeight_walkPathOfRW]
  have h2 := Fintype.sum_equiv (compatPairEquivSigma L)
    (fun p : {p : Config L × WalkPath L // IsCompatibleWalk p.1 p.2} ↦ walkWeight q a b p.1.2)
    (fun s ↦ walkWeight q a b s.1) (fun _ ↦ rfl)
  rw [h1, h2, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun γ _ ↦ ?_; dsimp only
  rw [Finset.sum_const, Finset.card_univ, card_compatibleTop_eq_two_pow, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

private lemma twoLayerWeight_nonneg' {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {L : ℕ} (τ ξ : Config L) : 0 ≤ twoLayerWeight q a b τ ξ := by
  rw [twoLayerWeight_def]
  exact mul_nonneg (mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))
    (wPoly_pos_of_nonneg hq0 hq1 _ (mul_nonneg ha hb)).le

private lemma partitionFun_pos' {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (L : ℕ) : 0 < partitionFun q a b L := by
  rw [partitionFun_def]; let z0 : Config L := fun _ ↦ false
  have hterm0 : 0 < twoLayerWeight q a b z0 z0 := by
    rw [twoLayerWeight_def]
    have hrw : rwPath z0 z0 = 0 := by ext k; simp [rwPath_apply]
    have hmin : rwPathMin (rwPath z0 z0) = 0 := by rw [rwPathMin_def, hrw]; simp
    have hlast : rwPath z0 z0 (Fin.last L) = 0 := by rw [hrw]; rfl
    rw [hmin, hlast, sub_zero, neg_zero, Int.toNat_zero, pow_zero, pow_zero, one_mul, one_mul]
    exact wPoly_pos_of_nonneg hq0 hq1 _ (mul_nonneg ha hb)
  exact hterm0.trans_le
    ((Finset.single_le_sum (fun ξ _ ↦ twoLayerWeight_nonneg' hq0 hq1 ha hb z0 ξ)
      (Finset.mem_univ z0)).trans (Finset.single_le_sum (fun τ _ ↦ Finset.sum_nonneg
        fun ξ _ ↦ twoLayerWeight_nonneg' hq0 hq1 ha hb τ ξ) (Finset.mem_univ z0)))

/-- Fiber sum identity: summing `twoLayerProb` over `(τ, ξ)` with `rwPath τ ξ = γ.1` equals
`walkProb q a b γ` (`\eqref{P:gamma}`). -/
theorem walkProb_eq_sum_twoLayerProb (q a b : ℝ) {L : ℕ} (γ : WalkPath L) :
    (∑ p : Config L × Config L, if rwPath p.1 p.2 = γ.1 then twoLayerProb q a b p.1 p.2 else 0) =
      walkProb q a b γ := by
  have h1 := Fintype.sum_equiv (twoLayerEquivCompatibleWalk L)
    (fun p : Config L × Config L ↦ if rwPath p.1 p.2 = γ.1 then twoLayerProb q a b p.1 p.2 else 0)
    (fun q' ↦ if q'.1.2 = γ then walkWeight q a b γ / partitionFun q a b L else 0) fun p ↦ by
      rw [twoLayerEquivCompatibleWalk_apply]
      have heq : (rwPath p.1 p.2 = γ.1) ↔ (walkPathOfRW p.1 p.2 = γ) :=
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      simp only [heq]; split_ifs with h
      · rw [twoLayerProb_def, ← walkWeight_walkPathOfRW, h]
      · rfl
  have h2 := Fintype.sum_equiv (compatPairEquivSigma L)
    (fun q' : {p : Config L × WalkPath L // IsCompatibleWalk p.1 p.2} ↦
      if q'.1.2 = γ then walkWeight q a b γ / partitionFun q a b L else 0)
    (fun s ↦ if s.1 = γ then walkWeight q a b γ / partitionFun q a b L else 0) (fun _ ↦ rfl)
  rw [h1, h2, Fintype.sum_sigma, Finset.sum_eq_single γ (fun γ' _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, card_compatibleTop_eq_two_pow,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, walkProb_def, mul_div_assoc']

theorem sum_walkProb {q a b : ℝ} {L : ℕ} (hZ : partitionFun q a b L ≠ 0) :
    ∑ γ : WalkPath L, walkProb q a b γ = 1 := by
  simp_rw [walkProb_def, ← Finset.sum_div, ← partitionFun_eq_sum_walkWeight, div_self hZ]

/-- Two-step randomization equivalence (`\eqref{P:gamma}`, `\eqref{taus}`): the `condTopProb`
marginal of `walkProb` equals `twoLayerTopProb`. -/
theorem sum_walkProb_mul_condTopProb_eq_twoLayerTopProb (q a b : ℝ) {L : ℕ} (τ : Config L) :
    ∑ γ : WalkPath L, walkProb q a b γ * condTopProb γ τ = twoLayerTopProb q a b τ := by
  have hterm : ∀ γ : WalkPath L, walkProb q a b γ * condTopProb γ τ =
      if IsCompatibleWalk τ γ then walkWeight q a b γ / partitionFun q a b L else 0 := by
    intro γ; rw [walkProb_def, condTopProb_def]
    by_cases h : IsCompatibleWalk τ γ
    · have hpow : (2 : ℝ) ^ horizCount γ.1 * (2 : ℝ) ^ (-(horizCount γ.1 : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
      simp only [h, ite_true, show (2 : ℝ) ^ horizCount γ.1 * walkWeight q a b γ /
          partitionFun q a b L * (2 : ℝ) ^ (-(horizCount γ.1 : ℤ)) = ((2 : ℝ) ^ horizCount γ.1 *
          (2 : ℝ) ^ (-(horizCount γ.1 : ℤ))) * (walkWeight q a b γ / partitionFun q a b L) by
        ring, hpow, one_mul]
    · simp only [h, ite_false, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter fun γ ↦ IsCompatibleWalk τ γ)
      (p := IsCompatibleWalk τ)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun γ ↦ walkWeight q a b γ / partitionFun q a b L), twoLayerTopProb_def]
  exact (Fintype.sum_equiv (compatWalkOfTopEquiv L τ) _ _ fun ξ ↦ by
    rw [twoLayerProb_def, ← walkWeight_walkPathOfRW]; rfl).symm

/-! ### 4. Generalized Motzkin paths `\calM_L` and shape-sum equivalence (`L1903-1937`) -/

/-- Set `\calM_L` of generalized Motzkin paths `m : Fin (L + 1) → ℕ` with steps in `{0, ±1}`. -/
abbrev GenMotzkinPath (L : ℕ) : Type :=
  {m : Fin (L + 1) → ℕ // ∀ i : Fin L, |(m i.succ : ℤ) - (m i.castSucc : ℤ)| ≤ 1}

private lemma isMotzkinPath_height {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    ∀ i : Fin p, |(ω.height i.succ : ℤ) - (ω.height i.castSucc : ℤ)| ≤ 1 := by
  intro i; have hstep := ω.nextHeight?_height_castSucc i; rw [abs_le]
  cases h : ω.step i with
  | up =>
    rw [h, Combinatorics.MotzkinStep.nextHeight?_up] at hstep
    have := Option.some.inj hstep; omega
  | level =>
    rw [h, Combinatorics.MotzkinStep.nextHeight?_level] at hstep
    have := Option.some.inj hstep; omega
  | down =>
    rw [h, Combinatorics.MotzkinStep.nextHeight?_down] at hstep
    cases h0 : ω.height i.castSucc with
    | zero => simp [h0] at hstep
    | succ k => simp [h0] at hstep; omega

private def toMotzkinPath :
    ∀ {p : ℕ} (f : Fin (p + 1) → ℕ),
      (∀ i : Fin p, |(f i.succ : ℤ) - (f i.castSucc : ℤ)| ≤ 1) →
      Combinatorics.MotzkinPath p (f 0) (f (Fin.last p))
  | 0, f, _ =>
    (congrArg f (Fin.ext rfl) : f 0 = f (Fin.last 0)) ▸ Combinatorics.MotzkinPath.nil (f 0)
  | p + 1, f, hf =>
    let f' : Fin (p + 1) → ℕ := fun k ↦ f k.succ
    let tail := toMotzkinPath f' fun i ↦ hf i.succ
    have hlast : f' (Fin.last p) = f (Fin.last (p + 1)) := rfl
    if hup : f (0 : Fin (p + 1)).succ = f 0 + 1 then
      Combinatorics.MotzkinPath.cons .up
        (by dsimp only; rw [Combinatorics.MotzkinStep.nextHeight?_up, hup]) (hlast ▸ tail)
    else if hlev : f (0 : Fin (p + 1)).succ = f 0 then
      Combinatorics.MotzkinPath.cons .level
        (by dsimp only; rw [Combinatorics.MotzkinStep.nextHeight?_level, hlev]) (hlast ▸ tail)
    else
      have hdown : f 0 = f (0 : Fin (p + 1)).succ + 1 := by
        rcases abs_le.mp (hf 0) with ⟨h1, h2⟩
        simp only [Fin.castSucc_zero] at h1 h2; omega
      Combinatorics.MotzkinPath.cons .down (by
        dsimp only; rw [hdown, Combinatorics.MotzkinStep.nextHeight?_down_succ]) (hlast ▸ tail)

private lemma toMotzkinPath_height :
    ∀ {p : ℕ} (f : Fin (p + 1) → ℕ)
      (hf : ∀ i : Fin p, |(f i.succ : ℤ) - (f i.castSucc : ℤ)| ≤ 1),
      (toMotzkinPath f hf).height = f
  | 0, f, _ => by
    ext k; obtain rfl : k = 0 := Fin.ext (by omega)
    have hlast : f 0 = f (Fin.last 0) := congrArg f (Fin.ext rfl)
    dsimp only [toMotzkinPath]; cases hlast; rfl
  | p + 1, f, hf => by
    dsimp only [toMotzkinPath]; split_ifs <;>
      · ext k; induction k using Fin.cases with
        | zero => rfl
        | succ k => rw [Combinatorics.MotzkinPath.height_cons_succ, toMotzkinPath_height]

private lemma motzkinPath_eq_of_height_eq {p j l : ℕ}
    {ω₁ ω₂ : Combinatorics.MotzkinPath p j l} (h : ω₁.height = ω₂.height) : ω₁ = ω₂ := by
  apply Combinatorics.MotzkinPath.step_injective; ext i
  have h1 := ω₁.nextHeight?_height_castSucc i; have h2 := ω₂.nextHeight?_height_castSucc i
  rw [h] at h1; have hopt := h1.trans h2.symm
  cases ha : ω₁.step i <;> cases hb : ω₂.step i <;>
    simp_all [Combinatorics.MotzkinStep.nextHeight?_down] <;> omega

/-- Canonical bijection bridging `GenMotzkinPath L` (`\calM_L`) with
`Combinatorics.MotzkinPath` from `PaperLib`. -/
def genMotzkinPathEquiv (L : ℕ) :
    GenMotzkinPath L ≃ Σ j l : ℕ, Combinatorics.MotzkinPath L j l where
  toFun m := ⟨m.1 0, m.1 (Fin.last L), toMotzkinPath m.1 m.2⟩
  invFun p := ⟨p.2.2.height, isMotzkinPath_height p.2.2⟩
  left_inv m := Subtype.ext (toMotzkinPath_height m.1 m.2)
  right_inv p := by
    rcases p with ⟨j, l, ω⟩
    have hcast : ∀ (j' l' : ℕ) (hj : j' = j) (hl : l' = l)
        (ω' : Combinatorics.MotzkinPath L j' l'), ω'.height = ω.height →
        (⟨j', l', ω'⟩ : Σ a b : ℕ, Combinatorics.MotzkinPath L a b) = ⟨j, l, ω⟩ := by
      rintro j' l' rfl rfl ω' hω'
      exact congrArg (fun ω'' ↦ (⟨j', l', ω''⟩ : Σ a b : ℕ, _)) (motzkinPath_eq_of_height_eq hω')
    exact hcast _ _ ω.height_zero ω.height_last _ (toMotzkinPath_height _ _)

private def shapeOfMotzkin {L : ℕ} (m : GenMotzkinPath L) : WalkPath L :=
  ⟨fun k ↦ (m.1 k : ℤ) - (m.1 0 : ℤ), by simp,
    isNearestNeighborPath_iff.mpr fun i ↦ by have h := m.2 i; rwa [sub_sub_sub_cancel_right]⟩

private def shiftWalkToMotzkin {L : ℕ} (γ : WalkPath L) (n' : ℕ) : GenMotzkinPath L :=
  ⟨fun k ↦ (γ.1 k - rwPathMin γ.1 + (n' : ℤ)).toNat, fun i ↦ by
    have h1 : 0 ≤ γ.1 i.succ - rwPathMin γ.1 + (n' : ℤ) := by
      have := rwPathMin_le γ.1 i.succ; omega
    have h2 : 0 ≤ γ.1 i.castSucc - rwPathMin γ.1 + (n' : ℤ) := by
      have := rwPathMin_le γ.1 i.castSucc; omega
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
    simpa [sub_sub_sub_cancel_right] using (isNearestNeighborPath_iff.mp γ.2.2) i⟩

private lemma shiftWalkToMotzkin_apply {L : ℕ} (γ : WalkPath L) (n' : ℕ) (k : Fin (L + 1)) :
    ((shiftWalkToMotzkin γ n').1 k : ℤ) = γ.1 k - rwPathMin γ.1 + (n' : ℤ) :=
  Int.toNat_of_nonneg (by have := rwPathMin_le γ.1 k; omega)

private lemma rwPathMin_shapeOfMotzkin {L : ℕ} (m : GenMotzkinPath L) :
    (0 : ℤ) ≤ (m.1 0 : ℤ) + rwPathMin (shapeOfMotzkin m).1 := by
  have hmin : -(m.1 0 : ℤ) ≤ rwPathMin (shapeOfMotzkin m).1 := by
    rw [rwPathMin_def]; exact Finset.le_inf' _ _ fun k _ ↦ by simp [shapeOfMotzkin]
  omega

/-- Shape-and-minimum decomposition `\calM_L ≃ \calS_L × ℕ` (`main.tex:1926-1928`). -/
def genMotzkinPathEquivWalkNat (L : ℕ) : GenMotzkinPath L ≃ WalkPath L × ℕ where
  toFun m := (shapeOfMotzkin m, ((m.1 0 : ℤ) + rwPathMin (shapeOfMotzkin m).1).toNat)
  invFun p := shiftWalkToMotzkin p.1 p.2
  left_inv m := by
    ext k; zify; rw [shiftWalkToMotzkin_apply, Int.toNat_of_nonneg (rwPathMin_shapeOfMotzkin m)]
    simp only [shapeOfMotzkin]; omega
  right_inv p := by
    rcases p with ⟨γ, n'⟩
    have hshape : shapeOfMotzkin (shiftWalkToMotzkin γ n') = γ := by
      ext k; simp only [shapeOfMotzkin, shiftWalkToMotzkin_apply, γ.2.1]; omega
    refine Prod.ext hshape ?_; dsimp only; rw [hshape, shiftWalkToMotzkin_apply, γ.2.1]; omega

/-- Unnormalized weight on generalized Motzkin paths `\calM_L` (`\eqref{Pr(m)}`). -/
noncomputable def motzkinPathWeight (q a b : ℝ) {L : ℕ} (m : GenMotzkinPath L) : ℝ :=
  (2 : ℝ) ^ horizCount (fun k ↦ (m.1 k : ℤ)) * a ^ (m.1 0) * b ^ (m.1 (Fin.last L)) *
    ∏ k : Fin (L + 1), QAnalogue.qInt q (m.1 k + 1)

theorem motzkinPathWeight_def (q a b : ℝ) {L : ℕ} (m : GenMotzkinPath L) :
    motzkinPathWeight q a b m = (2 : ℝ) ^ horizCount (fun k ↦ (m.1 k : ℤ)) * a ^ (m.1 0) *
      b ^ (m.1 (Fin.last L)) * ∏ k : Fin (L + 1), QAnalogue.qInt q (m.1 k + 1) := by
  rw [motzkinPathWeight]

private lemma qInt_nonneg_real {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 ≤ QAnalogue.qInt q n := by
  rw [QAnalogue.qInt_def]; exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hq i

theorem motzkinPathWeight_nonneg {q a b : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {L : ℕ} (m : GenMotzkinPath L) : 0 ≤ motzkinPathWeight q a b m := by
  rw [motzkinPathWeight_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg ha _))
    (pow_nonneg hb _)) (Finset.prod_nonneg fun _ _ ↦ qInt_nonneg_real hq _)

/-- Compatibility between a top-layer configuration `τ` and a generalized Motzkin path `m`
(`L1918-1924`). -/
def IsCompatibleMotzkin {L : ℕ} (τ : Config L) (m : GenMotzkinPath L) : Prop :=
  ∀ i : Fin L, ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = 1 → τ i = true) ∧
    ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = -1 → τ i = false)

theorem isCompatibleMotzkin_def {L : ℕ} (τ : Config L) (m : GenMotzkinPath L) :
    IsCompatibleMotzkin τ m = (∀ i : Fin L,
      ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = 1 → τ i = true) ∧
        ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = -1 → τ i = false)) := by
  rw [IsCompatibleMotzkin]

@[simp, grind =]
theorem isCompatibleMotzkin_iff {L : ℕ} {τ : Config L} {m : GenMotzkinPath L} :
    IsCompatibleMotzkin τ m ↔ ∀ i : Fin L,
      ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = 1 → τ i = true) ∧
        ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = -1 → τ i = false) := by
  rw [IsCompatibleMotzkin]

instance instDecidableIsCompatibleMotzkin {L : ℕ} (τ : Config L) (m : GenMotzkinPath L) :
    Decidable (IsCompatibleMotzkin τ m) :=
  decidable_of_iff (∀ i : Fin L, ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = 1 → τ i = true) ∧
    ((m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = -1 → τ i = false)) isCompatibleMotzkin_iff.symm

/-- Conditional probability `P(τ | m)` (`L1918-1924`). -/
noncomputable def condMotzkinTopProb {L : ℕ} (m : GenMotzkinPath L) (τ : Config L) : ℝ :=
  if IsCompatibleMotzkin τ m then (2 : ℝ) ^ (-(horizCount (fun k ↦ (m.1 k : ℤ)) : ℤ)) else 0

theorem condMotzkinTopProb_def {L : ℕ} (m : GenMotzkinPath L) (τ : Config L) :
    condMotzkinTopProb m τ = if IsCompatibleMotzkin τ m then
      (2 : ℝ) ^ (-(horizCount (fun k ↦ (m.1 k : ℤ)) : ℤ)) else 0 := by rw [condMotzkinTopProb]

private lemma horizCount_shiftWalkToMotzkin {L : ℕ} (γ : WalkPath L) (n' : ℕ) :
    horizCount (fun k ↦ ((shiftWalkToMotzkin γ n').1 k : ℤ)) = horizCount γ.1 := by
  rw [horizCount_def, horizCount_def]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, shiftWalkToMotzkin_apply]
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma isCompatibleMotzkin_shiftWalk_iff {L : ℕ} (τ : Config L) (γ : WalkPath L)
    (n' : ℕ) : IsCompatibleMotzkin τ (shiftWalkToMotzkin γ n') ↔ IsCompatibleWalk τ γ := by
  rw [isCompatibleMotzkin_iff, isCompatibleWalk_iff]; refine forall_congr' fun i ↦ ?_
  rw [show ((shiftWalkToMotzkin γ n').1 i.succ : ℤ) -
      ((shiftWalkToMotzkin γ n').1 i.castSucc : ℤ) = γ.1 i.succ - γ.1 i.castSucc by
    rw [shiftWalkToMotzkin_apply, shiftWalkToMotzkin_apply]; omega]

private lemma condMotzkinTopProb_shiftWalk {L : ℕ} (γ : WalkPath L) (n' : ℕ) (τ : Config L) :
    condMotzkinTopProb ((genMotzkinPathEquivWalkNat L).symm (γ, n')) τ = condTopProb γ τ := by
  change condMotzkinTopProb (shiftWalkToMotzkin γ n') τ = condTopProb γ τ
  rw [condMotzkinTopProb_def, condTopProb_def, horizCount_shiftWalkToMotzkin]
  have heq := isCompatibleMotzkin_shiftWalk_iff τ γ n'
  by_cases h : IsCompatibleWalk τ γ
  · simp only [heq.mpr h, h, ↓reduceIte]
  · simp only [mt heq.mp h, h, ↓reduceIte]

/-- Weight factorization along fixed shape `γ` and shift `n'` (`main.tex:1931-1934`). -/
theorem motzkinPathWeight_shift_eq (q a b : ℝ) {L : ℕ} (γ : WalkPath L) (n' : ℕ) :
    motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm (γ, n')) =
      (2 : ℝ) ^ horizCount γ.1 * a ^ (-rwPathMin γ.1).toNat *
        b ^ (γ.1 (Fin.last L) - rwPathMin γ.1).toNat *
        ((a * b) ^ n' * ∏ j : Fin (pathComposition γ.1 γ.2.2).blocks.length,
          QAnalogue.qInt q (n' + (j : ℕ) + 1) ^ (pathComposition γ.1 γ.2.2).blocks[j]) := by
  change motzkinPathWeight q a b (shiftWalkToMotzkin γ n') = _
  rw [motzkinPathWeight_def, horizCount_shiftWalkToMotzkin]
  have hmin0 : rwPathMin γ.1 ≤ 0 := by have h0 := rwPathMin_le γ.1 0; rwa [γ.2.1] at h0
  have hminL : rwPathMin γ.1 ≤ γ.1 (Fin.last L) := rwPathMin_le γ.1 (Fin.last L)
  have hpow : a ^ ((shiftWalkToMotzkin γ n').1 0) *
      b ^ ((shiftWalkToMotzkin γ n').1 (Fin.last L)) =
      a ^ (-rwPathMin γ.1).toNat * b ^ (γ.1 (Fin.last L) - rwPathMin γ.1).toNat *
        (a * b) ^ n' := by
    rw [show (shiftWalkToMotzkin γ n').1 0 = (-rwPathMin γ.1).toNat + n' by
        zify; rw [shiftWalkToMotzkin_apply, γ.2.1, Int.toNat_of_nonneg (by omega)]; omega,
      show (shiftWalkToMotzkin γ n').1 (Fin.last L) =
        (γ.1 (Fin.last L) - rwPathMin γ.1).toNat + n' by
        zify; rw [shiftWalkToMotzkin_apply, Int.toNat_of_nonneg (by omega)],
      pow_add, pow_add, mul_pow]; ring
  let σ := pathComposition γ.1 γ.2.2
  have hlen : σ.blocks.length = (rwPathMax γ.1 - rwPathMin γ.1).toNat + 1 := by
    simp [σ, pathComposition_blocks, pathBlocks_length]
  let f : Fin (L + 1) → Fin σ.blocks.length := fun k ↦ ⟨(γ.1 k - rwPathMin γ.1).toNat, by
    have h1 := rwPathMin_le γ.1 k; have h2 := le_rwPathMax γ.1 k; rw [hlen]; omega⟩
  have hprod : ∏ k : Fin (L + 1), QAnalogue.qInt q ((shiftWalkToMotzkin γ n').1 k + 1) =
      ∏ j : Fin σ.blocks.length, QAnalogue.qInt q (n' + (j : ℕ) + 1) ^ σ.blocks[j] := by
    rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin (L + 1))) f]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin (L + 1) ↦ f k = j),
        QAnalogue.qInt q ((shiftWalkToMotzkin γ n').1 k + 1) =
          QAnalogue.qInt q (n' + (j : ℕ) + 1) := fun k hk ↦ by
      have hfk : (f k : ℕ) = (j : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hk).2
      have hmink := rwPathMin_le γ.1 k
      rw [show (shiftWalkToMotzkin γ n').1 k = n' + (j : ℕ) by
        zify; rw [shiftWalkToMotzkin_apply]; dsimp only [f] at hfk; omega]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      show σ.blocks[j] = (pathComposition γ.1 γ.2.2).blocks[(j : ℕ)] from rfl,
      pathComposition_blocks_getElem γ j.isLt, heightCount_def]
    congr 1; congr 1; ext k; have hmink := rwPathMin_le γ.1 k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, f]
    exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [mul_assoc ((2 : ℝ) ^ horizCount γ.1), mul_assoc ((2 : ℝ) ^ horizCount γ.1), hpow, hprod]
  ring

private lemma summable_motzkin_fiber {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) {L : ℕ} (γ : WalkPath L) :
    Summable fun n' : ℕ ↦
      motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm (γ, n')) := by
  have hab_abs : |a * b| < 1 := abs_lt.mpr ⟨by nlinarith, hab⟩
  simpa only [motzkinPathWeight_shift_eq] using
    (summable_pow_mul_prod_qInt hq0 hq1 (pathComposition γ.1 γ.2.2) hab_abs).mul_left
      ((2 : ℝ) ^ horizCount γ.1 * a ^ (-rwPathMin γ.1).toNat *
        b ^ (γ.1 (Fin.last L) - rwPathMin γ.1).toNat)

/-- Summability of `motzkinPathWeight` over `\calM_L` when `0 ≤ q < 1`, `0 ≤ a`, `0 ≤ b`, and
`a * b < 1` (`main.tex:1908-1912`). -/
theorem summable_motzkinPathWeight {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (L : ℕ) :
    Summable (motzkinPathWeight q a b (L := L)) := by
  rw [← (genMotzkinPathEquivWalkNat L).symm.summable_iff]
  change Summable fun p : WalkPath L × ℕ ↦
    motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm p)
  have hsum : (fun p : WalkPath L × ℕ ↦
        motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm p)) = fun p ↦
      ∑ γ : WalkPath L, if p.1 = γ then
        motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm p) else 0 := by ext p; simp
  rw [hsum]; refine summable_sum fun γ _ ↦ ?_
  refine ((Prod.mk_right_injective γ).summable_iff fun p hp ↦ ?_).mp (by
    simpa only [Function.comp_def, ↓reduceIte] using summable_motzkin_fiber hq0 hq1 ha hb hab γ)
  have hne : p.1 ≠ γ := fun h ↦ hp ⟨p.2, by ext <;> simp [h]⟩; simp [hne]

theorem tsum_motzkinPathWeight_pos {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (L : ℕ) :
    0 < ∑' m : GenMotzkinPath L, motzkinPathWeight q a b m := by
  let m0 : GenMotzkinPath L := ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
  have hm0 : 0 < motzkinPathWeight q a b m0 := by
    rw [motzkinPathWeight_def]
    simp only [m0, show horizCount (fun k : Fin (L + 1) ↦ ((0 : ℕ) : ℤ)) = L by
      simp [horizCount_def], pow_zero, mul_one]
    exact mul_pos (pow_pos (by norm_num) L)
      (Finset.prod_pos fun _ _ ↦ QCalculus.qInt_pos hq0 (Nat.succ_pos _))
  exact (summable_motzkinPathWeight hq0 hq1 ha hb hab L).tsum_pos
    (motzkinPathWeight_nonneg hq0 ha hb) m0 hm0

private lemma qPochhammer_nonneg_lt_one_pos {q z : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) (n : ℕ) : 0 < QAnalogue.qPochhammer z q n := by
  rw [QAnalogue.qPochhammer_def]; exact Finset.prod_pos fun k _ ↦
    sub_pos.mpr ((mul_le_of_le_one_right hz0 (pow_le_one₀ hq0 hq1.le)).trans_lt hz1)

/-- Shape-sum identity (`main.tex:1929-1936`): summing `motzkinPathWeight` over all shifts
`n' : ℕ` of a fixed shape `γ : WalkPath L`. -/
theorem tsum_motzkinPathWeight_shift_eq {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) {L : ℕ} (γ : WalkPath L) :
    (∑' n' : ℕ, motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm (γ, n'))) =
      (2 : ℝ) ^ horizCount γ.1 * a ^ (-rwPathMin γ.1).toNat *
        b ^ (γ.1 (Fin.last L) - rwPathMin γ.1).toNat *
        ((wPoly q (pathComposition γ.1 γ.2.2)).eval (a * b) /
          QAnalogue.qPochhammer (a * b) q (L + 2)) := by
  have hab_abs : |a * b| < 1 := abs_lt.mpr ⟨by nlinarith, hab⟩
  have hw := wPoly_eval_eq_qPochhammer_mul_tsum hq0 hq1 (pathComposition γ.1 γ.2.2) hab_abs
  have hP : QAnalogue.qPochhammer (a * b) q (L + 2) ≠ 0 :=
    (qPochhammer_nonneg_lt_one_pos hq0 hq1 (mul_nonneg ha hb) hab (L + 2)).ne'
  simp_rw [motzkinPathWeight_shift_eq, tsum_mul_left]; congr 1; rw [eq_div_iff hP, mul_comm, hw]

/-- Total partition-function identity (`main.tex:1936`):
`∑' m : GenMotzkinPath L, motzkinPathWeight q a b m = Z_L(a, b, q) / (ab; q)_{L+2}`. -/
theorem tsum_motzkinPathWeight_eq {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (L : ℕ) :
    (∑' m : GenMotzkinPath L, motzkinPathWeight q a b m) =
      partitionFun q a b L / QAnalogue.qPochhammer (a * b) q (L + 2) := by
  have hs' : Summable (fun p : WalkPath L × ℕ ↦
      motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm p)) :=
    (genMotzkinPathEquivWalkNat L).symm.summable_iff.mpr
      (summable_motzkinPathWeight hq0 hq1 ha hb hab L)
  rw [← (genMotzkinPathEquivWalkNat L).symm.tsum_eq,
    hs'.tsum_prod' (fun γ ↦ summable_motzkin_fiber hq0 hq1 ha hb hab γ), tsum_fintype]
  simp_rw [tsum_motzkinPathWeight_shift_eq hq0 hq1 ha hb hab]
  rw [partitionFun_eq_sum_walkWeight, Finset.sum_div]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [walkWeight_def]; ring

/-- Two-step Barraquand-Le Doussal marginal probability law on `Config L` (`L1915-1925`). -/
noncomputable def motzkinTopProb (q a b : ℝ) {L : ℕ} (τ : Config L) : ℝ :=
  (∑' m : GenMotzkinPath L, motzkinPathWeight q a b m * condMotzkinTopProb m τ) /
    ∑' m : GenMotzkinPath L, motzkinPathWeight q a b m

theorem motzkinTopProb_def (q a b : ℝ) {L : ℕ} (τ : Config L) :
    motzkinTopProb q a b τ =
      (∑' m : GenMotzkinPath L, motzkinPathWeight q a b m * condMotzkinTopProb m τ) /
        ∑' m : GenMotzkinPath L, motzkinPathWeight q a b m := by rw [motzkinTopProb]

private lemma summable_motzkin_mul_cond {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) {L : ℕ} (τ : Config L) :
    Summable fun m : GenMotzkinPath L ↦ motzkinPathWeight q a b m * condMotzkinTopProb m τ := by
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (motzkinPathWeight_nonneg hq0 ha hb m) ?_)
    (fun m ↦ mul_le_of_le_one_right (motzkinPathWeight_nonneg hq0 ha hb m) ?_)
    (summable_motzkinPathWeight hq0 hq1 ha hb hab L)
  · rw [condMotzkinTopProb_def]; split_ifs <;> positivity
  · rw [condMotzkinTopProb_def]; split_ifs
    · rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · exact zero_le_one

/-- Equivalence between `motzkinTopProb` and `twoLayerTopProb` for `a * b < 1` (`L1936-1937`). -/
theorem motzkinTopProb_eq_twoLayerTopProb {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) {L : ℕ} (τ : Config L) :
    motzkinTopProb q a b τ = twoLayerTopProb q a b τ := by
  have hs' : Summable (fun p : WalkPath L × ℕ ↦
      motzkinPathWeight q a b ((genMotzkinPathEquivWalkNat L).symm p) *
        condMotzkinTopProb ((genMotzkinPathEquivWalkNat L).symm p) τ) :=
    (genMotzkinPathEquivWalkNat L).symm.summable_iff.mpr
      (summable_motzkin_mul_cond hq0 hq1 ha hb hab τ)
  have hnum : (∑' m : GenMotzkinPath L, motzkinPathWeight q a b m * condMotzkinTopProb m τ) =
      (∑ γ : WalkPath L, (2 : ℝ) ^ horizCount γ.1 * walkWeight q a b γ * condTopProb γ τ) /
        QAnalogue.qPochhammer (a * b) q (L + 2) := by
    rw [← (genMotzkinPathEquivWalkNat L).symm.tsum_eq,
      hs'.tsum_prod' (fun γ ↦ hs'.comp_injective (Prod.mk_right_injective γ)), tsum_fintype]
    simp_rw [condMotzkinTopProb_shiftWalk, tsum_mul_right,
      tsum_motzkinPathWeight_shift_eq hq0 hq1 ha hb hab]
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [walkWeight_def]; ring
  have hP := qPochhammer_nonneg_lt_one_pos hq0 hq1 (mul_nonneg ha hb) hab (L + 2)
  rw [motzkinTopProb_def, hnum, tsum_motzkinPathWeight_eq hq0 hq1 ha hb hab,
    div_div_div_cancel_right₀ hP.ne', ← sum_walkProb_mul_condTopProb_eq_twoLayerTopProb q a b τ]
  simp_rw [walkProb_def, Finset.sum_div]; refine Finset.sum_congr rfl fun γ _ ↦ by ring

/-! ### 5. Independent DEPA Matrix Proof of Theorem 1 (`L1914-1948`) -/

/-- Enaud-Derrida / Barraquand-Le Doussal DEPA matrix entries `D_{m,n}` (`b = true`) and
`E_{m,n}` (`b = false`) on `ℕ`. -/
noncomputable def depaStep (q : ℝ) (b : Bool) (m n : ℕ) : ℝ :=
  (if b then (if n = m ∨ n = m + 1 then 1 else 0)
    else (if n = m ∨ n + 1 = m then 1 else 0)) * QAnalogue.qInt q (n + 1)

theorem depaStep_def (q : ℝ) (b : Bool) (m n : ℕ) :
    depaStep q b m n = (if b then (if n = m ∨ n = m + 1 then 1 else 0)
      else (if n = m ∨ n + 1 = m then 1 else 0)) * QAnalogue.qInt q (n + 1) := by rw [depaStep]

private lemma depaStep_true_eq (q : ℝ) (m : ℕ) :
    depaStep q true m m = QAnalogue.qInt q (m + 1) := by simp [depaStep_def]

private lemma depaStep_true_succ (q : ℝ) (m : ℕ) :
    depaStep q true m (m + 1) = QAnalogue.qInt q (m + 2) := by simp [depaStep_def]

private lemma depaStep_true_of_ne {q : ℝ} {m n : ℕ} (h1 : n ≠ m) (h2 : n ≠ m + 1) :
    depaStep q true m n = 0 := by simp [depaStep_def, h1, h2]

private lemma depaStep_false_eq (q : ℝ) (m : ℕ) :
    depaStep q false m m = QAnalogue.qInt q (m + 1) := by simp [depaStep_def]

private lemma depaStep_false_succ (q : ℝ) (m : ℕ) :
    depaStep q false (m + 1) m = QAnalogue.qInt q (m + 1) := by simp [depaStep_def]

private lemma depaStep_false_of_ne {q : ℝ} {m n : ℕ} (h1 : n ≠ m) (h2 : n + 1 ≠ m) :
    depaStep q false m n = 0 := by simp [depaStep_def, h1, h2]

/-- DEPA left boundary row vector `⟨W|_m = a^m [m+1]_q`. -/
noncomputable def depaLeft (q a : ℝ) (m : ℕ) : ℝ := a ^ m * QAnalogue.qInt q (m + 1)

theorem depaLeft_def (q a : ℝ) (m : ℕ) :
    depaLeft q a m = a ^ m * QAnalogue.qInt q (m + 1) := by rw [depaLeft]

/-- DEPA right boundary column vector `|V⟩_m = b^m`. -/
noncomputable def depaRight (b : ℝ) (m : ℕ) : ℝ := b ^ m

theorem depaRight_def (b : ℝ) (m : ℕ) : depaRight b m = b ^ m := by rw [depaRight]

private lemma qInt_succ_sub_mul (q : ℝ) (k : ℕ) :
    QAnalogue.qInt q (k + 1) - q * QAnalogue.qInt q k = 1 := by rw [QAnalogue.qInt_succ']; ring

private lemma tsum_eq_sum_range_of_vanish {f : ℕ → ℝ} {N : ℕ} (hf : ∀ k, N ≤ k → f k = 0) :
    ∑' k : ℕ, f k = ∑ k ∈ Finset.range N, f k :=
  tsum_eq_sum fun k hk ↦ hf k (by simpa [Finset.mem_range] using hk)

/-- Left DEPA boundary operator identity `⟨W| (E - q a D) = (1 + a) ⟨W|`. -/
theorem depaLeft_mul_sub_eq (q a : ℝ) (n : ℕ) :
    (∑' m : ℕ, depaLeft q a m * (depaStep q false m n - q * a * depaStep q true m n)) =
      (1 + a) * depaLeft q a n := by
  rw [tsum_eq_sum_range_of_vanish (N := n + 2) fun m hm ↦ by
    rw [depaStep_false_of_ne (by omega) (by omega), depaStep_true_of_ne (by omega) (by omega)]
    ring]
  cases n with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, depaStep_false_eq, depaStep_true_eq,
      depaStep_false_succ, depaStep_true_of_ne (m := 1) (n := 0) (by omega) (by omega)]
    simp only [depaLeft_def, QAnalogue.qInt_succ', QAnalogue.qInt_zero]; norm_num; ring
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : ∑ m ∈ Finset.range k, depaLeft q a m *
        (depaStep q false m (k + 1) - q * a * depaStep q true m (k + 1)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have := Finset.mem_range.mp hm
        rw [depaStep_false_of_ne (by omega) (by omega), depaStep_true_of_ne (by omega) (by omega)]
        ring
    rw [hz, zero_add, depaStep_false_of_ne (m := k) (n := k + 1) (by omega) (by omega),
      depaStep_true_succ, depaStep_false_eq, depaStep_true_eq, depaStep_false_succ,
      depaStep_true_of_ne (m := k + 2) (n := k + 1) (by omega) (by omega)]
    simp only [depaLeft_def, pow_succ a (k + 1), pow_succ a k]
    have hq1 := qInt_succ_sub_mul q (k + 1); have hq2 := qInt_succ_sub_mul q (k + 2)
    linear_combination a ^ k * a * QAnalogue.qInt q (k + 2) * hq1 +
      a ^ k * a * a * QAnalogue.qInt q (k + 2) * hq2

/-- Right DEPA boundary operator identity `(D - q b E) |V⟩ = (1 + b) |V⟩`. -/
theorem sub_mul_depaRight_eq (q b : ℝ) (m : ℕ) :
    (∑' n : ℕ, (depaStep q true m n - q * b * depaStep q false m n) * depaRight b n) =
      (1 + b) * depaRight b m := by
  rw [tsum_eq_sum_range_of_vanish (N := m + 2) fun n hn ↦ by
    rw [depaStep_true_of_ne (by omega) (by omega), depaStep_false_of_ne (by omega) (by omega)]
    ring]
  cases m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, depaStep_true_eq, depaStep_false_eq,
      depaStep_true_succ, depaStep_false_of_ne (m := 0) (n := 1) (by omega) (by omega)]
    simp only [depaRight_def, QAnalogue.qInt_succ', QAnalogue.qInt_zero]; norm_num; ring
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : ∑ n ∈ Finset.range k,
        (depaStep q true (k + 1) n - q * b * depaStep q false (k + 1) n) * depaRight b n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have := Finset.mem_range.mp hn
        rw [depaStep_true_of_ne (by omega) (by omega), depaStep_false_of_ne (by omega) (by omega)]
        ring
    rw [hz, zero_add, depaStep_true_of_ne (m := k + 1) (n := k) (by omega) (by omega),
      depaStep_false_succ, depaStep_true_eq, depaStep_false_eq, depaStep_true_succ,
      depaStep_false_of_ne (m := k + 1) (n := k + 2) (by omega) (by omega)]
    simp only [depaRight_def, pow_succ b (k + 1), pow_succ b k]
    have hq1 := qInt_succ_sub_mul q (k + 1); have hq2 := qInt_succ_sub_mul q (k + 2)
    linear_combination b ^ k * b * hq1 + b ^ k * b * b * hq2

private lemma depa_bulk_vanish {q : ℝ} {m n k : ℕ} (h : m + 2 ≤ n ∨ n + 2 ≤ m) :
    depaStep q true m n * depaStep q false n k -
      q * (depaStep q false m n * depaStep q true n k) = 0 := by
  rw [depaStep_true_of_ne (m := m) (n := n) (by omega) (by omega),
    depaStep_false_of_ne (m := m) (n := n) (by omega) (by omega)]; ring

/-- Bulk DEPA operator identity `D E - q E D = D + E`. -/
theorem depaStep_bulk_eq (q : ℝ) (m k : ℕ) :
    (∑' n : ℕ, (depaStep q true m n * depaStep q false n k -
      q * (depaStep q false m n * depaStep q true n k))) =
      depaStep q false m k + depaStep q true m k := by
  rw [tsum_eq_sum_range_of_vanish (N := m + 2) fun n hn ↦ depa_bulk_vanish (.inl hn)]
  cases m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
    · rw [depaStep_true_eq, depaStep_false_eq, depaStep_true_succ, depaStep_false_succ,
        depaStep_true_of_ne (m := 1) (n := 0) (by omega) (by omega)]
      simp only [QAnalogue.qInt_succ', QAnalogue.qInt_zero]; ring
    · rw [depaStep_true_eq, depaStep_false_eq,
        depaStep_false_of_ne (m := 0) (n := 1) (by omega) (by omega),
        depaStep_true_succ, depaStep_false_eq, depaStep_true_eq]
      simp only [QAnalogue.qInt_succ', QAnalogue.qInt_zero]; ring
    · rw [depaStep_false_of_ne (m := 0) (n := k) (by omega) (by omega),
        depaStep_true_of_ne (m := 0) (n := k) (by omega) (by omega),
        depaStep_false_of_ne (m := 1) (n := k) (by omega) (by omega),
        depaStep_false_of_ne (m := 0) (n := 1) (by omega) (by omega)]; ring
  | succ r =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : ∑ n ∈ Finset.range r, (depaStep q true (r + 1) n * depaStep q false n k -
        q * (depaStep q false (r + 1) n * depaStep q true n k)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ depa_bulk_vanish
        (.inr (by have := Finset.mem_range.mp hn; omega))
    rw [hz, zero_add]
    have hq1 := qInt_succ_sub_mul q (r + 1); have hq2 := qInt_succ_sub_mul q (r + 2)
    rcases (show (k < r ∨ r + 2 < k) ∨ k = r ∨ k = r + 1 ∨ k = r + 2 by omega) with
        hk | hkr | hkr | hkr
    · rw [depaStep_true_of_ne (m := r + 1) (n := r) (by omega) (by omega),
        depaStep_false_of_ne (m := r + 1) (n := r + 2) (by omega) (by omega),
        depaStep_true_of_ne (m := r) (n := k) (by omega) (by omega),
        depaStep_false_of_ne (m := r + 1) (n := k) (by omega) (by omega),
        depaStep_true_of_ne (m := r + 1) (n := k) (by omega) (by omega),
        depaStep_false_of_ne (m := r + 2) (n := k) (by omega) (by omega)]; ring
    · subst k
      rw [depaStep_true_of_ne (m := r + 1) (n := r) (by omega) (by omega),
        depaStep_false_succ (m := r), depaStep_true_eq (m := r), depaStep_false_eq (m := r + 1),
        depaStep_true_eq (m := r + 1),
        depaStep_false_of_ne (m := r + 1) (n := r + 2) (by omega) (by omega),
        depaStep_false_of_ne (m := r + 2) (n := r) (by omega) (by omega)]
      linear_combination QAnalogue.qInt q (r + 1) * hq1
    · subst hkr
      rw [depaStep_true_of_ne (m := r + 1) (n := r) (by omega) (by omega),
        depaStep_false_succ (m := r), depaStep_true_succ (m := r), depaStep_true_eq (m := r + 1),
        depaStep_false_eq (m := r + 1), depaStep_true_succ (m := r + 1),
        depaStep_false_succ (m := r + 1),
        depaStep_false_of_ne (m := r + 1) (n := r + 2) (by omega) (by omega),
        depaStep_true_of_ne (m := r + 2) (n := r + 1) (by omega) (by omega)]
      linear_combination QAnalogue.qInt q (r + 2) * hq1 + QAnalogue.qInt q (r + 2) * hq2
    · subst hkr
      rw [depaStep_false_of_ne (m := r) (n := r + 2) (by omega) (by omega),
        depaStep_true_of_ne (m := r + 1) (n := r) (by omega) (by omega),
        depaStep_true_of_ne (m := r) (n := r + 2) (by omega) (by omega),
        depaStep_true_eq (m := r + 1), depaStep_false_eq (m := r + 1),
        depaStep_false_of_ne (m := r + 1) (n := r + 2) (by omega) (by omega),
        depaStep_true_succ (m := r + 1), depaStep_false_eq (m := r + 2)]
      linear_combination QAnalogue.qInt q (r + 3) * hq2

/-- Path step product along `m : Fin (L + 1) → ℕ`. -/
noncomputable def depaPathProd (q : ℝ) {L : ℕ} (τ : Config L) (m : Fin (L + 1) → ℕ) : ℝ :=
  ∏ i : Fin L, depaStep q (τ i) (m i.castSucc) (m i.succ)

theorem depaPathProd_def (q : ℝ) {L : ℕ} (τ : Config L) (m : Fin (L + 1) → ℕ) :
    depaPathProd q τ m = ∏ i : Fin L, depaStep q (τ i) (m i.castSucc) (m i.succ) := by
  rw [depaPathProd]

/-- Full DEPA path weight `⟨W|_{m_0} (∏_i D/E) |V⟩_{m_L}`. -/
noncomputable def depaTerm (q a b : ℝ) {L : ℕ} (τ : Config L) (m : Fin (L + 1) → ℕ) : ℝ :=
  depaLeft q a (m 0) * depaPathProd q τ m * depaRight b (m (Fin.last L))

theorem depaTerm_def (q a b : ℝ) {L : ℕ} (τ : Config L) (m : Fin (L + 1) → ℕ) :
    depaTerm q a b τ m =
      depaLeft q a (m 0) * depaPathProd q τ m * depaRight b (m (Fin.last L)) := by rw [depaTerm]

/-- Normalized DEPA basic weight function solving `\eqref{pini}`--`\eqref{pbulk}` for `a * b < 1`.
-/
noncomputable def depaBasicWeight (q a b : ℝ) (L : ℕ) (τ : Config L) : ℝ :=
  (∑' m : Fin (L + 1) → ℕ, depaTerm q a b τ m) /
    (∑' n : ℕ, (a * b) ^ n * QAnalogue.qInt q (n + 1))

theorem depaBasicWeight_def (q a b : ℝ) (L : ℕ) (τ : Config L) :
    depaBasicWeight q a b L τ = (∑' m : Fin (L + 1) → ℕ, depaTerm q a b τ m) /
      (∑' n : ℕ, (a * b) ^ n * QAnalogue.qInt q (n + 1)) := by rw [depaBasicWeight]

private lemma depaTerm_eq_motzkin (q a b : ℝ) {L : ℕ} (τ : Config L) (m : GenMotzkinPath L) :
    depaTerm q a b τ m.1 = motzkinPathWeight q a b m * condMotzkinTopProb m τ := by
  rw [depaTerm_def, depaLeft_def, depaPathProd_def, depaRight_def, motzkinPathWeight_def,
    condMotzkinTopProb_def]
  by_cases h : IsCompatibleMotzkin τ m
  · simp only [h, ite_true]
    have hstep : ∀ i : Fin L,
        depaStep q (τ i) (m.1 i.castSucc) (m.1 i.succ) = QAnalogue.qInt q (m.1 i.succ + 1) := by
      intro i; rcases abs_le.mp (m.2 i) with ⟨hs1, hs2⟩
      have hi := (isCompatibleMotzkin_iff.mp h) i
      rcases (show (m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = 1 ∨ (m.1 i.succ : ℤ) -
          (m.1 i.castSucc : ℤ) = 0 ∨ (m.1 i.succ : ℤ) - (m.1 i.castSucc : ℤ) = -1 by omega) with
          h1 | h0 | hm1
      · rw [hi.1 h1, show m.1 i.succ = m.1 i.castSucc + 1 by omega, depaStep_true_succ]
      · rw [show m.1 i.succ = m.1 i.castSucc by omega]
        cases τ i <;> [rw [depaStep_false_eq]; rw [depaStep_true_eq]]
      · rw [hi.2 hm1, show m.1 i.castSucc = m.1 i.succ + 1 by omega, depaStep_false_succ]
    have hpow : (2 : ℝ) ^ horizCount (fun k ↦ (m.1 k : ℤ)) *
        (2 : ℝ) ^ (-(horizCount (fun k ↦ (m.1 k : ℤ)) : ℤ)) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    simp_rw [hstep]
    rw [show a ^ (m.1 0) * QAnalogue.qInt q (m.1 0 + 1) *
        (∏ i : Fin L, QAnalogue.qInt q (m.1 i.succ + 1)) * b ^ (m.1 (Fin.last L)) =
        ((2 : ℝ) ^ horizCount (fun k ↦ (m.1 k : ℤ)) *
          (2 : ℝ) ^ (-(horizCount (fun k ↦ (m.1 k : ℤ)) : ℤ))) *
        (a ^ (m.1 0) * b ^ (m.1 (Fin.last L)) * (QAnalogue.qInt q (m.1 0 + 1) *
          ∏ i : Fin L, QAnalogue.qInt q (m.1 i.succ + 1))) by rw [hpow, one_mul]; ring,
      ← Fin.prod_univ_succ fun k : Fin (L + 1) ↦ QAnalogue.qInt q (m.1 k + 1)]
    ring
  · simp only [h, ite_false, mul_zero]; rw [isCompatibleMotzkin_iff, not_forall] at h
    obtain ⟨i, hi⟩ := h; rw [not_and_or, not_imp, not_imp] at hi
    have hzero : depaStep q (τ i) (m.1 i.castSucc) (m.1 i.succ) = 0 := by
      rcases hi with ⟨h1, hne⟩ | ⟨hm1, hne⟩
      · rw [Bool.eq_false_iff.mpr hne, depaStep_false_of_ne (by omega) (by omega)]
      · rw [Bool.eq_true_of_not_eq_false hne, depaStep_true_of_ne (by omega) (by omega)]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero, zero_mul]

private lemma depaTerm_eq_zero_of_not_mem {q a b : ℝ} {L : ℕ} (τ : Config L) {m : Fin (L + 1) → ℕ}
    (hm : m ∉ Set.range (Subtype.val : GenMotzkinPath L → Fin (L + 1) → ℕ)) :
    depaTerm q a b τ m = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin L, ¬ |(m i.succ : ℤ) - (m i.castSucc : ℤ)| ≤ 1 := by
    by_contra! hall; exact hm ⟨⟨m, hall⟩, rfl⟩
  rw [abs_le] at hi
  have hzero : depaStep q (τ i) (m i.castSucc) (m i.succ) = 0 := by
    cases τ i <;> [exact depaStep_false_of_ne (by omega) (by omega);
      exact depaStep_true_of_ne (by omega) (by omega)]
  rw [depaTerm_def, depaPathProd_def, Finset.prod_eq_zero (Finset.mem_univ i) hzero,
    mul_zero, zero_mul]

private lemma summable_depaTerm {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) {L : ℕ} (τ : Config L) :
    Summable (depaTerm q a b τ) := by
  refine (Subtype.val_injective.summable_iff fun m hm ↦ depaTerm_eq_zero_of_not_mem τ hm).mp ?_
  change Summable fun m : GenMotzkinPath L ↦ depaTerm q a b τ m.1
  simp_rw [depaTerm_eq_motzkin]; exact summable_motzkin_mul_cond hq0 hq1 ha hb hab τ

private lemma tsum_depaTerm_eq_motzkin (q a b : ℝ) {L : ℕ} (τ : Config L) :
    ∑' m : Fin (L + 1) → ℕ, depaTerm q a b τ m =
      ∑' m : GenMotzkinPath L, motzkinPathWeight q a b m * condMotzkinTopProb m τ := by
  rw [← Subtype.val_injective.tsum_eq (f := depaTerm q a b τ)
    fun m hm ↦ by by_contra hmem; exact hm (depaTerm_eq_zero_of_not_mem τ hmem)]
  exact tsum_congr fun m ↦ depaTerm_eq_motzkin q a b τ m

private lemma summable_depa_norm {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) :
    Summable fun n : ℕ ↦ (a * b) ^ n * QAnalogue.qInt q (n + 1) := by
  have hab_abs : |a * b| < 1 := abs_lt.mpr ⟨by nlinarith, hab⟩
  refine (summable_pow_mul_prod_qInt hq0 hq1 (Composition.ones 1) hab_abs).congr fun n ↦ ?_
  rw [Finset.prod_eq_single ⟨0, by simp⟩ (fun j _ hj ↦ absurd (Fin.ext (by
    have := j.isLt; simp at this; omega)) hj) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma tsum_depa_norm_pos {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) :
    0 < ∑' n : ℕ, (a * b) ^ n * QAnalogue.qInt q (n + 1) :=
  (summable_depa_norm hq0 hq1 ha hb hab).tsum_pos (fun n ↦
    mul_nonneg (pow_nonneg (mul_nonneg ha hb) n) (qInt_nonneg_real hq0 (n + 1))) 0 (by simp)

theorem depaBasicWeight_eq_div (q a b : ℝ) (L : ℕ) (τ : Config L) :
    depaBasicWeight q a b L τ =
      (∑' m : GenMotzkinPath L, motzkinPathWeight q a b m * condMotzkinTopProb m τ) /
        ∑' n : ℕ, (a * b) ^ n * QAnalogue.qInt q (n + 1) := by
  rw [depaBasicWeight_def, tsum_depaTerm_eq_motzkin]

theorem sum_depaBasicWeight_eq {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (L : ℕ) :
    ∑ τ : Config L, depaBasicWeight q a b L τ =
      (∑' m : GenMotzkinPath L, motzkinPathWeight q a b m) /
        ∑' n : ℕ, (a * b) ^ n * QAnalogue.qInt q (n + 1) := by
  simp_rw [depaBasicWeight_eq_div, ← Finset.sum_div]; congr 1
  rw [← Summable.tsum_finsetSum fun τ _ ↦ summable_motzkin_mul_cond hq0 hq1 ha hb hab τ]
  refine tsum_congr fun m ↦ ?_; rw [← Finset.mul_sum]
  obtain ⟨⟨γ, n'⟩, hm⟩ := (genMotzkinPathEquivWalkNat L).symm.surjective m; subst hm
  rw [show ∑ τ : Config L, condMotzkinTopProb ((genMotzkinPathEquivWalkNat L).symm (γ, n')) τ =
    1 by simp_rw [condMotzkinTopProb_shiftWalk]; exact sum_condTopProb γ, mul_one]

private lemma depaWeight_zero (q a b : ℝ) (τ : Config 0) :
    ∑' m : Fin 1 → ℕ, depaTerm q a b τ m = ∑' n : ℕ, (a * b) ^ n * QAnalogue.qInt q (n + 1) := by
  let e : ℕ ≃ (Fin 1 → ℕ) := ⟨fun n _ ↦ n, fun m ↦ m 0, fun _ ↦ rfl,
    fun m ↦ funext fun k ↦ congrArg m (Fin.ext (by omega))⟩
  rw [← e.tsum_eq]; refine tsum_congr fun n ↦ ?_
  simp only [depaTerm_def, depaLeft_def, depaPathProd_def, depaRight_def, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one, mul_pow, show e n 0 = n from rfl,
    show e n (Fin.last 0) = n from rfl]; ring

private lemma depaWeight_cons (q a b : ℝ) {L : ℕ} (x : Bool) (τ : Config L)
    (m' : Fin (L + 1) → ℕ) (n₀ : ℕ) :
    depaTerm q a b (Fin.cons x τ) (Fin.cons n₀ m') =
      (depaLeft q a n₀ * depaStep q x n₀ (m' 0)) *
        (depaPathProd q τ m' * depaRight b (m' (Fin.last L))) := by
  rw [depaTerm_def, depaPathProd_def, Fin.prod_univ_succ, depaPathProd_def]
  change depaLeft q a n₀ * (depaStep q x n₀ (m' 0) * ∏ i : Fin L, depaStep q (τ i) (m' i.castSucc)
    (m' i.succ)) * depaRight b (m' (Fin.last L)) = _
  ring

private lemma depaWeight_snoc (q a b : ℝ) {L : ℕ} (τ : Config L) (x : Bool)
    (m' : Fin (L + 1) → ℕ) (nL : ℕ) :
    depaTerm q a b (Fin.snoc τ x) (Fin.snoc m' nL) =
      (depaLeft q a (m' 0) * depaPathProd q τ m') *
        (depaStep q x (m' (Fin.last L)) nL * depaRight b nL) := by
  rw [depaTerm_def]
  have hprod : depaPathProd q (Fin.snoc τ x) (Fin.snoc m' nL) =
      depaPathProd q τ m' * depaStep q x (m' (Fin.last L)) nL := by
    rw [depaPathProd_def, Fin.prod_univ_castSucc, depaPathProd_def]; congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    · rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
  rw [show (Fin.snoc m' nL : Fin (L + 2) → ℕ) 0 = m' 0 by simp, Fin.snoc_last, hprod]; ring

private lemma insertNth_lt {N : ℕ} (p : Fin (N + 2)) (n : ℕ) (m' : Fin (N + 1) → ℕ)
    {k : Fin (N + 2)} (hk : k.1 < p.1) :
    Fin.insertNth (α := fun _ ↦ ℕ) p n m' k = m' ⟨k.1, by omega⟩ := by
  have hs : p.succAbove ⟨k.1, by omega⟩ = k := by
    ext; simp only [Fin.succAbove]; split_ifs with h
    · simp only [Fin.val_castSucc]
    · rw [Fin.lt_def, Fin.val_castSucc] at h; dsimp only at h; simp only [Fin.val_succ]; omega
  conv_lhs => rw [← hs]; exact Fin.insertNth_apply_succAbove _ _ _ _

private lemma insertNth_gt {N : ℕ} (p : Fin (N + 2)) (n : ℕ) (m' : Fin (N + 1) → ℕ)
    {k : Fin (N + 2)} (hk : p.1 < k.1) :
    Fin.insertNth (α := fun _ ↦ ℕ) p n m' k = m' ⟨k.1 - 1, by have := k.isLt; omega⟩ := by
  have hs : p.succAbove ⟨k.1 - 1, by have := k.isLt; omega⟩ = k := by
    ext; simp only [Fin.succAbove]; split_ifs with h
    · rw [Fin.lt_def, Fin.val_castSucc] at h; dsimp only at h; simp only [Fin.val_castSucc]; omega
    · simp only [Fin.val_succ]; omega
  conv_lhs => rw [← hs]; exact Fin.insertNth_apply_succAbove _ _ _ _

private noncomputable def depaLeftProd (q : ℝ) {L₁ L₂ : ℕ} (τ₁ : Config L₁)
    (m' : Fin (L₁ + (L₂ + 1) + 1) → ℕ) : ℝ :=
  ∏ i : Fin L₁, depaStep q (τ₁ i) (m' ⟨i.1, by omega⟩) (m' ⟨i.1 + 1, by omega⟩)

private noncomputable def depaRightProd (q : ℝ) {L₁ L₂ : ℕ} (τ₂ : Config L₂)
    (m' : Fin (L₁ + (L₂ + 1) + 1) → ℕ) : ℝ :=
  ∏ j : Fin L₂, depaStep q (τ₂ j) (m' ⟨L₁ + 1 + j.1, by omega⟩) (m' ⟨L₁ + 2 + j.1, by omega⟩)

private lemma depaPathProd_insertNth (q a b : ℝ) {L₁ L₂ : ℕ} (τ₁ : Config L₁) (b₁ b₂ : Bool)
    (τ₂ : Config L₂) (m' : Fin (L₁ + (L₂ + 1) + 1) → ℕ) (n : ℕ) :
    let p : Fin (L₁ + (L₂ + 2) + 1) := ⟨L₁ + 1, by omega⟩
    depaTerm q a b (Fin.append τ₁ (Fin.cons b₁ (Fin.cons b₂ τ₂)))
        (Fin.insertNth (α := fun _ ↦ ℕ) p n m') =
      depaLeft q a (m' 0) * (depaLeftProd q τ₁ m' * depaRightProd q τ₂ m') *
        depaRight b (m' (Fin.last (L₁ + (L₂ + 1)))) *
        (depaStep q b₁ (m' ⟨L₁, by omega⟩) n * depaStep q b₂ n (m' ⟨L₁ + 1, by omega⟩)) := by
  intro p
  have h0 : Fin.insertNth (α := fun _ ↦ ℕ) p n m' 0 = m' 0 :=
    insertNth_lt p n m' (by simp [p])
  have hlast : Fin.insertNth (α := fun _ ↦ ℕ) p n m' (Fin.last (L₁ + (L₂ + 2))) =
      m' (Fin.last (L₁ + (L₂ + 1))) :=
    insertNth_gt p n m' (by dsimp only [p]; simp only [Fin.val_last]; omega)
  rw [depaTerm_def, depaPathProd_def, h0, hlast, Fin.prod_univ_add (a := L₁) (b := L₂ + 2)]
  have hleft : (∏ i : Fin L₁, depaStep q
        (Fin.append τ₁ (Fin.cons b₁ (Fin.cons b₂ τ₂)) (Fin.castAdd (L₂ + 2) i))
        (Fin.insertNth (α := fun _ ↦ ℕ) p n m' (Fin.castAdd (L₂ + 2) i).castSucc)
        (Fin.insertNth (α := fun _ ↦ ℕ) p n m' (Fin.castAdd (L₂ + 2) i).succ)) =
      depaLeftProd q τ₁ m' := Finset.prod_congr rfl fun i _ ↦ by
    rw [Fin.append_left, insertNth_lt p n m' (by simp [p]),
      insertNth_lt p n m' (by simp [p])]
    rfl
  have hright : (∏ j : Fin (L₂ + 2), depaStep q
        (Fin.append τ₁ (Fin.cons b₁ (Fin.cons b₂ τ₂)) (Fin.natAdd L₁ j))
        (Fin.insertNth (α := fun _ ↦ ℕ) p n m' (Fin.natAdd L₁ j).castSucc)
        (Fin.insertNth (α := fun _ ↦ ℕ) p n m' (Fin.natAdd L₁ j).succ)) =
      (depaStep q b₁ (m' ⟨L₁, by omega⟩) n * depaStep q b₂ n (m' ⟨L₁ + 1, by omega⟩)) *
        depaRightProd q τ₂ m' := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]; congr 1
    · congr 1
      · rw [Fin.append_right, insertNth_lt p n m' (by simp [p]),
          show (Fin.natAdd L₁ (0 : Fin (L₂ + 2))).succ = p from Fin.ext (by simp [p]),
          Fin.insertNth_apply_same]; rfl
      · have hk0 : p.1 < ((Fin.natAdd L₁ (0 : Fin (L₂ + 1)).succ).succ).1 := by
          dsimp only [p]; simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_zero]; omega
        rw [Fin.append_right,
          show (Fin.natAdd L₁ (0 : Fin (L₂ + 1)).succ).castSucc = p from Fin.ext (by simp [p]),
          Fin.insertNth_apply_same, insertNth_gt p n m' hk0]
        simp only [Fin.cons_succ, Fin.cons_zero]
        exact congrArg (depaStep q b₂ n) (congrArg m' (Fin.ext (by simp)))
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hk1 : p.1 < ((Fin.natAdd L₁ j.succ.succ).castSucc).1 := by
        dsimp only [p]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd]; omega
      have hk2 : p.1 < ((Fin.natAdd L₁ j.succ.succ).succ).1 := by
        dsimp only [p]; simp only [Fin.val_succ, Fin.val_natAdd]; omega
      rw [Fin.append_right, insertNth_gt p n m' hk1, insertNth_gt p n m' hk2]
      simp only [Fin.cons_succ]
      exact congr_arg₂ (depaStep q (τ₂ j))
        (congrArg m' (Fin.ext (by simp; omega))) (congrArg m' (Fin.ext (by simp; omega)))
  rw [hleft, hright]; ring

private lemma depaPathProd_single (q a b : ℝ) {L₁ L₂ : ℕ} (τ₁ : Config L₁) (b₀ : Bool)
    (τ₂ : Config L₂) (m' : Fin (L₁ + (L₂ + 1) + 1) → ℕ) :
    depaTerm q a b (Fin.append τ₁ (Fin.cons b₀ τ₂)) m' =
      depaLeft q a (m' 0) * (depaLeftProd q τ₁ m' * depaRightProd q τ₂ m') *
        depaRight b (m' (Fin.last (L₁ + (L₂ + 1)))) *
        depaStep q b₀ (m' ⟨L₁, by omega⟩) (m' ⟨L₁ + 1, by omega⟩) := by
  rw [depaTerm_def, depaPathProd_def, Fin.prod_univ_add (a := L₁) (b := L₂ + 1)]
  have hleft : (∏ i : Fin L₁, depaStep q (Fin.append τ₁ (Fin.cons b₀ τ₂) (Fin.castAdd (L₂ + 1) i))
        (m' (Fin.castAdd (L₂ + 1) i).castSucc) (m' (Fin.castAdd (L₂ + 1) i).succ)) =
      depaLeftProd q τ₁ m' := Finset.prod_congr rfl fun i _ ↦ by rw [Fin.append_left]; rfl
  have hright : (∏ j : Fin (L₂ + 1), depaStep q (Fin.append τ₁ (Fin.cons b₀ τ₂) (Fin.natAdd L₁ j))
        (m' (Fin.natAdd L₁ j).castSucc) (m' (Fin.natAdd L₁ j).succ)) =
      depaStep q b₀ (m' ⟨L₁, by omega⟩) (m' ⟨L₁ + 1, by omega⟩) * depaRightProd q τ₂ m' := by
    rw [Fin.prod_univ_succ]; congr 1
    · rw [Fin.append_right]; rfl
    · refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [Fin.append_right]
      exact congr_arg₂ (depaStep q (τ₂ j))
        (congrArg m' (Fin.ext (by simp; omega))) (congrArg m' (Fin.ext (by simp; omega)))
  rw [hleft, hright]; ring

private lemma tsum_prod_sub_left {α β : Type*} (f g : α × β → ℝ) (c : ℝ)
    (hf : Summable f) (hg : Summable g) :
    (∑' p, f p) - c * (∑' p, g p) = ∑' a : α, ∑' b : β, (f (a, b) - c * g (a, b)) := by
  rw [← tsum_mul_left, ← hf.tsum_sub (hg.mul_left c), (hf.sub (hg.mul_left c)).tsum_prod' fun a ↦
    (hf.comp_injective (Prod.mk_right_injective a)).sub
      ((hg.comp_injective (Prod.mk_right_injective a)).mul_left c)]

private lemma depaBasicWeight_cons {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * b < 1) (L : ℕ) (τ : Config L) :
    depaBasicWeight q a b (L + 1) (Fin.cons false τ) -
      q * a * depaBasicWeight q a b (L + 1) (Fin.cons true τ) =
      (1 + a) * depaBasicWeight q a b L τ := by
  simp_rw [depaBasicWeight_def]; rw [mul_div_assoc', mul_div_assoc', div_sub_div_same]; congr 1
  let e : (Fin (L + 1) → ℕ) × ℕ ≃ (Fin (L + 2) → ℕ) :=
    (Equiv.prodComm (Fin (L + 1) → ℕ) ℕ).trans (Fin.consEquiv (fun _ ↦ ℕ))
  have he : ∀ m' n₀, e (m', n₀) = Fin.cons n₀ m' := fun _ _ ↦ by simp [e]
  have hsF := (e.summable_iff).mpr (summable_depaTerm hq0 hq1 ha hb hab (Fin.cons false τ))
  have hsT := (e.summable_iff).mpr (summable_depaTerm hq0 hq1 ha hb hab (Fin.cons true τ))
  have hs0 := summable_depaTerm hq0 hq1 ha hb hab τ
  dsimp only [Function.comp_def] at hsF hsT
  rw [← e.tsum_eq, ← e.tsum_eq, tsum_prod_sub_left _ _ (q * a) hsF hsT, ← hs0.tsum_mul_left]
  refine tsum_congr fun m' ↦ ?_
  have hinner : ∀ n₀ : ℕ, depaTerm q a b (Fin.cons false τ) (e (m', n₀)) -
        q * a * depaTerm q a b (Fin.cons true τ) (e (m', n₀)) =
      (depaLeft q a n₀ * (depaStep q false n₀ (m' 0) - q * a * depaStep q true n₀ (m' 0))) *
        (depaPathProd q τ m' * depaRight b (m' (Fin.last L))) := fun n₀ ↦ by
    rw [he, depaWeight_cons, depaWeight_cons]; ring
  rw [tsum_congr hinner, tsum_mul_right, depaLeft_mul_sub_eq, depaTerm_def]; ring

private lemma depaBasicWeight_snoc {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * b < 1) (L : ℕ) (τ : Config L) :
    depaBasicWeight q a b (L + 1) (Fin.snoc τ true) -
      q * b * depaBasicWeight q a b (L + 1) (Fin.snoc τ false) =
      (1 + b) * depaBasicWeight q a b L τ := by
  simp_rw [depaBasicWeight_def]; rw [mul_div_assoc', mul_div_assoc', div_sub_div_same]; congr 1
  let e : (Fin (L + 1) → ℕ) × ℕ ≃ (Fin (L + 2) → ℕ) :=
    (Equiv.prodComm (Fin (L + 1) → ℕ) ℕ).trans (Fin.snocEquiv (fun _ ↦ ℕ))
  have he : ∀ m' nL, e (m', nL) = Fin.snoc m' nL := fun _ _ ↦ by simp [e]
  have hsT := (e.summable_iff).mpr (summable_depaTerm hq0 hq1 ha hb hab (Fin.snoc τ true))
  have hsF := (e.summable_iff).mpr (summable_depaTerm hq0 hq1 ha hb hab (Fin.snoc τ false))
  have hs0 := summable_depaTerm hq0 hq1 ha hb hab τ
  dsimp only [Function.comp_def] at hsT hsF
  rw [← e.tsum_eq, ← e.tsum_eq, tsum_prod_sub_left _ _ (q * b) hsT hsF, ← hs0.tsum_mul_left]
  refine tsum_congr fun m' ↦ ?_
  have hinner : ∀ nL : ℕ, depaTerm q a b (Fin.snoc τ true) (e (m', nL)) -
        q * b * depaTerm q a b (Fin.snoc τ false) (e (m', nL)) =
      (depaLeft q a (m' 0) * depaPathProd q τ m') * ((depaStep q true (m' (Fin.last L)) nL -
        q * b * depaStep q false (m' (Fin.last L)) nL) * depaRight b nL) := fun nL ↦ by
    rw [he, depaWeight_snoc, depaWeight_snoc]; ring
  rw [tsum_congr hinner, tsum_mul_left, sub_mul_depaRight_eq, depaTerm_def]; ring

private lemma depaBasicWeight_bulk {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a * b < 1) (L₁ L₂ : ℕ) (τ₁ : Config L₁) (τ₂ : Config L₂) :
    depaBasicWeight q a b (L₁ + (L₂ + 2)) (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))) -
      q * depaBasicWeight q a b (L₁ + (L₂ + 2))
        (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂))) =
      depaBasicWeight q a b (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons false τ₂)) +
        depaBasicWeight q a b (L₁ + (L₂ + 1)) (Fin.append τ₁ (Fin.cons true τ₂)) := by
  simp_rw [depaBasicWeight_def]; rw [mul_div_assoc', div_sub_div_same, ← add_div]; congr 1
  let p : Fin (L₁ + (L₂ + 2) + 1) := ⟨L₁ + 1, by omega⟩
  let e : (Fin (L₁ + (L₂ + 1) + 1) → ℕ) × ℕ ≃ (Fin (L₁ + (L₂ + 2) + 1) → ℕ) :=
    (Equiv.prodComm (Fin (L₁ + (L₂ + 1) + 1) → ℕ) ℕ).trans (Fin.insertNthEquiv (fun _ ↦ ℕ) p)
  have he : ∀ m' n, e (m', n) = Fin.insertNth (α := fun _ ↦ ℕ) p n m' := fun _ _ ↦ by simp [e]
  have hs10 := (e.summable_iff).mpr (summable_depaTerm hq0 hq1 ha hb hab
    (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))))
  have hs01 := (e.summable_iff).mpr (summable_depaTerm hq0 hq1 ha hb hab
    (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂))))
  have hs0 := summable_depaTerm hq0 hq1 ha hb hab (Fin.append τ₁ (Fin.cons false τ₂))
  have hs1 := summable_depaTerm hq0 hq1 ha hb hab (Fin.append τ₁ (Fin.cons true τ₂))
  dsimp only [Function.comp_def] at hs10 hs01
  rw [← e.tsum_eq, ← e.tsum_eq, tsum_prod_sub_left _ _ q hs10 hs01, ← (hs0.tsum_add hs1)]
  refine tsum_congr fun m' ↦ ?_
  set u := m' ⟨L₁, by omega⟩; set v := m' ⟨L₁ + 1, by omega⟩
  set pref : ℝ := depaLeft q a (m' 0) * (depaLeftProd q τ₁ m' * depaRightProd q τ₂ m') *
    depaRight b (m' (Fin.last (L₁ + (L₂ + 1))))
  have hinner : ∀ n : ℕ,
      depaTerm q a b (Fin.append τ₁ (Fin.cons true (Fin.cons false τ₂))) (e (m', n)) -
        q * depaTerm q a b (Fin.append τ₁ (Fin.cons false (Fin.cons true τ₂))) (e (m', n)) =
      pref * (depaStep q true u n * depaStep q false n v -
        q * (depaStep q false u n * depaStep q true n v)) := fun n ↦ by
    rw [he, depaPathProd_insertNth, depaPathProd_insertNth]; dsimp only [pref, u, v]; ring
  rw [tsum_congr hinner, tsum_mul_left, depaStep_bulk_eq, mul_add,
    depaPathProd_single q a b τ₁ false τ₂ m', depaPathProd_single q a b τ₁ true τ₂ m']

/-- `depaBasicWeight q a b` satisfies the four basic weight equations `\eqref{pini}`--
`\eqref{pbulk}` when `0 ≤ q < 1`, `0 ≤ a`, `0 ≤ b`, and `a * b < 1`. -/
theorem isBasicWeightSolution_depaBasicWeight {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) :
    IsBasicWeightSolution q a b (depaBasicWeight q a b) := by
  have hC : (∑' n : ℕ, (a * b) ^ n * QAnalogue.qInt q (n + 1)) ≠ 0 :=
    (tsum_depa_norm_pos hq0 hq1 ha hb hab).ne'
  rw [isBasicWeightSolution_iff]
  exact ⟨fun τ ↦ by rw [depaBasicWeight_def, depaWeight_zero, div_self hC],
    depaBasicWeight_cons hq0 hq1 ha hb hab, depaBasicWeight_snoc hq0 hq1 ha hb hab,
    depaBasicWeight_bulk hq0 hq1 ha hb hab⟩

/-- Second proof of Theorem 1 in the fan region `a * b < 1` (`L1937`) in Liggett coordinates. -/
theorem theorem1_secondProof_fan_liggett (L : ℕ) {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1) (τ : Config L) :
    openASEPStationary L q (1 + a)⁻¹ (1 + b)⁻¹
      (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ = twoLayerTopProb q a b τ := by
  have hvec := vecMul_openASEPGenerator_eq_zero_of_isBasicWeight
    (by linarith : 1 + a ≠ 0) (by linarith : 1 + b ≠ 0)
    (isBasicWeightSolution_depaBasicWeight hq0 hq1 ha hb hab) L
  have hsum_eq := sum_depaBasicWeight_eq hq0 hq1 ha hb hab L
  have hC_pos := tsum_depa_norm_pos hq0 hq1 ha hb hab
  have hsum_ne : ∑ σ : Config L, depaBasicWeight q a b L σ ≠ 0 := by
    rw [hsum_eq]; exact (div_pos (tsum_motzkinPathWeight_pos hq0 hq1 ha hb hab L) hC_pos).ne'
  rw [openASEPStationary_eq_div_of_vecMul_eq_zero L hq0 (inv_pos.mpr (by linarith))
    (inv_pos.mpr (by linarith))
    (mul_nonneg hq0 (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))))
    (mul_nonneg hq0 (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))))
    hvec hsum_ne τ, depaBasicWeight_eq_div, hsum_eq,
    div_div_div_cancel_right₀ hC_pos.ne', ← motzkinTopProb_def]
  exact motzkinTopProb_eq_twoLayerTopProb hq0 hq1 ha hb hab τ

/-- Second proof of Theorem 1 in the fan region `((1 - α) / α) * ((1 - β) / β) < 1` (`L1937`). -/
theorem theorem1_secondProof_fan (L : ℕ) {q α β γ δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hLig : IsLiggettCondition q α β γ δ)
    (hfan : ((1 - α) / α) * ((1 - β) / β) < 1) (τ : Config L) :
    openASEPStationary L q α β γ δ τ = twoLayerTopProb q ((1 - α) / α) ((1 - β) / β) τ := by
  obtain ⟨ha, hb, hα, hβ, hγ, hδ, _⟩ := liggett_reparam_identities hq0 hq1 hα0 hα1 hβ0 hβ1 hLig
  have hres := theorem1_secondProof_fan_liggett L hq0 hq1 ha hb hfan τ
  rwa [← hγ, ← hδ, ← hα, ← hβ] at hres

private noncomputable def twoLayerWeightPolyA (q b : ℝ) {L : ℕ} (τ ξ : Config L) : ℝ[X] :=
  Polynomial.X ^ (-rwPathMin (rwPath τ ξ)).toNat *
    Polynomial.C (b ^ (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat) *
    (wPoly q (twoLayerComposition τ ξ)).comp (Polynomial.X * Polynomial.C b)

private lemma eval_twoLayerWeightPolyA (q a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    (twoLayerWeightPolyA q b τ ξ).eval a = twoLayerWeight q a b τ ξ := by
  rw [twoLayerWeightPolyA, twoLayerWeight_def, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

/-- **Second proof of Theorem 1** (Liggett parameterization) for all `a, b ≥ 0`, proved via DEPA
matrices for `a * b < 1` and univariate polynomial extension (`L1940-1942`). -/
theorem theorem1_secondProof_liggett (L : ℕ) {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (τ : Config L) :
    openASEPStationary L q (1 + a)⁻¹ (1 + b)⁻¹
      (q * (1 - (1 + a)⁻¹)) (q * (1 - (1 + b)⁻¹)) τ = twoLayerTopProb q a b τ := by
  obtain ⟨numPolyA, denPolyA, hden_ne, hstat⟩ := exists_openASEPStationary_poly_a L hq0 hb
  have hpoly_eq :
      numPolyA τ * (∑ τ' : Config L, ∑ ξ : Config L, twoLayerWeightPolyA q b τ' ξ) =
        denPolyA * (∑ ξ : Config L, twoLayerWeightPolyA q b τ ξ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.Ioo_infinite (inv_pos.mpr (by linarith) : (0 : ℝ) < (b + 1)⁻¹)).mono fun a' ha' ↦ ?_)
    have ha'0 : 0 ≤ a' := ha'.1.le
    have hab' : a' * b < 1 := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · exact (mul_lt_mul_of_pos_right ha'.2 hb_pos).trans
          (by rw [inv_mul_eq_div]; exact (div_lt_one (by linarith)).mpr (by linarith))
    have hfan := theorem1_secondProof_fan_liggett L hq0 hq1 ha'0 hb hab' τ
    have hZ_ne : partitionFun q a' b L ≠ 0 := (partitionFun_pos' hq0 hq1 ha'0 hb L).ne'
    dsimp only [Set.mem_ofPred_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, eval_twoLayerWeightPolyA,
      ← partitionFun_def, ← hstat a' τ ha'0]
    rw [hfan, twoLayerTopProb_def]; simp_rw [twoLayerProb_def, ← Finset.sum_div]
    field_simp [hZ_ne]
  have hev := congrArg (Polynomial.eval a) hpoly_eq
  simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, eval_twoLayerWeightPolyA,
    ← partitionFun_def, ← hstat a τ ha] at hev
  rw [twoLayerTopProb_def]; simp_rw [twoLayerProb_def, ← Finset.sum_div]
  rw [eq_div_iff (partitionFun_pos' hq0 hq1 ha hb L).ne']
  exact mul_right_cancel₀ (hden_ne a ha) (by linear_combination hev)

/-- **Second proof of Theorem 1** (`main.tex`, Theorem `\ref{thm1}`, `\eqref{TL2mu}`): for all
`0 ≤ q < 1`, `0 < α, β ≤ 1` satisfying Liggett's condition (`\eqref{Liggets-greek}`), the open
ASEP stationary distribution equals the top-layer marginal of the two-layer ensemble. -/
theorem theorem1_secondProof (L : ℕ) {q α β γ δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hLig : IsLiggettCondition q α β γ δ) (τ : Config L) :
    openASEPStationary L q α β γ δ τ = twoLayerTopProb q ((1 - α) / α) ((1 - β) / β) τ := by
  obtain ⟨ha, hb, hα, hβ, hγ, hδ, _⟩ := liggett_reparam_identities hq0 hq1 hα0 hα1 hβ0 hβ1 hLig
  have hres := theorem1_secondProof_liggett L hq0 hq1 ha hb τ
  rwa [← hγ, ← hδ, ← hα, ← hβ] at hres

/-! ### 6. Sign-change counterexample for `a = 0, b < 0` (`L1943-1947`) -/

/-- Sign-change counterexample (`main.tex:1943-1947`): for `L = 1`, `a = 0`, `b < 0`, and
`0 ≤ q`, `twoLayerWeight q 0 b` takes both strictly positive and strictly negative values on
nonnegative random walk paths `γ(τ, ξ)`. -/
theorem exists_neg_twoLayerWeight_of_b_neg {q b : ℝ} (hq0 : 0 ≤ q) (hb : b < 0) :
    (∃ τ ξ : Config 1, (∀ k : Fin 2, 0 ≤ rwPath τ ξ k) ∧ 0 < twoLayerWeight q 0 b τ ξ) ∧
      (∃ τ' ξ' : Config 1, (∀ k : Fin 2, 0 ≤ rwPath τ' ξ' k) ∧
        twoLayerWeight q 0 b τ' ξ' < 0) := by
  refine ⟨⟨fun _ ↦ false, fun _ ↦ false, fun k ↦ by fin_cases k <;> simp [rwPath_apply],
      by rw [twoLayerWeight_finOne]; simp⟩,
    ⟨fun _ ↦ true, fun _ ↦ false, fun k ↦ by fin_cases k <;> simp [rwPath_apply], ?_⟩⟩
  rw [twoLayerWeight_finOne]; simp only [Bool.true_eq_false, ite_false, Bool.false_eq_true]
  exact mul_neg_of_neg_of_pos hb (by linarith)

end Papers.arxiv_2408_06535
