module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v2, https://arxiv.org/abs/2411.08295v2, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08295.DiaconisHolmesNealEntropy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Section 8.1: Diaconis–Holmes–Neal Query-Tree Combinatorics

Supports the proof of `Papers.«arxiv-2411.08295».asymptoticPermutedMixtureEntropyLowerBound_dhnWalk`
in `DiaconisHolmesNealCutoff.lean`:

* `Papers.«arxiv-2411.08295».QueryTree`, `evalTree`, `TreeValid`, `card_bad_perm_le`:
  finite-depth adaptive permutation-query decision trees and the counting bound
  $\#\{\sigma : \mathrm{evalTree}\,\sigma\,T = \mathrm{false}\} \cdot (N - d) \le d \cdot K \cdot
  N!$.
* `Papers.«arxiv-2411.08295».row_entropy_ge_ucEntropy_of_inj`:
  transfers the universal-cover Shannon entropy lower bound to any finite row of
  $\overline{\mathrm{dhnWalk}_n}(Q_\sigma)^t$ whenever the tree map is injective on $U_t$.
* `Papers.«arxiv-2411.08295».buildLayerLoop`, `buildLayerLoop_valid`,
  `evalTree_buildLayerLoop_true`: layer-by-layer adaptive tree establishing disjoint anchor
  intervals on `Fin (n + 2)` up to depth `t`.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix Topology Nat
open Finset Filter Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section DiaconisHolmesNealTree

private lemma card_perm_fixing {N : ℕ} (A : Finset (Fin N)) (f : Fin N → Fin N)
    (hinj : Set.InjOn f (A : Set (Fin N))) :
    (univ.filter fun σ : Equiv.Perm (Fin N) ↦ ∀ a ∈ A, σ a = f a).card =
      (N - A.card)! := by
  let P := {σ : Equiv.Perm (Fin N) // ∀ a ∈ A, σ a = f a}
  have hcardA : Fintype.card {x : Fin N // x ∉ A} = N - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have hcardImg : Fintype.card {y : Fin N // y ∉ A.image f} = N - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, card_image_of_injOn hinj]
  let equivComp : {x : Fin N // x ∉ A} ≃ {y : Fin N // y ∉ A.image f} :=
    Fintype.equivOfCardEq (hcardA.trans hcardImg.symm)
  have hmem : ∀ (σ : P) (x : {x : Fin N // x ∉ A}), σ.1 x.1 ∉ A.image f := by
    rintro ⟨σ, hσ⟩ ⟨x, hx⟩ him
    rw [mem_image] at him
    rcases him with ⟨a, ha, hfa⟩
    have heq : σ a = σ x := (hσ a ha).trans hfa
    exact hx (σ.injective heq ▸ ha)
  let toPerm (σ : P) : Equiv.Perm {x : Fin N // x ∉ A} :=
    Equiv.ofBijective (fun x ↦ equivComp.symm ⟨σ.1 x.1, hmem σ x⟩)
      ((Finite.injective_iff_bijective).mp fun x₁ x₂ h ↦ by
        have h1 := congrArg Subtype.val (equivComp.symm.injective h)
        exact Subtype.ext (σ.1.injective h1))
  let invPerm (τ : Equiv.Perm {x : Fin N // x ∉ A}) : P :=
    ⟨Equiv.ofBijective (fun x ↦ if hx : x ∈ A then f x else (equivComp (τ ⟨x, hx⟩)).1)
      ((Finite.injective_iff_bijective).mp fun x₁ x₂ h ↦ by
        by_cases hx1 : x₁ ∈ A <;> by_cases hx2 : x₂ ∈ A
        · simp only [hx1, hx2, ↓reduceDIte] at h
          exact hinj hx1 hx2 h
        · simp only [hx1, hx2, ↓reduceDIte] at h
          exfalso
          exact (equivComp (τ ⟨x₂, hx2⟩)).2 (mem_image.mpr ⟨x₁, hx1, h⟩)
        · simp only [hx1, hx2, ↓reduceDIte] at h
          exfalso
          exact (equivComp (τ ⟨x₁, hx1⟩)).2 (mem_image.mpr ⟨x₂, hx2, h.symm⟩)
        · simp only [hx1, hx2, ↓reduceDIte] at h
          have ht := τ.injective (equivComp.injective (Subtype.ext h))
          exact congrArg Subtype.val ht),
      fun a ha ↦ by simp [ha]⟩
  let e : P ≃ Equiv.Perm {x : Fin N // x ∉ A} :=
    { toFun := toPerm
      invFun := invPerm
      left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun x ↦ by
        by_cases hx : x ∈ A
        · simp [invPerm, hx, σ.2 x hx]
        · simp [invPerm, toPerm, hx])
      right_inv := fun τ ↦ Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext (by
        simp [toPerm, invPerm, hx]) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, hcardA]

/-- Finite-depth adaptive permutation-query decision tree on `Fin N`. -/
inductive QueryTree (N : ℕ) : ℕ → Type
  | pass : QueryTree N 0
  | node {d : ℕ} (q : Fin N) (bad : Finset (Fin N)) (next : Fin N → QueryTree N d) :
      QueryTree N (d + 1)

/-- Evaluate an adaptive query tree on a permutation `σ : Equiv.Perm (Fin N)`. -/
def evalTree {N : ℕ} (σ : Equiv.Perm (Fin N)) : ∀ {d : ℕ}, QueryTree N d → Bool
  | _, .pass => true
  | _, .node q bad next => if σ q ∈ bad then false else evalTree σ (next (σ q))

/-- Validity predicate ensuring no query is repeated along non-failing paths and each bad set
has size at most `K`. -/
def TreeValid {N : ℕ} (K : ℕ) :
    ∀ {d : ℕ}, Finset (Fin N) → (Fin N → Fin N) → QueryTree N d → Prop
  | _, _, _, .pass => True
  | _, A, f, .node q bad next =>
      q ∉ A ∧ bad.card ≤ K ∧
      ∀ y : Fin N, y ∉ A.image f → y ∉ bad →
        TreeValid K (insert q A) (Function.update f q y) (next y)

/-- Counting bound on permutations failing a valid adaptive query tree of depth `d` and branching
bad-set bound `K`. -/
theorem card_bad_perm_le {N K : ℕ} :
    ∀ (d : ℕ) (A : Finset (Fin N)) (f : Fin N → Fin N),
      Set.InjOn f (A : Set (Fin N)) →
      A.card + d ≤ N →
      ∀ (T : QueryTree N d), TreeValid K A f T →
        (univ.filter fun σ : Equiv.Perm (Fin N) ↦
          (∀ a ∈ A, σ a = f a) ∧ evalTree σ T = false).card * (N - A.card - d) ≤
          d * K * (N - A.card)!
  | 0, A, f, _, _, .pass, _ => by
    have hempty : (univ.filter fun σ : Equiv.Perm (Fin N) ↦
        (∀ a ∈ A, σ a = f a) ∧ evalTree σ .pass = false) = ∅ := by
      ext σ; simp [evalTree]
    simp [hempty]
  | d + 1, A, f, hinj, hlen, .node q bad next, hvalid => by
    rcases hvalid with ⟨hqA, hbad, hnext⟩
    let M := N - A.card
    have hM1 : 1 ≤ M := by omega
    have hMd : d + 1 ≤ M := by omega
    have hMfact : M * (M - 1)! = M ! := Nat.mul_factorial_pred (Nat.ne_of_gt hM1)
    let S := univ.filter fun σ : Equiv.Perm (Fin N) ↦
      (∀ a ∈ A, σ a = f a) ∧ evalTree σ (.node q bad next) = false
    let F_bad (y : Fin N) : Finset (Equiv.Perm (Fin N)) :=
      univ.filter fun σ ↦ ∀ a ∈ insert q A, σ a = Function.update f q y a
    let F_good (y : Fin N) : Finset (Equiv.Perm (Fin N)) :=
      univ.filter fun σ ↦
        (∀ a ∈ insert q A, σ a = Function.update f q y a) ∧ evalTree σ (next y) = false
    have hS_sub : S ⊆ (bad \ A.image f).biUnion F_bad ∪
        ((univ \ A.image f) \ bad).biUnion F_good := by
      intro σ hσ
      rw [mem_filter] at hσ
      rcases hσ.2 with ⟨hσA, hev⟩
      let y := σ q
      have hy_img : y ∉ A.image f := by
        intro him
        rw [mem_image] at him
        rcases him with ⟨a, ha, hfa⟩
        have heq : σ a = σ q := (hσA a ha).trans hfa
        exact hqA (σ.injective heq ▸ ha)
      have hupd : ∀ a ∈ insert q A, σ a = Function.update f q y a := by
        intro a ha
        rw [mem_insert] at ha
        rcases ha with rfl | ha
        · simp [y]
        · have hne : a ≠ q := fun h ↦ hqA (h ▸ ha)
          rw [Function.update_of_ne hne]
          exact hσA a ha
      rw [mem_union, mem_biUnion, mem_biUnion]
      by_cases hy_bad : y ∈ bad
      · left
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hy_bad, hy_img⟩, mem_filter.mpr ⟨mem_univ _, hupd⟩⟩
      · right
        have hev' : evalTree σ (next y) = false := by
          simpa [evalTree, y, hy_bad] using hev
        exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _, hy_img⟩, hy_bad⟩,
          mem_filter.mpr ⟨mem_univ _, hupd, hev'⟩⟩
    have hinj_upd : ∀ {y : Fin N}, y ∉ A.image f →
        Set.InjOn (Function.update f q y) (↑(insert q A) : Set (Fin N)) := by
      intro y hy a₁ ha₁ a₂ ha₂ heq
      rw [mem_coe, mem_insert] at ha₁ ha₂
      rcases ha₁ with h1 | ha₁ <;> rcases ha₂ with h2 | ha₂
      · exact h1.trans h2.symm
      · have hne : a₂ ≠ q := fun h ↦ hqA (h ▸ ha₂)
        rw [h1] at heq
        simp only [Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₂, ha₂, heq.symm⟩) hy
      · have hne : a₁ ≠ q := fun h ↦ hqA (h ▸ ha₁)
        rw [h2] at heq
        simp only [Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₁, ha₁, heq⟩) hy
      · have hne1 : a₁ ≠ q := fun h ↦ hqA (h ▸ ha₁)
        have hne2 : a₂ ≠ q := fun h ↦ hqA (h ▸ ha₂)
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
        exact hinj ha₁ ha₂ heq
    have hcard_ins : (insert q A).card = A.card + 1 := card_insert_of_notMem hqA
    have hbad_le : ((bad \ A.image f).biUnion F_bad).card ≤ K * (M - 1)! := by
      refine card_biUnion_le.trans ?_
      have hterm : ∀ y ∈ bad \ A.image f, (F_bad y).card = (M - 1)! := by
        intro y hy
        rw [Finset.mem_sdiff] at hy
        have hc := card_perm_fixing (insert q A) (Function.update f q y) (hinj_upd hy.2)
        simpa [F_bad, M, hcard_ins, Nat.sub_sub] using hc
      calc ∑ y ∈ bad \ A.image f, (F_bad y).card
          = ∑ _y ∈ bad \ A.image f, (M - 1)! := sum_congr rfl hterm
        _ = (bad \ A.image f).card * (M - 1)! := by rw [sum_const, smul_eq_mul]
        _ ≤ bad.card * (M - 1)! := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
        _ ≤ K * (M - 1)! := Nat.mul_le_mul_right _ hbad
    have hgood_le : (((univ \ A.image f) \ bad).biUnion F_good).card * (M - (d + 1)) ≤
        d * K * M ! := by
      have hcard_rem : ((univ \ A.image f) \ bad).card ≤ M := by
        refine (card_le_card sdiff_subset).trans ?_
        rw [Finset.card_sdiff, Finset.inter_univ, card_univ, Fintype.card_fin,
          card_image_of_injOn hinj]
      calc (((univ \ A.image f) \ bad).biUnion F_good).card * (M - (d + 1))
          ≤ (∑ y ∈ (univ \ A.image f) \ bad, (F_good y).card) * (M - (d + 1)) :=
            Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ y ∈ (univ \ A.image f) \ bad, (F_good y).card * (N - (insert q A).card - d) := by
            rw [sum_mul]
            refine sum_congr rfl fun y _ ↦ ?_
            have heq : M - (d + 1) = N - (insert q A).card - d := by omega
            rw [heq]
        _ ≤ ∑ _y ∈ (univ \ A.image f) \ bad, d * K * (M - 1)! := by
            refine sum_le_sum fun y hy ↦ ?_
            rw [Finset.mem_sdiff, Finset.mem_sdiff] at hy
            have ih := card_bad_perm_le d (insert q A) (Function.update f q y)
              (hinj_upd hy.1.2) (by omega) (next y) (hnext y hy.1.2 hy.2)
            simpa [F_good, M, hcard_ins, Nat.sub_sub] using ih
        _ = ((univ \ A.image f) \ bad).card * (d * K * (M - 1)!) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ M * (d * K * (M - 1)!) := Nat.mul_le_mul_right _ hcard_rem
        _ = d * K * M ! := by
            calc M * (d * K * (M - 1)!) = d * K * (M * (M - 1)!) := by ring
              _ = d * K * M ! := by rw [hMfact]
    have hbad_mul : ((bad \ A.image f).biUnion F_bad).card * (M - (d + 1)) ≤ K * M ! := by
      calc ((bad \ A.image f).biUnion F_bad).card * (M - (d + 1))
          ≤ K * (M - 1)! * M := Nat.mul_le_mul hbad_le (by omega)
        _ = K * (M * (M - 1)!) := by ring
        _ = K * M ! := by rw [hMfact]
    calc S.card * (M - (d + 1))
        ≤ (((bad \ A.image f).biUnion F_bad).card +
            (((univ \ A.image f) \ bad).biUnion F_good).card) * (M - (d + 1)) :=
          Nat.mul_le_mul_right _ ((card_le_card hS_sub).trans (card_union_le _ _))
      _ = ((bad \ A.image f).biUnion F_bad).card * (M - (d + 1)) +
            (((univ \ A.image f) \ bad).biUnion F_good).card * (M - (d + 1)) :=
          Nat.add_mul _ _ _
      _ ≤ K * M ! + d * K * M ! := Nat.add_le_add hbad_mul hgood_le
      _ = (d + 1) * K * M ! := by ring

private lemma card_filter_abs_le (N : ℕ) (c : ℤ) (R : ℕ) :
    (univ.filter fun u : Fin N ↦ |(u.val : ℤ) - c| ≤ (R : ℤ)).card ≤ 2 * R + 1 := by
  rw [← card_range (2 * R + 1)]
  refine card_le_card_of_injOn (fun u : Fin N ↦ ((u.val : ℤ) - c + (R : ℤ)).toNat) ?_ ?_
  · intro u hu
    rw [mem_coe, mem_filter] at hu
    rw [mem_coe, mem_range]
    have h1 : |(u.val : ℤ) - c| ≤ (R : ℤ) := hu.2
    have h2 : 0 ≤ (u.val : ℤ) - c + (R : ℤ) := by linarith [(abs_le.mp h1).1]
    have h3 : (u.val : ℤ) - c + (R : ℤ) < (2 * R + 1 : ℕ) := by
      have h4 := (abs_le.mp h1).2
      push_cast
      linarith
    dsimp only
    omega
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_coe, mem_filter] at hu₁ hu₂
    have h1 : 0 ≤ (u₁.val : ℤ) - c + (R : ℤ) := by linarith [(abs_le.mp hu₁.2).1]
    have h2 : 0 ≤ (u₂.val : ℤ) - c + (R : ℤ) := by linarith [(abs_le.mp hu₂.2).1]
    have heqZ : ((u₁.val : ℤ) - c + (R : ℤ)).toNat = ((u₂.val : ℤ) - c + (R : ℤ)).toNat := heq
    have hval : (u₁.val : ℤ) = (u₂.val : ℤ) := by omega
    exact Fin.ext (Int.ofNat.inj hval)

/-- Transfers `ucEntropy_ge` to any row `x` on `Fin (n + 2)` where `walkEval` factors through
an injective map `anchorMap` on `(univ.image ucEval)`. -/
theorem row_entropy_ge_ucEntropy_of_inj (n t : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2))
    (anchorMap : UCState → Fin (n + 2))
    (hsim : ∀ w : Fin t → Fin 4, walkEval n σ x w = anchorMap (ucEval w))
    (hinj : Set.InjOn anchorMap ((univ : Finset (Fin t → Fin 4)).image ucEval : Set UCState)) :
    (t : ℝ) * Real.log (256 / 121 : ℝ) - Real.log 27 ≤
      -∑ y : Fin (n + 2),
        ((permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x y *
          Real.log
            (((permutedMixture (uniformDist (Fin (n + 2)))
              (σ.permMatrix ℝ) (dhnWalk n)) ^ t) x y) := by
  let M := permutedMixture (uniformDist (Fin (n + 2))) (σ.permMatrix ℝ) (dhnWalk n)
  let U := (univ : Finset (Fin t → Fin 4)).image ucEval
  have hfiber : ∀ u ∈ U,
      (univ.filter fun w : Fin t → Fin 4 ↦ walkEval n σ x w = anchorMap u) =
        univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u := by
    intro u hu
    ext w
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hw
      have hw' : anchorMap (ucEval w) = anchorMap u := (hsim w).symm.trans hw
      exact hinj (mem_coe.mpr (mem_image.mpr ⟨w, mem_univ _, rfl⟩)) (mem_coe.mpr hu) hw'
    · intro hw
      rw [hsim w, hw]
  have hzero : ∀ y : Fin (n + 2), y ∉ U.image anchorMap → (M ^ t) x y = 0 := by
    intro y hy
    rw [pow_permutedMixture_dhnWalk_apply_eq]
    have hempty : (univ.filter fun w : Fin t → Fin 4 ↦ walkEval n σ x w = y) = ∅ := by
      rw [filter_eq_empty_iff]
      intro w _ hw
      exact hy (mem_image.mpr ⟨ucEval w, mem_image.mpr ⟨w, mem_univ _, rfl⟩,
        (hsim w).symm.trans hw⟩)
    simp [hempty]
  have hsplit : (∑ y : Fin (n + 2), (M ^ t) x y * Real.log ((M ^ t) x y)) =
      ∑ y ∈ U.image anchorMap, (M ^ t) x y * Real.log ((M ^ t) x y) := by
    symm
    refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
    simp [hzero y hy]
  rw [show -∑ y : Fin (n + 2), (M ^ t) x y * Real.log ((M ^ t) x y) =
      -∑ y ∈ U.image anchorMap, (M ^ t) x y * Real.log ((M ^ t) x y) from congrArg Neg.neg hsplit]
  rw [sum_image (fun u₁ hu₁ u₂ hu₂ h ↦ hinj hu₁ hu₂ h)]
  have hterm : ∑ u ∈ U, (M ^ t) x (anchorMap u) * Real.log ((M ^ t) x (anchorMap u)) =
      ∑ u ∈ U,
        (((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t) *
          Real.log
            (((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t) := by
    refine sum_congr rfl fun u hu ↦ ?_
    have hM : (M ^ t) x (anchorMap u) =
        ((univ.filter fun w : Fin t → Fin 4 ↦ ucEval w = u).card : ℝ) / (4 : ℝ) ^ t := by
      rw [pow_permutedMixture_dhnWalk_apply_eq, hfiber u hu]
      rw [one_div, inv_pow, ← div_eq_inv_mul]
    rw [hM]
  rw [hterm]
  exact ucEntropy_ge t

/-- Enumeration of universal-cover branch prefixes at depth `m` with segment displacements in
`[-t, t]`. -/
def branchLayers (t : ℕ) : ℕ → List (List (Bool × ℤ))
  | 0 => [[]]
  | m + 1 =>
      (branchLayers t m).flatMap fun L ↦
        [false, true].flatMap fun b ↦
          (List.range (2 * t + 1)).map fun (j : ℕ) ↦ (b, (j : ℤ) - t) :: L

lemma branchLayers_zero (t : ℕ) : branchLayers t 0 = [[]] := by rfl

private def dispList (t : ℕ) : List ℤ :=
  (List.range (2 * t + 1)).map fun (j : ℕ) ↦ (j : ℤ) - t

private def layerKeys (t m : ℕ) : List UCState :=
  (branchLayers t m).flatMap fun L ↦ (dispList t).map fun d ↦ (d, L)

/-- Total number of permutation queries from layer `m` across `k` layers (`3` per key). -/
def remDepth (t m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => remDepth t (m + 1) k + 3 * (layerKeys t m).length

/-- Total number of `(d, L)` keys across `k` layers starting at layer `m`. -/
def remKeysCount (t m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => remKeysCount t (m + 1) k + (layerKeys t m).length

theorem remDepth_eq_three_mul (t m k : ℕ) :
    remDepth t m k = 3 * remKeysCount t m k := by
  induction k generalizing m with
  | zero => simp [remDepth, remKeysCount]
  | succ k ih =>
    simp only [remDepth, remKeysCount, ih]
    ring

private lemma mem_dispList_iff (t : ℕ) (d : ℤ) :
    d ∈ dispList t ↔ -(t : ℤ) ≤ d ∧ d ≤ (t : ℤ) := by
  simp only [dispList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(d + t).toNat, ?_, ?_⟩ <;> omega

private lemma nodup_dispList (t : ℕ) : (dispList t).Nodup := by
  refine List.Nodup.map (fun (a b : ℕ) h ↦ by omega) List.nodup_range

private lemma length_of_mem_branchLayers (t m : ℕ) {L : List (Bool × ℤ)}
    (hL : L ∈ branchLayers t m) : L.length = m := by
  induction m generalizing L with
  | zero =>
    simp only [branchLayers, List.mem_singleton] at hL
    subst hL; rfl
  | succ m ih =>
    simp only [branchLayers, List.mem_flatMap, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with ⟨L', hL', b, _, j, _, rfl⟩
    simp [ih hL']

private lemma nodup_layerKeys (t m : ℕ) : (layerKeys t m).Nodup := by
  have nodup_bl : ∀ r, (branchLayers t r).Nodup := by
    intro r
    induction r with
    | zero => simp [branchLayers]
    | succ r ih =>
      rw [branchLayers, List.nodup_flatMap]
      refine ⟨fun L₁ _ ↦ ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun b _ ↦ ?_, ?_⟩
        · refine List.Nodup.map (fun (j₁ j₂ : ℕ) h ↦ ?_) List.nodup_range
          have hc := congrArg Prod.snd (List.cons.inj h).1
          omega
        · rw [List.pairwise_cons]
          refine ⟨fun b hb ↦ ?_, by simp⟩
          simp only [List.mem_singleton] at hb
          subst hb
          dsimp only [Function.onFun]
          rw [List.disjoint_iff_ne]
          intro x hx y hy
          simp only [List.mem_map] at hx hy
          rcases hx with ⟨j₁, _, rfl⟩
          rcases hy with ⟨j₂, _, rfl⟩
          intro heq
          exact Bool.noConfusion (congrArg Prod.fst (List.cons.inj heq).1)
      · refine ih.imp fun {L₁ L₂} hne ↦ ?_
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]
        intro x hx y hy
        simp only [List.mem_flatMap, List.mem_map] at hx hy
        rcases hx with ⟨b₁, _, j₁, _, rfl⟩
        rcases hy with ⟨b₂, _, j₂, _, rfl⟩
        intro heq
        exact hne (List.cons.inj heq).2
  rw [layerKeys, List.nodup_flatMap]
  refine ⟨fun L _ ↦ List.Nodup.map (fun d₁ d₂ h ↦ (Prod.mk.inj h).1) (nodup_dispList t), ?_⟩
  refine (nodup_bl m).imp fun {L₁ L₂} hne ↦ ?_
  dsimp only [Function.onFun]
  rw [List.disjoint_iff_ne]
  intro p₁ hp₁ p₂ hp₂ heq
  simp only [List.mem_map] at hp₁ hp₂
  rcases hp₁ with ⟨d₁, _, rfl⟩
  rcases hp₂ with ⟨d₂, _, rfl⟩
  exact hne (Prod.mk.inj heq).2

/-- Every branch list whose segment displacements are bounded by `t` belongs to `branchLayers`. -/
lemma mem_branchLayers_of_bound (t : ℕ) :
    ∀ (L : List (Bool × ℤ)), (∀ q ∈ L, -(t : ℤ) ≤ q.2 ∧ q.2 ≤ (t : ℤ)) →
      L ∈ branchLayers t L.length
  | [] => fun _ ↦ by simp [branchLayers]
  | (b, d) :: rest => fun hbd ↦ by
    have hrest := mem_branchLayers_of_bound t rest (fun q hq ↦ hbd q (List.mem_cons_of_mem _ hq))
    have hq := hbd (b, d) List.mem_cons_self
    rw [List.length_cons, branchLayers, List.mem_flatMap]
    refine ⟨rest, hrest, List.mem_flatMap.mpr ⟨b, by cases b <;> simp, ?_⟩⟩
    rw [List.mem_map]
    refine ⟨(d + t).toNat, List.mem_range.mpr (by omega), ?_⟩
    simp
    omega

private lemma mem_branchLayers_succ_iff (t m : ℕ) {L' : List (Bool × ℤ)} :
    L' ∈ branchLayers t (m + 1) ↔
      ∃ (b : Bool) (d : ℤ) (L : List (Bool × ℤ)),
        L' = (b, d) :: L ∧ (d, L) ∈ layerKeys t m := by
  simp only [branchLayers, layerKeys, List.mem_flatMap, List.mem_map, mem_dispList_iff]
  constructor
  · rintro ⟨L, hL, b, _, j, hj, rfl⟩
    rw [List.mem_range] at hj
    refine ⟨b, (j : ℤ) - t, L, rfl, L, hL, (j : ℤ) - t, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨b, d, L, rfl, L₁, hL₁, d₁, ⟨hd1, hd2⟩, hpair⟩
    have hpair' := Prod.mk.inj hpair
    rcases hpair' with ⟨rfl, rfl⟩
    refine ⟨L₁, hL₁, b, by cases b <;> simp, (d₁ + t).toNat, List.mem_range.mpr (by omega), ?_⟩
    simp
    omega

private def badU (n t : ℕ) (ancs uList : List (Fin (n + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun u : Fin (n + 2) ↦
    u.val ≤ 1 ∨ n ≤ u.val ∨
    (∃ a ∈ ancs, |(u.val : ℤ) - (a.val : ℤ)| ≤ (t : ℤ) + 1) ∨
    (∃ u' ∈ uList, |(u.val : ℤ) - (u'.val : ℤ)| ≤ 2)

private def badV (n t : ℕ) (ancs uList : List (Fin (n + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun v : Fin (n + 2) ↦
    v.val ≤ t ∨ n + 1 ≤ v.val + t ∨
    (∃ a ∈ ancs, |(v.val : ℤ) - (a.val : ℤ)| ≤ 2 * (t : ℤ)) ∨
    (∃ u' ∈ uList, |(v.val : ℤ) - (u'.val : ℤ)| ≤ (t : ℤ) + 1)

private lemma card_badU_le (n t : ℕ) (ancs uList : List (Fin (n + 2))) :
    (badU n t ancs uList).card ≤
      4 + ancs.length * (2 * (t + 1) + 1) + uList.length * 5 := by
  let S0 : Finset (Fin (n + 2)) := univ.filter fun u : Fin (n + 2) ↦ u.val ≤ 1
  let S1 : Finset (Fin (n + 2)) := univ.filter fun u : Fin (n + 2) ↦ n ≤ u.val
  let S2 : Finset (Fin (n + 2)) :=
    ancs.toFinset.biUnion fun a ↦
      univ.filter fun u : Fin (n + 2) ↦ |(u.val : ℤ) - (a.val : ℤ)| ≤ ((t + 1 : ℕ) : ℤ)
  let S3 : Finset (Fin (n + 2)) :=
    uList.toFinset.biUnion fun u' ↦
      univ.filter fun u : Fin (n + 2) ↦ |(u.val : ℤ) - (u'.val : ℤ)| ≤ (2 : ℕ)
  have hsub : badU n t ancs uList ⊆ S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro u hu
    rw [badU, mem_filter] at hu
    rcases hu.2 with h0 | h1 | ⟨a, ha, ha_le⟩ | ⟨u', hu', hu'_le⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h0⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
    · refine mem_union_right _ (mem_union_right _ (mem_union_left _ ?_))
      exact mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha, mem_filter.mpr ⟨mem_univ _, by
        push_cast; exact ha_le⟩⟩
    · refine mem_union_right _ (mem_union_right _ (mem_union_right _ ?_))
      exact mem_biUnion.mpr ⟨u', List.mem_toFinset.mpr hu', mem_filter.mpr ⟨mem_univ _, by
        push_cast; exact hu'_le⟩⟩
  have hS0 : S0.card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun u ↦ u.val)
      (fun u hu ↦ by
        dsimp only [S0] at hu
        rw [mem_coe, mem_filter] at hu
        rw [mem_coe, mem_range]
        dsimp only; omega)
      (fun u₁ _ u₂ _ h ↦ Fin.ext h)) (card_range 2).le
  have hS1 : S1.card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (fun u : Fin (n + 2) ↦ u.val - n)
      (fun u hu ↦ by
        dsimp only [S1] at hu
        rw [mem_coe, mem_filter] at hu
        rw [mem_coe, mem_range]
        dsimp only; omega)
      (fun u₁ hu₁ u₂ hu₂ h ↦ by
        dsimp only [S1] at hu₁ hu₂
        rw [mem_coe, mem_filter] at hu₁ hu₂
        dsimp only at h
        exact Fin.ext (by omega))) (card_range 2).le
  have hS2 : S2.card ≤ ancs.length * (2 * (t + 1) + 1) := by
    refine card_biUnion_le.trans ?_
    calc ∑ a ∈ ancs.toFinset,
          (univ.filter fun u : Fin (n + 2) ↦
            |(u.val : ℤ) - (a.val : ℤ)| ≤ ((t + 1 : ℕ) : ℤ)).card
        ≤ ∑ _a ∈ ancs.toFinset, (2 * (t + 1) + 1) :=
          sum_le_sum fun a _ ↦ card_filter_abs_le (n + 2) a.val (t + 1)
      _ = ancs.toFinset.card * (2 * (t + 1) + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ancs.length * (2 * (t + 1) + 1) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le ancs)
  have hS3 : S3.card ≤ uList.length * 5 := by
    refine card_biUnion_le.trans ?_
    calc ∑ u' ∈ uList.toFinset,
          (univ.filter fun u : Fin (n + 2) ↦ |(u.val : ℤ) - (u'.val : ℤ)| ≤ (2 : ℕ)).card
        ≤ ∑ _u' ∈ uList.toFinset, (2 * 2 + 1) :=
          sum_le_sum fun u' _ ↦ card_filter_abs_le (n + 2) u'.val 2
      _ = uList.toFinset.card * 5 := by rw [sum_const, smul_eq_mul]
      _ ≤ uList.length * 5 := Nat.mul_le_mul_right _ (List.toFinset_card_le uList)
  calc (badU n t ancs uList).card
      ≤ S0.card + (S1.card + (S2.card + S3.card)) :=
        (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left ((card_union_le _ _).trans
            (Nat.add_le_add_left (card_union_le _ _) _)) _))
    _ ≤ 2 + (2 + (ancs.length * (2 * (t + 1) + 1) + uList.length * 5)) := by omega
    _ = 4 + ancs.length * (2 * (t + 1) + 1) + uList.length * 5 := by omega

private lemma card_badV_le (n t : ℕ) (ancs uList : List (Fin (n + 2))) :
    (badV n t ancs uList).card ≤
      2 * t + 2 + ancs.length * (4 * t + 1) + uList.length * (2 * (t + 1) + 1) := by
  let S0 : Finset (Fin (n + 2)) := univ.filter fun v : Fin (n + 2) ↦ v.val ≤ t
  let S1 : Finset (Fin (n + 2)) := univ.filter fun v : Fin (n + 2) ↦ n + 1 ≤ v.val + t
  let S2 : Finset (Fin (n + 2)) :=
    ancs.toFinset.biUnion fun a ↦
      univ.filter fun v : Fin (n + 2) ↦ |(v.val : ℤ) - (a.val : ℤ)| ≤ ((2 * t : ℕ) : ℤ)
  let S3 : Finset (Fin (n + 2)) :=
    uList.toFinset.biUnion fun u' ↦
      univ.filter fun v : Fin (n + 2) ↦ |(v.val : ℤ) - (u'.val : ℤ)| ≤ ((t + 1 : ℕ) : ℤ)
  have hsub : badV n t ancs uList ⊆ S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
    intro v hv
    rw [badV, mem_filter] at hv
    rcases hv.2 with h0 | h1 | ⟨a, ha, ha_le⟩ | ⟨u', hu', hu'_le⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h0⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩))
    · refine mem_union_right _ (mem_union_right _ (mem_union_left _ ?_))
      exact mem_biUnion.mpr ⟨a, List.mem_toFinset.mpr ha, mem_filter.mpr ⟨mem_univ _, by
        push_cast; exact ha_le⟩⟩
    · refine mem_union_right _ (mem_union_right _ (mem_union_right _ ?_))
      exact mem_biUnion.mpr ⟨u', List.mem_toFinset.mpr hu', mem_filter.mpr ⟨mem_univ _, by
        push_cast; exact hu'_le⟩⟩
  have hS0 : S0.card ≤ t + 1 := by
    rw [← card_range (t + 1)]
    exact card_le_card_of_injOn (fun v ↦ v.val)
      (fun v hv ↦ by
        dsimp only [S0] at hv
        rw [mem_coe, mem_filter] at hv
        rw [mem_coe, mem_range]
        dsimp only; omega)
      (fun v₁ _ v₂ _ h ↦ Fin.ext h)
  have hS1 : S1.card ≤ t + 1 := by
    rw [← card_range (t + 1)]
    exact card_le_card_of_injOn (fun v : Fin (n + 2) ↦ n + 1 - v.val)
      (fun v hv ↦ by
        dsimp only [S1] at hv
        rw [mem_coe, mem_filter] at hv
        rw [mem_coe, mem_range]
        dsimp only; omega)
      (fun v₁ hu₁ v₂ hu₂ h ↦ by
        dsimp only [S1] at hu₁ hu₂
        rw [mem_coe, mem_filter] at hu₁ hu₂
        dsimp only at h
        exact Fin.ext (by omega))
  have hS2 : S2.card ≤ ancs.length * (4 * t + 1) := by
    refine card_biUnion_le.trans ?_
    calc ∑ a ∈ ancs.toFinset,
          (univ.filter fun v : Fin (n + 2) ↦
            |(v.val : ℤ) - (a.val : ℤ)| ≤ ((2 * t : ℕ) : ℤ)).card
        ≤ ∑ _a ∈ ancs.toFinset, (2 * (2 * t) + 1) :=
          sum_le_sum fun a _ ↦ card_filter_abs_le (n + 2) a.val (2 * t)
      _ = ancs.toFinset.card * (4 * t + 1) := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ancs.length * (4 * t + 1) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le ancs)
  have hS3 : S3.card ≤ uList.length * (2 * (t + 1) + 1) := by
    refine card_biUnion_le.trans ?_
    calc ∑ u' ∈ uList.toFinset,
          (univ.filter fun v : Fin (n + 2) ↦
            |(v.val : ℤ) - (u'.val : ℤ)| ≤ ((t + 1 : ℕ) : ℤ)).card
        ≤ ∑ _u' ∈ uList.toFinset, (2 * (t + 1) + 1) :=
          sum_le_sum fun u' _ ↦ card_filter_abs_le (n + 2) u'.val (t + 1)
      _ = uList.toFinset.card * (2 * (t + 1) + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ uList.length * (2 * (t + 1) + 1) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le uList)
  calc (badV n t ancs uList).card
      ≤ S0.card + (S1.card + (S2.card + S3.card)) :=
        (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left ((card_union_le _ _).trans
            (Nat.add_le_add_left (card_union_le _ _) _)) _))
    _ ≤ (t + 1) + ((t + 1) + (ancs.length * (4 * t + 1) + uList.length * (2 * (t + 1) + 1))) := by
        omega
    _ = 2 * t + 2 + ancs.length * (4 * t + 1) + uList.length * (2 * (t + 1) + 1) := by omega

private def buildTreeCPS (n t D : ℕ)
    (cont : (List (Bool × ℤ) → Fin (n + 2)) →
      List (List (Bool × ℤ)) → List (Fin (n + 2)) → QueryTree (n + 2) D)
    (anc : List (Bool × ℤ) → Fin (n + 2))
    (done : List (List (Bool × ℤ))) (uList : List (Fin (n + 2))) :
    (rem : List UCState) → QueryTree (n + 2) (D + 3 * rem.length)
  | [] => cont anc done uList
  | (d, L) :: rest =>
    let q₁ : Fin (n + 2) := ⟨(((anc L).val : ℤ) + d).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩
    let b₁ := badU n t (done.map anc) uList
    .node q₁ b₁ fun u ↦
      let q₂L := dhnStepLeft n u
      let b₂L := badV n t (done.map anc) (u :: uList)
      .node q₂L b₂L fun vL ↦
        let anc₁ := Function.update anc ((false, d) :: L) vL
        let done₁ := ((false, d) :: L) :: done
        let q₂R := dhnStepRight n u
        let b₂R := badV n t (done₁.map anc₁) (u :: uList)
        .node q₂R b₂R fun vR ↦
          let anc₂ := Function.update anc₁ ((true, d) :: L) vR
          let done₂ := ((true, d) :: L) :: done₁
          buildTreeCPS n t D cont anc₂ done₂ (u :: uList) rest

/-- Layer-by-layer query tree checking separation of all universal-cover anchors up to depth `t`. -/
def buildLayerLoop (n t : ℕ) (anc : List (Bool × ℤ) → Fin (n + 2))
    (done : List (List (Bool × ℤ))) (uList : List (Fin (n + 2))) (m : ℕ) :
    ∀ k : ℕ, QueryTree (n + 2) (remDepth t m k)
  | 0 => .pass
  | k + 1 =>
    buildTreeCPS n t (remDepth t (m + 1) k)
      (fun anc' done' uList' ↦ buildLayerLoop n t anc' done' uList' (m + 1) k)
      anc done uList (layerKeys t m)

/-- Anchor vertex on `Fin (n + 2)` associated to a universal-cover branch history `L`. -/
def branchAnchor (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    List (Bool × ℤ) → Fin (n + 2)
  | [] => x
  | (b, d) :: rest =>
      let a := branchAnchor n σ x rest
      let p : Fin (n + 2) := ⟨((a.val : ℤ) + d).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩
      let u := σ p
      σ (if b then dhnStepRight n u else dhnStepLeft n u)

lemma branchAnchor_nil (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2)) :
    branchAnchor n σ x [] = x := by rfl

lemma branchAnchor_cons (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (x : Fin (n + 2))
    (b : Bool) (d : ℤ) (rest : List (Bool × ℤ)) :
    branchAnchor n σ x ((b, d) :: rest) =
      let a := branchAnchor n σ x rest
      let p : Fin (n + 2) := ⟨((a.val : ℤ) + d).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩
      let u := σ p
      σ (if b then dhnStepRight n u else dhnStepLeft n u) := by rfl

/-- Exact integer arithmetic for non-wrapping modular shifts inside `[1, n]`. -/
lemma shift_val_eq {n t : ℕ} (a : Fin (n + 2)) (d : ℤ)
    (ha1 : t + 1 ≤ a.val) (ha2 : a.val + t + 1 ≤ n + 1)
    (hd1 : -(t : ℤ) ≤ d) (hd2 : d ≤ (t : ℤ)) :
    (((⟨((a.val : ℤ) + d).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)).val : ℤ) =
      (a.val : ℤ) + d) := by
  have hpos : 0 ≤ (a.val : ℤ) + d := by omega
  have hlt : ((a.val : ℤ) + d).toNat < n + 2 := by omega
  have hmod : ((a.val : ℤ) + d).toNat % (n + 2) = ((a.val : ℤ) + d).toNat :=
    Nat.mod_eq_of_lt hlt
  dsimp only
  rw [hmod]
  omega

private def TreeStateInv (n t m : ℕ)
    (A : Finset (Fin (n + 2))) (f : Fin (n + 2) → Fin (n + 2))
    (anc : List (Bool × ℤ) → Fin (n + 2))
    (done : List (List (Bool × ℤ))) (uList : List (Fin (n + 2)))
    (rem : List UCState) : Prop :=
  Set.InjOn f (A : Set (Fin (n + 2))) ∧
  done.Nodup ∧
  rem.Nodup ∧
  (∀ p ∈ rem, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ (t : ℤ) ∧ p.2.length = m ∧ p.2 ∈ done ∧
    ∀ b : Bool, (b, p.1) :: p.2 ∉ done) ∧
  (∀ L ∈ done, t + 1 ≤ (anc L).val ∧ (anc L).val + t + 1 ≤ n + 1) ∧
  (∀ L₁ ∈ done, ∀ L₂ ∈ done, L₁ ≠ L₂ →
    2 * (t : ℤ) < |((anc L₁).val : ℤ) - ((anc L₂).val : ℤ)|) ∧
  (∀ L ∈ done, ∀ u' ∈ uList,
    (t : ℤ) + 1 < |((anc L).val : ℤ) - (u'.val : ℤ)|) ∧
  (∀ a ∈ A, (∃ u' ∈ uList, a = dhnStepLeft n u' ∨ a = dhnStepRight n u') ∨
    (∃ d' L', -(t : ℤ) ≤ d' ∧ d' ≤ (t : ℤ) ∧ L' ∈ done ∧ L'.length ≤ m ∧
      (L'.length < m ∨ (d', L') ∉ rem) ∧ (a.val : ℤ) = ((anc L').val : ℤ) + d'))

private lemma buildTreeCPS_valid (n t m D maxA maxU : ℕ)
    (hK : 2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1) ≥
      4 + maxA * (2 * (t + 1) + 1) + maxU * 5)
    (cont : (List (Bool × ℤ) → Fin (n + 2)) →
      List (List (Bool × ℤ)) → List (Fin (n + 2)) → QueryTree (n + 2) D) :
    ∀ (rem : List UCState) (A : Finset (Fin (n + 2))) (f : Fin (n + 2) → Fin (n + 2))
      (anc : List (Bool × ℤ) → Fin (n + 2))
      (done : List (List (Bool × ℤ))) (uList : List (Fin (n + 2))),
      (∀ (A' : Finset (Fin (n + 2))) (f' : Fin (n + 2) → Fin (n + 2))
        (anc' : List (Bool × ℤ) → Fin (n + 2))
        (done' : List (List (Bool × ℤ))) (uList' : List (Fin (n + 2))),
        done'.length ≤ done.length + 2 * rem.length →
        uList'.length ≤ uList.length + rem.length →
        (∀ L ∈ done, L ∈ done') →
        (∀ p ∈ rem, (false, p.1) :: p.2 ∈ done' ∧ (true, p.1) :: p.2 ∈ done') →
        (∀ L ∈ done', L.length ≤ m + 1) →
        Set.InjOn f' (A' : Set (Fin (n + 2))) →
        done'.Nodup →
        (∀ L ∈ done', t + 1 ≤ (anc' L).val ∧ (anc' L).val + t + 1 ≤ n + 1) →
        (∀ L₁ ∈ done', ∀ L₂ ∈ done', L₁ ≠ L₂ →
          2 * (t : ℤ) < |((anc' L₁).val : ℤ) - ((anc' L₂).val : ℤ)|) →
        (∀ L ∈ done', ∀ u' ∈ uList',
          (t : ℤ) + 1 < |((anc' L).val : ℤ) - (u'.val : ℤ)|) →
        (∀ a ∈ A', (∃ u' ∈ uList', a = dhnStepLeft n u' ∨ a = dhnStepRight n u') ∨
          (∃ d' L', -(t : ℤ) ≤ d' ∧ d' ≤ (t : ℤ) ∧ L' ∈ done' ∧ L'.length < m + 1 ∧
            (a.val : ℤ) = ((anc' L').val : ℤ) + d')) →
        TreeValid (2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1)) A' f'
          (cont anc' done' uList')) →
      done.length + 2 * rem.length ≤ maxA →
      uList.length + rem.length ≤ maxU →
      (∀ L ∈ done, L.length ≤ m + 1) →
      TreeStateInv n t m A f anc done uList rem →
      TreeValid (2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1)) A f
        (buildTreeCPS n t D cont anc done uList rem)
  | [], A, f, anc, done, uList, hcont, _, _, hlen_d, hinv => by
    rcases hinv with ⟨hinj, hdn, _, _, hbd, hsep, husep, hA⟩
    refine hcont A f anc done uList (by simp) (by simp) (fun _ h ↦ h)
      (fun _ h ↦ False.elim (List.not_mem_nil h)) hlen_d hinj hdn hbd hsep husep fun a ha ↦ ?_
    rcases hA a ha with h | ⟨d', L', hd1', hd2', hL', hlen', _, hval'⟩
    · exact Or.inl h
    · exact Or.inr ⟨d', L', hd1', hd2', hL', Nat.lt_succ_of_le hlen', hval'⟩
  | (d, L) :: rest, A, f, anc, done, uList, hcont, hmaxA, hmaxU, hlen_d, hinv => by
    rcases hinv with ⟨hinj, hdone_nodup, hrem_nodup, hrem_props, hanc_bd, hanc_sep, hu_sep, hA⟩
    have hrem_nodup' : rest.Nodup := (List.nodup_cons.mp hrem_nodup).2
    have hdl_not_rest : (d, L) ∉ rest := (List.nodup_cons.mp hrem_nodup).1
    have hdl_prop := hrem_props (d, L) List.mem_cons_self
    rcases hdl_prop with ⟨hd1, hd2, hL_len, hL_done, hb_not_done⟩
    have hL_bd := hanc_bd L hL_done
    let q₁ : Fin (n + 2) := ⟨(((anc L).val : ℤ) + d).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩
    have hq₁_val : (q₁.val : ℤ) = (anc L).val + d :=
      shift_val_eq (anc L) d hL_bd.1 hL_bd.2 hd1 hd2
    have hq₁_not_A : q₁ ∉ A := by
      intro hmem
      rcases hA q₁ hmem with
        ⟨u', hu', hstep⟩ | ⟨d', L', hd1', hd2', hL'_done, _, hlt_or, hval'⟩
      · rcases lt_abs.mp (hu_sep L hL_done u' hu') with hsep | hsep <;>
          ( rcases hstep with hst | hst <;> have hv := congrArg Fin.val hst
            · rw [dhnStepLeft_val] at hv; split_ifs at hv <;> omega
            · rw [dhnStepRight_val] at hv; split_ifs at hv <;> omega )
      · have hLL' : L' ≠ L ∨ (d', L') ≠ (d, L) := by
          rcases hlt_or with hlt | hnot
          · left; intro heq; rw [heq, hL_len] at hlt; omega
          · right; exact fun h ↦ hnot (h ▸ List.mem_cons_self)
        by_cases hLL : L' = L
        · subst hLL
          have hdd : d' ≠ d := by
            rcases hLL' with h | h
            · exact absurd rfl h
            · exact fun hd_eq ↦ h (Prod.ext hd_eq rfl)
          omega
        · rcases lt_abs.mp (hanc_sep L' hL'_done L hL_done hLL) with hsep | hsep <;> omega
    have hb₁_card : (badU n t (done.map anc) uList).card ≤
        2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1) := by
      refine (card_badU_le n t (done.map anc) uList).trans ?_
      rw [List.length_map]
      have hd_le : done.length ≤ maxA := by simp only [List.length_cons] at hmaxA; omega
      have hu_le : uList.length ≤ maxU := by simp only [List.length_cons] at hmaxU; omega
      have h1 : done.length * (2 * (t + 1) + 1) ≤ maxA * (2 * (t + 1) + 1) :=
        Nat.mul_le_mul_right _ hd_le
      have h2 : uList.length * 5 ≤ maxU * 5 := Nat.mul_le_mul_right _ hu_le
      omega
    refine ⟨hq₁_not_A, hb₁_card, fun u hu_img hu_bad ↦ ?_⟩
    rw [badU, mem_filter, not_and] at hu_bad
    have hu_prop := hu_bad (mem_univ u)
    push Not at hu_prop
    rcases hu_prop with ⟨hu_gt1, hu_ltn, hu_anc_sep, hu_u_sep⟩
    have hu_in : 2 ≤ u.val ∧ u.val + 1 ≤ n := by omega
    let A₁ := insert q₁ A
    let f₁ := Function.update f q₁ u
    let q₂L := dhnStepLeft n u
    have hq₂L_val : q₂L.val = u.val - 1 := by
      rw [dhnStepLeft_val]; split_ifs <;> omega
    have hq₂L_not_A₁ : q₂L ∉ A₁ := by
      intro hmem
      rw [mem_insert] at hmem
      rcases hmem with heq | hmem
      · have hv := congrArg Fin.val heq
        rcases lt_abs.mp (hu_anc_sep (anc L) (List.mem_map_of_mem hL_done)) with hsep | hsep <;>
          omega
      · rcases hA q₂L hmem with
          ⟨u', hu', hstep⟩ | ⟨d', L', hd1', hd2', hL'_done, _, _, hval'⟩
        · rcases lt_abs.mp (hu_u_sep u' hu') with hsep | hsep <;>
            ( rcases hstep with hst | hst <;> have hv := congrArg Fin.val hst
              · rw [hq₂L_val, dhnStepLeft_val] at hv; split_ifs at hv <;> omega
              · rw [hq₂L_val, dhnStepRight_val] at hv; split_ifs at hv <;> omega )
        · rcases lt_abs.mp (hu_anc_sep (anc L') (List.mem_map_of_mem hL'_done)) with hsep | hsep <;>
            omega
    have hb₂L_card : (badV n t (done.map anc) (u :: uList)).card ≤
        2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1) := by
      refine (card_badV_le n t (done.map anc) (u :: uList)).trans ?_
      rw [List.length_map, List.length_cons]
      have hd_le : done.length ≤ maxA := by simp only [List.length_cons] at hmaxA; omega
      have hu_le : uList.length + 1 ≤ maxU := by simp only [List.length_cons] at hmaxU; omega
      have h1 : done.length * (4 * t + 1) ≤ maxA * (4 * t + 1) :=
        Nat.mul_le_mul_right _ hd_le
      have h2 : (uList.length + 1) * (2 * (t + 1) + 1) ≤ maxU * (2 * (t + 1) + 1) :=
        Nat.mul_le_mul_right _ hu_le
      omega
    have hinj_f₁ : Set.InjOn f₁ (A₁ : Set (Fin (n + 2))) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rw [mem_coe, mem_insert] at ha₁ ha₂
      rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
      · rfl
      · have hne : a₂ ≠ q₁ := fun h ↦ hq₁_not_A (h ▸ ha₂)
        simp only [f₁, Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₂, ha₂, heq.symm⟩) hu_img
      · have hne : a₁ ≠ q₁ := fun h ↦ hq₁_not_A (h ▸ ha₁)
        simp only [f₁, Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₁, ha₁, heq⟩) hu_img
      · have hne1 : a₁ ≠ q₁ := fun h ↦ hq₁_not_A (h ▸ ha₁)
        have hne2 : a₂ ≠ q₁ := fun h ↦ hq₁_not_A (h ▸ ha₂)
        simp only [f₁, Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
        exact hinj ha₁ ha₂ heq
    refine ⟨hq₂L_not_A₁, hb₂L_card, fun vL hvL_img hvL_bad ↦ ?_⟩
    rw [badV, mem_filter, not_and] at hvL_bad
    have hvL_prop := hvL_bad (mem_univ vL)
    push Not at hvL_prop
    rcases hvL_prop with ⟨hvL_gtt, hvL_ltn, hvL_anc_sep, hvL_u_sep⟩
    let anc₁ := Function.update anc ((false, d) :: L) vL
    let done₁ := ((false, d) :: L) :: done
    let A₂ := insert q₂L A₁
    let f₂ := Function.update f₁ q₂L vL
    let q₂R := dhnStepRight n u
    have hq₂R_val : q₂R.val = u.val + 1 := by
      rw [dhnStepRight_val]; split_ifs <;> omega
    have hq₂R_not_A₂ : q₂R ∉ A₂ := by
      intro hmem
      rw [mem_insert, mem_insert] at hmem
      rcases hmem with heq | heq | hmem
      · exact (dhnStepLeft_ne_dhnStepRight n u).symm heq
      · have hv := congrArg Fin.val heq
        rcases lt_abs.mp (hu_anc_sep (anc L) (List.mem_map_of_mem hL_done)) with hsep | hsep <;>
          omega
      · rcases hA q₂R hmem with
          ⟨u', hu', hstep⟩ | ⟨d', L', hd1', hd2', hL'_done, _, _, hval'⟩
        · rcases lt_abs.mp (hu_u_sep u' hu') with hsep | hsep <;>
            ( rcases hstep with hst | hst <;> have hv := congrArg Fin.val hst
              · rw [hq₂R_val, dhnStepLeft_val] at hv; split_ifs at hv; omega
              · rw [hq₂R_val, dhnStepRight_val] at hv; split_ifs at hv <;> omega )
        · rcases lt_abs.mp (hu_anc_sep (anc L') (List.mem_map_of_mem hL'_done)) with hsep | hsep <;>
            omega
    have hb₂R_card : (badV n t (done₁.map anc₁) (u :: uList)).card ≤
        2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1) := by
      refine (card_badV_le n t (done₁.map anc₁) (u :: uList)).trans ?_
      rw [List.length_map, List.length_cons, List.length_cons]
      have hd_le : done.length + 1 ≤ maxA := by simp only [List.length_cons] at hmaxA; omega
      have hu_le : uList.length + 1 ≤ maxU := by simp only [List.length_cons] at hmaxU; omega
      have h1 : (done.length + 1) * (4 * t + 1) ≤ maxA * (4 * t + 1) :=
        Nat.mul_le_mul_right _ hd_le
      have h2 : (uList.length + 1) * (2 * (t + 1) + 1) ≤ maxU * (2 * (t + 1) + 1) :=
        Nat.mul_le_mul_right _ hu_le
      omega
    have hinj_f₂ : Set.InjOn f₂ (A₂ : Set (Fin (n + 2))) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rw [mem_coe, mem_insert] at ha₁ ha₂
      rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
      · rfl
      · have hne : a₂ ≠ q₂L := fun h ↦ hq₂L_not_A₁ (h ▸ ha₂)
        simp only [f₂, Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₂, ha₂, heq.symm⟩) hvL_img
      · have hne : a₁ ≠ q₂L := fun h ↦ hq₂L_not_A₁ (h ▸ ha₁)
        simp only [f₂, Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₁, ha₁, heq⟩) hvL_img
      · have hne1 : a₁ ≠ q₂L := fun h ↦ hq₂L_not_A₁ (h ▸ ha₁)
        have hne2 : a₂ ≠ q₂L := fun h ↦ hq₂L_not_A₁ (h ▸ ha₂)
        simp only [f₂, Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
        exact hinj_f₁ ha₁ ha₂ heq
    refine ⟨hq₂R_not_A₂, hb₂R_card, fun vR hvR_img hvR_bad ↦ ?_⟩
    rw [badV, mem_filter, not_and] at hvR_bad
    have hvR_prop := hvR_bad (mem_univ vR)
    push Not at hvR_prop
    rcases hvR_prop with ⟨hvR_gtt, hvR_ltn, hvR_anc_sep, hvR_u_sep⟩
    let anc₂ := Function.update anc₁ ((true, d) :: L) vR
    let done₂ := ((true, d) :: L) :: done₁
    let A₃ := insert q₂R A₂
    let f₃ := Function.update f₂ q₂R vR
    have hinj_f₃ : Set.InjOn f₃ (A₃ : Set (Fin (n + 2))) := by
      intro a₁ ha₁ a₂ ha₂ heq
      rw [mem_coe, mem_insert] at ha₁ ha₂
      rcases ha₁ with rfl | ha₁ <;> rcases ha₂ with rfl | ha₂
      · rfl
      · have hne : a₂ ≠ q₂R := fun h ↦ hq₂R_not_A₂ (h ▸ ha₂)
        simp only [f₃, Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₂, ha₂, heq.symm⟩) hvR_img
      · have hne : a₁ ≠ q₂R := fun h ↦ hq₂R_not_A₂ (h ▸ ha₁)
        simp only [f₃, Function.update_self, Function.update_of_ne hne] at heq
        exact absurd (mem_image.mpr ⟨a₁, ha₁, heq⟩) hvR_img
      · have hne1 : a₁ ≠ q₂R := fun h ↦ hq₂R_not_A₂ (h ▸ ha₁)
        have hne2 : a₂ ≠ q₂R := fun h ↦ hq₂R_not_A₂ (h ▸ ha₂)
        simp only [f₃, Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
        exact hinj_f₂ ha₁ ha₂ heq
    have hf_not_done : (false, d) :: L ∉ done := hb_not_done false
    have ht_not_done₁ : (true, d) :: L ∉ done₁ := by
      intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · cases (List.cons.inj h).1
      · exact hb_not_done true h
    have hanc₁_old : ∀ L' ∈ done, anc₁ L' = anc L' := fun L' hL' ↦
      Function.update_of_ne (fun (h : L' = (false, d) :: L) ↦ hf_not_done (h ▸ hL')) vL anc
    have hanc₂_old : ∀ L' ∈ done, anc₂ L' = anc L' := fun L' hL' ↦ by
      have hne : L' ≠ (true, d) :: L := by
        rintro rfl
        exact ht_not_done₁ (List.mem_cons_of_mem _ hL')
      dsimp only [anc₂]
      rw [Function.update_of_ne hne vR anc₁, hanc₁_old L' hL']
    have hanc₂_f : anc₂ ((false, d) :: L) = vL := by
      have hne : (false, d) :: L ≠ (true, d) :: L := by simp
      dsimp only [anc₂]
      rw [Function.update_of_ne hne vR anc₁]
      exact Function.update_self _ _ _
    have hanc₂_t : anc₂ ((true, d) :: L) = vR := Function.update_self _ _ _
    have hvR_vL_sep : 2 * (t : ℤ) < |(vR.val : ℤ) - (vL.val : ℤ)| := by
      have h := hvR_anc_sep (anc₁ ((false, d) :: L))
        (List.mem_map_of_mem List.mem_cons_self)
      simpa [anc₁] using h
    have hvR_done_sep : ∀ L' ∈ done, 2 * (t : ℤ) < |(vR.val : ℤ) - ((anc L').val : ℤ)| := by
      intro L' hL'
      have h := hvR_anc_sep (anc₁ L')
        (List.mem_map_of_mem (List.mem_cons_of_mem _ hL'))
      rwa [hanc₁_old L' hL'] at h
    have hvL_done_sep : ∀ L' ∈ done, 2 * (t : ℤ) < |(vL.val : ℤ) - ((anc L').val : ℤ)| := by
      intro L' hL'
      exact hvL_anc_sep (anc L') (List.mem_map_of_mem hL')
    refine buildTreeCPS_valid n t m D maxA maxU hK cont rest A₃ f₃ anc₂ done₂ (u :: uList)
      ?_ (by dsimp only [done₂, done₁]; simp only [List.length_cons] at hmaxA ⊢; omega)
      (by simp only [List.length_cons] at hmaxU ⊢; omega) ?_ ?_
    · intro A' f' anc' done' uList' hlenA' hlenU' hsub₂ hrest' hlen_d' hinj' hdn' hbd' hsep'
        husep' hA'
      dsimp only [done₂, done₁] at hlenA'
      refine hcont A' f' anc' done' uList'
        (by simp only [List.length_cons] at hlenA' ⊢; omega)
        (by simp only [List.length_cons] at hlenU' ⊢; omega)
        (fun L' hL' ↦ hsub₂ L' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL')))
        (fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hsub₂ _ (List.mem_cons_of_mem _ List.mem_cons_self),
              hsub₂ _ List.mem_cons_self⟩
          · exact hrest' p hp)
        hlen_d' hinj' hdn' hbd' hsep' husep' hA'
    · intro L' hL'
      rcases List.mem_cons.mp hL' with rfl | hL'
      · simp [hL_len]
      · rcases List.mem_cons.mp hL' with rfl | hL'
        · simp [hL_len]
        · exact hlen_d L' hL'
    refine ⟨hinj_f₃, ?_, hrem_nodup', ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨ht_not_done₁, List.nodup_cons.mpr ⟨hf_not_done, hdone_nodup⟩⟩
    · intro p hp
      rcases hrem_props p (List.mem_cons_of_mem _ hp) with ⟨hp1, hp2, hplen, hpL, hpb⟩
      refine ⟨hp1, hp2, hplen, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpL),
        fun b hmem ↦ ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · rcases p with ⟨dp, Lp⟩
        have hc := List.cons.inj heq
        have hdp : dp = d := congrArg Prod.snd hc.1
        have hLp : Lp = L := hc.2
        subst hdp; subst hLp
        exact hdl_not_rest hp
      · rcases List.mem_cons.mp hmem with heq | hmem
        · rcases p with ⟨dp, Lp⟩
          have hc := List.cons.inj heq
          have hdp : dp = d := congrArg Prod.snd hc.1
          have hLp : Lp = L := hc.2
          subst hdp; subst hLp
          exact hdl_not_rest hp
        · exact hpb b hmem
    · intro L' hL'
      rcases List.mem_cons.mp hL' with rfl | hL'
      · rw [hanc₂_t]; omega
      · rcases List.mem_cons.mp hL' with rfl | hL'
        · rw [hanc₂_f]; omega
        · rw [hanc₂_old L' hL']; exact hanc_bd L' hL'
    · intro L₁ hL₁ L₂ hL₂ hne
      rcases List.mem_cons.mp hL₁ with rfl | hL₁ <;>
        rcases List.mem_cons.mp hL₂ with rfl | hL₂
      · exact absurd rfl hne
      · rcases List.mem_cons.mp hL₂ with rfl | hL₂
        · rw [hanc₂_t, hanc₂_f]; exact hvR_vL_sep
        · rw [hanc₂_t, hanc₂_old L₂ hL₂]; exact hvR_done_sep L₂ hL₂
      · rcases List.mem_cons.mp hL₁ with rfl | hL₁
        · rw [hanc₂_f, hanc₂_t, abs_sub_comm]; exact hvR_vL_sep
        · rw [hanc₂_old L₁ hL₁, hanc₂_t, abs_sub_comm]; exact hvR_done_sep L₁ hL₁
      · rcases List.mem_cons.mp hL₁ with rfl | hL₁ <;>
          rcases List.mem_cons.mp hL₂ with rfl | hL₂
        · exact absurd rfl hne
        · rw [hanc₂_f, hanc₂_old L₂ hL₂]; exact hvL_done_sep L₂ hL₂
        · rw [hanc₂_old L₁ hL₁, hanc₂_f, abs_sub_comm]; exact hvL_done_sep L₁ hL₁
        · rw [hanc₂_old L₁ hL₁, hanc₂_old L₂ hL₂]; exact hanc_sep L₁ hL₁ L₂ hL₂ hne
    · intro L' hL' u' hu'
      rcases List.mem_cons.mp hu' with rfl | hu'
      · rcases List.mem_cons.mp hL' with rfl | hL'
        · rw [hanc₂_t]; exact hvR_u_sep _ List.mem_cons_self
        · rcases List.mem_cons.mp hL' with rfl | hL'
          · rw [hanc₂_f]; exact hvL_u_sep _ List.mem_cons_self
          · rw [hanc₂_old L' hL', abs_sub_comm]
            exact hu_anc_sep (anc L') (List.mem_map_of_mem hL')
      · rcases List.mem_cons.mp hL' with rfl | hL'
        · rw [hanc₂_t]; exact hvR_u_sep u' (List.mem_cons_of_mem _ hu')
        · rcases List.mem_cons.mp hL' with rfl | hL'
          · rw [hanc₂_f]; exact hvL_u_sep u' (List.mem_cons_of_mem _ hu')
          · rw [hanc₂_old L' hL']; exact hu_sep L' hL' u' hu'
    · intro a ha
      rw [mem_insert, mem_insert, mem_insert] at ha
      rcases ha with rfl | rfl | rfl | ha
      · exact Or.inl ⟨u, List.mem_cons_self, Or.inr rfl⟩
      · exact Or.inl ⟨u, List.mem_cons_self, Or.inl rfl⟩
      · refine Or.inr ⟨d, L, hd1, hd2,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL_done), hL_len.le,
          Or.inr hdl_not_rest, ?_⟩
        rw [hanc₂_old L hL_done]
        exact hq₁_val
      · rcases hA a ha with
          ⟨u', hu', hstep⟩ | ⟨d', L', hd1', hd2', hL'_done, hlen', hlt_or, hval'⟩
        · exact Or.inl ⟨u', List.mem_cons_of_mem _ hu', hstep⟩
        · refine Or.inr ⟨d', L', hd1', hd2',
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL'_done), hlen', ?_, ?_⟩
          · rcases hlt_or with hlt | hnot
            · exact Or.inl hlt
            · exact Or.inr fun hmem ↦ hnot (List.mem_cons_of_mem _ hmem)
          · rw [hanc₂_old L' hL'_done]
            exact hval'

private lemma evalTree_buildTreeCPS_true (n t : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (x : Fin (n + 2)) (D : ℕ)
    (cont : (List (Bool × ℤ) → Fin (n + 2)) →
      List (List (Bool × ℤ)) → List (Fin (n + 2)) → QueryTree (n + 2) D) :
    ∀ (rem : List UCState) (anc : List (Bool × ℤ) → Fin (n + 2))
      (done : List (List (Bool × ℤ))) (uList : List (Fin (n + 2))),
      done.Nodup →
      (∀ L ∈ done, t + 1 ≤ (anc L).val ∧ (anc L).val + t + 1 ≤ n + 1) →
      (∀ L₁ ∈ done, ∀ L₂ ∈ done, L₁ ≠ L₂ →
        2 * (t : ℤ) < |((anc L₁).val : ℤ) - ((anc L₂).val : ℤ)|) →
      (∀ p ∈ rem, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ (t : ℤ) ∧ p.2 ∈ done ∧
        ∀ b : Bool, (b, p.1) :: p.2 ∉ done) →
      (∀ L ∈ done, anc L = branchAnchor n σ x L) →
      rem.Nodup →
      evalTree σ (buildTreeCPS n t D cont anc done uList rem) = true →
      ∃ (anc' : List (Bool × ℤ) → Fin (n + 2))
        (done' : List (List (Bool × ℤ))) (uList' : List (Fin (n + 2))),
        evalTree σ (cont anc' done' uList') = true ∧
        done'.Nodup ∧
        (∀ L ∈ done, L ∈ done') ∧
        (∀ p ∈ rem, (false, p.1) :: p.2 ∈ done' ∧ (true, p.1) :: p.2 ∈ done') ∧
        (∀ L ∈ done', t + 1 ≤ (anc' L).val ∧ (anc' L).val + t + 1 ≤ n + 1) ∧
        (∀ L₁ ∈ done', ∀ L₂ ∈ done', L₁ ≠ L₂ →
          2 * (t : ℤ) < |((anc' L₁).val : ℤ) - ((anc' L₂).val : ℤ)|) ∧
        (∀ L ∈ done', anc' L = branchAnchor n σ x L) ∧
        (∀ L' ∈ done', L' ∈ done ∨ ∃ p ∈ rem, L' = (false, p.1) :: p.2 ∨ L' = (true, p.1) :: p.2)
  | [], anc, done, uList, hdn, hbd, hsep, _, hanch, _, hev =>
    ⟨anc, done, uList, hev, hdn, fun _ h ↦ h, fun _ h ↦ False.elim (List.not_mem_nil h),
      hbd, hsep, hanch, fun _ h ↦ Or.inl h⟩
  | (d, L) :: rest, anc, done, uList, hdn, hbd, hsep, hrem, hanch, hrem_nd, heval => by
    have hrem_nd' : rest.Nodup := (List.nodup_cons.mp hrem_nd).2
    have hdl_not_rest : (d, L) ∉ rest := (List.nodup_cons.mp hrem_nd).1
    rcases hrem (d, L) List.mem_cons_self with ⟨hd1, hd2, hL_done, hb_not_done⟩
    dsimp only [buildTreeCPS, evalTree] at heval
    split_ifs at heval with hb1 hb2L hb2R
    let q₁ : Fin (n + 2) := ⟨(((anc L).val : ℤ) + d).toNat % (n + 2), Nat.mod_lt _ (by omega)⟩
    let u := σ q₁
    let anc₁ := Function.update anc ((false, d) :: L) (σ (dhnStepLeft n u))
    let done₁ := ((false, d) :: L) :: done
    let anc₂ := Function.update anc₁ ((true, d) :: L) (σ (dhnStepRight n u))
    let done₂ := ((true, d) :: L) :: done₁
    have hb2L' : σ (dhnStepLeft n u) ∉ badV n t (done.map anc) (u :: uList) := hb2L
    have hb2R' : σ (dhnStepRight n u) ∉ badV n t (done₁.map anc₁) (u :: uList) := hb2R
    rw [badV, mem_filter, not_and] at hb2L' hb2R'
    have hvL := hb2L' (mem_univ _)
    have hvR := hb2R' (mem_univ _)
    push Not at hvL hvR
    have hf_not_done : (false, d) :: L ∉ done := hb_not_done false
    have ht_not_done₁ : (true, d) :: L ∉ done₁ := by
      intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact Bool.noConfusion (congrArg Prod.fst (List.cons.inj h).1).symm
      · exact hb_not_done true h
    have hanc₁_old : ∀ L' ∈ done, anc₁ L' = anc L' := fun L' hL' ↦
      Function.update_of_ne (fun (h : L' = (false, d) :: L) ↦ hf_not_done (h ▸ hL')) _ _
    have hanc₂_old : ∀ L' ∈ done, anc₂ L' = anc L' := fun L' hL' ↦ by
      have hne : L' ≠ (true, d) :: L := fun h ↦ ht_not_done₁ (List.mem_cons_of_mem _ (h ▸ hL'))
      dsimp only [anc₂]
      rw [Function.update_of_ne hne, hanc₁_old L' hL']
    have hanc₂_f : anc₂ ((false, d) :: L) = σ (dhnStepLeft n u) := by
      have hne : (false, d) :: L ≠ (true, d) :: L :=
        fun h ↦ Bool.noConfusion (congrArg Prod.fst (List.cons.inj h).1)
      dsimp only [anc₂]
      rw [Function.update_of_ne hne]
      exact Function.update_self _ _ _
    have hanc₂_t : anc₂ ((true, d) :: L) = σ (dhnStepRight n u) := Function.update_self _ _ _
    have hdn₂ : done₂.Nodup :=
      List.nodup_cons.mpr ⟨ht_not_done₁, List.nodup_cons.mpr ⟨hf_not_done, hdn⟩⟩
    have hbd₂ : ∀ L' ∈ done₂, t + 1 ≤ (anc₂ L').val ∧ (anc₂ L').val + t + 1 ≤ n + 1 := by
      intro L' hL'
      rcases List.mem_cons.mp hL' with rfl | hL'
      · rw [hanc₂_t]; omega
      · rcases List.mem_cons.mp hL' with rfl | hL'
        · rw [hanc₂_f]; omega
        · rw [hanc₂_old L' hL']; exact hbd L' hL'
    have hsep₂ : ∀ L₁ ∈ done₂, ∀ L₂ ∈ done₂, L₁ ≠ L₂ →
        2 * (t : ℤ) < |((anc₂ L₁).val : ℤ) - ((anc₂ L₂).val : ℤ)| := by
      have hvR_f := hvR.2.2.1 (anc₁ ((false, d) :: L)) (List.mem_map_of_mem List.mem_cons_self)
      have hvR_d : ∀ L' ∈ done,
          2 * (t : ℤ) < |((σ (dhnStepRight n u)).val : ℤ) - ((anc L').val : ℤ)| :=
        fun L' hL' ↦ by
          simpa [hanc₁_old L' hL'] using
            hvR.2.2.1 (anc₁ L') (List.mem_map_of_mem (List.mem_cons_of_mem _ hL'))
      have hvL_d : ∀ L' ∈ done,
          2 * (t : ℤ) < |((σ (dhnStepLeft n u)).val : ℤ) - ((anc L').val : ℤ)| :=
        fun L' hL' ↦ hvL.2.2.1 (anc L') (List.mem_map_of_mem hL')
      intro L₁ hL₁ L₂ hL₂ hne
      rcases List.mem_cons.mp hL₁ with rfl | hL₁ <;>
        rcases List.mem_cons.mp hL₂ with rfl | hL₂
      · exact absurd rfl hne
      · rcases List.mem_cons.mp hL₂ with rfl | hL₂
        · rw [hanc₂_t, hanc₂_f]; simpa [anc₁] using hvR_f
        · rw [hanc₂_t, hanc₂_old L₂ hL₂]; exact hvR_d L₂ hL₂
      · rcases List.mem_cons.mp hL₁ with rfl | hL₁
        · rw [hanc₂_f, hanc₂_t, abs_sub_comm]; simpa [anc₁] using hvR_f
        · rw [hanc₂_old L₁ hL₁, hanc₂_t, abs_sub_comm]; exact hvR_d L₁ hL₁
      · rcases List.mem_cons.mp hL₁ with rfl | hL₁ <;>
          rcases List.mem_cons.mp hL₂ with rfl | hL₂
        · exact absurd rfl hne
        · rw [hanc₂_f, hanc₂_old L₂ hL₂]; exact hvL_d L₂ hL₂
        · rw [hanc₂_old L₁ hL₁, hanc₂_f, abs_sub_comm]; exact hvL_d L₁ hL₁
        · rw [hanc₂_old L₁ hL₁, hanc₂_old L₂ hL₂]; exact hsep L₁ hL₁ L₂ hL₂ hne
    have hrem₂ : ∀ p ∈ rest, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ (t : ℤ) ∧ p.2 ∈ done₂ ∧
        ∀ b : Bool, (b, p.1) :: p.2 ∉ done₂ := by
      intro p hp
      rcases hrem p (List.mem_cons_of_mem _ hp) with ⟨hp1, hp2, hpL, hpb⟩
      refine ⟨hp1, hp2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpL), fun b hmem ↦ ?_⟩
      rcases List.mem_cons.mp hmem with heq | hmem
      · rcases p with ⟨dp, Lp⟩
        have hc := List.cons.inj heq
        have hp_eq : (dp, Lp) = (d, L) := Prod.ext (congrArg Prod.snd hc.1) hc.2
        exact hdl_not_rest (hp_eq ▸ hp)
      · rcases List.mem_cons.mp hmem with heq | hmem
        · rcases p with ⟨dp, Lp⟩
          have hc := List.cons.inj heq
          have hp_eq : (dp, Lp) = (d, L) := Prod.ext (congrArg Prod.snd hc.1) hc.2
          exact hdl_not_rest (hp_eq ▸ hp)
        · exact hpb b hmem
    have hanch₂ : ∀ L' ∈ done₂, anc₂ L' = branchAnchor n σ x L' := by
      have haL := hanch L hL_done
      intro L' hL'
      rcases List.mem_cons.mp hL' with rfl | hL'
      · rw [hanc₂_t, branchAnchor_cons]; simp only [haL, q₁, u, ite_true]
      · rcases List.mem_cons.mp hL' with rfl | hL'
        · rw [hanc₂_f, branchAnchor_cons]; simp only [haL, q₁, u, Bool.false_eq_true, ite_false]
        · rw [hanc₂_old L' hL']; exact hanch L' hL'
    obtain ⟨anc', done', uList', hev', hdn', hsub', hrest', hbd', hsep', hanch', hfrom'⟩ :=
      evalTree_buildTreeCPS_true n t σ x D cont rest anc₂ done₂ (u :: uList)
        hdn₂ hbd₂ hsep₂ hrem₂ hanch₂ hrem_nd' heval
    refine ⟨anc', done', uList', hev', hdn',
      fun L' hL' ↦ hsub' L' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hL')), ?_,
      hbd', hsep', hanch', ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hsub' _ (List.mem_cons_of_mem _ List.mem_cons_self), hsub' _ List.mem_cons_self⟩
      · exact hrest' p hp
    · intro L' hL'
      rcases hfrom' L' hL' with hmem | ⟨p, hp, hcase⟩
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inr ⟨(d, L), List.mem_cons_self, Or.inr rfl⟩
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact Or.inr ⟨(d, L), List.mem_cons_self, Or.inl rfl⟩
          · exact Or.inl hmem
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hcase⟩

/-- Inductive validity of `buildLayerLoop` across all `k` layers starting at layer `m`. -/
theorem buildLayerLoop_valid (n t : ℕ) (ht1 : 1 ≤ t) :
    ∀ (k m : ℕ) (A : Finset (Fin (n + 2))) (f : Fin (n + 2) → Fin (n + 2))
      (anc : List (Bool × ℤ) → Fin (n + 2))
      (done : List (List (Bool × ℤ))) (uList : List (Fin (n + 2))),
      done.length + 2 * remKeysCount t m k ≤ 1 + 2 * remKeysCount t 0 t →
      uList.length + remKeysCount t m k ≤ remKeysCount t 0 t →
      Set.InjOn f (A : Set (Fin (n + 2))) →
      done.Nodup →
      (∀ L ∈ done, L.length ≤ m) →
      (∀ L ∈ branchLayers t m, L ∈ done) →
      (∀ L ∈ done, t + 1 ≤ (anc L).val ∧ (anc L).val + t + 1 ≤ n + 1) →
      (∀ L₁ ∈ done, ∀ L₂ ∈ done, L₁ ≠ L₂ →
        2 * (t : ℤ) < |((anc L₁).val : ℤ) - ((anc L₂).val : ℤ)|) →
      (∀ L ∈ done, ∀ u' ∈ uList,
        (t : ℤ) + 1 < |((anc L).val : ℤ) - (u'.val : ℤ)|) →
      (∀ a ∈ A, (∃ u' ∈ uList, a = dhnStepLeft n u' ∨ a = dhnStepRight n u') ∨
        (∃ d' L', -(t : ℤ) ≤ d' ∧ d' ≤ (t : ℤ) ∧ L' ∈ done ∧ L'.length < m ∧
          (a.val : ℤ) = ((anc L').val : ℤ) + d')) →
      TreeValid (2 * t + 2 + (1 + 2 * remKeysCount t 0 t) * (4 * t + 1) +
        remKeysCount t 0 t * (2 * (t + 1) + 1)) A f (buildLayerLoop n t anc done uList m k)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, m, A, f, anc, done, uList, hmaxA, hmaxU, hinj, hdn, hlen_done, hcov,
      hbd, hsep, husep, hA => by
    let maxA := 1 + 2 * remKeysCount t 0 t
    let maxU := remKeysCount t 0 t
    have hK : 2 * t + 2 + maxA * (4 * t + 1) + maxU * (2 * (t + 1) + 1) ≥
        4 + maxA * (2 * (t + 1) + 1) + maxU * 5 := by
      have h1 : 4 ≤ 2 * t + 2 := by omega
      have h2 : 2 * (t + 1) + 1 ≤ 4 * t + 1 := by omega
      have h3 : 5 ≤ 2 * (t + 1) + 1 := by omega
      have h4 : maxA * (2 * (t + 1) + 1) ≤ maxA * (4 * t + 1) := Nat.mul_le_mul_left _ h2
      have h5 : maxU * 5 ≤ maxU * (2 * (t + 1) + 1) := Nat.mul_le_mul_left _ h3
      omega
    have hrem_inv : TreeStateInv n t m A f anc done uList (layerKeys t m) := by
      refine ⟨hinj, hdn, nodup_layerKeys t m, ?_, hbd, hsep, husep, ?_⟩
      · intro p hp
        simp only [layerKeys, List.mem_flatMap, List.mem_map, mem_dispList_iff] at hp
        rcases hp with ⟨L, hL, d, ⟨hd1, hd2⟩, rfl⟩
        have hL_len := length_of_mem_branchLayers t m hL
        refine ⟨hd1, hd2, hL_len, hcov L hL, fun b hmem ↦ ?_⟩
        have := hlen_done ((b, d) :: L) hmem
        simp only [List.length_cons, hL_len] at this
        omega
      · intro a ha
        rcases hA a ha with h | ⟨d', L', hd1', hd2', hL', hlt', hval'⟩
        · exact Or.inl h
        · exact Or.inr ⟨d', L', hd1', hd2', hL', hlt'.le, Or.inl hlt', hval'⟩
    have hrem_maxA : done.length + 2 * (layerKeys t m).length ≤ maxA := by
      simp only [remKeysCount] at hmaxA; omega
    have hrem_maxU : uList.length + (layerKeys t m).length ≤ maxU := by
      simp only [remKeysCount] at hmaxU; omega
    refine buildTreeCPS_valid n t m (remDepth t (m + 1) k) maxA maxU hK
      (fun anc' done' uList' ↦ buildLayerLoop n t anc' done' uList' (m + 1) k)
      (layerKeys t m) A f anc done uList ?_ hrem_maxA hrem_maxU
      (fun L hL ↦ (hlen_done L hL).trans (Nat.le_succ m)) hrem_inv
    intro A' f' anc' done' uList' hlenA' hlenU' _ hrest' hlen_d' hinj' hdn' hbd' hsep' husep' hA'
    have hcov' : ∀ L' ∈ branchLayers t (m + 1), L' ∈ done' := by
      intro L' hL'
      rw [mem_branchLayers_succ_iff] at hL'
      rcases hL' with ⟨b, d, L, rfl, hp⟩
      cases b
      · exact (hrest' (d, L) hp).1
      · exact (hrest' (d, L) hp).2
    have hmaxA' : done'.length + 2 * remKeysCount t (m + 1) k ≤ maxA := by
      simp only [remKeysCount] at hmaxA
      omega
    have hmaxU' : uList'.length + remKeysCount t (m + 1) k ≤ maxU := by
      simp only [remKeysCount] at hmaxU
      omega
    exact buildLayerLoop_valid n t ht1 k (m + 1) A' f' anc' done' uList'
      hmaxA' hmaxU' hinj' hdn' hlen_d' hcov' hbd' hsep' husep' hA'

/-- When `σ` passes `buildLayerLoop`, all anchors in `branchLayers t m..m+k` lie in `[t+1, n-t]`
and are pairwise separated by more than `2t`. -/
theorem evalTree_buildLayerLoop_true (n t : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (x : Fin (n + 2)) :
    ∀ (k m : ℕ) (anc : List (Bool × ℤ) → Fin (n + 2))
      (done : List (List (Bool × ℤ))) (uList : List (Fin (n + 2))),
      done.Nodup →
      (∀ L ∈ done, L.length ≤ m) →
      (∀ L ∈ branchLayers t m, L ∈ done) →
      (∀ L ∈ done, t + 1 ≤ (anc L).val ∧ (anc L).val + t + 1 ≤ n + 1) →
      (∀ L₁ ∈ done, ∀ L₂ ∈ done, L₁ ≠ L₂ →
        2 * (t : ℤ) < |((anc L₁).val : ℤ) - ((anc L₂).val : ℤ)|) →
      (∀ L ∈ done, anc L = branchAnchor n σ x L) →
      evalTree σ (buildLayerLoop n t anc done uList m k) = true →
      ∃ (ancF : List (Bool × ℤ) → Fin (n + 2)) (doneF : List (List (Bool × ℤ))),
        (∀ L ∈ done, L ∈ doneF) ∧
        (∀ j ≤ k, ∀ L ∈ branchLayers t (m + j), L ∈ doneF) ∧
        (∀ L ∈ doneF, t + 1 ≤ (ancF L).val ∧ (ancF L).val + t + 1 ≤ n + 1) ∧
        (∀ L₁ ∈ doneF, ∀ L₂ ∈ doneF, L₁ ≠ L₂ →
          2 * (t : ℤ) < |((ancF L₁).val : ℤ) - ((ancF L₂).val : ℤ)|) ∧
        (∀ L ∈ doneF, ancF L = branchAnchor n σ x L)
  | 0, m, anc, done, _, _, _, hcov, hbd, hsep, hanch, _ =>
    ⟨anc, done, fun _ h ↦ h, fun j hj L hL ↦ by
      have : j = 0 := by omega
      subst this; exact hcov L hL, hbd, hsep, hanch⟩
  | k + 1, m, anc, done, uList, hdn, hlen, hcov, hbd, hsep, hanch, hev => by
    have hrem : ∀ p ∈ layerKeys t m, -(t : ℤ) ≤ p.1 ∧ p.1 ≤ (t : ℤ) ∧ p.2 ∈ done ∧
        ∀ b : Bool, (b, p.1) :: p.2 ∉ done := by
      intro p hp
      simp only [layerKeys, List.mem_flatMap, List.mem_map, mem_dispList_iff] at hp
      rcases hp with ⟨L, hL, d, ⟨hd1, hd2⟩, rfl⟩
      have hL_len := length_of_mem_branchLayers t m hL
      refine ⟨hd1, hd2, hcov L hL, fun b hmem ↦ ?_⟩
      have := hlen ((b, d) :: L) hmem
      simp only [List.length_cons, hL_len] at this
      omega
    obtain ⟨anc', done', uList', hev', hdn', hsub', hrest', hbd', hsep', hanch', hfrom'⟩ :=
      evalTree_buildTreeCPS_true n t σ x (remDepth t (m + 1) k)
        (fun a d u ↦ buildLayerLoop n t a d u (m + 1) k)
        (layerKeys t m) anc done uList hdn hbd hsep hrem hanch (nodup_layerKeys t m) hev
    have hlen' : ∀ L' ∈ done', L'.length ≤ m + 1 := by
      intro L' hL'
      rcases hfrom' L' hL' with hmem | ⟨p, hp, hcase⟩
      · exact (hlen L' hmem).trans (Nat.le_succ m)
      · simp only [layerKeys, List.mem_flatMap, List.mem_map] at hp
        rcases hp with ⟨L, hL, _, _, rfl⟩
        have hL_len := length_of_mem_branchLayers t m hL
        rcases hcase with rfl | rfl <;> simp [hL_len]
    have hcov' : ∀ L' ∈ branchLayers t (m + 1), L' ∈ done' := by
      intro L' hL'
      rw [mem_branchLayers_succ_iff] at hL'
      rcases hL' with ⟨b, d, L, rfl, hp⟩
      cases b
      · exact (hrest' (d, L) hp).1
      · exact (hrest' (d, L) hp).2
    obtain ⟨ancF, doneF, hsubF, hcovF, hbdF, hsepF, hanchF⟩ :=
      evalTree_buildLayerLoop_true n t σ x k (m + 1) anc' done' uList'
        hdn' hlen' hcov' hbd' hsep' hanch' hev'
    refine ⟨ancF, doneF, fun L hL ↦ hsubF L (hsub' L hL), fun j hj L hL ↦ ?_, hbdF, hsepF, hanchF⟩
    cases j with
    | zero => exact hsubF L (hsub' L (hcov L hL))
    | succ j =>
      rw [show m + (j + 1) = (m + 1) + j by omega] at hL
      exact hcovF j (by omega) L hL

end DiaconisHolmesNealTree

end Papers.arxiv_2411_08295
