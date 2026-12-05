module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.Bootstrapping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutation of Lemma `SUBS` (`main.tex:414-425`)

This module establishes the finite and asymptotic refutations of Lemma `SUBS` (`main.tex:414-425`)
of Daniel Grier and Jackson Morris, *"Quantum Threshold is Powerful"* (`arXiv:2411.04953`):

* `disproof_lemma_subs_literal`: an explicit `8`-element (`2^{5-2}`) even-weight subset `S ⊆ ℰ_5`
  satisfying `S ⊕ S = ℰ_5`, refuting the literal claim for `n = 5, c = 2`.
* `disproof_lemma_subs_any_const`: an asymptotic counting disproof showing that for every constant
  `k : ℕ`, there exist `n ≥ 2` and `S ⊆ ℰ_n` with `|S| = 2^{n-2}` such that no set `T` of at most
  `k` translations covers `ℰ_n` via `⋃_{t ∈ T} (S ⊕ t)`.

## Main definitions

* `xorBits`, `evenWeightSet`: bitwise XOR and the even-Hamming-weight slice `ℰ_n`.

## Main results

* `disproof_lemma_subs_literal`, `disproof_lemma_subs_any_const`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix


/-! ### Even-Weight Slice `ℰ_n`, Bitwise XOR, and Refutations of Lemma `SUBS` -/

/-- Bitwise XOR of two `n`-bit strings. -/
def xorBits {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

theorem xorBits_apply {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    xorBits x y i = xor (x i) (y i) := by
  unfold xorBits; rfl

theorem xorBits_comm {n : ℕ} (x y : Fin n → Bool) : xorBits x y = xorBits y x :=
  funext fun i => Bool.xor_comm (x i) (y i)

theorem xorBits_assoc {n : ℕ} (x y z : Fin n → Bool) :
    xorBits (xorBits x y) z = xorBits x (xorBits y z) :=
  funext fun i => Bool.xor_assoc (x i) (y i) (z i)

theorem xorBits_self {n : ℕ} (x : Fin n → Bool) : xorBits x x = fun _ => false :=
  funext fun i => Bool.xor_self (x i)

theorem xorBits_false_right {n : ℕ} (x : Fin n → Bool) : xorBits x (fun _ => false) = x :=
  funext fun i => Bool.xor_false (x i)

theorem xorBits_cancel_right {n : ℕ} (x y : Fin n → Bool) : xorBits (xorBits x y) y = x := by
  rw [xorBits_assoc, xorBits_self, xorBits_false_right]

/-- The even-Hamming-weight subset `ℰ_n = {x ∈ {0, 1}^n | |x| % 2 = 0}`. -/
def evenWeightSet (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => hammingWeight x % 2 = 0

theorem mem_evenWeightSet_iff {n : ℕ} {x : Fin n → Bool} :
    x ∈ evenWeightSet n ↔ hammingWeight x % 2 = 0 := by
  simp [evenWeightSet]

theorem isParityRestricted_evenWeightSet (n : ℕ) : IsParityRestricted (evenWeightSet n) := by
  rw [isParityRestricted_iff]
  intro s₁ hs₁ s₂ hs₂
  rw [mem_evenWeightSet_iff] at hs₁ hs₂
  rw [hs₁, hs₂]

private theorem isParityRestricted_of_subset_evenWeight {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S ⊆ evenWeightSet n) : IsParityRestricted S := by
  rw [isParityRestricted_iff]
  intro s₁ hs₁ s₂ hs₂
  rw [mem_evenWeightSet_iff.mp (hS hs₁), mem_evenWeightSet_iff.mp (hS hs₂)]

theorem card_evenWeightSet {n : ℕ} (hn : 0 < n) : (evenWeightSet n).card = 2 ^ (n - 1) := by
  let flip0 : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x ⟨0, hn⟩ (!x ⟨0, hn⟩)
  have hflip_inv (x : Fin n → Bool) : flip0 (flip0 x) = x := by
    funext i; dsimp only [flip0]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp
    · simp [hi]
  have hflip_par (x : Fin n → Bool) : hammingWeight (flip0 x) % 2 ≠ hammingWeight x % 2 := by
    let Sx := Finset.univ.filter fun i : Fin n => x i = true
    let Sfx := Finset.univ.filter fun i : Fin n => flip0 x i = true
    rw [hammingWeight_eq, hammingWeight_eq]
    cases hx0 : x ⟨0, hn⟩
    · have hEq : Sfx = insert ⟨0, hn⟩ Sx := by
        ext i; simp only [Sfx, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          flip0]
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp [hx0]
        · simp [hi]
      have hnot : ⟨0, hn⟩ ∉ Sx := by simp [Sx, hx0]
      change Sfx.card % 2 ≠ Sx.card % 2
      rw [hEq, Finset.card_insert_of_notMem hnot]; omega
    · have hEq : Sx = insert ⟨0, hn⟩ Sfx := by
        ext i; simp only [Sfx, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          flip0]
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp [hx0]
        · simp [hi]
      have hnot : ⟨0, hn⟩ ∉ Sfx := by simp [Sfx, flip0, hx0]
      change Sfx.card % 2 ≠ Sx.card % 2
      rw [hEq, Finset.card_insert_of_notMem hnot]; omega
  let oddSet : Finset (Fin n → Bool) := Finset.univ.filter fun x => hammingWeight x % 2 = 1
  have hbij : (evenWeightSet n).card = oddSet.card := by
    refine Finset.card_bij (fun x _ => flip0 x) ?_ ?_ ?_
    · intro x hx
      rw [mem_evenWeightSet_iff] at hx
      have hne := hflip_par x
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro x₁ _ x₂ _ h
      have := congrArg flip0 h
      simpa only [hflip_inv] using this
    · intro y hy
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨flip0 y, ?_, hflip_inv y⟩
      rw [mem_evenWeightSet_iff]
      have hne := hflip_par y
      omega
  have hdisj : Disjoint (evenWeightSet n) oddSet := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_evenWeightSet_iff] at hx1
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    omega
  have hunion : evenWeightSet n ∪ oddSet = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_evenWeightSet_iff, oddSet, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have htot : (evenWeightSet n).card + oddSet.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp [Fintype.card_pi]
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  omega

/-- **Concrete refutation of Lemma `SUBS` (`main.tex:414-425`) at `n = 5, c = 2, |T| = 1`**:
there exists an even-weight subset `S ⊆ ℰ_5` with `|S| = 8 = 2^{5-2}` such that for EVERY
single translation `t ∈ {0, 1}^5`, `S ∪ (S ⊕ t) ≠ ℰ_5` (in fact `S ⊕ S = ℰ_5`, so every
even-weight translation collides with `S` and leaves `|S ∪ (S ⊕ t)| ≤ 15 < 16`). -/
theorem disproof_lemma_subs_literal :
    ∃ S : Finset (Fin 5 → Bool),
      S ⊆ evenWeightSet 5 ∧
      IsParityRestricted S ∧
      S.card = 2 ^ (5 - 2) ∧
      ∀ t : Fin 5 → Bool,
        ¬(∀ y ∈ evenWeightSet 5, y ∈ S ∨ ∃ s ∈ S, xorBits s t = y) := by
  let E5 : Finset (Fin 5 → Bool) :=
    Finset.univ.filter fun x => (Finset.univ.filter fun i : Fin 5 => x i = true).card % 2 = 0
  have hE5 : evenWeightSet 5 = E5 := by
    ext x; simp only [mem_evenWeightSet_iff, hammingWeight_eq, E5, Finset.mem_filter,
      Finset.mem_univ, true_and]
  let S : Finset (Fin 5 → Bool) := E5.filter fun x =>
    (x 0 = false ∧ (x 1 = true ∨ x 2 = true)) ∨
    (x 0 = true ∧ x 1 = false ∧ x 3 = false)
  have hSsub : S ⊆ evenWeightSet 5 := by rw [hE5]; exact Finset.filter_subset _ _
  refine ⟨S, hSsub, isParityRestricted_of_subset_evenWeight hSsub, ?_, ?_⟩
  · decide
  · rw [hE5]
    have hdec : ∀ t : Fin 5 → Bool,
        ¬(∀ y ∈ E5, y ∈ S ∨ ∃ s ∈ S, (fun i => s i ^^ t i) = y) := by decide
    intro t h
    exact hdec t fun y hy => (h y hy).elim Or.inl fun ⟨s, hs, hst⟩ =>
      Or.inr ⟨s, hs, hst⟩

/-- Greedy packing lemma: given a finite universe `E` and nonempty sets `B y ⊆ E` (`|B y| ≤ k`)
with each `u ∈ E` belonging to at most `k` sets `B y`, there exists a subcollection of at least
`R` pairwise disjoint sets `B y` whenever `R * k ^ 2 < |E| + k ^ 2` (i.e. `R * k^2 ≤ |E|`). -/
private theorem exists_disjoint_packing {α : Type*} [DecidableEq α] (E : Finset α)
    (B : α → Finset α) (k : ℕ) (hk : 1 ≤ k)
    (hB_sub : ∀ y ∈ E, B y ⊆ E) (hB_ne : ∀ y ∈ E, (B y).Nonempty)
    (hB_card : ∀ y ∈ E, (B y).card ≤ k)
    (hdeg : ∀ u ∈ E, (E.filter fun y => u ∈ B y).card ≤ k) :
    ∀ R : ℕ, R * k ^ 2 < E.card + k ^ 2 →
      ∃ Y : Finset α, Y ⊆ E ∧ Y.card = R ∧
        Set.PairwiseDisjoint (Y : Set α) B := by
  intro R
  induction R with
  | zero =>
    intro _; exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  | succ r ih =>
    intro hlt
    have hlt' : r * k ^ 2 < E.card + k ^ 2 := by
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      nlinarith
    obtain ⟨Y, hYE, hYcard, hYdisj⟩ := ih hlt'
    let U : Finset α := Y.biUnion B
    have hUcard : U.card ≤ r * k := by
      calc
        U.card ≤ ∑ y ∈ Y, (B y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Y, k := Finset.sum_le_sum fun y hy => hB_card y (hYE hy)
        _ = r * k := by rw [Finset.sum_const, hYcard, smul_eq_mul]
    let blocked : Finset α := U.biUnion fun u => E.filter fun y => u ∈ B y
    have hbl_card : blocked.card ≤ r * k ^ 2 := by
      calc
        blocked.card ≤ ∑ u ∈ U, (E.filter fun y => u ∈ B y).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U, k := Finset.sum_le_sum fun u hu => by
            rcases Finset.mem_biUnion.mp hu with ⟨y, hyY, huy⟩
            exact hdeg u (hB_sub y (hYE hyY) huy)
        _ = U.card * k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (r * k) * k := Nat.mul_le_mul_right k hUcard
        _ = r * k ^ 2 := by ring
    have hdiff_ne : (E \ blocked).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : E ⊆ blocked := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : E.card ≤ blocked.card := Finset.card_le_card hsub
      have hr : (r + 1) * k ^ 2 = r * k ^ 2 + k ^ 2 := by ring
      omega
    obtain ⟨y₀, hy₀⟩ := hdiff_ne
    obtain ⟨hy₀E, hy₀not⟩ := Finset.mem_sdiff.mp hy₀
    have hdisj_y₀ : ∀ y ∈ Y, Disjoint (B y₀) (B y) := by
      intro y hyY
      rw [Finset.disjoint_left]
      intro u hu0 huy
      apply hy₀not
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_biUnion.mpr ⟨y, hyY, huy⟩,
        Finset.mem_filter.mpr ⟨hy₀E, hu0⟩⟩
    have hy₀_notY : y₀ ∉ Y := by
      intro hyY
      obtain ⟨u, hu⟩ := hB_ne y₀ hy₀E
      exact Finset.disjoint_left.mp (hdisj_y₀ y₀ hyY) hu hu
    refine ⟨insert y₀ Y, Finset.insert_subset_iff.mpr ⟨hy₀E, hYE⟩,
      by rw [Finset.card_insert_of_notMem hy₀_notY, hYcard], ?_⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hdisj_y₀ b hb
    · exact (hdisj_y₀ a ha).symm
    · exact hYdisj ha hb hab

/-- Number of subsets of `E` hitting every block `B y` (`y ∈ Y`) in a pairwise disjoint family
`{B y | y ∈ Y}` inside `E`. -/
private theorem card_hitting_subsets {α : Type*} [DecidableEq α] (E : Finset α)
    (Y : Finset α) (B : α → Finset α)
    (hB_sub : ∀ y ∈ Y, B y ⊆ E) (hdisj : Set.PairwiseDisjoint (Y : Set α) B) :
    ((E.powerset.filter fun S => ∀ y ∈ Y, (S ∩ B y).Nonempty).card : ℝ) =
      (2 ^ (E.card - (Y.biUnion B).card) : ℝ) * ∏ y ∈ Y, ((2 ^ (B y).card : ℝ) - 1) := by
  induction Y using Finset.induction_on generalizing E with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.card_empty, Nat.sub_zero, Finset.prod_empty, mul_one,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  | @insert y₀ Y hy₀ ih =>
    have hdisjY : Set.PairwiseDisjoint (Y : Set α) B := fun a ha b hb hab =>
      hdisj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
    have hBy0_sub : B y₀ ⊆ E := hB_sub y₀ (Finset.mem_insert_self _ _)
    let E' := E \ B y₀
    have hB_sub' : ∀ y ∈ Y, B y ⊆ E' := fun y hy => by
      refine Finset.subset_sdiff.mpr ⟨hB_sub y (Finset.mem_insert_of_mem hy), ?_⟩
      exact hdisj (Finset.mem_insert_of_mem hy) (Finset.mem_insert_self _ _)
        (fun h => hy₀ (h ▸ hy))
    have hcard_bij :
        (E.powerset.filter fun S => ∀ y ∈ insert y₀ Y, (S ∩ B y).Nonempty).card =
          ((B y₀).powerset.filter Finset.Nonempty).card *
            (E'.powerset.filter fun S' => ∀ y ∈ Y, (S' ∩ B y).Nonempty).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun S _ => (S ∩ B y₀, S \ B y₀)) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.inter_subset_right, hS.2 y₀ (Finset.mem_insert_self _ _)⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.sdiff_subset_sdiff hS.1 le_rfl, fun y hy => ?_⟩
          have hdisj_yy0 : Disjoint (B y) (B y₀) :=
            hdisj (Finset.mem_insert_of_mem hy) (Finset.mem_insert_self _ _) (fun h => hy₀ (h ▸ hy))
          obtain ⟨u, hu⟩ := hS.2 y (Finset.mem_insert_of_mem hy)
          obtain ⟨huS, huy⟩ := Finset.mem_inter.mp hu
          refine ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huS, ?_⟩, huy⟩⟩
          exact Finset.disjoint_left.mp hdisj_yy0 huy
      · intro S₁ _ S₂ _ hEq
        have h1 : S₁ ∩ B y₀ = S₂ ∩ B y₀ := congrArg Prod.fst hEq
        have h2 : S₁ \ B y₀ = S₂ \ B y₀ := congrArg Prod.snd hEq
        rw [← Finset.sdiff_union_inter S₁ (B y₀), ← Finset.sdiff_union_inter S₂ (B y₀), h1, h2]
      · rintro ⟨A, S'⟩ hAS
        rcases Finset.mem_product.mp hAS with ⟨hA, hS'⟩
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA hS'
        have hdisj_AS' : Disjoint A S' := by
          rw [Finset.disjoint_left]
          intro u huA huS'
          exact (Finset.mem_sdiff.mp (hS'.1 huS')).2 (hA.1 huA)
        refine ⟨A ∪ S', ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.union_subset (hA.1.trans hBy0_sub) (hS'.1.trans Finset.sdiff_subset), ?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyY
          · obtain ⟨u, huA⟩ := hA.2
            exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ huA, hA.1 huA⟩⟩
          · obtain ⟨u, hu⟩ := hS'.2 y hyY
            obtain ⟨huS', huy⟩ := Finset.mem_inter.mp hu
            exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ huS', huy⟩⟩
        · ext u
          · simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨huA | huS', huB⟩
              · exact huA
              · exact absurd huB (Finset.mem_sdiff.mp (hS'.1 huS')).2
            · intro huA; exact ⟨Or.inl huA, hA.1 huA⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨huA | huS', huB⟩
              · exact absurd (hA.1 huA) huB
              · exact huS'
            · intro huS'; exact ⟨Or.inr huS', (Finset.mem_sdiff.mp (hS'.1 huS')).2⟩
    have hnonemp_card : (((B y₀).powerset.filter Finset.Nonempty).card : ℝ) =
        (2 ^ (B y₀).card : ℝ) - 1 := by
      have herase : (B y₀).powerset.filter Finset.Nonempty = (B y₀).powerset.erase ∅ := by
        ext A; simp only [Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty,
          and_comm]
      rw [herase, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
      have hpos : 1 ≤ 2 ^ (B y₀).card := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub hpos]; simp
    have hE'_card : E'.card - (Y.biUnion B).card = E.card - ((insert y₀ Y).biUnion B).card := by
      have hdisj_bi : Disjoint (B y₀) (Y.biUnion B) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun y hy => hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy)
          (fun h => hy₀ (h ▸ hy))
      rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj_bi,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hBy0_sub]
      omega
    rw [hcard_bij, Nat.cast_mul, hnonemp_card, ih E' hB_sub' hdisjY, hE'_card,
      Finset.prod_insert hy₀]
    ring

/-- **Asymptotic refutation of Lemma `SUBS` (`main.tex:414-425`) for ANY constant `k : ℕ`**:
for every constant `k : ℕ`, there exist `n ≥ 2` and an even-weight subset `S ⊆ ℰ_n` with
`|S| = 2^{n-2}` (`c = 2`, `IsParityRestricted S`) such that NO set `T` of at most `k` translations
covers `ℰ_n` via `⋃_{t ∈ T} (S ⊕ t)`. -/
theorem disproof_lemma_subs_any_const (k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Fin n → Bool)),
      2 ≤ n ∧ S ⊆ evenWeightSet n ∧ IsParityRestricted S ∧ S.card = 2 ^ (n - 2) ∧
      ∀ T : Finset (Fin n → Bool), T.card ≤ k →
        ¬(∀ y ∈ evenWeightSet n, ∃ s ∈ S, ∃ t ∈ T, xorBits s t = y) := by
  by_cases hk0 : k = 0
  · subst hk0
    let E2 : Finset (Fin 2 → Bool) :=
      Finset.univ.filter fun x => (Finset.univ.filter fun i : Fin 2 => x i = true).card % 2 = 0
    have hE2 : evenWeightSet 2 = E2 := by
      ext x; simp only [mem_evenWeightSet_iff, hammingWeight_eq, E2, Finset.mem_filter,
        Finset.mem_univ, true_and]
    let S2 : Finset (Fin 2 → Bool) := E2.filter fun x => x 0 = false
    have hS2sub : S2 ⊆ evenWeightSet 2 := by rw [hE2]; exact Finset.filter_subset _ _
    refine ⟨2, S2, le_rfl, hS2sub, isParityRestricted_of_subset_evenWeight hS2sub,
      by decide, fun T hT hcov => ?_⟩
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    obtain ⟨_, _, _, ht, _⟩ :=
      hcov (fun _ => false) (by simp [mem_evenWeightSet_iff, hammingWeight_eq])
    simp [hT0] at ht
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  -- Choose `n ≥ 2` large enough that `2^{n-1} > k^2 * 2^k * ((k + 2) * n + 2)`
  have h2pow_gt : ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧ m * (n + 1) < 2 ^ (n - 1) := by
    intro m
    have hsq : ∀ t : ℕ, 4 ≤ t → t ^ 2 ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ r ih =>
        by_cases hr : 4 ≤ r
        · have h1 := ih hr
          have h2 : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
          calc
            (r + 1) ^ 2 ≤ 2 * r ^ 2 := h2
            _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 h1
            _ = 2 ^ (r + 1) := by rw [pow_succ, mul_comm]
        · have hr3 : r = 3 := by omega
          subst hr3; norm_num
    refine ⟨max 10 (2 * m + 4), by omega, ?_⟩
    set t := max 10 (2 * m + 4)
    set u := t - 1
    have ht1 : 10 ≤ t := le_max_left _ _
    have ht2 : 2 * m + 4 ≤ t := le_max_right _ _
    have ht_eq : t = u + 1 := by omega
    have hge4 : 4 ≤ u := by omega
    have h1 := hsq u hge4
    have hu1 : 9 ≤ u := by omega
    have hu2 : 2 * m + 3 ≤ u := by omega
    have h2 : m * (t + 1) < u ^ 2 := by nlinarith
    exact h2.trans_le h1
  obtain ⟨n, hn2, hbig⟩ := h2pow_gt (k ^ 2 * 2 ^ k * (k + 2) + 2 * k ^ 2 * 2 ^ k)
  have hn_pos : 0 < n := by omega
  let E : Finset (Fin n → Bool) := evenWeightSet n
  have hEcard : E.card = 2 ^ (n - 1) := card_evenWeightSet hn_pos
  -- Count subsets of `E` of size `2^{n-2}` covered by some `T` with `|T| ≤ k`
  let allSized : Finset (Finset (Fin n → Bool)) := E.powersetCard (2 ^ (n - 2))
  let coveredBy (T : Finset (Fin n → Bool)) : Finset (Finset (Fin n → Bool)) :=
    allSized.filter fun S => ∀ y ∈ E, ∃ s ∈ S, ∃ t ∈ T, xorBits s t = y
  let smallTs : Finset (Finset (Fin n → Bool)) := Finset.univ.filter fun T => T.card ≤ k
  -- Step 1: Bound `|coveredBy T|` for every `T` with `|T| ≤ k`
  let R : ℕ := E.card / k ^ 2
  have hR_bound : ((E.card : ℝ) / (k ^ 2 : ℝ)) - 1 < (R : ℝ) := by
    dsimp only [R]
    have hk2 : (0 : ℝ) < (k ^ 2 : ℝ) := by positivity
    have hdm : k ^ 2 * (E.card / k ^ 2) + E.card % k ^ 2 = E.card := Nat.div_add_mod E.card (k ^ 2)
    have hmod : E.card % k ^ 2 < k ^ 2 := Nat.mod_lt _ (by positivity)
    have h1 : (E.card : ℝ) < (k ^ 2 : ℝ) * ((E.card / k ^ 2 : ℕ) : ℝ) + (k ^ 2 : ℝ) := by
      have : E.card < k ^ 2 * (E.card / k ^ 2) + k ^ 2 := by omega
      exact_mod_cast this
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hk2]; linarith
  have hcov_le (T : Finset (Fin n → Bool)) (hT : T.card ≤ k) :
      ((coveredBy T).card : ℝ) ≤ (2 ^ E.card : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ)) := by
    let B (y : Fin n → Bool) : Finset (Fin n → Bool) :=
      (T.image fun t => xorBits y t).filter fun u => u ∈ E
    by_cases hall_ne : ∀ y ∈ E, (B y).Nonempty
    · have hB_sub : ∀ y ∈ E, B y ⊆ E := fun y _ u hu => (Finset.mem_filter.mp hu).2
      have hB_card : ∀ y ∈ E, (B y).card ≤ k := fun y _ =>
        (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans hT)
      have hdeg : ∀ u ∈ E, (E.filter fun y => u ∈ B y).card ≤ k := fun u _ => by
        have hsub : (E.filter fun y => u ∈ B y) ⊆ T.image (fun t => xorBits u t) := by
          intro y hy
          have huB := (Finset.mem_filter.mp hy).2
          obtain ⟨t, htT, hyt⟩ := Finset.mem_image.mp (Finset.mem_filter.mp huB).1
          exact Finset.mem_image.mpr ⟨t, htT, by rw [← hyt, xorBits_cancel_right]⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hT)
      have hRlt : R * k ^ 2 < E.card + k ^ 2 := by
        have h1 : R * k ^ 2 ≤ E.card := by
          dsimp only [R]; rw [mul_comm]; exact Nat.mul_div_le _ _
        have hk2 : 0 < k ^ 2 := by positivity
        omega
      obtain ⟨Y, hYE, hYcard, hYdisj⟩ :=
        exists_disjoint_packing E B k hk1 hB_sub hall_ne hB_card hdeg R hRlt
      have hsub_hit : coveredBy T ⊆ E.powerset.filter fun S => ∀ y ∈ Y, (S ∩ B y).Nonempty := by
        intro S hS
        obtain ⟨hS_pc, hcov⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSE, _⟩ := Finset.mem_powersetCard.mp hS_pc
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSE, fun y hyY => ?_⟩
        obtain ⟨s, hsS, t, htT, hst⟩ := hcov y (hYE hyY)
        refine ⟨s, Finset.mem_inter.mpr ⟨hsS, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨t, htT, by rw [← hst, xorBits_cancel_right]⟩, hSE hsS⟩⟩⟩
      have hhit := card_hitting_subsets E Y B (fun y hy => hB_sub y (hYE hy)) hYdisj
      have hcard_le : ((coveredBy T).card : ℝ) ≤
          (2 ^ (E.card - (Y.biUnion B).card) : ℝ) * ∏ y ∈ Y, ((2 ^ (B y).card : ℝ) - 1) := by
        rw [← hhit]
        exact_mod_cast Finset.card_le_card (fun S hS => by
          simpa only [Finset.mem_filter] using hsub_hit hS)
      -- Factor out `2^{|B y|}` from each term of the product!
      have hbi_card : (Y.biUnion B).card = ∑ y ∈ Y, (B y).card :=
        Finset.card_biUnion (fun a ha b hb hab => hYdisj ha hb hab)
      have hbi_le : (Y.biUnion B).card ≤ E.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun y hy => hB_sub y (hYE hy))
      have hprod_pow (S : Finset (Fin n → Bool)) (g : (Fin n → Bool) → ℕ) :
          (∏ y ∈ S, (2 : ℝ) ^ g y) = (2 : ℝ) ^ (∑ y ∈ S, g y) := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
      have hfactor : (2 ^ (E.card - (Y.biUnion B).card) : ℝ) * ∏ y ∈ Y, ((2 ^ (B y).card : ℝ) - 1) =
          (2 ^ E.card : ℝ) * ∏ y ∈ Y, (1 - (2 ^ (B y).card : ℝ)⁻¹) := by
        have hterm (y : Fin n → Bool) :
            (2 ^ (B y).card : ℝ) - 1 = (2 ^ (B y).card : ℝ) * (1 - (2 ^ (B y).card : ℝ)⁻¹) := by
          have hpos : (2 ^ (B y).card : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
        rw [Finset.prod_congr rfl fun y _ => hterm y, Finset.prod_mul_distrib, ← mul_assoc,
          hprod_pow, ← hbi_card, ← pow_add, Nat.sub_add_cancel hbi_le]
      rw [hfactor] at hcard_le
      have hprod_le : (∏ y ∈ Y, (1 - (2 ^ (B y).card : ℝ)⁻¹)) ≤
          Real.exp (-(R : ℝ) / (2 ^ k : ℝ)) := by
        have h1 : ∀ S : Finset (Fin n → Bool), S ⊆ Y →
            (∏ y ∈ S, (1 - (2 ^ (B y).card : ℝ)⁻¹)) ≤
              ∏ _y ∈ S, Real.exp (-(1 / (2 ^ k : ℝ))) := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hsub
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have haY : a ∈ Y := hsub (Finset.mem_insert_self _ _)
            have hsY : s ⊆ Y := fun y hy => hsub (Finset.mem_insert_of_mem hy)
            have hge1 : (1 : ℝ) ≤ (2 ^ (B a).card : ℝ) := by
              have : 1 ≤ 2 ^ (B a).card := Nat.one_le_pow _ _ (by decide)
              exact_mod_cast this
            have ha_nn : 0 ≤ 1 - (2 ^ (B a).card : ℝ)⁻¹ := by
              have : (2 ^ (B a).card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
              linarith
            have ha_le : 1 - (2 ^ (B a).card : ℝ)⁻¹ ≤ Real.exp (-(1 / (2 ^ k : ℝ))) := by
              have hle_k : (B a).card ≤ k := hB_card a (hYE haY)
              have h2le : (2 ^ (B a).card : ℝ) ≤ (2 ^ k : ℝ) := by
                exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle_k
              have hinv : 1 / (2 ^ k : ℝ) ≤ (2 ^ (B a).card : ℝ)⁻¹ := by
                rw [one_div]; exact inv_anti₀ (by positivity) h2le
              have hexp := Real.add_one_le_exp (-(1 / (2 ^ k : ℝ)))
              linarith
            have hs_nn : 0 ≤ ∏ y ∈ s, (1 - (2 ^ (B y).card : ℝ)⁻¹) :=
              Finset.prod_nonneg fun y _ => by
                have h1' : (1 : ℝ) ≤ (2 ^ (B y).card : ℝ) := by
                  exact_mod_cast Nat.one_le_pow _ _ (by decide : 1 ≤ 2)
                have := inv_le_one_of_one_le₀ h1'
                linarith
            exact mul_le_mul ha_le (ih hsY) hs_nn (Real.exp_pos _).le
        have h1Y := h1 Y le_rfl
        rw [Finset.prod_const, hYcard, ← Real.exp_nat_mul] at h1Y
        convert h1Y using 2; ring
      exact hcard_le.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
    · push Not at hall_ne
      obtain ⟨y₀, hy₀E, hBy0_empty⟩ := hall_ne
      have hcov0 : coveredBy T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        obtain ⟨hS_pc, hcov⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSE, _⟩ := Finset.mem_powersetCard.mp hS_pc
        obtain ⟨s, hsS, t, htT, hst⟩ := hcov y₀ hy₀E
        have hsB : s ∈ B y₀ := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨t, htT, by rw [← hst, xorBits_cancel_right]⟩, hSE hsS⟩
        rw [hBy0_empty] at hsB; exact Finset.notMem_empty _ hsB
      rw [hcov0, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Step 2: Bound `|smallTs| ≤ (2 ^ (n + 1)) ^ k`
  have hsmallTs_card : smallTs.card ≤ (2 ^ (n + 1)) ^ k := by
    have hsub : smallTs ⊆ Finset.univ.image
        (fun f : Fin k → Option (Fin n → Bool) =>
          (Finset.univ.biUnion fun i : Fin k => match f i with | none => ∅ | some t => {t})) := by
      intro T hT
      have hTk : T.card ≤ k := (Finset.mem_filter.mp hT).2
      obtain ⟨l, hl⟩ := Quotient.exists_rep T.val
      have hlen : l.length ≤ k := by
        have : l.length = T.card := by
          change l.length = Multiset.card T.val; rw [← hl]; rfl
        omega
      let f : Fin k → Option (Fin n → Bool) := fun i => l[i.1]?
      refine Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ?_⟩
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨i, hi⟩
        cases hget : l[i.1]? with
        | none => simp [hget] at hi
        | some u =>
          simp only [hget, Finset.mem_singleton] at hi
          subst hi
          have hmem : t ∈ l := List.mem_of_getElem? hget
          change t ∈ T.val; rw [← hl]; exact hmem
      · intro htT
        have hmem : t ∈ l := by
          have : t ∈ T.val := htT
          rwa [← hl] at this
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
        refine ⟨⟨i, by omega⟩, ?_⟩
        have hopt : l[i]? = some t := by rw [List.getElem?_eq_getElem hi, hget]
        simp [hopt]
    have hcard_opt : Fintype.card (Fin k → Option (Fin n → Bool)) ≤ (2 ^ (n + 1)) ^ k := by
      rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
      have h1 : Fintype.card (Fin n → Bool) + 1 ≤ 2 ^ (n + 1) := by
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, pow_succ]
        have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        omega
      exact Nat.pow_le_pow_left h1 k
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      simpa only [Finset.card_univ] using hcard_opt))
  -- Step 3: Total covered sets `< |allSized|`
  let allCovered : Finset (Finset (Fin n → Bool)) := smallTs.biUnion coveredBy
  have hcov_total : (allCovered.card : ℝ) < (allSized.card : ℝ) := by
    have h1 : (allCovered.card : ℝ) ≤ ∑ T ∈ smallTs, ((coveredBy T).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : (∑ T ∈ smallTs, ((coveredBy T).card : ℝ)) ≤
        (smallTs.card : ℝ) * ((2 ^ E.card : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ))) := by
      calc
        ∑ T ∈ smallTs, ((coveredBy T).card : ℝ)
            ≤ ∑ _T ∈ smallTs, ((2 ^ E.card : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ))) :=
              Finset.sum_le_sum fun T hT => hcov_le T (Finset.mem_filter.mp hT).2
        _ = (smallTs.card : ℝ) * ((2 ^ E.card : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    -- Lower bound `|allSized| = (2^{n-2}).centralBinom ≥ 2^{E.card} / (E.card + 1)`
    have hall_lb : (2 ^ E.card : ℝ) / ((E.card : ℝ) + 1) ≤ (allSized.card : ℝ) := by
      have hcard_eq : allSized.card = (2 ^ (n - 2)).centralBinom := by
        rw [Finset.card_powersetCard, hEcard]
        have h2e : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
          conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
          rw [pow_succ]; ring
        rw [h2e]; rfl
      have hnat := Nat.four_pow_le_two_mul_add_one_mul_centralBinom (2 ^ (n - 2))
      have h4pow : 4 ^ (2 ^ (n - 2)) = 2 ^ E.card := by
        rw [hEcard, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega]
        rw [pow_succ]; ring
      have h2m : 2 * 2 ^ (n - 2) + 1 = E.card + 1 := by
        rw [hEcard]; conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega]
        rw [pow_succ]; ring
      rw [h4pow, h2m, ← hcard_eq] at hnat
      have hreal : (2 ^ E.card : ℝ) ≤ ((E.card : ℝ) + 1) * (allSized.card : ℝ) := by
        exact_mod_cast hnat
      rwa [div_le_iff₀ (by positivity), mul_comm]
    -- Show `|smallTs| * (E.card + 1) * exp(-R / 2^k) < 1`
    have hprod_lt1 : (smallTs.card : ℝ) * ((E.card : ℝ) + 1) *
        Real.exp (-(R : ℝ) / (2 ^ k : ℝ)) < 1 := by
      have hsmall_le : (smallTs.card : ℝ) ≤ (2 ^ ((n + 1) * k) : ℝ) := by
        have : smallTs.card ≤ 2 ^ ((n + 1) * k) := by
          rw [pow_mul]; exact hsmallTs_card
        exact_mod_cast this
      have hE1_le : (E.card : ℝ) + 1 ≤ (2 ^ n : ℝ) := by
        have hnat : E.card + 1 ≤ 2 ^ n := by
          rw [hEcard]
          have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega]
            rw [pow_succ]; ring
          have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
          omega
        exact_mod_cast hnat
      have hpow_le_exp : (2 ^ ((n + 1) * k + n) : ℝ) ≤ Real.exp (((n + 1) * k + n : ℕ) : ℝ) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        calc
          (2 ^ ((n + 1) * k + n) : ℝ) ≤ (Real.exp 1) ^ ((n + 1) * k + n) :=
            pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp (((n + 1) * k + n : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hR_gt : (((n + 1) * k + n : ℕ) : ℝ) < (R : ℝ) / (2 ^ k : ℝ) := by
        have hbigR : (((k ^ 2 * 2 ^ k * (k + 2) + 2 * k ^ 2 * 2 ^ k) * (n + 1) : ℕ) : ℝ) <
            (E.card : ℝ) := by
          rw [hEcard]; exact_mod_cast hbig
        have hk2 : (0 : ℝ) < (k ^ 2 : ℝ) := by positivity
        have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
        rw [lt_div_iff₀ h2k]
        have h1 : (((n + 1) * k + n : ℕ) : ℝ) * (2 ^ k : ℝ) + (2 ^ k : ℝ) <
            (E.card : ℝ) / (k ^ 2 : ℝ) := by
          rw [lt_div_iff₀ hk2]
          push_cast at hbigR ⊢
          nlinarith
        have h2 : (E.card : ℝ) / (k ^ 2 : ℝ) - 1 < (R : ℝ) := hR_bound
        have h2k_ge1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide); exact_mod_cast this
        linarith
      calc
        (smallTs.card : ℝ) * ((E.card : ℝ) + 1) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ))
            ≤ (2 ^ ((n + 1) * k) : ℝ) * (2 ^ n : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ)) := by
              gcongr
        _ = (2 ^ ((n + 1) * k + n) : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ)) := by
              rw [pow_add]
        _ ≤ Real.exp (((n + 1) * k + n : ℕ) : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ)) := by
              gcongr
        _ = Real.exp ((((n + 1) * k + n : ℕ) : ℝ) - (R : ℝ) / (2 ^ k : ℝ)) := by
              rw [← Real.exp_add, sub_eq_add_neg, neg_div]
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hstrict : (smallTs.card : ℝ) * ((2 ^ E.card : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ))) <
        (2 ^ E.card : ℝ) / ((E.card : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2pos : (0 : ℝ) < (2 ^ E.card : ℝ) := by positivity
      have hrew : (smallTs.card : ℝ) * ((2 ^ E.card : ℝ) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ))) *
          ((E.card : ℝ) + 1) =
          ((smallTs.card : ℝ) * ((E.card : ℝ) + 1) * Real.exp (-(R : ℝ) / (2 ^ k : ℝ))) *
            (2 ^ E.card : ℝ) := by ring
      rw [hrew]
      nlinarith
    linarith
  have hdiff_ne : (allSized \ allCovered).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : allSized ⊆ allCovered := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (allSized.card : ℝ) ≤ (allCovered.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith
  obtain ⟨S, hS⟩ := hdiff_ne
  obtain ⟨hS_all, hS_not⟩ := Finset.mem_sdiff.mp hS
  obtain ⟨hSE, hScard⟩ := Finset.mem_powersetCard.mp hS_all
  refine ⟨n, S, hn2, hSE, isParityRestricted_of_subset_evenWeight hSE,
    hScard, fun T hT hcov => hS_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩,
    Finset.mem_filter.mpr ⟨hS_all, hcov⟩⟩


end Papers.arxiv_2411_04953
