module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin D. P. Zhou, Yongchun Zang, "On the
   enumeration of permutations avoiding chains of patterns", arXiv:2405.03268 (v1),
   https://arxiv.org/abs/2405.03268v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Consecutive
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture

/-!
# Foundations of Chain Pattern Avoidance and Permutation Direct Sums

Foundational definitions, structural equivalences, direct-sum operations, and benchmark examples
for strong pattern avoidance, consecutive pattern avoidance, and chain avoidance on symmetric
groups `Equiv.Perm (Fin n)` under standard Lean axioms.

## Main declarations

- `StronglyAvoids`, `stronglyAvoids_inv_iff`: strong pattern avoidance (both `π` and `π ^ 2` avoid
  `σ`) and its inverse symmetry (`StronglyAvoids π⁻¹ σ ↔ StronglyAvoids π σ.inv`).
- `AvoidsConsecutive`, `hasConsecutivePatternAt_perm213_iff`, `containsConsecutive_perm213_iff`,
  `avoidsConsecutive_perm213_iff`: consecutive pattern avoidance for `PatternPerm` and explicit
  3-entry window characterizations for the consecutive pattern `perm213`.
- `AvoidsSingleChain`, `singleChainFinset`, `ChainAtom`, `AvoidsChainAtom`, `AvoidsChain`,
  `chainAvoidingFinset`: single-pattern chains and general chains combining sets of classical and
  consecutive patterns across powers `π ^ (i + 1)`.
- `stronglyAvoiding312Finset`, `stronglyAvoiding231Finset`, `chain231And1432To231`,
  `chain213And312ToConsec213`: the chain-avoiding permutation finsets studied in the paper and
  their `@[simp]` membership equivalences.
- `permDirectSum`, `permDirectSumCast`, `permDirectSum_sq`, `permDirectSumCast_sq`: direct sum
  `σ ⊕ τ` on `Equiv.Perm`, `(σ ⊕ τ) ^ 2 = σ ^ 2 ⊕ τ ^ 2`, injectivity, boundary fixed-point and
  transposition decompositions, and classical/consecutive pattern-avoidance transfer lemmas.
- `example_1534627`, `example_1325467`, `example_directSum_231_21`: concrete permutations verifying
  the introductory and direct-sum examples.

## Source correspondence

Corresponds to Section 1 and the direct-sum preliminaries of Section 2 in
`main.tex` (`arXiv:2405.03268v1`):
- Section 1 (lines 119–122, 263–265): `StronglyAvoids`, `stronglyAvoids_inv_iff`,
  `stronglyAvoids_inv_perm312_iff`, `stronglyAvoids_inv_perm231_iff`.
- Section 1 (lines 124–147): `AvoidsConsecutive`, `AvoidsSingleChain`, `ChainAtom`,
  `AvoidsChainAtom`, `AvoidsChain`, `chainAvoidingFinset`, `stronglyAvoiding312Finset`,
  `stronglyAvoiding231Finset`, `chain231And1432To231`, `chain213And312ToConsec213`.
- Section 1 (lines 111, 133–135, 145–146) and Section 2 (line 291): `example_1534627`,
  `example_1325467`, `example_directSum_231_21`.
- Section 2 (, lines 282–296): `permDirectSum`, `permDirectSumCast`,
  `permDirectSum_sq`, `permDirectSumCast_sq`, direct-sum decompositions, and pattern-avoidance
  transfer across direct sums.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_03268

/-! ### 1. Strong pattern avoidance -/

section StrongAvoidance

/-- A permutation `π : Equiv.Perm (Fin n)` strongly avoids a pattern `σ` if both `π` and `π ^ 2`
avoid `σ`. -/
def StronglyAvoids {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) : Prop :=
  π.AvoidsPattern σ ∧ (π ^ 2).AvoidsPattern σ

theorem stronglyAvoids_def {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    StronglyAvoids π σ ↔ π.AvoidsPattern σ ∧ (π ^ 2).AvoidsPattern σ := Iff.rfl

@[simp, grind =] theorem stronglyAvoids_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    StronglyAvoids π σ ↔ π.AvoidsPattern σ ∧ (π ^ 2).AvoidsPattern σ := Iff.rfl

/-- Computable decidability of strong pattern avoidance. -/
instance instDecidableStronglyAvoids {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    Decidable (StronglyAvoids π σ) :=
  inferInstanceAs (Decidable (π.AvoidsPattern σ ∧ (π ^ 2).AvoidsPattern σ))

/-- Inversion reflects strong pattern avoidance via the inverse pattern `σ.inv`. -/
theorem stronglyAvoids_inv_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    StronglyAvoids π⁻¹ σ ↔ StronglyAvoids π σ.inv := by
  rw [stronglyAvoids_iff, stronglyAvoids_iff, inv_pow, Equiv.Perm.avoidsPattern_inv_iff,
    Equiv.Perm.avoidsPattern_inv_iff]

/-- `π⁻¹` strongly avoids `312` if and only if `π` strongly avoids `231`. -/
theorem stronglyAvoids_inv_perm312_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    StronglyAvoids π⁻¹ PatternPerm.perm312 ↔ StronglyAvoids π PatternPerm.perm231 := by
  rw [stronglyAvoids_inv_iff, PatternPerm.inv_perm312]

/-- `π⁻¹` strongly avoids `231` if and only if `π` strongly avoids `312`. -/
theorem stronglyAvoids_inv_perm231_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    StronglyAvoids π⁻¹ PatternPerm.perm231 ↔ StronglyAvoids π PatternPerm.perm312 := by
  rw [stronglyAvoids_inv_iff, PatternPerm.inv_perm231]

end StrongAvoidance

/-! ### 2. Consecutive pattern avoidance -/

section ConsecutiveAvoidance

/-- A permutation `π : Equiv.Perm (Fin n)` avoids a consecutive pattern `σ : PatternPerm` when `π`
has no contiguous window order-isomorphic to `σ.perm`. -/
def AvoidsConsecutive {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) : Prop :=
  ¬ π.ContainsConsecutive σ.perm

theorem avoidsConsecutive_def {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    AvoidsConsecutive π σ ↔ ¬ π.ContainsConsecutive σ.perm := Iff.rfl

@[simp, grind =] theorem avoidsConsecutive_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    AvoidsConsecutive π σ ↔ ¬ π.ContainsConsecutive σ.perm := Iff.rfl

/-- Computable decidability of consecutive pattern avoidance. -/
instance instDecidableAvoidsConsecutive {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm) :
    Decidable (AvoidsConsecutive π σ) :=
  inferInstanceAs (Decidable (¬ π.ContainsConsecutive σ.perm))

/-- Any permutation strictly shorter than `σ.size` avoids `σ` as a consecutive pattern. -/
theorem avoidsConsecutive_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {σ : PatternPerm}
    (h : n < σ.size) : AvoidsConsecutive π σ := by
  rw [avoidsConsecutive_iff, Equiv.Perm.containsConsecutive_def]
  exact fun ⟨_, hm⟩ ↦ Equiv.Perm.not_hasConsecutivePatternAt_of_lt π σ.perm (by omega) hm

/-- Explicit 3-entry window characterization for a consecutive occurrence of `213` at index `m`:
`m + 3 ≤ n` and `π(m + 1) < π(m) < π(m + 2)`. -/
theorem hasConsecutivePatternAt_perm213_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) :
    π.HasConsecutivePatternAt PatternPerm.perm213.perm m ↔
      ∃ hm : m + 3 ≤ n, π ⟨m + 1, by omega⟩ < π ⟨m, by omega⟩ ∧
        π ⟨m, by omega⟩ < π ⟨m + 2, by omega⟩ := by
  rw [Equiv.Perm.hasConsecutivePatternAt_def]
  have eq0 (hm : m + 3 ≤ n) : (⟨m + 0, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (by simp)
  constructor
  · rintro ⟨hm, hiso⟩
    have hm3 : m + 3 ≤ n := by simpa only [PatternPerm.size_perm213] using hm
    rw [isOrderIsomorphic_def] at hiso
    have h10 := hiso ⟨1, by decide⟩ ⟨0, by decide⟩
    have h02 := hiso ⟨0, by decide⟩ ⟨2, by decide⟩
    simp only [Equiv.Perm.consecutiveWindow_apply, Fin.lt_def] at h10 h02
    exact ⟨hm3, Fin.lt_def.mpr (by simpa [eq0 hm3] using h10.mpr (by decide)),
      Fin.lt_def.mpr (by simpa [eq0 hm3] using h02.mpr (by decide))⟩
  · rintro ⟨hm3, h10, h02⟩
    refine ⟨by simpa only [PatternPerm.size_perm213] using hm3,
      (isOrderIsomorphic_def _ _).mpr fun ⟨iv, hi⟩ ⟨jv, hj⟩ ↦ ?_⟩
    have hi3 : iv < 3 := by simpa only [PatternPerm.size_perm213] using hi
    have hj3 : jv < 3 := by simpa only [PatternPerm.size_perm213] using hj
    rw [Equiv.Perm.consecutiveWindow_apply, Equiv.Perm.consecutiveWindow_apply,
      Fin.lt_def, Fin.lt_def]
    have h10v : (π ⟨m + 1, by omega⟩).val < (π ⟨m, by omega⟩).val := Fin.lt_def.mp h10
    have h02v : (π ⟨m, by omega⟩).val < (π ⟨m + 2, by omega⟩).val := Fin.lt_def.mp h02
    have p0 : (PatternPerm.perm213.perm ⟨0, by decide⟩).val = 1 := by decide
    have p1 : (PatternPerm.perm213.perm ⟨1, by decide⟩).val = 0 := by decide
    have p2 : (PatternPerm.perm213.perm ⟨2, by decide⟩).val = 2 := by decide
    rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show jv = 0 ∨ jv = 1 ∨ jv = 2 by omega) with rfl | rfl | rfl <;>
      dsimp only <;> simp only [eq0 hm3, p0, p1, p2] <;> omega

/-- Explicit 3-entry window characterization for containing the consecutive pattern `213`. -/
theorem containsConsecutive_perm213_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.ContainsConsecutive PatternPerm.perm213.perm ↔
      ∃ (m : ℕ) (hm : m + 3 ≤ n), π ⟨m + 1, by omega⟩ < π ⟨m, by omega⟩ ∧
        π ⟨m, by omega⟩ < π ⟨m + 2, by omega⟩ := by
  rw [Equiv.Perm.containsConsecutive_def]
  exact exists_congr fun m ↦ hasConsecutivePatternAt_perm213_iff π m

/-- Explicit 3-entry window characterization for avoiding the consecutive pattern `213`. -/
theorem avoidsConsecutive_perm213_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsConsecutive π PatternPerm.perm213 ↔
      ∀ (m : ℕ) (hm : m + 3 ≤ n),
        ¬ (π ⟨m + 1, by omega⟩ < π ⟨m, by omega⟩ ∧ π ⟨m, by omega⟩ < π ⟨m + 2, by omega⟩) := by
  rw [avoidsConsecutive_iff, containsConsecutive_perm213_iff]; push Not; rfl

end ConsecutiveAvoidance

/-! ### 3. Chain avoidance -/

section ChainAvoidance

/-- Pure single-pattern chain avoidance: `π` avoids the chain `(τ[0] : τ[1] : ⋯ : τ[k - 1])` when
`π ^ (i + 1)` avoids `τ[i]` for every `i : Fin τ.length`. -/
def AvoidsSingleChain {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : List PatternPerm) : Prop :=
  ∀ i : Fin τ.length, (π ^ (i.val + 1)).AvoidsPattern τ[i]

theorem avoidsSingleChain_def {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : List PatternPerm) :
    AvoidsSingleChain π τ ↔ ∀ i : Fin τ.length, (π ^ (i.val + 1)).AvoidsPattern τ[i] := Iff.rfl

@[simp] theorem avoidsSingleChain_nil {n : ℕ} (π : Equiv.Perm (Fin n)) :
    AvoidsSingleChain π [] :=
  fun i ↦ Fin.elim0 i

/-- Unfolding pure single-pattern chain avoidance on a nonempty list `σ :: τ`. -/
theorem avoidsSingleChain_cons {n : ℕ} (π : Equiv.Perm (Fin n)) (σ : PatternPerm)
    (τ : List PatternPerm) :
    AvoidsSingleChain π (σ :: τ) ↔
      π.AvoidsPattern σ ∧ ∀ i : Fin τ.length, (π ^ (i.val + 2)).AvoidsPattern τ[i] := by
  rw [avoidsSingleChain_def]
  refine ⟨fun h ↦ ⟨by simpa [pow_one] using h ⟨0, by simp⟩, fun i ↦
      by simpa [Nat.add_assoc] using h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩⟩, ?_⟩
  rintro ⟨h0, htail⟩ ⟨_ | k, hk⟩
  · simpa [pow_one] using h0
  · simpa [Nat.add_assoc] using htail ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Computable decidability of `AvoidsSingleChain`. -/
instance instDecidableAvoidsSingleChain {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : List PatternPerm) :
    Decidable (AvoidsSingleChain π τ) :=
  inferInstanceAs (Decidable (∀ i : Fin τ.length, (π ^ (i.val + 1)).AvoidsPattern τ[i]))

/-- The finset `S_n(τ₁ : τ₂ : ⋯ : τ_k)` of permutations in `Equiv.Perm (Fin n)` avoiding a pure
single-pattern chain `τ`. -/
def singleChainFinset (n : ℕ) (τ : List PatternPerm) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ AvoidsSingleChain π τ

theorem singleChainFinset_def (n : ℕ) (τ : List PatternPerm) :
    singleChainFinset n τ = Finset.univ.filter fun π ↦ AvoidsSingleChain π τ := rfl

@[simp, grind =] theorem mem_singleChainFinset {n : ℕ} {τ : List PatternPerm}
    {π : Equiv.Perm (Fin n)} : π ∈ singleChainFinset n τ ↔ AvoidsSingleChain π τ := by
  simp [singleChainFinset_def]

/-- An atomic pattern constraint in a chain step: either a classical pattern `σ` or a consecutive
pattern `σ̄`. -/
inductive ChainAtom where
  /-- A classical permutation pattern constraint `σ`. -/
  | classical (σ : PatternPerm)
  /-- A consecutive permutation pattern constraint `σ̄`. -/
  | consecutive (σ : PatternPerm)
  deriving DecidableEq

/-- Avoidance of a single `ChainAtom` by `π : Equiv.Perm (Fin n)`. -/
def AvoidsChainAtom {n : ℕ} (π : Equiv.Perm (Fin n)) : ChainAtom → Prop
  | .classical σ => π.AvoidsPattern σ
  | .consecutive σ => AvoidsConsecutive π σ

@[simp, grind =] theorem avoidsChainAtom_classical {n : ℕ} (π : Equiv.Perm (Fin n))
    (σ : PatternPerm) : AvoidsChainAtom π (.classical σ) ↔ π.AvoidsPattern σ := Iff.rfl

@[simp, grind =] theorem avoidsChainAtom_consecutive {n : ℕ} (π : Equiv.Perm (Fin n))
    (σ : PatternPerm) : AvoidsChainAtom π (.consecutive σ) ↔ AvoidsConsecutive π σ := Iff.rfl

/-- Computable decidability of `AvoidsChainAtom`. -/
instance instDecidableAvoidsChainAtom {n : ℕ} (π : Equiv.Perm (Fin n)) (a : ChainAtom) :
    Decidable (AvoidsChainAtom π a) :=
  match a with
  | .classical σ => inferInstanceAs (Decidable (π.AvoidsPattern σ))
  | .consecutive σ => inferInstanceAs (Decidable (AvoidsConsecutive π σ))

/-- General chain avoidance: `π` avoids `C : List (List ChainAtom)` when for every step `i`, the
`(i + 1)`-th power `π ^ (i + 1)` avoids every atomic pattern in `C[i]`. -/
def AvoidsChain {n : ℕ} (π : Equiv.Perm (Fin n)) (C : List (List ChainAtom)) : Prop :=
  ∀ i : Fin C.length, ∀ a ∈ C[i], AvoidsChainAtom (π ^ (i.val + 1)) a

theorem avoidsChain_def {n : ℕ} (π : Equiv.Perm (Fin n)) (C : List (List ChainAtom)) :
    AvoidsChain π C ↔ ∀ i : Fin C.length, ∀ a ∈ C[i], AvoidsChainAtom (π ^ (i.val + 1)) a :=
  Iff.rfl

@[simp] theorem avoidsChain_nil {n : ℕ} (π : Equiv.Perm (Fin n)) : AvoidsChain π [] :=
  fun i ↦ Fin.elim0 i

@[simp, grind =] theorem avoidsChain_singleton {n : ℕ} (π : Equiv.Perm (Fin n))
    (L : List ChainAtom) : AvoidsChain π [L] ↔ ∀ a ∈ L, AvoidsChainAtom π a := by
  rw [avoidsChain_def]
  refine ⟨fun h a ha ↦ by simpa [pow_one] using h ⟨0, by simp⟩ a ha, fun h ⟨k, hk⟩ a ha ↦ ?_⟩
  obtain rfl : k = 0 := by simp at hk; omega
  simpa [pow_one] using h a (by simpa using ha)

@[simp, grind =] theorem avoidsChain_pair {n : ℕ} (π : Equiv.Perm (Fin n))
    (L₁ L₂ : List ChainAtom) :
    AvoidsChain π [L₁, L₂] ↔
      (∀ a ∈ L₁, AvoidsChainAtom π a) ∧ (∀ a ∈ L₂, AvoidsChainAtom (π ^ 2) a) := by
  rw [avoidsChain_def]
  refine ⟨fun h ↦ ⟨fun a ha ↦ by simpa [pow_one] using h ⟨0, by simp⟩ a ha,
      fun a ha ↦ by simpa using h ⟨1, by simp⟩ a ha⟩, fun ⟨h1, h2⟩ ⟨k, hk⟩ a ha ↦ ?_⟩
  rcases (show k = 0 ∨ k = 1 by simp at hk; omega) with rfl | rfl
  · simpa [pow_one] using h1 a (by simpa using ha)
  · exact h2 a (by simpa using ha)

/-- Computable decidability of `AvoidsChain`. -/
instance instDecidableAvoidsChain {n : ℕ} (π : Equiv.Perm (Fin n)) (C : List (List ChainAtom)) :
    Decidable (AvoidsChain π C) :=
  inferInstanceAs (Decidable (∀ i : Fin C.length, ∀ a ∈ C[i], AvoidsChainAtom (π ^ (i.val + 1)) a))

/-- Pure single-pattern chain avoidance agrees with `AvoidsChain` via singleton classical steps. -/
theorem avoidsSingleChain_iff_avoidsChain {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : List PatternPerm) :
    AvoidsSingleChain π τ ↔ AvoidsChain π (τ.map fun σ ↦ [.classical σ]) := by
  rw [avoidsSingleChain_def, avoidsChain_def]
  constructor
  · intro h i a ha
    have hi : i.val < τ.length := by simpa using i.isLt
    obtain rfl : a = .classical τ[i.val] := by simpa using ha
    exact h ⟨i.val, hi⟩
  · intro h i
    have hi : i.val < (τ.map fun σ ↦ [ChainAtom.classical σ]).length := by simp
    exact h ⟨i.val, hi⟩ (.classical τ[i]) (by simp)

/-- The finset of permutations in `Equiv.Perm (Fin n)` avoiding a general chain `C`. -/
def chainAvoidingFinset (n : ℕ) (C : List (List ChainAtom)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π ↦ AvoidsChain π C

theorem chainAvoidingFinset_def (n : ℕ) (C : List (List ChainAtom)) :
    chainAvoidingFinset n C = Finset.univ.filter fun π ↦ AvoidsChain π C := rfl

@[simp, grind =] theorem mem_chainAvoidingFinset {n : ℕ} {C : List (List ChainAtom)}
    {π : Equiv.Perm (Fin n)} : π ∈ chainAvoidingFinset n C ↔ AvoidsChain π C := by
  simp [chainAvoidingFinset_def]

/-- `singleChainFinset` coincides with `chainAvoidingFinset` on singleton classical steps. -/
theorem singleChainFinset_eq_chainAvoidingFinset (n : ℕ) (τ : List PatternPerm) :
    singleChainFinset n τ = chainAvoidingFinset n (τ.map fun σ ↦ [.classical σ]) := by
  ext π; simp [avoidsSingleChain_iff_avoidsChain]

/-- The finset `S_n(312 : 312)` of permutations strongly avoiding `312`. -/
def stronglyAvoiding312Finset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  chainAvoidingFinset n [[.classical PatternPerm.perm312], [.classical PatternPerm.perm312]]

theorem stronglyAvoiding312Finset_def (n : ℕ) :
    stronglyAvoiding312Finset n =
      chainAvoidingFinset n [[.classical PatternPerm.perm312], [.classical PatternPerm.perm312]] :=
  rfl

@[simp, grind =] theorem mem_stronglyAvoiding312Finset {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ stronglyAvoiding312Finset n ↔ StronglyAvoids π PatternPerm.perm312 := by
  simp [stronglyAvoiding312Finset_def]

/-- The finset `S_n(231 : 231)` of permutations strongly avoiding `231`. -/
def stronglyAvoiding231Finset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  chainAvoidingFinset n [[.classical PatternPerm.perm231], [.classical PatternPerm.perm231]]

theorem stronglyAvoiding231Finset_def (n : ℕ) :
    stronglyAvoiding231Finset n =
      chainAvoidingFinset n [[.classical PatternPerm.perm231], [.classical PatternPerm.perm231]] :=
  rfl

@[simp, grind =] theorem mem_stronglyAvoiding231Finset {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ stronglyAvoiding231Finset n ↔ StronglyAvoids π PatternPerm.perm231 := by
  simp [stronglyAvoiding231Finset_def]

/-- The finset `S_n(231, 1432 : 231)` of permutations avoiding `231` and `1432` whose square avoids
`231`. -/
def chain231And1432To231 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  chainAvoidingFinset n
    [[.classical PatternPerm.perm231, .classical PatternPerm.perm1432],
     [.classical PatternPerm.perm231]]

theorem chain231And1432To231_def (n : ℕ) :
    chain231And1432To231 n = chainAvoidingFinset n
      [[.classical PatternPerm.perm231, .classical PatternPerm.perm1432],
       [.classical PatternPerm.perm231]] := rfl

@[simp, grind =] theorem mem_chain231And1432To231 {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ chain231And1432To231 n ↔
      π.AvoidsPattern PatternPerm.perm231 ∧ π.AvoidsPattern PatternPerm.perm1432 ∧
        (π ^ 2).AvoidsPattern PatternPerm.perm231 := by
  simp [chain231And1432To231_def, and_assoc]

/-- The finset `S_n(213, 312 : 213̄)` of permutations avoiding `213` and `312` whose square avoids
the consecutive pattern `213`. -/
def chain213And312ToConsec213 (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  chainAvoidingFinset n
    [[.classical PatternPerm.perm213, .classical PatternPerm.perm312],
     [.consecutive PatternPerm.perm213]]

theorem chain213And312ToConsec213_def (n : ℕ) :
    chain213And312ToConsec213 n = chainAvoidingFinset n
      [[.classical PatternPerm.perm213, .classical PatternPerm.perm312],
       [.consecutive PatternPerm.perm213]] := rfl

@[simp, grind =] theorem mem_chain213And312ToConsec213 {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ chain213And312ToConsec213 n ↔
      π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm312 ∧
        AvoidsConsecutive (π ^ 2) PatternPerm.perm213 := by
  simp [chain213And312ToConsec213_def, and_assoc]

end ChainAvoidance

/-! ### 4. Direct sum of permutations and pattern-avoidance transfer -/

section DirectSum

/-- Direct sum `σ ⊕ τ` of `σ : Equiv.Perm (Fin k)` and `τ : Equiv.Perm (Fin m)`, acting as `σ` on
the lower `k` elements and as `τ` shifted by `k` on the upper `m` elements. -/
def permDirectSum {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (k + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

theorem permDirectSum_def {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    permDirectSum σ τ = finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv) := rfl

/-- Direct sum `σ ⊕ τ` cast along a length identity `h : k + m = n` to `Equiv.Perm (Fin n)`. -/
def permDirectSumCast {k m n : ℕ} (h : k + m = n) (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  (finCongr h).symm.trans ((permDirectSum σ τ).trans (finCongr h))

theorem permDirectSumCast_def {k m n : ℕ} (h : k + m = n) (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) :
    permDirectSumCast h σ τ = (finCongr h).symm.trans ((permDirectSum σ τ).trans (finCongr h)) :=
  rfl

@[simp, grind =] theorem permDirectSum_castAdd {k m : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) (i : Fin k) :
    permDirectSum σ τ (Fin.castAdd m i) = Fin.castAdd m (σ i) := by
  change finSumFinEquiv (Equiv.sumCongr σ τ (finSumFinEquiv.symm (Fin.castAdd m i))) = _
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; rfl

@[simp, grind =] theorem permDirectSum_natAdd {k m : ℕ} (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    permDirectSum σ τ (Fin.natAdd k j) = Fin.natAdd k (τ j) := by
  change finSumFinEquiv (Equiv.sumCongr σ τ (finSumFinEquiv.symm (Fin.natAdd k j))) = _
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; rfl

/-- Pointwise value formula for `permDirectSum σ τ`. -/
theorem val_permDirectSum {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m))
    (i : Fin (k + m)) :
    (permDirectSum σ τ i).val =
      if h : i.val < k then (σ ⟨i.val, h⟩).val else (τ ⟨i.val - k, by omega⟩).val + k := by
  split_ifs with h
  · exact (congrArg (fun x ↦ (permDirectSum σ τ x).val) (Fin.ext rfl : i = Fin.castAdd m ⟨i.val, h⟩)
      ).trans (congrArg Fin.val (permDirectSum_castAdd σ τ ⟨i.val, h⟩))
  · exact (congrArg (fun x ↦ (permDirectSum σ τ x).val)
      (Fin.ext (by simp; omega) : i = Fin.natAdd k ⟨i.val - k, by omega⟩)).trans
      ((congrArg Fin.val (permDirectSum_natAdd σ τ ⟨i.val - k, by omega⟩)).trans
        (by simp [Nat.add_comm]))

/-- Value of `permDirectSumCast h σ τ` on the lower block `i.val < k`. -/
theorem val_permDirectSumCast_lt {k m n : ℕ} (h : k + m = n) (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) {i : Fin n} (hi : i.val < k) :
    (permDirectSumCast h σ τ i).val = (σ ⟨i.val, hi⟩).val := by
  change (finCongr h (permDirectSum σ τ ((finCongr h).symm i))).val = (σ ⟨i.val, hi⟩).val
  simp only [finCongr_apply, finCongr_symm, Fin.val_cast, val_permDirectSum, dite_eq_left hi]

/-- Value of `permDirectSumCast h σ τ` on the upper block `k ≤ i.val`. -/
theorem val_permDirectSumCast_ge {k m n : ℕ} (h : k + m = n) (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) {i : Fin n} (hi : k ≤ i.val) :
    (permDirectSumCast h σ τ i).val = (τ ⟨i.val - k, by omega⟩).val + k := by
  have hnot : ¬ i.val < k := by omega
  change (finCongr h (permDirectSum σ τ ((finCongr h).symm i))).val = _
  simp only [finCongr_apply, finCongr_symm, Fin.val_cast, val_permDirectSum, dite_eq_right hnot]

@[simp, grind =] theorem permDirectSum_one_one {k m : ℕ} :
    permDirectSum (1 : Equiv.Perm (Fin k)) (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

@[simp, grind =] theorem permDirectSumCast_one_one {k m n : ℕ} (h : k + m = n) :
    permDirectSumCast h (1 : Equiv.Perm (Fin k)) (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i; by_cases hi : i.val < k
  · rw [val_permDirectSumCast_lt h 1 1 hi]; rfl
  · rw [val_permDirectSumCast_ge h 1 1 (by omega)]; dsimp; omega

/-- Direct sum commutes with group multiplication of permutations. -/
@[simp] theorem permDirectSum_mul {k m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin k))
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    permDirectSum (σ₁ * σ₂) (τ₁ * τ₂) = permDirectSum σ₁ τ₁ * permDirectSum σ₂ τ₂ := by
  ext i
  exact Fin.addCases (fun _ ↦ by simp [Equiv.Perm.mul_apply])
    (fun _ ↦ by simp [Equiv.Perm.mul_apply]) i

/-- Direct sum commutes with natural powers: `(σ ⊕ τ) ^ r = σ ^ r ⊕ τ ^ r`. -/
theorem permDirectSum_pow {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) (r : ℕ) :
    permDirectSum σ τ ^ r = permDirectSum (σ ^ r) (τ ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_succ, pow_succ, ih, permDirectSum_mul]

/-- Squaring distributes over permutation direct sum: `(σ ⊕ τ) ^ 2 = σ ^ 2 ⊕ τ ^ 2`. -/
theorem permDirectSum_sq {k m : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    permDirectSum σ τ ^ 2 = permDirectSum (σ ^ 2) (τ ^ 2) := permDirectSum_pow σ τ 2

/-- Cast direct sum commutes with group multiplication of permutations. -/
@[simp] theorem permDirectSumCast_mul {k m n : ℕ} (h : k + m = n) (σ₁ σ₂ : Equiv.Perm (Fin k))
    (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    permDirectSumCast h (σ₁ * σ₂) (τ₁ * τ₂) =
      permDirectSumCast h σ₁ τ₁ * permDirectSumCast h σ₂ τ₂ := by
  ext i
  change (finCongr h (permDirectSum (σ₁ * σ₂) (τ₁ * τ₂) ((finCongr h).symm i))).val =
    (finCongr h (permDirectSum σ₁ τ₁ ((finCongr h).symm
      (finCongr h (permDirectSum σ₂ τ₂ ((finCongr h).symm i)))))).val
  rw [Equiv.symm_apply_apply, permDirectSum_mul]; rfl

/-- Cast direct sum commutes with natural powers. -/
theorem permDirectSumCast_pow {k m n : ℕ} (h : k + m = n) (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) (r : ℕ) :
    permDirectSumCast h σ τ ^ r = permDirectSumCast h (σ ^ r) (τ ^ r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_succ, pow_succ, ih, permDirectSumCast_mul]

/-- Squaring distributes over cast permutation direct sum: `(σ ⊕ τ) ^ 2 = σ ^ 2 ⊕ τ ^ 2`. -/
theorem permDirectSumCast_sq {k m n : ℕ} (h : k + m = n) (σ : Equiv.Perm (Fin k))
    (τ : Equiv.Perm (Fin m)) :
    permDirectSumCast h σ τ ^ 2 = permDirectSumCast h (σ ^ 2) (τ ^ 2) :=
  permDirectSumCast_pow h σ τ 2

/-- `permDirectSum` is jointly injective in both summands. -/
theorem permDirectSum_injective {k m : ℕ} : Function.Injective2 (@permDirectSum k m) := by
  intro σ₁ σ₂ τ₁ τ₂ heq; refine ⟨?_, ?_⟩
  · ext i; simpa [permDirectSum_castAdd] using
      congrArg (fun p : Equiv.Perm (Fin (k + m)) ↦ (p (Fin.castAdd m i)).val) heq
  · ext j; have hj := congrArg (fun p : Equiv.Perm (Fin (k + m)) ↦ (p (Fin.natAdd k j)).val) heq
    simp only [permDirectSum_natAdd, Fin.val_natAdd] at hj; omega

/-- `permDirectSumCast h · τ` is injective in the left summand. -/
theorem permDirectSumCast_injective_left {k m n : ℕ} (h : k + m = n) (τ : Equiv.Perm (Fin m)) :
    Function.Injective (fun σ : Equiv.Perm (Fin k) ↦ permDirectSumCast h σ τ) := by
  intro σ₁ σ₂ heq; ext i
  let x : Fin n := ⟨i.val, by omega⟩
  have hx : x.val < k := i.isLt
  have hi := congrArg (fun p : Equiv.Perm (Fin n) ↦ (p x).val) heq; dsimp only at hi
  rwa [val_permDirectSumCast_lt h σ₁ τ hx, val_permDirectSumCast_lt h σ₂ τ hx] at hi

/-- `permDirectSumCast h σ ·` is injective in the right summand. -/
theorem permDirectSumCast_injective_right {k m n : ℕ} (h : k + m = n) (σ : Equiv.Perm (Fin k)) :
    Function.Injective (fun τ : Equiv.Perm (Fin m) ↦ permDirectSumCast h σ τ) := by
  intro τ₁ τ₂ heq; ext j
  let x : Fin n := ⟨k + j.val, by omega⟩
  have hge : k ≤ x.val := by dsimp [x]; omega
  have hj := congrArg (fun p : Equiv.Perm (Fin n) ↦ (p x).val) heq; dsimp only at hj
  rw [val_permDirectSumCast_ge h σ τ₁ hge, val_permDirectSumCast_ge h σ τ₂ hge,
    show (⟨x.val - k, by omega⟩ : Fin m) = j from Fin.ext (by dsimp [x]; omega)] at hj
  omega

private lemma ne_of_apply_eq {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    (π a).val ≠ (π b).val := fun hv ↦ hab (π.injective (Fin.ext hv))

private theorem lower_perm_of_inv {k n : ℕ} (hle : k ≤ n) (π : Equiv.Perm (Fin n))
    (hto : ∀ i : Fin k, (π ⟨i.val, by omega⟩).val < k)
    (hinv : ∀ i : Fin k, (π.symm ⟨i.val, by omega⟩).val < k) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, (σ i).val = (π ⟨i.val, by omega⟩).val :=
  ⟨{ toFun := fun i ↦ ⟨(π ⟨i.val, by omega⟩).val, hto i⟩
     invFun := fun i ↦ ⟨(π.symm ⟨i.val, by omega⟩).val, hinv i⟩
     left_inv := fun i ↦ Fin.ext (by simp)
     right_inv := fun i ↦ Fin.ext (by simp) }, fun _ ↦ rfl⟩

/-- Any permutation `π : Equiv.Perm (Fin n)` with `k + 1 = n` fixing the top index `n - 1`
decomposes as `σ ⊕ 1` for some `σ : Equiv.Perm (Fin k)`. -/
theorem exists_eq_permDirectSumCast_one {k n : ℕ} (hk : k + 1 = n) (π : Equiv.Perm (Fin n))
    (hfix : π ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩) :
    ∃ σ : Equiv.Perm (Fin k), π = permDirectSumCast hk σ 1 := by
  have hsymm : π.symm ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := (Equiv.symm_apply_eq π).mpr hfix.symm
  obtain ⟨σ, hσ⟩ := lower_perm_of_inv (by omega : k ≤ n) π
    (fun i ↦ by
      have hne := ne_of_apply_eq π (a := ⟨i.val, by omega⟩) (b := ⟨n - 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      rw [hfix] at hne; have := (π ⟨i.val, by omega⟩).isLt; dsimp at hne; omega)
    (fun i ↦ by
      have hne := ne_of_apply_eq π.symm (a := ⟨i.val, by omega⟩) (b := ⟨n - 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      rw [hsymm] at hne; have := (π.symm ⟨i.val, by omega⟩).isLt; dsimp at hne; omega)
  refine ⟨σ, ?_⟩; ext x
  by_cases hx : x.val < k
  · rw [val_permDirectSumCast_lt hk σ 1 hx, hσ ⟨x.val, hx⟩]
  · rw [val_permDirectSumCast_ge hk σ 1 (by omega)]
    have hxeq : x = ⟨n - 1, by omega⟩ := Fin.ext (by have := x.isLt; dsimp; omega)
    have hlhs : (π x).val = n - 1 := by rw [hxeq, hfix]
    have := ((1 : Equiv.Perm (Fin 1)) ⟨x.val - k, by omega⟩).isLt; omega

/-- Any permutation `π : Equiv.Perm (Fin n)` with `k + 2 = n` swapping the top two indices `n - 2`
and `n - 1` decomposes as `σ ⊕ 21` for some `σ : Equiv.Perm (Fin k)`. -/
theorem exists_eq_permDirectSumCast_perm21 {k n : ℕ} (hk : k + 2 = n) (π : Equiv.Perm (Fin n))
    (h1 : π ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩)
    (h2 : π ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩) :
    ∃ σ : Equiv.Perm (Fin k), π = permDirectSumCast hk σ PatternPerm.perm21.perm := by
  have hs1 : π.symm ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := (Equiv.symm_apply_eq π).mpr h1.symm
  have hs2 : π.symm ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := (Equiv.symm_apply_eq π).mpr h2.symm
  obtain ⟨σ, hσ⟩ := lower_perm_of_inv (by omega : k ≤ n) π
    (fun i ↦ by
      have n1 := ne_of_apply_eq π (a := ⟨i.val, by omega⟩) (b := ⟨n - 2, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have n2 := ne_of_apply_eq π (a := ⟨i.val, by omega⟩) (b := ⟨n - 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      rw [h1] at n1; rw [h2] at n2; have := (π ⟨i.val, by omega⟩).isLt; dsimp at n1 n2; omega)
    (fun i ↦ by
      have n1 := ne_of_apply_eq π.symm (a := ⟨i.val, by omega⟩) (b := ⟨n - 1, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have n2 := ne_of_apply_eq π.symm (a := ⟨i.val, by omega⟩) (b := ⟨n - 2, by omega⟩)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      rw [hs1] at n1; rw [hs2] at n2; have := (π.symm ⟨i.val, by omega⟩).isLt
      dsimp at n1 n2; omega)
  have hk' : k + PatternPerm.perm21.size = n := hk
  have hp0 : (PatternPerm.perm21.perm ⟨0, by decide⟩).val = 1 := by decide
  have hp1 : (PatternPerm.perm21.perm ⟨1, by decide⟩).val = 0 := by decide
  refine ⟨σ, ?_⟩; ext x
  change (π x).val = (permDirectSumCast hk' σ PatternPerm.perm21.perm x).val
  by_cases hx : x.val < k
  · rw [val_permDirectSumCast_lt hk' σ PatternPerm.perm21.perm hx, hσ ⟨x.val, hx⟩]
  · rw [val_permDirectSumCast_ge hk' σ PatternPerm.perm21.perm (by omega)]
    by_cases hxk : x.val = k
    · have hxeq : x = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hlhs : (π x).val = n - 1 := by rw [hxeq, h1]
      rw [show (⟨x.val - k, by omega⟩ : Fin PatternPerm.perm21.size) = ⟨0, by decide⟩ from
        Fin.ext (by dsimp; omega), hp0]; omega
    · have hxeq : x = ⟨n - 1, by omega⟩ := Fin.ext (by have := x.isLt; dsimp; omega)
      have hlhs : (π x).val = n - 2 := by rw [hxeq, h2]
      rw [show (⟨x.val - k, by omega⟩ : Fin PatternPerm.perm21.size) = ⟨1, by decide⟩ from
        Fin.ext (by have := x.isLt; dsimp; omega), hp1]; omega

/-- Any permutation `π : Equiv.Perm (Fin n)` with `1 + m = n` fixing `0` decomposes as `1 ⊕ σ` for
some `σ : Equiv.Perm (Fin m)`. -/
theorem exists_eq_one_permDirectSumCast {m n : ℕ} (hm : 1 + m = n) (π : Equiv.Perm (Fin n))
    (hfix : π ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    ∃ σ : Equiv.Perm (Fin m), π = permDirectSumCast hm 1 σ := by
  have hsymm : π.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := (Equiv.symm_apply_eq π).mpr hfix.symm
  have hto_pos : ∀ j : Fin m, 0 < (π ⟨j.val + 1, by omega⟩).val := fun j ↦ by
    have := ne_of_apply_eq π (a := ⟨j.val + 1, by omega⟩) (b := ⟨0, by omega⟩)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    rw [hfix] at this; dsimp at this; omega
  have hinv_pos : ∀ j : Fin m, 0 < (π.symm ⟨j.val + 1, by omega⟩).val := fun j ↦ by
    have := ne_of_apply_eq π.symm (a := ⟨j.val + 1, by omega⟩) (b := ⟨0, by omega⟩)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    rw [hsymm] at this; dsimp at this; omega
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun j ↦ ⟨(π ⟨j.val + 1, by omega⟩).val - 1,
        by have := (π ⟨j.val + 1, by omega⟩).isLt; have := hto_pos j; omega⟩
      invFun := fun j ↦ ⟨(π.symm ⟨j.val + 1, by omega⟩).val - 1,
        by have := (π.symm ⟨j.val + 1, by omega⟩).isLt; have := hinv_pos j; omega⟩
      left_inv := fun j ↦ Fin.ext <| by
        dsimp only; have := hto_pos j
        rw [show (⟨(π ⟨j.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
            π ⟨j.val + 1, by omega⟩ from Fin.ext (by dsimp; omega), Equiv.symm_apply_apply]; simp
      right_inv := fun j ↦ Fin.ext <| by
        dsimp only; have := hinv_pos j
        rw [show (⟨(π.symm ⟨j.val + 1, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
            π.symm ⟨j.val + 1, by omega⟩ from Fin.ext (by dsimp; omega), Equiv.apply_symm_apply]
        simp }
  refine ⟨σ, ?_⟩; ext x
  by_cases hx : x.val < 1
  · rw [val_permDirectSumCast_lt hm 1 σ hx]
    have hxeq : x = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hlhs : (π x).val = 0 := by rw [hxeq, hfix]
    have hrhs : ((1 : Equiv.Perm (Fin 1)) ⟨x.val, hx⟩).val = 0 := by dsimp; omega
    omega
  · rw [val_permDirectSumCast_ge hm 1 σ (by omega)]
    let j : Fin m := ⟨x.val - 1, by omega⟩
    have hp := hto_pos j
    have hpx : (π ⟨j.val + 1, by omega⟩).val = (π x).val :=
      congrArg (fun y ↦ (π y).val) (Fin.ext (by dsimp [j]; omega))
    change (π x).val = (π ⟨j.val + 1, by omega⟩).val - 1 + 1; omega

/-- Left summand containment transfers across `permDirectSumCast`. -/
private theorem avoidsPattern_of_permDirectSumCast_left {k m n : ℕ} (h : k + m = n)
    {σ : Equiv.Perm (Fin k)} {τ : Equiv.Perm (Fin m)} {ρ : PatternPerm}
    (hπ : (permDirectSumCast h σ τ).AvoidsPattern ρ) : σ.AvoidsPattern ρ := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at hπ ⊢
  rintro ⟨e, hiso⟩
  let e' : Fin ρ.size ↪o Fin n := e.trans
    (OrderEmbedding.ofStrictMono (fun i : Fin k ↦ (⟨i.val, by omega⟩ : Fin n)) fun _ _ hij ↦ hij)
  refine hπ ⟨e', (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
  have ha := val_permDirectSumCast_lt h σ τ (e a).isLt (i := e' a)
  have hb := val_permDirectSumCast_lt h σ τ (e b).isLt (i := e' b)
  exact (Fin.lt_def.trans (by rw [ha, hb]; exact Fin.lt_def.symm)).trans
    ((isOrderIsomorphic_def _ _).mp hiso a b)

/-- Right summand containment transfers across `permDirectSumCast`. -/
private theorem avoidsPattern_of_permDirectSumCast_right {k m n : ℕ} (h : k + m = n)
    {σ : Equiv.Perm (Fin k)} {τ : Equiv.Perm (Fin m)} {ρ : PatternPerm}
    (hπ : (permDirectSumCast h σ τ).AvoidsPattern ρ) : τ.AvoidsPattern ρ := by
  rw [Equiv.Perm.avoidsPattern_iff, Equiv.Perm.containsPattern_iff_exists_orderEmbedding] at hπ ⊢
  rintro ⟨e, hiso⟩
  let e' : Fin ρ.size ↪o Fin n := e.trans (OrderEmbedding.ofStrictMono
    (fun j : Fin m ↦ (⟨k + j.val, by omega⟩ : Fin n)) fun _ _ hij ↦
      Fin.lt_def.mpr (Nat.add_lt_add_left hij k))
  refine hπ ⟨e', (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
  have hea : (e' a).val = k + (e a).val := rfl
  have heb : (e' b).val = k + (e b).val := rfl
  have ha : (permDirectSumCast h σ τ (e' a)).val = (τ (e a)).val + k := by
    rw [val_permDirectSumCast_ge h σ τ (by omega),
      show (⟨(e' a).val - k, by omega⟩ : Fin m) = e a from Fin.ext (by dsimp; omega)]
  have hb : (permDirectSumCast h σ τ (e' b)).val = (τ (e b)).val + k := by
    rw [val_permDirectSumCast_ge h σ τ (by omega),
      show (⟨(e' b).val - k, by omega⟩ : Fin m) = e b from Fin.ext (by dsimp; omega)]
  exact (show permDirectSumCast h σ τ (e' a) < permDirectSumCast h σ τ (e' b) ↔ τ (e a) < τ (e b)
    by rw [Fin.lt_def, Fin.lt_def, ha, hb]; omega).trans ((isOrderIsomorphic_def _ _).mp hiso a b)

/-- Sum-indecomposability of `231`: if `τ` avoids `231`, then `σ ⊕ τ` avoids `231` iff `σ` does. -/
private theorem avoidsPattern_perm231_permDirectSumCast_of_avoids {k m n : ℕ} (hk : k + m = n)
    (σ : Equiv.Perm (Fin k)) {τ : Equiv.Perm (Fin m)}
    (hτ : τ.AvoidsPattern PatternPerm.perm231) :
    (permDirectSumCast hk σ τ).AvoidsPattern PatternPerm.perm231 ↔
      σ.AvoidsPattern PatternPerm.perm231 := by
  refine ⟨avoidsPattern_of_permDirectSumCast_left hk, fun hσ ↦ ?_⟩
  rw [Equiv.Perm.avoidsPattern_perm231_iff] at hσ hτ ⊢
  intro i j l hij hjl ⟨hli, hij_val⟩
  by_cases hl : l.val < k
  · have hi : i.val < k := lt_trans hij (lt_trans hjl hl)
    have hj : j.val < k := lt_trans hjl hl
    rw [Fin.lt_def, val_permDirectSumCast_lt hk σ τ hl, val_permDirectSumCast_lt hk σ τ hi] at hli
    rw [Fin.lt_def, val_permDirectSumCast_lt hk σ τ hi,
      val_permDirectSumCast_lt hk σ τ hj] at hij_val
    exact hσ ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨l.val, hl⟩ hij hjl ⟨hli, hij_val⟩
  · by_cases hi : i.val < k
    · rw [Fin.lt_def, val_permDirectSumCast_ge hk σ τ (by omega),
        val_permDirectSumCast_lt hk σ τ hi] at hli
      have := (σ ⟨i.val, hi⟩).isLt; omega
    · rw [Fin.lt_def, val_permDirectSumCast_ge hk σ τ (by omega),
        val_permDirectSumCast_ge hk σ τ (by omega)] at hli
      rw [Fin.lt_def, val_permDirectSumCast_ge hk σ τ (by omega),
        val_permDirectSumCast_ge hk σ τ (by omega)] at hij_val
      exact hτ ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ ⟨l.val - k, by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- `σ ⊕ 1` avoids `231` if and only if `σ` avoids `231`. -/
theorem avoidsPattern_perm231_permDirectSumCast_one_iff {k n : ℕ} (hk : k + 1 = n)
    (σ : Equiv.Perm (Fin k)) :
    (permDirectSumCast hk σ (1 : Equiv.Perm (Fin 1))).AvoidsPattern PatternPerm.perm231 ↔
      σ.AvoidsPattern PatternPerm.perm231 :=
  avoidsPattern_perm231_permDirectSumCast_of_avoids hk σ
    (Equiv.Perm.avoidsPattern_of_lt _ (by decide))

/-- `σ ⊕ 21` avoids `231` if and only if `σ` avoids `231`. -/
theorem avoidsPattern_perm231_permDirectSumCast_perm21_iff {k n : ℕ} (hk : k + 2 = n)
    (σ : Equiv.Perm (Fin k)) :
    (permDirectSumCast hk σ PatternPerm.perm21.perm).AvoidsPattern PatternPerm.perm231 ↔
      σ.AvoidsPattern PatternPerm.perm231 :=
  avoidsPattern_perm231_permDirectSumCast_of_avoids (m := PatternPerm.perm21.size) hk σ
    (Equiv.Perm.avoidsPattern_of_lt _ (by decide))

/-- `σ ⊕ 12` avoids `231` if and only if `σ` avoids `231`. -/
theorem avoidsPattern_perm231_permDirectSumCast_id2_iff {k n : ℕ} (hk : k + 2 = n)
    (σ : Equiv.Perm (Fin k)) :
    (permDirectSumCast hk σ (1 : Equiv.Perm (Fin 2))).AvoidsPattern PatternPerm.perm231 ↔
      σ.AvoidsPattern PatternPerm.perm231 :=
  avoidsPattern_perm231_permDirectSumCast_of_avoids hk σ
    (Equiv.Perm.avoidsPattern_of_lt _ (by decide))

/-- If `m ≤ 2`, then `σ ⊕ τ` avoids `1432` if and only if `σ` avoids `1432`. -/
private theorem avoidsPattern_perm1432_permDirectSumCast_of_le_two {k m n : ℕ} (hk : k + m = n)
    (hm : m ≤ 2) (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin m)) :
    (permDirectSumCast hk σ τ).AvoidsPattern PatternPerm.perm1432 ↔
      σ.AvoidsPattern PatternPerm.perm1432 := by
  refine ⟨avoidsPattern_of_permDirectSumCast_left hk, fun hσ ↦ ?_⟩
  rw [Equiv.Perm.avoidsPattern_perm1432_iff] at hσ ⊢
  intro i j r l hij hjr hrl ⟨hil, hlr, hrj⟩
  have hij' : i.val < j.val := hij
  have hjr' : j.val < r.val := hjr
  have hrl' : r.val < l.val := hrl
  have hl : l.val < k := by
    by_contra hl
    by_cases hj : j.val < k
    · have hjv : (permDirectSumCast hk σ τ j).val < k := by
        rw [val_permDirectSumCast_lt hk σ τ hj]; exact (σ ⟨j.val, hj⟩).isLt
      have hlv : k ≤ (permDirectSumCast hk σ τ l).val := by
        rw [val_permDirectSumCast_ge hk σ τ (by omega)]; omega
      have : (permDirectSumCast hk σ τ l).val < (permDirectSumCast hk σ τ j).val := hlr.trans hrj
      omega
    · have := l.isLt; omega
  have hi : i.val < k := by omega
  have hj : j.val < k := by omega
  have hr : r.val < k := by omega
  rw [Fin.lt_def, val_permDirectSumCast_lt hk σ τ hi, val_permDirectSumCast_lt hk σ τ hl] at hil
  rw [Fin.lt_def, val_permDirectSumCast_lt hk σ τ hl, val_permDirectSumCast_lt hk σ τ hr] at hlr
  rw [Fin.lt_def, val_permDirectSumCast_lt hk σ τ hr, val_permDirectSumCast_lt hk σ τ hj] at hrj
  exact hσ ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨r.val, hr⟩ ⟨l.val, hl⟩ hij hjr hrl ⟨hil, hlr, hrj⟩

/-- `σ ⊕ 1` avoids `1432` if and only if `σ` avoids `1432`. -/
theorem avoidsPattern_perm1432_permDirectSumCast_one_iff {k n : ℕ} (hk : k + 1 = n)
    (σ : Equiv.Perm (Fin k)) :
    (permDirectSumCast hk σ (1 : Equiv.Perm (Fin 1))).AvoidsPattern PatternPerm.perm1432 ↔
      σ.AvoidsPattern PatternPerm.perm1432 :=
  avoidsPattern_perm1432_permDirectSumCast_of_le_two hk (by decide) σ 1

/-- `σ ⊕ 21` avoids `1432` if and only if `σ` avoids `1432`. -/
theorem avoidsPattern_perm1432_permDirectSumCast_perm21_iff {k n : ℕ} (hk : k + 2 = n)
    (σ : Equiv.Perm (Fin k)) :
    (permDirectSumCast hk σ PatternPerm.perm21.perm).AvoidsPattern PatternPerm.perm1432 ↔
      σ.AvoidsPattern PatternPerm.perm1432 :=
  avoidsPattern_perm1432_permDirectSumCast_of_le_two (m := PatternPerm.perm21.size) hk (by decide)
    σ PatternPerm.perm21.perm

private lemma one_le_of_lt_permDirectSumCast_one {m n : ℕ} (hm : 1 + m = n) (σ : Equiv.Perm (Fin m))
    {i u : Fin n} (hiu : i < u)
    (hval : permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ u <
      permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ i) : 1 ≤ i.val := by
  by_contra hi
  have hi0 : i.val < 1 := by omega
  have hu : 1 ≤ u.val := by have : i.val < u.val := hiu; omega
  rw [Fin.lt_def, val_permDirectSumCast_ge hm 1 σ hu, val_permDirectSumCast_lt hm 1 σ hi0] at hval
  have : ((1 : Equiv.Perm (Fin 1)) ⟨i.val, hi0⟩).val = 0 := by dsimp; omega
  omega

/-- `1 ⊕ σ` avoids `213` if and only if `σ` avoids `213`. -/
theorem avoidsPattern_perm213_one_permDirectSumCast_iff {m n : ℕ} (hm : 1 + m = n)
    (σ : Equiv.Perm (Fin m)) :
    (permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ).AvoidsPattern PatternPerm.perm213 ↔
      σ.AvoidsPattern PatternPerm.perm213 := by
  refine ⟨avoidsPattern_of_permDirectSumCast_right hm, fun hσ ↦ ?_⟩
  rw [Equiv.Perm.avoidsPattern_perm213_iff] at hσ ⊢
  intro i j l hij hjl ⟨hji, hil⟩
  have hi := one_le_of_lt_permDirectSumCast_one hm σ hij hji
  have hj : 1 ≤ j.val := by have : i.val < j.val := hij; omega
  have hl : 1 ≤ l.val := by have : j.val < l.val := hjl; omega
  rw [Fin.lt_def, val_permDirectSumCast_ge hm 1 σ hj, val_permDirectSumCast_ge hm 1 σ hi] at hji
  rw [Fin.lt_def, val_permDirectSumCast_ge hm 1 σ hi, val_permDirectSumCast_ge hm 1 σ hl] at hil
  exact hσ ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- `1 ⊕ σ` avoids `312` if and only if `σ` avoids `312`. -/
theorem avoidsPattern_perm312_one_permDirectSumCast_iff {m n : ℕ} (hm : 1 + m = n)
    (σ : Equiv.Perm (Fin m)) :
    (permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ).AvoidsPattern PatternPerm.perm312 ↔
      σ.AvoidsPattern PatternPerm.perm312 := by
  refine ⟨avoidsPattern_of_permDirectSumCast_right hm, fun hσ ↦ ?_⟩
  rw [Equiv.Perm.avoidsPattern_perm312_iff] at hσ ⊢
  intro i j l hij hjl ⟨hjl_val, hli⟩
  have hi := one_le_of_lt_permDirectSumCast_one hm σ (hij.trans hjl) hli
  have hj : 1 ≤ j.val := by have : i.val < j.val := hij; omega
  have hl : 1 ≤ l.val := by have : j.val < l.val := hjl; omega
  rw [Fin.lt_def, val_permDirectSumCast_ge hm 1 σ hj, val_permDirectSumCast_ge hm 1 σ hl]
    at hjl_val
  rw [Fin.lt_def, val_permDirectSumCast_ge hm 1 σ hl, val_permDirectSumCast_ge hm 1 σ hi] at hli
  exact hσ ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
    (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩

/-- `1 ⊕ σ` avoids the consecutive pattern `213` if and only if `σ` avoids the consecutive pattern
`213`. -/
theorem avoidsConsecutive_perm213_one_permDirectSumCast_iff {m n : ℕ} (hm : 1 + m = n)
    (σ : Equiv.Perm (Fin m)) :
    AvoidsConsecutive (permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ) PatternPerm.perm213 ↔
      AvoidsConsecutive σ PatternPerm.perm213 := by
  have val_shift (r : ℕ) (hr : r + 1 < n) :
      (permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ ⟨r + 1, hr⟩).val =
        (σ ⟨r, by omega⟩).val + 1 := by
    rw [val_permDirectSumCast_ge hm 1 σ (by simp),
      show (⟨(⟨r + 1, hr⟩ : Fin n).val - 1, by omega⟩ : Fin m) = ⟨r, by omega⟩ from
        Fin.ext (by simp)]
  rw [avoidsConsecutive_perm213_iff, avoidsConsecutive_perm213_iff]
  constructor
  · intro h p hp ⟨h1, h2⟩
    refine h (p + 1) (by omega) ⟨?_, ?_⟩
    · rw [Fin.lt_def, val_shift (p + 1) (by omega), val_shift p (by omega)]
      exact Nat.add_lt_add_right h1 1
    · rw [Fin.lt_def, val_shift p (by omega), val_shift (p + 2) (by omega)]
      exact Nat.add_lt_add_right h2 1
  · intro h p hp ⟨h1, h2⟩
    rcases p with _ | q
    · rw [Fin.lt_def, val_shift 0 (by omega), val_permDirectSumCast_lt hm 1 σ (by simp)] at h1
      have : ((1 : Equiv.Perm (Fin 1)) ⟨0, by omega⟩).val = 0 := rfl; omega
    · refine h q (by omega) ⟨?_, ?_⟩
      · rw [Fin.lt_def, val_shift (q + 1) (by omega), val_shift q (by omega)] at h1
        exact Fin.lt_def.mpr (by omega)
      · rw [Fin.lt_def, val_shift q (by omega), val_shift (q + 2) (by omega)] at h2
        exact Fin.lt_def.mpr (by omega)

end DirectSum

/-! ### 5. Concrete introductory and direct-sum examples -/

section Examples

/-- The length-7 permutation `1534627` from the introduction (`0 ↦ 0, 1 ↦ 4, 2 ↦ 2, 3 ↦ 3,
4 ↦ 5, 5 ↦ 1, 6 ↦ 6`). -/
def perm1534627 : Equiv.Perm (Fin 7) :=
  (PatternPerm.ofList [1, 5, 3, 4, 6, 2, 7] (by decide) (by decide) (by decide)).perm

/-- The length-7 involution `1325467` from the introduction (`0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 4,
4 ↦ 3, 5 ↦ 5, 6 ↦ 6`). -/
def perm1325467 : Equiv.Perm (Fin 7) :=
  (PatternPerm.ofList [1, 3, 2, 5, 4, 6, 7] (by decide) (by decide) (by decide)).perm

/-- Introductory example for `1534627`: avoids classical `3142`, contains classical `12345`,
avoids consecutive `321`, and contains consecutive `213` starting at index `4` (values `6, 2, 7`).
-/
theorem example_1534627 :
    perm1534627.AvoidsPattern PatternPerm.perm3142 ∧
      perm1534627.ContainsPattern (PatternPerm.increasingPerm 5 (by decide)) ∧
      AvoidsConsecutive perm1534627 PatternPerm.perm321 ∧
      perm1534627.HasConsecutivePatternAt PatternPerm.perm213.perm 4 ∧
      perm1534627.ContainsConsecutive PatternPerm.perm213.perm := by
  have hc : perm1534627.HasConsecutivePatternAt PatternPerm.perm213.perm 4 :=
    (hasConsecutivePatternAt_perm213_iff perm1534627 4).mpr ⟨by omega, by decide, by decide⟩
  exact ⟨by decide, by decide, by decide, hc,
    Equiv.Perm.containsConsecutive_of_hasConsecutivePatternAt hc⟩

/-- Introductory chain-avoidance example for `1325467`: `1325467 ∈ S_7(231, 1432 : 231)` and
`1325467 ^ 2 = 1`. -/
theorem example_1325467 :
    perm1325467 ∈ chain231And1432To231 7 ∧ perm1325467 ^ 2 = 1 := by
  have hsq : perm1325467 ^ 2 = 1 := by decide
  exact ⟨mem_chain231And1432To231.mpr ⟨by decide, by decide, hsq ▸ by decide⟩, hsq⟩

/-- Direct-sum example `231 ⊕ 21 = 23154` (0-based values `[1, 2, 0, 4, 3]`, 1-based word
`[2, 3, 1, 5, 4]`). -/
theorem example_directSum_231_21 :
    List.ofFn (fun i : Fin 5 ↦
        (permDirectSum PatternPerm.perm231.perm PatternPerm.perm21.perm i).val + 1) =
      [2, 3, 1, 5, 4] := by decide

end Examples

end Papers.arxiv_2405_03268
