module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Piccioni, Jacek Wesołowski,
   "Reversible Markov kernels and involutions on product spaces", arXiv:2408.08646,
   https://arxiv.org/abs/2408.08646v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2408_08646.Basic
public import Papers.arxiv_2408_08646.Reversibility
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Reflecting Random Walk on `ℕ` and Independence Characterization

This module formalizes Section 4 of Mauro Piccioni and Jacek Wesołowski,
*Reversible Markov kernels and involutions on product spaces* (`arXiv:2408.08646`):

1. **Reflecting random walk involution**: On `ℕ × WalkStep` with `WalkStep := Set.Icc (-1 : ℤ) 1`,
   the forward map `rwF (x, u) = (x + u)⁺` has accessible set `accessibleSet rwF` and uniquely
   accessible set `uniqueAccessibleSet rwF = accessibleSet rwF \ {(0, 0)}`, because
   `rwF (0, -1) = 0 = rwF (0, 0)`. Its canonical involutive augmentation `augmentationFun rwF`
   equals `rwG (x, u) = -u - 2 * (x + u)⁻`, and the only two involutive augmentations of `rwF`
   are `rwG` and `rwGSwapped`, obtained by swapping the values at `(0, 0)` and `(0, -1)`.
2. **Kernel reversibility and IP invariance**: For the three-point driving measure `walkNu p q r`
   and geometric law `geometricMeasure (walkGeoParam p q)` with parameter `θ = p / q` (`0 < p < q`),
   `randFunKernel rwF measurable_rwF (walkNu p q r)` is `geometricMeasure (walkGeoParam p q)`-
   reversible, so `augmentationMap rwF` preserves the product measure, yielding independence of
   `Y = (X + U)⁺` and `V = rwG (X, U)` with `Y ~ geometricMeasure (walkGeoParam p q)` and
   `V ~ walkNu p q r`.
3. **Characterization of independence**: For independent `X : Ω → ℕ` (with `P(X = 0) < 1`) and
   `U : Ω → WalkStep` (with `p = P(U = 1)`, `r = P(U = 0)`, `q = P(U = -1)`, `0 < p * q`),
   independence of `Y = rwF (X, U)` and `V = rwG (X, U)` forces `0 < P(X = 0)`, `0 < p' < q`,
   and `0 < p < q'` where `p' = P(V = 1)`, `q' = P(V = -1)`. When `0 < r`, `p < q`, `X` has law
   `geometricMeasure (walkGeoParam p q)`, and `(X, U)` and `(Y, V)` are identically distributed;
   when `r = 0`, the conditional laws of `X` given parity are geometric with rate
   `ρ ^ 2 = (p * p') / (q * q') ∈ (0, 1)`, `P(Odd X) = p'`, `P(Even X) = q'`, `P(Even Y) = q`,
   `P(Odd Y) = p`, and `p' = p` recovers the geometric law and distributional invariance.

## Main declarations

* `Papers.arxiv_2408_08646.WalkStep`, `Papers.arxiv_2408_08646.rwF`,
  `Papers.arxiv_2408_08646.rwG`, `Papers.arxiv_2408_08646.rwGSwapped`: reflecting random walk
  forward map, canonical augmentation, and swapped involution.
* `Papers.arxiv_2408_08646.accessibleSet_rwF`,
  `Papers.arxiv_2408_08646.uniqueAccessibleSet_rwF`,
  `Papers.arxiv_2408_08646.coe_augmentationFun_rwF`,
  `Papers.arxiv_2408_08646.involutive_augmentationMap_rwF`,
  `Papers.arxiv_2408_08646.eq_rwG_or_rwGSwapped_of_involutive`: augmentation analysis and
  two-choice classification.
* `Papers.arxiv_2408_08646.walkNu`, `Papers.arxiv_2408_08646.walkGeoParam`,
  `Papers.arxiv_2408_08646.isReversible_randFunKernel_rwF`,
  `Papers.arxiv_2408_08646.map_augmentationMap_rwF`: reversibility and product-measure
  invariance.
* `Papers.arxiv_2408_08646.prop_reflectingWalk_char`: repaired independence characterization
  under standard Lean axioms.
* `Papers.arxiv_2408_08646.prop_reflectingWalk_char_counterexample`: explicit counterexample
  showing `p < q` can fail when `r = 0`.

## Source correspondence

* Section 4, Example 7: `WalkStep`, `rwF`, `rwG`, `accessibleSet_rwF`, `uniqueAccessibleSet_rwF`,
  `not_mem_uniqueAccessibleSet_rwF_zero`, `coe_augmentationFun_rwF`, `rwGSwapped`,
  `involutive_rwGSwapped`, `eq_rwG_or_rwGSwapped_of_involutive`, `walkNu`, `walkGeoParam`,
  `isReversible_randFunKernel_rwF`, `map_augmentationMap_rwF`, `rwF_indepFun_rwG`, and
  `rwG_hasLaw_walkNu`.
* Section 4, Proposition 3: `prop_reflectingWalk_char` and
  `prop_reflectingWalk_char_counterexample`.

## Formalization Notes

* In `RMK.tex` (Section 4, Proposition 3, line 472, `arXiv:2408.08646`), the theorem statement
  asserts `p < q` unconditionally whenever `(X + U)⁺` and `-U - 2(X + U)⁻` are independent.
  While `p < q` holds whenever `r > 0` or `r = 0` with `p' = p`, in the `r = 0` case with `p' ≠ p`
  independence only forces `0 < p' < q` and `0 < p < q'`. Any choice with `p ≥ q` (for instance
  `p = 2 / 3`, `q = 1 / 3`, `r = 0`, `p' = 1 / 6`, `q' = 5 / 6`) is realized by the conditional
  geometric distribution of part (ii), as verified in `prop_reflectingWalk_char_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2408_08646

/-! ### Driving space, forward map, and involutive augmentations -/

section ReflectingWalkMap

/-- Discrete three-point driving space `{-1, 0, 1} ⊆ ℤ` for the reflecting random walk. -/
abbrev WalkStep := Set.Icc (-1 : ℤ) 1

/-- Upward step `+1` in `WalkStep`. -/
def walkOne : WalkStep := ⟨1, Set.mem_Icc.2 (by omega)⟩

/-- Zero step `0` in `WalkStep`. -/
def walkZero : WalkStep := ⟨0, Set.mem_Icc.2 (by omega)⟩

/-- Downward step `-1` in `WalkStep`. -/
def walkNegOne : WalkStep := ⟨-1, Set.mem_Icc.2 (by omega)⟩

/-- Definitional expansion of `walkOne`. -/
theorem walkOne_def : walkOne = (⟨1, Set.mem_Icc.2 (by omega)⟩ : WalkStep) := rfl
/-- Definitional expansion of `walkZero`. -/
theorem walkZero_def : walkZero = (⟨0, Set.mem_Icc.2 (by omega)⟩ : WalkStep) := rfl
/-- Definitional expansion of `walkNegOne`. -/
theorem walkNegOne_def : walkNegOne = (⟨-1, Set.mem_Icc.2 (by omega)⟩ : WalkStep) := rfl
/-- Underlying integer value of `walkOne`. -/
@[simp, grind =] theorem coe_walkOne : (walkOne : ℤ) = 1 := rfl
/-- Underlying integer value of `walkZero`. -/
@[simp, grind =] theorem coe_walkZero : (walkZero : ℤ) = 0 := rfl
/-- Underlying integer value of `walkNegOne`. -/
@[simp, grind =] theorem coe_walkNegOne : (walkNegOne : ℤ) = -1 := rfl
/-- `walkOne` is distinct from `walkZero`. -/
@[simp] theorem walkOne_ne_walkZero : walkOne ≠ walkZero := by decide
/-- `walkOne` is distinct from `walkNegOne`. -/
@[simp] theorem walkOne_ne_walkNegOne : walkOne ≠ walkNegOne := by decide
/-- `walkZero` is distinct from `walkNegOne`. -/
@[simp] theorem walkZero_ne_walkNegOne : walkZero ≠ walkNegOne := by decide

/-- Exhaustion of `WalkStep` into `walkOne`, `walkZero`, and `walkNegOne`. -/
theorem walkStep_eq_cases (u : WalkStep) : u = walkOne ∨ u = walkZero ∨ u = walkNegOne := by
  rcases u with ⟨z, hz⟩
  rw [Set.mem_Icc] at hz
  rcases show z = 1 ∨ z = 0 ∨ z = -1 by omega with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The reflecting random walk forward map `(x, u) ↦ (x + u)⁺` on `ℕ × WalkStep`. -/
def rwF (p : ℕ × WalkStep) : ℕ := ((p.1 : ℤ) + p.2.1).toNat

/-- Definitional expansion of `rwF`. -/
theorem rwF_def (p : ℕ × WalkStep) : rwF p = ((p.1 : ℤ) + p.2.1).toNat := rfl

/-- Component-wise formula for `rwF`. -/
@[simp, grind =] theorem rwF_apply (x : ℕ) (u : WalkStep) : rwF (x, u) = ((x : ℤ) + u.1).toNat :=
  rfl

/-- Measurability of `rwF`. -/
@[fun_prop] theorem measurable_rwF : Measurable rwF := Measurable.of_discrete

/-- Range invariant showing `-u - 2 * (x + u)⁻ ∈ [-1, 1]` on `ℕ × WalkStep`. -/
theorem rwG_mem_Icc (p : ℕ × WalkStep) :
    -(p.2 : ℤ) - 2 * max (-((p.1 : ℤ) + p.2.1)) 0 ∈ Set.Icc (-1 : ℤ) 1 := by
  have hu := Set.mem_Icc.1 p.2.2
  rw [Set.mem_Icc]
  omega

/-- The canonical involutive augmentation second component `-u - 2 * (x + u)⁻` on
`ℕ × WalkStep`. -/
def rwG (p : ℕ × WalkStep) : WalkStep :=
  ⟨-(p.2 : ℤ) - 2 * max (-((p.1 : ℤ) + p.2.1)) 0, rwG_mem_Icc p⟩

/-- Definitional expansion of `rwG`. -/
theorem rwG_def (p : ℕ × WalkStep) :
    rwG p = ⟨-(p.2 : ℤ) - 2 * max (-((p.1 : ℤ) + p.2.1)) 0, rwG_mem_Icc p⟩ := rfl

/-- Underlying integer formula for `rwG`. -/
@[simp, grind =]
theorem coe_rwG (p : ℕ × WalkStep) :
    (rwG p : ℤ) = -(p.2 : ℤ) - 2 * max (-((p.1 : ℤ) + p.2.1)) 0 := rfl

/-- Component-wise integer formula for `rwG`. -/
theorem coe_rwG_apply (x : ℕ) (u : WalkStep) :
    (rwG (x, u) : ℤ) = -(u : ℤ) - 2 * max (-((x : ℤ) + u.1)) 0 := rfl

/-- Measurability of `rwG`. -/
@[fun_prop] theorem measurable_rwG : Measurable rwG := Measurable.of_discrete

/-- Evaluation of `rwG` at `(0, -1)`. -/
@[simp] theorem rwG_zero_negOne : rwG (0, walkNegOne) = walkNegOne := Subtype.ext (by simp)

/-- Evaluation of `rwG` at `(k, 0)`. -/
@[simp] theorem rwG_of_walkZero (k : ℕ) : rwG (k, walkZero) = walkZero :=
  Subtype.ext (by simp only [coe_rwG, coe_walkZero]; omega)

/-- Evaluation of `rwG` at `(k, 1)`. -/
@[simp] theorem rwG_of_walkOne (k : ℕ) : rwG (k, walkOne) = walkNegOne :=
  Subtype.ext (by simp only [coe_rwG, coe_walkOne, coe_walkNegOne]; omega)

/-- Evaluation of `rwG` at `(k + 1, -1)`. -/
@[simp] theorem rwG_succ_negOne (k : ℕ) : rwG (k + 1, walkNegOne) = walkOne :=
  Subtype.ext (by simp only [coe_rwG, coe_walkNegOne, coe_walkOne]; omega)

/-- Membership characterization for `accessibleSet rwF`. -/
theorem mem_accessibleSet_rwF_iff (x y : ℕ) :
    (x, y) ∈ accessibleSet rwF ↔ y ≤ x + 1 ∧ x ≤ y + 1 := by
  simp only [mem_accessibleSet_iff, rwF_apply]
  constructor
  · rintro ⟨u, hu⟩
    have hu_mem := Set.mem_Icc.1 u.2
    omega
  · rintro ⟨h1, h2⟩
    rcases show y = x + 1 ∨ y = x ∨ x = y + 1 by omega with rfl | rfl | rfl
    · exact ⟨walkOne, by simp⟩
    · exact ⟨walkZero, by simp⟩
    · exact ⟨walkNegOne, by simp⟩

/-- The accessible set of `rwF` consists of adjacent pairs `(x, x ± 1)` (`x ≥ 1`), `(0, 1)`, and
diagonal pairs `(x, x)`. -/
theorem accessibleSet_rwF :
    accessibleSet rwF =
      {p : ℕ × ℕ | p.2 = p.1 + 1 ∨ (0 < p.1 ∧ p.2 = p.1 - 1) ∨ p.1 = p.2} := by
  ext ⟨x, y⟩
  rw [mem_accessibleSet_rwF_iff, Set.mem_ofPred_eq]
  omega

/-- Symmetry of `accessibleSet rwF`. -/
theorem accessibleSet_rwF_symmetric :
    ∀ x y : ℕ, (x, y) ∈ accessibleSet rwF → (y, x) ∈ accessibleSet rwF := by
  intro x y h
  rw [mem_accessibleSet_rwF_iff] at h ⊢
  exact ⟨h.2, h.1⟩

/-- The origin `(0, 0)` is not uniquely accessible because both `u = -1` and `u = 0` satisfy
`rwF (0, u) = 0`. -/
theorem not_mem_uniqueAccessibleSet_rwF_zero :
    (0, 0) ∉ uniqueAccessibleSet rwF ∧ rwF (0, walkNegOne) = 0 ∧ rwF (0, walkZero) = 0 := by
  refine ⟨?_, by simp, by simp⟩
  intro huniq
  rw [mem_uniqueAccessibleSet_iff] at huniq
  rcases huniq with ⟨u, -, hu⟩
  exact walkZero_ne_walkNegOne ((hu walkZero (by simp)).trans (hu walkNegOne (by simp)).symm)

/-- The uniquely accessible set of `rwF` is `accessibleSet rwF \ {(0, 0)}`. -/
theorem uniqueAccessibleSet_rwF :
    uniqueAccessibleSet rwF = accessibleSet rwF \ {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨uniqueAccessibleSet_subset_accessibleSet rwF h, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact not_mem_uniqueAccessibleSet_rwF_zero.1 h
  · rintro ⟨⟨u, hu⟩, hne⟩
    refine ⟨u, hu, fun v hv ↦ ?_⟩
    have hu_mem := Set.mem_Icc.1 u.2
    have hv_mem := Set.mem_Icc.1 v.2
    rw [rwF_apply] at hu hv
    exact Subtype.ext (by omega)

/-- The non-uniquely accessible pairs of `rwF` lie on the diagonal. -/
theorem accessibleSet_diff_uniqueAccessibleSet_rwF :
    accessibleSet rwF \ uniqueAccessibleSet rwF ⊆ {p : ℕ × ℕ | p.1 = p.2} := by
  intro ⟨x, y⟩ h
  rw [Set.mem_sdiff, uniqueAccessibleSet_rwF] at h
  have hxy : (x, y) = (0, 0) := by
    by_contra hne
    exact h.2 ⟨h.1, hne⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
  rfl

/-- Exact complement characterization of `uniqueRegion rwF`. -/
theorem uniqueRegion_rwF :
    uniqueRegion rwF = ({(0, walkZero), (0, walkNegOne)} : Set (ℕ × WalkStep))ᶜ := by
  ext ⟨x, u⟩
  rw [mem_uniqueRegion_iff, uniqueAccessibleSet_rwF, Set.mem_sdiff, Set.mem_singleton_iff,
    Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hacc : (x, rwF (x, u)) ∈ accessibleSet rwF := ⟨u, rfl⟩
  simp only [hacc, true_and, Prod.mk.injEq, not_and]
  rcases x with _ | x <;> rcases walkStep_eq_cases u with rfl | rfl | rfl <;> simp [rwF_apply]

/-- On `uniqueAccessibleSet rwF`, the unique witness satisfies `(uniqueWitness rwF h).1 = y - x`. -/
theorem coe_uniqueWitness_rwF {x y : ℕ} (h : (x, y) ∈ uniqueAccessibleSet rwF) :
    (uniqueWitness rwF h).1 = (y : ℤ) - x := by
  have hdiff : (x, y) ∈ accessibleSet rwF \ {(0, 0)} := by rwa [← uniqueAccessibleSet_rwF]
  have hyx := (mem_accessibleSet_rwF_iff x y).1 hdiff.1
  have hne : ¬ (x = 0 ∧ y = 0) := fun h0 ↦ hdiff.2 (Prod.ext h0.1 h0.2)
  have hmem : (y : ℤ) - x ∈ Set.Icc (-1 : ℤ) 1 := by rw [Set.mem_Icc]; omega
  have heq : uniqueWitness rwF h = ⟨(y : ℤ) - x, hmem⟩ := by
    rw [uniqueWitness_eq_iff, rwF_apply]
    dsimp only
    omega
  exact congrArg Subtype.val heq

/-- Pointwise equality `augmentationFun rwF p = rwG p`. -/
theorem augmentationFun_rwF (p : ℕ × WalkStep) :
    augmentationFun rwF p = rwG p := by
  rcases p with ⟨x, u⟩
  by_cases hp : (x, u) ∈ uniqueRegion rwF
  · rw [augmentationFun_of_mem_uniqueRegion accessibleSet_rwF_symmetric
      accessibleSet_diff_uniqueAccessibleSet_rwF hp]
    refine Subtype.ext ?_
    rw [coe_uniqueWitness_rwF, coe_rwG_apply, rwF_apply]
    rw [uniqueRegion_rwF, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hu := Set.mem_Icc.1 u.2
    have hnot : ¬ (x = 0 ∧ (u : ℤ) ≤ 0) := by
      rintro ⟨rfl, hle⟩
      rcases walkStep_eq_cases u with rfl | rfl | rfl
      · simp at hle
      · exact hp (Or.inl rfl)
      · exact hp (Or.inr rfl)
    omega
  · rw [augmentationFun_of_notMem_uniqueRegion accessibleSet_rwF_symmetric
      accessibleSet_diff_uniqueAccessibleSet_rwF hp]
    rw [uniqueRegion_rwF, Set.mem_compl_iff, not_not, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with h | h <;> rw [h] <;> simp

/-- Explicit integer formula for `augmentationFun rwF`. -/
theorem coe_augmentationFun_rwF (p : ℕ × WalkStep) :
    (augmentationFun rwF p).1 = -(p.2 : ℤ) - 2 * max (-((p.1 : ℤ) + p.2.1)) 0 := by
  rw [augmentationFun_rwF, coe_rwG]

/-- `augmentationMap rwF` is an involution on `ℕ × WalkStep`. -/
theorem involutive_augmentationMap_rwF : Function.Involutive (augmentationMap rwF) :=
  involutive_augmentationMap accessibleSet_rwF_symmetric
    accessibleSet_diff_uniqueAccessibleSet_rwF

/-- `(rwF, rwG)` is an involution on `ℕ × WalkStep`. -/
theorem involutive_rwG : Function.Involutive (fun p ↦ (rwF p, rwG p)) := by
  intro p
  have heq : (fun q ↦ (rwF q, rwG q)) = augmentationMap rwF :=
    funext fun q ↦ by rw [augmentationMap_apply, augmentationFun_rwF]
  rw [heq]
  exact involutive_augmentationMap_rwF p

/-- Second involutive augmentation of `rwF`, obtained by swapping the values at `(0, 0)` and
`(0, -1)`. -/
def rwGSwapped (p : ℕ × WalkStep) : WalkStep :=
  if p.1 = 0 ∧ p.2 = walkZero then walkNegOne
  else if p.1 = 0 ∧ p.2 = walkNegOne then walkZero
  else rwG p

/-- Definitional expansion of `rwGSwapped`. -/
theorem rwGSwapped_def (p : ℕ × WalkStep) :
    rwGSwapped p =
      if p.1 = 0 ∧ p.2 = walkZero then walkNegOne
      else if p.1 = 0 ∧ p.2 = walkNegOne then walkZero
      else rwG p := rfl

/-- Evaluation of `rwGSwapped` at `(0, 0)`. -/
@[simp] theorem rwGSwapped_zero_zero : rwGSwapped (0, walkZero) = walkNegOne := by
  simp [rwGSwapped_def]

/-- Evaluation of `rwGSwapped` at `(0, -1)`. -/
@[simp] theorem rwGSwapped_zero_negOne : rwGSwapped (0, walkNegOne) = walkZero := by
  simp [rwGSwapped_def]

/-- On `uniqueRegion rwF`, `rwGSwapped` agrees with `rwG`. -/
theorem rwGSwapped_of_mem_uniqueRegion {p : ℕ × WalkStep} (hp : p ∈ uniqueRegion rwF) :
    rwGSwapped p = rwG p := by
  rw [uniqueRegion_rwF, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have h0 : ¬ (p.1 = 0 ∧ p.2 = walkZero) := fun ⟨h1, h2⟩ ↦ hp (Or.inl (Prod.ext h1 h2))
  have h1 : ¬ (p.1 = 0 ∧ p.2 = walkNegOne) := fun ⟨h1', h2'⟩ ↦ hp (Or.inr (Prod.ext h1' h2'))
  rw [rwGSwapped_def, ite_eq_right_iff.2 (fun h ↦ absurd h h0),
    ite_eq_right_iff.2 (fun h ↦ absurd h h1)]

private lemma mem_uniqueRegion_rwG_iff (p : ℕ × WalkStep) :
    (rwF p, rwG p) ∈ uniqueRegion rwF ↔ p ∈ uniqueRegion rwF := by
  rcases p with ⟨x, u⟩
  rcases x with _ | x
  · rcases walkStep_eq_cases u with rfl | rfl | rfl <;> simp [uniqueRegion_rwF, rwF_apply]
  · rw [uniqueRegion_rwF]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      Nat.succ_ne_zero, false_and, or_self, not_false_eq_true, iff_true, not_or]
    rcases walkStep_eq_cases u with rfl | rfl | rfl
    · simp [rwF_apply]; omega
    · simp [rwF_apply]
    · simp

/-- `rwG` and `rwGSwapped` are distinct augmentations. -/
theorem rwG_ne_rwGSwapped : rwG ≠ rwGSwapped := by
  intro h
  have h0 := congrFun h (0, walkZero)
  simp only [rwG_of_walkZero, rwGSwapped_zero_zero] at h0
  exact walkZero_ne_walkNegOne h0

/-- `(rwF, rwGSwapped)` is an involution on `ℕ × WalkStep`. -/
theorem involutive_rwGSwapped : Function.Involutive (fun p ↦ (rwF p, rwGSwapped p)) := by
  intro ⟨x, u⟩
  by_cases hp : (x, u) ∈ uniqueRegion rwF
  · have hq := (mem_uniqueRegion_rwG_iff (x, u)).2 hp
    dsimp only
    rw [rwGSwapped_of_mem_uniqueRegion hp, rwGSwapped_of_mem_uniqueRegion hq]
    exact involutive_rwG (x, u)
  · rw [uniqueRegion_rwF, Set.mem_compl_iff, not_not, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with h | h <;> rw [h] <;> simp

/-- Every involutive augmentation `(rwF, g)` on `ℕ × WalkStep` equals either `rwG` or
`rwGSwapped`. -/
theorem eq_rwG_or_rwGSwapped_of_involutive {g : ℕ × WalkStep → WalkStep}
    (hg : Function.Involutive (fun p ↦ (rwF p, g p))) :
    g = rwG ∨ g = rwGSwapped := by
  have heqOn := eqOn_augmentationFun_of_involutive accessibleSet_rwF_symmetric
    accessibleSet_diff_uniqueAccessibleSet_rwF hg
  have hsol : ∀ u, u = walkZero ∨ u = walkNegOne →
      g (0, u) = walkZero ∨ g (0, u) = walkNegOne := by
    intro u hu
    have hfst : rwF (0, g (0, u)) = 0 := by
      have h := congrArg Prod.fst (hg (0, u))
      rcases hu with rfl | rfl <;> simpa [rwF_apply] using h
    rcases walkStep_eq_cases (g (0, u)) with h1 | h0 | hn1
    · rw [h1] at hfst; simp [rwF_apply] at hfst
    · exact Or.inl h0
    · exact Or.inr hn1
  have h01 : ∀ c : WalkStep, (c = walkZero ∨ c = walkNegOne) → g (0, walkZero) = c →
      (c = walkZero ∧ g (0, walkNegOne) = walkNegOne) ∨
        (c = walkNegOne ∧ g (0, walkNegOne) = walkZero) := by
    intro c hc0 hc
    rcases walkStep_eq_cases c with rfl | rfl | rfl
    · simp at hc0
    · left; refine ⟨rfl, ?_⟩
      rcases hsol walkNegOne (Or.inr rfl) with h0 | h1
      · exfalso
        have hinv := congrArg Prod.snd (hg (0, walkNegOne))
        simp only [show rwF (0, walkNegOne) = 0 from by simp, h0, hc] at hinv
        exact walkZero_ne_walkNegOne hinv
      · exact h1
    · right; refine ⟨rfl, ?_⟩
      have hinv := congrArg Prod.snd (hg (0, walkZero))
      simpa [show rwF (0, walkZero) = 0 from by simp, hc] using hinv
  rcases h01 (g (0, walkZero)) (hsol walkZero (Or.inl rfl)) rfl with ⟨hg0, hg1⟩ | ⟨hg0, hg1⟩
  · left; ext ⟨x, u⟩; by_cases hmem : (x, u) ∈ uniqueRegion rwF
    · exact congrArg Subtype.val ((heqOn hmem).trans (augmentationFun_rwF (x, u)))
    · rw [uniqueRegion_rwF, Set.mem_compl_iff, not_not, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      rcases hmem with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simp [hg0, hg1]
  · right; ext ⟨x, u⟩; by_cases hmem : (x, u) ∈ uniqueRegion rwF
    · rw [rwGSwapped_of_mem_uniqueRegion hmem]
      exact congrArg Subtype.val ((heqOn hmem).trans (augmentationFun_rwF (x, u)))
    · rw [uniqueRegion_rwF, Set.mem_compl_iff, not_not, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      rcases hmem with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simp [hg0, hg1]

end ReflectingWalkMap

/-! ### Driving measure, geometric stationary law, kernel formulas, and reversibility -/

section ReflectingWalkKernel

/-- Three-point driving measure `p δ₁ + q δ₋₁ + r δ₀` on `WalkStep`. -/
noncomputable def walkNu (p q r : ℝ) : Measure WalkStep :=
  ENNReal.ofReal p • Measure.dirac walkOne +
    ENNReal.ofReal q • Measure.dirac walkNegOne +
    ENNReal.ofReal r • Measure.dirac walkZero

/-- Definitional expansion of `walkNu`. -/
theorem walkNu_def (p q r : ℝ) :
    walkNu p q r = ENNReal.ofReal p • Measure.dirac walkOne +
      ENNReal.ofReal q • Measure.dirac walkNegOne +
      ENNReal.ofReal r • Measure.dirac walkZero := rfl

/-- Every `walkNu p q r` is a finite measure on `WalkStep`. -/
instance isFiniteMeasure_walkNu (p q r : ℝ) : IsFiniteMeasure (walkNu p q r) where
  measure_univ_lt_top := by
    simp only [walkNu_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

/-- Singleton mass of `walkNu p q r` at `walkOne`. -/
@[simp] theorem walkNu_singleton_one (p q r : ℝ) :
    walkNu p q r {walkOne} = ENNReal.ofReal p := by
  simp [walkNu_def, walkOne_ne_walkNegOne.symm, walkOne_ne_walkZero.symm]

/-- Singleton mass of `walkNu p q r` at `walkNegOne`. -/
@[simp] theorem walkNu_singleton_negOne (p q r : ℝ) :
    walkNu p q r {walkNegOne} = ENNReal.ofReal q := by simp [walkNu_def]

/-- Singleton mass of `walkNu p q r` at `walkZero`. -/
@[simp] theorem walkNu_singleton_zero (p q r : ℝ) :
    walkNu p q r {walkZero} = ENNReal.ofReal r := by
  simp [walkNu_def, walkZero_ne_walkNegOne.symm]

/-- Real-valued singleton mass of `walkNu p q r` at `walkOne`. -/
theorem walkNu_real_singleton_one {p : ℝ} (hp : 0 ≤ p) (q r : ℝ) :
    (walkNu p q r).real {walkOne} = p := by
  rw [measureReal_def, walkNu_singleton_one, ENNReal.toReal_ofReal hp]

/-- Real-valued singleton mass of `walkNu p q r` at `walkNegOne`. -/
theorem walkNu_real_singleton_negOne (p : ℝ) {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    (walkNu p q r).real {walkNegOne} = q := by
  rw [measureReal_def, walkNu_singleton_negOne, ENNReal.toReal_ofReal hq]

/-- Real-valued singleton mass of `walkNu p q r` at `walkZero`. -/
theorem walkNu_real_singleton_zero (p q : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (walkNu p q r).real {walkZero} = r := by
  rw [measureReal_def, walkNu_singleton_zero, ENNReal.toReal_ofReal hr]

/-- `walkNu p q r` is a probability measure whenever `0 ≤ p`, `0 ≤ q`, `0 ≤ r`, and
`p + q + r = 1`. -/
theorem isProbabilityMeasure_walkNu {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hsum : p + q + r = 1) : IsProbabilityMeasure (walkNu p q r) where
  measure_univ := by
    simp only [walkNu_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_add (add_nonneg hp hq) hr, hsum,
      ENNReal.ofReal_one]

/-- Success-probability parameter `1 - p / q` in `unitInterval` so that
`geometricMeasure (walkGeoParam p q)` assigns mass `(1 - p / q) * (p / q) ^ k` to `{k}`. -/
noncomputable def walkGeoParam (p q : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (1 - p / q)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional expansion of `walkGeoParam`. -/
theorem walkGeoParam_def (p q : ℝ) :
    walkGeoParam p q =
      ⟨max 0 (min 1 (1 - p / q)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ := rfl

/-- Real value of `walkGeoParam p q` on `0 ≤ p ≤ q` with `0 < q`. -/
@[simp, grind =]
theorem coe_walkGeoParam {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    (walkGeoParam p q : ℝ) = 1 - p / q := by
  have h0 : 0 ≤ p / q := div_nonneg hp hq.le
  have h1 : p / q ≤ 1 := (div_le_one hq).2 hpq
  simp [walkGeoParam_def, h0, h1]

/-- `walkGeoParam p q` is nonzero when `0 ≤ p < q`. -/
theorem walkGeoParam_ne_zero {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    walkGeoParam p q ≠ 0 := by
  have hq : 0 < q := lt_of_le_of_lt hp hpq
  intro h
  have hcoe : (walkGeoParam p q : ℝ) = 0 := congrArg Subtype.val h
  rw [coe_walkGeoParam hp hpq.le hq] at hcoe
  have hlt : p / q < 1 := (div_lt_one hq).2 hpq
  linarith

/-- `walkGeoParam p q` is not `1` when `0 < p < q`. -/
theorem walkGeoParam_ne_one {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    walkGeoParam p q ≠ 1 := by
  have hq : 0 < q := lt_trans hp hpq
  intro h
  have hcoe : (walkGeoParam p q : ℝ) = 1 := congrArg Subtype.val h
  rw [coe_walkGeoParam hp.le hpq.le hq] at hcoe
  have hpos : 0 < p / q := div_pos hp hq
  linarith

/-- Singleton mass of `geometricMeasure (walkGeoParam p q)` at `k : ℕ`. -/
theorem geometricMeasure_walkGeoParam_singleton {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (k : ℕ) :
    geometricMeasure (walkGeoParam p q) {k} = ENNReal.ofReal ((1 - p / q) * (p / q) ^ k) := by
  have hq : 0 < q := lt_of_le_of_lt hp hpq
  rw [geometricMeasure_singleton (walkGeoParam_ne_zero hp hpq), coe_walkGeoParam hp hpq.le hq]
  have heq : (1 - (1 - p / q)) ^ k * (1 - p / q) = (1 - p / q) * (p / q) ^ k := by ring
  rw [heq]

/-- Real singleton mass of `geometricMeasure (walkGeoParam p q)` at `k : ℕ`. -/
theorem geometricMeasure_walkGeoParam_real_singleton {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (k : ℕ) :
    (geometricMeasure (walkGeoParam p q)).real {k} = (1 - p / q) * (p / q) ^ k := by
  have hq : 0 < q := lt_of_le_of_lt hp hpq
  rw [geometricMeasure_real_singleton (walkGeoParam_ne_zero hp hpq),
    coe_walkGeoParam hp hpq.le hq]
  ring

/-- Transition probability from `x` to `x + 1` under
`randFunKernel rwF measurable_rwF (walkNu p q r)`. -/
theorem randFunKernel_rwF_succ_right (p q r : ℝ) (x : ℕ) :
    randFunKernel rwF measurable_rwF (walkNu p q r) x {x + 1} = ENNReal.ofReal p := by
  rw [randFunKernel_apply_mem rwF measurable_rwF (walkNu p q r) (measurableSet_singleton _) x]
  have hset : {u : WalkStep | rwF (x, u) ∈ ({x + 1} : Set ℕ)} = {walkOne} := by
    ext u; rcases walkStep_eq_cases u with rfl | rfl | rfl
    · simp
    · simp [Subtype.ext_iff]
    · simp [Subtype.ext_iff]; omega
  rw [hset, walkNu_singleton_one]

/-- Transition probability from `x + 1` to `x` under
`randFunKernel rwF measurable_rwF (walkNu p q r)`. -/
theorem randFunKernel_rwF_succ_left (p q r : ℝ) (x : ℕ) :
    randFunKernel rwF measurable_rwF (walkNu p q r) (x + 1) {x} = ENNReal.ofReal q := by
  rw [randFunKernel_apply_mem rwF measurable_rwF (walkNu p q r) (measurableSet_singleton _)
    (x + 1)]
  have hset : {u : WalkStep | rwF (x + 1, u) ∈ ({x} : Set ℕ)} = {walkNegOne} := by
    ext u; rcases walkStep_eq_cases u with rfl | rfl | rfl
    · simp; omega
    · simp
    · simp
  rw [hset, walkNu_singleton_negOne]

/-- Holding probability from `x + 1` to `x + 1` under
`randFunKernel rwF measurable_rwF (walkNu p q r)`. -/
theorem randFunKernel_rwF_succ_self (p q r : ℝ) (x : ℕ) :
    randFunKernel rwF measurable_rwF (walkNu p q r) (x + 1) {x + 1} = ENNReal.ofReal r := by
  rw [randFunKernel_apply_mem rwF measurable_rwF (walkNu p q r) (measurableSet_singleton _)
    (x + 1)]
  have hset : {u : WalkStep | rwF (x + 1, u) ∈ ({x + 1} : Set ℕ)} = {walkZero} := by
    ext u; rcases walkStep_eq_cases u with rfl | rfl | rfl
    · simp [walkOne_ne_walkZero]; omega
    · simp
    · simp [walkZero_ne_walkNegOne.symm]
  rw [hset, walkNu_singleton_zero]

/-- Boundary holding probability from `0` to `0` under
`randFunKernel rwF measurable_rwF (walkNu p q r)`. -/
theorem randFunKernel_rwF_zero_zero (p q r : ℝ) :
    randFunKernel rwF measurable_rwF (walkNu p q r) 0 {0} =
      ENNReal.ofReal q + ENNReal.ofReal r := by
  rw [randFunKernel_apply_mem rwF measurable_rwF (walkNu p q r) (measurableSet_singleton _) 0]
  have hset : {u : WalkStep | rwF (0, u) ∈ ({0} : Set ℕ)} = {walkNegOne, walkZero} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, rwF_apply]
    rcases walkStep_eq_cases u with rfl | rfl | rfl <;> simp
  rw [hset, ← Set.singleton_union,
    measure_union (Set.disjoint_singleton.2 walkZero_ne_walkNegOne.symm)
      (measurableSet_singleton _),
    walkNu_singleton_negOne, walkNu_singleton_zero]

/-- Boundary holding probability at `0` in combined `ENNReal.ofReal (q + r)` form. -/
theorem randFunKernel_rwF_zero_zero_of_nonneg (p : ℝ) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    randFunKernel rwF measurable_rwF (walkNu p q r) 0 {0} = ENNReal.ofReal (q + r) := by
  rw [randFunKernel_rwF_zero_zero, ENNReal.ofReal_add hq hr]

/-- Non-adjacent states receive transition probability `0`. -/
theorem randFunKernel_rwF_of_not_adj {x y : ℕ} (h : ¬ (y ≤ x + 1 ∧ x ≤ y + 1)) (p q r : ℝ) :
    randFunKernel rwF measurable_rwF (walkNu p q r) x {y} = 0 := by
  rw [randFunKernel_apply_mem rwF measurable_rwF (walkNu p q r) (measurableSet_singleton _) x]
  have hemp : {u : WalkStep | rwF (x, u) ∈ ({y} : Set ℕ)} = ∅ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, rwF_apply]
    intro hu; have hu_mem := Set.mem_Icc.1 u.2; exact h (by omega)
  rw [hemp, measure_empty]

private theorem rw_detailed_balance_singleton {p q r : ℝ} (hp : 0 < p) (hpq : p < q)
    (x y : ℕ) :
    geometricMeasure (walkGeoParam p q) {x} *
        randFunKernel rwF measurable_rwF (walkNu p q r) x {y} =
      geometricMeasure (walkGeoParam p q) {y} *
        randFunKernel rwF measurable_rwF (walkNu p q r) y {x} := by
  have hq : 0 < q := lt_trans hp hpq
  have hstep : ∀ k : ℕ, geometricMeasure (walkGeoParam p q) {k} *
      randFunKernel rwF measurable_rwF (walkNu p q r) k {k + 1} =
      geometricMeasure (walkGeoParam p q) {k + 1} *
        randFunKernel rwF measurable_rwF (walkNu p q r) (k + 1) {k} := fun k ↦ by
    rw [geometricMeasure_walkGeoParam_singleton hp.le hpq k,
      geometricMeasure_walkGeoParam_singleton hp.le hpq (k + 1),
      randFunKernel_rwF_succ_right, randFunKernel_rwF_succ_left,
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.2 ((div_le_one hq).2 hpq.le))
        (pow_nonneg (div_nonneg hp.le hq.le) k)),
      ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.2 ((div_le_one hq).2 hpq.le))
        (pow_nonneg (div_nonneg hp.le hq.le) (k + 1)))]
    congr 1; rw [pow_succ]; field_simp [hq.ne']
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hy1 : y = x + 1
    · subst hy1; exact hstep x
    · by_cases hx1 : x = y + 1
      · subst hx1; exact (hstep y).symm
      · have h1 := randFunKernel_rwF_of_not_adj (x := x) (y := y) (by omega) p q r
        have h2 := randFunKernel_rwF_of_not_adj (x := y) (y := x) (by omega) p q r
        rw [h1, h2, mul_zero, mul_zero]

private theorem setLIntegral_discrete_nat (κ : Kernel ℕ ℕ) (μ : Measure ℕ) (A B : Set ℕ) :
    ∫⁻ x in A, κ x B ∂μ =
      ∑' x : ℕ, ∑' y : ℕ, A.indicator (fun x ↦ B.indicator (fun y ↦ μ {x} * κ x {y}) y) x := by
  have h1 : ∫⁻ x in A, κ x B ∂μ = ∑' x : ℕ, A.indicator (fun x ↦ κ x B) x * μ {x} := by
    rw [← MeasureTheory.lintegral_indicator (MeasurableSet.of_discrete (s := A)),
      MeasureTheory.lintegral_countable']
  rw [h1]
  refine tsum_congr fun x ↦ ?_
  have hB : κ x B = ∑' y : ℕ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * κ x {y} := by
    rw [← MeasureTheory.setLIntegral_one (μ := κ x) B,
      ← MeasureTheory.lintegral_indicator (MeasurableSet.of_discrete (s := B)),
      MeasureTheory.lintegral_countable']
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, hB, mul_comm _ (μ {x}), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    by_cases hy : y ∈ B <;> simp [hx, hy]
  · simp [Set.indicator_of_notMem hx]

/-- The reflecting random walk kernel is `geometricMeasure (walkGeoParam p q)`-reversible for
`0 < p < q` and `r ≥ 0`. -/
theorem isReversible_randFunKernel_rwF {p q r : ℝ} (hp : 0 < p) (hpq : p < q) :
    (randFunKernel rwF measurable_rwF (walkNu p q r)).IsReversible
      (geometricMeasure (walkGeoParam p q)) := by
  intro A B _ _
  rw [setLIntegral_discrete_nat, setLIntegral_discrete_nat, tsum_comm]
  refine tsum_congr fun y ↦ tsum_congr fun x ↦ ?_
  by_cases hy : y ∈ B <;> by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    exact rw_detailed_balance_singleton hp hpq x y
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

/-- The involutive augmentation `augmentationMap rwF` preserves the product measure
`(geometricMeasure (walkGeoParam p q)).prod (walkNu p q r)`. -/
theorem map_augmentationMap_rwF {p q r : ℝ} (hp : 0 < p) (hpq : p < q) :
    ((geometricMeasure (walkGeoParam p q)).prod (walkNu p q r)).map (augmentationMap rwF) =
      (geometricMeasure (walkGeoParam p q)).prod (walkNu p q r) :=
  prop_twobasic measurable_rwF accessibleSet_rwF_symmetric
    accessibleSet_diff_uniqueAccessibleSet_rwF (isReversible_randFunKernel_rwF hp hpq)

/-- If `X ~ geometricMeasure (walkGeoParam p q)` and `U ~ walkNu p q r` are independent, then
`(rwF (X, U), rwG (X, U))` is identically distributed to `(X, U)`. -/
theorem rw_pair_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : ℝ} (hp : 0 < p) (hpq : p < q) {X : Ω → ℕ}
    {U : Ω → WalkStep} (hX : HasLaw X (geometricMeasure (walkGeoParam p q)) P)
    (hU : HasLaw U (walkNu p q r) P) (hIndep : X ⟂ᵢ[P] U) :
    IdentDistrib (fun ω ↦ (rwF (X ω, U ω), rwG (X ω, U ω))) (fun ω ↦ (X ω, U ω)) P P := by
  have hXU := hIndep.hasLaw_prod hX hU
  have hH : Measurable (augmentationMap rwF) :=
    measurable_rwF.prodMk (measurable_augmentationFun_of_standardBorel measurable_rwF
      accessibleSet_rwF_symmetric accessibleSet_diff_uniqueAccessibleSet_rwF)
  have hmp : MeasurePreserving (augmentationMap rwF)
      ((geometricMeasure (walkGeoParam p q)).prod (walkNu p q r))
      ((geometricMeasure (walkGeoParam p q)).prod (walkNu p q r)) :=
    ⟨hH, map_augmentationMap_rwF hp hpq⟩
  have hlaw := hmp.fun_comp_hasLaw hXU
  have heq : (fun ω ↦ (rwF (X ω, U ω), rwG (X ω, U ω))) =
      fun ω ↦ augmentationMap rwF (X ω, U ω) :=
    funext fun ω ↦ by rw [augmentationMap_apply, augmentationFun_rwF]
  rw [heq]
  exact hlaw.identDistrib hXU

/-- Under the stationary geometric law for `X` and `U ~ walkNu p q r` independent,
`Y = rwF (X, U)` has the same geometric law as `X`. -/
theorem rwF_hasLaw_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : ℝ} (hp : 0 < p) (hpq : p < q) {X : Ω → ℕ}
    {U : Ω → WalkStep} (hX : HasLaw X (geometricMeasure (walkGeoParam p q)) P)
    (hU : HasLaw U (walkNu p q r) P) (hIndep : X ⟂ᵢ[P] U) :
    HasLaw (fun ω ↦ rwF (X ω, U ω)) (geometricMeasure (walkGeoParam p q)) P :=
  ((rw_pair_identDistrib hp hpq hX hU hIndep).symm.comp measurable_fst).hasLaw hX

/-- Under the stationary geometric law for `X` and `U ~ walkNu p q r` independent,
`V = rwG (X, U)` has the same law as `U`. -/
theorem rwG_hasLaw_walkNu {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : ℝ} (hp : 0 < p) (hpq : p < q) {X : Ω → ℕ}
    {U : Ω → WalkStep} (hX : HasLaw X (geometricMeasure (walkGeoParam p q)) P)
    (hU : HasLaw U (walkNu p q r) P) (hIndep : X ⟂ᵢ[P] U) :
    HasLaw (fun ω ↦ rwG (X ω, U ω)) (walkNu p q r) P :=
  ((rw_pair_identDistrib hp hpq hX hU hIndep).symm.comp measurable_snd).hasLaw hU

/-- Under the stationary geometric law for `X` and `U ~ walkNu p q r` independent,
`Y = rwF (X, U)` and `V = rwG (X, U)` are independent. -/
theorem rwF_indepFun_rwG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q r : ℝ} (hp : 0 < p) (hpq : p < q) {X : Ω → ℕ}
    {U : Ω → WalkStep} (hX : HasLaw X (geometricMeasure (walkGeoParam p q)) P)
    (hU : HasLaw U (walkNu p q r) P) (hIndep : X ⟂ᵢ[P] U) :
    (fun ω ↦ rwF (X ω, U ω)) ⟂ᵢ[P] (fun ω ↦ rwG (X ω, U ω)) := by
  have hid := rw_pair_identDistrib hp hpq hX hU hIndep
  have hY := rwF_hasLaw_geometric hp hpq hX hU hIndep
  have hV := rwG_hasLaw_walkNu hp hpq hX hU hIndep
  exact (indepFun_iff_hasLaw_prodMk_prod hY hV).2 (hid.symm.hasLaw (hIndep.hasLaw_prod hX hU))

end ReflectingWalkKernel

/-! ### Independence characterization and counterexample for `r = 0` -/

section Characterization

private theorem measureReal_walkStep_sum_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → WalkStep} (hZ : Measurable Z) :
    P.real {ω | (Z ω : ℤ) = 1} + P.real {ω | (Z ω : ℤ) = 0} + P.real {ω | (Z ω : ℤ) = -1} = 1 := by
  have hm₀ : MeasurableSet {ω | (Z ω : ℤ) = 0} :=
    hZ (MeasurableSet.of_discrete (s := {u : WalkStep | (u : ℤ) = 0}))
  have hmₙ : MeasurableSet {ω | (Z ω : ℤ) = -1} :=
    hZ (MeasurableSet.of_discrete (s := {u : WalkStep | (u : ℤ) = -1}))
  have hd10 : Disjoint {ω | (Z ω : ℤ) = 1} {ω | (Z ω : ℤ) = 0} :=
    Set.disjoint_left.2 fun ω h1 h0 ↦ by simp only [Set.mem_ofPred_eq] at h1 h0; omega
  have hd1n : Disjoint {ω | (Z ω : ℤ) = 1} {ω | (Z ω : ℤ) = -1} :=
    Set.disjoint_left.2 fun ω h1 hn ↦ by simp only [Set.mem_ofPred_eq] at h1 hn; omega
  have hd0n : Disjoint {ω | (Z ω : ℤ) = 0} {ω | (Z ω : ℤ) = -1} :=
    Set.disjoint_left.2 fun ω h0 hn ↦ by simp only [Set.mem_ofPred_eq] at h0 hn; omega
  have hu : {ω | (Z ω : ℤ) = 1} ∪ {ω | (Z ω : ℤ) = 0} ∪ {ω | (Z ω : ℤ) = -1} = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases walkStep_eq_cases (Z ω) with h | h | h <;> simp [h]
  rw [← measureReal_union hd10 hm₀, ← measureReal_union (Disjoint.union_left hd1n hd0n) hmₙ, hu]
  simp [measureReal_def]

private theorem hasSum_measureReal_iUnion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : ℕ → Set Ω} {S : Set Ω}
    (hm : ∀ k, MeasurableSet (A k)) (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hu : (⋃ k, A k) = S) : HasSum (fun k : ℕ ↦ P.real (A k)) (P.real S) := by
  have hsum_enn : HasSum (fun k : ℕ ↦ P (A k)) (P S) := by
    rw [← hu, measure_iUnion hd hm]; exact CompleteLattice.summable.hasSum
  have hcoe : HasSum (fun k : ℕ ↦ ((P (A k)).toNNReal : ℝ≥0∞)) ((P S).toNNReal : ℝ≥0∞) := by
    simpa only [ENNReal.coe_toNNReal (measure_ne_top P _)] using hsum_enn
  exact NNReal.hasSum_coe.2 (ENNReal.hasSum_coe.1 hcoe)

private theorem hasSum_measureReal_nat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) :
    HasSum (fun k : ℕ ↦ P.real {ω | Z ω = k}) 1 := by
  simpa [measureReal_def] using hasSum_measureReal_iUnion P (A := fun k ↦ {ω | Z ω = k})
    (S := Set.univ) (fun k ↦ hZ (measurableSet_singleton k))
    (fun i j hij ↦ Set.disjoint_left.2 fun ω hi hj ↦ hij (hi.symm.trans hj)) (by ext ω; simp)

private theorem hasSum_measureReal_nat_succ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) :
    HasSum (fun k : ℕ ↦ P.real {ω | Z ω = k + 1}) (1 - P.real {ω | Z ω = 0}) := by
  simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).2 (hasSum_measureReal_nat P hZ)

private theorem hasSum_measureReal_even {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) :
    HasSum (fun k : ℕ ↦ P.real {ω | Z ω = 2 * k}) (P.real {ω | Even (Z ω)}) :=
  hasSum_measureReal_iUnion P (fun k ↦ hZ (measurableSet_singleton (2 * k)))
    (fun i j hij ↦ Set.disjoint_left.2 fun ω (hi : Z ω = 2 * i) (hj : Z ω = 2 * j) ↦
      hij (by omega))
    (by ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, even_iff_exists_two_mul])

private theorem hasSum_measureReal_odd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) :
    HasSum (fun k : ℕ ↦ P.real {ω | Z ω = 2 * k + 1}) (P.real {ω | Odd (Z ω)}) :=
  hasSum_measureReal_iUnion P (fun k ↦ hZ (measurableSet_singleton (2 * k + 1)))
    (fun i j hij ↦ Set.disjoint_left.2 fun ω (hi : Z ω = 2 * i + 1) (hj : Z ω = 2 * j + 1) ↦
      hij (by omega))
    (by ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Odd])

private theorem measureReal_even_add_odd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) :
    P.real {ω | Even (Z ω)} + P.real {ω | Odd (Z ω)} = 1 := by
  have hm_odd : MeasurableSet {ω | Odd (Z ω)} :=
    hZ (MeasurableSet.of_discrete (s := {n : ℕ | Odd n}))
  have hdisj : Disjoint {ω | Even (Z ω)} {ω | Odd (Z ω)} :=
    Set.disjoint_left.2 fun ω he ho ↦ (Nat.not_odd_iff_even.2 he) ho
  have hu : {ω | Even (Z ω)} ∪ {ω | Odd (Z ω)} = Set.univ := by
    ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Nat.even_or_odd (Z ω)
  rw [← measureReal_union hdisj hm_odd, hu]; simp [measureReal_def]

private theorem rw_indep_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {U : Ω → WalkStep} (hIndep : X ⟂ᵢ[P] U)
    (hIndepYV : (fun ω ↦ rwF (X ω, U ω)) ⟂ᵢ[P] (fun ω ↦ rwG (X ω, U ω)))
    {a b : ℕ} {c d : ℤ}
    (heq : {ω | X ω = a ∧ (U ω : ℤ) = c} =
      {ω | rwF (X ω, U ω) = b ∧ (rwG (X ω, U ω) : ℤ) = d}) :
    P.real {ω | X ω = a} * P.real {ω | (U ω : ℤ) = c} =
      P.real {ω | rwF (X ω, U ω) = b} * P.real {ω | (rwG (X ω, U ω) : ℤ) = d} := by
  have h1 := hIndep.measure_inter_preimage_eq_mul {a} {u : WalkStep | (u : ℤ) = c}
    (measurableSet_singleton a) MeasurableSet.of_discrete
  have h2 := hIndepYV.measure_inter_preimage_eq_mul {b} {u : WalkStep | (u : ℤ) = d}
    (measurableSet_singleton b) MeasurableSet.of_discrete
  simp only [measureReal_def, ← ENNReal.toReal_mul]
  have hpre : X ⁻¹' {a} ∩ U ⁻¹' {u : WalkStep | (u : ℤ) = c} =
      (fun ω ↦ rwF (X ω, U ω)) ⁻¹' {b} ∩
        (fun ω ↦ rwG (X ω, U ω)) ⁻¹' {u : WalkStep | (u : ℤ) = d} := heq
  exact congrArg ENNReal.toReal (h1.symm.trans (hpre ▸ h2))

private theorem hasLaw_geometric_of_real_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Z : Ω → ℕ} (hZ : Measurable Z) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p < q) (hval : ∀ k : ℕ, P.real {ω | Z ω = k} = (1 - p / q) * (p / q) ^ k) :
    HasLaw Z (geometricMeasure (walkGeoParam p q)) P := by
  refine ⟨hZ.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply hZ (measurableSet_singleton k),
    geometricMeasure_walkGeoParam_singleton hp hpq k]
  have hpre : Z ⁻¹' {k} = {ω | Z ω = k} := rfl
  rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hval k]

private theorem hasLaw_walkNu_of_real_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Z : Ω → WalkStep} (hZ : Measurable Z) {p q r : ℝ}
    (h1 : P.real {ω | (Z ω : ℤ) = 1} = p) (hn1 : P.real {ω | (Z ω : ℤ) = -1} = q)
    (h0 : P.real {ω | (Z ω : ℤ) = 0} = r) :
    HasLaw Z (walkNu p q r) P := by
  refine ⟨hZ.aemeasurable, Measure.ext_of_singleton fun u ↦ ?_⟩
  rw [Measure.map_apply hZ (measurableSet_singleton u)]
  have hpre : Z ⁻¹' {u} = {ω | Z ω = u} := rfl
  rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  rcases walkStep_eq_cases u with rfl | rfl | rfl
  · rw [walkNu_singleton_one, show {ω | Z ω = walkOne} = {ω | (Z ω : ℤ) = 1} from by
      ext ω; simp [Subtype.ext_iff], h1]
  · rw [walkNu_singleton_zero, show {ω | Z ω = walkZero} = {ω | (Z ω : ℤ) = 0} from by
      ext ω; simp [Subtype.ext_iff], h0]
  · rw [walkNu_singleton_negOne, show {ω | Z ω = walkNegOne} = {ω | (Z ω : ℤ) = -1} from by
      ext ω; simp [Subtype.ext_iff], hn1]

private theorem cond_real_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S T U : Set Ω} (hS : MeasurableSet S) (hU : S ∩ T = U) :
    (P[|S]).real T = P.real U / P.real S := by
  rw [measureReal_def, cond_apply hS, hU, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

private theorem rw_dai_alg {x0 x1 y0 y1 p q p' q' : ℝ}
    (h1 : x1 * q = y0 * p') (h2 : x0 * p = y1 * q')
    (hpq : p + q = 1) (hpq' : p' + q' = 1) (hx : x0 + x1 = 1) (hy : y0 + y1 = 1) :
    x1 + q = y0 + p' := by
  calc x1 + q = x1 + (x0 + x1) * q := by rw [hx, one_mul]
    _ = x1 + x0 * q + y0 * p' := by rw [add_mul, h1]; ring
    _ = x1 + x0 * (1 - p) + y0 * p' := by rw [show q = 1 - p by linarith]
    _ = 1 - x0 * p + y0 * p' := by linarith
    _ = 1 - y1 * q' + y0 * p' := by rw [h2]
    _ = 1 - y1 * (1 - p') + y0 * p' := by rw [show q' = 1 - p' by linarith]
    _ = 1 - y1 + (y1 + y0) * p' := by ring
    _ = y0 + p' := by rw [add_comm y1 y0, hy, one_mul]; linarith

private theorem rw_dai_solve {x1 y0 q p' : ℝ}
    (h_mul : x1 * q = y0 * p') (h_add : x1 + q = y0 + p') (hlt : p' < q) :
    x1 = p' ∧ y0 = q := by
  have hfac : (x1 - p') * (q - p') = 0 := by
    have hy0 : y0 = x1 + q - p' := by linarith
    rw [hy0] at h_mul
    linarith
  rcases mul_eq_zero.1 hfac with h0 | hqp'
  · exact ⟨by linarith, by linarith⟩
  · exact absurd (by linarith : p' = q) hlt.ne

private theorem rw_char_r_pos_part {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℕ} {U : Ω → WalkStep} (hX : Measurable X)
    (hU : Measurable U) (hIndep : X ⟂ᵢ[P] U)
    {p r q p' q' : ℝ} (hp_pos : 0 < p) (hq_pos : 0 < q) (hr_pos : 0 < r)
    (hp_val : P.real {ω | (U ω : ℤ) = 1} = p) (hr_val : P.real {ω | (U ω : ℤ) = 0} = r)
    (hq_val : P.real {ω | (U ω : ℤ) = -1} = q)
    (hpq_sum : p + q = p' + q') (hX0_pos : 0 < P.real {ω | X ω = 0}) (hp'_lt_q : p' < q)
    (h_eq4 : P.real {ω | X ω = 0} * q = P.real {ω | rwF (X ω, U ω) = 0} * q')
    (h_eq1 : ∀ k, P.real {ω | X ω = k} * r = P.real {ω | rwF (X ω, U ω) = k} * r)
    (h_eq2 : ∀ k, P.real {ω | X ω = k + 1} * q = P.real {ω | rwF (X ω, U ω) = k} * p') :
    p < q ∧
      HasLaw X (geometricMeasure (walkGeoParam p q)) P ∧
      IdentDistrib (fun ω ↦ (X ω, U ω))
        (fun ω ↦ (rwF (X ω, U ω), rwG (X ω, U ω))) P P := by
  have hXY : ∀ k : ℕ, P.real {ω | X ω = k} = P.real {ω | rwF (X ω, U ω) = k} :=
    fun k ↦ mul_right_cancel₀ hr_pos.ne' (h_eq1 k)
  have hq_eq : q = q' := by
    have h0 := h_eq4
    rw [← hXY 0] at h0
    exact mul_left_cancel₀ hX0_pos.ne' h0
  have hp_eq : p = p' := by linarith
  have hp_lt_q : p < q := hp_eq ▸ hp'_lt_q
  have hrec : ∀ k : ℕ, P.real {ω | X ω = k + 1} = (p / q) * P.real {ω | X ω = k} := by
    intro k
    have hk := h_eq2 k
    rw [← hXY k, ← hp_eq] at hk
    field_simp [hq_pos.ne']
    linarith
  have hpow : ∀ k : ℕ, P.real {ω | X ω = k} = (p / q) ^ k * P.real {ω | X ω = 0} := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hrec k, ih, pow_succ']; ring
  have hgeo : HasSum (fun k : ℕ ↦ (p / q) ^ k) (1 - p / q)⁻¹ :=
    hasSum_geometric_of_lt_one (div_nonneg hp_pos.le hq_pos.le) ((div_lt_one hq_pos).2 hp_lt_q)
  have hsum1 := hasSum_measureReal_nat P hX
  rw [show (fun k : ℕ ↦ P.real {ω | X ω = k}) = fun k ↦ (p / q) ^ k * P.real {ω | X ω = 0}
    from funext hpow] at hsum1
  have hprod1 : (1 - p / q)⁻¹ * P.real {ω | X ω = 0} = 1 :=
    (hgeo.mul_right (P.real {ω | X ω = 0})).unique hsum1
  have h1pq_pos : 0 < 1 - p / q := sub_pos.2 ((div_lt_one hq_pos).2 hp_lt_q)
  have hX0_val : P.real {ω | X ω = 0} = 1 - p / q := by
    have := congrArg (fun x ↦ (1 - p / q) * x) hprod1
    simpa [← mul_assoc, mul_inv_cancel₀ h1pq_pos.ne'] using this
  have hX_law := hasLaw_geometric_of_real_eq P hX hp_pos.le hp_lt_q fun k ↦ by
    rw [hpow k, hX0_val, mul_comm]
  have hU_law := hasLaw_walkNu_of_real_eq P hU hp_val hq_val hr_val
  exact ⟨hp_lt_q, hX_law, (rw_pair_identDistrib hp_pos hp_lt_q hX_law hU_law hIndep).symm⟩

private theorem rw_char_r_zero_part {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℕ} {U : Ω → WalkStep} (hX : Measurable X)
    (hU : Measurable U) (hIndep : X ⟂ᵢ[P] U)
    {p q p' q' : ℝ} (hp_pos : 0 < p) (hq_pos : 0 < q) (hp'_pos : 0 < p')
    (hp'_lt_q : p' < q) (hp_lt_q' : p < q')
    (hp_val : P.real {ω | (U ω : ℤ) = 1} = p) (hr_val : P.real {ω | (U ω : ℤ) = 0} = 0)
    (hq_val : P.real {ω | (U ω : ℤ) = -1} = q)
    (hpq_sum1 : p + q = 1) (hpq'_sum1 : p' + q' = 1)
    (hX0_pos : 0 < P.real {ω | X ω = 0})
    (h_eq4 : P.real {ω | X ω = 0} * q = P.real {ω | rwF (X ω, U ω) = 0} * q')
    (h_eq2 : ∀ k, P.real {ω | X ω = k + 1} * q = P.real {ω | rwF (X ω, U ω) = k} * p')
    (h_eq3 : ∀ k, P.real {ω | X ω = k} * p = P.real {ω | rwF (X ω, U ω) = k + 1} * q') :
    let Y := fun ω ↦ rwF (X ω, U ω)
    let ρ := Real.sqrt (p * p' / (q * q'))
    (0 < ρ ∧ ρ < 1) ∧
      (0 < P.real {ω | Even (X ω)} ∧ 0 < P.real {ω | Odd (X ω)}) ∧
      (∀ k : ℕ,
        P.real {ω | X ω = 2 * k} / P.real {ω | Even (X ω)} = (1 - ρ ^ 2) * ρ ^ (2 * k) ∧
        P.real {ω | X ω = 2 * k + 1} / P.real {ω | Odd (X ω)} = (1 - ρ ^ 2) * ρ ^ (2 * k)) ∧
      (∀ k : ℕ,
        (P[|{ω | Even (X ω)}]).real {ω | X ω = 2 * k} = (1 - ρ ^ 2) * ρ ^ (2 * k) ∧
        (P[|{ω | Odd (X ω)}]).real {ω | X ω = 2 * k + 1} = (1 - ρ ^ 2) * ρ ^ (2 * k)) ∧
      (HasLaw (fun ω ↦ X ω / 2) (geometricMeasure (walkGeoParam (p * p') (q * q')))
        P[|{ω | Even (X ω)}] ∧
       HasLaw (fun ω ↦ (X ω - 1) / 2) (geometricMeasure (walkGeoParam (p * p') (q * q')))
        P[|{ω | Odd (X ω)}]) ∧
      (P.real {ω | Odd (X ω)} = p' ∧ P.real {ω | Even (X ω)} = q') ∧
      (P.real {ω | Even (Y ω)} = q ∧ P.real {ω | Odd (Y ω)} = p) ∧
      (p' = p →
        q' = q ∧
          p < q ∧
          ρ = p / q ∧
          HasLaw X (geometricMeasure (walkGeoParam p q)) P ∧
          IdentDistrib (fun ω ↦ (X ω, U ω)) (fun ω ↦ (Y ω, rwG (X ω, U ω))) P P) := by
  dsimp only
  let Y : Ω → ℕ := fun ω ↦ rwF (X ω, U ω)
  have hY : Measurable Y := measurable_rwF.comp (hX.prodMk hU)
  set ρ := Real.sqrt (p * p' / (q * q'))
  have hq'_pos : 0 < q' := lt_trans hp_pos hp_lt_q'
  have hρ2_pos : 0 < p * p' / (q * q') := div_pos (mul_pos hp_pos hp'_pos) (mul_pos hq_pos hq'_pos)
  have hρ2_lt : p * p' / (q * q') < 1 := by
    rw [div_lt_one (mul_pos hq_pos hq'_pos)]
    nlinarith [hp_pos, hp'_pos, hp'_lt_q, hp_lt_q']
  have hρ_pos : 0 < ρ := Real.sqrt_pos.2 hρ2_pos
  have hρ_lt : ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hρ2_pos.le hρ2_lt
  have hρ_sq : ρ ^ 2 = p * p' / (q * q') := Real.sq_sqrt hρ2_pos.le
  have hrec_X : ∀ k : ℕ, P.real {ω | X ω = k + 2} = ρ ^ 2 * P.real {ω | X ω = k} := by
    intro k
    have hk2 := h_eq2 (k + 1)
    have hk3 := h_eq3 k
    have hmul : P.real {ω | X ω = k + 2} * (q * q') = P.real {ω | X ω = k} * (p * p') := by
      calc P.real {ω | X ω = k + 2} * (q * q')
          = (P.real {ω | X ω = k + 1 + 1} * q) * q' := by ring
        _ = (P.real {ω | Y ω = k + 1} * p') * q' := by rw [hk2]
        _ = (P.real {ω | Y ω = k + 1} * q') * p' := by ring
        _ = (P.real {ω | X ω = k} * p) * p' := by rw [hk3]
        _ = P.real {ω | X ω = k} * (p * p') := by ring
    rw [hρ_sq, div_mul_eq_mul_div, eq_div_iff (mul_pos hq_pos hq'_pos).ne']
    linarith
  have hX_even : ∀ k : ℕ, P.real {ω | X ω = 2 * k} = ρ ^ (2 * k) * P.real {ω | X ω = 0} := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by omega, hrec_X, ih, pow_add]; ring
  have hX_odd : ∀ k : ℕ, P.real {ω | X ω = 2 * k + 1} = ρ ^ (2 * k) * P.real {ω | X ω = 1} := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, hrec_X, ih,
        show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
  have hY0_pos : 0 < P.real {ω | Y ω = 0} := by
    have h0 : 0 < P.real {ω | X ω = 0} * q := mul_pos hX0_pos hq_pos
    rw [h_eq4] at h0
    exact pos_of_mul_pos_left h0 hq'_pos.le
  have hX1_pos : 0 < P.real {ω | X ω = 1} := by
    have h0 : 0 < P.real {ω | Y ω = 0} * p' := mul_pos hY0_pos hp'_pos
    rw [← h_eq2 0] at h0
    exact pos_of_mul_pos_left h0 hq_pos.le
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := sub_pos.2 (hρ_sq ▸ hρ2_lt)
  have hgeom_ρ2 : HasSum (fun k : ℕ ↦ ρ ^ (2 * k)) (1 - ρ ^ 2)⁻¹ := by
    have hs := hasSum_geometric_of_lt_one hρ2_pos.le hρ2_lt
    simpa [← hρ_sq, ← pow_mul, mul_comm 2 _] using hs
  have hEvenX_eq : P.real {ω | Even (X ω)} = (1 - ρ ^ 2)⁻¹ * P.real {ω | X ω = 0} := by
    have hs1 := hasSum_measureReal_even P hX
    simp_rw [hX_even] at hs1
    exact hs1.unique (hgeom_ρ2.mul_right (P.real {ω | X ω = 0}))
  have hOddX_eq : P.real {ω | Odd (X ω)} = (1 - ρ ^ 2)⁻¹ * P.real {ω | X ω = 1} := by
    have hs1 := hasSum_measureReal_odd P hX
    simp_rw [hX_odd] at hs1
    exact hs1.unique (hgeom_ρ2.mul_right (P.real {ω | X ω = 1}))
  have hEvenX_pos : 0 < P.real {ω | Even (X ω)} :=
    hEvenX_eq ▸ mul_pos (inv_pos.2 h1ρ2_pos) hX0_pos
  have hOddX_pos : 0 < P.real {ω | Odd (X ω)} :=
    hOddX_eq ▸ mul_pos (inv_pos.2 h1ρ2_pos) hX1_pos
  have hX0_from_even : P.real {ω | X ω = 0} = (1 - ρ ^ 2) * P.real {ω | Even (X ω)} := by
    rw [hEvenX_eq, ← mul_assoc, mul_inv_cancel₀ h1ρ2_pos.ne', one_mul]
  have hX1_from_odd : P.real {ω | X ω = 1} = (1 - ρ ^ 2) * P.real {ω | Odd (X ω)} := by
    rw [hOddX_eq, ← mul_assoc, mul_inv_cancel₀ h1ρ2_pos.ne', one_mul]
  have h_quot : ∀ k : ℕ,
      P.real {ω | X ω = 2 * k} / P.real {ω | Even (X ω)} = (1 - ρ ^ 2) * ρ ^ (2 * k) ∧
      P.real {ω | X ω = 2 * k + 1} / P.real {ω | Odd (X ω)} = (1 - ρ ^ 2) * ρ ^ (2 * k) := fun k ↦
    ⟨by rw [hX_even k, hX0_from_even]; field_simp [hEvenX_pos.ne'],
     by rw [hX_odd k, hX1_from_odd]; field_simp [hOddX_pos.ne']⟩
  have hm_even : MeasurableSet {ω | Even (X ω)} :=
    hX (MeasurableSet.of_discrete (s := {n : ℕ | Even n}))
  have hm_odd : MeasurableSet {ω | Odd (X ω)} :=
    hX (MeasurableSet.of_discrete (s := {n : ℕ | Odd n}))
  have h_cond : ∀ k : ℕ,
      (P[|{ω | Even (X ω)}]).real {ω | X ω = 2 * k} = (1 - ρ ^ 2) * ρ ^ (2 * k) ∧
      (P[|{ω | Odd (X ω)}]).real {ω | X ω = 2 * k + 1} = (1 - ρ ^ 2) * ρ ^ (2 * k) := by
    intro k
    have hie : {ω | Even (X ω)} ∩ {ω | X ω = 2 * k} = {ω | X ω = 2 * k} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun hk ↦ hk ▸ even_two_mul k
    have hio : {ω | Odd (X ω)} ∩ {ω | X ω = 2 * k + 1} = {ω | X ω = 2 * k + 1} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      exact fun hk ↦ hk ▸ odd_two_mul_add_one k
    exact ⟨by rw [cond_real_eq_div hm_even hie, (h_quot k).1],
      by rw [cond_real_eq_div hm_odd hio, (h_quot k).2]⟩
  have hpp_qq : p * p' < q * q' := by nlinarith [hp_pos, hp'_pos, hp'_lt_q, hp_lt_q']
  have h_cond_laws :
      HasLaw (fun ω ↦ X ω / 2) (geometricMeasure (walkGeoParam (p * p') (q * q')))
        P[|{ω | Even (X ω)}] ∧
      HasLaw (fun ω ↦ (X ω - 1) / 2) (geometricMeasure (walkGeoParam (p * p') (q * q')))
        P[|{ω | Odd (X ω)}] := by
    have hρ2_pow : ∀ k : ℕ, (1 - p * p' / (q * q')) * (p * p' / (q * q')) ^ k =
        (1 - ρ ^ 2) * ρ ^ (2 * k) := fun k ↦ by
      rw [← hρ_sq, pow_mul]
    refine ⟨hasLaw_geometric_of_real_eq P[|{ω | Even (X ω)}]
        ((Measurable.of_discrete (f := fun n : ℕ ↦ n / 2)).comp hX)
        (mul_pos hp_pos hp'_pos).le hpp_qq fun k ↦ ?_,
      hasLaw_geometric_of_real_eq P[|{ω | Odd (X ω)}]
        ((Measurable.of_discrete (f := fun n : ℕ ↦ (n - 1) / 2)).comp hX)
        (mul_pos hp_pos hp'_pos).le hpp_qq fun k ↦ ?_⟩
    · have hse : {ω | Even (X ω)} ∩ {ω | X ω / 2 = k} = {ω | X ω = 2 * k} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, even_iff_exists_two_mul]
        exact ⟨fun ⟨⟨m, hm⟩, hd⟩ ↦ by omega, fun h ↦ ⟨⟨k, by omega⟩, by omega⟩⟩
      dsimp only [Function.comp_apply]
      rw [cond_real_eq_div hm_even hse, (h_quot k).1, hρ2_pow k]
    · have hso : {ω | Odd (X ω)} ∩ {ω | (X ω - 1) / 2 = k} = {ω | X ω = 2 * k + 1} := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Odd]
        exact ⟨fun ⟨⟨m, hm⟩, hd⟩ ↦ by omega, fun h ↦ ⟨⟨k, by omega⟩, by omega⟩⟩
      dsimp only [Function.comp_apply]
      rw [cond_real_eq_div hm_odd hso, (h_quot k).2, hρ2_pow k]
  have h_xoddyeven : P.real {ω | Odd (X ω)} * q = P.real {ω | Even (Y ω)} * p' := by
    have hs1 := (hasSum_measureReal_odd P hX).mul_right q
    have hs2 := (hasSum_measureReal_even P hY).mul_right p'
    have hc : (fun k ↦ P.real {ω | X ω = 2 * k + 1} * q) =
        fun k ↦ P.real {ω | Y ω = 2 * k} * p' := funext fun k ↦ h_eq2 (2 * k)
    rw [hc] at hs1; exact hs1.unique hs2
  have h_xevenyodd : P.real {ω | Even (X ω)} * p = P.real {ω | Odd (Y ω)} * q' := by
    have hs1 := (hasSum_measureReal_even P hX).mul_right p
    have hs2 := (hasSum_measureReal_odd P hY).mul_right q'
    have hc : (fun k ↦ P.real {ω | X ω = 2 * k} * p) =
        fun k ↦ P.real {ω | Y ω = 2 * k + 1} * q' := funext fun k ↦ h_eq3 (2 * k)
    rw [hc] at hs1; exact hs1.unique hs2
  have hX_par := measureReal_even_add_odd P hX
  have hY_par := measureReal_even_add_odd P hY
  have h_dai := rw_dai_alg h_xoddyeven h_xevenyodd hpq_sum1 hpq'_sum1 hX_par hY_par
  obtain ⟨hOddX_p', hEvenY_q⟩ := rw_dai_solve h_xoddyeven h_dai hp'_lt_q
  have hEvenX_q' : P.real {ω | Even (X ω)} = q' := by linarith
  have hOddY_p : P.real {ω | Odd (Y ω)} = p := by linarith
  refine ⟨⟨hρ_pos, hρ_lt⟩, ⟨hEvenX_pos, hOddX_pos⟩, h_quot, h_cond, h_cond_laws,
    ⟨hOddX_p', hEvenX_q'⟩, ⟨hEvenY_q, hOddY_p⟩, ?_⟩
  intro hp'_eq
  have hq'_eq : q' = q := by linarith
  have hp_lt_q : p < q := hp'_eq ▸ hp'_lt_q
  have hρ_val : ρ = p / q := by
    have hsq : ρ ^ 2 = (p / q) ^ 2 := by rw [hρ_sq, hp'_eq, hq'_eq]; ring
    have hdiff : (ρ - p / q) * (ρ + p / q) = 0 := by linarith
    rcases mul_eq_zero.1 hdiff with h | h
    · linarith
    · exfalso; have := div_pos hp_pos hq_pos; linarith
  have hX_law : HasLaw X (geometricMeasure (walkGeoParam p q)) P := by
    refine hasLaw_geometric_of_real_eq P hX hp_pos.le hp_lt_q fun n ↦ ?_
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩ <;> subst hk
    · rw [hX_even k, hX0_from_even, hEvenX_q', hq'_eq, hρ_val]
      have hq1 : (1 + p / q) * q = 1 := by field_simp [hq_pos.ne']; linarith
      calc (p / q) ^ (2 * k) * ((1 - (p / q) ^ 2) * q)
          = (1 - p / q) * ((1 + p / q) * q) * (p / q) ^ (2 * k) := by ring
        _ = (1 - p / q) * (p / q) ^ (2 * k) := by rw [hq1, mul_one]
    · rw [hX_odd k, hX1_from_odd, hOddX_p', hp'_eq, hρ_val]
      have hp1 : (1 + p / q) * p = p / q := by field_simp [hq_pos.ne']; nlinarith
      calc (p / q) ^ (2 * k) * ((1 - (p / q) ^ 2) * p)
          = (1 - p / q) * ((1 + p / q) * p) * (p / q) ^ (2 * k) := by ring
        _ = (1 - p / q) * (p / q) ^ (2 * k + 1) := by rw [hp1, pow_succ]; ring
  have hU_law := hasLaw_walkNu_of_real_eq P hU hp_val hq_val hr_val
  exact ⟨hq'_eq, hp_lt_q, hρ_val, hX_law,
    (rw_pair_identDistrib hp_pos hp_lt_q hX_law hU_law hIndep).symm⟩

/-- Characterization of geometric and parity-geometric laws from independence of `Y = rwF (X, U)`
and `V = rwG (X, U)` for independent `X : Ω → ℕ` and `U : Ω → WalkStep`. -/
theorem prop_reflectingWalk_char
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℕ} {U : Ω → WalkStep} (hX : Measurable X) (hU : Measurable U)
    (hIndep : X ⟂ᵢ[P] U) (hX0 : P.real {ω | X ω = 0} < 1)
    (hpq_pos : 0 < P.real {ω | (U ω : ℤ) = 1} * P.real {ω | (U ω : ℤ) = -1})
    (hIndepYV : (fun ω ↦ rwF (X ω, U ω)) ⟂ᵢ[P] (fun ω ↦ rwG (X ω, U ω))) :
    let p := P.real {ω | (U ω : ℤ) = 1}
    let r := P.real {ω | (U ω : ℤ) = 0}
    let q := P.real {ω | (U ω : ℤ) = -1}
    let Y := fun ω ↦ rwF (X ω, U ω)
    let V := fun ω ↦ rwG (X ω, U ω)
    let p' := P.real {ω | (V ω : ℤ) = 1}
    let r' := P.real {ω | (V ω : ℤ) = 0}
    let q' := P.real {ω | (V ω : ℤ) = -1}
    let ρ := Real.sqrt (p * p' / (q * q'))
    (0 < P.real {ω | X ω = 0} ∧ 0 < p' ∧ p' < q ∧ 0 < p ∧ p < q' ∧ r' = r) ∧
      (0 < r →
        p < q ∧
          HasLaw X (geometricMeasure (walkGeoParam p q)) P ∧
          IdentDistrib (fun ω ↦ (X ω, U ω)) (fun ω ↦ (Y ω, V ω)) P P) ∧
      (r = 0 →
        (0 < ρ ∧ ρ < 1) ∧
          (0 < P.real {ω | Even (X ω)} ∧ 0 < P.real {ω | Odd (X ω)}) ∧
          (∀ k : ℕ,
            P.real {ω | X ω = 2 * k} / P.real {ω | Even (X ω)} = (1 - ρ ^ 2) * ρ ^ (2 * k) ∧
            P.real {ω | X ω = 2 * k + 1} / P.real {ω | Odd (X ω)} =
              (1 - ρ ^ 2) * ρ ^ (2 * k)) ∧
          (∀ k : ℕ,
            (P[|{ω | Even (X ω)}]).real {ω | X ω = 2 * k} = (1 - ρ ^ 2) * ρ ^ (2 * k) ∧
            (P[|{ω | Odd (X ω)}]).real {ω | X ω = 2 * k + 1} = (1 - ρ ^ 2) * ρ ^ (2 * k)) ∧
          (HasLaw (fun ω ↦ X ω / 2) (geometricMeasure (walkGeoParam (p * p') (q * q')))
            P[|{ω | Even (X ω)}] ∧
           HasLaw (fun ω ↦ (X ω - 1) / 2) (geometricMeasure (walkGeoParam (p * p') (q * q')))
            P[|{ω | Odd (X ω)}]) ∧
          (P.real {ω | Odd (X ω)} = p' ∧ P.real {ω | Even (X ω)} = q') ∧
          (P.real {ω | Even (Y ω)} = q ∧ P.real {ω | Odd (Y ω)} = p) ∧
          (p' = p →
            q' = q ∧
              p < q ∧
              ρ = p / q ∧
              HasLaw X (geometricMeasure (walkGeoParam p q)) P ∧
              IdentDistrib (fun ω ↦ (X ω, U ω)) (fun ω ↦ (Y ω, V ω)) P P)) := by
  dsimp only
  set p := P.real {ω | (U ω : ℤ) = 1}
  set r := P.real {ω | (U ω : ℤ) = 0}
  set q := P.real {ω | (U ω : ℤ) = -1}
  let Y : Ω → ℕ := fun ω ↦ rwF (X ω, U ω)
  let V : Ω → WalkStep := fun ω ↦ rwG (X ω, U ω)
  set p' := P.real {ω | (V ω : ℤ) = 1}
  set r' := P.real {ω | (V ω : ℤ) = 0}
  set q' := P.real {ω | (V ω : ℤ) = -1}
  have hY : Measurable Y := measurable_rwF.comp (hX.prodMk hU)
  have hV : Measurable V := measurable_rwG.comp (hX.prodMk hU)
  have hp_pos : 0 < p := by
    by_contra hp0
    have : p = 0 := le_antisymm (not_lt.1 hp0) measureReal_nonneg
    rw [this, zero_mul] at hpq_pos; exact lt_irrefl 0 hpq_pos
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := le_antisymm (not_lt.1 hq0) measureReal_nonneg
    rw [this, mul_zero] at hpq_pos; exact lt_irrefl 0 hpq_pos
  have hU_sum : p + r + q = 1 := measureReal_walkStep_sum_eq_one P hU
  have hV_sum : p' + r' + q' = 1 := measureReal_walkStep_sum_eq_one P hV
  have h_ev : ∀ {a b : ℕ} {c d : ℤ}, (∀ ω : Ω, (X ω = a ∧ (U ω : ℤ) = c) ↔
      (Y ω = b ∧ (V ω : ℤ) = d)) → P.real {ω | X ω = a} * P.real {ω | (U ω : ℤ) = c} =
        P.real {ω | Y ω = b} * P.real {ω | (V ω : ℤ) = d} := fun hiff ↦
    rw_indep_eq hIndep hIndepYV (Set.ext hiff)
  have h_eq4 : P.real {ω | X ω = 0} * q = P.real {ω | Y ω = 0} * q' := h_ev fun ω ↦ by
    simp only [Y, V, rwF_apply, coe_rwG_apply]; have hu := Set.mem_Icc.1 (U ω).2; omega
  have h_eq1 : ∀ k : ℕ, P.real {ω | X ω = k} * r = P.real {ω | Y ω = k} * r' := fun k ↦
    h_ev fun ω ↦ by
      simp only [Y, V, rwF_apply, coe_rwG_apply]; have hu := Set.mem_Icc.1 (U ω).2; omega
  have h_eq2 : ∀ k : ℕ, P.real {ω | X ω = k + 1} * q = P.real {ω | Y ω = k} * p' := fun k ↦
    h_ev fun ω ↦ by
      simp only [Y, V, rwF_apply, coe_rwG_apply]; have hu := Set.mem_Icc.1 (U ω).2; omega
  have h_eq3 : ∀ k : ℕ, P.real {ω | X ω = k} * p = P.real {ω | Y ω = k + 1} * q' := fun k ↦
    h_ev fun ω ↦ by
      simp only [Y, V, rwF_apply, coe_rwG_apply]; have hu := Set.mem_Icc.1 (U ω).2; omega
  have hr_eq : r' = r := by
    have hsX := (hasSum_measureReal_nat P hX).mul_right r
    have hsY := (hasSum_measureReal_nat P hY).mul_right r'
    simp_rw [h_eq1] at hsX
    simpa [one_mul] using (hsX.unique hsY).symm
  have hpq_sum_eq : p + q = p' + q' := by linarith
  have hp'_eq : p' = (1 - P.real {ω | X ω = 0}) * q := by
    have hsX := (hasSum_measureReal_nat_succ P hX).mul_right q
    have hsY := (hasSum_measureReal_nat P hY).mul_right p'
    simp_rw [h_eq2] at hsX
    simpa [one_mul] using hsY.unique hsX
  have hX0_pos : 0 < P.real {ω | X ω = 0} := by
    by_contra hle
    have hX0_zero : P.real {ω | X ω = 0} = 0 := le_antisymm (not_lt.1 hle) measureReal_nonneg
    have hp'_q : p' = q := by rw [hp'_eq, hX0_zero]; ring
    have hq'_p : q' = p := by linarith
    have hXY1 : ∀ k, P.real {ω | X ω = k + 1} = P.real {ω | Y ω = k} := fun k ↦
      mul_right_cancel₀ hq_pos.ne' (hp'_q ▸ h_eq2 k)
    have hXY2 : ∀ k, P.real {ω | X ω = k} = P.real {ω | Y ω = k + 1} := fun k ↦
      mul_right_cancel₀ hp_pos.ne' (hq'_p ▸ h_eq3 k)
    have hper : ∀ k, P.real {ω | X ω = k + 2} = P.real {ω | X ω = k} := fun k ↦
      (hXY1 (k + 1)).trans (hXY2 k).symm
    have heven : ∀ k, P.real {ω | X ω = 2 * k} = 0 := by
      intro k; induction k with
      | zero => exact hX0_zero
      | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by omega, hper, ih]
    have hodd : ∀ k, P.real {ω | X ω = 2 * k + 1} = P.real {ω | X ω = 1} := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, hper, ih]
    have hconst_zero : P.real {ω | X ω = 1} = 0 := by
      have ht := (hasSum_measureReal_odd P hX).summable.tendsto_atTop_zero
      simp_rw [hodd] at ht
      exact tendsto_nhds_unique tendsto_const_nhds ht
    have hall : ∀ n, P.real {ω | X ω = n} = 0 := fun n ↦ by
      rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩ <;> rw [hk]
      · exact heven k
      · exact hodd k ▸ hconst_zero
    have hsX := hasSum_measureReal_nat P hX
    simp_rw [hall] at hsX
    exact one_ne_zero (hsX.unique hasSum_zero)
  have hp'_pos : 0 < p' := hp'_eq ▸ mul_pos (sub_pos.2 hX0) hq_pos
  have hp'_lt_q : p' < q := by rw [hp'_eq]; nlinarith [hX0_pos, hq_pos]
  have hp_lt_q' : p < q' := by linarith
  refine ⟨⟨hX0_pos, hp'_pos, hp'_lt_q, hp_pos, hp_lt_q', hr_eq⟩, ?_, ?_⟩
  · intro hr_pos
    have h_eq1' : ∀ k, P.real {ω | X ω = k} * r = P.real {ω | Y ω = k} * r := fun k ↦ by
      have hk := h_eq1 k; rwa [hr_eq] at hk
    exact rw_char_r_pos_part P hX hU hIndep hp_pos hq_pos hr_pos rfl rfl rfl hpq_sum_eq
      hX0_pos hp'_lt_q h_eq4 h_eq1' h_eq2
  · intro hr0
    exact rw_char_r_zero_part P hX hU hIndep hp_pos hq_pos hp'_pos hp'_lt_q hp_lt_q' rfl hr0 rfl
      (by linarith) (by linarith) hX0_pos h_eq4 h_eq2 h_eq3

private lemma hasSum_of_even_odd {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n) {a b : ℝ}
    (h_even : HasSum (fun k : ℕ ↦ f (2 * k)) a) (h_odd : HasSum (fun k : ℕ ↦ f (2 * k + 1)) b)
    (hab : a + b = 1) : HasSum f 1 := by
  have hsum : Summable f := by
    refine summable_of_sum_range_le (c := 1) hf_nonneg fun N ↦ ?_
    have hle : ∑ i ∈ Finset.range N, f i ≤ ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
      calc ∑ i ∈ Finset.range N, f i
          ≤ ∑ i ∈ Finset.range (2 * N), f i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ ↦ hf_nonneg _)
        _ = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ← ih, mul_add, mul_one, Finset.sum_range_succ,
                Finset.sum_range_succ]; ring
    have hs := (h_even.add h_odd).summable.sum_le_tsum (Finset.range N)
      (fun k _ ↦ add_nonneg (hf_nonneg _) (hf_nonneg _))
    rw [(h_even.add h_odd).tsum_eq, hab] at hs
    exact hle.trans hs
  refine hsum.hasSum_iff.2 ?_
  have hs := (h_even.add h_odd).tsum_eq
  rw [h_even.summable.tsum_add h_odd.summable,
    tsum_even_add_odd h_even.summable h_odd.summable] at hs
  linarith

private lemma hasSum_two_fifths : HasSum (fun k : ℕ ↦ (2 / 5 : ℝ) ^ k) (5 / 3) := by
  convert hasSum_geometric_of_lt_one (r := (2 / 5 : ℝ)) (by norm_num) (by norm_num) using 1
  norm_num

private noncomputable def rwCeXWeight (n : ℕ) : ℝ :=
  if Even n then (1 / 2 : ℝ) * (2 / 5 : ℝ) ^ (n / 2) else (1 / 10 : ℝ) * (2 / 5 : ℝ) ^ (n / 2)

private lemma rwCeXWeight_nonneg (n : ℕ) : 0 ≤ rwCeXWeight n := by
  dsimp [rwCeXWeight]; split_ifs <;> positivity

private lemma hasSum_rwCeXWeight : HasSum rwCeXWeight 1 := by
  have h_even : HasSum (fun k : ℕ ↦ rwCeXWeight (2 * k)) (5 / 6) := by
    convert hasSum_two_fifths.mul_left (1 / 2 : ℝ) using 1
    · ext k; simp [rwCeXWeight]
    · norm_num
  have h_odd : HasSum (fun k : ℕ ↦ rwCeXWeight (2 * k + 1)) (1 / 6) := by
    convert hasSum_two_fifths.mul_left (1 / 10 : ℝ) using 1
    · ext k
      simp [rwCeXWeight, Nat.not_even_iff_odd.2 (odd_two_mul_add_one k),
        show (2 * k + 1) / 2 = k by omega]
    · norm_num
  exact hasSum_of_even_odd rwCeXWeight_nonneg h_even h_odd (by norm_num)

private noncomputable def rwCeXMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (rwCeXWeight n) • Measure.dirac n

private lemma rwCeXMeasure_singleton (n : ℕ) :
    rwCeXMeasure {n} = ENNReal.ofReal (rwCeXWeight n) := by
  rw [rwCeXMeasure, Measure.sum_smul_dirac_singleton]

private noncomputable def rwCeYWeight (n : ℕ) : ℝ :=
  if n = 0 then 1 / 5
  else if Even n then (2 / 25 : ℝ) * (2 / 5 : ℝ) ^ ((n - 2) / 2)
  else (2 / 5 : ℝ) * (2 / 5 : ℝ) ^ (n / 2)

private lemma rwCeYWeight_nonneg (n : ℕ) : 0 ≤ rwCeYWeight n := by
  dsimp [rwCeYWeight]; split_ifs <;> positivity

private lemma hasSum_rwCeYWeight : HasSum rwCeYWeight 1 := by
  have h_odd : HasSum (fun k : ℕ ↦ rwCeYWeight (2 * k + 1)) (2 / 3) := by
    convert hasSum_two_fifths.mul_left (2 / 5 : ℝ) using 1
    · ext k
      simp [rwCeYWeight, Nat.not_even_iff_odd.2 (odd_two_mul_add_one k),
        show (2 * k + 1) / 2 = k by omega]
    · norm_num
  have h_even_pos : HasSum (fun k : ℕ ↦ rwCeYWeight (2 * k + 2)) (2 / 15) := by
    convert hasSum_two_fifths.mul_left (2 / 25 : ℝ) using 1
    · ext k; simp [rwCeYWeight, show Even (2 * k + 2) from ⟨k + 1, by omega⟩]
    · norm_num
  have h_even : HasSum (fun k : ℕ ↦ rwCeYWeight (2 * k)) (1 / 3) := by
    have h1 : (fun k : ℕ ↦ rwCeYWeight (2 * (k + 1))) = fun k ↦ rwCeYWeight (2 * k + 2) :=
      funext fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    have h2 : (1 / 3 : ℝ) - ∑ i ∈ Finset.range 1, rwCeYWeight (2 * i) = 2 / 15 := by
      simp [rwCeYWeight]; norm_num
    exact (hasSum_nat_add_iff' 1).1 (h1 ▸ h2.symm ▸ h_even_pos)
  exact hasSum_of_even_odd rwCeYWeight_nonneg h_even h_odd (by norm_num)

private noncomputable def rwCeYMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (rwCeYWeight n) • Measure.dirac n

private lemma rwCeYMeasure_singleton (n : ℕ) :
    rwCeYMeasure {n} = ENNReal.ofReal (rwCeYWeight n) := by
  rw [rwCeYMeasure, Measure.sum_smul_dirac_singleton]

private lemma rwCe_weight_one (y : ℕ) :
    rwCeXWeight (y + 1) * (1 / 3 : ℝ) = rwCeYWeight y * (1 / 6 : ℝ) := by
  rcases y with _ | y
  · simp [rwCeXWeight, rwCeYWeight]; norm_num
  · rcases Nat.even_or_odd' (y + 1) with ⟨k, hk | hk⟩
    · have hev : Even (y + 1) := ⟨k, by omega⟩
      have hne : ¬ Even (y + 2) := Nat.not_even_iff_odd.2 ⟨k, by omega⟩
      simp only [rwCeXWeight, rwCeYWeight, hne, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, hev]
      have hk1 : 1 ≤ k := by omega
      rw [show (y + 2) / 2 = (y + 1 - 2) / 2 + 1 by omega, pow_succ]; ring
    · have hne : ¬ Even (y + 1) := Nat.not_even_iff_odd.2 ⟨k, hk⟩
      have hev : Even (y + 2) := ⟨k + 1, by omega⟩
      simp only [rwCeXWeight, rwCeYWeight, hev, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, hne]
      rw [show (y + 2) / 2 = (y + 1) / 2 + 1 by omega, pow_succ]; ring

private lemma rwCe_weight_negOne (y : ℕ) :
    rwCeXWeight y * (2 / 3 : ℝ) = rwCeYWeight (y + 1) * (5 / 6 : ℝ) := by
  rcases Nat.even_or_odd' y with ⟨k, hk | hk⟩
  · have hev : Even y := ⟨k, by omega⟩
    have hne : ¬ Even (y + 1) := Nat.not_even_iff_odd.2 ⟨k, by omega⟩
    simp only [rwCeXWeight, rwCeYWeight, hev, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, hne]
    rw [show (y + 1) / 2 = y / 2 by omega]; ring
  · have hne : ¬ Even y := Nat.not_even_iff_odd.2 ⟨k, hk⟩
    have hev : Even (y + 1) := ⟨k + 1, by omega⟩
    simp only [rwCeXWeight, rwCeYWeight, hne, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, hev]
    rw [show (y + 1 - 2) / 2 = y / 2 by omega]; ring

/-- Counterexample showing that the unconditional conclusion `p < q` of the reflecting walk
independence characterization fails when `r = 0` and `p' ≠ p`: with `p = 2 / 3`, `q = 1 / 3`,
`r = 0`, `p' = 1 / 6`, and `q' = 5 / 6`, `(rwF (X, U), rwG (X, U))` has independent components
while `q < p` (hence `¬ p < q`). -/
theorem prop_reflectingWalk_char_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (X : Ω → ℕ) (U : Ω → WalkStep),
        Measurable X ∧ Measurable U ∧ X ⟂ᵢ[P] U ∧ P.real {ω | X ω = 0} < 1 ∧
        0 < P.real {ω | (U ω : ℤ) = 1} * P.real {ω | (U ω : ℤ) = -1} ∧
        (fun ω ↦ rwF (X ω, U ω)) ⟂ᵢ[P] (fun ω ↦ rwG (X ω, U ω)) ∧
        P.real {ω | (U ω : ℤ) = 0} = 0 ∧
        P.real {ω | (U ω : ℤ) = -1} < P.real {ω | (U ω : ℤ) = 1} := by
  let μ := rwCeXMeasure
  let ν := walkNu (2 / 3) (1 / 3) 0
  let μY := rwCeYMeasure
  let νV := walkNu (1 / 6) (5 / 6) 0
  have hμ : IsProbabilityMeasure μ :=
    hasSum_rwCeXWeight.isProbabilityMeasure_sum_dirac rwCeXWeight_nonneg
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_walkNu (by norm_num) (by norm_num) (le_refl 0) (by norm_num)
  have hμY : IsProbabilityMeasure μY :=
    hasSum_rwCeYWeight.isProbabilityMeasure_sum_dirac rwCeYWeight_nonneg
  have hνV : IsProbabilityMeasure νV :=
    isProbabilityMeasure_walkNu (by norm_num) (by norm_num) (le_refl 0) (by norm_num)
  let P : Measure (ℕ × WalkStep) := μ.prod ν
  have hP : IsProbabilityMeasure P := inferInstance
  let X : ℕ × WalkStep → ℕ := Prod.fst
  let U : ℕ × WalkStep → WalkStep := Prod.snd
  have hIndep : X ⟂ᵢ[P] U := indepFun_prod measurable_id measurable_id
  have hX_law : HasLaw X μ P := ⟨measurable_fst.aemeasurable, by simp [P, X, Measure.map_fst_prod]⟩
  have hU_law : HasLaw U ν P := ⟨measurable_snd.aemeasurable, by simp [P, U, Measure.map_snd_prod]⟩
  have hX0 : P.real {ω | X ω = 0} < 1 := by
    rw [hX_law.measureReal_eq (p := fun n : ℕ ↦ n = 0) (measurableSet_singleton 0),
      show {n : ℕ | n = 0} = {0} from rfl, measureReal_def, rwCeXMeasure_singleton,
      ENNReal.toReal_ofReal (rwCeXWeight_nonneg 0)]
    simp [rwCeXWeight]; norm_num
  have hp_val : P.real {ω | (U ω : ℤ) = 1} = 2 / 3 := by
    rw [hU_law.measureReal_eq (p := fun u : WalkStep ↦ (u : ℤ) = 1) MeasurableSet.of_discrete,
      show {u : WalkStep | (u : ℤ) = 1} = {walkOne} from by ext u; simp [Subtype.ext_iff],
      walkNu_real_singleton_one (by norm_num)]
  have hq_val : P.real {ω | (U ω : ℤ) = -1} = 1 / 3 := by
    rw [hU_law.measureReal_eq (p := fun u : WalkStep ↦ (u : ℤ) = -1) MeasurableSet.of_discrete,
      show {u : WalkStep | (u : ℤ) = -1} = {walkNegOne} from by ext u; simp [Subtype.ext_iff],
      walkNu_real_singleton_negOne _ (by norm_num)]
  have hr_val : P.real {ω | (U ω : ℤ) = 0} = 0 := by
    rw [hU_law.measureReal_eq (p := fun u : WalkStep ↦ (u : ℤ) = 0) MeasurableSet.of_discrete,
      show {u : WalkStep | (u : ℤ) = 0} = {walkZero} from by ext u; simp [Subtype.ext_iff],
      walkNu_real_singleton_zero _ _ (le_refl 0)]
  have hmap : P.map (fun ω ↦ (rwF (X ω, U ω), rwG (X ω, U ω))) = μY.prod νV := by
    let H : ℕ × WalkStep → ℕ × WalkStep := fun p ↦ (rwF p, rwG p)
    have hpre : ∀ q : ℕ × WalkStep, H ⁻¹' {q} = {H q} := fun q ↦ by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h ▸ (involutive_rwG p).symm, fun h ↦ h ▸ involutive_rwG q⟩
    refine Measure.ext_of_singleton fun ⟨y, v⟩ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre (y, v),
      ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod, rwCeYMeasure_singleton]
    rcases walkStep_eq_cases v with rfl | rfl | rfl
    · rw [walkNu_singleton_one, show rwF (y, walkOne) = y + 1 from by simp, rwG_of_walkOne,
        rwCeXMeasure_singleton, walkNu_singleton_negOne,
        ← ENNReal.ofReal_mul (rwCeXWeight_nonneg (y + 1)),
        ← ENNReal.ofReal_mul (rwCeYWeight_nonneg y), rwCe_weight_one y]
    · rw [walkNu_singleton_zero, ENNReal.ofReal_zero, mul_zero,
        show rwF (y, walkZero) = y from by simp, rwG_of_walkZero, walkNu_singleton_zero,
        ENNReal.ofReal_zero, mul_zero]
    · rw [walkNu_singleton_negOne]
      cases y with
      | zero =>
        rw [show rwF (0, walkNegOne) = 0 from by simp, rwG_zero_negOne, rwCeXMeasure_singleton,
          walkNu_singleton_negOne, ← ENNReal.ofReal_mul (rwCeXWeight_nonneg 0),
          ← ENNReal.ofReal_mul (rwCeYWeight_nonneg 0)]
        congr 1; simp [rwCeXWeight, rwCeYWeight]; norm_num
      | succ y =>
        rw [show rwF (y + 1, walkNegOne) = y from by simp, rwG_succ_negOne,
          rwCeXMeasure_singleton, walkNu_singleton_one, ← ENNReal.ofReal_mul (rwCeXWeight_nonneg y),
          ← ENNReal.ofReal_mul (rwCeYWeight_nonneg (y + 1)), rwCe_weight_negOne y]
  have hIndepYV : (fun ω ↦ rwF (X ω, U ω)) ⟂ᵢ[P] (fun ω ↦ rwG (X ω, U ω)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hmap,
      show P.map (fun ω ↦ rwF (X ω, U ω)) = μY from by
        rw [show (fun ω ↦ rwF (X ω, U ω)) = Prod.fst ∘ (fun ω ↦ (rwF (X ω, U ω), rwG (X ω, U ω)))
          from rfl, ← Measure.map_map measurable_fst Measurable.of_discrete, hmap,
          Measure.map_fst_prod, measure_univ, one_smul],
      show P.map (fun ω ↦ rwG (X ω, U ω)) = νV from by
        rw [show (fun ω ↦ rwG (X ω, U ω)) = Prod.snd ∘ (fun ω ↦ (rwF (X ω, U ω), rwG (X ω, U ω)))
          from rfl, ← Measure.map_map measurable_snd Measurable.of_discrete, hmap,
          Measure.map_snd_prod, measure_univ, one_smul]]
  refine ⟨ℕ × WalkStep, inferInstance, P, hP, X, U, measurable_fst, measurable_snd, hIndep,
    hX0, ?_, hIndepYV, hr_val, ?_⟩
  · rw [hp_val, hq_val]; norm_num
  · rw [hp_val, hq_val]; norm_num

end Characterization

end Papers.arxiv_2408_08646
