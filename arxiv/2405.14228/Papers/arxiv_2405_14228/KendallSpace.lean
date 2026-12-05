module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jany, Alberto Ravagnani,
   "$t$-Balanced Codes with the Kendall-$\tau$ Metric", arXiv:2405.14228 (arXiv:2405.14228v1,
   2024-05-23), https://arxiv.org/abs/2405.14228v1. Original paper copyright (c) 2024 Benjamin Jany,
   Alberto Ravagnani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.RankModulation.CodeBounds
public import PaperLib.InformationTheory.Coding.RankModulation.InversionBall
public import PaperLib.InformationTheory.Coding.RankModulation.KendallMetric
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Kendall-$\tau$ Metric Space, Inversion Sets, and Classical Code Bounds (`arXiv:2405.14228v1`)

This module formalizes Section 2 (`lines 76–141`) of Benjamin Jany and Alberto Ravagnani,
*$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`).

Following the source paper's product convention $(\sigma \alpha)(i) = \alpha(\sigma(i))$
(which corresponds to `α * σ` in Mathlib's `Equiv.Perm (Fin n)`), the Kendall-$\tau$ distance
`kendallTauDist σ τ` counts the minimum number of consecutive adjacent-position transpositions
transforming `τ` into `σ` (`σ⁻¹.kendallDist τ⁻¹` via
`PaperLib.InformationTheory.Coding.RankModulation.KendallMetric`), is invariant under left
multiplication by `α` (`kendallTauDist_mul_left`, corresponding to right-invariance in the paper's
convention), and coincides with the symmetric-difference cardinality of the inversion sets
`permInvSet σ`.

## Main declarations

* `Papers.arxiv_2405_14228.kendallTauDist`,
  `Papers.arxiv_2405_14228.isLeast_kendallTauDist_adjacentSwapWord`,
  `Papers.arxiv_2405_14228.kendallTauDist_eq_sInf_adjacentSwapWord`,
  `Papers.arxiv_2405_14228.kendallTauDist_eq_card_discordantPairs`,
  `Papers.arxiv_2405_14228.kendallTauDist_mul_left`:
  Kendall-$\tau$ distance, consecutive-transposition characterizations, discordant-pair formula,
  and translation invariance.
* `Papers.arxiv_2405_14228.codeMinKendallDist`,
  `Papers.arxiv_2405_14228.le_codeMinKendallDist_iff`,
  `Papers.arxiv_2405_14228.kendallWeight`,
  `Papers.arxiv_2405_14228.permInvSet`,
  `Papers.arxiv_2405_14228.card_permInvSet_eq_kendallWeight`,
  `Papers.arxiv_2405_14228.kendallTauDist_eq_card_symmDiff_permInvSet`:
  code minimum distance, weight, inversion sets, and symmetric-difference distance formula.
* `Papers.arxiv_2405_14228.kendallTauBall`,
  `Papers.arxiv_2405_14228.card_le_spherePacking_bound`,
  `Papers.arxiv_2405_14228.exists_finset_card_eq_of_gilbertVarshamov`,
  `Papers.arxiv_2405_14228.exists_code_gilbertVarshamov`,
  `Papers.arxiv_2405_14228.not_exists_code_gilbertVarshamov_three_one_three`:
  Kendall-$\tau$ balls, the sphere-packing upper bound, and the Gilbert–Varshamov existence bounds
  (both pairwise $\ge d$ for $M \ge 1$ and exact code minimum distance $d$ for $M \ge 2$, plus the
  $M = 1$ discrepancy counterexample on `Fin 3`).

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 2, `lines 76–141`):
  - Notation (`lines 80–82`) & Definition (`lines 84–86`):
    `kendallTauDist`, `isLeast_kendallTauDist_adjacentSwapWord`,
    `kendallTauDist_eq_sInf_adjacentSwapWord`
  - Theorem (`\label{thm:distequiv}`, `lines 91–94`): `kendallTauDist_eq_card_discordantPairs`
  - Equation (`\label{RI}`, `lines 96–98`): `kendallTauDist_mul_left`
  - Definition (`lines 100–107`): `codeMinKendallDist`, `kendallWeight`, `permInvSet`,
    `card_permInvSet_eq_kendallWeight`
  - Proposition (`\label{prop:distsupp}`, `lines 112–115`):
    `kendallTauDist_eq_card_symmDiff_permInvSet`
  - Ball definition (`line 126`) & Sphere Packing bound (`\label{eq:spherepacking}`,
    `lines 130–133`): `kendallTauBall`, `card_le_spherePacking_bound`
  - Gilbert–Varshamov-like bound (`lines 137–140`):
    `exists_finset_card_eq_of_gilbertVarshamov`, `exists_code_gilbertVarshamov`,
    `not_exists_code_gilbertVarshamov_three_one_three`

## Formalization Notes

* Gilbert–Varshamov-like bound (`lines 137–140`): states existence of a code (`|C| ≥ 2` by
  `lines 100–102`) for all positive integers `n, M, d` with `M ≤ n! / |B_K(n, d - 1)|`. When
  `M = 1` (for instance `n = 3, M = 1, d = 3`, where `6 / 5 < 2` forces `M = 1`), no code of size
  at least `2` can have `|C| = 1` (`not_exists_code_gilbertVarshamov_three_one_three`). Both the
  pairwise distance `≥ d` formulation for `1 ≤ M` (`exists_finset_card_eq_of_gilbertVarshamov`) and
  the exact-minimum-distance code formulation for `2 ≤ M` (`exists_code_gilbertVarshamov`) are
  established here.
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm PaperLib.Equiv.Perm TauCeti

section Metric

variable {n : ℕ}

/-- The Kendall-$\tau$ distance $d_\mathrm{K}(\sigma, \tau)$ in the word-position convention of
Jany–Ravagnani: the minimum number of consecutive adjacent-position transpositions transforming
$\tau$ into $\sigma$, realized on `Equiv.Perm (Fin n)` as `kendallDist σ⁻¹ τ⁻¹`. -/
@[expose]
def kendallTauDist (σ τ : Perm (Fin n)) : ℕ :=
  kendallDist σ⁻¹ τ⁻¹

/-- Unfolding equation for `kendallTauDist`. -/
theorem kendallTauDist_def (σ τ : Perm (Fin n)) :
    kendallTauDist σ τ = kendallDist σ⁻¹ τ⁻¹ := by rfl

/-- The Kendall-$\tau$ distance from any permutation to itself is zero. -/
@[simp, grind =]
theorem kendallTauDist_self (σ : Perm (Fin n)) : kendallTauDist σ σ = 0 := by
  exact kendallDist_self σ⁻¹

/-- Symmetry of `kendallTauDist`. -/
theorem kendallTauDist_comm (σ τ : Perm (Fin n)) :
    kendallTauDist σ τ = kendallTauDist τ σ := by
  exact kendallDist_comm σ⁻¹ τ⁻¹

/-- Two permutations have zero Kendall-$\tau$ distance if and only if they are equal. -/
@[simp, grind =]
theorem kendallTauDist_eq_zero_iff {σ τ : Perm (Fin n)} :
    kendallTauDist σ τ = 0 ↔ σ = τ := by
  rw [kendallTauDist_def, kendallDist_eq_zero_iff, inv_inj]

/-- Triangle inequality for `kendallTauDist`. -/
theorem kendallTauDist_triangle (σ ρ τ : Perm (Fin n)) :
    kendallTauDist σ τ ≤ kendallTauDist σ ρ + kendallTauDist ρ τ := by
  exact kendallDist_triangle σ⁻¹ ρ⁻¹ τ⁻¹

/-- Every Kendall-$\tau$ distance on `Perm (Fin n)` is at most $\binom{n}{2}$. -/
theorem kendallTauDist_le_choose_two (σ τ : Perm (Fin n)) :
    kendallTauDist σ τ ≤ n.choose 2 := by
  exact kendallDist_le_choose_two σ⁻¹ τ⁻¹

/-- The identity permutation and `Fin.revPerm` lie at Kendall-$\tau$ distance $\binom{n}{2}$. -/
theorem kendallTauDist_one_revPerm (n : ℕ) :
    kendallTauDist (1 : Perm (Fin n)) Fin.revPerm = n.choose 2 := by
  have hinv : (Fin.revPerm : Perm (Fin n))⁻¹ = Fin.revPerm := by
    apply inv_eq_of_mul_eq_one_right
    ext x
    simp [Fin.revPerm_apply]
  rw [kendallTauDist_def, inv_one, hinv]
  exact kendallDist_one_revPerm n

private lemma inv_wordProd_permCoxeterSystem (ω : List (Fin (n - 1))) :
    ((permCoxeterSystem n).wordProd ω)⁻¹ = (permCoxeterSystem n).wordProd ω.reverse := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    have hsinv : ((permCoxeterSystem n).simple a)⁻¹ = (permCoxeterSystem n).simple a :=
      inv_eq_of_mul_eq_one_right ((permCoxeterSystem n).simple_mul_simple_self a)
    rw [List.reverse_cons, CoxeterSystem.wordProd_cons, mul_inv_rev, ih,
      CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, hsinv]

/-- Consecutive-transposition characterization: `kendallTauDist σ τ` is the least length of a word
of adjacent-position transpositions applied on the right (`τ * wordProd ω = σ`) transforming `τ`
into `σ`. -/
theorem isLeast_kendallTauDist_adjacentSwapWord (σ τ : Perm (Fin n)) :
    IsLeast
      {k : ℕ | ∃ ω : List (Fin (n - 1)), τ * (permCoxeterSystem n).wordProd ω = σ ∧ ω.length = k}
      (kendallTauDist σ τ) := by
  rw [kendallTauDist_def, kendallDist_comm]
  obtain ⟨⟨ω₀, hprod₀, hlen₀⟩, hmin⟩ := isLeast_kendallDist_adjacentSwapWord τ⁻¹ σ⁻¹
  refine ⟨⟨ω₀.reverse, ?_, by simpa using hlen₀⟩, ?_⟩
  · have hinv := congrArg Inv.inv hprod₀
    rw [mul_inv_rev, inv_inv, inv_inv, inv_wordProd_permCoxeterSystem] at hinv
    exact hinv
  · rintro k ⟨ω, hω, rfl⟩
    have hinv := congrArg Inv.inv hω
    rw [mul_inv_rev, inv_wordProd_permCoxeterSystem] at hinv
    have hle := hmin ⟨ω.reverse, hinv, rfl⟩
    simpa using hle

/-- Infimum formulation of the consecutive-transposition word metric for `kendallTauDist`. -/
theorem kendallTauDist_eq_sInf_adjacentSwapWord (σ τ : Perm (Fin n)) :
    kendallTauDist σ τ =
      sInf {k : ℕ | ∃ ω : List (Fin (n - 1)),
        τ * (permCoxeterSystem n).wordProd ω = σ ∧ ω.length = k} :=
  (isLeast_kendallTauDist_adjacentSwapWord σ τ).csInf_eq.symm

/-- Discordant-pair characterization: `kendallTauDist σ τ` equals the number of ordered pairs
`(i, j)` with `i ≠ j`, `σ⁻¹ i < σ⁻¹ j`, and `τ⁻¹ j < τ⁻¹ i`. -/
theorem kendallTauDist_eq_card_discordantPairs (σ τ : Perm (Fin n)) :
    kendallTauDist σ τ =
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ≠ p.2 ∧ σ⁻¹ p.1 < σ⁻¹ p.2 ∧ τ⁻¹ p.2 < τ⁻¹ p.1).card := by
  rw [kendallTauDist_def, kendallDist_eq_card_discordantPairs]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Left-multiplication invariance on `Equiv.Perm (Fin n)` (corresponding to right-invariance under
$(\sigma \alpha)(i) = \alpha(\sigma(i))$): `kendallTauDist (α * σ) (α * τ) = kendallTauDist σ τ`. -/
@[simp, grind =]
theorem kendallTauDist_mul_left (α σ τ : Perm (Fin n)) :
    kendallTauDist (α * σ) (α * τ) = kendallTauDist σ τ := by
  rw [kendallTauDist_def, kendallTauDist_def, mul_inv_rev, mul_inv_rev, kendallDist_mul_right]

/-- `kendallTauDist σ τ` equals the number of inversions of `τ⁻¹ * σ`. -/
theorem kendallTauDist_eq_card_inversions (σ τ : Perm (Fin n)) :
    kendallTauDist σ τ = (Finset.univ.inversions ⇑(τ⁻¹ * σ)).card := by
  rw [kendallTauDist_def, kendallDist_eq_inversions, inv_inv]

end Metric

section CodeMinDistAndInversions

variable {n : ℕ}

/-- The minimum Kendall-$\tau$ distance $d_\mathrm{K}(\mathcal{C})$ of a permutation code
`C : Finset (Perm (Fin n))`, taking value `0` when `C.card ≤ 1` (`Nat.sInf ∅ = 0`). -/
noncomputable def codeMinKendallDist (C : Finset (Perm (Fin n))) : ℕ :=
  sInf {d : ℕ | ∃ σ ∈ C, ∃ τ ∈ C, σ ≠ τ ∧ kendallTauDist σ τ = d}

/-- Unfolding equation for `codeMinKendallDist`. -/
theorem codeMinKendallDist_def (C : Finset (Perm (Fin n))) :
    codeMinKendallDist C =
      sInf {d : ℕ | ∃ σ ∈ C, ∃ τ ∈ C, σ ≠ τ ∧ kendallTauDist σ τ = d} := by rfl

private lemma distSet_nonempty_of_two_le {C : Finset (Perm (Fin n))} (hC : 2 ≤ C.card) :
    {d : ℕ | ∃ σ ∈ C, ∃ τ ∈ C, σ ≠ τ ∧ kendallTauDist σ τ = d}.Nonempty := by
  obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  exact ⟨kendallTauDist σ τ, σ, hσ, τ, hτ, hne, rfl⟩

/-- When `2 ≤ C.card`, `d ≤ codeMinKendallDist C` holds if and only if every pair of distinct
codewords in `C` has Kendall-$\tau$ distance at least `d`. -/
theorem le_codeMinKendallDist_iff {C : Finset (Perm (Fin n))} (hC : 2 ≤ C.card) (d : ℕ) :
    d ≤ codeMinKendallDist C ↔ ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → d ≤ kendallTauDist σ τ := by
  rw [codeMinKendallDist_def]
  constructor
  · intro h σ hσ τ hτ hne
    exact le_trans h (Nat.sInf_le ⟨σ, hσ, τ, hτ, hne, rfl⟩)
  · intro h
    refine le_csInf (distSet_nonempty_of_two_le hC) ?_
    rintro _ ⟨σ, hσ, τ, hτ, hne, rfl⟩
    exact h σ hσ τ hτ hne

/-- Any two distinct elements of `C` lie at distance at least `codeMinKendallDist C`. -/
theorem codeMinKendallDist_le_of_ne {C : Finset (Perm (Fin n))} {σ τ : Perm (Fin n)}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (hne : σ ≠ τ) :
    codeMinKendallDist C ≤ kendallTauDist σ τ := by
  exact Nat.sInf_le ⟨σ, hσ, τ, hτ, hne, rfl⟩

/-- Every code with `2 ≤ C.card` contains a pair of distinct codewords attaining
`codeMinKendallDist C`. -/
theorem exists_kendallTauDist_eq_codeMinKendallDist {C : Finset (Perm (Fin n))}
    (hC : 2 ≤ C.card) :
    ∃ σ ∈ C, ∃ τ ∈ C, σ ≠ τ ∧ kendallTauDist σ τ = codeMinKendallDist C := by
  exact Nat.sInf_mem (distSet_nonempty_of_two_le hC)

/-- Every code with at least two codewords has positive minimum Kendall-$\tau$ distance. -/
theorem one_le_codeMinKendallDist {C : Finset (Perm (Fin n))} (hC : 2 ≤ C.card) :
    1 ≤ codeMinKendallDist C := by
  obtain ⟨σ, -, τ, -, hne, heq⟩ := exists_kendallTauDist_eq_codeMinKendallDist hC
  rw [← heq]
  exact Nat.pos_of_ne_zero (mt kendallTauDist_eq_zero_iff.mp hne)

/-- Every subset of `Perm (Fin n)` has `codeMinKendallDist` at most $\binom{n}{2}$. -/
theorem codeMinKendallDist_le_choose_two (C : Finset (Perm (Fin n))) :
    codeMinKendallDist C ≤ n.choose 2 := by
  by_cases hC : 2 ≤ C.card
  · obtain ⟨σ, -, τ, -, -, heq⟩ := exists_kendallTauDist_eq_codeMinKendallDist hC
    rw [← heq]
    exact kendallTauDist_le_choose_two σ τ
  · have hemp : {d : ℕ | ∃ σ ∈ C, ∃ τ ∈ C, σ ≠ τ ∧ kendallTauDist σ τ = d} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro σ hσ τ hτ hne _
      exact hC (Finset.one_lt_card.mpr ⟨σ, hσ, τ, hτ, hne⟩)
    rw [codeMinKendallDist_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Left-translating a code by `α` (`σ ↦ α * σ`) preserves `codeMinKendallDist`. -/
@[simp, grind =]
theorem codeMinKendallDist_map_mulLeft (C : Finset (Perm (Fin n))) (α : Perm (Fin n)) :
    codeMinKendallDist (C.map (Equiv.mulLeft α).toEmbedding) = codeMinKendallDist C := by
  rw [codeMinKendallDist_def, codeMinKendallDist_def]
  congr 1; ext d
  simp only [Set.mem_ofPred_eq, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_mulLeft]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hne, hd⟩
    refine ⟨σ, hσ, τ, hτ, fun h ↦ hne (congrArg (α * ·) h), ?_⟩
    simpa [kendallTauDist_mul_left] using hd
  · rintro ⟨σ, hσ, τ, hτ, hne, hd⟩
    refine ⟨α * σ, ⟨σ, hσ, rfl⟩, α * τ, ⟨τ, hτ, rfl⟩, fun h ↦ hne (mul_left_cancel h), ?_⟩
    simpa [kendallTauDist_mul_left] using hd

/-- Bridge to `Equiv.Perm.IsKendallCode`: `C` has pairwise `kendallTauDist` at least `d` if and only
if `C.image Inv.inv` satisfies `IsKendallCode d`. -/
theorem isKendallCode_image_inv_iff (d : ℕ) (C : Finset (Perm (Fin n))) :
    IsKendallCode d (C.image Inv.inv) ↔
      ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → d ≤ kendallTauDist σ τ := by
  classical
  rw [isKendallCode_iff]
  constructor
  · intro h σ hσ τ hτ hne
    exact h σ⁻¹ (Finset.mem_image_of_mem _ hσ) τ⁻¹ (Finset.mem_image_of_mem _ hτ)
      (inv_injective.ne hne)
  · intro h σ' hσ' τ' hτ' hne
    rcases Finset.mem_image.mp hσ' with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_image.mp hτ' with ⟨τ, hτ, rfl⟩
    exact h σ hσ τ hτ (fun heq ↦ hne (congrArg Inv.inv heq))

/-- The Kendall-$\tau$ weight $w_\mathrm{K}(\sigma) = d_\mathrm{K}(\sigma, 1)$ of a permutation
`σ : Perm (Fin n)`. -/
@[expose]
def kendallWeight (σ : Perm (Fin n)) : ℕ :=
  kendallTauDist σ 1

/-- Unfolding equation for `kendallWeight`. -/
theorem kendallWeight_def (σ : Perm (Fin n)) :
    kendallWeight σ = kendallTauDist σ 1 := by rfl

/-- Symmetry with the identity: `kendallWeight σ = kendallTauDist 1 σ`. -/
theorem kendallWeight_eq_kendallTauDist_one_left (σ : Perm (Fin n)) :
    kendallWeight σ = kendallTauDist (1 : Perm (Fin n)) σ :=
  kendallTauDist_comm σ 1

/-- `kendallWeight σ` equals the cardinality of `Finset.univ.inversions ⇑σ`. -/
theorem kendallWeight_eq_card_inversions (σ : Perm (Fin n)) :
    kendallWeight σ = (Finset.univ.inversions ⇑σ).card := by
  rw [kendallWeight_def, kendallTauDist_def, inv_one, kendallDist_one_right, card_inversions_inv]

/-- The identity permutation has Kendall weight zero. -/
@[simp, grind =]
theorem kendallWeight_one : kendallWeight (1 : Perm (Fin n)) = 0 := by
  simp [kendallWeight_def]

/-- Every permutation in `Perm (Fin n)` has Kendall weight at most $\binom{n}{2}$. -/
theorem kendallWeight_le_choose_two (σ : Perm (Fin n)) :
    kendallWeight σ ≤ n.choose 2 := by
  exact kendallTauDist_le_choose_two σ 1

/-- The sign of `σ` equals `(-1) ^ kendallWeight σ`. -/
theorem sign_eq_neg_one_pow_kendallWeight (σ : Perm (Fin n)) :
    sign σ = (-1 : ℤˣ) ^ kendallWeight σ := by
  rw [kendallWeight_eq_card_inversions, TauCeti.sign_eq_neg_one_pow_card_inversion]

/-- A permutation lies in `alternatingGroup (Fin n)` if and only if its Kendall weight is even. -/
theorem mem_alternatingGroup_iff_even_kendallWeight (σ : Perm (Fin n)) :
    σ ∈ alternatingGroup (Fin n) ↔ Even (kendallWeight σ) := by
  rw [mem_alternatingGroup, sign_eq_neg_one_pow_kendallWeight,
    neg_one_pow_eq_one_iff_even (by decide)]

/-- The value-inversion set $I_\sigma = \{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid
j < i \land \sigma^{-1}(i) < \sigma^{-1}(j)\}$ of `σ : Perm (Fin n)`. -/
def permInvSet (σ : Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ σ⁻¹ p.1 < σ⁻¹ p.2

/-- Unfolding equation for `permInvSet`. -/
theorem permInvSet_def (σ : Perm (Fin n)) :
    permInvSet σ = Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 ∧ σ⁻¹ p.1 < σ⁻¹ p.2 := by
  rfl

/-- Membership characterization for `permInvSet σ`. -/
@[simp, grind =]
theorem mem_permInvSet_iff {σ : Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ permInvSet σ ↔ p.2 < p.1 ∧ σ⁻¹ p.1 < σ⁻¹ p.2 := by
  simp [permInvSet_def]

/-- The cardinality of `permInvSet σ` equals `kendallWeight σ`. -/
theorem card_permInvSet_eq_kendallWeight (σ : Perm (Fin n)) :
    (permInvSet σ).card = kendallWeight σ := by
  rw [kendallWeight_def, kendallTauDist_def, inv_one, kendallDist_one_right, Finset.inversions_univ]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rcases mem_permInvSet_iff.mp hp with ⟨hji, hinv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hinv⟩
  · intro _ _ _ _ h
    exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
  · intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hlt, hσ⟩
    exact ⟨(q.2, q.1), mem_permInvSet_iff.mpr ⟨hlt, hσ⟩, rfl⟩

/-- Symmetric-difference inversion formula:
`kendallTauDist σ τ = ((permInvSet σ ∪ permInvSet τ) \ (permInvSet σ ∩ permInvSet τ)).card`. -/
theorem kendallTauDist_eq_card_symmDiff_permInvSet (σ τ : Perm (Fin n)) :
    kendallTauDist σ τ =
      ((permInvSet σ ∪ permInvSet τ) \ (permInvSet σ ∩ permInvSet τ)).card := by
  classical
  rw [kendallTauDist_eq_card_discordantPairs, eq_comm]
  refine Finset.card_bij
    (fun p _ ↦ if p ∈ permInvSet σ \ permInvSet τ then p else (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    have hmem : (i, j) ∈ permInvSet σ \ permInvSet τ ∨ (i, j) ∈ permInvSet τ \ permInvSet σ := by
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hp ⊢
      tauto
    rcases hmem with hσ | hτ
    · simp only [hσ, ↓reduceIte]
      rcases Finset.mem_sdiff.mp hσ with ⟨hs, hnt⟩
      rcases mem_permInvSet_iff.mp hs with ⟨hji, hσinv⟩
      rw [mem_permInvSet_iff, not_and] at hnt
      have hle : τ⁻¹ j ≤ τ⁻¹ i := not_lt.mp (hnt hji)
      have hτinv : τ⁻¹ j < τ⁻¹ i := lt_of_le_of_ne hle (τ⁻¹.injective.ne hji.ne)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.ne', hσinv, hτinv⟩
    · have hnot : (i, j) ∉ permInvSet σ \ permInvSet τ := fun hc ↦
        (Finset.mem_sdiff.mp hτ).2 (Finset.mem_sdiff.mp hc).1
      simp only [hnot, ↓reduceIte]
      rcases Finset.mem_sdiff.mp hτ with ⟨ht, hns⟩
      rcases mem_permInvSet_iff.mp ht with ⟨hji, hτinv⟩
      rw [mem_permInvSet_iff, not_and] at hns
      have hle : σ⁻¹ j ≤ σ⁻¹ i := not_lt.mp (hns hji)
      have hσinv : σ⁻¹ j < σ⁻¹ i := lt_of_le_of_ne hle (σ⁻¹.injective.ne hji.ne)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.ne, hσinv, hτinv⟩
  · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    have hs₁ := (Finset.mem_sdiff.mp h₁).1
    have hs₂ := (Finset.mem_sdiff.mp h₂).1
    have hgt₁ : j₁ < i₁ := by
      rcases Finset.mem_union.mp hs₁ with h | h <;> exact (mem_permInvSet_iff.mp h).1
    have hgt₂ : j₂ < i₂ := by
      rcases Finset.mem_union.mp hs₂ with h | h <;> exact (mem_permInvSet_iff.mp h).1
    by_cases ha : (i₁, j₁) ∈ permInvSet σ \ permInvSet τ <;>
      by_cases hb : (i₂, j₂) ∈ permInvSet σ \ permInvSet τ <;>
      simp only [ha, hb, ↓reduceIte, Prod.mk.injEq] at heq
    · exact Prod.ext heq.1 heq.2
    · exfalso; rw [heq.1, heq.2] at hgt₁; exact lt_asymm hgt₁ hgt₂
    · exfalso; rw [heq.1, heq.2] at hgt₁; exact lt_asymm hgt₁ hgt₂
    · exact Prod.ext heq.2 heq.1
  · intro ⟨i, j⟩ hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hne, hσinv, hτinv⟩
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hτ : (j, i) ∈ permInvSet τ := mem_permInvSet_iff.mpr ⟨hij, hτinv⟩
      have hσ : (j, i) ∉ permInvSet σ := fun hc ↦
        lt_asymm hσinv (mem_permInvSet_iff.mp hc).2
      have hmem : (j, i) ∈ (permInvSet σ ∪ permInvSet τ) \ (permInvSet σ ∩ permInvSet τ) := by
        simp [hτ, hσ]
      refine ⟨(j, i), hmem, ?_⟩
      have hnot : (j, i) ∉ permInvSet σ \ permInvSet τ := fun hc ↦ hσ (Finset.mem_sdiff.mp hc).1
      simp [hnot]
    · have hσ : (i, j) ∈ permInvSet σ := mem_permInvSet_iff.mpr ⟨hji, hσinv⟩
      have hτ : (i, j) ∉ permInvSet τ := fun hc ↦
        lt_asymm hτinv (mem_permInvSet_iff.mp hc).2
      have hmem : (i, j) ∈ (permInvSet σ ∪ permInvSet τ) \ (permInvSet σ ∩ permInvSet τ) := by
        simp [hσ, hτ]
      refine ⟨(i, j), hmem, ?_⟩
      have hyes : (i, j) ∈ permInvSet σ \ permInvSet τ := Finset.mem_sdiff.mpr ⟨hσ, hτ⟩
      simp [hyes]

end CodeMinDistAndInversions

section ClassicalBounds

/-- The Kendall-$\tau$ ball $B_\mathrm{K}(n, \ell) = \{\tau \in \mathfrak{S}_n \mid
d_\mathrm{K}(1, \tau) \le \ell\}$ centered at the identity permutation. -/
def kendallTauBall (n l : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun τ : Perm (Fin n) ↦ kendallTauDist (1 : Perm (Fin n)) τ ≤ l

/-- Unfolding equation for `kendallTauBall`. -/
theorem kendallTauBall_def (n l : ℕ) :
    kendallTauBall n l =
      Finset.univ.filter fun τ : Perm (Fin n) ↦ kendallTauDist (1 : Perm (Fin n)) τ ≤ l := by
  rfl

/-- Membership characterization for `kendallTauBall n l`. -/
@[simp, grind =]
theorem mem_kendallTauBall_iff {n l : ℕ} {τ : Perm (Fin n)} :
    τ ∈ kendallTauBall n l ↔ kendallTauDist (1 : Perm (Fin n)) τ ≤ l := by
  simp [kendallTauBall_def]

/-- `kendallTauBall n l` has the same cardinality as `Equiv.Perm.kendallBall l 1`. -/
theorem card_kendallTauBall_eq (n l : ℕ) :
    (kendallTauBall n l).card = (kendallBall l (1 : Perm (Fin n))).card := by
  refine Finset.card_bij (fun τ _ ↦ τ⁻¹) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_kendallTauBall_iff, kendallTauDist_def, inv_one] at hτ
    exact mem_kendallBall_iff.mpr hτ
  · intro _ _ _ _ h; exact inv_injective h
  · intro ρ hρ
    refine ⟨ρ⁻¹, mem_kendallTauBall_iff.mpr ?_, inv_inv ρ⟩
    rw [kendallTauDist_def, inv_one, inv_inv]
    exact mem_kendallBall_iff.mp hρ

/-- Every Kendall-$\tau$ ball has positive cardinality. -/
theorem card_kendallTauBall_pos (n l : ℕ) : 0 < (kendallTauBall n l).card := by
  rw [card_kendallTauBall_eq]
  exact card_kendallBall_pos l (1 : Perm (Fin n))

/-- Sphere-packing upper bound: any code `C ⊆ Perm (Fin n)` with `2 ≤ C.card` and minimum distance
`d = codeMinKendallDist C` satisfies `|C| ≤ n! / |B_K(n, ⌊(d - 1) / 2⌋)|`. -/
theorem card_le_spherePacking_bound {n : ℕ} {C : Finset (Perm (Fin n))} (hC : 2 ≤ C.card) :
    (C.card : ℝ) ≤
      (n.factorial : ℝ) / ((kendallTauBall n ((codeMinKendallDist C - 1) / 2)).card : ℝ) := by
  classical
  set d := codeMinKendallDist C
  have hd : 1 ≤ d := one_le_codeMinKendallDist hC
  set r := (d - 1) / 2
  have h2r : 2 * r + 1 ≤ d := by omega
  have hcode : IsKendallCode (2 * r + 1) (C.image Inv.inv) := by
    rw [isKendallCode_image_inv_iff]
    intro σ hσ τ hτ hne
    exact le_trans h2r (codeMinKendallDist_le_of_ne hσ hτ hne)
  have hcard_img : (C.image Inv.inv).card = C.card :=
    Finset.card_image_of_injective C inv_injective
  have hle_max : (C.card : ℝ) ≤ (maxKendallCodeSize n (2 * r + 1) : ℝ) := by
    rw [← hcard_img]
    exact_mod_cast hcode.card_le_maxKendallCodeSize
  have hsp := maxKendallCodeSize_le_factorial_div_kendallBall n r
  rw [← card_kendallTauBall_eq] at hsp
  exact le_trans hle_max hsp

private lemma exists_pairwise_ge_of_gilbertVarshamov {n M d : ℕ}
    (hbound : (M : ℝ) ≤ (n.factorial : ℝ) / ((kendallTauBall n (d - 1)).card : ℝ)) :
    ∃ C : Finset (Perm (Fin n)),
      C.card = M ∧ ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → d ≤ kendallTauDist σ τ := by
  classical
  have hpos : (0 : ℝ) < ((kendallTauBall n (d - 1)).card : ℝ) := by
    exact_mod_cast card_kendallTauBall_pos n (d - 1)
  rw [le_div_iff₀ hpos] at hbound
  have hnat : M * (kendallTauBall n (d - 1)).card ≤ n.factorial := by exact_mod_cast hbound
  obtain ⟨D₀, hD₀, hD₀card⟩ := exists_isKendallCode_card_eq_maxKendallCodeSize n d
  have hcov : (Finset.univ : Finset (Perm (Fin n))) ⊆ D₀.biUnion (kendallBall (d - 1)) := by
    intro π _
    by_cases hmem : π ∈ D₀
    · exact Finset.mem_biUnion.mpr ⟨π, hmem, self_mem_kendallBall (d - 1) π⟩
    · by_contra hnot
      simp only [Finset.mem_biUnion, mem_kendallBall_iff, not_exists, not_and, not_le] at hnot
      have hins : IsKendallCode d (insert π D₀) := by
        intro σ₁ hσ₁ σ₂ hσ₂ hne
        rcases Finset.mem_insert.mp hσ₁ with rfl | h₁ <;>
          rcases Finset.mem_insert.mp hσ₂ with rfl | h₂
        · exact (hne rfl).elim
        · have hlt := hnot σ₂ h₂
          rw [kendallDist_comm] at hlt
          omega
        · have hlt := hnot σ₁ h₁
          omega
        · exact hD₀ h₁ h₂ hne
      have hle := hins.card_le_maxKendallCodeSize
      rw [Finset.card_insert_of_notMem hmem, hD₀card] at hle
      omega
  have hfac_le : n.factorial ≤ D₀.card * (kendallBall (d - 1) (1 : Perm (Fin n))).card := by
    calc n.factorial
        = (Finset.univ : Finset (Perm (Fin n))).card := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ ≤ (D₀.biUnion (kendallBall (d - 1))).card := Finset.card_le_card hcov
      _ ≤ ∑ σ ∈ D₀, (kendallBall (d - 1) σ).card := Finset.card_biUnion_le
      _ = D₀.card * (kendallBall (d - 1) (1 : Perm (Fin n))).card := by
            simp_rw [card_kendallBall_eq]; rw [Finset.sum_const, smul_eq_mul]
  rw [← card_kendallTauBall_eq] at hfac_le
  have hM_le_D₀ : M ≤ D₀.card := by
    nlinarith [card_kendallTauBall_pos n (d - 1)]
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hM_le_D₀
  have hD : IsKendallCode d D := hD₀.subset hDsub
  refine ⟨D.image Inv.inv, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective D inv_injective]
  · intro σ hσ τ hτ hne
    rcases Finset.mem_image.mp hσ with ⟨σ₀, hσ₀, rfl⟩
    rcases Finset.mem_image.mp hτ with ⟨τ₀, hτ₀, rfl⟩
    rw [kendallTauDist_def, inv_inv, inv_inv]
    exact hD hσ₀ hτ₀ (fun h ↦ hne (congrArg Inv.inv h))

private lemma exists_code_exact_minDist_of_ge {n d : ℕ} (hd : 1 ≤ d)
    {C : Finset (Perm (Fin n))} (hC : 2 ≤ C.card) (hmin : d ≤ codeMinKendallDist C) :
    ∃ C' : Finset (Perm (Fin n)), C'.card = C.card ∧ codeMinKendallDist C' = d := by
  classical
  have hsub : ∀ k : ℕ, ∀ C₀ : Finset (Perm (Fin n)),
      2 ≤ C₀.card → d ≤ codeMinKendallDist C₀ → codeMinKendallDist C₀ - d = k →
      ∃ C' : Finset (Perm (Fin n)), C'.card = C₀.card ∧ codeMinKendallDist C' = d := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro C₀ hC₀ hmin₀ hk
      by_cases heq : codeMinKendallDist C₀ = d
      · exact ⟨C₀, rfl, heq⟩
      · have hlt : d < codeMinKendallDist C₀ := lt_of_le_of_ne hmin₀ (Ne.symm heq)
        obtain ⟨σ, hσ, τ, hτ, hne, hdist⟩ := exists_kendallTauDist_eq_codeMinKendallDist hC₀
        have hdist_pos : 0 < kendallTauDist σ τ := by omega
        obtain ⟨⟨ω, hprod, hlen⟩, -⟩ := isLeast_kendallTauDist_adjacentSwapWord σ τ
        cases ω with
        | nil =>
          simp only [List.length_nil] at hlen
          omega
        | cons a ω' =>
          set τ' : Perm (Fin n) := τ * (permCoxeterSystem n).simple a
          have hstep : kendallTauDist τ' τ = 1 := by
            rw [kendallTauDist_def, kendallDist_eq_coxeterLength, inv_inv]
            have hmul : τ⁻¹ * τ' = (permCoxeterSystem n).simple a := by simp [τ']
            rw [hmul, CoxeterSystem.length_simple]
          have hprod' : τ' * (permCoxeterSystem n).wordProd ω' = σ := by
            simpa [τ', CoxeterSystem.wordProd_cons, mul_assoc] using hprod
          have hle_σ : kendallTauDist σ τ' ≤ ω'.length :=
            (isLeast_kendallTauDist_adjacentSwapWord σ τ').2 ⟨ω', hprod', rfl⟩
          have htri_σ : kendallTauDist σ τ ≤ kendallTauDist σ τ' + kendallTauDist τ' τ :=
            kendallTauDist_triangle σ τ' τ
          have hστ'_eq : kendallTauDist σ τ' = codeMinKendallDist C₀ - 1 := by
            simp only [List.length_cons] at hlen
            omega
          have hnotMem : τ' ∉ C₀.erase τ := by
            intro hc
            have hρ := Finset.mem_of_mem_erase hc
            have hne_ρ : τ' ≠ τ := Finset.ne_of_mem_erase hc
            have hle_ρ := codeMinKendallDist_le_of_ne hρ hτ hne_ρ
            omega
          set C₁ : Finset (Perm (Fin n)) := insert τ' (C₀.erase τ)
          have hC₁_card : C₁.card = C₀.card := by
            rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_add_one hτ]
          have hC₁_two : 2 ≤ C₁.card := hC₁_card ▸ hC₀
          have hC₁_ge : d ≤ codeMinKendallDist C₁ := by
            rw [le_codeMinKendallDist_iff hC₁_two]
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact (hxy rfl).elim
            · have hyC := Finset.mem_of_mem_erase hy'
              have hyne : τ ≠ y := (Finset.ne_of_mem_erase hy').symm
              have hle_y := codeMinKendallDist_le_of_ne hτ hyC hyne
              have htri := kendallTauDist_triangle τ τ' y
              rw [kendallTauDist_comm τ τ', hstep] at htri
              omega
            · have hxC := Finset.mem_of_mem_erase hx'
              have hxne : x ≠ τ := Finset.ne_of_mem_erase hx'
              have hle_x := codeMinKendallDist_le_of_ne hxC hτ hxne
              have htri := kendallTauDist_triangle x τ' τ
              rw [hstep] at htri
              omega
            · have hle_xy := codeMinKendallDist_le_of_ne (Finset.mem_of_mem_erase hx')
                (Finset.mem_of_mem_erase hy') hxy
              exact le_trans hmin₀ hle_xy
          have hσ_mem₁ : σ ∈ C₁ := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hσ⟩)
          have hτ'_mem₁ : τ' ∈ C₁ := Finset.mem_insert_self _ _
          have hσ_ne_τ' : σ ≠ τ' := by
            intro h
            rw [h, kendallTauDist_self] at hστ'_eq
            omega
          have hC₁_le : codeMinKendallDist C₁ ≤ codeMinKendallDist C₀ - 1 := by
            rw [← hστ'_eq]
            exact codeMinKendallDist_le_of_ne hσ_mem₁ hτ'_mem₁ hσ_ne_τ'
          have hk₁ : codeMinKendallDist C₁ - d < k := by omega
          obtain ⟨C', hC'card, hC'min⟩ := ih (codeMinKendallDist C₁ - d) hk₁ C₁ hC₁_two hC₁_ge rfl
          exact ⟨C', hC'card.trans hC₁_card, hC'min⟩
  exact hsub (codeMinKendallDist C - d) C hC hmin rfl

/-- Gilbert–Varshamov-like existence bound (pairwise distance $\ge r + 1$, covering `M = 1` as well
as `2 ≤ M`): if `1 ≤ M` and `M ≤ n! / |B_K(n, r)|`, there exists `C ⊆ Perm (Fin n)` of cardinality
`M` with pairwise Kendall-$\tau$ distance at least `r + 1`. -/
theorem exists_finset_card_eq_of_gilbertVarshamov {n M r : ℕ} (hM : 1 ≤ M)
    (hbound : (M : ℝ) ≤ (n.factorial : ℝ) / ((kendallTauBall n r).card : ℝ)) :
    ∃ C : Finset (Perm (Fin n)),
      1 ≤ C.card ∧ C.card = M ∧ ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → r + 1 ≤ kendallTauDist σ τ := by
  have hbound' : (M : ℝ) ≤ (n.factorial : ℝ) / ((kendallTauBall n ((r + 1) - 1)).card : ℝ) := by
    simpa using hbound
  obtain ⟨C, hcard, hdist⟩ := exists_pairwise_ge_of_gilbertVarshamov hbound'
  exact ⟨C, hcard ▸ hM, hcard, hdist⟩

/-- Gilbert–Varshamov-like existence bound (exact code minimum distance): if `2 ≤ M`, `1 ≤ d`, and
`M ≤ n! / |B_K(n, d - 1)|`, there exists a code `C ⊆ Perm (Fin n)` with `2 ≤ C.card`,
`codeMinKendallDist C = d`, and `C.card = M`. -/
theorem exists_code_gilbertVarshamov {n M d : ℕ} (hM : 2 ≤ M) (hd : 1 ≤ d)
    (hbound : (M : ℝ) ≤ (n.factorial : ℝ) / ((kendallTauBall n (d - 1)).card : ℝ)) :
    ∃ C : Finset (Perm (Fin n)),
      2 ≤ C.card ∧ codeMinKendallDist C = d ∧ C.card = M := by
  obtain ⟨C₀, hC₀card, hC₀dist⟩ := exists_pairwise_ge_of_gilbertVarshamov hbound
  have hC₀two : 2 ≤ C₀.card := hC₀card ▸ hM
  have hC₀min : d ≤ codeMinKendallDist C₀ := (le_codeMinKendallDist_iff hC₀two d).mpr hC₀dist
  obtain ⟨C, hCcard, hCmin⟩ := exists_code_exact_minDist_of_ge hd hC₀two hC₀min
  exact ⟨C, by omega, hCmin, hCcard.trans hC₀card⟩

/-- Discrepancy counterexample at `(n, M, d) = (3, 1, 3)`: `1 ≤ 3! / |B_K(3, 2)| = 6 / 5` holds
(and `M = 1` is the unique positive integer satisfying `M ≤ 6 / 5`), yet no code `C ⊆ Perm (Fin 3)`
of cardinality `2 ≤ C.card` can satisfy `C.card = 1`. -/
theorem not_exists_code_gilbertVarshamov_three_one_three :
    (kendallTauBall 3 (3 - 1)).card = 5 ∧
      ((1 : ℕ) : ℝ) ≤ (Nat.factorial 3 : ℝ) / ((kendallTauBall 3 (3 - 1)).card : ℝ) ∧
      ¬ ∃ C : Finset (Perm (Fin 3)),
          2 ≤ C.card ∧ codeMinKendallDist C = 3 ∧ C.card = 1 := by
  have hball : (kendallTauBall 3 (3 - 1)).card = 5 := by decide
  have hfac : Nat.factorial 3 = 6 := by decide
  refine ⟨hball, ?_, ?_⟩
  · rw [hball, hfac]
    norm_num
  · rintro ⟨C, h2, -, h1⟩
    omega

end ClassicalBounds

section Witnesses

/-- Concrete sanity checks for `kendallTauDist`, `permInvSet`, `kendallWeight`, and
`kendallTauBall` on `Fin 3`. -/
theorem kendallTauDist_witness_fin_three :
    let σ : Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let τ : Perm (Fin 3) := Equiv.swap 0 1
    kendallTauDist σ τ = 1 ∧
      kendallWeight σ = 2 ∧
      (permInvSet σ).card = 2 ∧
      (kendallTauBall 3 1).card = 3 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end Witnesses

end Papers.arxiv_2405_14228
