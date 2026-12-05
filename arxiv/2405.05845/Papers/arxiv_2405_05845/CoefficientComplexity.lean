module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Non-Binary Covering Codes for Low-Access Computations", arXiv:2405.05845 (v1),
   https://arxiv.org/abs/2405.05845v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.BinarySumComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2405_05845.FpEquivalence

import Mathlib.Data.Finset.Sort

/-!
# Coefficient $p$-Complexity, General Bounds, and Universal Low-Access Protocols

This module formalizes Section III-B (Definition 2, Example 2, Lemma 1, Theorem 3) and the Section
IV complexity comparisons of Vinayak Ramkumar, Netanel Raviv, and Itzhak Tamo, *"Non-Binary
Covering Codes for Low-Access Computations"*, `arXiv:2405.05845v1`:

1. **Coefficient $p$-complexity $C_p(\mathcal{A})$ (Definition 2)**:
   `sumsetCover`, `HasAPSumsetCover`, `pComplexity`, and exact agreement at $p = 2$ with canonical
   binary-sum complexity (`hasAPSumsetCover_two_iff`, `pComplexity_two_eq_binarySumComplexity`).
2. **Complexity bounds (Lemma 1)**:
   $\lceil \log_p(|\mathcal{A}|) \rceil \le C_p(\mathcal{A}) \le |\mathcal{A}| - 1$
   (`ceil_logb_le_pComplexity`, `pComplexity_le_ncard_sub_one`,
   `ceil_logb_le_pComplexity_and_le_ncard_sub_one`).
3. **Universal encoding protocols (Theorem 3 & Section IV binary comparison)**:
   `Protocol.ofHasAPSumsetCover`, `Protocol.toUniversal`, `Protocol.toUniversalWorstCase`,
   `exists_universalEncodingSeq_of_coeffSetFp`, `isFeasiblePair_mul_pComplexity`,
   `isFeasiblePair_mul_ncard_sub_one`, plus the $p = 2$ `{-1, 1}` universal scaling
   `isFeasiblePair_mul_pComplexity_two_of_pmOne`.
4. **Explicit evaluations (Example 2 & Section IV)**:
   `rangeNineSet`, `skipEightNineSet`, `pComplexity_three_rangeNineSet`,
   `pComplexity_three_skipEightNineSet_le`, `pComplexity_two_coeffSetFp_three`,
   `pComplexity_two_rangeNineSet`, and `isFeasiblePair_rangeNineSet_of_ternary`.

## Main declarations
* `Papers.arxiv_2405_05845.sumsetCover`, `Papers.arxiv_2405_05845.HasAPSumsetCover`,
  `Papers.arxiv_2405_05845.pComplexity`,
  `Papers.arxiv_2405_05845.pComplexity_two_eq_binarySumComplexity`
* `Papers.arxiv_2405_05845.ncard_le_pow_pComplexity`,
  `Papers.arxiv_2405_05845.ceil_logb_le_pComplexity_and_le_ncard_sub_one`
* `Papers.arxiv_2405_05845.Protocol.toUniversal`,
  `Papers.arxiv_2405_05845.exists_universalEncodingSeq_of_coeffSetFp`,
  `Papers.arxiv_2405_05845.isFeasiblePair_mul_pComplexity`,
  `Papers.arxiv_2405_05845.isFeasiblePair_mul_pComplexity_two_of_pmOne`
* `Papers.arxiv_2405_05845.pComplexity_three_rangeNineSet`,
  `Papers.arxiv_2405_05845.pComplexity_three_skipEightNineSet_le`,
  `Papers.arxiv_2405_05845.pComplexity_two_coeffSetFp_three`,
  `Papers.arxiv_2405_05845.pComplexity_two_rangeNineSet`,
  `Papers.arxiv_2405_05845.isFeasiblePair_rangeNineSet_of_ternary`

## Source correspondence
* `arXiv.tex` (`arXiv:2405.05845v1`):
  * Definition 2 (`\label{def:complexity}`, lines 604–621): `sumsetCover`, `HasAPSumsetCover`,
    `pComplexity`, `hasAPSumsetCover_two_iff`, `pComplexity_two_eq_binarySumComplexity`.
  * Example 2 (`\label{example:C3}`, lines 613–617): `rangeNineSet`, `skipEightNineSet`,
    `pComplexity_three_rangeNineSet`, `pComplexity_three_skipEightNineSet_le`.
  * Lemma 1 (`\label{lem:bound}`, lines 624–644): `ncard_sumsetCover_le`,
    `ncard_le_pow_pComplexity`, `ceil_logb_le_pComplexity`, `pComplexity_le_ncard_sub_one`,
    `ceil_logb_le_pComplexity_and_le_ncard_sub_one`.
  * Theorem 3 (`\label{thm:complexity}`, lines 647–666): `Protocol.ofHasAPSumsetCover`,
    `Protocol.toUniversal`, `Protocol.toUniversalWorstCase`,
    `exists_universalEncodingSeq_of_coeffSetFp`, `isFeasiblePair_mul_pComplexity`,
    `isFeasiblePair_mul_ncard_sub_one`.
  * Section IV comparisons (lines 740, 752–753): `pComplexity_two_coeffSetFp_three`,
    `pComplexity_two_rangeNineSet`, `isFeasiblePair_mul_pComplexity_two_of_pmOne`,
    `isFeasiblePair_rangeNineSet_of_ternary`.

## Formalization Notes
None.
-/

public section

open Filter Finset Function Matrix Set Topology

namespace Papers.arxiv_2405_05845

/-! ### Definition 2: Coefficient $p$-Complexity $C_p(\mathcal{A})$ and $p = 2$ Agreement -/

section CoefficientComplexity

/-- The $\theta$-fold sumset $\smallplus_{i=0}^{\theta - 1} S_i =
\{\sum_{i=0}^{\theta - 1} f_i \mid \forall i,\, f_i \in S_i\} \subseteq \mathbb{R}$ of a family of
sets $S : \mathrm{Fin}\ \theta \to \mathrm{Set}\ \mathbb{R}$. -/
def sumsetCover {θ : ℕ} (S : Fin θ → Set ℝ) : Set ℝ :=
  {x : ℝ | ∃ f : Fin θ → ℝ, (∀ i, f i ∈ S i) ∧ x = ∑ i, f i}

/-- Definitional expansion of `sumsetCover`. -/
theorem sumsetCover_def {θ : ℕ} (S : Fin θ → Set ℝ) :
    sumsetCover S = {x : ℝ | ∃ f : Fin θ → ℝ, (∀ i, f i ∈ S i) ∧ x = ∑ i, f i} := by rfl

@[simp, grind =]
theorem mem_sumsetCover {θ : ℕ} {S : Fin θ → Set ℝ} {x : ℝ} :
    x ∈ sumsetCover S ↔ ∃ f : Fin θ → ℝ, (∀ i, f i ∈ S i) ∧ x = ∑ i, f i := by rfl

/-- A set $A \subseteq \mathbb{R}$ has a $p$-element arithmetic-progression sumset cover of length
$\theta$ if $\theta \ge 1$ and there exist $\theta$ sets $S_0, \dots, S_{\theta - 1} \subseteq
\mathbb{R}$, each an arithmetic progression of cardinality $p$, such that
$A \subseteq \smallplus_{i=0}^{\theta - 1} S_i$. -/
def HasAPSumsetCover (p : ℕ) (A : Set ℝ) (θ : ℕ) : Prop :=
  1 ≤ θ ∧ ∃ S : Fin θ → Set ℝ,
    (∀ i, IsArithmeticProgressionOfCard (S i) p) ∧ A ⊆ sumsetCover S

/-- Definitional expansion of `HasAPSumsetCover`. -/
theorem hasAPSumsetCover_def (p : ℕ) (A : Set ℝ) (θ : ℕ) :
    HasAPSumsetCover p A θ =
      (1 ≤ θ ∧ ∃ S : Fin θ → Set ℝ,
        (∀ i, IsArithmeticProgressionOfCard (S i) p) ∧ A ⊆ sumsetCover S) := by rfl

@[simp, grind =]
theorem hasAPSumsetCover_iff {p : ℕ} {A : Set ℝ} {θ : ℕ} :
    HasAPSumsetCover p A θ ↔
      1 ≤ θ ∧ ∃ S : Fin θ → Set ℝ,
        (∀ i, IsArithmeticProgressionOfCard (S i) p) ∧ A ⊆ sumsetCover S := by rfl

/-- The $p$-complexity $C_p(\mathcal{A})$ of a coefficient set $A \subseteq \mathbb{R}$, defined as
the smallest positive integer $\theta \ge 1$ such that $A$ is covered by a $\theta$-fold sumset of
arithmetic progressions of cardinality $p$. -/
noncomputable def pComplexity (p : ℕ) (A : Set ℝ) : ℕ :=
  sInf {θ : ℕ | HasAPSumsetCover p A θ}

/-- Definitional expansion of `pComplexity`. -/
theorem pComplexity_def (p : ℕ) (A : Set ℝ) :
    pComplexity p A = sInf {θ : ℕ | HasAPSumsetCover p A θ} := by rfl

/-- A set $S \subseteq \mathbb{R}$ is an arithmetic progression of cardinality $2$ if and only if
$S = \{a, b\}$ for some distinct real numbers $a \ne b$. -/
theorem isArithmeticProgressionOfCard_two_iff (S : Set ℝ) :
    IsArithmeticProgressionOfCard S 2 ↔ ∃ a b : ℝ, a ≠ b ∧ S = {a, b} := by
  rw [isArithmeticProgressionOfCard_iff]
  constructor
  · rintro ⟨a, d, hd, rfl⟩
    refine ⟨a, a + d, by linarith, ?_⟩
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; norm_num
      · right; norm_num
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by decide⟩, by norm_num⟩
      · exact ⟨⟨1, by decide⟩, by norm_num⟩
  · rintro ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, b - a, sub_pos.mpr hlt, ?_⟩
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by decide⟩, by norm_num⟩
        · exact ⟨⟨1, by decide⟩, by push_cast; ring⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · left; norm_num
        · right; push_cast; ring
    · refine ⟨b, a - b, sub_pos.mpr hgt, ?_⟩
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨⟨1, by decide⟩, by push_cast; ring⟩
        · exact ⟨⟨0, by decide⟩, by norm_num⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · right; norm_num
        · left; push_cast; ring

/-- **Two-valued specialization of `HasAPSumsetCover`**: for $p = 2$, `HasAPSumsetCover 2 A θ`
holds iff $\theta \ge 1$ and $A \subseteq \smallplus_{i=0}^{\theta - 1} \{a_i, b_i\}$ with
$a_i \ne b_i$. -/
theorem hasAPSumsetCover_two_iff (A : Set ℝ) (θ : ℕ) :
    HasAPSumsetCover 2 A θ ↔
      1 ≤ θ ∧ ∃ a b : Fin θ → ℝ, (∀ i, a i ≠ b i) ∧ A ⊆ sumsetCover (fun i ↦ {a i, b i}) := by
  rw [hasAPSumsetCover_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨S, hS, hA⟩
    have hpair : ∀ i : Fin θ, ∃ a b : ℝ, a ≠ b ∧ S i = {a, b} :=
      fun i ↦ (isArithmeticProgressionOfCard_two_iff (S i)).mp (hS i)
    choose a b hab hSeq using hpair
    refine ⟨a, b, hab, ?_⟩
    have hS_eq : S = fun i ↦ ({a i, b i} : Set ℝ) := funext hSeq
    rwa [← hS_eq]
  · rintro ⟨a, b, hab, hA⟩
    refine ⟨fun i ↦ {a i, b i},
      fun i ↦ (isArithmeticProgressionOfCard_two_iff _).mpr ⟨a i, b i, hab i, rfl⟩, hA⟩

/-- Sumset of pairs `sumsetCover (fun i ↦ {x i, y i})` coincides with the canonical
`Finset.binaryPairSumset x y`. -/
theorem sumsetCover_pair_eq_binaryPairSumset {θ : ℕ} (x y : Fin θ → ℝ) :
    sumsetCover (fun i ↦ ({x i, y i} : Set ℝ)) = (Finset.binaryPairSumset x y : Set ℝ) := by
  ext z
  rw [mem_sumsetCover, Finset.mem_coe, Finset.mem_binaryPairSumset_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨Finset.univ.filter fun i ↦ f i = x i, Finset.sum_congr rfl fun i _ ↦ ?_⟩
    rcases hf i with hfx | hfy <;> by_cases hxy : x i = y i <;> simp_all
  · rintro ⟨I, rfl⟩
    exact ⟨fun i ↦ if i ∈ I then x i else y i, fun i ↦ by dsimp only; split_ifs <;> simp, rfl⟩

/-- `HasAPSumsetCover 2 (A : Set ℝ) θ` agrees with canonical `Finset.HasBinarySumDecomp` for all
$1 \le \theta$. -/
theorem hasAPSumsetCover_two_iff_hasBinarySumDecomp (A : Finset ℝ) (θ : ℕ) :
    HasAPSumsetCover 2 (A : Set ℝ) θ ↔ 1 ≤ θ ∧ A.HasBinarySumDecomp θ := by
  rw [hasAPSumsetCover_two_iff, Finset.hasBinarySumDecomp_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, b, -, hA⟩
    exact ⟨a, b, fun z hz ↦
      Finset.mem_coe.mp (by rw [← sumsetCover_pair_eq_binaryPairSumset]; exact hA hz)⟩
  · rintro ⟨x, y, hA⟩
    refine ⟨x, fun i ↦ if x i = y i then x i + 1 else y i,
      fun i ↦ by dsimp only; split_ifs with heq <;> [linarith; exact heq], fun z hz ↦ ?_⟩
    have hz' : z ∈ sumsetCover (fun i ↦ ({x i, y i} : Set ℝ)) := by
      rw [sumsetCover_pair_eq_binaryPairSumset]
      exact hA hz
    rcases hz' with ⟨f, hf, rfl⟩
    refine ⟨f, fun i ↦ ?_, rfl⟩
    rcases hf i with hfx | hfy
    · left; exact hfx
    · by_cases heq : x i = y i
      · left; exact hfy.trans heq.symm
      · right; simp [heq, hfy]

/-- **Agreement with binary-sum complexity**: for every `A : Finset ℝ`,
`pComplexity 2 (A : Set ℝ) = A.binarySumComplexity`. -/
theorem pComplexity_two_eq_binarySumComplexity (A : Finset ℝ) :
    pComplexity 2 (A : Set ℝ) = A.binarySumComplexity := by
  rw [pComplexity_def, Finset.binarySumComplexity_def]
  congr 1
  ext θ
  simp only [Set.mem_ofPred_eq, hasAPSumsetCover_two_iff_hasBinarySumDecomp]
  exact and_congr_left' (Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm)

end CoefficientComplexity

/-! ### Lemma 1: Bounds $\lceil \log_p(|A|) \rceil \le C_p(A) \le |A| - 1$ -/

section ComplexityBounds

private lemma sumsetCover_eq_coe_image_piFinset {θ : ℕ} {S : Fin θ → Set ℝ}
    (hS : ∀ i, (S i).Finite) :
    sumsetCover S =
      (((Fintype.piFinset fun i ↦ (hS i).toFinset).image
        (fun f : Fin θ → ℝ ↦ ∑ i, f i) : Finset ℝ) : Set ℝ) := by
  ext x
  simp [sumsetCover, eq_comm]

/-- If each set $S_i \subseteq \mathbb{R}$ ($i \in \mathrm{Fin}\ \theta$) is finite, then the
sumset $\smallplus_{i=0}^{\theta - 1} S_i$ is finite. -/
theorem finite_sumsetCover {θ : ℕ} {S : Fin θ → Set ℝ} (hS : ∀ i, (S i).Finite) :
    (sumsetCover S).Finite := by
  rw [sumsetCover_eq_coe_image_piFinset hS]
  exact Finset.finite_toSet _

/-- If each set $S_i \subseteq \mathbb{R}$ ($i \in \mathrm{Fin}\ \theta$) is finite of cardinality
at most $p$, then the sumset $\smallplus_{i=0}^{\theta - 1} S_i$ has cardinality at most
$p^{\theta}$. -/
theorem ncard_sumsetCover_le {θ p : ℕ} {S : Fin θ → Set ℝ}
    (hS_fin : ∀ i, (S i).Finite) (hS_card : ∀ i, (S i).ncard ≤ p) :
    (sumsetCover S).ncard ≤ p ^ θ := by
  rw [sumsetCover_eq_coe_image_piFinset hS_fin, Set.ncard_coe_finset]
  calc
    ((Fintype.piFinset fun i ↦ (hS_fin i).toFinset).image
        (fun f : Fin θ → ℝ ↦ ∑ i, f i)).card
        ≤ (Fintype.piFinset fun i ↦ (hS_fin i).toFinset).card := Finset.card_image_le
    _ = ∏ i : Fin θ, (hS_fin i).toFinset.card := Fintype.card_piFinset _
    _ = ∏ i : Fin θ, (S i).ncard := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact (Set.ncard_eq_toFinset_card (S i) (hS_fin i)).symm
    _ ≤ ∏ _i : Fin θ, p := Finset.prod_le_prod fun i _ ↦ hS_card i
    _ = p ^ θ := by simp

/-- Every finite set $A \subseteq \mathbb{R}$ of cardinality $M \ge 2$ admits a $p$-element
arithmetic-progression sumset cover of length $M - 1$ for every $p \ge 2$. -/
theorem hasAPSumsetCover_ncard_sub_one {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p)
    (hA : A.Finite) (hA2 : 2 ≤ A.ncard) :
    HasAPSumsetCover p A (A.ncard - 1) := by
  classical
  let M : ℕ := A.ncard
  have hM2 : 2 ≤ M := hA2
  let F : Finset ℝ := hA.toFinset
  have hF_card : F.card = M := (Set.ncard_eq_toFinset_card A hA).symm
  let e : Fin M ↪o ℝ := F.orderEmbOfFin hF_card
  have hrange_e : Set.range e = A := by
    rw [Finset.range_orderEmbOfFin F hF_card, Set.Finite.coe_toFinset hA]
  let iMax : Fin M := ⟨M - 1, by omega⟩
  let aMax : ℝ := e iMax
  let iLast : Fin (M - 1) := ⟨M - 2, by omega⟩
  let j0 : Fin p := ⟨0, by omega⟩
  let j1 : Fin p := ⟨1, by omega⟩
  let S : Fin (M - 1) → Set ℝ := fun i ↦
    let a_i : ℝ := e ⟨i.1, by omega⟩
    if i.1 < M - 2 then
      Set.range (fun j : Fin p ↦ (a_i - aMax) + (j.1 : ℝ) * (aMax - a_i))
    else
      Set.range (fun j : Fin p ↦ a_i + (j.1 : ℝ) * (aMax - a_i))
  have hd_pos : ∀ i : Fin (M - 1), 0 < aMax - e ⟨i.1, by omega⟩ := fun i ↦
    sub_pos.mpr (e.strictMono (show (⟨i.1, by omega⟩ : Fin M) < iMax from i.isLt))
  have hS_ap : ∀ i : Fin (M - 1), IsArithmeticProgressionOfCard (S i) p := by
    intro i
    dsimp [S]
    split_ifs
    · exact isArithmeticProgressionOfCard_iff.mpr
        ⟨e ⟨i.1, by omega⟩ - aMax, aMax - e ⟨i.1, by omega⟩, hd_pos i, rfl⟩
    · exact isArithmeticProgressionOfCard_iff.mpr
        ⟨e ⟨i.1, by omega⟩, aMax - e ⟨i.1, by omega⟩, hd_pos i, rfl⟩
  have h_zero_mem : ∀ i : Fin (M - 1), i.1 < M - 2 → (0 : ℝ) ∈ S i := by
    intro i hi
    simp only [S, hi, ↓reduceIte, Set.mem_range]
    exact ⟨j1, by dsimp [j1]; push_cast; ring⟩
  have h_diff_mem : ∀ i : Fin (M - 1), i.1 < M - 2 → e ⟨i.1, by omega⟩ - aMax ∈ S i := by
    intro i hi
    simp only [S, hi, ↓reduceIte, Set.mem_range]
    exact ⟨j0, by dsimp [j0]; push_cast; ring⟩
  have h_last0_mem : e ⟨M - 2, by omega⟩ ∈ S iLast := by
    have hnot : ¬ (iLast.1 < M - 2) := by dsimp [iLast]; omega
    simp only [S, hnot, ↓reduceIte, Set.mem_range]
    exact ⟨j0, by dsimp [j0, iLast]; push_cast; ring⟩
  have h_last1_mem : aMax ∈ S iLast := by
    have hnot : ¬ (iLast.1 < M - 2) := by dsimp [iLast]; omega
    simp only [S, hnot, ↓reduceIte, Set.mem_range]
    exact ⟨j1, by dsimp [j1, iLast]; push_cast; ring⟩
  refine ⟨by omega, S, hS_ap, fun x hx ↦ ?_⟩
  rw [← hrange_e] at hx
  rcases hx with ⟨k, rfl⟩
  rw [mem_sumsetCover]
  have hk_cases : k.1 < M - 2 ∨ k.1 = M - 2 ∨ k.1 = M - 1 := by omega
  rcases hk_cases with hk_lt | hk_mid | hk_max
  · let kFin : Fin (M - 1) := ⟨k.1, by omega⟩
    have hk_ne_last : kFin ≠ iLast := fun h ↦ by
      have := congrArg Fin.val h; dsimp [kFin, iLast] at this; omega
    refine ⟨fun i ↦ (if i = kFin then e k - aMax else 0) + (if i = iLast then aMax else 0),
      fun i ↦ ?_, by rw [Finset.sum_add_distrib]; simp⟩
    by_cases hik : i = kFin
    · subst hik; simp only [↓reduceIte, hk_ne_last, add_zero]; exact h_diff_mem kFin hk_lt
    · by_cases hil : i = iLast
      · subst hil; simp only [hik, ↓reduceIte, zero_add]; exact h_last1_mem
      · simp only [hik, hil, ↓reduceIte, add_zero]
        exact h_zero_mem i (by have : i.1 ≠ M - 2 := fun h ↦ hil (Fin.ext h); omega)
  · refine ⟨fun i ↦ if i = iLast then e k else 0, fun i ↦ ?_, by simp⟩
    by_cases hil : i = iLast
    · subst hil; simp only [↓reduceIte]
      have hk_eq : k = ⟨M - 2, by omega⟩ := Fin.ext hk_mid
      rw [hk_eq]
      exact h_last0_mem
    · simp only [hil, ↓reduceIte]
      exact h_zero_mem i (by have : i.1 ≠ M - 2 := fun h ↦ hil (Fin.ext h); omega)
  · refine ⟨fun i ↦ if i = iLast then aMax else 0, fun i ↦ ?_, ?_⟩
    · by_cases hil : i = iLast
      · subst hil; simp only [↓reduceIte]; exact h_last1_mem
      · simp only [hil, ↓reduceIte]
        exact h_zero_mem i (by have : i.1 ≠ M - 2 := fun h ↦ hil (Fin.ext h); omega)
    · have hk_eq : k = iMax := Fin.ext hk_max
      rw [hk_eq]; simp [aMax]

/-- For every $p \ge 2$ and every finite set $A \subseteq \mathbb{R}$, there exists at least one
$\theta \ge 1$ such that `HasAPSumsetCover p A θ`. -/
theorem exists_hasAPSumsetCover {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p) (hA : A.Finite) :
    ∃ θ : ℕ, HasAPSumsetCover p A θ := by
  by_cases hA2 : 2 ≤ A.ncard
  · exact ⟨A.ncard - 1, hasAPSumsetCover_ncard_sub_one hp hA hA2⟩
  · by_cases hne : A.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hA_sub : A ⊆ {a} := (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr ha)
        (by rw [Set.ncard_singleton]; omega) hA).symm.subset
      refine ⟨1, le_rfl, fun _ ↦ Set.range (fun j : Fin p ↦ a + (j.1 : ℝ) * 1),
        fun _ ↦ isArithmeticProgressionOfCard_iff.mpr ⟨a, 1, zero_lt_one, rfl⟩, fun x hx ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp (hA_sub hx), mem_sumsetCover]
      exact ⟨fun _ ↦ a, fun _ ↦ ⟨⟨0, by omega⟩, by norm_num⟩, by simp⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨1, le_rfl, fun _ ↦ Set.range (fun j : Fin p ↦ 0 + (j.1 : ℝ) * 1),
        fun _ ↦ isArithmeticProgressionOfCard_iff.mpr ⟨0, 1, zero_lt_one, rfl⟩,
        Set.empty_subset _⟩

/-- For $p \ge 2$ and any finite set $A \subseteq \mathbb{R}$, `pComplexity p A` attains
`HasAPSumsetCover p A (pComplexity p A)`. -/
theorem hasAPSumsetCover_pComplexity {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p) (hA : A.Finite) :
    HasAPSumsetCover p A (pComplexity p A) :=
  Nat.sInf_mem (s := {θ : ℕ | HasAPSumsetCover p A θ}) (exists_hasAPSumsetCover hp hA)

/-- For $p \ge 2$ and any finite set $A \subseteq \mathbb{R}$, $1 \le C_p(\mathcal{A})$. -/
theorem one_le_pComplexity {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p) (hA : A.Finite) :
    1 ≤ pComplexity p A :=
  (hasAPSumsetCover_pComplexity hp hA).1

/-- Any valid sumset cover length $\theta$ satisfying `HasAPSumsetCover p A θ` bounds
`pComplexity p A` above. -/
theorem pComplexity_le_of_hasAPSumsetCover {p θ : ℕ} {A : Set ℝ}
    (h : HasAPSumsetCover p A θ) : pComplexity p A ≤ θ :=
  Nat.sInf_le h

/-- For $p \ge 2$ and finite $A \subseteq \mathbb{R}$, `pComplexity p A ≤ θ` iff there exists
$\theta' \le \theta$ satisfying `HasAPSumsetCover p A θ'`. -/
theorem pComplexity_le_iff {p θ : ℕ} {A : Set ℝ} (hp : 2 ≤ p) (hA : A.Finite) :
    pComplexity p A ≤ θ ↔ ∃ θ' ≤ θ, HasAPSumsetCover p A θ' :=
  ⟨fun hle ↦ ⟨pComplexity p A, hle, hasAPSumsetCover_pComplexity hp hA⟩,
   fun ⟨_, hθ', hcov⟩ ↦ (pComplexity_le_of_hasAPSumsetCover hcov).trans hθ'⟩

/-- Every arithmetic progression $A \subseteq \mathbb{R}$ of cardinality $p \ge 2$ has
$p$-complexity $C_p(A) = 1$. -/
theorem pComplexity_eq_one_of_isArithmeticProgressionOfCard {p : ℕ} {A : Set ℝ}
    (hp : 2 ≤ p) (hA : IsArithmeticProgressionOfCard A p) :
    pComplexity p A = 1 := by
  refine le_antisymm (pComplexity_le_of_hasAPSumsetCover ⟨le_rfl, fun _ ↦ A, fun _ ↦ hA, ?_⟩)
    (one_le_pComplexity hp hA.finite)
  intro x hx
  exact mem_sumsetCover.mpr ⟨fun _ ↦ x, fun _ ↦ hx, by simp⟩

/-- For $p \ge 2$ and any finite set $A \subseteq \mathbb{R}$, $|A| \le p^{C_p(A)}$. -/
theorem ncard_le_pow_pComplexity {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p) (hA : A.Finite) :
    A.ncard ≤ p ^ pComplexity p A := by
  obtain ⟨-, S, hS_ap, hA_sub⟩ := hasAPSumsetCover_pComplexity hp hA
  exact (Set.ncard_le_ncard hA_sub (finite_sumsetCover fun i ↦ (hS_ap i).finite)).trans
    (ncard_sumsetCover_le (fun i ↦ (hS_ap i).finite) fun i ↦ le_of_eq (hS_ap i).ncard_eq)

/-- **Logarithmic lower bound on $p$-complexity**: for $p \ge 2$ and finite $A \subseteq \mathbb{R}$
with $|A| \ge 2$, $\lceil \log_p(|A|) \rceil \le C_p(A)$. -/
theorem ceil_logb_le_pComplexity {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p) (hA : A.Finite)
    (hA2 : 2 ≤ A.ncard) :
    Nat.ceil (Real.logb (p : ℝ) (A.ncard : ℝ)) ≤ pComplexity p A := by
  rw [Nat.ceil_le]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcard_pos : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (A.ncard : ℝ) ≤ (p : ℝ) ^ (pComplexity p A : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast ncard_le_pow_pComplexity hp hA
  exact (Real.logb_le_iff_le_rpow hp1 hcard_pos).mpr hpow

/-- **Cardinality upper bound on $p$-complexity**: for $p \ge 2$ and finite $A \subseteq \mathbb{R}$
with $|A| \ge 2$, $C_p(A) \le |A| - 1$. -/
theorem pComplexity_le_ncard_sub_one {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p) (hA : A.Finite)
    (hA2 : 2 ≤ A.ncard) :
    pComplexity p A ≤ A.ncard - 1 :=
  pComplexity_le_of_hasAPSumsetCover (hasAPSumsetCover_ncard_sub_one hp hA hA2)

/-- **Lemma 1**: for $p \ge 2$ and any finite set $A \subseteq \mathbb{R}$
of cardinality $|A| \ge 2$, $\lceil \log_p(|A|) \rceil \le C_p(A) \le |A| - 1$. -/
theorem ceil_logb_le_pComplexity_and_le_ncard_sub_one {p : ℕ} {A : Set ℝ} (hp : 2 ≤ p)
    (hA : A.Finite) (hA2 : 2 ≤ A.ncard) :
    Nat.ceil (Real.logb (p : ℝ) (A.ncard : ℝ)) ≤ pComplexity p A ∧
      pComplexity p A ≤ A.ncard - 1 :=
  ⟨ceil_logb_le_pComplexity hp hA hA2, pComplexity_le_ncard_sub_one hp hA hA2⟩

end ComplexityBounds

/-! ### Theorem 3: Universal Encoding Scheme from $p$-Complexity and Binary Comparison -/

section UniversalProtocol

private lemma canRecoverWithinAccess_adjoinOnes_of_affine_sum {B : Set ℝ} {k n ℓ θ : ℕ}
    (P : Protocol B k n ℓ) (w : Fin k → ℝ) (w_comp : Fin θ → Fin k → ℝ)
    (hw_comp : ∀ t j, w_comp t j ∈ B) (scale : Fin θ → ℝ) (shift : ℝ)
    (hw_eq : ∀ j : Fin k, w j = shift + ∑ t : Fin θ, scale t * w_comp t j) :
    CanRecoverWithinAccess (adjoinOnesMatrix P.encodingMatrix) (θ * ℓ + 1) w := by
  classical
  have hrec_each : ∀ t : Fin θ,
      ∃ S₀ : Finset (Fin n), S₀.card ≤ ℓ ∧ ∃ c₀ : Fin n → ℝ,
        ∀ x : Fin k → ℝ, w_comp t ⬝ᵥ x = ∑ r ∈ S₀, c₀ r * (x ᵥ* P.encodingMatrix) r :=
    fun t ↦ canRecoverWithinAccess_iff.mp (P.recover (w_comp t) (hw_comp t))
  choose S_t hS_t_card c_t hrec_t using hrec_each
  let U : Finset (Fin n) := Finset.univ.biUnion S_t
  have hU_card : U.card ≤ θ * ℓ :=
    Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun t _ ↦ hS_t_card t).trans (by simp))
  let S_all : Finset (Fin (n + 1)) := insert (Fin.last n) (U.map Fin.castSuccEmb)
  have hnotMem : Fin.last n ∉ U.map Fin.castSuccEmb := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨r, -, hr⟩
    exact Fin.castSucc_ne_last r hr
  have hS_all_card : S_all.card ≤ θ * ℓ + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map]
    exact Nat.add_le_add_right hU_card 1
  let c_all : Fin (n + 1) → ℝ := fun r ↦
    if h : r.1 < n then
      ∑ t : Fin θ, if (⟨r.1, h⟩ : Fin n) ∈ S_t t then scale t * c_t t ⟨r.1, h⟩ else 0
    else shift
  rw [canRecoverWithinAccess_iff]
  refine ⟨S_all, hS_all_card, c_all, fun x ↦ ?_⟩
  rw [Finset.sum_insert hnotMem, Finset.sum_map]
  have hc_last : c_all (Fin.last n) = shift := by simp [c_all]
  have hc_cast : ∀ r : Fin n, c_all r.castSucc =
      ∑ t : Fin θ, if r ∈ S_t t then scale t * c_t t r else 0 := fun r ↦ by
    simp [c_all, r.isLt]
  rw [hc_last, vecMul_adjoinOnesMatrix_last]
  simp only [Fin.castSuccEmb_apply, hc_cast, vecMul_adjoinOnesMatrix_castSucc]
  have h_exch : (∑ r ∈ U, (∑ t : Fin θ, if r ∈ S_t t then scale t * c_t t r else 0) *
      (x ᵥ* P.encodingMatrix) r) =
      ∑ t : Fin θ, scale t * ∑ r ∈ S_t t, c_t t r * (x ᵥ* P.encodingMatrix) r := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem S_t (Finset.mem_univ t))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ by simp [hr, mul_assoc]
    · intro r _ hr_not; simp [hr_not]
  rw [h_exch]
  have h_each : (∑ t : Fin θ, scale t * ∑ r ∈ S_t t, c_t t r * (x ᵥ* P.encodingMatrix) r) =
      ∑ t : Fin θ, scale t * (w_comp t ⬝ᵥ x) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [← hrec_t t x]
  rw [h_each]
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : (∑ j : Fin k, shift * x j) + ∑ j : Fin k, ∑ t : Fin θ, scale t * (w_comp t j * x j) =
      ∑ j : Fin k, w j * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_eq j, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  simpa [Finset.mul_sum] using hswap.symm

/-- Given odd $p$, an $\mathcal{A}_p$-protocol $P$ of parameters $(k, n, \ell)$, and an
arithmetic-progression sumset cover of $A \subseteq \mathbb{R}$ of length $\theta$,
`Protocol.ofHasAPSumsetCover` builds an $A$-protocol of parameters $(k, n + 1, \theta \ell + 1)$
with encoding matrix `adjoinOnesMatrix P.encodingMatrix`. -/
noncomputable def Protocol.ofHasAPSumsetCover {p k n ℓ θ : ℕ} {A : Set ℝ} (hp : Odd p)
    (hcov : HasAPSumsetCover p A θ) (P : Protocol (coeffSetFp p) k n ℓ) :
    Protocol A k (n + 1) (θ * ℓ + 1) where
  encodingMatrix := adjoinOnesMatrix P.encodingMatrix
  isSystematic := P.isSystematic.adjoinOnes
  recover := by
    classical
    intro w hw
    obtain ⟨-, S_ap, hS_ap, hA_sub⟩ := hcov
    have hdecomp : ∀ j : Fin k, ∃ f : Fin θ → ℝ, (∀ t, f t ∈ S_ap t) ∧ w j = ∑ t, f t :=
      fun j ↦ mem_sumsetCover.mp (hA_sub (hw j))
    choose f hf_mem hf_sum using hdecomp
    have hap : ∀ t : Fin θ, ∃ a d : ℝ, 0 < d ∧ S_ap t =
        Set.range (fun i : Fin p ↦ a + (i.1 : ℝ) * d) :=
      fun t ↦ isArithmeticProgressionOfCard_iff.mp (hS_ap t)
    choose a d _ hSt_eq using hap
    have hidx : ∀ t : Fin θ, ∀ j : Fin k, ∃ i : Fin p, a t + (i.1 : ℝ) * d t = f j t :=
      fun t j ↦ Set.mem_range.mp (hSt_eq t ▸ hf_mem j t)
    choose idx hidx_eq using fun t j ↦ hidx t j
    let w_comp : Fin θ → Fin k → ℝ := fun t j ↦ -(((p - 1 : ℕ) : ℝ) / 2) + ((idx t j).1 : ℝ)
    refine canRecoverWithinAccess_adjoinOnes_of_affine_sum P w w_comp
      (fun t j ↦ coeff_sub_half_mem_coeffSetFp hp (idx t j)) d
      (∑ t : Fin θ, (a t + (((p - 1 : ℕ) : ℝ) / 2) * d t)) fun j ↦ ?_
    rw [hf_sum j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp [w_comp]
    rw [← hidx_eq t j]
    ring

@[simp, grind =]
theorem Protocol.ofHasAPSumsetCover_encodingMatrix {p k n ℓ θ : ℕ} {A : Set ℝ}
    (hp : Odd p) (hcov : HasAPSumsetCover p A θ)
    (P : Protocol (coeffSetFp p) k n ℓ) :
    (P.ofHasAPSumsetCover hp hcov).encodingMatrix = adjoinOnesMatrix P.encodingMatrix := by rfl

/-- **Universal finite-block protocol**: given odd $p > 2$ and an $\mathcal{A}_p$-protocol $P$ of
parameters $(k, n, \ell)$, `adjoinOnesMatrix P.encodingMatrix` recovers every query in $A^k$ for
every finite $A \subseteq \mathbb{R}$ within access budget $C_p(A) \ell + 1$. -/
noncomputable def Protocol.toUniversal {p k n ℓ : ℕ} {A : Set ℝ}
    (hp : Odd p ∧ 2 < p) (hA : A.Finite) (P : Protocol (coeffSetFp p) k n ℓ) :
    Protocol A k (n + 1) (pComplexity p A * ℓ + 1) :=
  P.ofHasAPSumsetCover hp.1 (hasAPSumsetCover_pComplexity (by omega) hA)

@[simp, grind =]
theorem Protocol.toUniversal_encodingMatrix {p k n ℓ : ℕ} {A : Set ℝ}
    (hp : Odd p ∧ 2 < p) (hA : A.Finite) (P : Protocol (coeffSetFp p) k n ℓ) :
    (P.toUniversal hp hA).encodingMatrix = adjoinOnesMatrix P.encodingMatrix := by rfl

/-- **Worst-case universal finite-block protocol**: for odd $p > 2$ and finite $A \subseteq
\mathbb{R}$ with $|A| \ge 2$, `adjoinOnesMatrix P.encodingMatrix` serves as an $A$-protocol within
access budget $(|A| - 1) \ell + 1$. -/
noncomputable def Protocol.toUniversalWorstCase {p k n ℓ : ℕ} {A : Set ℝ}
    (hp : Odd p ∧ 2 < p) (hA : A.Finite) (hA2 : 2 ≤ A.ncard)
    (P : Protocol (coeffSetFp p) k n ℓ) :
    Protocol A k (n + 1) ((A.ncard - 1) * ℓ + 1) :=
  P.ofHasAPSumsetCover hp.1 (hasAPSumsetCover_ncard_sub_one (by omega) hA hA2)

@[simp, grind =]
theorem Protocol.toUniversalWorstCase_encodingMatrix {p k n ℓ : ℕ} {A : Set ℝ}
    (hp : Odd p ∧ 2 < p) (hA : A.Finite) (hA2 : 2 ≤ A.ncard)
    (P : Protocol (coeffSetFp p) k n ℓ) :
    (P.toUniversalWorstCase hp hA hA2).encodingMatrix =
      adjoinOnesMatrix P.encodingMatrix := by rfl

/-- **Universal encoding sequence for Theorem 3 (odd $p > 2$)**: from any $\mathcal{A}_p$-feasible
pair $(\alpha, \beta)$, adjoining one all-ones column produces a single encoding matrix sequence
`M i = adjoinOnesMatrix (P i).encodingMatrix` that is a universal encoding scheme for
$(\alpha, A \mapsto C_p(A)\beta)$ across all finite coefficient sets $A \subseteq \mathbb{R}$. -/
theorem exists_universalEncodingSeq_of_coeffSetFp_of_odd {p : ℕ} (hp : Odd p) (hp2 : 2 < p)
    {α β : ℝ} (hfeas : IsFeasiblePair (coeffSetFp p) α β) :
    ∃ (k n : ℕ → ℕ) (M : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℝ),
      IsUniversalEncodingSeq α (fun A ↦ (pComplexity p A : ℝ) * β) k n M := by
  rcases (isFeasiblePair_iff (coeffSetFp p) α β).mp hfeas with
    ⟨k, n₀, ℓ₀, hk, hP, hn_lim, hℓ_lim⟩
  let P : ∀ i, Protocol (coeffSetFp p) (k i) (n₀ i) (ℓ₀ i) := fun i ↦ Classical.choice (hP i)
  refine ⟨k, fun i ↦ n₀ i + 1, fun i ↦ adjoinOnesMatrix (P i).encodingMatrix, ?_⟩
  rw [isUniversalEncodingSeq_def]
  refine ⟨hk, fun i ↦ (P i).isSystematic.adjoinOnes, tendsto_succ_div_of_tendsto_div hk hn_lim,
    fun A hA ↦ ⟨fun i ↦ pComplexity p A * ℓ₀ i + 1,
      fun i w hw ↦ ((P i).toUniversal ⟨hp, hp2⟩ hA).recover w hw, ?_⟩⟩
  have h_mul : Tendsto (fun i ↦ ((pComplexity p A * ℓ₀ i : ℕ) : ℝ) / (k i : ℝ))
      atTop (nhds ((pComplexity p A : ℝ) * β)) := by
    have h_eq : (fun i ↦ ((pComplexity p A * ℓ₀ i : ℕ) : ℝ) / (k i : ℝ)) =
        fun i ↦ (pComplexity p A : ℝ) * ((ℓ₀ i : ℝ) / (k i : ℝ)) := by
      ext i; push_cast; ring
    rw [h_eq]
    exact hℓ_lim.const_mul (pComplexity p A : ℝ)
  exact tendsto_succ_div_of_tendsto_div hk h_mul

/-- **Theorem 3 (universal scheme statement)**: for prime $p > 2$,
any $\mathcal{A}_p$-feasible pair $(\alpha, \beta)$ yields a universal encoding scheme
`IsUniversalEncodingSeq` achieving $(\alpha, C_p(A)\beta)$ simultaneously for all finite
coefficient sets $A \subseteq \mathbb{R}$. -/
theorem exists_universalEncodingSeq_of_coeffSetFp {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    {α β : ℝ} (hfeas : IsFeasiblePair (coeffSetFp p) α β) :
    ∃ (k n : ℕ → ℕ) (M : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℝ),
      IsUniversalEncodingSeq α (fun A ↦ (pComplexity p A : ℝ) * β) k n M :=
  exists_universalEncodingSeq_of_coeffSetFp_of_odd (hp.odd_of_ne_two (by omega)) hp2 hfeas

/-- For any odd $p > 2$ and any finite set $A \subseteq \mathbb{R}$, if $(\alpha, \beta)$ is
$\mathcal{A}_p$-feasible, then $(\alpha, C_p(A) \beta)$ is $A$-feasible. -/
theorem isFeasiblePair_mul_pComplexity_of_odd {p : ℕ} (hp : Odd p) (hp2 : 2 < p)
    {A : Set ℝ} (hA : A.Finite) {α β : ℝ}
    (hfeas : IsFeasiblePair (coeffSetFp p) α β) :
    IsFeasiblePair A α ((pComplexity p A : ℝ) * β) := by
  obtain ⟨k, n, M, hU⟩ := exists_universalEncodingSeq_of_coeffSetFp_of_odd hp hp2 hfeas
  exact hU.isFeasiblePair hA

/-- **Theorem 3**: for any prime $p > 2$ and any finite set
$A \subseteq \mathbb{R}$, if $(\alpha, \beta)$ is $\mathcal{A}_p$-feasible, then
$(\alpha, C_p(A) \beta)$ is $A$-feasible. -/
theorem isFeasiblePair_mul_pComplexity {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    {A : Set ℝ} (hA : A.Finite) {α β : ℝ}
    (hfeas : IsFeasiblePair (coeffSetFp p) α β) :
    IsFeasiblePair A α ((pComplexity p A : ℝ) * β) :=
  isFeasiblePair_mul_pComplexity_of_odd (hp.odd_of_ne_two (by omega)) hp2 hA hfeas

/-- Worst-case consequence of Lemma 1 and Theorem 3: for prime $p > 2$ and finite $A$ with
$|A| \ge 2$, $(\alpha, C_p(A) \beta)$ is $A$-feasible and $C_p(A) \beta \le (|A| - 1)\beta$. -/
theorem isFeasiblePair_mul_ncard_sub_one {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    {A : Set ℝ} (hA : A.Finite) (hA2 : 2 ≤ A.ncard) {α β : ℝ}
    (hfeas : IsFeasiblePair (coeffSetFp p) α β) :
    IsFeasiblePair A α ((pComplexity p A : ℝ) * β) ∧
      (pComplexity p A : ℝ) * β ≤ ((A.ncard - 1 : ℕ) : ℝ) * β := by
  refine ⟨isFeasiblePair_mul_pComplexity hp hp2 hA hfeas, ?_⟩
  have hβ : 0 ≤ β := nonneg_snd_of_isFeasiblePair hfeas
  have hle : (pComplexity p A : ℝ) ≤ ((A.ncard - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (pComplexity_le_ncard_sub_one (by omega) hA hA2)
  exact mul_le_mul_of_nonneg_right hle hβ

/-- **Binary-sum universal protocol (`p = 2` baseline of Section IV)**: given a `{-1, 1}`-protocol
$P$ with parameters $(k, n, \ell)$ and a length-$\theta$ binary-sum decomposition of
`A : Finset ℝ`, `adjoinOnesMatrix P.encodingMatrix` gives an $A$-protocol of parameters
$(k, n + 1, \theta \ell + 1)$. -/
noncomputable def Protocol.ofHasBinarySumDecomp {k n ℓ θ : ℕ} {A : Finset ℝ}
    (hcov : A.HasBinarySumDecomp θ) (P : Protocol ({-1, 1} : Set ℝ) k n ℓ) :
    Protocol (A : Set ℝ) k (n + 1) (θ * ℓ + 1) where
  encodingMatrix := adjoinOnesMatrix P.encodingMatrix
  isSystematic := P.isSystematic.adjoinOnes
  recover := by
    classical
    intro w hw
    obtain ⟨x, y, hsub⟩ := hcov
    have hmem : ∀ j : Fin k, w j ∈ sumsetCover (fun i ↦ ({x i, y i} : Set ℝ)) := fun j ↦ by
      rw [sumsetCover_pair_eq_binaryPairSumset]; exact hsub (hw j)
    choose f hf_mem hf_sum using hmem
    let w_comp : Fin θ → Fin k → ℝ := fun t j ↦ if f j t = x t then 1 else -1
    refine canRecoverWithinAccess_adjoinOnes_of_affine_sum P w w_comp
      (fun t j ↦ by dsimp [w_comp]; split_ifs <;> simp)
      (fun t ↦ (x t - y t) / 2) (∑ t : Fin θ, (x t + y t) / 2) fun j ↦ ?_
    rw [hf_sum j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hcases : f j t = x t ∨ f j t = y t := by simpa using hf_mem j t
    rcases hcases with hfx | hfy <;> by_cases hxy : f j t = x t <;>
      simp only [w_comp, hxy, ↓reduceIte] <;> [linarith; contradiction; linarith; linarith]

/-- Universal scaling at $p = 2$ (Section II-C / IV cited property): if $(\alpha, \beta)$ is
$\{-1, 1\}$-feasible, then $(\alpha, C_2(A) \beta)$ is $A$-feasible for every `A : Finset ℝ`
via one shared universal encoding scheme. -/
theorem isFeasiblePair_mul_pComplexity_two_of_pmOne (A : Finset ℝ) {α β : ℝ}
    (hfeas : IsFeasiblePair ({-1, 1} : Set ℝ) α β) :
    IsFeasiblePair (A : Set ℝ) α ((pComplexity 2 (A : Set ℝ) : ℝ) * β) := by
  have hcov : A.HasBinarySumDecomp (pComplexity 2 (A : Set ℝ)) := by
    rw [pComplexity_two_eq_binarySumComplexity]
    exact Finset.hasBinarySumDecomp_binarySumComplexity A
  rcases (isFeasiblePair_iff ({-1, 1} : Set ℝ) α β).mp hfeas with
    ⟨k, n, ℓ, hk, hP, hn_lim, hℓ_lim⟩
  rw [isFeasiblePair_iff]
  refine ⟨k, fun i ↦ n i + 1, fun i ↦ pComplexity 2 (A : Set ℝ) * ℓ i + 1, hk,
    fun i ↦ ⟨(Classical.choice (hP i)).ofHasBinarySumDecomp hcov⟩,
    tendsto_succ_div_of_tendsto_div hk hn_lim, ?_⟩
  have h_mul : Tendsto (fun i ↦ ((pComplexity 2 (A : Set ℝ) * ℓ i : ℕ) : ℝ) / (k i : ℝ))
      atTop (nhds ((pComplexity 2 (A : Set ℝ) : ℝ) * β)) := by
    have h_eq : (fun i ↦ ((pComplexity 2 (A : Set ℝ) * ℓ i : ℕ) : ℝ) / (k i : ℝ)) =
        fun i ↦ (pComplexity 2 (A : Set ℝ) : ℝ) * ((ℓ i : ℝ) / (k i : ℝ)) := by
      ext i; push_cast; ring
    rw [h_eq]
    exact hℓ_lim.const_mul (pComplexity 2 (A : Set ℝ) : ℝ)
  exact tendsto_succ_div_of_tendsto_div hk h_mul

end UniversalProtocol

/-! ### Explicit $p$-Complexity Evaluations (Example 2 & Section IV) -/

section ComplexityExamples

/-- The nine-element benchmark coefficient set $\{0, 1, 2, 3, 4, 5, 6, 7, 8\} \subseteq
\mathbb{R}$. -/
def rangeNineSet : Set ℝ :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8}

/-- Definitional expansion of `rangeNineSet`. -/
theorem rangeNineSet_def :
    rangeNineSet = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Set ℝ) := by rfl

/-- The nine-element benchmark coefficient set $\{0, 1, 2, 3, 4, 5, 6, 7, 9\} \subseteq
\mathbb{R}$. -/
def skipEightNineSet : Set ℝ :=
  {0, 1, 2, 3, 4, 5, 6, 7, 9}

/-- Definitional expansion of `skipEightNineSet`. -/
theorem skipEightNineSet_def :
    skipEightNineSet = ({0, 1, 2, 3, 4, 5, 6, 7, 9} : Set ℝ) := by rfl

private lemma rangeNineSet_eq_coe_image :
    rangeNineSet =
      (((({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ).image
        (Nat.cast : ℕ → ℝ)) : Finset ℝ) : Set ℝ) := by
  ext x; simp [rangeNineSet]

private lemma skipEightNineSet_eq_coe_image :
    skipEightNineSet =
      (((({0, 1, 2, 3, 4, 5, 6, 7, 9} : Finset ℕ).image
        (Nat.cast : ℕ → ℝ)) : Finset ℝ) : Set ℝ) := by
  ext x; simp [skipEightNineSet]

/-- The benchmark coefficient set `rangeNineSet` is finite. -/
theorem finite_rangeNineSet : rangeNineSet.Finite := by
  rw [rangeNineSet_eq_coe_image]; exact Finset.finite_toSet _

/-- The benchmark coefficient set `rangeNineSet` has cardinality $9$. -/
@[simp]
theorem ncard_rangeNineSet : rangeNineSet.ncard = 9 := by
  rw [rangeNineSet_eq_coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Nat.cast_injective]
  decide

/-- The benchmark coefficient set `skipEightNineSet` is finite. -/
theorem finite_skipEightNineSet : skipEightNineSet.Finite := by
  rw [skipEightNineSet_eq_coe_image]; exact Finset.finite_toSet _

/-- The benchmark coefficient set `skipEightNineSet` has cardinality $9$. -/
@[simp]
theorem ncard_skipEightNineSet : skipEightNineSet.ncard = 9 := by
  rw [skipEightNineSet_eq_coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Nat.cast_injective]
  decide

private def apZeroSet (p : ℕ) (d : ℝ) : Set ℝ :=
  Set.range (fun i : Fin p ↦ (0 : ℝ) + (i.1 : ℝ) * d)

private lemma isArithmeticProgressionOfCard_apZeroSet (p : ℕ) {d : ℝ} (hd : 0 < d) :
    IsArithmeticProgressionOfCard (apZeroSet p d) p :=
  isArithmeticProgressionOfCard_iff.mpr ⟨0, d, hd, rfl⟩

private lemma zero_mem_apZeroSet {p : ℕ} [NeZero p] (d : ℝ) : (0 : ℝ) ∈ apZeroSet p d :=
  ⟨0, by simp⟩

private lemma one_mul_mem_apZeroSet {p : ℕ} (hp : 2 ≤ p) (d : ℝ) : d ∈ apZeroSet p d :=
  ⟨⟨1, by omega⟩, by push_cast; ring⟩

private lemma two_mul_mem_apZeroSet {p : ℕ} (hp : 3 ≤ p) (d : ℝ) : 2 * d ∈ apZeroSet p d :=
  ⟨⟨2, by omega⟩, by push_cast; ring⟩

private lemma mem_sumsetCover_two {S₀ S₁ : Set ℝ} {x₀ x₁ x : ℝ}
    (h₀ : x₀ ∈ S₀) (h₁ : x₁ ∈ S₁) (hx : x = x₀ + x₁) :
    x ∈ sumsetCover (![S₀, S₁] : Fin 2 → Set ℝ) := by
  refine mem_sumsetCover.mpr ⟨![x₀, x₁], ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_two] using hx

private lemma mem_sumsetCover_three {S₀ S₁ S₂ : Set ℝ} {x₀ x₁ x₂ x : ℝ}
    (h₀ : x₀ ∈ S₀) (h₁ : x₁ ∈ S₁) (h₂ : x₂ ∈ S₂) (hx : x = x₀ + x₁ + x₂) :
    x ∈ sumsetCover (![S₀, S₁, S₂] : Fin 3 → Set ℝ) := by
  refine mem_sumsetCover.mpr ⟨![x₀, x₁, x₂], ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · simpa [Fin.sum_univ_three, add_assoc] using hx

private lemma mem_sumsetCover_four {S₀ S₁ S₂ S₃ : Set ℝ} {x₀ x₁ x₂ x₃ x : ℝ}
    (h₀ : x₀ ∈ S₀) (h₁ : x₁ ∈ S₁) (h₂ : x₂ ∈ S₂) (h₃ : x₃ ∈ S₃)
    (hx : x = x₀ + x₁ + x₂ + x₃) :
    x ∈ sumsetCover (![S₀, S₁, S₂, S₃] : Fin 4 → Set ℝ) := by
  refine mem_sumsetCover.mpr ⟨![x₀, x₁, x₂, x₃], ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · rw [Fin.sum_univ_four]; simpa [add_assoc] using hx

/-- **Example 2 (part 1)**: $C_3(\{0, 1, 2, 3, 4, 5, 6, 7, 8\}) = 2$. -/
theorem pComplexity_three_rangeNineSet :
    pComplexity 3 rangeNineSet = 2 := by
  have h_le : pComplexity 3 rangeNineSet ≤ 2 := by
    refine pComplexity_le_of_hasAPSumsetCover
      ⟨by decide, ![apZeroSet 3 1, apZeroSet 3 3], ?_, ?_⟩
    · intro i; fin_cases i <;> exact isArithmeticProgressionOfCard_apZeroSet 3 (by norm_num)
    · have h0_1 : (0 : ℝ) ∈ apZeroSet 3 1 := zero_mem_apZeroSet 1
      have h1_1 : (1 : ℝ) ∈ apZeroSet 3 1 := one_mul_mem_apZeroSet (by decide) 1
      have h2_1 : (2 : ℝ) ∈ apZeroSet 3 1 := by
        simpa using two_mul_mem_apZeroSet (by decide) (1 : ℝ)
      have h0_3 : (0 : ℝ) ∈ apZeroSet 3 3 := zero_mem_apZeroSet 3
      have h3_3 : (3 : ℝ) ∈ apZeroSet 3 3 := one_mul_mem_apZeroSet (by decide) 3
      have h6_3 : (6 : ℝ) ∈ apZeroSet 3 3 := by
        simpa [(by norm_num : (2 : ℝ) * 3 = 6)] using two_mul_mem_apZeroSet (by decide) (3 : ℝ)
      intro x hx
      simp only [rangeNineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_sumsetCover_two h0_1 h0_3 (by norm_num)
      · exact mem_sumsetCover_two h1_1 h0_3 (by norm_num)
      · exact mem_sumsetCover_two h2_1 h0_3 (by norm_num)
      · exact mem_sumsetCover_two h0_1 h3_3 (by norm_num)
      · exact mem_sumsetCover_two h1_1 h3_3 (by norm_num)
      · exact mem_sumsetCover_two h2_1 h3_3 (by norm_num)
      · exact mem_sumsetCover_two h0_1 h6_3 (by norm_num)
      · exact mem_sumsetCover_two h1_1 h6_3 (by norm_num)
      · exact mem_sumsetCover_two h2_1 h6_3 (by norm_num)
  have h_pow : 9 ≤ 3 ^ pComplexity 3 rangeNineSet := by
    simpa [ncard_rangeNineSet] using
      ncard_le_pow_pComplexity (by decide : 2 ≤ 3) finite_rangeNineSet
  by_contra hne
  have hle1 : pComplexity 3 rangeNineSet = 0 ∨ pComplexity 3 rangeNineSet = 1 := by omega
  rcases hle1 with h | h <;> rw [h] at h_pow <;> norm_num at h_pow

/-- **Example 2 (part 2)**:
$C_3(\{0, 1, 2, 3, 4, 5, 6, 7, 9\}) \le 3$. -/
theorem pComplexity_three_skipEightNineSet_le :
    pComplexity 3 skipEightNineSet ≤ 3 := by
  refine pComplexity_le_of_hasAPSumsetCover
    ⟨by decide, ![apZeroSet 3 1, apZeroSet 3 3, apZeroSet 3 9], ?_, ?_⟩
  · intro i; fin_cases i <;> exact isArithmeticProgressionOfCard_apZeroSet 3 (by norm_num)
  · have h0_1 : (0 : ℝ) ∈ apZeroSet 3 1 := zero_mem_apZeroSet 1
    have h1_1 : (1 : ℝ) ∈ apZeroSet 3 1 := one_mul_mem_apZeroSet (by decide) 1
    have h2_1 : (2 : ℝ) ∈ apZeroSet 3 1 := by
      simpa using two_mul_mem_apZeroSet (by decide) (1 : ℝ)
    have h0_3 : (0 : ℝ) ∈ apZeroSet 3 3 := zero_mem_apZeroSet 3
    have h3_3 : (3 : ℝ) ∈ apZeroSet 3 3 := one_mul_mem_apZeroSet (by decide) 3
    have h6_3 : (6 : ℝ) ∈ apZeroSet 3 3 := by
      simpa [(by norm_num : (2 : ℝ) * 3 = 6)] using two_mul_mem_apZeroSet (by decide) (3 : ℝ)
    have h0_9 : (0 : ℝ) ∈ apZeroSet 3 9 := zero_mem_apZeroSet 9
    have h9_9 : (9 : ℝ) ∈ apZeroSet 3 9 := one_mul_mem_apZeroSet (by decide) 9
    intro x hx
    simp only [skipEightNineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_sumsetCover_three h0_1 h0_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h1_1 h0_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h2_1 h0_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h0_1 h3_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h1_1 h3_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h2_1 h3_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h0_1 h6_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h1_1 h6_3 h0_9 (by norm_num)
    · exact mem_sumsetCover_three h0_1 h0_3 h9_9 (by norm_num)

/-- **Two-valued complexity of $\{0, \pm 1\}$** (Section IV): $C_2(\mathcal{A}_3) = 2$. -/
theorem pComplexity_two_coeffSetFp_three :
    pComplexity 2 (coeffSetFp 3) = 2 := by
  have hcard : (coeffSetFp 3).ncard = 3 := ncard_coeffSetFp (by decide : Odd 3)
  have h_le : pComplexity 2 (coeffSetFp 3) ≤ 2 := by
    have h := pComplexity_le_ncard_sub_one (by decide : 2 ≤ 2) (finite_coeffSetFp 3) (by omega)
    omega
  have h_pow : 3 ≤ 2 ^ pComplexity 2 (coeffSetFp 3) := by
    simpa [hcard] using ncard_le_pow_pComplexity (by decide : 2 ≤ 2) (finite_coeffSetFp 3)
  by_contra hne
  have hle1 : pComplexity 2 (coeffSetFp 3) = 0 ∨ pComplexity 2 (coeffSetFp 3) = 1 := by omega
  rcases hle1 with h | h <;> rw [h] at h_pow <;> norm_num at h_pow

/-- **Two-valued complexity of $\{0, \dots, 8\}$** (Section IV):
$C_2(\{0, 1, 2, 3, 4, 5, 6, 7, 8\}) = 4$. -/
theorem pComplexity_two_rangeNineSet :
    pComplexity 2 rangeNineSet = 4 := by
  have h_le : pComplexity 2 rangeNineSet ≤ 4 := by
    refine pComplexity_le_of_hasAPSumsetCover
      ⟨by decide, ![apZeroSet 2 1, apZeroSet 2 2, apZeroSet 2 4, apZeroSet 2 1], ?_, ?_⟩
    · intro i; fin_cases i <;> exact isArithmeticProgressionOfCard_apZeroSet 2 (by norm_num)
    · have h0_1 : (0 : ℝ) ∈ apZeroSet 2 1 := zero_mem_apZeroSet 1
      have h1_1 : (1 : ℝ) ∈ apZeroSet 2 1 := one_mul_mem_apZeroSet (by decide) 1
      have h0_2 : (0 : ℝ) ∈ apZeroSet 2 2 := zero_mem_apZeroSet 2
      have h2_2 : (2 : ℝ) ∈ apZeroSet 2 2 := one_mul_mem_apZeroSet (by decide) 2
      have h0_4 : (0 : ℝ) ∈ apZeroSet 2 4 := zero_mem_apZeroSet 4
      have h4_4 : (4 : ℝ) ∈ apZeroSet 2 4 := one_mul_mem_apZeroSet (by decide) 4
      intro x hx
      simp only [rangeNineSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_sumsetCover_four h0_1 h0_2 h0_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h1_1 h0_2 h0_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h0_1 h2_2 h0_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h1_1 h2_2 h0_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h0_1 h0_2 h4_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h1_1 h0_2 h4_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h0_1 h2_2 h4_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h1_1 h2_2 h4_4 h0_1 (by norm_num)
      · exact mem_sumsetCover_four h1_1 h2_2 h4_4 h1_1 (by norm_num)
  have h_pow : 9 ≤ 2 ^ pComplexity 2 rangeNineSet := by
    simpa [ncard_rangeNineSet] using
      ncard_le_pow_pComplexity (by decide : 2 ≤ 2) finite_rangeNineSet
  by_contra hne
  have hle3 : pComplexity 2 rangeNineSet = 0 ∨ pComplexity 2 rangeNineSet = 1 ∨
      pComplexity 2 rangeNineSet = 2 ∨ pComplexity 2 rangeNineSet = 3 := by omega
  rcases hle3 with h | h | h | h <;> rw [h] at h_pow <;> norm_num at h_pow

/-- **Section IV universal $\{0, \dots, 8\}$ scaling from ternary protocols**: since
$C_3(\{0, \dots, 8\}) = 2$, any $\{0, 1, -1\}$-feasible pair $(\alpha, \beta)$ yields the
$\{0, \dots, 8\}$-feasible pair $(\alpha, 2\beta)$ using one shared universal encoding matrix. -/
theorem isFeasiblePair_rangeNineSet_of_ternary {α β : ℝ}
    (hfeas : IsFeasiblePair ({0, 1, -1} : Set ℝ) α β) :
    IsFeasiblePair rangeNineSet α (2 * β) := by
  rw [← coeffSetFp_three] at hfeas
  have h := isFeasiblePair_mul_pComplexity Nat.prime_three (by decide) finite_rangeNineSet hfeas
  rwa [pComplexity_three_rangeNineSet, Nat.cast_ofNat] at h

end ComplexityExamples

end Papers.arxiv_2405_05845
