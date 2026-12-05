module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, Andrey Kupavskii,
   "Intersection Problems and a Correlation Inequality for Integer Sequences", arXiv:2408.08221,
   https://arxiv.org/abs/2408.08221, DOI: https://doi.org/10.1137/24m168550x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.WeightedIntersection.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2408_08221.Correlation
public import Papers.arxiv_2408_08221.Defs

import PaperLib.Probability.Concentration.UniformSubset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Alphabet Case ($s \ge 3$): Concentration and Weighted Exact Bound

This module formalizes Section 4 (*The general case*, lines 215–264) of Peter Frankl and Andrey
Kupavskii (*Intersection Problems and a Correlation Inequality for Integer Sequences*,
`arXiv:2408.08221`, CC BY 4.0). All results are proved under standard Lean axioms.

- **Threshold construction `ℒ(X)` (`lFamily`) and concentration**: defines `lFamily`, proves its
  `(t, 0, ..., 0)`-intersection property and exact binomial size formula, establishes an
  unconditional finite-sample Hoeffding bound `exp (-|X| (s - 2)^2 / (2 s^2))`, deduces that
  `|ℒ(X)| / s^n → 0` when `|X| > (1 / s + ε) n`, and states the repaired conditional
  `exp (-2 ε^2 n / s^2)` tail inequality.
- **Coordinate projection `𝒫_i(𝒢)` (`letterSupportFamily`)**: projects word families onto `2^[n]`,
  transfers `t`-intersection, equates `|𝒢| / s^n` to `μ_{1/s}(𝒫_i(𝒢))` under `{i}`-completeness,
  and bounds `pMax n s t` above by `∏ i, weightedTInterMax n (t i) (1 / s)` via Filmus's
  weighted complete $t$-intersection theorem.
- **Repaired general exact theorem**: constructs the product Ahlswede–Khachatrian family
  `prodAkWordFamily` on disjoint coordinate blocks of sizes `t_i + 2 r_i`, proves the exact
  equality `pMax n s t = ∏ i, weightedTInterMax n (t i) (1 / s)` under the clamped shift-sum
  condition `∑ i, (t i + 2 * akShiftIdx s (t i)) ≤ n`, and derives the repaired sufficient
  linear condition `∑ i, (t i : ℝ) ≤ ((s : ℝ) - 2) / s * n`.

## Main declarations

- `Papers.arxiv_2408_08221.lFamily`, `Papers.arxiv_2408_08221.isWordTIntersecting_lFamily`,
  `Papers.arxiv_2408_08221.card_lFamily_eq_sum`: threshold construction `ℒ(X)` and exact size.
- `Papers.arxiv_2408_08221.card_lFamily_div_pow_le_exp`,
  `Papers.arxiv_2408_08221.tendsto_card_lFamily_div_pow_zero`,
  `Papers.arxiv_2408_08221.card_lFamily_div_pow_le_exp_eps`,
  `Papers.arxiv_2408_08221.card_lFamily_div_pow_le_exp_eps_of_le`:
  repaired Hoeffding concentration bounds and asymptotic decay.
- `Papers.arxiv_2408_08221.letterSupportFamily`,
  `Papers.arxiv_2408_08221.isTIntersecting_letterSupportFamily`,
  `Papers.arxiv_2408_08221.card_div_pow_eq_pBiasedMeasure_letterSupportFamily`,
  `Papers.arxiv_2408_08221.pMax_single_le_weightedTInterMax`,
  `Papers.arxiv_2408_08221.pMax_le_prod_weightedTInterMax`,
  `Papers.arxiv_2408_08221.card_div_pow_le_prod_weightedTInterMax`:
  coordinate projection and Filmus-based product upper bound.
- `Papers.arxiv_2408_08221.sum_add_two_mul_akShiftIdx_le_of_sum_le`,
  `Papers.arxiv_2408_08221.prodAkWordFamily`,
  `Papers.arxiv_2408_08221.isWordTIntersecting_prodAkWordFamily`,
  `Papers.arxiv_2408_08221.card_div_pow_prodAkWordFamily`,
  `Papers.arxiv_2408_08221.pMax_eq_prod_weightedTInterMax`,
  `Papers.arxiv_2408_08221.card_div_pow_eq_prod_weightedTInterMax_of_max`,
  `Papers.arxiv_2408_08221.pMax_eq_prod_weightedTInterMax_of_sum_le`,
  `Papers.arxiv_2408_08221.card_div_pow_eq_prod_weightedTInterMax_of_sum_le`:
  repaired exact weighted density theorem and product Ahlswede–Khachatrian lower bound.
- `Papers.arxiv_2408_08221.exists_weighted_general_witness`:
  intended-domain non-vacuity and non-dictator witness at `s = 3`, `n = 9`, `t = ![3, 0, 0]`.

## Source correspondence

From `main.tex` (Section 4, *The general case*, lines 215–264):

- Lines 218–220 (`ℒ(X)` construction and Chernoff/Hoeffding concentration): `lFamily`,
  `isWordTIntersecting_lFamily`, `card_lFamily_eq_sum`, `card_lFamily_div_pow_le_exp`,
  `tendsto_card_lFamily_div_pow_zero_of_linear`, `tendsto_card_lFamily_div_pow_zero`,
  `card_lFamily_div_pow_le_exp_eps`, `card_lFamily_div_pow_le_exp_eps_of_le`.
- Lines 223–235 (`\eqref{eq8}` and `\label{thmold4}`): `Finset.akFamily`, `Finset.akMeasure`,
  `Finset.weightedTInterMax`, `Finset.weightedTInterMax_eq_akMeasure_of_le`,
  `Finset.weightedTInterMax_eq_akMeasure_half_le`, and
  `Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting_fin` in
  `PaperLib.Combinatorics.SetFamily.WeightedIntersection.Defs` and
  `PaperLib.Combinatorics.SetFamily.WeightedIntersection.Basic`.
- Lines 237–240 (`\eqref{eq9}` and ground-set stabilization of `w(n, t, 1 / s)`):
  `Finset.akShiftIdx`, `Finset.akShiftIdx_le_iff`, `Finset.akShiftIdx_spec`,
  `Finset.weightedTInterMax_inv_nat_eq_akMeasure`, and
  `Finset.weightedTInterMax_inv_nat_congr` in
  `PaperLib.Combinatorics.SetFamily.WeightedIntersection.Defs`.
- Lines 247–249 (`𝒫_i(𝒢)` coordinate projection and `$p$-biased` density identity):
  `letterSupportFamily`, `isTIntersecting_letterSupportFamily`,
  `card_div_pow_eq_pBiasedMeasure_letterSupportFamily`, `pMax_single_le_weightedTInterMax`,
  `pMax_le_prod_weightedTInterMax`, `card_div_pow_le_prod_weightedTInterMax`.
- Lines 252–264 (`\label{thmmain2}` and product Ahlswede–Khachatrian lower-bound construction):
  `sum_add_two_mul_akShiftIdx_le_of_sum_le`, `prodAkWordFamily`,
  `isWordTIntersecting_prodAkWordFamily`, `card_div_pow_prodAkWordFamily_eq_prod_akMeasure`,
  `card_div_pow_prodAkWordFamily`, `pMax_eq_prod_weightedTInterMax`,
  `card_div_pow_eq_prod_weightedTInterMax_of_max`, `pMax_eq_prod_weightedTInterMax_of_sum_le`,
  `card_div_pow_eq_prod_weightedTInterMax_of_sum_le`, `exists_weighted_general_witness`.

## Formalization Notes

Two Section 4 statement discrepancies in `main.tex` are documented
in `README.md#formalization-notes` and accompanied by counterexamples in
`Papers.arxiv_2408_08221.ErrataProofs` (`ErrataProofs.lean`):

- In `\label{thmmain2}` (`main.tex` lines 252–255), the shift index `r_i` is clamped at `0` via
  `Finset.akShiftIdx s (t i) = Int.toNat (max 0 ⌈(t_i - s + 1) / (s - 2)⌉)` so negative ceiling
  values for `t_i < s - 1` cannot cancel positive shifts, and the parenthetical linear condition is
  stated in the sharp form `∑ i, t_i ≤ ((s - 2) / s) n` (`sum_add_two_mul_akShiftIdx_le_of_sum_le`).
- On `main.tex` line 220, the unconditional finite-sample Hoeffding upper bound for
  `|ℒ(X)| / s^n` is `exp (-|X| (s - 2)^2 / (2 s^2))` (`card_lFamily_div_pow_le_exp`), while the
  displayed bound `exp (-2 ε^2 n / s^2)` holds under the variance condition
  `2 ε^2 n ≤ |X| (s - 2)^2 / 2` (`card_lFamily_div_pow_le_exp_eps`, in particular whenever
  `0 ≤ ε ≤ (s - 2) / (2 √s)` and `|X| ≥ (1 / s + ε) n`).
-/

@[expose] public section

namespace Papers.arxiv_2408_08221

open Finset

/-! ### 1. Threshold construction `ℒ(X)` and exact binomial count -/

section LFamily

/-- Threshold family `ℒ(X)` of words in `[s]^n` taking letter `0` at least `(#X + t) / 2` times on
`X`. -/
def lFamily {n s : ℕ} (hs : 0 < s) (X : Finset (Fin n)) (t : ℕ) : Finset (Fin n → Fin s) :=
  Finset.univ.filter fun y ↦ X.card + t ≤ 2 * #(X.filter fun j ↦ y j = ⟨0, hs⟩)

/-- Definitional unfolding of `lFamily`. -/
theorem lFamily_def {n s : ℕ} (hs : 0 < s) (X : Finset (Fin n)) (t : ℕ) :
    lFamily hs X t =
      Finset.univ.filter fun y ↦ X.card + t ≤ 2 * #(X.filter fun j ↦ y j = ⟨0, hs⟩) := rfl

/-- Membership characterization for `lFamily`. -/
@[simp, grind =] theorem mem_lFamily {n s : ℕ} {hs : 0 < s} {X : Finset (Fin n)} {t : ℕ}
    {y : Fin n → Fin s} :
    y ∈ lFamily hs X t ↔ X.card + t ≤ 2 * #(X.filter fun j ↦ y j = ⟨0, hs⟩) := by
  simp [lFamily_def]

/-- Real-division membership characterization for `lFamily`. -/
theorem mem_lFamily_real_iff {n s : ℕ} {hs : 0 < s} {X : Finset (Fin n)} {t : ℕ}
    {y : Fin n → Fin s} :
    y ∈ lFamily hs X t ↔
      ((X.card : ℝ) + (t : ℝ)) / 2 ≤ (#(X.filter fun j ↦ y j = ⟨0, hs⟩) : ℝ) := by
  rw [mem_lFamily, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  rw [mul_comm (#(X.filter fun j ↦ y j = ⟨0, hs⟩) : ℝ) 2]
  exact_mod_cast Iff.rfl

/-- `lFamily hs X t` is `(t, 0, ..., 0)`-intersecting. -/
theorem isWordTIntersecting_lFamily {n s : ℕ} (hs : 0 < s) (X : Finset (Fin n)) (t : ℕ) :
    IsWordTIntersecting (Pi.single ⟨0, hs⟩ t) (lFamily hs X t : Set (Fin n → Fin s)) := by
  classical
  rw [isWordTIntersecting_iff]
  intro y hy z hz a
  rw [mem_coe, mem_lFamily] at hy hz
  by_cases ha : a = ⟨0, hs⟩
  · subst ha
    rw [Pi.single_eq_same]
    let Ay := X.filter fun j ↦ y j = ⟨0, hs⟩
    let Az := X.filter fun j ↦ z j = ⟨0, hs⟩
    have hunion : Ay ∪ Az ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
    have hcu := card_union_add_card_inter Ay Az
    have hle : #(Ay ∪ Az) ≤ X.card := card_le_card hunion
    have hinter : Ay ∩ Az ⊆ coordLetterSet y ⟨0, hs⟩ ∩ coordLetterSet z ⟨0, hs⟩ := by
      intro j hj
      obtain ⟨hjy, hjz⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨mem_coordLetterSet.mpr (mem_filter.mp hjy).2,
        mem_coordLetterSet.mpr (mem_filter.mp hjz).2⟩
    have hinter_le : #(Ay ∩ Az) ≤ #(coordLetterSet y ⟨0, hs⟩ ∩ coordLetterSet z ⟨0, hs⟩) :=
      card_le_card hinter
    dsimp only [Ay, Az] at hcu hle hinter_le
    omega
  · rw [Pi.single_eq_of_ne ha]
    exact Nat.zero_le _

private lemma card_filter_eq_letterSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (i : Fin s) (X S : Finset ι) (hSX : S ⊆ X) :
    #(Finset.univ.filter fun y : ι → Fin s ↦ (X.filter fun j ↦ y j = i) = S) =
      s ^ (Fintype.card ι - X.card) * (s - 1) ^ (X.card - #S) := by
  classical
  let e :
      {y : ι → Fin s // (X.filter fun j ↦ y j = i) = S} ≃
        ((↥(Xᶜ) → Fin s) × (↥(X \ S) → {a : Fin s // a ≠ i})) :=
    { toFun := fun ⟨y, hy⟩ ↦
        (fun j ↦ y j.1, fun j ↦ ⟨y j.1, fun hEq ↦ by
          have hjmem : j.1 ∈ X.filter fun k ↦ y k = i :=
            mem_filter.mpr ⟨(mem_sdiff.mp j.2).1, hEq⟩
          rw [hy] at hjmem
          exact (mem_sdiff.mp j.2).2 hjmem⟩)
      invFun := fun ⟨u, v⟩ ↦
        ⟨fun j ↦ if hjX : j ∈ X then
            if hjS : j ∈ S then i else (v ⟨j, mem_sdiff.mpr ⟨hjX, hjS⟩⟩).1
          else u ⟨j, mem_compl.mpr hjX⟩, by
          ext j
          simp only [mem_filter]
          by_cases hjX : j ∈ X
          · by_cases hjS : j ∈ S
            · simp [hjX, hjS]
            · simp [hjX, hjS, (v ⟨j, mem_sdiff.mpr ⟨hjX, hjS⟩⟩).2]
          · exact ⟨fun h ↦ (hjX h.1).elim, fun hjS ↦ (hjX (hSX hjS)).elim⟩⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        refine Subtype.ext (funext fun j ↦ ?_); dsimp only
        by_cases hjX : j ∈ X
        · by_cases hjS : j ∈ S
          · have hjmem : j ∈ X.filter fun k ↦ y k = i := hy ▸ hjS
            split_ifs
            exact (mem_filter.mp hjmem).2.symm
          · simp [hjX, hjS]
        · simp [hjX]
      right_inv := fun ⟨u, v⟩ ↦ by
        refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ Subtype.ext ?_)
        · simp [mem_compl.mp hj]
        · simp [(mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2] }
  have hcard_eq : #(Finset.univ.filter fun y : ι → Fin s ↦ (X.filter fun j ↦ y j = i) = S) =
      Fintype.card {y : ι → Fin s // (X.filter fun j ↦ y j = i) = S} :=
    (Fintype.card_of_subtype _ fun _ ↦ by simp only [mem_filter, mem_univ, true_and]).symm
  rw [hcard_eq, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_fin, card_compl, card_sdiff_of_subset hSX]
  have hne_card : Fintype.card {a : Fin s // a ≠ i} = s - 1 := by
    rw [Fintype.card_of_subtype (Finset.univ.erase i) (fun _ ↦ by simp)]
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [hne_card]

private lemma card_filter_le_letterSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℕ} (i : Fin s) (X : Finset ι) (m : ℕ) :
    #(Finset.univ.filter fun y : ι → Fin s ↦ m ≤ #(X.filter fun j ↦ y j = i)) =
      s ^ (Fintype.card ι - X.card) *
        ∑ k ∈ Finset.Icc m X.card, X.card.choose k * (s - 1) ^ (X.card - k) := by
  classical
  let ℱ := Finset.univ.filter fun y : ι → Fin s ↦ m ≤ #(X.filter fun j ↦ y j = i)
  let proj : (ι → Fin s) → Finset ι := fun y ↦ X.filter fun j ↦ y j = i
  let 𝒮 := X.powerset.filter fun S ↦ m ≤ #S
  have hmaps : ∀ y ∈ ℱ, proj y ∈ 𝒮 := fun y hy ↦
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), (mem_filter.mp hy).2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := proj) (s := ℱ) (t := 𝒮) hmaps
  have hfib_eq : ∀ S ∈ 𝒮, #(ℱ.filter fun y ↦ proj y = S) =
      s ^ (Fintype.card ι - X.card) * (s - 1) ^ (X.card - #S) := by
    intro S hS
    have hflt : (ℱ.filter fun y ↦ proj y = S) =
        Finset.univ.filter fun y : ι → Fin s ↦ proj y = S := by
      ext y
      simp only [ℱ, mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [proj, h] using (mem_filter.mp hS).2, h⟩⟩
    rw [hflt]
    exact card_filter_eq_letterSet i X S (mem_powerset.mp (mem_filter.mp hS).1)
  rw [hfib, sum_congr rfl hfib_eq, ← mul_sum]
  congr 1
  have hbi : 𝒮 = (Finset.Icc m X.card).biUnion fun k ↦ X.powersetCard k := by
    ext S
    simp only [𝒮, mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    exact ⟨fun ⟨hSX, hmS⟩ ↦ ⟨#S, ⟨hmS, card_le_card hSX⟩, hSX, rfl⟩,
      fun ⟨k, ⟨hmk, _⟩, hSX, hSk⟩ ↦ hSk ▸ ⟨hSX, hmk⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc m X.card : Set ℕ) fun k ↦ X.powersetCard k := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro S h1 h2
    exact hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  rw [hbi, sum_biUnion hdisj]
  refine sum_congr rfl fun k _ ↦ ?_
  have hsum_const : ∑ S ∈ X.powersetCard k, (s - 1) ^ (X.card - #S) =
      ∑ _S ∈ X.powersetCard k, (s - 1) ^ (X.card - k) :=
    sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2]
  rw [hsum_const, sum_const, card_powersetCard, smul_eq_mul]

/-- Exact binomial cardinality formula for `lFamily hs X t`. -/
theorem card_lFamily_eq_sum {n s : ℕ} (hs : 0 < s) (X : Finset (Fin n)) (t : ℕ) :
    #(lFamily hs X t) =
      s ^ (n - X.card) *
        ∑ k ∈ Finset.Icc ((X.card + t + 1) / 2) X.card,
          X.card.choose k * (s - 1) ^ (X.card - k) := by
  have hflt : lFamily hs X t = Finset.univ.filter fun y : Fin n → Fin s ↦
      (X.card + t + 1) / 2 ≤ #(X.filter fun j ↦ y j = ⟨0, hs⟩) := by
    ext y
    rw [mem_lFamily, mem_filter]
    exact ⟨fun h ↦ ⟨mem_univ _, by omega⟩, fun h ↦ by omega⟩
  rw [hflt, card_filter_le_letterSet ⟨0, hs⟩ X ((X.card + t + 1) / 2), Fintype.card_fin]

end LFamily

/-! ### 2. Repaired Hoeffding concentration for `ℒ(X)` -/

section Concentration

/-- Unconditional finite-sample Hoeffding bound for `lFamily` when `3 ≤ s`:
`#(lFamily hs X t) / s ^ n ≤ exp (-#X * (s - 2) ^ 2 / (2 * s ^ 2))`. -/
theorem card_lFamily_div_pow_le_exp {n s : ℕ} (hs : 3 ≤ s) (X : Finset (Fin n)) (t : ℕ) :
    (#(lFamily (by omega : 0 < s) X t) : ℝ) / (s : ℝ) ^ n ≤
      Real.exp (-((X.card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2)) := by
  have hs0 : 0 < s := by omega
  have hsR_pos : (0 : ℝ) < s := by positivity
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  let a₀ : Fin s := ⟨0, hs0⟩
  let g : Fin s → ℝ := fun a ↦ if a = a₀ then 1 else 0
  have hmean : (∑ a : Fin s, g a) / (#(Finset.univ : Finset (Fin s)) : ℝ) = 1 / (s : ℝ) := by
    have hsum : ∑ a : Fin s, g a = 1 := by simp [g]
    rw [hsum, card_univ, Fintype.card_fin]
  have hosc : ∀ x ∈ (Finset.univ : Finset (Fin s)), ∀ y ∈ (Finset.univ : Finset (Fin s)),
      |g x - g y| ≤ (1 : ℝ) := by
    intro x _ y _
    by_cases hx : x = a₀ <;> by_cases hy : y = a₀ <;> simp [g, hx, hy]
  have hmgf_one : ∀ lam : ℝ,
      ∑ a : Fin s, Real.exp (lam * (g a - 1 / (s : ℝ))) ≤
        (s : ℝ) * Real.exp (lam ^ 2 / 8) := by
    intro lam
    have hhoeff := ProbabilityTheory.finset_exp_mul_sub_mean_le
      (T := (Finset.univ : Finset (Fin s))) ⟨a₀, mem_univ a₀⟩ zero_le_one hosc lam
    rw [hmean, card_univ, Fintype.card_fin, one_pow, mul_one] at hhoeff
    exact ((div_le_iff₀ hsR_pos).mp hhoeff).trans_eq (mul_comm _ _)
  let lam : ℝ := 2 * ((s : ℝ) - 2) / (s : ℝ)
  have hlam_nonneg : 0 ≤ lam := div_nonneg (mul_nonneg zero_le_two (by linarith)) hsR_pos.le
  let f : (Fin n → Fin s) → ℝ := fun y ↦ ∑ j ∈ X, (g (y j) - 1 / (s : ℝ))
  have hf_sum : ∀ y : Fin n → Fin s,
      f y = (#(X.filter fun j ↦ y j = a₀) : ℝ) - (X.card : ℝ) / (s : ℝ) := by
    intro y
    simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, g]
    have hfilt : ∑ j ∈ X, (if y j = a₀ then (1 : ℝ) else 0) =
        (#(X.filter fun j ↦ y j = a₀) : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hfilt, mul_one_div]
  let w : Fin n → Fin s → ℝ :=
    fun j a ↦ if j ∈ X then Real.exp (lam * (g a - 1 / (s : ℝ))) else 1
  have hprod_sum : ∑ y : Fin n → Fin s, Real.exp (lam * f y) =
      ∏ j : Fin n, ∑ a : Fin s, w j a := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    have hprod_w : ∏ j : Fin n, w j (y j) =
        ∏ j ∈ X, Real.exp (lam * (g (y j) - 1 / (s : ℝ))) := by
      rw [← Fintype.prod_extend_by_one (s := X) (f := fun j ↦ Real.exp (lam * (g (y j) - 1 / s)))]
    rw [hprod_w, ← Real.exp_sum]
    congr 1
    dsimp only [f]
    rw [Finset.mul_sum]
  have hmgf_prod : ∑ y : Fin n → Fin s, Real.exp (lam * f y) ≤
      (s : ℝ) ^ n * Real.exp ((X.card : ℝ) * lam ^ 2 / 8) := by
    rw [hprod_sum]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ∑ a : Fin s, w j a ≤ (s : ℝ) * (if j ∈ X then Real.exp (lam ^ 2 / 8) else 1) := by
      intro j _
      by_cases hj : j ∈ X
      · simpa [w, hj] using hmgf_one lam
      · simp only [w, hj, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, le_rfl]
    calc ∏ j : Fin n, ∑ a : Fin s, w j a
        ≤ ∏ j : Fin n, ((s : ℝ) * (if j ∈ X then Real.exp (lam ^ 2 / 8) else 1)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun a _ ↦ by
            by_cases hj : j ∈ X
            · simp [w, hj, (Real.exp_pos _).le]
            · simp [w, hj]) hterm
      _ = (∏ _j : Fin n, (s : ℝ)) *
            ∏ j : Fin n, (if j ∈ X then Real.exp (lam ^ 2 / 8) else 1) := by
          rw [Finset.prod_mul_distrib]
      _ = (s : ℝ) ^ n * Real.exp ((X.card : ℝ) * lam ^ 2 / 8) := by
          rw [Finset.prod_const, card_univ, Fintype.card_fin,
            Fintype.prod_extend_by_one X (fun _ ↦ Real.exp (lam ^ 2 / 8)),
            Finset.prod_const, ← Real.exp_nat_mul]
          congr 2
          ring
  let delta : ℝ := (X.card : ℝ) * ((s : ℝ) - 2) / (2 * (s : ℝ))
  have hmarkov : (#(lFamily hs0 X t) : ℝ) * Real.exp (lam * delta) ≤
      ∑ y : Fin n → Fin s, Real.exp (lam * f y) := by
    rw [← nsmul_eq_mul, ← sum_const]
    have hpt : ∀ y ∈ lFamily hs0 X t, Real.exp (lam * delta) ≤ Real.exp (lam * f y) := by
      intro y hy
      rw [Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ hlam_nonneg
      rw [hf_sum]
      have hreal := (mem_lFamily_real_iff.mp hy : ((X.card : ℝ) + (t : ℝ)) / 2 ≤ _)
      have hhalf : (X.card : ℝ) / 2 ≤ (#(X.filter fun j ↦ y j = a₀) : ℝ) := by
        linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      dsimp [delta]
      have hid : (X.card : ℝ) * ((s : ℝ) - 2) / (2 * (s : ℝ)) =
          (X.card : ℝ) / 2 - (X.card : ℝ) / (s : ℝ) := by
        field_simp [hsR_pos.ne']
      linarith
    exact (sum_le_sum hpt).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le)
  have hs_pow_pos : (0 : ℝ) < (s : ℝ) ^ n := by positivity
  have hdiv : (#(lFamily hs0 X t) : ℝ) / (s : ℝ) ^ n ≤
      Real.exp ((X.card : ℝ) * lam ^ 2 / 8) / Real.exp (lam * delta) := by
    rw [div_le_div_iff₀ hs_pow_pos (Real.exp_pos _)]
    exact (hmarkov.trans hmgf_prod).trans_eq (mul_comm _ _)
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp [lam, delta]
  field_simp [hsR_pos.ne']
  ring

/-- Linearly growing `|X|` implies `|ℒ(X)| / s ^ n → 0` as `n → ∞`. -/
theorem tendsto_card_lFamily_div_pow_zero_of_linear {s : ℕ} (hs : 3 ≤ s) {c : ℝ} (hc : 0 < c)
    (X : ∀ n : ℕ, Finset (Fin n))
    (hX : ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ≤ ((X n).card : ℝ)) (t : ℕ) :
    Filter.Tendsto
      (fun n ↦ (#(lFamily (by omega : 0 < s) (X n) t) : ℝ) / (s : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  let k : ℝ := ((s : ℝ) - 2) ^ 2 / (2 * (s : ℝ) ^ 2)
  have hk_pos : 0 < k := div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have hrate_pos : 0 < c * k := mul_pos hc hk_pos
  have hexp_atBot :
      Filter.Tendsto (fun n : ℕ ↦ -(((X n).card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2))
        Filter.atTop Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    have hlin : Filter.Tendsto (fun n : ℕ ↦ -(c * k) * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate_pos)
        tendsto_natCast_atTop_atTop
    filter_upwards [hX, (Filter.tendsto_atBot.mp hlin) b] with n hnX hnb
    have hk_le : -(((X n).card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2) ≤
        -(c * k) * (n : ℝ) := by
      have hmul : c * (n : ℝ) * k ≤ ((X n).card : ℝ) * k :=
        mul_le_mul_of_nonneg_right hnX hk_pos.le
      have hrew1 : -(c * k) * (n : ℝ) = -(c * (n : ℝ) * k) := by ring
      have hrew2 : -(((X n).card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2) =
          -((X n).card : ℝ) * k := by dsimp [k]; ring
      linarith
    exact hk_le.trans hnb
  have hexp_zero :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-(((X n).card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2)))
        Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hexp_atBot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
    (fun n ↦ by positivity) (fun n ↦ card_lFamily_div_pow_le_exp hs (X n) t)

/-- Asymptotic vanishing for `lFamily`: for `3 ≤ s`, `ε > 0`, and `|X(n)| > (1 / s + ε) n`
eventually, `|ℒ(X(n))| / s ^ n → 0`. -/
theorem tendsto_card_lFamily_div_pow_zero {s : ℕ} (hs : 3 ≤ s) {ε : ℝ} (hε : 0 < ε)
    (X : ∀ n : ℕ, Finset (Fin n))
    (hX : ∀ᶠ n : ℕ in Filter.atTop, ((1 : ℝ) / (s : ℝ) + ε) * (n : ℝ) < ((X n).card : ℝ))
    (t : ℕ) :
    Filter.Tendsto
      (fun n ↦ (#(lFamily (by omega : 0 < s) (X n) t) : ℝ) / (s : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hc : 0 < (1 : ℝ) / (s : ℝ) + ε := by positivity
  exact tendsto_card_lFamily_div_pow_zero_of_linear hs hc X (hX.mono fun _ hn ↦ hn.le) t

/-- Repaired conditional Chernoff bound `exp (-2 ε^2 n / s^2)` under the sharp variance
condition `2 ε^2 n ≤ |X| (s - 2)^2 / 2`. -/
theorem card_lFamily_div_pow_le_exp_eps {n s : ℕ} (hs : 3 ≤ s) (X : Finset (Fin n)) (t : ℕ)
    {ε : ℝ} (hε : 2 * ε ^ 2 * (n : ℝ) ≤ (X.card : ℝ) * ((s : ℝ) - 2) ^ 2 / 2) :
    (#(lFamily (by omega : 0 < s) X t) : ℝ) / (s : ℝ) ^ n ≤
      Real.exp (-2 * ε ^ 2 * (n : ℝ) / (s : ℝ) ^ 2) := by
  refine (card_lFamily_div_pow_le_exp hs X t).trans (Real.exp_le_exp.mpr ?_)
  have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
  rw [show -((X.card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2) =
      -(((X.card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2)) by ring,
    show -2 * ε ^ 2 * (n : ℝ) / (s : ℝ) ^ 2 = -(2 * ε ^ 2 * (n : ℝ) / (s : ℝ) ^ 2) by ring,
    neg_le_neg_iff]
  calc (2 * ε ^ 2 * (n : ℝ)) / (s : ℝ) ^ 2
      ≤ ((X.card : ℝ) * ((s : ℝ) - 2) ^ 2 / 2) / (s : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hε hs2_pos.le
    _ = ((X.card : ℝ) * ((s : ℝ) - 2) ^ 2) / (2 * (s : ℝ) ^ 2) := by ring

/-- Corollary of `card_lFamily_div_pow_le_exp_eps` under the sufficient threshold
`0 ≤ ε ≤ (s - 2) / (2 √s)` and `((1 / s) + ε) n ≤ |X|`. -/
theorem card_lFamily_div_pow_le_exp_eps_of_le {n s : ℕ} (hs : 3 ≤ s) (X : Finset (Fin n))
    (t : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_ub : ε ≤ ((s : ℝ) - 2) / (2 * Real.sqrt (s : ℝ)))
    (hX : ((1 : ℝ) / (s : ℝ) + ε) * (n : ℝ) ≤ (X.card : ℝ)) :
    (#(lFamily (by omega : 0 < s) X t) : ℝ) / (s : ℝ) ^ n ≤
      Real.exp (-2 * ε ^ 2 * (n : ℝ) / (s : ℝ) ^ 2) := by
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by positivity
  have hε_sq : ε ^ 2 ≤ ((s : ℝ) - 2) ^ 2 / (4 * (s : ℝ)) := by
    have hpow := pow_le_pow_left₀ hε0 hε_ub 2
    rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le] at hpow
    linarith
  have hn_div_le : (n : ℝ) / (s : ℝ) ≤ (X.card : ℝ) := by
    have hmul : (1 : ℝ) / (s : ℝ) * (n : ℝ) ≤ ((1 : ℝ) / (s : ℝ) + ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith [show (1 : ℝ) / (s : ℝ) * (n : ℝ) = (n : ℝ) / (s : ℝ) by ring]
  have hcond : 2 * ε ^ 2 * (n : ℝ) ≤ (X.card : ℝ) * ((s : ℝ) - 2) ^ 2 / 2 := by
    calc 2 * ε ^ 2 * (n : ℝ)
        ≤ 2 * (((s : ℝ) - 2) ^ 2 / (4 * (s : ℝ))) * (n : ℝ) := by gcongr
      _ = ((n : ℝ) / (s : ℝ)) * ((s : ℝ) - 2) ^ 2 / 2 := by ring
      _ ≤ (X.card : ℝ) * ((s : ℝ) - 2) ^ 2 / 2 := by gcongr
  exact card_lFamily_div_pow_le_exp_eps hs X t hcond

end Concentration

/-! ### 3. Coordinate projection `𝒫_i(𝒢)` and upper bound -/

section ProjectionAndUpperBound

/-- Coordinate projection `𝒫_i(𝒢)` mapping each word `y ∈ 𝒢` to `{j | y j = i} ⊆ Fin n`. -/
def letterSupportFamily {n s : ℕ} (i : Fin s) (𝒢 : Finset (Fin n → Fin s)) :
    Finset (Finset (Fin n)) :=
  𝒢.image fun y ↦ Finset.univ.filter fun j ↦ y j = i

/-- Definitional unfolding of `letterSupportFamily`. -/
theorem letterSupportFamily_def {n s : ℕ} (i : Fin s) (𝒢 : Finset (Fin n → Fin s)) :
    letterSupportFamily i 𝒢 = 𝒢.image fun y ↦ Finset.univ.filter fun j ↦ y j = i := rfl

/-- Membership characterization for `letterSupportFamily`. -/
@[simp, grind =] theorem mem_letterSupportFamily {n s : ℕ} {i : Fin s}
    {𝒢 : Finset (Fin n → Fin s)} {A : Finset (Fin n)} :
    A ∈ letterSupportFamily i 𝒢 ↔ ∃ y ∈ 𝒢, Finset.univ.filter (fun j ↦ y j = i) = A := by
  simp [letterSupportFamily_def]

/-- Characterization of `letterSupportFamily` via `coordLetterSet`. -/
theorem mem_letterSupportFamily_iff_coordLetterSet {n s : ℕ} {i : Fin s}
    {𝒢 : Finset (Fin n → Fin s)} {A : Finset (Fin n)} :
    A ∈ letterSupportFamily i 𝒢 ↔ ∃ y ∈ 𝒢, coordLetterSet y i = A := by
  simp only [mem_letterSupportFamily]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hcoord : coordLetterSet y i = Finset.univ.filter fun j ↦ y j = i := by
    ext j; simp
  rw [hcoord]

/-- If `𝒢` is `(0, ..., t, ..., 0)`-intersecting at letter `i`, then `letterSupportFamily i 𝒢`
is `t`-intersecting. -/
theorem isTIntersecting_letterSupportFamily {n s t : ℕ} {i : Fin s}
    {𝒢 : Finset (Fin n → Fin s)}
    (h𝒢 : IsWordTIntersecting (Pi.single i t) (𝒢 : Set (Fin n → Fin s))) :
    (letterSupportFamily i 𝒢 : Set (Finset (Fin n))).IsTIntersecting t := by
  classical
  intro A hA B hB
  obtain ⟨y, hy, rfl⟩ := mem_letterSupportFamily_iff_coordLetterSet.mp (mem_coe.mp hA)
  obtain ⟨z, hz, rfl⟩ := mem_letterSupportFamily_iff_coordLetterSet.mp (mem_coe.mp hB)
  have hinter := isWordTIntersecting_iff.mp h𝒢 hy hz i
  simpa only [Pi.single_eq_same] using hinter

/-- Under `{i}`-completeness, `#𝒢 / s ^ n = μ_{1/s}(𝒫_i(𝒢))`. -/
theorem card_div_pow_eq_pBiasedMeasure_letterSupportFamily {n s : ℕ} (hs : 0 < s) (i : Fin s)
    {𝒢 : Finset (Fin n → Fin s)}
    (hP : IsPComplete ({i} : Set (Fin s)) (𝒢 : Set (Fin n → Fin s))) :
    (#𝒢 : ℝ) / (s : ℝ) ^ n =
      BooleanFunction.pBiasedMeasure (1 / (s : ℝ))
        (letterSupportFamily i 𝒢 : Set (Finset (Fin n))) := by
  classical
  let proj : (Fin n → Fin s) → Finset (Fin n) := fun y ↦ Finset.univ.filter fun j ↦ y j = i
  have hmaps : ∀ y ∈ 𝒢, proj y ∈ letterSupportFamily i 𝒢 := fun y hy ↦
    mem_letterSupportFamily.mpr ⟨y, hy, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := proj)
    (s := 𝒢) (t := letterSupportFamily i 𝒢) hmaps
  have hfib_eq : ∀ A ∈ letterSupportFamily i 𝒢,
      #(𝒢.filter fun y ↦ proj y = A) = (s - 1) ^ (n - #A) := by
    intro A hA
    obtain ⟨y₀, hy₀, hy₀A⟩ := mem_letterSupportFamily.mp hA
    have hflt : (𝒢.filter fun y ↦ proj y = A) =
        Finset.univ.filter fun y : Fin n → Fin s ↦ proj y = A := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h ↦ h.2, fun hyA ↦ ⟨?_, hyA⟩⟩
      refine mem_coe.mp (isPComplete_iff.mp hP (wordLtP_iff.mpr fun j ↦ ?_) (mem_coe.mpr hy₀))
      by_cases hj : y₀ j = i
      · have hjA : j ∈ A := hy₀A ▸ mem_filter.mpr ⟨mem_univ _, hj⟩
        have hyj : y j = i := (mem_filter.mp (hyA.symm ▸ hjA : j ∈ proj y)).2
        exact Or.inl (hj.trans hyj.symm)
      · exact Or.inr (by simp [hj])
    rw [hflt]
    simpa [Fintype.card_fin, Nat.sub_self, pow_zero, one_mul] using
      card_filter_eq_letterSet i (Finset.univ : Finset (Fin n)) A (subset_univ A)
  have hcast : (#𝒢 : ℝ) = ∑ A ∈ letterSupportFamily i 𝒢, ((s : ℝ) - 1) ^ (n - #A) := by
    have hcard_eq : #𝒢 = ∑ A ∈ letterSupportFamily i 𝒢, (s - 1) ^ (n - #A) := by
      rw [hfib, sum_congr rfl hfib_eq]
    have hNat : (#𝒢 : ℝ) = ∑ A ∈ letterSupportFamily i 𝒢, ((s - 1 : ℕ) : ℝ) ^ (n - #A) := by
      exact_mod_cast hcard_eq
    rw [hNat]
    exact sum_congr rfl fun A _ ↦ by rw [Nat.cast_sub hs, Nat.cast_one]
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hmeas :
      BooleanFunction.pBiasedMeasure (1 / (s : ℝ))
          (letterSupportFamily i 𝒢 : Set (Finset (Fin n))) =
        ∑ A ∈ letterSupportFamily i 𝒢, ((s : ℝ) - 1) ^ (n - #A) / (s : ℝ) ^ n := by
    rw [BooleanFunction.pBiasedMeasure_def, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun A : Finset (Fin n) ↦
        A ∈ (letterSupportFamily i 𝒢 : Set (Finset (Fin n)))) = letterSupportFamily i 𝒢 := by
      ext A; simp
    rw [hflt]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [BooleanFunction.pBiasedWeight_def, Fintype.card_fin]
    have hAn : #A ≤ n := by simpa using A.card_le_univ
    have h1s : 1 - 1 / (s : ℝ) = ((s : ℝ) - 1) / (s : ℝ) := by field_simp [hs_ne]
    rw [h1s, one_div, inv_pow, div_pow, inv_mul_eq_div, div_div, ← pow_add,
      Nat.sub_add_cancel hAn]
  rw [hmeas, ← Finset.sum_div, hcast]

/-- Single-letter extremal density bound
`pMax n s (Pi.single i t) ≤ weightedTInterMax n t (1 / s)`. -/
theorem pMax_single_le_weightedTInterMax {n s : ℕ} (hs : 0 < s) (i : Fin s) (t : ℕ) :
    pMax n s (Pi.single i t) ≤ weightedTInterMax n t (1 / (s : ℝ)) := by
  classical
  obtain ⟨𝒢, h𝒢t, h𝒢max⟩ := exists_maxTupleTInterCard n s (Pi.single i t)
  let 𝒢' := pCompleteClosure ({i} : Set (Fin s)) 𝒢
  have h𝒢't : IsWordTIntersecting (Pi.single i t) (𝒢' : Set (Fin n → Fin s)) := by
    have h := isWordTIntersecting_pCompleteClosure ({i} : Set (Fin s)) h𝒢t
    have hfun : (fun a : Fin s ↦
        if a ∈ ({i} : Set (Fin s)) then (Pi.single i t : Fin s → ℕ) a else 0) =
        Pi.single i t := by
      ext a
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    rwa [hfun] at h
  have hle_dens : pMax n s (Pi.single i t) ≤ (#𝒢' : ℝ) / (s : ℝ) ^ n := by
    rw [pMax_def, ← h𝒢max]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast card_le_card (subset_pCompleteClosure _ _)) (by positivity)
  have hmeas_eq := card_div_pow_eq_pBiasedMeasure_letterSupportFamily hs i
    (isPComplete_pCompleteClosure ({i} : Set (Fin s)) 𝒢)
  have hp0 : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
  have hp1 : 1 / (s : ℝ) ≤ 1 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    exact div_le_one_of_le₀ this (by positivity)
  have hfilmus := Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting_fin hp0 hp1
    (isTIntersecting_letterSupportFamily h𝒢't)
  exact hle_dens.trans (hmeas_eq.symm ▸ hfilmus)

/-- General product upper bound `pMax n s t ≤ ∏ i, weightedTInterMax n (t i) (1 / s)`. -/
theorem pMax_le_prod_weightedTInterMax {n s : ℕ} (hs : 0 < s) (t : Fin s → ℕ) :
    pMax n s t ≤ ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) := by
  refine (pMax_le_prod_single n s t).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ ↦ pMax_nonneg n s (Pi.single i (t i)))
    (fun i _ ↦ pMax_single_le_weightedTInterMax hs i (t i))

/-- Any `t`-intersecting word family `𝒢 ⊆ [s]^n` satisfies
`#𝒢 / s ^ n ≤ ∏ i, weightedTInterMax n (t i) (1 / s)`. -/
theorem card_div_pow_le_prod_weightedTInterMax {n s : ℕ} (hs : 0 < s) {t : Fin s → ℕ}
    {𝒢 : Finset (Fin n → Fin s)} (h𝒢 : IsWordTIntersecting t (𝒢 : Set (Fin n → Fin s))) :
    (#𝒢 : ℝ) / (s : ℝ) ^ n ≤ ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) :=
  (card_div_pow_le_pMax h𝒢).trans (pMax_le_prod_weightedTInterMax hs t)

end ProjectionAndUpperBound

/-! ### 4. Product Ahlswede–Khachatrian lower bound and repaired general theorem -/

section RepairedMain2

/-- Repaired sufficient condition: for `3 ≤ s`, `∑ i, t_i ≤ ((s - 2) / s) n` implies
`∑ i, (t_i + 2 * akShiftIdx s (t_i)) ≤ n`. -/
theorem sum_add_two_mul_akShiftIdx_le_of_sum_le {n s : ℕ} (hs : 3 ≤ s) {t : Fin s → ℕ}
    (hle : ∑ i : Fin s, (t i : ℝ) ≤ ((s : ℝ) - 2) / (s : ℝ) * (n : ℝ)) :
    ∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) ≤ n := by
  have hsum_nat : (s - 2) * ∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) ≤
      s * ∑ i : Fin s, t i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.mul_akShiftIdx_add_le hs
  have hsum_real : ((s : ℝ) - 2) * ((∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) : ℕ) : ℝ) ≤
      (s : ℝ) * ∑ i : Fin s, (t i : ℝ) := by
    have h2 : 2 ≤ s := by omega
    have hr := (Nat.cast_le (α := ℝ)).mpr hsum_nat
    rw [Nat.cast_mul, Nat.cast_sub h2, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sum,
      Nat.cast_sum] at hr
    rw [Nat.cast_sum]
    exact hr
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  have hs_pos : (0 : ℝ) < s := by positivity
  have hmul_le : (s : ℝ) * ∑ i : Fin s, (t i : ℝ) ≤ ((s : ℝ) - 2) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hle hs_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hs_pos.ne'] at hmul
  have hle_real : ((∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) : ℕ) : ℝ) ≤ (n : ℝ) := by
    nlinarith [hs2_pos]
  exact_mod_cast hle_real

/-- Product Ahlswede–Khachatrian family on disjoint coordinate blocks `X : Fin s → Finset (Fin n)`
requiring at least `t i + akShiftIdx s (t i)` occurrences of letter `i` on block `X i`. -/
def prodAkWordFamily {n s : ℕ} (X : Fin s → Finset (Fin n)) (t : Fin s → ℕ) :
    Finset (Fin n → Fin s) :=
  Finset.univ.filter fun y ↦
    ∀ i : Fin s, t i + akShiftIdx s (t i) ≤ #((X i).filter fun j ↦ y j = i)

/-- Definitional unfolding of `prodAkWordFamily`. -/
theorem prodAkWordFamily_def {n s : ℕ} (X : Fin s → Finset (Fin n)) (t : Fin s → ℕ) :
    prodAkWordFamily X t = Finset.univ.filter fun y ↦
      ∀ i : Fin s, t i + akShiftIdx s (t i) ≤ #((X i).filter fun j ↦ y j = i) := rfl

/-- Membership characterization for `prodAkWordFamily`. -/
@[simp, grind =] theorem mem_prodAkWordFamily {n s : ℕ} {X : Fin s → Finset (Fin n)}
    {t : Fin s → ℕ} {y : Fin n → Fin s} :
    y ∈ prodAkWordFamily X t ↔
      ∀ i : Fin s, t i + akShiftIdx s (t i) ≤ #((X i).filter fun j ↦ y j = i) := by
  simp [prodAkWordFamily_def]

/-- Whenever `#(X i) ≤ t i + 2 * akShiftIdx s (t i)` for all `i`, `prodAkWordFamily X t` is
`t`-intersecting. -/
theorem isWordTIntersecting_prodAkWordFamily {n s : ℕ} {X : Fin s → Finset (Fin n)}
    {t : Fin s → ℕ} (hcard : ∀ i : Fin s, #(X i) ≤ t i + 2 * akShiftIdx s (t i)) :
    IsWordTIntersecting t (prodAkWordFamily X t : Set (Fin n → Fin s)) := by
  classical
  rw [isWordTIntersecting_iff]
  intro y hy z hz i
  rw [mem_coe, mem_prodAkWordFamily] at hy hz
  have hyi := hy i
  have hzi := hz i
  let Ay := (X i).filter fun j ↦ y j = i
  let Az := (X i).filter fun j ↦ z j = i
  have hunion : Ay ∪ Az ⊆ X i := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcu := card_union_add_card_inter Ay Az
  have hle : #(Ay ∪ Az) ≤ #(X i) := card_le_card hunion
  have hXi := hcard i
  have hinter : Ay ∩ Az ⊆ coordLetterSet y i ∩ coordLetterSet z i := by
    intro j hj
    obtain ⟨hjy, hjz⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨mem_coordLetterSet.mpr (mem_filter.mp hjy).2,
      mem_coordLetterSet.mpr (mem_filter.mp hjz).2⟩
  have hinter_le : #(Ay ∩ Az) ≤ #(coordLetterSet y i ∩ coordLetterSet z i) := card_le_card hinter
  dsimp only [Ay, Az] at hcu hle hinter_le
  omega

/-- Exact product measure formula for `prodAkWordFamily X t` on disjoint blocks `X` of sizes
`t i + 2 * akShiftIdx s (t i)`. -/
theorem card_div_pow_prodAkWordFamily_eq_prod_akMeasure {n s : ℕ} (hs : 0 < s)
    {X : Fin s → Finset (Fin n)} (hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin s)) X)
    {t : Fin s → ℕ} (hcard : ∀ i : Fin s, #(X i) = t i + 2 * akShiftIdx s (t i)) :
    (#(prodAkWordFamily X t) : ℝ) / (s : ℝ) ^ n =
      ∏ i : Fin s, akMeasure (t i) (akShiftIdx s (t i)) (1 / (s : ℝ)) := by
  classical
  let U : Finset (Fin n) := Finset.univ.biUnion X
  let Block (i : Fin s) :=
    {f : ↥(X i) → Fin s // t i + akShiftIdx s (t i) ≤ #(Finset.univ.filter fun j ↦ f j = i)}
  have huniq : ∀ j : Fin n, ∀ i₁ i₂ : Fin s, j ∈ X i₁ → j ∈ X i₂ → i₁ = i₂ := by
    intro j i₁ i₂ h₁ h₂
    by_contra hne
    exact disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hne) h₁ h₂
  have hsub_card : ∀ (y : Fin n → Fin s) (i : Fin s),
      #(Finset.univ.filter fun j : ↥(X i) ↦ y j.1 = i) = #((X i).filter fun j ↦ y j = i) := by
    intro y i
    have himg :
        (Finset.univ.filter fun j : ↥(X i) ↦ y j.1 = i).map (Function.Embedding.subtype _) =
          (X i).filter fun j ↦ y j = i := by
      ext j
      simp only [mem_map, mem_filter, mem_univ, Function.Embedding.coe_subtype, true_and,
        Subtype.exists, exists_and_right, exists_eq_right, exists_prop]
    rw [← himg, card_map]
  let e :
      {y : Fin n → Fin s // y ∈ prodAkWordFamily X t} ≃
        ((↥(Uᶜ) → Fin s) × (∀ i : Fin s, Block i)) :=
    { toFun := fun ⟨y, hy⟩ ↦
        (fun j ↦ y j.1, fun i ↦ ⟨fun j ↦ y j.1, by
          rw [hsub_card y i]
          exact (mem_prodAkWordFamily.mp hy) i⟩)
      invFun := fun ⟨u, f⟩ ↦
        ⟨fun j ↦ if hj : ∃ i : Fin s, j ∈ X i then
            (f hj.choose).1 ⟨j, hj.choose_spec⟩
          else u ⟨j, mem_compl.mpr (by simpa [U] using hj)⟩, by
          rw [mem_prodAkWordFamily]
          intro i
          rw [← hsub_card _ i]
          have hcongr : (Finset.univ.filter fun j : ↥(X i) ↦
                (if hj : ∃ i' : Fin s, j.1 ∈ X i' then (f hj.choose).1 ⟨j.1, hj.choose_spec⟩
                  else u ⟨j.1, mem_compl.mpr (by simpa [U] using hj)⟩) = i) =
              Finset.univ.filter fun j : ↥(X i) ↦ (f i).1 j = i := by
            ext ⟨j, hjX⟩
            simp only [mem_filter, mem_univ, true_and]
            have hex : ∃ i', j ∈ X i' := ⟨i, hjX⟩
            have hch : hex.choose = i := huniq j hex.choose i hex.choose_spec hjX
            simp only [hex, ↓reduceDIte]
            have hval : (f hex.choose).1 ⟨j, hex.choose_spec⟩ = (f i).1 ⟨j, hjX⟩ := by
              cases hch; rfl
            rw [hval]
          rw [hcongr]
          exact (f i).2⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        refine Subtype.ext (funext fun j ↦ ?_); dsimp only
        split_ifs <;> rfl
      right_inv := fun ⟨u, f⟩ ↦ by
        refine Prod.ext (funext fun ⟨j, hjU⟩ ↦ ?_)
          (funext fun i ↦ Subtype.ext (funext fun ⟨j, hjX⟩ ↦ ?_))
        · have hnot : ¬ ∃ i : Fin s, j ∈ X i := by simpa [U] using mem_compl.mp hjU
          dsimp only
          simp only [hnot, ↓reduceDIte]
        · have hex : ∃ i', j ∈ X i' := ⟨i, hjX⟩
          have hch : hex.choose = i := huniq j hex.choose i hex.choose_spec hjX
          dsimp only
          simp only [hex, ↓reduceDIte]
          cases hch; rfl }
  have hcard_block : ∀ i : Fin s, Fintype.card (Block i) =
      ∑ k ∈ Finset.Icc (t i + akShiftIdx s (t i)) #(X i),
        (#(X i)).choose k * (s - 1) ^ (#(X i) - k) := by
    intro i
    rw [Fintype.card_subtype]
    have h := card_filter_le_letterSet (ι := ↥(X i)) i Finset.univ (t i + akShiftIdx s (t i))
    simpa [Fintype.card_coe, Nat.sub_self, pow_zero, one_mul] using h
  have hcard_nat : #(prodAkWordFamily X t) =
      s ^ #(Uᶜ) * ∏ i : Fin s, Fintype.card (Block i) := by
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, Fintype.card_pi]
  have hU_card : #U = ∑ i : Fin s, #(X i) :=
    card_biUnion (fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
  have hUc_card : #(Uᶜ) = n - ∑ i : Fin s, #(X i) := by
    rw [card_compl, Fintype.card_fin, hU_card]
  have hsum_le_n : ∑ i : Fin s, #(X i) ≤ n := by
    rw [← hU_card]
    simpa [Fintype.card_fin] using U.card_le_univ
  have hs_ne : (s : ℝ) ≠ 0 := by positivity
  have hpow_n : (s : ℝ) ^ n = (s : ℝ) ^ #(Uᶜ) * ∏ i : Fin s, (s : ℝ) ^ #(X i) := by
    rw [hUc_card, prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hsum_le_n]
  have hblock_real : ∀ i : Fin s,
      (Fintype.card (Block i) : ℝ) / (s : ℝ) ^ #(X i) =
        akMeasure (t i) (akShiftIdx s (t i)) (1 / (s : ℝ)) := by
    intro i
    rw [hcard_block i, hcard i, akMeasure_eq_sum_choose]
    push_cast
    rw [Finset.sum_div]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ t i + 2 * akShiftIdx s (t i) := (mem_Icc.mp hk).2
    have hk_add : k + (t i + 2 * akShiftIdx s (t i) - k) = t i + 2 * akShiftIdx s (t i) :=
      Nat.add_sub_cancel' hk_le
    have h1s : 1 - 1 / (s : ℝ) = ((s : ℝ) - 1) / (s : ℝ) := by field_simp [hs_ne]
    have hsub_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs, Nat.cast_one]
    rw [hsub_cast, h1s, one_div, inv_pow, div_pow]
    field_simp [hs_ne]
    rw [mul_assoc _ ((s : ℝ) ^ k), ← pow_add, hk_add]
  rw [hcard_nat, hpow_n]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity : (s : ℝ) ^ #(Uᶜ) ≠ 0), ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ hblock_real i

/-- For `3 ≤ s` and pairwise disjoint blocks `X` of sizes `t i + 2 * akShiftIdx s (t i)`,
`#(prodAkWordFamily X t) / s ^ n = ∏ i, weightedTInterMax n (t i) (1 / s)`. -/
theorem card_div_pow_prodAkWordFamily {n s : ℕ} (hs : 3 ≤ s)
    {X : Fin s → Finset (Fin n)} (hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin s)) X)
    {t : Fin s → ℕ} (hcard : ∀ i : Fin s, #(X i) = t i + 2 * akShiftIdx s (t i)) :
    (#(prodAkWordFamily X t) : ℝ) / (s : ℝ) ^ n =
      ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) := by
  rw [card_div_pow_prodAkWordFamily_eq_prod_akMeasure (by omega) hdisj hcard]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : t i + 2 * akShiftIdx s (t i) ≤ n := by
    rw [← hcard i]
    simpa [Fintype.card_fin] using (X i).card_le_univ
  exact (Finset.weightedTInterMax_inv_nat_eq_akMeasure hs hle).symm

private lemma exists_pairwiseDisjoint_card_eq {n s : ℕ} (m : Fin s → ℕ)
    (hm : ∑ i : Fin s, m i ≤ n) :
    ∃ X : Fin s → Finset (Fin n),
      Set.PairwiseDisjoint (Set.univ : Set (Fin s)) X ∧ ∀ i : Fin s, #(X i) = m i := by
  let p : Fin s → ℕ := fun i ↦ ∑ j ∈ Finset.univ.filter (· < i), m j
  have hp_add_le : ∀ i : Fin s, p i + m i ≤ ∑ j : Fin s, m j := fun i ↦ by
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := subset_univ _
    have hnot : i ∉ Finset.univ.filter (· < i) := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := m) hsub
    dsimp only [p]
    rw [Finset.sum_insert hnot] at hsum
    omega
  have hp_lt_of_lt : ∀ {i j : Fin s}, i < j → p i + m i ≤ p j := fun {i j} hij ↦ by
    have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
      intro k hk
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hk ⊢
      rcases hk with rfl | hki
      · exact hij
      · exact hki.trans hij
    have hnot : i ∉ Finset.univ.filter (· < i) := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := m) hsub
    dsimp only [p]
    rw [Finset.sum_insert hnot] at hsum
    omega
  let X : Fin s → Finset (Fin n) := fun i ↦
    Finset.univ.image fun k : Fin (m i) ↦ ⟨p i + k.val, by
      have hk := k.isLt; have hpm := hp_add_le i; omega⟩
  refine ⟨X, ?_, ?_⟩
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨k₁, _, rfl⟩ := mem_image.mp hxi
    obtain ⟨k₂, _, hk₂⟩ := mem_image.mp hxj
    have hval : p j + k₂.val = p i + k₁.val := congrArg Fin.val hk₂
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hp_lt_of_lt hlt; omega
    · have := hp_lt_of_lt hgt; omega
  · intro i
    have hinj : Function.Injective fun k : Fin (m i) ↦
        (⟨p i + k.val, by have hk := k.isLt; have hpm := hp_add_le i; omega⟩ : Fin n) := by
      intro k₁ k₂ hEq
      simp only [Fin.mk.injEq] at hEq
      exact Fin.ext (by omega)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **Exact weighted product theorem (density form)**: if `3 ≤ s` and
`∑ i, (t i + 2 * akShiftIdx s (t i)) ≤ n`, then
`pMax n s t = ∏ i, weightedTInterMax n (t i) (1 / s)`. -/
theorem pMax_eq_prod_weightedTInterMax {n s : ℕ} (hs : 3 ≤ s) {t : Fin s → ℕ}
    (hle : ∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) ≤ n) :
    pMax n s t = ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) := by
  refine le_antisymm (pMax_le_prod_weightedTInterMax (by omega) t) ?_
  obtain ⟨X, hdisj, hcard⟩ :=
    exists_pairwiseDisjoint_card_eq (fun i ↦ t i + 2 * akShiftIdx s (t i)) hle
  have hwt := isWordTIntersecting_prodAkWordFamily (t := t) (fun i ↦ (hcard i).le)
  have hdens := card_div_pow_prodAkWordFamily hs hdisj hcard
  exact hdens ▸ card_div_pow_le_pMax hwt

/-- **Exact weighted product theorem (extremal family form)**: if `3 ≤ s`,
`∑ i, (t i + 2 * akShiftIdx s (t i)) ≤ n`, and `𝒢 ⊆ [s]^n` is a maximal `t`-intersecting
family, then `#𝒢 / s ^ n = ∏ i, weightedTInterMax n (t i) (1 / s)`. -/
theorem card_div_pow_eq_prod_weightedTInterMax_of_max {n s : ℕ} (hs : 3 ≤ s) {t : Fin s → ℕ}
    (hle : ∑ i : Fin s, (t i + 2 * akShiftIdx s (t i)) ≤ n) {𝒢 : Finset (Fin n → Fin s)}
    (h𝒢 : IsWordTIntersecting t (𝒢 : Set (Fin n → Fin s)))
    (hmax : #𝒢 = maxTupleTInterCard n s t) :
    (#𝒢 : ℝ) / (s : ℝ) ^ n = ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) := by
  refine le_antisymm (card_div_pow_le_prod_weightedTInterMax (by omega) h𝒢) ?_
  rw [← pMax_eq_prod_weightedTInterMax hs hle, pMax_def, hmax]

/-- **Exact weighted product theorem under the linear threshold bound**: if `3 ≤ s` and
`∑ i, (t i : ℝ) ≤ ((s : ℝ) - 2) / s * n`, then
`pMax n s t = ∏ i, weightedTInterMax n (t i) (1 / s)`. -/
theorem pMax_eq_prod_weightedTInterMax_of_sum_le {n s : ℕ} (hs : 3 ≤ s) {t : Fin s → ℕ}
    (hle : ∑ i : Fin s, (t i : ℝ) ≤ ((s : ℝ) - 2) / (s : ℝ) * (n : ℝ)) :
    pMax n s t = ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) :=
  pMax_eq_prod_weightedTInterMax hs (sum_add_two_mul_akShiftIdx_le_of_sum_le hs hle)

/-- **Exact weighted product theorem (extremal family form under the linear threshold bound)**: if
`3 ≤ s`, `∑ i, (t i : ℝ) ≤ ((s : ℝ) - 2) / s * n`, and `𝒢 ⊆ [s]^n` is a maximal
`t`-intersecting family, then `#𝒢 / s ^ n = ∏ i, weightedTInterMax n (t i) (1 / s)`. -/
theorem card_div_pow_eq_prod_weightedTInterMax_of_sum_le {n s : ℕ} (hs : 3 ≤ s) {t : Fin s → ℕ}
    (hle : ∑ i : Fin s, (t i : ℝ) ≤ ((s : ℝ) - 2) / (s : ℝ) * (n : ℝ))
    {𝒢 : Finset (Fin n → Fin s)} (h𝒢 : IsWordTIntersecting t (𝒢 : Set (Fin n → Fin s)))
    (hmax : #𝒢 = maxTupleTInterCard n s t) :
    (#𝒢 : ℝ) / (s : ℝ) ^ n = ∏ i : Fin s, weightedTInterMax n (t i) (1 / (s : ℝ)) :=
  card_div_pow_eq_prod_weightedTInterMax_of_max hs
    (sum_add_two_mul_akShiftIdx_le_of_sum_le hs hle) h𝒢 hmax

end RepairedMain2

/-! ### 5. Intended-domain non-vacuity and non-dictator witness -/

section Witnesses

/-- Intended-domain non-vacuity and non-dictator witness for the general weighted product theorem
at `s = 3`, `n = 9`, `t = ![3, 0, 0]`:
- `Fin 9 → Fin 3` is nontrivial and `Finset.akShiftIdx 3 3 = 1`, placing `t 0 = 3 ≥ s` strictly in
  the shifted Ahlswede–Khachatrian regime;
- both the linear sufficient condition `∑ i, t i ≤ ((3 - 2) / 3) * 9` and the clamped shift-sum
  bound `∑ i, (t i + 2 * akShiftIdx 3 (t i)) = 5 ≤ 9` hold;
- `pMax 9 3 ![3, 0, 0]` equals the weighted product
  `∏ i, weightedTInterMax 9 (t i) (1 / 3) = 11 / 243`, strictly exceeding the dictator density
  `3 ^ (-3 : ℤ) = 9 / 243`. -/
theorem exists_weighted_general_witness :
    Nontrivial (Fin 9 → Fin 3) ∧
      Finset.akShiftIdx 3 3 = 1 ∧
      (∑ i : Fin 3, ((![3, 0, 0] : Fin 3 → ℕ) i : ℝ)) ≤ ((3 : ℝ) - 2) / 3 * 9 ∧
      ∑ i : Fin 3,
        ((![3, 0, 0] : Fin 3 → ℕ) i +
          2 * Finset.akShiftIdx 3 ((![3, 0, 0] : Fin 3 → ℕ) i)) = 5 ∧
      pMax 9 3 ![3, 0, 0] =
        ∏ i : Fin 3, Finset.weightedTInterMax 9 ((![3, 0, 0] : Fin 3 → ℕ) i) (1 / 3) ∧
      pMax 9 3 ![3, 0, 0] = 11 / 243 ∧
      (3 : ℝ) ^ (-(3 : ℤ)) < pMax 9 3 ![3, 0, 0] := by
  have hak3 : Finset.akShiftIdx 3 3 = 1 := by
    rw [Finset.akShiftIdx_def]
    decide
  have hak0 : Finset.akShiftIdx 3 0 = 0 :=
    Finset.akShiftIdx_of_le (Or.inr (by omega))
  have h0 : (![3, 0, 0] : Fin 3 → ℕ) 0 = 3 := rfl
  have h1 : (![3, 0, 0] : Fin 3 → ℕ) 1 = 0 := rfl
  have h2 : (![3, 0, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hlin : (∑ i : Fin 3, ((![3, 0, 0] : Fin 3 → ℕ) i : ℝ)) ≤ ((3 : ℝ) - 2) / 3 * 9 := by
    rw [Fin.sum_univ_three, h0, h1, h2]
    norm_num
  have hshift : ∑ i : Fin 3,
      ((![3, 0, 0] : Fin 3 → ℕ) i +
        2 * Finset.akShiftIdx 3 ((![3, 0, 0] : Fin 3 → ℕ) i)) = 5 := by
    rw [Fin.sum_univ_three, h0, h1, h2, hak3, hak0]
  have hp_prod : pMax 9 3 ![3, 0, 0] =
      ∏ i : Fin 3, Finset.weightedTInterMax 9 ((![3, 0, 0] : Fin 3 → ℕ) i) (1 / 3) := by
    have hp := pMax_eq_prod_weightedTInterMax (n := 9) (s := 3) (t := ![3, 0, 0]) (by omega)
      (by rw [hshift]; omega)
    norm_num at hp
    exact hp
  have hw3 : Finset.weightedTInterMax 9 3 (1 / (3 : ℝ)) = 11 / 243 := by
    have hle : 3 + 2 * Finset.akShiftIdx 3 3 ≤ 9 := by rw [hak3]; omega
    have hwt := Finset.weightedTInterMax_inv_nat_eq_akMeasure (s := 3) (n := 9) (t := 3)
      (by omega) hle
    norm_num at hwt
    rw [hwt, hak3, Finset.akMeasure_eq_sum_choose]
    have hIcc : Finset.Icc (3 + 1) (3 + 2 * 1) = {4, 5} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num [Nat.choose]
  have hw0 : Finset.weightedTInterMax 9 0 (1 / (3 : ℝ)) = 1 :=
    Finset.weightedTInterMax_zero_right 9 (by norm_num) (by norm_num)
  have hp_val : pMax 9 3 ![3, 0, 0] = 11 / 243 := by
    rw [hp_prod, Fin.prod_univ_three, h0, h1, h2, hw3, hw0]
    norm_num
  have hgt : (3 : ℝ) ^ (-(3 : ℤ)) < pMax 9 3 ![3, 0, 0] := by
    rw [hp_val]
    norm_num
  exact ⟨inferInstance, hak3, hlin, hshift, hp_prod, hp_val, hgt⟩

end Witnesses

end Papers.arxiv_2408_08221
