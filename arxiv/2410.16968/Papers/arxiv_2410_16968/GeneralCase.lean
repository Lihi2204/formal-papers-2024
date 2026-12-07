module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SubwordComplexity
public import Papers.arxiv_2410_16968.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gamechanger Probabilities and Random Minimizer Density in the General Case

This module formalizes the probabilistic characterization of gamechangers and the exact
word-averaged representation of random minimizer expected density $\mathcal{DR}_\sigma(k, w)$
from Shay Golan and Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v2`,
`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- **Distinct $k$-mers and $k$-suffix uniqueness**:
  `kmerFinset`, `distinctKMers`, `one_le_distinctKMers`, `distinctKMers_le`,
  `distinctKMers_le_succ`, `distinctKMers_eq_subwordComplexity`, `suffixRepeated`,
  `hasUniqueSuffixKMer`, `isSuffixRepeated`, `hasUniqueSuffixKMer_of_distinctKMers_eq_succ`.
- **Gamechanger probability and random density**:
  `probGamechanger`, `probGamechanger_eq_div_card_orderPerm`,
  `probGamechanger_eq_of_hasUniqueSuffixKMer`, `probGamechanger_eq_of_suffixRepeated`,
  `probGamechanger_eq_of_pos`, `probGamechanger_eq_two_div_succ_of_distinct`,
  `randDensity_eq_avg_probGamechanger`, `densityFactor_eq_avg_probGamechanger`.
- **Concrete sanity check**:
  `probGamechanger_fin2_witness` at $\sigma = 2, k = 2, w = 2$.

## Source correspondence

Corresponds to Section 2 (`Computing Expected Density in The General Case`)
and the distinct-$k$-mer observation opening Section 3 (`The Case $w \le k$`)
of `arxiv.tex` (`arXiv:2410.16968v2`):
- Distinct $k$-mer count $\mathrm{kmers}(u)$: `kmerFinset`, `distinctKMers`,
  `distinctKMers_eq_subwordComplexity`.
- Gamechanger probability $P_{\sigma, k}(v)$ (Lemma 1): `probGamechanger`,
  `probGamechanger_eq_of_hasUniqueSuffixKMer`, `probGamechanger_eq_of_suffixRepeated`,
  `probGamechanger_eq_of_pos`, `probGamechanger_eq_two_div_succ_of_distinct`.
- Averaging identity for $\mathcal{DR}_\sigma(k, w)$ (Lemma 2):
  `randDensity_eq_avg_probGamechanger`.
-/

@[expose] public section

namespace Papers.arxiv_2410_16968

section DistinctKMersAndSuffix

/-- The finset of all distinct $k$-mers occurring in `u : WordLen σ m` when `k ≤ m`. -/
def kmerFinset (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m := by omega) :
    Finset (WordLen σ k) :=
  (Finset.univ : Finset (Fin (m - k + 1))).image
    (fun j ↦ kmerAt k u j.1 (by have := j.isLt; omega))

/-- Definitional unfolding of `kmerFinset`. -/
theorem kmerFinset_def (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    kmerFinset k u hk =
      (Finset.univ : Finset (Fin (m - k + 1))).image
        (fun j ↦ kmerAt k u j.1 (by have := j.isLt; omega)) :=
  rfl

/-- Membership characterization for `kmerFinset k u hk`. -/
@[simp, grind =]
theorem mem_kmerFinset (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) (x : WordLen σ k) :
    x ∈ kmerFinset k u hk ↔
      ∃ j : Fin (m - k + 1), kmerAt k u j.1 (by have := j.isLt; omega) = x := by
  simp [kmerFinset]

/-- Every $k$-mer extracted at an offset `j` with `j + k ≤ m` lies in `kmerFinset k u hk`. -/
theorem kmerAt_mem_kmerFinset (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (j : ℕ) (hj : j + k ≤ m)
    (hk : k ≤ m := by omega) :
    kmerAt k u j hj ∈ kmerFinset k u hk :=
  (mem_kmerFinset k u hk _).mpr ⟨⟨j, by omega⟩, rfl⟩

/-- Nonemptiness of `kmerFinset k u hk`. -/
theorem kmerFinset_nonempty (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    (kmerFinset k u hk).Nonempty :=
  ⟨kmerAt k u 0 (by omega), kmerAt_mem_kmerFinset k u 0 (by omega) hk⟩

/-- Explicit image form of `kmerFinset k v` over `Fin (w + 1)` for `v : WordLen σ (w + k)`. -/
theorem kmerFinset_add_eq_image {σ k w : ℕ} (v : WordLen σ (w + k)) :
    kmerFinset k v =
      (Finset.univ : Finset (Fin (w + 1))).image
        (fun j ↦ kmerAt k v j.1 (by have := j.isLt; omega)) := by
  ext x
  simp only [mem_kmerFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.1, by have := j.isLt; omega⟩, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.1, by have := j.isLt; omega⟩, hj⟩

/-- Membership characterization for `kmerFinset k v` on `v : WordLen σ (w + k)`. -/
theorem mem_kmerFinset_add {σ k w : ℕ} (v : WordLen σ (w + k)) (x : WordLen σ k) :
    x ∈ kmerFinset k v ↔
      ∃ j : Fin (w + 1), kmerAt k v j.1 (by have := j.isLt; omega) = x := by
  rw [kmerFinset_add_eq_image]
  simp

/-- The number $\mathrm{kmers}(u)$ of distinct $k$-mers occurring in `u : WordLen σ m`. -/
def distinctKMers (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m := by omega) : ℕ :=
  (kmerFinset k u hk).card

/-- Definitional unfolding of `distinctKMers`. -/
theorem distinctKMers_def (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    distinctKMers k u hk = (kmerFinset k u hk).card :=
  rfl

/-- Every word of length $m \ge k$ contains at least one $k$-mer. -/
theorem one_le_distinctKMers (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    1 ≤ distinctKMers k u hk :=
  Finset.Nonempty.card_pos (kmerFinset_nonempty k u hk)

/-- Strict positivity of `distinctKMers k u hk`. -/
theorem distinctKMers_pos (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    0 < distinctKMers k u hk :=
  one_le_distinctKMers k u hk

/-- Upper bound on the number of distinct $k$-mers in a word of length $m \ge k$. -/
theorem distinctKMers_le (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    distinctKMers k u hk ≤ m - k + 1 := by
  rw [distinctKMers_def, kmerFinset_def]
  exact (Finset.card_image_le).trans_eq (Finset.card_fin (m - k + 1))

/-- A word of length $w + k$ contains at most $w + 1$ distinct $k$-mers. -/
theorem distinctKMers_le_succ {σ k w : ℕ} (v : WordLen σ (w + k)) :
    distinctKMers k v ≤ w + 1 := by
  have h := distinctKMers_le k v (by omega)
  omega

/-- Bridge between `distinctKMers` on fixed-length words and `List.subwordComplexity` on the
underlying list. -/
theorem distinctKMers_eq_subwordComplexity (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (hk : k ≤ m) :
    distinctKMers k u hk = u.1.subwordComplexity k := by
  have hinj : Function.Injective (fun x : WordLen σ k ↦ x.1) := fun _ _ h ↦ WordLen.ext h
  rw [distinctKMers_def, List.subwordComplexity_def, List.subwordSet_def,
    ← Finset.card_image_of_injective (kmerFinset k u hk) hinj,
    kmerFinset_def, Finset.image_image]
  congr 1
  ext l
  simp only [Function.comp_apply, val_kmerAt, sliceAt_def, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_range, u.2]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.1, by have := j.isLt; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩

/-- Characterization of when all $w + 1$ $k$-mers of `v : WordLen σ (w + k)` are distinct. -/
theorem distinctKMers_eq_succ_iff_injective {σ k w : ℕ} (v : WordLen σ (w + k)) :
    distinctKMers k v = w + 1 ↔
      Function.Injective (fun j : Fin (w + 1) ↦ kmerAt k v j.1 (by have := j.isLt; omega)) := by
  rw [distinctKMers_def, kmerFinset_add_eq_image]
  simpa [Finset.card_fin, Set.InjOn, Function.Injective] using
    (Finset.card_image_iff (s := (Finset.univ : Finset (Fin (w + 1))))
      (f := fun j : Fin (w + 1) ↦ kmerAt k v j.1 (by have := j.isLt; omega)))

/-- Predicate expressing that the $k$-suffix of `v : WordLen σ (w + k)` occurs at least once
earlier in `v` (at some position $j < w$). -/
def suffixRepeated (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) : Prop :=
  ∃ j : Fin w, kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v w

/-- Definitional unfolding of `suffixRepeated`. -/
theorem suffixRepeated_def (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) :
    suffixRepeated k w v =
      ∃ j : Fin w, kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v w :=
  rfl

/-- Predicate expressing that the $k$-suffix of `v : WordLen σ (w + k)` has no earlier occurrence
in `v`. -/
def hasUniqueSuffixKMer (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) : Prop :=
  ¬ suffixRepeated k w v

/-- Definitional unfolding of `hasUniqueSuffixKMer`. -/
theorem hasUniqueSuffixKMer_def (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) :
    hasUniqueSuffixKMer k w v = ¬ suffixRepeated k w v :=
  rfl

/-- Universal quantifier characterization of `hasUniqueSuffixKMer`. -/
theorem hasUniqueSuffixKMer_iff_forall (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) :
    hasUniqueSuffixKMer k w v ↔
      ∀ j : Fin w, kmerAt k v j.1 (by have := j.isLt; omega) ≠ kmerAt k v w := by
  simp [hasUniqueSuffixKMer, suffixRepeated]

/-- Bounded `Fin (w + 1)` characterization of `hasUniqueSuffixKMer`. -/
theorem hasUniqueSuffixKMer_iff_forall_fin_succ (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) :
    hasUniqueSuffixKMer k w v ↔
      ∀ j : Fin (w + 1), j.1 < w → kmerAt k v j.1 (by have := j.isLt; omega) ≠ kmerAt k v w := by
  rw [hasUniqueSuffixKMer_iff_forall]
  constructor
  · intro h j hj
    exact h ⟨j.1, hj⟩
  · intro h j
    exact h ⟨j.1, by have := j.isLt; omega⟩ j.isLt

instance instDecidablePredSuffixRepeated (k w σ : ℕ) :
    DecidablePred (suffixRepeated k w (σ := σ)) :=
  fun v ↦ inferInstanceAs
    (Decidable (∃ j : Fin w, kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v w))

instance instDecidablePredHasUniqueSuffixKMer (k w σ : ℕ) :
    DecidablePred (hasUniqueSuffixKMer k w (σ := σ)) :=
  fun v ↦ inferInstanceAs (Decidable (¬ suffixRepeated k w v))

/-- Boolean decision procedure for `suffixRepeated k w v`. -/
def isSuffixRepeated (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) : Bool :=
  decide (suffixRepeated k w v)

/-- Boolean equivalence `isSuffixRepeated k w v = true ↔ suffixRepeated k w v`. -/
@[simp, grind =]
theorem isSuffixRepeated_eq_true_iff (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) :
    isSuffixRepeated k w v = true ↔ suffixRepeated k w v :=
  iff_of_eq decide_eq_true_eq

/-- If all $w + 1$ $k$-mers of `v : WordLen σ (w + k)` are distinct, then the $k$-suffix of `v`
has no earlier occurrence. -/
theorem hasUniqueSuffixKMer_of_distinctKMers_eq_succ {σ k w : ℕ} (v : WordLen σ (w + k))
    (h : distinctKMers k v = w + 1) : hasUniqueSuffixKMer k w v := by
  rw [hasUniqueSuffixKMer_iff_forall]
  have hinj := (distinctKMers_eq_succ_iff_injective v).mp h
  intro j heq
  have hjw : (⟨j.1, by have := j.isLt; omega⟩ : Fin (w + 1)) = ⟨w, by omega⟩ := hinj heq
  have hval := congrArg Fin.val hjw
  exact j.isLt.ne hval

end DistinctKMersAndSuffix

section GamechangerProbability

/-- The probability $P_{\sigma, k}(v)$ that a $(w + k)$-word `v` is a gamechanger for a uniformly
random order $\rho \in \mathrm{Perm}(\sigma, k)$. -/
def probGamechanger (σ k w : ℕ) (v : WordLen σ (w + k)) : ℚ :=
  ((Finset.univ.filter (fun ρ : OrderPerm σ k ↦ IsGamechanger ρ v)).card : ℚ) /
    (Nat.factorial (σ ^ k) : ℚ)

/-- Definitional unfolding of `probGamechanger`. -/
theorem probGamechanger_def (σ k w : ℕ) (v : WordLen σ (w + k)) :
    probGamechanger σ k w v =
      ((Finset.univ.filter (fun ρ : OrderPerm σ k ↦ IsGamechanger ρ v)).card : ℚ) /
        (Nat.factorial (σ ^ k) : ℚ) :=
  rfl

/-- Alternate expression for `probGamechanger` dividing by `Fintype.card (OrderPerm σ k)`. -/
theorem probGamechanger_eq_div_card_orderPerm (σ k w : ℕ) (v : WordLen σ (w + k)) :
    probGamechanger σ k w v =
      ((Finset.univ.filter (fun ρ : OrderPerm σ k ↦ IsGamechanger ρ v)).card : ℚ) /
        (Fintype.card (OrderPerm σ k) : ℚ) := by
  rw [probGamechanger_def, card_orderPerm]

/-- Nonnegativity of `probGamechanger`. -/
theorem probGamechanger_nonneg (σ k w : ℕ) (v : WordLen σ (w + k)) :
    0 ≤ probGamechanger σ k w v := by
  rw [probGamechanger_def]
  positivity

/-- Upper bound `probGamechanger σ k w v ≤ 1`. -/
theorem probGamechanger_le_one (σ k w : ℕ) (v : WordLen σ (w + k)) :
    probGamechanger σ k w v ≤ 1 := by
  rw [probGamechanger_eq_div_card_orderPerm]
  have hcard_pos : (0 : ℚ) < (Fintype.card (OrderPerm σ k) : ℚ) := by
    rw [card_orderPerm]
    exact_mod_cast Nat.factorial_pos (σ ^ k)
  rw [div_le_one hcard_pos]
  exact_mod_cast Finset.card_filter_le (Finset.univ : Finset (OrderPerm σ k))
    (fun ρ ↦ IsGamechanger ρ v)

private def minOrdersFinset {σ k : ℕ} (S : Finset (WordLen σ k)) (x : WordLen σ k) :
    Finset (OrderPerm σ k) :=
  Finset.univ.filter (fun ρ : OrderPerm σ k ↦ ∀ u ∈ S, ρ x ≤ ρ u)

private lemma mem_minOrdersFinset {σ k : ℕ} (S : Finset (WordLen σ k)) (x : WordLen σ k)
    (ρ : OrderPerm σ k) :
    ρ ∈ minOrdersFinset S x ↔ ∀ u ∈ S, ρ x ≤ ρ u := by
  simp [minOrdersFinset]

private lemma card_minOrdersFinset_eq {σ k : ℕ} (S : Finset (WordLen σ k)) {x y : WordLen σ k}
    (hx : x ∈ S) (hy : y ∈ S) :
    (minOrdersFinset S x).card = (minOrdersFinset S y).card := by
  let τ : Equiv.Perm (WordLen σ k) := Equiv.swap x y
  have hτ_mem : ∀ u, τ u ∈ S ↔ u ∈ S := by
    intro u
    by_cases hux : u = x
    · subst hux
      simp [τ, hx, hy]
    · by_cases huy : u = y
      · subst huy
        simp [τ, hx, hy]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hux huy]
  refine Finset.card_bij (fun ρ _ ↦ τ.trans ρ) ?_ ?_ ?_
  · intro ρ hρ
    rw [mem_minOrdersFinset] at hρ ⊢
    intro u hu
    change ρ (τ y) ≤ ρ (τ u)
    rw [show τ y = x from Equiv.swap_apply_right x y]
    exact hρ (τ u) ((hτ_mem u).mpr hu)
  · intro ρ₁ _ ρ₂ _ hEq
    refine Equiv.ext fun z ↦ ?_
    have hz := DFunLike.congr_fun hEq (τ z)
    change ρ₁ (τ (τ z)) = ρ₂ (τ (τ z)) at hz
    simpa [τ] using hz
  · intro σ' hσ'
    refine ⟨τ.trans σ', ?_, ?_⟩
    · rw [mem_minOrdersFinset] at hσ' ⊢
      intro u hu
      change σ' (τ x) ≤ σ' (τ u)
      rw [show τ x = y from Equiv.swap_apply_left x y]
      exact hσ' (τ u) ((hτ_mem u).mpr hu)
    · refine Equiv.ext fun z ↦ ?_
      change σ' (τ (τ z)) = σ' z
      simp [τ]

private lemma card_minOrdersFinset_div_factorial {σ k : ℕ} {S : Finset (WordLen σ k)}
    {x₀ : WordLen σ k} (hx₀ : x₀ ∈ S) :
    ((minOrdersFinset S x₀).card : ℚ) / (Nat.factorial (σ ^ k) : ℚ) = 1 / (S.card : ℚ) := by
  have hSne : S.Nonempty := ⟨x₀, hx₀⟩
  have huniv : (Finset.univ : Finset (OrderPerm σ k)) = S.biUnion (minOrdersFinset S) := by
    ext ρ
    simp only [Finset.mem_univ, Finset.mem_biUnion, mem_minOrdersFinset, true_iff]
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S ρ hSne
    exact ⟨x, hx, fun u hu ↦ hmin u hu⟩
  have hdisj : (S : Set (WordLen σ k)).PairwiseDisjoint (minOrdersFinset S) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [Function.onFun, Finset.disjoint_left]
    intro ρ hρx hρy
    rw [mem_minOrdersFinset] at hρx hρy
    exact hxy (ρ.injective (le_antisymm (hρx y hy) (hρy x hx)))
  have hcard_nat : Nat.factorial (σ ^ k) = S.card * (minOrdersFinset S x₀).card := by
    rw [← card_orderPerm σ k, ← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
    calc
      ∑ x ∈ S, (minOrdersFinset S x).card
        = ∑ _x ∈ S, (minOrdersFinset S x₀).card :=
          Finset.sum_congr rfl fun x hx ↦ card_minOrdersFinset_eq S hx hx₀
      _ = S.card * (minOrdersFinset S x₀).card := by simp
  have hS_pos : (0 : ℚ) < (S.card : ℚ) := by
    exact_mod_cast Finset.Nonempty.card_pos hSne
  have hfac_pos : (0 : ℚ) < (Nat.factorial (σ ^ k) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (σ ^ k)
  have hcard_q :
      (Nat.factorial (σ ^ k) : ℚ) = (S.card : ℚ) * ((minOrdersFinset S x₀).card : ℚ) := by
    exact_mod_cast hcard_nat
  rw [div_eq_div_iff hfac_pos.ne' hS_pos.ne', hcard_q]
  ring

private lemma isGamechanger_iff_mem_minOrdersFinset_or {σ k w : ℕ} (v : WordLen σ (w + k))
    (huniq : hasUniqueSuffixKMer k w v) (ρ : OrderPerm σ k) :
    IsGamechanger ρ v ↔
      ρ ∈ minOrdersFinset (kmerFinset k v) (kmerAt k v 0) ∨
        ρ ∈ minOrdersFinset (kmerFinset k v) (kmerAt k v w) := by
  rw [isGamechanger_iff]
  have hsuf : ∀ j : Fin (w + 1), j.1 < w →
      kmerAt k v j.1 (by have := j.isLt; omega) ≠ kmerAt k v w :=
    (hasUniqueSuffixKMer_iff_forall_fin_succ k w v).mp huniq
  have hpref :
      (∀ j : Fin (w + 1), ρ (kmerAt k v 0) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ↔
        ρ ∈ minOrdersFinset (kmerFinset k v) (kmerAt k v 0) := by
    rw [mem_minOrdersFinset, kmerFinset_add_eq_image]
    simp
  have hlast :
      (∀ j : Fin (w + 1), ρ (kmerAt k v w) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ↔
        ρ ∈ minOrdersFinset (kmerFinset k v) (kmerAt k v w) := by
    rw [mem_minOrdersFinset, kmerFinset_add_eq_image]
    simp
  rw [hpref, hlast, and_iff_left hsuf]

private lemma isGamechanger_iff_mem_minOrdersFinset_of_repeated {σ k w : ℕ}
    (v : WordLen σ (w + k)) (hrep : suffixRepeated k w v) (ρ : OrderPerm σ k) :
    IsGamechanger ρ v ↔ ρ ∈ minOrdersFinset (kmerFinset k v) (kmerAt k v 0) := by
  rw [isGamechangerProp_def]
  have hnot_suf : ¬ ∀ j : Fin (w + 1), j.1 < w →
      ρ (kmerAt k v w) < ρ (kmerAt k v j.1 (by have := j.isLt; omega)) := by
    intro h
    rcases hrep with ⟨j, hj⟩
    have hlt := h ⟨j.1, by have := j.isLt; omega⟩ j.isLt
    have hj' : kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v w := hj
    rw [hj'] at hlt
    exact lt_irrefl _ hlt
  have hpref :
      (∀ j : Fin (w + 1), ρ (kmerAt k v 0) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ↔
        ρ ∈ minOrdersFinset (kmerFinset k v) (kmerAt k v 0) := by
    rw [mem_minOrdersFinset, kmerFinset_add_eq_image]
    simp
  rw [hpref, or_iff_left hnot_suf]

/-- If `1 ≤ w` and the $k$-suffix of `v : WordLen σ (w + k)` has no earlier occurrence in `v`,
then `probGamechanger σ k w v = 2 / (distinctKMers k v : ℚ)`. -/
theorem probGamechanger_eq_of_hasUniqueSuffixKMer {σ k w : ℕ} (hw : 1 ≤ w)
    {v : WordLen σ (w + k)} (huniq : hasUniqueSuffixKMer k w v) :
    probGamechanger σ k w v = 2 / (distinctKMers k v : ℚ) := by
  let S := kmerFinset k v
  let p₀ := kmerAt k v 0
  let pLast := kmerAt k v w
  have hp₀ : p₀ ∈ S := kmerAt_mem_kmerFinset k v 0 (by omega) (by omega)
  have hpLast : pLast ∈ S := kmerAt_mem_kmerFinset k v w (by omega) (by omega)
  have hne : p₀ ≠ pLast :=
    (hasUniqueSuffixKMer_iff_forall k w v).mp huniq ⟨0, hw⟩
  have hdisj : Disjoint (minOrdersFinset S p₀) (minOrdersFinset S pLast) := by
    rw [Finset.disjoint_left]
    intro ρ h0 hLast
    rw [mem_minOrdersFinset] at h0 hLast
    exact hne (ρ.injective (le_antisymm (h0 pLast hpLast) (hLast p₀ hp₀)))
  have hfilter :
      Finset.univ.filter (fun ρ : OrderPerm σ k ↦ IsGamechanger ρ v) =
        minOrdersFinset S p₀ ∪ minOrdersFinset S pLast := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact isGamechanger_iff_mem_minOrdersFinset_or v huniq ρ
  rw [probGamechanger_def, hfilter, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div,
    card_minOrdersFinset_div_factorial hp₀, card_minOrdersFinset_div_factorial hpLast,
    distinctKMers_def]
  ring

/-- If the $k$-suffix of `v : WordLen σ (w + k)` repeats an earlier $k$-mer in `v`, then
`probGamechanger σ k w v = 1 / (distinctKMers k v : ℚ)`. -/
theorem probGamechanger_eq_of_suffixRepeated {σ k w : ℕ} {v : WordLen σ (w + k)}
    (hrep : suffixRepeated k w v) :
    probGamechanger σ k w v = 1 / (distinctKMers k v : ℚ) := by
  let S := kmerFinset k v
  let p₀ := kmerAt k v 0
  have hp₀ : p₀ ∈ S := kmerAt_mem_kmerFinset k v 0 (by omega) (by omega)
  have hfilter :
      Finset.univ.filter (fun ρ : OrderPerm σ k ↦ IsGamechanger ρ v) = minOrdersFinset S p₀ := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isGamechanger_iff_mem_minOrdersFinset_of_repeated v hrep ρ
  rw [probGamechanger_def, hfilter, card_minOrdersFinset_div_factorial hp₀, distinctKMers_def]

/-- Exact gamechanger probability $P_{\sigma, k}(v)$ for $1 \le w$: equals $2 / \mathrm{kmers}(v)$
when the $k$-suffix of `v` is unique in `v`, and $1 / \mathrm{kmers}(v)$ otherwise. -/
theorem probGamechanger_eq_of_pos {σ k w : ℕ} (hw : 1 ≤ w) (v : WordLen σ (w + k)) :
    probGamechanger σ k w v =
      if hasUniqueSuffixKMer k w v then
        2 / (distinctKMers k v : ℚ)
      else
        1 / (distinctKMers k v : ℚ) := by
  split_ifs with huniq
  · exact probGamechanger_eq_of_hasUniqueSuffixKMer hw huniq
  · have hrep : suffixRepeated k w v := by
      simpa [hasUniqueSuffixKMer] using huniq
    exact probGamechanger_eq_of_suffixRepeated hrep

/-- Single-fraction form of `probGamechanger_eq_of_pos`. -/
theorem probGamechanger_eq_ite_div {σ k w : ℕ} (hw : 1 ≤ w) (v : WordLen σ (w + k)) :
    probGamechanger σ k w v =
      (if hasUniqueSuffixKMer k w v then (2 : ℚ) else 1) / (distinctKMers k v : ℚ) := by
  rw [probGamechanger_eq_of_pos hw v]
  split_ifs <;> rfl

/-- When all $w + 1$ $k$-mers of `v : WordLen σ (w + k)` are distinct and $1 \le w$, the
gamechanger probability equals $2 / (w + 1)$. -/
theorem probGamechanger_eq_two_div_succ_of_distinct {σ k w : ℕ} (hw : 1 ≤ w)
    {v : WordLen σ (w + k)} (hdist : distinctKMers k v = w + 1) :
    probGamechanger σ k w v = 2 / ((w : ℚ) + 1) := by
  have huniq := hasUniqueSuffixKMer_of_distinctKMers_eq_succ v hdist
  rw [probGamechanger_eq_of_hasUniqueSuffixKMer hw huniq, hdist]
  push_cast
  rfl

end GamechangerProbability

section RandomDensityFormula

/-- Averaging identity expressing the expected density $\mathcal{DR}_\sigma(k, w)$ of a random
minimizer as the average of `probGamechanger σ k w v` over all $\sigma$-ary $(w + k)$-words
`v`. -/
theorem randDensity_eq_avg_probGamechanger (σ k w : ℕ) :
    randDensity σ k w =
      (∑ v : WordLen σ (w + k), probGamechanger σ k w v) / (σ : ℚ) ^ (w + k) := by
  have hcount :
      (∑ ρ : OrderPerm σ k, ((gamechangerFinset ρ w).card : ℚ)) =
        ∑ v : WordLen σ (w + k),
          ((Finset.univ.filter (fun ρ : OrderPerm σ k ↦ IsGamechanger ρ v)).card : ℚ) := by
    have hL :
        (∑ ρ : OrderPerm σ k, ((gamechangerFinset ρ w).card : ℚ)) =
          ∑ ρ : OrderPerm σ k, ∑ v : WordLen σ (w + k),
            if IsGamechanger ρ v then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [gamechangerFinset_def, Finset.card_filter]
      simp
    have hR :
        (∑ v : WordLen σ (w + k),
            ((Finset.univ.filter (fun ρ : OrderPerm σ k ↦ IsGamechanger ρ v)).card : ℚ)) =
          ∑ v : WordLen σ (w + k), ∑ ρ : OrderPerm σ k,
            if IsGamechanger ρ v then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_filter]
      simp
    rw [hL, hR, Finset.sum_comm]
  rw [randDensity_def]
  simp_rw [gamechangerDensity_def, probGamechanger_def, ← Finset.sum_div, div_div]
  rw [hcount, mul_comm ((σ : ℚ) ^ (w + k)) (Nat.factorial (σ ^ k) : ℚ)]

/-- Averaging identity for the density factor $\mathcal{DFR}_\sigma(k, w)$. -/
theorem densityFactor_eq_avg_probGamechanger (σ k w : ℕ) :
    densityFactor σ k w =
      ((w : ℚ) + 1) *
        ((∑ v : WordLen σ (w + k), probGamechanger σ k w v) / (σ : ℚ) ^ (w + k)) := by
  rw [densityFactor_def, randDensity_eq_avg_probGamechanger]

end RandomDensityFormula

section SanityWitness

/-- Concrete benchmark values at $\sigma = 2, k = 2, w = 2$:
- `0011` has $3$ distinct $2$-mers and a unique $2$-suffix, giving `probGamechanger = 2 / 3`;
- `0101` has $2$ distinct $2$-mers and a repeated $2$-suffix, giving `probGamechanger = 1 / 2`;
- `0001` has $2$ distinct $2$-mers and a unique $2$-suffix, giving `probGamechanger = 1`. -/
theorem probGamechanger_fin2_witness :
    let v₃ : WordLen 2 (2 + 2) := ⟨[0, 0, 1, 1], rfl⟩
    let v₂Rep : WordLen 2 (2 + 2) := ⟨[0, 1, 0, 1], rfl⟩
    let v₂Uniq : WordLen 2 (2 + 2) := ⟨[0, 0, 0, 1], rfl⟩
    distinctKMers 2 v₃ = 3 ∧
      probGamechanger 2 2 2 v₃ = 2 / 3 ∧
    distinctKMers 2 v₂Rep = 2 ∧
      probGamechanger 2 2 2 v₂Rep = 1 / 2 ∧
    distinctKMers 2 v₂Uniq = 2 ∧
      probGamechanger 2 2 2 v₂Uniq = 1 := by
  let v₃ : WordLen 2 (2 + 2) := ⟨[0, 0, 1, 1], rfl⟩
  let v₂Rep : WordLen 2 (2 + 2) := ⟨[0, 1, 0, 1], rfl⟩
  let v₂Uniq : WordLen 2 (2 + 2) := ⟨[0, 0, 0, 1], rfl⟩
  have h01 : kmerAt 2 v₃ 0 ≠ kmerAt 2 v₃ 1 := by
    intro h
    have := congrArg (fun x ↦ x.1) h
    rw [val_kmerAt, val_kmerAt, sliceAt_def, sliceAt_def] at this
    simp [v₃] at this
  have h02 : kmerAt 2 v₃ 0 ≠ kmerAt 2 v₃ 2 := by
    intro h
    have := congrArg (fun x ↦ x.1) h
    rw [val_kmerAt, val_kmerAt, sliceAt_def, sliceAt_def] at this
    simp [v₃] at this
  have h12 : kmerAt 2 v₃ 1 ≠ kmerAt 2 v₃ 2 := by
    intro h
    have := congrArg (fun x ↦ x.1) h
    rw [val_kmerAt, val_kmerAt, sliceAt_def, sliceAt_def] at this
    simp [v₃] at this
  have hdist3 : distinctKMers 2 v₃ = 3 := by
    rw [distinctKMers_eq_succ_iff_injective]
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab.symm h01
    · rfl
    · exact absurd hab h12
    · exact absurd hab.symm h02
    · exact absurd hab.symm h12
    · rfl
  have hp3 : probGamechanger 2 2 2 v₃ = 2 / 3 := by
    have hp := probGamechanger_eq_two_div_succ_of_distinct (by omega) hdist3
    norm_num at hp
    exact hp
  have hrep_eq : kmerAt 2 v₂Rep 0 = kmerAt 2 v₂Rep 2 := by
    ext1
    rw [val_kmerAt, val_kmerAt, sliceAt_def, sliceAt_def]
    rfl
  have hrep : suffixRepeated 2 2 v₂Rep := ⟨⟨0, by omega⟩, hrep_eq⟩
  have hrep_ne : kmerAt 2 v₂Rep 0 ≠ kmerAt 2 v₂Rep 1 := by
    intro h
    have := congrArg (fun x ↦ x.1) h
    rw [val_kmerAt, val_kmerAt, sliceAt_def, sliceAt_def] at this
    simp [v₂Rep] at this
  have hk2Rep : kmerFinset 2 v₂Rep = {kmerAt 2 v₂Rep 0, kmerAt 2 v₂Rep 1} := by
    rw [kmerFinset_add_eq_image]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hrep_eq.symm
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
  have hdist2Rep : distinctKMers 2 v₂Rep = 2 := by
    rw [distinctKMers_def, hk2Rep, Finset.card_pair hrep_ne]
  have hp2Rep : probGamechanger 2 2 2 v₂Rep = 1 / 2 := by
    rw [probGamechanger_eq_of_suffixRepeated hrep, hdist2Rep]
    norm_num
  have huniq_eq : kmerAt 2 v₂Uniq 0 = kmerAt 2 v₂Uniq 1 := by
    ext1
    rw [val_kmerAt, val_kmerAt, sliceAt_def, sliceAt_def]
    rfl
  have huniq_ne : kmerAt 2 v₂Uniq 0 ≠ kmerAt 2 v₂Uniq 2 := by
    intro h
    have := congrArg (fun x ↦ x.1) h
    rw [val_kmerAt, val_kmerAt, sliceAt_def, sliceAt_def] at this
    simp [v₂Uniq] at this
  have huniq : hasUniqueSuffixKMer 2 2 v₂Uniq := by
    rw [hasUniqueSuffixKMer_iff_forall]
    intro j
    fin_cases j
    · exact huniq_ne
    · rw [← huniq_eq]
      exact huniq_ne
  have hk2Uniq : kmerFinset 2 v₂Uniq = {kmerAt 2 v₂Uniq 0, kmerAt 2 v₂Uniq 2} := by
    rw [kmerFinset_add_eq_image]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inl huniq_eq.symm
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
  have hdist2Uniq : distinctKMers 2 v₂Uniq = 2 := by
    rw [distinctKMers_def, hk2Uniq, Finset.card_pair huniq_ne]
  have hp2Uniq : probGamechanger 2 2 2 v₂Uniq = 1 := by
    rw [probGamechanger_eq_of_hasUniqueSuffixKMer (by omega) huniq, hdist2Uniq]
    norm_num
  exact ⟨hdist3, hp3, hdist2Rep, hp2Rep, hdist2Uniq, hp2Uniq⟩

end SanityWitness

end Papers.arxiv_2410_16968
