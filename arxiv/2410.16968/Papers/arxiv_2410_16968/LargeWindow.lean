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

public import PaperLib.Combinatorics.Words.AvoidanceBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_16968.Defs

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Window Asymptotics and Window Monotonicity for Random Minimizers

This module formalizes the universal $\sigma^{-k}$ lower bound, the factor-avoidance upper bound,
the large-$w$ exponential convergence rate, window monotonicity, and the third-range open conjecture
from Shay Golan and Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v1`,
`CC BY 4.0`), under standard Lean axioms.

## Main declarations

- **Universal $\sigma^{-k}$ lower bound**:
  `minKmer`, `minKmer_def`, `inv_pow_le_gamechangerDensity`, `inv_pow_le_randDensity`.
- **Factor-avoidance upper bound**:
  `avoidsMinWord`, `avoidsMinWord_def`, `isGamechanger_kmerAt_zero_or_avoidsMinWord`,
  `card_gamechangerFinset_le_pow_add_avoids`, `gamechangerDensity_le_inv_pow_add_avoids`,
  `gamechangerDensity_le_inv_pow_add_maxAvoids`, `randDensity_le_inv_pow_add_maxAvoids`.
- **Large-$w$ asymptotic regime**:
  `randDensity_bigW_bound`, `randDensity_bigW_isBigO`, `randDensity_bigW_factor_isBigO`,
  `randDensity_bigW_ceil_isBigO`.
- **Monotonicity in $w$**:
  `markedPositions_minimizer_succ_subset`, `expectedDensityN_minimizer_succ_le`,
  `gamechangerDensity_succ_le`, `gamechangerDensity_antitone_w`,
  `randDensity_succ_le`, `randDensity_antitone_w`.
- **Third-range threshold conjecture**:
  `MediumWThresholdConjecture`, `mediumWThresholdConjecture_def`,
  `mediumWThresholdConjecture_iff`.

## Source correspondence

Corresponds to Sections 4 (`The Case w > k`) and 5 (`Discussion and Future Work`, including
Figure `\label{fig:s}` / `plot.tex`) of
`arxiv.tex` (`arXiv:2410.16968v1`):
- Universal $\sigma^{-k}$ lower bound: `inv_pow_le_gamechangerDensity`,
  `inv_pow_le_randDensity`.
- Factor-avoidance upper bound $\mathcal{DR}_\sigma(k, w) \le \sigma^{-k} +
  A_{\sigma,k}(w + k - 1) / \sigma^{w + k - 1}$:
  `card_gamechangerFinset_le_pow_add_avoids`, `gamechangerDensity_le_inv_pow_add_avoids`,
  `randDensity_le_inv_pow_add_maxAvoids`.
- Proposition `p:bigw`: `randDensity_bigW_bound`, `randDensity_bigW_isBigO`,
  `randDensity_bigW_factor_isBigO`, `randDensity_bigW_ceil_isBigO`.
- Lemma `l:Rmonotone`: `markedPositions_minimizer_succ_subset`, `gamechangerDensity_succ_le`,
  `randDensity_succ_le`, `randDensity_antitone_w`.
- Third intermediate-$w$ range conjecture: `MediumWThresholdConjecture`.

## Formalization Notes

None for Sections 4–5.
-/

@[expose] public section

namespace Papers.arxiv_2410_16968

section LowerAndAvoidanceBounds

/-- The globally $\rho$-minimal $k$-mer `ρ.symm ⟨0, ...⟩` for `ρ : OrderPerm σ k` when
$1 \le \sigma$. -/
def minKmer {σ k : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k) : WordLen σ k :=
  ρ.symm ⟨0, pow_pos (by omega : 0 < σ) k⟩

/-- Definitional unfolding of `minKmer`. -/
theorem minKmer_def {σ k : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k) :
    minKmer hσ ρ = ρ.symm ⟨0, pow_pos (by omega : 0 < σ) k⟩ :=
  rfl

/-- The rank of `minKmer hσ ρ` under `ρ` has natural-number value `0`. -/
@[simp, grind =]
theorem apply_minKmer_val {σ k : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k) :
    (ρ (minKmer hσ ρ)).1 = 0 := by
  change (ρ (ρ.symm ⟨0, pow_pos (by omega : 0 < σ) k⟩)).1 = 0
  simp

/-- Every $k$-mer `u : WordLen σ k` satisfies `ρ (minKmer hσ ρ) ≤ ρ u`. -/
theorem minKmer_le {σ k : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k) (u : WordLen σ k) :
    ρ (minKmer hσ ρ) ≤ ρ u := by
  change (ρ (minKmer hσ ρ)).1 ≤ (ρ u).1
  rw [apply_minKmer_val]
  exact Nat.zero_le _

/-- No $k$-mer `u : WordLen σ k` has strictly smaller rank than `minKmer hσ ρ` under `ρ`. -/
theorem not_lt_minKmer {σ k : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k) (u : WordLen σ k) :
    ¬ (ρ u < ρ (minKmer hσ ρ)) :=
  not_lt_of_ge (minKmer_le hσ ρ u)

/-- Any $(w + k)$-word whose $k$-prefix equals `minKmer hσ ρ` is a gamechanger for `ρ`. -/
theorem isGamechanger_of_kmerAt_zero_eq_minKmer {σ k w : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k)
    {v : WordLen σ (w + k)} (hv : kmerAt k v 0 = minKmer hσ ρ) :
    IsGamechanger ρ v := by
  refine Or.inl fun j ↦ ?_
  rw [hv]
  exact minKmer_le hσ ρ _

private theorem card_filter_kmerAt_zero_eq {σ k w : ℕ} (u : WordLen σ k) :
    ((Finset.univ : Finset (WordLen σ (w + k))).filter (fun v ↦ kmerAt k v 0 = u)).card =
      σ ^ w := by
  rw [← card_wordLen σ w, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun (y : WordLen σ w) _ ↦ (⟨u.1 ++ y.1, by simp [u.2, y.2]; omega⟩ : WordLen σ (w + k)))
    ?_ ?_ ?_
  · intro y _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply WordLen.ext
    change sliceAt (u.1 ++ y.1) 0 k = u.1
    rw [sliceAt_zero_left, List.take_left' u.2]
  · intro y₁ _ y₂ _ heq
    have hlist : u.1 ++ y₁.1 = u.1 ++ y₂.1 := congrArg Subtype.val heq
    exact WordLen.ext (List.append_cancel_left hlist)
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨_, hv⟩ := hv
    refine ⟨sliceWord v k w (by omega), Finset.mem_univ _, ?_⟩
    apply WordLen.ext
    change u.1 ++ sliceAt v.1 k w = v.1
    rw [← hv]
    change sliceAt v.1 0 k ++ sliceAt v.1 k w = v.1
    rw [← sliceAt_zero_add]
    have hlen : k + w = v.1.length := by rw [v.2]; omega
    rw [hlen, sliceAt_full]

/-- Universal lower bound on the gamechanger density of any fixed $k$-mer order `ρ`:
$\sigma^{-k} \le D_\rho$. -/
theorem inv_pow_le_gamechangerDensity {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w)
    (ρ : OrderPerm σ k) :
    1 / (σ : ℚ) ^ k ≤ gamechangerDensity ρ w := by
  have hsub :
      (Finset.univ : Finset (WordLen σ (w + k))).filter
          (fun v ↦ kmerAt k v 0 = minKmer hσ ρ) ⊆
        gamechangerFinset ρ w := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_gamechangerFinset] at hv ⊢
    exact isGamechanger_of_kmerAt_zero_eq_minKmer hσ ρ hv
  have hcard : σ ^ w ≤ (gamechangerFinset ρ w).card := by
    calc σ ^ w
        = ((Finset.univ : Finset (WordLen σ (w + k))).filter
            (fun v ↦ kmerAt k v 0 = minKmer hσ ρ)).card :=
          (card_filter_kmerAt_zero_eq (minKmer hσ ρ)).symm
      _ ≤ (gamechangerFinset ρ w).card := Finset.card_le_card hsub
  have hσ_pos : (0 : ℚ) < (σ : ℚ) := by positivity
  have hcardQ : (σ : ℚ) ^ w ≤ ((gamechangerFinset ρ w).card : ℚ) := by exact_mod_cast hcard
  rw [gamechangerDensity_def, le_div_iff₀ (pow_pos hσ_pos (w + k))]
  calc (1 / (σ : ℚ) ^ k) * (σ : ℚ) ^ (w + k)
      = (σ : ℚ) ^ w := by rw [pow_add]; field_simp
    _ ≤ ((gamechangerFinset ρ w).card : ℚ) := hcardQ

/-- Universal lower bound on the expected density of a random minimizer:
$\sigma^{-k} \le \mathcal{DR}_\sigma(k, w)$. -/
theorem inv_pow_le_randDensity {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w) :
    1 / (σ : ℚ) ^ k ≤ randDensity σ k w := by
  rw [randDensity_eq_div_card]
  have hcard_pos : (0 : ℚ) < (Fintype.card (OrderPerm σ k) : ℚ) := by
    rw [card_orderPerm]
    exact_mod_cast Nat.factorial_pos (σ ^ k)
  rw [le_div_iff₀ hcard_pos]
  calc (1 / (σ : ℚ) ^ k) * (Fintype.card (OrderPerm σ k) : ℚ)
      = ∑ _ρ : OrderPerm σ k, 1 / (σ : ℚ) ^ k := by simp [mul_comm]
    _ ≤ ∑ ρ : OrderPerm σ k, gamechangerDensity ρ w :=
        Finset.sum_le_sum fun ρ _ ↦ inv_pow_le_gamechangerDensity hσ hw ρ

/-- Predicate asserting that the length-$(w + k - 1)$ prefix of `v : WordLen σ (w + k)` avoids
the $\rho$-minimal $k$-mer `minKmer hσ ρ` as a contiguous factor. -/
def avoidsMinWord {σ k w : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k)
    (v : WordLen σ (w + k)) : Prop :=
  ¬ (minKmer hσ ρ).1 <:+: (sliceWord v 0 (w + k - 1) (by omega)).1

/-- Definitional unfolding of `avoidsMinWord`. -/
theorem avoidsMinWord_def {σ k w : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k)
    (v : WordLen σ (w + k)) :
    avoidsMinWord hσ ρ v =
      (¬ (minKmer hσ ρ).1 <:+: (sliceWord v 0 (w + k - 1) (by omega)).1) :=
  rfl

/-- Equivalence characterization of `avoidsMinWord`. -/
@[simp, grind =]
theorem avoidsMinWord_iff {σ k w : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k)
    (v : WordLen σ (w + k)) :
    avoidsMinWord hσ ρ v ↔
      ¬ (minKmer hσ ρ).1 <:+: (sliceWord v 0 (w + k - 1) (by omega)).1 :=
  Iff.rfl

instance instDecidablePredAvoidsMinWord {σ k w : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k) :
    DecidablePred (avoidsMinWord (w := w) hσ ρ) :=
  fun v ↦ inferInstanceAs
    (Decidable (¬ (minKmer hσ ρ).1 <:+: (sliceWord v 0 (w + k - 1) (by omega)).1))

/-- Every gamechanger `v : WordLen σ (w + k)` (for `1 ≤ w`) either has `kmerAt k v 0 =
minKmer hσ ρ` or its $(w + k - 1)$-prefix avoids `minKmer hσ ρ`. -/
theorem isGamechanger_kmerAt_zero_or_avoidsMinWord {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w)
    (ρ : OrderPerm σ k) {v : WordLen σ (w + k)} (hv : IsGamechanger ρ v) :
    kmerAt k v 0 = minKmer hσ ρ ∨ avoidsMinWord hσ ρ v := by
  by_cases h0 : kmerAt k v 0 = minKmer hσ ρ
  · exact Or.inl h0
  · refine Or.inr fun hinf ↦ ?_
    rcases hinf with ⟨a, b, hab⟩
    have hlen_slice : (sliceWord v 0 (w + k - 1) (by omega)).1.length = w + k - 1 :=
      (sliceWord v 0 (w + k - 1) (by omega)).2
    have hlen_ab : a.length + k + b.length = w + k - 1 := by
      have hlen_eq := congrArg List.length hab
      rw [List.length_append, List.length_append, (minKmer hσ ρ).2, hlen_slice] at hlen_eq
      exact hlen_eq
    have ha_lt : a.length < w := by omega
    have hak : a.length + k ≤ w + k - 1 := by omega
    have hkmer_eq : kmerAt k v a.length (by omega) = minKmer hσ ρ := by
      apply WordLen.ext
      change sliceAt v.1 a.length k = (minKmer hσ ρ).1
      have hs := sliceAt_kmer_eq v.1 0 (w + k - 1) a.length k hak
      rw [Nat.zero_add] at hs
      rw [← hs]
      change sliceAt (sliceWord v 0 (w + k - 1) (by omega)).1 a.length k = (minKmer hσ ρ).1
      rw [← hab]
      change ((a ++ (minKmer hσ ρ).1 ++ b).drop a.length).take k = (minKmer hσ ρ).1
      rw [List.append_assoc, List.drop_left, List.take_left' (minKmer hσ ρ).2]
    rcases hv with hpref | hsuf
    · have hle := hpref ⟨a.length, by omega⟩
      rw [hkmer_eq] at hle
      exact h0 (OrderPerm.le_antisymm ρ hle (minKmer_le hσ ρ _))
    · have hlt := hsuf ⟨a.length, by omega⟩ ha_lt
      rw [hkmer_eq] at hlt
      exact not_lt_minKmer hσ ρ _ hlt

private theorem card_filter_avoidsMinWord {σ k w : ℕ} (hσ : 1 ≤ σ) (hw : 1 ≤ w)
    (ρ : OrderPerm σ k) :
    ((Finset.univ : Finset (WordLen σ (w + k))).filter
        (fun v ↦ avoidsMinWord hσ ρ v)).card =
      σ * List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) := by
  let A := (List.wordsOfLength (Fin σ) (w + k - 1)).filter (fun x ↦ ¬ (minKmer hσ ρ).1 <:+: x)
  have hcard_prod :
      ((Finset.univ : Finset (Fin σ)) ×ˢ A).card =
        σ * List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, List.avoidsWordCount_def]
  rw [← hcard_prod]
  symm
  refine Finset.card_bij
    (fun (p : Fin σ × List (Fin σ)) hp ↦
      (⟨p.2 ++ [p.1], by
        have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
        rw [List.mem_wordsOfLength] at hx
        simp only [List.length_append, List.length_singleton, hx]
        omega⟩ : WordLen σ (w + k))) ?_ ?_ ?_
  · rintro ⟨c, x⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      List.mem_wordsOfLength, A] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine (avoidsMinWord_iff hσ ρ _).mpr ?_
    change ¬ (minKmer hσ ρ).1 <:+: sliceAt (x ++ [c]) 0 (w + k - 1)
    rw [sliceAt_zero_left, List.take_left' hp.1]
    exact hp.2
  · rintro ⟨c₁, x₁⟩ hp₁ ⟨c₂, x₂⟩ hp₂ heq
    have hx₁ : x₁.length = w + k - 1 :=
      List.mem_wordsOfLength.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).1
    have hx₂ : x₂.length = w + k - 1 :=
      List.mem_wordsOfLength.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).1
    have hlist : x₁ ++ [c₁] = x₂ ++ [c₂] := congrArg Subtype.val heq
    have htake : x₁ = x₂ := by
      have ht := congrArg (List.take (w + k - 1)) hlist
      rwa [List.take_left' hx₁, List.take_left' hx₂] at ht
    subst htake
    have hc : [c₁] = [c₂] := List.append_cancel_left hlist
    exact Prod.ext (List.singleton_inj.mp hc) rfl
  · intro v hv
    rw [Finset.mem_filter, avoidsMinWord_iff] at hv
    obtain ⟨_, hv⟩ := hv
    let x : List (Fin σ) := (sliceWord v 0 (w + k - 1) (by omega)).1
    let c : Fin σ := v.1[w + k - 1]'(by rw [v.2]; omega)
    have hx_len : x.length = w + k - 1 := (sliceWord v 0 (w + k - 1) (by omega)).2
    have hsplit : x ++ [c] = v.1 := by
      change sliceAt v.1 0 (w + k - 1) ++ [v.1[w + k - 1]'(by rw [v.2]; omega)] = v.1
      rw [sliceAt_zero_left]
      have htd := List.take_append_drop (w + k - 1) v.1
      have hdrop : v.1.drop (w + k - 1) = [v.1[w + k - 1]'(by rw [v.2]; omega)] := by
        rw [List.drop_eq_getElem_cons (by rw [v.2]; omega),
          List.drop_eq_nil_iff.mpr (by rw [v.2]; omega)]
      rwa [hdrop] at htd
    refine ⟨(c, x), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
        List.mem_wordsOfLength, A]
      exact ⟨hx_len, hv⟩
    · exact WordLen.ext hsplit

/-- Upper bound on the number of gamechangers in terms of `List.avoidsWordCount` of the
$\rho$-minimal $k$-mer. -/
theorem card_gamechangerFinset_le_pow_add_avoids {σ k w : ℕ} (hσ : 1 ≤ σ)
    (hw : 1 ≤ w) (ρ : OrderPerm σ k) :
    (gamechangerFinset ρ w).card ≤
      σ ^ w + σ * List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) := by
  let S₁ : Finset (WordLen σ (w + k)) :=
    Finset.univ.filter (fun v ↦ kmerAt k v 0 = minKmer hσ ρ)
  let S₂ : Finset (WordLen σ (w + k)) :=
    Finset.univ.filter (fun v ↦ avoidsMinWord hσ ρ v)
  have hsub : gamechangerFinset ρ w ⊆ S₁ ∪ S₂ := by
    intro v hv
    rw [mem_gamechangerFinset] at hv
    rcases isGamechanger_kmerAt_zero_or_avoidsMinWord hσ hw ρ hv with h1 | h2
    · exact Finset.mem_union_left S₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
    · exact Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
  calc (gamechangerFinset ρ w).card
      ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ = σ ^ w + σ * List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) := by
        rw [card_filter_kmerAt_zero_eq, card_filter_avoidsMinWord hσ hw ρ]

/-- Avoidance upper bound on the gamechanger density of a single order `ρ`:
$D_\rho \le \sigma^{-k} + A_{\sigma, \mathrm{min}}(\rho, w + k - 1) / \sigma^{w + k - 1}$. -/
theorem gamechangerDensity_le_inv_pow_add_avoids {σ k w : ℕ} (hσ : 1 ≤ σ)
    (hw : 1 ≤ w) (ρ : OrderPerm σ k) :
    gamechangerDensity ρ w ≤
      1 / (σ : ℚ) ^ k +
        (List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) : ℚ) /
          (σ : ℚ) ^ (w + k - 1) := by
  have hcard := card_gamechangerFinset_le_pow_add_avoids hσ hw ρ
  have hcardQ : ((gamechangerFinset ρ w).card : ℚ) ≤
      (σ : ℚ) ^ w +
        (σ : ℚ) * (List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) : ℚ) := by
    exact_mod_cast hcard
  have hσ_pos : (0 : ℚ) < (σ : ℚ) := by positivity
  have hpow_pos : (0 : ℚ) < (σ : ℚ) ^ (w + k) := pow_pos hσ_pos (w + k)
  have hpow_split : (σ : ℚ) ^ (w + k) = (σ : ℚ) ^ (w + k - 1) * (σ : ℚ) := by
    rw [← pow_succ, show (w + k - 1) + 1 = w + k by omega]
  rw [gamechangerDensity_def, div_le_iff₀ hpow_pos]
  calc ((gamechangerFinset ρ w).card : ℚ)
      ≤ (σ : ℚ) ^ w +
          (σ : ℚ) * (List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) : ℚ) := hcardQ
    _ = (1 / (σ : ℚ) ^ k +
          (List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) : ℚ) /
            (σ : ℚ) ^ (w + k - 1)) * (σ : ℚ) ^ (w + k) := by
        rw [add_mul]
        congr 1
        · rw [pow_add]; field_simp
        · rw [hpow_split]; field_simp

/-- Extremal avoidance upper bound on `gamechangerDensity ρ w`. -/
theorem gamechangerDensity_le_inv_pow_add_maxAvoids {σ k w : ℕ} (hσ : 1 ≤ σ)
    (hw : 1 ≤ w) (ρ : OrderPerm σ k) :
    gamechangerDensity ρ w ≤
      1 / (σ : ℚ) ^ k +
        (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℚ) / (σ : ℚ) ^ (w + k - 1) := by
  have hmax : List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) ≤
      List.maxAvoidsWordCount (Fin σ) k (w + k - 1) :=
    List.avoidsWordCount_le_maxAvoidsWordCount (minKmer hσ ρ).2 (w + k - 1)
  have hmaxQ :
      (List.avoidsWordCount (Fin σ) (minKmer hσ ρ).1 (w + k - 1) : ℚ) ≤
        (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℚ) := by
    exact_mod_cast hmax
  refine (gamechangerDensity_le_inv_pow_add_avoids hσ hw ρ).trans ?_
  gcongr

/-- Extremal avoidance upper bound on the expected density of a random minimizer:
$\mathcal{DR}_\sigma(k, w) \le \sigma^{-k} + A_{\sigma, k}(w + k - 1) / \sigma^{w + k - 1}$. -/
theorem randDensity_le_inv_pow_add_maxAvoids {σ : ℕ} (k : ℕ) {w : ℕ} (hσ : 1 ≤ σ)
    (hw : 1 ≤ w) :
    randDensity σ k w ≤
      1 / (σ : ℚ) ^ k +
        (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℚ) / (σ : ℚ) ^ (w + k - 1) := by
  rw [randDensity_eq_div_card]
  have hcard_pos : (0 : ℚ) < (Fintype.card (OrderPerm σ k) : ℚ) := by
    rw [card_orderPerm]
    exact_mod_cast Nat.factorial_pos (σ ^ k)
  rw [div_le_iff₀ hcard_pos]
  calc ∑ ρ : OrderPerm σ k, gamechangerDensity ρ w
      ≤ ∑ _ρ : OrderPerm σ k,
          (1 / (σ : ℚ) ^ k +
            (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℚ) / (σ : ℚ) ^ (w + k - 1)) :=
        Finset.sum_le_sum fun ρ _ ↦ gamechangerDensity_le_inv_pow_add_maxAvoids hσ hw ρ
    _ = (1 / (σ : ℚ) ^ k +
          (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℚ) / (σ : ℚ) ^ (w + k - 1)) *
          (Fintype.card (OrderPerm σ k) : ℚ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end LowerAndAvoidanceBounds

section BigWAsymptotics

private theorem two_mul_le_two_pow_of_pos {k : ℕ} (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with hm | hm
    · have : m = 0 := by omega
      subst this
      norm_num
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hpow : 2 ≤ 2 ^ m := by
        calc 2 = 2 * 1 := by ring
          _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm1
          _ ≤ 2 ^ m := hih
      calc 2 * (m + 1) = 2 * m + 2 := by ring
        _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add hih hpow
        _ = 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring

/-- Non-asymptotic large-$w$ density bound: for $\sigma \ge 2$, $k \ge 1$, $w \ge 1$, and any real
offset $g_{\mathrm{val}}$ satisfying
$w \ge \frac{\sigma}{\sigma - 1} \sigma^k (\ln(\sigma^k) + g_{\mathrm{val}})$,
$$\sigma^{-k} \le \mathcal{DR}_\sigma(k, w) \le (1 + \tfrac{3}{2} e^{-g_{\mathrm{val}}})
\sigma^{-k}.$$ -/
theorem randDensity_bigW_bound {σ k w : ℕ} (hσ : 2 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (gVal : ℝ)
    (hw_ge : ((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k *
      (Real.log ((σ : ℝ) ^ k) + gVal) ≤ (w : ℝ)) :
    1 / (σ : ℝ) ^ k ≤ (randDensity σ k w : ℝ) ∧
      (randDensity σ k w : ℝ) ≤ (1 + (3 / 2 : ℝ) * Real.exp (-gVal)) / (σ : ℝ) ^ k := by
  have hσ1 : 1 ≤ σ := by omega
  have hlow : 1 / (σ : ℝ) ^ k ≤ (randDensity σ k w : ℝ) := by
    have hq := Rat.cast_le (K := ℝ).mpr (inv_pow_le_randDensity (k := k) hσ1 hw)
    simpa using hq
  refine ⟨hlow, ?_⟩
  have hupQ : (randDensity σ k w : ℝ) ≤
      1 / (σ : ℝ) ^ k +
        (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℝ) / (σ : ℝ) ^ (w + k - 1) := by
    have hq := Rat.cast_le (K := ℝ).mpr (randDensity_le_inv_pow_add_maxAvoids k hσ1 hw)
    simpa using hq
  have hRS := List.maxAvoidsWordCount_le_rubinchikShur (α := Fin σ)
    (by simpa [Fintype.card_fin] using hσ) hk (w + k - 1)
  simp only [Fintype.card_fin] at hRS
  have hσR : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by linarith
  have hσ_sub_pos : (0 : ℝ) < (σ : ℝ) - 1 := by linarith
  have hpow_k_pos : (0 : ℝ) < (σ : ℝ) ^ k := pow_pos hσ_pos k
  have hpow_k1_pos : (0 : ℝ) < (σ : ℝ) ^ (k + 1) := pow_pos hσ_pos (k + 1)
  have hpow_wk_pos : (0 : ℝ) < (σ : ℝ) ^ (w + k - 1) := pow_pos hσ_pos (w + k - 1)
  let δ : ℝ := ((σ : ℝ) - 1) / (σ : ℝ) ^ (k + 1)
  have hδ_nonneg : 0 ≤ δ := div_nonneg hσ_sub_pos.le hpow_k1_pos.le
  have hσ_le_pow : (σ : ℝ) ≤ (σ : ℝ) ^ (k + 1) := by
    calc (σ : ℝ) = (σ : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (σ : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one hpow_k1_pos]
    linarith
  have hbase_eq : ((σ : ℝ) - ((σ : ℝ) - 1) / (σ : ℝ) ^ k) / (σ : ℝ) = 1 - δ := by
    dsimp only [δ]
    rw [pow_succ]
    field_simp
  have hbase_le_exp : 1 - δ ≤ Real.exp (-δ) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)
  have hpow_le_exp : (1 - δ) ^ (w + k - 1) ≤ Real.exp (((w + k - 1 : ℕ) : ℝ) * (-δ)) := by
    calc (1 - δ) ^ (w + k - 1)
        ≤ (Real.exp (-δ)) ^ (w + k - 1) :=
          pow_le_pow_left₀ (by linarith) hbase_le_exp (w + k - 1)
      _ = Real.exp (((w + k - 1 : ℕ) : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) (w + k - 1)).symm
  have hw_le_wk : (w : ℝ) ≤ ((w + k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : w ≤ w + k - 1)
  have hprod_ge : Real.log ((σ : ℝ) ^ k) + gVal ≤ ((w + k - 1 : ℕ) : ℝ) * δ := by
    have h1 : (Real.log ((σ : ℝ) ^ k) + gVal) =
        (((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k * (Real.log ((σ : ℝ) ^ k) + gVal)) * δ := by
      dsimp only [δ]
      rw [pow_succ]
      field_simp
    calc Real.log ((σ : ℝ) ^ k) + gVal
        = (((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k *
            (Real.log ((σ : ℝ) ^ k) + gVal)) * δ := h1
      _ ≤ (w : ℝ) * δ := mul_le_mul_of_nonneg_right hw_ge hδ_nonneg
      _ ≤ ((w + k - 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hw_le_wk hδ_nonneg
  have hexp_le :
      Real.exp (((w + k - 1 : ℕ) : ℝ) * (-δ)) ≤ (1 / (σ : ℝ) ^ k) * Real.exp (-gVal) := by
    have hneg : ((w + k - 1 : ℕ) : ℝ) * (-δ) ≤ -Real.log ((σ : ℝ) ^ k) + (-gVal) := by
      linarith
    calc Real.exp (((w + k - 1 : ℕ) : ℝ) * (-δ))
        ≤ Real.exp (-Real.log ((σ : ℝ) ^ k) + (-gVal)) := Real.exp_le_exp.mpr hneg
      _ = Real.exp (-Real.log ((σ : ℝ) ^ k)) * Real.exp (-gVal) := Real.exp_add _ _
      _ = (1 / (σ : ℝ) ^ k) * Real.exp (-gVal) := by
          rw [Real.exp_neg, Real.exp_log hpow_k_pos, one_div]
  have hpref_le : 1 + (k : ℝ) / (σ : ℝ) ^ k ≤ (3 / 2 : ℝ) := by
    have hk2 : ((2 * k : ℕ) : ℝ) ≤ ((σ ^ k : ℕ) : ℝ) := by
      exact_mod_cast (two_mul_le_two_pow_of_pos hk).trans (Nat.pow_le_pow_left hσ k)
    push_cast at hk2
    have hdiv : (k : ℝ) / (σ : ℝ) ^ k ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpow_k_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hdiv_RS :
      (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℝ) / (σ : ℝ) ^ (w + k - 1) ≤
        ((3 / 2 : ℝ) * Real.exp (-gVal)) / (σ : ℝ) ^ k := by
    calc (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℝ) / (σ : ℝ) ^ (w + k - 1)
        ≤ ((1 + (k : ℝ) / (σ : ℝ) ^ k) *
            ((σ : ℝ) - ((σ : ℝ) - 1) / (σ : ℝ) ^ k) ^ (w + k - 1)) /
            (σ : ℝ) ^ (w + k - 1) := div_le_div_of_nonneg_right hRS hpow_wk_pos.le
      _ = (1 + (k : ℝ) / (σ : ℝ) ^ k) *
            (((σ : ℝ) - ((σ : ℝ) - 1) / (σ : ℝ) ^ k) / (σ : ℝ)) ^ (w + k - 1) := by
          rw [mul_div_assoc, div_pow]
      _ = (1 + (k : ℝ) / (σ : ℝ) ^ k) * (1 - δ) ^ (w + k - 1) := by rw [hbase_eq]
      _ ≤ (1 + (k : ℝ) / (σ : ℝ) ^ k) * Real.exp (((w + k - 1 : ℕ) : ℝ) * (-δ)) := by
          refine mul_le_mul_of_nonneg_left hpow_le_exp ?_
          positivity
      _ ≤ (3 / 2 : ℝ) * ((1 / (σ : ℝ) ^ k) * Real.exp (-gVal)) :=
          mul_le_mul hpref_le hexp_le (Real.exp_nonneg _) (by norm_num)
      _ = ((3 / 2 : ℝ) * Real.exp (-gVal)) / (σ : ℝ) ^ k := by ring
  calc (randDensity σ k w : ℝ)
      ≤ 1 / (σ : ℝ) ^ k +
          (List.maxAvoidsWordCount (Fin σ) k (w + k - 1) : ℝ) / (σ : ℝ) ^ (w + k - 1) := hupQ
    _ ≤ 1 / (σ : ℝ) ^ k + ((3 / 2 : ℝ) * Real.exp (-gVal)) / (σ : ℝ) ^ k := by linarith
    _ = (1 + (3 / 2 : ℝ) * Real.exp (-gVal)) / (σ : ℝ) ^ k := by ring

/-- Asymptotic large-$w$ estimate (`Proposition p:bigw`): for fixed $\sigma \ge 2$, any positive
function $g : \mathbb{N} \to \mathbb{R}$, and any integer sequence $w_{\mathrm{fn}}$ satisfying
$w_{\mathrm{fn}}(k) \ge \frac{\sigma}{\sigma - 1} \sigma^k (\ln(\sigma^k) + g(\sigma^k))$
eventually in $k$, the excess random-minimizer density
$\mathcal{DR}_\sigma(k, w_{\mathrm{fn}}(k)) - \sigma^{-k}$ is eventually nonnegative and
$O(e^{-g(\sigma^k)} / \sigma^k)$ as $k \to \infty$. -/
theorem randDensity_bigW_isBigO {σ : ℕ} (hσ : 2 ≤ σ) {g : ℕ → ℝ} (hg : ∀ N, 0 < g N)
    {wFn : ℕ → ℕ}
    (hw : ∀ᶠ k in Filter.atTop,
      ((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k * (Real.log ((σ : ℝ) ^ k) + g (σ ^ k)) ≤
        (wFn k : ℝ)) :
    (∀ᶠ k in Filter.atTop, 0 ≤ (randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k) ∧
      (fun k ↦ (randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k) =O[Filter.atTop]
        (fun k ↦ Real.exp (-g (σ ^ k)) / (σ : ℝ) ^ k) := by
  have hlog_pos : 0 < Real.log (σ : ℝ) := Real.log_pos (by exact_mod_cast hσ)
  let K : ℕ := Nat.ceil (1 / Real.log (σ : ℝ)) + 1
  have hbound_ev : ∀ᶠ k in Filter.atTop,
      0 ≤ (randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k ∧
      (randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k ≤
        (3 / 2 : ℝ) * (Real.exp (-g (σ ^ k)) / (σ : ℝ) ^ k) := by
    filter_upwards [hw, Filter.eventually_ge_atTop K] with k hwk hkK
    have hk1 : 1 ≤ k := by dsimp only [K] at hkK; omega
    have hk_ge_ceil : 1 / Real.log (σ : ℝ) ≤ (k : ℝ) := by
      have hc : 1 / Real.log (σ : ℝ) ≤ (Nat.ceil (1 / Real.log (σ : ℝ)) : ℝ) := Nat.le_ceil _
      have hK_le : (Nat.ceil (1 / Real.log (σ : ℝ)) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by dsimp only [K] at hkK; omega : Nat.ceil (1 / Real.log (σ : ℝ)) ≤ k)
      exact hc.trans hK_le
    have hlog_pow_ge_one : 1 ≤ Real.log ((σ : ℝ) ^ k) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog_pos).mp hk_ge_ceil
    have hsum_ge_one : 1 ≤ Real.log ((σ : ℝ) ^ k) + g (σ ^ k) := by
      linarith [hg (σ ^ k)]
    have hσR : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    have hcoef_ge_one : 1 ≤ (σ : ℝ) / ((σ : ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hpow_ge_one : 1 ≤ (σ : ℝ) ^ k := one_le_pow₀ (by linarith)
    have hrhs_ge_one : 1 ≤ ((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k *
        (Real.log ((σ : ℝ) ^ k) + g (σ ^ k)) := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ ((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k * (Real.log ((σ : ℝ) ^ k) + g (σ ^ k)) := by
          gcongr
    have hw_one : 1 ≤ wFn k := by
      have hwR : (1 : ℝ) ≤ (wFn k : ℝ) := hrhs_ge_one.trans hwk
      exact_mod_cast hwR
    have hmain := randDensity_bigW_bound hσ hk1 hw_one (g (σ ^ k)) hwk
    refine ⟨by linarith [hmain.1], ?_⟩
    have heq : (1 + (3 / 2 : ℝ) * Real.exp (-g (σ ^ k))) / (σ : ℝ) ^ k - 1 / (σ : ℝ) ^ k =
        (3 / 2 : ℝ) * (Real.exp (-g (σ ^ k)) / (σ : ℝ) ^ k) := by
      ring
    linarith [hmain.2]
  refine ⟨hbound_ev.mono fun _ h ↦ h.1, Asymptotics.IsBigO.of_bound (3 / 2 : ℝ) ?_⟩
  filter_upwards [hbound_ev] with k ⟨hnonneg, hle⟩
  have hnonneg_rhs : 0 ≤ Real.exp (-g (σ ^ k)) / (σ : ℝ) ^ k := by positivity
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hnonneg_rhs]
  exact hle

/-- Multiplicative-factor formulation of the large-$w$ estimate:
$\mathcal{DR}_\sigma(k, w_{\mathrm{fn}}(k)) = (1 + e(k)) \sigma^{-k}$ with $e(k) \ge 0$
eventually and $e(k) = O(e^{-g(\sigma^k)})$. -/
theorem randDensity_bigW_factor_isBigO {σ : ℕ} (hσ : 2 ≤ σ) {g : ℕ → ℝ} (hg : ∀ N, 0 < g N)
    {wFn : ℕ → ℕ}
    (hw : ∀ᶠ k in Filter.atTop,
      ((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k * (Real.log ((σ : ℝ) ^ k) + g (σ ^ k)) ≤
        (wFn k : ℝ)) :
    ∃ e : ℕ → ℝ,
      (∀ᶠ k in Filter.atTop, 0 ≤ e k) ∧
      e =O[Filter.atTop] (fun k ↦ Real.exp (-g (σ ^ k))) ∧
      ∀ k, (randDensity σ k (wFn k) : ℝ) = (1 + e k) / (σ : ℝ) ^ k := by
  let e : ℕ → ℝ := fun k ↦ (σ : ℝ) ^ k * ((randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k)
  obtain ⟨hnonneg_ev, hbigO⟩ := randDensity_bigW_isBigO hσ hg hw
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by
    have : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    linarith
  refine ⟨e, ?_, ?_, ?_⟩
  · filter_upwards [hnonneg_ev] with k hk
    exact mul_nonneg (pow_nonneg hσ_pos.le k) hk
  · obtain ⟨c, hc⟩ := hbigO.bound
    refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [hc] with k hk
    have hpow_pos : 0 < (σ : ℝ) ^ k := pow_pos hσ_pos k
    have hnorm_e : ‖e k‖ = (σ : ℝ) ^ k * ‖(randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k‖ := by
      dsimp only [e]
      rw [norm_mul, Real.norm_of_nonneg hpow_pos.le]
    have hnorm_rhs : ‖Real.exp (-g (σ ^ k)) / (σ : ℝ) ^ k‖ =
        ‖Real.exp (-g (σ ^ k))‖ / (σ : ℝ) ^ k := by
      rw [norm_div, Real.norm_of_nonneg hpow_pos.le]
    rw [hnorm_e]
    rw [hnorm_rhs] at hk
    calc (σ : ℝ) ^ k * ‖(randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k‖
        ≤ (σ : ℝ) ^ k * (c * (‖Real.exp (-g (σ ^ k))‖ / (σ : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_left hk hpow_pos.le
      _ = c * ‖Real.exp (-g (σ ^ k))‖ := by
          have hne : (σ : ℝ) ^ k ≠ 0 := hpow_pos.ne'
          field_simp
  · intro k
    have hne : (σ : ℝ) ^ k ≠ 0 := (pow_pos hσ_pos k).ne'
    dsimp only [e]
    field_simp
    ring

/-- Concrete `Nat.ceil` instantiation of the large-$w$ estimate. -/
theorem randDensity_bigW_ceil_isBigO {σ : ℕ} (hσ : 2 ≤ σ) {g : ℕ → ℝ} (hg : ∀ N, 0 < g N) :
    let wFn : ℕ → ℕ := fun k ↦
      Nat.ceil (((σ : ℝ) / ((σ : ℝ) - 1)) * (σ : ℝ) ^ k *
        (Real.log ((σ : ℝ) ^ k) + g (σ ^ k)))
    (∀ᶠ k in Filter.atTop, 0 ≤ (randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k) ∧
      (fun k ↦ (randDensity σ k (wFn k) : ℝ) - 1 / (σ : ℝ) ^ k) =O[Filter.atTop]
        (fun k ↦ Real.exp (-g (σ ^ k)) / (σ : ℝ) ^ k) := by
  intro wFn
  exact randDensity_bigW_isBigO hσ hg (Filter.Eventually.of_forall fun k ↦ Nat.le_ceil _)

end BigWAsymptotics

section MonotonicityInW

/-- Pointwise containment of marked positions under incrementing the window parameter $w$:
every position marked by `minimizerScheme ρ (w + 1)` on `x` is also marked by
`minimizerScheme ρ w` on `x`. -/
theorem markedPositions_minimizer_succ_subset {σ k w n : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (ρ : OrderPerm σ k) (x : WordLen σ n) :
    markedPositions (minimizerScheme ρ (w + 1) (by omega)) x ⊆
      markedPositions (minimizerScheme ρ w hw) x := by
  intro p hp
  rw [mem_markedPositions hk] at hp ⊢
  obtain ⟨i, hi⟩ := hp
  simp only [minimizerScheme_choose] at hi ⊢
  let winBig := windowAt k (w + 1) x i
  let r := minimizerPick ρ (w + 1) (by omega) winBig
  have hi_r : i.1 + r.1 = p.1 := hi
  have hi_bound : i.1 + (w + k) ≤ n := by have := i.isLt; omega
  by_cases hr : r.1 < w
  · let i₀ : Fin (n + 1 - (w + k - 1)) := ⟨i.1, by omega⟩
    let winL := windowAt k w x i₀
    let r₀ : Fin w := ⟨r.1, hr⟩
    have hL_eq : ∀ (j : ℕ) (hj : j < w),
        kmerAt k winL j (by omega) = kmerAt k winBig j (by omega) := fun j hj ↦ by
      apply WordLen.ext
      simp only [winL, winBig, val_kmerAt, val_windowAt]
      rw [sliceAt_kmer_eq _ _ _ _ _ (by omega), sliceAt_kmer_eq _ _ _ _ _ (by omega)]
    have hr₀ : r₀ = minimizerPick ρ w hw winL := by
      rw [eq_minimizerPick_iff]
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · have hle := minimizerPick_le ρ (w + 1) (by omega) winBig ⟨j.1, by have := j.isLt; omega⟩
        rw [hL_eq r₀.1 r₀.isLt, hL_eq j.1 j.isLt]
        exact hle
      · have hj_lt : (⟨j.1, by have := j.isLt; omega⟩ : Fin (w + 1)) < r := by
          simpa [Fin.lt_def, r₀] using hj
        have hlt := minimizerPick_lt_of_lt ρ (w + 1) (by omega) winBig hj_lt
        rw [hL_eq r₀.1 r₀.isLt, hL_eq j.1 j.isLt]
        exact hlt
    refine ⟨i₀, ?_⟩
    rw [← hr₀]
    exact hi_r
  · have hr_eq : r.1 = w := by have := r.isLt; omega
    let i₁ : Fin (n + 1 - (w + k - 1)) := ⟨i.1 + 1, by omega⟩
    let winR := windowAt k w x i₁
    let r₁ : Fin w := ⟨w - 1, by omega⟩
    have hR_eq : ∀ (j : ℕ) (hj : j < w),
        kmerAt k winR j (by omega) = kmerAt k winBig (j + 1) (by omega) := fun j hj ↦ by
      apply WordLen.ext
      simp only [winR, winBig, val_kmerAt, val_windowAt]
      rw [sliceAt_kmer_eq _ _ _ _ _ (by omega), sliceAt_kmer_eq _ _ _ _ _ (by omega)]
      have hidx : i₁.1 + j = i.1 + (j + 1) := by dsimp only [i₁]; omega
      rw [hidx]
    have hr₁ : r₁ = minimizerPick ρ w hw winR := by
      rw [eq_minimizerPick_iff]
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · have hle :=
          minimizerPick_le ρ (w + 1) (by omega) winBig ⟨j.1 + 1, by have := j.isLt; omega⟩
        rw [hR_eq r₁.1 r₁.isLt, hR_eq j.1 j.isLt]
        have hr_idx : r₁.1 + 1 = r.1 := by dsimp only [r₁]; omega
        simpa [hr_idx] using hle
      · have hj_lt : (⟨j.1 + 1, by have := j.isLt; omega⟩ : Fin (w + 1)) < r := by
          simp only [Fin.lt_def, r₁] at hj ⊢
          omega
        have hlt := minimizerPick_lt_of_lt ρ (w + 1) (by omega) winBig hj_lt
        rw [hR_eq r₁.1 r₁.isLt, hR_eq j.1 j.isLt]
        have hr_idx : r₁.1 + 1 = r.1 := by dsimp only [r₁]; omega
        simpa [hr_idx] using hlt
    refine ⟨i₁, ?_⟩
    rw [← hr₁]
    dsimp only [i₁, r₁]
    omega

/-- Finite-length expected density decreases when incrementing the window size $w$. -/
theorem expectedDensityN_minimizer_succ_le {σ k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (ρ : OrderPerm σ k) (n : ℕ) :
    expectedDensityN (minimizerScheme ρ (w + 1) (by omega)) n ≤
      expectedDensityN (minimizerScheme ρ w hw) n := by
  rw [expectedDensityN_def, expectedDensityN_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [markupDensity_def, markupDensity_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (markedPositions_minimizer_succ_subset hk hw ρ x)

/-- Monotonicity of `gamechangerDensity` under incrementing $w$: $D_\rho(w + 1) \le D_\rho(w)$.
-/
theorem gamechangerDensity_succ_le {σ k w : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (ρ : OrderPerm σ k) :
    gamechangerDensity ρ (w + 1) ≤ gamechangerDensity ρ w := by
  have hlim1 := tendsto_minimizerDensityN_gamechangerDensity hσ hk (by omega : 1 ≤ w + 1) ρ
  have hlim0 := tendsto_minimizerDensityN_gamechangerDensity hσ hk hw ρ
  have hev : ∀ᶠ n in Filter.atTop,
      (expectedDensityN (minimizerScheme ρ (w + 1) (by omega)) n : ℝ) ≤
        (expectedDensityN (minimizerScheme ρ w hw) n : ℝ) :=
    Filter.Eventually.of_forall fun n ↦ by
      exact_mod_cast expectedDensityN_minimizer_succ_le hk hw ρ n
  have hR : (gamechangerDensity ρ (w + 1) : ℝ) ≤ (gamechangerDensity ρ w : ℝ) :=
    le_of_tendsto_of_tendsto hlim1 hlim0 hev
  exact Rat.cast_le.mp hR

/-- Antitonicity of `gamechangerDensity ρ w` in $w \ge 1$. -/
theorem gamechangerDensity_antitone_w {σ k w₁ w₂ : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k)
    (hw₁ : 1 ≤ w₁) (h : w₁ ≤ w₂) (ρ : OrderPerm σ k) :
    gamechangerDensity ρ w₂ ≤ gamechangerDensity ρ w₁ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (gamechangerDensity_succ_le hσ hk (hw₁.trans hm) ρ).trans ih

/-- One-step monotonicity of random-minimizer expected density in $w$:
$\mathcal{DR}_\sigma(k, w + 1) \le \mathcal{DR}_\sigma(k, w)$. -/
theorem randDensity_succ_le {σ k w : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w) :
    randDensity σ k (w + 1) ≤ randDensity σ k w := by
  rw [randDensity_def, randDensity_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun ρ _ ↦ gamechangerDensity_succ_le hσ hk hw ρ

/-- Antitonicity of $\mathcal{DR}_\sigma(k, w)$ in $w \ge 1$:
if $1 \le w_1 \le w_2$, then $\mathcal{DR}_\sigma(k, w_2) \le \mathcal{DR}_\sigma(k, w_1)$. -/
theorem randDensity_antitone_w {σ k w₁ w₂ : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k)
    (hw₁ : 1 ≤ w₁) (h : w₁ ≤ w₂) :
    randDensity σ k w₂ ≤ randDensity σ k w₁ := by
  induction h with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact (randDensity_succ_le hσ hk (hw₁.trans hm)).trans ih

end MonotonicityInW

section OpenConjecture

/-- Open conjecture of Golan and Shur (`arXiv:2410.16968`) for the third intermediate-$w$
threshold: for any fixed alphabet size $\sigma \ge 2$ and constant $C > 1$, the regime
$\mathcal{DR}_\sigma(k, w) \le C / \sigma^k$ holds only when $w = \Omega(\sigma^k \cdot k \ln
\sigma)$, i.e., there exist $c > 0$ and $K \in \mathbb{N}$ such that for all $k \ge K$ and
$w \ge 1$, $\mathcal{DR}_\sigma(k, w) \le C / \sigma^k$ implies
$c \cdot \sigma^k \cdot k \ln \sigma \le w$. -/
def MediumWThresholdConjecture : Prop :=
  ∀ (σ : ℕ), 2 ≤ σ → ∀ (C : ℝ), 1 < C →
    ∃ (c : ℝ), 0 < c ∧ ∃ (K : ℕ), ∀ (k w : ℕ), K ≤ k → 1 ≤ w →
      (randDensity σ k w : ℝ) ≤ C / (σ : ℝ) ^ k →
        c * ((σ : ℝ) ^ k * (k : ℝ) * Real.log (σ : ℝ)) ≤ (w : ℝ)

/-- Definitional unfolding of `MediumWThresholdConjecture`. -/
theorem mediumWThresholdConjecture_def :
    MediumWThresholdConjecture =
      (∀ (σ : ℕ), 2 ≤ σ → ∀ (C : ℝ), 1 < C →
        ∃ (c : ℝ), 0 < c ∧ ∃ (K : ℕ), ∀ (k w : ℕ), K ≤ k → 1 ≤ w →
          (randDensity σ k w : ℝ) ≤ C / (σ : ℝ) ^ k →
            c * ((σ : ℝ) ^ k * (k : ℝ) * Real.log (σ : ℝ)) ≤ (w : ℝ)) :=
  rfl

/-- Logical equivalence unfolding of `MediumWThresholdConjecture`. -/
theorem mediumWThresholdConjecture_iff :
    MediumWThresholdConjecture ↔
      (∀ (σ : ℕ), 2 ≤ σ → ∀ (C : ℝ), 1 < C →
        ∃ (c : ℝ), 0 < c ∧ ∃ (K : ℕ), ∀ (k w : ℕ), K ≤ k → 1 ≤ w →
          (randDensity σ k w : ℝ) ≤ C / (σ : ℝ) ^ k →
            c * ((σ : ℝ) ^ k * (k : ℝ) * Real.log (σ : ℝ)) ≤ (w : ℝ)) :=
  Iff.rfl

end OpenConjecture

section BenchmarkChecks

/-- Concrete benchmark witness for the non-asymptotic large-$w$ estimate and window monotonicity
at $\sigma = 2, k = 2, w = 16$: $\frac{1}{4} \le \mathcal{DR}_2(2, 16) \le \frac{5}{8}$ and
$\mathcal{DR}_2(2, 16) \le \mathcal{DR}_2(2, 1) = 1$. -/
theorem randDensity_bigW_fin2_k2_w16_benchmark :
    (1 / 4 : ℝ) ≤ (randDensity 2 2 16 : ℝ) ∧
      (randDensity 2 2 16 : ℝ) ≤ 5 / 8 ∧
      randDensity 2 2 16 ≤ randDensity 2 2 1 := by
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  have h4_le_exp2 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 2
      _ = Real.exp ((2 : ℝ) * (1 : ℝ)) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (1 : ℝ) 2).symm
      _ = Real.exp 2 := by norm_num
  have hlog4 : Real.log ((2 : ℝ) ^ 2) ≤ 2 := by
    have h4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).mpr h4_le_exp2
    simpa [show ((2 : ℝ) ^ 2) = 4 by norm_num] using h4
  have hcoeff : ((2 : ℝ) / ((2 : ℝ) - 1)) * (2 : ℝ) ^ 2 = 8 := by norm_num
  have hw_ge : ((2 : ℝ) / ((2 : ℝ) - 1)) * (2 : ℝ) ^ 2 *
      (Real.log ((2 : ℝ) ^ 2) + 0) ≤ (16 : ℝ) := by
    rw [hcoeff]
    linarith
  have hbig := randDensity_bigW_bound (σ := 2) (k := 2) (w := 16)
    (by norm_num) (by norm_num) (by norm_num) 0 hw_ge
  have hlow : (1 / 4 : ℝ) ≤ (randDensity 2 2 16 : ℝ) := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hbig.1
  have hup : (randDensity 2 2 16 : ℝ) ≤ 5 / 8 := by
    have h1 := hbig.2
    rw [neg_zero, Real.exp_zero] at h1
    norm_num at h1
    exact h1
  have hmono : randDensity 2 2 16 ≤ randDensity 2 2 1 :=
    randDensity_antitone_w (σ := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hlow, hup, hmono⟩

end BenchmarkChecks

end Papers.arxiv_2410_16968
