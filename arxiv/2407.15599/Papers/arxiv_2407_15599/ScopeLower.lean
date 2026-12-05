module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2407_15599.DeBruijnAttractors
public import Papers.arxiv_2407_15599.ScopeUpper
public import Papers.arxiv_2407_15599.SpoonFeeding

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Spoon-Feeding Lower Bounds and Tight `k`-Competitiveness

Formalizes the spoon-feeding framework (`main.tex:663-669`), Lemma `lemma:onlinelower`
(`main.tex:884-900`), Lemma `lemma:onlinesharplower` (`main.tex:904-917`), and the Section 5
headline theorem (`main.tex:562-564`) together with its sharp `k`-attractor counterpart for Philip
Whittington, *"Online String Attractors"* (`arXiv:2407.15599`).

## Main definitions

* `Papers.arxiv_2407_15599.lowerBoundWord`: the combined instance
  `SF(k) ∏_{i=1}^k dB(i, Σ)` (`lemma:onlinelower`, `main.tex:886`).
* `Papers.arxiv_2407_15599.sharpLowerBoundWord`: the combined sharp instance
  `sf(k, k) dB(k, Σ)` (`lemma:onlinesharplower`, `main.tex:906`).

## Main results

* `Papers.arxiv_2407_15599.minKAttractorSize_append_le_of_all_subwords`,
  `Papers.arxiv_2407_15599.minSharpKAttractorSize_append_le_of_all_subwords`,
  `Papers.arxiv_2407_15599.spoonFeeding_ratio_k_ge`,
  `Papers.arxiv_2407_15599.spoonFeeding_ratio_sharpK_ge`: the spoon-feeding framework
  (`main.tex:663-669`).
* `Papers.arxiv_2407_15599.tendsto_competitiveRatio_lowerBoundWord`: Lemma
  `lemma:onlinelower` (`main.tex:884-900`).
* `Papers.arxiv_2407_15599.tendsto_competitiveRatio_sharpLowerBoundWord`: Lemma
  `lemma:onlinesharplower` (`main.tex:904-917`).
* `Papers.arxiv_2407_15599.not_isCompetitiveK_lazyKAlg`,
  `Papers.arxiv_2407_15599.lazyKAlg_tight_competitiveness`: Section 5 headline theorem
  (`main.tex:562-564`) — `Lazy` is strictly `k`-competitive and not `(k - ε)`-competitive for
  any `ε > 0`.
* `Papers.arxiv_2407_15599.not_isCompetitiveSharpK_lazySharpKAlg`,
  `Papers.arxiv_2407_15599.lazySharpKAlg_tight_competitiveness`: sharp `k`-attractor
  counterpart (`main.tex:557-558, 902-917`).
-/

public section

namespace Papers.arxiv_2407_15599

section SpoonFeedingFramework

variable {α : Type*}

/-- **Spoon-feeding framework (`main.tex:663-669`)**, optimal `k`-attractor upper bound: if `T₂`
contains every substring of `T₁ ++ T₂` of length `1 ≤ l ≤ k`, then
`γ_k*(T₁ ++ T₂) ≤ γ_k*(T₂)`. -/
theorem minKAttractorSize_append_le_of_all_subwords {k : ℕ} {T₁ T₂ : List α}
    (hall : ∀ w : List α, 1 ≤ w.length → w.length ≤ k → w <:+: T₁ ++ T₂ → w <:+: T₂) :
    minKAttractorSize k (T₁ ++ T₂) ≤ minKAttractorSize k T₂ := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minKAttractor k T₂
  have hΓ_shift : IsKAttractor k (T₁ ++ T₂) (Γ.image (· + T₁.length)) := by
    rw [isKAttractor_iff] at hΓ ⊢
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hq_lt := hΓ.1 q hq
      rw [List.length_append]
      omega
    · intro w hw1 hwk hinf
      obtain ⟨i, hi_occ, q, hq, hiq, hqi⟩ := hΓ.2 w hw1 hwk (hall w hw1 hwk hinf)
      obtain ⟨hi_le, hi_sub⟩ := isOccurrence_iff.mp hi_occ
      have hocc : IsOccurrence (T₁ ++ T₂) w (T₁.length + i) := by
        rw [isOccurrence_iff]
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [subword_append_right]
        exact hi_sub
      refine ⟨T₁.length + i, hocc, q + T₁.length, Finset.mem_image.mpr ⟨q, hq, rfl⟩,
        by omega, by omega⟩
  calc
    minKAttractorSize k (T₁ ++ T₂) ≤ (Γ.image (· + T₁.length)).card :=
      minKAttractorSize_le hΓ_shift
    _ = Γ.card := Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
    _ = minKAttractorSize k T₂ := hcard

/-- **Spoon-feeding framework (`main.tex:663-669, 902`)**, optimal sharp `k`-attractor upper bound:
if `T₂` contains every length-`k` substring of `T₁ ++ T₂`, then
`γ_k^#(T₁ ++ T₂) ≤ γ_k^#(T₂)`. -/
theorem minSharpKAttractorSize_append_le_of_all_subwords {k : ℕ} {T₁ T₂ : List α}
    (hall : ∀ w : List α, 1 ≤ w.length → w.length = k → w <:+: T₁ ++ T₂ → w <:+: T₂) :
    minSharpKAttractorSize k (T₁ ++ T₂) ≤ minSharpKAttractorSize k T₂ := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minSharpKAttractor k T₂
  have hΓ_shift : IsSharpKAttractor k (T₁ ++ T₂) (Γ.image (· + T₁.length)) := by
    rw [isSharpKAttractor_iff] at hΓ ⊢
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hq_lt := hΓ.1 q hq
      rw [List.length_append]
      omega
    · intro w hw1 hwk hinf
      obtain ⟨i, hi_occ, q, hq, hiq, hqi⟩ := hΓ.2 w hw1 hwk (hall w hw1 hwk hinf)
      obtain ⟨hi_le, hi_sub⟩ := isOccurrence_iff.mp hi_occ
      have hocc : IsOccurrence (T₁ ++ T₂) w (T₁.length + i) := by
        rw [isOccurrence_iff]
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        rw [subword_append_right]
        exact hi_sub
      refine ⟨T₁.length + i, hocc, q + T₁.length, Finset.mem_image.mpr ⟨q, hq, rfl⟩,
        by omega, by omega⟩
  calc
    minSharpKAttractorSize k (T₁ ++ T₂) ≤ (Γ.image (· + T₁.length)).card :=
      minSharpKAttractorSize_le hΓ_shift
    _ = Γ.card := Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
    _ = minSharpKAttractorSize k T₂ := hcard

/-- **Spoon-feeding framework (`main.tex:669`)**, ratio lower bound for `k`-attractors:
`Lazy(T₁) / γ_k*(T₂) ≤ Lazy(T₁ ++ T₂) / γ_k*(T₁ ++ T₂)`. -/
theorem spoonFeeding_ratio_k_ge [DecidableEq α] {k : ℕ} {T₁ T₂ : List α}
    (hall : ∀ w : List α, 1 ≤ w.length → w.length ≤ k → w <:+: T₁ ++ T₂ → w <:+: T₂)
    (hpos : 0 < minKAttractorSize k (T₁ ++ T₂)) :
    ((lazyKAttractor k T₁).card : ℝ) / (minKAttractorSize k T₂ : ℝ) ≤
      ((lazyKAttractor k (T₁ ++ T₂)).card : ℝ) / (minKAttractorSize k (T₁ ++ T₂) : ℝ) := by
  have hnum : ((lazyKAttractor k T₁).card : ℝ) ≤ ((lazyKAttractor k (T₁ ++ T₂)).card : ℝ) := by
    exact_mod_cast card_lazyKAttractor_append_ge k T₁ T₂
  have hden : (minKAttractorSize k (T₁ ++ T₂) : ℝ) ≤ (minKAttractorSize k T₂ : ℝ) := by
    exact_mod_cast minKAttractorSize_append_le_of_all_subwords hall
  have hpos' : (0 : ℝ) < (minKAttractorSize k (T₁ ++ T₂) : ℝ) := by exact_mod_cast hpos
  exact div_le_div₀ (Nat.cast_nonneg _) hnum hpos' hden

/-- **Spoon-feeding framework (`main.tex:669, 902`)**, ratio lower bound for sharp `k`-attractors:
`LazySharp(T₁) / γ_k^#(T₂) ≤ LazySharp(T₁ ++ T₂) / γ_k^#(T₁ ++ T₂)`. -/
theorem spoonFeeding_ratio_sharpK_ge [DecidableEq α] {k : ℕ} {T₁ T₂ : List α}
    (hall : ∀ w : List α, 1 ≤ w.length → w.length = k → w <:+: T₁ ++ T₂ → w <:+: T₂)
    (hpos : 0 < minSharpKAttractorSize k (T₁ ++ T₂)) :
    ((lazySharpKAttractor k T₁).card : ℝ) / (minSharpKAttractorSize k T₂ : ℝ) ≤
      ((lazySharpKAttractor k (T₁ ++ T₂)).card : ℝ) /
        (minSharpKAttractorSize k (T₁ ++ T₂) : ℝ) := by
  have hnum : ((lazySharpKAttractor k T₁).card : ℝ) ≤
      ((lazySharpKAttractor k (T₁ ++ T₂)).card : ℝ) := by
    exact_mod_cast card_lazySharpKAttractor_append_ge k T₁ T₂
  have hden : (minSharpKAttractorSize k (T₁ ++ T₂) : ℝ) ≤ (minSharpKAttractorSize k T₂ : ℝ) := by
    exact_mod_cast minSharpKAttractorSize_append_le_of_all_subwords hall
  have hpos' : (0 : ℝ) < (minSharpKAttractorSize k (T₁ ++ T₂) : ℝ) := by exact_mod_cast hpos
  exact div_le_div₀ (Nat.cast_nonneg _) hnum hpos' hden

end SpoonFeedingFramework

section CombinedLowerBoundInstances

/-- The lower-bound string `SF(k) ∏_{i=1}^k dB(i, Σ)` (`lemma:onlinelower`, `main.tex:886`). -/
@[expose] def lowerBoundWord (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List α :=
  SFWord α k ++ chainDeBruijn α k

/-- The sharp lower-bound string `sf(k, k) dB(k, Σ)` (`lemma:onlinesharplower`,
`main.tex:906`). -/
@[expose] def sharpLowerBoundWord (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List α :=
  sfWord α k k ++ unfoldedDeBruijn α k

/-- Lower bound on `minKAttractorSize k (lowerBoundWord α k)` from containing all length-`k`
words: `(σ ^ k + (k - 1)) / k ≤ γ_k*(lowerBoundWord α k)`. -/
theorem div_le_minKAttractorSize_lowerBoundWord {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    (Fintype.card α ^ k + (k - 1)) / k ≤ minKAttractorSize k (lowerBoundWord α k) := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_minKAttractor k (lowerBoundWord α k)
  rw [← hcard]
  refine div_le_card_of_isSharpKAttractor_all hk (fun w hw ↦ ?_) (hΓ.toSharp le_rfl)
  exact (all_subwords_infix_chainDeBruijn (k := k) (by omega) (by omega)).trans
    ⟨SFWord α k, [], by simp [lowerBoundWord]⟩

/-- Upper bound on `minKAttractorSize k (lowerBoundWord α k)` from the chained de Bruijn suffix. -/
theorem minKAttractorSize_lowerBoundWord_le {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] (k : ℕ) :
    minKAttractorSize k (lowerBoundWord α k) ≤
      ∑ i ∈ Finset.Icc 1 k, (Fintype.card α ^ i + (i - 1)) / i := by
  calc
    minKAttractorSize k (lowerBoundWord α k) ≤ minKAttractorSize k (chainDeBruijn α k) :=
      minKAttractorSize_append_le_of_all_subwords fun w hw1 hwk _ ↦
        all_subwords_infix_chainDeBruijn hw1 hwk
    _ ≤ ∑ i ∈ Finset.Icc 1 k, (Fintype.card α ^ i + (i - 1)) / i :=
      minKAttractorSize_chainDeBruijn_le k

/-- Exact optimal sharp `k`-attractor size of `sharpLowerBoundWord α k`:
`γ_k^#(sf(k, k) dB(k, Σ)) = (σ ^ k + (k - 1)) / k`. -/
theorem minSharpKAttractorSize_sharpLowerBoundWord_eq {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    minSharpKAttractorSize k (sharpLowerBoundWord α k) =
      (Fintype.card α ^ k + (k - 1)) / k := by
  have hle : minSharpKAttractorSize k (sharpLowerBoundWord α k) ≤
      (Fintype.card α ^ k + (k - 1)) / k := by
    calc
      minSharpKAttractorSize k (sharpLowerBoundWord α k) ≤
          minSharpKAttractorSize k (unfoldedDeBruijn α k) :=
        minSharpKAttractorSize_append_le_of_all_subwords fun w _ hwk _ ↦ by
          obtain ⟨i, _, hi⟩ := exists_isOccurrence_unfoldedDeBruijn (α := α) hk hwk
          exact hi.isInfix
      _ = (Fintype.card α ^ k + (k - 1)) / k := minSharpKAttractorSize_unfoldedDeBruijn hk
  have hge : (Fintype.card α ^ k + (k - 1)) / k ≤
      minSharpKAttractorSize k (sharpLowerBoundWord α k) := by
    obtain ⟨Γ, hΓ, hcard⟩ := exists_minSharpKAttractor k (sharpLowerBoundWord α k)
    rw [← hcard]
    refine div_le_card_of_isSharpKAttractor_all hk (fun w hw ↦ ?_) hΓ
    obtain ⟨i, _, hi⟩ := exists_isOccurrence_unfoldedDeBruijn (α := α) hk hw
    exact hi.isInfix.trans ⟨sfWord α k k, [], by simp [sharpLowerBoundWord]⟩
  exact le_antisymm hle hge

/-- For any `n ≥ 1` and `k ≥ 1`, `n ≤ k * ((n + (k - 1)) / k)`. -/
private theorem le_mul_ceil_div {n k : ℕ} (hk : 1 ≤ k) :
    n ≤ k * ((n + (k - 1)) / k) := by
  have hdiv := Nat.div_add_mod (n + (k - 1)) k
  have hmod := Nat.mod_lt (n + (k - 1)) (by omega : 0 < k)
  omega

/-- For any `n : ℕ` and `k ≥ 1`, `((n + (k - 1)) / k : ℕ) : ℝ ≤ (n : ℝ) / (k : ℝ) + 1`. -/
private theorem cast_ceil_div_le {n k : ℕ} (hk : 1 ≤ k) :
    (((n + (k - 1)) / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : (((n + (k - 1)) / k : ℕ) : ℝ) ≤ ((n + (k - 1) : ℕ) : ℝ) / (k : ℝ) :=
    Nat.cast_div_le
  have h2 : ((n + (k - 1) : ℕ) : ℝ) / (k : ℝ) =
      (n : ℝ) / (k : ℝ) + ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
    push_cast; rw [add_div]
  have h3 : ((k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]
    exact_mod_cast (show k - 1 ≤ k by omega)
  linarith

/-- For `k ≥ 2` and `σ ≥ 1`, the chained de Bruijn optimal cost upper bound satisfies
`∑ i ∈ Icc 1 k, (σ ^ i + (i - 1)) / i ≤ σ ^ k / k + (2 * k) * σ ^ (k - 1)` in `ℝ`. -/
private theorem sum_chainDeBruijn_cost_le {k σ : ℕ} (hk : 2 ≤ k) (hσ : 1 ≤ σ) :
    ((∑ i ∈ Finset.Icc 1 k, (σ ^ i + (i - 1)) / i : ℕ) : ℝ) ≤
      (σ : ℝ) ^ k / (k : ℝ) + (2 * (k : ℝ)) * (σ : ℝ) ^ (k - 1) := by
  have hσ_ge1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hpow_ge1 : (1 : ℝ) ≤ (σ : ℝ) ^ (k - 1) := one_le_pow₀ hσ_ge1
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hk_not : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
  rw [hsplit, Finset.sum_insert hk_not, Nat.cast_add, Nat.cast_sum]
  have htop : (((σ ^ k + (k - 1)) / k : ℕ) : ℝ) ≤ (σ : ℝ) ^ k / (k : ℝ) + 1 := by
    simpa [Nat.cast_pow] using cast_ceil_div_le (n := σ ^ k) (k := k) (by omega)
  have hlow : ∑ i ∈ Finset.Icc 1 (k - 1), (((σ ^ i + (i - 1)) / i : ℕ) : ℝ) ≤
      ∑ _i ∈ Finset.Icc 1 (k - 1), (2 * (σ : ℝ) ^ (k - 1)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    have hci : (((σ ^ i + (i - 1)) / i : ℕ) : ℝ) ≤ (σ : ℝ) ^ i / (i : ℝ) + 1 := by
      simpa [Nat.cast_pow] using cast_ceil_div_le (n := σ ^ i) (k := i) hi1
    have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hdiv_le : (σ : ℝ) ^ i / (i : ℝ) ≤ (σ : ℝ) ^ i :=
      div_le_self (by positivity) hi_ge1
    have hpow_le : (σ : ℝ) ^ i ≤ (σ : ℝ) ^ (k - 1) := pow_le_pow_right₀ hσ_ge1 hik
    linarith
  have hlow_eval : ∑ _i ∈ Finset.Icc 1 (k - 1), (2 * (σ : ℝ) ^ (k - 1)) =
      ((k - 1 : ℕ) : ℝ) * (2 * (σ : ℝ) ^ (k - 1)) := by
    rw [Finset.sum_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega, nsmul_eq_mul]
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hlow_eval, hk1_cast] at hlow
  nlinarith

/-- **Lemma `lemma:onlinelower` (`main.tex:884-900`)**: for every constant `k ≥ 1`, the
competitive ratio of `Lazy` for the online `k`-attractor problem on
`SF(k) ∏_{i=1}^k dB(i, Σ)` converges to `k` as `σ = |Σ| → ∞`. -/
theorem tendsto_competitiveRatio_lowerBoundWord {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun σ : ℕ ↦
        ((lazyKAttractor k (lowerBoundWord (Fin σ) k)).card : ℝ) /
          (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · -- `k = 1`: `Lazy` is optimal (`|Lazy_1(T)| = γ_1*(T)`), so ratio is `1` for all `σ ≥ 1`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with σ hσ
    have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
    have hle := card_lazyKAttractor_le_mul_min 1 (lowerBoundWord (Fin σ) 1)
    have hge := minKAttractorSize_le (isKAttractor_lazyKAttractor 1 (lowerBoundWord (Fin σ) 1))
    have hEq : (lazyKAttractor 1 (lowerBoundWord (Fin σ) 1)).card =
        minKAttractorSize 1 (lowerBoundWord (Fin σ) 1) := by omega
    have hpos : 0 < minKAttractorSize 1 (lowerBoundWord (Fin σ) 1) := by
      have h := div_le_minKAttractorSize_lowerBoundWord (α := Fin σ) (k := 1) le_rfl
      simp only [Fintype.card_fin, pow_one, Nat.sub_self, add_zero, Nat.div_one] at h
      omega
    have hposR : (minKAttractorSize 1 (lowerBoundWord (Fin σ) 1) : ℝ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    simp [hEq, div_self hposR]
  · -- `k ≥ 2`: squeeze between `(1 - 1 / σ) / (1 / k + 2k / σ) → k` and constant `k`.
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hnum_tend : Filter.Tendsto (fun σ : ℕ ↦ (1 : ℝ) - 1 / (σ : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hden_tend : Filter.Tendsto (fun σ : ℕ ↦ (1 : ℝ) / (k : ℝ) + (2 * (k : ℝ)) / (σ : ℝ))
        Filter.atTop (nhds (1 / (k : ℝ))) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (2 * (k : ℝ)))
    have hlow_tend : Filter.Tendsto
        (fun σ : ℕ ↦ ((1 : ℝ) - 1 / (σ : ℝ)) / ((1 : ℝ) / (k : ℝ) + (2 * (k : ℝ)) / (σ : ℝ)))
        Filter.atTop (nhds (k : ℝ)) := by
      have hdiv := hnum_tend.div hden_tend (by positivity)
      rwa [one_div_one_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with σ hσ
      have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
      have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
      have hpow_pos : (0 : ℝ) < (σ : ℝ) ^ k := pow_pos hσ_pos k
      have hpow_eq : (σ : ℝ) ^ k = (σ : ℝ) ^ (k - 1) * (σ : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hM_pos_nat : 0 < minKAttractorSize k (lowerBoundWord (Fin σ) k) := by
        have h1 := div_le_minKAttractorSize_lowerBoundWord (α := Fin σ) (k := k) hk
        rw [Fintype.card_fin] at h1
        have h3 : 0 < σ ^ k := pow_pos (by omega) k
        have hdiv : 0 < (σ ^ k + (k - 1)) / k := Nat.div_pos (by omega) (by omega)
        omega
      have hM_pos : (0 : ℝ) < (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) := by
        exact_mod_cast hM_pos_nat
      have hN_ge : σ ^ k - σ ^ (k - 1) ≤ (lazyKAttractor k (lowerBoundWord (Fin σ) k)).card := by
        calc
          σ ^ k - σ ^ (k - 1) ≤ (lazyKAttractor k (SFWord (Fin σ) k)).card := by
            simpa [Fintype.card_fin] using card_lazyKAttractor_SFWord_ge (Fin σ) hk2
          _ ≤ (lazyKAttractor k (lowerBoundWord (Fin σ) k)).card :=
            card_lazyKAttractor_append_ge k _ _
      have hN_ge_R : (1 : ℝ) - 1 / (σ : ℝ) ≤
          ((lazyKAttractor k (lowerBoundWord (Fin σ) k)).card : ℝ) / (σ : ℝ) ^ k := by
        have hle_pow : σ ^ (k - 1) ≤ σ ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hcast : (σ : ℝ) ^ k - (σ : ℝ) ^ (k - 1) ≤
            ((lazyKAttractor k (lowerBoundWord (Fin σ) k)).card : ℝ) := by
          have hsub : (((σ ^ k - σ ^ (k - 1) : ℕ) : ℝ)) = (σ : ℝ) ^ k - (σ : ℝ) ^ (k - 1) := by
            rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]
          rw [← hsub]
          exact_mod_cast hN_ge
        have hLHS : (1 : ℝ) - 1 / (σ : ℝ) = ((σ : ℝ) ^ k - (σ : ℝ) ^ (k - 1)) / (σ : ℝ) ^ k := by
          rw [sub_div, div_self hpow_pos.ne', hpow_eq, div_mul_eq_div_div,
            div_self (pow_pos hσ_pos _).ne']
        rw [hLHS]
        exact div_le_div_of_nonneg_right hcast hpow_pos.le
      have hM_le_R : (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) / (σ : ℝ) ^ k ≤
          1 / (k : ℝ) + (2 * (k : ℝ)) / (σ : ℝ) := by
        have hM_le_sum : (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) ≤
            ((∑ i ∈ Finset.Icc 1 k, (σ ^ i + (i - 1)) / i : ℕ) : ℝ) := by
          have h := minKAttractorSize_lowerBoundWord_le (α := Fin σ) k
          simp only [Fintype.card_fin] at h
          exact_mod_cast h
        have hM_le := hM_le_sum.trans (sum_chainDeBruijn_cost_le hk2 (by omega))
        have hRHS : 1 / (k : ℝ) + (2 * (k : ℝ)) / (σ : ℝ) =
            ((σ : ℝ) ^ k / (k : ℝ) + (2 * (k : ℝ)) * (σ : ℝ) ^ (k - 1)) / (σ : ℝ) ^ k := by
          have hpow_eq' : (σ : ℝ) ^ k = (σ : ℝ) * (σ : ℝ) ^ (k - 1) := by
            rw [mul_comm]; exact hpow_eq
          rw [add_div, div_div, mul_comm (k : ℝ), ← div_div, div_self hpow_pos.ne',
            hpow_eq', mul_div_mul_right _ _ (pow_pos hσ_pos _).ne']
        rw [hRHS]
        exact div_le_div_of_nonneg_right hM_le hpow_pos.le
      have hratio_eq :
          ((lazyKAttractor k (lowerBoundWord (Fin σ) k)).card : ℝ) /
            (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) =
          (((lazyKAttractor k (lowerBoundWord (Fin σ) k)).card : ℝ) / (σ : ℝ) ^ k) /
            ((minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) / (σ : ℝ) ^ k) := by
        rw [div_div_div_cancel_right₀ hpow_pos.ne']
      rw [hratio_eq]
      exact div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hpow_pos.le)
        hN_ge_R (div_pos hM_pos hpow_pos) hM_le_R
    · filter_upwards [Filter.eventually_ge_atTop 1] with σ hσ
      have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
      have hM_pos_nat : 0 < minKAttractorSize k (lowerBoundWord (Fin σ) k) := by
        have h1 := div_le_minKAttractorSize_lowerBoundWord (α := Fin σ) (k := k) hk
        rw [Fintype.card_fin] at h1
        have h3 : 0 < σ ^ k := pow_pos (by omega) k
        have hdiv : 0 < (σ ^ k + (k - 1)) / k := Nat.div_pos (by omega) (by omega)
        omega
      have hM_pos : (0 : ℝ) < (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) := by
        exact_mod_cast hM_pos_nat
      rw [div_le_iff₀ hM_pos]
      exact_mod_cast card_lazyKAttractor_le_mul_min k (lowerBoundWord (Fin σ) k)

/-- **Lemma `lemma:onlinesharplower` (`main.tex:904-917`)**: for every constant `k ≥ 1`, the
competitive ratio of `Lazy` for the online sharp `k`-attractor problem on
`sf(k, k) dB(k, Σ)` converges to `k` as `σ = |Σ| → ∞`. -/
theorem tendsto_competitiveRatio_sharpLowerBoundWord {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun σ : ℕ ↦
        ((lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card : ℝ) /
          (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · -- `k = 1`: `LazySharp` is optimal (`|LazySharp_1(T)| = γ_1^#(T)`), ratio is `1` for `σ ≥ 1`.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with σ hσ
    have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
    have hle := card_lazySharpKAttractor_le_mul_min 1 (sharpLowerBoundWord (Fin σ) 1)
    have hge := minSharpKAttractorSize_le
      (isSharpKAttractor_lazySharpKAttractor 1 (sharpLowerBoundWord (Fin σ) 1))
    have hEq : (lazySharpKAttractor 1 (sharpLowerBoundWord (Fin σ) 1)).card =
        minSharpKAttractorSize 1 (sharpLowerBoundWord (Fin σ) 1) := by omega
    have hpos : 0 < minSharpKAttractorSize 1 (sharpLowerBoundWord (Fin σ) 1) := by
      rw [minSharpKAttractorSize_sharpLowerBoundWord_eq (α := Fin σ) le_rfl]
      simp [Fintype.card_fin]
      omega
    have hposR : (minSharpKAttractorSize 1 (sharpLowerBoundWord (Fin σ) 1) : ℝ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    simp [hEq, div_self hposR]
  · -- `k ≥ 2`: squeeze between `(1 - 1 / σ) ^ 2 / (1 / k + 1 / σ) → k` and constant `k`.
    -- Note that for `k = 2`, `(1 - 1 / σ) ^ 2 ≤ 1 - 1 / σ`, so the same lower sequence works for
    -- all `k ≥ 2` simultaneously!
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hnum_tend : Filter.Tendsto (fun σ : ℕ ↦ ((1 : ℝ) - 1 / (σ : ℝ)) ^ 2)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun σ : ℕ ↦ (1 : ℝ) - 1 / (σ : ℝ)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using h1.pow 2
    have hden_tend : Filter.Tendsto (fun σ : ℕ ↦ (1 : ℝ) / (k : ℝ) + 1 / (σ : ℝ))
        Filter.atTop (nhds (1 / (k : ℝ))) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlow_tend : Filter.Tendsto
        (fun σ : ℕ ↦ ((1 : ℝ) - 1 / (σ : ℝ)) ^ 2 / ((1 : ℝ) / (k : ℝ) + 1 / (σ : ℝ)))
        Filter.atTop (nhds (k : ℝ)) := by
      have hdiv := hnum_tend.div hden_tend (by positivity)
      rwa [one_div_one_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with σ hσ
      have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
      have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
      have hpow_pos : (0 : ℝ) < (σ : ℝ) ^ k := pow_pos hσ_pos k
      have hM_eq : minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) =
          (σ ^ k + (k - 1)) / k := by
        simpa [Fintype.card_fin] using
          minSharpKAttractorSize_sharpLowerBoundWord_eq (α := Fin σ) hk
      have hM_pos_nat : 0 < minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) := by
        rw [hM_eq]
        have h3 : 0 < σ ^ k := pow_pos (by omega) k
        exact Nat.div_pos (by omega) (by omega)
      have hM_pos : (0 : ℝ) < (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) := by
        exact_mod_cast hM_pos_nat
      have hN_ge_R : ((1 : ℝ) - 1 / (σ : ℝ)) ^ 2 ≤
          ((lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card : ℝ) / (σ : ℝ) ^ k := by
        have hcast_sub : ((σ - 1 : ℕ) : ℝ) = (σ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
        · have hN_nat : σ * (σ - 1) ≤
              (lazySharpKAttractor 2 (sharpLowerBoundWord (Fin σ) 2)).card := by
            calc
              σ * (σ - 1) = (spoonFeedList (Fin σ) 2).length := by
                rw [length_spoonFeedList_two, Fintype.card_fin]
              _ ≤ (lazySharpKAttractor 2 (sfWord (Fin σ) 2 2)).card :=
                card_lazySharpKAttractor_sfWord_two_ge (Fin σ)
              _ ≤ (lazySharpKAttractor 2 (sharpLowerBoundWord (Fin σ) 2)).card :=
                card_lazySharpKAttractor_append_ge 2 _ _
          have hN_R : (σ : ℝ) * ((σ : ℝ) - 1) ≤
              ((lazySharpKAttractor 2 (sharpLowerBoundWord (Fin σ) 2)).card : ℝ) := by
            rw [← hcast_sub]
            exact_mod_cast hN_nat
          have hsq : ((1 : ℝ) - 1 / (σ : ℝ)) ^ 2 ≤ ((σ : ℝ) * ((σ : ℝ) - 1)) / (σ : ℝ) ^ 2 := by
            have h1 : ((σ : ℝ) * ((σ : ℝ) - 1)) / (σ : ℝ) ^ 2 = 1 - 1 / (σ : ℝ) := by
              rw [sq, mul_div_mul_left _ _ hσ_pos.ne', sub_div, div_self hσ_pos.ne']
            rw [h1]
            have h0 : (0 : ℝ) ≤ 1 - 1 / (σ : ℝ) := by
              have : (1 : ℝ) / (σ : ℝ) ≤ 1 := by
                rw [div_le_one hσ_pos]; exact_mod_cast (show 1 ≤ σ by omega)
              linarith
            have hle1 : (1 : ℝ) - 1 / (σ : ℝ) ≤ 1 := by
              have : (0 : ℝ) ≤ 1 / (σ : ℝ) := by positivity
              linarith
            nlinarith
          exact hsq.trans (div_le_div_of_nonneg_right hN_R hpow_pos.le)
        · have hN_nat : σ ^ (k - 2) * (σ - 1) ^ 2 ≤
              (lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card := by
            calc
              σ ^ (k - 2) * (σ - 1) ^ 2 = (spoonFeedList (Fin σ) k).length := by
                rw [length_spoonFeedList (Fin σ) hk3, Fintype.card_fin]
              _ ≤ (lazySharpKAttractor k (sfWord (Fin σ) k k)).card :=
                card_lazySharpKAttractor_sfWord_ge (Fin σ) hk3
              _ ≤ (lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card :=
                card_lazySharpKAttractor_append_ge k _ _
          have hN_R : (σ : ℝ) ^ (k - 2) * ((σ : ℝ) - 1) ^ 2 ≤
              ((lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card : ℝ) := by
            rw [← hcast_sub]
            exact_mod_cast hN_nat
          have hLHS : ((1 : ℝ) - 1 / (σ : ℝ)) ^ 2 =
              ((σ : ℝ) ^ (k - 2) * ((σ : ℝ) - 1) ^ 2) / (σ : ℝ) ^ k := by
            have hpow_eq : (σ : ℝ) ^ k = (σ : ℝ) ^ (k - 2) * (σ : ℝ) ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow_eq, mul_div_mul_left _ _ (pow_pos hσ_pos _).ne', ← div_pow,
              sub_div, div_self hσ_pos.ne']
          rw [hLHS]
          exact div_le_div_of_nonneg_right hN_R hpow_pos.le
      have hM_le_R : (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) / (σ : ℝ) ^ k ≤
          1 / (k : ℝ) + 1 / (σ : ℝ) := by
        rw [hM_eq]
        have h1 : (((σ ^ k + (k - 1)) / k : ℕ) : ℝ) ≤ (σ : ℝ) ^ k / (k : ℝ) + 1 := by
          simpa [Nat.cast_pow] using cast_ceil_div_le (n := σ ^ k) (k := k) hk
        have hpow_ge : (σ : ℝ) ≤ (σ : ℝ) ^ k := by
          simpa using pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ σ by omega) : (1 : ℝ) ≤ σ) hk
        have hinv_le : (1 : ℝ) / (σ : ℝ) ^ k ≤ 1 / (σ : ℝ) :=
          one_div_le_one_div_of_le hσ_pos hpow_ge
        calc
          (((σ ^ k + (k - 1)) / k : ℕ) : ℝ) / (σ : ℝ) ^ k ≤
              ((σ : ℝ) ^ k / (k : ℝ) + 1) / (σ : ℝ) ^ k :=
            div_le_div_of_nonneg_right h1 hpow_pos.le
          _ = 1 / (k : ℝ) + 1 / (σ : ℝ) ^ k := by
            rw [add_div, div_div, mul_comm (k : ℝ), ← div_div, div_self hpow_pos.ne']
          _ ≤ 1 / (k : ℝ) + 1 / (σ : ℝ) := add_le_add_right hinv_le _
      have hratio_eq :
          ((lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card : ℝ) /
            (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) =
          (((lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card : ℝ) / (σ : ℝ) ^ k) /
            ((minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) / (σ : ℝ) ^ k) := by
        rw [div_div_div_cancel_right₀ hpow_pos.ne']
      rw [hratio_eq]
      exact div_le_div₀ (div_nonneg (Nat.cast_nonneg _) hpow_pos.le)
        hN_ge_R (div_pos hM_pos hpow_pos) hM_le_R
    · filter_upwards [Filter.eventually_ge_atTop 1] with σ hσ
      have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
      have hM_pos_nat : 0 < minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) := by
        rw [minSharpKAttractorSize_sharpLowerBoundWord_eq (α := Fin σ) hk, Fintype.card_fin]
        have h3 : 0 < σ ^ k := pow_pos (by omega) k
        exact Nat.div_pos (by omega) (by omega)
      have hM_pos : (0 : ℝ) < (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) := by
        exact_mod_cast hM_pos_nat
      rw [div_le_iff₀ hM_pos]
      exact_mod_cast card_lazySharpKAttractor_le_mul_min k (sharpLowerBoundWord (Fin σ) k)

end CombinedLowerBoundInstances

section HeadlineTightCompetitiveness

variable {α : Type*} [DecidableEq α] [Infinite α]

/-- **Section 5 Headline Theorem (`main.tex:562-564`)**, lower bound part: on any infinite
alphabet `α`, for every constant `k ≥ 1` and every `ε > 0`, `Lazy` is not `(k - ε)`-competitive
for the online `k`-attractor problem. -/
theorem not_isCompetitiveK_lazyKAlg {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsCompetitiveK k ((k : ℝ) - ε) (lazyKAlg (α := α) k) := by
  intro hcomp
  obtain ⟨a, ha, hbound⟩ := isCompetitiveK_iff.mp hcomp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hRHS_tend : Filter.Tendsto (fun σ : ℕ ↦ ((k : ℝ) - ε) + (a * (k : ℝ)) / (σ : ℝ))
      Filter.atTop (nhds ((k : ℝ) - ε)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (a * (k : ℝ)))
  have hle_ev : ∀ᶠ σ : ℕ in Filter.atTop,
      ((lazyKAttractor k (lowerBoundWord (Fin σ) k)).card : ℝ) /
        (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) ≤
      ((k : ℝ) - ε) + (a * (k : ℝ)) / (σ : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with σ hσ
    have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
    let f : Fin σ → α := fun i ↦ Infinite.natEmbedding α i.val
    have hf : Function.Injective f := fun i j hij ↦
      Fin.ext ((Infinite.natEmbedding α).injective hij)
    have hT := hbound ((lowerBoundWord (Fin σ) k).map f)
    rw [lazyKAlg_run, lazyKAttractor_map k hf, minKAttractorSize_map k hf] at hT
    have hM_ge_nat : σ ≤ k * minKAttractorSize k (lowerBoundWord (Fin σ) k) := by
      have h1 := div_le_minKAttractorSize_lowerBoundWord (α := Fin σ) (k := k) hk
      rw [Fintype.card_fin] at h1
      have h2 := le_mul_ceil_div (n := σ ^ k) (k := k) hk
      have h3 : σ ≤ σ ^ k := by simpa using Nat.pow_le_pow_right (by omega : 0 < σ) hk
      have h4 := Nat.mul_le_mul_left k h1
      omega
    have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
    have hM_ge : (σ : ℝ) / (k : ℝ) ≤ (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) := by
      rw [div_le_iff₀ hk_pos, mul_comm]
      exact_mod_cast hM_ge_nat
    have hM_pos : (0 : ℝ) < (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) :=
      lt_of_lt_of_le (div_pos hσ_pos hk_pos) hM_ge
    have ha_div : a / (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) ≤
        (a * (k : ℝ)) / (σ : ℝ) := by
      calc
        a / (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) ≤ a / ((σ : ℝ) / (k : ℝ)) :=
          div_le_div_of_nonneg_left ha (div_pos hσ_pos hk_pos) hM_ge
        _ = (a * (k : ℝ)) / (σ : ℝ) := by rw [div_div_eq_mul_div]
    calc
      ((lazyKAttractor k (lowerBoundWord (Fin σ) k)).card : ℝ) /
          (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) ≤
          (((k : ℝ) - ε) * (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) + a) /
            (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) :=
        div_le_div_of_nonneg_right hT hM_pos.le
      _ = ((k : ℝ) - ε) + a / (minKAttractorSize k (lowerBoundWord (Fin σ) k) : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hM_pos.ne']
      _ ≤ ((k : ℝ) - ε) + (a * (k : ℝ)) / (σ : ℝ) := add_le_add_right ha_div _
  have hle_lim : (k : ℝ) ≤ (k : ℝ) - ε :=
    le_of_tendsto_of_tendsto (tendsto_competitiveRatio_lowerBoundWord hk) hRHS_tend hle_ev
  linarith

/-- **Section 5 Headline Theorem (`main.tex:562-564`)**: for every constant `k ≥ 1`, the greedy
algorithm `Lazy` for the online `k`-attractor problem has a strict competitive ratio of `k`, and
is not `(k - ε)`-competitive for any constant `ε > 0`. -/
theorem lazyKAlg_tight_competitiveness {k : ℕ} (hk : 1 ≤ k) :
    IsStrictlyCompetitiveK k (k : ℝ) (lazyKAlg (α := α) k) ∧
      ∀ ε : ℝ, 0 < ε → ¬ IsCompetitiveK k ((k : ℝ) - ε) (lazyKAlg (α := α) k) :=
  ⟨isStrictlyCompetitiveK_lazyKAlg k, fun _ hε ↦ not_isCompetitiveK_lazyKAlg hk hε⟩

/-- **Sharp `k`-attractor lower bound (`main.tex:557-558, 902-917`)**: on any infinite alphabet
`α`, for every constant `k ≥ 1` and every `ε > 0`, `Lazy` is not `(k - ε)`-competitive for the
online sharp `k`-attractor problem. -/
theorem not_isCompetitiveSharpK_lazySharpKAlg {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsCompetitiveSharpK k ((k : ℝ) - ε) (lazySharpKAlg (α := α) k) := by
  intro hcomp
  obtain ⟨a, ha, hbound⟩ := isCompetitiveSharpK_iff.mp hcomp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hRHS_tend : Filter.Tendsto (fun σ : ℕ ↦ ((k : ℝ) - ε) + (a * (k : ℝ)) / (σ : ℝ))
      Filter.atTop (nhds ((k : ℝ) - ε)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (a * (k : ℝ)))
  have hle_ev : ∀ᶠ σ : ℕ in Filter.atTop,
      ((lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card : ℝ) /
        (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) ≤
      ((k : ℝ) - ε) + (a * (k : ℝ)) / (σ : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with σ hσ
    have : Nonempty (Fin σ) := ⟨⟨0, by omega⟩⟩
    let f : Fin σ → α := fun i ↦ Infinite.natEmbedding α i.val
    have hf : Function.Injective f := fun i j hij ↦
      Fin.ext ((Infinite.natEmbedding α).injective hij)
    have hT := hbound ((sharpLowerBoundWord (Fin σ) k).map f)
    rw [lazySharpKAlg_run, lazySharpKAttractor_map k hf, minSharpKAttractorSize_map k hf] at hT
    have hM_ge_nat : σ ≤ k * minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) := by
      rw [minSharpKAttractorSize_sharpLowerBoundWord_eq (α := Fin σ) hk, Fintype.card_fin]
      have h2 := le_mul_ceil_div (n := σ ^ k) (k := k) hk
      have h3 : σ ≤ σ ^ k := by simpa using Nat.pow_le_pow_right (by omega : 0 < σ) hk
      omega
    have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
    have hM_ge : (σ : ℝ) / (k : ℝ) ≤
        (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) := by
      rw [div_le_iff₀ hk_pos, mul_comm]
      exact_mod_cast hM_ge_nat
    have hM_pos : (0 : ℝ) < (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) :=
      lt_of_lt_of_le (div_pos hσ_pos hk_pos) hM_ge
    have ha_div : a / (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) ≤
        (a * (k : ℝ)) / (σ : ℝ) := by
      calc
        a / (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) ≤
            a / ((σ : ℝ) / (k : ℝ)) :=
          div_le_div_of_nonneg_left ha (div_pos hσ_pos hk_pos) hM_ge
        _ = (a * (k : ℝ)) / (σ : ℝ) := by rw [div_div_eq_mul_div]
    calc
      ((lazySharpKAttractor k (sharpLowerBoundWord (Fin σ) k)).card : ℝ) /
          (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) ≤
          (((k : ℝ) - ε) * (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) + a) /
            (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) :=
        div_le_div_of_nonneg_right hT hM_pos.le
      _ = ((k : ℝ) - ε) + a / (minSharpKAttractorSize k (sharpLowerBoundWord (Fin σ) k) : ℝ) := by
        rw [add_div, mul_div_cancel_right₀ _ hM_pos.ne']
      _ ≤ ((k : ℝ) - ε) + (a * (k : ℝ)) / (σ : ℝ) := add_le_add_right ha_div _
  have hle_lim : (k : ℝ) ≤ (k : ℝ) - ε :=
    le_of_tendsto_of_tendsto (tendsto_competitiveRatio_sharpLowerBoundWord hk) hRHS_tend hle_ev
  linarith

/-- **Sharp `k`-attractor tight competitiveness (`main.tex:557-558, 902-917`)**: for every
constant `k ≥ 1`, `Lazy` for the online sharp `k`-attractor problem is strictly `k`-competitive,
and is not `(k - ε)`-competitive for any constant `ε > 0`. -/
theorem lazySharpKAlg_tight_competitiveness {k : ℕ} (hk : 1 ≤ k) :
    IsStrictlyCompetitiveSharpK k (k : ℝ) (lazySharpKAlg (α := α) k) ∧
      ∀ ε : ℝ, 0 < ε → ¬ IsCompetitiveSharpK k ((k : ℝ) - ε) (lazySharpKAlg (α := α) k) :=
  ⟨isStrictlyCompetitiveSharpK_lazySharpKAlg k, fun _ hε ↦
    not_isCompetitiveSharpK_lazySharpKAlg hk hε⟩

end HeadlineTightCompetitiveness

section NonVacuityWitnesses

/-- Non-degenerate joint witness for `IsDeBruijnSeq`, `IsLyndon`, and `IsKAttractor` on a binary
alphabet (`σ = 2`, order `p = 2`, string length `5`). -/
theorem nonvacuity_deBruijn_and_lyndon_witness :
    IsDeBruijnSeq 2 (lyndonDeBruijn (Fin 2) 2) ∧
      IsLyndon ([(0 : Fin 2), 1]) ∧
      IsKAttractor 2 (revUnfoldedDeBruijn (Fin 2) 2)
        (equidistantMarks 2 (revUnfoldedDeBruijn (Fin 2) 2).length) := by
  refine ⟨isDeBruijnSeq_lyndonDeBruijn (α := Fin 2) (by omega), ?_,
    isKAttractor_revUnfoldedDeBruijn_prime Nat.prime_two⟩
  rw [isLyndon_iff]
  refine ⟨by simp, fun r hr1 hr2 ↦ ?_⟩
  have hr : r = 1 := by simp at hr2; omega
  subst hr
  decide

/-- Non-degenerate joint witness for `OnlineAttractorAlg`, `IsKAttractor`, `IsSharpKAttractor`,
`IsStringAttractor`, and `HasUnmarkedGap` on the binary word `[false, true, false, false]`. -/
theorem nonvacuity_online_and_attractor_witness :
    let T : List Bool := [false, true, false, false]
    (lazyKAlg (α := Bool) 2).IsValidKAttractor 2 ∧
      (lazySharpKAlg (α := Bool) 2).IsValidSharpKAttractor 2 ∧
      (lazyStringAlg (α := Bool)).IsValidStringAttractor ∧
      IsKAttractor 2 T (lazyKAttractor 2 T) ∧
      IsSharpKAttractor 2 T (lazySharpKAttractor 2 T) ∧
      IsStringAttractor T (lazyStringAttractor T) ∧
      HasUnmarkedGap 2 T (lazyKAttractor 2 T) := by
  refine ⟨isValidKAttractor_lazyKAlg 2, isValidSharpKAttractor_lazySharpKAlg 2,
    isValidStringAttractor_lazyStringAlg,
    isKAttractor_lazyKAttractor 2 _,
    isSharpKAttractor_lazySharpKAttractor 2 _,
    isStringAttractor_lazyStringAttractor _, ?_⟩
  rw [hasUnmarkedGap_iff]
  refine ⟨2, by simp, fun i hi1 hi2 hi ↦ ?_⟩
  have hcalc : lazyKAttractor 2 [false, true, false, false] = {0, 1, 3} := by decide
  rw [hcalc] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  omega

end NonVacuityWitnesses

end Papers.arxiv_2407_15599
