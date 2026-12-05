
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira W. Herbst, Jesper Møller, Anne Marie
   Svane, "The asymptotic distribution of the scaled remainder for pseudo golden ratio
   expansions of a continuous random variable", arXiv:2404.08387,
   https://arxiv.org/abs/2404.08387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08387.TransferOperator

/-!
# Prefix-Suffix Decomposition of Admissible Words

This module provides the combinatorics of prefix-suffix concatenation used in the proof of
Proposition 5.2 of `arXiv:2404.08387`:

* `uniformLipRateConst` and `card_admissibleWord_mul_inv_pow_le`: the uniform cardinality bound
  $\#\Omega_m \le C_1(n) \beta^m$ for $m \ge n - 1$.
* `wordPrefix` and `cylinderInterval_subset_wordPrefix`: restriction of a word
  $J \in \Omega_{m_1 + m_2}$ to its length-$m_1$ prefix $J' \in \Omega_{m_1}$ and the cylinder
  inclusion $I_{J, m_1 + m_2} \subseteq I_{J', m_1}$.
* `joinWord`, `trailingOnes_joinWord`, and `splitWordEquiv`: the bijection between
  $\{J \in \Omega_{m_1 + m_2} \mid J|_{m_1} = J'\}$ and
  $\bigsqcup_{k=0}^{n - r(J') - 1} \Omega_{m_2 - (k + 1)}$ preserving the number of trailing $1$'s.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2404_08387

/-- Constant $C_1(n)$ controlling $\#\Omega_m / \beta^m$ in Proposition 5.2. -/
noncomputable def uniformLipRateConst {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  (n : ℝ) * (pseudoGoldenMean n ^ n * (innerVU n)⁻¹ + wordCountErrorConst hn)

lemma uniformLipRateConst_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ uniformLipRateConst hn := by
  unfold uniformLipRateConst
  refine mul_nonneg (Nat.cast_nonneg n) (add_nonneg ?_ (wordCountErrorConst_nonneg hn))
  exact mul_nonneg (pow_nonneg (pseudoGoldenMean_pos hn).le n)
    (inv_nonneg.mpr (innerVU_pos hn).le)

lemma card_admissibleWord_mul_inv_pow_le {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : n - 1 ≤ m) :
    (Fintype.card (AdmissibleWord n m) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ m ≤
      uniformLipRateConst hn := by
  have hβ_pos := pseudoGoldenMean_pos hn
  have hβ_gt1 := pseudoGoldenMean_gt_one hn
  have hβ_ne := pseudoGoldenMean_ne_zero hn
  have hcard := card_admissibleWord_eq_sum hn m
  rw [hcard, Nat.cast_sum, Finset.sum_mul]
  have hterm : ∀ r ∈ Finset.range n,
      (wordCount n m r : ℝ) * (pseudoGoldenMean n)⁻¹ ^ m ≤
        pseudoGoldenMean n ^ n * (innerVU n)⁻¹ + wordCountErrorConst hn := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hasym := wordCount_asymptotic hn hm ⟨r, hr⟩
    have hw_le : (wordCount n m r : ℝ) ≤
        pseudoGoldenMean n ^ (m + n - 1 - r) * (innerVU n)⁻¹ +
          wordCountErrorConst hn * secondRootModulus hn ^ m := by
      linarith [(abs_le.mp hasym).2]
    have hpow1 : pseudoGoldenMean n ^ (m + n - 1 - r) ≤ pseudoGoldenMean n ^ (m + n) :=
      pow_le_pow_right₀ hβ_gt1.le (by omega)
    have hpow2 : secondRootModulus hn ^ m ≤ pseudoGoldenMean n ^ m :=
      pow_le_pow_left₀ (secondRootModulus_pos hn).le
        ((secondRootModulus_lt_one hn).le.trans hβ_gt1.le) m
    have hmul_le := mul_le_mul_of_nonneg_right hw_le
      (pow_nonneg (inv_nonneg.mpr hβ_pos.le) m)
    refine hmul_le.trans ?_
    rw [add_mul]
    have h1 : pseudoGoldenMean n ^ (m + n - 1 - r) * (innerVU n)⁻¹ *
        (pseudoGoldenMean n)⁻¹ ^ m ≤ pseudoGoldenMean n ^ n * (innerVU n)⁻¹ := by
      have hvu_nn : 0 ≤ (innerVU n)⁻¹ := inv_nonneg.mpr (innerVU_pos hn).le
      calc pseudoGoldenMean n ^ (m + n - 1 - r) * (innerVU n)⁻¹ *
            (pseudoGoldenMean n)⁻¹ ^ m
          ≤ pseudoGoldenMean n ^ (m + n) * (innerVU n)⁻¹ *
              (pseudoGoldenMean n)⁻¹ ^ m := by
            gcongr
        _ = (pseudoGoldenMean n ^ m * (pseudoGoldenMean n)⁻¹ ^ m) *
              (pseudoGoldenMean n ^ n * (innerVU n)⁻¹) := by
            rw [pow_add]; ring
        _ = pseudoGoldenMean n ^ n * (innerVU n)⁻¹ := by
            rw [← mul_pow, mul_inv_cancel₀ hβ_ne, one_pow, one_mul]
    have h2 : wordCountErrorConst hn * secondRootModulus hn ^ m *
        (pseudoGoldenMean n)⁻¹ ^ m ≤ wordCountErrorConst hn := by
      calc wordCountErrorConst hn * secondRootModulus hn ^ m *
            (pseudoGoldenMean n)⁻¹ ^ m
          ≤ wordCountErrorConst hn * pseudoGoldenMean n ^ m *
              (pseudoGoldenMean n)⁻¹ ^ m := by
            have := wordCountErrorConst_nonneg hn
            gcongr
        _ = wordCountErrorConst hn *
              (pseudoGoldenMean n ^ m * (pseudoGoldenMean n)⁻¹ ^ m) := by ring
        _ = wordCountErrorConst hn := by
            rw [← mul_pow, mul_inv_cancel₀ hβ_ne, one_pow, mul_one]
    linarith
  calc ∑ r ∈ Finset.range n, (wordCount n m r : ℝ) * (pseudoGoldenMean n)⁻¹ ^ m
      ≤ ∑ _r ∈ Finset.range n,
          (pseudoGoldenMean n ^ n * (innerVU n)⁻¹ + wordCountErrorConst hn) :=
        Finset.sum_le_sum hterm
    _ = uniformLipRateConst hn := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, uniformLipRateConst]

/-- Truncate an admissible word of length $m_1 + m_2$ to its prefix of length $m_1$. -/
def wordPrefix {n m₁ m₂ : ℕ} (J : AdmissibleWord n (m₁ + m₂)) :
    AdmissibleWord n m₁ :=
  ⟨fun i : Fin m₁ ↦ J.1 ⟨i.1, by omega⟩,
    ⟨fun i ↦ J.2.1 ⟨i.1, by omega⟩, fun k ↦ by
      obtain ⟨i, hi0⟩ := J.2.2 ⟨k.1, by omega⟩
      exact ⟨i, hi0⟩⟩⟩

lemma cylinderInterval_subset_wordPrefix {n m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (J : AdmissibleWord n (m₁ + m₂)) :
    cylinderInterval J ⊆ cylinderInterval (wordPrefix J) := by
  intro x hxJ
  have hx01 := cylinderInterval_subset_Ico hn J hxJ
  have hpref := (prefix_eq_iff_mem_cylinderInterval hn hx01 J).mpr hxJ
  rw [← prefix_eq_iff_mem_cylinderInterval hn hx01 (wordPrefix J)]
  intro i
  exact hpref ⟨i.1, by omega⟩

private lemma trailingOnesAux_congr_len {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (w₁ : Fin m₁ → ℕ) (w₂ : Fin m₂ → ℕ)
    (hw : ∀ (i : ℕ) (h₁ : i < m₁) (h₂ : i < m₂), w₁ ⟨i, h₁⟩ = w₂ ⟨i, h₂⟩) :
    trailingOnesAux w₁ = trailingOnesAux w₂ := by
  subst hm
  congr 1
  ext i
  exact hw i.1 i.2 i.2

private lemma trailingOnesAux_after_zero :
    ∀ {A B : ℕ} (w : Fin (A + 1 + B) → ℕ),
      w ⟨A, by omega⟩ = 0 →
      trailingOnesAux w = trailingOnesAux (fun j : Fin B ↦ w ⟨A + 1 + j.1, by omega⟩)
  | _, 0, w, hw0 => by
    rw [trailingOnesAux_succ, trailingOnesAux_zero, hw0]
    simp
  | A, B + 1, w, hw0 => by
    let w' : Fin ((A + 1 + B) + 1) → ℕ := fun idx ↦ w ⟨idx.1, by omega⟩
    have hw_eq : trailingOnesAux w = trailingOnesAux w' :=
      trailingOnesAux_congr_len (by omega) w w' fun _ _ _ ↦ rfl
    rw [hw_eq, trailingOnesAux_succ, trailingOnesAux_succ]
    have hlast_eq : w' ⟨A + 1 + B, Nat.lt_succ_self _⟩ =
        (fun j : Fin (B + 1) ↦ w ⟨A + 1 + j.1, by omega⟩)
          ⟨B, Nat.lt_succ_self B⟩ := rfl
    rw [hlast_eq]
    split_ifs with h1
    · congr 1
      exact trailingOnesAux_after_zero (A := A) (B := B)
        (fun idx : Fin (A + 1 + B) ↦ w' idx.castSucc) (by simpa [w'] using hw0)
    · rfl

/-- Concatenate a prefix $J' \in \Omega_{m_1}$, a block $1^k 0$ with $k < n - r(J')$, and a suffix
$W \in \Omega_{m_2 - (k + 1)}$ to obtain an admissible word in $\Omega_{m_1 + m_2}$. -/
def joinWord {n m₁ m₂ : ℕ} (hn : 2 ≤ n) (hm₁ : n - 1 ≤ m₁) (hm₂ : 2 * n ≤ m₂)
    (J' : AdmissibleWord n m₁) (k : Fin (n - trailingOnes J'))
    (W : AdmissibleWord n (m₂ - (k.1 + 1))) : AdmissibleWord n (m₁ + m₂) :=
  ⟨fun idx : Fin (m₁ + m₂) ↦
    if h1 : idx.1 < m₁ then J'.1 ⟨idx.1, h1⟩
    else if idx.1 < m₁ + k.1 then 1
    else if idx.1 = m₁ + k.1 then 0
    else W.1 ⟨idx.1 - (m₁ + k.1 + 1), by omega⟩,
  ⟨fun idx ↦ by
    dsimp only
    split_ifs with h1 h2 h3
    · exact J'.2.1 ⟨idx.1, h1⟩
    · omega
    · omega
    · exact W.2.1 ⟨idx.1 - (m₁ + k.1 + 1), by omega⟩,
  fun p ↦ by
    have hn_ge : 2 ≤ n := hn
    have hm₁' : n - 1 ≤ m₁ := hm₁
    have hm₂_n : n ≤ m₂ := by linarith
    have htr_lt := trailingOnes_lt_n hn J'
    have hk_lt : k.1 < n - trailingOnes J' := k.2
    rcases p with ⟨pval, hp_lt⟩
    have hp_add : pval + n ≤ m₁ + m₂ := by
      have h1 := Nat.lt_sub_iff_add_lt.mp hp_lt
      omega
    by_cases hp1 : pval + n ≤ m₁
    · obtain ⟨i, hi0⟩ := J'.2.2 ⟨pval, by omega⟩
      refine ⟨i, ?_⟩
      dsimp only
      rw [dite_eq_left (by omega)]
      exact hi0
    · by_cases hp2 : pval ≤ m₁ + k.1 ∧ m₁ + k.1 < pval + n
      · refine ⟨⟨m₁ + k.1 - pval, by omega⟩, ?_⟩
        dsimp only
        have hidx_eq : pval + (m₁ + k.1 - pval) = m₁ + k.1 := by omega
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hidx_eq]
      · by_cases hp3 : pval + n ≤ m₁ + k.1
        · have htr_le := trailingOnes_le_len J'
          have htr_lt_m1 : trailingOnes J' < m₁ := by omega
          let z := m₁ - 1 - trailingOnes J'
          have hz_eq : z = m₁ - 1 - trailingOnes J' := rfl
          have hz_lt_m1 : z < m₁ := by omega
          have hfin_z : (⟨z, hz_lt_m1⟩ : Fin m₁) =
              ⟨m₁ - 1 - trailingOnesAux J'.1, by omega⟩ := by
            apply Fin.ext; dsimp [z]; rw [trailingOnes_def]
          have hz_ne1 := trailingOnesAux_stop_ne_one J'.1 htr_lt_m1
          have hz_lt2 := J'.2.1 ⟨m₁ - 1 - trailingOnesAux J'.1, by omega⟩
          have hz0 : J'.1 ⟨z, hz_lt_m1⟩ = 0 := by rw [hfin_z]; omega
          refine ⟨⟨z - pval, by omega⟩, ?_⟩
          dsimp only
          rw [dite_eq_left (by omega)]
          have hfin : (⟨pval + (z - pval), by omega⟩ : Fin m₁) = ⟨z, hz_lt_m1⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hfin, hz0]
        · have hp4 : m₁ + k.1 + 1 ≤ pval := by omega
          obtain ⟨i, hi0⟩ := W.2.2 ⟨pval - (m₁ + k.1 + 1), by omega⟩
          refine ⟨i, ?_⟩
          dsimp only
          rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hfin : (⟨pval + i.1 - (m₁ + k.1 + 1), by omega⟩ :
              Fin (m₂ - (k.1 + 1))) = ⟨pval - (m₁ + k.1 + 1) + i.1, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          rw [hfin, hi0]⟩⟩

lemma wordPrefix_joinWord {n m₁ m₂ : ℕ} (hn : 2 ≤ n) (hm₁ : n - 1 ≤ m₁) (hm₂ : 2 * n ≤ m₂)
    (J' : AdmissibleWord n m₁) (k : Fin (n - trailingOnes J'))
    (W : AdmissibleWord n (m₂ - (k.1 + 1))) :
    wordPrefix (joinWord hn hm₁ hm₂ J' k W) = J' := by
  ext i
  dsimp [wordPrefix, joinWord]
  rw [ite_eq_left i.2]

lemma trailingOnes_joinWord {n m₁ m₂ : ℕ} (hn : 2 ≤ n) (hm₁ : n - 1 ≤ m₁)
    (hm₂ : 2 * n ≤ m₂) (J' : AdmissibleWord n m₁) (k : Fin (n - trailingOnes J'))
    (W : AdmissibleWord n (m₂ - (k.1 + 1))) :
    trailingOnes (joinWord hn hm₁ hm₂ J' k W) = trailingOnes W := by
  have hk_lt := k.2
  have htr_lt := trailingOnes_lt_n hn J'
  let w : Fin ((m₁ + k.1) + 1 + (m₂ - (k.1 + 1))) → ℕ :=
    fun idx ↦ (joinWord hn hm₁ hm₂ J' k W).1 ⟨idx.1, by omega⟩
  have htr_eq : trailingOnes (joinWord hn hm₁ hm₂ J' k W) = trailingOnesAux w :=
    trailingOnesAux_congr_len (by omega) _ w fun _ _ _ ↦ rfl
  rw [htr_eq, trailingOnesAux_after_zero w]
  · conv_rhs => rw [trailingOnes_def]
    congr 1
    funext j
    dsimp [w, joinWord]
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact congrArg W.1 (Fin.ext (by dsimp; omega))
  · dsimp [w, joinWord]
    rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- Existence of the first `0` after a prefix $J' \in \Omega_{m_1}$ inside an admissible
extension $J \in \Omega_{m_1 + m_2}$. -/
lemma exists_zero_after_prefix {n m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (hm₂ : 2 * n ≤ m₂) {J' : AdmissibleWord n m₁} {J : AdmissibleWord n (m₁ + m₂)}
    (hJ : wordPrefix J = J') :
    ∃ k : ℕ, ∃ hk : k < n - trailingOnes J', J.1 ⟨m₁ + k, by omega⟩ = 0 := by
  by_contra hno
  push Not at hno
  have htr_lt := trailingOnes_lt_n hn J'
  have htr_le := trailingOnes_le_len J'
  let p := m₁ - trailingOnes J'
  obtain ⟨i, hi0⟩ := J.2.2 ⟨p, by omega⟩
  by_cases hlt_m1 : p + i.1 < m₁
  · have hi_tr : m₁ - 1 - (p + i.1) < trailingOnes J' := by omega
    have h1 := trailingOnesAux_eq_one_of_lt J'.1 hi_tr
    have hidx_eq : (⟨m₁ - 1 - (m₁ - 1 - (p + i.1)), by
        have := trailingOnesAux_le_len J'.1; omega⟩ : Fin m₁) = ⟨p + i.1, hlt_m1⟩ := by
      ext; dsimp; omega
    rw [hidx_eq] at h1
    have hpref_i : J.1 ⟨p + i.1, by omega⟩ = J'.1 ⟨p + i.1, hlt_m1⟩ :=
      congrFun (congrArg Subtype.val hJ) ⟨p + i.1, hlt_m1⟩
    rw [hpref_i, h1] at hi0
    exact absurd hi0 (by decide)
  · have hk_lt : p + i.1 - m₁ < n - trailingOnes J' := by omega
    have hidx_eq : (⟨m₁ + (p + i.1 - m₁), by omega⟩ : Fin (m₁ + m₂)) =
        ⟨p + i.1, by omega⟩ := by
      ext; dsimp; omega
    exact hno (p + i.1 - m₁) hk_lt (by rwa [hidx_eq])

/-- The position $k \in \{0, \dots, n - r(J') - 1\}$ of the first `0` after $J'$. -/
noncomputable def firstZeroIdx {n m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (hm₂ : 2 * n ≤ m₂) {J' : AdmissibleWord n m₁} {J : AdmissibleWord n (m₁ + m₂)}
    (hJ : wordPrefix J = J') : ℕ :=
  Nat.find (exists_zero_after_prefix hn hm₂ hJ)

lemma firstZeroIdx_lt {n m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (hm₂ : 2 * n ≤ m₂) {J' : AdmissibleWord n m₁} {J : AdmissibleWord n (m₁ + m₂)}
    (hJ : wordPrefix J = J') :
    firstZeroIdx hn hm₂ hJ < n - trailingOnes J' :=
  (Nat.find_spec (exists_zero_after_prefix hn hm₂ hJ)).1

lemma firstZeroIdx_eq_zero {n m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (hm₂ : 2 * n ≤ m₂) {J' : AdmissibleWord n m₁} {J : AdmissibleWord n (m₁ + m₂)}
    (hJ : wordPrefix J = J') (hbound : m₁ + firstZeroIdx hn hm₂ hJ < m₁ + m₂) :
    J.1 ⟨m₁ + firstZeroIdx hn hm₂ hJ, hbound⟩ = 0 :=
  (Nat.find_spec (exists_zero_after_prefix hn hm₂ hJ)).2

lemma firstZeroIdx_eq_one_of_lt {n m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (hm₂ : 2 * n ≤ m₂) {J' : AdmissibleWord n m₁} {J : AdmissibleWord n (m₁ + m₂)}
    (hJ : wordPrefix J = J') {t : ℕ} (ht : t < firstZeroIdx hn hm₂ hJ)
    (hbound : m₁ + t < m₁ + m₂) :
    J.1 ⟨m₁ + t, hbound⟩ = 1 := by
  have hk := firstZeroIdx_lt hn hm₂ hJ
  have htr := trailingOnes_lt_n hn J'
  have hmin := Nat.find_min (exists_zero_after_prefix hn hm₂ hJ) ht
  have hlt2 := J.2.1 ⟨m₁ + t, hbound⟩
  have hne0 : J.1 ⟨m₁ + t, hbound⟩ ≠ 0 := fun h0 ↦ hmin ⟨by omega, h0⟩
  omega

private lemma joinWord_apply {n m₁ m₂ : ℕ} (hn : 2 ≤ n) (hm₁ : n - 1 ≤ m₁) (hm₂ : 2 * n ≤ m₂)
    (J' : AdmissibleWord n m₁) (k : Fin (n - trailingOnes J'))
    (W : AdmissibleWord n (m₂ - (k.1 + 1))) (idx : Fin (m₁ + m₂)) :
    (joinWord hn hm₁ hm₂ J' k W).1 idx =
      if h1 : idx.1 < m₁ then J'.1 ⟨idx.1, h1⟩
      else if idx.1 < m₁ + k.1 then 1
      else if idx.1 = m₁ + k.1 then 0
      else W.1 ⟨idx.1 - (m₁ + k.1 + 1), by
        have hk_lt := k.2; have htr_lt := trailingOnes_lt_n hn J'; omega⟩ := rfl

private lemma sigma_admissibleWord_ext {n m₂ R : ℕ} {k₁ k₂ : Fin R}
    {W₁ : AdmissibleWord n (m₂ - (k₁.1 + 1))} {W₂ : AdmissibleWord n (m₂ - (k₂.1 + 1))}
    (hk : k₁.1 = k₂.1)
    (hW : ∀ (j : ℕ) (h₁ : j < m₂ - (k₁.1 + 1)) (h₂ : j < m₂ - (k₂.1 + 1)),
      W₁.1 ⟨j, h₁⟩ = W₂.1 ⟨j, h₂⟩) :
    (⟨k₁, W₁⟩ : Σ k : Fin R, AdmissibleWord n (m₂ - (k.1 + 1))) = ⟨k₂, W₂⟩ := by
  have hk_eq : k₁ = k₂ := Fin.ext hk
  subst hk_eq
  congr 1
  ext j
  exact hW j.1 j.2 j.2

/-- Forward map splitting an admissible extension $J \in \Omega_{m_1 + m_2}$ of $J'$ at its
first `0` after the prefix. -/
noncomputable def splitWordToFun {n m₁ m₂ : ℕ} (hn : 2 ≤ n)
    (hm₂ : 2 * n ≤ m₂) (J' : AdmissibleWord n m₁)
    (p : { J : AdmissibleWord n (m₁ + m₂) // wordPrefix J = J' }) :
    Σ k : Fin (n - trailingOnes J'), AdmissibleWord n (m₂ - (k.1 + 1)) :=
  let k0 := firstZeroIdx hn hm₂ p.2
  have hk0_lt := firstZeroIdx_lt hn hm₂ p.2
  have htr := trailingOnes_lt_n hn J'
  let W : AdmissibleWord n (m₂ - (k0 + 1)) :=
    ⟨fun j : Fin (m₂ - (k0 + 1)) ↦ p.1.1 ⟨m₁ + k0 + 1 + j.1, by omega⟩,
      ⟨fun j ↦ p.1.2.1 ⟨m₁ + k0 + 1 + j.1, by omega⟩,
       fun q ↦ by
        obtain ⟨i, hi0⟩ := p.1.2.2 ⟨m₁ + k0 + 1 + q.1, by omega⟩
        refine ⟨i, ?_⟩
        have hidx_eq : (⟨m₁ + k0 + 1 + q.1 + i.1, by omega⟩ : Fin (m₁ + m₂)) =
            ⟨m₁ + k0 + 1 + (q.1 + i.1), by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hidx_eq] at hi0
        exact hi0⟩⟩
  ⟨⟨k0, hk0_lt⟩, W⟩

/-- Bijection between words in $\Omega_{m_1 + m_2}$ extending $J' \in \Omega_{m_1}$ and pairs
$(k, W)$ with $0 \le k < n - r(J')$ and $W \in \Omega_{m_2 - (k + 1)}$. -/
noncomputable def splitWordEquiv {n m₁ m₂ : ℕ} (hn : 2 ≤ n) (hm₁ : n - 1 ≤ m₁)
    (hm₂ : 2 * n ≤ m₂) (J' : AdmissibleWord n m₁) :
    { J : AdmissibleWord n (m₁ + m₂) // wordPrefix J = J' } ≃
      Σ k : Fin (n - trailingOnes J'), AdmissibleWord n (m₂ - (k.1 + 1)) where
  toFun := splitWordToFun hn hm₂ J'
  invFun := fun ⟨k, W⟩ ↦
    ⟨joinWord hn hm₁ hm₂ J' k W, wordPrefix_joinWord hn hm₁ hm₂ J' k W⟩
  left_inv := fun ⟨J, hJ⟩ ↦ by
    ext idx
    dsimp only [splitWordToFun]
    rw [joinWord_apply]
    have hk0_lt := firstZeroIdx_lt hn hm₂ hJ
    have htr := trailingOnes_lt_n hn J'
    by_cases h1 : idx.1 < m₁
    · rw [dite_eq_left h1]
      exact (congrFun (congrArg Subtype.val hJ) ⟨idx.1, h1⟩).symm
    · rw [dite_eq_right h1]
      by_cases h2 : idx.1 < m₁ + firstZeroIdx hn hm₂ hJ
      · rw [ite_eq_left h2]
        have ht_lt : idx.1 - m₁ < firstZeroIdx hn hm₂ hJ := by omega
        have h1_eq := firstZeroIdx_eq_one_of_lt hn hm₂ hJ ht_lt (by omega)
        have hidx_eq : (⟨m₁ + (idx.1 - m₁), by omega⟩ : Fin (m₁ + m₂)) = idx := by
          apply Fin.ext; dsimp; omega
        rw [hidx_eq] at h1_eq
        exact h1_eq.symm
      · rw [ite_eq_right h2]
        by_cases h3 : idx.1 = m₁ + firstZeroIdx hn hm₂ hJ
        · rw [ite_eq_left h3]
          have h0_eq := firstZeroIdx_eq_zero hn hm₂ hJ (by omega)
          have hidx_eq : (⟨m₁ + firstZeroIdx hn hm₂ hJ, by omega⟩ : Fin (m₁ + m₂)) = idx := by
            apply Fin.ext; dsimp; omega
          rw [hidx_eq] at h0_eq
          exact h0_eq.symm
        · rw [ite_eq_right h3]
          exact congrArg J.1 (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨k, W⟩ ↦ by
    have hn_ge : 2 ≤ n := hn
    have hm₂_n : n ≤ m₂ := by linarith
    rcases k with ⟨kval, hkval⟩
    have htr_lt := trailingOnes_lt_n hn J'
    have hk_eq : firstZeroIdx hn hm₂
        (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W) = kval := by
      unfold firstZeroIdx
      refine le_antisymm ?_ ?_
      · refine Nat.find_le ⟨hkval, ?_⟩
        rw [joinWord_apply]
        dsimp only
        rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      · by_contra hlt
        push Not at hlt
        obtain ⟨hlt_n, h0⟩ := Nat.find_spec
          (exists_zero_after_prefix hn hm₂
            (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W))
        have hlt_m1 : ¬ (m₁ + Nat.find
            (exists_zero_after_prefix hn hm₂
              (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W)) < m₁) := by omega
        have hlt_k : m₁ + Nat.find
            (exists_zero_after_prefix hn hm₂
              (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W)) < m₁ + kval := by omega
        rw [joinWord_apply] at h0
        dsimp only at h0
        rw [dite_eq_right hlt_m1, ite_eq_left hlt_k] at h0
        exact absurd h0 (by decide)
    dsimp only [splitWordToFun]
    refine sigma_admissibleWord_ext hk_eq fun j h₁ h₂ ↦ ?_
    have hk0_lt : firstZeroIdx hn hm₂
        (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W) < n - trailingOnes J' :=
      firstZeroIdx_lt hn hm₂ _
    rw [joinWord_apply]
    dsimp only
    have hge1 : ¬ (m₁ + firstZeroIdx hn hm₂
        (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W) + 1 + j < m₁) := by omega
    have hge2 : ¬ (m₁ + firstZeroIdx hn hm₂
        (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W) + 1 + j < m₁ + kval) := by omega
    have hne3 : ¬ (m₁ + firstZeroIdx hn hm₂
        (wordPrefix_joinWord hn hm₁ hm₂ J' ⟨kval, hkval⟩ W) + 1 + j = m₁ + kval) := by omega
    rw [dite_eq_right hge1, ite_eq_right hge2, ite_eq_right hne3]
    exact congrArg W.1 (Fin.ext (by dsimp; omega))

end Papers.arxiv_2404_08387
