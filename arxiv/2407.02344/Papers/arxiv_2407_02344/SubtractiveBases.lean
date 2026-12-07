module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guangping Liang, Yu Zhang, and Haode Zuo, "Additive and subtractive bases of Z_m in average",
arXiv:2407.02344 (v1, 2024-07-02), https://arxiv.org/abs/2407.02344. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02344.Defs
public import Papers.arxiv_2407_02344.PrimeExtraction

import PaperLib.Combinatorics.DifferenceSet.Singer

/-!
# Subtractive Bases of `ZMod m` in Average: Singer Difference Sets and Upper Bound

This module formalizes Section 3 of Liang, Zhang, and Zuo, *Additive and subtractive bases of
$\mathbb{Z}_m$ in average* (`arXiv:2407.02344v2`), proving that the minimal mean difference
representation count $g_m$ satisfies $\limsup_{m \to \infty} g_m \le 2$, together with the
complementary asymptotic lower bound $\liminf_{m \to \infty} g_m = 1$.

## Main declarations

* `Papers.arxiv_2407_02344.exists_finset_addDiffCount_eq_one_of_isPrimePow`: Singer's difference
  set construction for every prime power $q$.
* `Papers.arxiv_2407_02344.exists_finset_addDiffCount_eq_one_of_prime`: prime specialization in
  `ZMod (p ^ 2 + p + 1)`.
* `Papers.arxiv_2407_02344.card_eq_succ_of_forall_ne_zero_addDiffCount_eq_one`,
  `Papers.arxiv_2407_02344.mem_subBasisFinsets_of_forall_ne_zero_addDiffCount_eq_one`: cardinality
  `#A = p + 1` and subtractive-basis membership of a `(p ^ 2 + p + 1, *, 1)`-difference set.
* `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul`: lifting a subtractive basis of
  `ZMod (p ^ 2 + p + 1)` to a subtractive basis of `ZMod m` of cardinality at most `2 * #A`.
* `Papers.arxiv_2407_02344.limsup_minAvgDiffRepSeq_le`: upper bound
  `Filter.limsup Papers.arxiv_2407_02344.minAvgDiffRepSeq atTop ≤ 2`.
* `Papers.arxiv_2407_02344.liminf_minAvgDiffRepSeq_eq_one`: exact lower limit
  `Filter.liminf Papers.arxiv_2407_02344.minAvgDiffRepSeq atTop = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02344v2`):

* Section 1 (line 173, Singer's prime-power difference set result):
  `Papers.arxiv_2407_02344.exists_finset_addDiffCount_eq_one_of_isPrimePow`.
* Section 3, Lemma 3.1 (lines 380–382):
  `Papers.arxiv_2407_02344.exists_finset_addDiffCount_eq_one_of_prime`.
* Section 3, Lemma 3.3 (lines 402–449):
  `Papers.arxiv_2407_02344.exists_subBasis_card_le_two_mul`.
* Section 3, Theorem 1.2 (lines 166–171 and 452–490):
  `Papers.arxiv_2407_02344.card_eq_succ_of_forall_ne_zero_addDiffCount_eq_one`,
  `Papers.arxiv_2407_02344.mem_subBasisFinsets_of_forall_ne_zero_addDiffCount_eq_one`,
  `Papers.arxiv_2407_02344.limsup_minAvgDiffRepSeq_le`.
* Unconditional asymptotic evaluation of $\liminf_{m \to \infty} g_m$ (complementing the Section 1
  conjecture $\lim_{m \to \infty} g_m = 1$ at line 177):
  `Papers.arxiv_2407_02344.liminf_minAvgDiffRepSeq_eq_one`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2407_02344

private lemma intCast_sub_eq_of_lt {k : ℕ} [NeZero k] {a₁ a₂ : ZMod k} {z : ℕ} (hz : z < k)
    (h : a₁ - a₂ = (z : ZMod k)) :
    (a₁.val : ℤ) - (a₂.val : ℤ) = (z : ℤ) ∨
      (a₁.val : ℤ) - (a₂.val : ℤ) = (z : ℤ) - (k : ℤ) := by
  have hk : 0 < k := NeZero.pos k
  have h1 : a₁.val < k := ZMod.val_lt a₁
  have h2 : a₂.val < k := ZMod.val_lt a₂
  have hcast : (((a₁.val : ℤ) - (a₂.val : ℤ) - (z : ℤ) : ℤ) : ZMod k) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hcast
  have ht_gt : -2 < t := by nlinarith
  have ht_lt : t < 1 := by nlinarith
  have ht_cases : t = 0 ∨ t = -1 := by omega
  rcases ht_cases with rfl | rfl
  · left; linarith
  · right; linarith

private lemma div_add_one_sq_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {p : ℕ}
    (hp : 2 / ε ≤ (p : ℝ)) :
    4 * ((p : ℝ) + 1) ^ 2 / ((2 - ε) * ((p ^ 2 + p + 1 : ℕ) : ℝ)) ≤ 4 / (2 - 2 * ε) := by
  have hden1 : 0 < (2 - ε) * ((p ^ 2 + p + 1 : ℕ) : ℝ) := by
    have h1 : 0 < 2 - ε := by linarith
    have h2 : (0 : ℝ) < (p ^ 2 + p + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
    exact mul_pos h1 h2
  have hden2 : 0 < 2 - 2 * ε := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h2p : 2 ≤ ε * (p : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hε).mp hp
  have h2p2 : 2 * (p : ℝ) ≤ ε * (p : ℝ) ^ 2 := by nlinarith
  push_cast
  have hdiff :
      4 * ((2 - ε) * ((p : ℝ) ^ 2 + (p : ℝ) + 1)) - 4 * ((p : ℝ) + 1) ^ 2 * (2 - 2 * ε) =
        4 * ((ε * (p : ℝ) ^ 2 - 2 * (p : ℝ)) + 3 * ε * (p : ℝ) + ε) := by
    ring
  have hpos : 0 ≤ 4 * ((ε * (p : ℝ) ^ 2 - 2 * (p : ℝ)) + 3 * ε * (p : ℝ) + ε) := by
    have h3 : 0 ≤ 3 * ε * (p : ℝ) := by positivity
    linarith
  linarith

/-- Singer's perfect difference set theorem for prime powers: for every prime power `q`, there
exists `A : Finset (ZMod (q ^ 2 + q + 1))` such that every nonzero `n : ZMod (q ^ 2 + q + 1)`
has exactly `1` representation `n = x - y` with `x, y ∈ A`. -/
theorem exists_finset_addDiffCount_eq_one_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset (ZMod (q ^ 2 + q + 1)),
      ∀ n : ZMod (q ^ 2 + q + 1), n ≠ 0 → A.addDiffCount A n = 1 := by
  obtain ⟨A, hA⟩ := Finset.exists_isDifferenceSet_singer hq
  exact ⟨A, (Finset.isDifferenceSet_iff_addDiffCount.mp hA).2.2⟩

/-- For every prime `p`, there exists `A : Finset (ZMod (p ^ 2 + p + 1))` such that every
nonzero `n : ZMod (p ^ 2 + p + 1)` has `A.addDiffCount A n = 1`. -/
theorem exists_finset_addDiffCount_eq_one_of_prime {p : ℕ} (hp : Nat.Prime p) :
    ∃ A : Finset (ZMod (p ^ 2 + p + 1)),
      ∀ n : ZMod (p ^ 2 + p + 1), n ≠ 0 → A.addDiffCount A n = 1 :=
  exists_finset_addDiffCount_eq_one_of_isPrimePow hp.isPrimePow

/-- Any subset `A : Finset (ZMod (p ^ 2 + p + 1))` for a prime `p` realizing every nonzero element
uniquely as `x - y` (`x, y ∈ A`) has cardinality `p + 1`. -/
theorem card_eq_succ_of_forall_ne_zero_addDiffCount_eq_one {p : ℕ} (hp : Nat.Prime p)
    {A : Finset (ZMod (p ^ 2 + p + 1))}
    (hA : ∀ n : ZMod (p ^ 2 + p + 1), n ≠ 0 → A.addDiffCount A n = 1) :
    #A = p + 1 := by
  have hnz : NeZero (p ^ 2 + p + 1) := ⟨by positivity⟩
  have hsum : ∑ n : ZMod (p ^ 2 + p + 1), A.addDiffCount A n = (#A) ^ 2 :=
    sum_addDiffCount_self_eq_card_sq (p ^ 2 + p + 1) A
  have hsplit :
      ∑ n : ZMod (p ^ 2 + p + 1), A.addDiffCount A n =
        A.addDiffCount A 0 +
          ∑ n ∈ (Finset.univ : Finset (ZMod (p ^ 2 + p + 1))).erase 0, A.addDiffCount A n :=
    (Finset.add_sum_erase Finset.univ (fun n ↦ A.addDiffCount A n) (Finset.mem_univ 0)).symm
  have herase :
      ∑ n ∈ (Finset.univ : Finset (ZMod (p ^ 2 + p + 1))).erase 0, A.addDiffCount A n =
        p ^ 2 + p := by
    rw [Finset.sum_congr rfl fun n hn ↦ hA n (Finset.mem_erase.mp hn).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card, smul_eq_mul,
      mul_one]
    omega
  rw [hsplit, Finset.addDiffCount_self_zero, herase] at hsum
  have hp_pos : 0 < p := hp.pos
  have hsq_z : ((#A : ℤ) - (p + 1 : ℤ)) * ((#A : ℤ) + (p : ℤ)) = 0 := by
    have hsum_z : ((#A : ℤ) + ((p : ℤ) ^ 2 + (p : ℤ))) = (#A : ℤ) ^ 2 := by exact_mod_cast hsum
    linarith
  rcases mul_eq_zero.mp hsq_z with h1 | h2
  · omega
  · exfalso
    have hpz : (0 : ℤ) < p := Int.natCast_pos.mpr hp_pos
    omega

/-- Any subset `A : Finset (ZMod (p ^ 2 + p + 1))` for a prime `p` with `A.addDiffCount A n = 1`
for all `n ≠ 0` belongs to `ZMod.subBasisFinsets (p ^ 2 + p + 1)`. -/
theorem mem_subBasisFinsets_of_forall_ne_zero_addDiffCount_eq_one {p : ℕ} (hp : Nat.Prime p)
    [NeZero (p ^ 2 + p + 1)] {A : Finset (ZMod (p ^ 2 + p + 1))}
    (hA : ∀ n : ZMod (p ^ 2 + p + 1), n ≠ 0 → A.addDiffCount A n = 1) :
    A ∈ subBasisFinsets (p ^ 2 + p + 1) := by
  rw [mem_subBasisFinsets]
  intro n
  by_cases hn : n = 0
  · subst hn
    rw [Finset.addDiffCount_self_zero,
      card_eq_succ_of_forall_ne_zero_addDiffCount_eq_one hp hA]
    omega
  · rw [hA n hn]

/-- Given positive `m` and `p : ℕ` with `m < 2 * (p ^ 2 + p + 1)`, every subtractive basis
`A` of `ZMod (p ^ 2 + p + 1)` lifts to a subtractive basis `B` of `ZMod m` with
`#B ≤ 2 * #A`. -/
theorem exists_subBasis_card_le_two_mul {m p : ℕ} (hm : 0 < m)
    (hhi : m < 2 * (p ^ 2 + p + 1)) {A : Finset (ZMod (p ^ 2 + p + 1))}
    (hA : ∀ n : ZMod (p ^ 2 + p + 1), 1 ≤ A.addDiffCount A n) :
    ∃ B : Finset (ZMod m), #B ≤ 2 * #A ∧ ∀ n : ZMod m, 1 ≤ B.addDiffCount B n := by
  have hnz_m : NeZero m := ⟨hm.ne'⟩
  let k : ℕ := p ^ 2 + p + 1
  have hnz_k : NeZero k := ⟨by positivity⟩
  by_cases hlt : k < m
  · let r : ℕ := m - k
    have hm_eq : m = k + r := by omega
    have hr_lt : r < k := by omega
    let B : Finset (ZMod m) :=
      A.image (fun a ↦ (a.val : ZMod m)) ∪ A.image (fun a ↦ ((a.val + r : ℕ) : ZMod m))
    refine ⟨B, ?_, fun n ↦ ?_⟩
    · calc
        #B ≤ #(A.image fun a ↦ (a.val : ZMod m)) +
            #(A.image fun a ↦ ((a.val + r : ℕ) : ZMod m)) := Finset.card_union_le _ _
        _ ≤ #A + #A := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * #A := (two_mul #A).symm
    · have hn_lt : n.val < m := ZMod.val_lt n
      by_cases hn : n.val < k
      · obtain ⟨a₁, ha₁, a₂, ha₂, hdiff⟩ :=
          Finset.addDiffCount_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA (n.val : ZMod k)))
        rw [← sub_eq_add_neg] at hdiff
        rcases intCast_sub_eq_of_lt hn hdiff with heq | heq
        · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁))
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)) ?_)
          rw [← sub_eq_add_neg]
          have hcast : ((a₁.val : ZMod m) - (a₂.val : ZMod m)) =
              (((a₁.val : ℤ) - (a₂.val : ℤ) : ℤ) : ZMod m) := by
            push_cast
            rfl
          rw [hcast, heq, Int.cast_natCast, ZMod.natCast_zmod_val]
        · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁))
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂)) ?_)
          rw [← sub_eq_add_neg]
          have hcast : ((a₁.val : ZMod m) - ((a₂.val + r : ℕ) : ZMod m)) =
              ((((a₁.val : ℤ) - (a₂.val : ℤ)) - (r : ℤ) : ℤ) : ZMod m) := by
            push_cast
            ring
          rw [hcast, heq]
          have hsub_m : (n.val : ℤ) - (k : ℤ) - (r : ℤ) = (n.val : ℤ) - (m : ℤ) := by omega
          rw [hsub_m, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
            sub_zero, ZMod.natCast_zmod_val]
      · let d : ℕ := n.val - r
        have hd_lt : d < k := by omega
        obtain ⟨a₁, ha₁, a₂, ha₂, hdiff⟩ :=
          Finset.addDiffCount_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hA (d : ZMod k)))
        rw [← sub_eq_add_neg] at hdiff
        rcases intCast_sub_eq_of_lt hd_lt hdiff with heq | heq
        · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₁))
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)) ?_)
          rw [← sub_eq_add_neg]
          have hcast : (((a₁.val + r : ℕ) : ZMod m) - (a₂.val : ZMod m)) =
              (((a₁.val : ℤ) - (a₂.val : ℤ) + (r : ℤ) : ℤ) : ZMod m) := by
            push_cast
            ring
          rw [hcast, heq]
          have hadd_r : (d : ℤ) + (r : ℤ) = (n.val : ℤ) := by omega
          rw [hadd_r, Int.cast_natCast, ZMod.natCast_zmod_val]
        · refine Nat.succ_le_of_lt (Finset.addDiffCount_pos_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₁))
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha₂)) ?_)
          rw [← sub_eq_add_neg]
          have hcast : ((a₁.val : ZMod m) - (a₂.val : ZMod m)) =
              (((a₁.val : ℤ) - (a₂.val : ℤ) : ℤ) : ZMod m) := by
            push_cast
            rfl
          rw [hcast, heq]
          have hsub_m : (d : ℤ) - (k : ℤ) = (n.val : ℤ) - (m : ℤ) := by omega
          rw [hsub_m, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
            sub_zero, ZMod.natCast_zmod_val]
  · have hk_le : k ≤ (#A) ^ 2 := by
      calc
        k = ∑ _n : ZMod k, 1 := by simp [ZMod.card]
        _ ≤ ∑ n : ZMod k, A.addDiffCount A n := Finset.sum_le_sum fun n _ ↦ hA n
        _ = (#A) ^ 2 := sum_addDiffCount_self_eq_card_sq k A
    have hm_le : m ≤ (#A) ^ 2 := by omega
    have hsqrt : Nat.sqrt (m - 1) + 1 ≤ #A := by
      by_contra! hlt_card
      have hle : #A ≤ Nat.sqrt (m - 1) := by omega
      have hsq : (#A) ^ 2 ≤ Nat.sqrt (m - 1) * Nat.sqrt (m - 1) := by
        rw [sq]
        exact Nat.mul_le_mul hle hle
      have hsqrt_le := Nat.sqrt_le (m - 1)
      omega
    obtain ⟨B, hB_mem, hB_card⟩ := exists_subBasis_card_le_two_mul_sqrt m
    exact ⟨B, hB_card.trans (Nat.mul_le_mul_left 2 hsqrt), mem_subBasisFinsets.mp hB_mem⟩

/-- Asymptotic upper bound on the minimal mean difference representation count:
`Filter.limsup Papers.arxiv_2407_02344.minAvgDiffRepSeq Filter.atTop ≤ 2`. -/
theorem limsup_minAvgDiffRepSeq_le :
    Filter.limsup minAvgDiffRepSeq Filter.atTop ≤ 2 := by
  by_contra! hgt
  obtain ⟨b, hb2, hb_lt⟩ := exists_between hgt
  have hle_b : ∀ᶠ m : ℕ in Filter.atTop, minAvgDiffRepSeq m ≤ b := by
    let ε : ℝ := min (1 / 2) ((b - 2) / (2 * b))
    have hε : 0 < ε := lt_min (by norm_num) (by
      have hb_pos : 0 < b := by linarith
      have hb_sub : 0 < b - 2 := by linarith
      positivity)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε1 : ε < 1 := by linarith
    have h2ε_pos : 0 < 2 - 2 * ε := by linarith
    have h2mε_pos : 0 < 2 - ε := by linarith
    have hbound_b : 4 / (2 - 2 * ε) ≤ b := by
      have hε_b : ε ≤ (b - 2) / (2 * b) := min_le_right _ _
      have hb_pos : 0 < 2 * b := by linarith
      have h1 : 2 * b * ε ≤ b - 2 := by
        calc
          2 * b * ε ≤ 2 * b * ((b - 2) / (2 * b)) := mul_le_mul_of_nonneg_left hε_b hb_pos.le
          _ = b - 2 := by field_simp [hb_pos.ne']
      rw [div_le_iff₀ h2ε_pos]
      linarith
    let α : ℝ := 1 / Real.sqrt 2
    let β : ℝ := (1 / Real.sqrt 2 + 1 / Real.sqrt (2 - ε)) / 2
    have hα : 0 < α := by positivity
    have hsqrt_lt : Real.sqrt (2 - ε) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt h2mε_pos.le (by linarith)
    have hdiv_lt : 1 / Real.sqrt 2 < 1 / Real.sqrt (2 - ε) :=
      one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr h2mε_pos) hsqrt_lt
    have hαβ : α < β := by dsimp [α, β]; linarith
    have hβ_lt : β < 1 / Real.sqrt (2 - ε) := by dsimp [β]; linarith
    have hβ_pos : 0 < β := hα.trans hαβ
    let c : ℝ := (2 - ε) * β ^ 2
    have hc_lt : c < 1 := by
      have hsq : β ^ 2 < (1 / Real.sqrt (2 - ε)) ^ 2 := by nlinarith
      have hinv : (1 / Real.sqrt (2 - ε)) ^ 2 = 1 / (2 - ε) := by
        rw [div_pow, one_pow, Real.sq_sqrt h2mε_pos.le]
      calc
        c = (2 - ε) * β ^ 2 := rfl
        _ < (2 - ε) * (1 / (2 - ε)) := by nlinarith [hsq, hinv]
        _ = 1 := mul_one_div_cancel h2mε_pos.ne'
    have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc_lt
    let M : ℝ := max 1 (max ((2 - ε) * (β + 1) / (1 - c)) (2 * Real.sqrt 2 / ε))
    have hsqrt_atTop :
        ∀ᶠ m : ℕ in Filter.atTop, M ≤ Real.sqrt (m : ℝ) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M
    filter_upwards [Filter.eventually_ge_atTop 1, hsqrt_atTop,
      eventually_exists_prime_between_mul_sqrt hα hαβ] with m hm1 hm_sqrt hprime
    obtain ⟨p, hp, hp_lo, hp_hi⟩ := hprime
    have hnz_m : NeZero m := ⟨by omega⟩
    have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hsqrt_ge_1 : 1 ≤ Real.sqrt (m : ℝ) := (le_max_left _ _).trans hm_sqrt
    have hsqrt_ge_c : (2 - ε) * (β + 1) / (1 - c) ≤ Real.sqrt (m : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hm_sqrt
    have hsqrt_ge_p : 2 * Real.sqrt 2 / ε ≤ Real.sqrt (m : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hm_sqrt
    have hhi : m < 2 * (p ^ 2 + p + 1) := by
      have hsq : (α * Real.sqrt (m : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by
        have hnn : 0 ≤ α * Real.sqrt (m : ℝ) := by positivity
        nlinarith
      have hhalf : (α * Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) / 2 := by
        dsimp [α]
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hm_pos_real.le]
        ring
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hreal : (m : ℝ) < 2 * ((p ^ 2 + p + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    have hlo : (2 - ε) * ((p ^ 2 + p + 1 : ℕ) : ℝ) < (m : ℝ) := by
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hpsq_lt : (p : ℝ) ^ 2 < β ^ 2 * (m : ℝ) := by
        have h1 : (p : ℝ) ^ 2 < (β * Real.sqrt (m : ℝ)) ^ 2 := by nlinarith
        have h2 : (β * Real.sqrt (m : ℝ)) ^ 2 = β ^ 2 * (m : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hm_pos_real.le]
        linarith
      have hpoly : ((p ^ 2 + p + 1 : ℕ) : ℝ) < β ^ 2 * (m : ℝ) + (β + 1) * Real.sqrt (m : ℝ) := by
        push_cast
        linarith
      have hlin : (2 - ε) * (β + 1) * Real.sqrt (m : ℝ) ≤ (1 - c) * (m : ℝ) := by
        have h1 : (2 - ε) * (β + 1) ≤ (1 - c) * Real.sqrt (m : ℝ) := by
          simpa [mul_comm] using (div_le_iff₀ h1mc_pos).mp hsqrt_ge_c
        have h2 : (2 - ε) * (β + 1) * Real.sqrt (m : ℝ) ≤
            (1 - c) * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        have h3 : (1 - c) * Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (1 - c) * (m : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt hm_pos_real.le]
        linarith
      calc
        (2 - ε) * ((p ^ 2 + p + 1 : ℕ) : ℝ)
          < (2 - ε) * (β ^ 2 * (m : ℝ) + (β + 1) * Real.sqrt (m : ℝ)) :=
            mul_lt_mul_of_pos_left hpoly h2mε_pos
        _ = c * (m : ℝ) + (2 - ε) * (β + 1) * Real.sqrt (m : ℝ) := by
            dsimp [c]; ring
        _ ≤ c * (m : ℝ) + (1 - c) * (m : ℝ) := by linarith
        _ = (m : ℝ) := by ring
    have hp_ge : 2 / ε ≤ (p : ℝ) := by
      have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : α * (2 * Real.sqrt 2 / ε) ≤ α * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_ge_p hα.le
      have h2 : α * (2 * Real.sqrt 2 / ε) = 2 / ε := by
        dsimp [α]
        field_simp [hsqrt2_pos.ne']
      linarith
    obtain ⟨A, hA⟩ := exists_finset_addDiffCount_eq_one_of_prime hp
    have hnz_k : NeZero (p ^ 2 + p + 1) := ⟨by positivity⟩
    have hA_mem := mem_subBasisFinsets_of_forall_ne_zero_addDiffCount_eq_one hp hA
    have hA_card : #A = p + 1 := card_eq_succ_of_forall_ne_zero_addDiffCount_eq_one hp hA
    obtain ⟨B, hB_card, hB_basis⟩ :=
      exists_subBasis_card_le_two_mul hm1 hhi (mem_subBasisFinsets.mp hA_mem)
    have hB_mem : B ∈ subBasisFinsets m := mem_subBasisFinsets.mpr hB_basis
    have hden_pos : 0 < (2 - ε) * ((p ^ 2 + p + 1 : ℕ) : ℝ) :=
      mul_pos h2mε_pos (by exact_mod_cast Nat.succ_pos _)
    have hB_sq : (#B : ℝ) ^ 2 ≤ 4 * ((p : ℝ) + 1) ^ 2 := by
      have h1 : (#B : ℝ) ≤ 2 * ((p : ℝ) + 1) := by
        have h2 : #B ≤ 2 * (p + 1) := hA_card ▸ hB_card
        exact_mod_cast h2
      have hnn : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
      nlinarith
    calc
      minAvgDiffRepSeq m = minAvgDiffRep m := minAvgDiffRepSeq_of_neZero m
      _ ≤ (#B : ℝ) ^ 2 / (m : ℝ) := minAvgDiffRep_le_card_sq_div_of_mem hB_mem
      _ ≤ 4 * ((p : ℝ) + 1) ^ 2 / (m : ℝ) :=
          div_le_div_of_nonneg_right hB_sq hm_pos_real.le
      _ ≤ 4 * ((p : ℝ) + 1) ^ 2 / ((2 - ε) * ((p ^ 2 + p + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hlo.le
      _ ≤ 4 / (2 - 2 * ε) := div_add_one_sq_le hε hε1 hp_ge
      _ ≤ b := hbound_b
  have hlimsup_le : Filter.limsup minAvgDiffRepSeq Filter.atTop ≤ b :=
    Filter.limsup_le_of_le isCoboundedUnder_le_minAvgDiffRepSeq hle_b
  linarith

/-- Exact value of the lower limit of the minimal mean difference representation count:
`Filter.liminf Papers.arxiv_2407_02344.minAvgDiffRepSeq Filter.atTop = 1`. -/
theorem liminf_minAvgDiffRepSeq_eq_one :
    Filter.liminf minAvgDiffRepSeq Filter.atTop = 1 := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    obtain ⟨b, hb1, hb_lt⟩ := exists_between hgt
    have hfreq : ∃ᶠ m : ℕ in Filter.atTop, minAvgDiffRepSeq m ≤ b := by
      rw [Filter.frequently_atTop]
      intro N
      have hb1_pos : 0 < b - 1 := sub_pos.mpr hb1
      obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max N ⌈1 / (b - 1)⌉₊)
      let m : ℕ := p ^ 2 + p + 1
      have hm_ge_p : p ≤ m := by dsimp [m]; nlinarith
      have hm_ge_N : N ≤ m := (le_max_left _ _).trans (hp_ge.trans hm_ge_p)
      have hnz_m : NeZero m := ⟨by positivity⟩
      obtain ⟨A, hA⟩ := exists_finset_addDiffCount_eq_one_of_prime hp
      have hA_mem := mem_subBasisFinsets_of_forall_ne_zero_addDiffCount_eq_one hp hA
      have hA_card : #A = p + 1 := card_eq_succ_of_forall_ne_zero_addDiffCount_eq_one hp hA
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      have hp_ge_inv : 1 / (b - 1) ≤ (p : ℝ) := by
        have h1 : ⌈1 / (b - 1)⌉₊ ≤ p := (le_max_right _ _).trans hp_ge
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hinv_le : 1 / (p : ℝ) ≤ b - 1 := by
        rw [div_le_iff₀ hp_pos]
        have h2 : 1 ≤ (p : ℝ) * (b - 1) := by
          have := (div_le_iff₀ hb1_pos).mp hp_ge_inv
          linarith
        linarith
      have hfrac_le : ((p : ℝ) + 1) ^ 2 / (m : ℝ) ≤ 1 + 1 / (p : ℝ) := by
        have hm_real : (m : ℝ) = (p : ℝ) ^ 2 + (p : ℝ) + 1 := by
          dsimp [m]
          push_cast
          ring
        rw [div_le_iff₀ hm_pos]
        have hdiff : (1 + 1 / (p : ℝ)) * (m : ℝ) - ((p : ℝ) + 1) ^ 2 = 1 + 1 / (p : ℝ) := by
          rw [hm_real]
          field_simp [hp_pos.ne']
          ring
        linarith [div_nonneg zero_le_one hp_pos.le]
      refine ⟨m, hm_ge_N, ?_⟩
      calc
        minAvgDiffRepSeq m = minAvgDiffRep m := minAvgDiffRepSeq_of_neZero m
        _ ≤ (#A : ℝ) ^ 2 / (m : ℝ) := minAvgDiffRep_le_card_sq_div_of_mem hA_mem
        _ = ((p : ℝ) + 1) ^ 2 / (m : ℝ) := by rw [hA_card]; push_cast; rfl
        _ ≤ 1 + 1 / (p : ℝ) := hfrac_le
        _ ≤ b := by linarith
    have hliminf_le : Filter.liminf minAvgDiffRepSeq Filter.atTop ≤ b :=
      Filter.liminf_le_of_frequently_le hfreq isBoundedUnder_ge_minAvgDiffRepSeq
    linarith
  · exact Filter.le_liminf_of_le isCoboundedUnder_ge_minAvgDiffRepSeq
      (Filter.eventually_atTop.mpr ⟨1, fun _ hm ↦ one_le_minAvgDiffRepSeq hm⟩)

end Papers.arxiv_2407_02344
