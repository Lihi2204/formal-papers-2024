module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen You, "On Completely multiplicative
   $\pm1$ sequences that omit many consecutive $+1$ values", arXiv:2404.04981,
   https://arxiv.org/abs/2404.04981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2404_04981.Examples
public import «Papers».arxiv_2404_04981.UpperBound21

import Mathlib.Data.Nat.Log

/-!
# Base-3 Lower Bound and Asymptotic Formula for $\delta(k)$ (Theorem 1.2)

Formalizes Section 2.2 and Theorem 1.2 of Yichen You,
*On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values*
(`arXiv:2404.04981v1`, lines 171–173 and 323–364):

* **Section 2.2 (`half_sub_log_le_maxModifiedPrimes`)**: Lower bound at modulus $q = 3$,
  $\delta(k) \ge \delta_3(k) \ge \frac{1}{2}k - \frac{1}{2}(\lfloor \log_3 k \rfloor + 2)$,
  obtained by decomposing consecutive intervals into residue classes modulo $3$ and pulling back
  multiples of $3$ via $\tilde{\chi}_3(3y) = \tilde{\chi}_3(y)$.
* **Theorem 1.2 (`theorem_1_2`)**: Combined two-sided bound
  $|\delta(k) - \frac{1}{2}k| \le \frac{1}{2}(\lfloor \log_3 k \rfloor + 2)$, i.e.,
  $\delta(k) = \frac{1}{2}k + O(\log k)$.

## Main declarations

* `Papers.«arxiv-2404.04981».half_sub_log_le_maxModifiedPrimes`
* `Papers.«arxiv-2404.04981».theorem_1_2`

## Source correspondence

* `main.tex` (Section 1, lines 171–173; Section 2.2, lines 323–364):
  * Section 2.2 (lines 323–359): `half_sub_log_le_maxModifiedPrimes`.
  * Theorem 1.2 (`\label{thm1.2}`, lines 171–173 and 359): `theorem_1_2`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2404_04981

/-! ### Section 2.2: Base-3 lower bound and Theorem 1.2 -/

section BaseThreeLowerBoundAndTheorem12

private lemma schurFun_two_three_mul {y : ℕ} (_hy : 1 ≤ y) :
    schurFun 2 (3 * y) = schurFun 2 y := by
  have hcm := (isPmOneCompletelyMultiplicative_schurFun 2).1
  rw [hcm.map_mul, schurFun_def, modifiedCharacter_prime_of_dvd _ _ (by decide) (dvd_refl 3)]
  norm_num

private lemma schurFun_two_of_mod_three_eq_two {m : ℕ} (hm : 1 ≤ m) (hm2 : m % 3 = 2) :
    schurFun 2 m = -1 := by
  have hcop : m.Coprime 3 := Nat.coprime_of_dvd fun p hp hpm hp3 ↦ by
    have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3
    subst hp_eq; omega
  rw [schurFun_def, modifiedCharacter_eq_of_coprime _ _ (Nat.ne_of_gt hm) hcop]
  have hcast : (m : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod m 3, hm2]; rfl
  rw [hcast]
  dsimp [legendreChar3]
  simp [show (2 : ZMod 3).val = 2 from rfl]

private lemma pow_three_le_two_mul_card_add_one :
    ∀ m n : ℕ,
      3 ^ (m + 1) ≤
        2 * ((Finset.Icc 1 (3 ^ (m + 1))).filter (fun j ↦ schurFun 2 (n + j) = -1)).card + 1
  | 0, n => by
    have h3 : (n + 1) % 3 = 2 ∨ (n + 2) % 3 = 2 ∨ (n + 3) % 3 = 2 := by omega
    have hpos : 1 ≤ ((Finset.Icc 1 (3 ^ 1)).filter (fun j ↦ schurFun 2 (n + j) = -1)).card := by
      rcases h3 with hm | hm | hm
      · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr
          ⟨by decide, schurFun_two_of_mod_three_eq_two (by omega) hm⟩⟩
      · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr
          ⟨by decide, schurFun_two_of_mod_three_eq_two (by omega) hm⟩⟩
      · exact Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr
          ⟨by decide, schurFun_two_of_mod_three_eq_two (by omega) hm⟩⟩
    norm_num at hpos ⊢
    omega
  | m + 1, n => by
    let Q : ℕ := 3 ^ (m + 1)
    have hpow_eq : 3 ^ (m + 1 + 1) = 3 * Q := by dsimp only [Q]; ring
    let J := (Finset.Icc 1 (3 * Q)).filter (fun j ↦ schurFun 2 (n + j) = -1)
    let J2 := J.filter (fun j ↦ (n + j) % 3 = 2)
    let J0 := J.filter (fun j ↦ (n + j) % 3 = 0)
    have hdisj : Disjoint J2 J0 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : J2 ∪ J0 ⊆ J :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hJ2 : Q ≤ J2.card := by
      have hinj : ∀ t ∈ Finset.range Q,
          ∃ j ∈ J2, j ∈ Finset.Icc (3 * t + 1) (3 * t + 3) := by
        intro t ht
        have ht_lt : t < Q := Finset.mem_range.mp ht
        have h3 : (n + (3 * t + 1)) % 3 = 2 ∨ (n + (3 * t + 2)) % 3 = 2 ∨
            (n + (3 * t + 3)) % 3 = 2 := by omega
        rcases h3 with hm | hm | hm
        · exact ⟨3 * t + 1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              schurFun_two_of_mod_three_eq_two (by omega) hm⟩, hm⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        · exact ⟨3 * t + 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              schurFun_two_of_mod_three_eq_two (by omega) hm⟩, hm⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        · exact ⟨3 * t + 3, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              schurFun_two_of_mod_three_eq_two (by omega) hm⟩, hm⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      choose g hgJ hgIcc using hinj
      calc
        Q = (Finset.range Q).card := (Finset.card_range Q).symm
        _ ≤ J2.card := Finset.card_le_card_of_injOn
            (fun t ↦ if ht : t ∈ Finset.range Q then g t ht else 0)
            (fun t ht ↦ by
              have ht' : t ∈ Finset.range Q := ht
              simp only [ht', ↓reduceDIte]; exact hgJ t ht')
            (fun t₁ ht₁ t₂ ht₂ heq ↦ by
              dsimp only at heq
              have ht₁' : t₁ ∈ Finset.range Q := ht₁
              have ht₂' : t₂ ∈ Finset.range Q := ht₂
              simp only [ht₁', ht₂', ↓reduceDIte] at heq
              have := Finset.mem_Icc.mp (hgIcc t₁ ht₁'); have := Finset.mem_Icc.mp (hgIcc t₂ ht₂')
              omega)
    let s : ℕ := if (n + 1) % 3 = 0 then 1 else if (n + 2) % 3 = 0 then 2 else 3
    have hs_range : 1 ≤ s ∧ s ≤ 3 := by dsimp only [s]; split_ifs <;> omega
    have hs_mod : (n + s) % 3 = 0 := by dsimp only [s]; split_ifs <;> omega
    have h3_dvd : 3 ∣ (n + s) := Nat.dvd_of_mod_eq_zero hs_mod
    let n' : ℕ := (n + s) / 3 - 1
    have hn'_eq : 3 * (n' + 1) = n + s := by
      have hpos : 1 ≤ (n + s) / 3 := Nat.div_pos (Nat.le_of_dvd (by omega) h3_dvd) (by decide)
      have hmul := Nat.mul_div_cancel' h3_dvd
      omega
    have hJ0 : ((Finset.Icc 1 Q).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card ≤ J0.card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ s + 3 * (j - 1)) ?_ ?_
      · intro j hj
        dsimp only [J0, J]
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        have hnm : n + (s + 3 * (j - 1)) = 3 * (n' + j) := by omega
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [hnm, schurFun_two_three_mul (by omega)]; exact hj.2
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
        omega
    have hcard : Q + ((Finset.Icc 1 Q).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card ≤
        J.card := by
      calc
        Q + ((Finset.Icc 1 Q).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card
            ≤ J2.card + J0.card := add_le_add hJ2 hJ0
        _ = (J2 ∪ J0).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ J.card := Finset.card_le_card hunion
    have hih := pow_three_le_two_mul_card_add_one m n'
    rw [hpow_eq]
    change 3 * Q ≤ 2 * J.card + 1
    dsimp only [Q] at hcard
    omega

private lemma card_neg_one_schurFun_two_lower :
    ∀ L : ℕ, 1 ≤ L → ∀ n : ℕ,
      L ≤ 2 * ((Finset.Icc 1 L).filter (fun m ↦ schurFun 2 (n + m) = -1)).card +
        (Nat.log 3 L + 2) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL n
    rcases lt_or_ge L 3 with hlt3 | hge3
    · interval_cases L <;> omega
    · let Q : ℕ := L / 3
      let r : ℕ := L % 3
      have hQ_pos : 1 ≤ Q := by omega
      have hL_eq : L = 3 * Q + r := (Nat.div_add_mod L 3).symm
      have hr_lt : r < 3 := Nat.mod_lt L (by decide)
      have hlog_eq : Nat.log 3 L = Nat.log 3 Q + 1 :=
        Nat.log_of_one_lt_of_le (by decide : 1 < 3) hge3
      let J_main := (Finset.Icc 1 (3 * Q)).filter (fun m ↦ schurFun 2 (n + m) = -1)
      let J_mod2 := J_main.filter (fun m ↦ (n + m) % 3 = 2)
      let J_mod0 := J_main.filter (fun m ↦ (n + m) % 3 = 0)
      have hdisj_20 : Disjoint J_mod2 J_mod0 := by
        rw [Finset.disjoint_left]
        intro m h1 h2
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        omega
      have hunion_sub : J_mod2 ∪ J_mod0 ⊆ J_main :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hmod2_card : Q ≤ J_mod2.card := by
        have hinj : ∀ t ∈ Finset.range Q,
            ∃ m ∈ J_mod2, m ∈ Finset.Icc (3 * t + 1) (3 * t + 3) := by
          intro t ht
          have ht_lt : t < Q := Finset.mem_range.mp ht
          have h3 : (n + (3 * t + 1)) % 3 = 2 ∨ (n + (3 * t + 2)) % 3 = 2 ∨
              (n + (3 * t + 3)) % 3 = 2 := by omega
          rcases h3 with hm | hm | hm
          · refine ⟨3 * t + 1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                schurFun_two_of_mod_three_eq_two (by omega) hm⟩, hm⟩,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          · refine ⟨3 * t + 2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                schurFun_two_of_mod_three_eq_two (by omega) hm⟩, hm⟩,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          · refine ⟨3 * t + 3, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                schurFun_two_of_mod_three_eq_two (by omega) hm⟩, hm⟩,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        choose g hgJ hgIcc using hinj
        have hg_inj : Set.InjOn (fun t : ℕ ↦ if ht : t ∈ Finset.range Q then g t ht else 0)
            (Finset.range Q : Set ℕ) := by
          intro t₁ ht₁ t₂ ht₂ heq
          dsimp only at heq
          have ht₁' : t₁ ∈ Finset.range Q := ht₁
          have ht₂' : t₂ ∈ Finset.range Q := ht₂
          simp only [ht₁', ht₂', ↓reduceDIte] at heq
          have h1 := Finset.mem_Icc.mp (hgIcc t₁ ht₁')
          have h2 := Finset.mem_Icc.mp (hgIcc t₂ ht₂')
          omega
        calc
          Q = (Finset.range Q).card := (Finset.card_range Q).symm
          _ ≤ J_mod2.card := Finset.card_le_card_of_injOn
              (fun t : ℕ ↦ if ht : t ∈ Finset.range Q then g t ht else 0)
              (fun t ht ↦ by
                dsimp only
                have ht' : t ∈ Finset.range Q := ht
                simp only [ht', ↓reduceDIte]
                exact hgJ t ht')
              hg_inj
      let s : ℕ := if (n + 1) % 3 = 0 then 1 else if (n + 2) % 3 = 0 then 2 else 3
      have hs_range : 1 ≤ s ∧ s ≤ 3 := by dsimp only [s]; split_ifs <;> omega
      have hs_mod : (n + s) % 3 = 0 := by dsimp only [s]; split_ifs <;> omega
      have hmult3_bij : ∀ (Q' K : ℕ), 1 ≤ Q' → s + 3 * (Q' - 1) ≤ K →
          ∃ n' : ℕ,
            ((Finset.Icc 1 Q').filter (fun j ↦ schurFun 2 (n' + j) = -1)).card ≤
              ((Finset.Icc 1 K).filter
                (fun m ↦ schurFun 2 (n + m) = -1 ∧ (n + m) % 3 = 0)).card := by
        intro Q' K hQ' hK_lo
        have h3_dvd_ns : 3 ∣ (n + s) := Nat.dvd_of_mod_eq_zero hs_mod
        let n' : ℕ := (n + s) / 3 - 1
        have hn'_eq : 3 * (n' + 1) = n + s := by
          have hpos : 1 ≤ (n + s) / 3 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) h3_dvd_ns) (by decide)
          have hmul := Nat.mul_div_cancel' h3_dvd_ns
          omega
        refine ⟨n', ?_⟩
        refine Finset.card_le_card_of_injOn (fun j : ℕ ↦ s + 3 * (j - 1)) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          have hm_le : s + 3 * (j - 1) ≤ K := by omega
          have hnm_eq : n + (s + 3 * (j - 1)) = 3 * (n' + j) := by omega
          refine ⟨⟨by omega, hm_le⟩, ?_, by omega⟩
          rw [hnm_eq, schurFun_two_three_mul (by omega)]
          exact hj.2
        · intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
          omega
      by_cases hr2_special : r = 2 ∧ (n + (3 * Q + 1)) % 3 = 0
      · obtain ⟨hr2, hmod0⟩ := hr2_special
        have hL_eq2 : L = 3 * Q + 2 := by dsimp only [r] at hr2; omega
        have hs1 : s = 1 := by dsimp only [s]; split_ifs <;> omega
        obtain ⟨n', hn'_le⟩ := hmult3_bij (Q + 1) L (by omega) (by omega)
        let J_all := (Finset.Icc 1 L).filter (fun m ↦ schurFun 2 (n + m) = -1)
        let J_all2 := J_all.filter (fun m ↦ (n + m) % 3 = 2)
        let J_all0 := J_all.filter (fun m ↦ (n + m) % 3 = 0)
        have hdisj_a : Disjoint J_all2 J_all0 := by
          rw [Finset.disjoint_left]
          intro m h1 h2
          have hm1 := (Finset.mem_filter.mp h1).2
          have hm2 := (Finset.mem_filter.mp h2).2
          omega
        have hunion_a : J_all2 ∪ J_all0 ⊆ J_all :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hJ_mod2_sub : J_mod2 ⊆ J_all2 := by
          intro m hm
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨⟨⟨hm.1.1.1, by omega⟩, hm.1.2⟩, hm.2⟩
        have hJ_all0_eq : J_all0 =
            (Finset.Icc 1 L).filter (fun m ↦ schurFun 2 (n + m) = -1 ∧ (n + m) % 3 = 0) := by
          ext m; simp only [J_all0, J_all, Finset.mem_filter]; tauto
        have hcard_all :
            Q + ((Finset.Icc 1 (Q + 1)).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card ≤
              J_all.card := by
          calc
            Q + ((Finset.Icc 1 (Q + 1)).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card
                ≤ J_all2.card + J_all0.card :=
                  add_le_add (hmod2_card.trans (Finset.card_le_card hJ_mod2_sub))
                    (hJ_all0_eq ▸ hn'_le)
            _ = (J_all2 ∪ J_all0).card := (Finset.card_union_of_disjoint hdisj_a).symm
            _ ≤ J_all.card := Finset.card_le_card hunion_a
        change L ≤ 2 * J_all.card + (Nat.log 3 L + 2)
        rw [hlog_eq]
        rcases le_or_gt (Nat.log 3 (Q + 1)) (Nat.log 3 Q) with hlog_le | hlog_lt
        · have hih_Q1 : Q + 1 ≤
              2 * ((Finset.Icc 1 (Q + 1)).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card +
                (Nat.log 3 (Q + 1) + 2) := ih (Q + 1) (by omega) (by omega) n'
          linarith
        · have hpow_le : 3 ^ (Nat.log 3 Q + 1) ≤ Q + 1 :=
            (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega)).mp (by omega)
          have hpow_gt : Q < 3 ^ (Nat.log 3 Q + 1) :=
            Nat.lt_pow_succ_log_self (by decide : 1 < 3) Q
          have hpow_eq : Q + 1 = 3 ^ (Nat.log 3 Q + 1) := by omega
          have hpow_bound := pow_three_le_two_mul_card_add_one (Nat.log 3 Q) n'
          rw [← hpow_eq] at hpow_bound
          linarith
      · obtain ⟨n', hn'_le⟩ := hmult3_bij Q (3 * Q) hQ_pos (by omega)
        have hJ_mod0_eq : J_mod0 =
            (Finset.Icc 1 (3 * Q)).filter
              (fun m ↦ schurFun 2 (n + m) = -1 ∧ (n + m) % 3 = 0) := by
          ext m; simp only [J_mod0, J_main, Finset.mem_filter]; tauto
        have hcard_main : Q + ((Finset.Icc 1 Q).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card ≤
            J_main.card := by
          calc
            Q + ((Finset.Icc 1 Q).filter (fun j ↦ schurFun 2 (n' + j) = -1)).card
                ≤ J_mod2.card + J_mod0.card :=
                  add_le_add hmod2_card (hJ_mod0_eq ▸ hn'_le)
            _ = (J_mod2 ∪ J_mod0).card := (Finset.card_union_of_disjoint hdisj_20).symm
            _ ≤ J_main.card := Finset.card_le_card hunion_sub
        let J_all := (Finset.Icc 1 L).filter (fun m ↦ schurFun 2 (n + m) = -1)
        have hih_Q := ih Q (by omega) hQ_pos n'
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hr_lt) with hr_lt2 | hr_eq2
        · have hJ_sub : J_main ⊆ J_all := by
            intro m hm
            rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
            exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
          have hle_all : J_main.card ≤ J_all.card := Finset.card_le_card hJ_sub
          change L ≤ 2 * J_all.card + (Nat.log 3 L + 2)
          omega
        · have hex_rem : ∃ m ∈ Finset.Icc (3 * Q + 1) L, schurFun 2 (n + m) = -1 := by
            have hrem2 : (n + (3 * Q + 1)) % 3 = 2 ∨ (n + (3 * Q + 2)) % 3 = 2 := by
              have hnot0 : (n + (3 * Q + 1)) % 3 ≠ 0 := fun h0 ↦ hr2_special ⟨hr_eq2, h0⟩
              omega
            rcases hrem2 with hm | hm
            · exact ⟨3 * Q + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                schurFun_two_of_mod_three_eq_two (by omega) hm⟩
            · exact ⟨3 * Q + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                schurFun_two_of_mod_three_eq_two (by omega) hm⟩
          obtain ⟨m₀, hm₀_mem, hm₀_val⟩ := hex_rem
          have hm₀_in_all : m₀ ∈ J_all :=
            Finset.mem_filter.mpr ⟨Finset.Icc_subset_Icc_left (by omega) hm₀_mem, hm₀_val⟩
          have hm₀_notin_main : m₀ ∉ J_main := by
            intro hmem
            have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
            have h2 := (Finset.mem_Icc.mp hm₀_mem).1
            omega
          have hsub_ins : insert m₀ J_main ⊆ J_all :=
            Finset.insert_subset hm₀_in_all fun m hm ↦ by
              rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
              exact ⟨⟨hm.1.1, by omega⟩, hm.2⟩
          have hle_all : J_main.card + 1 ≤ J_all.card := by
            rw [← Finset.card_insert_of_notMem hm₀_notin_main]
            exact Finset.card_le_card hsub_ins
          change L ≤ 2 * J_all.card + (Nat.log 3 L + 2)
          omega

/-- **Section 2.2 (`main.tex` line 357)**: Base-3 lower bound
$\frac{1}{2} k - \frac{1}{2}(\lfloor \log_3 k \rfloor + 2) \le
\delta_3(\tilde{\chi}_3, k) \le \delta(k)$ for all $k \ge 1$. -/
theorem half_sub_log_le_maxModifiedPrimes {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) - ((Nat.log 3 k : ℝ) + 2)) / 2 ≤ (maxModifiedPrimes k : ℝ) := by
  have hschur_eq : schurFun 2 = modifiedCharacter legendreChar3 (fun _ ↦ 1) := by
    simp [schurFun_def]
  have hδ3_lower : ((k : ℝ) - ((Nat.log 3 k : ℝ) + 2)) / 2 ≤
      (minModifiedPrimes legendreChar3 (fun _ ↦ 1) k : ℝ) := by
    have heq := minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum (q := 3) hk
      isQuadratic_legendreChar3 (fun _ _ _ ↦ Or.inl rfl)
    have hS_upper : maxIntervalCharacterSum legendreChar3 (fun _ ↦ 1) k ≤
        (Nat.log 3 k : ℝ) + 2 := by
      rw [maxIntervalCharacterSum_def]
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      let r_n := ((Finset.Icc 1 k).filter (fun m ↦ schurFun 2 (n + m) = -1)).card
      have hf := isPmOneCompletelyMultiplicative_schurFun 2
      have hsum_re : (∑ m ∈ Finset.Icc 1 k,
            (modifiedCharacter legendreChar3 (fun _ ↦ 1) (n + m)).re) =
          (k : ℝ) - 2 * (r_n : ℝ) := by
        have hterm : ∀ m ∈ Finset.Icc 1 k,
            (modifiedCharacter legendreChar3 (fun _ ↦ 1) (n + m)).re =
              1 - 2 * (if schurFun 2 (n + m) = -1 then (1 : ℝ) else 0) := by
          intro m hm
          have hm1 : 1 ≤ n + m := by have := (Finset.mem_Icc.mp hm).1; omega
          rw [← hschur_eq]
          rcases hf.2 (n + m) hm1 with h1 | hneg1
          · rw [h1, ite_eq_right (by norm_num)]; norm_num
          · rw [hneg1, ite_eq_left rfl]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [r_n, Finset.sum_boole]
      have hnat := card_neg_one_schurFun_two_lower k hk n
      have hreal : (k : ℝ) ≤ 2 * (r_n : ℝ) + ((Nat.log 3 k : ℝ) + 2) := by
        dsimp only [r_n]
        exact_mod_cast hnat
      linarith
    linarith
  have hle_max : minModifiedPrimes legendreChar3 (fun _ ↦ 1) k ≤ maxModifiedPrimes k := by
    rw [maxModifiedPrimes_def]
    refine le_csSup ?_ ⟨3, ⟨by decide⟩, legendreChar3, fun _ ↦ 1,
      isQuadratic_legendreChar3, fun _ _ _ ↦ Or.inl rfl, rfl⟩
    refine ⟨k, ?_⟩
    rintro r ⟨q, hq, χ, η, hχ, hη, rfl⟩
    exact minModifiedPrimes_le_k hk hχ hη
  have hle_max_real : (minModifiedPrimes legendreChar3 (fun _ ↦ 1) k : ℝ) ≤
      (maxModifiedPrimes k : ℝ) := Nat.cast_le.mpr hle_max
  linarith

/-- **Theorem 1.2 (`main.tex` line 172)**: For every positive integer $k \ge 1$,
$|\delta(k) - \frac{1}{2}k| \le \frac{1}{2}(\lfloor \log_3 k \rfloor + 2)$, i.e.,
$\delta(k) = \frac{1}{2}k + O(\log k)$. -/
theorem theorem_1_2 {k : ℕ} (hk : 1 ≤ k) :
    |(maxModifiedPrimes k : ℝ) - (k : ℝ) / 2| ≤ ((Nat.log 3 k : ℝ) + 2) / 2 := by
  have hup_nat := maxModifiedPrimes_le_half hk
  have hup : (maxModifiedPrimes k : ℝ) ≤ (k : ℝ) / 2 := by
    have h2 : 2 * (maxModifiedPrimes k : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by omega : 2 * maxModifiedPrimes k ≤ k)
    linarith
  have hlow := half_sub_log_le_maxModifiedPrimes hk
  rw [abs_le]
  constructor <;> linarith

end BaseThreeLowerBoundAndTheorem12

end Papers.arxiv_2404_04981
