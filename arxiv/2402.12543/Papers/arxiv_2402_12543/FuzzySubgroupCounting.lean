module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Hyčko, "An algorithm for counting
   number of all (normal) fuzzy subgroups in $U_{6n}$", arXiv:2402.12543v1,
   https://arxiv.org/abs/2402.12543v1. Original paper copyright (c) 2024 Marek Hyčko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.ChainDP
public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.ChainEquivalence
public import Papers.arxiv_2402_12543.NormalSubgroups

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Algorithms and Counting of (Normal) Fuzzy Subgroups in $U_{6n}$

This module formalizes Section 2 and the Algorithms section of Marek Hyčko's paper, constructing
computable poset representations for $SG^*(U_{6n})$ and $SG_n^*(U_{6n})$, connecting them via
order-preserving bijections to the dynamic programming engine `TopChain.chainDPLoop`, and proving
correctness of Algorithms 1 and 2 for $N_F(U_{6n})$ and $N_{NF}(U_{6n})$:

- **Computable poset and finite-set structure on `SubgroupTag n` and `NormalSubgroupTag n`**:
  decidable equality, partial order via `PartialOrder.lift` along `toSubgroup`, top element
  `semidirectAB 1`, decidable inclusion `leTag n : SubgroupTag n → SubgroupTag n → Bool` proven
  equivalent to subgroup inclusion (`leTag_iff`), computable finite enumerations `allSubgroupTags`,
  `nontrivialSubgroupTags`, `allNormalSubgroupTags`, `nontrivialNormalSubgroupTags`, and
  order-preserving bijections onto `Subgroup.nontrivialSubgroups (U6n n)` and
  `Subgroup.nontrivialNormalSubgroups (U6n n)`.
- **Dynamic programming recurrences and chain counts** (`chainDP_U6n_one`, `chainDP_U6n_succ`,
  `normalChainDP_U6n_one`, `normalChainDP_U6n_succ`, `properChainCount_U6n_eq`,
  `properNormalChainCount_U6n_eq`): formalizes $L(i, G_j)$, $L_n(i, G_j)$, $L^{U_{6n}}_k$, and
  ${}^nL^{U_{6n}}_k$ over $SG^*(U_{6n})$ and $SG_n^*(U_{6n})$.
- **Halting Algorithms 1 and 2**:
  `algorithm1ChainList`, `algorithm1FuzzyCount`, `algorithm2NormalChainList`,
  `algorithm2NormalFuzzyCount`, together with exact correctness theorems `algorithm1_correct`,
  `algorithm2_correct`, Murali–Makamba $2N - 1$ support-equivalence formulas
  `algorithm1_support_correct`, `algorithm2_support_correct`, and kernel-verified evaluations on
  $U_6$ ($n = 1$) and $U_{12}$ ($n = 2$).

## Main declarations

- `Papers.arxiv_2402_12543.U6n.leTag`, `Papers.arxiv_2402_12543.U6n.leTag_iff`,
  `Papers.arxiv_2402_12543.U6n.nontrivialSubgroupTags`,
  `Papers.arxiv_2402_12543.U6n.nontrivialNormalSubgroupTags`,
  `Papers.arxiv_2402_12543.U6n.nontrivialSubgroupTagsEquiv`,
  `Papers.arxiv_2402_12543.U6n.nontrivialNormalSubgroupTagsEquiv`.
- `Papers.arxiv_2402_12543.U6n.algorithm1ChainList`,
  `Papers.arxiv_2402_12543.U6n.algorithm1FuzzyCount`,
  `Papers.arxiv_2402_12543.U6n.algorithm1_correct`,
  `Papers.arxiv_2402_12543.U6n.algorithm1_support_correct`.
- `Papers.arxiv_2402_12543.U6n.algorithm2NormalChainList`,
  `Papers.arxiv_2402_12543.U6n.algorithm2NormalFuzzyCount`,
  `Papers.arxiv_2402_12543.U6n.algorithm2_correct`,
  `Papers.arxiv_2402_12543.U6n.algorithm2_support_correct`.
- `Papers.arxiv_2402_12543.U6n.u6_counting_values`,
  `Papers.arxiv_2402_12543.U6n.u12_counting_values`.

## Source correspondence

Formalizes Section 2 and the Algorithms section of Marek Hyčko, *"An algorithm for counting number
of all (normal) fuzzy subgroups in $U_{6n}$"*, `arXiv:2402.12543v1`
(`main.tex`, lines 240–361):
- DP recurrences $L(i, G_j)$, $L_n(i, G_j)$, $L^G_k$, ${}^nL^G_k$, $N_F(G)$, $N_{NF}(G)$
  (`main.tex:240–260`): `chainDP_U6n_one`, `chainDP_U6n_succ`, `normalChainDP_U6n_one`,
  `normalChainDP_U6n_succ`, `properChainCount_U6n_eq`, `properNormalChainCount_U6n_eq`,
  `natCard_fuzzySubgroups_eq`, `natCard_normalFuzzySubgroups_eq`.
- Algorithm 1 (`\label{alg:numchains}`, `main.tex:277–318`): `algorithm1ChainList`,
  `algorithm1FuzzyCount`, `algorithm1_correct`, `algorithm1_support_correct`.
- Algorithm 2 (`\label{alg:normnumchains}`, `main.tex:320–361`): `algorithm2NormalChainList`,
  `algorithm2NormalFuzzyCount`, `algorithm2_correct`, `algorithm2_support_correct`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2402_12543

open PaperLib

namespace U6n

/-! ### 1. Computable Poset and Decidable Inclusion on Subgroup Tags -/

private lemma lt_two_mul_of_valid {n t : ℕ} [NeZero n] (ht2 : t ≤ 2 * n)
    (hv : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) : t < 2 * n := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  by_contra hge
  have hteq : t = 2 * n := le_antisymm ht2 (not_lt.mp hge)
  rcases hv with htodd | ⟨_, hdvd3⟩
  · exact (Nat.not_even_iff_odd.mpr htodd)
      (hteq ▸ even_iff_two_dvd.mpr (dvd_mul_right 2 n))
  · rw [hteq, Nat.div_self h2n] at hdvd3
    omega

/-- Computable boolean equality on `SubgroupTag n`. -/
def SubgroupTag.beq {n : ℕ} : SubgroupTag n → SubgroupTag n → Bool
  | .cyclicA t₁ _ _ _, .cyclicA t₂ _ _ _ => t₁ == t₂
  | .semidirectAB t₁ _ _ _, .semidirectAB t₂ _ _ _ => t₁ == t₂
  | .cyclicAB1 t₁ _ _ _ _, .cyclicAB1 t₂ _ _ _ _ => t₁ == t₂
  | .cyclicAB2 t₁ _ _ _ _, .cyclicAB2 t₂ _ _ _ _ => t₁ == t₂
  | _, _ => false

lemma SubgroupTag.beq_iff_eq {n : ℕ} (s₁ s₂ : SubgroupTag n) :
    SubgroupTag.beq s₁ s₂ = true ↔ s₁ = s₂ := by
  rcases s₁ with ⟨t₁, ht₁1, ht₁2, hd₁⟩ | ⟨t₁, ht₁1, ht₁2, hd₁⟩ |
      ⟨t₁, ht₁1, ht₁2, hd₁, hv₁⟩ | ⟨t₁, ht₁1, ht₁2, hd₁, hv₁⟩ <;>
    rcases s₂ with ⟨t₂, ht₂1, ht₂2, hd₂⟩ | ⟨t₂, ht₂1, ht₂2, hd₂⟩ |
      ⟨t₂, ht₂1, ht₂2, hd₂, hv₂⟩ | ⟨t₂, ht₂1, ht₂2, hd₂, hv₂⟩ <;>
    simp [SubgroupTag.beq]

instance {n : ℕ} : DecidableEq (SubgroupTag n) :=
  fun s₁ s₂ ↦ decidable_of_iff (SubgroupTag.beq s₁ s₂ = true) (SubgroupTag.beq_iff_eq s₁ s₂)

/-- Computable boolean equality on `NormalSubgroupTag n`. -/
def NormalSubgroupTag.beq {n : ℕ} : NormalSubgroupTag n → NormalSubgroupTag n → Bool
  | .cyclicA t₁ _ _ _ _, .cyclicA t₂ _ _ _ _ => t₁ == t₂
  | .semidirectAB t₁ _ _ _, .semidirectAB t₂ _ _ _ => t₁ == t₂
  | _, _ => false

lemma NormalSubgroupTag.beq_iff_eq {n : ℕ} (s₁ s₂ : NormalSubgroupTag n) :
    NormalSubgroupTag.beq s₁ s₂ = true ↔ s₁ = s₂ := by
  rcases s₁ with ⟨t₁, ht₁1, ht₁2, hd₁, he₁⟩ | ⟨t₁, ht₁1, ht₁2, hd₁⟩ <;>
    rcases s₂ with ⟨t₂, ht₂1, ht₂2, hd₂, he₂⟩ | ⟨t₂, ht₂1, ht₂2, hd₂⟩ <;>
    simp [NormalSubgroupTag.beq]

instance {n : ℕ} : DecidableEq (NormalSubgroupTag n) :=
  fun s₁ s₂ ↦
    decidable_of_iff (NormalSubgroupTag.beq s₁ s₂ = true) (NormalSubgroupTag.beq_iff_eq s₁ s₂)

instance (n : ℕ) [NeZero n] : PartialOrder (SubgroupTag n) :=
  PartialOrder.lift SubgroupTag.toSubgroup (SubgroupTag.toSubgroup_injective n)

@[simp] lemma SubgroupTag.le_iff_toSubgroup_le {n : ℕ} [NeZero n] (s₁ s₂ : SubgroupTag n) :
    s₁ ≤ s₂ ↔ s₁.toSubgroup ≤ s₂.toSubgroup :=
  Iff.rfl

@[simp] lemma SubgroupTag.lt_iff_toSubgroup_lt {n : ℕ} [NeZero n] (s₁ s₂ : SubgroupTag n) :
    s₁ < s₂ ↔ s₁.toSubgroup < s₂.toSubgroup :=
  Iff.rfl

instance (n : ℕ) [NeZero n] : OrderTop (SubgroupTag n) where
  top :=
    have h2n : 1 ≤ 2 * n := by have := NeZero.one_le (n := n); omega
    .semidirectAB 1 le_rfl h2n (one_dvd (2 * n))
  le_top s := by
    rw [SubgroupTag.le_iff_toSubgroup_le]
    change s.toSubgroup ≤ subgroupAB n 1
    rw [subgroupAB_one n]
    exact le_top

@[simp] lemma SubgroupTag.toSubgroup_top (n : ℕ) [NeZero n] :
    (⊤ : SubgroupTag n).toSubgroup = (⊤ : Subgroup (U6n n)) :=
  subgroupAB_one n

instance (n : ℕ) [NeZero n] : PartialOrder (NormalSubgroupTag n) :=
  PartialOrder.lift NormalSubgroupTag.toSubgroup (NormalSubgroupTag.toSubgroup_injective n)

@[simp] lemma NormalSubgroupTag.le_iff_toSubgroup_le {n : ℕ} [NeZero n]
    (s₁ s₂ : NormalSubgroupTag n) :
    s₁ ≤ s₂ ↔ s₁.toSubgroup ≤ s₂.toSubgroup :=
  Iff.rfl

@[simp] lemma NormalSubgroupTag.lt_iff_toSubgroup_lt {n : ℕ} [NeZero n]
    (s₁ s₂ : NormalSubgroupTag n) :
    s₁ < s₂ ↔ s₁.toSubgroup < s₂.toSubgroup :=
  Iff.rfl

instance (n : ℕ) [NeZero n] : OrderTop (NormalSubgroupTag n) where
  top :=
    have h2n : 1 ≤ 2 * n := by have := NeZero.one_le (n := n); omega
    .semidirectAB 1 le_rfl h2n (one_dvd (2 * n))
  le_top s := by
    rw [NormalSubgroupTag.le_iff_toSubgroup_le]
    change s.toSubgroup ≤ subgroupAB n 1
    rw [subgroupAB_one n]
    exact le_top

@[simp] lemma NormalSubgroupTag.toSubgroup_top (n : ℕ) [NeZero n] :
    (⊤ : NormalSubgroupTag n).toSubgroup = (⊤ : Subgroup (U6n n)) :=
  subgroupAB_one n

private lemma subgroupA_le_subgroupA_iff (n t₁ t₂ : ℕ) [NeZero n] (ht₂ : t₂ ∣ 2 * n) :
    subgroupA n t₁ ≤ subgroupA n t₂ ↔ t₂ ∣ t₁ := by
  rw [← subgroupABPow_zero n t₁, ← subgroupABPow_zero n t₂,
    subgroupABPow_le_iff n t₂ t₁ 0 ht₂ (by decide)]
  constructor
  · rintro ⟨hdvd, _⟩; exact hdvd
  · intro hdvd
    refine ⟨hdvd, Or.inl ?_⟩
    simp only [pow_zero, mul_one]
    rw [← pow_mul, Nat.mul_div_cancel' hdvd]

private lemma subgroupA_le_subgroupAB_iff (n t₁ t₂ : ℕ) [NeZero n] (ht₂ : t₂ ∣ 2 * n) :
    subgroupA n t₁ ≤ subgroupAB n t₂ ↔ t₂ ∣ t₁ := by
  rw [subgroupA_def, Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe]
  constructor
  · intro hmem
    have hmem' : (a n) ^ t₁ * (b n) ^ 0 ∈ subgroupAB n t₂ := by simpa using hmem
    exact (canonical_mem_subgroupAB_iff n t₂ t₁ 0 ht₂).mp hmem'
  · intro hdvd
    have hmem' : (a n) ^ t₁ * (b n) ^ 0 ∈ subgroupAB n t₂ :=
      (canonical_mem_subgroupAB_iff n t₂ t₁ 0 ht₂).mpr hdvd
    simpa using hmem'

private lemma subgroupAB_le_subgroupAB_iff (n t₁ t₂ : ℕ) [NeZero n] (ht₂ : t₂ ∣ 2 * n) :
    subgroupAB n t₁ ≤ subgroupAB n t₂ ↔ t₂ ∣ t₁ := by
  constructor
  · intro hle
    exact (subgroupA_le_subgroupAB_iff n t₁ t₂ ht₂).mp
      ((subgroupA_le_subgroupAB n t₁).trans hle)
  · intro hdvd
    rw [subgroupAB_def, Subgroup.closure_le]
    intro y hy
    rcases hy with rfl | rfl
    · exact (subgroupA_le_subgroupAB_iff n t₁ t₂ ht₂).mpr hdvd (pow_a_mem_subgroupA n t₁)
    · exact b_mem_subgroupAB n t₂

private lemma subgroupABPow_le_subgroupAB_iff (n t₁ t₂ s : ℕ) [NeZero n] (ht₂ : t₂ ∣ 2 * n) :
    subgroupABPow n t₁ s ≤ subgroupAB n t₂ ↔ t₂ ∣ t₁ := by
  rw [subgroupABPow_def, Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe]
  exact canonical_mem_subgroupAB_iff n t₂ t₁ s ht₂

private lemma subgroupABPow_not_le_subgroupA (n t₁ t₂ s : ℕ) [NeZero n]
    (ht₂ : t₂ ∣ 2 * n) (hs1 : 1 ≤ s) (hs3 : s < 3) :
    ¬ (subgroupABPow n t₁ s ≤ subgroupA n t₂) := by
  intro hle
  have hmem : (a n) ^ t₁ * (b n) ^ s ∈ subgroupA n t₂ := hle (gen_mem_subgroupABPow n t₁ s)
  have hs0 := ((canonical_mem_subgroupA_iff n t₂ t₁ s ht₂ hs3).mp hmem).2
  omega

private lemma subgroupABPow_le_subgroupABPow_valid_iff
    (n t₁ t₂ s' u : ℕ) [NeZero n]
    (ht₁2 : t₁ ≤ 2 * n)
    (ht₂ : t₂ ∣ 2 * n)
    (hv₂ : Odd t₂ ∨ (Even t₂ ∧ (2 * n / t₂) % 3 = 0))
    (hs' : s' < 3) (hu : u = 1 ∨ u = 2)
    (htop_or : s' = 0 ∨ t₁ < 2 * n) :
    subgroupABPow n t₁ s' ≤ subgroupABPow n t₂ u ↔
      t₂ ∣ t₁ ∧
        if t₂ % 2 = 0 then (u * (t₁ / t₂)) % 3 = s'
        else (if (t₁ / t₂) % 2 = 0 then 0 else u) = s' := by
  have h2n : 0 < 2 * n := Nat.mul_pos two_pos (NeZero.pos n)
  have ht₂pos : 0 < t₂ := Nat.pos_of_dvd_of_pos ht₂ h2n
  have hu3 : u < 3 := by omega
  rw [subgroupABPow_def n t₁ s', Subgroup.closure_le, Set.singleton_subset_iff, SetLike.mem_coe,
    mem_subgroupABPow_valid n t₂ u ht₂ hv₂]
  constructor
  · rintro ⟨k, hk, hpow⟩
    have hdvd : t₂ ∣ t₁ := by
      have hp := congrArg (projA n) hpow
      simp only [map_pow, projA_canonical] at hp
      have hadd : (t₁ : ZMod (2 * n)) = ((k : ℤ) : ZMod (2 * n)) * (t₂ : ZMod (2 * n)) := by
        have h1 := Multiplicative.ofAdd.injective hp
        simpa [nsmul_eq_mul] using h1.symm
      obtain ⟨m, _, hm⟩ := exists_lt_div_of_zmod_mul_eq h2n ht₂ (s := t₁) ⟨(k : ℤ), hadd⟩
      have hzdvd : ((2 * n : ℕ) : ℤ) ∣ (t₁ : ℤ) - (t₂ * m : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← Nat.cast_mul, hm, sub_self]
      obtain ⟨c, hc⟩ := hzdvd
      obtain ⟨q₂, hq₂⟩ := ht₂
      have h1 : (t₁ : ℤ) = (t₂ : ℤ) * ((q₂ : ℤ) * c + (m : ℤ)) := by
        calc (t₁ : ℤ) = ((t₁ : ℤ) - (t₂ * m : ℤ)) + (t₂ * m : ℤ) := by ring
          _ = ((2 * n : ℕ) : ℤ) * c + (t₂ * m : ℤ) := by rw [hc]
          _ = ((t₂ * q₂ : ℕ) : ℤ) * c + (t₂ * m : ℤ) := by rw [hq₂]
          _ = (t₂ : ℤ) * ((q₂ : ℤ) * c + (m : ℤ)) := by push_cast; ring
      exact Int.ofNat_dvd.mp ⟨_, h1⟩
    refine ⟨hdvd, ?_⟩
    set q := t₁ / t₂
    have hmul : t₂ * q = t₁ := Nat.mul_div_cancel' hdvd
    rcases eq_or_lt_of_le ht₁2 with ht₁eq | ht₁lt
    · have hs'0 : s' = 0 := by rcases htop_or with rfl | hlt <;> omega
      subst hs'0
      have hqeq : q = 2 * n / t₂ := by dsimp only [q]; rw [ht₁eq]
      rw [hqeq]
      rcases Nat.mod_two_eq_zero_or_one t₂ with ht₂0 | ht₂1
      · have hteven : Even t₂ := Nat.even_iff.mpr ht₂0
        have hdvd3 : (2 * n / t₂) % 3 = 0 := by
          rcases hv₂ with htodd | ⟨_, h3⟩
          · exact absurd hteven (Nat.not_even_iff_odd.mpr htodd)
          · exact h3
        simp [ht₂0, Nat.mul_mod, hdvd3]
      · have htodd : Odd t₂ := Nat.odd_iff.mpr ht₂1
        have hqeven : (2 * n / t₂) % 2 = 0 := by
          have h2dvd : 2 ∣ t₂ * (2 * n / t₂) := by
            rw [Nat.mul_div_cancel' ht₂]
            exact dvd_mul_right 2 n
          have hcop : Nat.Coprime 2 t₂ := by simpa [Nat.coprime_two_left] using htodd
          exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left h2dvd)
        simp [ht₂1, hqeven]
    · have hqlt : q < 2 * n / t₂ := by
        rw [Nat.lt_div_iff_mul_lt' ht₂, hmul]
        exact ht₁lt
      have hkq : k = q := by
        have hp := congrArg (projA n) hpow
        simp only [map_pow, projA_canonical] at hp
        have hadd : ((t₂ * k : ℕ) : ZMod (2 * n)) = ((t₂ * q : ℕ) : ZMod (2 * n)) := by
          have h1 := Multiplicative.ofAdd.injective hp
          simpa [nsmul_eq_mul, mul_comm _ (t₂ : ZMod (2 * n)), hmul] using h1
        exact (zmod_mul_eq_iff_of_dvd h2n ht₂ hk hqlt).mp hadd
      subst hkq
      rcases Nat.mod_two_eq_zero_or_one t₂ with ht₂0 | ht₂1
      · have hteven : Even t₂ := Nat.even_iff.mpr ht₂0
        rw [canonical_pow_of_even n t₂ u q hteven, hmul, Nat.mod_eq_of_lt ht₁lt] at hpow
        have hbmod :=
          ((canonical_eq_iff n ht₁lt ht₁lt (Nat.mod_lt _ (by decide)) hs').mp hpow).2
        simp only [ht₂0, ↓reduceIte, hbmod]
      · have htodd : Odd t₂ := Nat.odd_iff.mpr ht₂1
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · have hqeven : Even q := Nat.even_iff.mpr hq0
          rw [canonical_pow_of_odd_even n t₂ u q htodd hqeven, hmul,
            Nat.mod_eq_of_lt ht₁lt] at hpow
          have hpow' : (a n) ^ t₁ * (b n) ^ 0 = (a n) ^ t₁ * (b n) ^ s' := by
            simpa using hpow
          have hbmod :=
            ((canonical_eq_iff n ht₁lt ht₁lt (Nat.zero_lt_succ 2) hs').mp hpow').2
          subst hbmod
          simp [ht₂1, hq0]
        · have hqodd : Odd q := Nat.odd_iff.mpr hq1
          rw [canonical_pow_of_odd_odd n t₂ u q htodd hqodd, hmul,
            Nat.mod_eq_of_lt ht₁lt] at hpow
          have hbmod :=
            ((canonical_eq_iff n ht₁lt ht₁lt hu3 hs').mp hpow).2
          simp only [ht₂1, Nat.one_ne_zero, ↓reduceIte, hq1, hbmod]
  · rintro ⟨hdvd, harith⟩
    set q := t₁ / t₂
    have hmul : t₂ * q = t₁ := Nat.mul_div_cancel' hdvd
    rcases eq_or_lt_of_le ht₁2 with ht₁eq | ht₁lt
    · have hs'0 : s' = 0 := by rcases htop_or with rfl | hlt <;> omega
      subst hs'0
      have hqpos : 0 < 2 * n / t₂ := Nat.div_pos (Nat.le_of_dvd h2n ht₂) ht₂pos
      refine ⟨0, hqpos, ?_⟩
      rw [pow_zero, ht₁eq, pow_zero, mul_one, a_pow_two_mul]
    · have hqlt : q < 2 * n / t₂ := by
        rw [Nat.lt_div_iff_mul_lt' ht₂, hmul]
        exact ht₁lt
      refine ⟨q, hqlt, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one t₂ with ht₂0 | ht₂1
      · have hteven : Even t₂ := Nat.even_iff.mpr ht₂0
        simp only [ht₂0, ↓reduceIte] at harith
        rw [canonical_pow_of_even n t₂ u q hteven, hmul, Nat.mod_eq_of_lt ht₁lt, harith]
      · have htodd : Odd t₂ := Nat.odd_iff.mpr ht₂1
        simp only [ht₂1, Nat.one_ne_zero, ↓reduceIte] at harith
        rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
        · have hqeven : Even q := Nat.even_iff.mpr hq0
          simp only [hq0, ↓reduceIte] at harith
          rw [canonical_pow_of_odd_even n t₂ u q htodd hqeven, hmul,
            Nat.mod_eq_of_lt ht₁lt, ← harith, pow_zero, mul_one]
        · have hqodd : Odd q := Nat.odd_iff.mpr hq1
          simp only [hq1, Nat.one_ne_zero, ↓reduceIte] at harith
          rw [canonical_pow_of_odd_odd n t₂ u q htodd hqodd, hmul,
            Nat.mod_eq_of_lt ht₁lt, harith]

/-- Computable boolean inclusion predicate `leTag n s₁ s₂` deciding `s₁.toSubgroup ≤ s₂.toSubgroup`
for all `s₁, s₂ : SubgroupTag n`. -/
def leTag (n : ℕ) : SubgroupTag n → SubgroupTag n → Bool
  | .cyclicA t₁ _ _ _, .cyclicA t₂ _ _ _ => decide (t₂ ∣ t₁)
  | .semidirectAB _ _ _ _, .cyclicA _ _ _ _ => false
  | .cyclicAB1 _ _ _ _ _, .cyclicA _ _ _ _ => false
  | .cyclicAB2 _ _ _ _ _, .cyclicA _ _ _ _ => false
  | .cyclicA t₁ _ _ _, .semidirectAB t₂ _ _ _ => decide (t₂ ∣ t₁)
  | .semidirectAB t₁ _ _ _, .semidirectAB t₂ _ _ _ => decide (t₂ ∣ t₁)
  | .cyclicAB1 t₁ _ _ _ _, .semidirectAB t₂ _ _ _ => decide (t₂ ∣ t₁)
  | .cyclicAB2 t₁ _ _ _ _, .semidirectAB t₂ _ _ _ => decide (t₂ ∣ t₁)
  | .semidirectAB _ _ _ _, .cyclicAB1 _ _ _ _ _ => false
  | .semidirectAB _ _ _ _, .cyclicAB2 _ _ _ _ _ => false
  | .cyclicA t₁ _ _ _, .cyclicAB1 t₂ _ _ _ _ =>
      decide (t₂ ∣ t₁) &&
        (if t₂ % 2 = 0 then decide ((t₁ / t₂) % 3 = 0) else decide ((t₁ / t₂) % 2 = 0))
  | .cyclicA t₁ _ _ _, .cyclicAB2 t₂ _ _ _ _ =>
      decide (t₂ ∣ t₁) &&
        (if t₂ % 2 = 0 then decide ((2 * (t₁ / t₂)) % 3 = 0) else decide ((t₁ / t₂) % 2 = 0))
  | .cyclicAB1 t₁ _ _ _ _, .cyclicAB1 t₂ _ _ _ _ =>
      decide (t₂ ∣ t₁) &&
        (if t₂ % 2 = 0 then decide ((t₁ / t₂) % 3 = 1) else decide ((t₁ / t₂) % 2 = 1))
  | .cyclicAB1 t₁ _ _ _ _, .cyclicAB2 t₂ _ _ _ _ =>
      decide (t₂ ∣ t₁) &&
        (if t₂ % 2 = 0 then decide ((2 * (t₁ / t₂)) % 3 = 1) else false)
  | .cyclicAB2 t₁ _ _ _ _, .cyclicAB1 t₂ _ _ _ _ =>
      decide (t₂ ∣ t₁) &&
        (if t₂ % 2 = 0 then decide ((t₁ / t₂) % 3 = 2) else false)
  | .cyclicAB2 t₁ _ _ _ _, .cyclicAB2 t₂ _ _ _ _ =>
      decide (t₂ ∣ t₁) &&
        (if t₂ % 2 = 0 then decide ((2 * (t₁ / t₂)) % 3 = 2) else decide ((t₁ / t₂) % 2 = 1))

@[simp] private lemma toSubgroup_cyclicA {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * n)
    (hd : t ∣ 2 * n) :
    (SubgroupTag.cyclicA t h1 h2 hd).toSubgroup = subgroupA n t :=
  rfl

@[simp] private lemma toSubgroup_semidirectAB {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * n)
    (hd : t ∣ 2 * n) :
    (SubgroupTag.semidirectAB t h1 h2 hd).toSubgroup = subgroupAB n t :=
  rfl

@[simp] private lemma toSubgroup_cyclicAB1 {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * n)
    (hd : t ∣ 2 * n) (hv : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) :
    (SubgroupTag.cyclicAB1 t h1 h2 hd hv).toSubgroup = subgroupAB1 n t :=
  rfl

@[simp] private lemma toSubgroup_cyclicAB2 {n t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * n)
    (hd : t ∣ 2 * n) (hv : Odd t ∨ (Even t ∧ (2 * n / t) % 3 = 0)) :
    (SubgroupTag.cyclicAB2 t h1 h2 hd hv).toSubgroup = subgroupAB2 n t :=
  rfl

/-- Exact equivalence between the computable boolean inclusion `leTag n s₁ s₂` and `s₁ ≤ s₂`. -/
theorem leTag_iff (n : ℕ) [NeZero n] (s₁ s₂ : SubgroupTag n) :
    leTag n s₁ s₂ = true ↔ s₁ ≤ s₂ := by
  rw [SubgroupTag.le_iff_toSubgroup_le]
  rcases s₁ with ⟨t₁, ht₁1, ht₁2, hd₁⟩ | ⟨t₁, ht₁1, ht₁2, hd₁⟩ |
      ⟨t₁, ht₁1, ht₁2, hd₁, hv₁⟩ | ⟨t₁, ht₁1, ht₁2, hd₁, hv₁⟩ <;>
    rcases s₂ with ⟨t₂, ht₂1, ht₂2, hd₂⟩ | ⟨t₂, ht₂1, ht₂2, hd₂⟩ |
      ⟨t₂, ht₂1, ht₂2, hd₂, hv₂⟩ | ⟨t₂, ht₂1, ht₂2, hd₂, hv₂⟩
  · simpa [leTag] using (subgroupA_le_subgroupA_iff n t₁ t₂ hd₂).symm
  · simpa [leTag] using (subgroupA_le_subgroupAB_iff n t₁ t₂ hd₂).symm
  · simp only [leTag, toSubgroup_cyclicA, toSubgroup_cyclicAB1]
    rw [← subgroupABPow_zero n t₁, ← subgroupABPow_one n t₂,
      subgroupABPow_le_subgroupABPow_valid_iff n t₁ t₂ 0 1 ht₁2 hd₂ hv₂
        (by decide) (Or.inl rfl) (Or.inl rfl)]
    rcases Nat.mod_two_eq_zero_or_one t₂ with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp only [leTag, toSubgroup_cyclicA, toSubgroup_cyclicAB2]
    rw [← subgroupABPow_zero n t₁, ← subgroupABPow_two n t₂,
      subgroupABPow_le_subgroupABPow_valid_iff n t₁ t₂ 0 2 ht₁2 hd₂ hv₂
        (by decide) (Or.inr rfl) (Or.inl rfl)]
    rcases Nat.mod_two_eq_zero_or_one t₂ with h0 | h1
    · simp [h0]
    · simp [h1]
  · simpa [leTag] using subgroupNonInclusion_AB_A n t₁ t₂ hd₂
  · simpa [leTag] using (subgroupAB_le_subgroupAB_iff n t₁ t₂ hd₂).symm
  · have hb := b_not_mem_subgroupABPow_valid n t₂ 1 hd₂ hv₂
    have hnot : ¬ (subgroupAB n t₁ ≤ subgroupABPow n t₂ 1) :=
      fun hle ↦ hb (hle (b_mem_subgroupAB n t₁))
    simpa [leTag] using hnot
  · have hb := b_not_mem_subgroupABPow_valid n t₂ 2 hd₂ hv₂
    have hnot : ¬ (subgroupAB n t₁ ≤ subgroupABPow n t₂ 2) :=
      fun hle ↦ hb (hle (b_mem_subgroupAB n t₁))
    simpa [leTag] using hnot
  · have hnot := subgroupABPow_not_le_subgroupA n t₁ t₂ 1 hd₂ (by decide) (by decide)
    simpa [leTag] using hnot
  · simpa [leTag] using (subgroupABPow_le_subgroupAB_iff n t₁ t₂ 1 hd₂).symm
  · have ht₁lt := lt_two_mul_of_valid ht₁2 hv₁
    simp only [leTag, toSubgroup_cyclicAB1]
    rw [← subgroupABPow_one n t₁, ← subgroupABPow_one n t₂,
      subgroupABPow_le_subgroupABPow_valid_iff n t₁ t₂ 1 1 ht₁2 hd₂ hv₂
        (by decide) (Or.inl rfl) (Or.inr ht₁lt)]
    rcases Nat.mod_two_eq_zero_or_one t₂ with h0 | h1
    · simp [h0]
    · simp [h1]
  · have ht₁lt := lt_two_mul_of_valid ht₁2 hv₁
    simp only [leTag, toSubgroup_cyclicAB1, toSubgroup_cyclicAB2]
    rw [← subgroupABPow_one n t₁, ← subgroupABPow_two n t₂,
      subgroupABPow_le_subgroupABPow_valid_iff n t₁ t₂ 1 2 ht₁2 hd₂ hv₂
        (by decide) (Or.inr rfl) (Or.inr ht₁lt)]
    rcases Nat.mod_two_eq_zero_or_one t₂ with h0 | h1
    · simp [h0]
    · rcases Nat.mod_two_eq_zero_or_one (t₁ / t₂) with q0 | q1
      · simp [h1, q0]
      · simp [h1, q1]
  · have hnot := subgroupABPow_not_le_subgroupA n t₁ t₂ 2 hd₂ (by decide) (by decide)
    simpa [leTag] using hnot
  · simpa [leTag] using (subgroupABPow_le_subgroupAB_iff n t₁ t₂ 2 hd₂).symm
  · have ht₁lt := lt_two_mul_of_valid ht₁2 hv₁
    simp only [leTag, toSubgroup_cyclicAB2, toSubgroup_cyclicAB1]
    rw [← subgroupABPow_two n t₁, ← subgroupABPow_one n t₂,
      subgroupABPow_le_subgroupABPow_valid_iff n t₁ t₂ 2 1 ht₁2 hd₂ hv₂
        (by decide) (Or.inl rfl) (Or.inr ht₁lt)]
    rcases Nat.mod_two_eq_zero_or_one t₂ with h0 | h1
    · simp [h0]
    · rcases Nat.mod_two_eq_zero_or_one (t₁ / t₂) with q0 | q1
      · simp [h1, q0]
      · simp [h1, q1]
  · have ht₁lt := lt_two_mul_of_valid ht₁2 hv₁
    simp only [leTag, toSubgroup_cyclicAB2]
    rw [← subgroupABPow_two n t₁, ← subgroupABPow_two n t₂,
      subgroupABPow_le_subgroupABPow_valid_iff n t₁ t₂ 2 2 ht₁2 hd₂ hv₂
        (by decide) (Or.inr rfl) (Or.inr ht₁lt)]
    rcases Nat.mod_two_eq_zero_or_one t₂ with h0 | h1
    · simp [h0]
    · simp [h1]

lemma ltTag_iff (n : ℕ) [NeZero n] (s₁ s₂ : SubgroupTag n) :
    (leTag n s₁ s₂ && !(leTag n s₂ s₁)) = true ↔ s₁ < s₂ := by
  rw [Bool.and_eq_true, Bool.not_eq_true', leTag_iff, ← Bool.not_eq_true, leTag_iff,
    lt_iff_le_not_ge]

lemma leNormalTag_iff (n : ℕ) [NeZero n] (s₁ s₂ : NormalSubgroupTag n) :
    leTag n s₁.toSubgroupTag s₂.toSubgroupTag = true ↔ s₁ ≤ s₂ := by
  rw [leTag_iff]
  rfl

lemma ltNormalTag_iff (n : ℕ) [NeZero n] (s₁ s₂ : NormalSubgroupTag n) :
    (leTag n s₁.toSubgroupTag s₂.toSubgroupTag &&
      !(leTag n s₂.toSubgroupTag s₁.toSubgroupTag)) = true ↔ s₁ < s₂ := by
  rw [Bool.and_eq_true, Bool.not_eq_true', leNormalTag_iff, ← Bool.not_eq_true,
    leNormalTag_iff, lt_iff_le_not_ge]

instance (n : ℕ) [NeZero n] : DecidableRel (· ≤ · : SubgroupTag n → SubgroupTag n → Prop) :=
  fun s₁ s₂ ↦ decidable_of_iff (leTag n s₁ s₂ = true) (leTag_iff n s₁ s₂)

instance (n : ℕ) [NeZero n] : DecidableRel (· < · : SubgroupTag n → SubgroupTag n → Prop) :=
  fun s₁ s₂ ↦
    decidable_of_iff ((leTag n s₁ s₂ && !(leTag n s₂ s₁)) = true) (ltTag_iff n s₁ s₂)

instance (n : ℕ) [NeZero n] :
    DecidableRel (· ≤ · : NormalSubgroupTag n → NormalSubgroupTag n → Prop) :=
  fun s₁ s₂ ↦
    decidable_of_iff (leTag n s₁.toSubgroupTag s₂.toSubgroupTag = true) (leNormalTag_iff n s₁ s₂)

instance (n : ℕ) [NeZero n] :
    DecidableRel (· < · : NormalSubgroupTag n → NormalSubgroupTag n → Prop) :=
  fun s₁ s₂ ↦
    decidable_of_iff
      ((leTag n s₁.toSubgroupTag s₂.toSubgroupTag &&
        !(leTag n s₂.toSubgroupTag s₁.toSubgroupTag)) = true)
      (ltNormalTag_iff n s₁ s₂)

/-! ### 2. Computable Finite Sets $SG^*(U_{6n})$ and $SG_n^*(U_{6n})$ -/

/-- Computable list of `SubgroupTag n` constructors attached to a candidate divisor `t`. -/
def subgroupTagsAt (n t : ℕ) : List (SubgroupTag n) :=
  if ht1 : 1 ≤ t then
    if ht2 : t ≤ 2 * n then
      if hdvd : 2 * n % t = 0 then
        let hdvd' : t ∣ 2 * n := Nat.dvd_of_mod_eq_zero hdvd
        let base : List (SubgroupTag n) :=
          [.cyclicA t ht1 ht2 hdvd', .semidirectAB t ht1 ht2 hdvd']
        if hodd : t % 2 = 1 then
          let hv := Or.inl (Nat.odd_iff.mpr hodd)
          base ++ [.cyclicAB1 t ht1 ht2 hdvd' hv, .cyclicAB2 t ht1 ht2 hdvd' hv]
        else if hdiv3 : (2 * n / t) % 3 = 0 then
          let hv := Or.inr ⟨Nat.even_iff.mpr (by omega), hdiv3⟩
          base ++ [.cyclicAB1 t ht1 ht2 hdvd' hv, .cyclicAB2 t ht1 ht2 hdvd' hv]
        else base
      else []
    else []
  else []

private lemma mem_subgroupTagsAt {n : ℕ} (s : SubgroupTag n) :
    match s with
    | .cyclicA t _ _ _ => s ∈ subgroupTagsAt n t
    | .semidirectAB t _ _ _ => s ∈ subgroupTagsAt n t
    | .cyclicAB1 t _ _ _ _ => s ∈ subgroupTagsAt n t
    | .cyclicAB2 t _ _ _ _ => s ∈ subgroupTagsAt n t := by
  rcases s with ⟨t, ht1, ht2, hdvd⟩ | ⟨t, ht1, ht2, hdvd⟩ |
      ⟨t, ht1, ht2, hdvd, hv⟩ | ⟨t, ht1, ht2, hdvd, hv⟩
  · have hmod : 2 * n % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
    dsimp only [subgroupTagsAt]
    rw [dite_eq_left ht1, dite_eq_left ht2, dite_eq_left hmod]
    split_ifs <;> simp
  · have hmod : 2 * n % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
    dsimp only [subgroupTagsAt]
    rw [dite_eq_left ht1, dite_eq_left ht2, dite_eq_left hmod]
    split_ifs <;> simp
  · have hmod : 2 * n % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
    dsimp only [subgroupTagsAt]
    rw [dite_eq_left ht1, dite_eq_left ht2, dite_eq_left hmod]
    rcases hv with htodd | ⟨hteven, hdiv3⟩
    · have hodd : t % 2 = 1 := Nat.odd_iff.mp htodd
      rw [dite_eq_left hodd]
      simp
    · have hev : ¬ (t % 2 = 1) := by have := Nat.even_iff.mp hteven; omega
      rw [dite_eq_right hev, dite_eq_left hdiv3]
      simp
  · have hmod : 2 * n % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
    dsimp only [subgroupTagsAt]
    rw [dite_eq_left ht1, dite_eq_left ht2, dite_eq_left hmod]
    rcases hv with htodd | ⟨hteven, hdiv3⟩
    · have hodd : t % 2 = 1 := Nat.odd_iff.mp htodd
      rw [dite_eq_left hodd]
      simp
    · have hev : ¬ (t % 2 = 1) := by have := Nat.even_iff.mp hteven; omega
      rw [dite_eq_right hev, dite_eq_left hdiv3]
      simp

/-- Computable `Finset` of all subgroup tags in `U6n n`. -/
def allSubgroupTags (n : ℕ) : Finset (SubgroupTag n) :=
  (((List.range (2 * n)).map (· + 1)).flatMap (subgroupTagsAt n)).toFinset

/-- Every `s : SubgroupTag n` belongs to `allSubgroupTags n`. -/
@[simp] lemma mem_allSubgroupTags {n : ℕ} (s : SubgroupTag n) :
    s ∈ allSubgroupTags n := by
  rw [allSubgroupTags, List.mem_toFinset, List.mem_flatMap]
  have mem_range_map : ∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * n →
      t ∈ (List.range (2 * n)).map (· + 1) := fun {t} ht1 ht2 ↦
    List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩
  rcases s with ⟨t, ht1, ht2, hdvd⟩ | ⟨t, ht1, ht2, hdvd⟩ |
      ⟨t, ht1, ht2, hdvd, hv⟩ | ⟨t, ht1, ht2, hdvd, hv⟩
  · exact ⟨t, mem_range_map ht1 ht2, mem_subgroupTagsAt (.cyclicA t ht1 ht2 hdvd)⟩
  · exact ⟨t, mem_range_map ht1 ht2, mem_subgroupTagsAt (.semidirectAB t ht1 ht2 hdvd)⟩
  · exact ⟨t, mem_range_map ht1 ht2, mem_subgroupTagsAt (.cyclicAB1 t ht1 ht2 hdvd hv)⟩
  · exact ⟨t, mem_range_map ht1 ht2, mem_subgroupTagsAt (.cyclicAB2 t ht1 ht2 hdvd hv)⟩

/-- Canonical bottom tag `cyclicA (2 * n)` corresponding to `⊥ = ⟨a^{2n}⟩` in `U6n n`. -/
def botSubgroupTag (n : ℕ) [NeZero n] : SubgroupTag n :=
  have h2n : 1 ≤ 2 * n := by have := NeZero.one_le (n := n); omega
  .cyclicA (2 * n) h2n le_rfl (dvd_refl (2 * n))

@[simp] lemma toSubgroup_botSubgroupTag (n : ℕ) [NeZero n] :
    (botSubgroupTag n).toSubgroup = (⊥ : Subgroup (U6n n)) :=
  subgroupA_two_mul n

/-- Computable `Finset` representing $SG^*(U_{6n})$, all nontrivial subgroups of `U6n n`. -/
def nontrivialSubgroupTags (n : ℕ) [NeZero n] : Finset (SubgroupTag n) :=
  (allSubgroupTags n).erase (botSubgroupTag n)

@[simp] lemma mem_nontrivialSubgroupTags {n : ℕ} [NeZero n] (s : SubgroupTag n) :
    s ∈ nontrivialSubgroupTags n ↔ s.toSubgroup ≠ ⊥ := by
  rw [nontrivialSubgroupTags, Finset.mem_erase, and_iff_left (mem_allSubgroupTags s), ne_eq]
  constructor
  · intro hne hbot
    apply hne
    apply SubgroupTag.toSubgroup_injective n
    rw [hbot, toSubgroup_botSubgroupTag]
  · intro hne rfl
    exact hne (toSubgroup_botSubgroupTag n)

lemma top_mem_nontrivialSubgroupTags (n : ℕ) [NeZero n] :
    (⊤ : SubgroupTag n) ∈ nontrivialSubgroupTags n := by
  rw [mem_nontrivialSubgroupTags, SubgroupTag.toSubgroup_top]
  exact top_ne_bot

/-- Order-preserving bijection between the computable poset `nontrivialSubgroupTags n` and
`Subgroup.nontrivialSubgroups (U6n n)`. -/
noncomputable def nontrivialSubgroupTagsEquiv (n : ℕ) [NeZero n] :
    nontrivialSubgroupTags n ≃ Subgroup.nontrivialSubgroups (U6n n) where
  toFun s :=
    ⟨s.1.toSubgroup, Subgroup.mem_nontrivialSubgroups.mpr
      ((mem_nontrivialSubgroupTags s.1).mp s.2)⟩
  invFun H :=
    let s := (subgroupEquiv n).symm H.1
    have hs : s.toSubgroup ≠ ⊥ := by
      have happ := subgroupEquiv_apply s
      rw [← happ, (subgroupEquiv n).apply_symm_apply H.1]
      exact Subgroup.mem_nontrivialSubgroups.mp H.2
    ⟨s, (mem_nontrivialSubgroupTags s).mpr hs⟩
  left_inv s := by
    ext1
    apply SubgroupTag.toSubgroup_injective n
    change ((subgroupEquiv n).symm s.1.toSubgroup).toSubgroup = s.1.toSubgroup
    rw [← subgroupEquiv_apply, (subgroupEquiv n).apply_symm_apply]
  right_inv H := by
    ext1
    change ((subgroupEquiv n).symm H.1).toSubgroup = H.1
    rw [← subgroupEquiv_apply, (subgroupEquiv n).apply_symm_apply]

lemma nontrivialSubgroupTagsEquiv_top (n : ℕ) [NeZero n]
    (x : nontrivialSubgroupTags n) :
    x.1 = ⊤ ↔ (nontrivialSubgroupTagsEquiv n x).1 = ⊤ := by
  constructor
  · intro htop
    change x.1.toSubgroup = ⊤
    rw [htop, SubgroupTag.toSubgroup_top]
  · intro htop
    apply SubgroupTag.toSubgroup_injective n
    rw [SubgroupTag.toSubgroup_top]
    exact htop

lemma nontrivialSubgroupTagsEquiv_lt (n : ℕ) [NeZero n]
    (x y : nontrivialSubgroupTags n) :
    x.1 < y.1 ↔ (nontrivialSubgroupTagsEquiv n x).1 < (nontrivialSubgroupTagsEquiv n y).1 :=
  SubgroupTag.lt_iff_toSubgroup_lt x.1 y.1

/-- Computable list of `NormalSubgroupTag n` constructors attached to a candidate divisor `t`. -/
def normalSubgroupTagsAt (n t : ℕ) : List (NormalSubgroupTag n) :=
  if ht1 : 1 ≤ t then
    if ht2 : t ≤ 2 * n then
      if hdvd : 2 * n % t = 0 then
        let hdvd' : t ∣ 2 * n := Nat.dvd_of_mod_eq_zero hdvd
        if hev : t % 2 = 0 then
          [.cyclicA t ht1 ht2 hdvd' (Nat.even_iff.mpr hev), .semidirectAB t ht1 ht2 hdvd']
        else
          [.semidirectAB t ht1 ht2 hdvd']
      else []
    else []
  else []

private lemma mem_normalSubgroupTagsAt {n : ℕ} (s : NormalSubgroupTag n) :
    match s with
    | .cyclicA t _ _ _ _ => s ∈ normalSubgroupTagsAt n t
    | .semidirectAB t _ _ _ => s ∈ normalSubgroupTagsAt n t := by
  rcases s with ⟨t, ht1, ht2, hdvd, heven⟩ | ⟨t, ht1, ht2, hdvd⟩
  · have hmod : 2 * n % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hev : t % 2 = 0 := Nat.even_iff.mp heven
    dsimp only [normalSubgroupTagsAt]
    rw [dite_eq_left ht1, dite_eq_left ht2, dite_eq_left hmod, dite_eq_left hev]
    simp
  · have hmod : 2 * n % t = 0 := Nat.mod_eq_zero_of_dvd hdvd
    dsimp only [normalSubgroupTagsAt]
    rw [dite_eq_left ht1, dite_eq_left ht2, dite_eq_left hmod]
    split_ifs <;> simp

/-- Computable `Finset` of all normal subgroup tags in `U6n n`. -/
def allNormalSubgroupTags (n : ℕ) : Finset (NormalSubgroupTag n) :=
  (((List.range (2 * n)).map (· + 1)).flatMap (normalSubgroupTagsAt n)).toFinset

/-- Every `s : NormalSubgroupTag n` belongs to `allNormalSubgroupTags n`. -/
@[simp] lemma mem_allNormalSubgroupTags {n : ℕ} (s : NormalSubgroupTag n) :
    s ∈ allNormalSubgroupTags n := by
  rw [allNormalSubgroupTags, List.mem_toFinset, List.mem_flatMap]
  have mem_range_map : ∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * n →
      t ∈ (List.range (2 * n)).map (· + 1) := fun {t} ht1 ht2 ↦
    List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩
  rcases s with ⟨t, ht1, ht2, hdvd, heven⟩ | ⟨t, ht1, ht2, hdvd⟩
  · exact ⟨t, mem_range_map ht1 ht2, mem_normalSubgroupTagsAt (.cyclicA t ht1 ht2 hdvd heven)⟩
  · exact ⟨t, mem_range_map ht1 ht2, mem_normalSubgroupTagsAt (.semidirectAB t ht1 ht2 hdvd)⟩

/-- Canonical bottom normal tag `cyclicA (2 * n)` corresponding to `⊥ = ⟨a^{2n}⟩` in `U6n n`. -/
def botNormalSubgroupTag (n : ℕ) [NeZero n] : NormalSubgroupTag n :=
  have h2n : 1 ≤ 2 * n := by have := NeZero.one_le (n := n); omega
  .cyclicA (2 * n) h2n le_rfl (dvd_refl (2 * n)) (even_iff_two_dvd.mpr (dvd_mul_right 2 n))

@[simp] lemma toSubgroup_botNormalSubgroupTag (n : ℕ) [NeZero n] :
    (botNormalSubgroupTag n).toSubgroup = (⊥ : Subgroup (U6n n)) :=
  subgroupA_two_mul n

/-- Computable `Finset` representing $SG_n^*(U_{6n})$, all nontrivial normal subgroups of
`U6n n`. -/
def nontrivialNormalSubgroupTags (n : ℕ) [NeZero n] :
    Finset (NormalSubgroupTag n) :=
  (allNormalSubgroupTags n).erase (botNormalSubgroupTag n)

@[simp] lemma mem_nontrivialNormalSubgroupTags {n : ℕ} [NeZero n]
    (s : NormalSubgroupTag n) :
    s ∈ nontrivialNormalSubgroupTags n ↔ s.toSubgroup ≠ ⊥ := by
  rw [nontrivialNormalSubgroupTags, Finset.mem_erase,
    and_iff_left (mem_allNormalSubgroupTags s), ne_eq]
  constructor
  · intro hne hbot
    apply hne
    apply NormalSubgroupTag.toSubgroup_injective n
    rw [hbot, toSubgroup_botNormalSubgroupTag]
  · intro hne rfl
    exact hne (toSubgroup_botNormalSubgroupTag n)

lemma top_mem_nontrivialNormalSubgroupTags (n : ℕ) [NeZero n] :
    (⊤ : NormalSubgroupTag n) ∈ nontrivialNormalSubgroupTags n := by
  rw [mem_nontrivialNormalSubgroupTags, NormalSubgroupTag.toSubgroup_top]
  exact top_ne_bot

/-- Order-preserving bijection between the computable poset `nontrivialNormalSubgroupTags n` and
`Subgroup.nontrivialNormalSubgroups (U6n n)`. -/
noncomputable def nontrivialNormalSubgroupTagsEquiv (n : ℕ) [NeZero n] :
    nontrivialNormalSubgroupTags n ≃ Subgroup.nontrivialNormalSubgroups (U6n n) where
  toFun s :=
    ⟨s.1.toSubgroup, Subgroup.mem_nontrivialNormalSubgroups.mpr
      ⟨s.1.instNormal, (mem_nontrivialNormalSubgroupTags s.1).mp s.2⟩⟩
  invFun H :=
    let hN : H.1.Normal := (Subgroup.mem_nontrivialNormalSubgroups.mp H.2).1
    let s := (normalSubgroupEquiv n).symm ⟨H.1, hN⟩
    have hs : s.toSubgroup ≠ ⊥ := by
      have happ := normalSubgroupEquiv_apply_coe s
      have heq : ((normalSubgroupEquiv n s : Subgroup (U6n n))) = H.1 :=
        congrArg Subtype.val ((normalSubgroupEquiv n).apply_symm_apply ⟨H.1, hN⟩)
      rw [happ] at heq
      rw [heq]
      exact (Subgroup.mem_nontrivialNormalSubgroups.mp H.2).2
    ⟨s, (mem_nontrivialNormalSubgroupTags s).mpr hs⟩
  left_inv s := by
    ext1
    apply NormalSubgroupTag.toSubgroup_injective n
    have happ := normalSubgroupEquiv_apply_coe
      ((normalSubgroupEquiv n).symm ⟨s.1.toSubgroup, s.1.instNormal⟩)
    have heq : ((normalSubgroupEquiv n
        ((normalSubgroupEquiv n).symm ⟨s.1.toSubgroup, s.1.instNormal⟩) : Subgroup (U6n n))) =
        s.1.toSubgroup :=
      congrArg Subtype.val
        ((normalSubgroupEquiv n).apply_symm_apply ⟨s.1.toSubgroup, s.1.instNormal⟩)
    exact happ.symm.trans heq
  right_inv H := by
    ext1
    let hN : H.1.Normal := (Subgroup.mem_nontrivialNormalSubgroups.mp H.2).1
    have happ := normalSubgroupEquiv_apply_coe ((normalSubgroupEquiv n).symm ⟨H.1, hN⟩)
    have heq : ((normalSubgroupEquiv n
        ((normalSubgroupEquiv n).symm ⟨H.1, hN⟩) : Subgroup (U6n n))) = H.1 :=
      congrArg Subtype.val ((normalSubgroupEquiv n).apply_symm_apply ⟨H.1, hN⟩)
    exact happ.symm.trans heq

lemma nontrivialNormalSubgroupTagsEquiv_top (n : ℕ) [NeZero n]
    (x : nontrivialNormalSubgroupTags n) :
    x.1 = ⊤ ↔ (nontrivialNormalSubgroupTagsEquiv n x).1 = ⊤ := by
  constructor
  · intro htop
    change x.1.toSubgroup = ⊤
    rw [htop, NormalSubgroupTag.toSubgroup_top]
  · intro htop
    apply NormalSubgroupTag.toSubgroup_injective n
    rw [NormalSubgroupTag.toSubgroup_top]
    exact htop

lemma nontrivialNormalSubgroupTagsEquiv_lt (n : ℕ) [NeZero n]
    (x y : nontrivialNormalSubgroupTags n) :
    x.1 < y.1 ↔
      (nontrivialNormalSubgroupTagsEquiv n x).1 < (nontrivialNormalSubgroupTagsEquiv n y).1 :=
  NormalSubgroupTag.lt_iff_toSubgroup_lt x.1 y.1

/-! ### 3. Dynamic Programming Recurrences and Fuzzy Subgroup Counting -/

/-- Boundary condition $L(1, G) = 1$ and $L(1, H) = 0$ for $H \in SG^*(U_{6n}) \setminus \{G\}$
(`main.tex:242–243`). -/
theorem chainDP_U6n_one (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)]
    (H : Subgroup (U6n n)) :
    TopChain.chainDP (Subgroup.nontrivialSubgroups (U6n n)) 1 H =
      if H = ⊤ then 1 else 0 :=
  TopChain.chainDP_one _ H

/-- Dynamic programming recurrence (`main.tex:242`) on $SG^*(U_{6n})$:
$L(i + 1, H) = \sum_{S \in SG^*(U_{6n}),\, H \prec S} L(i, S)$ for $i \ge 1$. -/
theorem chainDP_U6n_succ (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)]
    {i : ℕ} (hi : 1 ≤ i) (H : Subgroup (U6n n)) :
    TopChain.chainDP (Subgroup.nontrivialSubgroups (U6n n)) (i + 1) H =
      ∑ S ∈ (Subgroup.nontrivialSubgroups (U6n n)).filter (fun S ↦ H < S),
        TopChain.chainDP (Subgroup.nontrivialSubgroups (U6n n)) i S :=
  TopChain.chainDP_succ _ hi H

/-- Boundary condition $L_n(1, G) = 1$ and $L_n(1, H) = 0$ for
$H \in SG_n^*(U_{6n}) \setminus \{G\}$ (`main.tex:245`). -/
theorem normalChainDP_U6n_one (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)]
    (H : Subgroup (U6n n)) :
    TopChain.chainDP (Subgroup.nontrivialNormalSubgroups (U6n n)) 1 H =
      if H = ⊤ then 1 else 0 :=
  TopChain.chainDP_one _ H

/-- Dynamic programming recurrence (`main.tex:245`) on $SG_n^*(U_{6n})$:
$L_n(i + 1, H) = \sum_{S \in SG_n^*(U_{6n}),\, H \prec_n S} L_n(i, S)$ for $i \ge 1$. -/
theorem normalChainDP_U6n_succ (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)]
    {i : ℕ} (hi : 1 ≤ i) (H : Subgroup (U6n n)) :
    TopChain.chainDP (Subgroup.nontrivialNormalSubgroups (U6n n)) (i + 1) H =
      ∑ S ∈ (Subgroup.nontrivialNormalSubgroups (U6n n)).filter (fun S ↦ H < S),
        TopChain.chainDP (Subgroup.nontrivialNormalSubgroups (U6n n)) i S :=
  TopChain.chainDP_succ _ hi H

/-- Proper $k$-chain count $L^{U_{6n}}_k$ (`main.tex:250`): equality between the abstract subgroup
DP count and the computable `SubgroupTag n` DP count. -/
theorem properChainCount_U6n_eq (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)]
    (k : ℕ) :
    TopChain.properChainCount (Subgroup.nontrivialSubgroups (U6n n)) k =
      TopChain.properChainCount (nontrivialSubgroupTags n) k :=
  (TopChain.properChainCount_congr (nontrivialSubgroupTagsEquiv n)
    (nontrivialSubgroupTagsEquiv_top n) (nontrivialSubgroupTagsEquiv_lt n) k).symm

/-- Proper normal $k$-chain count ${}^nL^{U_{6n}}_k$ (`main.tex:250`): equality between the
abstract normal-subgroup DP count and the computable `NormalSubgroupTag n` DP count. -/
theorem properNormalChainCount_U6n_eq (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)]
    (k : ℕ) :
    TopChain.properChainCount (Subgroup.nontrivialNormalSubgroups (U6n n)) k =
      TopChain.properChainCount (nontrivialNormalSubgroupTags n) k :=
  (TopChain.properChainCount_congr (nontrivialNormalSubgroupTagsEquiv n)
    (nontrivialNormalSubgroupTagsEquiv_top n)
    (nontrivialNormalSubgroupTagsEquiv_lt n) k).symm

private lemma topChainCard_heq {α : Type*} [PartialOrder α] [OrderTop α] {S : Finset α}
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Icc 1 S.card) (hk₂ : k₂ ∈ Finset.Icc 1 S.card)
    (hk : k₁ = k₂) (C : TopChain S)
    (h1 : C.carrier.card = k₁) (h2 : C.carrier.card = k₂) :
    HEq (⟨⟨k₁, hk₁⟩, ⟨C, h1⟩⟩ :
        Σ k : Finset.Icc 1 S.card, {C : TopChain S // C.carrier.card = k.1})
      (⟨⟨k₂, hk₂⟩, ⟨C, h2⟩⟩ :
        Σ k : Finset.Icc 1 S.card, {C : TopChain S // C.carrier.card = k.1}) := by
  subst hk
  rfl

/-- Volf's counting formula (`main.tex:253`) on $U_{6n}$:
$N_F(U_{6n}) = 2 \sum_{k=1}^{|SG^*(U_{6n})|} L^{U_{6n}}_k$. -/
theorem natCard_fuzzySubgroups_eq (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)] :
    Nat.card (Quotient (FuzzySubgroup.chainSetoid (U6n n))) =
      2 * ∑ k ∈ Finset.Icc 1 (Subgroup.nontrivialSubgroups (U6n n)).card,
        TopChain.properChainCount (Subgroup.nontrivialSubgroups (U6n n)) k := by
  classical
  rw [FuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop (U6n n),
    TopChain.chainDPLoop_eq_card _ Subgroup.top_mem_nontrivialSubgroups]
  congr 1
  let S := Subgroup.nontrivialSubgroups (U6n n)
  let e1 : TopChain S ≃ Σ k : Finset.Icc 1 S.card, {C : TopChain S // C.carrier.card = k.1} :=
    { toFun := fun C ↦
        ⟨⟨C.carrier.card, Finset.mem_Icc.mpr
          ⟨C.nonempty.card_pos, Finset.card_le_card C.subset⟩⟩, ⟨C, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨k, hk⟩, ⟨C, hcard⟩⟩
        exact eq_of_heq (topChainCard_heq _ hk hcard C rfl hcard) }
  rw [Fintype.card_congr e1, Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.Icc 1 S.card)]
  exact Finset.sum_congr rfl (fun k _ ↦
    (TopChain.properChainCount_eq_card S Subgroup.top_mem_nontrivialSubgroups
      (Finset.mem_Icc.mp k.2).1).symm)

/-- Volf's counting formula (`main.tex:253`) for normal fuzzy subgroups of $U_{6n}$:
$N_{NF}(U_{6n}) = 2 \sum_{k=1}^{|SG_n^*(U_{6n})|} {}^nL^{U_{6n}}_k$. -/
theorem natCard_normalFuzzySubgroups_eq (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)] :
    Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid (U6n n))) =
      2 * ∑ k ∈ Finset.Icc 1 (Subgroup.nontrivialNormalSubgroups (U6n n)).card,
        TopChain.properChainCount (Subgroup.nontrivialNormalSubgroups (U6n n)) k := by
  classical
  rw [NormalFuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop (U6n n),
    TopChain.chainDPLoop_eq_card _ Subgroup.top_mem_nontrivialNormalSubgroups]
  congr 1
  let S := Subgroup.nontrivialNormalSubgroups (U6n n)
  let e1 : TopChain S ≃ Σ k : Finset.Icc 1 S.card, {C : TopChain S // C.carrier.card = k.1} :=
    { toFun := fun C ↦
        ⟨⟨C.carrier.card, Finset.mem_Icc.mpr
          ⟨C.nonempty.card_pos, Finset.card_le_card C.subset⟩⟩, ⟨C, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨k, hk⟩, ⟨C, hcard⟩⟩
        exact eq_of_heq (topChainCard_heq _ hk hcard C rfl hcard) }
  rw [Fintype.card_congr e1, Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.Icc 1 S.card)]
  exact Finset.sum_congr rfl (fun k _ ↦
    (TopChain.properChainCount_eq_card S Subgroup.top_mem_nontrivialNormalSubgroups
      (Finset.mem_Icc.mp k.2).1).symm)

/-! ### 4. Halting Algorithms 1 and 2 -/

/-- Algorithm 1, Return 1: computable list `[L^G_1, ..., L^G_{k-1}]`
of positive proper $m$-chain counts in $SG^*(U_{6n})$ up to the halting index $k$ where
$L^G_k = 0$. -/
def algorithm1ChainList (n : ℕ) [NeZero n] : List ℕ :=
  TopChain.chainDPLoopList (nontrivialSubgroupTags n)

/-- Algorithm 1, Return 2: computable count $N_F(U_{6n})$ of
Tărnăuceanu–Bentea equivalence classes of fuzzy subgroups of $U_{6n}$. -/
def algorithm1FuzzyCount (n : ℕ) [NeZero n] : ℕ :=
  2 * TopChain.chainDPLoop (nontrivialSubgroupTags n)

/-- Algorithm 2, Return 1: computable list
`[{}^nL^G_1, ..., {}^nL^G_{k-1}]` of positive proper normal $m$-chain counts in $SG_n^*(U_{6n})$
up to the halting index $k$ where ${}^nL^G_k = 0$. -/
def algorithm2NormalChainList (n : ℕ) [NeZero n] : List ℕ :=
  TopChain.chainDPLoopList (nontrivialNormalSubgroupTags n)

/-- Algorithm 2, Return 2: computable count $N_{NF}(U_{6n})$ of
Tărnăuceanu–Bentea equivalence classes of normal fuzzy subgroups of $U_{6n}$. -/
def algorithm2NormalFuzzyCount (n : ℕ) [NeZero n] : ℕ :=
  2 * TopChain.chainDPLoop (nontrivialNormalSubgroupTags n)

/-- Every chain count returned by Algorithm 1 is strictly positive. -/
theorem pos_of_mem_algorithm1ChainList (n : ℕ) [NeZero n] {m : ℕ}
    (hm : m ∈ algorithm1ChainList n) : 0 < m :=
  TopChain.pos_of_mem_chainDPLoopList (nontrivialSubgroupTags n) hm

/-- Every chain count returned by Algorithm 2 is strictly positive. -/
theorem pos_of_mem_algorithm2NormalChainList (n : ℕ) [NeZero n] {m : ℕ}
    (hm : m ∈ algorithm2NormalChainList n) : 0 < m :=
  TopChain.pos_of_mem_chainDPLoopList (nontrivialNormalSubgroupTags n) hm

/-- Algorithm 1 returns $N_F(U_{6n}) = 2 \sum_{m \ge 1} L^{U_{6n}}_m$ using its finite output
list `algorithm1ChainList n`. -/
theorem algorithm1FuzzyCount_eq_two_mul_sum (n : ℕ) [NeZero n] :
    algorithm1FuzzyCount n = 2 * (algorithm1ChainList n).sum := by
  rw [algorithm1FuzzyCount, algorithm1ChainList, TopChain.chainDPLoopList_sum]

/-- Algorithm 2 returns $N_{NF}(U_{6n}) = 2 \sum_{m \ge 1} {}^nL^{U_{6n}}_m$ using its finite
output list `algorithm2NormalChainList n`. -/
theorem algorithm2NormalFuzzyCount_eq_two_mul_sum (n : ℕ) [NeZero n] :
    algorithm2NormalFuzzyCount n = 2 * (algorithm2NormalChainList n).sum := by
  rw [algorithm2NormalFuzzyCount, algorithm2NormalChainList, TopChain.chainDPLoopList_sum]

/-- Exact correctness of Algorithm 1: `algorithm1FuzzyCount n` equals
the number of Tărnăuceanu–Bentea equivalence classes of fuzzy subgroups of $U_{6n}$, and
`algorithm1ChainList n` equals the halting chain-count sequence of $SG^*(U_{6n})$. -/
theorem algorithm1_correct (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)] :
    algorithm1FuzzyCount n = Nat.card (Quotient (FuzzySubgroup.chainSetoid (U6n n))) ∧
      algorithm1ChainList n =
        TopChain.chainDPLoopList (Subgroup.nontrivialSubgroups (U6n n)) := by
  have hdp := TopChain.chainDPLoop_congr (nontrivialSubgroupTagsEquiv n)
    (nontrivialSubgroupTagsEquiv_top n) (nontrivialSubgroupTagsEquiv_lt n)
  have hlist := TopChain.chainDPLoopList_congr (nontrivialSubgroupTagsEquiv n)
    (nontrivialSubgroupTagsEquiv_top n) (nontrivialSubgroupTagsEquiv_lt n)
  refine ⟨?_, ?_⟩
  · rw [algorithm1FuzzyCount,
      FuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop (U6n n)]
    congr 1
    convert hdp
  · rw [algorithm1ChainList]
    convert hlist

/-- Unconditional correctness of `algorithm1FuzzyCount n` without requiring a decidability
instance on `Subgroup (U6n n)` in the theorem signature. -/
theorem algorithm1FuzzyCount_eq (n : ℕ) [NeZero n] :
    algorithm1FuzzyCount n = Nat.card (Quotient (FuzzySubgroup.chainSetoid (U6n n))) := by
  classical
  exact (algorithm1_correct n).1

/-- Murali–Makamba support-refinement identity (`main.tex:60–65`) via Algorithm 1:
`2 * algorithm1FuzzyCount n - 1` equals the number of support-refined equivalence classes of
normalized fuzzy subgroups of $U_{6n}$. -/
theorem algorithm1_support_correct (n : ℕ) [NeZero n] :
    2 * algorithm1FuzzyCount n - 1 =
      Nat.card (Quotient (FuzzySubgroup.supportChainSetoid (U6n n))) := by
  rw [algorithm1FuzzyCount_eq n,
    FuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one (U6n n)]

private lemma list_getElem_eq_of_eq {β : Type*} {L R : List β} (h : L = R)
    {m : ℕ} (hm : m < L.length) :
    L[m] = R[m]'(h ▸ hm) := by
  subst h
  rfl

/-- Return 1 specification of Algorithm 1 (`\label{alg:numchains}`, `main.tex:307–314`):
`algorithm1ChainList n` is nonempty, its `m`-th entry (`0 ≤ m < length`) equals
$L^{U_{6n}}_{m+1}$, and $L^{U_{6n}}_m = 0$ for all `m ≥ (algorithm1ChainList n).length + 1`. -/
theorem algorithm1ChainList_spec (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)] :
    1 ≤ (algorithm1ChainList n).length ∧
      (∀ m, (hm : m < (algorithm1ChainList n).length) →
        (algorithm1ChainList n)[m] =
          TopChain.properChainCount (Subgroup.nontrivialSubgroups (U6n n)) (m + 1)) ∧
      (∀ m ≥ (algorithm1ChainList n).length + 1,
        TopChain.properChainCount (Subgroup.nontrivialSubgroups (U6n n)) m = 0) := by
  have hlist := (algorithm1_correct n).2
  have htop : (⊤ : Subgroup (U6n n)) ∈ Subgroup.nontrivialSubgroups (U6n n) :=
    Subgroup.top_mem_nontrivialSubgroups
  refine ⟨?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hlist]
    exact TopChain.length_chainDPLoopList_pos _ htop
  · rw [list_getElem_eq_of_eq hlist hm]
    exact TopChain.getElem_chainDPLoopList _ htop (hlist ▸ hm)
  · rw [hlist] at hm
    exact TopChain.properChainCount_eq_zero_of_length_le _ htop hm

/-- Exact correctness of Algorithm 2:
`algorithm2NormalFuzzyCount n` equals the number of Tărnăuceanu–Bentea equivalence classes of
normal fuzzy subgroups of $U_{6n}$, and `algorithm2NormalChainList n` equals the halting
chain-count sequence of $SG_n^*(U_{6n})$. -/
theorem algorithm2_correct (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)] :
    algorithm2NormalFuzzyCount n =
        Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid (U6n n))) ∧
      algorithm2NormalChainList n =
        TopChain.chainDPLoopList (Subgroup.nontrivialNormalSubgroups (U6n n)) := by
  have hdp := TopChain.chainDPLoop_congr (nontrivialNormalSubgroupTagsEquiv n)
    (nontrivialNormalSubgroupTagsEquiv_top n) (nontrivialNormalSubgroupTagsEquiv_lt n)
  have hlist := TopChain.chainDPLoopList_congr (nontrivialNormalSubgroupTagsEquiv n)
    (nontrivialNormalSubgroupTagsEquiv_top n) (nontrivialNormalSubgroupTagsEquiv_lt n)
  refine ⟨?_, ?_⟩
  · rw [algorithm2NormalFuzzyCount,
      NormalFuzzySubgroup.natCard_chain_eq_two_mul_chainDPLoop (U6n n)]
    congr 1
    convert hdp
  · rw [algorithm2NormalChainList]
    convert hlist

/-- Unconditional correctness of `algorithm2NormalFuzzyCount n` without requiring a decidability
instance on `Subgroup (U6n n)` in the theorem signature. -/
theorem algorithm2NormalFuzzyCount_eq (n : ℕ) [NeZero n] :
    algorithm2NormalFuzzyCount n =
      Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid (U6n n))) := by
  classical
  exact (algorithm2_correct n).1

/-- Murali–Makamba support-refinement identity (`main.tex:60–65`) for normal fuzzy subgroups via
Algorithm 2: `2 * algorithm2NormalFuzzyCount n - 1` equals the number of support-refined
equivalence classes of normalized normal fuzzy subgroups of $U_{6n}$. -/
theorem algorithm2_support_correct (n : ℕ) [NeZero n] :
    2 * algorithm2NormalFuzzyCount n - 1 =
      Nat.card (Quotient (NormalFuzzySubgroup.supportChainSetoid (U6n n))) := by
  rw [algorithm2NormalFuzzyCount_eq n,
    NormalFuzzySubgroup.natCard_supportChain_eq_two_mul_sub_one (U6n n)]

/-- Return 1 specification of Algorithm 2 (`\label{alg:normnumchains}`, `main.tex:350–357`):
`algorithm2NormalChainList n` is nonempty, its `m`-th entry (`0 ≤ m < length`) equals
${}^nL^{U_{6n}}_{m+1}$, and ${}^nL^{U_{6n}}_m = 0$ for all
`m ≥ (algorithm2NormalChainList n).length + 1`. -/
theorem algorithm2NormalChainList_spec (n : ℕ) [NeZero n]
    [DecidableEq (Subgroup (U6n n))]
    [DecidableRel (· < · : Subgroup (U6n n) → Subgroup (U6n n) → Prop)] :
    1 ≤ (algorithm2NormalChainList n).length ∧
      (∀ m, (hm : m < (algorithm2NormalChainList n).length) →
        (algorithm2NormalChainList n)[m] =
          TopChain.properChainCount (Subgroup.nontrivialNormalSubgroups (U6n n)) (m + 1)) ∧
      (∀ m ≥ (algorithm2NormalChainList n).length + 1,
        TopChain.properChainCount (Subgroup.nontrivialNormalSubgroups (U6n n)) m = 0) := by
  have hlist := (algorithm2_correct n).2
  have htop : (⊤ : Subgroup (U6n n)) ∈ Subgroup.nontrivialNormalSubgroups (U6n n) :=
    Subgroup.top_mem_nontrivialNormalSubgroups
  refine ⟨?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hlist]
    exact TopChain.length_chainDPLoopList_pos _ htop
  · rw [list_getElem_eq_of_eq hlist hm]
    exact TopChain.getElem_chainDPLoopList _ htop (hlist ▸ hm)
  · rw [hlist] at hm
    exact TopChain.properChainCount_eq_zero_of_length_le _ htop hm

/-! ### 5. Exact Kernel-Verified Computations on $U_6$ ($n = 1$) and $U_{12}$ ($n = 2$) -/

/-- Concrete verification of Algorithms 1 and 2 on $U_6 = U_{6 \cdot 1}$:
- $|SG(U_6)| = 6$, $|SG^*(U_6)| = 5$, proper chain counts `[1, 4]`, $N_F(U_6) = 10$,
  Murali–Makamba count $= 19$;
- $|SG_n(U_6)| = 3$, $|SG_n^*(U_6)| = 2$, proper normal chain counts `[1, 1]`, $N_{NF}(U_6) = 4$,
  Murali–Makamba normal count $= 7$. -/
theorem u6_counting_values :
    (allSubgroupTags 1).card = 6 ∧
    (nontrivialSubgroupTags 1).card = 5 ∧
    algorithm1ChainList 1 = [1, 4] ∧
    algorithm1FuzzyCount 1 = 10 ∧
    Nat.card (Quotient (FuzzySubgroup.chainSetoid (U6n 1))) = 10 ∧
    Nat.card (Quotient (FuzzySubgroup.supportChainSetoid (U6n 1))) = 19 ∧
    (allNormalSubgroupTags 1).card = 3 ∧
    (nontrivialNormalSubgroupTags 1).card = 2 ∧
    algorithm2NormalChainList 1 = [1, 1] ∧
    algorithm2NormalFuzzyCount 1 = 4 ∧
    Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid (U6n 1))) = 4 ∧
    Nat.card (Quotient (NormalFuzzySubgroup.supportChainSetoid (U6n 1))) = 7 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [← algorithm1FuzzyCount_eq 1]; decide
  · rw [← algorithm1_support_correct 1]; decide
  · rw [← algorithm2NormalFuzzyCount_eq 1]; decide
  · rw [← algorithm2_support_correct 1]; decide

/-- Concrete verification of Algorithms 1 and 2 on $U_{12} = U_{6 \cdot 2}$:
- $|SG(U_{12})| = 8$, $|SG^*(U_{12})| = 7$, proper chain counts `[1, 6, 5]`, $N_F(U_{12}) = 24$,
  Murali–Makamba count $= 47$;
- $|SG_n(U_{12})| = 5$, $|SG_n^*(U_{12})| = 4$, proper normal chain counts `[1, 3, 2]`,
  $N_{NF}(U_{12}) = 12$, Murali–Makamba normal count $= 23$. -/
theorem u12_counting_values :
    (allSubgroupTags 2).card = 8 ∧
    (nontrivialSubgroupTags 2).card = 7 ∧
    algorithm1ChainList 2 = [1, 6, 5] ∧
    algorithm1FuzzyCount 2 = 24 ∧
    Nat.card (Quotient (FuzzySubgroup.chainSetoid (U6n 2))) = 24 ∧
    Nat.card (Quotient (FuzzySubgroup.supportChainSetoid (U6n 2))) = 47 ∧
    (allNormalSubgroupTags 2).card = 5 ∧
    (nontrivialNormalSubgroupTags 2).card = 4 ∧
    algorithm2NormalChainList 2 = [1, 3, 2] ∧
    algorithm2NormalFuzzyCount 2 = 12 ∧
    Nat.card (Quotient (NormalFuzzySubgroup.chainSetoid (U6n 2))) = 12 ∧
    Nat.card (Quotient (NormalFuzzySubgroup.supportChainSetoid (U6n 2))) = 23 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [← algorithm1FuzzyCount_eq 2]; decide
  · rw [← algorithm1_support_correct 2]; decide
  · rw [← algorithm2NormalFuzzyCount_eq 2]; decide
  · rw [← algorithm2_support_correct 2]; decide

end U6n

end Papers.arxiv_2402_12543

end
