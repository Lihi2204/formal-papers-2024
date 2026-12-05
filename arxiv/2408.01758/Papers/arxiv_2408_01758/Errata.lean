module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "On weakly S-primary
   hyyperideals", arXiv:2408.01758v1, https://arxiv.org/abs/2408.01758v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_01758.Defs
public import Papers.arxiv_2408_01758.Examples
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Basic
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Functorial
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hyperideal
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Localization
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples and Localization Necessity

This module formalizes exact counterexamples on canonical carriers refuting several claims in
Mahdi Anbarloei, *"On weakly $S$-primary hyperideals"* (`arXiv:2408.01758v1`), together with a
concrete characteristic-$2$ Krasner $(3, n)$-hyperring establishing necessity of the
`IsLocalizableZeroUnique` hypothesis in $n$-ary localization (`[mah5]`):

1. **Example 3.2 (`\label{hanieh2}`, `main.tex:202`)**: the multiplicative set
   `S_ex_3_2 = (0, 1 / 10] ∪ {1}` in `unitIntervalMN` meets `Q_half = [0, 1 / 2]` at `1 / 10`,
   so `Q_half` is neither weakly nor strictly weakly `3`-ary `S_ex_3_2`-primary.
2. **Theorem 3.8 (`\label{bidi}`, `main.tex:230`)**: for every `m ≥ 2` and `n ≥ 3`,
   - `thm_3_8_counterexample_strict_primary_not_sprime_rad`: in `DiscreteMN ℤ m n` with `S = {1}`,
     `⊥` is strictly `n`-ary `{1}`-primary and `Q = principal ⟨6⟩` is weakly `n`-ary
     `{1}`-primary, yet `Q.rad` is not `n`-ary `{1}`-prime;
   - `thm_3_8_counterexample_bot_sprimary_not_sprime_rad`: in `DiscreteMN (ℤ × ℤ) m n` with
     `S = {1}`, `⊥` is `n`-ary `{1}`-primary and strictly weakly `n`-ary `{1}`-primary, yet
     `⊥.rad` is not `n`-ary `{1}`-prime.
3. **Theorem 3.13(ii) (`main.tex:339, 345`)**: for all `m ≥ 2` and `n ≥ 2`, in
   `DiscreteMN (Polynomial (Polynomial ℚ)) m n` with `Q = Q_x2_xy m n = (x ^ 2, x * y)`,
   `S₁ = {1}`, and `S₂ = {C (X ^ k) | k : ℕ}`, all localization hypotheses hold, yet
   `(S₂⁻¹ Q) ∩ A` contains `⟨X⟩` outside `(Q.colon s) ∪ 0_{S₂}` for every `s ∈ S₁`.
4. **Theorems 3.16 and 3.17 (`\label{cart1}`, `main.tex:379–399`)**: for
   `m ≥ 2` and `n ≥ 3` (resp. `k ≥ 2` and `n ≥ k + 1`), products of nonzero hyperideals all
   disjoint from `S_j = {1}` remain `n`-ary and weakly `n`-ary `(∏ S_j)`-primary.
5. **Localization zero-uniqueness necessity (`m = 3`, characteristic `2`, `[mah5]`)**: for all
   `n ≥ 2`, an explicit multivalued commutative Krasner `(3, n)`-hyperring over `KrasnerQuotient`
   of sequences over $\mathbb{F}_4$ where `IsLocalizableZeroUnique S` fails and `e = 1 / 1 ≠ 0`
   in `LocalizationMN` still acts as a scalar additive identity (`hadd (oneSlot 3 x e) = {x}`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_01758.S_ex_3_2`, `Papers.arxiv_2408_01758.mem_S_ex_3_2_iff`,
  `Papers.arxiv_2408_01758.S_ex_3_2_def`,
  `Papers.arxiv_2408_01758.S_ex_3_2_isNAryMultiplicative`,
  `Papers.arxiv_2408_01758.not_disjoint_Q_half_S_ex_3_2`,
  `Papers.arxiv_2408_01758.Q_half_not_isWeaklyNArySPrimary_S_ex_3_2`,
  `Papers.arxiv_2408_01758.Q_half_not_isStrictWeaklyNArySPrimary_S_ex_3_2`
- `Papers.arxiv_2408_01758.thm_3_8_counterexample_strict_primary_not_sprime_rad`,
  `Papers.arxiv_2408_01758.thm_3_8_counterexample_bot_sprimary_not_sprime_rad`
- `Papers.arxiv_2408_01758.Q_x2_xy`, `Papers.arxiv_2408_01758.mem_Q_x2_xy_iff`,
  `Papers.arxiv_2408_01758.Q_x2_xy_def`,
  `Papers.arxiv_2408_01758.thm_3_13_ii_counterexample`
- `Papers.arxiv_2408_01758.thm_3_16_counterexample`,
  `Papers.arxiv_2408_01758.thm_3_17_counterexample`
- `Papers.arxiv_2408_01758.localization_three_not_isLocalizableZeroUnique`

## Source correspondence

- `main.tex`: Example 3.2 (`\label{hanieh2}`, line 202),
  Theorem 3.8 (`\label{bidi}`, line 230), Theorem 3.13(ii) (lines 339, 345), Theorem 3.16
  (`\label{cart1}`, line 379), Theorem 3.17 (`\label{cart2}`, line 397), and citation `[mah5]`
  (line 334).

## Formalization Notes

- Example 3.2 (`main.tex:202`): $S = (0, 0.1] \cup \{1\}$ intersects $Q = [0, 0.5]$ at $0.1$.
- Theorem 3.8 (`main.tex:230`): holds for all $m, n \ge 2$ under strict `IsStrictNArySPrimary ⊥`
  and `IsStrictWeaklyNArySPrimary Q` (and existentially at $n = 2$), while failing for every
  $m \ge 2$ and $n \ge 3$ under existential `IsWeaklyNArySPrimary Q` (even with `⊥` strictly
  $n$-ary $S$-primary) or when only existential `IsNArySPrimary ⊥` is assumed.
- Theorem 3.13(ii) (`main.tex:339, 345`): the contraction equality omits elements `a` with
  `mulTwo t a ∈ Q \ {0}` whose `S₁`-witness places `mulTwo s a ∈ Q.rad \ Q`.
- Theorems 3.16 and 3.17 (`main.tex:379–399`): the necessity directions fail for $n \ge 3$
  (and $n \ge k + 1$ for $k$ factors).
- Localization zero-uniqueness (`[mah5]`, `main.tex:334`): for $m = 3$ and characteristic $2$,
  localization without `IsLocalizableZeroUnique` admits a nonzero scalar additive identity.
-/

public section

namespace Papers.arxiv_2408_01758

open CanonicalNAryHypergroup CommKrasnerMNHyperring _root_.MNHyperideal

/-! ### Shared Private Helpers -/

private lemma mulTwo_mk_ofNsmul {R : Type*} {m n : ℕ} [CommRing R] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hreg : ∀ e : R, (m - 1) • e = 0 → e = 0) (a b : R) :
    let _ : CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
      DiscreteMN.commKrasnerMNHyperringOfNsmul hm hn hreg
    mulTwo (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ = ⟨a * b⟩ := by
  dsimp only
  let _ : CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
    DiscreteMN.commKrasnerMNHyperringOfNsmul hm hn hreg
  rw [mulTwo_def]
  apply DiscreteMN.ext
  have hn2 : n = 2 + (n - 2) := by omega
  let g : Fin n → R := fun i ↦ (NAry.twoSlot n (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ 1 i).val
  change (∏ i : Fin n, g i) = a * b
  rw [← Equiv.prod_comp (finCongr hn2).symm g, Fin.prod_univ_add, Fin.prod_univ_two]
  have h0 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 0)) = a := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have h1 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 1)) = b := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have htail : (∏ r : Fin (n - 2), g ((finCongr hn2).symm (Fin.natAdd 2 r))) = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    dsimp only [g]; rw [NAry.twoSlot_apply]
    split_ifs with h1' h2'
    · exfalso; simp at h1'
    · exfalso; simp at h2'; omega
    · rfl
  rw [h0, h1, htail, mul_one]

private lemma mulTwo_mk_discrete {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a b : R) :
    mulTwo (⟨a⟩ : DiscreteMN R m n) ⟨b⟩ = ⟨a * b⟩ :=
  mulTwo_mk_ofNsmul Fact.out Fact.out (fun e he ↦
    eq_of_nsmul_eq_nsmul_of_addCommute (n := m - 1) (by have := Fact.out (p := 2 ≤ m); omega)
      (AddCommute.all e 0) (by simpa using he)) a b

private lemma mpow_mk_discrete {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a : R) (k : ℕ) :
    mpow (⟨a⟩ : DiscreteMN R m n) k = ⟨a ^ k⟩ := by
  induction k with
  | zero => rw [mpow_zero, pow_zero]; rfl
  | succ k ih => rw [mpow_succ, pow_succ, ih, mulTwo_mk_discrete]

private lemma mpow_mk_ofNsmul {R : Type*} {m n : ℕ} [CommRing R] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hreg : ∀ e : R, (m - 1) • e = 0 → e = 0) (a : R) (k : ℕ) :
    let _ : CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
      DiscreteMN.commKrasnerMNHyperringOfNsmul hm hn hreg
    mpow (⟨a⟩ : DiscreteMN R m n) k = ⟨a ^ k⟩ := by
  dsimp only
  let _ : CommKrasnerMNHyperring (DiscreteMN R m n) m n :=
    DiscreteMN.commKrasnerMNHyperringOfNsmul hm hn hreg
  induction k with
  | zero => rw [mpow_zero, pow_zero]; rfl
  | succ k ih => rw [mpow_succ, pow_succ, ih, mulTwo_mk_ofNsmul hm hn hreg]

private lemma singleton_one_isNAryMultiplicative {A : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] : IsNAryMultiplicative ({1} : Set A) := by
  refine ⟨⟨1, rfl⟩, fun v hv ↦ ?_⟩
  have hv1 : v = NAry.oneSlot n (1 : A) 1 := by
    ext i
    rw [Set.mem_singleton_iff.mp (hv i), NAry.oneSlot_apply]
    split_ifs <;> rfl
  rw [Set.mem_singleton_iff, hv1, hmul_one]

private lemma mem_principal_mk_int_iff {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (x y : ℤ) :
    (⟨y⟩ : DiscreteMN ℤ m n) ∈ principal (⟨x⟩ : DiscreteMN ℤ m n) ↔ x ∣ y := by
  rw [mem_principal_iff]
  refine ⟨fun ⟨⟨r⟩, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨⟨r⟩, ?_⟩⟩
  · rw [mulTwo_mk_discrete, DiscreteMN.ext_iff] at hr
    exact hr.trans (mul_comm r x)
  · rw [mulTwo_mk_discrete, DiscreteMN.ext_iff]
    exact hr.trans (mul_comm x r)

private lemma int_dvd_prod_of_dvd {ι : Type*} [Fintype ι] {d : ℤ} {f : ι → ℤ} {i : ι}
    (hi : d ∣ f i) : d ∣ ∏ j : ι, f j := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  exact dvd_mul_of_dvd_left hi _

private lemma two_dvd_mul_int {a b : ℤ} (h : (2 : ℤ) ∣ a * b) : (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b := by
  rcases h with ⟨q, hq⟩
  by_contra hnot
  push Not at hnot
  have ha : a % 2 = 1 := by
    have : a % 2 ≠ 0 := fun h0 ↦ hnot.1 ⟨a / 2, by omega⟩
    omega
  have hb : b % 2 = 1 := by
    have : b % 2 ≠ 0 := fun h0 ↦ hnot.2 ⟨b / 2, by omega⟩
    omega
  have hmod : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd ⟨q, hq⟩
  rw [Int.mul_emod, ha, hb] at hmod
  omega

private lemma three_dvd_mul_int {a b : ℤ} (h : (3 : ℤ) ∣ a * b) :
    (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b := by
  rcases h with ⟨q, hq⟩
  by_contra hnot
  push Not at hnot
  have ha0 : a % 3 ≠ 0 := fun h0 ↦ hnot.1 ⟨a / 3, by omega⟩
  have hb0 : b % 3 ≠ 0 := fun h0 ↦ hnot.2 ⟨b / 3, by omega⟩
  have hmod : ((a % 3) * (b % 3)) % 3 = 0 := by
    rw [← Int.mul_emod, hq]; exact Int.emod_eq_zero_of_dvd ⟨q, rfl⟩
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with ha | ha <;>
    rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with hb | hb <;>
    rw [ha, hb] at hmod <;> omega

private lemma two_dvd_finset_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : (2 : ℤ) ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, (2 : ℤ) ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at h
      rcases two_dvd_mul_int h with ha2 | hs2
      · exact ⟨a, Finset.mem_insert_self a s, ha2⟩
      · obtain ⟨i, hi, hi2⟩ := ih hs2
        exact ⟨i, Finset.mem_insert_of_mem hi, hi2⟩

private lemma three_dvd_finset_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : (3 : ℤ) ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, (3 : ℤ) ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at h
      rcases three_dvd_mul_int h with ha3 | hs3
      · exact ⟨a, Finset.mem_insert_self a s, ha3⟩
      · obtain ⟨i, hi, hi3⟩ := ih hs3
        exact ⟨i, Finset.mem_insert_of_mem hi, hi3⟩

private lemma two_pow_not_three_dvd (k : ℕ) : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ k := by
  rintro ⟨r, hr⟩
  have hcases : ∀ t : ℕ, ((2 : ℤ) ^ t) % 3 = 1 ∨ ((2 : ℤ) ^ t) % 3 = 2 := fun t ↦ by
    induction t with
    | zero => decide
    | succ t ih => rcases ih with h | h <;> rw [pow_succ, Int.mul_emod, h] <;> decide
  have hmod : ((2 : ℤ) ^ k) % 3 = 0 := Int.emod_eq_zero_of_dvd ⟨r, hr⟩
  rcases hcases k with h | h <;> omega

private lemma three_pow_not_two_dvd (k : ℕ) : ¬ (2 : ℤ) ∣ (3 : ℤ) ^ k := by
  rintro ⟨r, hr⟩
  have hcases : ∀ t : ℕ, ((3 : ℤ) ^ t) % 2 = 1 := fun t ↦ by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hmod : ((3 : ℤ) ^ k) % 2 = 0 := Int.emod_eq_zero_of_dvd ⟨r, hr⟩
  have := hcases k
  omega

private lemma exists_fin_ne_two {n : ℕ} (hn : 3 ≤ n) (i₁ i₂ : Fin n) :
    ∃ i₀ : Fin n, i₁ ≠ i₀ ∧ i₂ ≠ i₀ := by
  have hcard : ({i₁, i₂} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two hn
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨i₀, fun h ↦ hi₀ (by simp [h]), fun h ↦ hi₀ (by simp [h])⟩

/-! ### Section 1: Example 3.2 -/

section Example32

/-- The subset `(0, 1 / 10] ∪ {1}` of the unit interval `[0, 1]`. -/
def S_ex_3_2 : Set (Set.Icc (0 : ℝ) 1) :=
  {x | (0 < x.1 ∧ x.1 ≤ (1 / 10 : ℝ)) ∨ x.1 = 1}

/-- Membership characterization for `S_ex_3_2`. -/
@[simp, grind =] theorem mem_S_ex_3_2_iff (x : Set.Icc (0 : ℝ) 1) :
    x ∈ S_ex_3_2 ↔ (0 < x.1 ∧ x.1 ≤ (1 / 10 : ℝ)) ∨ x.1 = 1 := by
  unfold S_ex_3_2; rfl

/-- Definitional unfolding of `S_ex_3_2`. -/
theorem S_ex_3_2_def :
    S_ex_3_2 = {x : Set.Icc (0 : ℝ) 1 | (0 < x.1 ∧ x.1 ≤ (1 / 10 : ℝ)) ∨ x.1 = 1} :=
  Set.ext mem_S_ex_3_2_iff

/-- The subset `(0, 1 / 10] ∪ {1}` is `3`-ary multiplicative in `unitIntervalMN`. -/
theorem S_ex_3_2_isNAryMultiplicative :
    @IsNAryMultiplicative _ 2 3 unitIntervalMN S_ex_3_2 := by
  let _ := unitIntervalMN
  refine ⟨⟨1, Or.inr unitIntervalMN_one_val⟩, fun v hv ↦ ?_⟩
  rw [mem_S_ex_3_2_iff, unitIntervalMN_hmul_val]
  by_cases hall1 : (v 0).1 = 1 ∧ (v 1).1 = 1 ∧ (v 2).1 = 1
  · exact Or.inr (by rw [hall1.1, hall1.2.1, hall1.2.2]; norm_num)
  · have hpos : ∀ i : Fin 3, 0 < (v i).1 := fun i ↦ by
      rcases (mem_S_ex_3_2_iff (v i)).mp (hv i) with ⟨hi, _⟩ | hi
      · exact hi
      · rw [hi]; norm_num
    refine Or.inl ⟨mul_pos (hpos 0) (mul_pos (hpos 1) (hpos 2)), ?_⟩
    have h012 : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
        (a ≤ 1 / 10 ∨ b ≤ 1 / 10 ∨ c ≤ 1 / 10) → a * (b * c) ≤ 1 / 10 := by
      intro a b c ha0 ha1 hb0 hb1 hc0 hc1 hle
      rcases hle with ha | hb | hc
      · exact (mul_le_of_le_one_right ha0
          ((mul_le_of_le_one_left hc0 hb1).trans hc1)).trans ha
      · exact (mul_le_of_le_one_left (mul_nonneg hb0 hc0) ha1).trans
          ((mul_le_of_le_one_right hb0 hc1).trans hb)
      · exact (mul_le_of_le_one_left (mul_nonneg hb0 hc0) ha1).trans
          ((mul_le_of_le_one_left hc0 hb1).trans hc)
    refine h012 _ _ _ (v 0).2.1 (v 0).2.2 (v 1).2.1 (v 1).2.2 (v 2).2.1 (v 2).2.2 ?_
    rcases (mem_S_ex_3_2_iff (v 0)).mp (hv 0) with ⟨_, h0⟩ | h0
    · exact Or.inl h0
    · rcases (mem_S_ex_3_2_iff (v 1)).mp (hv 1) with ⟨_, h1⟩ | h1
      · exact Or.inr (Or.inl h1)
      · rcases (mem_S_ex_3_2_iff (v 2)).mp (hv 2) with ⟨_, h2⟩ | h2
        · exact Or.inr (Or.inr h2)
        · exact absurd ⟨h0, h1, h2⟩ hall1

/-- The hyperideal `Q_half = [0, 1 / 2]` intersects `(0, 1 / 10] ∪ {1}` at `1 / 10`. -/
theorem not_disjoint_Q_half_S_ex_3_2 :
    ¬ Disjoint (Q_half : Set (Set.Icc (0 : ℝ) 1)) S_ex_3_2 := by
  intro hdisj
  let x : Set.Icc (0 : ℝ) 1 := ⟨1 / 10, by norm_num, by norm_num⟩
  have hxQ : x ∈ Q_half := by rw [mem_Q_half_iff]; norm_num [x]
  have hxS : x ∈ S_ex_3_2 := by rw [mem_S_ex_3_2_iff]; left; norm_num [x]
  exact Set.disjoint_left.mp hdisj hxQ hxS

/-- `Q_half` is not weakly `3`-ary `S_ex_3_2`-primary in `unitIntervalMN` because `Q_half`
and `S_ex_3_2` are not disjoint. -/
theorem Q_half_not_isWeaklyNArySPrimary_S_ex_3_2 :
    ¬ @IsWeaklyNArySPrimary _ 2 3 unitIntervalMN Q_half S_ex_3_2 :=
  fun h ↦ not_disjoint_Q_half_S_ex_3_2
    (@IsWeaklyNArySPrimary.disjoint _ 2 3 unitIntervalMN Q_half S_ex_3_2 h)

/-- `Q_half` is not strictly weakly `3`-ary `S_ex_3_2`-primary in `unitIntervalMN`. -/
theorem Q_half_not_isStrictWeaklyNArySPrimary_S_ex_3_2 :
    ¬ @IsStrictWeaklyNArySPrimary _ 2 3 unitIntervalMN Q_half S_ex_3_2 :=
  fun h ↦ not_disjoint_Q_half_S_ex_3_2
    (@IsStrictWeaklyNArySPrimary.disjoint _ 2 3 unitIntervalMN Q_half S_ex_3_2 h)

end Example32

/-! ### Section 2: Existential $n \ge 3$ Counterexamples to Theorem 3.8 -/

section Theorem38

/-- For `m ≥ 2` and `n ≥ 3`, in `DiscreteMN ℤ m n` with `S = {1}`, the zero hyperideal is
strictly `n`-ary `{1}`-primary and `Q = principal ⟨6⟩` is weakly `n`-ary `{1}`-primary, yet
`Q.rad` is not `n`-ary `{1}`-prime. -/
theorem thm_3_8_counterexample_strict_primary_not_sprime_rad
    (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] (hn : 3 ≤ n) :
    let Q : MNHyperideal (DiscreteMN ℤ m n) := principal ⟨6⟩
    let S : Set (DiscreteMN ℤ m n) := {1}
    IsNAryMultiplicative S ∧
      (⊥ : MNHyperideal (DiscreteMN ℤ m n)).IsStrictNArySPrimary S ∧
      IsWeaklyNArySPrimary Q S ∧ ¬ Q.rad.IsNArySPrime S := by
  let Q : MNHyperideal (DiscreteMN ℤ m n) := principal ⟨6⟩
  let S : Set (DiscreteMN ℤ m n) := {1}
  have hdisj_bot : Disjoint ((⊥ : MNHyperideal (DiscreteMN ℤ m n)) : Set _) S := by
    rw [Set.disjoint_singleton_right, SetLike.mem_coe, mem_bot, DiscreteMN.ext_iff]
    simp
  have hbot : (⊥ : MNHyperideal (DiscreteMN ℤ m n)).IsStrictNArySPrimary S := by
    rw [isStrictNArySPrimary_iff_mulTwo]
    refine ⟨hdisj_bot, 1, Set.mem_singleton 1, fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
    rw [mulTwo_mk_discrete, mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at hab
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact Or.inl (by rw [one_mulTwo]; rfl)
    · exact Or.inr (le_rad ⊥ (by rw [one_mulTwo]; rfl))
  have hdisj_Q : Disjoint (Q : Set (DiscreteMN ℤ m n)) S := by
    rw [Set.disjoint_singleton_right, SetLike.mem_coe]
    change (⟨1⟩ : DiscreteMN ℤ m n) ∈ principal (⟨6⟩ : DiscreteMN ℤ m n) → False
    rw [mem_principal_mk_int_iff]
    rintro ⟨r, hr⟩
    omega
  have hQ : IsWeaklyNArySPrimary Q S := by
    rw [isWeaklyNArySPrimary_iff]
    refine ⟨hdisj_Q, 1, Set.mem_singleton 1, fun v _ hvQ ↦ ?_⟩
    have hv6 : (6 : ℤ) ∣ ∏ i : Fin n, (v i).val := by
      have hv' : (⟨∏ i : Fin n, (v i).val⟩ : DiscreteMN ℤ m n) ∈
          principal (⟨6⟩ : DiscreteMN ℤ m n) := by
        simpa [Q, DiscreteMN.hmul_apply] using hvQ
      exact (mem_principal_mk_int_iff 6 _).mp hv'
    obtain ⟨i₁, _, hi₁⟩ :=
      two_dvd_finset_prod_int Finset.univ (fun i ↦ (v i).val) (dvd_trans (by decide) hv6)
    obtain ⟨i₂, _, hi₂⟩ :=
      three_dvd_finset_prod_int Finset.univ (fun i ↦ (v i).val) (dvd_trans (by decide) hv6)
    obtain ⟨i₀, hi₀₁, hi₀₂⟩ := exists_fin_ne_two hn i₁ i₂
    refine ⟨i₀, Or.inr (le_rad Q ?_)⟩
    change hmul (Function.update v i₀ 1) ∈ principal (⟨6⟩ : DiscreteMN ℤ m n)
    rw [DiscreteMN.hmul_apply, mem_principal_mk_int_iff]
    by_cases h12 : i₁ = i₂
    · have hi6 : (6 : ℤ) ∣ (Function.update v i₀ 1 i₁).val := by
        rw [Function.update_of_ne hi₀₁]
        rcases hi₁ with ⟨a, ha⟩
        rcases h12 ▸ hi₂ with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      exact int_dvd_prod_of_dvd hi6
    · classical
      have hi₂_erase : i₂ ∈ (Finset.univ.erase i₁ : Finset (Fin n)) :=
        Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update v i₀ 1 j).val)
        (Finset.mem_univ i₁), ← Finset.mul_prod_erase (Finset.univ.erase i₁)
        (fun j ↦ (Function.update v i₀ 1 j).val) hi₂_erase, Function.update_of_ne hi₀₁,
        Function.update_of_ne hi₀₂]
      rcases hi₁ with ⟨a, ha⟩
      rcases hi₂ with ⟨b, hb⟩
      refine ⟨a * b * ∏ x ∈ (Finset.univ.erase i₁).erase i₂, (Function.update v i₀ 1 x).val, ?_⟩
      rw [ha, hb]
      ring
  refine ⟨singleton_one_isNAryMultiplicative, hbot, hQ, fun hsp ↦ ?_⟩
  obtain ⟨s, hs, h2⟩ := hsp.mulTwo_or_mulTwo
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hmul_mem : mulTwo (⟨2⟩ : DiscreteMN ℤ m n) ⟨3⟩ ∈ Q.rad := by
    refine le_rad Q ?_
    rw [mulTwo_mk_discrete]
    exact mem_principal_self _
  rcases h2 ⟨2⟩ ⟨3⟩ hmul_mem with h2' | h3'
  · rw [one_mulTwo, mem_rad_iff] at h2'
    obtain ⟨u, _, huQ⟩ := h2'
    rw [mpow_mk_discrete] at huQ
    have h6 : (6 : ℤ) ∣ (2 : ℤ) ^ u := (mem_principal_mk_int_iff 6 _).mp huQ
    exact two_pow_not_three_dvd u (dvd_trans (by decide) h6)
  · rw [one_mulTwo, mem_rad_iff] at h3'
    obtain ⟨u, _, huQ⟩ := h3'
    rw [mpow_mk_discrete] at huQ
    have h6 : (6 : ℤ) ∣ (3 : ℤ) ^ u := (mem_principal_mk_int_iff 6 _).mp huQ
    exact three_pow_not_two_dvd u (dvd_trans (by decide) h6)

/-- For `m ≥ 2` and `n ≥ 3`, in `DiscreteMN (ℤ × ℤ) m n` with `S = {1}`, the zero hyperideal
`⊥` is `n`-ary `{1}`-primary and strictly weakly `n`-ary `{1}`-primary, yet `⊥.rad` is not
`n`-ary `{1}`-prime. -/
theorem thm_3_8_counterexample_bot_sprimary_not_sprime_rad
    {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    let _ : CommKrasnerMNHyperring (DiscreteMN (ℤ × ℤ) m n) m n :=
      DiscreteMN.commKrasnerMNHyperringOfNsmul hm (by omega : 2 ≤ n) fun e he ↦ by
        rcases e with ⟨a, b⟩
        simp only [Prod.smul_mk, Prod.mk_eq_zero, nsmul_eq_mul] at he
        have hm0 : ((m - 1 : ℕ) : ℤ) ≠ 0 := by omega
        exact Prod.ext (mul_left_cancel₀ hm0 (by simpa using he.1))
          (mul_left_cancel₀ hm0 (by simpa using he.2))
    IsNAryMultiplicative ({1} : Set (DiscreteMN (ℤ × ℤ) m n)) ∧
      (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)).IsNArySPrimary {1} ∧
      IsStrictWeaklyNArySPrimary (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)) {1} ∧
      ¬ (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)).rad.IsNArySPrime {1} := by
  have hreg : ∀ e : ℤ × ℤ, (m - 1) • e = 0 → e = 0 := fun e he ↦ by
    rcases e with ⟨a, b⟩
    simp only [Prod.smul_mk, Prod.mk_eq_zero, nsmul_eq_mul] at he
    have hm0 : ((m - 1 : ℕ) : ℤ) ≠ 0 := by omega
    exact Prod.ext (mul_left_cancel₀ hm0 (by simpa using he.1))
      (mul_left_cancel₀ hm0 (by simpa using he.2))
  let _ : CommKrasnerMNHyperring (DiscreteMN (ℤ × ℤ) m n) m n :=
    DiscreteMN.commKrasnerMNHyperringOfNsmul hm (by omega : 2 ≤ n) hreg
  have hdisj :
      Disjoint ((⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)) : Set _)
        ({1} : Set (DiscreteMN (ℤ × ℤ) m n)) := by
    rw [Set.disjoint_singleton_right, SetLike.mem_coe, mem_bot, DiscreteMN.ext_iff]
    simp
  have hbot_prim : (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)).IsNArySPrimary {1} := by
    refine ⟨hdisj, 1, Set.mem_singleton 1, fun v hv ↦ ?_⟩
    rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at hv
    change (∏ i : Fin n, (v i).val) = (0, 0) at hv
    have h1 : (∏ i : Fin n, (v i).val.1) = 0 := by
      have := congrArg Prod.fst hv
      simpa [Prod.fst_prod] using this
    have h2 : (∏ i : Fin n, (v i).val.2) = 0 := by
      have := congrArg Prod.snd hv
      simpa [Prod.snd_prod] using this
    obtain ⟨i₁, _, hi₁⟩ := Finset.prod_eq_zero_iff.mp h1
    obtain ⟨i₂, _, hi₂⟩ := Finset.prod_eq_zero_iff.mp h2
    obtain ⟨i₀, hi₀₁, hi₀₂⟩ := exists_fin_ne_two hn i₁ i₂
    refine ⟨i₀, Or.inr (le_rad ⊥ ?_)⟩
    rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero]
    change (∏ j : Fin n, (Function.update v i₀ 1 j).val) = (0, 0)
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₁)
        (by rw [Function.update_of_ne hi₀₁]; exact hi₁)
    · rw [Prod.snd_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₂)
        (by rw [Function.update_of_ne hi₀₂]; exact hi₂)
  have hbot_strict :
      IsStrictWeaklyNArySPrimary (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)) {1} :=
    isStrictWeaklyNArySPrimary_iff.mpr
      ⟨hdisj, 1, Set.mem_singleton 1, fun _ ha0 haQ _ ↦ absurd (mem_bot.mp haQ) ha0⟩
  refine ⟨singleton_one_isNAryMultiplicative, hbot_prim, hbot_strict, fun hsp ↦ ?_⟩
  obtain ⟨s, hs, h2⟩ := hsp.mulTwo_or_mulTwo
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hmul_mem :
      mulTwo (⟨(1, 0)⟩ : DiscreteMN (ℤ × ℤ) m n) ⟨(0, 1)⟩ ∈
        (⊥ : MNHyperideal (DiscreteMN (ℤ × ℤ) m n)).rad := by
    refine le_rad ⊥ ?_
    rw [mulTwo_mk_ofNsmul hm (by omega : 2 ≤ n) hreg, mem_bot, DiscreteMN.ext_iff]
    simp
  rcases h2 ⟨(1, 0)⟩ ⟨(0, 1)⟩ hmul_mem with h10 | h01
  · rw [one_mulTwo, mem_rad_iff] at h10
    obtain ⟨u, hu, hu0⟩ := h10
    rw [mpow_mk_ofNsmul hm (by omega : 2 ≤ n) hreg, mem_bot, DiscreteMN.ext_iff,
      DiscreteMN.val_zero] at hu0
    have hfst := congrArg Prod.fst hu0
    simp at hfst
  · rw [one_mulTwo, mem_rad_iff] at h01
    obtain ⟨u, hu, hu0⟩ := h01
    rw [mpow_mk_ofNsmul hm (by omega : 2 ≤ n) hreg, mem_bot, DiscreteMN.ext_iff,
      DiscreteMN.val_zero] at hu0
    have hsnd := congrArg Prod.snd hu0
    simp at hsnd

end Theorem38

/-! ### Section 3: Counterexample to Theorem 3.13(ii) -/

section Theorem313

private lemma poly_prod_coeff_zero {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) :
    (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.mul_coeff_zero, ih]

private lemma poly_mul_coeff_one {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

private lemma discreteMN_mulTwo_val {R : Type*} {m n : ℕ} [CommRing R] [IsAddTorsionFree R]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (x y : DiscreteMN R m n) :
    (mulTwo x y).val = x.val * y.val := by
  rcases x with ⟨a⟩
  rcases y with ⟨b⟩
  rw [mulTwo_mk_discrete]

private lemma discreteMN_haddTwo_mem_iff {R : Type*} {m n : ℕ} [CommRing R]
    [IsAddTorsionFree R] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (a b z : DiscreteMN R m n) :
    z ∈ haddTwo a b ↔ z = ⟨a.val + b.val⟩ := by
  rw [haddTwo_def, DiscreteMN.hadd_apply, Set.mem_singleton_iff,
    DiscreteMN.ext_iff, DiscreteMN.ext_iff]
  have hm : 2 ≤ m := Fact.out
  have hm2 : m = 2 + (m - 2) := by omega
  let g : Fin m → R := fun i ↦ (NAry.twoSlot m a b 0 i).val
  have hsum : (∑ i : Fin m, g i) = a.val + b.val := by
    rw [← Equiv.sum_comp (finCongr hm2).symm g, Fin.sum_univ_add, Fin.sum_univ_two]
    have h0 : g ((finCongr hm2).symm (Fin.castAdd (m - 2) 0)) = a.val := by
      simp [g, NAry.twoSlot_apply]
    have h1 : g ((finCongr hm2).symm (Fin.castAdd (m - 2) 1)) = b.val := by
      simp [g, NAry.twoSlot_apply]
    have htail : (∑ r : Fin (m - 2), g ((finCongr hm2).symm (Fin.natAdd 2 r))) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      dsimp only [g]; rw [NAry.twoSlot_apply]
      split_ifs with h1' h2'
      · exfalso; simp at h1'
      · exfalso; simp at h2'; omega
      · rfl
    rw [h0, h1, htail, add_zero]
  change z.val = ∑ i : Fin m, g i ↔ z.val = a.val + b.val
  rw [hsum]

/-- The hyperideal `(x ^ 2, x * y)` in `DiscreteMN (Polynomial (Polynomial ℚ)) m n`, consisting
of polynomials `f` in `x` over `ℚ[y]` with `f.coeff 0 = 0` and `(f.coeff 1).eval 0 = 0`. -/
noncomputable def Q_x2_xy (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    MNHyperideal (DiscreteMN (Polynomial (Polynomial ℚ)) m n) :=
  ofHaddTwo {f | f.val.coeff 0 = 0 ∧ (f.val.coeff 1).eval 0 = 0}
    (by simp)
    (fun {a b} ha hb z hz ↦ by
      rw [discreteMN_haddTwo_mem_iff] at hz
      subst hz
      exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
    (fun {a} ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩)
    (fun r {a} ha ↦ by
      change (mulTwo r a).val.coeff 0 = 0 ∧ ((mulTwo r a).val.coeff 1).eval 0 = 0
      rw [discreteMN_mulTwo_val]
      refine ⟨by simp [ha.1], ?_⟩
      simp [poly_mul_coeff_one, ha.1, ha.2])

/-- Membership characterization for `Q_x2_xy`. -/
@[simp, grind =] theorem mem_Q_x2_xy_iff (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (f : DiscreteMN (Polynomial (Polynomial ℚ)) m n) :
    f ∈ Q_x2_xy m n ↔ f.val.coeff 0 = 0 ∧ (f.val.coeff 1).eval 0 = 0 := by
  unfold Q_x2_xy; rfl

/-- Definitional unfolding of `Q_x2_xy`. -/
theorem Q_x2_xy_def (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    (Q_x2_xy m n : Set (DiscreteMN (Polynomial (Polynomial ℚ)) m n)) =
      {f | f.val.coeff 0 = 0 ∧ (f.val.coeff 1).eval 0 = 0} :=
  Set.ext fun f ↦ mem_Q_x2_xy_iff m n f

/-- For `m ≥ 2` and `n ≥ 2`, in `DiscreteMN (Polynomial (Polynomial ℚ)) m n`, with
`Q = Q_x2_xy m n`, `S₁ = {1}`, and `S₂ = {C (X ^ k) | k : ℕ}`, all localization hypotheses hold
and `Q` is `n`-ary primary, `n`-ary `S₁`-primary, and weakly `n`-ary `S₁`-primary, yet the
contraction of `S₂⁻¹ Q` strictly contains `(Q.colon s) ∪ 0_{S₂}` at `⟨X⟩` for every `s ∈ S₁`. -/
theorem thm_3_13_ii_counterexample (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    let Q := Q_x2_xy m n
    let S₁ : Set (DiscreteMN (Polynomial (Polynomial ℚ)) m n) := {1}
    let S₂ : Set (DiscreteMN (Polynomial (Polynomial ℚ)) m n) :=
      {z | ∃ k : ℕ, z.val = Polynomial.C (Polynomial.X ^ k)}
    ∃ (hS₂ : IsNAryMultiplicative S₂)
      (h1₂ : (1 : DiscreteMN (Polynomial (Polynomial ℚ)) m n) ∈ S₂),
      let _ : IsLocalizableZeroUnique S₂ := isLocalizableZeroUnique_of_finiteHyperAdd hS₂ h1₂
      S₁ ⊆ S₂ ∧ IsNAryMultiplicative S₁ ∧
        (1 : DiscreteMN (Polynomial (Polynomial ℚ)) m n) ∈ S₁ ∧
        Disjoint (Q : Set _) S₂ ∧ Q.IsNAryPrimary ∧ Q.IsNArySPrimary S₁ ∧
        IsWeaklyNArySPrimary Q S₁ ∧
        ¬ ∃ s ∈ S₁,
          ((MNHyperideal.map (LocalizationMN.mkHom hS₂ h1₂) Q).comap
              (LocalizationMN.mkHom hS₂ h1₂) :
            Set (DiscreteMN (Polynomial (Polynomial ℚ)) m n)) =
            (Q.colon s : Set _) ∪ {x | ∃ t ∈ S₂, mulTwo t x = 0} := by
  let Q := Q_x2_xy m n
  let S₁ : Set (DiscreteMN (Polynomial (Polynomial ℚ)) m n) := {1}
  let S₂ : Set (DiscreteMN (Polynomial (Polynomial ℚ)) m n) :=
    {z | ∃ k : ℕ, z.val = Polynomial.C (Polynomial.X ^ k)}
  have hS₂ : IsNAryMultiplicative S₂ := by
    refine ⟨⟨1, 0, by simp⟩, fun v hv ↦ ?_⟩
    choose k hk using hv
    refine ⟨∑ i : Fin n, k i, ?_⟩
    rw [DiscreteMN.hmul_apply]
    change (∏ i : Fin n, (v i).val) = Polynomial.C (Polynomial.X ^ ∑ i : Fin n, k i)
    simp_rw [hk, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have h1₂ : (1 : DiscreteMN (Polynomial (Polynomial ℚ)) m n) ∈ S₂ := ⟨0, by simp⟩
  have hsub : S₁ ⊆ S₂ := fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸ h1₂
  have hdisj₂ : Disjoint (Q : Set _) S₂ := by
    rw [Set.disjoint_left]
    rintro z hz ⟨k, hzk⟩
    rw [SetLike.mem_coe, mem_Q_x2_xy_iff, hzk, Polynomial.coeff_C_zero] at hz
    exact pow_ne_zero k Polynomial.X_ne_zero hz.1
  have hdisj₁ : Disjoint (Q : Set _) S₁ := hdisj₂.mono_right hsub
  have hQne : Q ≠ ⊤ := fun htop ↦
    Set.disjoint_left.mp hdisj₁ (htop ▸ mem_top (1 : _)) rfl
  have hQprim : Q.IsNAryPrimary := by
    refine ⟨hQne, fun v hvQ ↦ ?_⟩
    rw [mem_Q_x2_xy_iff, DiscreteMN.hmul_apply] at hvQ
    have hprod0 : (∏ i : Fin n, (v i).val.coeff 0) = 0 := by
      simpa [poly_prod_coeff_zero] using hvQ.1
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hn : 2 ≤ n := Fact.out
    have hcard : ({i₀} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_singleton, Finset.card_fin]; omega
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hne : i₀ ≠ i₁ := fun h ↦ hi₁ (by simp [h])
    refine ⟨i₁, Or.inr (mem_rad_iff.mpr ⟨2, by omega, ?_⟩)⟩
    let p : DiscreteMN (Polynomial (Polynomial ℚ)) m n := hmul (Function.update v i₁ 1)
    have hp0 : p.val.coeff 0 = 0 := by
      change (hmul (Function.update v i₁ 1)).val.coeff 0 = 0
      rw [DiscreteMN.hmul_apply]
      change (∏ j : Fin n, (Function.update v i₁ 1 j).val).coeff 0 = 0
      rw [poly_prod_coeff_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [Function.update_of_ne hne]; exact hi₀)
    have hp2 : mpow p 2 = ⟨p.val ^ 2⟩ := by
      rw [← mpow_mk_discrete p.val 2]
    rw [hp2, mem_Q_x2_xy_iff, pow_two]
    refine ⟨by simp [hp0], ?_⟩
    simp [poly_mul_coeff_one, hp0]
  have hQsprim : Q.IsNArySPrimary S₁ :=
    ⟨hdisj₁, 1, rfl, fun v hvQ ↦
      let ⟨i, hi⟩ := hQprim.2 v hvQ
      ⟨i, hi.imp (fun h ↦ by rwa [one_mulTwo]) id⟩⟩
  refine ⟨hS₂, h1₂, hsub, singleton_one_isNAryMultiplicative, rfl, hdisj₂, hQprim, hQsprim,
    MNHyperideal.IsNArySPrimary.isWeaklyNArySPrimary hQsprim, ?_⟩
  rintro ⟨s, hs, heq⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs
  let _ : IsLocalizableZeroUnique S₂ := isLocalizableZeroUnique_of_finiteHyperAdd hS₂ h1₂
  let x₀ : DiscreteMN (Polynomial (Polynomial ℚ)) m n := ⟨Polynomial.X⟩
  have hx₀_comap :
      x₀ ∈ (MNHyperideal.map (LocalizationMN.mkHom hS₂ h1₂) Q).comap
        (LocalizationMN.mkHom hS₂ h1₂) := by
    rw [LocalizationMN.mem_comap_map_mkHom_iff]
    refine ⟨⟨Polynomial.C Polynomial.X⟩, ⟨1, by simp⟩, ?_⟩
    rw [mulTwo_mk_discrete, mem_Q_x2_xy_iff]
    refine ⟨by simp, ?_⟩
    simp [poly_mul_coeff_one]
  have hx₀_mem : x₀ ∈ (Q.colon (1 : _) : Set _) ∪ {x | ∃ t ∈ S₂, mulTwo t x = 0} :=
    heq ▸ hx₀_comap
  rcases hx₀_mem with hx₀_colon | ⟨t, ⟨k, hk⟩, htx₀⟩
  · rw [SetLike.mem_coe, mem_colon_iff, mulTwo_one, mem_Q_x2_xy_iff] at hx₀_colon
    simp [x₀] at hx₀_colon
  · have hmul0 : (Polynomial.C (Polynomial.X ^ k) * Polynomial.X :
        Polynomial (Polynomial ℚ)) = 0 := by
      have := congrArg DiscreteMN.val htx₀
      rw [discreteMN_mulTwo_val, hk, DiscreteMN.val_zero] at this
      exact this
    rcases mul_eq_zero.mp hmul0 with hC | hX
    · exact pow_ne_zero k Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp hC)
    · exact Polynomial.X_ne_zero hX

end Theorem313

/-! ### Section 4: Existential $n \ge 3$ Counterexamples to Theorems 3.16 and 3.17 -/

section Theorems316And317

/-- For `m ≥ 2` and `n ≥ 3`, in `DiscreteMN ℤ m n × DiscreteMN ℤ m n` with
`Q₁ = principal ⟨2⟩`, `Q₂ = principal ⟨3⟩`, and `S₁ = S₂ = {1}`, both factors are nonzero and
disjoint from `S₁, S₂`, and `Q₁.prod Q₂` is `n`-ary `(S₁ ×ˢ S₂)`-primary and weakly `n`-ary
`(S₁ ×ˢ S₂)`-primary. -/
theorem thm_3_16_counterexample
    (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] (hn : 3 ≤ n) :
    let Q₁ : MNHyperideal (DiscreteMN ℤ m n) := principal ⟨2⟩
    let Q₂ : MNHyperideal (DiscreteMN ℤ m n) := principal ⟨3⟩
    let S₁ : Set (DiscreteMN ℤ m n) := {1}
    let S₂ : Set (DiscreteMN ℤ m n) := {1}
    Q₁ ≠ ⊥ ∧ Q₂ ≠ ⊥ ∧ IsNAryMultiplicative S₁ ∧ IsNAryMultiplicative S₂ ∧
      (Q₁.prod Q₂).IsNArySPrimary (S₁ ×ˢ S₂) ∧
      IsWeaklyNArySPrimary (Q₁.prod Q₂) (S₁ ×ˢ S₂) ∧
      Disjoint (Q₁ : Set _) S₁ ∧ Disjoint (Q₂ : Set _) S₂ := by
  let Q₁ : MNHyperideal (DiscreteMN ℤ m n) := principal ⟨2⟩
  let Q₂ : MNHyperideal (DiscreteMN ℤ m n) := principal ⟨3⟩
  let S₁ : Set (DiscreteMN ℤ m n) := {1}
  let S₂ : Set (DiscreteMN ℤ m n) := {1}
  have hQ₁ne : Q₁ ≠ ⊥ := fun hbot ↦ by
    have h2 : (⟨2⟩ : DiscreteMN ℤ m n) ∈ (⊥ : MNHyperideal (DiscreteMN ℤ m n)) :=
      hbot ▸ mem_principal_self _
    rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at h2
    simp at h2
  have hQ₂ne : Q₂ ≠ ⊥ := fun hbot ↦ by
    have h3 : (⟨3⟩ : DiscreteMN ℤ m n) ∈ (⊥ : MNHyperideal (DiscreteMN ℤ m n)) :=
      hbot ▸ mem_principal_self _
    rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at h3
    simp at h3
  have hdisj₁ : Disjoint (Q₁ : Set _) S₁ := by
    rw [Set.disjoint_singleton_right, SetLike.mem_coe]
    change (⟨1⟩ : DiscreteMN ℤ m n) ∈ principal (⟨2⟩ : DiscreteMN ℤ m n) → False
    rw [mem_principal_mk_int_iff]
    rintro ⟨r, hr⟩
    omega
  have hdisj₂ : Disjoint (Q₂ : Set _) S₂ := by
    rw [Set.disjoint_singleton_right, SetLike.mem_coe]
    change (⟨1⟩ : DiscreteMN ℤ m n) ∈ principal (⟨3⟩ : DiscreteMN ℤ m n) → False
    rw [mem_principal_mk_int_iff]
    rintro ⟨r, hr⟩
    omega
  have hdisj_prod : Disjoint ((Q₁.prod Q₂ : MNHyperideal _) : Set _) (S₁ ×ˢ S₂) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hxy ⟨hx, hy⟩
    exact Set.disjoint_left.mp hdisj₁ ((mem_prod Q₁ Q₂ (x, y)).mp hxy).1 hx
  have hprim : (Q₁.prod Q₂).IsNArySPrimary (S₁ ×ˢ S₂) := by
    refine ⟨hdisj_prod, (1, 1), ⟨rfl, rfl⟩, fun v hvQ ↦ ?_⟩
    rw [mem_prod, hmul_prod] at hvQ
    have hv1 : (2 : ℤ) ∣ ∏ i : Fin n, (v i).1.val := by
      have : (⟨∏ i : Fin n, (v i).1.val⟩ : DiscreteMN ℤ m n) ∈ Q₁ := by
        simpa [DiscreteMN.hmul_apply] using hvQ.1
      exact (mem_principal_mk_int_iff 2 _).mp this
    have hv2 : (3 : ℤ) ∣ ∏ i : Fin n, (v i).2.val := by
      have : (⟨∏ i : Fin n, (v i).2.val⟩ : DiscreteMN ℤ m n) ∈ Q₂ := by
        simpa [DiscreteMN.hmul_apply] using hvQ.2
      exact (mem_principal_mk_int_iff 3 _).mp this
    obtain ⟨i₁, _, hi₁⟩ := two_dvd_finset_prod_int Finset.univ (fun i ↦ (v i).1.val) hv1
    obtain ⟨i₂, _, hi₂⟩ := three_dvd_finset_prod_int Finset.univ (fun i ↦ (v i).2.val) hv2
    obtain ⟨i₀, hi₀₁, hi₀₂⟩ := exists_fin_ne_two hn i₁ i₂
    refine ⟨i₀, Or.inr (le_rad (Q₁.prod Q₂) ?_)⟩
    rw [mem_prod, hmul_prod]
    refine ⟨?_, ?_⟩
    · change hmul (fun i ↦ (Function.update v i₀ (1, 1) i).1) ∈ principal (⟨2⟩ : DiscreteMN ℤ m n)
      rw [DiscreteMN.hmul_apply, mem_principal_mk_int_iff]
      exact int_dvd_prod_of_dvd (by rw [Function.update_of_ne hi₀₁]; exact hi₁)
    · change hmul (fun i ↦ (Function.update v i₀ (1, 1) i).2) ∈ principal (⟨3⟩ : DiscreteMN ℤ m n)
      rw [DiscreteMN.hmul_apply, mem_principal_mk_int_iff]
      exact int_dvd_prod_of_dvd (by rw [Function.update_of_ne hi₀₂]; exact hi₂)
  refine ⟨hQ₁ne, hQ₂ne, singleton_one_isNAryMultiplicative, singleton_one_isNAryMultiplicative,
    hprim, MNHyperideal.IsNArySPrimary.isWeaklyNArySPrimary hprim, hdisj₁, hdisj₂⟩

/-- For `m ≥ 2`, `k ≥ 2`, and `n ≥ k + 1`, in `Fin k → DiscreteMN ℤ m n` with
`Qs _ = principal ⟨2⟩` and `Ss _ = {1}`, every factor is nonzero and disjoint from `Ss j`, and
`MNHyperideal.pi Qs` is `n`-ary `(Set.pi Set.univ Ss)`-primary and weakly `n`-ary
`(Set.pi Set.univ Ss)`-primary. -/
theorem thm_3_17_counterexample
    (m n : ℕ) {k : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    let Qs : Fin k → MNHyperideal (DiscreteMN ℤ m n) := fun _ ↦ principal ⟨2⟩
    let Ss : Fin k → Set (DiscreteMN ℤ m n) := fun _ ↦ {1}
    (∀ j, Qs j ≠ ⊥) ∧ (∀ j, IsNAryMultiplicative (Ss j)) ∧
      (MNHyperideal.pi Qs).IsNArySPrimary (Set.pi Set.univ Ss) ∧
      IsWeaklyNArySPrimary (MNHyperideal.pi Qs) (Set.pi Set.univ Ss) ∧
      ∀ j : Fin k, Disjoint (Qs j : Set _) (Ss j) := by
  let Qs : Fin k → MNHyperideal (DiscreteMN ℤ m n) := fun _ ↦ principal ⟨2⟩
  let Ss : Fin k → Set (DiscreteMN ℤ m n) := fun _ ↦ {1}
  have hQne : ∀ j, Qs j ≠ ⊥ := fun j hbot ↦ by
    have h2 : (⟨2⟩ : DiscreteMN ℤ m n) ∈ (⊥ : MNHyperideal (DiscreteMN ℤ m n)) :=
      hbot ▸ mem_principal_self _
    rw [mem_bot, DiscreteMN.ext_iff, DiscreteMN.val_zero] at h2
    simp at h2
  have hdisj_j : ∀ j, Disjoint (Qs j : Set _) (Ss j) := fun j ↦ by
    rw [Set.disjoint_singleton_right, SetLike.mem_coe]
    change (⟨1⟩ : DiscreteMN ℤ m n) ∈ principal (⟨2⟩ : DiscreteMN ℤ m n) → False
    rw [mem_principal_mk_int_iff]
    rintro ⟨r, hr⟩
    omega
  have hdisj_pi :
      Disjoint ((MNHyperideal.pi Qs : MNHyperideal _) : Set _) (Set.pi Set.univ Ss) := by
    rw [Set.disjoint_left]
    intro x hxQ hxS
    have j0 : Fin k := ⟨0, by omega⟩
    exact Set.disjoint_left.mp (hdisj_j j0) ((mem_pi Qs x).mp hxQ j0) (hxS j0 (Set.mem_univ j0))
  have hprim : (MNHyperideal.pi Qs).IsNArySPrimary (Set.pi Set.univ Ss) := by
    refine ⟨hdisj_pi, 1, fun j _ ↦ rfl, fun v hvQ ↦ ?_⟩
    have hv_dvd : ∀ j : Fin k, ∃ i : Fin n, (2 : ℤ) ∣ (v i j).val := fun j ↦ by
      have hmem : (⟨∏ i : Fin n, (v i j).val⟩ : DiscreteMN ℤ m n) ∈ principal ⟨2⟩ := by
        have hvj := (mem_pi Qs (hmul v)).mp hvQ j
        rw [hmul_pi, DiscreteMN.hmul_apply] at hvj
        exact hvj
      obtain ⟨i, _, hi⟩ :=
        two_dvd_finset_prod_int Finset.univ (fun i ↦ (v i j).val)
          ((mem_principal_mk_int_iff 2 _).mp hmem)
      exact ⟨i, hi⟩
    choose idx hidx using hv_dvd
    have hcard :
        (Finset.univ.image idx : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      have hle : (Finset.univ.image idx : Finset (Fin n)).card ≤ k := by
        simpa [Finset.card_fin] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
          (f := idx))
      rw [Finset.card_fin]
      omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hne : ∀ j : Fin k, idx j ≠ i₀ := fun j h ↦
      hi₀ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
    refine ⟨i₀, Or.inr (le_rad (MNHyperideal.pi Qs) ?_)⟩
    rw [mem_pi]
    intro j
    rw [hmul_pi]
    change hmul (fun i ↦ Function.update v i₀ 1 i j) ∈ principal (⟨2⟩ : DiscreteMN ℤ m n)
    rw [DiscreteMN.hmul_apply, mem_principal_mk_int_iff]
    exact int_dvd_prod_of_dvd (by rw [Function.update_of_ne (hne j)]; exact hidx j)
  refine ⟨hQne, fun _ ↦ singleton_one_isNAryMultiplicative, hprim,
    MNHyperideal.IsNArySPrimary.isWeaklyNArySPrimary hprim, hdisj_j⟩

end Theorems316And317

/-! ### Section 5: Localization Zero-Uniqueness Necessity (`m = 3`, char `2`) -/

section LocalizationNecessity

private structure F4 where
  fst : ZMod 2
  snd : ZMod 2
  deriving DecidableEq

private lemma f4_ext {x y : F4} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

private instance instZeroF4 : Zero F4 := ⟨⟨0, 0⟩⟩
private instance instOneF4 : One F4 := ⟨⟨1, 0⟩⟩
private instance instAddF4 : Add F4 := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance instNegF4 : Neg F4 := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
private instance instSubF4 : Sub F4 := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance instMulF4 : Mul F4 :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + x.snd * y.snd, x.fst * y.snd + x.snd * y.fst + x.snd * y.snd⟩⟩
private instance instNatCastF4 : NatCast F4 := ⟨fun n ↦ ⟨(n : ZMod 2), 0⟩⟩
private instance instIntCastF4 : IntCast F4 := ⟨fun z ↦ ⟨(z : ZMod 2), 0⟩⟩

private lemma f4_zero_def : (0 : F4) = ⟨0, 0⟩ := rfl
private lemma f4_one_def : (1 : F4) = ⟨1, 0⟩ := rfl
private lemma f4_add_def (x y : F4) : x + y = ⟨x.fst + y.fst, x.snd + y.snd⟩ := rfl
private lemma f4_neg_def (x : F4) : -x = ⟨-x.fst, -x.snd⟩ := rfl
private lemma f4_sub_def (x y : F4) : x - y = ⟨x.fst - y.fst, x.snd - y.snd⟩ := rfl
private lemma f4_mul_def (x y : F4) :
    x * y = ⟨x.fst * y.fst + x.snd * y.snd, x.fst * y.snd + x.snd * y.fst + x.snd * y.snd⟩ :=
  rfl
private lemma f4_natCast_def (n : ℕ) : (n : F4) = ⟨(n : ZMod 2), 0⟩ := rfl
private lemma f4_intCast_def (z : ℤ) : (z : F4) = ⟨(z : ZMod 2), 0⟩ := rfl

private instance instCommRingF4 : CommRing F4 where
  zero := Zero.zero
  one := One.one
  add := Add.add
  neg := Neg.neg
  sub := Sub.sub
  mul := Mul.mul
  natCast := NatCast.natCast
  intCast := IntCast.intCast
  add_assoc := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp only [f4_add_def]; apply f4_ext <;> ring
  zero_add := by rintro ⟨_, _⟩; simp only [f4_add_def, f4_zero_def]; apply f4_ext <;> ring
  add_zero := by rintro ⟨_, _⟩; simp only [f4_add_def, f4_zero_def]; apply f4_ext <;> ring
  nsmul := nsmulRec
  nsmul_zero := fun _ ↦ rfl
  nsmul_succ := fun _ _ ↦ rfl
  add_comm := by rintro ⟨_, _⟩ ⟨_, _⟩; simp only [f4_add_def]; apply f4_ext <;> ring
  neg_add_cancel := by
    rintro ⟨_, _⟩; simp only [f4_add_def, f4_neg_def, f4_zero_def]; apply f4_ext <;> ring
  sub_eq_add_neg := by
    rintro ⟨_, _⟩ ⟨_, _⟩; simp only [f4_sub_def, f4_add_def, f4_neg_def]; apply f4_ext <;> ring
  zsmul := zsmulRec
  zsmul_zero' := fun _ ↦ rfl
  zsmul_succ' := fun _ _ ↦ rfl
  zsmul_neg' := fun _ _ ↦ rfl
  mul_assoc := by rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp only [f4_mul_def]; apply f4_ext <;> ring
  zero_mul := by rintro ⟨_, _⟩; simp only [f4_mul_def, f4_zero_def]; apply f4_ext <;> ring
  mul_zero := by rintro ⟨_, _⟩; simp only [f4_mul_def, f4_zero_def]; apply f4_ext <;> ring
  one_mul := by rintro ⟨_, _⟩; simp only [f4_mul_def, f4_one_def]; apply f4_ext <;> ring
  mul_one := by rintro ⟨_, _⟩; simp only [f4_mul_def, f4_one_def]; apply f4_ext <;> ring
  npow := npowRec
  npow_zero := fun _ ↦ rfl
  npow_succ := fun _ _ ↦ rfl
  natCast_zero := by simp only [f4_natCast_def, f4_zero_def]; apply f4_ext <;> simp
  natCast_succ n := by
    simp only [f4_natCast_def, f4_add_def, f4_one_def]; apply f4_ext <;> simp
  intCast_ofNat n := by simp only [f4_intCast_def, f4_natCast_def]; apply f4_ext <;> simp
  intCast_negSucc n := by
    simp only [f4_intCast_def, f4_neg_def, f4_natCast_def]; apply f4_ext <;> simp
  left_distrib := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp only [f4_mul_def, f4_add_def]; apply f4_ext <;> ring
  right_distrib := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩; simp only [f4_mul_def, f4_add_def]; apply f4_ext <;> ring
  mul_comm := by rintro ⟨_, _⟩ ⟨_, _⟩; simp only [f4_mul_def]; apply f4_ext <;> ring

private def f4Omega : F4 := ⟨0, 1⟩

private lemma f4_one_ne_zero : (1 : F4) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := congrArg F4.fst h
  revert h1; decide

private lemma f4_add_self (x : F4) : x + x = 0 := by
  rcases x with ⟨a, b⟩
  apply f4_ext
  · change a + a = 0; revert a; decide
  · change b + b = 0; revert b; decide

private lemma f4_omega_mul : f4Omega * (f4Omega + 1) = 1 := by
  apply f4_ext <;> decide

private lemma f4_one_add_omega_ne_zero : (1 : F4) + f4Omega ≠ 0 := by
  intro h
  have h2 : (1 : ZMod 2) = 0 := congrArg F4.snd h
  revert h2; decide

private lemma f4_mul_ne_zero {x y : F4} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  intro h
  have h1 : a * c + b * d = 0 := congrArg F4.fst h
  have h2 : a * d + b * c + b * d = 0 := congrArg F4.snd h
  have hchk : ∀ a b c d : ZMod 2,
      ¬ (a = 0 ∧ b = 0) → ¬ (c = 0 ∧ d = 0) →
      a * c + b * d = 0 → a * d + b * c + b * d = 0 → False := by decide
  exact hchk a b c d (fun ⟨ha, hb⟩ ↦ hx (f4_ext ha hb))
    (fun ⟨hc, hd⟩ ↦ hy (f4_ext hc hd)) h1 h2

private abbrev SeqF4 := ℕ → F4

private def finSupportUnits : Subgroup SeqF4ˣ where
  carrier := {g : SeqF4ˣ | {k : ℕ | (g : SeqF4) k ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine Set.Finite.subset (ha.union hb) fun k hk ↦ ?_
    change ((a : SeqF4) k) * ((b : SeqF4) k) ≠ 1 at hk
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
    exact hk (by rw [hnot.1, hnot.2, mul_one])
  inv_mem' {g} hg := by
    refine Set.Finite.subset hg fun k hk ↦ ?_
    intro hgk
    have hmul : ((g⁻¹ : SeqF4ˣ) : SeqF4) k * (g : SeqF4) k = 1 :=
      congrFun (congrArg Units.val (inv_mul_cancel g)) k
    rw [hgk, mul_one] at hmul
    exact hk hmul

private lemma hadd_self_eq_singleton_zero_imp (e : KrasnerQuotient finSupportUnits)
    (he : HyperAdd.hadd e e = {0}) : e = 0 := by
  rcases KrasnerQuotient.mk_surjective finSupportUnits e with ⟨r, rfl⟩
  by_cases hr0 : r = 0
  · rw [hr0, KrasnerQuotient.mk_zero]
  · exfalso
    have hex : ∃ k : ℕ, r k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hr0 (funext hall)
    obtain ⟨k, hk⟩ := hex
    let uVal : SeqF4 := Function.update 1 k f4Omega
    let uInv : SeqF4 := Function.update 1 k (f4Omega + 1)
    have huv : uVal * uInv = 1 := by
      ext j
      rcases eq_or_ne j k with rfl | hjk
      · simp [uVal, uInv, f4_omega_mul]
      · simp [uVal, uInv, hjk]
    have hvu : uInv * uVal = 1 := by rw [mul_comm]; exact huv
    let u : SeqF4ˣ := ⟨uVal, uInv, huv, hvu⟩
    have hu : u ∈ finSupportUnits := by
      refine (Set.finite_singleton k).subset fun j hj ↦ ?_
      change uVal j ≠ 1 at hj
      rw [Set.mem_singleton_iff]
      by_contra hjk
      exact hj (by simp [uVal, hjk])
    have hmem : KrasnerQuotient.mk finSupportUnits (r * 1 + r * (u : SeqF4)) ∈
        HyperAdd.hadd (KrasnerQuotient.mk finSupportUnits r)
          (KrasnerQuotient.mk finSupportUnits r) := by
      rw [KrasnerQuotient.mem_hadd_mk_iff]
      exact ⟨1, finSupportUnits.one_mem, u, hu, rfl⟩
    rw [he, Set.mem_singleton_iff, KrasnerQuotient.mk_eq_zero_iff] at hmem
    have hval : (r * 1 + r * (u : SeqF4)) k = 0 := congrFun hmem k
    have hk_eq : (r * 1 + r * (u : SeqF4)) k = r k * ((1 : F4) + f4Omega) := by
      simp [u, uVal, mul_add]
    rw [hk_eq] at hval
    exact f4_mul_ne_zero hk f4_one_add_omega_ne_zero hval

private lemma hadd3_eq_haddSet {H : Type*} [HyperAdd H] (a b c : H) :
    haddRight (HyperAdd.hadd a b) c = haddSet (haddSet {a} {b}) {c} := by
  rw [← haddSet_singleton_right, ← haddSet_singleton_singleton]

private lemma biUnion_haddSet_right_left {H : Type*} [HyperAdd H] (A B C : Set H) :
    (⋃ y ∈ A, haddSet (haddSet {y} B) C) = haddSet (haddSet A B) C := by
  ext z
  simp only [Set.mem_iUnion, mem_haddSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hy, u, ⟨_, ha, b, hb, huy⟩, c, hc, hzu⟩ ↦
      ⟨u, ⟨y, hy, b, hb, ha ▸ huy⟩, c, hc, hzu⟩,
    fun ⟨u, ⟨y, hy, b, hb, huy⟩, c, hc, hzu⟩ ↦
      ⟨y, hy, u, ⟨y, rfl, b, hb, huy⟩, c, hc, hzu⟩⟩

private lemma biUnion_haddSet_right_right {H : Type*} [HyperAdd H] (A B C : Set H) :
    (⋃ y ∈ A, haddSet (haddSet B {y}) C) = haddSet (haddSet B A) C := by
  ext z
  simp only [Set.mem_iUnion, mem_haddSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨y, hy, u, ⟨b, hb, _, ha, huy⟩, c, hc, hzu⟩ ↦
      ⟨u, ⟨b, hb, y, hy, ha ▸ huy⟩, c, hc, hzu⟩,
    fun ⟨u, ⟨b, hb, y, hy, huy⟩, c, hc, hzu⟩ ↦
      ⟨y, hy, u, ⟨b, hb, y, rfl, huy⟩, c, hc, hzu⟩⟩

private lemma haddSet_singleton_right_eq_union {H : Type*} [HyperAdd H] (A B : Set H) :
    (⋃ y ∈ A, haddSet B {y}) = haddSet B A := by
  ext z
  simp only [Set.mem_iUnion, haddSet_singleton_right, mem_haddRight_iff, mem_haddSet_iff]
  exact ⟨fun ⟨y, hy, b, hb, hz⟩ ↦ ⟨b, hb, y, hy, hz⟩, fun ⟨b, hb, y, hy, hz⟩ ↦ ⟨y, hy, b, hb, hz⟩⟩

private lemma hadd3_swap01 {H : Type*} [AddCanonicalHypergroup H] (a b c : H) :
    haddRight (HyperAdd.hadd a b) c = haddRight (HyperAdd.hadd b a) c := by
  rw [AddCanonicalHypergroup.hadd_comm a b]

private lemma hadd3_swap12 {H : Type*} [AddCanonicalHypergroup H] (a b c : H) :
    haddRight (HyperAdd.hadd a b) c = haddRight (HyperAdd.hadd a c) b := by
  rw [← haddSet_singleton_right, ← haddSet_singleton_singleton a b,
    AddMartyHypergroup.haddSet_assoc, AddCanonicalHypergroup.haddSet_comm {b} {c},
    ← AddMartyHypergroup.haddSet_assoc, haddSet_singleton_singleton, haddSet_singleton_right]

private lemma hadd3_swap02 {H : Type*} [AddCanonicalHypergroup H] (a b c : H) :
    haddRight (HyperAdd.hadd a b) c = haddRight (HyperAdd.hadd c b) a := by
  rw [hadd3_swap01, hadd3_swap12, hadd3_swap01]

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma oneSlot3_rw {A : Type*} (a b : A) :
    NAry.oneSlot 3 a b 0 = a ∧ NAry.oneSlot 3 a b 1 = b ∧ NAry.oneSlot 3 a b 2 = b :=
  ⟨by simp, by simp, by simp⟩

private lemma twoSlot3_rw {A : Type*} (a b c : A) :
    NAry.twoSlot 3 a b c 0 = a ∧ NAry.twoSlot 3 a b c 1 = b ∧ NAry.twoSlot 3 a b c 2 = c :=
  ⟨by simp, by simp, by simp⟩

@[instance_reducible]
private def seqKrasnerThreeMN {n : ℕ} (hn : 2 ≤ n) :
    CommKrasnerMNHyperring (KrasnerQuotient finSupportUnits) 3 n :=
  let K := KrasnerQuotient finSupportUnits
  let hadd₃ : (Fin 3 → K) → Set K := fun v ↦ haddRight (HyperAdd.hadd (v 0) (v 1)) (v 2)
  let base : CommKrasnerMNHyperring K 2 n := CommKrasnerHyperring.toCommKrasnerMNHyperring K hn
  { toZero := KrasnerQuotient.instZero finSupportUnits
    toNeg := KrasnerQuotient.instNeg finSupportUnits
    toOne := KrasnerQuotient.instOne finSupportUnits
    hadd := hadd₃
    two_le_add := by omega
    hadd_nonempty := fun v ↦ by
      obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty (v 0) (v 1)
      obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty w (v 2)
      exact ⟨z, mem_haddRight_iff.mpr ⟨w, hw, hz⟩⟩
    hadd_assoc := fun i j _ v ↦ by
      have hslice : ∀ idx : Fin 3, NAry.hyperopAssocSlice idx hadd₃ v =
          haddSet (haddSet (haddSet (haddSet {v 0} {v 1}) {v 2}) {v 3}) {v 4} := fun idx ↦ by
        fin_cases idx
        · rw [NAry.hyperopAssocSlice_def]
          have h0 : (fun k : Fin 3 ↦ v ⟨0 + k.val, by omega⟩) = ![v 0, v 1, v 2] := by
            ext k; fin_cases k <;> rfl
          have hbody : ∀ y : K, hadd₃ (fun k : Fin 3 ↦
              if k.val < 0 then v ⟨k.val, by omega⟩
              else if k.val = 0 then y else v ⟨k.val + 3 - 1, by omega⟩) =
              haddSet (haddSet {y} {v 3}) {v 4} := fun y ↦ by
            have hfun : (fun k : Fin 3 ↦
                if k.val < 0 then v ⟨k.val, by omega⟩
                else if k.val = 0 then y else v ⟨k.val + 3 - 1, by omega⟩) = ![y, v 3, v 4] := by
              ext k; fin_cases k <;> rfl
            rw [hfun]; exact hadd3_eq_haddSet y (v 3) (v 4)
          simp_rw [h0, hbody, biUnion_haddSet_right_left]
          exact congrArg (fun S ↦ haddSet (haddSet S {v 3}) {v 4})
            (hadd3_eq_haddSet (v 0) (v 1) (v 2))
        · rw [NAry.hyperopAssocSlice_def]
          have h1 : (fun k : Fin 3 ↦ v ⟨1 + k.val, by omega⟩) = ![v 1, v 2, v 3] := by
            ext k; fin_cases k <;> rfl
          have hbody : ∀ y : K, hadd₃ (fun k : Fin 3 ↦
              if k.val < 1 then v ⟨k.val, by omega⟩
              else if k.val = 1 then y else v ⟨k.val + 3 - 1, by omega⟩) =
              haddSet (haddSet {v 0} {y}) {v 4} := fun y ↦ by
            have hfun : (fun k : Fin 3 ↦
                if k.val < 1 then v ⟨k.val, by omega⟩
                else if k.val = 1 then y else v ⟨k.val + 3 - 1, by omega⟩) = ![v 0, y, v 4] := by
              ext k; fin_cases k <;> rfl
            rw [hfun]; exact hadd3_eq_haddSet (v 0) y (v 4)
          simp_rw [h1, hbody, biUnion_haddSet_right_right]
          rw [show hadd₃ ![v 1, v 2, v 3] = haddSet (haddSet {v 1} {v 2}) {v 3} from
              hadd3_eq_haddSet (v 1) (v 2) (v 3),
            ← AddMartyHypergroup.haddSet_assoc {v 0} (haddSet {v 1} {v 2}) {v 3},
            ← AddMartyHypergroup.haddSet_assoc {v 0} {v 1} {v 2}]
        · rw [NAry.hyperopAssocSlice_def]
          have h2 : (fun k : Fin 3 ↦ v ⟨2 + k.val, by omega⟩) = ![v 2, v 3, v 4] := by
            ext k; fin_cases k <;> rfl
          have hbody : ∀ y : K, hadd₃ (fun k : Fin 3 ↦
              if k.val < 2 then v ⟨k.val, by omega⟩
              else if k.val = 2 then y else v ⟨k.val + 3 - 1, by omega⟩) =
              haddSet (haddSet {v 0} {v 1}) {y} := fun y ↦ by
            have hfun : (fun k : Fin 3 ↦
                if k.val < 2 then v ⟨k.val, by omega⟩
                else if k.val = 2 then y else v ⟨k.val + 3 - 1, by omega⟩) = ![v 0, v 1, y] := by
              ext k; fin_cases k <;> rfl
            rw [hfun]; exact hadd3_eq_haddSet (v 0) (v 1) y
          simp_rw [h2, hbody, haddSet_singleton_right_eq_union]
          rw [show hadd₃ ![v 2, v 3, v 4] = haddSet (haddSet {v 2} {v 3}) {v 4} from
              hadd3_eq_haddSet (v 2) (v 3) (v 4),
            ← AddMartyHypergroup.haddSet_assoc (haddSet {v 0} {v 1}) (haddSet {v 2} {v 3}) {v 4},
            ← AddMartyHypergroup.haddSet_assoc (haddSet {v 0} {v 1}) {v 2} {v 3}]
      exact (hslice i).trans (hslice j).symm
    hadd_comm := fun σ v ↦ by
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
      have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
      dsimp only [hadd₃, Function.comp_apply]
      rcases fin3_cases (σ 0) with h0 | h0 | h0 <;>
        rcases fin3_cases (σ 1) with h1 | h1 | h1 <;>
        rcases fin3_cases (σ 2) with h2 | h2 | h2 <;>
        simp only [h0, h1, h2] at h01 h02 h12 ⊢
      all_goals try first | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
      · exact hadd3_swap12 (v 0) (v 2) (v 1)
      · exact hadd3_swap01 (v 1) (v 0) (v 2)
      · rw [hadd3_swap12 (v 1) (v 2) (v 0), hadd3_swap01 (v 1) (v 0) (v 2)]
      · rw [hadd3_swap01 (v 2) (v 0) (v 1), hadd3_swap12 (v 0) (v 2) (v 1)]
      · exact hadd3_swap02 (v 2) (v 1) (v 0)
    hadd_zero := fun x ↦ by
      dsimp only [hadd₃]
      rw [(oneSlot3_rw x 0).1, (oneSlot3_rw x 0).2.1, (oneSlot3_rw x 0).2.2,
        Polygroup.hadd_zero, haddRight_singleton, Polygroup.hadd_zero]
    zero_unique := fun e he ↦ by
      have h0 := he 0
      dsimp only [hadd₃] at h0
      rw [(oneSlot3_rw (0 : K) e).1, (oneSlot3_rw (0 : K) e).2.1, (oneSlot3_rw (0 : K) e).2.2,
        Polygroup.zero_hadd, haddRight_singleton] at h0
      exact hadd_self_eq_singleton_zero_imp e h0
    zero_mem_hadd_neg := fun x ↦ by
      dsimp only [hadd₃]
      rw [(twoSlot3_rw x (-x) 0).1, (twoSlot3_rw x (-x) 0).2.1, (twoSlot3_rw x (-x) 0).2.2]
      exact mem_haddRight_iff.mpr ⟨0, Polygroup.zero_mem_hadd_neg x, by simp⟩
    neg_unique := fun x y h ↦ by
      dsimp only [hadd₃] at h
      rw [(twoSlot3_rw x y 0).1, (twoSlot3_rw x y 0).2.1, (twoSlot3_rw x y 0).2.2,
        mem_haddRight_iff] at h
      obtain ⟨w, hw, h0w⟩ := h
      rw [Polygroup.hadd_zero, Set.mem_singleton_iff] at h0w
      exact Polygroup.zero_mem_hadd_iff.mp (h0w ▸ hw)
    hadd_rev := fun {x v} hx i ↦ by
      have hrev2 : ∀ w : Fin 3 → K, x ∈ hadd₃ w →
          w 2 ∈ hadd₃ (Function.update (fun j ↦ -w j) 2 x) := fun w hw ↦ by
        dsimp only [hadd₃] at hw ⊢
        obtain ⟨u, hu, hux⟩ := mem_haddRight_iff.mp hw
        have hw2 : w 2 ∈ HyperAdd.hadd (-u) x := (Polygroup.mem_hadd_rev hux).2
        have hneg_u : -u ∈ HyperAdd.hadd (-w 0) (-w 1) := by
          rw [← AddCanonicalHypergroup.image_neg_hadd]; exact ⟨u, hu, rfl⟩
        have h0 : Function.update (fun j ↦ -w j) 2 x 0 = -w 0 := by simp
        have h1 : Function.update (fun j ↦ -w j) 2 x 1 = -w 1 := by simp
        have h2 : Function.update (fun j ↦ -w j) 2 x 2 = x := by simp
        rw [h0, h1, h2]
        exact mem_haddRight_iff.mpr ⟨-u, hneg_u, hw2⟩
      have hswap_rev : ∀ (j : Fin 3),
          (∀ w : Fin 3 → K, hadd₃ (w ∘ Equiv.swap j 2) = hadd₃ w) →
          v j ∈ hadd₃ (Function.update (fun k ↦ -v k) j x) := fun j hcomm ↦ by
        have hx' : x ∈ hadd₃ (v ∘ Equiv.swap j 2) := hcomm v ▸ hx
        have h2 := hrev2 (v ∘ Equiv.swap j 2) hx'
        have hcomp : Function.update (fun k ↦ -(v ∘ Equiv.swap j 2) k) 2 x =
            Function.update (fun k ↦ -v k) j x ∘ Equiv.swap j 2 := by
          ext k
          rcases eq_or_ne k 2 with rfl | hk2
          · simp
          · have hkj : Equiv.swap j 2 k ≠ j := fun heq ↦
              hk2 ((Equiv.swap j 2).injective (heq.trans (Equiv.swap_apply_right j 2).symm))
            simp [hk2, hkj]
        rw [hcomp, hcomm] at h2
        simpa using h2
      fin_cases i
      · refine hswap_rev 0 fun w ↦ ?_
        dsimp only [hadd₃, Function.comp_apply]
        exact hadd3_swap02 (w 2) (w 1) (w 0)
      · refine hswap_rev 1 fun w ↦ ?_
        dsimp only [hadd₃, Function.comp_apply]
        exact hadd3_swap12 (w 0) (w 2) (w 1)
      · exact hrev2 v hx
    two_le_mul := hn
    hmul := base.hmul
    hmul_assoc := base.hmul_assoc
    hmul_comm := base.hmul_comm
    hmul_one := base.hmul_one
    hmul_zero := base.hmul_zero
    hmul_hadd := fun i a x ↦ by
      let P : K := @hmul K 2 n base (Function.update a i 1)
      have hmul_upd : ∀ u : K,
          @hmul K 2 n base (Function.update a i u) = u * P := fun u ↦ by
        have h := @hmul_update K 2 n base a i u
        rw [CommKrasnerHyperring.toCommKrasnerMNHyperring_mulTwo] at h
        exact h
      simp_rw [hmul_upd]
      dsimp only [hadd₃]
      ext z
      simp only [Set.mem_image, mem_haddRight_iff]
      constructor
      · rintro ⟨u, ⟨w, hw, hu⟩, rfl⟩
        have hw' : w * P ∈ HyperAdd.hadd (x 0 * P) (x 1 * P) := by
          rw [← NonUnitalKrasnerHyperring.hadd_mul]; exact ⟨w, hw, rfl⟩
        have hu' : u * P ∈ HyperAdd.hadd (w * P) (x 2 * P) := by
          rw [← NonUnitalKrasnerHyperring.hadd_mul]; exact ⟨u, hu, rfl⟩
        exact ⟨w * P, hw', hu'⟩
      · rintro ⟨w', hw', hz⟩
        rw [← NonUnitalKrasnerHyperring.hadd_mul] at hw'
        rcases hw' with ⟨w, hw, rfl⟩
        rw [← NonUnitalKrasnerHyperring.hadd_mul] at hz
        rcases hz with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨w, hw, hu⟩, rfl⟩ }

private lemma seqKrasnerThreeMN_hadd {n : ℕ} (hn : 2 ≤ n)
    (v : Fin 3 → KrasnerQuotient finSupportUnits) :
    @NAryHyperAdd.hadd _ 3 (seqKrasnerThreeMN hn).toNAryHyperAdd v =
      haddRight (HyperAdd.hadd (v 0) (v 1)) (v 2) := rfl

private lemma seqKrasnerThreeMN_hadd_oneSlot {n : ℕ} (hn : 2 ≤ n)
    (a b : KrasnerQuotient finSupportUnits) :
    @NAryHyperAdd.hadd _ 3 (seqKrasnerThreeMN hn).toNAryHyperAdd (NAry.oneSlot 3 a b) =
      haddRight (HyperAdd.hadd a b) b := by
  rw [seqKrasnerThreeMN_hadd, (oneSlot3_rw a b).1, (oneSlot3_rw a b).2.1, (oneSlot3_rw a b).2.2]

private lemma seqKrasnerThreeMN_hmul {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n → KrasnerQuotient finSupportUnits) :
    @CommKrasnerMNHyperring.hmul _ 3 n (seqKrasnerThreeMN hn) v =
      (List.ofFn v).foldr (· * ·) 1 := rfl

private lemma seqKrasnerThreeMN_mulTwo {n : ℕ} (hn : 2 ≤ n)
    (x y : KrasnerQuotient finSupportUnits) :
    @CommKrasnerMNHyperring.mulTwo _ 3 n (seqKrasnerThreeMN hn) x y = x * y := by
  rw [@CommKrasnerMNHyperring.mulTwo_def _ 3 n (seqKrasnerThreeMN hn), seqKrasnerThreeMN_hmul,
    ← CommKrasnerHyperring.toCommKrasnerMNHyperring_hmul (KrasnerQuotient finSupportUnits) hn,
    ← @CommKrasnerMNHyperring.mulTwo_def _ 2 n
      (CommKrasnerHyperring.toCommKrasnerMNHyperring (KrasnerQuotient finSupportUnits) hn)]
  exact CommKrasnerHyperring.toCommKrasnerMNHyperring_mulTwo
    (KrasnerQuotient finSupportUnits) hn x y

private def seqF4ZeroSupport (u₁ u₂ : SeqF4) : SeqF4 :=
  fun k ↦ if u₁ k ≠ 1 ∨ u₂ k ≠ 1 then 0 else 1

private lemma seqF4ZeroSupport_prop {u₁ u₂ : SeqF4ˣ}
    (hu₁ : u₁ ∈ finSupportUnits) (hu₂ : u₂ ∈ finSupportUnits) :
    {k : ℕ | seqF4ZeroSupport (u₁ : SeqF4) (u₂ : SeqF4) k ≠ 1}.Finite ∧
      ∀ k, seqF4ZeroSupport (u₁ : SeqF4) (u₂ : SeqF4) k = 0 ∨
        seqF4ZeroSupport (u₁ : SeqF4) (u₂ : SeqF4) k = 1 := by
  refine ⟨Set.Finite.subset (hu₁.union hu₂) fun k hk ↦ ?_, fun k ↦ by
    dsimp only [seqF4ZeroSupport]; split_ifs <;> simp⟩
  dsimp only [seqF4ZeroSupport] at hk
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
  exact hk (by simp [hnot.1, hnot.2])

private lemma seqF4ZeroSupport_mul_add (u₁ u₂ : SeqF4) :
    seqF4ZeroSupport u₁ u₂ * (u₁ + u₂) = 0 := by
  ext k
  change (if u₁ k ≠ 1 ∨ u₂ k ≠ 1 then 0 else 1) * (u₁ k + u₂ k) = 0
  split_ifs with hcond
  · exact zero_mul _
  · push Not at hcond
    rw [hcond.1, hcond.2, one_mul, f4_add_self]

/-- For every `n ≥ 2`, there exists a multivalued commutative Krasner `(3, n)`-hyperring `A` and
an `n`-ary multiplicative subset `S ⊆ A` with `1 ∈ S` for which `IsLocalizableZeroUnique S`
fails and `LocalizationMN hS h1` admits a nonzero element `e = a / 1` acting as a scalar
additive identity (`hadd (oneSlot 3 x e) = {x}` for all `x`, and in particular
`hadd (oneSlot 3 0 e) = {0}`). -/
theorem localization_three_not_isLocalizableZeroUnique {n : ℕ} (hn : 2 ≤ n) :
    ∃ (A : Type) (hA : CommKrasnerMNHyperring A 3 n),
      Nontrivial A ∧
      (∃ v : Fin 3 → A, (@NAryHyperAdd.hadd A 3 hA.toNAryHyperAdd v).Nontrivial) ∧
      ∃ (S : Set A) (hS : @IsNAryMultiplicative A 3 n hA S) (h1 : @One.one A hA.toOne ∈ S),
        ¬ @IsLocalizableZeroUnique A 3 n hA S ∧
        ∃ a : A,
          let e : @LocalizationMN A 3 n hA S hS h1 :=
            @LocalizationMN.mk A 3 n hA S hS h1 a ⟨1, h1⟩
          e ≠ 0 ∧
          NAryHyperAdd.hadd (NAry.oneSlot 3 (0 : @LocalizationMN A 3 n hA S hS h1) e) = {0} ∧
          ∀ x : @LocalizationMN A 3 n hA S hS h1,
            NAryHyperAdd.hadd (NAry.oneSlot 3 x e) = {x} := by
  let K := KrasnerQuotient finSupportUnits
  let _ : CommKrasnerMNHyperring K 3 n := seqKrasnerThreeMN hn
  have hmulTwo_eq : ∀ x y : K, mulTwo x y = x * y := seqKrasnerThreeMN_mulTwo hn
  have hnontrivA : Nontrivial K := ⟨⟨1, 0, fun h ↦ by
    have h' : KrasnerQuotient.mk finSupportUnits (1 : SeqF4) = 0 := by
      simpa [KrasnerQuotient.mk_one] using h
    rw [KrasnerQuotient.mk_eq_zero_iff] at h'
    exact f4_one_ne_zero (congrFun h' 0)⟩⟩
  have hmultival : ∃ v : Fin 3 → K, (NAryHyperAdd.hadd v).Nontrivial := by
    let uVal : SeqF4 := Function.update 1 0 f4Omega
    let uInv : SeqF4 := Function.update 1 0 (f4Omega + 1)
    have huv : uVal * uInv = 1 := by
      ext j
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [uVal, uInv, f4_omega_mul]
      · simp [uVal, uInv, hj0]
    let u : SeqF4ˣ := ⟨uVal, uInv, huv, mul_comm uVal uInv ▸ huv⟩
    have hu : u ∈ finSupportUnits := (Set.finite_singleton 0).subset fun j hj ↦ by
      change uVal j ≠ 1 at hj
      rw [Set.mem_singleton_iff]
      by_contra hj0
      exact hj (by simp [uVal, hj0])
    refine ⟨![1, 1, 0], ⟨0, ?_, KrasnerQuotient.mk finSupportUnits (1 + (u : SeqF4)), ?_, ?_⟩⟩
    · rw [seqKrasnerThreeMN_hadd]
      change (0 : K) ∈ haddRight (HyperAdd.hadd (1 : K) 1) 0
      rw [mem_haddRight_iff]
      refine ⟨0, ?_, by simp⟩
      rw [← KrasnerQuotient.mk_one]
      have h0 : (0 : K) = KrasnerQuotient.mk finSupportUnits ((1 : SeqF4) + 1) := by
        rw [show (1 : SeqF4) + 1 = 0 from funext fun k ↦ f4_add_self 1, KrasnerQuotient.mk_zero]
      rw [h0]
      exact KrasnerQuotient.mk_add_mem_hadd finSupportUnits 1 1
    · rw [seqKrasnerThreeMN_hadd]
      change KrasnerQuotient.mk finSupportUnits (1 + (u : SeqF4)) ∈
        haddRight (HyperAdd.hadd (1 : K) 1) 0
      rw [mem_haddRight_iff]
      refine ⟨KrasnerQuotient.mk finSupportUnits (1 + (u : SeqF4)), ?_, by simp⟩
      rw [← KrasnerQuotient.mk_one, KrasnerQuotient.mem_hadd_mk_iff]
      exact ⟨1, finSupportUnits.one_mem, u, hu, by simp⟩
    · intro h0
      rw [eq_comm, KrasnerQuotient.mk_eq_zero_iff] at h0
      exact f4_one_add_omega_ne_zero (by simpa [u, uVal] using congrFun h0 0)
  let S : Set K :=
    KrasnerQuotient.mk finSupportUnits ''
      {s : SeqF4 | {k : ℕ | s k ≠ 1}.Finite ∧ ∀ k, s k = 0 ∨ s k = 1}
  have h1 : (1 : K) ∈ S :=
    ⟨1, ⟨by simp, fun _ ↦ Or.inr rfl⟩, KrasnerQuotient.mk_one finSupportUnits⟩
  have hS : IsNAryMultiplicative S := by
    refine ⟨⟨1, h1⟩, fun v hv ↦ ?_⟩
    choose s hs hvs using hv
    refine ⟨∏ i : Fin n, s i, ⟨?_, ?_⟩, ?_⟩
    · refine Set.Finite.subset (Set.finite_iUnion fun i ↦ (hs i).1) fun k hk ↦ ?_
      rw [Set.mem_iUnion]
      by_contra hall
      push Not at hall
      have h1k : (∏ i : Fin n, s i) k = 1 := by
        rw [Finset.prod_apply]
        exact Finset.prod_eq_one fun i _ ↦ not_ne_iff.mp (hall i)
      exact hk h1k
    · intro k
      rw [Finset.prod_apply]
      by_cases hex : ∃ i : Fin n, s i k = 0
      · obtain ⟨i, hi⟩ := hex
        exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      · push Not at hex
        refine Or.inr (Finset.prod_eq_one fun i _ ↦ ?_)
        exact ((hs i).2 k).resolve_left (hex i)
    · have hprod_fold : ∀ (l : List K) (f : List SeqF4),
          l = f.map (KrasnerQuotient.mk finSupportUnits) →
          l.foldr (· * ·) 1 = KrasnerQuotient.mk finSupportUnits (f.foldr (· * ·) 1) := by
        intro l f hlf
        induction f generalizing l with
        | nil => simp [hlf, KrasnerQuotient.mk_one]
        | cons x xs ih =>
            subst hlf
            simp only [List.map_cons, List.foldr_cons, ih (xs.map _) rfl]
            exact KrasnerQuotient.mk_mul finSupportUnits x (xs.foldr (· * ·) 1)
      rw [seqKrasnerThreeMN_hmul, hprod_fold (List.ofFn v) (List.ofFn s) (by
        rw [List.map_ofFn]; congr 1; ext i; exact (hvs i).symm)]
      congr 1
      clear hvs hs
      have hfold_prod : ∀ {k : ℕ} (f : Fin k → SeqF4),
          (List.ofFn f).foldr (· * ·) 1 = ∏ i : Fin k, f i := fun {k} f ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]
      exact (hfold_prod s).symm
  have hno_u_one : ∀ u ∈ S, mulTwo u (1 : K) ≠ 0 := by
    rintro u ⟨s, ⟨hfin, _⟩, rfl⟩ h0
    rw [mulTwo_one, KrasnerQuotient.mk_eq_zero_iff] at h0
    obtain ⟨k₀, hk₀⟩ : ∃ k : ℕ, s k = 1 := by
      by_contra hall
      push Not at hall
      have huniv : {k : ℕ | s k ≠ 1} = Set.univ := Set.eq_univ_iff_forall.mpr hall
      rw [huniv] at hfin
      exact Set.infinite_univ hfin
    exact f4_one_ne_zero (hk₀.symm.trans (congrFun h0 k₀))
  have hzero_mul_self : ∀ t ∈ S, ∀ z ∈ HyperAdd.hadd t t, ∃ u ∈ S, mulTwo u z = 0 := by
    rintro t ⟨s, ⟨hsfin, hs01⟩, rfl⟩ z hz
    rcases KrasnerQuotient.mk_surjective finSupportUnits z with ⟨r_z, rfl⟩
    rw [KrasnerQuotient.mem_hadd_mk_iff] at hz
    rcases hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    let s' : SeqF4 := seqF4ZeroSupport (u₁ : SeqF4) (u₂ : SeqF4)
    refine ⟨KrasnerQuotient.mk finSupportUnits s', ⟨s', seqF4ZeroSupport_prop hu₁ hu₂, rfl⟩, ?_⟩
    rw [hmulTwo_eq, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_eq_zero_iff]
    calc s' * (s * (u₁ : SeqF4) + s * (u₂ : SeqF4))
        = s * (s' * ((u₁ : SeqF4) + (u₂ : SeqF4))) := by ring
      _ = s * 0 := by rw [seqF4ZeroSupport_mul_add]
      _ = 0 := mul_zero s
  have hnot_loc : ¬ IsLocalizableZeroUnique S := by
    intro hloc
    have hall : ∀ z ∈ NAryHyperAdd.hadd (NAry.oneSlot 3 (0 : K) 1), ∃ u ∈ S, mulTwo u z = 0 := by
      intro z hz
      rw [seqKrasnerThreeMN_hadd_oneSlot hn, Polygroup.zero_hadd, haddRight_singleton] at hz
      exact hzero_mul_self 1 h1 z hz
    obtain ⟨u, huS, hu0⟩ := hloc.exists_mulTwo_eq_zero 1 hall
    exact hno_u_one u huS hu0
  refine ⟨K, seqKrasnerThreeMN hn, hnontrivA, hmultival, S, hS, h1, hnot_loc, 1, ?_⟩
  let e : LocalizationMN hS h1 := LocalizationMN.mk hS h1 1 ⟨1, h1⟩
  have he_ne : e ≠ 0 := by
    intro he0
    rw [LocalizationMN.mk_eq_zero_iff] at he0
    obtain ⟨u, huS, hu0⟩ := he0
    exact hno_u_one u huS hu0
  have he_id : ∀ x : LocalizationMN hS h1, NAryHyperAdd.hadd (NAry.oneSlot 3 x e) = {x} := by
    intro x
    refine LocalizationMN.ind hS h1 (fun b t ↦ ?_) x
    have he_eq : e = LocalizationMN.mk hS h1 t.1 t := by
      rw [LocalizationMN.mk_eq_mk_iff]
      refine ⟨1, h1, ?_⟩
      rw [one_mulTwo, one_mulTwo, one_mulTwo, mulTwo_one]
    have hvec : NAry.oneSlot 3 (LocalizationMN.mk hS h1 b t) e =
        fun i ↦ LocalizationMN.mk hS h1 (NAry.oneSlot 3 b t.1 i) t := by
      ext i; fin_cases i <;> [rfl; exact he_eq; exact he_eq]
    rw [hvec, LocalizationMN.hadd_mk_common_denom]
    ext w
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [seqKrasnerThreeMN_hadd_oneSlot hn, Polygroup.hadd_assoc, mem_haddLeft_iff] at hy
      obtain ⟨z, hz, hyz⟩ := hy
      rcases t.2 with ⟨s, ⟨_, _⟩, hts⟩
      obtain ⟨r_b, rfl⟩ := KrasnerQuotient.mk_surjective finSupportUnits b
      obtain ⟨r_z, rfl⟩ := KrasnerQuotient.mk_surjective finSupportUnits z
      obtain ⟨r_y, rfl⟩ := KrasnerQuotient.mk_surjective finSupportUnits y
      rw [← hts, KrasnerQuotient.mem_hadd_mk_iff] at hz
      rcases hz with ⟨u₁, hu₁, u₂, hu₂, hrz⟩
      rw [KrasnerQuotient.mem_hadd_mk_iff] at hyz
      rcases hyz with ⟨v₁, hv₁, v₂, hv₂, hry⟩
      let s' : SeqF4 := seqF4ZeroSupport (u₁ : SeqF4) (u₂ : SeqF4)
      rw [LocalizationMN.mk_eq_mk_iff]
      refine ⟨KrasnerQuotient.mk finSupportUnits s',
        ⟨s', seqF4ZeroSupport_prop hu₁ hu₂, rfl⟩, ?_⟩
      have hsz : s' * r_z = 0 := by
        calc s' * r_z = s' * (s * (u₁ : SeqF4) + s * (u₂ : SeqF4)) := by rw [hrz]
          _ = s * (s' * ((u₁ : SeqF4) + (u₂ : SeqF4))) := by ring
          _ = s * 0 := by rw [seqF4ZeroSupport_mul_add]
          _ = 0 := mul_zero s
      have hprod_eq : s' * r_y = (s' * r_b) * (v₁ : SeqF4) := by
        rw [hry, mul_add, ← mul_assoc, ← mul_assoc s' r_z _, hsz, zero_mul, add_zero]
      simp only [hmulTwo_eq, ← mul_assoc]
      congr 1
      rw [KrasnerQuotient.mk_mul, hprod_eq, KrasnerQuotient.mk_mul_unit_of_mem hv₁,
        ← KrasnerQuotient.mk_mul]
    · rintro rfl
      refine ⟨b, ?_, rfl⟩
      rw [seqKrasnerThreeMN_hadd_oneSlot hn, Polygroup.hadd_assoc, mem_haddLeft_iff]
      refine ⟨0, ?_, by simp⟩
      rcases t.2 with ⟨s, ⟨_, _⟩, hts⟩
      rw [← hts]
      have hss0 : s + s = 0 := funext fun k ↦ f4_add_self (s k)
      have h0mk : (0 : K) = KrasnerQuotient.mk finSupportUnits (s + s) := by
        rw [hss0, KrasnerQuotient.mk_zero]
      rw [h0mk]
      exact KrasnerQuotient.mk_add_mem_hadd finSupportUnits s s
  exact ⟨he_ne, he_id 0, he_id⟩

end LocalizationNecessity

end Papers.arxiv_2408_01758
