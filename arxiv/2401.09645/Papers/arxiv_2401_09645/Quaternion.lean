module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter
public import Papers.arxiv_2401_09645.Defs
public import Papers.arxiv_2401_09645.TwoGroupGenerators
public import Papers.arxiv_2401_09645.QuaternionStructure

/-!
# Conjugacy Diameters of Generalized Quaternion Groups

This module formalizes the intermediate two-generator conjugacy diameters, $\Delta_2(Q_n) =
\Delta(Q_n)$, and the main conjugacy diameter theorem for generalized quaternion groups ($Q_n$,
$n \ge 3$), corresponding to Sections 1.2, 2, and 4 of Aseeri--Kaspczyk (`arXiv:2401.09645v1`),
inside `namespace Papers.«arxiv-2401.09645»`.

## Main declarations

- `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.conjDiamSet_even_pow_mul_b_odd_pow`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.conjDiamSet_odd_pow_mul_b_odd_pow`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.conjDiamSet_odd_pow_mul_b_even_pow_mul_b`.
- `Papers.«arxiv-2401.09645».Quaternion.boundedConjDiameter_two_ofOrderTwoPow`,
  `Papers.«arxiv-2401.09645».Quaternion.conjugacyDiameter_ofOrderTwoPow`,
  `Papers.«arxiv-2401.09645».Quaternion.conjugacyDiameter_ofOrderTwoPow_three`,
  `Papers.«arxiv-2401.09645».Quaternion.conjugacyDiameter_two`,
  `Papers.«arxiv-2401.09645».Quaternion.conjugacyDiameter_ofOrderTwoPow_of_four_le`,
  `Papers.«arxiv-2401.09645».Quaternion.conjugacyDiameter_two_pow`,
  `Papers.«arxiv-2401.09645».Quaternion.conjugacyDiameter_eq_of_mulEquiv_quaternion`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2, Lemma 2.20 (`\label{delta2SDn=deltaSDn}`, $Q_n$ part) —
  `Quaternion.boundedConjDiameter_two_ofOrderTwoPow`.
- Section 4, parts (i)--(iii) —
  `IsQuaternionStdGenPair.conjDiamSet_even_pow_mul_b_odd_pow`,
  `IsQuaternionStdGenPair.conjDiamSet_odd_pow_mul_b_odd_pow`,
  `IsQuaternionStdGenPair.conjDiamSet_odd_pow_mul_b_even_pow_mul_b`.
- Section 1.2 & Section 4, Theorem 1.5 (`\label{Result2}`) —
  `Quaternion.conjugacyDiameter_ofOrderTwoPow` and corollaries.
-/

public section

namespace Papers.arxiv_2401_09645

open Group
open scoped Pointwise

namespace IsQuaternionStdGenPair

/-! ### 5. Intermediate Two-Generator Diameters -/

section IntermediateDiameters

private lemma conjSymm_singleton_pow_a_mul_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) {m : ℕ} (hm : m < 2 ^ (n - 1)) :
    conjSymm ({a ^ m * b} : Set (QuaternionGroupOfOrderTwoPow n)) =
      {x : QuaternionGroupOfOrderTwoPow n |
        ∃ r < 2 ^ (n - 1), r % 2 = m % 2 ∧ x = a ^ r * b} := by
  ext x
  rw [mem_conjSymm_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, s, hs, rfl⟩
    simp only [Set.mem_singleton_iff] at hs
    have hconj : ∃ m' : ℕ, m' < 2 ^ (n - 1) ∧ m' % 2 = m % 2 ∧
        IsConj (a ^ m' * b) (g⁻¹ * s * g) := by
      rcases hs with rfl | hsinv
      · exact ⟨m, hm, rfl, isConj_iff.mpr ⟨g⁻¹, by simp [mul_assoc]⟩⟩
      · have hs_eq : s = (a ^ m * b)⁻¹ := by rw [← inv_inv s, hsinv]
        obtain ⟨m', hm'_lt, hm'_even, hm'_eq⟩ := inv_pow_a_mul_b_eq hn h m
        rw [hm'_eq] at hs_eq
        exact ⟨m', hm'_lt, (mod_two_eq_iff_even_iff m' m).mpr hm'_even,
          isConj_iff.mpr ⟨g⁻¹, by rw [hs_eq]; simp [mul_assoc]⟩⟩
    obtain ⟨m', -, hmod', hconj⟩ := hconj
    obtain ⟨r, hr_lt, hmod, hx⟩ := (isConj_pow_a_mul_b_iff hn h m' _).mp hconj
    exact ⟨r, hr_lt, hmod.trans hmod', hx⟩
  · rintro ⟨r, hr_lt, hmod, rfl⟩
    have hconj : IsConj (a ^ m * b) (a ^ r * b) :=
      (isConj_pow_a_mul_b_iff hn h m (a ^ r * b)).mpr ⟨r, hr_lt, hmod, rfl⟩
    rw [isConj_iff] at hconj
    obtain ⟨c, hc⟩ := hconj
    exact ⟨c⁻¹, a ^ m * b, Or.inl (Set.mem_singleton _), by simpa [mul_assoc] using hc.symm⟩

private lemma conjSymm_singleton_pow_a {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (o₁ : ℕ) :
    conjSymm ({a ^ o₁} : Set (QuaternionGroupOfOrderTwoPow n)) = {a ^ o₁, (a ^ o₁)⁻¹} := by
  ext x
  rw [mem_conjSymm_iff]
  constructor
  · rintro ⟨g, s, hs, rfl⟩
    simp only [Set.mem_singleton_iff] at hs
    have hconj : IsConj (a ^ o₁) (g⁻¹ * s * g) := by
      rcases hs with rfl | hsinv
      · exact isConj_iff.mpr ⟨g⁻¹, by simp [mul_assoc]⟩
      · have hs_eq : s = (a ^ o₁)⁻¹ := by rw [← inv_inv s, hsinv]
        have h1 : IsConj (a ^ o₁)⁻¹ (g⁻¹ * s * g) :=
          isConj_iff.mpr ⟨g⁻¹, by rw [hs_eq]; simp [mul_assoc]⟩
        have h2 : IsConj (a ^ o₁) (a ^ o₁)⁻¹ := by
          have hc := (conjClass_a_pow hn h o₁).symm
          have hmem : (a ^ o₁)⁻¹ ∈
              ({a ^ o₁, (a ^ o₁)⁻¹} : Set (QuaternionGroupOfOrderTwoPow n)) := by simp
          rw [hc] at hmem
          exact hmem
        exact h2.trans h1
    have hmem : g⁻¹ * s * g ∈ {x : QuaternionGroupOfOrderTwoPow n | IsConj (a ^ o₁) x} := hconj
    rwa [conjClass_a_pow hn h o₁] at hmem
  · intro hx
    have hconj : IsConj (a ^ o₁) x := by rw [← conjClass_a_pow hn h o₁] at hx; exact hx
    rw [isConj_iff] at hconj
    obtain ⟨c, hc⟩ := hconj
    exact ⟨c⁻¹, a ^ o₁, Or.inl (Set.mem_singleton _), by simpa [mul_assoc] using hc.symm⟩

private lemma conjSymm_three_odd_pow_eq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn3 : n = 3) (h : IsQuaternionStdGenPair n a b) {o₁ : ℕ}
    (ho₁ : o₁ < 2 ^ (n - 1)) (ho1_odd : Odd o₁) :
    ({a ^ o₁, (a ^ o₁)⁻¹} : Set (QuaternionGroupOfOrderTwoPow n)) = {a, a ^ 3} := by
  subst hn3
  have hord : orderOf a = 4 := by simpa using h.orderOf_a
  have ha4 : a ^ 4 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have ha_inv : a⁻¹ = a ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ha4])
  have ha3_inv : (a ^ 3)⁻¹ = a := by rw [← ha_inv, inv_inv]
  have ho1_cases : o₁ = 1 ∨ o₁ = 3 := by
    have : o₁ < 4 := by simpa using ho₁
    rcases ho1_odd with ⟨k, rfl⟩
    omega
  rcases ho1_cases with rfl | rfl
  · rw [pow_one, ha_inv]
  · rw [ha3_inv, Set.pair_comm]

private lemma exists_odd_lt_notMem_pair {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn4 : 4 ≤ n) (h : IsQuaternionStdGenPair n a b) (o₁ : ℕ) :
    ∃ r < 2 ^ (n - 1), Odd r ∧ a ^ r ≠ a ^ o₁ ∧ a ^ r ≠ (a ^ o₁)⁻¹ := by
  have h8 : 8 ≤ 2 ^ (n - 1) := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : ∀ r₁ r₂ : ℕ, r₁ < 8 → r₂ < 8 → r₁ ≠ r₂ → a ^ r₁ ≠ a ^ r₂ := fun r₁ r₂ h₁ h₂ hne heq ↦
    hne ((h.pow_a_inj (by omega) (by omega)).mp heq)
  by_cases h1 : a ^ 1 ≠ a ^ o₁ ∧ a ^ 1 ≠ (a ^ o₁)⁻¹
  · exact ⟨1, by omega, by decide, h1.1, h1.2⟩
  · by_cases h3 : a ^ 3 ≠ a ^ o₁ ∧ a ^ 3 ≠ (a ^ o₁)⁻¹
    · exact ⟨3, by omega, by decide, h3.1, h3.2⟩
    · refine ⟨5, by omega, by decide, ?_, ?_⟩ <;>
        exact fun h5 ↦ by
          rcases (by tauto : a ^ 1 = a ^ o₁ ∨ a ^ 1 = (a ^ o₁)⁻¹) with h1e | h1e <;>
            rcases (by tauto : a ^ 3 = a ^ o₁ ∨ a ^ 3 = (a ^ o₁)⁻¹) with h3e | h3e <;>
            first
            | exact hd 1 3 (by decide) (by decide) (by decide) (h1e.trans h3e.symm)
            | exact hd 1 5 (by decide) (by decide) (by decide) (h1e.trans h5.symm)
            | exact hd 3 5 (by decide) (by decide) (by decide) (h3e.trans h5.symm)

private lemma pow_a_odd_notMem_conjBall_two_of_parity {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn4 : 4 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {S : Set (QuaternionGroupOfOrderTwoPow n)} {o₁ r : ℕ}
    (ho1_odd : Odd o₁) (hr_lt : r < 2 ^ (n - 1)) (hr_odd : Odd r)
    (hr_ne1 : a ^ r ≠ a ^ o₁) (hr_ne2 : a ^ r ≠ (a ^ o₁)⁻¹)
    {p : ℕ → Prop} (hp_same : ∀ r₁ r₂ : ℕ, p r₁ → p r₂ → (Even r₁ ↔ Even r₂))
    (hconj : ∀ x ∈ conjSymm S,
      (∃ m < 2 ^ (n - 1), p m ∧ x = a ^ m * b) ∨ x = a ^ o₁ ∨ x = (a ^ o₁)⁻¹) :
    a ^ r ∉ conjBall S 2 := by
  have hn : 3 ≤ n := by omega
  have hr_not_zpowers2 : a ^ r ∉ Subgroup.zpowers (a ^ 2) := by
    intro hmem
    obtain ⟨t, ht_lt, ht_even, ht_eq⟩ := (mem_zpowers_a_sq_iff hn h (a ^ r)).mp hmem
    have hrt : r = t := (h.pow_a_inj hr_lt ht_lt).mp ht_eq
    subst hrt
    exact (Nat.not_even_iff_odd.mpr hr_odd) ht_even
  have h1 : a ^ r ≠ 1 := by
    intro h1
    have h0_lt : 0 < 2 ^ (n - 1) := pow_pos (by decide) _
    have hr0 : r = 0 := (h.pow_a_inj hr_lt h0_lt).mp (by simpa using h1)
    subst hr0
    exact Nat.not_odd_zero hr_odd
  have hnot_cs : a ^ r ∉ conjSymm S := by
    intro hmem
    rcases hconj _ hmem with ⟨m, -, -, hm⟩ | h1eq | h2eq
    · exact h.pow_a_ne_pow_a_mul_b hn r m hm
    · exact hr_ne1 h1eq
    · exact hr_ne2 h2eq
  have ha_o_sq_mem : ∀ u ∈ ({a ^ o₁, (a ^ o₁)⁻¹} : Set (QuaternionGroupOfOrderTwoPow n)),
      ∀ v ∈ ({a ^ o₁, (a ^ o₁)⁻¹} : Set (QuaternionGroupOfOrderTwoPow n)),
      u * v ∈ Subgroup.zpowers (a ^ 2) := by
    intro u hu v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    obtain ⟨k, rfl⟩ := ho1_odd
    have h2mem : a ^ (2 * (2 * k + 1)) ∈ Subgroup.zpowers (a ^ 2) := by
      rw [pow_mul]; exact Subgroup.npow_mem_zpowers (a ^ 2) (2 * k + 1)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [← pow_add, ← two_mul]; exact h2mem
    · rw [mul_inv_cancel]; exact Subgroup.one_mem _
    · rw [inv_mul_cancel]; exact Subgroup.one_mem _
    · rw [← mul_inv_rev, ← pow_add, ← two_mul]; exact Subgroup.inv_mem _ h2mem
  have hball2 : conjBall S 2 = conjBall S 1 * conjBall S 1 := (conjBall_mul_conjBall S 1 1).symm
  rw [hball2]
  rintro ⟨u, hu, v, hv, huv⟩
  dsimp only at huv
  rw [conjBall_one, Set.mem_insert_iff] at hu hv
  rcases hu with rfl | hu_cs
  · rw [one_mul] at huv; subst huv; exact hv.elim h1 hnot_cs
  · rcases hv with rfl | hv_cs
    · rw [mul_one] at huv; subst huv; exact hnot_cs hu_cs
    · rcases hconj u hu_cs with ⟨m₁, -, hp₁, rfl⟩ | hu_a <;>
        rcases hconj v hv_cs with ⟨m₂, -, hp₂, rfl⟩ | hv_a
      · have hprod := h.zpow_mul_b_mul_zpow_mul_b m₁ m₂
        rw [zpow_natCast, zpow_natCast] at hprod
        rw [hprod] at huv
        have hev_exp : Even ((m₁ : ℤ) - (m₂ : ℤ) + (2 : ℤ) ^ (n - 2)) := by
          have h2pow : Even ((2 : ℤ) ^ (n - 2)) := even_two.pow_of_ne_zero (by omega)
          have hdiff : Even ((m₁ : ℤ) - (m₂ : ℤ)) := by
            rw [Int.even_sub, Int.even_natCast, Int.even_natCast]
            exact hp_same m₁ m₂ hp₁ hp₂
          exact hdiff.add h2pow
        obtain ⟨k, hk⟩ := hev_exp
        have hmem2 : a ^ ((m₁ : ℤ) - (m₂ : ℤ) + (2 : ℤ) ^ (n - 2)) ∈ Subgroup.zpowers (a ^ 2) := by
          rw [hk, ← two_mul, zpow_mul]
          exact Subgroup.zpow_mem_zpowers (a ^ 2) k
        exact hr_not_zpowers2 (huv ▸ hmem2)
      · rcases hv_a with rfl | rfl
        · rw [← zpow_natCast a m₁, ← zpow_natCast a o₁, h.zpow_mul_b_mul_zpow m₁ o₁] at huv
          exact h.zpow_a_ne_zpow_a_mul_b hn (r : ℤ) ((m₁ : ℤ) - o₁) (by simpa using huv.symm)
        · rw [← zpow_natCast a m₁, ← zpow_natCast a o₁, ← zpow_neg, h.zpow_mul_b_mul_zpow] at huv
          exact h.zpow_a_ne_zpow_a_mul_b hn (r : ℤ) ((m₁ : ℤ) - (-o₁)) (by simpa using huv.symm)
      · rcases hu_a with rfl | rfl
        · rw [← zpow_natCast a m₂, ← zpow_natCast a o₁, zpow_mul_zpow_mul_b] at huv
          exact h.zpow_a_ne_zpow_a_mul_b hn (r : ℤ) ((o₁ : ℤ) + m₂) (by simpa using huv.symm)
        · rw [← zpow_natCast a m₂, ← zpow_natCast a o₁, ← zpow_neg, zpow_mul_zpow_mul_b] at huv
          exact h.zpow_a_ne_zpow_a_mul_b hn (r : ℤ) (-(o₁ : ℤ) + m₂) (by simpa using huv.symm)
      · exact hr_not_zpowers2 (huv ▸ ha_o_sq_mem u hu_a v hv_a)

private lemma conjLength_ge_three_of_odd_notMem_pair {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn4 : 4 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {S : Set (QuaternionGroupOfOrderTwoPow n)} (hS : NormallyGenerates S)
    {o₁ : ℕ} (ho1_odd : Odd o₁) {p : ℕ → Prop}
    (hp_same : ∀ r₁ r₂ : ℕ, p r₁ → p r₂ → (Even r₁ ↔ Even r₂))
    (hconj : ∀ x ∈ conjSymm S,
      (∃ m < 2 ^ (n - 1), p m ∧ x = a ^ m * b) ∨ x = a ^ o₁ ∨ x = (a ^ o₁)⁻¹) :
    (3 : ENat) ≤ conjDiamSet S := by
  obtain ⟨r, hr_lt, hr_odd, hr_ne1, hr_ne2⟩ := exists_odd_lt_notMem_pair hn4 h o₁
  have hnot : a ^ r ∉ conjBall S 2 :=
    pow_a_odd_notMem_conjBall_two_of_parity hn4 h ho1_odd hr_lt hr_odd hr_ne1 hr_ne2 hp_same hconj
  have hlen : 3 ≤ conjLength S (a ^ r) := by
    by_contra hlt
    exact hnot ((conjLength_le_iff hS (a ^ r) 2).mp (by omega))
  exact le_conjDiamSet_of_exists ⟨a ^ r, Nat.cast_le.mpr hlen⟩

private lemma conjDiamSet_three_of_std_pair {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn3 : n = 3) (h : IsQuaternionStdGenPair n a b)
    {S : Set (QuaternionGroupOfOrderTwoPow n)} (hS : NormallyGenerates S)
    {o₁ : ℕ} (ho₁ : o₁ < 2 ^ (n - 1)) (ho1_odd : Odd o₁) {p : ℕ → Prop}
    (hcs : conjSymm S =
      {x : QuaternionGroupOfOrderTwoPow n | ∃ r < 2 ^ (n - 1), p r ∧ x = a ^ r * b} ∪
        {a ^ o₁, (a ^ o₁)⁻¹})
    (hcoset_ball : ∀ r < 2 ^ (n - 1), a ^ r * b ∈ conjBall S 2) :
    conjDiamSet S = 2 := by
  have hn : 3 ≤ n := by omega
  have hpair3 := conjSymm_three_odd_pow_eq hn3 h ho₁ ho1_odd
  have hpow_cs : a ∈ conjSymm S ∧ a ^ 3 ∈ conjSymm S := by
    rw [hcs, hpair3]
    exact ⟨Or.inr (Set.mem_insert _ _), Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have ha2_not_cs : a ^ 2 ∉ conjSymm S := by
    rw [hcs, hpair3]
    rintro (⟨r, -, -, hr⟩ | hmem)
    · exact h.pow_a_ne_pow_a_mul_b hn 2 r hr
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      have h2_lt : 2 < 2 ^ (n - 1) := by subst hn3; decide
      have h1_lt : 1 < 2 ^ (n - 1) := by subst hn3; decide
      have h3_lt : 3 < 2 ^ (n - 1) := by subst hn3; decide
      rcases hmem with h21 | h23
      · have := (h.pow_a_inj h2_lt h1_lt).mp (by simpa using h21); omega
      · have := (h.pow_a_inj h2_lt h3_lt).mp h23; omega
  apply le_antisymm
  · rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl, conjDiamSet_le_coe_iff hS 2]
    intro g
    rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) g with
      ⟨r, hr_lt, rfl⟩ | ⟨r, hr_lt, rfl⟩
    · have hr4 : r < 4 := by subst hn3; simpa using hr_lt
      interval_cases r
      · simpa using one_mem_conjBall S 2
      · rw [pow_one]
        exact conjBall_mono_nat (by decide : 1 ≤ 2) (conjSymm_subset_conjBall_one S hpow_cs.1)
      · have hball2 : conjBall S 2 = conjBall S 1 * conjBall S 1 :=
          (conjBall_mul_conjBall S 1 1).symm
        rw [sq, hball2]
        exact Set.mul_mem_mul (conjSymm_subset_conjBall_one S hpow_cs.1)
          (conjSymm_subset_conjBall_one S hpow_cs.1)
      · exact conjBall_mono_nat (by decide : 1 ≤ 2) (conjSymm_subset_conjBall_one S hpow_cs.2)
    · exact hcoset_ball r hr_lt
  · have ha2_ne1 : a ^ 2 ≠ 1 := by
      intro h1
      have h0_lt : 0 < 2 ^ (n - 1) := pow_pos (by decide) _
      have h2_lt : 2 < 2 ^ (n - 1) := by subst hn3; decide
      have h20 : 2 = 0 := (h.pow_a_inj h2_lt h0_lt).mp (by simpa using h1)
      omega
    have hnot : a ^ 2 ∉ conjBall S 1 := by
      rw [conjBall_one, Set.mem_insert_iff]
      exact fun hmem ↦ hmem.elim ha2_ne1 ha2_not_cs
    have hlen : 2 ≤ conjLength S (a ^ 2) := by
      by_contra hlt
      exact hnot ((conjLength_le_iff hS (a ^ 2) 1).mp (by omega))
    exact le_conjDiamSet_of_exists ⟨a ^ 2, Nat.cast_le.mpr hlen⟩

private lemma pow_a_eq_pow_mul_b_mul_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (r : ℕ) :
    ∃ r' < 2 ^ (n - 1), (Even r' ↔ Even r) ∧ a ^ r = (a ^ r' * b) * (a ^ 0 * b) := by
  obtain ⟨r', hr'_lt, hr'_eq, hr'_even⟩ :=
    exists_lt_zpow_eq hn h ((r : ℤ) - (2 : ℤ) ^ (n - 2))
  have h2pow : Even ((2 : ℤ) ^ (n - 2)) := even_two.pow_of_ne_zero (by omega)
  have hev : Even r' ↔ Even r := by
    rw [← hr'_even, Int.even_sub, Int.even_natCast]
    simp [h2pow]
  refine ⟨r', hr'_lt, hev, ?_⟩
  have hexp : (r : ℤ) - (2 : ℤ) ^ (n - 2) - 0 + (2 : ℤ) ^ (n - 2) = r := by ring
  calc a ^ r = a ^ ((r : ℤ) - (2 : ℤ) ^ (n - 2) - 0 + (2 : ℤ) ^ (n - 2)) := by
          rw [hexp, zpow_natCast]
    _ = a ^ ((r : ℤ) - (2 : ℤ) ^ (n - 2)) * b * (a ^ (0 : ℤ) * b) :=
          (h.zpow_mul_b_mul_zpow_mul_b ((r : ℤ) - (2 : ℤ) ^ (n - 2)) 0).symm
    _ = (a ^ r' * b) * (a ^ 0 * b) := by rw [hr'_eq, zpow_zero, pow_zero]

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), even $0 \le v_1 < 2^{n - 1}$,
and odd $0 < o_1 < 2^{n - 1}$, the conjugacy diameter of $Q_n$ with respect to
$S_1 = \{a^{v_1} b, a^{o_1}\}$ is $2$ when $n = 3$ and $3$ when $n \ge 4$. -/
theorem conjDiamSet_even_pow_mul_b_odd_pow {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {v₁ o₁ : ℕ} (hv₁ : v₁ < 2 ^ (n - 1)) (hv1_even : Even v₁)
    (ho1_pos : 0 < o₁) (ho₁ : o₁ < 2 ^ (n - 1)) (ho1_odd : Odd o₁) :
    conjDiamSet ({a ^ v₁ * b, a ^ o₁} : Set (QuaternionGroupOfOrderTwoPow n)) =
      if n = 3 then 2 else 3 := by
  let S₁ : Set (QuaternionGroupOfOrderTwoPow n) := {a ^ v₁ * b, a ^ o₁}
  have hS₁ : NormallyGenerates S₁ :=
    (mem_normalGenSets_iff.mp
      (pair_mem_normalGenSets hn h rfl (Or.inl ⟨ho1_pos, ho₁, ho1_odd, rfl⟩))).2
  have hcs₁ : conjSymm S₁ =
      {x : QuaternionGroupOfOrderTwoPow n | ∃ r < 2 ^ (n - 1), Even r ∧ x = a ^ r * b} ∪
        {a ^ o₁, (a ^ o₁)⁻¹} := by
    rw [show S₁ = {a ^ v₁ * b} ∪ {a ^ o₁} from Set.insert_eq _ _, conjSymm_union,
      conjSymm_singleton_pow_a_mul_b hn h hv₁, conjSymm_singleton_pow_a hn h o₁]
    simp_rw [Nat.even_iff.mp hv1_even, ← Nat.even_iff]
  have hball2 : conjBall S₁ 2 = conjBall S₁ 1 * conjBall S₁ 1 := (conjBall_mul_conjBall S₁ 1 1).symm
  have hcoset_ball : ∀ r < 2 ^ (n - 1), a ^ r * b ∈ conjBall S₁ 2 := by
    intro r hr_lt
    rcases Nat.even_or_odd r with hr_even | hr_odd
    · refine conjBall_mono_nat (by decide : 1 ≤ 2) (conjSymm_subset_conjBall_one S₁ ?_)
      rw [hcs₁]; exact Or.inl ⟨r, hr_lt, hr_even, rfl⟩
    · obtain ⟨v, hv_lt, hv_eq, hv_even⟩ := exists_lt_zpow_eq hn h ((r : ℤ) - (o₁ : ℤ))
      have hv_ev : Even v := by
        have hnot1 : ¬ Even (r : ℤ) := by
          rw [Int.even_natCast]; exact Nat.not_even_iff_odd.mpr hr_odd
        have hnot2 : ¬ Even (o₁ : ℤ) := by
          rw [Int.even_natCast]; exact Nat.not_even_iff_odd.mpr ho1_odd
        rw [← hv_even, Int.even_sub]
        exact iff_of_false hnot1 hnot2
      have hmul : a ^ r * b = a ^ o₁ * (a ^ v * b) := by
        rw [← hv_eq, ← zpow_natCast a o₁, zpow_mul_zpow_mul_b a b o₁ ((r : ℤ) - o₁),
          add_sub_cancel, zpow_natCast]
      rw [hmul, hball2]
      refine Set.mul_mem_mul (conjSymm_subset_conjBall_one S₁ ?_)
        (conjSymm_subset_conjBall_one S₁ ?_)
      · rw [hcs₁]; exact Or.inr (Or.inl rfl)
      · rw [hcs₁]; exact Or.inl ⟨v, hv_lt, hv_ev, rfl⟩
  by_cases hn3 : n = 3
  · rw [ite_eq_left hn3]
    exact conjDiamSet_three_of_std_pair hn3 h hS₁ ho₁ ho1_odd hcs₁ hcoset_ball
  · rw [ite_eq_right hn3]
    have hn4 : 4 ≤ n := by omega
    have heven_pow_ball : ∀ r < 2 ^ (n - 1), Even r → a ^ r ∈ conjBall S₁ 2 := by
      intro r _ hr_even
      obtain ⟨v, hv_lt, hv_eq, hv_even⟩ :=
        exists_lt_zpow_eq hn h ((2 : ℤ) ^ (n - 2) - (r : ℤ))
      have h2pow_even : Even ((2 : ℤ) ^ (n - 2)) := even_two.pow_of_ne_zero (by omega)
      have hv_ev : Even v := hv_even.mp (h2pow_even.sub ((Int.even_natCast r).mpr hr_even))
      have hmul : a ^ r = (a ^ 0 * b) * (a ^ v * b) := by
        have hexp : (0 : ℤ) - ((2 : ℤ) ^ (n - 2) - (r : ℤ)) + (2 : ℤ) ^ (n - 2) = r := by ring
        calc a ^ r = a ^ ((0 : ℤ) - ((2 : ℤ) ^ (n - 2) - (r : ℤ)) + (2 : ℤ) ^ (n - 2)) := by
                rw [hexp, zpow_natCast]
          _ = a ^ (0 : ℤ) * b * (a ^ ((2 : ℤ) ^ (n - 2) - (r : ℤ)) * b) :=
                (h.zpow_mul_b_mul_zpow_mul_b 0 _).symm
          _ = (a ^ 0 * b) * (a ^ v * b) := by rw [zpow_zero, pow_zero, hv_eq]
      rw [hmul, hball2]
      refine Set.mul_mem_mul (conjSymm_subset_conjBall_one S₁ ?_)
        (conjSymm_subset_conjBall_one S₁ ?_)
      · rw [hcs₁]; exact Or.inl ⟨0, pow_pos (by decide) _, Even.zero, rfl⟩
      · rw [hcs₁]; exact Or.inl ⟨v, hv_lt, hv_ev, rfl⟩
    apply le_antisymm
    · rw [show (3 : ENat) = ((3 : ℕ) : ENat) from rfl, conjDiamSet_le_coe_iff hS₁ 3]
      have hball3 : conjBall S₁ 3 = conjBall S₁ 2 * conjBall S₁ 1 :=
        (conjBall_mul_conjBall S₁ 2 1).symm
      intro g
      rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) g with
        ⟨r, hr_lt, rfl⟩ | ⟨r, hr_lt, rfl⟩
      · rcases Nat.even_or_odd r with hr_even | _
        · exact conjBall_mono_nat (by decide : 2 ≤ 3) (heven_pow_ball r hr_lt hr_even)
        · obtain ⟨r', hr'_lt, -, hmul⟩ := pow_a_eq_pow_mul_b_mul_b hn h r
          rw [hmul, hball3]
          refine Set.mul_mem_mul (hcoset_ball r' hr'_lt) (conjSymm_subset_conjBall_one S₁ ?_)
          rw [hcs₁]; exact Or.inl ⟨0, pow_pos (by decide) _, Even.zero, rfl⟩
      · exact conjBall_mono_nat (by decide : 2 ≤ 3) (hcoset_ball r hr_lt)
    · refine conjLength_ge_three_of_odd_notMem_pair hn4 h hS₁ ho1_odd (p := Even)
        (fun _ _ h1 h2 ↦ iff_of_true h1 h2) fun x hx ↦ ?_
      rw [hcs₁] at hx
      rcases hx with ⟨m, hm_lt, hm_even, rfl⟩ | hmem
      · exact Or.inl ⟨m, hm_lt, hm_even, rfl⟩
      · rcases hmem with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), odd $0 < o_1 < 2^{n - 1}$, and
odd $o_2 < 2^{n - 1}$, the conjugacy diameter of $Q_n$ with respect to
$S_2 = \{a^{o_2} b, a^{o_1}\}$ is $2$ when $n = 3$ and $3$ when $n \ge 4$. -/
theorem conjDiamSet_odd_pow_mul_b_odd_pow {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {o₁ o₂ : ℕ} (ho1_pos : 0 < o₁) (ho₁ : o₁ < 2 ^ (n - 1)) (ho1_odd : Odd o₁)
    (ho₂ : o₂ < 2 ^ (n - 1)) (ho2_odd : Odd o₂) :
    conjDiamSet ({a ^ o₂ * b, a ^ o₁} : Set (QuaternionGroupOfOrderTwoPow n)) =
      if n = 3 then 2 else 3 := by
  let S₂ : Set (QuaternionGroupOfOrderTwoPow n) := {a ^ o₂ * b, a ^ o₁}
  have hS₂ : NormallyGenerates S₂ :=
    (mem_normalGenSets_iff.mp
      (pair_mem_normalGenSets hn h rfl (Or.inl ⟨ho1_pos, ho₁, ho1_odd, rfl⟩))).2
  have hcs₂ : conjSymm S₂ =
      {x : QuaternionGroupOfOrderTwoPow n | ∃ r < 2 ^ (n - 1), Odd r ∧ x = a ^ r * b} ∪
        {a ^ o₁, (a ^ o₁)⁻¹} := by
    rw [show S₂ = {a ^ o₂ * b} ∪ {a ^ o₁} from Set.insert_eq _ _, conjSymm_union,
      conjSymm_singleton_pow_a_mul_b hn h ho₂, conjSymm_singleton_pow_a hn h o₁]
    simp_rw [Nat.odd_iff.mp ho2_odd, ← Nat.odd_iff]
  have hball2 : conjBall S₂ 2 = conjBall S₂ 1 * conjBall S₂ 1 := (conjBall_mul_conjBall S₂ 1 1).symm
  have hcoset_ball : ∀ r < 2 ^ (n - 1), a ^ r * b ∈ conjBall S₂ 2 := by
    intro r hr_lt
    rcases Nat.even_or_odd r with hr_even | hr_odd
    · obtain ⟨o, ho_lt, ho_eq, ho_even⟩ := exists_lt_zpow_eq hn h ((r : ℤ) - (o₁ : ℤ))
      have ho_odd : Odd o := by
        rw [← Nat.not_even_iff_odd, ← ho_even, Int.not_even_iff_odd]
        exact ((Int.even_natCast r).mpr hr_even).sub_odd ((Int.odd_natCast o₁).mpr ho1_odd)
      have hmul : a ^ r * b = a ^ o₁ * (a ^ o * b) := by
        rw [← ho_eq, ← zpow_natCast a o₁, zpow_mul_zpow_mul_b a b o₁ ((r : ℤ) - o₁),
          add_sub_cancel, zpow_natCast]
      rw [hmul, hball2]
      refine Set.mul_mem_mul (conjSymm_subset_conjBall_one S₂ ?_)
        (conjSymm_subset_conjBall_one S₂ ?_)
      · rw [hcs₂]; exact Or.inr (Or.inl rfl)
      · rw [hcs₂]; exact Or.inl ⟨o, ho_lt, ho_odd, rfl⟩
    · refine conjBall_mono_nat (by decide : 1 ≤ 2) (conjSymm_subset_conjBall_one S₂ ?_)
      rw [hcs₂]; exact Or.inl ⟨r, hr_lt, hr_odd, rfl⟩
  by_cases hn3 : n = 3
  · rw [ite_eq_left hn3]
    exact conjDiamSet_three_of_std_pair hn3 h hS₂ ho₁ ho1_odd hcs₂ hcoset_ball
  · rw [ite_eq_right hn3]
    have hn4 : 4 ≤ n := by omega
    have h1_lt : 1 < 2 ^ (n - 1) := by
      calc 1 < 2 ^ 2 := by decide
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have heven_pow_ball : ∀ r < 2 ^ (n - 1), Even r → a ^ r ∈ conjBall S₂ 2 := by
      intro r _ hr_even
      obtain ⟨o, ho_lt, ho_eq, ho_even⟩ :=
        exists_lt_zpow_eq hn h ((r : ℤ) + 1 - (2 : ℤ) ^ (n - 2))
      have h2pow_even : Even ((2 : ℤ) ^ (n - 2)) := even_two.pow_of_ne_zero (by omega)
      have ho_odd : Odd o := by
        rw [← Nat.not_even_iff_odd, ← ho_even, Int.not_even_iff_odd]
        exact (((Int.even_natCast r).mpr hr_even).add_one).sub_even h2pow_even
      have hmul : a ^ r = (a ^ o * b) * (a ^ 1 * b) := by
        have hexp : (r : ℤ) + 1 - (2 : ℤ) ^ (n - 2) - 1 + (2 : ℤ) ^ (n - 2) = r := by ring
        calc a ^ r = a ^ ((r : ℤ) + 1 - (2 : ℤ) ^ (n - 2) - 1 + (2 : ℤ) ^ (n - 2)) := by
                rw [hexp, zpow_natCast]
          _ = a ^ ((r : ℤ) + 1 - (2 : ℤ) ^ (n - 2)) * b * (a ^ (1 : ℤ) * b) :=
                (h.zpow_mul_b_mul_zpow_mul_b _ 1).symm
          _ = (a ^ o * b) * (a ^ 1 * b) := by rw [ho_eq, zpow_one, pow_one]
      rw [hmul, hball2]
      refine Set.mul_mem_mul (conjSymm_subset_conjBall_one S₂ ?_)
        (conjSymm_subset_conjBall_one S₂ ?_)
      · rw [hcs₂]; exact Or.inl ⟨o, ho_lt, ho_odd, rfl⟩
      · rw [hcs₂]; exact Or.inl ⟨1, h1_lt, by decide, rfl⟩
    apply le_antisymm
    · rw [show (3 : ENat) = ((3 : ℕ) : ENat) from rfl, conjDiamSet_le_coe_iff hS₂ 3]
      have hball3 : conjBall S₂ 3 = conjBall S₂ 1 * conjBall S₂ 2 :=
        (conjBall_mul_conjBall S₂ 1 2).symm
      intro g
      rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) g with
        ⟨r, hr_lt, rfl⟩ | ⟨r, hr_lt, rfl⟩
      · rcases Nat.even_or_odd r with hr_even | hr_odd
        · exact conjBall_mono_nat (by decide : 2 ≤ 3) (heven_pow_ball r hr_lt hr_even)
        · obtain ⟨r', hr'_lt, hr'_even, hmul⟩ := pow_a_eq_pow_mul_b_mul_b hn h r
          have hr'_odd : Odd r' := by
            rw [← Nat.not_even_iff_odd, hr'_even, Nat.not_even_iff_odd]; exact hr_odd
          rw [hmul, hball3]
          refine Set.mul_mem_mul (conjSymm_subset_conjBall_one S₂ ?_)
            (hcoset_ball 0 (pow_pos (by decide) _))
          rw [hcs₂]; exact Or.inl ⟨r', hr'_lt, hr'_odd, rfl⟩
      · exact conjBall_mono_nat (by decide : 2 ≤ 3) (hcoset_ball r hr_lt)
    · refine conjLength_ge_three_of_odd_notMem_pair hn4 h hS₂ ho1_odd (p := Odd)
        (fun _ _ h1 h2 ↦ by rw [← Nat.not_even_iff_odd] at h1 h2; exact iff_of_false h1 h2)
        fun x hx ↦ ?_
      rw [hcs₂] at hx
      rcases hx with ⟨m, hm_lt, hm_odd, rfl⟩ | rfl | rfl
      · exact Or.inl ⟨m, hm_lt, hm_odd, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), odd $o_2 < 2^{n - 1}$, and
even $0 \le v_1 < 2^{n - 1}$, the conjugacy diameter of $Q_n$ with respect to
$S_3 = \{a^{o_2} b, a^{v_1} b\}$ is $2$. -/
theorem conjDiamSet_odd_pow_mul_b_even_pow_mul_b {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {o₂ v₁ : ℕ} (ho₂ : o₂ < 2 ^ (n - 1)) (ho2_odd : Odd o₂)
    (hv₁ : v₁ < 2 ^ (n - 1)) (hv1_even : Even v₁) :
    conjDiamSet ({a ^ o₂ * b, a ^ v₁ * b} : Set (QuaternionGroupOfOrderTwoPow n)) = 2 := by
  let S₃ : Set (QuaternionGroupOfOrderTwoPow n) := {a ^ o₂ * b, a ^ v₁ * b}
  have hmod : o₂ % 2 ≠ v₁ % 2 := by
    rw [Nat.odd_iff.mp ho2_odd, Nat.even_iff.mp hv1_even]; decide
  have hS₃ : NormallyGenerates S₃ :=
    (mem_normalGenSets_iff.mp (pair_mem_normalGenSets hn h rfl (Or.inr ⟨hv₁, hmod, rfl⟩))).2
  have hcs₃ : conjSymm S₃ =
      {x : QuaternionGroupOfOrderTwoPow n | ∃ r < 2 ^ (n - 1), x = a ^ r * b} := by
    rw [show S₃ = {a ^ o₂ * b} ∪ {a ^ v₁ * b} from Set.insert_eq _ _, conjSymm_union,
      conjSymm_singleton_pow_a_mul_b hn h ho₂, conjSymm_singleton_pow_a_mul_b hn h hv₁]
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨r, hr_lt, -, hx⟩ | ⟨r, hr_lt, -, hx⟩) <;> exact ⟨r, hr_lt, hx⟩
    · rintro ⟨r, hr_lt, hx⟩
      rcases Nat.even_or_odd r with hr_even | hr_odd
      · exact Or.inr ⟨r, hr_lt, by rw [Nat.even_iff.mp hr_even, Nat.even_iff.mp hv1_even], hx⟩
      · exact Or.inl ⟨r, hr_lt, by rw [Nat.odd_iff.mp hr_odd, Nat.odd_iff.mp ho2_odd], hx⟩
  apply le_antisymm
  · rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl, conjDiamSet_le_coe_iff hS₃ 2]
    have hball2 : conjBall S₃ 2 = conjBall S₃ 1 * conjBall S₃ 1 :=
      (conjBall_mul_conjBall S₃ 1 1).symm
    intro g
    rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) g with
      ⟨r, _, rfl⟩ | ⟨r, hr_lt, rfl⟩
    · obtain ⟨r', hr'_lt, -, hmul⟩ := pow_a_eq_pow_mul_b_mul_b hn h r
      rw [hmul, hball2]
      refine Set.mul_mem_mul (conjSymm_subset_conjBall_one S₃ ?_)
        (conjSymm_subset_conjBall_one S₃ ?_)
      · rw [hcs₃]; exact ⟨r', hr'_lt, rfl⟩
      · rw [hcs₃]; exact ⟨0, pow_pos (by decide) _, rfl⟩
    · refine conjBall_mono_nat (by decide : 1 ≤ 2) (conjSymm_subset_conjBall_one S₃ ?_)
      rw [hcs₃]; exact ⟨r, hr_lt, rfl⟩
  · have ha_ne1 : a ≠ 1 := by
      intro h1
      have hord := h.orderOf_a
      rw [h1, orderOf_one] at hord
      have h4 : 4 ≤ 2 ^ (n - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ha_not_cs : a ∉ conjSymm S₃ := by
      rw [hcs₃]; rintro ⟨r, -, hr⟩; exact h.pow_a_ne_pow_a_mul_b hn 1 r (by simpa using hr)
    have ha_not_ball : a ∉ conjBall S₃ 1 := by
      rw [conjBall_one, Set.mem_insert_iff]; exact fun hmem ↦ hmem.elim ha_ne1 ha_not_cs
    have hlen : 2 ≤ conjLength S₃ a := by
      by_contra hlt; exact ha_not_ball ((conjLength_le_iff hS₃ a 1).mp (by omega))
    exact le_conjDiamSet_of_exists ⟨a, Nat.cast_le.mpr hlen⟩

end IntermediateDiameters

end IsQuaternionStdGenPair

/-! ### 6. Reduction to Size-Two Generators and Main Conjugacy Diameter Theorems -/

namespace Quaternion

open QuaternionGroup

/-- For every $n \ge 3$, the $2$-bounded conjugacy diameter of `QuaternionGroupOfOrderTwoPow n`
equals its conjugacy diameter: $\Delta_2(Q_n) = \Delta(Q_n)$. -/
theorem boundedConjDiameter_two_ofOrderTwoPow {n : ℕ} (hn : 3 ≤ n) :
    Group.boundedConjDiameter (QuaternionGroupOfOrderTwoPow n) 2 =
      Group.conjugacyDiameter (QuaternionGroupOfOrderTwoPow n) := by
  refine Group.boundedConjDiameter_eq_conjugacyDiameter_of_exists_subset
    (QuaternionGroupOfOrderTwoPow n) 2 fun S hS ↦ ?_
  have hgen := isQuaternionStdGenPair_canonical hn
  obtain ⟨x, hxS, y, hyS, l, _, hx_eq, hy_cases⟩ :=
    hgen.exists_pair_mem_of_normallyGenerates hn (Group.mem_normalGenSets_iff.mp hS).2
  refine ⟨{x, y}, fun z hz ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption, ?_⟩
  rcases hy_cases with ⟨m, hm0, hm_lt, hm_odd, hy_eq⟩ | ⟨m, hm_lt, hmod, hy_eq⟩
  · exact hgen.pair_mem_normalGenSetsBounded hn hx_eq (Or.inl ⟨hm0, hm_lt, hm_odd, hy_eq⟩)
  · exact hgen.pair_mem_normalGenSetsBounded hn hx_eq (Or.inr ⟨hm_lt, hmod, hy_eq⟩)

/-- **Conjugacy diameter of generalized quaternion groups**: for every $n \ge 3$,
$\Delta(Q_n) = 2$ if $n = 3$, and $\Delta(Q_n) = 3$ if $n \ge 4$. -/
theorem conjugacyDiameter_ofOrderTwoPow {n : ℕ} (hn : 3 ≤ n) :
    Group.conjugacyDiameter (QuaternionGroupOfOrderTwoPow n) = if n = 3 then 2 else 3 := by
  rw [← boundedConjDiameter_two_ofOrderTwoPow hn]
  have hgen := isQuaternionStdGenPair_canonical hn
  let a₀ : QuaternionGroupOfOrderTwoPow n := a 1
  let b₀ : QuaternionGroupOfOrderTwoPow n := xa 0
  apply le_antisymm
  · rw [Group.boundedConjDiameter_def]
    refine iSup₂_le fun S hS ↦ ?_
    have hS_gen : Group.NormallyGenerates S := (Group.mem_normalGenSetsBounded_iff.mp hS).2.2
    obtain ⟨x, hxS, y, hyS, l, hl_lt, hx_eq, hy_cases⟩ :=
      hgen.exists_pair_mem_of_normallyGenerates hn hS_gen
    have hsub : ({x, y} : Set (QuaternionGroupOfOrderTwoPow n)) ⊆ S := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    rcases hy_cases with ⟨m, hm0, hm_lt, hm_odd, hy_eq⟩ | ⟨m, hm_lt, hmod, hy_eq⟩
    · have hT_gen : Group.NormallyGenerates ({x, y} : Set (QuaternionGroupOfOrderTwoPow n)) :=
        (Group.mem_normalGenSetsBounded_iff.mp (hgen.pair_mem_normalGenSetsBounded hn hx_eq
          (Or.inl ⟨hm0, hm_lt, hm_odd, hy_eq⟩))).2.2
      refine (Group.conjDiamSet_anti hsub hT_gen).trans ?_
      subst hx_eq hy_eq
      rcases Nat.even_or_odd l with hl_even | hl_odd
      · rw [hgen.conjDiamSet_even_pow_mul_b_odd_pow hn hl_lt hl_even hm0 hm_lt hm_odd]
      · rw [hgen.conjDiamSet_odd_pow_mul_b_odd_pow hn hm0 hm_lt hm_odd hl_lt hl_odd]
    · have hT_gen : Group.NormallyGenerates ({x, y} : Set (QuaternionGroupOfOrderTwoPow n)) :=
        (Group.mem_normalGenSetsBounded_iff.mp (hgen.pair_mem_normalGenSetsBounded hn hx_eq
          (Or.inr ⟨hm_lt, hmod, hy_eq⟩))).2.2
      refine (Group.conjDiamSet_anti hsub hT_gen).trans ?_
      subst hx_eq hy_eq
      have h23 : (2 : ENat) ≤ if n = 3 then 2 else 3 := by split_ifs <;> decide
      rcases Nat.even_or_odd l with hl_even | hl_odd
      · have hm_odd : Odd m := by rw [Nat.odd_iff]; have := Nat.even_iff.mp hl_even; omega
        rw [Set.pair_comm,
          hgen.conjDiamSet_odd_pow_mul_b_even_pow_mul_b hn hm_lt hm_odd hl_lt hl_even]
        exact h23
      · have hm_even : Even m := by rw [Nat.even_iff]; have := Nat.odd_iff.mp hl_odd; omega
        rw [hgen.conjDiamSet_odd_pow_mul_b_even_pow_mul_b hn hl_lt hl_odd hm_lt hm_even]
        exact h23
  · have h0_lt : 0 < 2 ^ (n - 1) := pow_pos (by decide) _
    have h1_lt : 1 < 2 ^ (n - 1) := by
      calc 1 < 2 ^ 2 := by decide
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    let S₁ : Set (QuaternionGroupOfOrderTwoPow n) := {a₀ ^ 0 * b₀, a₀ ^ 1}
    have hS₁_mem : S₁ ∈ Group.normalGenSetsBounded (QuaternionGroupOfOrderTwoPow n) 2 :=
      hgen.pair_mem_normalGenSetsBounded hn rfl (Or.inl ⟨by decide, h1_lt, by decide, rfl⟩)
    have hS₁_diam : Group.conjDiamSet S₁ = if n = 3 then 2 else 3 :=
      hgen.conjDiamSet_even_pow_mul_b_odd_pow hn h0_lt Even.zero (by decide) h1_lt (by decide)
    rw [← hS₁_diam, Group.boundedConjDiameter_def]
    exact le_iSup₂ (f := fun U
      (_ : U ∈ Group.normalGenSetsBounded (QuaternionGroupOfOrderTwoPow n) 2) ↦
      Group.conjDiamSet U) S₁ hS₁_mem

/-- The conjugacy diameter of `QuaternionGroupOfOrderTwoPow 3` (order $8$) is $2$. -/
theorem conjugacyDiameter_ofOrderTwoPow_three :
    Group.conjugacyDiameter (QuaternionGroupOfOrderTwoPow 3) = 2 := by
  simpa using conjugacyDiameter_ofOrderTwoPow (n := 3) (by decide)

/-- The conjugacy diameter of the classical quaternion group `QuaternionGroup 2` ($Q_3$) is $2$. -/
theorem conjugacyDiameter_two :
    Group.conjugacyDiameter (QuaternionGroup 2) = 2 :=
  conjugacyDiameter_ofOrderTwoPow_three

/-- For every $n \ge 4$, the conjugacy diameter of `QuaternionGroupOfOrderTwoPow n` is $3$. -/
theorem conjugacyDiameter_ofOrderTwoPow_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Group.conjugacyDiameter (QuaternionGroupOfOrderTwoPow n) = 3 := by
  rw [conjugacyDiameter_ofOrderTwoPow (by omega), ite_eq_right (by omega)]

/-- For every $k \ge 2$, the conjugacy diameter of `QuaternionGroup (2 ^ k)` is $3$. -/
theorem conjugacyDiameter_two_pow {k : ℕ} (hk : 2 ≤ k) :
    Group.conjugacyDiameter (QuaternionGroup (2 ^ k)) = 3 :=
  conjugacyDiameter_ofOrderTwoPow_of_four_le (n := k + 2) (by omega)

/-- Isomorphism-invariant form: any group isomorphic to `QuaternionGroupOfOrderTwoPow n`
($n \ge 3$) has conjugacy diameter $2$ if $n = 3$ and $3$ if $n \ge 4$. -/
theorem conjugacyDiameter_eq_of_mulEquiv_quaternion {G : Type*} [Group G] {n : ℕ}
    (hn : 3 ≤ n) (e : G ≃* QuaternionGroupOfOrderTwoPow n) :
    conjugacyDiameter G = if n = 3 then 2 else 3 := by
  rw [conjugacyDiameter_congr e, conjugacyDiameter_ofOrderTwoPow hn]

end Quaternion

end Papers.arxiv_2401_09645

end
