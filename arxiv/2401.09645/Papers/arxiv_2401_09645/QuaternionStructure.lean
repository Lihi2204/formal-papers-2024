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

/-!
# Normal Subgroups, Conjugacy Classes, and Normal Generation in Generalized Quaternion Groups

This module formalizes the structural preliminaries for generalized quaternion groups ($Q_n$,
$n \ge 3$) from Section 2 of Aseeri--Kaspczyk (`arXiv:2401.09645v1`), working inside
`namespace Papers.«arxiv-2401.09645»` on `QuaternionGroupOfOrderTwoPow n` and standard generator
pairs `(a, b)` satisfying `IsQuaternionStdGenPair n a b`:

- Power-conjugation and product calculations (`\label{RemarkQn}`, `\label{UsefulcalculationsQn}`).
- Proper normal subgroups $\langle a \rangle$, $\langle a^2 \rangle \langle a b \rangle$, and
  $\langle a^2 \rangle \langle b \rangle$ (`\label{normalsubsinSDN}`).
- Conjugacy classes of $a^2 b$, $a b$, and $a^m$, and coset inversion
  (`\label{conjugacyclassesinQn}`).
- Minimal $2$-element normally generating pairs (`\label{normallygeneratinfsetinSDn}`).

## Main declarations

- `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.conj_zpow_eq`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.zpow_mul_b_mul_zpow_mul_b`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.zpow_mul_b_mul_zpow`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.mul_b_calculations`.
- `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.zpowers_a_ne_top`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.zpowers_a_normal`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.zpowers_a_sq_sup_zpowers_a_mul_b_normal`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.zpowers_a_sq_sup_zpowers_b_normal`.
- `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.conjClass_a_sq_mul_b`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.conjClass_a_mul_b`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.conjClass_a_pow`.
- `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.exists_pair_mem_of_normallyGenerates`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.pair_mem_normalGenSetsBounded`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.pair_mem_normalGenSets`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{normalsubsinSDN}`, `\label{RemarkQn}`, `\label{conjugacyclassesinQn}`,
  `\label{normallygeneratinfsetinSDn}`, `\label{UsefulcalculationsQn}`).
-/

public section

namespace Papers.arxiv_2401_09645

open Group
open scoped Pointwise

namespace IsQuaternionStdGenPair

/-! ### 1. Conjugation Identities and Useful Power Calculations -/

section ArithmeticAndConj

/-- Reduction of $a^z$ ($z \in \mathbb{Z}$) to $a^r$ ($0 \le r < 2^{n - 1}$) with matching
parity. -/
lemma exists_lt_zpow_eq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (z : ℤ) :
    ∃ r < 2 ^ (n - 1), a ^ z = a ^ r ∧ (Even z ↔ Even r) := by
  let M : ℕ := 2 ^ (n - 1)
  have hM_pos : 0 < M := pow_pos (by decide) _
  have hM_even : (2 : ℤ) ∣ (M : ℤ) := by
    exact_mod_cast (dvd_pow_self 2 (by omega : n - 1 ≠ 0))
  have hnonneg : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr hM_pos.ne')
  have hlt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z (Nat.cast_pos.mpr hM_pos)
  let r : ℕ := Int.toNat (z % (M : ℤ))
  have hr_coe : (r : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg hnonneg
  have hr_lt : r < M := by exact_mod_cast hr_coe.symm ▸ hlt
  have hz_eq : a ^ z = a ^ r := by
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, h.orderOf_a, hr_coe]
    exact (Int.mod_modEq z (M : ℤ)).symm
  have heven : Even z ↔ Even r := by
    rw [← Int.even_natCast, hr_coe]
    have hdiv : z = (M : ℤ) * (z / (M : ℤ)) + z % (M : ℤ) :=
      (Int.mul_ediv_add_emod z M).symm
    have h2 : Even ((M : ℤ) * (z / (M : ℤ))) :=
      even_iff_two_dvd.mpr (dvd_mul_of_dvd_left hM_even _)
    refine ⟨fun hz ↦ ?_, fun hmod ↦ hdiv ▸ h2.add hmod⟩
    rw [Int.emod_def]
    exact hz.sub h2
  exact ⟨r, hr_lt, hz_eq, heven⟩

/-- Congruence modulo $2$ in terms of parity. -/
lemma mod_two_eq_iff_even_iff (r m : ℕ) : r % 2 = m % 2 ↔ (Even r ↔ Even m) := by
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- For any elements $a, b$ of `QuaternionGroupOfOrderTwoPow n` and $m \in \mathbb{Z}$,
$b^{-1} a^m b = (b^{-1} a b)^m$. -/
theorem conj_zpow_eq_zpow_conj {n : ℕ} (a b : QuaternionGroupOfOrderTwoPow n) (m : ℤ) :
    b⁻¹ * a ^ m * b = (b⁻¹ * a * b) ^ m := by
  have hc := conj_zpow (i := m) (a := b⁻¹) (b := a)
  rw [inv_inv] at hc
  exact hc.symm

/-- For any standard generator pair $(a, b)$ of `QuaternionGroupOfOrderTwoPow n` and
$m \in \mathbb{Z}$, $b^{-1} a^m b = a^{-m}$. -/
theorem conj_zpow_eq_neg {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (m : ℤ) :
    b⁻¹ * a ^ m * b = a ^ (-m) := by
  rw [conj_zpow_eq_zpow_conj a b m, h.conj_eq, inv_zpow, zpow_neg]

/-- For any standard generator pair $(a, b)$ of `QuaternionGroupOfOrderTwoPow n` and
$m \in \mathbb{Z}$, $b^{-1} a^m b = (b^{-1} a b)^m$ and $b^{-1} a^m b = a^{-m}$. -/
theorem conj_zpow_eq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (m : ℤ) :
    b⁻¹ * a ^ m * b = (b⁻¹ * a * b) ^ m ∧ b⁻¹ * a ^ m * b = a ^ (-m) :=
  ⟨conj_zpow_eq_zpow_conj a b m, h.conj_zpow_eq_neg m⟩

private lemma conj_inv_right_zpow {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (m : ℤ) :
    b * a ^ m * b⁻¹ = a ^ (-m) := by
  rw [← conj_zpow, h.conj_inv_right, inv_zpow, zpow_neg]

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), $b^4 = 1$. -/
theorem b_pow_four_ofOrderTwoPow {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) : b ^ 4 = 1 :=
  h.b_pow_four hn

/-- For any standard generator pair $(a, b)$ of `QuaternionGroupOfOrderTwoPow n` and
$m_1, m_2 \in \mathbb{Z}$, $a^{m_1} b \cdot a^{m_2} b = a^{m_1 - m_2 + 2^{n - 2}}$. -/
theorem zpow_mul_b_mul_zpow_mul_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * (a ^ m₂ * b) = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2)) := by
  calc a ^ m₁ * b * (a ^ m₂ * b)
      = a ^ m₁ * b ^ 2 * (b⁻¹ * a ^ m₂ * b) := by group
    _ = a ^ m₁ * a ^ ((2 : ℕ) ^ (n - 2)) * a ^ (-m₂) := by
          rw [h.b_sq, h.conj_zpow_eq_neg m₂]
    _ = a ^ m₁ * a ^ ((2 : ℤ) ^ (n - 2)) * a ^ (-m₂) := by
          rw [← zpow_natCast]; push_cast; rfl
    _ = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2)) := by
          rw [← zpow_add, ← zpow_add]; congr 1; ring

/-- For any standard generator pair $(a, b)$ of `QuaternionGroupOfOrderTwoPow n` and
$m_1, m_2 \in \mathbb{Z}$, $a^{m_1} b \cdot a^{m_2} = a^{m_1 - m_2} b$. -/
theorem zpow_mul_b_mul_zpow {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * a ^ m₂ = a ^ (m₁ - m₂) * b := by
  have hbm : b * a ^ m₂ = a ^ (-m₂) * b := by
    calc b * a ^ m₂ = (b * a ^ m₂ * b⁻¹) * b := by group
      _ = a ^ (-m₂) * b := by rw [conj_inv_right_zpow h m₂]
  calc a ^ m₁ * b * a ^ m₂ = a ^ m₁ * (b * a ^ m₂) := by rw [mul_assoc]
    _ = a ^ m₁ * (a ^ (-m₂) * b) := by rw [hbm]
    _ = a ^ (m₁ - m₂) * b := by rw [← mul_assoc, ← zpow_add, sub_eq_add_neg]

/-- For any elements $a, b$ of `QuaternionGroupOfOrderTwoPow n` and $m_1, m_2 \in \mathbb{Z}$,
$a^{m_1} \cdot (a^{m_2} b) = a^{m_1 + m_2} b$. -/
theorem zpow_mul_zpow_mul_b {n : ℕ} (a b : QuaternionGroupOfOrderTwoPow n) (m₁ m₂ : ℤ) :
    a ^ m₁ * (a ^ m₂ * b) = a ^ (m₁ + m₂) * b := by
  rw [← mul_assoc, ← zpow_add]

/-- Combined product formulas for any standard generator pair $(a, b)$ of
`QuaternionGroupOfOrderTwoPow n` and $m_1, m_2 \in \mathbb{Z}$. -/
theorem mul_b_calculations {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * (a ^ m₂ * b) = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2)) ∧
      a ^ m₁ * b * a ^ m₂ = a ^ (m₁ - m₂) * b ∧
      a ^ m₁ * (a ^ m₂ * b) = a ^ (m₁ + m₂) * b :=
  ⟨h.zpow_mul_b_mul_zpow_mul_b m₁ m₂, h.zpow_mul_b_mul_zpow m₁ m₂,
    zpow_mul_zpow_mul_b a b m₁ m₂⟩

end ArithmeticAndConj

/-! ### 2. Proper Normal Subgroups -/

section NormalSubgroups

private lemma normal_of_a_b_conj_mem {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    (N : Subgroup (QuaternionGroupOfOrderTwoPow n))
    (ha : ∀ x ∈ N, a * x * a⁻¹ ∈ N ∧ a⁻¹ * x * a ∈ N)
    (hb : ∀ x ∈ N, b * x * b⁻¹ ∈ N ∧ b⁻¹ * x * b ∈ N) : N.Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff,
    ← h.closure_eq_top hn (natCard_quaternionGroupOfOrderTwoPow hn), Subgroup.closure_le]
  rintro g (rfl | rfl)
  · rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    exact fun x ↦ ⟨fun hx ↦ (ha x hx).1, fun hgx ↦ by simpa [mul_assoc] using (ha _ hgx).2⟩
  · rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    exact fun x ↦ ⟨fun hx ↦ (hb x hx).1, fun hgx ↦ by simpa [mul_assoc] using (hb _ hgx).2⟩

/-- Characterization of $\langle a^2 \rangle$ by even exponents $0 \le r < 2^{n - 1}$. -/
lemma mem_zpowers_a_sq_iff {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (g : QuaternionGroupOfOrderTwoPow n) :
    g ∈ Subgroup.zpowers (a ^ 2) ↔ ∃ r < 2 ^ (n - 1), Even r ∧ g = a ^ r := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hz : (a ^ 2) ^ z = a ^ (2 * z) := by
      rw [← zpow_natCast a 2, ← zpow_mul]; rfl
    rw [hz]
    obtain ⟨r, hr_lt, hreq, hev⟩ := exists_lt_zpow_eq hn h (2 * z)
    exact ⟨r, hr_lt, hev.mp (even_two.mul_right z), hreq⟩
  · rintro ⟨r, -, ⟨k, rfl⟩, rfl⟩
    have hpow : a ^ (k + k) = (a ^ 2) ^ k := by rw [← two_mul, ← pow_mul]
    rw [hpow]
    exact Subgroup.npow_mem_zpowers (a ^ 2) k

private lemma b_sq_mem_zpowers_a_sq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    b ^ 2 ∈ Subgroup.zpowers (a ^ 2) := by
  have hpow : b ^ 2 = (a ^ 2) ^ (2 ^ (n - 3)) := by
    rw [h.b_sq, ← pow_mul]
    congr 1
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  rw [hpow]
  exact Subgroup.npow_mem_zpowers (a ^ 2) (2 ^ (n - 3))

private lemma a_mul_b_sq_eq_b_sq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) :
    (a * b) ^ 2 = b ^ 2 := by
  rw [sq, ← zpow_one a, h.zpow_mul_b_mul_zpow_mul_b 1 1]
  have hexp : (1 : ℤ) - 1 + (2 : ℤ) ^ (n - 2) = ((2 ^ (n - 2) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hexp, zpow_natCast, h.b_sq]

private lemma zpowers_a_sq_normal {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2)).Normal := by
  refine normal_of_a_b_conj_mem hn h (Subgroup.zpowers (a ^ 2)) ?_ ?_
  · intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hcomm : Commute a ((a ^ 2) ^ z) := ((Commute.refl a).pow_right 2).zpow_right z
    exact ⟨by rw [hcomm.eq, mul_inv_cancel_right]; exact Subgroup.zpow_mem_zpowers (a ^ 2) z,
      by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
         exact Subgroup.zpow_mem_zpowers (a ^ 2) z⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hz : (a ^ 2) ^ z = a ^ (2 * z) := by rw [← zpow_natCast a 2, ← zpow_mul]; rfl
    have hneg : a ^ (-(2 * z)) = (a ^ 2) ^ (-z) := by
      rw [← zpow_natCast a 2, ← zpow_mul]; congr 1; ring
    rw [hz]
    exact ⟨by
        rw [conj_inv_right_zpow h (2 * z), hneg]
        exact Subgroup.zpow_mem_zpowers (a ^ 2) (-z),
      by
        rw [h.conj_zpow_eq_neg (2 * z), hneg]
        exact Subgroup.zpow_mem_zpowers (a ^ 2) (-z)⟩

private lemma a_notMem_zpowers_a_sq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    a ∉ Subgroup.zpowers (a ^ 2) := by
  intro ha
  obtain ⟨r, hr_lt, hr_even, hr_eq⟩ := (mem_zpowers_a_sq_iff hn h a).mp ha
  have h1_lt : 1 < 2 ^ (n - 1) := by
    calc 1 < 2 ^ 2 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1r : (1 : ℕ) = r := (h.pow_a_inj h1_lt hr_lt).mp (by simpa using hr_eq)
  subst h1r
  exact Nat.not_even_one hr_even

private lemma mem_zpowers_a_sq_mul_zpowers_u {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) {u : QuaternionGroupOfOrderTwoPow n}
    (hu2 : u ^ 2 ∈ Subgroup.zpowers (a ^ 2)) {g : QuaternionGroupOfOrderTwoPow n}
    (hg : g ∈ (Subgroup.zpowers (a ^ 2) : Set (QuaternionGroupOfOrderTwoPow n)) *
      (Subgroup.zpowers u : Set (QuaternionGroupOfOrderTwoPow n))) :
    g ∈ Subgroup.zpowers (a ^ 2) ∨ ∃ r < 2 ^ (n - 1), Even r ∧ g = a ^ r * u := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp hg
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have hk : u ^ (k + k) = (u ^ 2) ^ k := by rw [← two_mul, zpow_mul]; rfl
    rw [hk]
    exact Subgroup.mul_mem _ hx (Subgroup.zpow_mem _ hu2 k)
  · right
    have hk : u ^ (2 * k + 1) = (u ^ 2) ^ k * u := by rw [zpow_add, zpow_one, zpow_mul]; rfl
    rw [hk, ← mul_assoc]
    obtain ⟨r, hr_lt, hr_even, hr_eq⟩ :=
      (mem_zpowers_a_sq_iff hn h (x * (u ^ 2) ^ k)).mp
        (Subgroup.mul_mem _ hx (Subgroup.zpow_mem _ hu2 k))
    exact ⟨r, hr_lt, hr_even, by rw [hr_eq]⟩

private lemma conj_a_b_pow_a_mul_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (k : ℤ) :
    (a * (a ^ k * b) * a⁻¹ = a ^ (k + 2) * b) ∧
    (a⁻¹ * (a ^ k * b) * a = a ^ (k - 2) * b) ∧
    (b * (a ^ k * b) * b⁻¹ = a ^ (-k) * b) ∧
    (b⁻¹ * (a ^ k * b) * b = a ^ (-k) * b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc a * (a ^ k * b) * a⁻¹ = a ^ (k + 1) * b * a ^ (-1 : ℤ) := by
          rw [zpow_neg, zpow_one, ← mul_assoc]; congr 2
          nth_rw 1 [← zpow_one a]; rw [← zpow_add, add_comm]
      _ = a ^ (k + 2) * b := by
          rw [h.zpow_mul_b_mul_zpow (k + 1) (-1)]; congr 2; ring
  · calc a⁻¹ * (a ^ k * b) * a = a ^ (k - 1) * b * a ^ (1 : ℤ) := by
          rw [zpow_one, ← mul_assoc]; congr 2
          rw [← zpow_neg_one, ← zpow_add]; congr 1; ring
      _ = a ^ (k - 2) * b := by
          rw [h.zpow_mul_b_mul_zpow (k - 1) 1]; congr 2; ring
  · calc b * (a ^ k * b) * b⁻¹ = (b * a ^ k * b⁻¹) * b := by group
      _ = a ^ (-k) * b := by rw [conj_inv_right_zpow h k]
  · calc b⁻¹ * (a ^ k * b) * b = (b⁻¹ * a ^ k * b) * b := by group
      _ = a ^ (-k) * b := by rw [h.conj_zpow_eq_neg k]

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), $\langle a \rangle$ is a proper
subgroup of $Q_n$. -/
theorem zpowers_a_ne_top {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    Subgroup.zpowers a ≠ ⊤ := by
  intro htop
  exact h.b_notMem_zpowers_a hn (htop ▸ Subgroup.mem_top b)

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), $\langle a \rangle$ is a normal
subgroup of $Q_n$. -/
theorem zpowers_a_normal {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    (Subgroup.zpowers a).Normal := by
  refine normal_of_a_b_conj_mem hn h (Subgroup.zpowers a) ?_ ?_
  · intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hcomm : Commute a (a ^ z) := (Commute.refl a).zpow_right z
    exact ⟨by rw [hcomm.eq, mul_inv_cancel_right]; exact Subgroup.zpow_mem_zpowers a z,
      by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
         exact Subgroup.zpow_mem_zpowers a z⟩
  · intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact ⟨by rw [conj_inv_right_zpow h z]; exact Subgroup.zpow_mem_zpowers a (-z),
      by rw [h.conj_zpow_eq_neg z]; exact Subgroup.zpow_mem_zpowers a (-z)⟩

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), the setwise product
$\langle a^2 \rangle \langle ab \rangle$ equals the subgroup join
$\langle a^2 \rangle \sqcup \langle ab \rangle$. -/
theorem coe_zpowers_a_sq_mul_zpowers_a_mul_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) : Set (QuaternionGroupOfOrderTwoPow n)) *
        (Subgroup.zpowers (a * b) : Set (QuaternionGroupOfOrderTwoPow n)) =
      ↑(Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b)) := by
  have hnorm : (Subgroup.zpowers (a ^ 2)).Normal := zpowers_a_sq_normal hn h
  exact (Subgroup.normal_mul (Subgroup.zpowers (a ^ 2)) (Subgroup.zpowers (a * b))).symm

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), the setwise product
$\langle a^2 \rangle \langle b \rangle$ equals the subgroup join
$\langle a^2 \rangle \sqcup \langle b \rangle$. -/
theorem coe_zpowers_a_sq_mul_zpowers_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) : Set (QuaternionGroupOfOrderTwoPow n)) *
        (Subgroup.zpowers b : Set (QuaternionGroupOfOrderTwoPow n)) =
      ↑(Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b) := by
  have hnorm : (Subgroup.zpowers (a ^ 2)).Normal := zpowers_a_sq_normal hn h
  exact (Subgroup.normal_mul (Subgroup.zpowers (a ^ 2)) (Subgroup.zpowers b)).symm

private lemma mem_zpowers_a_sq_sup_zpowers_b_iff {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (g : QuaternionGroupOfOrderTwoPow n) :
    g ∈ Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b ↔
      (∃ r < 2 ^ (n - 1), Even r ∧ g = a ^ r) ∨
        (∃ r < 2 ^ (n - 1), Even r ∧ g = a ^ r * b) := by
  constructor
  · intro hg
    rw [← SetLike.mem_coe, ← coe_zpowers_a_sq_mul_zpowers_b hn h] at hg
    rcases mem_zpowers_a_sq_mul_zpowers_u hn h (b_sq_mem_zpowers_a_sq hn h) hg with h1 | h2
    · exact Or.inl ((mem_zpowers_a_sq_iff hn h g).mp h1)
    · exact Or.inr h2
  · rintro (⟨r, hr_lt, hr_even, rfl⟩ | ⟨r, hr_lt, hr_even, rfl⟩)
    · exact Subgroup.mem_sup_left ((mem_zpowers_a_sq_iff hn h (a ^ r)).mpr ⟨r, hr_lt, hr_even, rfl⟩)
    · exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left ((mem_zpowers_a_sq_iff hn h (a ^ r)).mpr ⟨r, hr_lt, hr_even, rfl⟩))
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers b))

private lemma mem_zpowers_a_sq_sup_zpowers_a_mul_b_iff {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    (g : QuaternionGroupOfOrderTwoPow n) :
    g ∈ Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) ↔
      (∃ r < 2 ^ (n - 1), Even r ∧ g = a ^ r) ∨
        (∃ r < 2 ^ (n - 1), Odd r ∧ g = a ^ r * b) := by
  constructor
  · intro hg
    rw [← SetLike.mem_coe, ← coe_zpowers_a_sq_mul_zpowers_a_mul_b hn h] at hg
    have hu2 : (a * b) ^ 2 ∈ Subgroup.zpowers (a ^ 2) := by
      rw [a_mul_b_sq_eq_b_sq h]; exact b_sq_mem_zpowers_a_sq hn h
    rcases mem_zpowers_a_sq_mul_zpowers_u hn h hu2 hg with h1 | ⟨r, hr_lt, hr_even, rfl⟩
    · exact Or.inl ((mem_zpowers_a_sq_iff hn h g).mp h1)
    · right
      have hmul : a ^ r * (a * b) = a ^ ((r : ℤ) + 1) * b := by
        rw [← mul_assoc, ← zpow_natCast a r]
        nth_rw 2 [← zpow_one a]
        rw [← zpow_add]
      obtain ⟨r', hr'_lt, hr'_eq, hr'_even⟩ := exists_lt_zpow_eq hn h ((r : ℤ) + 1)
      have hr'_odd : Odd r' := by
        rw [← Nat.not_even_iff_odd, ← hr'_even, Int.not_even_iff_odd]
        exact ((Int.even_natCast r).mpr hr_even).add_one
      exact ⟨r', hr'_lt, hr'_odd, by rw [hmul, hr'_eq]⟩
  · rintro (⟨r, hr_lt, hr_even, rfl⟩ | ⟨r, -, hr_odd, rfl⟩)
    · exact Subgroup.mem_sup_left ((mem_zpowers_a_sq_iff hn h (a ^ r)).mpr ⟨r, hr_lt, hr_even, rfl⟩)
    · obtain ⟨k, rfl⟩ := hr_odd
      have hpow : a ^ (2 * k + 1) * b = (a ^ 2) ^ k * (a * b) := by
        rw [pow_add, pow_one, pow_mul, mul_assoc]
      rw [hpow]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (Subgroup.npow_mem_zpowers (a ^ 2) k))
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers (a * b)))

private lemma normal_of_mem_iff_even_parity {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    (N : Subgroup (QuaternionGroupOfOrderTwoPow n)) {p : ℕ → Prop}
    (hp_a_shift : ∀ r : ℕ, p r → ∀ r' : ℕ, (Even (r' : ℤ) ↔ Even ((r : ℤ) + 2)) → p r')
    (hp_a_shift' : ∀ r : ℕ, p r → ∀ r' : ℕ, (Even (r' : ℤ) ↔ Even ((r : ℤ) - 2)) → p r')
    (hp_neg : ∀ r : ℕ, p r → ∀ r' : ℕ, (Even (r' : ℤ) ↔ Even (-(r : ℤ))) → p r')
    (hchar : ∀ g : QuaternionGroupOfOrderTwoPow n, g ∈ N ↔
      (∃ r < 2 ^ (n - 1), Even r ∧ g = a ^ r) ∨
        (∃ r < 2 ^ (n - 1), p r ∧ g = a ^ r * b)) : N.Normal := by
  refine normal_of_a_b_conj_mem hn h N ?_ ?_
  · intro x hx
    rcases (hchar x).mp hx with ⟨r, _, _, rfl⟩ | ⟨r, _, hpr, rfl⟩
    · have hcomm : Commute a (a ^ r) := (Commute.refl a).pow_right r
      exact ⟨by rw [hcomm.eq, mul_inv_cancel_right]; exact hx,
        by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, inv_mul_cancel, one_mul]; exact hx⟩
    · obtain ⟨ha1, ha2, -, -⟩ := conj_a_b_pow_a_mul_b h (r : ℤ)
      rw [zpow_natCast] at ha1 ha2
      obtain ⟨r₁, hr₁_lt, hr₁_eq, hr₁_even⟩ := exists_lt_zpow_eq hn h ((r : ℤ) + 2)
      obtain ⟨r₂, hr₂_lt, hr₂_eq, hr₂_even⟩ := exists_lt_zpow_eq hn h ((r : ℤ) - 2)
      have hp1 : p r₁ := hp_a_shift r hpr r₁ (by rw [Int.even_natCast, ← hr₁_even])
      have hp2 : p r₂ := hp_a_shift' r hpr r₂ (by rw [Int.even_natCast, ← hr₂_even])
      exact ⟨(hchar _).mpr (Or.inr ⟨r₁, hr₁_lt, hp1, by rw [ha1, hr₁_eq]⟩),
        (hchar _).mpr (Or.inr ⟨r₂, hr₂_lt, hp2, by rw [ha2, hr₂_eq]⟩)⟩
  · intro x hx
    rcases (hchar x).mp hx with ⟨r, _, hr_even, rfl⟩ | ⟨r, _, hpr, rfl⟩
    · obtain ⟨r', hr'_lt, hr'_eq, hr'_even⟩ := exists_lt_zpow_eq hn h (-(r : ℤ))
      have hev' : Even r' := hr'_even.mp (even_neg.mpr ((Int.even_natCast r).mpr hr_even))
      refine ⟨?_, ?_⟩
      · rw [← zpow_natCast a r, conj_inv_right_zpow h (r : ℤ), hr'_eq]
        exact (hchar _).mpr (Or.inl ⟨r', hr'_lt, hev', rfl⟩)
      · rw [← zpow_natCast a r, h.conj_zpow_eq_neg (r : ℤ), hr'_eq]
        exact (hchar _).mpr (Or.inl ⟨r', hr'_lt, hev', rfl⟩)
    · obtain ⟨-, -, hb1, hb2⟩ := conj_a_b_pow_a_mul_b h (r : ℤ)
      rw [zpow_natCast] at hb1 hb2
      obtain ⟨r', hr'_lt, hr'_eq, hr'_even⟩ := exists_lt_zpow_eq hn h (-(r : ℤ))
      have hp' : p r' := hp_neg r hpr r' (by rw [Int.even_natCast, ← hr'_even])
      exact ⟨(hchar _).mpr (Or.inr ⟨r', hr'_lt, hp', by rw [hb1, hr'_eq]⟩),
        (hchar _).mpr (Or.inr ⟨r', hr'_lt, hp', by rw [hb2, hr'_eq]⟩)⟩

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$),
$\langle a^2 \rangle \langle a b \rangle$ is a proper subgroup of $Q_n$. -/
theorem zpowers_a_sq_sup_zpowers_a_mul_b_ne_top {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) ≠ ⊤ := by
  intro htop
  have hb : b ∈ Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) := htop ▸ Subgroup.mem_top b
  rcases (mem_zpowers_a_sq_sup_zpowers_a_mul_b_iff hn h b).mp hb with
    ⟨r, -, -, hbr⟩ | ⟨r, hr_lt, hr_odd, hbr⟩
  · exact h.pow_a_ne_pow_a_mul_b hn r 0 (by simpa using hbr.symm)
  · have h0_lt : 0 < 2 ^ (n - 1) := pow_pos (by decide) _
    have h0r : (0 : ℕ) = r := (h.pow_a_mul_b_inj h0_lt hr_lt).mp (by simpa using hbr)
    subst h0r
    exact Nat.not_odd_zero hr_odd

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$),
$\langle a^2 \rangle \langle a b \rangle$ is a normal subgroup of $Q_n$. -/
theorem zpowers_a_sq_sup_zpowers_a_mul_b_normal {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b)).Normal := by
  refine normal_of_mem_iff_even_parity hn h _ ?_ ?_ ?_
    (mem_zpowers_a_sq_sup_zpowers_a_mul_b_iff hn h)
  · intro r hr r' hev
    rw [← Nat.not_even_iff_odd, ← Int.even_natCast, hev, Int.even_add]
    simpa [Int.even_natCast, Nat.not_even_iff_odd, even_two] using hr
  · intro r hr r' hev
    rw [← Nat.not_even_iff_odd, ← Int.even_natCast, hev, Int.even_sub]
    simpa [Int.even_natCast, Nat.not_even_iff_odd, even_two] using hr
  · intro r hr r' hev
    rw [← Nat.not_even_iff_odd, ← Int.even_natCast, hev, even_neg, Int.even_natCast]
    exact Nat.not_even_iff_odd.mpr hr

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$),
$\langle a^2 \rangle \langle b \rangle$ is a proper subgroup of $Q_n$. -/
theorem zpowers_a_sq_sup_zpowers_b_ne_top {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b ≠ ⊤ := by
  intro htop
  have ha : a ∈ Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b := htop ▸ Subgroup.mem_top a
  rcases (mem_zpowers_a_sq_sup_zpowers_b_iff hn h a).mp ha with
    ⟨r, hr_lt, hr_even, har⟩ | ⟨r, -, -, har⟩
  · exact a_notMem_zpowers_a_sq hn h ((mem_zpowers_a_sq_iff hn h a).mpr ⟨r, hr_lt, hr_even, har⟩)
  · exact h.pow_a_ne_pow_a_mul_b hn 1 r (by simpa using har)

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$),
$\langle a^2 \rangle \langle b \rangle$ is a normal subgroup of $Q_n$. -/
theorem zpowers_a_sq_sup_zpowers_b_normal {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b).Normal := by
  refine normal_of_mem_iff_even_parity hn h _ ?_ ?_ ?_
    (mem_zpowers_a_sq_sup_zpowers_b_iff hn h)
  · intro r hr r' hev
    rw [← Int.even_natCast, hev]
    exact ((Int.even_natCast r).mpr hr).add even_two
  · intro r hr r' hev
    rw [← Int.even_natCast, hev]
    exact ((Int.even_natCast r).mpr hr).sub even_two
  · intro r hr r' hev
    rw [← Int.even_natCast, hev, even_neg, Int.even_natCast]
    exact hr

end NormalSubgroups

/-! ### 3. Conjugacy Classes and Inverses -/

section ConjugacyClasses

private lemma conj_by_pow_a_mul_b_eq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (h : IsQuaternionStdGenPair n a b) (m l : ℤ) :
    (a ^ l)⁻¹ * (a ^ m * b) * a ^ l = a ^ (m - 2 * l) * b ∧
    (a ^ l * b)⁻¹ * (a ^ m * b) * (a ^ l * b) = a ^ (2 * l - m) * b := by
  have h1 : (a ^ l)⁻¹ * (a ^ m * b) * a ^ l = a ^ (m - 2 * l) * b := by
    calc (a ^ l)⁻¹ * (a ^ m * b) * a ^ l = a ^ (m - l) * b * a ^ l := by
          rw [← zpow_neg, ← mul_assoc, ← zpow_add, add_comm (-l) m, ← sub_eq_add_neg]
      _ = a ^ (m - 2 * l) * b := by
          rw [h.zpow_mul_b_mul_zpow (m - l) l]; congr 2; ring
  have h2 : (a ^ l * b)⁻¹ * (a ^ m * b) * (a ^ l * b) = a ^ (2 * l - m) * b := by
    calc (a ^ l * b)⁻¹ * (a ^ m * b) * (a ^ l * b)
        = b⁻¹ * ((a ^ l)⁻¹ * (a ^ m * b) * a ^ l) * b := by group
      _ = (b⁻¹ * a ^ (m - 2 * l) * b) * b := by rw [h1]; simp only [mul_assoc]
      _ = a ^ (2 * l - m) * b := by
          rw [h.conj_zpow_eq_neg (m - 2 * l)]; congr 2; ring
  exact ⟨h1, h2⟩

/-- Conjugacy characterization for coset elements $a^m b$. -/
lemma isConj_pow_a_mul_b_iff {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (m : ℕ)
    (x : QuaternionGroupOfOrderTwoPow n) :
    IsConj (a ^ m * b) x ↔ ∃ r : ℕ, r < 2 ^ (n - 1) ∧ r % 2 = m % 2 ∧ x = a ^ r * b := by
  constructor
  · intro hconj
    rw [isConj_iff] at hconj
    obtain ⟨c, hc⟩ := hconj
    have hc' : (c⁻¹)⁻¹ * (a ^ m * b) * c⁻¹ = x := by simpa using hc
    rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) c⁻¹ with
      ⟨l, -, hceq⟩ | ⟨l, -, hceq⟩
    · have hconj1 := (conj_by_pow_a_mul_b_eq h (m : ℤ) (l : ℤ)).1
      rw [zpow_natCast, zpow_natCast] at hconj1
      obtain ⟨r, hr_lt, hr_eq, hr_even⟩ := exists_lt_zpow_eq hn h ((m : ℤ) - 2 * (l : ℤ))
      refine ⟨r, hr_lt, (mod_two_eq_iff_even_iff r m).mpr ?_, by rw [← hc', hceq, hconj1, hr_eq]⟩
      rw [← hr_even, Int.even_sub, ← Int.even_natCast]; simp [even_two]
    · have hconj2 := (conj_by_pow_a_mul_b_eq h (m : ℤ) (l : ℤ)).2
      rw [zpow_natCast, zpow_natCast] at hconj2
      obtain ⟨r, hr_lt, hr_eq, hr_even⟩ := exists_lt_zpow_eq hn h (2 * (l : ℤ) - (m : ℤ))
      refine ⟨r, hr_lt, (mod_two_eq_iff_even_iff r m).mpr ?_, by rw [← hc', hceq, hconj2, hr_eq]⟩
      rw [← hr_even, Int.even_sub, ← Int.even_natCast]; simp [even_two]
  · rintro ⟨r, -, hmod, rfl⟩
    have hev : Even ((m : ℤ) - (r : ℤ)) := by
      rw [Int.even_sub, Int.even_natCast, Int.even_natCast]
      exact ((mod_two_eq_iff_even_iff r m).mp hmod).symm
    obtain ⟨k, hk⟩ := hev
    have hmk : (m : ℤ) - 2 * k = r := by omega
    have hconj1 := (conj_by_pow_a_mul_b_eq h (m : ℤ) k).1
    rw [zpow_natCast, hmk, zpow_natCast] at hconj1
    exact isConj_iff.mpr ⟨(a ^ k)⁻¹, by simpa [mul_assoc] using hconj1⟩

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), the conjugacy class of $a^2 b$
is $\{a^r b \mid r \text{ even},\, 0 \le r < 2^{n - 1}\}$. -/
theorem conjClass_a_sq_mul_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    {x : QuaternionGroupOfOrderTwoPow n | IsConj (a ^ 2 * b) x} =
      {x : QuaternionGroupOfOrderTwoPow n | ∃ r : ℕ, Even r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
  ext x
  simp only [Set.mem_ofPred_eq, isConj_pow_a_mul_b_iff hn h 2 x, Nat.even_iff]
  exact ⟨fun ⟨r, hr_lt, hmod, hx⟩ ↦ ⟨r, hmod, hr_lt, hx⟩,
    fun ⟨r, hmod, hr_lt, hx⟩ ↦ ⟨r, hr_lt, hmod, hx⟩⟩

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$), the conjugacy class of $a b$
is $\{a^r b \mid r \text{ odd},\, 0 < r < 2^{n - 1}\}$. -/
theorem conjClass_a_mul_b {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    {x : QuaternionGroupOfOrderTwoPow n | IsConj (a * b) x} =
      {x : QuaternionGroupOfOrderTwoPow n |
        ∃ r : ℕ, Odd r ∧ 0 < r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [show a * b = a ^ 1 * b by rw [pow_one], isConj_pow_a_mul_b_iff hn h 1 x]
  constructor
  · rintro ⟨r, hr_lt, hmod, hx⟩
    have hodd : Odd r := Nat.odd_iff.mpr hmod
    exact ⟨r, hodd, hodd.pos, hr_lt, hx⟩
  · rintro ⟨r, hodd, -, hr_lt, hx⟩
    exact ⟨r, hr_lt, Nat.odd_iff.mp hodd, hx⟩

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$) and $m \in \mathbb{N}$, the
conjugacy class of $a^m$ is $\{a^m, (a^m)^{-1}\}$. -/
theorem conjClass_a_pow {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (m : ℕ) :
    {x : QuaternionGroupOfOrderTwoPow n | IsConj (a ^ m) x} = {a ^ m, (a ^ m)⁻¹} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hconj
    rw [isConj_iff] at hconj
    obtain ⟨c, hc⟩ := hconj
    have hc' : (c⁻¹)⁻¹ * a ^ m * c⁻¹ = x := by simpa using hc
    rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) c⁻¹ with
      ⟨l, -, hceq⟩ | ⟨l, -, hceq⟩
    · have hcomm : Commute (a ^ l)⁻¹ (a ^ m) := ((Commute.refl a).pow_left l).inv_left.pow_right m
      left; rw [← hc', hceq, hcomm.eq, mul_assoc, inv_mul_cancel, mul_one]
    · have hcomm : Commute (a ^ l)⁻¹ (a ^ m) := ((Commute.refl a).pow_left l).inv_left.pow_right m
      right
      calc x = (a ^ l * b)⁻¹ * a ^ m * (a ^ l * b) := by rw [← hc', hceq]
        _ = b⁻¹ * ((a ^ l)⁻¹ * a ^ m * a ^ l) * b := by group
        _ = b⁻¹ * a ^ m * b := by rw [hcomm.eq]; simp only [mul_assoc, inv_mul_cancel, mul_one]
        _ = (a ^ m)⁻¹ := by
            rw [← zpow_natCast, h.conj_zpow_eq_neg m, zpow_neg, zpow_natCast]
  · rintro (rfl | rfl)
    · exact IsConj.refl _
    · refine isConj_iff.mpr ⟨b⁻¹, ?_⟩
      rw [inv_inv, ← zpow_natCast, h.conj_zpow_eq_neg m, zpow_neg, zpow_natCast]

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$) and $m \in \mathbb{N}$, the
conjugacy class of $a^m$ is $\{a^m, a^{-m}\}$. -/
theorem conjClass_a_pow_zpow {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (m : ℕ) :
    {x : QuaternionGroupOfOrderTwoPow n | IsConj (a ^ m) x} = {a ^ m, a ^ (-(m : ℤ))} := by
  rw [conjClass_a_pow hn h m, ← zpow_natCast a m, ← zpow_neg]

/-- Coset normal form of $(a^m b)^{-1}$ preserving exponent parity. -/
lemma inv_pow_a_mul_b_eq {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) (m : ℕ) :
    ∃ m' : ℕ, m' < 2 ^ (n - 1) ∧ (Even m' ↔ Even m) ∧ (a ^ m * b)⁻¹ = a ^ m' * b := by
  have hmul : (a ^ m * b) * (a ^ ((m : ℤ) + (2 : ℤ) ^ (n - 2)) * b) = 1 := by
    rw [← zpow_natCast a m, h.zpow_mul_b_mul_zpow_mul_b m ((m : ℤ) + (2 : ℤ) ^ (n - 2))]
    have h0 : (m : ℤ) - ((m : ℤ) + (2 : ℤ) ^ (n - 2)) + (2 : ℤ) ^ (n - 2) = 0 := by ring
    rw [h0, zpow_zero]
  have hinv : (a ^ m * b)⁻¹ = a ^ ((m : ℤ) + (2 : ℤ) ^ (n - 2)) * b :=
    inv_eq_of_mul_eq_one_right hmul
  obtain ⟨m', hm'_lt, hm'_eq, hm'_even⟩ :=
    exists_lt_zpow_eq hn h ((m : ℤ) + (2 : ℤ) ^ (n - 2))
  have h2pow_even : Even ((2 : ℤ) ^ (n - 2)) := even_two.pow_of_ne_zero (by omega)
  have hev_iff : Even m' ↔ Even m := by
    rw [← hm'_even, Int.even_add, ← Int.even_natCast]
    simp [h2pow_even]
  exact ⟨m', hm'_lt, hev_iff, by rw [hinv, hm'_eq]⟩

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$) and even $m \in \mathbb{N}$,
$(a^m b)^{-1} = a^{m'} b$ for some even $0 \le m' < 2^{n - 1}$. -/
theorem inv_pow_a_mul_b_of_even {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) {m : ℕ} (heven : Even m) :
    ∃ m' : ℕ, Even m' ∧ m' < 2 ^ (n - 1) ∧ (a ^ m * b)⁻¹ = a ^ m' * b := by
  obtain ⟨m', hm'_lt, hev, hinv⟩ := inv_pow_a_mul_b_eq hn h m
  exact ⟨m', hev.mpr heven, hm'_lt, hinv⟩

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$) and odd $m \in \mathbb{N}$,
$(a^m b)^{-1} = a^{m'} b$ for some odd $0 < m' < 2^{n - 1}$. -/
theorem inv_pow_a_mul_b_of_odd {n : ℕ} {a b : QuaternionGroupOfOrderTwoPow n}
    (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) {m : ℕ} (hodd : Odd m) :
    ∃ m' : ℕ, Odd m' ∧ 0 < m' ∧ m' < 2 ^ (n - 1) ∧ (a ^ m * b)⁻¹ = a ^ m' * b := by
  obtain ⟨m', hm'_lt, hev, hinv⟩ := inv_pow_a_mul_b_eq hn h m
  have hm'_odd : Odd m' := by
    rw [← Nat.not_even_iff_odd, hev, Nat.not_even_iff_odd]
    exact hodd
  exact ⟨m', hm'_odd, hm'_odd.pos, hm'_lt, hinv⟩

end ConjugacyClasses

/-! ### 4. Normally Generating Pairs -/

section NormallyGeneratingPairs

/-- For any standard generator pair $(a, b)$ of $Q_n$ ($n \ge 3$) and any normally generating
subset $S \subseteq Q_n$, there exist $x, y \in S$ with $x = a^\ell b$ ($0 \le \ell < 2^{n - 1}$)
such that either $y = a^m$ for some odd $0 < m < 2^{n - 1}$ or $y = a^m b$ for some
$0 \le m < 2^{n - 1}$ with $\ell \not\equiv m \pmod 2$. -/
theorem exists_pair_mem_of_normallyGenerates {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {S : Set (QuaternionGroupOfOrderTwoPow n)} (hS : NormallyGenerates S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ l < 2 ^ (n - 1), x = a ^ l * b ∧
      ((∃ m : ℕ, 0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
        (∃ m < 2 ^ (n - 1), l % 2 ≠ m % 2 ∧ y = a ^ m * b)) := by
  have hS_not_sub : ¬ S ⊆ (Subgroup.zpowers a : Set (QuaternionGroupOfOrderTwoPow n)) := by
    intro hsub
    have hnorm := zpowers_a_normal hn h
    have hle : Subgroup.normalClosure S ≤ Subgroup.zpowers a :=
      Subgroup.normalClosure_le_normal hsub
    rw [normallyGenerates_iff.mp hS, top_le_iff] at hle
    exact zpowers_a_ne_top hn h hle
  obtain ⟨x, hxS, hx_not⟩ := Set.not_subset.mp hS_not_sub
  obtain ⟨l, hl_lt, rfl⟩ :=
    (h.notMem_zpowers_iff_exists_lt hn (natCard_quaternionGroupOfOrderTwoPow hn) x).mp hx_not
  by_contra hnone
  push Not at hnone
  have hno := fun y hy ↦ hnone (a ^ l * b) hxS y hy l hl_lt rfl
  have hpow_even : ∀ y ∈ S, ∀ m < 2 ^ (n - 1), y = a ^ m → Even m := by
    rintro y hy m hm_lt rfl
    by_contra hm_neven
    have hm_odd : Odd m := Nat.not_even_iff_odd.mp hm_neven
    exact (hno (a ^ m) hy).1 m hm_odd.pos hm_lt hm_odd rfl
  have hcoset_mod : ∀ y ∈ S, ∀ m < 2 ^ (n - 1), y = a ^ m * b → l % 2 = m % 2 := by
    rintro y hy m hm_lt rfl
    by_contra hne
    exact (hno (a ^ m * b) hy).2 m hm_lt hne rfl
  rcases Nat.even_or_odd l with hl_even | hl_odd
  · have hsub : S ⊆ ((Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b :
        Subgroup (QuaternionGroupOfOrderTwoPow n)) : Set (QuaternionGroupOfOrderTwoPow n)) := by
      intro y hy
      rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) y with
        ⟨m, hm_lt, hym⟩ | ⟨m, hm_lt, hym⟩
      · exact (mem_zpowers_a_sq_sup_zpowers_b_iff hn h y).mpr
          (Or.inl ⟨m, hm_lt, hpow_even y hy m hm_lt hym, hym⟩)
      · have hm_even : Even m := by
          rw [Nat.even_iff, ← hcoset_mod y hy m hm_lt hym, ← Nat.even_iff]; exact hl_even
        exact (mem_zpowers_a_sq_sup_zpowers_b_iff hn h y).mpr
          (Or.inr ⟨m, hm_lt, hm_even, hym⟩)
    have hnorm := zpowers_a_sq_sup_zpowers_b_normal hn h
    have hle : Subgroup.normalClosure S ≤ Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b :=
      Subgroup.normalClosure_le_normal hsub
    rw [normallyGenerates_iff.mp hS, top_le_iff] at hle
    exact zpowers_a_sq_sup_zpowers_b_ne_top hn h hle
  · have hsub : S ⊆ ((Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) :
        Subgroup (QuaternionGroupOfOrderTwoPow n)) : Set (QuaternionGroupOfOrderTwoPow n)) := by
      intro y hy
      rcases h.eq_pow_or_pow_mul hn (natCard_quaternionGroupOfOrderTwoPow hn) y with
        ⟨m, hm_lt, hym⟩ | ⟨m, hm_lt, hym⟩
      · exact (mem_zpowers_a_sq_sup_zpowers_a_mul_b_iff hn h y).mpr
          (Or.inl ⟨m, hm_lt, hpow_even y hy m hm_lt hym, hym⟩)
      · have hm_odd : Odd m := by
          rw [Nat.odd_iff, ← hcoset_mod y hy m hm_lt hym, ← Nat.odd_iff]; exact hl_odd
        exact (mem_zpowers_a_sq_sup_zpowers_a_mul_b_iff hn h y).mpr
          (Or.inr ⟨m, hm_lt, hm_odd, hym⟩)
    have hnorm := zpowers_a_sq_sup_zpowers_a_mul_b_normal hn h
    have hle : Subgroup.normalClosure S ≤ Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) :=
      Subgroup.normalClosure_le_normal hsub
    rw [normallyGenerates_iff.mp hS, top_le_iff] at hle
    exact zpowers_a_sq_sup_zpowers_a_mul_b_ne_top hn h hle

private lemma mem_normalClosure_of_isConj {G : Type*} [Group G] {S : Set G} {s g : G}
    (hs : s ∈ Subgroup.normalClosure S) (hconj : IsConj s g) :
    g ∈ Subgroup.normalClosure S := by
  rw [isConj_iff] at hconj
  obtain ⟨c, rfl⟩ := hconj
  exact (Subgroup.normalClosure_normal (s := S)).conj_mem s hs c

/-- Sufficiency of a $2$-element subset $\{x, y\}$ as a bounded normally generating set of
cardinality at most $2$ in $Q_n$ ($n \ge 3$), for $x = a^\ell b$ ($\ell \in \mathbb{N}$) and
either $y = a^m$ (odd $0 < m < 2^{n - 1}$) or $y = a^m b$ ($0 \le m < 2^{n - 1}$,
$\ell \not\equiv m \pmod 2$). -/
theorem pair_mem_normalGenSetsBounded {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {l m : ℕ} {x y : QuaternionGroupOfOrderTwoPow n} (hx : x = a ^ l * b)
    (hy : (0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
      (m < 2 ^ (n - 1) ∧ l % 2 ≠ m % 2 ∧ y = a ^ m * b)) :
    ({x, y} : Set (QuaternionGroupOfOrderTwoPow n)) ∈
      normalGenSetsBounded (QuaternionGroupOfOrderTwoPow n) 2 := by
  refine (mem_normalGenSetsBounded_iff).mpr ⟨Set.toFinite _, ?_, ?_⟩
  · exact le_trans (Set.ncard_insert_le x {y}) (by simp)
  · rw [normallyGenerates_iff, eq_top_iff,
      ← h.closure_eq_top hn (natCard_quaternionGroupOfOrderTwoPow hn), Subgroup.closure_le]
    let N := Subgroup.normalClosure ({x, y} : Set (QuaternionGroupOfOrderTwoPow n))
    have hxN : x ∈ N := Subgroup.subset_normalClosure (by simp)
    have hyN : y ∈ N := Subgroup.subset_normalClosure (by simp)
    have hab : a ∈ N ∧ b ∈ N := by
      rcases hy with ⟨-, -, hm_odd, hy_eq⟩ | ⟨_, hmod, hy_eq⟩
      · have hcop : Nat.Coprime m (2 ^ (n - 1)) :=
          Nat.Coprime.pow_right _ ((Nat.prime_two.coprime_iff_not_dvd.mpr
            (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hm_odd))).symm)
        obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
        have haN : a ∈ N := by
          have ha_eq : a = (a ^ m) ^ u * (a ^ (2 ^ (n - 1))) ^ v := by
            rw [← zpow_natCast a m, ← zpow_natCast a (2 ^ (n - 1)), ← zpow_mul, ← zpow_mul,
              ← zpow_add, mul_comm (m : ℤ) u, mul_comm ((2 ^ (n - 1) : ℕ) : ℤ) v, huv, zpow_one]
          have hpow1 : a ^ (2 ^ (n - 1)) = 1 := by rw [← h.orderOf_a, pow_orderOf_eq_one]
          rw [ha_eq, hpow1, one_zpow, mul_one, ← hy_eq]
          exact Subgroup.zpow_mem N hyN u
        have hbN : b ∈ N := by
          have hb_eq : b = (a ^ l)⁻¹ * x := by rw [hx, inv_mul_cancel_left]
          rw [hb_eq]
          exact Subgroup.mul_mem N (Subgroup.inv_mem N (Subgroup.pow_mem N haN l)) hxN
        exact ⟨haN, hbN⟩
      · have mem_of_mod : ∀ r < 2 ^ (n - 1), a ^ r * b ∈ N := fun r hr_lt ↦ by
          rcases (by omega : r % 2 = l % 2 ∨ r % 2 = m % 2) with hrl | hrm
          · refine mem_normalClosure_of_isConj hxN ?_
            rw [hx, isConj_pow_a_mul_b_iff hn h l]; exact ⟨r, hr_lt, hrl, rfl⟩
          · refine mem_normalClosure_of_isConj hyN ?_
            rw [hy_eq, isConj_pow_a_mul_b_iff hn h m]; exact ⟨r, hr_lt, hrm, rfl⟩
        have hbN : b ∈ N := by simpa using mem_of_mod 0 (pow_pos (by decide) _)
        have h1_lt : 1 < 2 ^ (n - 1) := by
          calc 1 < 2 ^ 2 := by decide
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have habN : a * b ∈ N := by simpa using mem_of_mod 1 h1_lt
        have haN : a ∈ N := by
          have ha_eq : a = (a * b) * b⁻¹ := by group
          rw [ha_eq]
          exact Subgroup.mul_mem N habN (Subgroup.inv_mem N hbN)
        exact ⟨haN, hbN⟩
    rintro g (rfl | rfl)
    · exact hab.1
    · exact hab.2

/-- Sufficiency of a $2$-element subset $\{x, y\}$ as a finite normally generating set in $Q_n$
($n \ge 3$), for $x = a^\ell b$ ($\ell \in \mathbb{N}$) and either $y = a^m$ (odd
$0 < m < 2^{n - 1}$) or $y = a^m b$ ($0 \le m < 2^{n - 1}$, $\ell \not\equiv m \pmod 2$). -/
theorem pair_mem_normalGenSets {n : ℕ}
    {a b : QuaternionGroupOfOrderTwoPow n} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b)
    {l m : ℕ} {x y : QuaternionGroupOfOrderTwoPow n} (hx : x = a ^ l * b)
    (hy : (0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
      (m < 2 ^ (n - 1) ∧ l % 2 ≠ m % 2 ∧ y = a ^ m * b)) :
    ({x, y} : Set (QuaternionGroupOfOrderTwoPow n)) ∈
      normalGenSets (QuaternionGroupOfOrderTwoPow n) :=
  normalGenSetsBounded_subset_normalGenSets _ 2
    (pair_mem_normalGenSetsBounded hn h hx hy)

end NormallyGeneratingPairs

end IsQuaternionStdGenPair

end Papers.arxiv_2401_09645

end
