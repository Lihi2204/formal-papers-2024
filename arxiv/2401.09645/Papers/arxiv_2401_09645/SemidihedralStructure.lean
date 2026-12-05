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
public import Papers.arxiv_2401_09645.TwoGroupGenerators

/-!
# Normal Subgroups, Conjugacy Classes, and Normal Generation in Semidihedral $2$-Groups

This module formalizes the structural preliminaries for semidihedral $2$-groups ($SD_n$, $n \ge 4$)
from Section 2 of Aseeri--Kaspczyk (`arXiv:2401.09645v1`), working inside
`namespace Papers.«arxiv-2401.09645»` on arbitrary semidihedral standard generator pairs `(a, b)`
satisfying `IsSemidihedralStdGenPair n a b`:

- Multiplication and parity power formulas (`\label{easycalculation1}`,
  `\label{UsefulcalculationsSDnn}`).
- Proper normal subgroups $\langle a \rangle$, $\langle a^2 \rangle \langle a b \rangle$, and
  $\langle a^2 \rangle \langle b \rangle$ (`\label{normalsubsinSDN}`).
- Conjugacy classes of $a^2 b$, $a b$, and $a^m$, and coset inversion
  (`\label{conjugacyclassesinSDn}`).
- Minimal $2$-element normally generating pairs and $\Delta_2(G) = \Delta(G)$
  (`\label{normallygeneratinfsetinSDn}`, `\label{delta2SDn=deltaSDn}`).

## Main declarations

- `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.zpow_mul_b_mul_zpow_mul_b`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.zpow_mul_b_mul_zpow`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.usefulCalculations`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.zpow_neg_one_add_pow_two`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.pow_two_pow_sub_one_zpow`.
- `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.zpowers_a_ne_top`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.normal_zpowers_a`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.normal_zpowers_sq_sup_zpowers_mul`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.normal_zpowers_sq_sup_zpowers_b`.
- `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjClass_sq_mul_b`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjClass_a_mul_b`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjClass_pow_a`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.conjClass_pow_a'`.
- `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.exists_pair_of_normallyGenerates`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.boundedConjDiameter_two_eq_conjugacyDiameter`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{normalsubsinSDN}`, `\label{easycalculation1}`,
  `\label{conjugacyclassesinSDn}`, `\label{normallygeneratinfsetinSDn}`,
  `\label{UsefulcalculationsSDnn}`, `\label{delta2SDn=deltaSDn}`).
-/

public section

namespace Papers.arxiv_2401_09645

open Group
open scoped Pointwise

namespace IsSemidihedralStdGenPair

section Helpers

/-- Conjugacy characterization $x = g^{-1} u g$. -/
lemma isConj_iff_inv_mul_mul {G : Type*} [Group G] {u x : G} :
    IsConj u x ↔ ∃ g : G, g⁻¹ * u * g = x := by
  rw [isConj_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by simpa [mul_assoc] using hc⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa [mul_assoc] using hg⟩⟩

/-- Integer powers of $a$ depend only on exponent modulo $2^{n - 1}$. -/
lemma zpow_a_eq_zpow_a_of_modEq {G : Type*} [Group G] {n : ℕ} {a b : G}
    (h : IsSemidihedralStdGenPair n a b) {z₁ z₂ : ℤ}
    (hmod : z₁ ≡ z₂ [ZMOD (2 ^ (n - 1) : ℕ)]) : a ^ z₁ = a ^ z₂ := by
  rw [zpow_eq_zpow_iff_modEq, h.orderOf_a]; exact hmod

private lemma even_two_pow_sub_two {n : ℕ} (hn : 4 ≤ n) : Even (2 ^ (n - 2)) :=
  even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))

private lemma even_two_pow_sub_one {n : ℕ} (hn : 4 ≤ n) : Even (2 ^ (n - 1)) :=
  even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))

/-- $2^{n - 2}$ is an even integer for $n \ge 4$. -/
lemma int_even_two_pow_sub_two {n : ℕ} (hn : 4 ≤ n) : Even ((2 : ℤ) ^ (n - 2)) := by
  exact_mod_cast even_two_pow_sub_two hn

/-- Reduction of $a^z$ ($z \in \mathbb{Z}$) to $a^r$ ($0 \le r < 2^{n - 1}$) with matching
parity. -/
lemma exists_lt_zpow_a_eq_and_parity {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n) {a b : G}
    (h : IsSemidihedralStdGenPair n a b) (z : ℤ) :
    ∃ r : ℕ, r < 2 ^ (n - 1) ∧ a ^ z = a ^ r ∧ (Even r ↔ Even z) := by
  let M : ℕ := 2 ^ (n - 1); have hM_pos : 0 < M := by positivity
  let r : ℕ := Int.toNat (z % (M : ℤ))
  have hr_nonneg : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr hM_pos.ne')
  have hr_lt : r < M := by
    have hlt : (r : ℤ) < (M : ℤ) := by
      dsimp only [r]; rw [Int.toNat_of_nonneg hr_nonneg]; exact Int.emod_lt_of_pos z (by positivity)
    exact_mod_cast hlt
  have hrz : (r : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have ha_eq : a ^ z = a ^ r := by
    rw [← zpow_natCast]; exact h.zpow_a_eq_zpow_a_of_modEq (hrz ▸ (Int.mod_modEq z (M : ℤ)).symm)
  have hdvd : (2 : ℤ) ∣ (M : ℤ) := by exact_mod_cast even_iff_two_dvd.mp (even_two_pow_sub_one hn)
  exact ⟨r, hr_lt, ha_eq, by
    rw [← Int.even_natCast, hrz, Int.even_iff, Int.even_iff, Int.emod_emod_of_dvd z hdvd]⟩

/-- Abelianization homomorphism $G \to (\mathbb{Z}/2\mathbb{Z})^2$ induced by $(a, b)$. -/
noncomputable def abHom {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Nat.card G = 2 ^ n) {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    G →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (SemidihedralGroup.abelianizationHom (n - 4)).comp (h.mulEquiv hn hcard).symm.toMonoidHom

/-- Value of `abHom` on $a$. -/
lemma abHom_a {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    abHom hn hcard h a = (Multiplicative.ofAdd (1 : ZMod 2), 1) := by
  simp only [abHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h.mulEquiv_symm_a,
    SemidihedralGroup.abelianizationHom_apply, SplitMetacyclicGroup.left_a,
    SplitMetacyclicGroup.right_a, toAdd_ofAdd, map_one]

private lemma abHom_b {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    abHom hn hcard h b = (1, Multiplicative.ofAdd (1 : ZMod 2)) := by
  simp only [abHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h.mulEquiv_symm_b,
    SemidihedralGroup.abelianizationHom_apply, SplitMetacyclicGroup.left_s,
    SplitMetacyclicGroup.right_s, toAdd_one, map_zero, ofAdd_zero]

/-- Value of `abHom` on $a^r$. -/
lemma abHom_pow_a {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) (r : ℕ) :
    abHom hn hcard h (a ^ r) = (Multiplicative.ofAdd (r : ZMod 2), 1) := by
  rw [map_pow, abHom_a hn hcard h]; refine Prod.ext ?_ (one_pow r)
  change (Multiplicative.ofAdd (1 : ZMod 2)) ^ r = Multiplicative.ofAdd (r : ZMod 2)
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]

/-- Value of `abHom` on $a^r b$. -/
lemma abHom_pow_a_mul_b {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Nat.card G = 2 ^ n) {a b : G} (h : IsSemidihedralStdGenPair n a b) (r : ℕ) :
    abHom hn hcard h (a ^ r * b) =
      (Multiplicative.ofAdd (r : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [map_mul, abHom_pow_a hn hcard h r, abHom_b hn hcard h]; exact Prod.ext (mul_one _) (one_mul _)

private lemma abHom_inv_self (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    p⁻¹ = p := by revert p; decide

/-- Every element of $\mathrm{Conj}_G(S^{\pm 1})$ shares its `abHom` image with some $s \in S$. -/
lemma exists_mem_abHom_eq_of_mem_conjSymm {G : Type*} [Group G] {n : ℕ} (hn : 4 ≤ n)
    (hcard : Nat.card G = 2 ^ n) {a b : G} (h : IsSemidihedralStdGenPair n a b) {S : Set G}
    {x : G} (hx : x ∈ conjSymm S) : ∃ s ∈ S, abHom hn hcard h x = abHom hn hcard h s := by
  rcases (mem_conjSymm_iff.mp hx) with ⟨g, s, hs, rfl⟩
  have hconj : abHom hn hcard h (g⁻¹ * s * g) = abHom hn hcard h s := by
    rw [map_mul, map_mul, map_inv, mul_comm (abHom hn hcard h g)⁻¹ (abHom hn hcard h s),
      mul_assoc, inv_mul_cancel, mul_one]
  rw [hconj]
  exact hs.elim (fun hs_mem ↦ ⟨s, hs_mem, rfl⟩)
    fun hsi_mem ↦ ⟨s⁻¹, hsi_mem, by rw [map_inv, abHom_inv_self]⟩

private lemma zmod_two_natCast_eq_zero_iff (r : ℕ) : (r : ZMod 2) = 0 ↔ Even r := by
  rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd]

private lemma zmod_two_natCast_eq_one_iff (r : ℕ) : (r : ZMod 2) = 1 ↔ Odd r := by
  rw [← Nat.not_even_iff_odd, ← zmod_two_natCast_eq_zero_iff]
  exact (by decide : ∀ u : ZMod 2, u = 1 ↔ u ≠ 0) _

end Helpers

/-! ### 1. Multiplication and Conjugation Calculations for Standard Generator Pairs -/

section UsefulCalculations

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

private lemma conj_eq_zpow (h : IsSemidihedralStdGenPair n a b) :
    b * a * b = a ^ (-1 + (2 : ℤ) ^ (n - 2)) := by
  rw [h.conj_eq, ← zpow_natCast, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_neg_add]

/-- Conjugation of $a^m$ by $b$: $b a^m b = (a^{-1 + 2^{n - 2}})^m$. -/
lemma b_mul_zpow_mul_b (h : IsSemidihedralStdGenPair n a b) (m : ℤ) :
    b * a ^ m * b = (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m := by
  calc b * a ^ m * b = b * a ^ m * b⁻¹ := by rw [h.b_inv]
    _ = (b * a * b⁻¹) ^ m := by rw [← conj_zpow]
    _ = (b * a * b) ^ m := by rw [h.b_inv]
    _ = (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m := by rw [h.conj_eq_zpow]

private lemma b_mul_zpow_mul_b_eq_zpow (h : IsSemidihedralStdGenPair n a b) (m : ℤ) :
    b * a ^ m * b = a ^ (-m + (2 : ℤ) ^ (n - 2) * m) := by
  rw [h.b_mul_zpow_mul_b m, ← zpow_mul]; congr 1; ring

/-- Product of two coset elements:
$a^{m_1} b \cdot a^{m_2} b = a^{m_1 - m_2 + 2^{n - 2} m_2}$. -/
theorem zpow_mul_b_mul_zpow_mul_b (h : IsSemidihedralStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * (a ^ m₂ * b) = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) := by
  calc a ^ m₁ * b * (a ^ m₂ * b) = a ^ m₁ * (b * a ^ m₂ * b) := by group
    _ = a ^ m₁ * a ^ (-m₂ + (2 : ℤ) ^ (n - 2) * m₂) := by rw [h.b_mul_zpow_mul_b_eq_zpow m₂]
    _ = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) := by rw [← zpow_add]; congr 1; ring

/-- Product of a coset element and a base power:
$a^{m_1} b \cdot a^{m_2} = a^{m_1 - m_2 + 2^{n - 2} m_2} b$. -/
theorem zpow_mul_b_mul_zpow (h : IsSemidihedralStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * a ^ m₂ = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) * b := by
  calc a ^ m₁ * b * a ^ m₂ = a ^ m₁ * b * a ^ m₂ * (b * b) := by rw [h.b_mul_self, mul_one]
    _ = (a ^ m₁ * b * (a ^ m₂ * b)) * b := by group
    _ = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) * b := by rw [h.zpow_mul_b_mul_zpow_mul_b]

/-- Combined multiplication laws for a semidihedral standard generator pair $(a, b)$:
$a^{m_1} b \cdot a^{m_2} b = a^{m_1 - m_2 + 2^{n - 2} m_2}$,
$a^{m_1} b \cdot a^{m_2} = a^{m_1 - m_2 + 2^{n - 2} m_2} b$, and
$a^{m_1} \cdot (a^{m_2} b) = a^{m_1 + m_2} b$. -/
theorem usefulCalculations (h : IsSemidihedralStdGenPair n a b) (m₁ m₂ : ℤ) :
    a ^ m₁ * b * (a ^ m₂ * b) = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) ∧
      a ^ m₁ * b * a ^ m₂ = a ^ (m₁ - m₂ + (2 : ℤ) ^ (n - 2) * m₂) * b ∧
      a ^ m₁ * (a ^ m₂ * b) = a ^ (m₁ + m₂) * b :=
  ⟨h.zpow_mul_b_mul_zpow_mul_b m₁ m₂, h.zpow_mul_b_mul_zpow m₁ m₂,
    by rw [← mul_assoc, ← zpow_add]⟩

end UsefulCalculations

section EasyCalculation

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

/-- When $n \ge 4$ and $m \in \mathbb{Z}$ is even, $(a^{-1 + 2^{n - 2}})^m = a^{-m}$. -/
theorem zpow_neg_one_add_pow_two_of_even (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {m : ℤ} (hm : Even m) : (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m = a ^ (-m) := by
  obtain ⟨k, rfl⟩ := hm
  have hpow : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  rw [← zpow_mul]; refine h.zpow_a_eq_zpow_a_of_modEq ?_
  rw [Int.modEq_iff_dvd]; exact ⟨-k, by push_cast; rw [hpow]; ring⟩

/-- When $n \ge 4$ and $m \in \mathbb{Z}$ is odd,
$(a^{-1 + 2^{n - 2}})^m = a^{-m} a^{2^{n - 2}}$. -/
theorem zpow_neg_one_add_pow_two_of_odd (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b)
    {m : ℤ} (hm : Odd m) :
    (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m = a ^ (-m) * a ^ (2 ^ (n - 2)) := by
  obtain ⟨k, rfl⟩ := hm
  have hpow : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  rw [← zpow_mul, ← zpow_natCast, ← zpow_add]; refine h.zpow_a_eq_zpow_a_of_modEq ?_
  rw [Int.modEq_iff_dvd]; exact ⟨-k, by push_cast; rw [hpow]; ring⟩

/-- For $n \ge 4$ and any $m \in \mathbb{Z}$,
$(a^{-1 + 2^{n - 2}})^m = a^{-m}$ if $m$ is even and $a^{-m} a^{2^{n - 2}}$ if $m$ is odd. -/
theorem zpow_neg_one_add_pow_two (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) (m : ℤ) :
    (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m =
      if Even m then a ^ (-m) else a ^ (-m) * a ^ (2 ^ (n - 2)) := by
  split_ifs with hm
  · exact h.zpow_neg_one_add_pow_two_of_even hn hm
  · exact h.zpow_neg_one_add_pow_two_of_odd hn (Int.not_even_iff_odd.mp hm)

/-- Natural-exponent variant of `zpow_neg_one_add_pow_two`:
$(a^{2^{n - 2} - 1})^m = a^{-m}$ if $m$ is even and $a^{-m} a^{2^{n - 2}}$ if $m$ is odd. -/
theorem pow_two_pow_sub_one_zpow (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) (m : ℤ) :
    (a ^ (2 ^ (n - 2) - 1)) ^ m =
      if Even m then a ^ (-m) else a ^ (-m) * a ^ (2 ^ (n - 2)) := by
  have heq : a ^ (2 ^ (n - 2) - 1) = a ^ (-1 + (2 : ℤ) ^ (n - 2)) := by
    rw [← zpow_natCast, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_neg_add]
  rw [heq]; exact h.zpow_neg_one_add_pow_two hn m

end EasyCalculation

/-! ### 2. Proper Normal Subgroups and Conjugacy Classes -/

section NormalSubgroups

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

/-- For $n \ge 4$, $\langle a \rangle \ne \top$ in a group with semidihedral standard generator
pair $(a, b)$. -/
theorem zpowers_a_ne_top (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers a ≠ ⊤ := fun htop ↦
  h.b_notMem_zpowers_a hn (htop ▸ Subgroup.mem_top b)

/-- For $n \ge 4$ and $|G| = 2^n$, $\langle a \rangle$ is normal in $G$. -/
theorem normal_zpowers_a (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) : (Subgroup.zpowers a).Normal := by
  let χ : G →* Multiplicative (ZMod 2) :=
    (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).comp (abHom hn hcard h)
  have hker : Subgroup.zpowers a = χ.ker := by
    ext g; rw [MonoidHom.mem_ker]
    rcases h.eq_pow_or_pow_mul hn hcard g with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · simp only [χ, MonoidHom.comp_apply, MonoidHom.coe_snd, abHom_pow_a,
        pow_mem (Subgroup.mem_zpowers a) r]
    · simp only [χ, MonoidHom.comp_apply, MonoidHom.coe_snd, abHom_pow_a_mul_b]
      refine ⟨fun hm ↦ ?_, fun h1 ↦
        absurd (Multiplicative.ofAdd.injective (ofAdd_zero.symm.trans h1.symm)) (by decide)⟩
      have hb1 : b ∈ Subgroup.zpowers a := by
        have hmem := Subgroup.mul_mem _
          (Subgroup.inv_mem _ (pow_mem (Subgroup.mem_zpowers a) r)) hm
        rwa [inv_mul_cancel_left] at hmem
      exact False.elim (h.b_notMem_zpowers_a hn hb1)
  rw [hker]; exact χ.normal_ker

/-- The cyclic subgroup $\langle a^2 \rangle$ is normal in $G$. -/
theorem normal_zpowers_sq (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) : (Subgroup.zpowers (a ^ 2)).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hconj : g * (a ^ 2) * g⁻¹ ∈ Subgroup.zpowers (a ^ 2) := by
    rcases h.eq_pow_or_pow_mul hn hcard g with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · have hc : a ^ r * a ^ 2 * (a ^ r)⁻¹ = a ^ 2 := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
      rw [hc]; exact Subgroup.mem_zpowers _
    · have hba2 : b * a ^ 2 * b⁻¹ = (a ^ 2) ^ (2 ^ (n - 2) - 1) := by
        rw [← conj_pow, h.conj_inv_right, ← pow_mul, mul_comm, pow_mul]
      have hcomm : Commute (a ^ r) ((a ^ 2) ^ (2 ^ (n - 2) - 1)) := by
        rw [← pow_mul]; exact (Commute.refl a).pow_pow _ _
      have hc : (a ^ r * b) * a ^ 2 * (a ^ r * b)⁻¹ = (a ^ 2) ^ (2 ^ (n - 2) - 1) := by
        calc (a ^ r * b) * a ^ 2 * (a ^ r * b)⁻¹
            = a ^ r * (b * a ^ 2 * b⁻¹) * (a ^ r)⁻¹ := by simp only [mul_inv_rev, mul_assoc]
          _ = a ^ r * (a ^ 2) ^ (2 ^ (n - 2) - 1) * (a ^ r)⁻¹ := by rw [hba2]
          _ = (a ^ 2) ^ (2 ^ (n - 2) - 1) := by rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
      rw [hc]; exact pow_mem (Subgroup.mem_zpowers _) _
  have hpow : g * (a ^ 2) ^ k * g⁻¹ = (g * (a ^ 2) * g⁻¹) ^ k := by rw [conj_zpow]
  rw [hpow]; exact Subgroup.zpow_mem _ hconj k

private lemma sq_sup_zpowers_mul_eq_ker (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) =
      ((MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) *
        MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).comp
          (abHom hn hcard h)).ker := by
  let φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) :=
    MonoidHom.fst _ _ * MonoidHom.snd _ _
  change Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) = (φ.comp (abHom hn hcard h)).ker
  apply le_antisymm
  · rw [sup_le_iff, Subgroup.zpowers_le, Subgroup.zpowers_le]
    refine ⟨?_, ?_⟩
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      change (abHom hn hcard h (a ^ 2)).1 * (abHom hn hcard h (a ^ 2)).2 = 1
      rw [abHom_pow_a hn hcard h 2]; decide
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      have hab : a * b = a ^ (1 : ℕ) * b := by rw [pow_one]
      change (abHom hn hcard h (a * b)).1 * (abHom hn hcard h (a * b)).2 = 1
      rw [hab, abHom_pow_a_mul_b hn hcard h 1]; decide
  · intro g hg; rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg
    rcases h.eq_pow_or_pow_mul hn hcard g with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · change (abHom hn hcard h (a ^ r)).1 * (abHom hn hcard h (a ^ r)).2 = 1 at hg
      rw [abHom_pow_a hn hcard h r, mul_one, ← ofAdd_zero,
        Multiplicative.ofAdd.injective.eq_iff, zmod_two_natCast_eq_zero_iff] at hg
      obtain ⟨k, rfl⟩ := hg
      exact (by rw [← two_mul, pow_mul] : a ^ (k + k) = (a ^ 2) ^ k) ▸
        Subgroup.mem_sup_left (pow_mem (Subgroup.mem_zpowers (a ^ 2)) k)
    · change (abHom hn hcard h (a ^ r * b)).1 * (abHom hn hcard h (a ^ r * b)).2 = 1 at hg
      rw [abHom_pow_a_mul_b hn hcard h r, ← ofAdd_add, ← ofAdd_zero,
        Multiplicative.ofAdd.injective.eq_iff] at hg
      obtain ⟨k, rfl⟩ := (zmod_two_natCast_eq_one_iff r).mp
        ((by decide : ∀ u : ZMod 2, u + 1 = 0 → u = 1) _ hg)
      exact (by rw [pow_add, pow_one, pow_mul, mul_assoc] :
          a ^ (2 * k + 1) * b = (a ^ 2) ^ k * (a * b)) ▸
        Subgroup.mul_mem_sup (pow_mem (Subgroup.mem_zpowers (a ^ 2)) k)
          (Subgroup.mem_zpowers (a * b))

private lemma sq_sup_zpowers_b_eq_ker (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b =
      ((MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).comp
        (abHom hn hcard h)).ker := by
  apply le_antisymm
  · rw [sup_le_iff, Subgroup.zpowers_le, Subgroup.zpowers_le]
    refine ⟨?_, ?_⟩
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      change (abHom hn hcard h (a ^ 2)).1 = 1; rw [abHom_pow_a hn hcard h 2]; decide
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      change (abHom hn hcard h b).1 = 1; rw [abHom_b hn hcard h]
  · intro g hg; rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg
    rcases h.eq_pow_or_pow_mul hn hcard g with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
    · change (abHom hn hcard h (a ^ r)).1 = 1 at hg
      rw [abHom_pow_a hn hcard h r, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
        zmod_two_natCast_eq_zero_iff] at hg
      obtain ⟨k, rfl⟩ := hg
      exact (by rw [← two_mul, pow_mul] : a ^ (k + k) = (a ^ 2) ^ k) ▸
        Subgroup.mem_sup_left (pow_mem (Subgroup.mem_zpowers (a ^ 2)) k)
    · change (abHom hn hcard h (a ^ r * b)).1 = 1 at hg
      rw [abHom_pow_a_mul_b hn hcard h r, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
        zmod_two_natCast_eq_zero_iff] at hg
      obtain ⟨k, rfl⟩ := hg
      exact (by rw [← two_mul, pow_mul] : a ^ (k + k) * b = (a ^ 2) ^ k * b) ▸
        Subgroup.mul_mem_sup (pow_mem (Subgroup.mem_zpowers (a ^ 2)) k) (Subgroup.mem_zpowers b)

/-- For $n \ge 4$ and $|G| = 2^n$, $\langle a^2 \rangle \langle a b \rangle \ne \top$. -/
theorem zpowers_sq_sup_zpowers_mul_ne_top (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) ≠ ⊤ := by
  intro htop; rw [sq_sup_zpowers_mul_eq_ker hn hcard h] at htop
  have ha : ((MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) *
      MonoidHom.snd _ _).comp (abHom hn hcard h)) a = 1 :=
    MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top a)
  change (abHom hn hcard h a).1 * (abHom hn hcard h a).2 = 1 at ha
  rw [abHom_a hn hcard h] at ha; exact absurd ha (by decide)

/-- For $n \ge 4$ and $|G| = 2^n$, $\langle a^2 \rangle \langle a b \rangle$ is normal in $G$. -/
theorem normal_zpowers_sq_sup_zpowers_mul (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b)).Normal := by
  rw [sq_sup_zpowers_mul_eq_ker hn hcard h]; exact MonoidHom.normal_ker _

/-- For $n \ge 4$ and $|G| = 2^n$, $\langle a^2 \rangle \langle b \rangle \ne \top$. -/
theorem zpowers_sq_sup_zpowers_b_ne_top (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b ≠ ⊤ := by
  intro htop; rw [sq_sup_zpowers_b_eq_ker hn hcard h] at htop
  have ha : ((MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).comp
      (abHom hn hcard h)) a = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top a)
  change (abHom hn hcard h a).1 = 1 at ha; rw [abHom_a hn hcard h] at ha
  exact absurd (Multiplicative.ofAdd.injective (ha.trans ofAdd_zero.symm)) (by decide)

/-- For $n \ge 4$ and $|G| = 2^n$, $\langle a^2 \rangle \langle b \rangle$ is normal in $G$. -/
theorem normal_zpowers_sq_sup_zpowers_b (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b).Normal := by
  rw [sq_sup_zpowers_b_eq_ker hn hcard h]; exact MonoidHom.normal_ker _

/-- $\langle a^2 \rangle \langle a b \rangle = \langle a^2 \rangle \sqcup \langle a b \rangle$. -/
theorem coe_zpowers_sq_mul_zpowers_mul (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) : Set G) * (Subgroup.zpowers (a * b) : Set G) =
      ↑(Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b)) :=
  have : (Subgroup.zpowers (a ^ 2)).Normal := h.normal_zpowers_sq hn hcard
  (Subgroup.normal_mul _ _).symm

/-- $\langle a^2 \rangle \langle b \rangle = \langle a^2 \rangle \sqcup \langle b \rangle$. -/
theorem coe_zpowers_sq_mul_zpowers_b (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    (Subgroup.zpowers (a ^ 2) : Set G) * (Subgroup.zpowers b : Set G) =
      ↑(Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b) :=
  have : (Subgroup.zpowers (a ^ 2)).Normal := h.normal_zpowers_sq hn hcard
  (Subgroup.normal_mul _ _).symm

end NormalSubgroups

section ConjugacyClasses

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

private lemma conjClass_pow_mul_b (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) (m : ℕ) :
    {x : G | IsConj (a ^ m * b) x} =
      {x : G | ∃ r : ℕ, r % 2 = m % 2 ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
  ext x; simp only [Set.mem_ofPred_eq, isConj_iff_inv_mul_mul]
  have hpow1 : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have hconj_l : ∀ l : ℤ, (a ^ l)⁻¹ * (a ^ m * b) * a ^ l =
      a ^ ((m : ℤ) - 2 * l + (2 : ℤ) ^ (n - 2) * l) * b := fun l ↦ by
    rw [← zpow_natCast a m, ← zpow_neg, mul_assoc, h.zpow_mul_b_mul_zpow m l,
      (h.usefulCalculations (-l) _).2.2]; congr 2; ring
  constructor
  · rintro ⟨g, rfl⟩
    have hH_even : Even ((2 : ℤ) ^ (n - 2)) := int_even_two_pow_sub_two hn
    have finish : ∀ z : ℤ, (Even z ↔ Even (m : ℤ)) →
        ∃ r : ℕ, r % 2 = m % 2 ∧ r < 2 ^ (n - 1) ∧ a ^ z * b = a ^ r * b := by
      intro z hz; obtain ⟨r, hr_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn z
      have heven_diff : Even r ↔ Even m := by rw [hpar, hz, Int.even_natCast]
      have hmod : r % 2 = m % 2 := by
        rcases Nat.even_or_odd r with hr | hr <;> rcases Nat.even_or_odd m with hm | hm
        · rw [Nat.even_iff.mp hr, Nat.even_iff.mp hm]
        · exact absurd (heven_diff.mp hr) (Nat.not_even_iff_odd.mpr hm)
        · exact absurd (heven_diff.mpr hm) (Nat.not_even_iff_odd.mpr hr)
        · rw [Nat.odd_iff.mp hr, Nat.odd_iff.mp hm]
      exact ⟨r, hmod, hr_lt, by rw [ha_eq]⟩
    rcases h.eq_pow_or_pow_mul hn hcard g with ⟨l, -, rfl⟩ | ⟨l, -, rfl⟩
    · rw [← zpow_natCast a l, hconj_l l]; exact finish _ (by simp [parity_simps, hH_even])
    · have hexp : (a ^ l * b)⁻¹ * (a ^ m * b) * (a ^ l * b) =
          a ^ (2 * (l : ℤ) - (m : ℤ) + (2 : ℤ) ^ (n - 2) * ((m : ℤ) - (l : ℤ))) * b := by
        have h1 : (a ^ m * b) * (a ^ l * b) =
            a ^ ((m : ℤ) - (l : ℤ) + (2 : ℤ) ^ (n - 2) * (l : ℤ)) := by
          rw [← zpow_natCast a m, ← zpow_natCast a l, h.zpow_mul_b_mul_zpow_mul_b]
        calc (a ^ l * b)⁻¹ * (a ^ m * b) * (a ^ l * b)
            = b * a ^ (-(l : ℤ)) * ((a ^ m * b) * (a ^ l * b)) := by
              rw [mul_inv_rev, h.b_inv, ← zpow_natCast, zpow_neg, mul_assoc]
          _ = b * a ^ ((m : ℤ) - 2 * (l : ℤ) + (2 : ℤ) ^ (n - 2) * (l : ℤ)) * b * b := by
              rw [h1, mul_assoc, ← zpow_add,
                show -(l : ℤ) + ((m : ℤ) - l + (2 : ℤ) ^ (n - 2) * l) =
                  (m : ℤ) - 2 * l + (2 : ℤ) ^ (n - 2) * l by ring,
                mul_assoc, h.b_mul_self, mul_one]
          _ = a ^ (-(m - 2 * l + (2 : ℤ) ^ (n - 2) * l) +
                (2 : ℤ) ^ (n - 2) * (m - 2 * l + (2 : ℤ) ^ (n - 2) * l)) * b := by
              rw [h.b_mul_zpow_mul_b_eq_zpow]
          _ = a ^ (2 * (l : ℤ) - (m : ℤ) + (2 : ℤ) ^ (n - 2) * ((m : ℤ) - (l : ℤ))) * b := by
              congr 1; refine h.zpow_a_eq_zpow_a_of_modEq ?_
              have hdiv : ((2 : ℤ) ^ (n - 2)) ^ 2 = (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 3) := by
                rw [sq, ← pow_add, ← pow_add]; congr 1; omega
              rw [Int.modEq_iff_dvd]; refine ⟨-(2 : ℤ) ^ (n - 3) * l + l, ?_⟩; push_cast
              calc (2 * (l : ℤ) - m + (2 : ℤ) ^ (n - 2) * (m - l)) -
                    (-(m - 2 * l + (2 : ℤ) ^ (n - 2) * l) +
                      (2 : ℤ) ^ (n - 2) * (m - 2 * l + (2 : ℤ) ^ (n - 2) * l))
                  = 2 * (2 : ℤ) ^ (n - 2) * l - ((2 : ℤ) ^ (n - 2)) ^ 2 * l := by ring
                _ = (2 : ℤ) ^ (n - 1) * (-(2 : ℤ) ^ (n - 3) * l + l) := by rw [hdiv, hpow1]; ring
      rw [hexp]; exact finish _ (by simp [parity_simps, hH_even])
  · rintro ⟨r, hmod, _, rfl⟩
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ (r : ℤ) - (m : ℤ) := by omega
    by_cases ht_even : Even t
    · obtain ⟨k, rfl⟩ := ht_even
      refine ⟨a ^ (-(k + k)), ?_⟩
      rw [hconj_l (-(k + k)), ← zpow_natCast a r]
      congr 1; refine h.zpow_a_eq_zpow_a_of_modEq ?_; rw [Int.modEq_iff_dvd]
      exact ⟨k, by push_cast; rw [show (r : ℤ) = m + 2 * (k + k) by omega, hpow1]; ring⟩
    · obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp ht_even
      let l : ℤ := (2 : ℤ) ^ (n - 3) - (2 * k + 1)
      refine ⟨a ^ l, ?_⟩
      rw [hconj_l l, ← zpow_natCast a r]
      congr 1; refine h.zpow_a_eq_zpow_a_of_modEq ?_
      have hpow2 : (2 : ℤ) ^ (n - 2) = 2 * (2 : ℤ) ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
      have hpow3 : (2 : ℤ) ^ (n - 3) = 2 * (2 : ℤ) ^ (n - 4) := by rw [← pow_succ']; congr 1; omega
      rw [Int.modEq_iff_dvd]; refine ⟨k + 1 - (2 : ℤ) ^ (n - 4), ?_⟩
      push_cast; dsimp only [l]; rw [show (r : ℤ) = (m : ℤ) + 2 * (2 * k + 1) by omega]
      calc (m : ℤ) + 2 * (2 * k + 1) - (m - 2 * ((2 : ℤ) ^ (n - 3) - (2 * k + 1)) +
              (2 : ℤ) ^ (n - 2) * ((2 : ℤ) ^ (n - 3) - (2 * k + 1)))
          = (2 : ℤ) ^ (n - 2) * (2 + 2 * k - (2 : ℤ) ^ (n - 3)) := by rw [hpow2]; ring
        _ = (2 : ℤ) ^ (n - 1) * (k + 1 - (2 : ℤ) ^ (n - 4)) := by rw [hpow1, hpow3]; ring

/-- The conjugacy class of $a^2 b$ is $\{a^r b \mid r \text{ even},\ 0 \le r < 2^{n - 1}\}$. -/
theorem conjClass_sq_mul_b (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    {x : G | IsConj (a ^ 2 * b) x} =
      {x : G | ∃ r : ℕ, Even r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
  rw [h.conjClass_pow_mul_b hn hcard 2]; ext x; simp only [Set.mem_ofPred_eq, Nat.even_iff]

/-- The conjugacy class of $a b$ is $\{a^r b \mid r \text{ odd},\ 0 < r < 2^{n - 1}\}$. -/
theorem conjClass_a_mul_b (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) :
    {x : G | IsConj (a * b) x} =
      {x : G | ∃ r : ℕ, Odd r ∧ 0 < r ∧ r < 2 ^ (n - 1) ∧ x = a ^ r * b} := by
  have hab : a * b = a ^ 1 * b := by rw [pow_one]
  rw [hab, h.conjClass_pow_mul_b hn hcard 1]; ext x; simp only [Set.mem_ofPred_eq, Nat.odd_iff]
  exact ⟨fun ⟨r, hmod, hr, hx⟩ ↦ ⟨r, by omega, by omega, hr, hx⟩,
    fun ⟨r, hmod, _, hr, hx⟩ ↦ ⟨r, by omega, hr, hx⟩⟩

/-- Integer-exponent conjugacy class of $a^m$:
$\mathrm{Conj}_G(a^m) = \{a^m, (a^{-1 + 2^{n - 2}})^m\}$. -/
theorem conjClass_zpow_a (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) (m : ℤ) :
    {x : G | IsConj (a ^ m) x} = {a ^ m, (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m} := by
  ext x; simp only [Set.mem_ofPred_eq, isConj_iff_inv_mul_mul, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rcases h.eq_pow_or_pow_mul hn hcard g with ⟨l, -, rfl⟩ | ⟨l, -, rfl⟩
    · left; rw [← zpow_natCast a l, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
    · right
      have hl : (a ^ l * b)⁻¹ * a ^ m * (a ^ l * b) = b * a ^ m * b := by
        calc (a ^ l * b)⁻¹ * a ^ m * (a ^ l * b)
            = b * (a ^ (-(l : ℤ)) * a ^ m * a ^ (l : ℤ)) * b := by
              rw [mul_inv_rev, h.b_inv, ← zpow_natCast a l, zpow_neg]; simp only [mul_assoc]
          _ = b * a ^ m * b := by rw [← zpow_add, ← zpow_add, neg_add_cancel_comm]
      rw [hl, h.b_mul_zpow_mul_b m]
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨b, by rw [h.b_inv, h.b_mul_zpow_mul_b m]⟩

/-- Conjugacy class of $a^m$ (for all $m \in \mathbb{N}$, and in particular $0 \le m < 2^{n - 1}$):
$\mathrm{Conj}_G(a^m) = \{a^m, (a^{-1 + 2^{n - 2}})^m\}$. -/
theorem conjClass_pow_a (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) (m : ℕ) :
    {x : G | IsConj (a ^ m) x} = {a ^ m, (a ^ (-1 + (2 : ℤ) ^ (n - 2))) ^ m} := by
  simpa only [zpow_natCast] using h.conjClass_zpow_a hn hcard m

/-- Conjugacy class of $a^m$ written with natural exponent $2^{n - 2} - 1$:
$\mathrm{Conj}_G(a^m) = \{a^m, (a^{2^{n - 2} - 1})^m\}$. -/
theorem conjClass_pow_a' (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) (m : ℕ) :
    {x : G | IsConj (a ^ m) x} = {a ^ m, (a ^ (2 ^ (n - 2) - 1)) ^ m} := by
  have heq : a ^ (2 ^ (n - 2) - 1) = a ^ (-1 + (2 : ℤ) ^ (n - 2)) := by
    rw [← zpow_natCast, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_neg_add]
  rw [heq]; exact h.conjClass_pow_a hn hcard m

/-- If $0 \le m < 2^{n - 1}$ is even, then $(a^m b)^{-1} = a^{m'} b$ for some even
$0 \le m' < 2^{n - 1}$. -/
theorem inv_pow_mul_b_of_even (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) {m : ℕ}
    (hm_lt : m < 2 ^ (n - 1)) (hm_even : Even m) :
    ∃ m' : ℕ, Even m' ∧ m' < 2 ^ (n - 1) ∧ (a ^ m * b)⁻¹ = a ^ m' * b := by
  refine ⟨m, hm_even, hm_lt, inv_eq_of_mul_eq_one_right ?_⟩
  have hsq : (a ^ m * b) * (a ^ m * b) = a ^ ((2 : ℤ) ^ (n - 2) * (m : ℤ)) := by
    simpa only [sub_self, zero_add, zpow_natCast] using h.zpow_mul_b_mul_zpow_mul_b m m
  rw [hsq, ← zpow_zero a]; refine h.zpow_a_eq_zpow_a_of_modEq ?_
  obtain ⟨k, rfl⟩ := hm_even
  have hpow : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  rw [Int.modEq_zero_iff_dvd]; exact ⟨k, by push_cast; rw [hpow]; ring⟩

/-- If $0 < m < 2^{n - 1}$ is odd, then $(a^m b)^{-1} = a^{m'} b$ for some odd
$0 < m' < 2^{n - 1}$. -/
theorem inv_pow_mul_b_of_odd (hn : 4 ≤ n) (h : IsSemidihedralStdGenPair n a b) {m : ℕ}
    (hm_pos : 0 < m) (hm_lt : m < 2 ^ (n - 1)) (hm_odd : Odd m) :
    ∃ m' : ℕ, Odd m' ∧ 0 < m' ∧ m' < 2 ^ (n - 1) ∧ (a ^ m * b)⁻¹ = a ^ m' * b := by
  let H : ℕ := 2 ^ (n - 2)
  have hM : 2 ^ (n - 1) = 2 * H := by dsimp only [H]; rw [← pow_succ']; congr 1; omega
  have hH_even : Even H := even_two_pow_sub_two hn
  let m' : ℕ := if m < H then m + H else m - H
  have hm'_odd : Odd m' := by
    dsimp only [m']; split_ifs
    · exact hm_odd.add_even hH_even
    · obtain ⟨k, rfl⟩ := hm_odd; obtain ⟨j, hj⟩ := hH_even; exact ⟨k - j, by omega⟩
  have hm'_pos : 0 < m' := by
    dsimp only [m']; split_ifs
    · exact Nat.add_pos_left hm_pos H
    · have hne : m ≠ H := fun heq ↦ (Nat.not_even_iff_odd.mpr hm_odd) (heq ▸ hH_even)
      omega
  have hm'_lt : m' < 2 ^ (n - 1) := by dsimp only [m']; split_ifs <;> omega
  refine ⟨m', hm'_odd, hm'_pos, hm'_lt, inv_eq_of_mul_eq_one_right ?_⟩
  have hmul : (a ^ m * b) * (a ^ m' * b) =
      a ^ ((m : ℤ) - (m' : ℤ) + (2 : ℤ) ^ (n - 2) * (m' : ℤ)) := by
    simpa only [zpow_natCast] using h.zpow_mul_b_mul_zpow_mul_b m m'
  rw [hmul, ← zpow_zero a]; refine h.zpow_a_eq_zpow_a_of_modEq ?_
  obtain ⟨k, rfl⟩ := hm_odd
  have hdiv : ((2 : ℤ) ^ (n - 2)) ^ 2 = (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 3) := by
    rw [sq, ← pow_add, ← pow_add]; congr 1; omega
  have hpow1 : (2 : ℤ) ^ (n - 1) = 2 * (2 : ℤ) ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  rw [Int.modEq_zero_iff_dvd]; dsimp only [m']; split_ifs with hlt
  · refine ⟨k + (2 : ℤ) ^ (n - 3), ?_⟩
    dsimp only [H]; push_cast
    calc (2 * (k : ℤ) + 1) - (2 * k + 1 + (2 : ℤ) ^ (n - 2)) +
          (2 : ℤ) ^ (n - 2) * (2 * k + 1 + (2 : ℤ) ^ (n - 2))
        = 2 * (2 : ℤ) ^ (n - 2) * k + ((2 : ℤ) ^ (n - 2)) ^ 2 := by ring
      _ = (2 : ℤ) ^ (n - 1) * (k + (2 : ℤ) ^ (n - 3)) := by rw [hdiv, hpow1]; ring
  · refine ⟨k - (2 : ℤ) ^ (n - 3) + 1, ?_⟩
    have hge : H ≤ 2 * k + 1 := Nat.le_of_not_lt hlt
    rw [Nat.cast_sub hge]; dsimp only [H]; push_cast
    calc (2 * (k : ℤ) + 1) - (2 * k + 1 - (2 : ℤ) ^ (n - 2)) +
          (2 : ℤ) ^ (n - 2) * (2 * k + 1 - (2 : ℤ) ^ (n - 2))
        = 2 * (2 : ℤ) ^ (n - 2) * k + 2 * (2 : ℤ) ^ (n - 2) - ((2 : ℤ) ^ (n - 2)) ^ 2 := by ring
      _ = (2 : ℤ) ^ (n - 1) * (k - (2 : ℤ) ^ (n - 3) + 1) := by rw [hdiv, hpow1]; ring

end ConjugacyClasses

/-! ### 3. Normally Generating Subsets and Reduction to Two-Element Sets -/

section NormalGeneration

variable {G : Type*} [Group G] {n : ℕ} {a b : G}

/-- Any normally generating subset $S$ of $G$ contains a pair $(x, y)$ with $x = a^l b$
($0 \le l < 2^{n - 1}$) and either $y = a^m$ ($0 < m < 2^{n - 1}$ odd) or $y = a^m b$
($0 \le m < 2^{n - 1}$ with $l \not\equiv m \pmod 2$). -/
theorem exists_pair_of_normallyGenerates (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {S : Set G} (hS : NormallyGenerates S) :
    ∃ x ∈ S, ∃ y ∈ S, (∃ l < 2 ^ (n - 1), x = a ^ l * b ∧
      ((∃ m, 0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
        (∃ m < 2 ^ (n - 1), l % 2 ≠ m % 2 ∧ y = a ^ m * b))) := by
  have hx_ex : ∃ x ∈ S, x ∉ Subgroup.zpowers a := by
    by_contra hnone; push Not at hnone
    have : (Subgroup.zpowers a).Normal := h.normal_zpowers_a hn hcard
    have hle := Subgroup.normalClosure_le_normal hnone
    rw [normallyGenerates_iff.mp hS] at hle
    exact h.zpowers_a_ne_top hn (top_unique hle)
  obtain ⟨x, hxS, hx_not⟩ := hx_ex
  obtain ⟨l, hl, hxl⟩ := (h.notMem_zpowers_iff_exists_lt hn hcard x).mp hx_not
  by_contra hno_y; push Not at hno_y
  have hS_sub : S ⊆
      (if Even l then (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b : Subgroup G)
       else (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b) : Subgroup G)) := by
    intro y hyS
    rcases h.eq_pow_or_pow_mul hn hcard y with ⟨m, hm_lt, hym⟩ | ⟨m, hm_lt, hym⟩
    · have hm_even : Even m := by
        by_contra hm_neven
        have hm_odd := Nat.not_even_iff_odd.mp hm_neven
        exact (hno_y x hxS y hyS l hl hxl).1 m hm_odd.pos hm_lt hm_odd hym
      obtain ⟨k, rfl⟩ := hm_even
      have hmem2 : y ∈ Subgroup.zpowers (a ^ 2) := by
        rw [hym, ← two_mul, pow_mul]; exact pow_mem (Subgroup.mem_zpowers (a ^ 2)) k
      split_ifs <;> exact Subgroup.mem_sup_left hmem2
    · have hmod : l % 2 = m % 2 := by
        by_contra hne; exact (hno_y x hxS y hyS l hl hxl).2 m hm_lt hne hym
      split_ifs with hl_even
      · obtain ⟨k, rfl⟩ := (by rw [Nat.even_iff, ← hmod, ← Nat.even_iff]; exact hl_even : Even m)
        rw [hym, ← two_mul, pow_mul]
        exact Subgroup.mul_mem_sup (pow_mem (Subgroup.mem_zpowers (a ^ 2)) k)
          (Subgroup.mem_zpowers b)
      · obtain ⟨k, rfl⟩ := (by
          rw [Nat.odd_iff, ← hmod, ← Nat.odd_iff]; exact Nat.not_even_iff_odd.mp hl_even : Odd m)
        rw [hym, pow_add, pow_one, pow_mul, mul_assoc]
        exact Subgroup.mul_mem_sup (pow_mem (Subgroup.mem_zpowers (a ^ 2)) k)
          (Subgroup.mem_zpowers (a * b))
  split_ifs at hS_sub with hl_even
  · have : (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers b).Normal :=
      h.normal_zpowers_sq_sup_zpowers_b hn hcard
    exact h.zpowers_sq_sup_zpowers_b_ne_top hn hcard (top_unique
      (by rw [← normallyGenerates_iff.mp hS]; exact Subgroup.normalClosure_le_normal hS_sub))
  · have : (Subgroup.zpowers (a ^ 2) ⊔ Subgroup.zpowers (a * b)).Normal :=
      h.normal_zpowers_sq_sup_zpowers_mul hn hcard
    exact h.zpowers_sq_sup_zpowers_mul_ne_top hn hcard (top_unique
      (by rw [← normallyGenerates_iff.mp hS]; exact Subgroup.normalClosure_le_normal hS_sub))

/-- Any pair $\{a^l b, a^m\}$ with $m$ odd normally generates $G$. -/
theorem normallyGenerates_pair_pow_mul_pow_odd (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) (l : ℕ) {m : ℕ} (hm : Odd m) :
    NormallyGenerates ({a ^ l * b, a ^ m} : Set G) := by
  rw [normallyGenerates_iff, eq_top_iff, ← h.closure_eq_top hn hcard, Subgroup.closure_le]
  have ham : a ^ m ∈ Subgroup.normalClosure ({a ^ l * b, a ^ m} : Set G) :=
    Subgroup.subset_normalClosure (by simp)
  have hal : a ^ l * b ∈ Subgroup.normalClosure ({a ^ l * b, a ^ m} : Set G) :=
    Subgroup.subset_normalClosure (by simp)
  have hcop : Nat.Coprime m (2 ^ (n - 1)) :=
    Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr
      (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hm))).symm
  have hpos : 0 < 2 ^ (n - 1) := by positivity
  have : NeZero (2 ^ (n - 1)) := ⟨hpos.ne'⟩
  let u : (ZMod (2 ^ (n - 1)))ˣ := ZMod.unitOfCoprime m hcop
  let k : ℕ := (u⁻¹ : (ZMod (2 ^ (n - 1)))ˣ).val.val
  have hmk : m * k ≡ 1 [MOD 2 ^ (n - 1)] := by
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
    have hk_eq : (k : ZMod (2 ^ (n - 1))) = ((u⁻¹ : (ZMod (2 ^ (n - 1)))ˣ) : ZMod (2 ^ (n - 1))) :=
      ZMod.natCast_zmod_val _
    have hm_eq : (m : ZMod (2 ^ (n - 1))) = (u : ZMod (2 ^ (n - 1))) :=
      (ZMod.coe_unitOfCoprime m hcop).symm
    rw [Nat.cast_mul, Nat.cast_one, hm_eq, hk_eq, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have ha_mem : a ∈ Subgroup.normalClosure ({a ^ l * b, a ^ m} : Set G) := by
    have ha_eq : (a ^ m) ^ k = a := by
      rw [← pow_mul, ← zpow_natCast]; nth_rw 2 [← pow_one a]; rw [← zpow_natCast]
      exact h.zpow_a_eq_zpow_a_of_modEq (Int.natCast_modEq_iff.mpr hmk)
    have hpow_mem : (a ^ m) ^ k ∈ Subgroup.normalClosure ({a ^ l * b, a ^ m} : Set G) :=
      pow_mem ham k
    rwa [ha_eq] at hpow_mem
  have hb_mem : b ∈ Subgroup.normalClosure ({a ^ l * b, a ^ m} : Set G) := by
    suffices (a ^ l)⁻¹ * (a ^ l * b) ∈ Subgroup.normalClosure ({a ^ l * b, a ^ m} : Set G) by
      simpa using this
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (pow_mem ha_mem l)) hal
  rintro x (rfl | rfl) <;> assumption

/-- Any pair $\{a^l b, a^m b\}$ with $l \not\equiv m \pmod 2$ normally generates $G$. -/
theorem normallyGenerates_pair_pow_mul_pow_mul (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {l m : ℕ} (hlm : l % 2 ≠ m % 2) :
    NormallyGenerates ({a ^ l * b, a ^ m * b} : Set G) := by
  let S : Set G := {a ^ l * b, a ^ m * b}
  have hl_mem : a ^ l * b ∈ Subgroup.normalClosure S := Subgroup.subset_normalClosure (by simp [S])
  have hm_mem : a ^ m * b ∈ Subgroup.normalClosure S := Subgroup.subset_normalClosure (by simp [S])
  have hnorm : (Subgroup.normalClosure S).Normal := Subgroup.normalClosure_normal
  have hconj_mem : ∀ u v : G, u ∈ Subgroup.normalClosure S → IsConj u v →
      v ∈ Subgroup.normalClosure S := fun u v hu huv ↦
    let ⟨c, hc⟩ := isConj_iff.mp huv; hc ▸ hnorm.conj_mem u hu c
  have hof_even : ∀ r : ℕ, Even r → a ^ r * b ∈ Subgroup.normalClosure S →
      b ∈ Subgroup.normalClosure S := fun r hr_even hr_mem ↦ by
    obtain ⟨r', hr'_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn r
    have hconj1 : a ^ r' * b ∈ {x : G | IsConj (a ^ 2 * b) x} := by
      rw [h.conjClass_sq_mul_b hn hcard]
      exact ⟨r', hpar.mpr (Int.even_natCast r |>.mpr hr_even), hr'_lt, rfl⟩
    have hconj2 : b ∈ {x : G | IsConj (a ^ 2 * b) x} := by
      rw [h.conjClass_sq_mul_b hn hcard]; exact ⟨0, Even.zero, by positivity, by simp⟩
    exact hconj_mem (a ^ r' * b) b
      ((by rw [← zpow_natCast a r, ha_eq] : a ^ r * b = _) ▸ hr_mem) (hconj1.symm.trans hconj2)
  have hof_odd : ∀ r : ℕ, Odd r → a ^ r * b ∈ Subgroup.normalClosure S →
      a * b ∈ Subgroup.normalClosure S := fun r hr_odd hr_mem ↦ by
    obtain ⟨r', hr'_lt, ha_eq, hpar⟩ := h.exists_lt_zpow_a_eq_and_parity hn r
    have hr'_odd : Odd r' := by
      rw [← Nat.not_even_iff_odd, hpar, Int.even_natCast]; exact Nat.not_even_iff_odd.mpr hr_odd
    have hconj1 : a ^ r' * b ∈ {x : G | IsConj (a * b) x} := by
      rw [h.conjClass_a_mul_b hn hcard]; exact ⟨r', hr'_odd, hr'_odd.pos, hr'_lt, rfl⟩
    exact hconj_mem (a ^ r' * b) (a * b)
      ((by rw [← zpow_natCast a r, ha_eq] : a ^ r * b = _) ▸ hr_mem) hconj1.symm
  have hb_and_hab : b ∈ Subgroup.normalClosure S ∧ a * b ∈ Subgroup.normalClosure S := by
    rcases Nat.even_or_odd l with hl_e | hl_o
    · have hl_mod := Nat.even_iff.mp hl_e
      exact ⟨hof_even l hl_e hl_mem, hof_odd m (Nat.odd_iff.mpr (by omega)) hm_mem⟩
    · have hl_mod := Nat.odd_iff.mp hl_o
      exact ⟨hof_even m (Nat.even_iff.mpr (by omega)) hm_mem, hof_odd l hl_o hl_mem⟩
  have ha_mem : a ∈ Subgroup.normalClosure S := by
    suffices (a * b) * b⁻¹ ∈ Subgroup.normalClosure S by simpa using this
    exact Subgroup.mul_mem _ hb_and_hab.2 (Subgroup.inv_mem _ hb_and_hab.1)
  rw [normallyGenerates_iff, eq_top_iff, ← h.closure_eq_top hn hcard, Subgroup.closure_le]
  rintro x (rfl | rfl) <;> [exact ha_mem; exact hb_and_hab.1]

/-- Every witness pair $\{x, y\}$ of `exists_pair_of_normallyGenerates` lies in $\Gamma(G)$. -/
theorem mem_normalGenSets_of_witness (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {x y : G}
    (hxy : ∃ l < 2 ^ (n - 1), x = a ^ l * b ∧
      ((∃ m, 0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
        (∃ m < 2 ^ (n - 1), l % 2 ≠ m % 2 ∧ y = a ^ m * b))) :
    ({x, y} : Set G) ∈ normalGenSets G := by
  rw [mem_normalGenSets_iff]; refine ⟨(Set.finite_singleton _).insert _, ?_⟩
  rcases hxy with ⟨l, -, rfl, ⟨m, -, -, hm_odd, rfl⟩ | ⟨m, -, hlm, rfl⟩⟩
  · exact h.normallyGenerates_pair_pow_mul_pow_odd hn hcard l hm_odd
  · exact h.normallyGenerates_pair_pow_mul_pow_mul hn hcard hlm

/-- Every witness pair $\{x, y\}$ of `exists_pair_of_normallyGenerates` lies in $\Gamma_2(G)$. -/
theorem mem_normalGenSetsBounded_of_witness (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) {x y : G}
    (hxy : ∃ l < 2 ^ (n - 1), x = a ^ l * b ∧
      ((∃ m, 0 < m ∧ m < 2 ^ (n - 1) ∧ Odd m ∧ y = a ^ m) ∨
        (∃ m < 2 ^ (n - 1), l % 2 ≠ m % 2 ∧ y = a ^ m * b))) :
    ({x, y} : Set G) ∈ normalGenSetsBounded G 2 := by
  have hmem := h.mem_normalGenSets_of_witness hn hcard hxy
  rw [mem_normalGenSets_iff] at hmem; rw [mem_normalGenSetsBounded_iff]
  exact ⟨hmem.1, (Set.ncard_insert_le x {y}).trans (by simp), hmem.2⟩

/-- For $n \ge 4$ and $|G| = 2^n$, $\Delta_2(G) = \Delta(G)$. -/
theorem boundedConjDiameter_two_eq_conjugacyDiameter (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    (h : IsSemidihedralStdGenPair n a b) : boundedConjDiameter G 2 = conjugacyDiameter G := by
  refine boundedConjDiameter_eq_conjugacyDiameter_of_exists_subset G 2 fun S hS ↦ ?_
  obtain ⟨x, hxS, y, hyS, hxy⟩ :=
    h.exists_pair_of_normallyGenerates hn hcard (mem_normalGenSets_iff.mp hS).2
  exact ⟨{x, y}, by rintro z (rfl | rfl) <;> assumption,
    h.mem_normalGenSetsBounded_of_witness hn hcard hxy⟩

end NormalGeneration

end IsSemidihedralStdGenPair

end Papers.arxiv_2401_09645

end
