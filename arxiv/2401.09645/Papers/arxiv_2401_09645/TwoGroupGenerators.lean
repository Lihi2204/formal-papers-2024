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

public import Papers.arxiv_2401_09645.Defs

/-!
# Standard Generator Pairs for Semidihedral and Generalized Quaternion $2$-Groups

This module formalizes the standard generator pairs for semidihedral $2$-groups ($SD_n$, $n \ge 4$)
and generalized quaternion groups ($Q_n$, $n \ge 3$) from Section 2 (`\label{preliminaries}`,
Definition 2.3 (i)–(ii)) of Aseeri--Kaspczyk (`arXiv:2401.09645v1`), together with canonical
generator realizations, recognition `MulEquiv`s, and unique coset normal forms $a^r$ and $a^r b$.

## Main declarations

- `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair`,
  `Papers.«arxiv-2401.09645».isSemidihedralStdGenPair_canonical`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.mulEquiv`,
  `Papers.«arxiv-2401.09645».IsSemidihedralStdGenPair.eq_pow_or_pow_mul`.
- `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair`,
  `Papers.«arxiv-2401.09645».isQuaternionStdGenPair_canonical`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.mulEquiv`,
  `Papers.«arxiv-2401.09645».IsQuaternionStdGenPair.eq_pow_or_pow_mul`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{preliminaries}`), Definition 2.3 (i)–(ii) (lines 382–390) —
  `IsSemidihedralStdGenPair` and `IsQuaternionStdGenPair`.
-/

public section

namespace Papers.arxiv_2401_09645

section Helpers

variable {G : Type*} [Group G]

private lemma pow_inj_of_lt_orderOf {a : G} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < orderOf a) (hr₂ : r₂ < orderOf a) :
    a ^ r₁ = a ^ r₂ ↔ r₁ = r₂ := by
  rw [pow_eq_pow_iff_modEq, Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂]

private lemma mem_zpowers_iff_exists_lt_orderOf {a g : G} (hpos : 0 < orderOf a) :
    g ∈ Subgroup.zpowers a ↔ ∃ r < orderOf a, g = a ^ r := by
  refine ⟨fun hg ↦ ?_, fun ⟨r, _, hr⟩ ↦ hr ▸ Subgroup.npow_mem_zpowers a r⟩
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  let r : ℕ := Int.toNat (z % (orderOf a : ℤ))
  have hmod_nonneg : 0 ≤ z % (orderOf a : ℤ) :=
    Int.emod_nonneg z (Nat.cast_ne_zero.mpr hpos.ne')
  have hmod_lt : z % (orderOf a : ℤ) < (orderOf a : ℤ) :=
    Int.emod_lt_of_pos z (Nat.cast_pos.mpr hpos)
  have hr_lt : r < orderOf a := by
    have : (r : ℤ) < (orderOf a : ℤ) := by
      dsimp only [r]; rwa [Int.toNat_of_nonneg hmod_nonneg]
    exact_mod_cast this
  refine ⟨r, hr_lt, ?_⟩
  rw [← zpow_natCast, zpow_eq_zpow_iff_modEq]
  dsimp only [r]
  rw [Int.toNat_of_nonneg hmod_nonneg]
  exact (Int.mod_modEq z (orderOf a : ℤ)).symm

private lemma index_zpowers_eq_two_of_card_two_pow {n : ℕ} (hn : 1 ≤ n)
    (hcard : Nat.card G = 2 ^ n) {a : G} (ha : orderOf a = 2 ^ (n - 1)) :
    (Subgroup.zpowers a).index = 2 := by
  have hmul := (Subgroup.zpowers a).card_mul_index
  rw [Nat.card_zpowers, ha, hcard,
    show 2 ^ n = 2 ^ (n - 1) * 2 by rw [← pow_succ]; congr 1; omega] at hmul
  exact Nat.mul_left_cancel (pow_pos (by decide) _) hmul

private lemma notMem_zpowers_iff_exists_lt_of_index_two {n : ℕ} (hn : 1 ≤ n)
    (hcard : Nat.card G = 2 ^ n) {a b : G} (ha : orderOf a = 2 ^ (n - 1))
    (hb : b ∉ Subgroup.zpowers a) (g : G) :
    g ∉ Subgroup.zpowers a ↔ ∃ r < 2 ^ (n - 1), g = a ^ r * b := by
  have hidx : (Subgroup.zpowers a).index = 2 := index_zpowers_eq_two_of_card_two_pow hn hcard ha
  have hnorm : (Subgroup.zpowers a).Normal := Subgroup.normal_of_index_eq_two hidx
  refine ⟨fun hg ↦ ?_, ?_⟩
  · have hq_card : Nat.card (G ⧸ Subgroup.zpowers a) = 2 :=
      (Subgroup.zpowers a).index_eq_card.symm.trans hidx
    have : Finite (G ⧸ Subgroup.zpowers a) := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (G ⧸ Subgroup.zpowers a) := Fintype.ofFinite _
    have hfcard : Fintype.card (G ⧸ Subgroup.zpowers a) = 2 := by
      rwa [← Nat.card_eq_fintype_card]
    have hg1 : (QuotientGroup.mk g : G ⧸ Subgroup.zpowers a) ≠ 1 :=
      fun h ↦ hg ((QuotientGroup.eq_one_iff g).mp h)
    have hb1 : (QuotientGroup.mk b : G ⧸ Subgroup.zpowers a) ≠ 1 :=
      fun h ↦ hb ((QuotientGroup.eq_one_iff b).mp h)
    have hmk_eq : (QuotientGroup.mk g : G ⧸ Subgroup.zpowers a) = QuotientGroup.mk b := by
      by_contra hne
      have hcard3 : 3 ≤ Fintype.card (G ⧸ Subgroup.zpowers a) := by
        classical
        have hsub : ({1, QuotientGroup.mk g, QuotientGroup.mk b} :
            Finset (G ⧸ Subgroup.zpowers a)) ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hg1.symm, hb1.symm]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton,
          Finset.card_univ] at hc
        exact hc
      omega
    have hgb : g * b⁻¹ ∈ Subgroup.zpowers a := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk_eq,
        mul_inv_cancel]
    obtain ⟨r, hr, hreq⟩ :=
      (mem_zpowers_iff_exists_lt_orderOf (a := a) (by rw [ha]; positivity)).mp hgb
    rw [ha] at hr
    exact ⟨r, hr, eq_mul_of_mul_inv_eq hreq⟩
  · rintro ⟨r, -, rfl⟩ hmem
    have hb_mem : b ∈ Subgroup.zpowers a := by
      have h1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ (pow_mem (Subgroup.mem_zpowers a) r)) hmem
      rwa [inv_mul_cancel_left] at h1
    exact hb hb_mem

end Helpers

/-! ### 1. Semidihedral Standard Generator Pairs -/

section SemidihedralStdGenPair

variable {G H : Type*} [Group G] [Group H]

/-- A pair $(a, b)$ in a group $G$ is a semidihedral standard generator pair of parameter $n$ if
$\mathrm{ord}(a) = 2^{n - 1}$, $\mathrm{ord}(b) = 2$, and $b a b = a^{2^{n - 2} - 1}$. -/
@[expose] def IsSemidihedralStdGenPair (n : ℕ) (a b : G) : Prop :=
  orderOf a = 2 ^ (n - 1) ∧ orderOf b = 2 ∧ b * a * b = a ^ (2 ^ (n - 2) - 1)

/-- Definitional unfolding of `IsSemidihedralStdGenPair`. -/
lemma isSemidihedralStdGenPair_def (n : ℕ) (a b : G) :
    IsSemidihedralStdGenPair n a b =
      (orderOf a = 2 ^ (n - 1) ∧ orderOf b = 2 ∧ b * a * b = a ^ (2 ^ (n - 2) - 1)) := rfl

/-- Logical characterization of `IsSemidihedralStdGenPair`. -/
@[simp, grind =] lemma isSemidihedralStdGenPair_iff {n : ℕ} {a b : G} :
    IsSemidihedralStdGenPair n a b ↔
      orderOf a = 2 ^ (n - 1) ∧ orderOf b = 2 ∧ b * a * b = a ^ (2 ^ (n - 2) - 1) := Iff.rfl

/-- `IsSemidihedralStdGenPair` is preserved under multiplicative group isomorphisms. -/
@[grind =] theorem isSemidihedralStdGenPair_map_mulEquiv (e : G ≃* H) (n : ℕ) (a b : G) :
    IsSemidihedralStdGenPair n (e a) (e b) ↔ IsSemidihedralStdGenPair n a b := by
  simp only [isSemidihedralStdGenPair_iff, MulEquiv.orderOf_eq, ← map_mul, ← map_pow,
    e.injective.eq_iff]

namespace IsSemidihedralStdGenPair

/-- First component of `IsSemidihedralStdGenPair`: $\mathrm{ord}(a) = 2^{n - 1}$. -/
lemma orderOf_a {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    orderOf a = 2 ^ (n - 1) := h.1

/-- Second component of `IsSemidihedralStdGenPair`: $\mathrm{ord}(b) = 2$. -/
lemma orderOf_b {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    orderOf b = 2 := h.2.1

/-- Third component of `IsSemidihedralStdGenPair`: $b a b = a^{2^{n - 2} - 1}$. -/
lemma conj_eq {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    b * a * b = a ^ (2 ^ (n - 2) - 1) := h.2.2

/-- For any semidihedral standard generator pair $(a, b)$, $b^2 = 1$. -/
lemma b_sq {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) : b ^ 2 = 1 := by
  rw [← h.orderOf_b]; exact pow_orderOf_eq_one b

/-- For any semidihedral standard generator pair $(a, b)$, $b \cdot b = 1$. -/
lemma b_mul_self {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) : b * b = 1 := by
  simpa only [sq] using h.b_sq

/-- For any semidihedral standard generator pair $(a, b)$, $b^{-1} = b$. -/
lemma b_inv {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) : b⁻¹ = b :=
  inv_eq_of_mul_eq_one_right h.b_mul_self

/-- For any semidihedral standard generator pair $(a, b)$, $b \ne 1$. -/
lemma b_ne_one {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) : b ≠ 1 := by
  intro rfl; have := h.orderOf_b; simp at this

/-- Left conjugation formula $b a b^{-1} = a^{2^{n - 2} - 1}$. -/
lemma conj_inv_right {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    b * a * b⁻¹ = a ^ (2 ^ (n - 2) - 1) := by
  rw [h.b_inv]; exact h.conj_eq

/-- Right conjugation formula $b^{-1} a b = a^{2^{n - 2} - 1}$. -/
lemma conj_inv_left {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    b⁻¹ * a * b = a ^ (2 ^ (n - 2) - 1) := by
  rw [h.b_inv]; exact h.conj_eq

/-- For $n \ge 4$, $b \notin \langle a \rangle$. -/
theorem b_notMem_zpowers_a {n : ℕ} {a b : G} (hn : 4 ≤ n)
    (h : IsSemidihedralStdGenPair n a b) : b ∉ Subgroup.zpowers a := by
  intro hb
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hcomm : Commute (a ^ z) a := (Commute.refl a).zpow_left z
  have hbab : a ^ z * a * a ^ z = a ^ 1 := by
    rw [hcomm.eq, mul_assoc, ← sq, h.b_sq, mul_one, pow_one]
  rw [h.conj_eq] at hbab
  have h4 : 4 ≤ 2 ^ (n - 2) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt1 : 1 < 2 ^ (n - 1) := by
    calc 1 < 4 := by decide
      _ ≤ 2 ^ (n - 2) := h4
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt2 : 2 ^ (n - 2) - 1 < 2 ^ (n - 1) := by
    have hle : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have heq := (pow_inj_of_lt_orderOf (h.orderOf_a.symm ▸ hlt2) (h.orderOf_a.symm ▸ hlt1)).mp hbab
  omega

/-- When $n \ge 4$ and $|G| = 2^n$, a semidihedral standard generator pair generates $G$. -/
theorem closure_eq_top {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n) {a b : G}
    (h : IsSemidihedralStdGenPair n a b) : Subgroup.closure ({a, b} : Set G) = ⊤ :=
  closure_pair_eq_top_of_prime_pow Nat.prime_two (by omega) hcard h.orderOf_a
    (h.b_notMem_zpowers_a hn)

/-- Recognition isomorphism `SemidihedralGroupOfOrderTwoPow n ≃* G` induced by any semidihedral
standard generator pair $(a, b)$ in a group $G$ of order $2^n$ ($n \ge 4$). -/
noncomputable def mulEquiv {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n) {a b : G}
    (h : IsSemidihedralStdGenPair n a b) : SemidihedralGroupOfOrderTwoPow n ≃* G :=
  (IsPGroup.mulEquivSemidihedralTwoPow hn h.orderOf_a h.b_sq h.conj_inv_right
    (h.b_notMem_zpowers_a hn) (h.closure_eq_top hn hcard)).symm

/-- `IsSemidihedralStdGenPair.mulEquiv` sends the canonical base generator to $a$. -/
@[simp, grind =] theorem mulEquiv_a {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    h.mulEquiv hn hcard (SplitMetacyclicGroup.a _ _ _ _) = a :=
  IsPGroup.mulEquivSemidihedralTwoPow_symm_a hn h.orderOf_a h.b_sq h.conj_inv_right
    (h.b_notMem_zpowers_a hn) (h.closure_eq_top hn hcard)

/-- `IsSemidihedralStdGenPair.mulEquiv` sends the canonical acting generator to $b$. -/
@[simp, grind =] theorem mulEquiv_s {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    h.mulEquiv hn hcard (SplitMetacyclicGroup.s _ _ _ _) = b :=
  IsPGroup.mulEquivSemidihedralTwoPow_symm_s hn h.orderOf_a h.b_sq h.conj_inv_right
    (h.b_notMem_zpowers_a hn) (h.closure_eq_top hn hcard)

/-- Inverse of `IsSemidihedralStdGenPair.mulEquiv` on $a$. -/
@[simp, grind =] theorem mulEquiv_symm_a {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    (h.mulEquiv hn hcard).symm a = SplitMetacyclicGroup.a _ _ _ _ := by
  rw [MulEquiv.symm_apply_eq, mulEquiv_a]

/-- Inverse of `IsSemidihedralStdGenPair.mulEquiv` on $b$. -/
@[simp, grind =] theorem mulEquiv_symm_b {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) :
    (h.mulEquiv hn hcard).symm b = SplitMetacyclicGroup.s _ _ _ _ := by
  rw [MulEquiv.symm_apply_eq, mulEquiv_s]

/-- Injectivity of $r \mapsto a^r$ on $[0, 2^{n - 1})$. -/
theorem pow_a_inj {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 2 ^ (n - 1)) (hr₂ : r₂ < 2 ^ (n - 1)) :
    a ^ r₁ = a ^ r₂ ↔ r₁ = r₂ :=
  pow_inj_of_lt_orderOf (h.orderOf_a.symm ▸ hr₁) (h.orderOf_a.symm ▸ hr₂)

/-- Injectivity of $r \mapsto a^r b$ on $[0, 2^{n - 1})$. -/
theorem pow_a_mul_b_inj {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 2 ^ (n - 1)) (hr₂ : r₂ < 2 ^ (n - 1)) :
    a ^ r₁ * b = a ^ r₂ * b ↔ r₁ = r₂ :=
  (mul_left_inj b).trans (h.pow_a_inj hr₁ hr₂)

/-- Disjointness of cosets: $a^r \ne a^s b$ for all $r, s \in \mathbb{Z}$ ($n \ge 4$). -/
theorem zpow_a_ne_zpow_a_mul_b {n : ℕ} {a b : G} (hn : 4 ≤ n)
    (h : IsSemidihedralStdGenPair n a b) (r s : ℤ) : a ^ r ≠ a ^ s * b := by
  intro heq
  apply h.b_notMem_zpowers_a hn
  have hmem : (a ^ s)⁻¹ * (a ^ s * b) ∈ Subgroup.zpowers a := by
    rw [← heq]
    exact Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers a s)) (Subgroup.zpow_mem_zpowers a r)
  rwa [inv_mul_cancel_left] at hmem

/-- Disjointness of cosets for natural exponents: $a^r \ne a^s b$ ($n \ge 4$). -/
theorem pow_a_ne_pow_a_mul_b {n : ℕ} {a b : G} (hn : 4 ≤ n)
    (h : IsSemidihedralStdGenPair n a b) (r s : ℕ) : a ^ r ≠ a ^ s * b := by
  simpa using h.zpow_a_ne_zpow_a_mul_b hn r s

/-- Characterization of $\langle a \rangle$ by bounded exponents $0 \le r < 2^{n - 1}$. -/
theorem mem_zpowers_iff_exists_lt {n : ℕ} {a b : G} (h : IsSemidihedralStdGenPair n a b) (g : G) :
    g ∈ Subgroup.zpowers a ↔ ∃ r < 2 ^ (n - 1), g = a ^ r := by
  simpa only [h.orderOf_a] using
    mem_zpowers_iff_exists_lt_orderOf (a := a) (g := g) (by rw [h.orderOf_a]; positivity)

/-- Characterization of $G \setminus \langle a \rangle$ by coset normal form $a^r b$ with
$0 \le r < 2^{n - 1}$ ($n \ge 4$, $|G| = 2^n$). -/
theorem notMem_zpowers_iff_exists_lt {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) (g : G) :
    g ∉ Subgroup.zpowers a ↔ ∃ r < 2 ^ (n - 1), g = a ^ r * b :=
  notMem_zpowers_iff_exists_lt_of_index_two (by omega) hcard h.orderOf_a
    (h.b_notMem_zpowers_a hn) g

/-- Normal-form dichotomy for any semidihedral standard generator pair $(a, b)$ in a group $G$ of
order $2^n$ ($n \ge 4$): every $g \in G$ is $a^r$ or $a^r b$ with $0 \le r < 2^{n - 1}$. -/
theorem eq_pow_or_pow_mul {n : ℕ} (hn : 4 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsSemidihedralStdGenPair n a b) (g : G) :
    (∃ r < 2 ^ (n - 1), g = a ^ r) ∨ (∃ r < 2 ^ (n - 1), g = a ^ r * b) := by
  by_cases hg : g ∈ Subgroup.zpowers a
  · exact Or.inl ((h.mem_zpowers_iff_exists_lt g).mp hg)
  · exact Or.inr ((h.notMem_zpowers_iff_exists_lt hn hcard g).mp hg)

end IsSemidihedralStdGenPair

/-- For every $n \ge 4$, the canonical generators `(SplitMetacyclicGroup.a ...,
SplitMetacyclicGroup.s ...)` of `SemidihedralGroupOfOrderTwoPow n` form a semidihedral standard
generator pair. -/
theorem isSemidihedralStdGenPair_canonical {n : ℕ} (hn : 4 ≤ n) :
    IsSemidihedralStdGenPair n
      (SplitMetacyclicGroup.a _ _ _ _ : SemidihedralGroupOfOrderTwoPow n)
      (SplitMetacyclicGroup.s _ _ _ _) := by
  let k : ℕ := n - 4
  have hk3 : k + 3 = n - 1 := by omega
  have hk2 : k + 2 = n - 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [SplitMetacyclicGroup.a_def, orderOf_injective SemidirectProduct.inl
      SemidirectProduct.inl_injective]
    change addOrderOf (1 : ZMod (2 ^ (k + 3))) = 2 ^ (n - 1)
    rw [ZMod.addOrderOf_one, hk3]
  · rw [SplitMetacyclicGroup.s_def, orderOf_injective SemidirectProduct.inr
      SemidirectProduct.inr_injective]
    exact ZMod.addOrderOf_one 2
  · let a₀ : SemidihedralGroup k := SplitMetacyclicGroup.a _ _ _ _
    let s₀ : SemidihedralGroup k := SplitMetacyclicGroup.s _ _ _ _
    have hs_inv : s₀⁻¹ = s₀ := by
      apply inv_eq_of_mul_eq_one_right
      dsimp only [s₀]
      rw [SplitMetacyclicGroup.s_def, ← map_mul, ← ofAdd_add]
      have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
      rw [h11, ofAdd_zero, map_one]
    change s₀ * a₀ * s₀ = a₀ ^ (2 ^ (n - 2) - 1)
    calc s₀ * a₀ * s₀ = s₀ * a₀ * s₀⁻¹ := by rw [hs_inv]
      _ = a₀ ^ (2 ^ (n - 2) - 1) := by
        dsimp only [a₀, s₀]
        rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, mul_one,
          SemidihedralGroup.val_scaleUnit, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, hk2]
        congr 2
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]

end SemidihedralStdGenPair

/-! ### 2. Quaternion Standard Generator Pairs -/

section QuaternionStdGenPair

variable {G H : Type*} [Group G] [Group H]

/-- A pair $(a, b)$ in a group $G$ is a generalized quaternion standard generator pair of parameter
$n$ if $\mathrm{ord}(a) = 2^{n - 1}$, $b^2 = a^{2^{n - 2}}$, and $b^{-1} a b = a^{-1}$. -/
@[expose] def IsQuaternionStdGenPair (n : ℕ) (a b : G) : Prop :=
  orderOf a = 2 ^ (n - 1) ∧ b ^ 2 = a ^ (2 ^ (n - 2)) ∧ b⁻¹ * a * b = a⁻¹

/-- Definitional unfolding of `IsQuaternionStdGenPair`. -/
lemma isQuaternionStdGenPair_def (n : ℕ) (a b : G) :
    IsQuaternionStdGenPair n a b =
      (orderOf a = 2 ^ (n - 1) ∧ b ^ 2 = a ^ (2 ^ (n - 2)) ∧ b⁻¹ * a * b = a⁻¹) := rfl

/-- Logical characterization of `IsQuaternionStdGenPair`. -/
@[simp, grind =] lemma isQuaternionStdGenPair_iff {n : ℕ} {a b : G} :
    IsQuaternionStdGenPair n a b ↔
      orderOf a = 2 ^ (n - 1) ∧ b ^ 2 = a ^ (2 ^ (n - 2)) ∧ b⁻¹ * a * b = a⁻¹ := Iff.rfl

/-- `IsQuaternionStdGenPair` is preserved under multiplicative group isomorphisms. -/
@[grind =] theorem isQuaternionStdGenPair_map_mulEquiv (e : G ≃* H) (n : ℕ) (a b : G) :
    IsQuaternionStdGenPair n (e a) (e b) ↔ IsQuaternionStdGenPair n a b := by
  simp only [isQuaternionStdGenPair_iff, MulEquiv.orderOf_eq, ← map_pow, ← map_inv, ← map_mul,
    e.injective.eq_iff]

namespace IsQuaternionStdGenPair

/-- First component of `IsQuaternionStdGenPair`: $\mathrm{ord}(a) = 2^{n - 1}$. -/
lemma orderOf_a {n : ℕ} {a b : G} (h : IsQuaternionStdGenPair n a b) :
    orderOf a = 2 ^ (n - 1) := h.1

/-- Second component of `IsQuaternionStdGenPair`: $b^2 = a^{2^{n - 2}}$. -/
lemma b_sq {n : ℕ} {a b : G} (h : IsQuaternionStdGenPair n a b) :
    b ^ 2 = a ^ (2 ^ (n - 2)) := h.2.1

/-- Third component of `IsQuaternionStdGenPair`: $b^{-1} a b = a^{-1}$. -/
lemma conj_eq {n : ℕ} {a b : G} (h : IsQuaternionStdGenPair n a b) :
    b⁻¹ * a * b = a⁻¹ := h.2.2

/-- Left conjugation formula $b a b^{-1} = a^{-1}$. -/
lemma conj_inv_right {n : ℕ} {a b : G} (h : IsQuaternionStdGenPair n a b) :
    b * a * b⁻¹ = a⁻¹ := by
  have h1 : a = b * a⁻¹ * b⁻¹ := by
    calc a = b * (b⁻¹ * a * b) * b⁻¹ := by group
      _ = b * a⁻¹ * b⁻¹ := by rw [h.conj_eq]
  have h2 := congrArg Inv.inv h1
  simpa [mul_assoc] using h2.symm

/-- For $n \ge 3$, $b^4 = 1$. -/
lemma b_pow_four {n : ℕ} {a b : G} (hn : 3 ≤ n) (h : IsQuaternionStdGenPair n a b) :
    b ^ 4 = 1 := by
  calc b ^ 4 = (b ^ 2) ^ 2 := by rw [← pow_mul]
    _ = (a ^ (2 ^ (n - 2))) ^ 2 := by rw [h.b_sq]
    _ = a ^ (2 ^ (n - 1)) := by
        rw [← pow_mul]; congr 1
        rw [mul_comm, ← pow_succ']; congr 1; omega
    _ = 1 := by rw [← h.orderOf_a, pow_orderOf_eq_one]

/-- For $n \ge 3$, $b \notin \langle a \rangle$. -/
theorem b_notMem_zpowers_a {n : ℕ} {a b : G} (hn : 3 ≤ n)
    (h : IsQuaternionStdGenPair n a b) : b ∉ Subgroup.zpowers a := by
  intro hb
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hcomm : Commute (a ^ z)⁻¹ a := ((Commute.refl a).zpow_left z).inv_left
  have ha_eq : a = a⁻¹ := by
    calc a = a * ((a ^ z)⁻¹ * a ^ z) := by rw [inv_mul_cancel, mul_one]
      _ = (a ^ z)⁻¹ * a * a ^ z := by rw [← mul_assoc, ← hcomm.eq]
      _ = a⁻¹ := h.conj_eq
  have ha2 : a ^ 2 = 1 := by
    rw [sq]; nth_rw 2 [ha_eq]; exact mul_inv_cancel a
  have hdvd : 2 ^ (n - 1) ∣ 2 := h.orderOf_a ▸ orderOf_dvd_of_pow_eq_one ha2
  have hle : 2 ^ (n - 1) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 4 ≤ 2 ^ (n - 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- When $n \ge 3$ and $|G| = 2^n$, a quaternion standard generator pair generates $G$. -/
theorem closure_eq_top {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n) {a b : G}
    (h : IsQuaternionStdGenPair n a b) : Subgroup.closure ({a, b} : Set G) = ⊤ :=
  closure_pair_eq_top_of_prime_pow Nat.prime_two (by omega) hcard h.orderOf_a
    (h.b_notMem_zpowers_a hn)

/-- Recognition isomorphism `QuaternionGroupOfOrderTwoPow n ≃* G` induced by any quaternion
standard generator pair $(a, b)$ in a group $G$ of order $2^n$ ($n \ge 3$). -/
noncomputable def mulEquiv {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n) {a b : G}
    (h : IsQuaternionStdGenPair n a b) : QuaternionGroupOfOrderTwoPow n ≃* G :=
  (IsPGroup.mulEquivQuaternionTwoPow hn h.orderOf_a h.b_sq h.conj_inv_right
    (h.b_notMem_zpowers_a hn) (h.closure_eq_top hn hcard)).symm

/-- `IsQuaternionStdGenPair.mulEquiv` sends `QuaternionGroup.a 1` to $a$. -/
@[simp, grind =] theorem mulEquiv_a_one {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsQuaternionStdGenPair n a b) :
    h.mulEquiv hn hcard (QuaternionGroup.a 1) = a :=
  IsPGroup.mulEquivQuaternionTwoPow_symm_a_one hn h.orderOf_a h.b_sq h.conj_inv_right
    (h.b_notMem_zpowers_a hn) (h.closure_eq_top hn hcard)

/-- `IsQuaternionStdGenPair.mulEquiv` sends `QuaternionGroup.xa 0` to $b$. -/
@[simp, grind =] theorem mulEquiv_xa_zero {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsQuaternionStdGenPair n a b) :
    h.mulEquiv hn hcard (QuaternionGroup.xa 0) = b :=
  IsPGroup.mulEquivQuaternionTwoPow_symm_xa_zero hn h.orderOf_a h.b_sq h.conj_inv_right
    (h.b_notMem_zpowers_a hn) (h.closure_eq_top hn hcard)

/-- Inverse of `IsQuaternionStdGenPair.mulEquiv` on $a$. -/
@[simp, grind =] theorem mulEquiv_symm_a {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsQuaternionStdGenPair n a b) :
    (h.mulEquiv hn hcard).symm a = QuaternionGroup.a 1 := by
  rw [MulEquiv.symm_apply_eq, mulEquiv_a_one]

/-- Inverse of `IsQuaternionStdGenPair.mulEquiv` on $b$. -/
@[simp, grind =] theorem mulEquiv_symm_b {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsQuaternionStdGenPair n a b) :
    (h.mulEquiv hn hcard).symm b = QuaternionGroup.xa 0 := by
  rw [MulEquiv.symm_apply_eq, mulEquiv_xa_zero]

/-- Injectivity of $r \mapsto a^r$ on $[0, 2^{n - 1})$. -/
theorem pow_a_inj {n : ℕ} {a b : G} (h : IsQuaternionStdGenPair n a b) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 2 ^ (n - 1)) (hr₂ : r₂ < 2 ^ (n - 1)) :
    a ^ r₁ = a ^ r₂ ↔ r₁ = r₂ :=
  pow_inj_of_lt_orderOf (h.orderOf_a.symm ▸ hr₁) (h.orderOf_a.symm ▸ hr₂)

/-- Injectivity of $r \mapsto a^r b$ on $[0, 2^{n - 1})$. -/
theorem pow_a_mul_b_inj {n : ℕ} {a b : G} (h : IsQuaternionStdGenPair n a b) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 2 ^ (n - 1)) (hr₂ : r₂ < 2 ^ (n - 1)) :
    a ^ r₁ * b = a ^ r₂ * b ↔ r₁ = r₂ :=
  (mul_left_inj b).trans (h.pow_a_inj hr₁ hr₂)

/-- Disjointness of cosets: $a^r \ne a^s b$ for all $r, s \in \mathbb{Z}$ ($n \ge 3$). -/
theorem zpow_a_ne_zpow_a_mul_b {n : ℕ} {a b : G} (hn : 3 ≤ n)
    (h : IsQuaternionStdGenPair n a b) (r s : ℤ) : a ^ r ≠ a ^ s * b := by
  intro heq
  apply h.b_notMem_zpowers_a hn
  have hmem : (a ^ s)⁻¹ * (a ^ s * b) ∈ Subgroup.zpowers a := by
    rw [← heq]
    exact Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers a s)) (Subgroup.zpow_mem_zpowers a r)
  rwa [inv_mul_cancel_left] at hmem

/-- Disjointness of cosets for natural exponents: $a^r \ne a^s b$ ($n \ge 3$). -/
theorem pow_a_ne_pow_a_mul_b {n : ℕ} {a b : G} (hn : 3 ≤ n)
    (h : IsQuaternionStdGenPair n a b) (r s : ℕ) : a ^ r ≠ a ^ s * b := by
  simpa using h.zpow_a_ne_zpow_a_mul_b hn r s

/-- Characterization of $\langle a \rangle$ by bounded exponents $0 \le r < 2^{n - 1}$. -/
theorem mem_zpowers_iff_exists_lt {n : ℕ} {a b : G} (h : IsQuaternionStdGenPair n a b) (g : G) :
    g ∈ Subgroup.zpowers a ↔ ∃ r < 2 ^ (n - 1), g = a ^ r := by
  simpa only [h.orderOf_a] using
    mem_zpowers_iff_exists_lt_orderOf (a := a) (g := g) (by rw [h.orderOf_a]; positivity)

/-- Characterization of $G \setminus \langle a \rangle$ by coset normal form $a^r b$ with
$0 \le r < 2^{n - 1}$ ($n \ge 3$, $|G| = 2^n$). -/
theorem notMem_zpowers_iff_exists_lt {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsQuaternionStdGenPair n a b) (g : G) :
    g ∉ Subgroup.zpowers a ↔ ∃ r < 2 ^ (n - 1), g = a ^ r * b :=
  notMem_zpowers_iff_exists_lt_of_index_two (by omega) hcard h.orderOf_a
    (h.b_notMem_zpowers_a hn) g

/-- Normal-form dichotomy for any quaternion standard generator pair $(a, b)$ in a group $G$ of
order $2^n$ ($n \ge 3$): every $g \in G$ is $a^r$ or $a^r b$ with $0 \le r < 2^{n - 1}$. -/
theorem eq_pow_or_pow_mul {n : ℕ} (hn : 3 ≤ n) (hcard : Nat.card G = 2 ^ n)
    {a b : G} (h : IsQuaternionStdGenPair n a b) (g : G) :
    (∃ r < 2 ^ (n - 1), g = a ^ r) ∨ (∃ r < 2 ^ (n - 1), g = a ^ r * b) := by
  by_cases hg : g ∈ Subgroup.zpowers a
  · exact Or.inl ((h.mem_zpowers_iff_exists_lt g).mp hg)
  · exact Or.inr ((h.notMem_zpowers_iff_exists_lt hn hcard g).mp hg)

end IsQuaternionStdGenPair

/-- For every $n \ge 3$, `(QuaternionGroup.a 1, QuaternionGroup.xa 0)` in
`QuaternionGroupOfOrderTwoPow n` forms a quaternion standard generator pair. -/
theorem isQuaternionStdGenPair_canonical {n : ℕ} (hn : 3 ≤ n) :
    IsQuaternionStdGenPair n
      (QuaternionGroup.a 1 : QuaternionGroupOfOrderTwoPow n)
      (QuaternionGroup.xa 0) := by
  let m : ℕ := 2 ^ (n - 2)
  have hm_ne : 2 * m ≠ 0 := by positivity
  have : NeZero (2 * m) := ⟨hm_ne⟩
  have ha_pow : ∀ k : ℕ, (QuaternionGroup.a 1 : QuaternionGroup m) ^ k =
      QuaternionGroup.a (k : ZMod (2 * m)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · let x₀ : TauCeti.quaternionRotations m :=
      ⟨QuaternionGroup.a 1, TauCeti.a_mem_quaternionRotations 1⟩
    have hsub : orderOf (QuaternionGroup.a 1 : QuaternionGroup m) = orderOf x₀ :=
      Subgroup.orderOf_coe x₀
    rw [hsub, ← MulEquiv.orderOf_eq (TauCeti.quaternionRotationsMulEquiv m),
      TauCeti.quaternionRotationsMulEquiv_a]
    change addOrderOf (1 : ZMod (2 * m)) = 2 ^ (n - 1)
    rw [ZMod.addOrderOf_one, show 2 * m = 2 ^ (n - 1) by
      dsimp only [m]; rw [← pow_succ']; congr 1; omega]
  · rw [QuaternionGroup.xa_sq, ha_pow]
  · have hxa_inv : (QuaternionGroup.xa 0 : QuaternionGroup m)⁻¹ =
        QuaternionGroup.xa (m : ZMod (2 * m)) := by
      apply inv_eq_of_mul_eq_one_right
      rw [QuaternionGroup.xa_mul_xa,
        show (m : ZMod (2 * m)) + (m : ZMod (2 * m)) - 0 = ((2 * m : ℕ) : ZMod (2 * m)) by
          push_cast; ring,
        ZMod.natCast_self, QuaternionGroup.a_zero]
    have ha_inv : (QuaternionGroup.a 1 : QuaternionGroup m)⁻¹ = QuaternionGroup.a (-1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero]
    rw [hxa_inv, ha_inv, QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
    exact congrArg QuaternionGroup.a (by ring)

end QuaternionStdGenPair

end Papers.arxiv_2401_09645

end
