module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joaquim Cera Da Conceição, "Primitive Divisors of Lucas Sequences in Polynomial Rings",
arXiv:2410.04957, https://arxiv.org/abs/2410.04957. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Foundational Definitions for Lucas Sequences and Primitive Divisors in Polynomial Rings

This module sets up the core definitions and foundational identities for Lucas sequences over
commutative rings, integral domains, and polynomial rings over unique factorization domains:

1. **Degenerate, regular, and discriminant-regular Lucas sequences**: building directly on
   `LinearRecurrence.lucasU` and `LinearRecurrence.lucasV`, we define degeneracy
   (`IsDegenerateLucas`), regularity (`IsRegularLucas`), and `Δ`-regularity
   (`IsDeltaRegularLucas`), together with the ideal-coprimality characterization
   `ideal_span_sup_eq_top_iff_isCoprime`.
2. **Rank of appearance of an ideal (`lucasIdealRank`)**: the `ℕ∞`-valued least positive index
   `k ≥ 1` at which `(lucasU P Q k) ≤ a` (or `⊤` when none exists), with its characterization
   API, minimality specification, and principal-ideal specialization.
3. **Binet root existence and closed formulas**: over any integral domain `R`, the characteristic
   polynomial `X ^ 2 - C (algebraMap R Kbar P) * X + C (algebraMap R Kbar Q)` splits in
   `Kbar := AlgebraicClosure (FractionRing R)`, yielding characteristic roots `a, b` with
   `a + b = algebraMap R Kbar P` and `a * b = algebraMap R Kbar Q`, together with the distinct-root
   and repeated-root Binet formulas for `lucasU` (and `lucasV`).
4. **Primitive prime divisors in polynomial rings (`IsPrimitivePrimeDivisor`)**: an irreducible
   polynomial `ϖ : A[X]` of positive `natDegree` dividing `lucasU P Q n` (`n ≥ 1`) and dividing
   no `lucasU P Q k` for `1 ≤ k < n`, plus existence of positive-degree irreducible factors for
   nonconstant polynomials over a UFD.

## Main declarations

* `Papers.«arxiv-2410.04957».IsDegenerateLucas`,
  `Papers.«arxiv-2410.04957».isDegenerateLucas_iff`,
  `Papers.«arxiv-2410.04957».not_isDegenerateLucas_iff`,
  `Papers.«arxiv-2410.04957».lucasU_ne_zero_of_not_isDegenerateLucas`.
* `Papers.«arxiv-2410.04957».IsRegularLucas`,
  `Papers.«arxiv-2410.04957».isRegularLucas_iff`,
  `Papers.«arxiv-2410.04957».ideal_span_sup_eq_top_iff_isCoprime`,
  `Papers.«arxiv-2410.04957».IsRegularLucas.lucasU_ne_zero`,
  `Papers.«arxiv-2410.04957».IsRegularLucas.isCoprime`,
  `Papers.«arxiv-2410.04957».IsRegularLucas.not_isDegenerate`.
* `Papers.«arxiv-2410.04957».IsDeltaRegularLucas`,
  `Papers.«arxiv-2410.04957».isDeltaRegularLucas_iff`.
* `Papers.«arxiv-2410.04957».lucasIdealRank`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_def`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_eq_top_iff`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_lt_top_iff`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_le_of_span_le`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_le_of_mem`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_spec`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_bot_of_not_isDegenerate`,
  `Papers.«arxiv-2410.04957».lucasIdealRank_span_singleton_lt_top_iff`.
* `Papers.«arxiv-2410.04957».exists_charRoots_lucas`,
  `Papers.«arxiv-2410.04957».algebraMap_lucasU_eq_div_of_ne`,
  `Papers.«arxiv-2410.04957».algebraMap_lucasU_eq_nsmul_pow_of_eq`.
* `Papers.«arxiv-2410.04957».IsPrimitivePrimeDivisor`,
  `Papers.«arxiv-2410.04957».isPrimitivePrimeDivisor_iff`,
  `Papers.«arxiv-2410.04957».exists_pos_natDegree_irreducible_dvd_of_pos_natDegree`.
* Concrete positive and negative witnesses on `ℤ` and `ℤ[X]`.

## Source correspondence

* `arXiv:2410.04957`, Section 1 (introduction):
  `Papers.«arxiv-2410.04957».IsPrimitivePrimeDivisor`,
  `Papers.«arxiv-2410.04957».exists_charRoots_lucas`,
  `Papers.«arxiv-2410.04957».algebraMap_lucasU_eq_div_of_ne`,
  `Papers.«arxiv-2410.04957».algebraMap_lucasU_eq_nsmul_pow_of_eq`.
* `arXiv:2410.04957`, Section 2 (`Section2`):
  `Papers.«arxiv-2410.04957».IsDegenerateLucas`,
  `Papers.«arxiv-2410.04957».IsRegularLucas`,
  `Papers.«arxiv-2410.04957».IsDeltaRegularLucas`,
  `Papers.«arxiv-2410.04957».lucasIdealRank`.
* `arXiv:2410.04957`, Section 3 (`Section3`):
  `Papers.«arxiv-2410.04957».exists_pos_natDegree_irreducible_dvd_of_pos_natDegree`.
-/

public section

namespace Papers.arxiv_2410_04957

open LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Degeneracy, regularity, and `Δ`-regularity -/

/-- A Lucas sequence `lucasU P Q` over a commutative ring `R` is *degenerate* if
`lucasU P Q n = 0` for some integer `n ≥ 1`. -/
def IsDegenerateLucas (P Q : R) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ lucasU P Q n = 0

@[simp, grind =]
theorem isDegenerateLucas_iff (P Q : R) :
    IsDegenerateLucas P Q ↔ ∃ n : ℕ, 1 ≤ n ∧ lucasU P Q n = 0 :=
  Iff.rfl

/-- Characterization of non-degeneracy of `lucasU P Q`: every term of index `n ≥ 1` is nonzero. -/
theorem not_isDegenerateLucas_iff (P Q : R) :
    ¬ IsDegenerateLucas P Q ↔ ∀ n : ℕ, 1 ≤ n → lucasU P Q n ≠ 0 := by
  simp only [isDegenerateLucas_iff, not_exists, not_and]

/-- A non-degenerate Lucas sequence `lucasU P Q` is nonzero at every index `n ≥ 1`. -/
theorem lucasU_ne_zero_of_not_isDegenerateLucas {P Q : R} (h : ¬ IsDegenerateLucas P Q)
    {n : ℕ} (hn : 1 ≤ n) : lucasU P Q n ≠ 0 :=
  (not_isDegenerateLucas_iff P Q).mp h n hn

/-- If `lucasU P Q n = 0` for some `n ≥ 1`, then `(P, Q)` defines a degenerate Lucas sequence. -/
theorem isDegenerateLucas_of_eq_zero {P Q : R} {n : ℕ} (hn : 1 ≤ n)
    (h : lucasU P Q n = 0) : IsDegenerateLucas P Q :=
  ⟨n, hn, h⟩

/-- A Lucas sequence `lucasU P Q` over `R` is *regular* if it is non-degenerate and the principal
ideals `(P)` and `(Q)` are coprime, i.e., `Ideal.span {P} ⊔ Ideal.span {Q} = ⊤`. -/
def IsRegularLucas (P Q : R) : Prop :=
  ¬ IsDegenerateLucas P Q ∧ Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤

@[simp, grind =]
theorem isRegularLucas_iff (P Q : R) :
    IsRegularLucas P Q ↔
      ¬ IsDegenerateLucas P Q ∧ Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤ :=
  Iff.rfl

/-- Equivalence between ideal coprimality `Ideal.span {P} ⊔ Ideal.span {Q} = ⊤` and element
coprimality `IsCoprime P Q`. -/
theorem ideal_span_sup_eq_top_iff_isCoprime (P Q : R) :
    Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤ ↔ IsCoprime P Q :=
  Ideal.sup_eq_top_iff_isCoprime P Q

/-- A regular Lucas sequence is non-degenerate. -/
theorem IsRegularLucas.not_isDegenerate {P Q : R} (h : IsRegularLucas P Q) :
    ¬ IsDegenerateLucas P Q :=
  h.1

/-- For a regular Lucas sequence `(P, Q)`, the ideals `(P)` and `(Q)` satisfy `(P) + (Q) = ⊤`. -/
theorem IsRegularLucas.span_sup_eq_top {P Q : R} (h : IsRegularLucas P Q) :
    Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R) = ⊤ :=
  h.2

/-- The parameters `P` and `Q` of a regular Lucas sequence are coprime in `R`. -/
theorem IsRegularLucas.isCoprime {P Q : R} (h : IsRegularLucas P Q) : IsCoprime P Q :=
  (ideal_span_sup_eq_top_iff_isCoprime P Q).mp h.2

/-- Every term `lucasU P Q n` with `n ≥ 1` of a regular Lucas sequence is nonzero. -/
theorem IsRegularLucas.lucasU_ne_zero {P Q : R} (h : IsRegularLucas P Q)
    {n : ℕ} (hn : 1 ≤ n) : lucasU P Q n ≠ 0 :=
  lucasU_ne_zero_of_not_isDegenerateLucas h.1 hn

/-- Equivalent formulation of `IsRegularLucas P Q` using `IsCoprime P Q`. -/
theorem isRegularLucas_iff_isCoprime (P Q : R) :
    IsRegularLucas P Q ↔ ¬ IsDegenerateLucas P Q ∧ IsCoprime P Q := by
  rw [isRegularLucas_iff, ideal_span_sup_eq_top_iff_isCoprime]

/-- A Lucas sequence `(P, Q)` over `R` is *`Δ`-regular* if it is regular and its discriminant
`Δ = P ^ 2 - 4 * Q` is nonzero. -/
def IsDeltaRegularLucas (P Q : R) : Prop :=
  IsRegularLucas P Q ∧ P ^ 2 - 4 * Q ≠ 0

@[simp, grind =]
theorem isDeltaRegularLucas_iff (P Q : R) :
    IsDeltaRegularLucas P Q ↔ IsRegularLucas P Q ∧ P ^ 2 - 4 * Q ≠ 0 :=
  Iff.rfl

/-- A `Δ`-regular Lucas sequence is regular. -/
theorem IsDeltaRegularLucas.isRegular {P Q : R} (h : IsDeltaRegularLucas P Q) :
    IsRegularLucas P Q :=
  h.1

/-- The discriminant `P ^ 2 - 4 * Q` of a `Δ`-regular Lucas sequence is nonzero. -/
theorem IsDeltaRegularLucas.discriminant_ne_zero {P Q : R} (h : IsDeltaRegularLucas P Q) :
    P ^ 2 - 4 * Q ≠ 0 :=
  h.2

/-! ### Rank of appearance of an ideal -/

/-- The *rank of appearance* `lucasIdealRank P Q a : ℕ∞` of an ideal `a : Ideal R` in the Lucas
sequence `lucasU P Q`: the least positive integer `k ≥ 1` such that `Ideal.span {lucasU P Q k} ≤ a`,
or `⊤` if no such `k` exists. -/
@[expose]
noncomputable def lucasIdealRank (P Q : R) (a : Ideal R) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = n ∧ Ideal.span ({lucasU P Q k} : Set R) ≤ a}

/-- Definitional unfolding of `lucasIdealRank`. -/
theorem lucasIdealRank_def (P Q : R) (a : Ideal R) :
    lucasIdealRank P Q a =
      sInf {n : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = n ∧ Ideal.span ({lucasU P Q k} : Set R) ≤ a} :=
  rfl

/-- The rank of appearance of `a` is `⊤` if and only if `(lucasU P Q k)` is not contained in `a`
for any `k ≥ 1`. -/
theorem lucasIdealRank_eq_top_iff (P Q : R) (a : Ideal R) :
    lucasIdealRank P Q a = ⊤ ↔
      ∀ k : ℕ, 1 ≤ k → ¬ Ideal.span ({lucasU P Q k} : Set R) ≤ a := by
  rw [lucasIdealRank_def, sInf_eq_top]
  constructor
  · intro h k hk hle
    exact ENat.natCast_ne_top k (h (k : ℕ∞) ⟨k, hk, rfl, hle⟩)
  · rintro h _ ⟨k, hk, rfl, hle⟩
    exact absurd hle (h k hk)

/-- Element-membership form of `lucasIdealRank_eq_top_iff`. -/
theorem lucasIdealRank_eq_top_iff_not_mem (P Q : R) (a : Ideal R) :
    lucasIdealRank P Q a = ⊤ ↔ ∀ k : ℕ, 1 ≤ k → lucasU P Q k ∉ a := by
  simp only [lucasIdealRank_eq_top_iff, Ideal.span_singleton_le_iff_mem]

/-- The rank of appearance of `a` is finite (`< ⊤`) if and only if `(lucasU P Q k) ≤ a` for
some `k ≥ 1`. -/
theorem lucasIdealRank_lt_top_iff (P Q : R) (a : Ideal R) :
    lucasIdealRank P Q a < ⊤ ↔
      ∃ k : ℕ, 1 ≤ k ∧ Ideal.span ({lucasU P Q k} : Set R) ≤ a := by
  rw [lt_top_iff_ne_top, ne_eq, lucasIdealRank_eq_top_iff]
  push Not
  rfl

/-- Element-membership form of `lucasIdealRank_lt_top_iff`. -/
theorem lucasIdealRank_lt_top_iff_mem (P Q : R) (a : Ideal R) :
    lucasIdealRank P Q a < ⊤ ↔ ∃ k : ℕ, 1 ≤ k ∧ lucasU P Q k ∈ a := by
  simp only [lucasIdealRank_lt_top_iff, Ideal.span_singleton_le_iff_mem]

/-- Upper bound on `lucasIdealRank` from a witness `k ≥ 1` with `(lucasU P Q k) ≤ a`. -/
theorem lucasIdealRank_le_of_span_le {P Q : R} {a : Ideal R} {k : ℕ} (hk : 1 ≤ k)
    (h : Ideal.span ({lucasU P Q k} : Set R) ≤ a) :
    lucasIdealRank P Q a ≤ k :=
  sInf_le ⟨k, hk, rfl, h⟩

/-- Upper bound on `lucasIdealRank` from a witness `k ≥ 1` with `lucasU P Q k ∈ a`. -/
theorem lucasIdealRank_le_of_mem {P Q : R} {a : Ideal R} {k : ℕ} (hk : 1 ≤ k)
    (h : lucasU P Q k ∈ a) :
    lucasIdealRank P Q a ≤ k :=
  lucasIdealRank_le_of_span_le hk ((Ideal.span_singleton_le_iff_mem a).mpr h)

/-- Specification of `lucasIdealRank`: if `lucasIdealRank P Q a = (r : ℕ∞)`, then `1 ≤ r`,
`(lucasU P Q r) ≤ a`, and `(lucasU P Q k) ≤ a` fails for all `1 ≤ k < r`. -/
theorem lucasIdealRank_spec {P Q : R} {a : Ideal R} {r : ℕ}
    (hr : lucasIdealRank P Q a = r) :
    1 ≤ r ∧ Ideal.span ({lucasU P Q r} : Set R) ≤ a ∧
      ∀ k : ℕ, 1 ≤ k → k < r → ¬ Ideal.span ({lucasU P Q k} : Set R) ≤ a := by
  have hne : {n : ℕ∞ |
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = n ∧ Ideal.span ({lucasU P Q k} : Set R) ≤ a}.Nonempty := by
    have hlt : lucasIdealRank P Q a < ⊤ := hr ▸ ENat.natCast_lt_top r
    obtain ⟨k, hk, hle⟩ := (lucasIdealRank_lt_top_iff P Q a).mp hlt
    exact ⟨(k : ℕ∞), k, hk, rfl, hle⟩
  have hmem := csInf_mem hne
  rw [← lucasIdealRank_def, hr] at hmem
  rcases hmem with ⟨k, hk1, hk_eq, hle⟩
  obtain rfl : k = r := Nat.cast_injective hk_eq
  refine ⟨hk1, hle, fun j hj1 hjr hj_le ↦ ?_⟩
  have hle_rank : lucasIdealRank P Q a ≤ j := lucasIdealRank_le_of_span_le hj1 hj_le
  rw [hr, Nat.cast_le] at hle_rank
  omega

/-- Equivalent characterization of `lucasIdealRank P Q a = (r : ℕ∞)` via least-element
conditions. -/
theorem lucasIdealRank_eq_natCast_iff {P Q : R} {a : Ideal R} {r : ℕ} :
    lucasIdealRank P Q a = r ↔
      1 ≤ r ∧ Ideal.span ({lucasU P Q r} : Set R) ≤ a ∧
        ∀ k : ℕ, 1 ≤ k → k < r → ¬ Ideal.span ({lucasU P Q k} : Set R) ≤ a := by
  refine ⟨lucasIdealRank_spec, ?_⟩
  rintro ⟨hr1, hle, hmin⟩
  refine le_antisymm (lucasIdealRank_le_of_span_le hr1 hle) ?_
  refine le_sInf ?_
  rintro _ ⟨k, hk1, rfl, hkle⟩
  rw [Nat.cast_le]
  by_contra hlt
  exact hmin k hk1 (Nat.lt_of_not_ge hlt) hkle

/-- Specification of `lucasIdealRank` in terms of `(lucasIdealRank P Q a).toNat` when `< ⊤`. -/
theorem lucasIdealRank_toNat_spec {P Q : R} {a : Ideal R}
    (h : lucasIdealRank P Q a < ⊤) :
    1 ≤ (lucasIdealRank P Q a).toNat ∧
      Ideal.span ({lucasU P Q (lucasIdealRank P Q a).toNat} : Set R) ≤ a ∧
      ∀ k : ℕ, 1 ≤ k → k < (lucasIdealRank P Q a).toNat →
        ¬ Ideal.span ({lucasU P Q k} : Set R) ≤ a :=
  lucasIdealRank_spec (ENat.natCast_toNat h.ne).symm

/-- For any proper ideal `a < ⊤`, a finite rank of appearance satisfies `2 ≤ r`. -/
theorem two_le_of_lucasIdealRank_eq {P Q : R} {a : Ideal R} (ha : a < ⊤)
    {r : ℕ} (hr : lucasIdealRank P Q a = r) : 2 ≤ r := by
  obtain ⟨hr1, hle, _⟩ := lucasIdealRank_spec hr
  by_contra hr2
  have hr_eq : r = 1 := by omega
  subst hr_eq
  rw [lucasU_one, Ideal.span_singleton_one] at hle
  exact ha.not_ge hle

/-- For any proper ideal `a < ⊤`, the rank of appearance satisfies `2 ≤ lucasIdealRank P Q a`. -/
theorem two_le_lucasIdealRank_of_lt_top {P Q : R} {a : Ideal R} (ha : a < ⊤) :
    2 ≤ lucasIdealRank P Q a := by
  cases h : lucasIdealRank P Q a with
  | top => simp
  | coe r =>
    simpa [Nat.cast_le] using two_le_of_lucasIdealRank_eq ha h

/-- The rank of appearance of an ideal `a` equals `1` if and only if `a = ⊤`. -/
theorem lucasIdealRank_eq_one_iff (P Q : R) (a : Ideal R) :
    lucasIdealRank P Q a = 1 ↔ a = ⊤ := by
  constructor
  · intro h
    have h1 : lucasIdealRank P Q a = ((1 : ℕ) : ℕ∞) := by simpa using h
    obtain ⟨_, hle, _⟩ := lucasIdealRank_spec h1
    rw [lucasU_one, Ideal.span_singleton_one, top_le_iff] at hle
    exact hle
  · rintro rfl
    have h1 : lucasIdealRank P Q (⊤ : Ideal R) = ((1 : ℕ) : ℕ∞) :=
      lucasIdealRank_eq_natCast_iff.mpr ⟨le_rfl, le_top, fun k hk1 hk ↦ by omega⟩
    simpa using h1

/-- Antitonicity of `lucasIdealRank`: if `a ≤ b`, then
`lucasIdealRank P Q b ≤ lucasIdealRank P Q a`. -/
theorem lucasIdealRank_anti (P Q : R) {a b : Ideal R} (hab : a ≤ b) :
    lucasIdealRank P Q b ≤ lucasIdealRank P Q a := by
  refine sInf_le_sInf ?_
  rintro n ⟨k, hk1, rfl, hle⟩
  exact ⟨k, hk1, rfl, hle.trans hab⟩

/-- For a non-degenerate Lucas sequence, the zero ideal `⊥` has rank of appearance `⊤`. -/
theorem lucasIdealRank_bot_of_not_isDegenerate {P Q : R} (h : ¬ IsDegenerateLucas P Q) :
    lucasIdealRank P Q ⊥ = ⊤ := by
  rw [lucasIdealRank_eq_top_iff]
  intro k hk hle
  have hk0 : lucasU P Q k = 0 :=
    Ideal.mem_bot.mp ((Ideal.span_singleton_le_iff_mem ⊥).mp hle)
  exact lucasU_ne_zero_of_not_isDegenerateLucas h hk hk0

/-- Divisibility characterization of `(lucasU P Q k) ≤ (ϖ)`. -/
private theorem span_singleton_lucasU_le_span_singleton_iff (P Q ϖ : R) (k : ℕ) :
    Ideal.span ({lucasU P Q k} : Set R) ≤ Ideal.span ({ϖ} : Set R) ↔ ϖ ∣ lucasU P Q k :=
  Ideal.span_singleton_le_span_singleton

/-- Specialization of `lucasIdealRank_lt_top_iff` to principal ideals `Ideal.span {ϖ}`. -/
theorem lucasIdealRank_span_singleton_lt_top_iff (P Q ϖ : R) :
    lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) < ⊤ ↔
      ∃ k : ℕ, 1 ≤ k ∧ ϖ ∣ lucasU P Q k := by
  simp only [lucasIdealRank_lt_top_iff, span_singleton_lucasU_le_span_singleton_iff]

/-- Specialization of `lucasIdealRank_eq_top_iff` to principal ideals `Ideal.span {ϖ}`. -/
theorem lucasIdealRank_span_singleton_eq_top_iff (P Q ϖ : R) :
    lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = ⊤ ↔
      ∀ k : ℕ, 1 ≤ k → ¬ ϖ ∣ lucasU P Q k := by
  simp only [lucasIdealRank_eq_top_iff, span_singleton_lucasU_le_span_singleton_iff]

/-- Specialization of `lucasIdealRank_eq_natCast_iff` to principal ideals `Ideal.span {ϖ}`. -/
theorem lucasIdealRank_span_singleton_eq_natCast_iff (P Q ϖ : R) (r : ℕ) :
    lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = r ↔
      1 ≤ r ∧ ϖ ∣ lucasU P Q r ∧ ∀ k : ℕ, 1 ≤ k → k < r → ¬ ϖ ∣ lucasU P Q k := by
  simp only [lucasIdealRank_eq_natCast_iff, span_singleton_lucasU_le_span_singleton_iff]

end CommRing

/-! ### Binet root existence and closed formulas over integral domains -/

section Binet

/-- Mapping a Lucas sequence `lucasU P Q` along a commutative ring homomorphism gives the
Lucas sequence with mapped parameters. -/
theorem map_lucasU {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P Q : R) (n : ℕ) :
    φ (lucasU P Q n) = lucasU (φ P) (φ Q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasU_zero]
  | one => simp [lucasU_one]
  | more k ih0 ih1 =>
    rw [lucasU_add_two, map_sub, map_mul, map_mul, ih0, ih1, lucasU_add_two]

/-- Mapping a companion Lucas sequence `lucasV P Q` along a commutative ring homomorphism gives
the companion Lucas sequence with mapped parameters. -/
theorem map_lucasV {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P Q : R) (n : ℕ) :
    φ (lucasV P Q n) = lucasV (φ P) (φ Q) n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [lucasV_zero, lucasV_zero, map_ofNat]
  | one => simp [lucasV_one]
  | more k ih0 ih1 =>
    rw [lucasV_add_two, map_sub, map_mul, map_mul, ih0, ih1, lucasV_add_two]

/-- Over an integral domain `R`, the characteristic polynomial `X ^ 2 - C P * X + C Q` splits
in `Kbar := AlgebraicClosure (FractionRing R)`, yielding characteristic roots `a, b : Kbar`
satisfying `a + b = algebraMap R Kbar P` and `a * b = algebraMap R Kbar Q`. -/
theorem exists_charRoots_lucas {R : Type*} [CommRing R] [IsDomain R] (P Q : R) :
    ∃ a b : AlgebraicClosure (FractionRing R),
      a + b = algebraMap R (AlgebraicClosure (FractionRing R)) P ∧
      a * b = algebraMap R (AlgebraicClosure (FractionRing R)) Q := by
  let Kbar := AlgebraicClosure (FractionRing R)
  let p : Polynomial Kbar :=
    Polynomial.X ^ 2 - Polynomial.C (algebraMap R Kbar P) * Polynomial.X +
      Polynomial.C (algebraMap R Kbar Q)
  have hp_split : p.Splits := IsAlgClosed.splits p
  have hlt :
      (- (Polynomial.C (algebraMap R Kbar P) * Polynomial.X) +
        Polynomial.C (algebraMap R Kbar Q)).degree <
        (Polynomial.X ^ 2 : Polynomial Kbar).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_neg]
      calc
        (Polynomial.C (algebraMap R Kbar P) * Polynomial.X).degree
          ≤ (Polynomial.C (algebraMap R Kbar P)).degree + Polynomial.X.degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
        _ < (Polynomial.X ^ 2 : Polynomial Kbar).degree := by
            rw [Polynomial.degree_X_pow]; norm_num
    · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_X_pow]; norm_num
  have hp_monic : p.Monic := by
    dsimp [p]
    rw [sub_eq_add_neg, add_assoc]
    exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) hlt
  have hp_deg : p.natDegree = 2 := by
    dsimp [p]
    rw [sub_eq_add_neg, add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
      Polynomial.natDegree_X_pow]
  have hcard : p.roots.card = 2 := by
    rw [← hp_split.natDegree_eq_card_roots, hp_deg]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hcard
  have hfac : p = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
    rw [hp_split.eq_prod_roots_of_monic hp_monic, hab]
    simp
  have hpoly :
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
        Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
    simp only [Polynomial.C_add, Polynomial.C_mul]
    ring
  rw [hpoly] at hfac
  have h1 := congrArg (fun f : Polynomial Kbar ↦ f.coeff 1) hfac
  have h0 := congrArg (fun f : Polynomial Kbar ↦ f.coeff 0) hfac
  simp only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h1 h0
  norm_num at h1 h0
  refine ⟨a, b, ?_, h0.symm⟩
  linear_combination h1

/-- Division-free Binet identity along an `R`-algebra map into any commutative ring `L`:
if `a + b = algebraMap R L P` and `a * b = algebraMap R L Q`, then
`(a - b) * algebraMap R L (lucasU P Q n) = a ^ n - b ^ n`. -/
theorem sub_mul_algebraMap_lucasU_eq_sub_pow {R L : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {P Q : R} {a b : L}
    (hsum : a + b = algebraMap R L P) (hprod : a * b = algebraMap R L Q) (n : ℕ) :
    (a - b) * algebraMap R L (lucasU P Q n) = a ^ n - b ^ n := by
  rw [map_lucasU, ← hsum, ← hprod]
  exact sub_mul_lucasU_eq_sub_pow a b n

/-- Distinct-root Binet formula along an `R`-algebra map into any field `L` (in particular
`AlgebraicClosure (FractionRing R)`): if `a + b = algebraMap R L P`, `a * b = algebraMap R L Q`,
and `a ≠ b`, then `algebraMap R L (lucasU P Q n) = (a ^ n - b ^ n) / (a - b)`. -/
theorem algebraMap_lucasU_eq_div_of_ne {R L : Type*} [CommRing R] [Field L]
    [Algebra R L] {P Q : R} {a b : L}
    (hsum : a + b = algebraMap R L P) (hprod : a * b = algebraMap R L Q) (hne : a ≠ b)
    (n : ℕ) :
    algebraMap R L (lucasU P Q n) = (a ^ n - b ^ n) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
  exact sub_mul_algebraMap_lucasU_eq_sub_pow hsum hprod n

/-- Repeated-root Binet formula along an `R`-algebra map into any commutative ring `L` (in
particular `AlgebraicClosure (FractionRing R)`): if `a + b = algebraMap R L P`,
`a * b = algebraMap R L Q`, and `a = b`, then
`algebraMap R L (lucasU P Q n) = (n : L) * a ^ (n - 1)` for all `n : ℕ` (including `n = 0`,
where both sides equal `0`). -/
theorem algebraMap_lucasU_eq_nsmul_pow_of_eq {R L : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {P Q : R} {a b : L}
    (hsum : a + b = algebraMap R L P) (hprod : a * b = algebraMap R L Q) (heq : a = b)
    (n : ℕ) :
    algebraMap R L (lucasU P Q n) = (n : L) * a ^ (n - 1) := by
  subst heq
  have hP : algebraMap R L P = 2 * a := by rw [← hsum, two_mul]
  have hQ : algebraMap R L Q = a ^ 2 := by rw [← hprod, sq]
  cases n with
  | zero => simp [lucasU_zero]
  | succ m =>
    rw [map_lucasU, hP, hQ]
    have hsol := isSolution_orderTwo_lucasU (2 * a) (a ^ 2)
    have h := succ_eq_of_isSolution_orderTwo_sq hsol m
    simp only [lucasU_zero, lucasU_one, mul_zero, sub_zero, mul_one, zero_add] at h
    simpa [Nat.cast_add, Nat.cast_one] using h

/-- Companion Binet formula for `lucasV` along an `R`-algebra map into any commutative ring `L`:
if `a + b = algebraMap R L P` and `a * b = algebraMap R L Q`, then
`algebraMap R L (lucasV P Q n) = a ^ n + b ^ n`. -/
theorem algebraMap_lucasV_eq_add_pow {R L : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {P Q : R} {a b : L}
    (hsum : a + b = algebraMap R L P) (hprod : a * b = algebraMap R L Q) (n : ℕ) :
    algebraMap R L (lucasV P Q n) = a ^ n + b ^ n := by
  rw [map_lucasV, ← hsum, ← hprod]
  exact lucasV_eq_add_pow a b n

end Binet

/-! ### Concrete non-vacuity and negative witnesses over `ℤ` -/

section Examples

/-- Positive witness: the Fibonacci parameters `(1, -1)` over `ℤ` form a regular Lucas
sequence. -/
theorem isRegularLucas_one_neg_one_int : IsRegularLucas (1 : ℤ) (-1) := by
  rw [isRegularLucas_iff_isCoprime, not_isDegenerateLucas_iff]
  refine ⟨fun n hn ↦ ?_, isCoprime_one_left⟩
  rw [lucasU_one_neg_one_eq_fib]
  exact Int.natCast_ne_zero.mpr (Nat.fib_pos.mpr hn).ne'

/-- Positive witness: the Fibonacci parameters `(1, -1)` over `ℤ` form a `Δ`-regular Lucas
sequence (`Δ = 5 ≠ 0`). -/
theorem isDeltaRegularLucas_one_neg_one_int : IsDeltaRegularLucas (1 : ℤ) (-1) :=
  ⟨isRegularLucas_one_neg_one_int, by norm_num⟩

/-- Negative witness: the parameters `(1, 1)` over `ℤ` define a degenerate Lucas sequence because
`lucasU 1 1 3 = 0`. -/
theorem isDegenerateLucas_one_one_int : IsDegenerateLucas (1 : ℤ) 1 := by
  refine ⟨3, by omega, ?_⟩
  have h2 : lucasU (1 : ℤ) 1 2 = 1 := by simp [lucasU_add_two]
  have h3 : lucasU (1 : ℤ) 1 3 = 1 * lucasU (1 : ℤ) 1 2 - 1 * lucasU (1 : ℤ) 1 1 :=
    lucasU_add_two 1 1 1
  rw [h2, lucasU_one] at h3
  norm_num [h3]

/-- Concrete rank of appearance witness: `(2)` has rank of appearance `3` in the Fibonacci
sequence over `ℤ`. -/
theorem lucasIdealRank_one_neg_one_int_span_two :
    lucasIdealRank (1 : ℤ) (-1) (Ideal.span ({(2 : ℤ)} : Set ℤ)) = 3 := by
  refine (lucasIdealRank_span_singleton_eq_natCast_iff (1 : ℤ) (-1) 2 3).mpr ?_
  refine ⟨by omega, ?_, fun k hk1 hk3 ↦ ?_⟩
  · rw [lucasU_one_neg_one_eq_fib]
    decide
  · have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl <;> simp

/-- Concrete rank of appearance witness: the zero ideal `⊥` has rank `⊤` for Fibonacci `(1, -1)`
over `ℤ`. -/
theorem lucasIdealRank_bot_one_neg_one_int :
    lucasIdealRank (1 : ℤ) (-1) ⊥ = ⊤ :=
  lucasIdealRank_bot_of_not_isDegenerate isRegularLucas_one_neg_one_int.not_isDegenerate

/-- Guarded `n = 0` check for `algebraMap_lucasU_eq_nsmul_pow_of_eq`, including `a = 0`. -/
example (P Q : ℤ) (a : AlgebraicClosure (FractionRing ℤ))
    (hsum : a + a = algebraMap ℤ (AlgebraicClosure (FractionRing ℤ)) P)
    (hprod : a * a = algebraMap ℤ (AlgebraicClosure (FractionRing ℤ)) Q) :
    algebraMap ℤ (AlgebraicClosure (FractionRing ℤ)) (lucasU P Q 0) =
      ((0 : ℕ) : AlgebraicClosure (FractionRing ℤ)) * a ^ (0 - 1) :=
  algebraMap_lucasU_eq_nsmul_pow_of_eq hsum hprod rfl 0

/-- Guarded `n = 0, a = 0` check for `algebraMap_lucasU_eq_nsmul_pow_of_eq`. -/
example :
    algebraMap ℤ (AlgebraicClosure (FractionRing ℤ)) (lucasU (0 : ℤ) 0 0) =
      ((0 : ℕ) : AlgebraicClosure (FractionRing ℤ)) *
        (0 : AlgebraicClosure (FractionRing ℤ)) ^ (0 - 1) :=
  algebraMap_lucasU_eq_nsmul_pow_of_eq (by simp) (by simp) rfl 0

end Examples

/-! ### Primitive prime divisors in polynomial rings -/

section PolynomialSection

open Polynomial

section PrimitivePrimeDivisor

/-- An element `ϖ : A[X]` is a *primitive prime divisor* of the term `lucasU P Q n` in the
polynomial ring `A[X]` if `1 ≤ n`, `ϖ` is irreducible of positive polynomial degree
(`0 < ϖ.natDegree`), `ϖ ∣ lucasU P Q n`, and `ϖ ∤ lucasU P Q k` for all `1 ≤ k < n`.

Requiring `0 < ϖ.natDegree` excludes irreducible constant elements `C p` when `A` is an
integral domain that is not a field (for instance `C 2` in `ℤ[X]`). -/
def IsPrimitivePrimeDivisor {A : Type*} [CommRing A]
    (P Q : A[X]) (n : ℕ) (ϖ : A[X]) : Prop :=
  1 ≤ n ∧ Irreducible ϖ ∧ 0 < ϖ.natDegree ∧ ϖ ∣ LinearRecurrence.lucasU P Q n ∧
    ∀ k : ℕ, 1 ≤ k → k < n → ¬ ϖ ∣ LinearRecurrence.lucasU P Q k

variable {A : Type*} [CommRing A]

@[simp, grind =]
theorem isPrimitivePrimeDivisor_iff (P Q : A[X]) (n : ℕ) (ϖ : A[X]) :
    IsPrimitivePrimeDivisor P Q n ϖ ↔
      1 ≤ n ∧ Irreducible ϖ ∧ 0 < ϖ.natDegree ∧ ϖ ∣ LinearRecurrence.lucasU P Q n ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ¬ ϖ ∣ LinearRecurrence.lucasU P Q k :=
  Iff.rfl

/-- A primitive prime divisor occurs only at indices `1 ≤ n`. -/
theorem IsPrimitivePrimeDivisor.one_le {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : 1 ≤ n :=
  h.1

/-- A primitive prime divisor occurs only at positive indices `0 < n`. -/
theorem IsPrimitivePrimeDivisor.pos {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : 0 < n :=
  h.1

/-- A primitive prime divisor is irreducible in `A[X]`. -/
theorem IsPrimitivePrimeDivisor.irreducible {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : Irreducible ϖ :=
  h.2.1

/-- A primitive prime divisor in `A[X]` has positive polynomial degree. -/
theorem IsPrimitivePrimeDivisor.pos_natDegree {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : 0 < ϖ.natDegree :=
  h.2.2.1

/-- A primitive prime divisor of `lucasU P Q n` divides `lucasU P Q n`. -/
theorem IsPrimitivePrimeDivisor.dvd {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : ϖ ∣ LinearRecurrence.lucasU P Q n :=
  h.2.2.2.1

/-- A primitive prime divisor of `lucasU P Q n` does not divide `lucasU P Q k` for `1 ≤ k < n`. -/
theorem IsPrimitivePrimeDivisor.not_dvd_of_lt {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ¬ ϖ ∣ LinearRecurrence.lucasU P Q k :=
  h.2.2.2.2 k hk1 hkn

/-- A primitive prime divisor in `A[X]` is nonzero. -/
theorem IsPrimitivePrimeDivisor.ne_zero {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : ϖ ≠ 0 :=
  h.irreducible.ne_zero

/-- A primitive prime divisor in `A[X]` is not a unit. -/
theorem IsPrimitivePrimeDivisor.not_isUnit {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : ¬ IsUnit ϖ :=
  h.irreducible.not_isUnit

/-- No polynomial is a primitive prime divisor of `lucasU P Q 0`. -/
theorem not_isPrimitivePrimeDivisor_zero (P Q ϖ : A[X]) :
    ¬ IsPrimitivePrimeDivisor P Q 0 ϖ :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le

/-- There does not exist a primitive prime divisor of `lucasU P Q 0`. -/
theorem not_exists_isPrimitivePrimeDivisor_zero (P Q : A[X]) :
    ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q 0 ϖ :=
  fun ⟨ϖ, hϖ⟩ ↦ not_isPrimitivePrimeDivisor_zero P Q ϖ hϖ

/-- No polynomial is a primitive prime divisor of `lucasU P Q 1 = 1`. -/
theorem not_isPrimitivePrimeDivisor_one (P Q ϖ : A[X]) :
    ¬ IsPrimitivePrimeDivisor P Q 1 ϖ := by
  intro h
  have hdvd : ϖ ∣ 1 := by simpa [LinearRecurrence.lucasU_one] using h.dvd
  exact h.not_isUnit (isUnit_of_dvd_one hdvd)

/-- There does not exist a primitive prime divisor of `lucasU P Q 1 = 1`. -/
theorem not_exists_isPrimitivePrimeDivisor_one (P Q : A[X]) :
    ¬ ∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q 1 ϖ :=
  fun ⟨ϖ, hϖ⟩ ↦ not_isPrimitivePrimeDivisor_one P Q ϖ hϖ

/-- Any primitive prime divisor occurs at index `n ≥ 2`. -/
theorem IsPrimitivePrimeDivisor.two_le {P Q : A[X]} {n : ℕ} {ϖ : A[X]}
    (h : IsPrimitivePrimeDivisor P Q n ϖ) : 2 ≤ n := by
  have hn1 := h.one_le
  have hne1 : n ≠ 1 := by
    rintro rfl
    exact not_isPrimitivePrimeDivisor_one P Q ϖ h
  omega

/-- Characterization of primitive prime divisors via `lucasIdealRank`:
`ϖ` is a primitive prime divisor of `lucasU P Q n` if and only if `ϖ` is irreducible of
positive degree and `lucasIdealRank P Q (Ideal.span {ϖ}) = n`. -/
theorem isPrimitivePrimeDivisor_iff_lucasIdealRank_eq (P Q : A[X]) (n : ℕ) (ϖ : A[X]) :
    IsPrimitivePrimeDivisor P Q n ϖ ↔
      Irreducible ϖ ∧ 0 < ϖ.natDegree ∧
        lucasIdealRank P Q (Ideal.span ({ϖ} : Set A[X])) = n := by
  rw [isPrimitivePrimeDivisor_iff, lucasIdealRank_span_singleton_eq_natCast_iff]
  tauto

end PrimitivePrimeDivisor

/-! ### Existence of positive-degree irreducible divisors over UFDs -/

/-- Every polynomial `f : A[X]` of positive `natDegree` over a unique factorization domain `A`
admits an irreducible divisor `ϖ : A[X]` with `0 < ϖ.natDegree`. -/
theorem exists_pos_natDegree_irreducible_dvd_of_pos_natDegree
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {f : A[X]} (hf : 0 < f.natDegree) :
    ∃ ϖ : A[X], Irreducible ϖ ∧ 0 < ϖ.natDegree ∧ ϖ ∣ f := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hf0
  by_contra hnone
  push Not at hnone
  have hzero : ∀ ϖ ∈ UniqueFactorizationMonoid.factors f, ϖ.natDegree = 0 := by
    intro ϖ hϖ
    by_contra hne0
    exact hnone ϖ (UniqueFactorizationMonoid.irreducible_of_factor ϖ hϖ)
      (Nat.pos_of_ne_zero hne0) (UniqueFactorizationMonoid.dvd_of_mem_factors hϖ)
  have hsum : ((UniqueFactorizationMonoid.factors f).map natDegree).sum = 0 := by
    rw [Multiset.sum_eq_zero_iff]
    intro d hd
    obtain ⟨ϖ, hϖ, rfl⟩ := Multiset.mem_map.mp hd
    exact hzero ϖ hϖ
  have hdeg : f.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← hu]
    calc
      ((UniqueFactorizationMonoid.factors f).prod * (u : A[X])).natDegree
        ≤ (UniqueFactorizationMonoid.factors f).prod.natDegree +
            (u : A[X]).natDegree := natDegree_mul_le
      _ = (UniqueFactorizationMonoid.factors f).prod.natDegree := by
            rw [natDegree_coe_units, add_zero]
      _ ≤ ((UniqueFactorizationMonoid.factors f).map natDegree).sum :=
            natDegree_multiset_prod_le _
      _ = 0 := hsum
  omega

/-! ### Concrete primitive prime divisor benchmarks over `ℤ[X]` -/

section Examples

/-- Positive witness over `ℤ[X]`: `X` is a primitive prime divisor of `lucasU X (-1) 2 = X`. -/
theorem isPrimitivePrimeDivisor_X_neg_one_two_int :
    IsPrimitivePrimeDivisor (X : ℤ[X]) (-1) 2 X := by
  rw [isPrimitivePrimeDivisor_iff]
  refine ⟨by omega, irreducible_X, by simp, ?_, fun k hk1 hk2 ↦ ?_⟩
  · have h2 : LinearRecurrence.lucasU (X : ℤ[X]) (-1) 2 = X := by
      simp [LinearRecurrence.lucasU_add_two]
    rw [h2]
  · have hk : k = 1 := by omega
    subst hk
    rw [LinearRecurrence.lucasU_one]
    exact fun hdvd ↦ (irreducible_X (R := ℤ)).not_isUnit (isUnit_of_dvd_one hdvd)

/-- Negative witness over `ℤ[X]`: `C (2 : ℤ)` divides `lucasU (C 2) (2 * X + 1) 2 = C 2`, is
irreducible in `ℤ[X]`, and does not divide `lucasU (C 2) (2 * X + 1) 1 = 1`, yet fails to be a
primitive prime divisor because `(C (2 : ℤ)).natDegree = 0`. -/
theorem not_isPrimitivePrimeDivisor_C_two_int :
    ¬ IsPrimitivePrimeDivisor (C (2 : ℤ)) (2 * X + 1) 2 (C 2) := by
  intro h
  have hdeg := h.pos_natDegree
  simp at hdeg

end Examples

end PolynomialSection

end Papers.arxiv_2410_04957
