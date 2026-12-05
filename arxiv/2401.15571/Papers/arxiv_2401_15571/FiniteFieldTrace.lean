module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, Gennian Ge, "New results on
   sparse representations in unions of orthonormal bases", arXiv:2401.15571v1,
   https://arxiv.org/abs/2401.15571v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import PaperLib.FieldTheory.Finite.SubfieldLattice

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Trace
import PaperLib.Algebra.CharP.ArtinSchreier

/-!
# Binary Finite Field Towers, Relative Traces, and Unit-Circle Polar Decompositions

This module develops the binary finite field preliminaries and quadratic extension infrastructure
for `arXiv:2401.15571v1` (*New results on sparse representations in unions of orthonormal bases*
by Tao Zhang and Gennian Ge):

1. **Coherent binary subfield tower (`Papers.arxiv_2401_15571.binarySubfield`,
   `Papers.arxiv_2401_15571.binarySubfieldFinset`)**: models the ambient field $\mathbb{F}_{2^n}$ as
   `GaloisField 2 n` and every intermediate binary subfield $\mathbb{F}_{2^k}$ (`k ∣ n`) canonically
   inside `GaloisField 2 n` as `TauCeti.frobeniusFixedSubfield (GaloisField 2 n) 2 k`, giving
   choice-free inclusion `binarySubfield n l ≤ binarySubfield n m` for `l ∣ m`, exact bridge to
   `IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) k`, and cardinality `2 ^ k`.
2. **Degree-parameterized polynomial relative trace (`Papers.arxiv_2401_15571.relTraceSum`)**:
   defines the explicit Frobenius trace sum $\mathrm{Tr}_m^k(a) = \sum_{j=0}^{k/m - 1} a^{2^{j m}}$
   on any semiring `R`, bridges `relTraceSum m n` on `GaloisField 2 n` to `Algebra.trace` over
   `binarySubfield n m`, and establishes subfield landing, additivity, subfield-scalar linearity,
   Frobenius invariance, uniform fiber cardinality $2^{n - m}$ (both ambient and restricted to
   `binarySubfieldFinset d m`), and trace transitivity $\mathrm{Tr}_l^n = \mathrm{Tr}_l^m \circ
   \mathrm{Tr}_m^n$ for `l ∣ m ∣ n`.
3. **Prime-subfield sign character and quadratic equations (`Papers.arxiv_2401_15571.gf2ZMod2Equiv`,
   `Papers.arxiv_2401_15571.gf2Bit`, `Papers.arxiv_2401_15571.gf2Sign`)**: identifies
   `binarySubfield n 1` with `ZMod 2`, defines the real sign map `x ↦ (-1) ^ gf2Bit x` realizing
   $x \mapsto (-1)^x$ on $\mathbb{F}_2$, proves the additive character law on `binarySubfield n 1`,
   proves balanced vanishing $\sum_{x \in \mathbb{F}_{2^n}} (-1)^{\mathrm{Tr}_1^n(x)} = 0$ and
   subfield character orthogonality, and characterizes solvability of $x^2 + a x + b = 0$
   ($a \ne 0$) by $\mathrm{Tr}_1^n(b / a^2) = 0$ (both in `GaloisField 2 n` and inside
   `binarySubfield d m`).
4. **Quadratic conjugation and unit-circle polar decomposition (`Papers.arxiv_2401_15571.gf2Conj`,
   `Papers.arxiv_2401_15571.gf2UnitCircle`, `Papers.arxiv_2401_15571.polarEquiv`)**: defines
   conjugation $\overline{a} = a^{2^m}$ and the unit circle
   $U = \{u \in \mathbb{F}_{2^{2m}} : u^{2^m + 1} = 1\}$ in `GaloisField 2 (2 * m)`, proves unique
   polar factorization $a = u v$ with $u \in U$ and $v \in \mathbb{F}_{2^m}^\times$ for every
   $a \ne 0$, deduces $|U| = 2^m + 1$, and packages the resulting double-sum decomposition over
   $U \times \mathbb{F}_{2^m}^\times$.

## Main declarations

* `Papers.arxiv_2401_15571.binarySubfield`, `Papers.arxiv_2401_15571.binarySubfieldFinset`:
  canonical Frobenius-fixed subfields $\mathbb{F}_{2^k} \subseteq \mathbb{F}_{2^n}$ and their
  `Finset` carriers.
* `Papers.arxiv_2401_15571.natCard_binarySubfield`,
  `Papers.arxiv_2401_15571.card_binarySubfieldFinset`: exact cardinality $2^k$ whenever $0 < n$ and
  $k \mid n$.
* `Papers.arxiv_2401_15571.relTraceSum`,
  `Papers.arxiv_2401_15571.relTraceSum_eq_algebraMap_trace`: explicit polynomial relative trace
  $\sum_{j < k/m} a^{2^{jm}}$ and its identification with `Algebra.trace`.
* `Papers.arxiv_2401_15571.relTraceSum_mem_binarySubfield`,
  `Papers.arxiv_2401_15571.relTraceSum_add`, `Papers.arxiv_2401_15571.relTraceSum_mul_of_mem`,
  `Papers.arxiv_2401_15571.relTraceSum_pow_two_pow`,
  `Papers.arxiv_2401_15571.card_filter_relTraceSum_eq`,
  `Papers.arxiv_2401_15571.card_filter_binarySubfieldFinset_relTraceSum_eq`: subfield landing and
  algebraic / counting properties of the relative trace.
* `Papers.arxiv_2401_15571.relTraceSum_trans`: transitivity
  $\mathrm{Tr}_l^n(a) = \mathrm{Tr}_l^m(\mathrm{Tr}_m^n(a))$.
* `Papers.arxiv_2401_15571.gf2ZMod2Equiv`, `Papers.arxiv_2401_15571.gf2Bit`,
  `Papers.arxiv_2401_15571.gf2Sign`, `Papers.arxiv_2401_15571.gf2Sign_add_of_mem`,
  `Papers.arxiv_2401_15571.sum_gf2Sign_relTraceSum_one`,
  `Papers.arxiv_2401_15571.sum_binarySubfieldFinset_gf2Sign_relTraceSum_one_mul`: prime-subfield
  isomorphism with `ZMod 2`, real sign character, and trace-character orthogonality sums.
* `Papers.arxiv_2401_15571.exists_sq_add_mul_add_eq_zero_iff`,
  `Papers.arxiv_2401_15571.exists_mem_binarySubfield_sq_add_mul_add_eq_zero_iff`: trace criterion
  $\mathrm{Tr}_1^n(b / a^2) = 0$ for quadratic solvability of $x^2 + a x + b = 0$ ($a \ne 0$).
* `Papers.arxiv_2401_15571.gf2Conj`, `Papers.arxiv_2401_15571.gf2UnitCircle`,
  `Papers.arxiv_2401_15571.existsUnique_unitCircle_mul_subfield`,
  `Papers.arxiv_2401_15571.polarEquiv`, `Papers.arxiv_2401_15571.card_gf2UnitCircle`,
  `Papers.arxiv_2401_15571.sum_nonzero_eq_sum_unitCircle_sum_subfield_nonzero`: Frobenius
  conjugation, unit circle $U$, unique polar decomposition, $|U| = 2^m + 1$, and polar sum
  splitting.

## Source correspondence

* `main.tex`, Section 2 (`\label{pre}`, lines 100–128):
  * Relative trace definition and landing in $\mathbb{F}_{2^m}$ (lines 101–103):
    `Papers.arxiv_2401_15571.relTraceSum`,
    `Papers.arxiv_2401_15571.relTraceSum_eq_algebraMap_trace`,
    `Papers.arxiv_2401_15571.relTraceSum_mem_binarySubfield`,
    `Papers.arxiv_2401_15571.relTraceSum_mem_binarySubfield_of_mem`.
  * `\label{lemma3}` (lines 104–112): `Papers.arxiv_2401_15571.relTraceSum_add`,
    `Papers.arxiv_2401_15571.relTraceSum_mul_of_mem`,
    `Papers.arxiv_2401_15571.relTraceSum_pow_two_pow`,
    `Papers.arxiv_2401_15571.relTraceSum_pow_two_pow_of_mem`,
    `Papers.arxiv_2401_15571.card_filter_relTraceSum_eq`,
    `Papers.arxiv_2401_15571.card_filter_binarySubfieldFinset_relTraceSum_eq`.
  * Unlabelled trace transitivity lemma (lines 114–116):
    `Papers.arxiv_2401_15571.relTraceSum_trans`.
  * `\label{coro1}` (lines 118–123): `Papers.arxiv_2401_15571.gf2Sign`,
    `Papers.arxiv_2401_15571.sum_gf2Sign_relTraceSum_one`,
    `Papers.arxiv_2401_15571.sum_gf2Sign_relTraceSum_one_mul`,
    `Papers.arxiv_2401_15571.sum_binarySubfieldFinset_gf2Sign_relTraceSum_one_mul`.
  * `\label{lemma1}` (lines 125–127): `Papers.arxiv_2401_15571.exists_sq_add_mul_add_eq_zero_iff`,
    `Papers.arxiv_2401_15571.exists_mem_binarySubfield_sq_add_mul_add_eq_zero_iff`.
* `main.tex`, Section 3 (`\label{proof}`, lines 148–150):
  * Conjugation $\overline{a} := a^{2^m}$, unit circle $U$, and unique polar factorization $a = u v$
    (lines 148–150, 164–166): `Papers.arxiv_2401_15571.gf2Conj`,
    `Papers.arxiv_2401_15571.relTraceSum_one_two_mul`, `Papers.arxiv_2401_15571.gf2UnitCircle`,
    `Papers.arxiv_2401_15571.existsUnique_unitCircle_mul_subfield`,
    `Papers.arxiv_2401_15571.polarEquiv`, `Papers.arxiv_2401_15571.card_gf2UnitCircle`,
    `Papers.arxiv_2401_15571.sum_nonzero_eq_sum_unitCircle_sum_subfield_nonzero`.
-/

public section

namespace Papers.arxiv_2401_15571

/-! ### 1. Finite-Type Instances and Characteristic-2 Helpers on `GaloisField 2 n` -/

/-- Canonical `Fintype` structure on `GaloisField 2 n` induced by `Finite (GaloisField 2 n)`. -/
noncomputable scoped instance instFintypeGaloisFieldTwo (n : ℕ) : Fintype (GaloisField 2 n) :=
  Fintype.ofFinite (GaloisField 2 n)

/-- Classical decidable equality on `GaloisField 2 n`. -/
noncomputable scoped instance instDecidableEqGaloisFieldTwo (n : ℕ) :
    DecidableEq (GaloisField 2 n) :=
  Classical.typeDecidableEq (GaloisField 2 n)

private lemma fintypeCard_two {n : ℕ} (hn : n ≠ 0) : Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn]

/-- When `[NeZero n]` holds, `Fintype.card (GaloisField 2 n)` simplifies to `2 ^ n`. -/
@[simp]
theorem fintypeCard_two_of_neZero (n : ℕ) [NeZero n] :
    Fintype.card (GaloisField 2 n) = 2 ^ n :=
  fintypeCard_two (NeZero.ne n)

private lemma charTwo_neg_eq {R : Type*} [Ring R] [CharP R 2] (x : R) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, CharTwo.add_self_eq_zero]

private lemma charTwo_sub_eq_add {R : Type*} [Ring R] [CharP R 2] (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, charTwo_neg_eq]

private lemma charTwo_add_eq_zero_iff {R : Type*} [Ring R] [CharP R 2] {x y : R} :
    x + y = 0 ↔ x = y := by
  rw [← charTwo_sub_eq_add, sub_eq_zero]

private lemma charTwo_sq_inj {F : Type*} [Field F] [CharP F 2] {x y : F} (h : x ^ 2 = y ^ 2) :
    x = y := by
  rw [← charTwo_add_eq_zero_iff] at h ⊢
  have hfrob : (x + y) ^ 2 = x ^ 2 + y ^ 2 := map_add (frobenius F 2) x y
  rw [← hfrob] at h
  exact sq_eq_zero_iff.mp h

/-! ### 2. Coherent Binary Subfield Tower -/

/-- Canonical subfield $\mathbb{F}_{2^k}$ inside `GaloisField 2 n`, defined as the fixed locus
`{x : GaloisField 2 n | x ^ (2 ^ k) = x}` of the `k`-th iterate of the `2`-power Frobenius. -/
noncomputable def binarySubfield (n k : ℕ) : Subfield (GaloisField 2 n) :=
  TauCeti.frobeniusFixedSubfield (GaloisField 2 n) 2 k

/-- Definitional identification of `binarySubfield` with `TauCeti.frobeniusFixedSubfield`. -/
theorem binarySubfield_def (n k : ℕ) :
    binarySubfield n k = TauCeti.frobeniusFixedSubfield (GaloisField 2 n) 2 k := by
  rfl

/-- Membership in `binarySubfield n k` holds if and only if `x ^ (2 ^ k) = x`. -/
@[simp, grind =]
theorem mem_binarySubfield {n k : ℕ} {x : GaloisField 2 n} :
    x ∈ binarySubfield n k ↔ x ^ (2 ^ k) = x := by
  rw [binarySubfield_def, TauCeti.mem_frobeniusFixedSubfield]

/-- Choice-free tower monotonicity: if `l ∣ m`, then `binarySubfield n l ≤ binarySubfield n m`. -/
theorem binarySubfield_le_of_dvd {n l m : ℕ} (h : l ∣ m) :
    binarySubfield n l ≤ binarySubfield n m := by
  rw [binarySubfield_def, binarySubfield_def]
  exact TauCeti.frobeniusFixedSubfield_le_of_dvd h

/-- Elementwise inclusion along divisibility `l ∣ m` in the binary subfield tower. -/
theorem mem_binarySubfield_of_dvd {n l m : ℕ} (h : l ∣ m) {x : GaloisField 2 n}
    (hx : x ∈ binarySubfield n l) : x ∈ binarySubfield n m :=
  binarySubfield_le_of_dvd h hx

@[simp]
theorem binarySubfield_zero (n : ℕ) : binarySubfield n 0 = ⊤ := by
  rw [binarySubfield_def, TauCeti.frobeniusFixedSubfield_zero]

/-- For `0 < n`, the `n`-th binary subfield `binarySubfield n n` is the entire ambient field `⊤`. -/
theorem binarySubfield_self {n : ℕ} (hn : 0 < n) : binarySubfield n n = ⊤ := by
  ext x
  simp only [mem_binarySubfield, Subfield.mem_top, iff_true, ← fintypeCard_two hn.ne']
  exact FiniteField.pow_card x

@[simp]
theorem binarySubfield_self_of_neZero (n : ℕ) [NeZero n] : binarySubfield n n = ⊤ :=
  binarySubfield_self (NeZero.pos n)

/-- Intersection of two binary subfields equals the binary subfield at `Nat.gcd l m`. -/
@[simp]
theorem binarySubfield_inf (n l m : ℕ) :
    binarySubfield n l ⊓ binarySubfield n m = binarySubfield n (Nat.gcd l m) := by
  rw [binarySubfield_def, binarySubfield_def, binarySubfield_def,
    TauCeti.frobeniusFixedSubfield_inf]

/-- An element of `GaloisField 2 n` lies in the prime subfield `binarySubfield n 1` if and only if
it is `0` or `1`. -/
theorem mem_binarySubfield_one_iff {n : ℕ} {x : GaloisField 2 n} :
    x ∈ binarySubfield n 1 ↔ x = 0 ∨ x = 1 := by
  rw [mem_binarySubfield, pow_one, ← sub_eq_zero]
  have hfac : x ^ 2 - x = x * (x - 1) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero]

/-- Exact bridge from `IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) k` to
`binarySubfield n k`. -/
theorem toSubfield_frobeniusPow_eq_binarySubfield (n k : ℕ) :
    (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) k).toSubfield =
      binarySubfield n k := by
  ext x
  rw [IntermediateField.mem_toSubfield, IntermediateField.mem_frobeniusPow, Nat.card_zmod,
    mem_binarySubfield]

/-- Whenever `0 < n` and `k ∣ n`, the canonical subfield `binarySubfield n k` has cardinality
`2 ^ k`. -/
theorem natCard_binarySubfield {n k : ℕ} (hn : 0 < n) (hk : k ∣ n) :
    Nat.card (binarySubfield n k) = 2 ^ k := by
  have hdvd : k ∣ Module.finrank (ZMod 2) (GaloisField 2 n) := by
    rwa [GaloisField.finrank 2 hn.ne']
  have heq : ↥(binarySubfield n k) ≃
      ↥(IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 n) k) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [← IntermediateField.mem_toSubfield, toSubfield_frobeniusPow_eq_binarySubfield]
  rw [Nat.card_congr heq, IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]

/-- `[NeZero n]` spelling of `natCard_binarySubfield`. -/
theorem natCard_binarySubfield_of_neZero {n k : ℕ} [NeZero n] (hk : k ∣ n) :
    Nat.card (binarySubfield n k) = 2 ^ k :=
  natCard_binarySubfield (NeZero.pos n) hk

private noncomputable def binarySubfieldRingEquiv {m d : ℕ} (hd : 0 < d) (hmd : m ∣ d) :
    ↥(binarySubfield d m) ≃+* GaloisField 2 m := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmd hd
  let _ : Fintype ↥(binarySubfield d m) := Fintype.ofFinite _
  refine FiniteField.ringEquivOfCardEq ?_
  rw [Fintype.card_eq_nat_card, natCard_binarySubfield hd hmd, fintypeCard_two hm.ne']

/-- The `Finset` of elements in `GaloisField 2 n` belonging to `binarySubfield n k`. -/
noncomputable def binarySubfieldFinset (n k : ℕ) : Finset (GaloisField 2 n) :=
  Finset.univ.filter fun x ↦ x ^ (2 ^ k) = x

/-- Explicit filter characterization of `binarySubfieldFinset`. -/
theorem binarySubfieldFinset_def (n k : ℕ) :
    binarySubfieldFinset n k = Finset.univ.filter fun x ↦ x ^ (2 ^ k) = x := by
  rfl

/-- Membership in `binarySubfieldFinset n k` is equivalent to membership in `binarySubfield n k`. -/
@[simp, grind =]
theorem mem_binarySubfieldFinset {n k : ℕ} {x : GaloisField 2 n} :
    x ∈ binarySubfieldFinset n k ↔ x ∈ binarySubfield n k := by
  simp only [binarySubfieldFinset_def, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_binarySubfield]

/-- Zero belongs to every `binarySubfieldFinset n k`. -/
theorem zero_mem_binarySubfieldFinset (n k : ℕ) :
    (0 : GaloisField 2 n) ∈ binarySubfieldFinset n k :=
  mem_binarySubfieldFinset.mpr (Subfield.zero_mem _)

/-- One belongs to every `binarySubfieldFinset n k`. -/
theorem one_mem_binarySubfieldFinset (n k : ℕ) :
    (1 : GaloisField 2 n) ∈ binarySubfieldFinset n k :=
  mem_binarySubfieldFinset.mpr (Subfield.one_mem _)

/-- Inclusion of `binarySubfieldFinset` carriers along divisibility `l ∣ m`. -/
theorem binarySubfieldFinset_subset_of_dvd {n l m : ℕ} (h : l ∣ m) :
    binarySubfieldFinset n l ⊆ binarySubfieldFinset n m := by
  intro x hx
  exact mem_binarySubfieldFinset.mpr (binarySubfield_le_of_dvd h (mem_binarySubfieldFinset.mp hx))

/-- For `0 < n`, `binarySubfieldFinset n n` equals `Finset.univ`. -/
theorem binarySubfieldFinset_self {n : ℕ} (hn : 0 < n) :
    binarySubfieldFinset n n = Finset.univ := by
  ext x
  simp [binarySubfield_self hn]

@[simp]
theorem binarySubfieldFinset_self_of_neZero (n : ℕ) [NeZero n] :
    binarySubfieldFinset n n = Finset.univ :=
  binarySubfieldFinset_self (NeZero.pos n)

/-- The prime subfield `Finset` `binarySubfieldFinset n 1` consists precisely of `{0, 1}`. -/
theorem binarySubfieldFinset_one (n : ℕ) :
    binarySubfieldFinset n 1 = ({0, 1} : Finset (GaloisField 2 n)) := by
  ext x
  rw [mem_binarySubfieldFinset, mem_binarySubfield_one_iff, Finset.mem_insert,
    Finset.mem_singleton]

/-- Whenever `0 < n` and `k ∣ n`, `binarySubfieldFinset n k` has cardinality `2 ^ k`. -/
theorem card_binarySubfieldFinset {n k : ℕ} (hn : 0 < n) (hk : k ∣ n) :
    (binarySubfieldFinset n k).card = 2 ^ k := by
  have heq : ↥(binarySubfieldFinset n k) ≃ ↥(binarySubfield n k) :=
    Equiv.subtypeEquivRight fun _ ↦ mem_binarySubfieldFinset
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq,
    natCard_binarySubfield hn hk]

/-- `[NeZero n]` spelling of `card_binarySubfieldFinset`. -/
theorem card_binarySubfieldFinset_of_neZero {n k : ℕ} [NeZero n] (hk : k ∣ n) :
    (binarySubfieldFinset n k).card = 2 ^ k :=
  card_binarySubfieldFinset (NeZero.pos n) hk

/-- Whenever `0 < n` and `k ∣ n`, removing `0` from `binarySubfieldFinset n k` leaves `2 ^ k - 1`
nonzero elements. -/
theorem card_binarySubfieldFinset_erase_zero {n k : ℕ} (hn : 0 < n) (hk : k ∣ n) :
    ((binarySubfieldFinset n k).erase 0).card = 2 ^ k - 1 := by
  rw [Finset.card_erase_of_mem (zero_mem_binarySubfieldFinset n k),
    card_binarySubfieldFinset hn hk]

/-! ### 3. Explicit Polynomial Relative Trace and Section 2 Properties -/

/-- Degree-parameterized polynomial relative trace
$\mathrm{Tr}_m^k(a) = \sum_{j=0}^{k/m - 1} a^{2^{j m}}$ on any semiring `R`. Evaluating
`relTraceSum r m b` directly on an element `b : GaloisField 2 d` belonging to `binarySubfield d m`
computes the subfield relative trace without subtype coercions. -/
def relTraceSum {R : Type*} [Semiring R] (m k : ℕ) (a : R) : R :=
  ∑ j ∈ Finset.range (k / m), a ^ (2 ^ (j * m))

/-- Definitional sum expansion of `relTraceSum`. -/
theorem relTraceSum_def {R : Type*} [Semiring R] (m k : ℕ) (a : R) :
    relTraceSum m k a = ∑ j ∈ Finset.range (k / m), a ^ (2 ^ (j * m)) := by
  rfl

@[simp, grind =]
theorem relTraceSum_zero {R : Type*} [Semiring R] (m k : ℕ) :
    relTraceSum m k (0 : R) = 0 := by
  rw [relTraceSum_def]
  exact Finset.sum_eq_zero fun j _ ↦ zero_pow (by positivity)

@[simp]
theorem relTraceSum_zero_left {R : Type*} [Semiring R] (k : ℕ) (a : R) :
    relTraceSum 0 k a = 0 := by
  simp [relTraceSum_def]

@[simp]
theorem relTraceSum_zero_right {R : Type*} [Semiring R] (m : ℕ) (a : R) :
    relTraceSum m 0 a = 0 := by
  simp [relTraceSum_def]

/-- For `0 < m`, the self-trace `relTraceSum m m a` equals `a`. -/
theorem relTraceSum_self {R : Type*} [Semiring R] {m : ℕ} (hm : 0 < m) (a : R) :
    relTraceSum m m a = a := by
  rw [relTraceSum_def, Nat.div_self hm, Finset.sum_range_one, zero_mul, pow_zero, pow_one]

@[simp]
theorem relTraceSum_self_of_neZero {R : Type*} [Semiring R] (m : ℕ) [NeZero m] (a : R) :
    relTraceSum m m a = a :=
  relTraceSum_self (NeZero.pos m) a

/-- Every semiring homomorphism commutes with `relTraceSum`. -/
theorem map_relTraceSum {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (φ : F) (m k : ℕ) (a : R) :
    φ (relTraceSum m k a) = relTraceSum m k (φ a) := by
  rw [relTraceSum_def, relTraceSum_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_pow φ a (2 ^ (j * m))

private lemma coe_relTraceSum_binarySubfield {d r m : ℕ} (z : ↥(binarySubfield d m)) :
    ((relTraceSum r m z : ↥(binarySubfield d m)) : GaloisField 2 d) =
      relTraceSum r m (z : GaloisField 2 d) :=
  map_relTraceSum (binarySubfield d m).subtype r m z

/-- Additivity of the relative trace in characteristic `2`:
$\mathrm{Tr}_m^k(a + b) = \mathrm{Tr}_m^k(a) + \mathrm{Tr}_m^k(b)$. -/
theorem relTraceSum_add {R : Type*} [CommSemiring R] [CharP R 2] (m k : ℕ) (a b : R) :
    relTraceSum m k (a + b) = relTraceSum m k a + relTraceSum m k b := by
  rw [relTraceSum_def, relTraceSum_def, relTraceSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ map_add (iterateFrobenius R 2 (j * m)) a b

/-- Squaring commutes with `relTraceSum` in characteristic `2`. -/
theorem relTraceSum_sq {R : Type*} [CommSemiring R] [CharP R 2] (m k : ℕ) (a : R) :
    relTraceSum m k (a ^ 2) = (relTraceSum m k a) ^ 2 := by
  simpa only [frobenius_def] using (map_relTraceSum (frobenius R 2) m k a).symm

/-- Over a field of characteristic `2`, `relTraceSum m k (a ^ 2) = 0` holds iff
`relTraceSum m k a = 0`. -/
theorem relTraceSum_sq_eq_zero_iff {F : Type*} [Field F] [CharP F 2] (m k : ℕ) (a : F) :
    relTraceSum m k (a ^ 2) = 0 ↔ relTraceSum m k a = 0 := by
  rw [relTraceSum_sq, sq_eq_zero_iff]

/-- Subfield-scalar linearity of `relTraceSum`: if `c ∈ binarySubfield d m`, then
`relTraceSum m k (c * a) = c * relTraceSum m k a`. -/
theorem relTraceSum_mul_of_mem {d m k : ℕ} {c : GaloisField 2 d} (hc : c ∈ binarySubfield d m)
    (a : GaloisField 2 d) :
    relTraceSum m k (c * a) = c * relTraceSum m k a := by
  rw [relTraceSum_def, relTraceSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, mem_binarySubfield.mp (mem_binarySubfield_of_dvd (Nat.dvd_mul_left m j) hc)]

/-- Right subfield-scalar linearity of `relTraceSum`. -/
theorem relTraceSum_mul_right_of_mem {d m k : ℕ} (a : GaloisField 2 d) {c : GaloisField 2 d}
    (hc : c ∈ binarySubfield d m) :
    relTraceSum m k (a * c) = relTraceSum m k a * c := by
  rw [mul_comm, relTraceSum_mul_of_mem hc, mul_comm]

private lemma relTraceSum_pow_two_pow_eq_of_pow_eq {R : Type*} [CommRing R] [CharP R 2]
    {m k : ℕ} (hmk : m ∣ k) {a : R} (ha : a ^ (2 ^ k) = a) :
    (relTraceSum m k a) ^ (2 ^ m) = relTraceSum m k a := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [relTraceSum_zero_right, zero_pow (by positivity)]
  · have hqm : (k / m) * m = k := Nat.div_mul_cancel hmk
    have hfrob : (relTraceSum m k a) ^ (2 ^ m) =
        ∑ j ∈ Finset.range (k / m), a ^ (2 ^ ((j + 1) * m)) := by
      change iterateFrobenius R 2 m (relTraceSum m k a) = _
      rw [relTraceSum_def, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iterateFrobenius_def, ← pow_mul, ← pow_add, add_mul, one_mul]
    have hshift : (∑ j ∈ Finset.range (k / m), a ^ (2 ^ ((j + 1) * m))) + a ^ (2 ^ (0 * m)) =
        (∑ j ∈ Finset.range (k / m), a ^ (2 ^ (j * m))) + a ^ (2 ^ ((k / m) * m)) := by
      rw [← Finset.sum_range_succ' (fun j ↦ a ^ (2 ^ (j * m))) (k / m),
        Finset.sum_range_succ (fun j ↦ a ^ (2 ^ (j * m))) (k / m)]
    rw [zero_mul, pow_zero, pow_one, hqm, ha, ← hfrob, ← relTraceSum_def] at hshift
    exact add_right_cancel hshift

/-- Subfield landing of `relTraceSum`: if `m ∣ k` and `a ∈ binarySubfield d k`, then
`relTraceSum m k a ∈ binarySubfield d m`. -/
theorem relTraceSum_mem_binarySubfield_of_mem {d m k : ℕ} (hmk : m ∣ k) {a : GaloisField 2 d}
    (ha : a ∈ binarySubfield d k) :
    relTraceSum m k a ∈ binarySubfield d m :=
  mem_binarySubfield.mpr (relTraceSum_pow_two_pow_eq_of_pow_eq hmk (mem_binarySubfield.mp ha))

/-- For `0 < n` and `m ∣ n`, the relative trace `relTraceSum m n a` of any `a : GaloisField 2 n`
lands in `binarySubfield n m`. -/
theorem relTraceSum_mem_binarySubfield {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (a : GaloisField 2 n) :
    relTraceSum m n a ∈ binarySubfield n m :=
  relTraceSum_mem_binarySubfield_of_mem hmn (by rw [binarySubfield_self hn]; trivial)

/-- Any `1`-trace `relTraceSum 1 k a` of an element `a ∈ binarySubfield d k` lands in the prime
subfield `binarySubfield d 1`. -/
theorem relTraceSum_one_mem_binarySubfield_of_mem {d k : ℕ} {a : GaloisField 2 d}
    (ha : a ∈ binarySubfield d k) :
    relTraceSum 1 k a ∈ binarySubfield d 1 :=
  relTraceSum_mem_binarySubfield_of_mem (one_dvd k) ha

/-- For `0 < n`, the absolute trace `relTraceSum 1 n a` of any `a : GaloisField 2 n` lands in
`binarySubfield n 1`. -/
theorem relTraceSum_one_mem_binarySubfield {n : ℕ} (hn : 0 < n) (a : GaloisField 2 n) :
    relTraceSum 1 n a ∈ binarySubfield n 1 :=
  relTraceSum_mem_binarySubfield hn (one_dvd n) a

/-- Frobenius invariance of `relTraceSum` on a subfield: if `m ∣ k` and
`a ∈ binarySubfield d k`, then `relTraceSum m k (a ^ (2 ^ m)) = relTraceSum m k a`. -/
theorem relTraceSum_pow_two_pow_of_mem {d m k : ℕ} (hmk : m ∣ k) {a : GaloisField 2 d}
    (ha : a ∈ binarySubfield d k) :
    relTraceSum m k (a ^ (2 ^ m)) = relTraceSum m k a := by
  have hfrob : relTraceSum m k (a ^ (2 ^ m)) = (relTraceSum m k a) ^ (2 ^ m) := by
    simpa only [iterateFrobenius_def] using
      (map_relTraceSum (iterateFrobenius (GaloisField 2 d) 2 m) m k a).symm
  rw [hfrob, mem_binarySubfield.mp (relTraceSum_mem_binarySubfield_of_mem hmk ha)]

/-- For `0 < n` and `m ∣ n`, the relative trace satisfies
$\mathrm{Tr}_m^n(a^{2^m}) = \mathrm{Tr}_m^n(a)$ for all $a \in \mathbb{F}_{2^n}$. -/
theorem relTraceSum_pow_two_pow {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n) (a : GaloisField 2 n) :
    relTraceSum m n (a ^ (2 ^ m)) = relTraceSum m n a :=
  relTraceSum_pow_two_pow_of_mem hmn (by rw [binarySubfield_self hn]; trivial)

/-- Squaring invariance of the `1`-trace on `binarySubfield d k`: if `a ∈ binarySubfield d k`,
then `relTraceSum 1 k (a ^ 2) = relTraceSum 1 k a`. -/
theorem relTraceSum_one_sq_of_mem {d k : ℕ} {a : GaloisField 2 d}
    (ha : a ∈ binarySubfield d k) :
    relTraceSum 1 k (a ^ 2) = relTraceSum 1 k a := by
  simpa only [pow_one] using relTraceSum_pow_two_pow_of_mem (one_dvd k) ha

private lemma finrank_binarySubfield {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n) :
    Module.finrank ↥(binarySubfield n m) (GaloisField 2 n) = n / m := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
  have hcard := Module.natCard_eq_pow_finrank (K := ↥(binarySubfield n m)) (V := GaloisField 2 n)
  rw [GaloisField.card 2 n hn.ne', natCard_binarySubfield hn hmn, ← pow_mul] at hcard
  have hmul : n = m * Module.finrank ↥(binarySubfield n m) (GaloisField 2 n) :=
    Nat.pow_right_injective (by decide : 1 < 2) hcard
  calc
    Module.finrank ↥(binarySubfield n m) (GaloisField 2 n)
      = m * Module.finrank ↥(binarySubfield n m) (GaloisField 2 n) / m :=
        (Nat.mul_div_cancel_left _ hm).symm
    _ = n / m := by rw [← hmul]

/-- Bridge between the explicit polynomial trace `relTraceSum m n` and Mathlib's `Algebra.trace`
over `binarySubfield n m` whenever `0 < n` and `m ∣ n`. -/
theorem relTraceSum_eq_algebraMap_trace {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (a : GaloisField 2 n) :
    relTraceSum m n a =
      algebraMap ↥(binarySubfield n m) (GaloisField 2 n)
        (Algebra.trace ↥(binarySubfield n m) (GaloisField 2 n) a) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_binarySubfield hn hmn,
    natCard_binarySubfield hn hmn, relTraceSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, mul_comm]

/-- Uniform fiber cardinality of the relative trace: for `0 < n`, `m ∣ n`, and
`c ∈ binarySubfield n m`, there are `2 ^ (n - m)` elements `x : GaloisField 2 n` with
`relTraceSum m n x = c`. -/
theorem card_filter_relTraceSum_eq {m n : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    {c : GaloisField 2 n} (hc : c ∈ binarySubfield n m) :
    (Finset.univ.filter fun x : GaloisField 2 n ↦ relTraceSum m n x = c).card = 2 ^ (n - m) := by
  let c' : ↥(binarySubfield n m) := ⟨c, hc⟩
  have hiff : ∀ x : GaloisField 2 n,
      relTraceSum m n x = c ↔
        Algebra.trace ↥(binarySubfield n m) (GaloisField 2 n) x = c' := fun x ↦ by
    rw [relTraceSum_eq_algebraMap_trace hn hmn x]
    change algebraMap ↥(binarySubfield n m) (GaloisField 2 n)
        (Algebra.trace ↥(binarySubfield n m) (GaloisField 2 n) x) =
      algebraMap ↥(binarySubfield n m) (GaloisField 2 n) c' ↔ _
    exact (algebraMap ↥(binarySubfield n m) (GaloisField 2 n)).injective.eq_iff
  have heq : ↥(Finset.univ.filter fun x : GaloisField 2 n ↦ relTraceSum m n x = c) ≃
      {x : GaloisField 2 n // Algebra.trace ↥(binarySubfield n m) (GaloisField 2 n) x = c'} :=
    Equiv.subtypeEquivRight fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  rcases hmn with ⟨q, rfl⟩
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr heq,
    FiniteField.natCard_trace_fiber, natCard_binarySubfield hn ⟨q, rfl⟩,
    finrank_binarySubfield hn ⟨q, rfl⟩, Nat.mul_div_cancel_left q hm, ← pow_mul,
    Nat.mul_sub_left_distrib, mul_one]

/-- Subfield-restricted uniform fiber cardinality: for `0 < d`, `r ∣ m`, `m ∣ d`, and
`c ∈ binarySubfield d r`, there are `2 ^ (m - r)` elements `x ∈ binarySubfieldFinset d m` with
`relTraceSum r m x = c`. -/
theorem card_filter_binarySubfieldFinset_relTraceSum_eq {r m d : ℕ} (hd : 0 < d) (hrm : r ∣ m)
    (hmd : m ∣ d) {c : GaloisField 2 d} (hc : c ∈ binarySubfield d r) :
    ((binarySubfieldFinset d m).filter fun x ↦ relTraceSum r m x = c).card = 2 ^ (m - r) := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmd hd
  let e : ↥(binarySubfield d m) ≃+* GaloisField 2 m := binarySubfieldRingEquiv hd hmd
  let cSub : ↥(binarySubfield d m) := ⟨c, mem_binarySubfield_of_dvd hrm hc⟩
  have hc_img : e cSub ∈ binarySubfield m r := by
    rw [mem_binarySubfield, ← map_pow]
    congr 1
    ext
    exact mem_binarySubfield.mp hc
  rw [← card_filter_relTraceSum_eq hm hrm hc_img]
  refine Finset.card_bij
    (fun x hx ↦ e ⟨x, mem_binarySubfieldFinset.mp (Finset.mem_of_mem_filter x hx)⟩)
    (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y hy ↦ ?_)
  · rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← map_relTraceSum e r m]
    congr 1
    ext
    rw [coe_relTraceSum_binarySubfield]
    exact hx.2
  · exact congrArg Subtype.val (e.injective h)
  · rw [Finset.mem_filter] at hy
    refine ⟨(e.symm y : GaloisField 2 d), ?_, by simp⟩
    rw [Finset.mem_filter, mem_binarySubfieldFinset]
    refine ⟨(e.symm y).2, ?_⟩
    have htr : relTraceSum r m (e.symm y) = cSub := by
      apply e.injective
      rw [map_relTraceSum e r m, RingEquiv.apply_symm_apply, hy.2]
    simpa only [coe_relTraceSum_binarySubfield] using congrArg Subtype.val htr

private lemma sum_range_mul_eq_double_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) (u v : ℕ) :
    ∑ j ∈ Finset.range (u * v), g j =
      ∑ i ∈ Finset.range u, ∑ k ∈ Finset.range v, g (i + u * k) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_range_succ, add_comm (u * v) i]

/-- Transitivity of the polynomial relative trace in characteristic `2`: if `l ∣ m` and `m ∣ n`,
then $\mathrm{Tr}_l^n(a) = \mathrm{Tr}_l^m(\mathrm{Tr}_m^n(a))$. -/
theorem relTraceSum_trans {R : Type*} [CommSemiring R] [CharP R 2] {l m n : ℕ}
    (hlm : l ∣ m) (hmn : m ∣ n) (a : R) :
    relTraceSum l n a = relTraceSum l m (relTraceSum m n a) := by
  by_cases hl0 : l = 0
  · subst hl0
    simp [relTraceSum_zero_left]
  by_cases hm0 : m = 0
  · subst hm0
    rcases zero_dvd_iff.mp hmn with rfl
    simp [relTraceSum_zero_right]
  by_cases hn0 : n = 0
  · subst hn0
    rw [relTraceSum_zero_right, relTraceSum_zero_right, relTraceSum_zero]
  have hl : 0 < l := Nat.pos_of_ne_zero hl0
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  rcases hlm with ⟨u, rfl⟩
  rcases hmn with ⟨v, rfl⟩
  have hdiv1 : l * u * v / l = u * v := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ hl]
  have hdiv2 : l * u / l = u := Nat.mul_div_cancel_left u hl
  have hdiv3 : l * u * v / (l * u) = v := Nat.mul_div_cancel_left v hm
  rw [relTraceSum_def l (l * u * v), relTraceSum_def l (l * u), relTraceSum_def (l * u),
    hdiv1, hdiv2, hdiv3, sum_range_mul_eq_double_sum (fun j ↦ a ^ (2 ^ (j * l))) u v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  change iterateFrobenius R 2 (i * l) (∑ k ∈ Finset.range v, a ^ (2 ^ (k * (l * u)))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterateFrobenius_def, ← pow_mul, ← pow_add]
  have hexp : k * (l * u) + i * l = (i + u * k) * l := by ring
  rw [hexp]

/-! ### 4. Additive Sign Character, Prime Subfield Isomorphism, and Quadratic Criterion -/

/-- Canonical ring isomorphism between `ZMod 2` and the prime subfield `binarySubfield n 1` of
`GaloisField 2 n`, built from `ExpChar.frobeniusFixedSubringOneEquivZMod`. -/
noncomputable def gf2ZMod2Equiv (n : ℕ) : ZMod 2 ≃+* binarySubfield n 1 :=
  (ExpChar.frobeniusFixedSubringOneEquivZMod (GaloisField 2 n) 2).trans
    { toFun := fun x ↦ ⟨x.1, by
        rw [binarySubfield_def, ← Subfield.mem_toSubring, TauCeti.toSubring_frobeniusFixedSubfield]
        exact x.2⟩
      invFun := fun x ↦ ⟨x.1, by
        rw [← TauCeti.toSubring_frobeniusFixedSubfield, Subfield.mem_toSubring,
          ← binarySubfield_def]
        exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Coercing `gf2ZMod2Equiv n c` to `GaloisField 2 n` yields `ZMod.castHom dvd_rfl _ c`. -/
@[simp, grind =]
theorem coe_gf2ZMod2Equiv_apply (n : ℕ) (c : ZMod 2) :
    ((gf2ZMod2Equiv n c : binarySubfield n 1) : GaloisField 2 n) =
      ZMod.castHom dvd_rfl (GaloisField 2 n) c := by
  exact ExpChar.coe_frobeniusFixedSubringOneEquivZMod_apply (GaloisField 2 n) 2 c

/-- Indicator bit map sending `0 : GaloisField 2 n` to `0` and every nonzero element to `1`. -/
noncomputable def gf2Bit {n : ℕ} (x : GaloisField 2 n) : ℕ :=
  if x = 0 then 0 else 1

/-- Definitional `if`-formula for `gf2Bit`. -/
theorem gf2Bit_def {n : ℕ} (x : GaloisField 2 n) :
    gf2Bit x = if x = 0 then 0 else 1 := by
  rfl

@[simp, grind =]
theorem gf2Bit_zero {n : ℕ} : gf2Bit (0 : GaloisField 2 n) = 0 := by
  simp [gf2Bit_def]

/-- For nonzero `x : GaloisField 2 n`, `gf2Bit x = 1`. -/
theorem gf2Bit_of_ne_zero {n : ℕ} {x : GaloisField 2 n} (hx : x ≠ 0) : gf2Bit x = 1 := by
  simp [gf2Bit_def, hx]

@[simp, grind =]
theorem gf2Bit_one {n : ℕ} : gf2Bit (1 : GaloisField 2 n) = 1 :=
  gf2Bit_of_ne_zero one_ne_zero

/-- On the prime subfield `binarySubfield n 1`, `gf2Bit x` coincides with `ZMod.val` along
`(gf2ZMod2Equiv n).symm`. -/
theorem gf2Bit_eq_zmod_val {n : ℕ} {x : GaloisField 2 n} (hx : x ∈ binarySubfield n 1) :
    gf2Bit x = ((gf2ZMod2Equiv n).symm ⟨x, hx⟩).val := by
  rcases mem_binarySubfield_one_iff.mp hx with rfl | rfl
  · change gf2Bit (0 : GaloisField 2 n) = ((gf2ZMod2Equiv n).symm 0).val
    rw [gf2Bit_zero, map_zero, ZMod.val_zero]
  · change gf2Bit (1 : GaloisField 2 n) = ((gf2ZMod2Equiv n).symm 1).val
    rw [gf2Bit_one, map_one, ZMod.val_one]

/-- Real sign map `x ↦ (-1) ^ (if x = 0 then 0 else 1)` on `GaloisField 2 n`, realizing the
additive character $x \mapsto (-1)^x$ on $\mathbb{F}_2 = \{0, 1\}$. -/
noncomputable def gf2Sign {n : ℕ} (x : GaloisField 2 n) : ℝ :=
  (-1 : ℝ) ^ (if x = 0 then 0 else 1)

/-- Definitional formula for `gf2Sign`. -/
theorem gf2Sign_def {n : ℕ} (x : GaloisField 2 n) :
    gf2Sign x = (-1 : ℝ) ^ (if x = 0 then 0 else 1) := by
  rfl

/-- Representation of `gf2Sign` as `(-1 : ℝ) ^ gf2Bit x`. -/
theorem gf2Sign_eq_neg_one_pow_gf2Bit {n : ℕ} (x : GaloisField 2 n) :
    gf2Sign x = (-1 : ℝ) ^ gf2Bit x := by
  rfl

@[simp, grind =]
theorem gf2Sign_zero {n : ℕ} : gf2Sign (0 : GaloisField 2 n) = 1 := by
  simp [gf2Sign_def]

/-- For nonzero `x : GaloisField 2 n`, `gf2Sign x = -1`. -/
theorem gf2Sign_of_ne_zero {n : ℕ} {x : GaloisField 2 n} (hx : x ≠ 0) : gf2Sign x = -1 := by
  simp [gf2Sign_def, hx]

@[simp, grind =]
theorem gf2Sign_one {n : ℕ} : gf2Sign (1 : GaloisField 2 n) = -1 :=
  gf2Sign_of_ne_zero one_ne_zero

@[simp]
theorem abs_gf2Sign {n : ℕ} (x : GaloisField 2 n) : |gf2Sign x| = 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [gf2Sign_of_ne_zero hx]

@[simp]
theorem gf2Sign_mul_self {n : ℕ} (x : GaloisField 2 n) : gf2Sign x * gf2Sign x = 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [gf2Sign_of_ne_zero hx]

@[simp]
theorem gf2Sign_sq {n : ℕ} (x : GaloisField 2 n) : gf2Sign x ^ 2 = 1 := by
  rw [sq, gf2Sign_mul_self]

/-- `gf2Sign x` is never zero. -/
theorem gf2Sign_ne_zero {n : ℕ} (x : GaloisField 2 n) : gf2Sign x ≠ 0 := by
  by_cases hx : x = 0
  · subst hx; norm_num
  · rw [gf2Sign_of_ne_zero hx]; norm_num

/-- Indicator identity `1 + gf2Sign x = if x = 0 then 2 else 0`. -/
theorem one_add_gf2Sign {n : ℕ} (x : GaloisField 2 n) :
    1 + gf2Sign x = if x = 0 then 2 else 0 := by
  by_cases hx : x = 0
  · subst hx; norm_num
  · simp only [hx, ↓reduceIte, gf2Sign_of_ne_zero hx]; ring

/-- On the prime subfield `binarySubfield n 1`, `gf2Sign x` equals
`(-1 : ℝ) ^ ((gf2ZMod2Equiv n).symm ⟨x, hx⟩).val`. -/
theorem gf2Sign_eq_neg_one_pow_zmod_val {n : ℕ} {x : GaloisField 2 n}
    (hx : x ∈ binarySubfield n 1) :
    gf2Sign x = (-1 : ℝ) ^ ((gf2ZMod2Equiv n).symm ⟨x, hx⟩).val := by
  rw [gf2Sign_eq_neg_one_pow_gf2Bit, gf2Bit_eq_zmod_val hx]

/-- Additive character homomorphism law of `gf2Sign` on `binarySubfield n 1`: for
`x, y ∈ binarySubfield n 1`, `gf2Sign (x + y) = gf2Sign x * gf2Sign y`. -/
theorem gf2Sign_add_of_mem {n : ℕ} {x y : GaloisField 2 n}
    (hx : x ∈ binarySubfield n 1) (hy : y ∈ binarySubfield n 1) :
    gf2Sign (x + y) = gf2Sign x * gf2Sign y := by
  rcases mem_binarySubfield_one_iff.mp hx with rfl | rfl <;>
    rcases mem_binarySubfield_one_iff.mp hy with rfl | rfl
  · simp
  · simp
  · simp
  · rw [CharTwo.add_self_eq_zero, gf2Sign_zero, gf2Sign_one]
    norm_num

/-- Balanced vanishing of the additive trace character on `GaloisField 2 n` (`0 < n`):
$\sum_{x \in \mathbb{F}_{2^n}} (-1)^{\mathrm{Tr}_1^n(x)} = 0$. -/
theorem sum_gf2Sign_relTraceSum_one {n : ℕ} (hn : 0 < n) :
    ∑ x : GaloisField 2 n, gf2Sign (relTraceSum 1 n x) = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ relTraceSum 1 n x = 0)]
  have hsum0 : ∑ x ∈ Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 0),
      gf2Sign (relTraceSum 1 n x) = (2 ^ (n - 1) : ℝ) := by
    calc
      ∑ x ∈ Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 0),
          gf2Sign (relTraceSum 1 n x)
        = ∑ _x ∈ Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 0), (1 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, gf2Sign_zero]
      _ = ((Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 0)).card : ℝ) := by
          simp
      _ = (2 ^ (n - 1) : ℝ) := by
          rw [card_filter_relTraceSum_eq hn (one_dvd n) (Subfield.zero_mem _)]
          norm_cast
  have hfilt1 : Finset.univ.filter (fun x : GaloisField 2 n ↦ ¬relTraceSum 1 n x = 0) =
      Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases mem_binarySubfield_one_iff.mp (relTraceSum_one_mem_binarySubfield hn x) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum1 : ∑ x ∈ Finset.univ.filter (fun x : GaloisField 2 n ↦ ¬relTraceSum 1 n x = 0),
      gf2Sign (relTraceSum 1 n x) = -(2 ^ (n - 1) : ℝ) := by
    rw [hfilt1]
    calc
      ∑ x ∈ Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 1),
          gf2Sign (relTraceSum 1 n x)
        = ∑ _x ∈ Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 1), (-1 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, gf2Sign_one]
      _ = -((Finset.univ.filter (fun x : GaloisField 2 n ↦ relTraceSum 1 n x = 1)).card : ℝ) := by
          simp
      _ = -(2 ^ (n - 1) : ℝ) := by
          rw [card_filter_relTraceSum_eq hn (one_dvd n) (Subfield.one_mem _)]
          norm_cast
  rw [hsum0, hsum1, add_neg_cancel]

/-- `[NeZero n]` spelling of `sum_gf2Sign_relTraceSum_one`. -/
theorem sum_gf2Sign_relTraceSum_one_of_neZero (n : ℕ) [NeZero n] :
    ∑ x : GaloisField 2 n, gf2Sign (relTraceSum 1 n x) = 0 :=
  sum_gf2Sign_relTraceSum_one (NeZero.pos n)

/-- Orthogonality of linear additive trace characters over `GaloisField 2 n` (`0 < n`):
$\sum_{x \in \mathbb{F}_{2^n}} (-1)^{\mathrm{Tr}_1^n(c x)}$ equals $2^n$ if $c = 0$ and $0$
otherwise. -/
theorem sum_gf2Sign_relTraceSum_one_mul {n : ℕ} (hn : 0 < n) (c : GaloisField 2 n) :
    ∑ x : GaloisField 2 n, gf2Sign (relTraceSum 1 n (c * x)) =
      if c = 0 then (2 ^ n : ℝ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [fintypeCard_two hn.ne']
  · simp only [hc, ↓reduceIte, ← sum_gf2Sign_relTraceSum_one hn]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ ↦ rfl

/-- Subfield character orthogonality on `binarySubfieldFinset d k`: for `0 < d`, `k ∣ d`, and
`c ∈ binarySubfield d k`, $\sum_{x \in \mathbb{F}_{2^k}} (-1)^{\mathrm{Tr}_1^k(c x)}$ equals $2^k$
if $c = 0$ and $0$ otherwise. -/
theorem sum_binarySubfieldFinset_gf2Sign_relTraceSum_one_mul {k d : ℕ} (hd : 0 < d) (hkd : k ∣ d)
    {c : GaloisField 2 d} (hc : c ∈ binarySubfield d k) :
    ∑ x ∈ binarySubfieldFinset d k, gf2Sign (relTraceSum 1 k (c * x)) =
      if c = 0 then (2 ^ k : ℝ) else 0 := by
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hkd hd
  let e : ↥(binarySubfield d k) ≃+* GaloisField 2 k := binarySubfieldRingEquiv hd hkd
  let cSub : ↥(binarySubfield d k) := ⟨c, hc⟩
  have hc_iff : e cSub = 0 ↔ c = 0 := by
    rw [map_eq_zero_iff e e.injective]
    exact Subtype.ext_iff
  have hbij : ∑ x ∈ binarySubfieldFinset d k, gf2Sign (relTraceSum 1 k (c * x)) =
      ∑ y ∈ (Finset.univ : Finset (GaloisField 2 k)), gf2Sign (relTraceSum 1 k (e cSub * y)) := by
    refine Finset.sum_bij (fun x hx ↦ e ⟨x, mem_binarySubfieldFinset.mp hx⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective h))
      (fun y _ ↦ ⟨(e.symm y : GaloisField 2 d), mem_binarySubfieldFinset.mpr (e.symm y).2, by simp⟩)
      (fun x hx ↦ ?_)
    let xSub : ↥(binarySubfield d k) := ⟨x, mem_binarySubfieldFinset.mp hx⟩
    have hcoe : relTraceSum 1 k (c * x) =
        ((relTraceSum 1 k (cSub * xSub) : ↥(binarySubfield d k)) : GaloisField 2 d) :=
      (map_relTraceSum (binarySubfield d k).subtype 1 k (cSub * xSub)).symm
    have hzero : ((relTraceSum 1 k (cSub * xSub) : ↥(binarySubfield d k)) : GaloisField 2 d) = 0 ↔
        relTraceSum 1 k (e cSub * e xSub) = 0 := by
      rw [ZeroMemClass.coe_eq_zero, ← map_eq_zero_iff e e.injective, map_relTraceSum e 1 k,
        map_mul]
    simp only [hcoe, gf2Sign_def, hzero]
    rfl
  rw [hbij, sum_gf2Sign_relTraceSum_one_mul hk (e cSub)]
  simp only [hc_iff]

/-- Punctured subfield character sum over `(binarySubfieldFinset d k).erase 0`: equals
`(2 ^ k : ℝ) - 1` when `c = 0` and `-1` when `c ≠ 0`. -/
theorem sum_binarySubfieldFinset_erase_zero_gf2Sign_relTraceSum_one_mul {k d : ℕ} (hd : 0 < d)
    (hkd : k ∣ d) {c : GaloisField 2 d} (hc : c ∈ binarySubfield d k) :
    ∑ x ∈ (binarySubfieldFinset d k).erase 0, gf2Sign (relTraceSum 1 k (c * x)) =
      if c = 0 then (2 ^ k : ℝ) - 1 else -1 := by
  have hfull := sum_binarySubfieldFinset_gf2Sign_relTraceSum_one_mul hd hkd hc
  rw [← Finset.add_sum_erase _ _ (zero_mem_binarySubfieldFinset d k), mul_zero, relTraceSum_zero,
    gf2Sign_zero] at hfull
  by_cases hc0 : c = 0 <;> simp only [hc0, ↓reduceIte] at hfull ⊢ <;> linarith

/-- Trace criterion for solvability of quadratic equations over `GaloisField 2 n` (`0 < n`): for
`a, b : GaloisField 2 n` with `a ≠ 0`, the equation `x ^ 2 + a * x + b = 0` has a solution in
`GaloisField 2 n` if and only if `relTraceSum 1 n (b / a ^ 2) = 0`. -/
theorem exists_sq_add_mul_add_eq_zero_iff {n : ℕ} (hn : 0 < n) {a b : GaloisField 2 n}
    (ha : a ≠ 0) :
    (∃ x : GaloisField 2 n, x ^ 2 + a * x + b = 0) ↔ relTraceSum 1 n (b / a ^ 2) = 0 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have htr_eq : relTraceSum 1 n (b / a ^ 2) =
      ExpChar.frobeniusTrace (GaloisField 2 n) 2 n (b / a ^ 2) := by
    rw [relTraceSum_def, Nat.div_one, ExpChar.frobeniusTrace_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_one]
  rw [htr_eq, ← ExpChar.mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero 2
    (fintypeCard_two hn.ne') (b / a ^ 2)]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x / a, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨a * y, ?_⟩⟩
  · rw [ExpChar.artinSchreierHom_apply, charTwo_sub_eq_add]
    have hx' : x ^ 2 + a * x = b := charTwo_add_eq_zero_iff.mp hx
    rw [← hx', div_pow, div_add_div _ _ ha2 ha]
    field_simp
  · rw [ExpChar.artinSchreierHom_apply, charTwo_sub_eq_add] at hy
    have hb : a ^ 2 * (y ^ 2 + y) = b := by
      rw [hy, mul_div_cancel₀ _ ha2]
    have hmul : (a * y) ^ 2 + a * (a * y) = a ^ 2 * (y ^ 2 + y) := by ring
    rw [hmul, hb, CharTwo.add_self_eq_zero]

/-- Subfield quadratic solvability criterion inside `binarySubfield d m`: for `0 < d`, `m ∣ d`, and
`a, b ∈ binarySubfield d m` with `a ≠ 0`, `∃ x ∈ binarySubfield d m, x ^ 2 + a * x + b = 0` holds
if and only if `relTraceSum 1 m (b / a ^ 2) = 0`. -/
theorem exists_mem_binarySubfield_sq_add_mul_add_eq_zero_iff {m d : ℕ} (hd : 0 < d) (hmd : m ∣ d)
    {a b : GaloisField 2 d} (ha_mem : a ∈ binarySubfield d m) (hb_mem : b ∈ binarySubfield d m)
    (ha : a ≠ 0) :
    (∃ x ∈ binarySubfield d m, x ^ 2 + a * x + b = 0) ↔ relTraceSum 1 m (b / a ^ 2) = 0 := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmd hd
  let e : ↥(binarySubfield d m) ≃+* GaloisField 2 m := binarySubfieldRingEquiv hd hmd
  let aSub : ↥(binarySubfield d m) := ⟨a, ha_mem⟩
  let bSub : ↥(binarySubfield d m) := ⟨b, hb_mem⟩
  have haSub : e aSub ≠ 0 := by
    intro h0
    apply ha
    have h1 : aSub = 0 := e.injective (h0.trans (map_zero e).symm)
    exact congrArg Subtype.val h1
  have htr : relTraceSum 1 m (b / a ^ 2) = 0 ↔ relTraceSum 1 m (e bSub / (e aSub) ^ 2) = 0 := by
    have hcoe : ((bSub / aSub ^ 2 : ↥(binarySubfield d m)) : GaloisField 2 d) = b / a ^ 2 := rfl
    rw [← hcoe, ← coe_relTraceSum_binarySubfield, ZeroMemClass.coe_eq_zero,
      ← e.injective.eq_iff, map_zero, map_relTraceSum e 1 m, map_div₀, map_pow]
  rw [htr, ← exists_sq_add_mul_add_eq_zero_iff hm haSub]
  refine ⟨fun ⟨x, hx_mem, hx⟩ ↦ ⟨e ⟨x, hx_mem⟩, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨(e.symm y : GaloisField 2 d),
    (e.symm y).2, ?_⟩⟩
  · have hxSub : (⟨x, hx_mem⟩ : ↥(binarySubfield d m)) ^ 2 + aSub * ⟨x, hx_mem⟩ + bSub = 0 :=
      Subtype.ext hx
    simpa only [map_add, map_mul, map_pow, map_zero] using congrArg e hxSub
  · have hySub : (e.symm y) ^ 2 + aSub * e.symm y + bSub = 0 := by
      apply e.injective
      simpa only [map_add, map_mul, map_pow, map_zero, RingEquiv.apply_symm_apply] using hy
    exact congrArg Subtype.val hySub

/-- Square root inside `binarySubfield d m`: for `0 < m` and `a ∈ binarySubfield d m`,
`(a ^ (2 ^ (m - 1))) ^ 2 = a`. -/
theorem sq_pow_two_pow_sub_one_of_mem {d m : ℕ} (hm : 0 < m) {a : GaloisField 2 d}
    (ha : a ∈ binarySubfield d m) :
    (a ^ (2 ^ (m - 1))) ^ 2 = a := by
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm, mem_binarySubfield.mp ha]

/-! ### 5. Quadratic Conjugation and Unit-Circle Polar Decomposition -/

/-- Quadratic conjugation $\overline{a} := a^{2^m}$ on `GaloisField 2 (2 * m)`. -/
noncomputable def gf2Conj (m : ℕ) (a : GaloisField 2 (2 * m)) : GaloisField 2 (2 * m) :=
  iterateFrobenius (GaloisField 2 (2 * m)) 2 m a

/-- Explicit characterization of `gf2Conj` via `iterateFrobenius`. -/
theorem gf2Conj_def (m : ℕ) (a : GaloisField 2 (2 * m)) :
    gf2Conj m a = iterateFrobenius (GaloisField 2 (2 * m)) 2 m a := by
  rfl

/-- Pointwise evaluation of `gf2Conj` as `a ^ (2 ^ m)`. -/
@[simp, grind =]
theorem gf2Conj_apply (m : ℕ) (a : GaloisField 2 (2 * m)) : gf2Conj m a = a ^ (2 ^ m) := by
  rfl

/-- Additivity of `gf2Conj`. -/
theorem gf2Conj_add (m : ℕ) (a b : GaloisField 2 (2 * m)) :
    gf2Conj m (a + b) = gf2Conj m a + gf2Conj m b :=
  map_add (iterateFrobenius (GaloisField 2 (2 * m)) 2 m) a b

/-- Multiplicativity of `gf2Conj`. -/
theorem gf2Conj_mul (m : ℕ) (a b : GaloisField 2 (2 * m)) :
    gf2Conj m (a * b) = gf2Conj m a * gf2Conj m b :=
  map_mul (iterateFrobenius (GaloisField 2 (2 * m)) 2 m) a b

/-- `gf2Conj m` fixes `0`. -/
theorem gf2Conj_zero (m : ℕ) : gf2Conj m 0 = 0 :=
  map_zero (iterateFrobenius (GaloisField 2 (2 * m)) 2 m)

/-- `gf2Conj m` fixes `1`. -/
theorem gf2Conj_one (m : ℕ) : gf2Conj m 1 = 1 :=
  map_one (iterateFrobenius (GaloisField 2 (2 * m)) 2 m)

/-- `gf2Conj m` commutes with field inversion. -/
theorem gf2Conj_inv (m : ℕ) (a : GaloisField 2 (2 * m)) : gf2Conj m a⁻¹ = (gf2Conj m a)⁻¹ := by
  rw [gf2Conj_apply, gf2Conj_apply, inv_pow]

/-- For `0 < m`, quadratic conjugation `gf2Conj m` is an involution:
$\overline{\overline{a}} = a$. -/
theorem gf2Conj_gf2Conj {m : ℕ} (hm : 0 < m) (a : GaloisField 2 (2 * m)) :
    gf2Conj m (gf2Conj m a) = a := by
  have h2m : 2 * m ≠ 0 := by omega
  rw [gf2Conj_apply, gf2Conj_apply, ← pow_mul, ← pow_add, ← two_mul, ← fintypeCard_two h2m]
  exact FiniteField.pow_card a

/-- An element of `GaloisField 2 (2 * m)` is fixed by `gf2Conj m` if and only if it belongs to the
half-degree subfield `binarySubfield (2 * m) m`. -/
theorem gf2Conj_eq_self_iff_mem_binarySubfield (m : ℕ) (a : GaloisField 2 (2 * m)) :
    gf2Conj m a = a ↔ a ∈ binarySubfield (2 * m) m := by
  rw [gf2Conj_apply, mem_binarySubfield]

/-- Elements of `binarySubfield (2 * m) m` are fixed by `gf2Conj m`. -/
theorem gf2Conj_eq_self_of_mem_binarySubfield {m : ℕ} {a : GaloisField 2 (2 * m)}
    (ha : a ∈ binarySubfield (2 * m) m) :
    gf2Conj m a = a :=
  (gf2Conj_eq_self_iff_mem_binarySubfield m a).mpr ha

/-- Relative norm identity $a \overline{a} = a^{2^m + 1}$ in `GaloisField 2 (2 * m)`. -/
theorem mul_gf2Conj_eq_pow (m : ℕ) (a : GaloisField 2 (2 * m)) :
    a * gf2Conj m a = a ^ (2 ^ m + 1) := by
  rw [gf2Conj_apply, pow_succ']

/-- For every `a : GaloisField 2 (2 * m)`, the relative norm $a^{2^m + 1} = a \overline{a}$ lies in
`binarySubfield (2 * m) m`. -/
theorem mul_gf2Conj_mem_binarySubfield (m : ℕ) (a : GaloisField 2 (2 * m)) :
    a ^ (2 ^ m + 1) ∈ binarySubfield (2 * m) m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [← mul_gf2Conj_eq_pow, ← gf2Conj_eq_self_iff_mem_binarySubfield, gf2Conj_mul,
      gf2Conj_gf2Conj (Nat.succ_pos m), mul_comm (gf2Conj (m + 1) a) a]

/-- For every `a : GaloisField 2 (2 * m)`, the relative trace $a + \overline{a}$ lies in
`binarySubfield (2 * m) m`. -/
theorem add_gf2Conj_mem_binarySubfield (m : ℕ) (a : GaloisField 2 (2 * m)) :
    a + gf2Conj m a ∈ binarySubfield (2 * m) m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [← gf2Conj_eq_self_iff_mem_binarySubfield, gf2Conj_add,
      gf2Conj_gf2Conj (Nat.succ_pos m), add_comm (gf2Conj (m + 1) a) a]

/-- For `0 < m`, `relTraceSum m (2 * m) x` equals `x + gf2Conj m x`. -/
theorem relTraceSum_two_mul {m : ℕ} (hm : 0 < m) (x : GaloisField 2 (2 * m)) :
    relTraceSum m (2 * m) x = x + gf2Conj m x := by
  have hdiv : 2 * m / m = 2 := by rw [mul_comm 2 m, Nat.mul_div_cancel_left 2 hm]
  rw [relTraceSum_def, hdiv, Finset.sum_range_succ, Finset.sum_range_one, zero_mul, pow_zero,
    pow_one, one_mul, gf2Conj_apply]

/-- Decomposition of the absolute trace on `GaloisField 2 (2 * m)` (`0 < m`):
$\mathrm{Tr}_1^{2m}(x) = \mathrm{Tr}_1^m(x + \overline{x})$. -/
theorem relTraceSum_one_two_mul {m : ℕ} (hm : 0 < m) (x : GaloisField 2 (2 * m)) :
    relTraceSum 1 (2 * m) x = relTraceSum 1 m (x + gf2Conj m x) := by
  rw [relTraceSum_trans (one_dvd m) (dvd_mul_left m 2) x, relTraceSum_two_mul hm]

/-- The unit circle $U = \{u \in \mathbb{F}_{2^{2m}} : u^{2^m + 1} = 1\}$ of
`GaloisField 2 (2 * m)`. -/
noncomputable def gf2UnitCircle (m : ℕ) : Finset (GaloisField 2 (2 * m)) :=
  Finset.univ.filter fun u ↦ u ^ (2 ^ m + 1) = 1

/-- Explicit filter definition of `gf2UnitCircle`. -/
theorem gf2UnitCircle_def (m : ℕ) :
    gf2UnitCircle m = Finset.univ.filter fun u ↦ u ^ (2 ^ m + 1) = 1 := by
  rfl

/-- Membership in `gf2UnitCircle m` holds if and only if `u ^ (2 ^ m + 1) = 1`. -/
@[simp, grind =]
theorem mem_gf2UnitCircle {m : ℕ} {u : GaloisField 2 (2 * m)} :
    u ∈ gf2UnitCircle m ↔ u ^ (2 ^ m + 1) = 1 := by
  simp only [gf2UnitCircle_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `gf2UnitCircle m` holds if and only if `u * gf2Conj m u = 1`. -/
theorem mem_gf2UnitCircle_iff_mul_gf2Conj {m : ℕ} {u : GaloisField 2 (2 * m)} :
    u ∈ gf2UnitCircle m ↔ u * gf2Conj m u = 1 := by
  rw [mem_gf2UnitCircle, mul_gf2Conj_eq_pow]

/-- Every element of `gf2UnitCircle m` is nonzero. -/
theorem ne_zero_of_mem_gf2UnitCircle {m : ℕ} {u : GaloisField 2 (2 * m)}
    (hu : u ∈ gf2UnitCircle m) : u ≠ 0 := by
  rintro rfl
  rw [mem_gf2UnitCircle, zero_pow (by positivity)] at hu
  exact zero_ne_one hu

/-- `1` belongs to `gf2UnitCircle m`. -/
theorem one_mem_gf2UnitCircle (m : ℕ) : (1 : GaloisField 2 (2 * m)) ∈ gf2UnitCircle m := by
  rw [mem_gf2UnitCircle, one_pow]

/-- `gf2UnitCircle m` is closed under `gf2Conj m`. -/
theorem gf2Conj_mem_gf2UnitCircle {m : ℕ} {u : GaloisField 2 (2 * m)}
    (hu : u ∈ gf2UnitCircle m) : gf2Conj m u ∈ gf2UnitCircle m := by
  rw [mem_gf2UnitCircle] at hu ⊢
  rw [gf2Conj_apply, ← pow_mul, mul_comm (2 ^ m) (2 ^ m + 1), pow_mul, hu, one_pow]

/-- On `gf2UnitCircle m`, conjugation coincides with inversion: $\overline{u} = u^{-1}$. -/
theorem gf2Conj_eq_inv_of_mem_gf2UnitCircle {m : ℕ} {u : GaloisField 2 (2 * m)}
    (hu : u ∈ gf2UnitCircle m) : gf2Conj m u = u⁻¹ :=
  eq_inv_of_mul_eq_one_right (mem_gf2UnitCircle_iff_mul_gf2Conj.mp hu)

/-- `gf2UnitCircle m` is closed under multiplication. -/
theorem mul_mem_gf2UnitCircle {m : ℕ} {u₁ u₂ : GaloisField 2 (2 * m)}
    (hu₁ : u₁ ∈ gf2UnitCircle m) (hu₂ : u₂ ∈ gf2UnitCircle m) :
    u₁ * u₂ ∈ gf2UnitCircle m := by
  rw [mem_gf2UnitCircle] at hu₁ hu₂ ⊢
  rw [mul_pow, hu₁, hu₂, mul_one]

/-- `gf2UnitCircle m` is closed under inversion. -/
theorem inv_mem_gf2UnitCircle {m : ℕ} {u : GaloisField 2 (2 * m)}
    (hu : u ∈ gf2UnitCircle m) : u⁻¹ ∈ gf2UnitCircle m := by
  rw [mem_gf2UnitCircle] at hu ⊢
  rw [inv_pow, hu, inv_one]

/-- The intersection of `gf2UnitCircle m` with `binarySubfield (2 * m) m` is `{1}`: any `u ∈ U`
belonging to `binarySubfield (2 * m) m` equals `1`. -/
theorem eq_one_of_mem_gf2UnitCircle_of_mem_binarySubfield {m : ℕ} {u : GaloisField 2 (2 * m)}
    (hu : u ∈ gf2UnitCircle m) (hsub : u ∈ binarySubfield (2 * m) m) :
    u = 1 := by
  have h1 := mem_gf2UnitCircle_iff_mul_gf2Conj.mp hu
  rw [gf2Conj_eq_self_of_mem_binarySubfield hsub, ← sq, ← one_pow 2] at h1
  exact charTwo_sq_inj h1

private lemma polar_rad_spec {m : ℕ} (hm : 0 < m) {a : GaloisField 2 (2 * m)} (ha : a ≠ 0) :
    let v := (a ^ (2 ^ m + 1)) ^ (2 ^ (m - 1))
    v ∈ binarySubfield (2 * m) m ∧ v ≠ 0 ∧ (a * v⁻¹) ∈ gf2UnitCircle m ∧ (a * v⁻¹) * v = a := by
  intro v
  have hw : a ^ (2 ^ m + 1) ∈ binarySubfield (2 * m) m := mul_gf2Conj_mem_binarySubfield m a
  have hv_mem : v ∈ binarySubfield (2 * m) m := Subfield.pow_mem _ hw _
  have hv_ne : v ≠ 0 := pow_ne_zero _ (pow_ne_zero _ ha)
  have hmul : (a * v⁻¹) * v = a := inv_mul_cancel_right₀ hv_ne a
  have hv_sq : v ^ 2 = a ^ (2 ^ m + 1) := by
    change ((a ^ (2 ^ m + 1)) ^ (2 ^ (m - 1))) ^ 2 = a ^ (2 ^ m + 1)
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm, mem_binarySubfield.mp hw]
  have hv_norm : v ^ (2 ^ m + 1) = a ^ (2 ^ m + 1) := by
    rw [pow_succ, mem_binarySubfield.mp hv_mem, ← sq, hv_sq]
  have hu_mem : a * v⁻¹ ∈ gf2UnitCircle m := by
    rw [mem_gf2UnitCircle, mul_pow, inv_pow, hv_norm, mul_inv_cancel₀ (pow_ne_zero _ ha)]
  exact ⟨hv_mem, hv_ne, hu_mem, hmul⟩

private lemma polar_pair_unique {m : ℕ} {u₁ v₁ u₂ v₂ : GaloisField 2 (2 * m)}
    (hu₁ : u₁ ∈ gf2UnitCircle m) (hv₁ : v₁ ∈ binarySubfield (2 * m) m) (hv₁_ne : v₁ ≠ 0)
    (hu₂ : u₂ ∈ gf2UnitCircle m) (hv₂ : v₂ ∈ binarySubfield (2 * m) m)
    (heq : u₁ * v₁ = u₂ * v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hnorm : (u₁ * v₁) ^ (2 ^ m + 1) = (u₂ * v₂) ^ (2 ^ m + 1) := congrArg (· ^ (2 ^ m + 1)) heq
  rw [mul_pow, mul_pow, mem_gf2UnitCircle.mp hu₁, mem_gf2UnitCircle.mp hu₂, one_mul, one_mul,
    pow_succ, pow_succ, mem_binarySubfield.mp hv₁, mem_binarySubfield.mp hv₂, ← sq, ← sq] at hnorm
  have hv_eq : v₁ = v₂ := charTwo_sq_inj hnorm
  subst hv_eq
  exact ⟨mul_right_cancel₀ hv₁_ne heq, rfl⟩

/-- Unique polar decomposition in `GaloisField 2 (2 * m)` (`0 < m`): every nonzero
`a : GaloisField 2 (2 * m)` admits a unique factorization `a = u * v` with `u ∈ gf2UnitCircle m`
and `v ∈ binarySubfield (2 * m) m`, `v ≠ 0`. -/
theorem existsUnique_unitCircle_mul_subfield {m : ℕ} (hm : 0 < m)
    {a : GaloisField 2 (2 * m)} (ha : a ≠ 0) :
    ∃! p : GaloisField 2 (2 * m) × GaloisField 2 (2 * m),
      p.1 ∈ gf2UnitCircle m ∧ p.2 ∈ binarySubfield (2 * m) m ∧ p.2 ≠ 0 ∧ p.1 * p.2 = a := by
  obtain ⟨hv_mem, hv_ne, hu_mem, hmul⟩ := polar_rad_spec hm ha
  refine ⟨(a * ((a ^ (2 ^ m + 1)) ^ (2 ^ (m - 1)))⁻¹, (a ^ (2 ^ m + 1)) ^ (2 ^ (m - 1))),
    ⟨hu_mem, hv_mem, hv_ne, hmul⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', _, hmul'⟩
  obtain ⟨rfl, rfl⟩ := polar_pair_unique hu' hv'
    (fun hv0 ↦ ha (by rw [← hmul', hv0, mul_zero])) hu_mem hv_mem (hmul'.trans hmul.symm)
  rfl

/-- Explicit polar-decomposition bijection between
`↥(gf2UnitCircle m) × ↥((binarySubfieldFinset (2 * m) m).erase 0)` and
`{a : GaloisField 2 (2 * m) // a ≠ 0}` for `0 < m`. -/
noncomputable def polarEquiv {m : ℕ} (hm : 0 < m) :
    ↥(gf2UnitCircle m) × ↥((binarySubfieldFinset (2 * m) m).erase 0) ≃
      {a : GaloisField 2 (2 * m) // a ≠ 0} where
  toFun p := ⟨(p.1 : GaloisField 2 (2 * m)) * (p.2 : GaloisField 2 (2 * m)),
    mul_ne_zero (ne_zero_of_mem_gf2UnitCircle p.1.2) (Finset.ne_of_mem_erase p.2.2)⟩
  invFun a :=
    have h := polar_rad_spec hm a.2
    (⟨(a : GaloisField 2 (2 * m)) * (((a : GaloisField 2 (2 * m)) ^ (2 ^ m + 1)) ^ (2 ^ (m - 1)))⁻¹,
      h.2.2.1⟩,
     ⟨((a : GaloisField 2 (2 * m)) ^ (2 ^ m + 1)) ^ (2 ^ (m - 1)),
      Finset.mem_erase.mpr ⟨h.2.1, mem_binarySubfieldFinset.mpr h.1⟩⟩)
  left_inv p := by
    have ha : (p.1 : GaloisField 2 (2 * m)) * (p.2 : GaloisField 2 (2 * m)) ≠ 0 :=
      mul_ne_zero (ne_zero_of_mem_gf2UnitCircle p.1.2) (Finset.ne_of_mem_erase p.2.2)
    have h := polar_rad_spec hm ha
    obtain ⟨hu_eq, hv_eq⟩ := polar_pair_unique h.2.2.1 h.1 h.2.1 p.1.2
      (mem_binarySubfieldFinset.mp (Finset.mem_of_mem_erase p.2.2)) h.2.2.2
    exact Prod.ext (Subtype.ext hu_eq) (Subtype.ext hv_eq)
  right_inv a := Subtype.ext (polar_rad_spec hm a.2).2.2.2

/-- Forward evaluation of `polarEquiv` multiplies `u ∈ U` by `v ∈ 𝔽_{2^m}^\times`. -/
@[simp, grind =]
theorem coe_polarEquiv_apply {m : ℕ} (hm : 0 < m)
    (p : ↥(gf2UnitCircle m) × ↥((binarySubfieldFinset (2 * m) m).erase 0)) :
    (polarEquiv hm p : GaloisField 2 (2 * m)) =
      (p.1 : GaloisField 2 (2 * m)) * (p.2 : GaloisField 2 (2 * m)) := by
  rfl

/-- For `0 < m`, the unit circle `gf2UnitCircle m` has cardinality `2 ^ m + 1`. -/
theorem card_gf2UnitCircle {m : ℕ} (hm : 0 < m) :
    (gf2UnitCircle m).card = 2 ^ m + 1 := by
  have h2m_pos : 0 < 2 * m := by omega
  have hcard := Fintype.card_congr (polarEquiv hm)
  have hcod : Fintype.card {a : GaloisField 2 (2 * m) // a ≠ 0} = 2 ^ (2 * m) - 1 := by
    have heq : {a : GaloisField 2 (2 * m) // a ≠ 0} ≃
        ↥((Finset.univ : Finset (GaloisField 2 (2 * m))).erase 0) :=
      Equiv.subtypeEquivRight fun a ↦ by simp
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, fintypeCard_two h2m_pos.ne']
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    card_binarySubfieldFinset_erase_zero h2m_pos (dvd_mul_left m 2), hcod] at hcard
  have h2m_ge : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hpos : 0 < 2 ^ m - 1 := by omega
  have hdiff : (2 ^ m + 1) * (2 ^ m - 1) = 2 ^ (2 * m) - 1 := by
    have hsq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
    rw [hsq]
    zify [(by omega : 1 ≤ 2 ^ m), (by nlinarith : 1 ≤ 2 ^ m * 2 ^ m)]
    ring
  exact Nat.eq_of_mul_eq_mul_right hpos (hcard.trans hdiff.symm)

/-- Polar sum decomposition over `GaloisField 2 (2 * m)` (`0 < m`): splitting off `0` and
reindexing nonzero elements via `a = u * v` (`u ∈ gf2UnitCircle m`,
`v ∈ (binarySubfieldFinset (2 * m) m).erase 0`). -/
theorem sum_nonzero_eq_sum_unitCircle_sum_subfield_nonzero {M : Type*} [AddCommMonoid M]
    {m : ℕ} (hm : 0 < m) (f : GaloisField 2 (2 * m) → M) :
    ∑ x : GaloisField 2 (2 * m), f x =
      f 0 + ∑ u ∈ gf2UnitCircle m, ∑ v ∈ (binarySubfieldFinset (2 * m) m).erase 0, f (u * v) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)]
  congr 1
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p hp ↦ p.1 * p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_product] at hp
    exact Finset.mem_erase.mpr
      ⟨mul_ne_zero (ne_zero_of_mem_gf2UnitCircle hp.1) (Finset.ne_of_mem_erase hp.2),
        Finset.mem_univ _⟩
  · rw [Finset.mem_product] at hp₁ hp₂
    obtain ⟨hu, hv⟩ := polar_pair_unique hp₁.1
      (mem_binarySubfieldFinset.mp (Finset.mem_of_mem_erase hp₁.2)) (Finset.ne_of_mem_erase hp₁.2)
      hp₂.1 (mem_binarySubfieldFinset.mp (Finset.mem_of_mem_erase hp₂.2)) h
    exact Prod.ext hu hv
  · have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    let p := (polarEquiv hm).symm ⟨a, ha0⟩
    refine ⟨((p.1 : GaloisField 2 (2 * m)), (p.2 : GaloisField 2 (2 * m))),
      Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, ?_⟩
    simpa only [coe_polarEquiv_apply] using
      congrArg Subtype.val ((polarEquiv hm).apply_symm_apply ⟨a, ha0⟩)

/-! ### 6. Concrete Benchmark Checks on `GaloisField 2 2` -/

/-- On `GaloisField 2 2` (`m = 1`), the unit circle `gf2UnitCircle 1` has `3` elements. -/
theorem card_gf2UnitCircle_one : (gf2UnitCircle 1).card = 3 :=
  card_gf2UnitCircle Nat.one_pos

/-- Non-vacuity witness on `GaloisField 2 2`: there exists an element of absolute trace `1` outside
the prime subfield `binarySubfield 2 1`, and the irreducible quadratic `x ^ 2 + x + 1 = 0` over
`binarySubfield 2 1` has no root in `binarySubfield 2 1` while splitting in `GaloisField 2 2`. -/
theorem exists_relTraceSum_eq_one_and_irreducible_quadratic_galoisField_two_two :
    (∃ x : GaloisField 2 2, relTraceSum 1 2 x = 1 ∧ x ^ 2 + x + 1 = 0) ∧
      ¬∃ y ∈ binarySubfield 2 1, y ^ 2 + y + 1 = 0 := by
  have hcard : (Finset.univ.filter fun x : GaloisField 2 2 ↦ relTraceSum 1 2 x = 1).card = 2 :=
    card_filter_relTraceSum_eq (by decide) (one_dvd 2) (Subfield.one_mem _)
  have hpos : 0 < (Finset.univ.filter fun x : GaloisField 2 2 ↦ relTraceSum 1 2 x = 1).card := by
    rw [hcard]; decide
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have htr : relTraceSum 1 2 x = 1 := (Finset.mem_filter.mp hx).2
  have htr' : x + x ^ 2 = 1 := by
    simpa only [relTraceSum_two_mul Nat.one_pos, gf2Conj_apply, pow_one] using htr
  refine ⟨⟨x, htr, ?_⟩, ?_⟩
  · rw [add_comm (x ^ 2) x, htr', CharTwo.add_self_eq_zero]
  · rw [show (∃ y ∈ binarySubfield 2 1, y ^ 2 + y + 1 = 0) ↔
        ∃ y ∈ binarySubfield 2 1, y ^ 2 + 1 * y + 1 = 0 by simp]
    rw [exists_mem_binarySubfield_sq_add_mul_add_eq_zero_iff (by decide) (one_dvd 2)
      (Subfield.one_mem _) (Subfield.one_mem _) one_ne_zero]
    simp

end Papers.arxiv_2401_15571
