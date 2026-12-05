module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryann Cartor, Rafael G. L. D'Oliveira,
   Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson, "Secure
   Distributed Matrix Multiplication with Precomputation", arXiv:2405.06121 (v3),
   https://arxiv.org/abs/2405.06121. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06121/README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations, Polynomial Codes, Degree Tables, and $\mathsf{GASP}_r$ Definitions

This module formalizes the foundational definitions and structural polynomial-code properties of
Cartor, D'Oliveira, El Rouayheb, Heinlein, Karpuk, Slaughter, and Sprintson,
*Secure Distributed Matrix Multiplication with Precomputation* (`arXiv:2405.06121v3`):

1. **Notation and basic definitions** (Section 1.3): support of a polynomial, real-endpoint
   integer intervals `[x:y]`, prefix intervals `[n]`, and affine sumsets `a + B + c · D`.
2. **Polynomial codes and degree tables** (Section 2): outer-product information and random
   encoding polynomial matrices `f_I, f_R, f, g_I, g_R, g` and product `h = f * g`, degree table
   blocks (red information block, blue/green privacy blocks, and precomputation lower-right
   corner `α_R + β_R`), decodability and `T`-security degree-table conditions, exact coefficient
   recovery `h_{i,j}.coeff (α_k + β_ℓ) = (A_k * B_ℓ)_{i,j}`, and precomputation support
   reduction.
3. **The $\mathsf{GASP}_r$ scheme** (Section 3): explicit exponent sequences `α_I, α_R, β_I, β_R`,
   server counts `N_r^{pre}` and symmetrized `\widehat{N}_r^{pre}`, and proof that
   `\mathsf{GASP}_r` satisfies all degree-table decodability and `T`-security conditions.

## Main declarations

* `Papers.«arxiv-2405.06121».polySupport`, `Papers.«arxiv-2405.06121».intRange`,
  `Papers.«arxiv-2405.06121».natPrefix`, `Papers.«arxiv-2405.06121».affineSumset`: Section 1.3
  interval and sumset definitions.
* `Papers.«arxiv-2405.06121».encodePolyA`, `Papers.«arxiv-2405.06121».encodePolyB`,
  `Papers.«arxiv-2405.06121».prodPoly`: outer-product polynomial code construction.
* `Papers.«arxiv-2405.06121».IsValidDegreeTable`,
  `Papers.«arxiv-2405.06121».IsValidPrecompDegreeTable`,
  `Papers.«arxiv-2405.06121».serverCount`,
  `Papers.«arxiv-2405.06121».precompServerCount`: degree table conditions and server counts.
* `Papers.«arxiv-2405.06121».prodPoly_coeff_redBlock`,
  `Papers.«arxiv-2405.06121».prodPoly_sub_precomp_support_subset`: polynomial code decodability
  and precomputation support reduction.
* `Papers.«arxiv-2405.06121».gaspAlphaI`, `Papers.«arxiv-2405.06121».gaspBetaI`,
  `Papers.«arxiv-2405.06121».gaspBetaR`, `Papers.«arxiv-2405.06121».gaspAlphaR`,
  `Papers.«arxiv-2405.06121».gaspPrecompServers`,
  `Papers.«arxiv-2405.06121».symmGaspPrecompServers`,
  `Papers.«arxiv-2405.06121».gasp_isValidDegreeTable`: `\mathsf{GASP}_r` definitions and validity.

## Source correspondence

`main.tex`:
* Section 1.3 (`main.tex:232-243`): `polySupport`, `intRange`, `natPrefix`, `affineSumset`.
* Section 2.1–2.3 (`\eqref{eq:f_g_polys}`, `main.tex:262-318`, `Table \ref{tab:DegTable}` in
  `degreetable.tex:1-23`, and `Figure \ref{tab:KLT4_example}` in
  `example_degree_tables.tex:1-83`): `infoPolyA`, `randPolyA`, `encodePolyA`, `infoPolyB`,
  `randPolyB`, `encodePolyB`, `prodPoly`, `IsValidDegreeTable`, `IsValidPrecompDegreeTable`,
  `serverCount`, `precompServerCount`, `prodPoly_coeff_redBlock`,
  `prodPoly_sub_precomp_support_subset`, `prodPoly_sub_precomp_coeff_redBlock`,
  `example_KLT4_noPrecomp`.
* Section 3 (`main.tex:323-365`): `gaspAlphaI`, `gaspBetaI`, `gaspBetaR`, `gaspAlphaR`,
  `gaspPrecompServers`, `gaspNoPrecompServers`, `symmGaspPrecompServers`, `gasp_isValidDegreeTable`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2405_06121

/-! ### Section 1.3: Notation and Basic Definitions -/

/-- The support of a polynomial `h(x) = ∑ i, a_i x^i`, defined as `{i | h.coeff i ≠ 0}`. -/
@[expose] def polySupport {R : Type*} [Semiring R] (h : Polynomial R) : Finset ℕ :=
  h.support

/-- Unfolding lemma for `polySupport`. -/
theorem polySupport_def {R : Type*} [Semiring R] (h : Polynomial R) :
    polySupport h = h.support :=
  rfl

/-- Membership characterization for `polySupport`. -/
@[simp]
theorem mem_polySupport_iff {R : Type*} [Semiring R] {h : Polynomial R} {i : ℕ} :
    i ∈ polySupport h ↔ h.coeff i ≠ 0 :=
  Polynomial.mem_support_iff

/-- For real numbers `x` and `y`, `[x:y]` is the set of all integers in `[x, y]`, equal to
`Finset.Icc ⌈x⌉ ⌊y⌋` (and empty when `y < x`). -/
@[expose] noncomputable def intRange (x y : ℝ) : Finset ℤ :=
  Finset.Icc ⌈x⌉ ⌊y⌋

/-- Unfolding lemma for `intRange`. -/
theorem intRange_def (x y : ℝ) : intRange x y = Finset.Icc ⌈x⌉ ⌊y⌋ :=
  rfl

/-- Membership characterization for `intRange`. -/
@[simp]
theorem mem_intRange_iff {x y : ℝ} {z : ℤ} :
    z ∈ intRange x y ↔ x ≤ (z : ℝ) ∧ (z : ℝ) ≤ y := by
  simp only [intRange, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- If `y < x`, then `intRange x y = ∅`. -/
theorem intRange_empty_of_lt {x y : ℝ} (h : y < x) : intRange x y = ∅ := by
  ext z
  simp only [mem_intRange_iff, Finset.notMem_empty, iff_false]
  intro ⟨hx, hy⟩
  linarith

/-- For an integer `n`, `[n] = [0:n] = {0, 1, ..., n}` when `0 ≤ n` and `∅` when `n < 0`. -/
@[expose] noncomputable def natPrefix (n : ℤ) : Finset ℤ :=
  intRange 0 n

/-- Unfolding lemma for `natPrefix`. -/
theorem natPrefix_def (n : ℤ) : natPrefix n = intRange 0 n :=
  rfl

/-- Membership characterization for `natPrefix`. -/
@[simp]
theorem mem_natPrefix_iff {n z : ℤ} : z ∈ natPrefix n ↔ 0 ≤ z ∧ z ≤ n := by
  simp only [natPrefix, mem_intRange_iff, Int.cast_le]
  norm_cast

/-- `natPrefix n` coincides with `Finset.Icc 0 n`. -/
theorem natPrefix_eq_Icc (n : ℤ) : natPrefix n = Finset.Icc 0 n := by
  ext z
  simp

/-- If `n < 0`, then `natPrefix n = ∅`. -/
theorem natPrefix_empty_of_neg {n : ℤ} (hn : n < 0) : natPrefix n = ∅ := by
  ext z
  simp only [mem_natPrefix_iff, Finset.notMem_empty, iff_false]
  omega

/-- `(natPrefix n).card = (n + 1).toNat`. -/
theorem card_natPrefix (n : ℤ) : (natPrefix n).card = (n + 1).toNat := by
  rw [natPrefix_eq_Icc, Int.card_Icc]
  congr 1
  omega

/-- Affine sumset `a + B + c · D = {a + b + c * d | b ∈ B, d ∈ D}` for `a, c : ℤ` and
`B, D : Finset ℤ`. -/
@[expose] def affineSumset (a : ℤ) (B : Finset ℤ) (c : ℤ) (D : Finset ℤ) : Finset ℤ :=
  {a} + B + D.image (c * ·)

/-- Unfolding lemma for `affineSumset`. -/
theorem affineSumset_def (a : ℤ) (B : Finset ℤ) (c : ℤ) (D : Finset ℤ) :
    affineSumset a B c D = {a} + B + D.image (c * ·) :=
  rfl

/-- Membership characterization for `affineSumset`. -/
@[simp]
theorem mem_affineSumset_iff {a c z : ℤ} {B D : Finset ℤ} :
    z ∈ affineSumset a B c D ↔ ∃ b ∈ B, ∃ d ∈ D, z = a + b + c * d := by
  simp only [affineSumset, Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨_, rfl, b, hb, rfl⟩, _, ⟨d, hd, rfl⟩, rfl⟩
    exact ⟨b, hb, d, hd, rfl⟩
  · rintro ⟨b, hb, d, hd, rfl⟩
    exact ⟨a + b, ⟨a, rfl, b, hb, rfl⟩, c * d, ⟨d, hd, rfl⟩, rfl⟩

/-! ### Section 2: Outer-Product Polynomial Codes and Degree Tables -/

/-- Information polynomial matrix `f_I(x) = ∑ k, A_k x^{α_k}` encoding the row blocks of `A`. -/
noncomputable def infoPolyA {F : Type*} [Semiring F] {K m p : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (αI : Fin K → ℕ) :
    Matrix (Fin m) (Fin p) (Polynomial F) :=
  Matrix.of fun i j ↦ ∑ k : Fin K, Polynomial.monomial (αI k) (A k i j)

/-- Random masking polynomial matrix `f_R(x) = ∑ t, R_t x^{α_{K+t}}` for `A`. -/
noncomputable def randPolyA {F : Type*} [Semiring F] {T m p : ℕ}
    (R : Fin T → Matrix (Fin m) (Fin p) F) (αR : Fin T → ℕ) :
    Matrix (Fin m) (Fin p) (Polynomial F) :=
  Matrix.of fun i j ↦ ∑ t : Fin T, Polynomial.monomial (αR t) (R t i j)

/-- Encoding polynomial matrix `f(x) = f_I(x) + f_R(x)` for `A`. -/
noncomputable def encodePolyA {F : Type*} [Semiring F] {K T m p : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (R : Fin T → Matrix (Fin m) (Fin p) F)
    (αI : Fin K → ℕ) (αR : Fin T → ℕ) :
    Matrix (Fin m) (Fin p) (Polynomial F) :=
  infoPolyA A αI + randPolyA R αR

/-- Information polynomial matrix `g_I(x) = ∑ ℓ, B_ℓ x^{β_ℓ}` encoding the column blocks of `B`. -/
noncomputable def infoPolyB {F : Type*} [Semiring F] {L p n : ℕ}
    (B : Fin L → Matrix (Fin p) (Fin n) F) (βI : Fin L → ℕ) :
    Matrix (Fin p) (Fin n) (Polynomial F) :=
  Matrix.of fun i j ↦ ∑ ℓ : Fin L, Polynomial.monomial (βI ℓ) (B ℓ i j)

/-- Random masking polynomial matrix `g_R(x) = ∑ t, S_t x^{β_{L+t}}` for `B`. -/
noncomputable def randPolyB {F : Type*} [Semiring F] {T p n : ℕ}
    (S : Fin T → Matrix (Fin p) (Fin n) F) (βR : Fin T → ℕ) :
    Matrix (Fin p) (Fin n) (Polynomial F) :=
  Matrix.of fun i j ↦ ∑ t : Fin T, Polynomial.monomial (βR t) (S t i j)

/-- Encoding polynomial matrix `g(x) = g_I(x) + g_R(x)` for `B`. -/
noncomputable def encodePolyB {F : Type*} [Semiring F] {L T p n : ℕ}
    (B : Fin L → Matrix (Fin p) (Fin n) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    (βI : Fin L → ℕ) (βR : Fin T → ℕ) :
    Matrix (Fin p) (Fin n) (Polynomial F) :=
  infoPolyB B βI + randPolyB S βR

/-- Product polynomial matrix `h(x) = f(x) * g(x)` whose coefficients encode `A_k * B_ℓ`. -/
noncomputable def prodPoly {F : Type*} [CommRing F] {K L T m p n : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (R : Fin T → Matrix (Fin m) (Fin p) F)
    (B : Fin L → Matrix (Fin p) (Fin n) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    (αI : Fin K → ℕ) (αR : Fin T → ℕ) (βI : Fin L → ℕ) (βR : Fin T → ℕ) :
    Matrix (Fin m) (Fin n) (Polynomial F) :=
  encodePolyA A R αI αR * encodePolyB B S βI βR

/-- Precomputation polynomial matrix `h_R(x) = f_R(x) * g_R(x)`, which depends only on the random
matrices `R_t, S_{t'}` and can be computed offline before `A, B` are known. -/
noncomputable def precompRandProdPoly {F : Type*} [CommRing F] {T m p n : ℕ}
    (R : Fin T → Matrix (Fin m) (Fin p) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    (αR : Fin T → ℕ) (βR : Fin T → ℕ) :
    Matrix (Fin m) (Fin n) (Polynomial F) :=
  randPolyA R αR * randPolyB S βR

/-- Expansion of `prodPoly` into information, cross-random, and pure-random product blocks. -/
theorem prodPoly_eq_four_blocks {F : Type*} [CommRing F] {K L T m p n : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (R : Fin T → Matrix (Fin m) (Fin p) F)
    (B : Fin L → Matrix (Fin p) (Fin n) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    (αI : Fin K → ℕ) (αR : Fin T → ℕ) (βI : Fin L → ℕ) (βR : Fin T → ℕ) :
    prodPoly A R B S αI αR βI βR =
      infoPolyA A αI * infoPolyB B βI +
      infoPolyA A αI * randPolyB S βR +
      randPolyA R αR * infoPolyB B βI +
      precompRandProdPoly R S αR βR := by
  unfold prodPoly encodePolyA encodePolyB precompRandProdPoly
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  abel

private lemma coeff_finset_sum {F : Type*} [Semiring F] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial F) (d : ℕ) :
    (∑ x ∈ s, f x).coeff d = ∑ x ∈ s, (f x).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a S ha _ => simp [Finset.sum_insert ha]

private lemma mul_infoPoly_coeff {F : Type*} [CommRing F] {K L m p n : ℕ}
    (U : Fin K → Matrix (Fin m) (Fin p) F) (V : Fin L → Matrix (Fin p) (Fin n) F)
    (γ : Fin K → ℕ) (δ : Fin L → ℕ) (i : Fin m) (j : Fin n) (d : ℕ) :
    (((Matrix.of fun r s ↦ ∑ k : Fin K, Polynomial.monomial (γ k) (U k r s)) *
      (Matrix.of fun s t ↦ ∑ ℓ : Fin L, Polynomial.monomial (δ ℓ) (V ℓ s t))) i j).coeff d =
    ∑ k : Fin K, ∑ ℓ : Fin L, if γ k + δ ℓ = d then (U k * V ℓ) i j else 0 := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
    Polynomial.monomial_mul_monomial]
  rw [coeff_finset_sum]
  simp only [coeff_finset_sum, Polynomial.coeff_monomial]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))
    (t := (Finset.univ : Finset (Fin K)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset (Fin K)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin p)))
    (t := (Finset.univ : Finset (Fin L)))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs with h <;> simp [h]

/-- Degree table red block `α_I + β_I = {α_k + β_ℓ | k ∈ Fin K, ℓ ∈ Fin L}`. -/
def redBlockSet {K L : ℕ} (αI : Fin K → ℤ) (βI : Fin L → ℤ) : Finset ℤ :=
  Finset.univ.image αI + Finset.univ.image βI

/-- Degree table upper-right blue block `α_I + β_R = {α_k + β_{L+t} | k ∈ Fin K, t ∈ Fin T}`. -/
def blueBlockSet {K T : ℕ} (αI : Fin K → ℤ) (βR : Fin T → ℤ) : Finset ℤ :=
  Finset.univ.image αI + Finset.univ.image βR

/-- Degree table lower-left green block `α_R + β_I = {α_{K+t} + β_ℓ | t ∈ Fin T, ℓ ∈ Fin L}`. -/
def greenBlockSet {L T : ℕ} (αR : Fin T → ℤ) (βI : Fin L → ℤ) : Finset ℤ :=
  Finset.univ.image αR + Finset.univ.image βI

/-- Degree table lower-right precomputation corner `α_R + β_R`. -/
def precompCornerSet {T : ℕ} (αR : Fin T → ℤ) (βR : Fin T → ℤ) : Finset ℤ :=
  Finset.univ.image αR + Finset.univ.image βR

/-- Active degree table entries `(α_I + β_I) ∪ (α_I + β_R) ∪ (α_R + β_I)` remaining after
precomputing `α_R + β_R`. -/
def activeTableSet {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) : Finset ℤ :=
  redBlockSet αI βI ∪ blueBlockSet αI βR ∪ greenBlockSet αR βI

/-- Full degree table entries `(α_I + β_I) ∪ (α_I + β_R) ∪ (α_R + β_I) ∪ (α_R + β_R)`. -/
def fullTableSet {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) : Finset ℤ :=
  activeTableSet αI αR βI βR ∪ precompCornerSet αR βR

/-- Number of servers `N = |α + β|` without precomputation. -/
def serverCount {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) : ℕ :=
  (fullTableSet αI αR βI βR).card

/-- Number of servers `N^{pre} = |(α_I + β_I) ∪ (α_I + β_R) ∪ (α_R + β_I)|` in the
precomputation setting. -/
def precompServerCount {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) : ℕ :=
  (activeTableSet αI αR βI βR).card

/-- Degree table decodability and `T`-security conditions (Table 1):
(i) the `K * L` entries in the red block `α_I + β_I` are pairwise distinct and disjoint from the
rest of the table; (ii) the `T` random exponents in `α_R` and `β_R` are pairwise distinct. -/
@[expose] def IsValidDegreeTable {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) : Prop :=
  Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2) ∧
  Disjoint (redBlockSet αI βI)
    (blueBlockSet αI βR ∪ greenBlockSet αR βI ∪ precompCornerSet αR βR) ∧
  Function.Injective αR ∧
  Function.Injective βR

/-- Unfolding lemma for `IsValidDegreeTable`. -/
theorem isValidDegreeTable_def {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) :
    IsValidDegreeTable αI αR βI βR =
      (Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2) ∧
      Disjoint (redBlockSet αI βI)
        (blueBlockSet αI βR ∪ greenBlockSet αR βI ∪ precompCornerSet αR βR) ∧
      Function.Injective αR ∧
      Function.Injective βR) :=
  rfl

/-- Characterization lemma for `IsValidDegreeTable`. -/
@[simp]
theorem isValidDegreeTable_iff {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ} :
    IsValidDegreeTable αI αR βI βR ↔
      Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2) ∧
      Disjoint (redBlockSet αI βI)
        (blueBlockSet αI βR ∪ greenBlockSet αR βI ∪ precompCornerSet αR βR) ∧
      Function.Injective αR ∧
      Function.Injective βR :=
  Iff.rfl

/-- Degree table conditions in the precomputation setting:
(i) the `K * L` entries in the red block `α_I + β_I` are pairwise distinct and disjoint from
`(α_I + β_R) ∪ (α_R + β_I)`; (ii) `α_R` and `β_R` have pairwise distinct entries. -/
@[expose] def IsValidPrecompDegreeTable {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) : Prop :=
  Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2) ∧
  Disjoint (redBlockSet αI βI) (blueBlockSet αI βR ∪ greenBlockSet αR βI) ∧
  Function.Injective αR ∧
  Function.Injective βR

/-- Unfolding lemma for `IsValidPrecompDegreeTable`. -/
theorem isValidPrecompDegreeTable_def {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) :
    IsValidPrecompDegreeTable αI αR βI βR =
      (Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2) ∧
      Disjoint (redBlockSet αI βI) (blueBlockSet αI βR ∪ greenBlockSet αR βI) ∧
      Function.Injective αR ∧
      Function.Injective βR) :=
  rfl

/-- Characterization lemma for `IsValidPrecompDegreeTable`. -/
@[simp]
theorem isValidPrecompDegreeTable_iff {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ} :
    IsValidPrecompDegreeTable αI αR βI βR ↔
      Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2) ∧
      Disjoint (redBlockSet αI βI) (blueBlockSet αI βR ∪ greenBlockSet αR βI) ∧
      Function.Injective αR ∧
      Function.Injective βR :=
  Iff.rfl

/-- Every valid degree table is also a valid precomputation degree table. -/
theorem IsValidDegreeTable.toPrecomp {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (h : IsValidDegreeTable αI αR βI βR) :
    IsValidPrecompDegreeTable αI αR βI βR :=
  ⟨h.1, h.2.1.mono_right Finset.subset_union_left, h.2.2⟩

/-- Membership characterization for `redBlockSet`. -/
@[simp]
theorem mem_redBlockSet_iff {K L : ℕ} {αI : Fin K → ℤ} {βI : Fin L → ℤ} {z : ℤ} :
    z ∈ redBlockSet αI βI ↔ ∃ k : Fin K, ∃ ℓ : Fin L, αI k + βI ℓ = z := by
  simp only [redBlockSet, Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, _, ⟨ℓ, rfl⟩, rfl⟩
    exact ⟨k, ℓ, rfl⟩
  · rintro ⟨k, ℓ, rfl⟩
    exact ⟨αI k, ⟨k, rfl⟩, βI ℓ, ⟨ℓ, rfl⟩, rfl⟩

/-- Membership characterization for `blueBlockSet`. -/
@[simp]
theorem mem_blueBlockSet_iff {K T : ℕ} {αI : Fin K → ℤ} {βR : Fin T → ℤ} {z : ℤ} :
    z ∈ blueBlockSet αI βR ↔ ∃ k : Fin K, ∃ t : Fin T, αI k + βR t = z := by
  simp only [blueBlockSet, Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨k, t, rfl⟩
  · rintro ⟨k, t, rfl⟩
    exact ⟨αI k, ⟨k, rfl⟩, βR t, ⟨t, rfl⟩, rfl⟩

/-- Membership characterization for `greenBlockSet`. -/
@[simp]
theorem mem_greenBlockSet_iff {L T : ℕ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {z : ℤ} :
    z ∈ greenBlockSet αR βI ↔ ∃ t : Fin T, ∃ ℓ : Fin L, αR t + βI ℓ = z := by
  simp only [greenBlockSet, Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, _, ⟨ℓ, rfl⟩, rfl⟩
    exact ⟨t, ℓ, rfl⟩
  · rintro ⟨t, ℓ, rfl⟩
    exact ⟨αR t, ⟨t, rfl⟩, βI ℓ, ⟨ℓ, rfl⟩, rfl⟩

/-- Membership characterization for `precompCornerSet`. -/
@[simp]
theorem mem_precompCornerSet_iff {T : ℕ} {αR : Fin T → ℤ} {βR : Fin T → ℤ} {z : ℤ} :
    z ∈ precompCornerSet αR βR ↔ ∃ t : Fin T, ∃ t' : Fin T, αR t + βR t' = z := by
  simp only [precompCornerSet, Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, _, ⟨t', rfl⟩, rfl⟩
    exact ⟨t, t', rfl⟩
  · rintro ⟨t, t', rfl⟩
    exact ⟨αR t, ⟨t, rfl⟩, βR t', ⟨t', rfl⟩, rfl⟩

/-- Unfolding lemma for `activeTableSet`. -/
theorem activeTableSet_def {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) :
    activeTableSet αI αR βI βR =
      redBlockSet αI βI ∪ blueBlockSet αI βR ∪ greenBlockSet αR βI := by
  unfold activeTableSet
  rfl

/-- Unfolding lemma for `fullTableSet`. -/
theorem fullTableSet_def {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) :
    fullTableSet αI αR βI βR = activeTableSet αI αR βI βR ∪ precompCornerSet αR βR := by
  unfold fullTableSet
  rfl

/-- Membership characterization for `activeTableSet`. -/
@[simp]
theorem mem_activeTableSet_iff {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ} {z : ℤ} :
    z ∈ activeTableSet αI αR βI βR ↔
      z ∈ redBlockSet αI βI ∨ z ∈ blueBlockSet αI βR ∨ z ∈ greenBlockSet αR βI := by
  simp only [activeTableSet, Finset.mem_union, or_assoc]

/-- Membership characterization for `fullTableSet`. -/
@[simp]
theorem mem_fullTableSet_iff {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ} {z : ℤ} :
    z ∈ fullTableSet αI αR βI βR ↔
      z ∈ activeTableSet αI αR βI βR ∨ z ∈ precompCornerSet αR βR := by
  simp only [fullTableSet, Finset.mem_union]

/-- Unfolding lemma for `serverCount`. -/
theorem serverCount_def {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) :
    serverCount αI αR βI βR = (fullTableSet αI αR βI βR).card := by
  unfold serverCount
  rfl

/-- Unfolding lemma for `precompServerCount`. -/
theorem precompServerCount_def {K L T : ℕ}
    (αI : Fin K → ℤ) (αR : Fin T → ℤ) (βI : Fin L → ℤ) (βR : Fin T → ℤ) :
    precompServerCount αI αR βI βR = (activeTableSet αI αR βI βR).card := by
  unfold precompServerCount
  rfl

/-- When `(k, ℓ) ↦ α_I k + β_I ℓ` is injective, the red block has cardinality `K * L`. -/
theorem card_redBlockSet_eq {K L : ℕ} {αI : Fin K → ℤ} {βI : Fin L → ℤ}
    (hinj : Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2)) :
    (redBlockSet αI βI).card = K * L := by
  have himg : redBlockSet αI βI = Finset.univ.image (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2) := by
    ext z
    simp
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- For `1 ≤ K, L`, injectivity of `(k, ℓ) ↦ α_I k + β_I ℓ` implies injectivity of `α_I` and
`β_I` individually. -/
theorem injective_left_right_of_redBlock_injective {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {αI : Fin K → ℤ} {βI : Fin L → ℤ}
    (hinj : Function.Injective (fun p : Fin K × Fin L ↦ αI p.1 + βI p.2)) :
    Function.Injective αI ∧ Function.Injective βI := by
  refine ⟨fun k₁ k₂ hEq ↦ ?_, fun ℓ₁ ℓ₂ hEq ↦ ?_⟩
  · let ℓ₀ : Fin L := ⟨0, by omega⟩
    have hp := hinj (a₁ := (k₁, ℓ₀)) (a₂ := (k₂, ℓ₀)) (by simp [hEq])
    exact (Prod.mk.inj hp).1
  · let k₀ : Fin K := ⟨0, by omega⟩
    have hp := hinj (a₁ := (k₀, ℓ₁)) (a₂ := (k₀, ℓ₂)) (by simp [hEq])
    exact (Prod.mk.inj hp).2

/-- Decomposition `N^{pre} = K * L + |(α_I + β_R) ∪ (α_R + β_I)|` for any valid precomputation
degree table. -/
theorem precompServerCount_eq_add_union {K L T : ℕ}
    {αI : Fin K → ℤ} {αR : Fin T → ℤ} {βI : Fin L → ℤ} {βR : Fin T → ℤ}
    (hvalid : IsValidPrecompDegreeTable αI αR βI βR) :
    precompServerCount αI αR βI βR =
      K * L + (blueBlockSet αI βR ∪ greenBlockSet αR βI).card := by
  unfold precompServerCount activeTableSet
  rw [Finset.union_assoc, Finset.card_union_of_disjoint hvalid.2.1,
    card_redBlockSet_eq hvalid.1]

/-- Exact decodability of `h(x) = f(x) * g(x)` on a valid degree table: for every `(k, ℓ)` and
entry `(i, j)`, the coefficient of `X^{α_k + β_ℓ}` in `(prodPoly)_{i,j}` equals
`(A_k * B_ℓ)_{i,j}`. -/
theorem prodPoly_coeff_redBlock {F : Type*} [CommRing F] {K L T m p n : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (R : Fin T → Matrix (Fin m) (Fin p) F)
    (B : Fin L → Matrix (Fin p) (Fin n) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    {αI : Fin K → ℕ} {αR : Fin T → ℕ} {βI : Fin L → ℕ} {βR : Fin T → ℕ}
    (hvalid : IsValidDegreeTable (fun k ↦ (αI k : ℤ)) (fun t ↦ (αR t : ℤ))
      (fun ℓ ↦ (βI ℓ : ℤ)) (fun t ↦ (βR t : ℤ)))
    (k : Fin K) (ℓ : Fin L) (i : Fin m) (j : Fin n) :
    ((prodPoly A R B S αI αR βI βR) i j).coeff (αI k + βI ℓ) = (A k * B ℓ) i j := by
  rw [prodPoly_eq_four_blocks, precompRandProdPoly]
  simp only [Matrix.add_apply, Polynomial.coeff_add]
  unfold infoPolyA infoPolyB randPolyA randPolyB
  rw [mul_infoPoly_coeff, mul_infoPoly_coeff, mul_infoPoly_coeff, mul_infoPoly_coeff]
  have h1 : ∑ k' : Fin K, ∑ ℓ' : Fin L,
      (if αI k' + βI ℓ' = αI k + βI ℓ then (A k' * B ℓ') i j else 0) = (A k * B ℓ) i j := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ℓ]
      · simp
      · intro ℓ' _ hℓ'
        have hne : αI k + βI ℓ' ≠ αI k + βI ℓ := by
          intro hEq
          have hp := hvalid.1 (a₁ := (k, ℓ')) (a₂ := (k, ℓ))
            (by dsimp only; exact_mod_cast hEq)
          exact hℓ' (Prod.mk.inj hp).2
        simp only [hne, ↓reduceIte]
      · intro h_abs
        exact absurd (Finset.mem_univ ℓ) h_abs
    · intro k' _ hk'
      apply Finset.sum_eq_zero
      intro ℓ' _
      have hne : αI k' + βI ℓ' ≠ αI k + βI ℓ := by
        intro hEq
        have hp := hvalid.1 (a₁ := (k', ℓ')) (a₂ := (k, ℓ))
          (by dsimp only; exact_mod_cast hEq)
        exact hk' (Prod.mk.inj hp).1
      simp only [hne, ↓reduceIte]
    · intro h_abs
      exact absurd (Finset.mem_univ k) h_abs
  have hred_mem : ((αI k : ℤ) + (βI ℓ : ℤ)) ∈
      redBlockSet (fun k' ↦ (αI k' : ℤ)) (fun ℓ' ↦ (βI ℓ' : ℤ)) :=
    mem_redBlockSet_iff.mpr ⟨k, ℓ, rfl⟩
  have hdisj := Finset.disjoint_left.mp hvalid.2.1 hred_mem
  have h2 : ∑ k' : Fin K, ∑ t : Fin T,
      (if αI k' + βR t = αI k + βI ℓ then (A k' * S t) i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k' _; apply Finset.sum_eq_zero; intro t _
    have hne : αI k' + βR t ≠ αI k + βI ℓ := by
      intro hEq; apply hdisj; apply Finset.mem_union_left; apply Finset.mem_union_left
      exact mem_blueBlockSet_iff.mpr ⟨k', t, by exact_mod_cast hEq⟩
    simp [hne]
  have h3 : ∑ t : Fin T, ∑ ℓ' : Fin L,
      (if αR t + βI ℓ' = αI k + βI ℓ then (R t * B ℓ') i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro ℓ' _
    have hne : αR t + βI ℓ' ≠ αI k + βI ℓ := by
      intro hEq; apply hdisj; apply Finset.mem_union_left; apply Finset.mem_union_right
      exact mem_greenBlockSet_iff.mpr ⟨t, ℓ', by exact_mod_cast hEq⟩
    simp [hne]
  have h4 : ∑ t : Fin T, ∑ t' : Fin T,
      (if αR t + βR t' = αI k + βI ℓ then (R t * S t') i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro t' _
    have hne : αR t + βR t' ≠ αI k + βI ℓ := by
      intro hEq; apply hdisj; apply Finset.mem_union_right
      exact mem_precompCornerSet_iff.mpr ⟨t, t', by exact_mod_cast hEq⟩
    simp [hne]
  rw [h1, h2, h3, h4, add_zero, add_zero, add_zero]

/-- Subtracting the offline-precomputed polynomial matrix `h_R(x)` leaves entrywise polynomials
whose supports lie inside `activeTableSet`. -/
theorem prodPoly_sub_precomp_support_subset {F : Type*} [CommRing F] {K L T m p n : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (R : Fin T → Matrix (Fin m) (Fin p) F)
    (B : Fin L → Matrix (Fin p) (Fin n) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    (αI : Fin K → ℕ) (αR : Fin T → ℕ) (βI : Fin L → ℕ) (βR : Fin T → ℕ)
    (i : Fin m) (j : Fin n) :
    polySupport ((prodPoly A R B S αI αR βI βR - precompRandProdPoly R S αR βR) i j) ⊆
      (activeTableSet (fun k ↦ (αI k : ℤ)) (fun t ↦ (αR t : ℤ))
        (fun ℓ ↦ (βI ℓ : ℤ)) (fun t ↦ (βR t : ℤ))).image Int.toNat := by
  intro d hd
  rw [mem_polySupport_iff] at hd
  rw [prodPoly_eq_four_blocks, add_sub_cancel_right] at hd
  simp only [Matrix.add_apply, Polynomial.coeff_add] at hd
  unfold infoPolyA infoPolyB randPolyA randPolyB at hd
  rw [mul_infoPoly_coeff, mul_infoPoly_coeff, mul_infoPoly_coeff] at hd
  rw [Finset.mem_image]
  by_contra h_not
  apply hd
  have h1 : ∑ k : Fin K, ∑ ℓ : Fin L, (if αI k + βI ℓ = d then (A k * B ℓ) i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro ℓ _
    split_ifs with hEq
    · exfalso; apply h_not
      refine ⟨(d : ℤ), ?_, Int.toNat_natCast d⟩
      apply Finset.mem_union_left; apply Finset.mem_union_left
      exact mem_redBlockSet_iff.mpr ⟨k, ℓ, by exact_mod_cast hEq⟩
    · rfl
  have h2 : ∑ k : Fin K, ∑ t : Fin T, (if αI k + βR t = d then (A k * S t) i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro t _
    split_ifs with hEq
    · exfalso; apply h_not
      refine ⟨(d : ℤ), ?_, Int.toNat_natCast d⟩
      apply Finset.mem_union_left; apply Finset.mem_union_right
      exact mem_blueBlockSet_iff.mpr ⟨k, t, by exact_mod_cast hEq⟩
    · rfl
  have h3 : ∑ t : Fin T, ∑ ℓ : Fin L, (if αR t + βI ℓ = d then (R t * B ℓ) i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro ℓ _
    split_ifs with hEq
    · exfalso; apply h_not
      refine ⟨(d : ℤ), ?_, Int.toNat_natCast d⟩
      apply Finset.mem_union_right
      exact mem_greenBlockSet_iff.mpr ⟨t, ℓ, by exact_mod_cast hEq⟩
    · rfl
  rw [h1, h2, h3, add_zero, add_zero]

/-- Exact decodability of `h(x) - h_R(x)` on a valid precomputation degree table: subtracting the
offline-precomputed product `h_R(x)` eliminates `precompCornerSet`, so `IsValidPrecompDegreeTable`
already suffices to recover `(A_k * B_ℓ)_{i, j}` at exponent `α_k + β_ℓ`. -/
theorem prodPoly_sub_precomp_coeff_redBlock {F : Type*} [CommRing F] {K L T m p n : ℕ}
    (A : Fin K → Matrix (Fin m) (Fin p) F) (R : Fin T → Matrix (Fin m) (Fin p) F)
    (B : Fin L → Matrix (Fin p) (Fin n) F) (S : Fin T → Matrix (Fin p) (Fin n) F)
    {αI : Fin K → ℕ} {αR : Fin T → ℕ} {βI : Fin L → ℕ} {βR : Fin T → ℕ}
    (hvalid : IsValidPrecompDegreeTable (fun k ↦ (αI k : ℤ)) (fun t ↦ (αR t : ℤ))
      (fun ℓ ↦ (βI ℓ : ℤ)) (fun t ↦ (βR t : ℤ)))
    (k : Fin K) (ℓ : Fin L) (i : Fin m) (j : Fin n) :
    ((prodPoly A R B S αI αR βI βR - precompRandProdPoly R S αR βR) i j).coeff (αI k + βI ℓ) =
      (A k * B ℓ) i j := by
  rw [prodPoly_eq_four_blocks, add_sub_cancel_right]
  simp only [Matrix.add_apply, Polynomial.coeff_add]
  unfold infoPolyA infoPolyB randPolyA randPolyB
  rw [mul_infoPoly_coeff, mul_infoPoly_coeff, mul_infoPoly_coeff]
  have h1 : ∑ k' : Fin K, ∑ ℓ' : Fin L,
      (if αI k' + βI ℓ' = αI k + βI ℓ then (A k' * B ℓ') i j else 0) = (A k * B ℓ) i j := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single ℓ]
      · simp
      · intro ℓ' _ hℓ'
        have hne : αI k + βI ℓ' ≠ αI k + βI ℓ := by
          intro hEq
          have hp := hvalid.1 (a₁ := (k, ℓ')) (a₂ := (k, ℓ))
            (by dsimp only; exact_mod_cast hEq)
          exact hℓ' (Prod.mk.inj hp).2
        simp only [hne, ↓reduceIte]
      · intro h_abs
        exact absurd (Finset.mem_univ ℓ) h_abs
    · intro k' _ hk'
      apply Finset.sum_eq_zero
      intro ℓ' _
      have hne : αI k' + βI ℓ' ≠ αI k + βI ℓ := by
        intro hEq
        have hp := hvalid.1 (a₁ := (k', ℓ')) (a₂ := (k, ℓ))
          (by dsimp only; exact_mod_cast hEq)
        exact hk' (Prod.mk.inj hp).1
      simp only [hne, ↓reduceIte]
    · intro h_abs
      exact absurd (Finset.mem_univ k) h_abs
  have hred_mem : ((αI k : ℤ) + (βI ℓ : ℤ)) ∈
      redBlockSet (fun k' ↦ (αI k' : ℤ)) (fun ℓ' ↦ (βI ℓ' : ℤ)) :=
    mem_redBlockSet_iff.mpr ⟨k, ℓ, rfl⟩
  have hdisj := Finset.disjoint_left.mp hvalid.2.1 hred_mem
  have h2 : ∑ k' : Fin K, ∑ t : Fin T,
      (if αI k' + βR t = αI k + βI ℓ then (A k' * S t) i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k' _; apply Finset.sum_eq_zero; intro t _
    have hne : αI k' + βR t ≠ αI k + βI ℓ := by
      intro hEq; apply hdisj; apply Finset.mem_union_left
      exact mem_blueBlockSet_iff.mpr ⟨k', t, by exact_mod_cast hEq⟩
    simp [hne]
  have h3 : ∑ t : Fin T, ∑ ℓ' : Fin L,
      (if αR t + βI ℓ' = αI k + βI ℓ then (R t * B ℓ') i j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro t _; apply Finset.sum_eq_zero; intro ℓ' _
    have hne : αR t + βI ℓ' ≠ αI k + βI ℓ := by
      intro hEq; apply hdisj; apply Finset.mem_union_right
      exact mem_greenBlockSet_iff.mpr ⟨t, ℓ', by exact_mod_cast hEq⟩
    simp [hne]
  rw [h1, h2, h3, add_zero, add_zero]

/-! ### Section 3: The `\mathsf{GASP}_r` Polynomial Code Family -/

/-- Information exponents `α_I = (0, 1, ..., K - 1)` for `\mathsf{GASP}_r`. -/
@[expose] def gaspAlphaI (K : ℕ) : Fin K → ℤ :=
  fun k ↦ (k.1 : ℤ)

/-- Information exponents `β_I = (0, K, ..., (L - 1)K)` for `\mathsf{GASP}_r`. -/
@[expose] def gaspBetaI (K L : ℕ) : Fin L → ℤ :=
  fun ℓ ↦ (K : ℤ) * (ℓ.1 : ℤ)

/-- Random exponents `β_R = (KL, KL + 1, ..., KL + T - 1)` for `\mathsf{GASP}_r`. -/
@[expose] def gaspBetaR (K L T : ℕ) : Fin T → ℤ :=
  fun t ↦ (K * L : ℤ) + (t.1 : ℤ)

/-- Random exponents `α_R` for `\mathsf{GASP}_r`: the first `T` entries of
`KL + ((u - 1)K + j)` (`u ≥ 1, 0 ≤ j < r`), i.e., `KL + (t / r) * K + (t % r)`. -/
@[expose] def gaspAlphaR (K L T r : ℕ) : Fin T → ℤ :=
  fun t ↦ (K * L : ℤ) + ((t.1 / r : ℕ) : ℤ) * (K : ℤ) + ((t.1 % r : ℕ) : ℤ)

/-- Evaluation lemma for `gaspAlphaI`. -/
@[simp]
theorem gaspAlphaI_apply (K : ℕ) (k : Fin K) : gaspAlphaI K k = (k.1 : ℤ) :=
  rfl

/-- Evaluation lemma for `gaspBetaI`. -/
@[simp]
theorem gaspBetaI_apply (K L : ℕ) (ℓ : Fin L) : gaspBetaI K L ℓ = (K : ℤ) * (ℓ.1 : ℤ) :=
  rfl

/-- Evaluation lemma for `gaspBetaR`. -/
@[simp]
theorem gaspBetaR_apply (K L T : ℕ) (t : Fin T) :
    gaspBetaR K L T t = (K * L : ℤ) + (t.1 : ℤ) :=
  rfl

/-- Evaluation lemma for `gaspAlphaR`. -/
@[simp]
theorem gaspAlphaR_apply (K L T r : ℕ) (t : Fin T) :
    gaspAlphaR K L T r t = (K * L : ℤ) + ((t.1 / r : ℕ) : ℤ) * (K : ℤ) + ((t.1 % r : ℕ) : ℤ) :=
  rfl

/-- Number of servers `N_r^{pre}` required by `\mathsf{GASP}_r` in the precomputation setting. -/
@[expose] def gaspPrecompServers (K L T r : ℕ) : ℕ :=
  precompServerCount (gaspAlphaI K) (gaspAlphaR K L T r) (gaspBetaI K L) (gaspBetaR K L T)

/-- Unfolding lemma for `gaspPrecompServers`. -/
theorem gaspPrecompServers_def (K L T r : ℕ) :
    gaspPrecompServers K L T r =
      precompServerCount (gaspAlphaI K) (gaspAlphaR K L T r) (gaspBetaI K L) (gaspBetaR K L T) :=
  rfl

/-- Number of servers `N_r` required by `\mathsf{GASP}_r` without precomputation. -/
@[expose] def gaspNoPrecompServers (K L T r : ℕ) : ℕ :=
  serverCount (gaspAlphaI K) (gaspAlphaR K L T r) (gaspBetaI K L) (gaspBetaR K L T)

/-- Unfolding lemma for `gaspNoPrecompServers`. -/
theorem gaspNoPrecompServers_def (K L T r : ℕ) :
    gaspNoPrecompServers K L T r =
      serverCount (gaspAlphaI K) (gaspAlphaR K L T r) (gaspBetaI K L) (gaspBetaR K L T) :=
  rfl

/-- Symmetrized server count `\widehat{N}_r^{pre}(K, L, T) = min(N_r^{pre}(K, L, T),
N_r^{pre}(L, K, T))` obtained by optionally transposing `A` and `B`. -/
@[expose] def symmGaspPrecompServers (K L T r : ℕ) : ℕ :=
  min (gaspPrecompServers K L T r) (gaspPrecompServers L K T r)

/-- Unfolding lemma for `symmGaspPrecompServers`. -/
theorem symmGaspPrecompServers_def (K L T r : ℕ) :
    symmGaspPrecompServers K L T r =
      min (gaspPrecompServers K L T r) (gaspPrecompServers L K T r) :=
  rfl

/-- For every `K, L, T : ℕ` and `1 ≤ r ≤ K`, the `\mathsf{GASP}_r` exponent sequences
satisfy all degree-table decodability and `T`-security conditions. -/
theorem gasp_isValidDegreeTable {K L T r : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K) :
    IsValidDegreeTable (gaspAlphaI K) (gaspAlphaR K L T r) (gaspBetaI K L) (gaspBetaR K L T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨k₁, ℓ₁⟩ ⟨k₂, ℓ₂⟩ hEq
    simp only [gaspAlphaI_apply, gaspBetaI_apply] at hEq
    have hk₁ : k₁.1 < K := k₁.2
    have hk₂ : k₂.1 < K := k₂.2
    have hNat : k₁.1 + K * ℓ₁.1 = k₂.1 + K * ℓ₂.1 := by exact_mod_cast hEq
    have hℓ_eq : ℓ₁.1 = ℓ₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : K * (ℓ₁.1 + 1) ≤ K * ℓ₂.1 := Nat.mul_le_mul_left K (by omega)
        nlinarith
      · have : K * (ℓ₂.1 + 1) ≤ K * ℓ₁.1 := Nat.mul_le_mul_left K (by omega)
        nlinarith
    have hk_eq : k₁.1 = k₂.1 := by nlinarith
    ext <;> assumption
  · rw [Finset.disjoint_left]
    intro z hz_red hz_other
    rcases mem_redBlockSet_iff.mp hz_red with ⟨k, ℓ, rfl⟩
    simp only [gaspAlphaI_apply, gaspBetaI_apply] at hz_other
    have hk : k.1 < K := k.2
    have hℓ : ℓ.1 < L := ℓ.2
    have hz_lt : (k.1 : ℤ) + (K : ℤ) * (ℓ.1 : ℤ) < (K * L : ℤ) := by
      have : k.1 + K * ℓ.1 < K * L := by
        calc
          k.1 + K * ℓ.1 < K + K * ℓ.1 := by omega
          _ = K * (ℓ.1 + 1) := by ring
          _ ≤ K * L := Nat.mul_le_mul_left K (by omega)
      exact_mod_cast this
    have hKL0 : (0 : ℤ) ≤ (K : ℤ) * (L : ℤ) := by positivity
    rcases Finset.mem_union.mp hz_other with hz_bg | hz_pc
    · rcases Finset.mem_union.mp hz_bg with hz_b | hz_g
      · rcases mem_blueBlockSet_iff.mp hz_b with ⟨k', t, hEq⟩
        simp only [gaspAlphaI_apply, gaspBetaR_apply] at hEq
        omega
      · rcases mem_greenBlockSet_iff.mp hz_g with ⟨t, ℓ', hEq⟩
        simp only [gaspAlphaR_apply, gaspBetaI_apply] at hEq
        have hnonneg : (0 : ℤ) ≤ ((t.1 / r : ℕ) : ℤ) * (K : ℤ) + ((t.1 % r : ℕ) : ℤ) := by
          positivity
        have hnonneg₂ : (0 : ℤ) ≤ (K : ℤ) * (ℓ'.1 : ℤ) := by positivity
        omega
    · rcases mem_precompCornerSet_iff.mp hz_pc with ⟨t, t', hEq⟩
      simp only [gaspAlphaR_apply, gaspBetaR_apply] at hEq
      have hnonneg : (0 : ℤ) ≤ ((t.1 / r : ℕ) : ℤ) * (K : ℤ) + ((t.1 % r : ℕ) : ℤ) := by
        positivity
      have ht'0 : (0 : ℤ) ≤ (t'.1 : ℤ) := Int.natCast_nonneg t'.1
      omega
  · intro t₁ t₂ hEq
    simp only [gaspAlphaR_apply] at hEq
    have hmod₁ : t₁.1 % r < K := lt_of_lt_of_le (Nat.mod_lt t₁.1 (by omega)) hrK
    have hmod₂ : t₂.1 % r < K := lt_of_lt_of_le (Nat.mod_lt t₂.1 (by omega)) hrK
    have hNat : t₁.1 / r * K + t₁.1 % r = t₂.1 / r * K + t₂.1 % r := by
      have hZ : (K * L : ℤ) + ((t₁.1 / r * K + t₁.1 % r : ℕ) : ℤ) =
          (K * L : ℤ) + ((t₂.1 / r * K + t₂.1 % r : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, ← add_assoc]
        exact hEq
      exact_mod_cast (add_left_cancel hZ)
    have hdiv : t₁.1 / r = t₂.1 / r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : (t₁.1 / r + 1) * K ≤ (t₂.1 / r) * K := Nat.mul_le_mul_right K (by omega)
        have hexp : (t₁.1 / r + 1) * K = t₁.1 / r * K + K := by ring
        omega
      · have hmul : (t₂.1 / r + 1) * K ≤ (t₁.1 / r) * K := Nat.mul_le_mul_right K (by omega)
        have hexp : (t₂.1 / r + 1) * K = t₂.1 / r * K + K := by ring
        omega
    have hmod : t₁.1 % r = t₂.1 % r := by
      rw [hdiv] at hNat
      omega
    ext
    have h1 := Nat.div_add_mod t₁.1 r
    have h2 := Nat.div_add_mod t₂.1 r
    rw [hdiv] at h1
    omega
  · intro t₁ t₂ hEq
    simp only [gaspBetaR_apply] at hEq
    ext
    omega

/-- Motivating example (`K = L = T = 4`, Section 2.3): without precomputation, `\mathsf{GASP}_1`
requires `N_1 = 41` servers and `\mathsf{GASP}_2` requires `N_2 = 36` servers. -/
theorem example_KLT4_noPrecomp :
    gaspNoPrecompServers 4 4 4 1 = 41 ∧ gaspNoPrecompServers 4 4 4 2 = 36 := by
  decide

end Papers.arxiv_2405_06121
