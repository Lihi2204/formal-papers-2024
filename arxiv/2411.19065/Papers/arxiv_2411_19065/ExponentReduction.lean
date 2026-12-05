module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Fidalgo-Díaz, Umberto
   Martínez-Peñas, "Distributed matrix multiplication with straggler tolerance over very small
   field", arXiv:2411.19065 (v1), https://arxiv.org/abs/2411.19065. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19065/README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Block-Matrix Assembly, Exponent Reduction, and Combinatorial Footprints

This module formalizes the block-matrix partitioning identities (Eq. (1) of Section 3 and the
unnumbered Matdot block display of Section 4), exponent reduction $(a)_q$, $q$-reduced and
classical Minkowski sums, point and set footprints $\mathrm{FB}(S)$, recovery thresholds, and
hyperbolic sets $\mathrm{Hyp}_q(F, \ell)$ from Adrián Fidalgo-Díaz and Umberto Martínez-Peñas,
*Distributed matrix multiplication with straggler tolerance over very small fields*
(`arXiv:2411.19065v1`).

## Main declarations

* `Papers.arxiv_2411_19065.fromRowBlocks`, `Papers.arxiv_2411_19065.fromColBlocks`,
  `Papers.arxiv_2411_19065.fromRowBlocks_mul_fromColBlocks_block`,
  `Papers.arxiv_2411_19065.fromColBlocks_mul_fromRowBlocks`:
  block-matrix row and column assembly and the block multiplication formulas of Sections 3 and 4.
* `Papers.arxiv_2411_19065.reduceExp`, `Papers.arxiv_2411_19065.reduceExpVec`,
  `Papers.arxiv_2411_19065.pow_reduceExp_eq`,
  `Papers.arxiv_2411_19065.monomialFun_add_eq_monomialFun_reduceExpVec`,
  `Papers.arxiv_2411_19065.monomialFun_mul_eq_monomialFun_reduceExpVec`:
  exponent reduction $(a)_q$, coordinatewise extension, and monomial reduction over finite fields.
* `Papers.arxiv_2411_19065.minkowskiSumMod`, `Papers.arxiv_2411_19065.minkowskiSum`,
  `Papers.arxiv_2411_19065.pointFootprint`, `Papers.arxiv_2411_19065.setFootprint`,
  `Papers.arxiv_2411_19065.recoveryThreshold`, `Papers.arxiv_2411_19065.hyperbolicSet`:
  reduced and unreduced Minkowski sums, footprints, recovery thresholds, and hyperbolic sets.

## Source correspondence

* Section 3 (`\label{section:polynomial}`, lines 117–210) and Section 4
  (lines 455–470).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2411_19065

/-! ### Part 1. Block-matrix assembly and multiplication identities -/

/-- Assemble $m$ horizontal row blocks $A_i \in F^{r' \times s}$ vertically into a single matrix
of dimensions $(m r') \times s$ via `finProdFinEquiv : Fin m × Fin r' ≃ Fin (m * r')`. -/
def fromRowBlocks {F : Type*} {m r' s : ℕ} (A : Fin m → Matrix (Fin r') (Fin s) F) :
    Matrix (Fin (m * r')) (Fin s) F :=
  Matrix.of fun u c ↦ let p := finProdFinEquiv.symm u; A p.1 p.2 c

/-- Definitional formula for `fromRowBlocks`. -/
theorem fromRowBlocks_def {F : Type*} {m r' s : ℕ} (A : Fin m → Matrix (Fin r') (Fin s) F) :
    fromRowBlocks A = Matrix.of fun u c ↦ let p := finProdFinEquiv.symm u; A p.1 p.2 c :=
  (rfl)

/-- Entry evaluation of `fromRowBlocks` at block `(i, u)`. -/
@[simp, grind =]
theorem fromRowBlocks_apply {F : Type*} {m r' s : ℕ} (A : Fin m → Matrix (Fin r') (Fin s) F)
    (i : Fin m) (u : Fin r') (c : Fin s) :
    fromRowBlocks A (finProdFinEquiv (i, u)) c = A i u c := by
  simp only [fromRowBlocks, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Assemble $n$ vertical column blocks $B_j \in F^{s \times t'}$ horizontally into a single matrix
of dimensions $s \times (n t')$ via `finProdFinEquiv : Fin n × Fin t' ≃ Fin (n * t')`. -/
def fromColBlocks {F : Type*} {n s t' : ℕ} (B : Fin n → Matrix (Fin s) (Fin t') F) :
    Matrix (Fin s) (Fin (n * t')) F :=
  Matrix.of fun r v ↦ let q := finProdFinEquiv.symm v; B q.1 r q.2

/-- Definitional formula for `fromColBlocks`. -/
theorem fromColBlocks_def {F : Type*} {n s t' : ℕ} (B : Fin n → Matrix (Fin s) (Fin t') F) :
    fromColBlocks B = Matrix.of fun r v ↦ let q := finProdFinEquiv.symm v; B q.1 r q.2 :=
  (rfl)

/-- Entry evaluation of `fromColBlocks` at block `(j, v)`. -/
@[simp, grind =]
theorem fromColBlocks_apply {F : Type*} {n s t' : ℕ} (B : Fin n → Matrix (Fin s) (Fin t') F)
    (j : Fin n) (r : Fin s) (v : Fin t') :
    fromColBlocks B r (finProdFinEquiv (j, v)) = B j r v := by
  simp only [fromColBlocks, Matrix.of_apply, Equiv.symm_apply_apply]

/-- **Section 3 Block Multiplication Identity**: the
$(i, j)$-th block of `fromRowBlocks A * fromColBlocks B` equals $A_i B_j$. -/
theorem fromRowBlocks_mul_fromColBlocks_block {F : Type*} [CommSemiring F] {m n r' s t' : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (B : Fin n → Matrix (Fin s) (Fin t') F)
    (i : Fin m) (j : Fin n) :
    (fromRowBlocks A * fromColBlocks B).submatrix
        (fun u : Fin r' ↦ finProdFinEquiv (i, u)) (fun v : Fin t' ↦ finProdFinEquiv (j, v)) =
      A i * B j := by
  ext u v
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

/-- Entrywise formulation of `fromRowBlocks_mul_fromColBlocks_block`. -/
theorem fromRowBlocks_mul_fromColBlocks_apply {F : Type*} [CommSemiring F] {m n r' s t' : ℕ}
    (A : Fin m → Matrix (Fin r') (Fin s) F) (B : Fin n → Matrix (Fin s) (Fin t') F)
    (i : Fin m) (u : Fin r') (j : Fin n) (v : Fin t') :
    (fromRowBlocks A * fromColBlocks B) (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      (A i * B j) u v :=
  congrArg (fun M ↦ M u v) (fromRowBlocks_mul_fromColBlocks_block A B i j)

/-- **Section 4 Matdot Block Multiplication Identity**: multiplying column blocks $A = (A_1 \cdots
A_m)$ by row blocks $B = (B_1^T \cdots B_m^T)^T$ yields $\sum_{i=1}^m A_i B_i$. -/
theorem fromColBlocks_mul_fromRowBlocks {F : Type*} [CommSemiring F] {m r s' t : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin s') F) (B : Fin m → Matrix (Fin s') (Fin t) F) :
    fromColBlocks A * fromRowBlocks B = ∑ i : Fin m, A i * B i := by
  ext u v
  rw [Matrix.mul_apply, Matrix.sum_apply,
    ← Equiv.sum_comp finProdFinEquiv (fun x ↦ fromColBlocks A u x * fromRowBlocks B x v),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-! ### Part 2. Exponent reduction $(a)_q$ and coordinatewise extension -/

/-- Finite-field exponent reduction $(a)_q$, defined by $(a)_q = a$ for $a < q$ and
$(a)_q = (a \bmod q) + 1$ for $a \ge q$. For $a \in \{0, \ldots, 2q - 2\}$ and $q = |F|$, this is
the unique exponent in $\{0, \ldots, q - 1\}$ satisfying $x^{(a)_q} = x^a$ for all $x \in F$. -/
def reduceExp (q a : ℕ) : ℕ := if a < q then a else a % q + 1

/-- Definitional formula for `reduceExp`. -/
theorem reduceExp_def (q a : ℕ) : reduceExp q a = if a < q then a else a % q + 1 := (rfl)

/-- When $a < q$, exponent reduction leaves $a$ unchanged. -/
@[simp, grind =]
theorem reduceExp_of_lt {q a : ℕ} (ha : a < q) : reduceExp q a = a := by
  unfold reduceExp; split_ifs; rfl

/-- When $q \le a$, `reduceExp q a` equals `a % q + 1`. -/
theorem reduceExp_of_ge {q a : ℕ} (ha : q ≤ a) : reduceExp q a = a % q + 1 := by
  unfold reduceExp; have : ¬ a < q := not_lt_of_ge ha; split_ifs; rfl

/-- For $2 \le q$ and $q \le a < 2q - 1$, `reduceExp q a` equals $a - (q - 1)$. -/
theorem reduceExp_eq_sub {q a : ℕ} (hq : 2 ≤ q) (ha1 : q ≤ a) (ha2 : a < 2 * q - 1) :
    reduceExp q a = a - (q - 1) := by
  rw [reduceExp_of_ge ha1, Nat.mod_eq_sub_mod ha1, Nat.mod_eq_of_lt (by omega)]; omega

/-- For $2 \le q$ and $a < 2q - 1$, `reduceExp q a` lies strictly below $q$. -/
theorem reduceExp_lt {q a : ℕ} (hq : 2 ≤ q) (ha : a < 2 * q - 1) : reduceExp q a < q := by
  by_cases hlt : a < q
  · rw [reduceExp_of_lt hlt]; exact hlt
  · rw [reduceExp_eq_sub hq (le_of_not_gt hlt) ha]; omega

/-- For $2 \le q$ and $a, b < q$, the reduced sum `reduceExp q (a + b)` lies strictly below $q$. -/
theorem reduceExp_add_lt {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (ha : a < q) (hb : b < q) :
    reduceExp q (a + b) < q := reduceExp_lt hq (by omega)

/-- Over a finite field $F$, $x^{(a)_{|F|}} = x^a$ for every $x \in F$ and $a < 2|F| - 1$. -/
theorem pow_reduceExp_eq {F : Type*} [Field F] [Fintype F] (x : F) {a : ℕ}
    (ha : a < 2 * Fintype.card F - 1) : x ^ reduceExp (Fintype.card F) a = x ^ a := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hlt : a < Fintype.card F
  · rw [reduceExp_of_lt hlt]
  · have hge : Fintype.card F ≤ a := le_of_not_gt hlt
    rw [reduceExp_eq_sub hq hge ha]
    have hsplit : a = (a - Fintype.card F) + Fintype.card F := by omega
    have hsub : a - (Fintype.card F - 1) = (a - Fintype.card F) + 1 := by omega
    conv_rhs => rw [hsplit, pow_add, FiniteField.pow_card, ← pow_succ]
    rw [hsub]

/-- If `reduceExp q x = 0`, then `x = 0`. -/
theorem eq_zero_of_reduceExp_eq_zero {q x : ℕ} (h : reduceExp q x = 0) : x = 0 := by
  rw [reduceExp_def] at h; split_ifs at h; exact h

/-- Coordinatewise extension of `reduceExp` to exponent tuples in $\mathbb{N}^\ell$. -/
def reduceExpVec (q : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) : Fin ℓ → ℕ := fun i ↦ reduceExp q (a i)

/-- Definitional formula for `reduceExpVec`. -/
theorem reduceExpVec_def (q : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) :
    reduceExpVec q a = fun i ↦ reduceExp q (a i) := (rfl)

/-- Coordinate evaluation of `reduceExpVec`. -/
@[simp, grind =]
theorem reduceExpVec_apply (q : ℕ) {ℓ : ℕ} (a : Fin ℓ → ℕ) (i : Fin ℓ) :
    reduceExpVec q a i = reduceExp q (a i) := (rfl)

/-- `reduceExpVec q` fixes any tuple in `TauCeti.reducedExponents q ℓ`. -/
@[simp]
theorem reduceExpVec_of_mem_reducedExponents {q ℓ : ℕ} {a : Fin ℓ → ℕ}
    (ha : a ∈ TauCeti.reducedExponents q ℓ) : reduceExpVec q a = a := by
  ext i; exact reduceExp_of_lt (TauCeti.mem_reducedExponents_iff.mp ha i)

/-- For $2 \le q$ and $a, b \in \mathbb{N}_{<q}^\ell$, the reduced sum $(a + b)_q$ lies in
$\mathbb{N}_{<q}^\ell$. -/
theorem reduceExpVec_add_mem_reducedExponents {q ℓ : ℕ} (hq : 2 ≤ q) {a b : Fin ℓ → ℕ}
    (ha : a ∈ TauCeti.reducedExponents q ℓ) (hb : b ∈ TauCeti.reducedExponents q ℓ) :
    reduceExpVec q (a + b) ∈ TauCeti.reducedExponents q ℓ := by
  rw [TauCeti.mem_reducedExponents_iff]; intro i
  exact reduceExp_add_lt hq (TauCeti.mem_reducedExponents_iff.mp ha i)
    (TauCeti.mem_reducedExponents_iff.mp hb i)

/-- When $a_i + b_i < q$ for every coordinate $i$, $(a + b)_q = a + b$. -/
theorem reduceExpVec_add_eq_add {q ℓ : ℕ} {a b : Fin ℓ → ℕ} (h : ∀ i, a i + b i < q) :
    reduceExpVec q (a + b) = a + b := by ext i; exact reduceExp_of_lt (h i)

/-! ### Part 3. Monomial function reduction over a finite field -/

/-- Over a finite field $F$, the monomial function of $a + b$ coincides with the monomial function
of the reduced exponent tuple $(a + b)_{|F|}$ for all $a, b \in \mathbb{N}_{<|F|}^\ell$. -/
theorem monomialFun_add_eq_monomialFun_reduceExpVec {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    {a b : Fin ℓ → ℕ} (ha : a ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : b ∈ TauCeti.reducedExponents (Fintype.card F) ℓ) :
    TauCeti.monomialFun F (a + b) =
      TauCeti.monomialFun F (reduceExpVec (Fintype.card F) (a + b)) := by
  ext x; simp only [TauCeti.monomialFun_apply, reduceExpVec_apply, Pi.add_apply]
  refine Finset.prod_congr rfl fun i _ ↦ (pow_reduceExp_eq (x i) ?_).symm
  have hai := TauCeti.mem_reducedExponents_iff.mp ha i
  have hbi := TauCeti.mem_reducedExponents_iff.mp hb i; omega

/-- Over a finite field $F$, the product of two reduced monomial functions $x^a$ and $x^b$
coincides with the reduced monomial function $x^{(a + b)_{|F|}}$. -/
theorem monomialFun_mul_eq_monomialFun_reduceExpVec {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    {a b : Fin ℓ → ℕ} (ha : a ∈ TauCeti.reducedExponents (Fintype.card F) ℓ)
    (hb : b ∈ TauCeti.reducedExponents (Fintype.card F) ℓ) :
    TauCeti.monomialFun F a * TauCeti.monomialFun F b =
      TauCeti.monomialFun F (reduceExpVec (Fintype.card F) (a + b)) := by
  rw [← TauCeti.monomialFun_add, monomialFun_add_eq_monomialFun_reduceExpVec ha hb]

/-! ### Part 4. Reduced and classical Minkowski sums -/

/-- The $q$-reduced Minkowski sum $D_A +_q D_B = \{(a + b)_q \mid a \in D_A,\, b \in D_B\}$. -/
def minkowskiSumMod (q : ℕ) {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) : Finset (Fin ℓ → ℕ) :=
  (DA ×ˢ DB).image (fun p ↦ reduceExpVec q (p.1 + p.2))

/-- Definitional formula for `minkowskiSumMod`. -/
theorem minkowskiSumMod_def (q : ℕ) {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) :
    minkowskiSumMod q DA DB = (DA ×ˢ DB).image (fun p ↦ reduceExpVec q (p.1 + p.2)) := (rfl)

/-- The classical Minkowski sum $D_A + D_B = \{a + b \mid a \in D_A,\, b \in D_B\}$. -/
def minkowskiSum {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) : Finset (Fin ℓ → ℕ) :=
  (DA ×ˢ DB).image (fun p ↦ p.1 + p.2)

/-- Definitional formula for `minkowskiSum`. -/
theorem minkowskiSum_def {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) :
    minkowskiSum DA DB = (DA ×ˢ DB).image (fun p ↦ p.1 + p.2) := (rfl)

/-- Membership in `minkowskiSumMod q DA DB`. -/
@[simp, grind =]
theorem mem_minkowskiSumMod_iff {q ℓ : ℕ} {DA DB : Finset (Fin ℓ → ℕ)} {c : Fin ℓ → ℕ} :
    c ∈ minkowskiSumMod q DA DB ↔ ∃ a ∈ DA, ∃ b ∈ DB, reduceExpVec q (a + b) = c := by
  simp only [minkowskiSumMod, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Membership in `minkowskiSum DA DB`. -/
@[simp, grind =]
theorem mem_minkowskiSum_iff {ℓ : ℕ} {DA DB : Finset (Fin ℓ → ℕ)} {c : Fin ℓ → ℕ} :
    c ∈ minkowskiSum DA DB ↔ ∃ a ∈ DA, ∃ b ∈ DB, a + b = c := by
  simp only [minkowskiSum, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩, fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- For $2 \le q$ and $D_A, D_B \subseteq \mathbb{N}_{<q}^\ell$, the $q$-reduced Minkowski sum
$D_A +_q D_B$ is contained in $\mathbb{N}_{<q}^\ell$. -/
theorem minkowskiSumMod_subset_reducedExponents {q ℓ : ℕ} (hq : 2 ≤ q)
    {DA DB : Finset (Fin ℓ → ℕ)} (hA : DA ⊆ TauCeti.reducedExponents q ℓ)
    (hB : DB ⊆ TauCeti.reducedExponents q ℓ) :
    minkowskiSumMod q DA DB ⊆ TauCeti.reducedExponents q ℓ := by
  intro c hc; rcases mem_minkowskiSumMod_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
  exact reduceExpVec_add_mem_reducedExponents hq (hA ha) (hB hb)

/-- When $a_i + b_i < q$ for all $a \in D_A$, $b \in D_B$, and $i \in \mathrm{Fin}\, \ell$,
the $q$-reduced Minkowski sum $D_A +_q D_B$ coincides with the classical Minkowski sum
$D_A + D_B$. -/
theorem minkowskiSumMod_eq_minkowskiSum {q ℓ : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    (h : ∀ a ∈ DA, ∀ b ∈ DB, ∀ i, a i + b i < q) :
    minkowskiSumMod q DA DB = minkowskiSum DA DB := by
  rw [minkowskiSumMod_def, minkowskiSum_def]; refine Finset.image_congr fun p hp ↦ ?_
  rcases Finset.mem_product.mp hp with ⟨ha, hb⟩; exact reduceExpVec_add_eq_add (h p.1 ha p.2 hb)

/-- Conversely, when $2 \le q$ and $D_A, D_B \subseteq \mathbb{N}_{<q}^\ell$, equality
$D_A +_q D_B = D_A + D_B$ forces $a_i + b_i < q$ for all $a \in D_A$, $b \in D_B$, and $i$. -/
theorem add_lt_of_minkowskiSumMod_eq_minkowskiSum {q ℓ : ℕ} (hq : 2 ≤ q)
    {DA DB : Finset (Fin ℓ → ℕ)} (hA : DA ⊆ TauCeti.reducedExponents q ℓ)
    (hB : DB ⊆ TauCeti.reducedExponents q ℓ)
    (heq : minkowskiSumMod q DA DB = minkowskiSum DA DB) :
    ∀ a ∈ DA, ∀ b ∈ DB, ∀ i : Fin ℓ, a i + b i < q := by
  intro a ha b hb i
  have hmem : a + b ∈ minkowskiSumMod q DA DB := by
    rw [heq]; exact mem_minkowskiSum_iff.mpr ⟨a, ha, b, hb, rfl⟩
  exact TauCeti.mem_reducedExponents_iff.mp
    (minkowskiSumMod_subset_reducedExponents hq hA hB hmem) i

/-- The $q$-reduced Minkowski sum of two nonempty finsets is nonempty. -/
theorem minkowskiSumMod_nonempty {q ℓ : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    (hA : DA.Nonempty) (hB : DB.Nonempty) : (minkowskiSumMod q DA DB).Nonempty :=
  (hA.product hB).image _

/-- The classical Minkowski sum of two nonempty finsets is nonempty. -/
theorem minkowskiSum_nonempty {ℓ : ℕ} {DA DB : Finset (Fin ℓ → ℕ)}
    (hA : DA.Nonempty) (hB : DB.Nonempty) : (minkowskiSum DA DB).Nonempty :=
  (hA.product hB).image _

/-- The cardinality of $D_A +_q D_B$ is at most $|D_A| \cdot |D_B|$. -/
theorem card_minkowskiSumMod_le_mul (q : ℕ) {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) :
    #(minkowskiSumMod q DA DB) ≤ #DA * #DB :=
  Finset.card_image_le.trans (by rw [Finset.card_product])

/-- The cardinality of $D_A + D_B$ is at most $|D_A| \cdot |D_B|$. -/
theorem card_minkowskiSum_le_mul {ℓ : ℕ} (DA DB : Finset (Fin ℓ → ℕ)) :
    #(minkowskiSum DA DB) ≤ #DA * #DB :=
  Finset.card_image_le.trans (by rw [Finset.card_product])

/-! ### Part 5. Point footprint, set footprint $\mathrm{FB}$, recovery threshold, and
hyperbolic sets -/

/-- The point footprint $\prod_{i=1}^\ell (q - c_i)$ of an exponent tuple
$c \in \mathbb{N}^\ell$. -/
def pointFootprint (q : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) : ℕ := ∏ i : Fin ℓ, (q - c i)

/-- Definitional formula for `pointFootprint`. -/
theorem pointFootprint_def (q : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    pointFootprint q c = ∏ i : Fin ℓ, (q - c i) := (rfl)

/-- At the zero exponent tuple, `pointFootprint q 0` equals $q^\ell$. -/
@[simp]
theorem pointFootprint_zero (q ℓ : ℕ) : pointFootprint q (0 : Fin ℓ → ℕ) = q ^ ℓ := by
  simp [pointFootprint]

/-- The set footprint $\mathrm{FB}(S) = \min_{c \in S} \prod_{i=1}^\ell (q - c_i)$ of a finite
set of exponent tuples $S \subseteq \mathbb{N}^\ell$ (with $\mathrm{FB}(\emptyset) = 0$). -/
def setFootprint (q : ℕ) {ℓ : ℕ} (S : Finset (Fin ℓ → ℕ)) : ℕ :=
  if h : S.Nonempty then S.inf' h (pointFootprint q) else 0

/-- Definitional formula for `setFootprint`. -/
theorem setFootprint_def (q : ℕ) {ℓ : ℕ} (S : Finset (Fin ℓ → ℕ)) :
    setFootprint q S = if h : S.Nonempty then S.inf' h (pointFootprint q) else 0 := (rfl)

/-- For a nonempty finset $S$, `setFootprint q S` is the infimum `S.inf' hS (pointFootprint q)`. -/
theorem setFootprint_of_nonempty {q ℓ : ℕ} {S : Finset (Fin ℓ → ℕ)} (hS : S.Nonempty) :
    setFootprint q S = S.inf' hS (pointFootprint q) := by unfold setFootprint; split_ifs; rfl

/-- The footprint of the empty finset is `0`. -/
@[simp]
theorem setFootprint_empty (q ℓ : ℕ) : setFootprint q (∅ : Finset (Fin ℓ → ℕ)) = 0 := by
  simp [setFootprint]

/-- The footprint of a singleton `{c}` is `pointFootprint q c`. -/
@[simp]
theorem setFootprint_singleton (q : ℕ) {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    setFootprint q ({c} : Finset (Fin ℓ → ℕ)) = pointFootprint q c := by
  rw [setFootprint_of_nonempty (Finset.singleton_nonempty c), Finset.inf'_singleton]

/-- For every $c \in S$, `setFootprint q S ≤ pointFootprint q c`. -/
theorem setFootprint_le_pointFootprint {q ℓ : ℕ} {S : Finset (Fin ℓ → ℕ)} {c : Fin ℓ → ℕ}
    (hc : c ∈ S) : setFootprint q S ≤ pointFootprint q c := by
  rw [setFootprint_of_nonempty ⟨c, hc⟩]; exact Finset.inf'_le (pointFootprint q) hc

/-- For a nonempty finset $S$, $F \le \mathrm{FB}(S)$ if and only if $F \le \prod_{i=1}^\ell
(q - c_i)$ for all $c \in S$. -/
theorem le_setFootprint_iff {q ℓ F : ℕ} {S : Finset (Fin ℓ → ℕ)} (hS : S.Nonempty) :
    F ≤ setFootprint q S ↔ ∀ c ∈ S, F ≤ pointFootprint q c := by
  rw [setFootprint_of_nonempty hS, Finset.le_inf'_iff]

/-- Set footprint is antitone with respect to inclusion on nonempty finsets: if
$\emptyset \neq S \subseteq T$, then $\mathrm{FB}(T) \le \mathrm{FB}(S)$. -/
theorem setFootprint_anti {q ℓ : ℕ} {S T : Finset (Fin ℓ → ℕ)} (hS : S.Nonempty) (hST : S ⊆ T) :
    setFootprint q T ≤ setFootprint q S := by
  rw [le_setFootprint_iff hS]; intro c hc; exact setFootprint_le_pointFootprint (hST hc)

/-- For any exponent tuple $c \in \mathbb{N}^\ell$, `pointFootprint q c ≤ q ^ ℓ`. -/
theorem pointFootprint_le_pow {q ℓ : ℕ} (c : Fin ℓ → ℕ) : pointFootprint q c ≤ q ^ ℓ :=
  (Finset.prod_le_prod fun _ _ ↦ Nat.sub_le _ _).trans_eq (by simp)

/-- For any nonempty subset $S \subseteq \mathbb{N}_{<q}^\ell$, `1 ≤ setFootprint q S`. -/
theorem one_le_setFootprint_of_subset {q ℓ : ℕ} {S : Finset (Fin ℓ → ℕ)} (hS : S.Nonempty)
    (hSub : S ⊆ TauCeti.reducedExponents q ℓ) : 1 ≤ setFootprint q S := by
  rw [le_setFootprint_iff hS]
  intro c hc
  exact Finset.prod_pos fun i _ ↦
    Nat.sub_pos_of_lt (TauCeti.mem_reducedExponents_iff.mp (hSub hc) i)

/-- For any finset $S \subseteq \mathbb{N}^\ell$, `setFootprint q S ≤ q ^ ℓ`. -/
theorem setFootprint_le_pow {q ℓ : ℕ} (S : Finset (Fin ℓ → ℕ)) : setFootprint q S ≤ q ^ ℓ := by
  by_cases hS : S.Nonempty
  · obtain ⟨c, hc⟩ := hS; exact (setFootprint_le_pointFootprint hc).trans (pointFootprint_le_pow c)
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS; subst hemp; simp

/-- The recovery threshold $q^\ell - \mathrm{FB}(S) + 1$ associated to an exponent set $S \subseteq
\mathbb{N}_{<q}^\ell$. -/
def recoveryThreshold (q ℓ : ℕ) (S : Finset (Fin ℓ → ℕ)) : ℕ := q ^ ℓ - setFootprint q S + 1

/-- Definitional formula for `recoveryThreshold`. -/
theorem recoveryThreshold_def (q ℓ : ℕ) (S : Finset (Fin ℓ → ℕ)) :
    recoveryThreshold q ℓ S = q ^ ℓ - setFootprint q S + 1 := (rfl)

/-- The hyperbolic set $\mathrm{Hyp}_q(F, \ell) = \{a \in \mathbb{N}_{<q}^\ell \mid
\prod_{i=1}^\ell (q - a_i) \ge F\}$. -/
def hyperbolicSet (q F ℓ : ℕ) : Finset (Fin ℓ → ℕ) :=
  (TauCeti.reducedExponents q ℓ).filter (fun a ↦ F ≤ pointFootprint q a)

/-- Definitional formula for `hyperbolicSet`. -/
theorem hyperbolicSet_def (q F ℓ : ℕ) : hyperbolicSet q F ℓ =
    (TauCeti.reducedExponents q ℓ).filter (fun a ↦ F ≤ pointFootprint q a) := (rfl)

/-- Membership in `hyperbolicSet q F ℓ`. -/
@[simp, grind =]
theorem mem_hyperbolicSet_iff {q F ℓ : ℕ} {a : Fin ℓ → ℕ} :
    a ∈ hyperbolicSet q F ℓ ↔ a ∈ TauCeti.reducedExponents q ℓ ∧ F ≤ pointFootprint q a := by
  simp [hyperbolicSet]

/-- Every hyperbolic set $\mathrm{Hyp}_q(F, \ell)$ is a subset of `TauCeti.reducedExponents q ℓ`. -/
theorem hyperbolicSet_subset_reducedExponents (q F ℓ : ℕ) :
    hyperbolicSet q F ℓ ⊆ TauCeti.reducedExponents q ℓ := Finset.filter_subset _ _

/-- A nonempty subset $S \subseteq \mathbb{N}_{<q}^\ell$ is contained in $\mathrm{Hyp}_q(F, \ell)$
if and only if $F \le \mathrm{FB}(S)$. -/
theorem subset_hyperbolicSet_iff_le_setFootprint {q F ℓ : ℕ} {S : Finset (Fin ℓ → ℕ)}
    (hS : S.Nonempty) (hSub : S ⊆ TauCeti.reducedExponents q ℓ) :
    S ⊆ hyperbolicSet q F ℓ ↔ F ≤ setFootprint q S := by
  rw [le_setFootprint_iff hS]
  refine ⟨fun h c hc ↦ (mem_hyperbolicSet_iff.mp (h hc)).2,
    fun h c hc ↦ mem_hyperbolicSet_iff.mpr ⟨hSub hc, h c hc⟩⟩

/-- Any subset $S \subseteq \mathbb{N}_{<q}^\ell$ is contained in the hyperbolic set
$\mathrm{Hyp}_q(\mathrm{FB}(S), \ell)$. -/
theorem subset_hyperbolicSet_setFootprint {q ℓ : ℕ} {S : Finset (Fin ℓ → ℕ)}
    (hSub : S ⊆ TauCeti.reducedExponents q ℓ) :
    S ⊆ hyperbolicSet q (setFootprint q S) ℓ :=
  fun _ hc ↦ mem_hyperbolicSet_iff.mpr ⟨hSub hc, setFootprint_le_pointFootprint hc⟩

/-- For any subset $S \subseteq \mathbb{N}_{<q}^\ell$, $|S| \le |\mathrm{Hyp}_q(\mathrm{FB}(S),
\ell)|$. -/
theorem card_le_card_hyperbolicSet_setFootprint {q ℓ : ℕ} {S : Finset (Fin ℓ → ℕ)}
    (hSub : S ⊆ TauCeti.reducedExponents q ℓ) :
    #S ≤ #(hyperbolicSet q (setFootprint q S) ℓ) :=
  Finset.card_le_card (subset_hyperbolicSet_setFootprint hSub)

/-- Hyperbolic sets are antitone in the threshold parameter $F$: if $F_1 \le F_2$, then
$\mathrm{Hyp}_q(F_2, \ell) \subseteq \mathrm{Hyp}_q(F_1, \ell)$. -/
theorem hyperbolicSet_anti {q ℓ F₁ F₂ : ℕ} (h : F₁ ≤ F₂) :
    hyperbolicSet q F₂ ℓ ⊆ hyperbolicSet q F₁ ℓ := by
  intro a ha; rcases mem_hyperbolicSet_iff.mp ha with ⟨ha1, ha2⟩
  exact mem_hyperbolicSet_iff.mpr ⟨ha1, h.trans ha2⟩

/-- When $q^\ell < F$, the hyperbolic set $\mathrm{Hyp}_q(F, \ell)$ is empty. -/
theorem hyperbolicSet_eq_empty_of_gt {q ℓ F : ℕ} (hF : q ^ ℓ < F) :
    hyperbolicSet q F ℓ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
  have hle := (mem_hyperbolicSet_iff.mp ha).2.trans (pointFootprint_le_pow a); omega

/-- When $1 \le q$ and $F \le q^\ell$, the zero tuple belongs to $\mathrm{Hyp}_q(F, \ell)$. -/
theorem zero_mem_hyperbolicSet {q ℓ F : ℕ} (hq : 1 ≤ q) (hF : F ≤ q ^ ℓ) :
    (0 : Fin ℓ → ℕ) ∈ hyperbolicSet q F ℓ := by
  rw [mem_hyperbolicSet_iff, TauCeti.mem_reducedExponents_iff, pointFootprint_zero]
  exact ⟨fun _ ↦ hq, hF⟩

end Papers.arxiv_2411_19065
