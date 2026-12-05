module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Algebra.Lie.Generation
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Algebra.Lie.SpecialLinear.Diagonal

/-!
# Basic Definitions for Upper-Triangular $\mathfrak{sl}(n, \mathbb C)$

This module defines the standard upper-triangular basis elements $E_{ij}$, $H_{pq}$, $H_i$ of
$\mathfrak{sl}(n, \mathbb C)$, establishes their Lie bracket identities, and characterizes the
Borel subalgebra `upperSL`, its strictly upper-triangular nilpotent ideal `strictlyUpperSL`, and
its diagonal Cartan subalgebra `diagSL` together with their coordinate equivalences and dimensions.

## Main declarations

* `idxCast`, `idxSucc`, `upperPairs`, `IsTransClosed`: index helpers and upper-triangular pairs.
* `eMat`, `hMat`, `hSimple`, `eBasisSet`, `hBasisSet`, `hPrimeSet`: standard basis elements of
  upper-triangular $\mathfrak{sl}(n, \mathbb C)$.
* `lie_eMat_eMat_val`, `lie_eMat_hMat`, `lie_eMat_hSimple`, `lie_hSimple_hSimple`: Lie bracket
  identities.
* `upperSL`, `strictlyUpperSL`, `diagSL`: Borel, strictly upper-triangular, and diagonal
  subalgebras of $\mathfrak{sl}(n, \mathbb C)$.
* `diagPart`, `strictUpperPart`, `corootCoord`: diagonal/nilpotent decomposition and coroot
  coordinates, yielding exact dimensions `finrank_strictlyUpperSL`, `finrank_diagSL`, and
  `finrank_upperSL_eq`.

## Source correspondence

Corresponds to Section 1 (Notation) and Section 2.1 (equations `Lie 1`, `Lie 2`, `Lie 3`) of
`arXiv:2406.17833`.

## Formalization notes

In `arXiv:2406.17833`, Section 1 states $|E| + |H| = n(n+1)/2$; in $\mathfrak{sl}(n, \mathbb C)$,
$|H| = n - 1$, so the full upper-triangular regular subalgebra has dimension $n(n+1)/2 - 1$ for
$n \ge 1$ (`finrank_upperSL_eq`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Index helpers and strictly upper-triangular pairs -/

/-- Embed `i : Fin (n - 1)` into `Fin n` as the row index `i` (0-indexed). -/
def idxCast {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1, by omega⟩

/-- Embed `i : Fin (n - 1)` into `Fin n` as the shifted index `i + 1` (0-indexed). -/
def idxSucc {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1 + 1, by omega⟩

@[simp]
lemma idxCast_val {n : ℕ} (i : Fin (n - 1)) : (idxCast i).val = i.val := by rfl

@[simp]
lemma idxSucc_val {n : ℕ} (i : Fin (n - 1)) : (idxSucc i).val = i.val + 1 := by rfl

lemma idxCast_lt_idxSucc {n : ℕ} (i : Fin (n - 1)) : idxCast i < idxSucc i := by
  simp [Fin.lt_def]

lemma idxCast_ne_idxSucc {n : ℕ} (i : Fin (n - 1)) : idxCast i ≠ idxSucc i :=
  ne_of_lt (idxCast_lt_idxSucc i)

lemma idxCast_injective {n : ℕ} : Function.Injective (@idxCast n) := by
  intro a b h
  exact Fin.ext (by simpa using congrArg Fin.val h)

lemma idxSucc_injective {n : ℕ} : Function.Injective (@idxSucc n) := by
  intro a b h
  have hval : a.val + 1 = b.val + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- The finite set of all strictly upper-triangular index pairs `(i, j)` with `i < j`. -/
def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

lemma upperPairs_def (n : ℕ) :
    upperPairs n = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by rfl

@[simp]
lemma mem_upperPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperPairs n ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- The number of strictly upper-triangular index pairs in an `n × n` matrix is `n(n - 1)/2`. -/
theorem card_upperPairs (n : ℕ) : (upperPairs n).card = n * (n - 1) / 2 := by
  have h1 : (upperPairs n).card =
      ∑ j : Fin n, ((Finset.univ.filter (fun i : Fin n ↦ i < j)).image (·, j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (congrArg Prod.snd h2).symm
  have h2 : ∀ j : Fin n,
      ((Finset.univ.filter (fun i : Fin n ↦ i < j)).image (·, j)).card = j.val := by
    intro j
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1)]
    have heq : (Finset.univ.filter (fun i : Fin n ↦ i < j)).card =
        (Finset.range j.val).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
        exact Finset.mem_range.mpr hi
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, lt_trans hk j.isLt⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    rw [heq, Finset.card_range]
  rw [h1]
  simp_rw [h2]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

/-- A set of index pairs is transitively closed if `(i, k) ∈ S` and `(k, j) ∈ S` imply
`(i, j) ∈ S`. -/
def IsTransClosed {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ i k j : Fin n, (i, k) ∈ S → (k, j) ∈ S → (i, j) ∈ S

lemma isTransClosed_def {n : ℕ} (S : Finset (Fin n × Fin n)) :
    IsTransClosed S = ∀ i k j : Fin n, (i, k) ∈ S → (k, j) ∈ S → (i, j) ∈ S := by rfl

lemma isTransClosed_upperPairs (n : ℕ) : IsTransClosed (upperPairs n) := by
  intro i k j hik hkj
  rw [mem_upperPairs_iff] at hik hkj ⊢
  exact lt_trans hik hkj

/-! ### Standard basis elements of $\mathfrak{sl}(n, \mathbb C)$ and Lie brackets -/

/-- The standard root vector $E_{ij} \in \mathfrak{sl}(n, \mathbb C)$ for $i \neq j$. -/
def eMat {n : ℕ} (i j : Fin n) (h : i ≠ j) : sl (Fin n) ℂ :=
  LieAlgebra.SpecialLinear.single i j h 1

lemma eMat_def {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    eMat i j h = LieAlgebra.SpecialLinear.single i j h 1 := by rfl

@[simp]
lemma val_eMat {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    (eMat i j h).val = Matrix.single i j (1 : ℂ) := by
  simp [eMat]

@[simp]
lemma val_eMat_apply {n : ℕ} (i j a b : Fin n) (h : i ≠ j) :
    (eMat i j h).val a b = if i = a ∧ j = b then 1 else 0 := by
  simp [eMat, Matrix.single_apply]

/-- The diagonal traceless element $H_{pq} = E_{pp} - E_{qq} \in \mathfrak{sl}(n, \mathbb C)$. -/
def hMat {n : ℕ} (p q : Fin n) : sl (Fin n) ℂ :=
  LieAlgebra.SpecialLinear.singleSubSingle p q 1

lemma hMat_def {n : ℕ} (p q : Fin n) :
    hMat p q = LieAlgebra.SpecialLinear.singleSubSingle p q 1 := by rfl

@[simp]
lemma val_hMat {n : ℕ} (p q : Fin n) :
    (hMat p q).val = Matrix.single p p (1 : ℂ) - Matrix.single q q (1 : ℂ) := by
  simp [hMat]

@[simp]
lemma val_hMat_apply {n : ℕ} (p q a b : Fin n) :
    (hMat p q).val a b =
      (if p = a ∧ p = b then (1 : ℂ) else 0) - (if q = a ∧ q = b then 1 else 0) := by
  simp [hMat, Matrix.single_apply]

@[simp]
lemma hMat_self {n : ℕ} (p : Fin n) : hMat p p = 0 := by
  apply Subtype.ext
  simp

lemma hMat_swap {n : ℕ} (p q : Fin n) : hMat p q = -hMat q p := by
  apply Subtype.ext
  simp

lemma hMat_add {n : ℕ} (p q r : Fin n) : hMat p q + hMat q r = hMat p r :=
  LieAlgebra.SpecialLinear.singleSubSingle_add_singleSubSingle p q r 1

/-- The simple coroot $H_i = E_{i, i} - E_{i+1, i+1} \in \mathfrak{sl}(n, \mathbb C)$. -/
def hSimple {n : ℕ} (i : Fin (n - 1)) : sl (Fin n) ℂ :=
  hMat (idxCast i) (idxSucc i)

lemma hSimple_def {n : ℕ} (i : Fin (n - 1)) :
    hSimple i = hMat (idxCast i) (idxSucc i) := by rfl

@[simp]
lemma val_hSimple {n : ℕ} (i : Fin (n - 1)) :
    (hSimple i).val =
      Matrix.single (idxCast i) (idxCast i) (1 : ℂ) -
        Matrix.single (idxSucc i) (idxSucc i) (1 : ℂ) := by
  simp [hSimple]

@[simp]
lemma val_hSimple_apply {n : ℕ} (i : Fin (n - 1)) (a b : Fin n) :
    (hSimple i).val a b =
      (if idxCast i = a ∧ idxCast i = b then (1 : ℂ) else 0) -
        (if idxSucc i = a ∧ idxSucc i = b then 1 else 0) := by
  simp [hSimple]

/-- The set $E = \{E_{ij} : i < j\}$ of strictly upper-triangular standard basis matrices. -/
def eBasisSet (n : ℕ) : Set (sl (Fin n) ℂ) :=
  {X | ∃ (i j : Fin n) (h : i < j), X = eMat i j (ne_of_lt h)}

/-- The set $H = \{H_i : 0 \le i < n - 1\}$ of simple coroots. -/
def hBasisSet (n : ℕ) : Set (sl (Fin n) ℂ) :=
  Set.range (@hSimple n)

/-- The set $H' = \{H_{pq} : p < q\}$ of diagonal root differences. -/
def hPrimeSet (n : ℕ) : Set (sl (Fin n) ℂ) :=
  {X | ∃ (p q : Fin n), p < q ∧ X = hMat p q}

lemma mem_eBasisSet_iff {n : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ eBasisSet n ↔ ∃ (i j : Fin n) (h : i < j), X = eMat i j (ne_of_lt h) := by rfl

lemma mem_hBasisSet_iff {n : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ hBasisSet n ↔ ∃ i : Fin (n - 1), hSimple i = X := by rfl

lemma mem_hPrimeSet_iff {n : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ hPrimeSet n ↔ ∃ p q : Fin n, p < q ∧ X = hMat p q := by rfl

/-- General Lie bracket identity `[E_{ij}, E_{kl}] = δ_{jk} E_{il} - δ_{li} E_{kj}`
(equation `Lie 1`). -/
theorem lie_eMat_eMat_val {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    (⁅eMat i j hij, eMat k l hkl⁆ : sl (Fin n) ℂ).val =
      (if j = k then Matrix.single i l (1 : ℂ) else 0) -
        (if l = i then Matrix.single k j (1 : ℂ) else 0) := by
  rw [sl_bracket, val_eMat, val_eMat]
  have h := Matrix.lie_single_single (R := ℂ) i j k l 1 1
  simpa [LieRing.of_associative_ring_bracket] using h

/-- For `i ≠ j`, `j ≠ k`, and `i ≠ k`, `[E_{ij}, E_{jk}] = E_{ik}`. -/
theorem lie_eMat_eMat_of_eq {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅eMat i j hij, eMat j k hjk⁆ = eMat i k hik :=
  LieAlgebra.SpecialLinear.lie_single_single_of_ne hij hjk hik

/-- For `j ≠ k` and `l ≠ i`, `[E_{ij}, E_{kl}] = 0`. -/
theorem lie_eMat_eMat_of_ne {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hli : l ≠ i) :
    ⁅eMat i j hij, eMat k l hkl⁆ = 0 :=
  LieAlgebra.SpecialLinear.lie_single_single_eq_zero_of_ne hij hkl hjk hli

/-- Lie bracket `[E_{ij}, H_{pq}]` as a scalar multiple of `E_{ij}`. -/
theorem lie_eMat_hMat {n : ℕ} {i j p q : Fin n} (hij : i ≠ j) :
    ⁅eMat i j hij, hMat p q⁆ =
      (((if j = p then (1 : ℂ) else 0) - (if j = q then 1 else 0)) -
        ((if i = p then 1 else 0) - (if i = q then 1 else 0))) • eMat i j hij := by
  have hdiag : (hMat p q).val.IsDiag := by
    intro a b hab
    simp only [val_hMat_apply]
    have h1 : ¬(p = a ∧ p = b) := fun h ↦ hab (h.1.symm.trans h.2)
    have h2 : ¬(q = a ∧ q = b) := fun h ↦ hab (h.1.symm.trans h.2)
    simp [h1, h2]
  have h1 := LieAlgebra.SpecialLinear.lie_single_of_isDiag hdiag hij (1 : ℂ)
  have h2 : ⁅eMat i j hij, hMat p q⁆ = -⁅hMat p q, eMat i j hij⁆ := by rw [lie_skew]
  rw [h2]
  change -⁅hMat p q, single i j hij (1 : ℂ)⁆ = _
  rw [h1, ← neg_smul]
  congr 1
  simp only [val_hMat_apply, and_self]
  have hite : ∀ a b : Fin n, (if a = b then (1 : ℂ) else 0) = if b = a then 1 else 0 := by
    intro a b; by_cases h : a = b <;> simp [h, eq_comm]
  rw [hite p i, hite q i, hite p j, hite q j]
  ring

/-- Lie bracket `[E_{ij}, H_k]` (equation `Lie 2`). -/
theorem lie_eMat_hSimple {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin (n - 1)) :
    ⁅eMat i j hij, hSimple k⁆ =
      (((if j = idxCast k then (1 : ℂ) else 0) - (if j = idxSucc k then 1 else 0)) -
        ((if i = idxCast k then 1 else 0) - (if i = idxSucc k then 1 else 0))) •
        eMat i j hij :=
  lie_eMat_hMat hij

/-- Diagonal elements `H_{pq}` and `H_{rs}` commute. -/
theorem lie_hMat_hMat {n : ℕ} (p q r s : Fin n) : ⁅hMat p q, hMat r s⁆ = 0 := by
  have hd : ∀ x y : Fin n, (hMat x y).val = Matrix.diagonal (fun a ↦
      (if x = a then (1 : ℂ) else 0) - (if y = a then 1 else 0)) := by
    intro x y; ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp only [val_hMat_apply, Matrix.diagonal_apply_ne _ hab]
      have h1 : ¬(x = a ∧ x = b) := fun h ↦ hab (h.1.symm.trans h.2)
      have h2 : ¬(y = a ∧ y = b) := fun h ↦ hab (h.1.symm.trans h.2)
      simp [h1, h2]
  apply Subtype.ext
  rw [sl_bracket, hd p q, hd r s, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab; simp [mul_comm]
  · simp [hab]

/-- Simple coroots commute: `[H_i, H_k] = 0` (equation `Lie 3`). -/
theorem lie_hSimple_hSimple {n : ℕ} (i k : Fin (n - 1)) : ⁅hSimple i, hSimple k⁆ = 0 :=
  lie_hMat_hMat _ _ _ _

/-! ### Borel, strictly upper-triangular, and diagonal Lie subalgebras -/

/-- The upper-triangular Borel subalgebra of $\mathfrak{sl}(n, \mathbb C)$. -/
def upperSL (n : ℕ) : LieSubalgebra ℂ (sl (Fin n) ℂ) where
  carrier := {X | ∀ i j : Fin n, j < i → X.val i j = 0}
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  zero_mem' i j _ := by simp
  smul_mem' c {X} hX i j hij := by simp [hX i j hij]
  lie_mem' {X Y} hX hY i j hij := by
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hmul : ∀ A B : sl (Fin n) ℂ,
        (∀ a b, b < a → A.val a b = 0) → (∀ a b, b < a → B.val a b = 0) →
        ∑ k : Fin n, A.val i k * B.val k j = 0 := by
      intro A B hA hB
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k < i
      · rw [hA i k hki, zero_mul]
      · rw [hB k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]
    rw [hmul X Y hX hY, hmul Y X hY hX, sub_self]

@[simp]
lemma mem_upperSL_iff {n : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ upperSL n ↔ ∀ i j : Fin n, j < i → X.val i j = 0 := by rfl

/-- The strictly upper-triangular nilpotent subalgebra of $\mathfrak{sl}(n, \mathbb C)$. -/
def strictlyUpperSL (n : ℕ) : LieSubalgebra ℂ (sl (Fin n) ℂ) where
  carrier := {X | ∀ i j : Fin n, j ≤ i → X.val i j = 0}
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  zero_mem' i j _ := by simp
  smul_mem' c {X} hX i j hij := by simp [hX i j hij]
  lie_mem' {X Y} hX hY i j hij := by
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hmul : ∀ A B : sl (Fin n) ℂ,
        (∀ a b, b ≤ a → A.val a b = 0) → (∀ a b, b ≤ a → B.val a b = 0) →
        ∑ k : Fin n, A.val i k * B.val k j = 0 := by
      intro A B hA hB
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k ≤ i
      · rw [hA i k hki, zero_mul]
      · rw [hB k j (le_trans hij (le_of_lt (not_le.mp hki))), mul_zero]
    rw [hmul X Y hX hY, hmul Y X hY hX, sub_self]

@[simp]
lemma mem_strictlyUpperSL_iff {n : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ strictlyUpperSL n ↔ ∀ i j : Fin n, j ≤ i → X.val i j = 0 := by rfl

lemma strictlyUpperSL_le_upperSL (n : ℕ) : strictlyUpperSL n ≤ upperSL n := by
  intro X hX i j hij
  exact hX i j (le_of_lt hij)

/-- The diagonal Cartan subalgebra of $\mathfrak{sl}(n, \mathbb C)$. -/
def diagSL (n : ℕ) : LieSubalgebra ℂ (sl (Fin n) ℂ) where
  carrier := {X | Matrix.IsDiag (X.val : Matrix (Fin n) (Fin n) ℂ)}
  add_mem' {X Y} hX hY i j hij := by simp [hX hij, hY hij]
  zero_mem' i j _ := by simp
  smul_mem' c {X} hX i j hij := by simp [hX hij]
  lie_mem' {X Y} hX hY i j hij := by
    change (⁅X, Y⁆ : sl (Fin n) ℂ).val i j = 0
    rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hmul : ∀ A B : sl (Fin n) ℂ, A.val.IsDiag → B.val.IsDiag →
        ∑ k : Fin n, A.val i k * B.val k j = 0 := by
      intro A B hA hB
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : i = k
      · subst hki; rw [hB hij, mul_zero]
      · rw [hA hki, zero_mul]
    rw [hmul X Y hX hY, hmul Y X hY hX, sub_self]

@[simp]
lemma mem_diagSL_iff {n : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ diagSL n ↔ Matrix.IsDiag (X.val : Matrix (Fin n) (Fin n) ℂ) := by rfl

lemma diagSL_le_upperSL (n : ℕ) : diagSL n ≤ upperSL n := by
  intro X hX i j hij
  exact hX (ne_of_gt hij)

lemma eMat_mem_strictlyUpperSL {n : ℕ} {i j : Fin n} (hij : i < j) :
    eMat i j (ne_of_lt hij) ∈ strictlyUpperSL n := by
  intro a b hab
  simp only [val_eMat_apply]
  split_ifs with h
  · exact absurd (h.2 ▸ h.1 ▸ hab) (not_le_of_gt hij)
  · rfl

lemma hMat_mem_diagSL {n : ℕ} (p q : Fin n) : hMat p q ∈ diagSL n := by
  intro a b hab
  simp only [val_hMat_apply]
  have h1 : ¬(p = a ∧ p = b) := fun h ↦ hab (h.1.symm.trans h.2)
  have h2 : ¬(q = a ∧ q = b) := fun h ↦ hab (h.1.symm.trans h.2)
  simp [h1, h2]

lemma hSimple_mem_diagSL {n : ℕ} (i : Fin (n - 1)) : hSimple i ∈ diagSL n :=
  hMat_mem_diagSL _ _

/-! ### Diagonal/strictly-upper decomposition and coroot coordinates -/

/-- The diagonal part of an element of $\mathfrak{sl}(n, \mathbb C)$, still traceless. -/
def diagPart {n : ℕ} (X : sl (Fin n) ℂ) : sl (Fin n) ℂ :=
  ⟨Matrix.diagonal (Matrix.diag X.val), by
    change Matrix.trace (Matrix.diagonal (Matrix.diag X.val)) = 0
    rw [Matrix.trace_diagonal]
    exact X.property⟩

@[simp]
lemma val_diagPart {n : ℕ} (X : sl (Fin n) ℂ) :
    (diagPart X).val = Matrix.diagonal (Matrix.diag X.val) := by rfl

@[simp]
lemma val_diagPart_apply {n : ℕ} (X : sl (Fin n) ℂ) (i j : Fin n) :
    (diagPart X).val i j = if i = j then X.val i i else 0 := by
  simp [diagPart, Matrix.diagonal]

lemma diagPart_mem_diagSL {n : ℕ} (X : sl (Fin n) ℂ) : diagPart X ∈ diagSL n := by
  intro i j hij
  simp [hij]

lemma diagPart_eq_self_of_mem_diagSL {n : ℕ} {X : sl (Fin n) ℂ} (hX : X ∈ diagSL n) :
    diagPart X = X := by
  apply Subtype.ext; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hX hij]

lemma diagPart_eq_zero_of_mem_strictlyUpperSL {n : ℕ} {X : sl (Fin n) ℂ}
    (hX : X ∈ strictlyUpperSL n) : diagPart X = 0 := by
  apply Subtype.ext; ext i j
  by_cases hij : i = j
  · subst hij; simp [hX i i le_rfl]
  · simp [hij]

@[simp]
lemma diagPart_zero {n : ℕ} : diagPart (0 : sl (Fin n) ℂ) = 0 := by
  apply Subtype.ext; ext i j; simp

lemma diagPart_add {n : ℕ} (X Y : sl (Fin n) ℂ) :
    diagPart (X + Y) = diagPart X + diagPart Y := by
  apply Subtype.ext; ext i j
  by_cases hij : i = j <;> simp [hij]

lemma diagPart_smul {n : ℕ} (c : ℂ) (X : sl (Fin n) ℂ) :
    diagPart (c • X) = c • diagPart X := by
  apply Subtype.ext; ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The strictly upper-triangular part `X - diagPart X` of `X ∈ upperSL n`. -/
def strictUpperPart {n : ℕ} (X : sl (Fin n) ℂ) : sl (Fin n) ℂ :=
  X - diagPart X

lemma strictUpperPart_def {n : ℕ} (X : sl (Fin n) ℂ) :
    strictUpperPart X = X - diagPart X := by rfl

lemma diagPart_add_strictUpperPart {n : ℕ} (X : sl (Fin n) ℂ) :
    diagPart X + strictUpperPart X = X := by
  simp [strictUpperPart]

lemma strictUpperPart_mem_strictlyUpperSL {n : ℕ} {X : sl (Fin n) ℂ} (hX : X ∈ upperSL n) :
    strictUpperPart X ∈ strictlyUpperSL n := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [strictUpperPart]
  · simp [strictUpperPart, ne_of_gt hlt, hX i j hlt]

/-- The `i`-th simple-coroot coordinate of `X`, equal to the partial sum of the first `i + 1`
diagonal entries of `X`. -/
def corootCoord {n : ℕ} (X : sl (Fin n) ℂ) (i : Fin (n - 1)) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), X.val j j

lemma corootCoord_def {n : ℕ} (X : sl (Fin n) ℂ) (i : Fin (n - 1)) :
    corootCoord X i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), X.val j j := by rfl

@[simp]
lemma corootCoord_zero {n : ℕ} (i : Fin (n - 1)) : corootCoord (0 : sl (Fin n) ℂ) i = 0 := by
  simp [corootCoord]

@[simp]
lemma corootCoord_add {n : ℕ} (X Y : sl (Fin n) ℂ) (i : Fin (n - 1)) :
    corootCoord (X + Y) i = corootCoord X i + corootCoord Y i := by
  simp [corootCoord, Finset.sum_add_distrib]

@[simp]
lemma corootCoord_smul {n : ℕ} (c : ℂ) (X : sl (Fin n) ℂ) (i : Fin (n - 1)) :
    corootCoord (c • X) i = c * corootCoord X i := by
  simp [corootCoord, Finset.mul_sum]

@[simp]
lemma corootCoord_eMat {n : ℕ} {a b : Fin n} (hab : a ≠ b) (i : Fin (n - 1)) :
    corootCoord (eMat a b hab) i = 0 := by
  simp only [corootCoord]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [val_eMat_apply]
  split_ifs with h
  · exact absurd (h.1.trans h.2.symm) hab
  · rfl

@[simp]
lemma corootCoord_hSimple {n : ℕ} (k i : Fin (n - 1)) :
    corootCoord (hSimple k) i = if k = i then 1 else 0 := by
  simp only [corootCoord]
  have hterm : ∀ j : Fin n, (hSimple k).val j j =
      (if idxCast k = j then (1 : ℂ) else 0) - (if idxSucc k = j then 1 else 0) := by
    intro j; simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, idxCast_val, idxSucc_val]
  by_cases hki : k = i
  · subst hki
    have h2 : ¬(k.val + 1 ≤ k.val) := by omega
    simp [h2]
  · simp only [hki, ↓reduceIte]
    by_cases hlt : k.val < i.val
    · have h1 : k.val ≤ i.val := le_of_lt hlt
      have h2 : k.val + 1 ≤ i.val := by omega
      simp [h1, h2]
    · have hgt : i.val < k.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hki (Fin.ext h.symm))
      have h1 : ¬(k.val ≤ i.val) := by omega
      have h2 : ¬(k.val + 1 ≤ i.val) := by omega
      simp [h1, h2]

@[simp]
lemma corootCoord_diagPart {n : ℕ} (X : sl (Fin n) ℂ) (i : Fin (n - 1)) :
    corootCoord (diagPart X) i = corootCoord X i := by
  simp [corootCoord]

private lemma sl_coe_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → sl (Fin n) ℂ) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma corootCoord_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → sl (Fin n) ℂ)
    (i : Fin (n - 1)) :
    corootCoord (∑ x ∈ s, f x) i = ∑ x ∈ s, corootCoord (f x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every element of `diagSL n` is the unique linear combination of simple coroots `hSimple i`
weighted by `corootCoord X i`. -/
theorem eq_sum_corootCoord_hSimple {n : ℕ} {X : sl (Fin n) ℂ} (hX : X ∈ diagSL n) :
    X = ∑ i : Fin (n - 1), corootCoord X i • hSimple i := by
  apply Subtype.ext; ext a b
  rw [sl_coe_sum]
  simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_hSimple_apply]
  by_cases hab : a = b
  · subst hab
    simp only [and_self]
    rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (corootCoord X i) _ _), Finset.sum_sub_distrib]
    have hfirst : (∑ i : Fin (n - 1), corootCoord X i * if idxCast i = a then 1 else 0) =
        if h : a.val < n - 1 then corootCoord X ⟨a.val, h⟩ else 0 := by
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨a.val, h⟩]
        · have heq : idxCast ⟨a.val, h⟩ = a := Fin.ext rfl
          simp [heq]
        · intro i _ hi
          have hne : idxCast i ≠ a := by
            intro heq
            have hv : i.val = a.val := by simpa [idxCast_val] using congrArg Fin.val heq
            exact hi (Fin.ext hv)
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : idxCast i ≠ a := by
          intro heq
          have hv : i.val = a.val := by simpa [idxCast_val] using congrArg Fin.val heq
          omega
        simp [hne]
    have hsecond : (∑ i : Fin (n - 1), corootCoord X i * if idxSucc i = a then 1 else 0) =
        if h : 0 < a.val then corootCoord X ⟨a.val - 1, by omega⟩ else 0 := by
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨a.val - 1, by omega⟩]
        · have heq : idxSucc ⟨a.val - 1, by omega⟩ = a := Fin.ext (by simp [idxSucc_val]; omega)
          simp [heq]
        · intro i _ hi
          have hne : idxSucc i ≠ a := by
            intro heq
            have hv : i.val + 1 = a.val := by simpa [idxSucc_val] using congrArg Fin.val heq
            exact hi (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : idxSucc i ≠ a := by
          intro heq
          have hv : i.val + 1 = a.val := by simpa [idxSucc_val] using congrArg Fin.val heq
          omega
        simp [hne]
    rw [hfirst, hsecond]
    have hpartial : ∀ m (hm : m < n),
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ m), X.val j j) =
          X.val ⟨m, hm⟩ ⟨m, hm⟩ +
            if 0 < m then
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ m - 1), X.val j j
            else 0 := by
      intro m hm
      split_ifs with h0
      · have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ m) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ m - 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnotmem : (⟨m, hm⟩ : Fin n) ∉
            Finset.univ.filter (fun j : Fin n ↦ j.val ≤ m - 1) := by
          simp; omega
        rw [hsplit, Finset.sum_insert hnotmem]
      · have hsing : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ m) = {⟨m, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hsing, Finset.sum_singleton, add_zero]
    by_cases hlt : a.val < n - 1
    · simp only [hlt, ↓reduceDIte]
      simp only [corootCoord]
      rw [hpartial a.val a.isLt]
      split_ifs with h0
      · change X.val a a = X.val a a + _ - _; ring
      · change X.val a a = X.val a a + 0 - 0; ring
    · simp only [hlt, ↓reduceDIte]
      have htr : ∑ j : Fin n, X.val j j = 0 := X.property
      have hall : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ a.val) = Finset.univ := by
        ext j; simp; omega
      have hp := hpartial a.val a.isLt
      rw [hall, htr] at hp
      split_ifs with h0
      · simp only [h0, ↓reduceIte] at hp
        simp only [corootCoord]
        change X.val a a = 0 - _
        have hadd : X.val a a +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ a.val - 1), X.val j j = 0 := by
          simpa using hp.symm
        exact eq_sub_of_add_eq hadd |> fun h ↦ by simpa using h
      · simp only [h0, ↓reduceIte] at hp
        have : X.val a a = 0 := by simpa using hp.symm
        simpa using this
  · rw [hX hab]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : ¬(idxCast i = a ∧ idxCast i = b) := fun h ↦ hab (h.1.symm.trans h.2)
    have h2 : ¬(idxSucc i = a ∧ idxSucc i = b) := fun h ↦ hab (h.1.symm.trans h.2)
    simp [h1, h2]

/-- Every strictly upper-triangular matrix in $\mathfrak{sl}(n, \mathbb C)$ expands uniquely in the
`eMat` basis. -/
theorem eq_sum_eMat_of_mem_strictlyUpperSL {n : ℕ} {X : sl (Fin n) ℂ}
    (hX : X ∈ strictlyUpperSL n) :
    X = ∑ p ∈ (upperPairs n).attach,
      X.val p.1.1 p.1.2 • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp p.2)) := by
  apply Subtype.ext; ext a b
  rw [sl_coe_sum]
  simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_eMat_apply]
  by_cases hab : a < b
  · have hmem : (a, b) ∈ upperPairs n := mem_upperPairs_iff.mpr hab
    rw [Finset.sum_eq_single ⟨(a, b), hmem⟩]
    · simp
    · intro ⟨⟨i, j⟩, _⟩ _ hne
      have hne' : ¬(i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact hne rfl
      simp [hne']
    · intro habs; exact absurd (Finset.mem_attach _ _) habs
  · rw [hX a b (not_lt.mp hab)]
    symm
    refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
    have hne : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact hab (mem_upperPairs_iff.mp hij)
    simp [hne]

/-- Unique coordinate decomposition of any element of `upperSL n` in the standard basis `E ∪ H`. -/
theorem eq_sum_eMat_add_sum_hSimple {n : ℕ} {X : sl (Fin n) ℂ} (hX : X ∈ upperSL n) :
    X = (∑ p ∈ (upperPairs n).attach,
          X.val p.1.1 p.1.2 • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp p.2))) +
        (∑ i : Fin (n - 1), corootCoord X i • hSimple i) := by
  have hs := eq_sum_eMat_of_mem_strictlyUpperSL (strictUpperPart_mem_strictlyUpperSL hX)
  have hd := eq_sum_corootCoord_hSimple (diagPart_mem_diagSL X)
  have hsum : X = strictUpperPart X + diagPart X := by
    rw [add_comm, diagPart_add_strictUpperPart]
  calc X = strictUpperPart X + diagPart X := hsum
    _ = (∑ p ∈ (upperPairs n).attach,
          (strictUpperPart X).val p.1.1 p.1.2 •
            eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp p.2))) +
        (∑ i : Fin (n - 1), corootCoord (diagPart X) i • hSimple i) := by
        rw [← hs, ← hd]
    _ = _ := by
        congr 1
        · refine Finset.sum_congr rfl fun ⟨⟨i, j⟩, hij⟩ _ ↦ ?_
          have hne : i ≠ j := ne_of_lt (mem_upperPairs_iff.mp hij)
          have hval : (strictUpperPart X).val i j = X.val i j := by simp [strictUpperPart, hne]
          rw [hval]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [corootCoord_diagPart]

/-! ### Coordinate equivalences and exact dimensions -/

/-- Coordinate equivalence for `strictlyUpperSL n`. -/
noncomputable def strictlyUpperEquiv (n : ℕ) :
    strictlyUpperSL n ≃ₗ[ℂ] ({p : Fin n × Fin n // p ∈ upperPairs n} → ℂ) where
  toFun X p := X.1.val p.1.1 p.1.2
  map_add' X Y := by ext p; simp
  map_smul' c X := by ext p; simp
  invFun f := ⟨∑ p ∈ (upperPairs n).attach,
      f p • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp p.2)),
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
      (eMat_mem_strictlyUpperSL (mem_upperPairs_iff.mp p.2))⟩
  left_inv X := by
    apply Subtype.ext
    exact (eq_sum_eMat_of_mem_strictlyUpperSL X.2).symm
  right_inv f := by
    ext ⟨⟨a, b⟩, hab⟩
    change (∑ p ∈ (upperPairs n).attach,
      f p • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp p.2))).val a b = f ⟨(a, b), hab⟩
    rw [sl_coe_sum]
    simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_eMat_apply]
    rw [Finset.sum_eq_single ⟨(a, b), hab⟩]
    · simp
    · intro ⟨⟨i, j⟩, _⟩ _ hne
      have hne' : ¬(i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact hne rfl
      simp [hne']
    · intro habs; exact absurd (Finset.mem_attach _ _) habs

/-- Coordinate equivalence for `diagSL n` via simple-coroot coordinates. -/
noncomputable def diagEquiv (n : ℕ) : diagSL n ≃ₗ[ℂ] (Fin (n - 1) → ℂ) where
  toFun X i := corootCoord X.1 i
  map_add' X Y := by ext i; simp
  map_smul' c X := by ext i; simp
  invFun f := ⟨∑ i : Fin (n - 1), f i • hSimple i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hSimple_mem_diagSL i)⟩
  left_inv X := by
    apply Subtype.ext
    exact (eq_sum_corootCoord_hSimple X.2).symm
  right_inv f := by
    ext k
    change corootCoord (∑ i : Fin (n - 1), f i • hSimple i) k = f k
    rw [corootCoord_sum]
    simp

/-- Coordinate equivalence for `upperSL n` onto `upperPairs n ⊕ Fin (n - 1)`. -/
noncomputable def upperEquiv (n : ℕ) :
    upperSL n ≃ₗ[ℂ] ({p : Fin n × Fin n // p ∈ upperPairs n} → ℂ) × (Fin (n - 1) → ℂ) where
  toFun X := (fun p ↦ X.1.val p.1.1 p.1.2, fun i ↦ corootCoord X.1 i)
  map_add' X Y := by ext <;> simp
  map_smul' c X := by ext <;> simp
  invFun fg :=
    ⟨(∑ p ∈ (upperPairs n).attach,
        fg.1 p • eMat p.1.1 p.1.2 (ne_of_lt (mem_upperPairs_iff.mp p.2))) +
      (∑ i : Fin (n - 1), fg.2 i • hSimple i),
    Submodule.add_mem _
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _
        (strictlyUpperSL_le_upperSL n (eMat_mem_strictlyUpperSL (mem_upperPairs_iff.mp p.2))))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (diagSL_le_upperSL n (hSimple_mem_diagSL i)))⟩
  left_inv X := by
    apply Subtype.ext
    exact (eq_sum_eMat_add_sum_hSimple X.2).symm
  right_inv fg := by
    ext p
    · change ((∑ q ∈ (upperPairs n).attach,
          fg.1 q • eMat q.1.1 q.1.2 (ne_of_lt (mem_upperPairs_iff.mp q.2))) +
        (∑ i : Fin (n - 1), fg.2 i • hSimple i)).val p.1.1 p.1.2 = fg.1 p
      rw [AddSubmonoid.coe_add, Matrix.add_apply, sl_coe_sum, sl_coe_sum]
      have hdiag0 : (∑ i : Fin (n - 1), (fg.2 i • hSimple i).val) p.1.1 p.1.2 = 0 := by
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : p.1.1 ≠ p.1.2 := ne_of_lt (mem_upperPairs_iff.mp p.2)
        have hzero : (hSimple i).val p.1.1 p.1.2 = 0 := hSimple_mem_diagSL i hne
        rw [SetLike.val_smul, Matrix.smul_apply, hzero, smul_zero]
      rw [hdiag0, add_zero, Matrix.sum_apply]
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_eMat_apply]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hne
        have hne' : ¬(q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := by
          rintro ⟨h1, h2⟩; exact hne (Subtype.ext (Prod.ext h1 h2))
        simp [hne']
      · intro habs; exact absurd (Finset.mem_attach _ _) habs
    · change corootCoord ((∑ q ∈ (upperPairs n).attach,
          fg.1 q • eMat q.1.1 q.1.2 (ne_of_lt (mem_upperPairs_iff.mp q.2))) +
        (∑ i : Fin (n - 1), fg.2 i • hSimple i)) p = fg.2 p
      rw [corootCoord_add, corootCoord_sum, corootCoord_sum]
      simp

/-- Dimension of the strictly upper-triangular nilpotent subalgebra is `n(n - 1)/2`. -/
theorem finrank_strictlyUpperSL (n : ℕ) :
    Module.finrank ℂ (strictlyUpperSL n) = n * (n - 1) / 2 := by
  rw [(strictlyUpperEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_coe, card_upperPairs]

/-- Dimension of the diagonal Cartan subalgebra of $\mathfrak{sl}(n, \mathbb C)$ is `n - 1`. -/
theorem finrank_diagSL (n : ℕ) : Module.finrank ℂ (diagSL n) = n - 1 := by
  rw [(diagEquiv n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Dimension of the full upper-triangular Borel subalgebra of $\mathfrak{sl}(n, \mathbb C)$ is
`n * (n - 1) / 2 + (n - 1)`. -/
theorem finrank_upperSL (n : ℕ) :
    Module.finrank ℂ (upperSL n) = n * (n - 1) / 2 + (n - 1) := by
  rw [(upperEquiv n).finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_coe, card_upperPairs, Fintype.card_fin]

/-- For `n ≥ 1`, `finrank ℂ (upperSL n) = n * (n + 1) / 2 - 1`. -/
theorem finrank_upperSL_eq {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (upperSL n) = n * (n + 1) / 2 - 1 := by
  rw [finrank_upperSL]
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega)]
    omega

end

end Papers.arxiv_2406_17833
