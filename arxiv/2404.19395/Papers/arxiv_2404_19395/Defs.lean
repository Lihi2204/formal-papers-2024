module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Polynomial Divided Difference
   Operators Satisfying the Braid Relations", arXiv:2404.19395,
   https://arxiv.org/abs/2404.19395, DOI: https://doi.org/10.1007/s10801-026-01552-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19395.DividedDifference
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Definitions, $\partial_i$-Positivity, Variable Degree, and Canonical Pre-Images (`Defs`)

This module establishes the foundational definitions and Section 1 preliminary results for
*Polynomial Divided Difference Operators Satisfying the Braid Relations* (`arXiv:2404.19395`):
1. Two-variable transposition `swap2`, divided difference `divDiff2`, and embedding
   `pairEmbed i : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin n) R` along adjacent strands
   `strand i` and `strandSucc i`.
2. Polynomial divided difference operators `polDivDiffMap i P Q R₀ S` and the predicate
   `IsPolDivDiffOp i π` matching Equation `\eqref{poldifop}`.
3. $\partial_i$-positivity (`IsPairPos`, `IsPos2`, `IsDivDiffPos`), the unique decomposition
   `posPart` + `symPart` into a $\partial$-positive part and a symmetric part (`\ref{dipos}`),
   variable degree `varDeg` (`\ref{vardeg}`), and the bijection `divDiff2` from
   $\partial$-positive polynomials onto symmetric polynomials (`\ref{symimdi}`).

## Main declarations

* `Papers.arxiv_2404_19395.swap2`, `Papers.arxiv_2404_19395.divDiff2`,
  `Papers.arxiv_2404_19395.pairEmbed`, `Papers.arxiv_2404_19395.polDivDiffMap`,
  `Papers.arxiv_2404_19395.IsPolDivDiffOp`.
* `Papers.arxiv_2404_19395.IsPairPos`, `Papers.arxiv_2404_19395.IsPos2`,
  `Papers.arxiv_2404_19395.IsDivDiffPos`, `Papers.arxiv_2404_19395.posPart`,
  `Papers.arxiv_2404_19395.symPart`, `Papers.arxiv_2404_19395.posPart_add_symPart`.
* `Papers.arxiv_2404_19395.varDeg`,
  `Papers.arxiv_2404_19395.degreeOf_one_eq_degreeOf_zero_of_isSymmetric`,
  `Papers.arxiv_2404_19395.homog_le_two_mul_varDeg`,
  `Papers.arxiv_2404_19395.symPreimage`, `Papers.arxiv_2404_19395.divDiff2_bijOn_isPos2`.

## Source correspondence

* `main.tex` (Section `\ref{CanQuad}`):
  - Equation `\eqref{poldifop}`: `polDivDiffMap`, `IsPolDivDiffOp`.
  - Definition `\ref{dipos}`: `IsPairPos`, `IsPos2`, `IsDivDiffPos`, `posPart`, `symPart`,
    `posPart_add_symPart`, `unique_pos_add_sym`.
  - Remark `\ref{vardeg}`: `varDeg`, `degreeOf_one_eq_degreeOf_zero_of_isSymmetric`,
    `homog_le_two_mul_varDeg`.
  - Lemma `\ref{symimdi}`: `symPreimage`, `divDiff2_bijOn_isPos2`,
    `existsUnique_isPos2_divDiff2_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup
open scoped Pointwise

/-! ### 1. Two-Variable Operators and Adjacent-Strand Embeddings -/

section TwoVar

variable {R : Type*}

/-- Transposition automorphism $s$ exchanging variables `X 0` and `X 1` in
`MvPolynomial (Fin 2) R`. -/
noncomputable def swap2 [CommSemiring R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)

/-- Definitional unfolding of `swap2`. -/
lemma swap2_def [CommSemiring R] :
    (swap2 : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R) =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) := by rfl

@[simp] theorem swap2_X_zero [CommSemiring R] :
    swap2 (X 0 : MvPolynomial (Fin 2) R) = X 1 := by
  simp [swap2_def]

@[simp] theorem swap2_X_one [CommSemiring R] :
    swap2 (X 1 : MvPolynomial (Fin 2) R) = X 0 := by
  simp [swap2_def]

theorem swap2_C [CommSemiring R] (c : R) :
    swap2 (C c : MvPolynomial (Fin 2) R) = C c := by
  simp [swap2_def]

@[simp] theorem swap2_swap2 [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    swap2 (swap2 p) = p := by
  have hcomp : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap 0 1) = id :=
    funext (Equiv.swap_apply_self 0 1)
  rw [swap2_def, rename_rename, hcomp, rename_id_apply]

/-- A 2-variable polynomial is symmetric (`MvPolynomial.IsSymmetric`) iff it is fixed by `swap2`. -/
theorem isSymmetric_finTwo_iff [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    p.IsSymmetric ↔ swap2 p = p := by
  constructor
  · intro hp; exact hp (Equiv.swap 0 1)
  · intro hp σ
    have hσ : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
    rcases hσ σ with rfl | rfl
    · simp
    · exact hp

/-- Standard two-variable divided difference operator $\partial$ on `MvPolynomial (Fin 2) R`. -/
noncomputable def divDiff2 [CommRing R] : Module.End R (MvPolynomial (Fin 2) R) :=
  MvPolynomial.swapDividedDiff (by decide : (0 : Fin 2) ≠ 1)

/-- Definitional unfolding of `divDiff2`. -/
lemma divDiff2_def [CommRing R] :
    (divDiff2 : Module.End R (MvPolynomial (Fin 2) R)) =
      MvPolynomial.swapDividedDiff (by decide : (0 : Fin 2) ≠ 1) := by rfl

variable [CommRing R]

lemma mul_divDiff2 (p : MvPolynomial (Fin 2) R) :
    (X 0 - X 1) * divDiff2 p = p - swap2 p := by
  rw [divDiff2_def, swap2_def]
  exact MvPolynomial.mul_swapDividedDiff (by decide : (0 : Fin 2) ≠ 1) p

theorem divDiff2_eq_iff {p q : MvPolynomial (Fin 2) R} :
    divDiff2 p = q ↔ (X 0 - X 1) * q = p - swap2 p := by
  rw [divDiff2_def, swap2_def]
  exact MvPolynomial.swapDividedDiff_eq_iff (by decide : (0 : Fin 2) ≠ 1)

@[simp] theorem divDiff2_eq_zero_iff (p : MvPolynomial (Fin 2) R) :
    divDiff2 p = 0 ↔ swap2 p = p := by
  rw [divDiff2_eq_iff, mul_zero, eq_comm, sub_eq_zero, eq_comm]

@[simp] theorem divDiff2_C (c : R) : divDiff2 (C c : MvPolynomial (Fin 2) R) = 0 := by
  rw [divDiff2_eq_zero_iff, swap2_C]

@[simp] theorem divDiff2_one : divDiff2 (1 : MvPolynomial (Fin 2) R) = 0 := by
  rw [← C_1, divDiff2_C]

@[simp] theorem divDiff2_X_zero : divDiff2 (X 0 : MvPolynomial (Fin 2) R) = 1 := by
  rw [divDiff2_eq_iff, mul_one, swap2_X_zero]

@[simp] theorem divDiff2_X_one : divDiff2 (X 1 : MvPolynomial (Fin 2) R) = -1 := by
  rw [divDiff2_eq_iff, swap2_X_one]; ring

@[simp] theorem swap2_divDiff2 (p : MvPolynomial (Fin 2) R) :
    swap2 (divDiff2 p) = divDiff2 p := by
  rw [divDiff2_def, swap2_def]
  exact MvPolynomial.rename_swap_swapDividedDiff_self (by decide : (0 : Fin 2) ≠ 1) p

@[simp] theorem divDiff2_swap2 (p : MvPolynomial (Fin 2) R) :
    divDiff2 (swap2 p) = -divDiff2 p := by
  rw [divDiff2_eq_iff, swap2_swap2, mul_neg, mul_divDiff2, neg_sub]

@[simp] theorem divDiff2_divDiff2 (p : MvPolynomial (Fin 2) R) :
    divDiff2 (divDiff2 p) = 0 := by
  rw [divDiff2_eq_zero_iff, swap2_divDiff2]

theorem divDiff2_mul (p q : MvPolynomial (Fin 2) R) :
    divDiff2 (p * q) = divDiff2 p * q + swap2 p * divDiff2 q := by
  rw [divDiff2_eq_iff, mul_add, ← mul_assoc, mul_divDiff2, mul_left_comm, mul_divDiff2, map_mul]
  ring

theorem divDiff2_mul_of_isSymmetric {p : MvPolynomial (Fin 2) R} (hp : p.IsSymmetric)
    (q : MvPolynomial (Fin 2) R) : divDiff2 (p * q) = p * divDiff2 q := by
  have hsp : swap2 p = p := (isSymmetric_finTwo_iff p).mp hp
  rw [divDiff2_mul, (divDiff2_eq_zero_iff p).mpr hsp, zero_mul, zero_add, hsp]

theorem isSymmetric_divDiff2 (p : MvPolynomial (Fin 2) R) : (divDiff2 p).IsSymmetric :=
  (isSymmetric_finTwo_iff _).mpr (swap2_divDiff2 p)

end TwoVar

section PairEmbedding

variable {n : ℕ} {R : Type*}

/-- Canonical embedding of two-variable polynomials into `MvPolynomial (Fin n) R` sending
`X 0 ↦ X (strand i)` and `X 1 ↦ X (strandSucc i)`. -/
noncomputable def pairEmbed [CommSemiring R] (i : Fin (n - 1)) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.rename ![strand i, strandSucc i]

/-- Definitional unfolding of `pairEmbed`. -/
lemma pairEmbed_def [CommSemiring R] (i : Fin (n - 1)) :
    (pairEmbed i : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin n) R) =
      MvPolynomial.rename ![strand i, strandSucc i] := by rfl

@[simp] theorem pairEmbed_X_zero [CommSemiring R] (i : Fin (n - 1)) :
    pairEmbed i (X 0 : MvPolynomial (Fin 2) R) = X (strand i) := by
  simp [pairEmbed_def]

@[simp] theorem pairEmbed_X_one [CommSemiring R] (i : Fin (n - 1)) :
    pairEmbed i (X 1 : MvPolynomial (Fin 2) R) = X (strandSucc i) := by
  simp [pairEmbed_def]

theorem pairEmbed_injective [CommSemiring R] (i : Fin (n - 1)) :
    Function.Injective (pairEmbed i : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin n) R) := by
  refine MvPolynomial.rename_injective _ fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab (strand_ne_strandSucc i)
  · exact absurd hab.symm (strand_ne_strandSucc i)
  · rfl

@[simp] theorem rename_transposition_pairEmbed [CommRing R] (i : Fin (n - 1))
    (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.rename (transposition i) (pairEmbed i p) = pairEmbed i (swap2 p) := by
  simp only [pairEmbed_def, swap2_def, rename_rename]
  congr 1; ext a; fin_cases a <;> simp [transposition_apply_strand, transposition_apply_strandSucc]

theorem adjDividedDiff_pairEmbed [CommRing R] (i : Fin (n - 1))
    (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.adjDividedDiff R i (pairEmbed i p) = pairEmbed i (divDiff2 p) := by
  rw [adjDividedDiff_eq_iff]
  have hmul := congrArg (pairEmbed i) (mul_divDiff2 p)
  simpa only [map_mul, map_sub, pairEmbed_X_zero, pairEmbed_X_one,
    rename_transposition_pairEmbed] using hmul

theorem rename_transposition_pairEmbed_of_dist_ge_two [CommRing R] {i k : Fin (n - 1)}
    (hik : (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.rename (transposition k) (pairEmbed i p) = pairEmbed i p := by
  simp only [pairEmbed_def, rename_rename]
  have hcomp : transposition k ∘ ![strand i, strandSucc i] = ![strand i, strandSucc i] := by
    ext a
    have hsi : strand i ≠ strand k ∧ strand i ≠ strandSucc k := by
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
        simp [val_strand, val_strandSucc] at hv <;> omega
    have hss : strandSucc i ≠ strand k ∧ strandSucc i ≠ strandSucc k := by
      constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
        simp [val_strand, val_strandSucc] at hv <;> omega
    fin_cases a <;> simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne, hsi, hss]
  rw [hcomp]

theorem adjDividedDiff_pairEmbed_of_dist_ge_two [CommRing R] {i k : Fin (n - 1)}
    (hik : (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.adjDividedDiff R k (pairEmbed i p) = 0 := by
  rw [adjDividedDiff_eq_iff, mul_zero, rename_transposition_pairEmbed_of_dist_ge_two hik, sub_self]

theorem adjDividedDiff_pairEmbed_mul [CommRing R] (i : Fin (n - 1))
    (p : MvPolynomial (Fin 2) R) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.adjDividedDiff R i (pairEmbed i p * f) =
      pairEmbed i (divDiff2 p) * f +
        pairEmbed i (swap2 p) * MvPolynomial.adjDividedDiff R i f := by
  rw [adjDividedDiff_apply, swapDividedDiff_mul, ← adjDividedDiff_apply, ← adjDividedDiff_apply,
    adjDividedDiff_pairEmbed, ← transposition_eq_swap, rename_transposition_pairEmbed]

theorem adjDividedDiff_pairEmbed_mul_of_dist_ge_two [CommRing R] {i k : Fin (n - 1)}
    (hik : (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i) (p : MvPolynomial (Fin 2) R)
    (f : MvPolynomial (Fin n) R) :
    MvPolynomial.adjDividedDiff R k (pairEmbed i p * f) =
      pairEmbed i p * MvPolynomial.adjDividedDiff R k f := by
  simp only [adjDividedDiff_apply]
  refine swapDividedDiff_mul_of_rename_swap_eq (strand_ne_strandSucc k) ?_ f
  rw [← transposition_eq_swap]
  exact rename_transposition_pairEmbed_of_dist_ge_two hik p

end PairEmbedding

/-! ### 2. Polynomial Divided Difference Operators (`\eqref{poldifop}`) -/

section Operators

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The **polynomial divided difference operator** attached to index `i : Fin (n - 1)` and
coefficient polynomials `P, Q, R₀, S : MvPolynomial (Fin 2) R` as in Equation `\eqref{poldifop}`. -/
noncomputable def polDivDiffMap (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) : Module.End R (MvPolynomial (Fin n) R) where
  toFun f :=
    adjDividedDiff R i (pairEmbed i P * f) + pairEmbed i Q * adjDividedDiff R i f +
      pairEmbed i R₀ * f + pairEmbed i S * rename (transposition i) f
  map_add' f g := by
    simp only [mul_add, map_add]
    ring
  map_smul' c f := by
    simp only [mul_smul_comm, map_smul, RingHom.id_apply, smul_add]

/-- Definitional unfolding of `polDivDiffMap`. -/
lemma polDivDiffMap_def (i : Fin (n - 1)) (P Q R₀ S : MvPolynomial (Fin 2) R) (f) :
    polDivDiffMap i P Q R₀ S f =
      adjDividedDiff R i (pairEmbed i P * f) + pairEmbed i Q * adjDividedDiff R i f +
        pairEmbed i R₀ * f + pairEmbed i S * rename (transposition i) f := by rfl

@[simp] theorem polDivDiffMap_apply (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) (f : MvPolynomial (Fin n) R) :
    polDivDiffMap i P Q R₀ S f =
      adjDividedDiff R i (pairEmbed i P * f) + pairEmbed i Q * adjDividedDiff R i f +
        pairEmbed i R₀ * f + pairEmbed i S * rename (transposition i) f := by rfl

/-- A `R`-linear endomorphism `π` of `MvPolynomial (Fin n) R` is a **polynomial divided
difference operator** at index `i` if it admits a representation `polDivDiffMap i P Q R₀ S`. -/
def IsPolDivDiffOp (i : Fin (n - 1)) (π : Module.End R (MvPolynomial (Fin n) R)) : Prop :=
  ∃ P Q R₀ S : MvPolynomial (Fin 2) R, π = polDivDiffMap i P Q R₀ S

theorem isPolDivDiffOp_iff {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)} :
    IsPolDivDiffOp i π ↔ ∃ P Q R₀ S : MvPolynomial (Fin 2) R, π = polDivDiffMap i P Q R₀ S :=
  Iff.rfl

theorem isPolDivDiffOp_polDivDiffMap (i : Fin (n - 1))
    (P Q R₀ S : MvPolynomial (Fin 2) R) :
    IsPolDivDiffOp i (polDivDiffMap i P Q R₀ S) :=
  ⟨P, Q, R₀, S, rfl⟩

end Operators

/-! ### 3. $\partial_i$-Positivity, Unique Decomposition, Variable Degree, and `symimdi` -/

section Positivity

variable {σ R : Type*}

/-- A polynomial `p : MvPolynomial σ R` is **$(a, b)$-positive** if every monomial in its support
has strictly higher degree in variable `a` than in variable `b` (Definition `\ref{dipos}`). -/
def IsPairPos [CommSemiring R] (a b : σ) (p : MvPolynomial σ R) : Prop :=
  ∀ d ∈ p.support, d b < d a

/-- A two-variable polynomial `p : MvPolynomial (Fin 2) R` is **$\partial$-positive** if
every monomial in its support satisfies `d 1 < d 0`. -/
def IsPos2 [CommSemiring R] (p : MvPolynomial (Fin 2) R) : Prop :=
  IsPairPos (0 : Fin 2) 1 p

theorem isPos2_iff [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    IsPos2 p ↔ IsPairPos (0 : Fin 2) 1 p :=
  Iff.rfl

/-- A polynomial `p : MvPolynomial (Fin n) R` is **$\partial_i$-positive** if every monomial in
its support satisfies `d (strandSucc i) < d (strand i)`. -/
def IsDivDiffPos {n : ℕ} [CommSemiring R] (i : Fin (n - 1)) (p : MvPolynomial (Fin n) R) :
    Prop :=
  IsPairPos (strand i) (strandSucc i) p

theorem isDivDiffPos_iff {n : ℕ} [CommSemiring R] (i : Fin (n - 1)) (p : MvPolynomial (Fin n) R) :
    IsDivDiffPos i p ↔ IsPairPos (strand i) (strandSucc i) p :=
  Iff.rfl

@[simp] theorem isPairPos_zero [CommSemiring R] (a b : σ) :
    IsPairPos a b (0 : MvPolynomial σ R) := by
  intro d hd; simp at hd

@[simp] theorem isPos2_zero [CommSemiring R] : IsPos2 (0 : MvPolynomial (Fin 2) R) :=
  isPairPos_zero 0 1

theorem isPairPos_add [CommSemiring R] {a b : σ} {p q : MvPolynomial σ R}
    (hp : IsPairPos a b p) (hq : IsPairPos a b q) : IsPairPos a b (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  · exact hp d h
  · exact hq d h

theorem isPairPos_neg [CommRing R] {a b : σ} {p : MvPolynomial σ R}
    (hp : IsPairPos a b p) : IsPairPos a b (-p) := by
  intro d hd
  rw [mem_support_iff] at hd
  have hne : p.coeff d ≠ 0 := by
    intro hc; apply hd; change -(p.coeff d) = 0; rw [hc, neg_zero]
  exact hp d (mem_support_iff.mpr hne)

theorem isPairPos_sub [CommRing R] {a b : σ} {p q : MvPolynomial σ R}
    (hp : IsPairPos a b p) (hq : IsPairPos a b q) : IsPairPos a b (p - q) := by
  rw [sub_eq_add_neg]; exact isPairPos_add hp (isPairPos_neg hq)

theorem isPairPos_smul [CommSemiring R] {a b : σ} (c : R) {p : MvPolynomial σ R}
    (hp : IsPairPos a b p) : IsPairPos a b (c • p) := by
  intro d hd; exact hp d (support_smul hd)

theorem isPairPos_C_mul [CommSemiring R] {a b : σ} (c : R) {p : MvPolynomial σ R}
    (hp : IsPairPos a b p) : IsPairPos a b (C c * p) := by
  rw [C_mul']; exact isPairPos_smul c hp

theorem isPairPos_sum [CommSemiring R] {ι : Type*} {s : Finset ι} {a b : σ}
    {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, IsPairPos a b (f i)) :
    IsPairPos a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    exact isPairPos_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

theorem isPairPos_X [CommSemiring R] [Nontrivial R] {a b : σ} (hab : a ≠ b) :
    IsPairPos a b (X a : MvPolynomial σ R) := by
  classical
  intro d hd
  rw [support_X] at hd
  obtain rfl := Finset.mem_singleton.mp hd
  simp [hab]

theorem isPos2_X_zero [CommSemiring R] [Nontrivial R] :
    IsPos2 (X 0 : MvPolynomial (Fin 2) R) :=
  isPairPos_X (by decide)

theorem isPairPos_mul_X [CommSemiring R] {a b : σ} (hab : a ≠ b) {p : MvPolynomial σ R}
    (hp : IsPairPos a b p) : IsPairPos a b (p * X a) := by
  classical
  intro d hd
  have hmul : d ∈ p.support + (X a : MvPolynomial σ R).support := support_mul p (X a) hd
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp hmul
  have hm₂' : m₂ = Finsupp.single a 1 := by
    have hsub : (X a : MvPolynomial σ R).support ⊆ {Finsupp.single a 1} := by
      rw [X]; exact support_monomial_subset
    exact Finset.mem_singleton.mp (hsub hm₂)
  subst hm₂'
  have hlt := hp m₁ hm₁
  simp [hab, hlt.le]

theorem isPos2_X_zero_pow [CommSemiring R] {k : ℕ} (hk : 0 < k) :
    IsPos2 (X 0 ^ k : MvPolynomial (Fin 2) R) := by
  classical
  intro d hd
  rw [X_pow_eq_monomial, support_monomial] at hd
  split_ifs at hd with h
  · simp at hd
  · obtain rfl := Finset.mem_singleton.mp hd; simp [hk]

@[simp] theorem isDivDiffPos_pairEmbed_iff {n : ℕ} [CommSemiring R] (i : Fin (n - 1))
    (p : MvPolynomial (Fin 2) R) :
    IsDivDiffPos i (pairEmbed i p) ↔ IsPos2 p := by
  classical
  have hinj : Function.Injective (![strand i, strandSucc i] : Fin 2 → Fin n) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab (strand_ne_strandSucc i)
    · exact absurd hab.symm (strand_ne_strandSucc i)
    · rfl
  constructor
  · intro hp d hd
    have hcoeff : (pairEmbed i p).coeff (d.mapDomain ![strand i, strandSucc i]) = p.coeff d := by
      rw [pairEmbed_def]
      exact MvPolynomial.coeff_rename_mapDomain _ hinj p d
    have hmem : d.mapDomain ![strand i, strandSucc i] ∈ (pairEmbed i p).support := by
      rw [mem_support_iff, hcoeff]; exact mem_support_iff.mp hd
    have hlt := hp _ hmem
    have h0 : (d.mapDomain ![strand i, strandSucc i]) (strand i) = d 0 :=
      Finsupp.mapDomain_apply_of_injective hinj d 0
    have h1 : (d.mapDomain ![strand i, strandSucc i]) (strandSucc i) = d 1 :=
      Finsupp.mapDomain_apply_of_injective hinj d 1
    rwa [h1, h0] at hlt
  · intro hp e he
    have hsupp : (pairEmbed i p).support =
        Finset.image (Finsupp.mapDomain ![strand i, strandSucc i]) p.support := by
      rw [pairEmbed_def]
      exact MvPolynomial.support_rename_of_injective hinj
    rw [hsupp] at he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have hlt := hp d hd
    have h0 : (d.mapDomain ![strand i, strandSucc i]) (strand i) = d 0 :=
      Finsupp.mapDomain_apply_of_injective hinj d 0
    have h1 : (d.mapDomain ![strand i, strandSucc i]) (strandSucc i) = d 1 :=
      Finsupp.mapDomain_apply_of_injective hinj d 1
    rwa [h1, h0]

/-- Filter keeping only monomials with strictly higher exponent at `a` than at `b`. -/
noncomputable def posFilter [CommSemiring R] (a b : σ) (p : MvPolynomial σ R) :
    MvPolynomial σ R :=
  let _ := Classical.decEq σ
  ∑ d ∈ p.support with d b < d a, monomial d (p.coeff d)

theorem coeff_posFilter [CommSemiring R] (a b : σ) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (posFilter a b p).coeff d = if d b < d a then p.coeff d else 0 := by
  classical
  simp only [posFilter, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hlt : d b < d a
  · by_cases hmem : d ∈ p.support
    · have hfil : d ∈ p.support.filter (fun m ↦ m b < m a) := Finset.mem_filter.mpr ⟨hmem, hlt⟩
      simp [hlt, hfil]
    · have hfil : d ∉ p.support.filter (fun m ↦ m b < m a) := fun h ↦
        hmem (Finset.mem_filter.mp h).1
      rw [notMem_support_iff] at hmem
      simp [hlt, hfil, hmem]
  · have hfil : d ∉ p.support.filter (fun m ↦ m b < m a) := fun h ↦
      hlt (Finset.mem_filter.mp h).2
    simp [hlt, hfil]

theorem isPairPos_posFilter [CommSemiring R] (a b : σ) (p : MvPolynomial σ R) :
    IsPairPos a b (posFilter a b p) := by
  intro d hd
  rw [mem_support_iff, coeff_posFilter] at hd
  by_contra hnot
  simp [hnot] at hd

private lemma swap_involution [DecidableEq σ] (a b : σ) :
    Equiv.swap a b ∘ Equiv.swap a b = id :=
  funext (Equiv.swap_apply_self a b)

private lemma coeff_rename_swap [CommSemiring R] [DecidableEq σ] (a b : σ) (p : MvPolynomial σ R)
    (d : σ →₀ ℕ) :
    (rename (Equiv.swap a b) p).coeff d = p.coeff (d.mapDomain (Equiv.swap a b)) := by
  have hinj : Function.Injective (Equiv.swap a b) := (Equiv.swap a b).injective
  have heq : (d.mapDomain (Equiv.swap a b)).mapDomain (Equiv.swap a b) = d := by
    rw [← Finsupp.mapDomain_comp, swap_involution, Finsupp.mapDomain_id]
  have h := MvPolynomial.coeff_rename_mapDomain (Equiv.swap a b) hinj p
    (d.mapDomain (Equiv.swap a b))
  rwa [heq] at h

private lemma mapDomain_swap_apply_a [DecidableEq σ] (a b : σ) (d : σ →₀ ℕ) :
    (d.mapDomain (Equiv.swap a b)) a = d b := by
  simpa only [Equiv.swap_apply_right] using
    Finsupp.mapDomain_apply_of_injective (Equiv.swap a b).injective d b

private lemma mapDomain_swap_apply_b [DecidableEq σ] (a b : σ) (d : σ →₀ ℕ) :
    (d.mapDomain (Equiv.swap a b)) b = d a := by
  simpa only [Equiv.swap_apply_left] using
    Finsupp.mapDomain_apply_of_injective (Equiv.swap a b).injective d a

/-- Canonical $\partial$-positive component of `p : MvPolynomial σ R` in the decomposition
`p = posPart a b p + symPart a b p`. -/
noncomputable def posPart [CommRing R] (a b : σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  let _ := Classical.decEq σ
  posFilter a b (p - rename (Equiv.swap a b) p)

/-- Canonical `Equiv.swap a b`-symmetric component of `p : MvPolynomial σ R` in the
decomposition `p = posPart a b p + symPart a b p`. -/
noncomputable def symPart [CommRing R] (a b : σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  p - posPart a b p

private lemma coeff_sub_poly [CommRing R] (p q : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (p - q).coeff d = p.coeff d - q.coeff d := rfl

theorem coeff_posPart [CommRing R] [DecidableEq σ] (a b : σ) (p : MvPolynomial σ R)
    (d : σ →₀ ℕ) :
    (posPart a b p).coeff d =
      if d b < d a then p.coeff d - p.coeff (d.mapDomain (Equiv.swap a b)) else 0 := by
  rw [posPart, coeff_posFilter]
  split_ifs
  · have hsw : @Equiv.swap σ (Classical.decEq σ) a b = Equiv.swap a b := by
      congr 1; exact Subsingleton.elim _ _
    rw [coeff_sub_poly, hsw, coeff_rename_swap]
  · rfl

theorem coeff_symPart [CommRing R] [DecidableEq σ] (a b : σ) (p : MvPolynomial σ R)
    (d : σ →₀ ℕ) :
    (symPart a b p).coeff d =
      if d b < d a then p.coeff (d.mapDomain (Equiv.swap a b)) else p.coeff d := by
  rw [symPart, coeff_sub_poly, coeff_posPart]
  split_ifs <;> ring

theorem posPart_add_symPart [CommRing R] (a b : σ) (p : MvPolynomial σ R) :
    posPart a b p + symPart a b p = p :=
  add_sub_cancel _ _

theorem isPairPos_posPart [CommRing R] (a b : σ) (p : MvPolynomial σ R) :
    IsPairPos a b (posPart a b p) := by
  classical
  exact isPairPos_posFilter a b _

theorem rename_swap_symPart [CommRing R] [DecidableEq σ] (a b : σ) (p : MvPolynomial σ R) :
    rename (Equiv.swap a b) (symPart a b p) = symPart a b p := by
  ext d
  rw [coeff_rename_swap, coeff_symPart, coeff_symPart]
  rw [mapDomain_swap_apply_a, mapDomain_swap_apply_b]
  have hinv : (d.mapDomain (Equiv.swap a b)).mapDomain (Equiv.swap a b) = d := by
    rw [← Finsupp.mapDomain_comp, swap_involution, Finsupp.mapDomain_id]
  rw [hinv]
  by_cases hlt : d a < d b
  · have hnot : ¬(d b < d a) := by omega
    simp [hlt, hnot]
  · by_cases hgt : d b < d a
    · have hnot : ¬(d a < d b) := by omega
      simp [hgt, hnot]
    · have heq : d a = d b := by omega
      have hsd : d.mapDomain (Equiv.swap a b) = d := by
        ext x
        conv_lhs => rw [← Equiv.swap_apply_self a b x]
        rw [Finsupp.mapDomain_apply_of_injective (Equiv.swap a b).injective]
        by_cases hxa : x = a
        · subst hxa; simp [heq]
        · by_cases hxb : x = b
          · subst hxb; simp [heq]
          · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      simp [hlt, hgt, hsd]

theorem eq_zero_of_isPairPos_of_rename_swap [CommSemiring R] [DecidableEq σ] {a b : σ}
    {p : MvPolynomial σ R} (hp : IsPairPos a b p) (hs : rename (Equiv.swap a b) p = p) :
    p = 0 := by
  classical
  ext d
  change p.coeff d = 0
  by_cases hlt : d b < d a
  · have h1 : p.coeff d = p.coeff (d.mapDomain (Equiv.swap a b)) := by
      rw [← coeff_rename_swap, hs]
    have hnot : ¬((d.mapDomain (Equiv.swap a b)) b < (d.mapDomain (Equiv.swap a b)) a) := by
      rw [mapDomain_swap_apply_a, mapDomain_swap_apply_b]; omega
    have h0 : p.coeff (d.mapDomain (Equiv.swap a b)) = 0 := by
      by_contra hne; exact hnot (hp _ (mem_support_iff.mpr hne))
    exact h1.trans h0
  · by_contra hne; exact hlt (hp _ (mem_support_iff.mpr hne))

theorem unique_pos_add_sym [CommRing R] [DecidableEq σ] {a b : σ}
    {p₁ p₂ s₁ s₂ : MvPolynomial σ R}
    (hp₁ : IsPairPos a b p₁) (hp₂ : IsPairPos a b p₂)
    (hs₁ : rename (Equiv.swap a b) s₁ = s₁) (hs₂ : rename (Equiv.swap a b) s₂ = s₂)
    (heq : p₁ + s₁ = p₂ + s₂) : p₁ = p₂ ∧ s₁ = s₂ := by
  have hdiff : p₁ - p₂ = s₂ - s₁ := by linear_combination heq
  have hp : IsPairPos a b (p₁ - p₂) := isPairPos_sub hp₁ hp₂
  have hs : rename (Equiv.swap a b) (p₁ - p₂) = p₁ - p₂ := by
    rw [hdiff, map_sub, hs₂, hs₁]
  have hz : p₁ - p₂ = 0 := eq_zero_of_isPairPos_of_rename_swap hp hs
  have hsp : p₁ = p₂ := sub_eq_zero.mp hz
  have hss : s₁ = s₂ := by rw [hsp] at heq; exact add_left_cancel heq
  exact ⟨hsp, hss⟩

/-- Variable degree of a two-variable polynomial: its degree in the first variable `0`. -/
noncomputable def varDeg [CommSemiring R] (p : MvPolynomial (Fin 2) R) : ℕ :=
  p.degreeOf 0

/-- Definitional unfolding of `varDeg`. -/
lemma varDeg_def [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    varDeg p = p.degreeOf 0 := by rfl

/-- For a symmetric 2-variable polynomial, its degrees in `X 0` and `X 1` coincide
(Remark `\ref{vardeg}`). -/
theorem degreeOf_one_eq_degreeOf_zero_of_isSymmetric [CommSemiring R]
    {p : MvPolynomial (Fin 2) R} (hp : p.IsSymmetric) :
    p.degreeOf 1 = p.degreeOf 0 := by
  have h := congrArg (MvPolynomial.degreeOf (1 : Fin 2)) ((isSymmetric_finTwo_iff p).mp hp)
  have hren : (swap2 p).degreeOf 1 = p.degreeOf 0 := by
    rw [swap2_def]
    classical
    simp only [degreeOf_eq_sup]
    apply le_antisymm
    · refine Finset.sup_le fun e he ↦ ?_
      have hsupp := support_rename_of_injective (p := p) (Equiv.swap (0 : Fin 2) 1).injective
      rw [hsupp] at he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      rw [mapDomain_swap_apply_b]
      exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 0) hd
    · refine Finset.sup_le fun d hd ↦ ?_
      have he : d.mapDomain (Equiv.swap (0 : Fin 2) 1) ∈
          (rename (Equiv.swap (0 : Fin 2) 1) p).support := by
        rw [mem_support_iff, MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap 0 1).injective]
        exact mem_support_iff.mp hd
      have hle := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) he
      rwa [mapDomain_swap_apply_b] at hle
  have h' := h.symm
  rwa [hren] at h'

/-- If a symmetric 2-variable polynomial is nonzero and homogeneous of degree `m`, then
`m ≤ 2 * varDeg p` (Remark `\ref{vardeg}`). -/
theorem homog_le_two_mul_varDeg [CommSemiring R] {p : MvPolynomial (Fin 2) R}
    (hp : p.IsSymmetric) {m : ℕ} (hm : p.IsHomogeneous m) (hne : p ≠ 0) :
    m ≤ 2 * varDeg p := by
  obtain ⟨d, hd⟩ := support_nonempty.mpr hne
  have hdeg : m = d 0 + d 1 := by
    have hsum := hm.degree_eq_sum_deg_support hd
    have hle : ∑ i ∈ d.support, d i = d 0 + d 1 :=
      (Finset.sum_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]).trans (Fin.sum_univ_two _)
    exact hsum.trans hle
  have h0 : d 0 ≤ p.degreeOf 0 := le_degreeOf_of_mem_support _ hd
  have h1 : d 1 ≤ p.degreeOf 1 := le_degreeOf_of_mem_support _ hd
  rw [degreeOf_one_eq_degreeOf_zero_of_isSymmetric hp] at h1
  rw [varDeg_def]; omega

/-- Explicit $\partial$-positive pre-image of a symmetric polynomial under `divDiff2`
(Lemma `\ref{symimdi}`). -/
noncomputable def symPreimage [CommRing R] (a b : σ) (φ : MvPolynomial σ R) : MvPolynomial σ R :=
  posFilter a b ((X a - X b) * φ)

theorem isPairPos_symPreimage [CommRing R] (a b : σ) (φ : MvPolynomial σ R) :
    IsPairPos a b (symPreimage a b φ) :=
  isPairPos_posFilter a b _

private lemma coeff_X_sub_X_mul_diag [CommRing R] [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {φ : MvPolynomial σ R} (hφ : rename (Equiv.swap a b) φ = φ) {d : σ →₀ ℕ}
    (hd : d a = d b) : ((X a - X b) * φ).coeff d = 0 := by
  rw [sub_mul, coeff_sub_poly, coeff_X_mul', coeff_X_mul']
  have hmem : a ∈ d.support ↔ b ∈ d.support := by simp [Finsupp.mem_support_iff, hd]
  split_ifs with ha hb hb2
  · have h1 : (d - Finsupp.single a 1).mapDomain (Equiv.swap a b) = d - Finsupp.single b 1 := by
      ext x
      conv_lhs => rw [← Equiv.swap_apply_self a b x]
      rw [Finsupp.mapDomain_apply_of_injective (Equiv.swap a b).injective]
      by_cases hxa : x = a
      · subst hxa; simp [hab, hd]
      · by_cases hxb : x = b
        · subst hxb; simp [hd]
        · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, Ne.symm hxa, Ne.symm hxb]
    have hcoeff : φ.coeff (d - Finsupp.single a 1) = φ.coeff (d - Finsupp.single b 1) := by
      have hc := coeff_rename_swap a b φ (d - Finsupp.single a 1)
      rw [hφ, h1] at hc; exact hc
    simp [hcoeff]
  · exact absurd (hmem.mp ha) hb
  · exact absurd (hmem.mpr hb2) ha
  · simp

theorem symPreimage_sub_rename_swap [CommRing R] [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {φ : MvPolynomial σ R} (hφ : rename (Equiv.swap a b) φ = φ) :
    symPreimage a b φ - rename (Equiv.swap a b) (symPreimage a b φ) = (X a - X b) * φ := by
  ext d
  set g : MvPolynomial σ R := (X a - X b) * φ
  have hsg : rename (Equiv.swap a b) g = -g := by
    simp only [g, map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, hφ]
    ring
  have hgcoeff : g.coeff (d.mapDomain (Equiv.swap a b)) = -g.coeff d := by
    rw [← coeff_rename_swap, hsg]; rfl
  rw [coeff_sub_poly, coeff_rename_swap, symPreimage, coeff_posFilter, coeff_posFilter,
    mapDomain_swap_apply_a, mapDomain_swap_apply_b]
  by_cases hgt : d b < d a
  · have hnot : ¬(d a < d b) := by omega
    simp [g, hgt, hnot]
  · by_cases hlt : d a < d b
    · simp [g, hgt, hlt, hgcoeff]
    · have heq : d a = d b := by omega
      simp [g, hgt, hlt, (coeff_X_sub_X_mul_diag hab hφ heq).symm]

theorem swapDividedDiff_symPreimage [CommRing R] [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {φ : MvPolynomial σ R} (hφ : rename (Equiv.swap a b) φ = φ) :
    swapDividedDiff hab (symPreimage a b φ) = φ := by
  rw [swapDividedDiff_eq_iff, symPreimage_sub_rename_swap hab hφ]

/-- **Lemma 4 (`\ref{symimdi}`)**: `divDiff2` restricts to a bijection from $\partial$-positive
two-variable polynomials onto symmetric two-variable polynomials. -/
theorem divDiff2_bijOn_isPos2 [CommRing R] :
    Set.BijOn (divDiff2 : MvPolynomial (Fin 2) R → MvPolynomial (Fin 2) R)
      {p | IsPos2 p} {φ | φ.IsSymmetric} := by
  refine ⟨fun p _ ↦ isSymmetric_divDiff2 p, fun p hp q hq heq ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hdiff : IsPos2 (p - q) := isPairPos_sub hp hq
    have hs : rename (Equiv.swap (0 : Fin 2) 1) (p - q) = p - q := by
      have h0 : divDiff2 (p - q) = 0 := by rw [map_sub, heq, sub_self]
      rw [divDiff2_eq_zero_iff, swap2_def] at h0; exact h0
    exact sub_eq_zero.mp (eq_zero_of_isPairPos_of_rename_swap hdiff hs)
  · refine ⟨symPreimage 0 1 φ, isPairPos_symPreimage 0 1 φ, ?_⟩
    exact swapDividedDiff_symPreimage (by decide : (0 : Fin 2) ≠ 1)
      (by rw [← swap2_def]; exact (isSymmetric_finTwo_iff φ).mp hφ)

/-- Unique $\partial$-positive pre-image characterization (Lemma `\ref{symimdi}`). -/
theorem existsUnique_isPos2_divDiff2_eq [CommRing R] {φ : MvPolynomial (Fin 2) R}
    (hφ : φ.IsSymmetric) : ∃! p : MvPolynomial (Fin 2) R, IsPos2 p ∧ divDiff2 p = φ := by
  have hpre : divDiff2 (symPreimage 0 1 φ) = φ :=
    swapDividedDiff_symPreimage (by decide : (0 : Fin 2) ≠ 1)
      (by rw [← swap2_def]; exact (isSymmetric_finTwo_iff φ).mp hφ)
  exact ⟨symPreimage 0 1 φ, ⟨isPairPos_symPreimage 0 1 φ, hpre⟩,
    fun q ⟨hq, hdq⟩ ↦ divDiff2_bijOn_isPos2.injOn hq (isPairPos_symPreimage 0 1 φ)
      (hdq.trans hpre.symm)⟩

theorem symPreimage_isHomogeneous [CommRing R] {φ : MvPolynomial (Fin 2) R}
    {m : ℕ} (hm : φ.IsHomogeneous m) :
    (symPreimage 0 1 φ).IsHomogeneous (m + 1) := by
  classical
  have hhom : ((X 0 - X 1 : MvPolynomial (Fin 2) R) * φ).IsHomogeneous (m + 1) := by
    rw [add_comm]; exact ((isHomogeneous_X R 0).sub (isHomogeneous_X R 1)).mul hm
  intro d hd
  have hcoeff : (symPreimage 0 1 φ).coeff d ≠ 0 := hd
  rw [symPreimage, coeff_posFilter] at hcoeff
  split_ifs at hcoeff with hlt
  · exact hhom hcoeff
  · exact absurd rfl hcoeff

theorem totalDegree_divDiff2_le [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (divDiff2 p).totalDegree ≤ p.totalDegree - 1 := by
  rw [divDiff2_def]
  exact totalDegree_swapDividedDiff_le (by decide : (0 : Fin 2) ≠ 1) p

theorem totalDegree_of_isPos2_eq [CommRing R] {p : MvPolynomial (Fin 2) R} (hp : IsPos2 p)
    (hne : p ≠ 0) : p.totalDegree = (divDiff2 p).totalDegree + 1 := by
  have hmul := mul_divDiff2 p
  have hpos_deg : 0 < p.totalDegree := by
    obtain ⟨d, hd⟩ := support_nonempty.mpr hne
    have hlt := hp d hd
    have hle : d.sum (fun _ e ↦ e) ≤ p.totalDegree := le_totalDegree hd
    have hsum : d.sum (fun _ e ↦ e) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    omega
  have hd_sub : (p - swap2 p).totalDegree = p.totalDegree := by
    apply le_antisymm
    · rw [sub_eq_add_neg]
      refine (totalDegree_add _ _).trans (max_le le_rfl ?_)
      rw [← neg_one_smul R (swap2 p)]
      refine (totalDegree_smul_le _ _).trans ?_
      rw [swap2_def]; exact totalDegree_rename_le _ _
    · rw [totalDegree_eq]
      obtain ⟨d, hd, hdeq⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hne)
        fun m ↦ Multiset.card (Finsupp.toMultiset m)
      have hd_pos : d 1 < d 0 := hp d hd
      have hc_swap : (swap2 p).coeff d = 0 := by
        rw [swap2_def, coeff_rename_swap]
        by_contra hc
        have hlt := hp _ (mem_support_iff.mpr hc)
        rw [mapDomain_swap_apply_a, mapDomain_swap_apply_b] at hlt
        omega
      have hc_ne : (p - swap2 p).coeff d ≠ 0 := by
        rw [coeff_sub_poly, hc_swap, sub_zero]; exact mem_support_iff.mp hd
      rw [hdeq, totalDegree_eq]
      exact Finset.le_sup (f := fun m ↦ Multiset.card (Finsupp.toMultiset m))
        (mem_support_iff.mpr hc_ne)
  have hdiv_ne : divDiff2 p ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul
    have := congrArg MvPolynomial.totalDegree hmul
    rw [totalDegree_zero, hd_sub] at this; omega
  have hsub_le := totalDegree_divDiff2_le p
  have hmul_le : p.totalDegree ≤ 1 + (divDiff2 p).totalDegree := by
    obtain ⟨d₀, hd₀⟩ := support_nonempty.mpr hne
    let _ : Nontrivial R := ⟨⟨p.coeff d₀, 0, mem_support_iff.mp hd₀⟩⟩
    rw [← hd_sub, ← hmul]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    rw [sub_eq_add_neg, ← neg_one_smul R (X 1 : MvPolynomial (Fin 2) R)]
    exact (totalDegree_add _ _).trans
      (max_le (totalDegree_X (0 : Fin 2)).le
        ((totalDegree_smul_le _ _).trans (totalDegree_X (1 : Fin 2)).le))
  omega

end Positivity

end Papers.arxiv_2404_19395
