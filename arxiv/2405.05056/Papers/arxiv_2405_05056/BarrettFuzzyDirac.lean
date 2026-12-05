module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.FuzzyGeometry

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Barrett's Characterization Theorem and `(0, 1)` Fuzzy Dirac Operators

This module formalizes Barrett's characterization theorem (`thm:Barrett_fuzzy_Diracs`, Section 2.1,
lines 198–213) for Dirac operators on signature `(p, q)` fuzzy geometries, its converse, the
complete classification of signature `(0, 1)` fuzzy Dirac operators as Hermitian commutators
`[H, ·]` (`lines 214–220`), and a concrete `N = 2` non-vacuity witness from Khalkhali, Pagliaroli,
and Verhoeven, *Large N limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`). All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.05056».leftMulLM`, `rightMulLM`,
  `orderOne_endo_eq_leftMul_add_rightMul` — classification of `ℂ`-linear endomorphisms `T` of
  `M_N(ℂ)` satisfying `[[T, L_A], R_B] = 0` as `T(X) = K X + X L`.
* `Papers.«arxiv-2405.05056».cliffordProdRaw`, `cliffordPhase`, `cliffordAdjointSign`,
  `cliffordBasisElem`, `conjV_cliffordBasisElem`, `star_cliffordBasisElem`,
  `span_cliffordBasisElem_eq_top`, `exists_cliffordBasis_finset` — `J_V`-real Clifford monomials
  and Burnside/Jacobson density spanning of `End_ℂ(V)`.
* `Papers.«arxiv-2405.05056».barrett_fuzzy_dirac_char`, `barrett_fuzzy_dirac_converse` —
  Barrett's characterization of fuzzy Dirac operators and its converse.
* `Papers.«arxiv-2405.05056».fuzzy01_dirac_eq_fuzzyDiracOp`, `fuzzyDiracOp_eq_iff`,
  `exists_fuzzyGeometry01_fin_two` — complete classification of `(0, 1)` fuzzy Dirac operators and
  genuine `N = 2` non-vacuity witness.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate ContinuousLinearMap InnerProductSpace Matrix

namespace Papers.arxiv_2405_05056

/-! ### 1. Matrix-unit classification of order-one endomorphisms -/

/-- Left multiplication by `A` as a `ℂ`-linear endomorphism of `M_N(ℂ)`. -/
def leftMulLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun X := A * X
  map_add' := Matrix.mul_add A
  map_smul' := Matrix.mul_smul A

/-- Right multiplication by `B` as a `ℂ`-linear endomorphism of `M_N(ℂ)`. -/
def rightMulLM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun X := X * B
  map_add' X Y := Matrix.add_mul X Y B
  map_smul' c X := Matrix.smul_mul c X B

/-- Evaluation of `leftMulLM`. -/
@[simp] theorem leftMulLM_apply {N : ℕ} (A X : Matrix (Fin N) (Fin N) ℂ) :
    leftMulLM A X = A * X := by dsimp [leftMulLM]

/-- Evaluation of `rightMulLM`. -/
@[simp] theorem rightMulLM_apply {N : ℕ} (B X : Matrix (Fin N) (Fin N) ℂ) :
    rightMulLM B X = X * B := by dsimp [rightMulLM]

private theorem single_mul_single_eq {N : ℕ} (i k j : Fin N) :
    Matrix.single i k (1 : ℂ) * Matrix.single k j (1 : ℂ) = Matrix.single i j (1 : ℂ) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k _ (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  · by_cases hir : i = r <;> by_cases hjc : j = c <;> simp [hir, hjc]
  · intro l _ hl; simp [hl.symm]

/-- **Matrix-unit order-one classification**: any `ℂ`-linear endomorphism `T` of `M_N(ℂ)`
satisfying `[[T, L_A], R_B] = 0` for all `A, B` has the form `T(X) = K X + X L`. -/
theorem orderOne_endo_eq_leftMul_add_rightMul {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hT : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
      Commute (T ∘ₗ leftMulLM A - leftMulLM A ∘ₗ T) (rightMulLM B)) :
    ∃ K L : Matrix (Fin N) (Fin N) ℂ, ∀ X : Matrix (Fin N) (Fin N) ℂ, T X = K * X + X * L := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, 0, fun _ ↦ Subsingleton.elim _ _⟩
  · have hprod : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
        T (A * B) = T A * B + A * T B - A * T 1 * B := fun A B ↦ by
      have hc := congrArg (fun f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ ↦ f 1)
        (hT A B)
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply,
        leftMulLM_apply, rightMulLM_apply, Matrix.mul_one, Matrix.one_mul] at hc
      calc
        T (A * B) = (T (A * B) - A * T B) + A * T B := by abel
        _ = (T A - A * T 1) * B + A * T B := by rw [← hc]
        _ = T A * B + A * T B - A * T 1 * B := by rw [Matrix.sub_mul]; abel
    let i₀ : Fin N := ⟨0, hN⟩
    let E (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ := Matrix.single i j 1
    refine ⟨Matrix.of (fun r i ↦ T (E i i₀) r i₀) - T 1 i₀ i₀ • 1,
      Matrix.of (fun j c ↦ T (E i₀ j) i₀ c), fun X ↦ ?_⟩
    have hX : T X = ∑ i : Fin N, ∑ j : Fin N, X i j • T (E i j) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Matrix.single i j (X i j) = X i j • E i j by
        dsimp [E]; rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
    rw [hX]; ext r c
    have hunit : ∀ i j : Fin N, T (E i j) r c =
        (if j = c then T (E i i₀) r i₀ else 0) +
          (if i = r then T (E i₀ j) i₀ c else 0) -
          (if i = r then if j = c then T 1 i₀ i₀ else 0 else 0) := fun i j ↦ by
      dsimp [E]
      rw [(single_mul_single_eq i i₀ j).symm, hprod]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply,
        mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      by_cases hir : i = r <;> by_cases hjc : j = c <;> simp [hir, hjc]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hunit, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum1 : (∑ i : Fin N, ∑ j : Fin N, X i j * if j = c then T (E i i₀) r i₀ else 0) =
        ∑ i : Fin N, T (E i i₀) r i₀ * X i c := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm (X i c) _
    have hsum2 : (∑ i : Fin N, ∑ j : Fin N, X i j * if i = r then T (E i₀ j) i₀ c else 0) =
        ∑ j : Fin N, X r j * T (E i₀ j) i₀ c := by
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum3 :
        (∑ i : Fin N, ∑ j : Fin N,
          X i j * if i = r then if j = c then T 1 i₀ i₀ else 0 else 0) =
        T 1 i₀ i₀ * X r c := by
      rw [Finset.sum_eq_single r (fun i _ hir ↦ by simp [hir])
          (fun hr ↦ absurd (Finset.mem_univ r) hr),
        Finset.sum_eq_single c (fun j _ hjc ↦ by simp [hjc])
          (fun hc ↦ absurd (Finset.mem_univ c) hc)]
      simp [mul_comm]
    rw [hsum1, hsum2, hsum3]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring

/-! ### 2. Real Clifford monomials and Burnside/Jacobson density spanning -/

section CliffordBasis

/-- Ordered Clifford monomial `∏_{i ∈ I} γ_i` (sorted in increasing index order). -/
def cliffordProdRaw {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) :
    V →L[ℂ] V :=
  ((I.sort (· ≤ ·)).map M.gamma).prod

/-- Definitional expansion of `cliffordProdRaw`. -/
theorem cliffordProdRaw_def {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) :
    cliffordProdRaw M I = ((I.sort (· ≤ ·)).map M.gamma).prod := by dsimp [cliffordProdRaw]

/-- Phase `c_I ∈ {1, i}` making `c_I • cliffordProdRaw M I` commute with `M.conjV`. -/
def cliffordPhase {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) : ℂ :=
  if M.etaV ^ I.card = 1 then 1 else Complex.I

/-- Definitional expansion of `cliffordPhase`. -/
theorem cliffordPhase_def {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) :
    cliffordPhase M I = if M.etaV ^ I.card = 1 then 1 else Complex.I := by dsimp [cliffordPhase]

/-- Sign `σ_I ∈ {1, -1}` in `(ω_I)^* = σ_I • ω_I`. -/
def cliffordAdjointSign {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) : ℤ :=
  M.etaV ^ I.card * (∏ i ∈ I, cliffordSign p i) * (-1 : ℤ) ^ (I.card * (I.card - 1) / 2)

/-- Definitional expansion of `cliffordAdjointSign`. -/
theorem cliffordAdjointSign_def {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (I : Finset (Fin (p + q))) :
    cliffordAdjointSign M I =
      M.etaV ^ I.card * (∏ i ∈ I, cliffordSign p i) * (-1 : ℤ) ^ (I.card * (I.card - 1) / 2) := by
  dsimp [cliffordAdjointSign]

/-- `J_V`-real Clifford monomial `ω_I = c_I • ∏_{i ∈ I} γ_i`. -/
def cliffordBasisElem {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) :
    V →L[ℂ] V :=
  cliffordPhase M I • cliffordProdRaw M I

/-- Definitional expansion of `cliffordBasisElem`. -/
theorem cliffordBasisElem_def {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) :
    cliffordBasisElem M I = cliffordPhase M I • cliffordProdRaw M I := by dsimp [cliffordBasisElem]

/-- `cliffordPhase M I` is always nonzero. -/
theorem cliffordPhase_ne_zero {p q : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (M : CliffordModule p q V) (I : Finset (Fin (p + q))) :
    cliffordPhase M I ≠ 0 := by dsimp [cliffordPhase]; split_ifs <;> simp

/-- `cliffordAdjointSign M I` squares to `1`. -/
@[simp] theorem cliffordAdjointSign_sq {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (I : Finset (Fin (p + q))) : cliffordAdjointSign M I ^ 2 = 1 := by
  dsimp [cliffordAdjointSign]
  rw [mul_pow, mul_pow, pow_right_comm M.etaV I.card 2, M.etaV_sq, one_pow, one_mul,
    ← Finset.prod_pow, Finset.prod_eq_one fun i _ ↦ cliffordSign_sq p i, one_mul, ← pow_mul]
  simp

private theorem etaV_pow_eq_one_or_neg_one {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V) (k : ℕ) :
    M.etaV ^ k = 1 ∨ M.etaV ^ k = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [pow_right_comm, M.etaV_sq, one_pow, one_pow])

private theorem conjV_list_prod_gamma {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (L : List (Fin (p + q))) (v : V) :
    M.conjV ((L.map M.gamma).prod v) = (M.etaV ^ L.length) • (L.map M.gamma).prod (M.conjV v) := by
  induction L generalizing v with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      M.conjV_gamma, ih, map_zsmul, List.length_cons, pow_succ', mul_smul]

/-- `cliffordBasisElem M I` commutes with `M.conjV`. -/
theorem conjV_cliffordBasisElem {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (I : Finset (Fin (p + q))) (v : V) :
    M.conjV (cliffordBasisElem M I v) = cliffordBasisElem M I (M.conjV v) := by
  dsimp [cliffordBasisElem, cliffordProdRaw, cliffordPhase]
  simp only [smul_apply, map_smulₛₗ, conjV_list_prod_gamma, Finset.length_sort]
  rcases etaV_pow_eq_one_or_neg_one M I.card with h1 | hm1
  · rw [h1]; simp
  · rw [hm1]
    have hite : (if (-1 : ℤ) = 1 then (1 : ℂ) else Complex.I) = Complex.I :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [hite, Complex.conj_I, neg_one_zsmul, smul_neg, neg_smul, neg_neg]

private theorem list_prod_gamma_mul_right_of_notMem {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    {a : Fin (p + q)} {L : List (Fin (p + q))} (ha : a ∉ L) :
    (L.map M.gamma).prod * M.gamma a =
      ((-1 : ℤ) ^ L.length : ℂ) • (M.gamma a * (L.map M.gamma).prod) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hab : a ≠ b := fun h ↦ ha (h ▸ List.mem_cons_self)
    simp only [List.map_cons, List.prod_cons, mul_assoc,
      ih fun h ↦ ha (List.mem_cons_of_mem b h), mul_smul_comm]
    rw [← mul_assoc (M.gamma b), M.gamma_anticomm hab.symm, neg_mul, mul_assoc, smul_neg,
      List.length_cons, pow_succ', Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul]

private theorem list_reverse_prod_gamma {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    {L : List (Fin (p + q))} (hnd : L.Nodup) :
    (L.reverse.map M.gamma).prod =
      ((-1 : ℤ) ^ (L.length * (L.length - 1) / 2) : ℂ) • (L.map M.gamma).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih hnd.2, smul_mul_assoc,
      list_prod_gamma_mul_right_of_notMem M (by simpa using hnd.1), smul_smul,
      List.length_cons, Nat.add_sub_cancel]
    congr 2
    have hdiv : (L.length + 1) * L.length / 2 = L.length + L.length * (L.length - 1) / 2 := by
      cases L with
      | nil => simp
      | cons b L' =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have hlin : (L'.length + 1 + 1) * (L'.length + 1) =
            2 * (L'.length + 1) + (L'.length + 1) * L'.length := by ring
        rw [hlin, Nat.mul_add_div (by decide : 0 < 2)]
    rw [hdiv, pow_add]; push_cast; ring

private theorem star_list_prod_gamma {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (L : List (Fin (p + q))) :
    star (L.map M.gamma).prod =
      ((L.map fun i ↦ (cliffordSign p i : ℂ)).prod) • (L.reverse.map M.gamma).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, star_mul, ih, M.star_gamma, List.reverse_cons,
      List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one, mul_smul_comm,
      smul_mul_assoc, smul_smul]

/-- Adjoint formula `(ω_I)^* = σ_I • ω_I` with `σ_I = cliffordAdjointSign M I ∈ {1, -1}`. -/
theorem star_cliffordBasisElem {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (I : Finset (Fin (p + q))) :
    star (cliffordBasisElem M I) = (cliffordAdjointSign M I : ℂ) • cliffordBasisElem M I := by
  dsimp [cliffordBasisElem, cliffordProdRaw, cliffordAdjointSign]
  have hprod_sign :
      ((I.sort (· ≤ ·)).map fun i ↦ (cliffordSign p i : ℂ)).prod =
        ∏ i ∈ I, (cliffordSign p i : ℂ) := by
    rw [← List.prod_toFinset (fun i ↦ (cliffordSign p i : ℂ)) (I.sort_nodup (· ≤ ·)),
      Finset.sort_toFinset]
  rw [star_smul, star_list_prod_gamma M (I.sort (· ≤ ·)),
    list_reverse_prod_gamma M (I.sort_nodup (· ≤ ·)), Finset.length_sort, hprod_sign,
    smul_smul, smul_smul]
  have hphase : star (cliffordPhase M I) = (M.etaV ^ I.card : ℂ) • cliffordPhase M I := by
    dsimp [cliffordPhase]
    rcases etaV_pow_eq_one_or_neg_one M I.card with h1 | hm1
    · have h1' : (M.etaV : ℂ) ^ I.card = 1 := by exact_mod_cast h1
      rw [h1, h1']; simp
    · have hm1' : (M.etaV : ℂ) ^ I.card = -1 := by exact_mod_cast hm1
      have hite : (if (-1 : ℤ) = 1 then (1 : ℂ) else Complex.I) = Complex.I :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      rw [hm1, hm1', hite]; simp
  rw [hphase, smul_smul]; congr 1; push_cast; ring

private theorem toFinset_sort_eq_self {α : Type*} [LinearOrder α] [DecidableEq α]
    (L : List α) (hsort : L.Pairwise (· ≤ ·)) (hnd : L.Nodup) :
    L.toFinset.sort (· ≤ ·) = L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hsort
    rw [List.nodup_cons] at hnd
    have ha_notMem : a ∉ L.toFinset := mt List.mem_toFinset.mp hnd.1
    rw [List.toFinset_cons, ← Finset.cons_eq_insert a L.toFinset ha_notMem,
      Finset.sort_cons (· ≤ ·) (fun b hb ↦ hsort.1 b (List.mem_toFinset.mp hb)) ha_notMem,
      ih hsort.2 hnd.2]

private theorem sort_pairwise_lt {α : Type*} [LinearOrder α] (J : Finset α) :
    (J.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((J.pairwise_sort (· ≤ ·)).and (J.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

private theorem gamma_mul_sorted_list_prod {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (L : List (Fin (p + q))) (hL : L.Pairwise (· < ·)) (i : Fin (p + q)) :
    ∃ (c : ℂ) (L' : List (Fin (p + q))),
      L'.Pairwise (· < ·) ∧
      (∀ b ∈ L', b = i ∨ b ∈ L) ∧
      M.gamma i * (L.map M.gamma).prod = c • (L'.map M.gamma).prod := by
  induction L generalizing i with
  | nil =>
    refine ⟨1, [i], List.pairwise_singleton _ _,
      fun b hb ↦ Or.inl (List.mem_singleton.mp hb), ?_⟩
    simp
  | cons a L ih =>
    have hL' : L.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
    have haL : ∀ b ∈ L, a < b := (List.pairwise_cons.mp hL).1
    rcases lt_trichotomy i a with hia | rfl | hai
    · refine ⟨1, i :: a :: L,
        List.pairwise_cons.mpr
          ⟨fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ hia) fun hbL ↦ lt_trans hia (haL b hbL), hL⟩,
        fun b hb ↦ (List.mem_cons.mp hb).imp_left id, ?_⟩
      simp
    · refine ⟨cliffordSign p i, L, hL', fun b hb ↦ Or.inr (List.mem_cons_of_mem i hb), ?_⟩
      rw [List.map_cons, List.prod_cons, ← mul_assoc, M.gamma_sq i, smul_mul_assoc, one_mul]
    · obtain ⟨c, L₁, hL₁, hmem₁, heq₁⟩ := ih hL' i
      have haL₁ : ∀ b ∈ L₁, a < b := fun b hb ↦ (hmem₁ b hb).elim (· ▸ hai) (haL b)
      refine ⟨-c, a :: L₁, List.pairwise_cons.mpr ⟨haL₁, hL₁⟩, fun b hb ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb₁
        · exact Or.inr List.mem_cons_self
        · exact (hmem₁ b hb₁).imp_right (List.mem_cons_of_mem a)
      · rw [List.map_cons, List.prod_cons, ← mul_assoc, M.gamma_anticomm (ne_of_gt hai),
          neg_mul, mul_assoc, heq₁, mul_smul_comm, ← neg_smul, List.map_cons, List.prod_cons]

/-- **Burnside / Jacobson density surjectivity**: the Clifford generators generate all of
`End_ℂ(V)` on an irreducible finite-dimensional Clifford module `V`. -/
theorem span_cliffordBasisElem_eq_top {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V) :
    Submodule.span ℂ
      (Set.range fun I : Finset (Fin (p + q)) ↦ (cliffordBasisElem M I : V →ₗ[ℂ] V)) = ⊤ := by
  classical
  let A := Algebra.adjoin ℂ (Set.range fun i ↦ (M.gamma i : V →ₗ[ℂ] V))
  have : IsSimpleModule A V := M.isSimpleModule
  have hA_top : A = ⊤ := by
    refine top_unique fun f _ ↦ ?_
    let f' : Module.End (Module.End A V) V :=
      { toFun := f, map_add' := f.map_add
        map_smul' := fun φ v ↦ by
          have h1 := TauCeti.endAlgEquivSelfOfIsSimpleModule_smul (k := ℂ) φ v
          have h2 := TauCeti.endAlgEquivSelfOfIsSimpleModule_smul (k := ℂ) φ (f v)
          change f (φ v) = φ (f v)
          rw [← h1, ← h2, f.map_smul] }
    let bV := Module.finBasis ℂ V
    obtain ⟨a, ha⟩ := jacobson_density f' (Finset.univ.image bV)
    have hfa : f = (a : V →ₗ[ℂ] V) :=
      bV.ext fun idx ↦ ha (bV idx) (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
    rw [hfa]; exact a.2
  let S : Submodule ℂ (V →ₗ[ℂ] V) :=
    Submodule.span ℂ (Set.range fun I : Finset (Fin (p + q)) ↦ (cliffordProdRaw M I : V →ₗ[ℂ] V))
  have hraw : S = ⊤ := by
    have hadj : Submodule.span ℂ
        (Submonoid.closure (Set.range fun i ↦ (M.gamma i : V →ₗ[ℂ] V)) : Set (V →ₗ[ℂ] V)) = ⊤ := by
      rw [← Algebra.adjoin_eq_span]; exact congrArg Subalgebra.toSubmodule hA_top
    rw [eq_top_iff, ← hadj]
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    have hmul : ∀ y ∈ S, x * y ∈ S := by
      induction hx using Submonoid.closure_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        intro y hy
        refine Submodule.span_induction ?_ (by simp)
          (fun u v _ _ hu hv ↦ by rw [mul_add]; exact S.add_mem hu hv)
          (fun c u _ hu ↦ by rw [mul_smul_comm]; exact S.smul_mem c hu) hy
        rintro _ ⟨I, rfl⟩
        obtain ⟨c, L', hL', _, heq⟩ :=
          gamma_mul_sorted_list_prod M (I.sort (· ≤ ·)) (sort_pairwise_lt I) i
        have hsort := toFinset_sort_eq_self L' (hL'.imp le_of_lt) (hL'.imp ne_of_lt)
        have hlin : (M.gamma i : V →ₗ[ℂ] V) * (cliffordProdRaw M I : V →ₗ[ℂ] V) =
            c • (cliffordProdRaw M L'.toFinset : V →ₗ[ℂ] V) := by
          ext v
          simpa [cliffordProdRaw, hsort, mul_apply_eq_comp] using
            congrArg (fun L : V →L[ℂ] V ↦ L v) heq
        rw [hlin]
        exact S.smul_mem c (Submodule.subset_span ⟨L'.toFinset, rfl⟩)
      | one => intro y hy; simpa using hy
      | mul x₁ x₂ _ _ ih₁ ih₂ => intro y hy; rw [mul_assoc]; exact ih₁ _ (ih₂ y hy)
    have hone : (1 : V →ₗ[ℂ] V) ∈ S := by
      have h1 : (1 : V →ₗ[ℂ] V) = (cliffordProdRaw M ∅ : V →ₗ[ℂ] V) := by simp [cliffordProdRaw]
      rw [h1]; exact Submodule.subset_span ⟨∅, rfl⟩
    simpa using hmul 1 hone
  rw [eq_top_iff, ← hraw, Submodule.span_le]
  rintro _ ⟨I, rfl⟩
  dsimp only
  have heq : (cliffordProdRaw M I : V →ₗ[ℂ] V) =
      (cliffordPhase M I)⁻¹ • (cliffordBasisElem M I : V →ₗ[ℂ] V) := by
    ext v; simp [cliffordBasisElem, smul_smul, inv_mul_cancel₀ (cliffordPhase_ne_zero M I)]
  rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

/-- Existence of a basis subset `ℐ : Finset (Finset (Fin (p + q)))` such that
`{cliffordBasisElem M I | I ∈ ℐ}` forms a `ℂ`-basis of `V →ₗ[ℂ] V`. -/
theorem exists_cliffordBasis_finset {p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V) :
    ∃ ℐ : Finset (Finset (Fin (p + q))),
      LinearIndependent ℂ (fun I : ℐ ↦ (cliffordBasisElem M I.1 : V →ₗ[ℂ] V)) ∧
      Submodule.span ℂ
        (Set.range fun I : ℐ ↦ (cliffordBasisElem M I.1 : V →ₗ[ℂ] V)) = ⊤ := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ :=
    exists_linearIndependent' ℂ (fun I : Finset (Fin (p + q)) ↦ (cliffordBasisElem M I : V →ₗ[ℂ] V))
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let ℐ : Finset (Finset (Fin (p + q))) := Finset.univ.image a
  let e : κ ≃ ℐ := Equiv.ofBijective (fun k ↦ ⟨a k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
    ⟨fun _ _ h ↦ ha_inj (Subtype.ext_iff.mp h),
     fun ⟨_, hI⟩ ↦ by rcases Finset.mem_image.mp hI with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩
  refine ⟨ℐ, (linearIndependent_equiv e).mp hli, ?_⟩
  rw [← span_cliffordBasisElem_eq_top M, ← hspan]
  congr 1; ext x
  simp only [Set.mem_range, Function.comp_apply, Subtype.exists, Finset.mem_image,
    Finset.mem_univ, true_and, ℐ]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨a k, ⟨k, rfl⟩, h⟩⟩

end CliffordBasis

/-! ### 3. Barrett's characterization theorem (`thm:Barrett_fuzzy_Diracs`, lines 200–213) -/

section BarrettTheorem

private theorem entrywiseCLM_smul (N : ℕ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (c : ℂ) (Q : V →L[ℂ] V) :
    entrywiseCLM N (c • Q) = c • entrywiseCLM N Q := by
  ext X i j; simp

private theorem star_matLeftMulCLM (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A : Matrix (Fin N) (Fin N) ℂ) :
    star (matLeftMulCLM N V A) = matLeftMulCLM N V Aᴴ := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_matLeftMulCLM]

private theorem star_matRightMulCLM (N : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A : Matrix (Fin N) (Fin N) ℂ) :
    star (matRightMulCLM N V A) = matRightMulCLM N V Aᴴ := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_matRightMulCLM]

private theorem star_entrywiseCLM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (N : ℕ) (Q : V →L[ℂ] V) :
    star (entrywiseCLM N Q) = entrywiseCLM N (star Q) := by
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_entrywiseCLM,
    ← ContinuousLinearMap.star_eq_adjoint]

/-- **Barrett's Theorem**: every Dirac operator `D` of a signature `(p, q)` fuzzy geometry expands
along a linearly independent Clifford monomial family `{ω_I | I ∈ ℐ}` as
`D(A ⊗ v) = ∑ I, (K_I A + ε' A K_I^*) ⊗ ω_I v` with each `K_I` Hermitian or skew-Hermitian. -/
theorem barrett_fuzzy_dirac_char {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (G : FuzzyGeometry N p q V) :
    ∃ (ℐ : Finset (Finset (Fin (p + q))))
      (K : ℐ → Matrix (Fin N) (Fin N) ℂ),
      LinearIndependent ℂ (fun I : ℐ ↦ (cliffordBasisElem G.clifford I.1 : V →ₗ[ℂ] V)) ∧
      (∀ I : ℐ, (K I)ᴴ = (cliffordAdjointSign G.clifford I.1 : ℂ) • K I) ∧
      (∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : V),
        G.diracOp (matTensor A v) =
          ∑ I : ℐ, matTensor
            (K I * A + (koEpsPrime ((q : ℤ) - (p : ℤ)) : ℂ) • (A * (K I)ᴴ))
            (cliffordBasisElem G.clifford I.1 v)) := by
  obtain ⟨ℐ, hli, hspan⟩ := exists_cliffordBasis_finset G.clifford
  let bEnd : Module.Basis ℐ ℂ (V →ₗ[ℂ] V) := Module.Basis.mk hli (le_of_eq hspan.symm)
  have hbEnd_apply : ∀ I : ℐ, bEnd I = (cliffordBasisElem G.clifford I.1 : V →ₗ[ℂ] V) :=
    fun I ↦ Module.Basis.mk_apply hli (le_of_eq hspan.symm) I
  let evalLM (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : V →ₗ[ℂ] V :=
    { toFun := fun v ↦ G.diracOp (matTensor A v) i j
      map_add' := fun v w ↦ by simp [matTensor_add_right, map_add]
      map_smul' := fun c v ↦ by simp [matTensor_smul_right, map_smul] }
  let T (I : ℐ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun A ↦ Matrix.of fun i j ↦ bEnd.repr (evalLM A i j) I
      map_add' := fun A B ↦ by
        ext i j
        have heq : evalLM (A + B) i j = evalLM A i j + evalLM B i j := by
          ext v; simp [evalLM, matTensor_add_left, map_add]
        simp [heq]
      map_smul' := fun c A ↦ by
        ext i j
        have heq : evalLM (c • A) i j = c • evalLM A i j := by
          ext v; simp [evalLM, matTensor_smul_left, map_smul]
        simp [heq] }
  have hdecomp : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : V),
      G.diracOp (matTensor A v) =
        ∑ I : ℐ, matTensor (T I A) (cliffordBasisElem G.clifford I.1 v) := fun A v ↦ by
    ext i j
    simp only [Matrix.sum_apply, matTensor_apply, T, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply]
    simpa [evalLM, hbEnd_apply, LinearMap.sum_apply, LinearMap.smul_apply] using
      (congrArg (fun L : V →ₗ[ℂ] V ↦ L v) (bEnd.sum_repr (evalLM A i j))).symm
  have huniq : ∀ (M : ℐ → Matrix (Fin N) (Fin N) ℂ),
      (∀ v : V, ∑ I : ℐ, matTensor (M I) (cliffordBasisElem G.clifford I.1 v) = 0) →
      ∀ I : ℐ, M I = 0 := fun M hM I ↦ by
    ext i j
    refine Fintype.linearIndependent_iff.mp bEnd.linearIndependent (fun J ↦ M J i j) ?_ I
    ext v
    simpa [Matrix.sum_apply, matTensor_apply, hbEnd_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] using congrArg (fun X : Matrix (Fin N) (Fin N) V ↦ X i j) (hM v)
  have hT_ord1 : ∀ (I : ℐ) (A B : Matrix (Fin N) (Fin N) ℂ),
      Commute (T I ∘ₗ leftMulLM A - leftMulLM A ∘ₗ T I) (rightMulLM B) := fun I A B ↦ by
    ext X i j
    simp only [mul_apply_eq_comp]
    refine congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j)
      (sub_eq_zero.mp (huniq (fun J ↦
        (T J ∘ₗ leftMulLM A - leftMulLM A ∘ₗ T J) (rightMulLM B X) -
          rightMulLM B ((T J ∘ₗ leftMulLM A - leftMulLM A ∘ₗ T J) X)) (fun v ↦ ?_) I))
    have hc := congrArg
      (fun L : Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V ↦ L (matTensor X v))
      (G.orderOne A B)
    simp only [mul_apply_eq_comp, sub_apply] at hc
    have hXB : matRightMulCLM N V B (matTensor X v) = matTensor (X * B) v := by
      rw [matRightMulCLM_apply, matRightMul_matTensor]
    have hAXB : matLeftMulCLM N V A (matTensor (X * B) v) = matTensor (A * (X * B)) v := by
      rw [matLeftMulCLM_apply, matLeftMul_matTensor]
    have hAX : matLeftMulCLM N V A (matTensor X v) = matTensor (A * X) v := by
      rw [matLeftMulCLM_apply, matLeftMul_matTensor]
    rw [hXB, hAXB, hAX] at hc
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, leftMulLM_apply, rightMulLM_apply,
      Matrix.sub_mul, matTensor_sub_left, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    calc
      (∑ J : ℐ, matTensor (T J (A * (X * B))) (cliffordBasisElem G.clifford J.1 v) -
          ∑ J : ℐ, matTensor (A * T J (X * B)) (cliffordBasisElem G.clifford J.1 v))
          = (∑ J : ℐ, matTensor (T J (A * (X * B))) (cliffordBasisElem G.clifford J.1 v)) -
              matLeftMulCLM N V A
                (∑ J : ℐ, matTensor (T J (X * B)) (cliffordBasisElem G.clifford J.1 v)) := by
            simp only [map_sum, matLeftMulCLM_apply, matLeftMul_matTensor]
      _ = G.diracOp (matTensor (A * (X * B)) v) -
            matLeftMulCLM N V A (G.diracOp (matTensor (X * B) v)) := by
            rw [← hdecomp (A * (X * B)) v, ← hdecomp (X * B) v]
      _ = matRightMulCLM N V B (G.diracOp (matTensor (A * X) v) -
            matLeftMulCLM N V A (G.diracOp (matTensor X v))) := hc
      _ = (∑ J : ℐ, matTensor (T J (A * X) * B) (cliffordBasisElem G.clifford J.1 v) -
            ∑ J : ℐ, matTensor ((A * T J X) * B) (cliffordBasisElem G.clifford J.1 v)) := by
            rw [hdecomp (A * X) v, hdecomp X v]
            simp only [map_sub, map_sum, matRightMulCLM_apply, matLeftMulCLM_apply,
              matLeftMul_matTensor, matRightMul_matTensor]
  choose K₀ L₀ hKL₀ using fun I : ℐ ↦ orderOne_endo_eq_leftMul_add_rightMul (T I) (hT_ord1 I)
  let eps' : ℤ := koEpsPrime ((q : ℤ) - (p : ℤ))
  have heps'_sq : (eps' : ℂ) ^ 2 = 1 := by
    dsimp [eps']; exact_mod_cast koEpsPrime_sq ((q : ℤ) - (p : ℤ))
  have hreal_T : ∀ (I : ℐ) (A : Matrix (Fin N) (Fin N) ℂ),
      (T I A)ᴴ = (eps' : ℂ) • T I Aᴴ := fun I A ↦ by
    dsimp [eps']
    refine sub_eq_zero.mp (huniq (fun J ↦
      (T J A)ᴴ - (koEpsPrime ((q : ℤ) - (p : ℤ)) : ℂ) • T J Aᴴ) (fun v ↦ ?_) I)
    let w : V := G.clifford.conjV.symm v
    have hw : G.clifford.conjV w = v := G.clifford.conjV.apply_symm_apply v
    have hc := G.conj_diracOp (matTensor A w)
    rw [matTensorConj_matTensor, hw, hdecomp A w, hdecomp Aᴴ v, map_sum, Finset.smul_sum] at hc
    simp only [matTensorConj_matTensor, conjV_cliffordBasisElem, hw] at hc
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hc
    convert hc using 2 with J
    rw [matTensor_sub_left, matTensor_smul_left, Int.cast_smul_eq_zsmul]
  have hexistK₁ : ∀ I : ℐ, ∃ K₁ : Matrix (Fin N) (Fin N) ℂ,
      ∀ A : Matrix (Fin N) (Fin N) ℂ, T I A = K₁ * A + (eps' : ℂ) • (A * K₁ᴴ) := by
    intro I
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
    · let i₀ : Fin N := ⟨0, hN⟩
      have hrel : ∀ X : Matrix (Fin N) (Fin N) ℂ,
          (L₀ I)ᴴ * X + X * (K₀ I)ᴴ = ((eps' : ℂ) • K₀ I) * X + X * ((eps' : ℂ) • L₀ I) :=
          fun X ↦ by
        have h := hreal_T I Xᴴ
        rw [hKL₀ I Xᴴ, hKL₀ I (Xᴴ)ᴴ, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
          add_comm (X * (K₀ I)ᴴ)] at h
        exact h
      let Z : Matrix (Fin N) (Fin N) ℂ := (L₀ I)ᴴ - (eps' : ℂ) • K₀ I
      have hZ1 : Z = (eps' : ℂ) • L₀ I - (K₀ I)ᴴ := by
        have h1 := hrel 1; simp only [Matrix.mul_one, Matrix.one_mul] at h1
        dsimp [Z]; rw [sub_eq_sub_iff_add_eq_add, add_comm ((eps' : ℂ) • L₀ I)]
        exact h1
      have hZ_comm : ∀ X : Matrix (Fin N) (Fin N) ℂ, Z * X = X * Z := fun X ↦ by
        dsimp [Z]; rw [Matrix.sub_mul]
        calc
          (L₀ I)ᴴ * X - ((eps' : ℂ) • K₀ I) * X
              = X * ((eps' : ℂ) • L₀ I) - X * (K₀ I)ᴴ :=
                sub_eq_sub_iff_add_eq_add.mpr ((hrel X).trans (add_comm _ _))
          _ = X * ((eps' : ℂ) • L₀ I - (K₀ I)ᴴ) := (Matrix.mul_sub X _ _).symm
          _ = X * Z := by rw [← hZ1]
      let z : ℂ := Z i₀ i₀
      have hZ_scalar : Z = z • 1 := by
        ext r c
        have hrc := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M r i₀)
          (hZ_comm (Matrix.single c i₀ 1))
        simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
          one_mul, zero_mul] at hrc
        rw [Finset.sum_eq_single c _ (fun h ↦ absurd (Finset.mem_univ c) h),
          Finset.sum_eq_single i₀ _ (fun h ↦ absurd (Finset.mem_univ i₀) h)] at hrc
        · simp only [and_true] at hrc
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases h : r = c
          · subst h; simpa [z] using hrc
          · have h' : ¬(c = r) := Ne.symm h
            simpa [h, h'] using hrc
        · intro k _ hk; simp [hk.symm]
        · intro k _ hk; simp [hk.symm]
      have hL₀ : L₀ I = (eps' : ℂ) • (K₀ I)ᴴ + ((eps' : ℂ) * z) • 1 := by
        have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (eps' : ℂ) • M) hZ1
        rw [hZ_scalar, smul_sub, smul_smul, smul_smul, ← sq, heps'_sq, one_smul] at h
        exact (eq_add_of_sub_eq h.symm).trans (add_comm _ _)
      have hstar_z : star z = (eps' : ℂ) * z := by
        have h1 : L₀ I = (eps' : ℂ) • (K₀ I)ᴴ + star z • 1 := by
          have h := congrArg Matrix.conjTranspose
            (show (L₀ I)ᴴ - (eps' : ℂ) • K₀ I = z • 1 from hZ_scalar)
          simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_intCast] at h
          exact (eq_add_of_sub_eq h).trans (add_comm _ _)
        simpa [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, i₀] using
          congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i₀ i₀) (h1.symm.trans hL₀)
      let w : ℂ := (1 / 2 : ℂ) * ((eps' : ℂ) * z)
      refine ⟨K₀ I + w • 1, fun A ↦ ?_⟩
      have hw_sum : w + (eps' : ℂ) * star w = (eps' : ℂ) * z := by
        dsimp [w]
        change (1 / 2 : ℂ) * ((eps' : ℂ) * z) +
          (eps' : ℂ) * starRingEnd ℂ ((1 / 2 : ℂ) * ((eps' : ℂ) * z)) = (eps' : ℂ) * z
        rw [map_mul, map_mul,
          show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by rw [one_div, map_inv₀, map_ofNat],
          show starRingEnd ℂ (eps' : ℂ) = (eps' : ℂ) by exact star_intCast eps']
        change (1 / 2 : ℂ) * ((eps' : ℂ) * z) +
          (eps' : ℂ) * ((1 / 2 : ℂ) * ((eps' : ℂ) * star z)) = (eps' : ℂ) * z
        rw [hstar_z]
        have hsq : (eps' : ℂ) * ((eps' : ℂ) * z) = z := by
          calc (eps' : ℂ) * ((eps' : ℂ) * z) = (eps' : ℂ) ^ 2 * z := by ring
            _ = z := by rw [heps'_sq, one_mul]
        rw [hsq]; ring
      rw [hKL₀ I A, hL₀]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, smul_add, smul_smul]
      rw [← hw_sum, add_smul]; abel
  choose K₁ hK₁ using hexistK₁
  let σ (I : ℐ) : ℤ := cliffordAdjointSign G.clifford I.1
  have hσ_sq : ∀ I : ℐ, (σ I : ℂ) ^ 2 = 1 := fun I ↦ by
    exact_mod_cast cliffordAdjointSign_sq G.clifford I.1
  have hadj_K₁ : ∀ (I : ℐ) (A : Matrix (Fin N) (Fin N) ℂ),
      ((σ I : ℂ) • (K₁ I)ᴴ) * A + (eps' : ℂ) • (A * ((σ I : ℂ) • (K₁ I)ᴴ)ᴴ) =
        K₁ I * A + (eps' : ℂ) • (A * (K₁ I)ᴴ) := fun I A ↦ by
    refine sub_eq_zero.mp (huniq (fun J ↦
      (((σ J : ℂ) • (K₁ J)ᴴ) * A + (eps' : ℂ) • (A * ((σ J : ℂ) • (K₁ J)ᴴ)ᴴ)) -
        (K₁ J * A + (eps' : ℂ) • (A * (K₁ J)ᴴ))) (fun v ↦ ?_) I)
    have hD_decomp : G.diracOp =
        ∑ J : ℐ,
          (matLeftMulCLM N V (K₁ J) + (eps' : ℂ) • matRightMulCLM N V (K₁ J)ᴴ) *
            entrywiseCLM N (cliffordBasisElem G.clifford J.1) := by
      ext X i j
      have hX := matrix_eq_sum_matTensor_single X
      conv_lhs => rw [hX]
      conv_rhs => rw [hX]
      simp only [map_sum, sum_apply, mul_apply_eq_comp, add_apply, smul_apply, matLeftMulCLM_apply,
        matRightMulCLM_apply, entrywiseCLM_matTensor, matLeftMul_matTensor, matRightMul_matTensor,
        hdecomp, hK₁, matTensor_add_left, matTensor_smul_left]
    have hadj_eval := congrArg (fun L : Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V ↦
      L (matTensor A v)) G.isSelfAdjoint_diracOp.star_eq
    conv_lhs at hadj_eval => rw [hD_decomp]
    conv_rhs at hadj_eval => rw [hD_decomp]
    have hcomm_adj : ∀ J : ℐ,
        entrywiseCLM N (cliffordBasisElem G.clifford J.1) *
          (matLeftMulCLM N V (K₁ J)ᴴ + (eps' : ℂ) • matRightMulCLM N V (K₁ J)) =
        (matLeftMulCLM N V (K₁ J)ᴴ + (eps' : ℂ) • matRightMulCLM N V (K₁ J)) *
          entrywiseCLM N (cliffordBasisElem G.clifford J.1) := fun J ↦
      (Commute.add_right (commute_entrywiseCLM_matLeftMulCLM N _ _)
        (Commute.smul_right (commute_entrywiseCLM_matRightMulCLM N _ _) _)).eq
    simp only [star_sum, star_mul, star_add, star_smul, star_matLeftMulCLM, star_matRightMulCLM,
      star_entrywiseCLM, Matrix.conjTranspose_conjTranspose, star_cliffordBasisElem, star_intCast,
      entrywiseCLM_smul, smul_mul_assoc, hcomm_adj] at hadj_eval
    simp only [sum_apply, mul_apply_eq_comp, add_apply, smul_apply,
      matLeftMulCLM_apply, matRightMulCLM_apply, entrywiseCLM_matTensor, matLeftMul_matTensor,
      matRightMul_matTensor, ← matTensor_smul_left, ← matTensor_add_left] at hadj_eval
    have hadj_symm :
        ∑ J : ℐ,
          (matTensor (((σ J : ℂ) • (K₁ J)ᴴ) * A + (eps' : ℂ) • (A * ((σ J : ℂ) • (K₁ J)ᴴ)ᴴ))
            (cliffordBasisElem G.clifford J.1 v) -
          matTensor (K₁ J * A + (eps' : ℂ) • (A * (K₁ J)ᴴ))
            (cliffordBasisElem G.clifford J.1 v)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero, ← hadj_eval]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      congr 1
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, star_intCast,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm (eps' : ℂ) (σ J : ℂ), σ]
    simpa only [matTensor_sub_left] using hadj_symm
  have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by rw [one_div, map_inv₀, map_ofNat]
  refine ⟨ℐ, fun I ↦ (1 / 2 : ℂ) • (K₁ I + (σ I : ℂ) • (K₁ I)ᴴ), hli, fun I ↦ ?_, fun A v ↦ ?_⟩
  · have hscalar : (cliffordAdjointSign G.clifford I.1 : ℂ) *
        ((1 / 2 : ℂ) * (σ I : ℂ)) = 1 / 2 := by
      calc (cliffordAdjointSign G.clifford I.1 : ℂ) *
            ((1 / 2 : ℂ) * (cliffordAdjointSign G.clifford I.1 : ℂ))
          = (1 / 2 : ℂ) * (σ I : ℂ) ^ 2 := by dsimp [σ]; ring
        _ = 1 / 2 := by rw [hσ_sq I, mul_one]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, RCLike.star_def, map_mul, hhalf, map_intCast,
      smul_add, smul_smul, hscalar]
    rw [add_comm]; congr 2; ring
  · rw [hdecomp A v]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    congr 1; rw [hK₁ I A]
    have havg : ((1 / 2 : ℂ) • (K₁ I + (σ I : ℂ) • (K₁ I)ᴴ)) * A +
        (eps' : ℂ) • (A * ((1 / 2 : ℂ) • (K₁ I + (σ I : ℂ) • (K₁ I)ᴴ))ᴴ) =
          (1 / 2 : ℂ) • (K₁ I * A + (eps' : ℂ) • (A * (K₁ I)ᴴ)) +
            (1 / 2 : ℂ) • (((σ I : ℂ) • (K₁ I)ᴴ) * A +
              (eps' : ℂ) • (A * ((σ I : ℂ) • (K₁ I)ᴴ)ᴴ)) := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, RCLike.star_def, map_mul,
        hhalf, map_intCast, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_smul,
        Matrix.mul_add, smul_add, smul_smul]; module
    rw [havg, hadj_K₁ I A, ← two_smul ℂ, smul_smul]; norm_num

/-- **Converse of Barrett's Theorem**: every operator of the form
`∑ I, (K_I (·) + ε' (·) K_I^*) ⊗ ω_I` with `K_I^* = σ_I K_I` is self-adjoint, satisfies
`J D = ε' D J`, and satisfies the first-order condition `[[D, π(A)], π°(B)] = 0`. -/
theorem barrett_fuzzy_dirac_converse {N p q : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (M : CliffordModule p q V)
    (ℐ : Finset (Finset (Fin (p + q)))) (K : ℐ → Matrix (Fin N) (Fin N) ℂ)
    (hK : ∀ I : ℐ, (K I)ᴴ = (cliffordAdjointSign M I.1 : ℂ) • K I) :
    let eps' : ℤ := koEpsPrime ((q : ℤ) - (p : ℤ))
    let D : Matrix (Fin N) (Fin N) V →L[ℂ] Matrix (Fin N) (Fin N) V :=
      ∑ I : ℐ,
        (matLeftMulCLM N V (K I) + (eps' : ℂ) • matRightMulCLM N V (K I)ᴴ) *
          entrywiseCLM N (cliffordBasisElem M I.1)
    IsSelfAdjoint D ∧
      (∀ X : Matrix (Fin N) (Fin N) V,
        matTensorConj N M.conjV (D X) = eps' • D (matTensorConj N M.conjV X)) ∧
      (∀ A B : Matrix (Fin N) (Fin N) ℂ,
        Commute (D * matLeftMulCLM N V A - matLeftMulCLM N V A * D) (matRightMulCLM N V B)) := by
  intro eps' D
  refine ⟨?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff]
    dsimp [D]
    simp only [star_sum, star_mul, star_add, star_smul, star_matLeftMulCLM, star_matRightMulCLM,
      star_entrywiseCLM, Matrix.conjTranspose_conjTranspose, star_cliffordBasisElem, star_intCast,
      entrywiseCLM_smul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hcomm :
        entrywiseCLM N (cliffordBasisElem M I.1) *
          (matLeftMulCLM N V (K I)ᴴ + (eps' : ℂ) • matRightMulCLM N V (K I)) =
        (matLeftMulCLM N V (K I)ᴴ + (eps' : ℂ) • matRightMulCLM N V (K I)) *
          entrywiseCLM N (cliffordBasisElem M I.1) :=
      (Commute.add_right (commute_entrywiseCLM_matLeftMulCLM N _ _)
        (Commute.smul_right (commute_entrywiseCLM_matRightMulCLM N _ _) _)).eq
    have hσ_sq : (cliffordAdjointSign M I.1 : ℂ) ^ 2 = 1 := by
      exact_mod_cast cliffordAdjointSign_sq M I.1
    rw [smul_mul_assoc, hcomm, ← smul_mul_assoc]
    congr 1
    ext X
    conv_lhs => rw [matrix_eq_sum_matTensor_single X]
    conv_rhs => rw [matrix_eq_sum_matTensor_single X]
    simp only [map_sum, smul_apply, add_apply, matLeftMulCLM_apply, matRightMulCLM_apply,
      matLeftMul_matTensor, matRightMul_matTensor, hK I, Matrix.smul_mul, Matrix.mul_smul,
      matTensor_smul_left, smul_add, smul_smul, ← sq, hσ_sq, one_smul,
      mul_comm (cliffordAdjointSign M I.1 : ℂ) (eps' : ℂ)]
  · intro X
    have heps'_sq : (eps' : ℂ) ^ 2 = 1 := by
      dsimp [eps']; exact_mod_cast koEpsPrime_sq ((q : ℤ) - (p : ℤ))
    have htmul : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (v : V),
        matTensorConj N M.conjV (D (matTensor A v)) =
          eps' • D (matTensorConj N M.conjV (matTensor A v)) := fun A v ↦ by
      dsimp [D]
      simp only [sum_apply, mul_apply_eq_comp, add_apply, smul_apply, matLeftMulCLM_apply,
        matRightMulCLM_apply, entrywiseCLM_matTensor, matLeftMul_matTensor, matRightMul_matTensor,
        ← matTensor_smul_left, ← matTensor_add_left, map_sum, matTensorConj_matTensor,
        conjV_cliffordBasisElem, ← Int.cast_smul_eq_zsmul ℂ eps', Finset.smul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      congr 1
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, star_intCast, smul_add, smul_smul, ← sq, heps'_sq,
        one_smul]
      exact add_comm _ _
    conv_lhs => rw [matrix_eq_sum_matTensor_single X]
    conv_rhs => rw [matrix_eq_sum_matTensor_single X]
    simp only [map_sum, htmul, Finset.smul_sum]
  · intro A B
    dsimp [D]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Commute.sum_left _ _ _ fun I _ ↦ ?_
    have hc1 := commute_entrywiseCLM_matLeftMulCLM N (cliffordBasisElem M I.1) A
    have hc2 := commute_entrywiseCLM_matRightMulCLM N (cliffordBasisElem M I.1) B
    have hcL := commute_matLeftMulCLM_matRightMulCLM N V (K I) B
    have hcRA : Commute (matRightMulCLM N V (K I)ᴴ) (matLeftMulCLM N V A) :=
      (commute_matLeftMulCLM_matRightMulCLM N V A (K I)ᴴ).symm
    have hAE : entrywiseCLM N (cliffordBasisElem M I.1) * matLeftMulCLM N V A =
        matLeftMulCLM N V A * entrywiseCLM N (cliffordBasisElem M I.1) := hc1.eq
    have hfactor :
        ((matLeftMulCLM N V (K I) + (eps' : ℂ) • matRightMulCLM N V (K I)ᴴ) *
            entrywiseCLM N (cliffordBasisElem M I.1)) * matLeftMulCLM N V A -
          matLeftMulCLM N V A *
            ((matLeftMulCLM N V (K I) + (eps' : ℂ) • matRightMulCLM N V (K I)ᴴ) *
              entrywiseCLM N (cliffordBasisElem M I.1)) =
        ((matLeftMulCLM N V (K I) * matLeftMulCLM N V A -
            matLeftMulCLM N V A * matLeftMulCLM N V (K I)) +
          (eps' : ℂ) • (matRightMulCLM N V (K I)ᴴ * matLeftMulCLM N V A -
            matLeftMulCLM N V A * matRightMulCLM N V (K I)ᴴ)) *
          entrywiseCLM N (cliffordBasisElem M I.1) := by
      calc
        ((matLeftMulCLM N V (K I) + (eps' : ℂ) • matRightMulCLM N V (K I)ᴴ) *
            entrywiseCLM N (cliffordBasisElem M I.1)) * matLeftMulCLM N V A -
          matLeftMulCLM N V A *
            ((matLeftMulCLM N V (K I) + (eps' : ℂ) • matRightMulCLM N V (K I)ᴴ) *
              entrywiseCLM N (cliffordBasisElem M I.1))
            = ((matLeftMulCLM N V (K I) + (eps' : ℂ) • matRightMulCLM N V (K I)ᴴ) *
                matLeftMulCLM N V A -
              matLeftMulCLM N V A *
                (matLeftMulCLM N V (K I) + (eps' : ℂ) • matRightMulCLM N V (K I)ᴴ)) *
                entrywiseCLM N (cliffordBasisElem M I.1) := by
              rw [mul_assoc _ (entrywiseCLM N (cliffordBasisElem M I.1)) (matLeftMulCLM N V A),
                hAE, ← mul_assoc _ (matLeftMulCLM N V A), ← mul_assoc (matLeftMulCLM N V A),
                ← sub_mul]
        _ = ((matLeftMulCLM N V (K I) * matLeftMulCLM N V A -
              matLeftMulCLM N V A * matLeftMulCLM N V (K I)) +
            (eps' : ℂ) • (matRightMulCLM N V (K I)ᴴ * matLeftMulCLM N V A -
              matLeftMulCLM N V A * matRightMulCLM N V (K I)ᴴ)) *
            entrywiseCLM N (cliffordBasisElem M I.1) := by
              congr 1; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
    rw [hfactor]
    refine Commute.mul_left ?_ hc2
    refine Commute.add_left ?_ (Commute.smul_left ?_ _)
    · exact Commute.sub_left (hcL.mul_left (commute_matLeftMulCLM_matRightMulCLM N V A B))
        ((commute_matLeftMulCLM_matRightMulCLM N V A B).mul_left hcL)
    · rw [hcRA.eq, sub_self]; exact Commute.zero_left _

end BarrettTheorem

/-! ### 4. Classification of `(0, 1)` fuzzy Dirac operators and non-vacuity (`lines 214–220`) -/

section Fuzzy01Classification

/-- **Classification of `(0, 1)` fuzzy Dirac operators**: every Dirac operator completing a
`(0, 1)` fuzzy geometry has the form `D(X) = [H, X] = fuzzyDiracOp H` for some Hermitian matrix
`H : Matrix (Fin N) (Fin N) ℂ`. -/
theorem fuzzy01_dirac_eq_fuzzyDiracOp {N : ℕ} (G : FuzzyGeometry N 0 1 ℂ) :
    ∃ H : Matrix (Fin N) (Fin N) ℂ, H.IsHermitian ∧ G.diracOp = fuzzyDiracOp H := by
  obtain ⟨ℐ, K, _, hK, hchar⟩ := barrett_fuzzy_dirac_char G
  let α (I : ℐ) : ℂ := cliffordBasisElem G.clifford I.1 (1 : ℂ)
  have hα_real : ∀ I : ℐ, starRingEnd ℂ (α I) = α I := fun I ↦ by
    have hconj := conjV_cliffordBasisElem G.clifford I.1 (1 : ℂ)
    have h1 : G.clifford.conjV (α I) = starRingEnd ℂ (α I) * G.clifford.conjV 1 := by
      simpa [α, smul_eq_mul] using G.clifford.conjV.map_smulₛₗ (α I) (1 : ℂ)
    have h2 : cliffordBasisElem G.clifford I.1 (G.clifford.conjV 1) =
        G.clifford.conjV 1 * α I := by
      simpa [α, smul_eq_mul, mul_comm] using
        (cliffordBasisElem G.clifford I.1).map_smul (G.clifford.conjV 1) (1 : ℂ)
    have hne : G.clifford.conjV (1 : ℂ) ≠ 0 := fun h0 ↦ by
      have hn := G.clifford.conjV.norm_map (1 : ℂ); simp [h0] at hn
    exact mul_right_cancel₀ hne (h1.symm.trans (hconj.trans (h2.trans (mul_comm _ _))))
  have hα_sign : ∀ I : ℐ, α I = (cliffordAdjointSign G.clifford I.1 : ℂ) * α I := fun I ↦ by
    have hadj := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L (1 : ℂ)) (star_cliffordBasisElem G.clifford I.1)
    rw [ContinuousLinearMap.star_eq_adjoint] at hadj
    have hinner :
        ⟪(1 : ℂ), (ContinuousLinearMap.adjoint (cliffordBasisElem G.clifford I.1)) 1⟫_ℂ =
          ⟪cliffordBasisElem G.clifford I.1 1, (1 : ℂ)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    simp only [RCLike.inner_apply, map_one, one_mul, mul_one, smul_apply,
      smul_eq_mul] at hinner hadj
    rw [hadj, hα_real I] at hinner
    exact hinner.symm
  let H : Matrix (Fin N) (Fin N) ℂ := ∑ I : ℐ, α I • K I
  refine ⟨H, ?_, ?_⟩
  · dsimp [H, Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, RCLike.star_def, hα_real, hK]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hα0 : α I = 0
    · simp [hα0]
    · have hsign1 : (cliffordAdjointSign G.clifford I.1 : ℂ) = 1 :=
        mul_right_cancel₀ hα0 ((one_mul (α I)).trans (hα_sign I)).symm
      rw [hsign1, one_smul]
  · ext X i j
    have hX1 : matTensor X (1 : ℂ) = X := by ext r c; simp
    have hdir := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hchar X (1 : ℂ))
    rw [hX1] at hdir
    have heps1 : (koEpsPrime ((Nat.cast 1 : ℤ) - (Nat.cast 0 : ℤ)) : ℂ) = -1 := by
      exact_mod_cast (by decide : koEpsPrime ((Nat.cast 1 : ℤ) - (Nat.cast 0 : ℤ)) = -1)
    simp only [Matrix.sum_apply, matTensor_apply, smul_eq_mul] at hdir
    rw [hdir]
    simp only [fuzzyDiracOp_apply, H, Matrix.sub_apply, Finset.sum_mul, Matrix.mul_sum,
      Matrix.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hα0 : α I = 0
    · simp [hα0, α]
    · have hsign1 : (cliffordAdjointSign G.clifford I.1 : ℂ) = 1 :=
        mul_right_cancel₀ hα0 ((one_mul (α I)).trans (hα_sign I)).symm
      change ((K I * X + _ • (X * (K I)ᴴ)) i j * α I) = _
      rw [hK I, hsign1, one_smul, heps1]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.mul_smul,
        smul_eq_mul]; ring

/-- Scalar shifts `H + c • 1` leave the `(0, 1)` fuzzy Dirac commutator `fuzzyDiracOp` unchanged,
and characterize the kernel of `H ↦ fuzzyDiracOp H`. -/
theorem fuzzyDiracOp_eq_iff {N : ℕ} (H₁ H₂ : Matrix (Fin N) (Fin N) ℂ) :
    fuzzyDiracOp H₁ = fuzzyDiracOp H₂ ↔ ∃ c : ℂ, H₁ - H₂ = c • 1 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, Subsingleton.elim _ _⟩
    · let i₀ : Fin N := ⟨0, hN⟩
      let Z : Matrix (Fin N) (Fin N) ℂ := H₁ - H₂
      refine ⟨Z i₀ i₀, ?_⟩
      ext r c
      have hcomm : Z * Matrix.single c i₀ 1 = Matrix.single c i₀ 1 * Z := by
        have hX := congrArg (fun L : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ ↦
          L (Matrix.single c i₀ 1)) h
        simp only [fuzzyDiracOp_apply] at hX
        dsimp [Z]
        rw [Matrix.sub_mul, Matrix.mul_sub, sub_eq_sub_iff_add_eq_add]
        calc
          H₁ * Matrix.single c i₀ 1 + Matrix.single c i₀ 1 * H₂
              = H₁ * Matrix.single c i₀ 1 - Matrix.single c i₀ 1 * H₁ +
                  (Matrix.single c i₀ 1 * H₁ + Matrix.single c i₀ 1 * H₂) := by abel
          _ = H₂ * Matrix.single c i₀ 1 - Matrix.single c i₀ 1 * H₂ +
                  (Matrix.single c i₀ 1 * H₁ + Matrix.single c i₀ 1 * H₂) := by rw [hX]
          _ = Matrix.single c i₀ 1 * H₁ + H₂ * Matrix.single c i₀ 1 := by abel
      have hrc := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M r i₀) hcomm
      simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
        one_mul, zero_mul] at hrc
      rw [Finset.sum_eq_single c _ (fun hc ↦ absurd (Finset.mem_univ c) hc),
        Finset.sum_eq_single i₀ _ (fun hi ↦ absurd (Finset.mem_univ i₀) hi)] at hrc
      · simp only [and_true] at hrc
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hrc_eq : r = c
        · subst hrc_eq; simpa [Z] using hrc
        · have hcr : ¬(c = r) := Ne.symm hrc_eq
          simpa [Z, hrc_eq, hcr] using hrc
      · intro k _ hk; simp [hk.symm]
      · intro k _ hk; simp [hk.symm]
  · rintro ⟨c, hc⟩
    have hH₁ : H₁ = c • 1 + H₂ := eq_add_of_sub_eq hc
    subst hH₁
    ext X i j
    simp [fuzzyDiracOp_apply, Matrix.add_mul, Matrix.mul_add]

/-- **Non-vacuity witness (`N = 2`)**: the `(0, 1)` fuzzy geometry for `N = 2` with
`H = diag(1, -1)` is a compact real spectral triple with `D ≠ 0` and nontrivial `oppRep`. -/
theorem exists_fuzzyGeometry01_fin_two :
    ∃ G : FuzzyGeometry 2 0 1 ℂ,
      G.toSpectralTriple.IsCompact ∧
      G.diracOp ≠ 0 ∧
      G.toRealStructure.oppRep 1 ≠ 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  refine ⟨fuzzyGeometry01 2 hH,
    (fuzzyGeometry01 2 hH).isCompact_toSpectralTriple,
    fun h0 ↦ ?_, fun hopp ↦ ?_⟩
  · have heval := congrArg
      (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦
        L !![(0 : ℂ), 1; 0, 0] 0 1) h0
    rw [fuzzyGeometry01_diracOp] at heval
    norm_num [fuzzyDiracOp_apply, H, Matrix.mul_apply, Fin.sum_univ_two] at heval
  · rw [FuzzyGeometry.toRealStructure_oppRep, matRightMulCLM_one] at hopp
    exact one_ne_zero hopp

end Fuzzy01Classification

end Papers.arxiv_2405_05056
end
