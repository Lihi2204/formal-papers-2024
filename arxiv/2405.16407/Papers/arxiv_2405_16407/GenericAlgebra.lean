module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Liang, Jingyu Lu, Manolis C. Tsakiris,
   Lihong Zhi, "Unlabeled Sensing Using Rank-One Moment Matrix Completion", arXiv:2405.16407,
   https://arxiv.org/abs/2405.16407. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.MvPolynomial.Dominant

/-!
# Generic Algebra and Field Extensions for Unlabeled Sensing

This file formalizes the field-theoretic and symmetric-polynomial foundations of Section 2 of
Hao Liang, Jingyu Lu, Manolis C. Tsakiris, and Lihong Zhi, *Unlabeled Sensing Using Rank-One
Moment Matrix Completion* (arXiv:2405.16407v1), under standard Lean axioms.

For `m n : ℕ` over a field `K` of characteristic zero, we work in `K(A, x) = Frac(K[A_{ij}, x_j])`
and the intermediate fields `K(A) ≤ K(A, p₁(Ax), ..., pₙ(Ax)) ≤ K(A, p₁(Ax), ..., pₘ(Ax))`.

## Main declarations

* `Papers.«arxiv-2405.16407».algebraicIndependent_A_and_psum`: the matrix entries `A_{ij}` and
  first `n` power sums `p₁(Ax), ..., pₙ(Ax)` are algebraically independent over `K` (`n ≤ m`).
* `Papers.«arxiv-2405.16407».finiteDimensional_fieldKAp_n` and
  `Papers.«arxiv-2405.16407».finrank_fieldKAp_n_le_factorial`: finite dimensionality and upper
  bound `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] ≤ n!` via graded Nakayama's lemma (`n ≤ m`).
* `Papers.«arxiv-2405.16407».fieldKAp_m_eq_top`: birationality of `g`, i.e.,
  `K(A, p₁(Ax), ..., pₘ(Ax)) = K(A, x)` (`0 < n`, `n + 1 ≤ m`).

## Source correspondence

* Section 2 (Theorem 1, Theorem 2, and Section 2.1–2.2) of
  `arxiv.tex` (`arXiv:2405.16407v1`).
-/

namespace Papers.arxiv_2405_16407

open MvPolynomial

@[expose] public section Definitions

/-- Variables `(A_{ij}, x_j)` for an `m × n` matrix `A` and `n`-vector `x`. -/
abbrev Var (m n : ℕ) : Type := Sum (Fin m × Fin n) (Fin n)

/-- The polynomial ring `K[A, x]`. -/
abbrev PolyRing (m n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (Var m n) K

/-- The rational function field `K(A, x) = Frac(K[A, x])`. -/
abbrev FuncField (m n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  FractionRing (PolyRing m n K)

/-- The `i`-th entry `(A x)_i = ∑ j, A_{ij} x_j` in `K[A, x]`. -/
noncomputable def axEntry (m n : ℕ) (K : Type*) [CommRing K] (i : Fin m) :
    PolyRing m n K :=
  ∑ j : Fin n, X (.inl (i, j)) * X (.inr j)

lemma axEntry_def (m n : ℕ) (K : Type*) [CommRing K] (i : Fin m) :
    axEntry m n K i = ∑ j : Fin n, X (.inl (i, j)) * X (.inr j) := rfl

/-- The `k`-th power sum `p_k(A x) = ∑ i, (A x)_i ^ k` in `K[A, x]`. -/
noncomputable def axPowerSum (m n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    PolyRing m n K :=
  ∑ i : Fin m, axEntry m n K i ^ k

lemma axPowerSum_def (m n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    axPowerSum m n K k = ∑ i : Fin m, axEntry m n K i ^ k := rfl

/-- The intermediate field `K(A)` inside `K(A, x)`. -/
noncomputable def fieldKA (m n : ℕ) (K : Type*) [Field K] :
    IntermediateField K (FuncField m n K) :=
  IntermediateField.adjoin K
    (Set.range fun p : Fin m × Fin n ↦
      algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p)))

lemma fieldKA_def (m n : ℕ) (K : Type*) [Field K] :
    fieldKA m n K = IntermediateField.adjoin K
      (Set.range fun p : Fin m × Fin n ↦
        algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p))) := rfl

/-- The intermediate field `K(A, p₁(Ax), ..., pᵣ(Ax))` inside `K(A, x)`. -/
noncomputable def fieldKAp (m n : ℕ) (K : Type*) [Field K] (r : ℕ) :
    IntermediateField K (FuncField m n K) :=
  IntermediateField.adjoin K
    ((Set.range fun p : Fin m × Fin n ↦
        algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p))) ∪
      {y | ∃ k, 1 ≤ k ∧ k ≤ r ∧
        y = algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K k)})

lemma fieldKAp_def (m n : ℕ) (K : Type*) [Field K] (r : ℕ) :
    fieldKAp m n K r = IntermediateField.adjoin K
      ((Set.range fun p : Fin m × Fin n ↦
          algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p))) ∪
        {y | ∃ k, 1 ≤ k ∧ k ≤ r ∧
          y = algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K k)}) := rfl

lemma fieldKA_le_fieldKAp (m n : ℕ) (K : Type*) [Field K] (r : ℕ) :
    fieldKA m n K ≤ fieldKAp m n K r :=
  IntermediateField.adjoin.mono _ _ _ Set.subset_union_left

lemma fieldKAp_mono (m n : ℕ) (K : Type*) [Field K] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    fieldKAp m n K r₁ ≤ fieldKAp m n K r₂ := by
  refine IntermediateField.adjoin.mono _ _ _ (Set.union_subset Set.subset_union_left ?_)
  rintro y ⟨k, hk1, hk2, rfl⟩
  exact Set.subset_union_right ⟨k, hk1, hk2.trans h, rfl⟩

lemma mem_fieldKAp_X_inl (m n : ℕ) (K : Type*) [Field K] (r : ℕ) (p : Fin m × Fin n) :
    algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p)) ∈ fieldKAp m n K r :=
  IntermediateField.subset_adjoin _ _ (Set.subset_union_left ⟨p, rfl⟩)

lemma mem_fieldKAp_axPowerSum (m n : ℕ) (K : Type*) [Field K] {r k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ r) :
    algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K k) ∈ fieldKAp m n K r :=
  IntermediateField.subset_adjoin _ _ (Set.subset_union_right ⟨k, hk1, hk2, rfl⟩)

/-- The family `(A_{ij}, p₁(Ax), ..., pₙ(Ax))` indexed by `Var m n`. -/
noncomputable def pFam (m n : ℕ) (K : Type*) [CommRing K] : Var m n → PolyRing m n K
  | .inl p => X (.inl p)
  | .inr k => axPowerSum m n K (k.1 + 1)

@[simp]
lemma pFam_inl (m n : ℕ) (K : Type*) [CommRing K] (p : Fin m × Fin n) :
    pFam m n K (.inl p) = X (.inl p) := rfl

@[simp]
lemma pFam_inr (m n : ℕ) (K : Type*) [CommRing K] (k : Fin n) :
    pFam m n K (.inr k) = axPowerSum m n K (k.1 + 1) := rfl

end Definitions

public section AlgebraicIndependence

private noncomputable def stdPoint (m n : ℕ) (K : Type*) [CommRing K] : Var m n → K
  | .inl (i, j) => if i.1 = j.1 then 1 else 0
  | .inr j => (j.1 : K) + 1

private lemma eval_stdPoint_axEntry {m n : ℕ} (K : Type*) [CommRing K] (i : Fin m) :
    eval (stdPoint m n K) (axEntry m n K i) =
      if i.1 < n then (i.1 : K) + 1 else 0 := by
  simp only [axEntry, map_sum, map_mul, eval_X, stdPoint]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp
    · intro j _ hj
      have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hne]
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.1 ≠ j.1 := by omega
    simp [hne]

private lemma jacobiMatrixAt_pFam_inl {m n : ℕ} (K : Type*) [CommRing K]
    (p : Fin m × Fin n) (col : Var m n) :
    TauCeti.jacobiMatrixAt (pFam m n K) (stdPoint m n K) (.inl p) col =
      if col = .inl p then 1 else 0 := by
  classical
  simp [TauCeti.jacobiMatrixAt_apply, pFam_inl, pderiv_X, Pi.single_apply, eq_comm]

private lemma jacobiMatrixAt_pFam_inr_inr {m n : ℕ} (hnm : n ≤ m) (K : Type*) [CommRing K]
    (k j : Fin n) :
    TauCeti.jacobiMatrixAt (pFam m n K) (stdPoint m n K) (.inr k) (.inr j) =
      ((k.1 : K) + 1) * ((j.1 : K) + 1) ^ k.1 := by
  classical
  simp only [TauCeti.jacobiMatrixAt_apply, pFam_inr, axPowerSum]
  rw [map_sum]
  have hpderiv : ∀ i : Fin m,
      pderiv (.inr j) (axEntry m n K i ^ (k.1 + 1)) =
        (k.1 + 1 : ℕ) • (axEntry m n K i ^ k.1 * pderiv (.inr j) (axEntry m n K i)) := by
    intro i
    rw [Derivation.leibniz_pow]
    simp
  simp only [hpderiv, map_sum, map_nsmul, map_mul, map_pow]
  have hder : ∀ i : Fin m,
      pderiv (.inr j) (axEntry m n K i) = X (.inl (i, j)) := by
    intro i
    simp only [axEntry, map_sum, Derivation.leibniz, pderiv_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have h2 : (Sum.inr j' : Var m n) ≠ .inr j := fun h ↦ hj' (Sum.inr.inj h)
      simp [Ne.symm h2]
    · simp
  simp only [hder, eval_X, stdPoint, eval_stdPoint_axEntry]
  rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hnm⟩]
  · simp [Nat.cast_add, Nat.cast_one]
  · intro i _ hi
    have hne : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
    simp [hne]
  · simp

/-- The matrix entries `A_{ij}` and first `n` power sums `p₁(Ax), ..., pₙ(Ax)` are algebraically
independent over `K` whenever `n ≤ m` and `CharZero K`. -/
theorem algebraicIndependent_A_and_psum {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [CharZero K] :
    AlgebraicIndependent K (pFam m n K) := by
  classical
  refine TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt
    (v := stdPoint m n K) ?_
  set J := TauCeti.jacobiMatrixAt (pFam m n K) (stdPoint m n K)
  have hJ_det : J.det ≠ 0 := by
    let A : Matrix (Fin m × Fin n) (Fin m × Fin n) K :=
      Matrix.of fun p q ↦ J (.inl p) (.inl q)
    let B : Matrix (Fin m × Fin n) (Fin n) K :=
      Matrix.of fun p j ↦ J (.inl p) (.inr j)
    let C : Matrix (Fin n) (Fin m × Fin n) K :=
      Matrix.of fun k q ↦ J (.inr k) (.inl q)
    let D : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun k j ↦ J (.inr k) (.inr j)
    have hJ_eq : J = Matrix.fromBlocks A B C D := by
      ext r c
      rcases r with r | r <;> rcases c with c | c <;> rfl
    have hA : A = 1 := by
      ext p q
      simp only [A, Matrix.of_apply, J, jacobiMatrixAt_pFam_inl, Matrix.one_apply,
        Sum.inl.injEq, eq_comm]
    have hB : B = 0 := by
      ext p j
      simp only [B, Matrix.of_apply, J, jacobiMatrixAt_pFam_inl, Matrix.zero_apply,
        reduceCtorEq, ite_false]
    have hD : D = Matrix.diagonal (fun k : Fin n ↦ (k.1 : K) + 1) *
        Matrix.transpose (Matrix.vandermonde (fun j : Fin n ↦ (j.1 : K) + 1)) := by
      ext k j
      simp only [D, Matrix.of_apply, J, jacobiMatrixAt_pFam_inr_inr hnm, Matrix.diagonal_mul,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [hJ_eq, hB, Matrix.det_fromBlocks_zero₁₂, hA, Matrix.det_one, one_mul, hD,
      Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, Matrix.det_vandermonde]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hij ↦ ?_)
    · exact_mod_cast Nat.succ_ne_zero k.1
    · have hij' : i < j := Finset.mem_Ioi.mp hij
      intro h0
      have hcast : ((j.1 + 1 : ℕ) : K) = ((i.1 + 1 : ℕ) : K) := by
        push_cast
        exact sub_eq_zero.mp h0
      exact hij'.ne (Fin.ext (Nat.succ.inj (Nat.cast_injective hcast)).symm)
  intro y
  refine ⟨Matrix.mulVec J⁻¹ y, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ_det),
    Matrix.one_mulVec]

end AlgebraicIndependence

public section GradedNakayama

private def stdExps (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (i.1 + 1)

private lemma mem_stdExps {n : ℕ} {a : Fin n → ℕ} :
    a ∈ stdExps n ↔ ∀ i : Fin n, a i ≤ i.1 := by
  simp [stdExps]

private lemma card_stdExps (n : ℕ) : (stdExps n).card = Nat.factorial n := by
  rw [stdExps, Fintype.card_piFinset]
  simp only [Finset.card_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, mul_comm]

private noncomputable def esymmSubalg (n : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (MvPolynomial (Fin n) R) :=
  Algebra.adjoin R (Set.range fun k : Fin n ↦ esymm (Fin n) R (k.1 + 1))

private lemma esymm_mem_esymmSubalg (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    esymm (Fin n) R k ∈ esymmSubalg n R := by
  rcases k with _ | k
  · rw [esymm_zero]
    exact (esymmSubalg n R).one_mem
  · by_cases hk : k < n
    · exact Algebra.subset_adjoin ⟨⟨k, hk⟩, rfl⟩
    · have hlt : Fintype.card (Fin n) < k + 1 := by simp; omega
      rw [esymm_eq_multiset_esymm, Multiset.esymm_of_card_lt (by simpa using hlt)]
      exact (esymmSubalg n R).zero_mem

private lemma multiset_esymm_cons {R : Type*} [CommRing R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = a * s.esymm k + s.esymm (k + 1) := by
  have h1 : ((a ::ₘ s).map fun t ↦ Polynomial.X - Polynomial.C t).prod =
      (Polynomial.X - Polynomial.C a) * (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    simp
  have hsq : ∀ j : ℕ, (-1 : R) ^ j * (-1) ^ j = 1 := fun j ↦ by
    rw [← pow_add, Even.neg_one_pow ⟨j, rfl⟩]
  have hsucc : ∀ j : ℕ, (-1 : R) ^ (j + 1) * (-1) ^ j = -1 := fun j ↦ by
    rw [← pow_add, show j + 1 + j = 2 * j + 1 by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_one]
  by_cases hk : k ≤ s.card
  · have hlhs := Multiset.prod_X_sub_C_coeff (a ::ₘ s) (k := s.card - k) (by simp; omega)
    have hcard : (a ::ₘ s).card - (s.card - k) = k + 1 := by simp; omega
    rw [hcard, h1] at hlhs
    rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · rw [Nat.sub_self, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_C_mul, zero_sub] at hlhs
      have hrhs := Multiset.prod_X_sub_C_coeff s (k := 0) (Nat.zero_le _)
      simp only [Nat.sub_zero] at hrhs
      rw [hrhs] at hlhs
      have h0 : s.esymm (s.card + 1) = 0 := Multiset.esymm_of_card_lt (Nat.lt_succ_self _)
      rw [h0, add_zero]
      calc (a ::ₘ s).esymm (s.card + 1)
          = ((-1 : R) ^ (s.card + 1) * (-1) ^ (s.card + 1)) *
              (a ::ₘ s).esymm (s.card + 1) := by rw [hsq, one_mul]
        _ = (-1 : R) ^ (s.card + 1) * ((-1) ^ (s.card + 1) *
              (a ::ₘ s).esymm (s.card + 1)) := by ring
        _ = (-1 : R) ^ (s.card + 1) * (-(a * ((-1) ^ s.card * s.esymm s.card))) := by rw [← hlhs]
        _ = - (((-1 : R) ^ (s.card + 1) * (-1) ^ s.card) * (a * s.esymm s.card)) := by ring
        _ = a * s.esymm s.card := by rw [hsucc]; ring
    · have hle1 : s.card - k - 1 + 1 = s.card - k := by omega
      have hcoeff : ((Polynomial.X - Polynomial.C a) *
          (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod).coeff (s.card - k) =
          (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod.coeff (s.card - k - 1) -
            a * (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod.coeff (s.card - k) := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← hle1,
          Polynomial.coeff_X_mul, hle1]
      rw [hcoeff, Multiset.prod_X_sub_C_coeff s (k := s.card - k - 1) (by omega),
        Multiset.prod_X_sub_C_coeff s (k := s.card - k) (by omega)] at hlhs
      rw [show s.card - (s.card - k - 1) = k + 1 by omega,
        show s.card - (s.card - k) = k by omega] at hlhs
      calc (a ::ₘ s).esymm (k + 1)
          = ((-1 : R) ^ (k + 1) * (-1) ^ (k + 1)) * (a ::ₘ s).esymm (k + 1) := by
              rw [hsq, one_mul]
        _ = (-1 : R) ^ (k + 1) * ((-1) ^ (k + 1) * (a ::ₘ s).esymm (k + 1)) := by ring
        _ = (-1 : R) ^ (k + 1) *
              ((-1) ^ (k + 1) * s.esymm (k + 1) - a * ((-1) ^ k * s.esymm k)) := by rw [← hlhs]
        _ = ((-1 : R) ^ (k + 1) * (-1) ^ (k + 1)) * s.esymm (k + 1) -
              ((-1 : R) ^ (k + 1) * (-1) ^ k) * (a * s.esymm k) := by ring
        _ = a * s.esymm k + s.esymm (k + 1) := by rw [hsq, hsucc]; ring
  · have hlt1 : (a ::ₘ s).card < k + 1 := by simp; omega
    have hlt2 : s.card < k := by omega
    have hlt3 : s.card < k + 1 := by omega
    rw [Multiset.esymm_of_card_lt hlt1, Multiset.esymm_of_card_lt hlt2,
      Multiset.esymm_of_card_lt hlt3, mul_zero, zero_add]

private lemma esymm_castSucc_add {n : ℕ} (R : Type*) [CommRing R] (k : ℕ) :
    esymm (Fin (n + 1)) R (k + 1) =
      X (Fin.last n) * rename Fin.castSucc (esymm (Fin n) R k) +
        rename Fin.castSucc (esymm (Fin n) R (k + 1)) := by
  have hmap : ∀ j, rename Fin.castSucc (esymm (Fin n) R j) =
      ((Finset.univ : Finset (Fin n)).val.map fun i ↦ X (Fin.castSucc i)).esymm j := by
    intro j
    rw [rename_eq_aeval, aeval_esymm_eq_multiset_esymm]
    rfl
  rw [hmap k, hmap (k + 1), esymm_eq_multiset_esymm, ← multiset_esymm_cons]
  congr 1
  have hfin : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb,
      true_iff]
    refine Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, trivial, rfl⟩) i
  have hnot : Fin.last n ∉ Finset.univ.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, Fin.coe_castSuccEmb, true_and, not_exists]
    intro i hi
    exact Nat.ne_of_lt i.2 (congrArg Fin.val hi)
  rw [hfin, Finset.insert_val_of_notMem hnot, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  rfl

private lemma X_last_pow_mem_esymm_span (n : ℕ) (R : Type*) [CommRing R] :
    (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (n + 1) ∈
      Submodule.span (esymmSubalg (n + 1) R)
        (Set.range fun k : Fin (n + 1) ↦
          (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ k.1) := by
  let s : Multiset (MvPolynomial (Fin (n + 1)) R) := Finset.univ.val.map X
  have hcard : s.card = n + 1 := by simp [s]
  have hprod_zero : Polynomial.eval (X (Fin.last n))
      (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod = 0 := by
    rw [Polynomial.eval_multiset_prod]
    refine Multiset.prod_eq_zero ?_
    simp only [Multiset.mem_map, s, Finset.mem_val, Finset.mem_univ, true_and]
    refine ⟨Polynomial.X - Polynomial.C (X (Fin.last n)),
      ⟨X (Fin.last n), ⟨Fin.last n, rfl⟩, rfl⟩, by simp⟩
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, hcard, ← Polynomial.coe_evalRingHom,
    map_sum] at hprod_zero
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X] at hprod_zero
  rw [Finset.sum_range_succ'] at hprod_zero
  simp only [pow_zero, Multiset.esymm_zero, one_mul, Nat.sub_zero] at hprod_zero
  have hlast : (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (n + 1) =
      - ∑ j ∈ Finset.range (n + 1),
        (-1 : MvPolynomial (Fin (n + 1)) R) ^ (j + 1) *
          (s.esymm (j + 1) * X (Fin.last n) ^ (n + 1 - (j + 1))) :=
    eq_neg_of_add_eq_zero_right hprod_zero
  rw [hlast]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  have hs_eq : s.esymm (j + 1) = esymm (Fin (n + 1)) R (j + 1) :=
    (congrFun (esymm_eq_multiset_esymm (Fin (n + 1)) R) (j + 1)).symm
  rw [hs_eq, ← mul_assoc]
  have hcoeff : ((-1 : MvPolynomial (Fin (n + 1)) R) ^ (j + 1) *
      esymm (Fin (n + 1)) R (j + 1)) ∈ esymmSubalg (n + 1) R :=
    (esymmSubalg (n + 1) R).mul_mem
      ((esymmSubalg (n + 1) R).pow_mem ((esymmSubalg (n + 1) R).neg_mem
        (esymmSubalg (n + 1) R).one_mem) _)
      (esymm_mem_esymmSubalg (n + 1) R (j + 1))
  let cSub : esymmSubalg (n + 1) R := ⟨_, hcoeff⟩
  have hsmul : cSub • ((X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ (n + 1 - (j + 1))) =
      ((-1 : MvPolynomial (Fin (n + 1)) R) ^ (j + 1) * esymm (Fin (n + 1)) R (j + 1)) *
        X (Fin.last n) ^ (n + 1 - (j + 1)) := rfl
  rw [← hsmul]
  exact Submodule.smul_mem _ cSub (Submodule.subset_span ⟨⟨n + 1 - (j + 1), by omega⟩, rfl⟩)

private lemma stdMonomials_span_top (n : ℕ) (R : Type*) [CommRing R] :
    Submodule.span (esymmSubalg n R)
      (Set.range fun a : stdExps n ↦ ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ a.1 i) = ⊤ := by
  induction n with
  | zero =>
    rw [eq_top_iff]
    intro p _
    have hp : p = (algebraMap R (esymmSubalg 0 R) (p.coeff 0)) • (1 : MvPolynomial (Fin 0) R) := by
      rw [Algebra.smul_def, mul_one]
      exact MvPolynomial.eq_C_of_isEmpty p
    rw [hp]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp [mem_stdExps]⟩, ?_⟩)
    simp
  | succ n ih =>
    let E := esymmSubalg (n + 1) R
    let spanLast : Submodule E (MvPolynomial (Fin (n + 1)) R) :=
      Submodule.span E (Set.range fun k : Fin (n + 1) ↦
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ k.1)
    have hmul_last : ∀ f ∈ spanLast, X (Fin.last n) * f ∈ spanLast := by
      intro f hf
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [mul_add]; exact spanLast.add_mem hx hy)
        (fun e x _ hx ↦ by
          rw [Algebra.smul_def, ← mul_assoc, mul_comm (X (Fin.last n)), mul_assoc,
            ← Algebra.smul_def]
          exact spanLast.smul_mem e hx) hf
      rcases hy with ⟨k, rfl⟩
      dsimp only
      rw [← pow_succ']
      rcases Nat.lt_or_ge (k.1 + 1) (n + 1) with hk | hk
      · exact Submodule.subset_span ⟨⟨k.1 + 1, hk⟩, rfl⟩
      · have heq : k.1 + 1 = n + 1 := by omega
        rw [heq]
        exact X_last_pow_mem_esymm_span n R
    have hone_last : (1 : MvPolynomial (Fin (n + 1)) R) ∈ spanLast :=
      Submodule.subset_span ⟨0, by simp⟩
    let A_last : Subalgebra E (MvPolynomial (Fin (n + 1)) R) :=
      { carrier := spanLast
        mul_mem' := fun {f g} hf hg ↦ by
          refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
            (fun x y _ _ hx hy ↦ by rw [add_mul]; exact spanLast.add_mem hx hy)
            (fun e x _ hx ↦ by
              rw [smul_mul_assoc]
              exact spanLast.smul_mem e hx) hf
          rcases hy with ⟨k, rfl⟩
          dsimp only
          induction k.1 with
          | zero => simpa using hg
          | succ m ihm =>
            rw [pow_succ', mul_assoc]
            exact hmul_last _ ihm
        one_mem' := hone_last
        add_mem' := spanLast.add_mem
        zero_mem' := spanLast.zero_mem
        algebraMap_mem' := fun e ↦ by
          rw [Algebra.algebraMap_eq_smul_one]
          exact spanLast.smul_mem e hone_last }
    have hX_last : X (Fin.last n) ∈ A_last := by
      change X (Fin.last n) ∈ spanLast
      simpa using hmul_last 1 hone_last
    have hesymm_in : ∀ k : ℕ, rename Fin.castSucc (esymm (Fin n) R k) ∈ A_last := by
      intro k
      induction k with
      | zero =>
        rw [esymm_zero, map_one]
        exact A_last.one_mem
      | succ k ihk =>
        have hrec := esymm_castSucc_add (n := n) R k
        have heq : rename Fin.castSucc (esymm (Fin n) R (k + 1)) =
            esymm (Fin (n + 1)) R (k + 1) -
              X (Fin.last n) * rename Fin.castSucc (esymm (Fin n) R k) :=
          eq_sub_of_add_eq' hrec.symm
        rw [heq]
        have he_mem : esymm (Fin (n + 1)) R (k + 1) ∈ A_last := by
          change esymm (Fin (n + 1)) R (k + 1) ∈ spanLast
          have := spanLast.smul_mem ⟨_, esymm_mem_esymmSubalg (n + 1) R (k + 1)⟩ hone_last
          simpa [Algebra.smul_def] using this
        exact A_last.sub_mem he_mem (A_last.mul_mem hX_last ihk)
    have hesymmSub_in : ∀ c ∈ esymmSubalg n R, rename Fin.castSucc c ∈ A_last := by
      intro c hc
      refine Algebra.adjoin_induction
        (fun y hy ↦ by rcases hy with ⟨k, rfl⟩; exact hesymm_in (k.1 + 1))
        (fun r ↦ by
          change rename Fin.castSucc (C r) ∈ spanLast
          rw [rename_C]
          have := spanLast.smul_mem ⟨C r, E.algebraMap_mem r⟩ hone_last
          simpa [Algebra.smul_def] using this)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact A_last.add_mem hx hy)
        (fun x y _ _ hx hy ↦ by rw [map_mul]; exact A_last.mul_mem hx hy) hc
    let M : Submodule E (MvPolynomial (Fin (n + 1)) R) :=
      Submodule.span E (Set.range fun a : stdExps (n + 1) ↦
        ∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) R) ^ a.1 i)
    have hM_mul_last : ∀ f ∈ M, f * X (Fin.last n) ∈ M := by
      intro f hf
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_mul]; exact M.add_mem hx hy)
        (fun e x _ hx ↦ by rw [smul_mul_assoc]; exact M.smul_mem e hx) hf
      rcases hy with ⟨⟨a, ha⟩, rfl⟩
      dsimp only
      have hprod : (∏ i : Fin (n + 1), (X i : MvPolynomial (Fin (n + 1)) R) ^ a i) *
          X (Fin.last n) =
          (∏ i : Fin n, (X (Fin.castSucc i) : MvPolynomial (Fin (n + 1)) R) ^ a (Fin.castSucc i)) *
            X (Fin.last n) ^ (a (Fin.last n) + 1) := by
        rw [Fin.prod_univ_castSucc, mul_assoc, ← pow_succ]
      rw [hprod]
      have hpow_in : X (Fin.last n) ^ (a (Fin.last n) + 1) ∈ spanLast := by
        rw [pow_succ']
        exact hmul_last _ (Submodule.subset_span ⟨⟨a (Fin.last n),
          Nat.lt_succ_of_le (mem_stdExps.mp ha (Fin.last n))⟩, rfl⟩)
      refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [mul_add]; exact M.add_mem hx hy)
        (fun e x _ hx ↦ by
          rw [Algebra.smul_def, ← mul_assoc, mul_comm (∏ i : Fin n, _), mul_assoc,
            ← Algebra.smul_def]
          exact M.smul_mem e hx) hpow_in
      rcases hz with ⟨k, rfl⟩
      dsimp only
      let a' : Fin (n + 1) → ℕ := Fin.snoc (fun i ↦ a (Fin.castSucc i)) k.1
      have ha' : a' ∈ stdExps (n + 1) := by
        rw [mem_stdExps]
        refine Fin.lastCases ?_ ?_
        · simp [a', Nat.le_of_lt_succ k.2]
        · intro i
          simpa [a'] using mem_stdExps.mp ha (Fin.castSucc i)
      refine Submodule.subset_span ⟨⟨a', ha'⟩, ?_⟩
      dsimp only
      rw [Fin.prod_univ_castSucc]
      simp [a']
    have hcast_in : ∀ p : MvPolynomial (Fin n) R, rename Fin.castSucc p ∈ M := by
      intro p
      have hp : p ∈ Submodule.span (esymmSubalg n R)
          (Set.range fun a : stdExps n ↦ ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ a.1 i) := by
        rw [ih]; trivial
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact M.add_mem hx hy)
        (fun e x _ hx ↦ ?_) hp
      · rcases hy with ⟨⟨a, ha⟩, rfl⟩
        let a' : Fin (n + 1) → ℕ := Fin.snoc a 0
        have ha' : a' ∈ stdExps (n + 1) := by
          rw [mem_stdExps]
          refine Fin.lastCases (by simp [a']) (fun i ↦ by simpa [a'] using mem_stdExps.mp ha i)
        refine Submodule.subset_span ⟨⟨a', ha'⟩, ?_⟩
        dsimp only
        rw [map_prod, Fin.prod_univ_castSucc]
        simp [a', rename_X]
      · rw [Algebra.smul_def, map_mul]
        have heA : rename Fin.castSucc e.1 ∈ spanLast := hesymmSub_in e.1 e.2
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun u v _ _ hu hv ↦ by rw [add_mul]; exact M.add_mem hu hv)
          (fun e' u _ hu ↦ by
            rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
            exact M.smul_mem e' hu) heA
        rcases hz with ⟨k, rfl⟩
        dsimp only
        rw [mul_comm]
        induction k.1 with
        | zero => simpa using hx
        | succ m ihm =>
          rw [pow_succ, ← mul_assoc]
          exact hM_mul_last _ ihm
    have hM_mul_last_pow : ∀ (k : ℕ) (f : MvPolynomial (Fin (n + 1)) R),
        f ∈ M → f * X (Fin.last n) ^ k ∈ M := by
      intro k
      induction k with
      | zero => intro f hf; simpa using hf
      | succ k ihk =>
        intro f hf
        rw [pow_succ, ← mul_assoc]
        exact hM_mul_last _ (ihk f hf)
    have hpoly_last : ∀ p : MvPolynomial (Fin (n + 1)) R,
        ∃ s : Finset ℕ, ∃ c : ℕ → MvPolynomial (Fin n) R,
          p = ∑ k ∈ s, rename Fin.castSucc (c k) * X (Fin.last n) ^ k := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        exact ⟨{0}, fun _ ↦ C r, by simp⟩
      | add f g hf hg =>
        rcases hf with ⟨s₁, c₁, rfl⟩
        rcases hg with ⟨s₂, c₂, rfl⟩
        refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then c₁ k else 0) + (if k ∈ s₂ then c₂ k else 0), ?_⟩
        have hite : ∀ (s : Finset ℕ) (c : ℕ → MvPolynomial (Fin n) R) (k : ℕ),
            rename Fin.castSucc (if k ∈ s then c k else 0) * X (Fin.last n) ^ k =
              if k ∈ s then rename Fin.castSucc (c k) * X (Fin.last n) ^ k else 0 := by
          intro s c k; split_ifs <;> simp
        simp only [map_add, add_mul, Finset.sum_add_distrib, hite]
        congr 1
        · rw [← Finset.sum_filter]; congr 1; ext k; simp
        · rw [← Finset.sum_filter]; congr 1; ext k; simp
      | mul_X f i hf =>
        rcases hf with ⟨s, c, rfl⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · refine ⟨s.image (· + 1), fun k ↦ if k = 0 then 0 else c (k - 1), ?_⟩
          rw [Finset.sum_mul, Finset.sum_image (g := fun k ↦ k + 1)
            (fun a _ b _ h ↦ Nat.succ.inj h)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [mul_assoc, pow_succ]
        · refine ⟨s, fun k ↦ c k * X j, ?_⟩
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, rename_X]
          ring
    rw [eq_top_iff]
    intro p _
    rcases hpoly_last p with ⟨s, c, rfl⟩
    exact Submodule.sum_mem M fun k _ ↦ hM_mul_last_pow k _ (hcast_in (c k))

private noncomputable def psumSubalg (n : ℕ) (K : Type*) [CommRing K] :
    Subalgebra K (MvPolynomial (Fin n) K) :=
  Algebra.adjoin K (Set.range fun j : Fin n ↦ psum (Fin n) K (j.1 + 1))

private lemma esymmSubalg_le_psumSubalg (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    esymmSubalg n K ≤ psumSubalg n K := by
  refine Algebra.adjoin_le ?_
  rintro y ⟨k, rfl⟩
  suffices h : ∀ d : ℕ, d ≤ n → esymm (Fin n) K d ∈ psumSubalg n K from h (k.1 + 1) k.2
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    rcases d with _ | d
    · rw [esymm_zero]
      exact (psumSubalg n K).one_mem
    · have hid := mul_esymm_eq_sum (Fin n) K (d + 1)
      have hsum : ((-1 : MvPolynomial (Fin n) K) ^ (d + 1 + 1) *
          ∑ a ∈ Finset.antidiagonal (d + 1) with a.1 < d + 1,
            (-1) ^ a.1 * esymm (Fin n) K a.1 * psum (Fin n) K a.2) ∈ psumSubalg n K := by
        refine (psumSubalg n K).mul_mem
          ((psumSubalg n K).pow_mem ((psumSubalg n K).neg_mem (psumSubalg n K).one_mem) _) ?_
        refine (psumSubalg n K).sum_mem fun a ha ↦ ?_
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        have ha1 : a.1 < d + 1 := ha.2
        have ha2_pos : 0 < a.2 := by omega
        refine (psumSubalg n K).mul_mem ((psumSubalg n K).mul_mem ?_ (ih a.1 ha1 (by omega))) ?_
        · exact (psumSubalg n K).pow_mem ((psumSubalg n K).neg_mem (psumSubalg n K).one_mem) _
        · exact Algebra.subset_adjoin ⟨⟨a.2 - 1, by omega⟩, by
            simp [Nat.sub_add_cancel ha2_pos]⟩
      rw [← hid] at hsum
      have hne : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hsmul := (psumSubalg n K).smul_mem hsum (((d + 1 : ℕ) : K)⁻¹)
      have heq : (((d + 1 : ℕ) : K)⁻¹) •
          (((d + 1 : ℕ) : MvPolynomial (Fin n) K) * esymm (Fin n) K (d + 1)) =
          esymm (Fin n) K (d + 1) := by
        rw [Algebra.smul_def, ← mul_assoc,
          ← map_natCast (algebraMap K (MvPolynomial (Fin n) K)) (d + 1), ← map_mul,
          inv_mul_cancel₀ hne, map_one, one_mul]
      rwa [heq] at hsmul

private lemma isHomogeneous_psum_fin (n : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    (psum (Fin n) K k).IsHomogeneous k := by
  refine IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ ?_
  simpa using (isHomogeneous_X (R := K) i).pow k

private lemma graded_psum_span {n : ℕ} (K : Type*) [Field K] [CharZero K] (d : ℕ)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    f ∈ Submodule.span K
      {g : MvPolynomial (Fin n) K |
        ∃ (a : stdExps n) (b : Fin n → ℕ),
          (∑ j : Fin n, b j * (j.1 + 1)) + ∑ i : Fin n, a.1 i = d ∧
          g = (∏ j : Fin n, psum (Fin n) K (j.1 + 1) ^ b j) *
            ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ a.1 i} := by
  have h1 : f ∈ Submodule.span (esymmSubalg n K)
      (Set.range fun a : stdExps n ↦ ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ a.1 i) := by
    rw [stdMonomials_span_top]; trivial
  have h2 : f ∈ Submodule.span (psumSubalg n K)
      (Set.range fun a : stdExps n ↦ ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ a.1 i) := by
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ Submodule.add_mem _ hu hv) (fun e x _ hx ↦ ?_) h1
    exact Submodule.smul_mem _ ⟨e.1, esymmSubalg_le_psumSubalg n K e.2⟩ hx
  have hsub_range : ∀ c ∈ psumSubalg n K, ∃ q : MvPolynomial (Fin n) K,
      c = aeval (fun j : Fin n ↦ psum (Fin n) K (j.1 + 1)) q := by
    intro c hc
    refine Algebra.adjoin_induction
      (fun y hy ↦ by rcases hy with ⟨j, rfl⟩; exact ⟨X j, by simp⟩)
      (fun r ↦ ⟨C r, by simp⟩)
      (fun u v _ _ hu hv ↦ by
        rcases hu with ⟨qu, rfl⟩; rcases hv with ⟨qv, rfl⟩
        exact ⟨qu + qv, (map_add _ qu qv).symm⟩)
      (fun u v _ _ hu hv ↦ by
        rcases hu with ⟨qu, rfl⟩; rcases hv with ⟨qv, rfl⟩
        exact ⟨qu * qv, (map_mul _ qu qv).symm⟩) hc
  have hcomp : homogeneousComponent d f = f := homogeneousComponent_eq_self hf
  rw [← hcomp]
  have hmem : f ∈ Submodule.span K
      {g : MvPolynomial (Fin n) K |
        ∃ (a : stdExps n) (b : Fin n → ℕ),
          g = (∏ j : Fin n, psum (Fin n) K (j.1 + 1) ^ b j) *
            ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ a.1 i} := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (Submodule.zero_mem _)
      (fun u v _ _ hu hv ↦ Submodule.add_mem _ hu hv) (fun c x _ hx ↦ ?_) h2
    · rcases hy with ⟨a, rfl⟩
      refine Submodule.subset_span ⟨a, 0, by simp⟩
    · rcases hsub_range c.1 c.2 with ⟨q, hq⟩
      change c.1 * x ∈ _
      rw [hq]
      clear hq c h2 h1
      induction q using MvPolynomial.induction_on with
      | C r =>
        have hsmul : (aeval (fun j : Fin n ↦ psum (Fin n) K (j.1 + 1))) (C r) * x = r • x := by
          simp [Algebra.smul_def]
        rw [hsmul]
        exact Submodule.smul_mem _ r hx
      | add u v hu hv =>
        rw [map_add, _root_.add_mul]
        exact Submodule.add_mem _ hu hv
      | mul_X u j hu =>
        rw [map_mul, aeval_X, mul_assoc, mul_comm (psum (Fin n) K (j.1 + 1)), ← mul_assoc]
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun a' b' _ _ ha' hb' ↦ by rw [_root_.add_mul]; exact Submodule.add_mem _ ha' hb')
          (fun r a' _ ha' ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha') hu
        rcases hy with ⟨a, b, rfl⟩
        refine Submodule.subset_span ⟨a, Function.update b j (b j + 1), ?_⟩
        have hprod : (∏ j' : Fin n, psum (Fin n) K (j'.1 + 1) ^ Function.update b j (b j + 1) j') =
            (∏ j' : Fin n, psum (Fin n) K (j'.1 + 1) ^ b j') * psum (Fin n) K (j.1 + 1) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun j' ↦ psum (Fin n) K (j'.1 + 1) ^ b j')
              (Finset.mem_univ j)]
          have heq : ∏ j' ∈ Finset.univ.erase j,
              psum (Fin n) K (j'.1 + 1) ^ Function.update b j (b j + 1) j' =
              ∏ j' ∈ Finset.univ.erase j, psum (Fin n) K (j'.1 + 1) ^ b j' := by
            refine Finset.prod_congr rfl fun j' hj' ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
          rw [heq, Function.update_self, pow_succ]
          ring
        rw [hprod]
        ring
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hmem
  rcases hy with ⟨a, b, rfl⟩
  have hhom : ((∏ j : Fin n, psum (Fin n) K (j.1 + 1) ^ b j) *
      ∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ a.1 i).IsHomogeneous
        ((∑ j : Fin n, b j * (j.1 + 1)) + ∑ i : Fin n, a.1 i) := by
    refine IsHomogeneous.mul ?_ ?_
    · refine IsHomogeneous.prod Finset.univ _ _ fun j _ ↦ ?_
      rw [mul_comm]
      exact (isHomogeneous_psum_fin n K (j.1 + 1)).pow (b j)
    · refine IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ ?_
      simpa using (isHomogeneous_X (R := K) i).pow (a.1 i)
  rw [homogeneousComponent_of_mem hhom]
  split_ifs with hdeg
  · exact Submodule.subset_span ⟨a, b, hdeg.symm, rfl⟩
  · exact Submodule.zero_mem _

private abbrev PolyA (m n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  MvPolynomial (Fin m × Fin n) K

private def a0Val (m n : ℕ) (K : Type*) [CommRing K] : Fin m × Fin n → K
  | (i, j) => if i.1 = j.1 then 1 else 0

private noncomputable def pA0 (m n : ℕ) (K : Type*) [CommRing K] : Ideal (PolyA m n K) :=
  RingHom.ker (eval (a0Val m n K))

private instance pA0_isPrime (m n : ℕ) (K : Type*) [CommRing K] [IsDomain K] :
    (pA0 m n K).IsPrime :=
  RingHom.ker_isPrime _

private abbrev LocA0 (m n : ℕ) (K : Type*) [CommRing K] [IsDomain K] : Type _ :=
  Localization.AtPrime (pA0 m n K)

private noncomputable def resA0 (m n : ℕ) (K : Type*) [Field K] :
    LocA0 m n K →+* K :=
  IsLocalization.lift (M := (pA0 m n K).primeCompl) (g := eval (a0Val m n K))
    fun y ↦ isUnit_iff_ne_zero.mpr y.2

private lemma resA0_algebraMap (m n : ℕ) (K : Type*) [Field K] (p : PolyA m n K) :
    resA0 m n K (algebraMap (PolyA m n K) (LocA0 m n K) p) = eval (a0Val m n K) p :=
  IsLocalization.lift_eq _ p

private lemma resA0_surjective (m n : ℕ) (K : Type*) [Field K] :
    Function.Surjective (resA0 m n K) := by
  intro c
  refine ⟨algebraMap (PolyA m n K) (LocA0 m n K) (C c), ?_⟩
  rw [resA0_algebraMap, eval_C]

private lemma ker_resA0_eq_maximalIdeal (m n : ℕ) (K : Type*) [Field K] :
    RingHom.ker (resA0 m n K) = IsLocalRing.maximalIdeal (LocA0 m n K) :=
  IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective _ (resA0_surjective m n K))

private noncomputable def axEntryB {m n : ℕ} {K : Type*} [CommRing K] {B : Type*}
    [CommRing B] (φ : PolyA m n K →+* B) (i : Fin m) : MvPolynomial (Fin n) B :=
  ∑ j : Fin n, C (φ (X (i, j))) * X j

private noncomputable def axPsumB {m n : ℕ} {K : Type*} [CommRing K] {B : Type*}
    [CommRing B] (φ : PolyA m n K →+* B) (k : ℕ) : MvPolynomial (Fin n) B :=
  ∑ i : Fin m, axEntryB φ i ^ k

private lemma isHomogeneous_axEntryB {m n : ℕ} {K : Type*} [CommRing K] {B : Type*}
    [CommRing B] (φ : PolyA m n K →+* B) (i : Fin m) :
    (axEntryB φ i).IsHomogeneous 1 := by
  refine IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
  simpa using (isHomogeneous_C (Fin n) (φ (X (i, j)))).mul (isHomogeneous_X (R := B) j)

private lemma isHomogeneous_axPsumB {m n : ℕ} {K : Type*} [CommRing K] {B : Type*}
    [CommRing B] (φ : PolyA m n K →+* B) (k : ℕ) :
    (axPsumB φ k).IsHomogeneous k := by
  refine IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ ?_
  simpa using (isHomogeneous_axEntryB φ i).pow k

private lemma map_resA0_axPsumB {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] (k : ℕ)
    (hk : 0 < k) :
    MvPolynomial.map (resA0 m n K) (axPsumB (algebraMap (PolyA m n K) (LocA0 m n K)) k) =
      psum (Fin n) K k := by
  simp only [axPsumB, axEntryB, map_sum, map_pow, map_mul, map_C, map_X,
    resA0_algebraMap, eval_X, a0Val]
  have hrow : ∀ i : Fin m,
      (∑ j : Fin n, C (if i.1 = j.1 then (1 : K) else 0) * X j : MvPolynomial (Fin n) K) =
        if hi : i.1 < n then X ⟨i.1, hi⟩ else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp
      · intro j _ hj
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [hne]
      · simp
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 ≠ j.1 := by omega
      simp [hne]
  simp only [hrow]
  rw [psum]
  symm
  refine Finset.sum_of_injOn (Fin.castLE hnm) (fun _ _ _ _ h ↦ Fin.castLE_injective hnm h)
    (fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
  · intro i _ hi
    have hnot : ¬ i.1 < n := fun h ↦
      hi ⟨⟨i.1, h⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    simp [hnot, Nat.ne_of_gt hk]
  · intro j _
    simp

private lemma nakayama_LocA0_span {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] [CharZero K]
    (f : MvPolynomial (Fin n) (LocA0 m n K)) :
    f ∈ Submodule.span
      (Algebra.adjoin (LocA0 m n K) (Set.range fun j : Fin n ↦
        axPsumB (algebraMap (PolyA m n K) (LocA0 m n K)) (j.1 + 1)))
      (Set.range fun a : stdExps n ↦
        ∏ i : Fin n, (X i : MvPolynomial (Fin n) (LocA0 m n K)) ^ a.1 i) := by
  let B := LocA0 m n K
  let φ : PolyA m n K →+* B := algebraMap (PolyA m n K) B
  let P : Fin n → MvPolynomial (Fin n) B := fun j ↦ axPsumB φ (j.1 + 1)
  let PB := Algebra.adjoin B (Set.range P)
  let S := Submodule.span PB
    (Set.range fun a : stdExps n ↦ ∏ i : Fin n, (X i : MvPolynomial (Fin n) B) ^ a.1 i)
  have hhom : ∀ d : ℕ, ∀ g ∈ homogeneousSubmodule (Fin n) B d, g ∈ S := by
    intro d
    let N_d : Submodule B (MvPolynomial (Fin n) B) := Submodule.span B
      {h : MvPolynomial (Fin n) B |
        ∃ (a : stdExps n) (b : Fin n → ℕ),
          (∑ j : Fin n, b j * (j.1 + 1)) + ∑ i : Fin n, a.1 i = d ∧
          h = (∏ j : Fin n, P j ^ b j) * ∏ i : Fin n, (X i : MvPolynomial (Fin n) B) ^ a.1 i}
    have hNd_le_S : N_d ≤ S.restrictScalars B := by
      refine Submodule.span_le.mpr ?_
      rintro h ⟨a, b, _, rfl⟩
      have hcoef : (∏ j : Fin n, P j ^ b j) ∈ PB :=
        PB.prod_mem fun j _ ↦ PB.pow_mem (Algebra.subset_adjoin ⟨j, rfl⟩) _
      change (∏ j : Fin n, P j ^ b j) * ∏ i : Fin n, (X i : MvPolynomial (Fin n) B) ^ a.1 i ∈ S
      have hsmul : (⟨∏ j : Fin n, P j ^ b j, hcoef⟩ : PB) •
          (∏ i : Fin n, (X i : MvPolynomial (Fin n) B) ^ a.1 i) =
          (∏ j : Fin n, P j ^ b j) * ∏ i : Fin n, (X i : MvPolynomial (Fin n) B) ^ a.1 i := rfl
      rw [← hsmul]
      exact S.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
    have hM_le : homogeneousSubmodule (Fin n) B d ≤
        N_d ⊔ IsLocalRing.maximalIdeal B • homogeneousSubmodule (Fin n) B d := by
      intro g hg
      have hg_hom : g.IsHomogeneous d := (mem_homogeneousSubmodule d g).mp hg
      have hbar_hom : (MvPolynomial.map (resA0 m n K) g).IsHomogeneous d :=
        hg_hom.map (resA0 m n K)
      have hbar_mem := graded_psum_span K d hbar_hom
      have hlift : ∃ g₀ ∈ N_d, MvPolynomial.map (resA0 m n K) g₀ =
          MvPolynomial.map (resA0 m n K) g := by
        refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, N_d.zero_mem, by simp⟩
          (fun u v _ _ hu hv ↦ by
            rcases hu with ⟨gu, hgu, hru⟩; rcases hv with ⟨gv, hgv, hrv⟩
            exact ⟨gu + gv, N_d.add_mem hgu hgv, by rw [map_add, hru, hrv]⟩)
          (fun c u _ hu ↦ by
            rcases hu with ⟨gu, hgu, hru⟩
            refine ⟨(φ (C c)) • gu, N_d.smul_mem _ hgu, ?_⟩
            rw [smul_eq_C_mul, map_mul, map_C, resA0_algebraMap, eval_C, hru, smul_eq_C_mul])
          hbar_mem
        rcases hy with ⟨a, b, hdeg, rfl⟩
        refine ⟨(∏ j : Fin n, P j ^ b j) *
            ∏ i : Fin n, (X i : MvPolynomial (Fin n) B) ^ a.1 i,
          Submodule.subset_span ⟨a, b, hdeg, rfl⟩, ?_⟩
        simp only [map_mul, map_prod, map_pow, map_X, P]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [map_resA0_axPsumB hnm K (j.1 + 1) (Nat.succ_pos j.1)]
      rcases hlift with ⟨g₀, hg₀_mem, hg₀_eq⟩
      have hg₀_hom : g₀.IsHomogeneous d := by
        refine Submodule.span_induction (fun y hy ↦ ?_) (isHomogeneous_zero (Fin n) B d)
          (fun u v _ _ hu hv ↦ hu.add hv) (fun c u _ hu ↦ by
            rw [smul_eq_C_mul]
            simpa using (isHomogeneous_C (Fin n) c).mul hu) hg₀_mem
        rcases hy with ⟨a, b, hdeg, rfl⟩
        rw [← hdeg]
        refine IsHomogeneous.mul ?_ ?_
        · refine IsHomogeneous.prod Finset.univ _ _ fun j _ ↦ ?_
          rw [mul_comm]
          exact (isHomogeneous_axPsumB φ (j.1 + 1)).pow (b j)
        · refine IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ ?_
          simpa using (isHomogeneous_X (R := B) i).pow (a.1 i)
      have hdiff_hom : (g - g₀).IsHomogeneous d := hg_hom.sub hg₀_hom
      have hdiff_zero : MvPolynomial.map (resA0 m n K) (g - g₀) = 0 := by
        rw [map_sub, hg₀_eq, sub_self]
      have hdiff_mem : g - g₀ ∈ IsLocalRing.maximalIdeal B • homogeneousSubmodule (Fin n) B d := by
        have hsum : g - g₀ = ∑ μ ∈ (g - g₀).support,
            ((g - g₀).coeff μ) • (monomial μ (1 : B)) := by
          conv_lhs => rw [(g - g₀).as_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [hsum]
        refine Submodule.sum_mem _ fun μ hμ ↦ ?_
        have hμ_deg : μ.degree = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact hdiff_hom (mem_support_iff.mp hμ)
        have hmon : monomial μ (1 : B) ∈ homogeneousSubmodule (Fin n) B d :=
          (mem_homogeneousSubmodule d _).mpr (isHomogeneous_monomial 1 hμ_deg)
        have hcoeff : (g - g₀).coeff μ ∈ IsLocalRing.maximalIdeal B := by
          rw [← ker_resA0_eq_maximalIdeal m n K, RingHom.mem_ker]
          have hc := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff μ) hdiff_zero
          simpa [coeff_map] using hc
        exact Submodule.smul_mem_smul hcoeff hmon
      have hsplit : g = g₀ + (g - g₀) := by abel
      rw [hsplit]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hg₀_mem) (Submodule.mem_sup_right hdiff_mem)
    have hM_le_Nd : homogeneousSubmodule (Fin n) B d ≤ N_d :=
      Submodule.le_of_le_smul_of_le_jacobson (homogeneousSubmodule_fg (Fin n) B d)
        (IsLocalRing.ringJacobson_eq_maximalIdeal (R := B)).symm.le hM_le
    exact fun g hg ↦ hNd_le_S (hM_le_Nd hg)
  rw [← MvPolynomial.sum_homogeneousComponent f]
  refine Submodule.sum_mem S fun d _ ↦ hhom d _ ?_
  rw [mem_homogeneousSubmodule]
  exact homogeneousComponent_isHomogeneous d f

private noncomputable def polyAToFuncField (m n : ℕ) (K : Type*) [Field K] :
    PolyA m n K →+* FuncField m n K :=
  (algebraMap (PolyRing m n K) (FuncField m n K)).comp (MvPolynomial.rename Sum.inl).toRingHom

private lemma polyAToFuncField_injective (m n : ℕ) (K : Type*) [Field K] :
    Function.Injective (polyAToFuncField m n K) :=
  (IsFractionRing.injective (PolyRing m n K) (FuncField m n K)).comp
    (MvPolynomial.rename_injective _ Sum.inl_injective)

private noncomputable def locA0ToFuncField (m n : ℕ) (K : Type*) [Field K] :
    LocA0 m n K →+* FuncField m n K :=
  IsLocalization.lift (M := (pA0 m n K).primeCompl) (g := polyAToFuncField m n K) fun y ↦ by
    refine isUnit_iff_ne_zero.mpr ?_
    intro h0
    have hy0 : y.1 = 0 := (polyAToFuncField_injective m n K) (by simpa using h0)
    exact y.2 (by rw [hy0]; exact (pA0 m n K).zero_mem)

private lemma locA0ToFuncField_mem_fieldKAp (m n : ℕ) (K : Type*) [Field K] (r : ℕ)
    (b : LocA0 m n K) :
    locA0ToFuncField m n K b ∈ fieldKAp m n K r := by
  obtain ⟨⟨p, q⟩, hq⟩ := IsLocalization.mk'_surjective (pA0 m n K).primeCompl b
  rw [← hq]
  have hmk : locA0ToFuncField m n K (IsLocalization.mk' (LocA0 m n K) p q) =
      polyAToFuncField m n K p / polyAToFuncField m n K q.1 := by
    rw [eq_div_iff ?_]
    · have hq_eq : polyAToFuncField m n K q.1 =
          locA0ToFuncField m n K (algebraMap (PolyA m n K) (LocA0 m n K) q.1) := by
        rw [locA0ToFuncField, IsLocalization.lift_eq]
      rw [hq_eq, ← map_mul, mul_comm,
        IsLocalization.mk'_spec' (M := (pA0 m n K).primeCompl) (S := LocA0 m n K),
        locA0ToFuncField, IsLocalization.lift_eq]
    · intro h0
      have hq0 : q.1 = 0 := (polyAToFuncField_injective m n K) (by simpa using h0)
      exact q.2 (by rw [hq0]; exact (pA0 m n K).zero_mem)
  rw [hmk]
  have hmem : ∀ s : PolyA m n K, polyAToFuncField m n K s ∈ fieldKAp m n K r := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c =>
      have hc : polyAToFuncField m n K (C c) = algebraMap K (FuncField m n K) c := by
        change algebraMap (PolyRing m n K) (FuncField m n K) (rename Sum.inl (C c)) = _
        rw [algHom_C, ← IsScalarTower.algebraMap_apply]
      rw [hc]
      exact (fieldKAp m n K r).algebraMap_mem c
    | add u v hu hv =>
      rw [map_add]
      exact (fieldKAp m n K r).add_mem hu hv
    | mul_X u p hu =>
      rw [map_mul]
      refine (fieldKAp m n K r).mul_mem hu ?_
      simpa [polyAToFuncField, rename_X] using mem_fieldKAp_X_inl m n K r p
  exact (fieldKAp m n K r).div_mem (hmem p) (hmem q.1)

private noncomputable def bxToFuncField (m n : ℕ) (K : Type*) [Field K] :
    MvPolynomial (Fin n) (LocA0 m n K) →+* FuncField m n K :=
  MvPolynomial.eval₂Hom (locA0ToFuncField m n K) fun j ↦
    algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j))

private lemma bxToFuncField_axPsumB (m n : ℕ) (K : Type*) [Field K] (k : ℕ) :
    bxToFuncField m n K (axPsumB (algebraMap (PolyA m n K) (LocA0 m n K)) k) =
      algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K k) := by
  simp only [bxToFuncField, axPsumB, axEntryB, axPowerSum, axEntry, map_sum, map_pow, map_mul,
    eval₂Hom_C, eval₂Hom_X', locA0ToFuncField, IsLocalization.lift_eq, polyAToFuncField,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]

private lemma range_polyRing_le_range_bxToFuncField (m n : ℕ) (K : Type*) [Field K]
    (f : PolyRing m n K) :
    ∃ g : MvPolynomial (Fin n) (LocA0 m n K),
      bxToFuncField m n K g = algebraMap (PolyRing m n K) (FuncField m n K) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (algebraMap (PolyA m n K) (LocA0 m n K) (C c)), ?_⟩
    simp [bxToFuncField, locA0ToFuncField, IsLocalization.lift_eq, polyAToFuncField]
  | add u v hu hv =>
    rcases hu with ⟨gu, hgu⟩; rcases hv with ⟨gv, hgv⟩
    exact ⟨gu + gv, by rw [map_add, hgu, hgv, map_add]⟩
  | mul_X u v hu =>
    rcases hu with ⟨gu, hgu⟩
    rcases v with p | j
    · refine ⟨gu * C (algebraMap (PolyA m n K) (LocA0 m n K) (X p)), ?_⟩
      have hc : bxToFuncField m n K (C (algebraMap (PolyA m n K) (LocA0 m n K) (X p))) =
          algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl p)) := by
        simp [bxToFuncField, locA0ToFuncField, IsLocalization.lift_eq, polyAToFuncField, rename_X]
      rw [map_mul, hc, hgu, map_mul]
    · refine ⟨gu * X j, ?_⟩
      have hx : bxToFuncField m n K (X j) =
          algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j)) := by
        simp [bxToFuncField]
      rw [map_mul, hx, hgu, map_mul]

private noncomputable def stdGenFunc (m n : ℕ) (K : Type*) [Field K] (a : stdExps n) :
    FuncField m n K :=
  ∏ i : Fin n, (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr i))) ^ a.1 i

private lemma span_stdGenFunc_eq_top {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] [CharZero K] :
    Submodule.span (fieldKAp m n K n) (Set.range (stdGenFunc m n K)) = ⊤ := by
  let F := fieldKAp m n K n
  let V : Submodule F (FuncField m n K) := Submodule.span F (Set.range (stdGenFunc m n K))
  have hbx_in_V : ∀ g : MvPolynomial (Fin n) (LocA0 m n K), bxToFuncField m n K g ∈ V := by
    intro g
    have hnak := nakayama_LocA0_span hnm K g
    refine Submodule.span_induction (fun y hy ↦ ?_) V.zero_mem
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact V.add_mem hu hv) (fun c u _ hu ↦ ?_) hnak
    · rcases hy with ⟨a, rfl⟩
      refine Submodule.subset_span ⟨a, ?_⟩
      simp [stdGenFunc, bxToFuncField]
    · have hc_mem : bxToFuncField m n K c.1 ∈ F := by
        refine Algebra.adjoin_induction
          (fun y hy ↦ by
            rcases hy with ⟨j, rfl⟩
            rw [bxToFuncField_axPsumB]
            exact mem_fieldKAp_axPowerSum m n K (Nat.succ_pos j.1) j.2)
          (fun b ↦ by
            simpa [bxToFuncField] using locA0ToFuncField_mem_fieldKAp m n K n b)
          (fun u v _ _ hu hv ↦ by rw [map_add]; exact F.add_mem hu hv)
          (fun u v _ _ hu hv ↦ by rw [map_mul]; exact F.mul_mem hu hv) c.2
      change bxToFuncField m n K (c.1 * u) ∈ V
      rw [map_mul]
      exact V.smul_mem ⟨bxToFuncField m n K c.1, hc_mem⟩ hu
  have hpoly_in_V : ∀ f : PolyRing m n K,
      algebraMap (PolyRing m n K) (FuncField m n K) f ∈ V := by
    intro f
    obtain ⟨g, hg⟩ := range_polyRing_le_range_bxToFuncField m n K f
    rw [← hg]
    exact hbx_in_V g
  have hV_mul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    intro x hx y hy
    refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [_root_.add_mul]; exact V.add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact V.smul_mem c hu) hx
    rcases ha with ⟨a₁, rfl⟩
    refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [_root_.mul_add]; exact V.add_mem hu hv)
      (fun c u _ hu ↦ by rw [mul_smul_comm]; exact V.smul_mem c hu) hy
    rcases hb with ⟨a₂, rfl⟩
    have hprod : stdGenFunc m n K a₁ * stdGenFunc m n K a₂ =
        bxToFuncField m n K (∏ i : Fin n, (X i : MvPolynomial (Fin n) (LocA0 m n K)) ^
          (a₁.1 i + a₂.1 i)) := by
      rw [stdGenFunc, stdGenFunc, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [bxToFuncField, pow_add]
    rw [hprod]
    exact hbx_in_V _
  have hV_one : (1 : FuncField m n K) ∈ V := by
    simpa using hpoly_in_V 1
  have hfin_V : FiniteDimensional F V :=
    Module.Finite.span_of_finite F (Set.finite_range (stdGenFunc m n K))
  have hV_inv : ∀ x ∈ V, x⁻¹ ∈ V := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0, V.zero_mem]
    · let mulX : V →ₗ[F] V :=
        { toFun := fun v ↦ ⟨x * v.1, hV_mul x hx v.1 v.2⟩
          map_add' := fun u v ↦ Subtype.ext (_root_.mul_add x u.1 v.1)
          map_smul' := fun c v ↦ Subtype.ext (mul_smul_comm (c : F) x v.1) }
      have hinj : Function.Injective mulX := by
        intro u v huv
        exact Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val huv))
      obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj ⟨1, hV_one⟩
      rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val hv)]
      exact v.2
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := PolyRing m n K) z
  rw [div_eq_mul_inv]
  exact hV_mul _ (hpoly_in_V p) _ (hV_inv _ (hpoly_in_V q))

/-- `K(A, x)` is finite-dimensional over `K(A, p₁(Ax), ..., pₙ(Ax))`. -/
theorem finiteDimensional_fieldKAp_n {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [CharZero K] :
    FiniteDimensional (fieldKAp m n K n) (FuncField m n K) := by
  have hfin : FiniteDimensional (fieldKAp m n K n)
      (⊤ : Submodule (fieldKAp m n K n) (FuncField m n K)) := by
    rw [← span_stdGenFunc_eq_top hnm K]
    exact Module.Finite.span_of_finite _ (Set.finite_range (stdGenFunc m n K))
  exact Module.Finite.equiv (Submodule.topEquiv (R := fieldKAp m n K n) (M := FuncField m n K))

/-- Upper bound `[K(A, x) : K(A, p₁(Ax), ..., pₙ(Ax))] ≤ n!` via graded Nakayama's lemma. -/
theorem finrank_fieldKAp_n_le_factorial {m n : ℕ} (hnm : n ≤ m) (K : Type*)
    [Field K] [CharZero K] :
    Module.finrank (fieldKAp m n K n) (FuncField m n K) ≤ Nat.factorial n := by
  have hle := finrank_range_le_card (R := fieldKAp m n K n) (stdGenFunc m n K)
  rwa [Set.finrank, span_stdGenFunc_eq_top hnm K, finrank_top, Fintype.card_coe,
    card_stdExps] at hle

end GradedNakayama

public section BirationalG

private lemma exists_perm_of_multiset_map_eq {α β : Type*} [Fintype α]
    {u v : α → β} (h : Finset.univ.val.map u = Finset.univ.val.map v) :
    ∃ π : Equiv.Perm α, ∀ i : α, v i = u (π i) := by
  classical
  have hcard : ∀ b : β,
      Fintype.card {i : α // v i = b} = Fintype.card {i : α // u i = b} := by
    intro b
    have hc := congrArg (Multiset.count b) h
    have hcount : ∀ f : α → β,
        Multiset.count b (Finset.univ.val.map f) = Fintype.card {i : α // f i = b} := by
      intro f
      rw [Multiset.count_map, Fintype.card_subtype, ← Finset.filter_val]
      change (Finset.univ.filter fun a ↦ b = f a).card =
        (Finset.univ.filter fun a ↦ f a = b).card
      congr 1; ext a; simp [eq_comm]
    rwa [hcount u, hcount v, eq_comm] at hc
  let eqFib : ∀ b : β, {i : α // v i = b} ≃ {i : α // u i = b} := fun b ↦
    Fintype.equivOfCardEq (hcard b)
  let π : Equiv.Perm α :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight eqFib).trans
      (Equiv.sigmaFiberEquiv u))
  exact ⟨π, fun i ↦ by simpa [π, Equiv.sigmaFiberEquiv] using ((eqFib (v i)) ⟨i, rfl⟩).2.symm⟩

lemma exists_perm_of_psum_eq {m : ℕ} {E : Type*} [Field E] [CharZero E]
    {u v : Fin m → E} (hpsum_eq : ∀ k ≤ m, ∑ i : Fin m, u i ^ k = ∑ i : Fin m, v i ^ k) :
    ∃ π : Equiv.Perm (Fin m), ∀ i : Fin m, v i = u (π i) := by
  have hesymm_eq : ∀ k ≤ m,
      (Finset.univ.val.map u).esymm k = (Finset.univ.val.map v).esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases k with _ | k
      · simp
      · have hid_u := congrArg (aeval u) (MvPolynomial.mul_esymm_eq_sum (Fin m) E (k + 1))
        have hid_v := congrArg (aeval v) (MvPolynomial.mul_esymm_eq_sum (Fin m) E (k + 1))
        simp only [MvPolynomial.psum, map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
          MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_X] at hid_u hid_v
        have hsum_uv :
            (∑ a ∈ Finset.antidiagonal (k + 1) with a.1 < k + 1,
              (-1 : E) ^ a.1 * (Finset.univ.val.map u).esymm a.1 * ∑ i : Fin m, u i ^ a.2) =
            (∑ a ∈ Finset.antidiagonal (k + 1) with a.1 < k + 1,
              (-1 : E) ^ a.1 * (Finset.univ.val.map v).esymm a.1 * ∑ i : Fin m, v i ^ a.2) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
          rw [ih a.1 ha.2 (by omega), hpsum_eq a.2 (by omega)]
        have hmul_eq : (((k + 1 : ℕ) : E)) * (Finset.univ.val.map u).esymm (k + 1) =
            (((k + 1 : ℕ) : E)) * (Finset.univ.val.map v).esymm (k + 1) := by
          push_cast at hid_u hid_v ⊢
          rw [hid_u, hid_v, hsum_uv]
        exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hmul_eq
  have hpoly_eq :
      ((Finset.univ.val.map u).map fun t ↦ Polynomial.X - Polynomial.C t).prod =
      ((Finset.univ.val.map v).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hesymm_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hmult_eq : Finset.univ.val.map u = Finset.univ.val.map v := by
    have hr := congrArg Polynomial.roots hpoly_eq
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr
  exact exists_perm_of_multiset_map_eq hmult_eq

private lemma perm_eq_one_of_minor_det_zero {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] {π : Equiv.Perm (Fin m)}
    (hminor_zero : ∀ r : Fin (n + 1) → Fin m,
      (Matrix.of fun (a c : Fin (n + 1)) ↦
        (Fin.lastCases (axEntry m n K (π (r a)))
          (fun j ↦ (X (.inl (r a, j)) : PolyRing m n K)) c : PolyRing m n K)).det = 0) :
    π = 1 := by
  by_contra hpi_ne
  have hex : ∃ i₀ : Fin m, π i₀ ≠ i₀ := by
    by_contra hno; push Not at hno; exact hpi_ne (Equiv.ext hno)
  obtain ⟨i₀, hi₀⟩ := hex
  let j₀ : Fin m := π i₀
  have hj₀_ne : j₀ ≠ i₀ := hi₀
  have hcard_rest : n - 1 ≤ ((Finset.univ.erase i₀).erase j₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hcard_rest
  let equivS' : Fin (n - 1) ≃ S' :=
    (Fintype.equivFinOfCardEq (by simp [hS'_card])).symm
  let eFun : Fin n → Fin m := fun k ↦
    if hk0 : k.1 = 0 then j₀ else (equivS' ⟨k.1 - 1, by omega⟩).1
  have heFun_inj : Function.Injective eFun := by
    intro a b hab
    dsimp only [eFun] at hab
    split_ifs at hab with ha0 hb0 hb0
    · exact Fin.ext (ha0.trans hb0.symm)
    · have hmem := hS'_sub (equivS' ⟨b.1 - 1, by omega⟩).2
      rw [← hab] at hmem; simp at hmem
    · have hmem := hS'_sub (equivS' ⟨a.1 - 1, by omega⟩).2
      rw [hab] at hmem; simp at hmem
    · have hval := congrArg Fin.val (equivS'.injective (Subtype.ext hab))
      dsimp at hval; exact Fin.ext (by omega)
  have hi₀_not_range : ∀ k : Fin n, eFun k ≠ i₀ := by
    intro k hk
    dsimp only [eFun] at hk
    split_ifs at hk with hk0
    · exact hi₀ hk
    · have hmem := hS'_sub (equivS' ⟨k.1 - 1, by omega⟩).2
      rw [hk] at hmem; simp at hmem
  let r : Fin (n + 1) → Fin m := Fin.cons i₀ eFun
  let ev : PolyRing m n K →+* K := eval fun v : Var m n ↦ match v with
    | .inl (i, j) => if eFun j = i then (1 : K) else 0
    | .inr j => if j.1 = 0 then (1 : K) else 0
  have h0 := congrArg ev (hminor_zero r)
  rw [RingHom.map_det, map_zero] at h0
  let M_eval : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    ev.mapMatrix (Matrix.of fun (a c : Fin (n + 1)) ↦
      Fin.lastCases (axEntry m n K (π (r a))) (fun j ↦ X (.inl (r a, j))) c)
  change M_eval.det = 0 at h0
  rw [Matrix.det_succ_row_zero] at h0
  have hrow0 : ∀ c : Fin (n + 1), M_eval 0 c = if c = Fin.last n then 1 else 0 := by
    intro c
    refine Fin.lastCases ?_ ?_ c
    · simp only [M_eval, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Fin.lastCases_last, r, Fin.cons_zero, axEntry, map_sum, map_mul, eval_X, ite_true, ev]
      change ∑ j : Fin n, (if eFun j = j₀ then (1 : K) else 0) *
          (if j.1 = 0 then 1 else 0) = 1
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [eFun]
      · intro j _ hj; simp [show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · simp
    · intro j
      have hne : (Fin.castSucc j : Fin (n + 1)) ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      simp only [M_eval, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Fin.lastCases_castSucc, eval_X, r, Fin.cons_zero, hne, ite_false, ev]
      simp [hi₀_not_range j]
  have hsum_single : ∑ c : Fin (n + 1), (-1 : K) ^ (c : ℕ) * M_eval 0 c *
      (M_eval.submatrix Fin.succ c.succAbove).det =
      (-1 : K) ^ n * (M_eval.submatrix Fin.succ (Fin.last n).succAbove).det := by
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp [hrow0]
    · intro c _ hc; simp [hrow0 c, hc]
    · simp
  have hsub_id : M_eval.submatrix Fin.succ (Fin.last n).succAbove = 1 := by
    ext k j
    have hs : (Fin.last n).succAbove j = Fin.castSucc j :=
      Fin.succAbove_of_castSucc_lt (Fin.last n) j (Fin.castSucc_lt_last j)
    simp only [M_eval, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, hs, Fin.lastCases_castSucc, eval_X, r, Fin.cons_succ, Matrix.one_apply, ev]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (heFun_inj h1).symm h2
    · exact absurd (congrArg eFun h2.symm) h1
    · rfl
  rw [hsum_single, hsub_id, Matrix.det_one, mul_one] at h0
  exact pow_ne_zero n (neg_ne_zero.mpr one_ne_zero) h0

private lemma det_top_square_ne_zero {m n : ℕ} (hnm : n ≤ m) (K : Type*) [Field K] :
    (Matrix.of fun k j : Fin n ↦
      (X (.inl (Fin.castLE hnm k, j)) : PolyRing m n K)).det ≠ 0 := by
  intro h0
  let pt : Var m n → K := fun v ↦ match v with
    | .inl (i, j) => if i.1 = j.1 then 1 else 0
    | .inr _ => 0
  have h1 := congrArg (eval pt) h0
  rw [RingHom.map_det, map_zero] at h1
  have hmat : (eval pt).mapMatrix (Matrix.of fun k j : Fin n ↦
      (X (.inl (Fin.castLE hnm k, j)) : PolyRing m n K)) = 1 := by
    ext k j; simp [pt, Matrix.one_apply, Fin.ext_iff]
  rw [hmat, Matrix.det_one] at h1
  exact one_ne_zero h1

private lemma algHom_eq_of_fieldKAp_m {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m)
    (K : Type*) [Field K] {E : Type*} [Field E] [CharZero E]
    [Algebra (fieldKAp m n K m) E] (σ ι : FuncField m n K →ₐ[fieldKAp m n K m] E) :
    σ = ι := by
  have hnm : n ≤ m := by omega
  let u : Fin m → E := fun i ↦ ι (algebraMap (PolyRing m n K) (FuncField m n K) (axEntry m n K i))
  let v : Fin m → E := fun i ↦ σ (algebraMap (PolyRing m n K) (FuncField m n K) (axEntry m n K i))
  have hA_fix_all : ∀ q : Fin m × Fin n,
      ι (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl q))) =
        σ (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl q))) := fun q ↦ by
    have hmem := mem_fieldKAp_X_inl m n K m q
    exact (ι.commutes ⟨_, hmem⟩).trans (σ.commutes ⟨_, hmem⟩).symm
  have hpsum_eq : ∀ k ≤ m, ∑ i : Fin m, u i ^ k = ∑ i : Fin m, v i ^ k := by
    intro k hk
    rcases k with _ | k
    · simp
    · have hmem : algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (k + 1)) ∈
          fieldKAp m n K m :=
        mem_fieldKAp_axPowerSum m n K (Nat.succ_pos k) hk
      have heq_σ : σ (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (k + 1))) =
          ι (algebraMap (PolyRing m n K) (FuncField m n K) (axPowerSum m n K (k + 1))) :=
        (σ.commutes ⟨_, hmem⟩).trans (ι.commutes ⟨_, hmem⟩).symm
      simpa [u, v, axPowerSum, map_sum, map_pow] using heq_σ.symm
  obtain ⟨π, hπ⟩ := exists_perm_of_psum_eq hpsum_eq
  have hminor_zero : ∀ r : Fin (n + 1) → Fin m,
      (Matrix.of fun (a c : Fin (n + 1)) ↦
        (Fin.lastCases (axEntry m n K (π (r a)))
          (fun j ↦ (X (.inl (r a, j)) : PolyRing m n K)) c : PolyRing m n K)).det = 0 := by
    intro r
    let M_poly : Matrix (Fin (n + 1)) (Fin (n + 1)) (PolyRing m n K) :=
      Matrix.of fun (a c : Fin (n + 1)) ↦
        Fin.lastCases (axEntry m n K (π (r a))) (fun j ↦ X (.inl (r a, j))) c
    let toE : PolyRing m n K →+* E :=
      ι.toRingHom.comp (algebraMap (PolyRing m n K) (FuncField m n K))
    have htoE_inj : Function.Injective toE :=
      (RingHom.injective ι.toRingHom).comp
        (IsFractionRing.injective (PolyRing m n K) (FuncField m n K))
    apply htoE_inj
    rw [map_zero, RingHom.map_det]
    let w : Fin (n + 1) → E :=
      Fin.lastCases (-1) fun j ↦ σ (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j)))
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlast := congrFun hw0 (Fin.last n)
      simp only [w, Fin.lastCases_last, Pi.zero_apply] at hlast
      exact neg_ne_zero.mpr one_ne_zero hlast
    have hMw : Matrix.mulVec (toE.mapMatrix M_poly) w = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, M_poly, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
        Fin.lastCases_last]
      have hlast_term : toE (axEntry m n K (π (r a))) * w (Fin.last n) = - u (π (r a)) := by
        simp only [w, toE, u, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Fin.lastCases_last]; ring
      have hcast_sum : ∑ j : Fin n, toE (X (.inl (r a, j))) * w (Fin.castSucc j) = v (r a) := by
        simp only [w, v, Fin.lastCases_castSucc, axEntry, map_sum, map_mul, toE,
          RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hA_fix_all (r a, j)]
      rw [hcast_sum, hlast_term, ← hπ (r a), add_neg_cancel]
    by_contra hdet_ne
    have hinv := congrArg (Matrix.mulVec (toE.mapMatrix M_poly)⁻¹) hMw
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hw_ne hinv
  have hpi_one : π = 1 := perm_eq_one_of_minor_det_zero hn hmn K hminor_zero
  have hσ_ax : ∀ i : Fin m, v i = u i := fun i ↦ by rw [hπ i, hpi_one]; rfl
  have hσ_x : ∀ j : Fin n,
      σ (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j))) =
        ι (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j))) := by
    let A_top : Matrix (Fin n) (Fin n) E := Matrix.of fun k j ↦
      ι (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inl (Fin.castLE hnm k, j))))
    have hA_det : A_top.det ≠ 0 := by
      have hne := det_top_square_ne_zero hnm K
      let toE : PolyRing m n K →+* E :=
        ι.toRingHom.comp (algebraMap (PolyRing m n K) (FuncField m n K))
      have htoE_inj : Function.Injective toE :=
        (RingHom.injective ι.toRingHom).comp
          (IsFractionRing.injective (PolyRing m n K) (FuncField m n K))
      have heq : A_top = toE.mapMatrix (Matrix.of fun k j : Fin n ↦
          (X (.inl (Fin.castLE hnm k, j)) : PolyRing m n K)) := by ext k j; rfl
      rw [heq, ← RingHom.map_det]
      exact fun h ↦ hne (htoE_inj (by rwa [map_zero]))
    have hmul : Matrix.mulVec A_top
        (fun j ↦ σ (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j)))) =
        Matrix.mulVec A_top
        (fun j ↦ ι (algebraMap (PolyRing m n K) (FuncField m n K) (X (.inr j)))) := by
      ext k
      have hk := hσ_ax (Fin.castLE hnm k)
      simp only [v, u, axEntry, map_sum, map_mul, Matrix.mulVec, dotProduct, A_top,
        Matrix.of_apply] at hk ⊢
      refine Eq.trans ?_ hk
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hA_fix_all (Fin.castLE hnm k, j)]
    have hinv := congrArg (Matrix.mulVec A_top⁻¹) hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA_det),
      Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    exact congrFun hinv
  have hσ_poly : ∀ p : PolyRing m n K,
      σ (algebraMap (PolyRing m n K) (FuncField m n K) p) =
        ι (algebraMap (PolyRing m n K) (FuncField m n K) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap (PolyRing m n K) (FuncField m n K) (C c) =
          algebraMap (fieldKAp m n K m) (FuncField m n K) (algebraMap K (fieldKAp m n K m) c) := by
        change algebraMap (PolyRing m n K) (FuncField m n K)
          (algebraMap K (PolyRing m n K) c) = _
        rw [← IsScalarTower.algebraMap_apply K (PolyRing m n K) (FuncField m n K),
          ← IsScalarTower.algebraMap_apply K (fieldKAp m n K m) (FuncField m n K)]
      rw [hc, σ.commutes, ι.commutes]
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, map_add, hp₁, hp₂, map_add]
    | mul_X p₁ var hp₁ =>
      rw [map_mul, map_mul, map_mul, hp₁]
      congr 1
      rcases var with q | j
      · exact (hA_fix_all q).symm
      · exact hσ_x j
  ext z
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := PolyRing m n K) z
  simp only [map_div₀, hσ_poly]

/-- Birationality of `g`: `K(A, p₁(Ax), ..., pₘ(Ax)) = K(A, x)` for `0 < n` and `n + 1 ≤ m`. -/
theorem fieldKAp_m_eq_top {m n : ℕ} (hn : 0 < n) (hmn : n + 1 ≤ m) (K : Type*)
    [Field K] [CharZero K] :
    fieldKAp m n K m = ⊤ := by
  let F := fieldKAp m n K m
  let L := FuncField m n K
  have hnm : n ≤ m := by omega
  have hle_nm : fieldKAp m n K n ≤ F := fieldKAp_mono m n K hnm
  have hfin_F : FiniteDimensional F L := by
    have hspan : Submodule.span F (Set.range (stdGenFunc m n K)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ Submodule.span (fieldKAp m n K n) (Set.range (stdGenFunc m n K)) := by
        rw [span_stdGenFunc_eq_top hnm K]; trivial
      refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ Submodule.add_mem _ hu hv) (fun c u _ hu ↦ ?_) hz
      exact Submodule.smul_mem _ ⟨c.1, hle_nm c.2⟩ hu
    have hfin' : FiniteDimensional F (⊤ : Submodule F L) := by
      rw [← hspan]
      exact Module.Finite.span_of_finite _ (Set.finite_range (stdGenFunc m n K))
    exact Module.Finite.equiv (Submodule.topEquiv (R := F) (M := L))
  have hsep : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  have hcard_eq : Module.finrank F L = Nat.card (L →ₐ[F] AlgebraicClosure F) := by
    rw [← Field.finSepDegree_eq_finrank_of_isSeparable F L,
      Field.finSepDegree_eq_of_isAlgClosed F L (AlgebraicClosure F)]
  let ι : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hsub : Subsingleton (L →ₐ[F] AlgebraicClosure F) :=
    ⟨fun σ₁ σ₂ ↦ (algHom_eq_of_fieldKAp_m hn hmn K σ₁ ι).trans
      (algHom_eq_of_fieldKAp_m hn hmn K σ₂ ι).symm⟩
  have hnonempty : Nonempty (L →ₐ[F] AlgebraicClosure F) := ⟨ι⟩
  rw [Nat.card_unique] at hcard_eq
  have hbot : (⊤ : Subalgebra F L) = ⊥ :=
    (Subalgebra.bot_eq_top_iff_finrank_eq_one.mpr hcard_eq).symm
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ (⊥ : Subalgebra F L) := by rw [← hbot]; trivial
  obtain ⟨y, rfl⟩ := hx
  exact y.2

end BirationalG

end Papers.arxiv_2405_16407
