module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansheng Wu, Ziling Heng, Chengju Li,
   Cunsheng Ding, "More MDS codes of non-Reed-Solomon type", arXiv:2401.03391 (v1),
   https://arxiv.org/abs/2401.03391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03391.ExtendedCodes
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Subset Sums, Roth–Lempel Codes, and Extended Codes $\mathcal{C}_2$

This module formalizes Sections I, II.A, and III of Yansheng Wu, Ziling Heng, Chengju Li, and
Cunsheng Ding, *"More MDS codes of non-Reed-Solomon type"* (`arXiv:2401.03391v1`), under standard
Lean axioms: subset symmetric sums and $(n, m, \delta)$-sets (`subsetSum`, `subsetPairProdSum`,
`subsetSqSum`, `subsetHomogTwo`, `IsSumAvoidingSet`), Vieta coefficient identities and polynomial
factorization (`coeff_prod_X_sub_C_sub_one`, `coeff_prod_X_sub_C_sub_two`,
`eq_C_mul_prod_of_degreeLT_of_eval_eq_zero`), Roth–Lempel codes (`rothLempelMatrix`,
`rothLempelCode`, `isPermutationEquivalent_rothLempelCode_codingTheory`,
`isMDS_rothLempelCode_iff`), barycentric nodal power-sum identities and the extended codes
$\mathcal{C}_2$ (`c2Matrix`, `c2Code`, `nodalWeightVec`, `c2ExtensionVec`,
`c2Code_eq_extendCode_rothLempelCode`), and non-Reed–Solomon-type results
(`not_isEquivalentReedSolomon_rothLempelCode`, `not_isEquivalentReedSolomon_c2Code`).

## Source correspondence

* `main.tex`: Sections I, II.A, and III (lines 151–252 and
  354–392), including Definition 2, the $(n, m, \delta)$-set definition, the
  Roth–Lempel MDS criterion (Lemma 1), and the extension presentation of
  $\mathcal{C}_2$ (Theorem 6).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_03391

open Finset Function Matrix Polynomial TauCeti
open CodingTheory hiding rothLempelMatrix rothLempelMatrix_def rothLempelCode rothLempelCode_def
  linearIndependent_row_rothLempelMatrix finrank_rothLempelCode isMDS_rothLempelCode_iff
open scoped Matrix

/-! ### 1. Subset symmetric sums and $(n, m, \delta)$-sets -/

section SubsetSums

/-- The subset sum $\sum_{i \in I} \alpha_i$ of `α : Fin n → F` over `I`. -/
def subsetSum {F : Type*} [AddCommMonoid F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) : F := ∑ i ∈ I, α i
/-- Defining expansion of `subsetSum`. -/
theorem subsetSum_def {F : Type*} [AddCommMonoid F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) : subsetSum α I = ∑ i ∈ I, α i := by rfl
/-- The subset sum over the empty set is zero. -/
@[simp, grind =] theorem subsetSum_empty {F : Type*} [AddCommMonoid F] {n : ℕ} (α : Fin n → F) :
    subsetSum α ∅ = 0 := by simp [subsetSum_def]
/-- The subset sum over a singleton `{i}` is `α i`. -/
@[simp, grind =] theorem subsetSum_singleton {F : Type*} [AddCommMonoid F] {n : ℕ}
    (α : Fin n → F) (i : Fin n) : subsetSum α {i} = α i := by simp [subsetSum_def]
/-- Inserting an element `i ∉ I` adds `α i` to `subsetSum α I`. -/
theorem subsetSum_insert {F : Type*} [AddCommMonoid F] {n : ℕ}
    (α : Fin n → F) {i : Fin n} {I : Finset (Fin n)} (hi : i ∉ I) :
    subsetSum α (insert i I) = α i + subsetSum α I := by
  rw [subsetSum_def, subsetSum_def, Finset.sum_insert hi]

/-- The elementary quadratic symmetric sum $\sum_{i < j \in I} \alpha_i \alpha_j$ over `I`. -/
def subsetPairProdSum {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) : F :=
  ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), α i * α j
/-- Defining expansion of `subsetPairProdSum`. -/
theorem subsetPairProdSum_def {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) :
    subsetPairProdSum α I = ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), α i * α j := by rfl
/-- The quadratic symmetric sum over the empty set is zero. -/
@[simp, grind =] theorem subsetPairProdSum_empty {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) : subsetPairProdSum α ∅ = 0 := by simp [subsetPairProdSum_def]
/-- The quadratic symmetric sum over a singleton is zero. -/
@[simp, grind =] theorem subsetPairProdSum_singleton {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (i : Fin n) : subsetPairProdSum α {i} = 0 := by
  simp [subsetPairProdSum_def, Finset.filter_singleton]

/-- When `a` strictly dominates all elements of `s`, inserting `a` into `s` adds
`subsetSum α s * α a` to `subsetPairProdSum α s`. -/
theorem subsetPairProdSum_insert_of_lt {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) {a : Fin n} {s : Finset (Fin n)} (ha : ∀ i ∈ s, i < a) :
    subsetPairProdSum α (insert a s) = subsetPairProdSum α s + subsetSum α s * α a := by
  have hanot : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
  rw [subsetPairProdSum_def, Finset.sum_insert hanot]
  have ha_empty : (insert a s).filter (fun j ↦ a < j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact lt_irrefl j
    · exact not_lt_of_gt (ha j hjs)
  rw [ha_empty, Finset.sum_empty, zero_add]
  have h_inner : ∀ i ∈ s, ∑ j ∈ (insert a s).filter (fun j ↦ i < j), α i * α j =
      (∑ j ∈ s.filter (fun j ↦ i < j), α i * α j) + α i * α a := fun i hi ↦ by
    have hflt : (insert a s).filter (fun j ↦ i < j) = insert a (s.filter (fun j ↦ i < j)) := by
      rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd (ha i hi) h]
    have hanot' : a ∉ s.filter (fun j ↦ i < j) := by simp [hanot]
    rw [hflt, Finset.sum_insert hanot', add_comm]
  rw [Finset.sum_congr rfl h_inner, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← subsetPairProdSum_def, ← subsetSum_def]

/-- The subset sum of squares $\sum_{i \in I} \alpha_i^2$ over `I ⊆ Fin n`. -/
def subsetSqSum {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) : F := ∑ i ∈ I, α i ^ 2
/-- Defining expansion of `subsetSqSum`. -/
theorem subsetSqSum_def {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) : subsetSqSum α I = ∑ i ∈ I, α i ^ 2 := by rfl
/-- The sum of squares over the empty set is zero. -/
@[simp, grind =] theorem subsetSqSum_empty {F : Type*} [CommSemiring F] {n : ℕ} (α : Fin n → F) :
    subsetSqSum α ∅ = 0 := by simp [subsetSqSum_def]
/-- The sum of squares over a singleton `{i}` is `α i ^ 2`. -/
@[simp, grind =] theorem subsetSqSum_singleton {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (i : Fin n) : subsetSqSum α {i} = α i ^ 2 := by simp [subsetSqSum_def]

/-- The complete homogeneous degree-$2$ symmetric sum
$\sum_{i \in I} \alpha_i^2 + \sum_{i < j \in I} \alpha_i \alpha_j$ over `I`. -/
def subsetHomogTwo {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) : F := subsetSqSum α I + subsetPairProdSum α I
/-- Defining expansion of `subsetHomogTwo`. -/
theorem subsetHomogTwo_def {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) :
    subsetHomogTwo α I = subsetSqSum α I + subsetPairProdSum α I := by rfl

/-- Square expansion identity
$(\sum_{i \in I} \alpha_i)^2 = \sum_{i \in I} \alpha_i^2 + 2 \sum_{i < j \in I} \alpha_i \alpha_j$.
-/
theorem subsetSum_sq {F : Type*} [CommSemiring F] {n : ℕ} (α : Fin n → F) (I : Finset (Fin n)) :
    subsetSum α I ^ 2 = subsetSqSum α I + 2 * subsetPairProdSum α I := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hanot : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [subsetSum_insert α hanot, subsetPairProdSum_insert_of_lt α ha,
      subsetSqSum_def, Finset.sum_insert hanot, ← subsetSqSum_def]
    calc (α a + subsetSum α s) ^ 2
        = α a ^ 2 + subsetSum α s ^ 2 + 2 * (subsetSum α s * α a) := by ring
      _ = α a ^ 2 + (subsetSqSum α s + 2 * subsetPairProdSum α s) +
            2 * (subsetSum α s * α a) := by rw [ih]
      _ = α a ^ 2 + subsetSqSum α s +
            2 * (subsetPairProdSum α s + subsetSum α s * α a) := by ring

/-- Algebraic identity `subsetHomogTwo α I = subsetSum α I ^ 2 - subsetPairProdSum α I`. -/
theorem subsetHomogTwo_eq_sq_sub {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) :
    subsetHomogTwo α I = subsetSum α I ^ 2 - subsetPairProdSum α I := by
  rw [subsetHomogTwo_def, subsetSum_sq]; ring

/-- A tuple `α : Fin n → F` forms an **$(n, m, \delta)$-set** (`IsSumAvoidingSet α m δ`) if no
`m`-element subset `I ⊆ Fin n` sums to `δ`. -/
def IsSumAvoidingSet {F : Type*} [AddCommMonoid F] {n : ℕ} (α : Fin n → F) (m : ℕ) (δ : F) : Prop :=
  ∀ I : Finset (Fin n), I.card = m → subsetSum α I ≠ δ
/-- Defining universal quantification for `IsSumAvoidingSet`. -/
theorem isSumAvoidingSet_def {F : Type*} [AddCommMonoid F] {n : ℕ} (α : Fin n → F) (m : ℕ) (δ : F) :
    IsSumAvoidingSet α m δ ↔ ∀ I : Finset (Fin n), I.card = m → subsetSum α I ≠ δ := by rfl
/-- Characterization of `IsSumAvoidingSet α m δ` by non-attainment of `δ` on all `m`-subsets. -/
@[simp, grind =] theorem isSumAvoidingSet_iff {F : Type*} [AddCommMonoid F] {n : ℕ}
    {α : Fin n → F} {m : ℕ} {δ : F} :
    IsSumAvoidingSet α m δ ↔ ∀ I : Finset (Fin n), I.card = m → subsetSum α I ≠ δ := by rfl

end SubsetSums

/-! ### 2. Vieta coefficient identities and polynomial factorization -/

section VietaAndFactorization

/-- For `I ⊆ Fin n` and `I.card < m`, `(∏ i ∈ I, (X - C (α i))).coeff m = 0`. -/
theorem coeff_prod_X_sub_C_eq_zero_of_lt {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) {m : ℕ} (hm : I.card < m) :
    (∏ i ∈ I, (X - C (α i))).coeff m = 0 := by
  induction I using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty]; have hm0 : m ≠ 0 := by omega
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hm0)
  | @insert a s hanot ih =>
    rw [Finset.card_insert_of_notMem hanot] at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hmul : (∏ i ∈ insert a s, (X - C (α i))) =
        (∏ i ∈ s, (X - C (α i))) * X - C (α a) * ∏ i ∈ s, (X - C (α i)) := by
      rw [Finset.prod_insert hanot]; ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
      ih (by omega), ih (by omega), mul_zero, sub_self]

/-- The degree-`I.card` coefficient of `∏ i ∈ I, (X - C (α i))` is `1`. -/
theorem coeff_prod_X_sub_C_self {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) : (∏ i ∈ I, (X - C (α i))).coeff I.card = 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s hanot ih =>
    rw [Finset.card_insert_of_notMem hanot]
    have hmul : (∏ i ∈ insert a s, (X - C (α i))) =
        (∏ i ∈ s, (X - C (α i))) * X - C (α a) * ∏ i ∈ s, (X - C (α i)) := by
      rw [Finset.prod_insert hanot]; ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, ih,
      coeff_prod_X_sub_C_eq_zero_of_lt α s (Nat.lt_succ_self s.card), mul_zero, sub_zero]

/-- Shifted Vieta formula `((∏ i ∈ I, (X - C (α i))) * X).coeff I.card = - subsetSum α I`. -/
theorem coeff_prod_X_sub_C_mul_X_self {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) :
    ((∏ i ∈ I, (X - C (α i))) * X).coeff I.card = - subsetSum α I := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s hanot ih =>
    rw [Finset.card_insert_of_notMem hanot, subsetSum_insert α hanot]
    have hmul : (∏ i ∈ insert a s, (X - C (α i))) * X =
        ((∏ i ∈ s, (X - C (α i))) * X) * X - C (α a) * ((∏ i ∈ s, (X - C (α i))) * X) := by
      rw [Finset.prod_insert hanot]; ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X, ih, coeff_prod_X_sub_C_self α s]; ring

/-- When `1 ≤ I.card`, `(∏ i ∈ I, (X - C (α i))).coeff (I.card - 1) = - subsetSum α I`. -/
theorem coeff_prod_X_sub_C_sub_one {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) (hI : 1 ≤ I.card) :
    (∏ i ∈ I, (X - C (α i))).coeff (I.card - 1) = - subsetSum α I := by
  rw [← Polynomial.coeff_mul_X, Nat.sub_add_cancel hI, coeff_prod_X_sub_C_mul_X_self]

/-- Shifted Vieta formula
`((∏ i ∈ I, (X - C (α i))) * X * X).coeff I.card = subsetPairProdSum α I`. -/
theorem coeff_prod_X_sub_C_mul_X_mul_X_self {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) :
    ((∏ i ∈ I, (X - C (α i))) * X * X).coeff I.card = subsetPairProdSum α I := by
  induction I using Finset.induction_on_max with
  | empty => rw [Finset.prod_empty, Finset.card_empty, subsetPairProdSum_empty]; simp
  | insert a s ha ih =>
    have hanot : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem hanot, subsetPairProdSum_insert_of_lt α ha]
    have hmul : (∏ i ∈ insert a s, (X - C (α i))) * X * X =
        ((∏ i ∈ s, (X - C (α i))) * X * X) * X -
          C (α a) * (((∏ i ∈ s, (X - C (α i))) * X) * X) := by
      rw [Finset.prod_insert hanot]; ring
    rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X, ih, coeff_prod_X_sub_C_mul_X_self]; ring

/-- When `2 ≤ I.card`, `(∏ i ∈ I, (X - C (α i))).coeff (I.card - 2) = subsetPairProdSum α I`. -/
theorem coeff_prod_X_sub_C_sub_two {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) (hI : 2 ≤ I.card) :
    (∏ i ∈ I, (X - C (α i))).coeff (I.card - 2) = subsetPairProdSum α I := by
  rw [← Polynomial.coeff_mul_X, ← Polynomial.coeff_mul_X]
  have h : I.card - 2 + 1 + 1 = I.card := by omega
  rw [h, coeff_prod_X_sub_C_mul_X_mul_X_self]

/-- If `f ∈ Polynomial.degreeLT F (T.card + 1)` vanishes at `β j` for all `j ∈ T` (`β`
injective), then `f = C (f.coeff T.card) * ∏ j ∈ T, (X - C (β j))`. -/
theorem eq_C_mul_prod_of_degreeLT_of_eval_eq_zero
    {F ι : Type*} [Field F] {β : ι → F} (hβ : Function.Injective β)
    (T : Finset ι) {f : F[X]} (hf : f ∈ Polynomial.degreeLT F (T.card + 1))
    (hroot : ∀ j ∈ T, f.eval (β j) = 0) : f = C (f.coeff T.card) * ∏ j ∈ T, (X - C (β j)) := by
  rw [Polynomial.mem_degreeLT] at hf; let P : F[X] := ∏ j ∈ T, (X - C (β j))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic T (fun j ↦ X - C (β j)) fun j _ ↦ Polynomial.monic_X_sub_C (β j)
  have hP_deg : P.natDegree = T.card := by
    simp [P, Polynomial.natDegree_prod_of_monic (h := fun j _ ↦ Polynomial.monic_X_sub_C (β j))]
  have hdiff_deg : (f - C (f.coeff T.card) * P).degree < ↑T.card := by
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hPm : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
      rw [hP_deg] at hPm; rw [hPm, mul_one, sub_self]
    · have hfm := Polynomial.coeff_eq_zero_of_degree_lt (hf.trans_le (Nat.cast_le.mpr hlt))
      have hPm : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hfm, hPm, mul_zero, sub_self]
  have hdiff_zero : f - C (f.coeff T.card) * P = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero T hβ.injOn hdiff_deg fun j hj ↦ ?_
    have hPj : P.eval (β j) = 0 := Lagrange.eval_nodal_at_node (v := β) hj; simp [hroot j hj, hPj]
  exact sub_eq_zero.mp hdiff_zero

end VietaAndFactorization

/-! ### 3. Roth–Lempel codes $RL(\boldsymbol{\alpha}, \delta, k, n + 2)$ -/

section RothLempelCodes

/-- The generator matrix $G_1 \in F^{\mathrm{Fin}\, k \times \mathrm{Fin}\,(n + 2)}$ of the
Roth–Lempel code $RL(\boldsymbol{\alpha}, \delta, k, n + 2)$. -/
def rothLempelMatrix {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ : F) (k : ℕ) : Matrix (Fin k) (Fin (n + 2)) F :=
  Matrix.of fun r : Fin k ↦ Fin.lastCases
    (if (r : ℕ) = k - 2 then 1 else if (r : ℕ) = k - 1 then δ else 0)
    (Fin.lastCases (if (r : ℕ) = k - 1 then 1 else 0) (fun i : Fin n ↦ α i ^ (r : ℕ)))
/-- Defining equation for `rothLempelMatrix`. -/
theorem rothLempelMatrix_def {F : Type*} [CommSemiring F] {n : ℕ} (α : Fin n → F) (δ : F) (k : ℕ) :
    rothLempelMatrix α δ k = Matrix.of fun r : Fin k ↦ Fin.lastCases
      (if (r : ℕ) = k - 2 then 1 else if (r : ℕ) = k - 1 then δ else 0)
      (Fin.lastCases (if (r : ℕ) = k - 1 then 1 else 0) (fun i : Fin n ↦ α i ^ (r : ℕ))) := by rfl
/-- Evaluation of `rothLempelMatrix` on the first `n` Vandermonde columns. -/
@[simp, grind =] theorem rothLempelMatrix_castSucc_castSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ : F) (k : ℕ) (r : Fin k) (i : Fin n) :
    rothLempelMatrix α δ k r i.castSucc.castSucc = α i ^ (r : ℕ) := by simp [rothLempelMatrix_def]
/-- Evaluation of `rothLempelMatrix` on column `(Fin.last n).castSucc`. -/
@[simp, grind =] theorem rothLempelMatrix_castSucc_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ : F) (k : ℕ) (r : Fin k) : rothLempelMatrix α δ k r (Fin.last n).castSucc =
      if (r : ℕ) = k - 1 then 1 else 0 := by simp [rothLempelMatrix_def]
/-- Evaluation of `rothLempelMatrix` on the last column `Fin.last (n + 1)`. -/
@[simp, grind =] theorem rothLempelMatrix_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ : F) (k : ℕ) (r : Fin k) : rothLempelMatrix α δ k r (Fin.last (n + 1)) =
      if (r : ℕ) = k - 2 then 1 else if (r : ℕ) = k - 1 then δ else 0 := by
  simp [rothLempelMatrix_def]

/-- The **Roth–Lempel linear code** $RL(\boldsymbol{\alpha}, \delta, k, n + 2) \le
\mathrm{Fin}\,(n + 2) \to F$. -/
def rothLempelCode {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ : F) (k : ℕ) : LinearCode F (Fin (n + 2)) :=
  (rothLempelMatrix α δ k).generatedBy
/-- Defining equation for `rothLempelCode`. -/
theorem rothLempelCode_def {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (δ : F) (k : ℕ) :
    rothLempelCode α δ k = (rothLempelMatrix α δ k).generatedBy := by rfl
/-- `rothLempelMatrix α δ k` is a generator matrix for `rothLempelCode α δ k`. -/
theorem isGeneratorMatrix_rothLempelMatrix {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ : F) (k : ℕ) :
    (rothLempelCode α δ k).IsGeneratorMatrix (rothLempelMatrix α δ k) := by
  rw [LinearCode.isGeneratorMatrix_def, rothLempelCode_def]

/-- First `n` coordinates of `a ᵥ* rothLempelMatrix α δ k`. -/
theorem vecMul_rothLempelMatrix_castSucc_castSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ : F) (k : ℕ) (a : Fin k → F) (i : Fin n) :
    (a ᵥ* rothLempelMatrix α δ k) i.castSucc.castSucc =
      ((Polynomial.degreeLTEquiv F k).symm a).1.eval (α i) := by
  let f := (Polynomial.degreeLTEquiv F k).symm a
  rw [Polynomial.eval_eq_sum_degreeLTEquiv f.2, LinearEquiv.apply_symm_apply,
    Matrix.vecMul_apply, dotProduct]; simp

/-- Coordinate of `a ᵥ* rothLempelMatrix α δ k` at `(Fin.last n).castSucc` when `1 ≤ k`. -/
theorem vecMul_rothLempelMatrix_castSucc_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ : F) {k : ℕ} (hk1 : 1 ≤ k) (a : Fin k → F) :
    (a ᵥ* rothLempelMatrix α δ k) (Fin.last n).castSucc = a ⟨k - 1, by omega⟩ := by
  rw [Matrix.vecMul_apply, dotProduct, Finset.sum_eq_single ⟨k - 1, by omega⟩]
  · simp
  · intro r _ hr; have hne : (r : ℕ) ≠ k - 1 := fun h ↦ hr (Fin.ext h); simp [hne]
  · simp

/-- Coordinate of `a ᵥ* rothLempelMatrix α δ k` at `Fin.last (n + 1)` when `2 ≤ k`. -/
theorem vecMul_rothLempelMatrix_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ : F) {k : ℕ} (hk2 : 2 ≤ k) (a : Fin k → F) :
    (a ᵥ* rothLempelMatrix α δ k) (Fin.last (n + 1)) =
      a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ := by
  rw [Matrix.vecMul_apply, dotProduct]
  let r₁ : Fin k := ⟨k - 2, by omega⟩; let r₂ : Fin k := ⟨k - 1, by omega⟩
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({r₁, r₂} : Finset (Fin k)))]
  · rw [Finset.sum_pair hr₁₂]; have h12 : k - 1 ≠ k - 2 := by omega
    simp [Matrix.col_apply, r₁, r₂, h12]
  · intro r _ hr; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h1 : (r : ℕ) ≠ k - 2 := fun h ↦ hr.1 (Fin.ext h)
    have h2 : (r : ℕ) ≠ k - 1 := fun h ↦ hr.2 (Fin.ext h)
    simp [Matrix.col_apply, h1, h2]

/-- When `α` is injective and `k - 2 ≤ n`, the rows of `rothLempelMatrix α δ k` are linearly
independent over `F`. -/
theorem linearIndependent_row_rothLempelMatrix {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ : F) {k : ℕ} (hkn : k - 2 ≤ n) :
    LinearIndependent F (rothLempelMatrix α δ k).row := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hvec : a ᵥ* rothLempelMatrix α δ k = 0 := by
    ext j; simpa [Matrix.vecMul_apply, dotProduct] using congrFun ha j
  by_cases hk0 : k = 0
  · intro r; exact Fin.elim0 (hk0 ▸ r)
  · by_cases hk1 : k = 1
    · intro r; have hr : r = ⟨k - 1, by omega⟩ := Fin.ext (by omega)
      have hlast := vecMul_rothLempelMatrix_castSucc_last α δ (by omega) a
      rw [hvec, Pi.zero_apply, ← hr] at hlast; exact hlast.symm
    · have hk2 : 2 ≤ k := by omega
      have ha_last : a ⟨k - 1, by omega⟩ = 0 := by
        have h1 := vecMul_rothLempelMatrix_castSucc_last α δ (by omega) a
        rw [hvec, Pi.zero_apply] at h1; exact h1.symm
      have ha_penult : a ⟨k - 2, by omega⟩ = 0 := by
        have h2 := vecMul_rothLempelMatrix_last α δ hk2 a
        rw [hvec, Pi.zero_apply, ha_last, zero_mul, add_zero] at h2; exact h2.symm
      let f := (Polynomial.degreeLTEquiv F k).symm a
      have hf_r : ∀ r : Fin k, f.1.coeff (r : ℕ) = a r := fun r ↦ by
        change Polynomial.degreeLTEquiv F k f r = a r; rw [LinearEquiv.apply_symm_apply]
      have hf_deg : f.1.degree < ↑(Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr hkn)
        rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
        by_cases hmk : m < k
        · rw [hf_r ⟨m, hmk⟩]; by_cases hm2 : m = k - 2
          · convert ha_penult
          · convert ha_last; omega
        · exact Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp f.2).trans_le (Nat.cast_le.mpr (by omega)))
      have hf0 : f.1 = 0 :=
        Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn
          hf_deg fun i _ ↦ by
          have hi := vecMul_rothLempelMatrix_castSucc_castSucc α δ k a i
          rw [hvec, Pi.zero_apply] at hi; exact hi.symm
      intro r; rw [← hf_r r, hf0, Polynomial.coeff_zero]

/-- When `α` is injective and `k - 2 ≤ n`, `rothLempelCode α δ k` has dimension `k`. -/
@[simp] theorem finrank_rothLempelCode {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ : F) {k : ℕ} (hkn : k - 2 ≤ n) :
    Module.finrank F (rothLempelCode α δ k) = k := by
  have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_rothLempelMatrix α δ k) (linearIndependent_row_rothLempelMatrix hα δ hkn)
  rw [Fintype.card_fin] at hcard; exact hcard.symm

/-- For `1 ≤ k` and `k - 2 ≤ n` with `α` injective, `rothLempelCode α δ k` is nonzero. -/
theorem rothLempelCode_ne_bot {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ : F)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k - 2 ≤ n) : rothLempelCode α δ k ≠ ⊥ := by
  intro h; have hdim := finrank_rothLempelCode hα δ hkn; rw [h, finrank_bot] at hdim; omega

/-- Canonical permutation-equivalence bridge identifying `rothLempelCode α δ k` with
`CodingTheory.rothLempelCode α δ k` via swapping the last two coordinates. -/
theorem isPermutationEquivalent_rothLempelCode_codingTheory {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ : F) {k : ℕ} (hk2 : 2 ≤ k) :
    IsPermutationEquivalent (rothLempelCode α δ k) (CodingTheory.rothLempelCode α δ k) := by
  let e : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have hmat : ∀ (r : Fin k) (j : Fin (n + 2)),
      rothLempelMatrix α δ k r j = CodingTheory.rothLempelMatrix α δ k r (e j) := fun r j ↦ by
    induction j using Fin.lastCases with
    | last =>
      have he : e (Fin.last (n + 1)) = Fin.natAdd n 0 := by
        dsimp [e]; rw [Equiv.swap_apply_right]; exact Fin.ext (by simp)
      rw [he, rothLempelMatrix_last, CodingTheory.rothLempelMatrix_apply_natAdd_zero]
      split_ifs <;> first | omega | simp
    | cast j₀ =>
      induction j₀ using Fin.lastCases with
      | last =>
        have he : e (Fin.last n).castSucc = Fin.natAdd n 1 := by
          dsimp [e]; rw [Equiv.swap_apply_left]; exact Fin.ext (by simp)
        rw [he, rothLempelMatrix_castSucc_last, CodingTheory.rothLempelMatrix_apply_natAdd_one]
        split_ifs <;> first | omega | rfl
      | cast i =>
        have hne1 : i.castSucc.castSucc ≠ (Fin.last n).castSucc := fun h ↦
          Fin.castSucc_ne_last i (Fin.castSucc_injective (n + 1) h)
        have hne2 : i.castSucc.castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last i.castSucc
        have he : e i.castSucc.castSucc = Fin.castAdd 2 i := by
          dsimp [e]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact Fin.ext rfl
        rw [he, rothLempelMatrix_castSucc_castSucc, CodingTheory.rothLempelMatrix_apply_castAdd]
  have heq : rothLempelCode α δ k = reindex (CodingTheory.rothLempelCode α δ k) e := by
    ext y; rw [rothLempelCode_def, Matrix.mem_generatedBy_iff, mem_reindex]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ᵥ* CodingTheory.rothLempelMatrix α δ k, ?_, fun j ↦ ?_⟩
      · rw [CodingTheory.rothLempelCode_def]; exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
      · simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hmat r j]
    · rintro ⟨x, hx, hxy⟩
      rw [CodingTheory.rothLempelCode_def, Matrix.mem_generatedBy_iff] at hx
      obtain ⟨a, rfl⟩ := hx; refine ⟨a, funext fun j ↦ ?_⟩; rw [← hxy j]
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hmat r j]
  rw [heq]; exact isPermutationEquivalent_reindex (CodingTheory.rothLempelCode α δ k) e

/-- **Roth–Lempel MDS criterion**: `rothLempelCode α δ k` is MDS iff
`IsSumAvoidingSet α (k - 1) δ`. -/
theorem isMDS_rothLempelCode_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    IsMDS (rothLempelCode α δ k) ↔ IsSumAvoidingSet α (k - 1) δ := by
  have hmon := (isPermutationEquivalent_rothLempelCode_codingTheory α δ (k := k) (by omega))
    |>.isMonomialEquivalent
  rw [hmon.isMDS_iff, CodingTheory.isMDS_rothLempelCode_iff hα δ hk3 hkn, isSumAvoidingSet_iff]
  simp [Finset.mem_powersetCard, subsetSum_def]

end RothLempelCodes

/-! ### 4. Extended Roth–Lempel codes $\mathcal{C}_2$ and nodal power sums -/

section CodeC2AndExtension

/-- The generator matrix $G_2 \in F^{\mathrm{Fin}\, k \times \mathrm{Fin}\,(n + 3)}$ of the
extended Roth–Lempel code $\mathcal{C}_2$. -/
def c2Matrix {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : Matrix (Fin k) (Fin (n + 3)) F :=
  Matrix.of fun r : Fin k ↦ Fin.lastCases
    (if (r : ℕ) = k - 3 then 1 else if (r : ℕ) = k - 2 then τ else if (r : ℕ) = k - 1 then π else 0)
    (fun j₀ : Fin (n + 2) ↦ rothLempelMatrix α δ k r j₀)
/-- Defining equation for `c2Matrix`. -/
theorem c2Matrix_def {F : Type*} [CommSemiring F] {n : ℕ} (α : Fin n → F) (δ τ π : F) (k : ℕ) :
    c2Matrix α δ τ π k = Matrix.of fun r : Fin k ↦ Fin.lastCases
      (if (r : ℕ) = k - 3 then 1 else if (r : ℕ) = k - 2 then τ
        else if (r : ℕ) = k - 1 then π else 0)
      (fun j₀ : Fin (n + 2) ↦ rothLempelMatrix α δ k r j₀) := by rfl
/-- On the first `n + 2` columns, `c2Matrix` agrees with `rothLempelMatrix`. -/
@[simp, grind =] theorem c2Matrix_castSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) (r : Fin k) (j₀ : Fin (n + 2)) :
    c2Matrix α δ τ π k r j₀.castSucc = rothLempelMatrix α δ k r j₀ := by simp [c2Matrix_def]
/-- On the last column `Fin.last (n + 2)`, `c2Matrix` equals `(0, …, 0, 1, τ, π)`. -/
@[simp, grind =] theorem c2Matrix_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) (r : Fin k) : c2Matrix α δ τ π k r (Fin.last (n + 2)) =
      if (r : ℕ) = k - 3 then 1 else if (r : ℕ) = k - 2 then τ
        else if (r : ℕ) = k - 1 then π else 0 := by
  simp [c2Matrix_def]

/-- The linear code $\mathcal{C}_2 \le \mathrm{Fin}\,(n + 3) \to F$ generated by the rows of
`c2Matrix α δ τ π k`. -/
def c2Code {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : LinearCode F (Fin (n + 3)) :=
  (c2Matrix α δ τ π k).generatedBy
/-- Defining equation for `c2Code`. -/
theorem c2Code_def {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (δ τ π : F) (k : ℕ) :
    c2Code α δ τ π k = (c2Matrix α δ τ π k).generatedBy := by rfl
/-- `c2Matrix α δ τ π k` is a generator matrix for `c2Code α δ τ π k`. -/
theorem isGeneratorMatrix_c2Matrix {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) :
    (c2Code α δ τ π k).IsGeneratorMatrix (c2Matrix α δ τ π k) := by
  rw [LinearCode.isGeneratorMatrix_def, c2Code_def]

/-- Coordinate of `a ᵥ* c2Matrix α δ τ π k` at `Fin.last (n + 2)` when `3 ≤ k`. -/
theorem vecMul_c2Matrix_last {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (a : Fin k → F) :
    (a ᵥ* c2Matrix α δ τ π k) (Fin.last (n + 2)) =
      a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π := by
  rw [Matrix.vecMul_apply, dotProduct]
  let r₀ : Fin k := ⟨k - 3, by omega⟩; let r₁ : Fin k := ⟨k - 2, by omega⟩
  let r₂ : Fin k := ⟨k - 1, by omega⟩
  have hr₀₁ : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
  have hr₀₂ : r₀ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₂] at this; omega
  have hr₁₂ : r₁ ≠ r₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₁, r₂] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({r₀, r₁, r₂} : Finset (Fin k)))]
  · have hnot0 : r₀ ∉ ({r₁, r₂} : Finset (Fin k)) := by simp [hr₀₁, hr₀₂]
    rw [Finset.sum_insert hnot0, Finset.sum_pair hr₁₂]
    have h10 : k - 2 ≠ k - 3 := by omega
    have h20 : k - 1 ≠ k - 3 := by omega
    have h21 : k - 1 ≠ k - 2 := by omega
    simp [Matrix.col_apply, r₀, r₁, r₂, h10, h20, h21, add_assoc]
  · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have h0 : (r : ℕ) ≠ k - 3 := fun h ↦ hr.1 (Fin.ext h)
    have h1 : (r : ℕ) ≠ k - 2 := fun h ↦ hr.2.1 (Fin.ext h)
    have h2 : (r : ℕ) ≠ k - 1 := fun h ↦ hr.2.2 (Fin.ext h)
    simp [Matrix.col_apply, h0, h1, h2]

/-- When `α` is injective and `k - 3 ≤ n`, the rows of `c2Matrix α δ τ π k` are linearly
independent over `F`. -/
theorem linearIndependent_row_c2Matrix {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hkn : k - 3 ≤ n) :
    LinearIndependent F (c2Matrix α δ τ π k).row := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hvec : a ᵥ* c2Matrix α δ τ π k = 0 := by
    ext j; simpa [Matrix.vecMul_apply, dotProduct] using congrFun ha j
  have hvec_rl : a ᵥ* rothLempelMatrix α δ k = 0 := by
    ext j₀; simpa [Matrix.vecMul_apply, dotProduct] using congrFun hvec j₀.castSucc
  by_cases hk2 : k - 2 ≤ n
  · have hli := linearIndependent_row_rothLempelMatrix hα δ hk2
    rw [Fintype.linearIndependent_iff] at hli
    exact hli a (funext fun j₀ ↦ by
      simpa [Matrix.vecMul_apply, dotProduct] using congrFun hvec_rl j₀)
  · have hk3 : 3 ≤ k := by omega
    have ha_last : a ⟨k - 1, by omega⟩ = 0 := by
      have h1 := vecMul_rothLempelMatrix_castSucc_last α δ (by omega) a
      rw [hvec_rl, Pi.zero_apply] at h1; exact h1.symm
    have ha_penult : a ⟨k - 2, by omega⟩ = 0 := by
      have h2 := vecMul_rothLempelMatrix_last α δ (by omega) a
      rw [hvec_rl, Pi.zero_apply, ha_last, zero_mul, add_zero] at h2; exact h2.symm
    have ha_antepenult : a ⟨k - 3, by omega⟩ = 0 := by
      have h3 := vecMul_c2Matrix_last α δ τ π hk3 a
      rw [hvec, Pi.zero_apply, ha_last, ha_penult, zero_mul, zero_mul, add_zero, add_zero] at h3
      exact h3.symm
    let f := (Polynomial.degreeLTEquiv F k).symm a
    have hf_r : ∀ r : Fin k, f.1.coeff (r : ℕ) = a r := fun r ↦ by
      change Polynomial.degreeLTEquiv F k f r = a r; rw [LinearEquiv.apply_symm_apply]
    have hf_deg : f.1.degree < ↑(Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr hkn)
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
      by_cases hmk : m < k
      · rw [hf_r ⟨m, hmk⟩]; by_cases hm3 : m = k - 3
        · convert ha_antepenult
        · by_cases hm2 : m = k - 2
          · convert ha_penult
          · convert ha_last; omega
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp f.2).trans_le (Nat.cast_le.mpr (by omega)))
    have hf0 : f.1 = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn
        hf_deg fun i _ ↦ by
        have hi := vecMul_rothLempelMatrix_castSucc_castSucc α δ k a i
        rw [hvec_rl, Pi.zero_apply] at hi; exact hi.symm
    intro r; rw [← hf_r r, hf0, Polynomial.coeff_zero]

/-- When `α` is injective and `k - 3 ≤ n`, `c2Code α δ τ π k` has dimension `k`. -/
@[simp] theorem finrank_c2Code {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hkn : k - 3 ≤ n) :
    Module.finrank F (c2Code α δ τ π k) = k := by
  have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (isGeneratorMatrix_c2Matrix α δ τ π k) (linearIndependent_row_c2Matrix hα δ τ π hkn)
  rw [Fintype.card_fin] at hcard; exact hcard.symm

/-- For `1 ≤ k` and `k - 3 ≤ n` with `α` injective, `c2Code α δ τ π k` is nonzero. -/
theorem c2Code_ne_bot {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k - 3 ≤ n) : c2Code α δ τ π k ≠ ⊥ := by
  intro h; have hdim := finrank_c2Code hα δ τ π hkn; rw [h, finrank_bot] at hdim; omega

/-- The barycentric nodal weight vector
$w_i = \left(\prod_{j \ne i} (\alpha_i - \alpha_j)\right)^{-1}$. -/
def nodalWeightVec {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (i : Fin n) : F := (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹
/-- Defining equation for `nodalWeightVec`. -/
theorem nodalWeightVec_def {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (i : Fin n) :
    nodalWeightVec α i = (∏ j ∈ Finset.univ.erase i, (α i - α j))⁻¹ := by rfl
/-- When `α` is injective, `nodalWeightVec α i` agrees with `(grsNodalUnit hα i : F)`. -/
theorem nodalWeightVec_eq_coe_grsNodalUnit {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (i : Fin n) :
    nodalWeightVec α i = (grsNodalUnit hα i : F) := by
  rw [nodalWeightVec_def, coe_grsNodalUnit, Finset.prod_inv_distrib]

/-- For `P : F[X]` of degree `< n` and injective `α`,
`∑ i : Fin n, nodalWeightVec α i * P.eval (α i) = P.coeff (n - 1)`. -/
theorem sum_nodalWeightVec_mul_eval_eq_coeff {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) {P : F[X]} (hP : P.degree < ↑n) :
    ∑ i : Fin n, nodalWeightVec α i * P.eval (α i) = P.coeff (n - 1) := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn (hcard.symm ▸ hP)
  rw [hcard] at hlag; rw [hlag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [nodalWeightVec_def, div_eq_mul_inv, mul_comm]

/-- **Euler–Jacobi power-sum vanishing** for $0 \le m < n - 1$. -/
theorem sum_nodalWeightVec_mul_pow_eq_zero {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) {m : ℕ} (hm : m < n - 1) :
    ∑ i : Fin n, nodalWeightVec α i * α i ^ m = 0 := by
  have hdeg : ((X : F[X]) ^ m).degree < ↑n := by
    rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by omega)
  have h := sum_nodalWeightVec_mul_eval_eq_coeff hα hdeg
  have hne : n - 1 ≠ m := by omega
  simpa [Polynomial.coeff_X_pow, hne] using h

/-- **Euler–Jacobi top power-sum identity** for $m = n - 1$. -/
theorem sum_nodalWeightVec_mul_pow_sub_one {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (hn : 1 ≤ n) :
    ∑ i : Fin n, nodalWeightVec α i * α i ^ (n - 1) = 1 := by
  have hdeg : ((X : F[X]) ^ (n - 1)).degree < ↑n := by
    rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by omega)
  simpa [Polynomial.coeff_X_pow] using sum_nodalWeightVec_mul_eval_eq_coeff hα hdeg

/-- **Barycentric degree-$n$ power-sum identity**:
$\sum_{i=1}^n w_i \alpha_i^n = \sum_{i=1}^n \alpha_i$. -/
theorem sum_nodalWeightVec_mul_pow_self {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (hn : 1 ≤ n) :
    ∑ i : Fin n, nodalWeightVec α i * α i ^ n = ∑ i : Fin n, α i := by
  let M : F[X] := ∏ i : Fin n, (X - C (α i)); let P : F[X] := X ^ n - M
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hP_deg : P.degree < ↑n := by
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hMm : M.coeff n = 1 := by simpa [M, hcard] using coeff_prod_X_sub_C_self α Finset.univ
      simp [hMm]
    · have hne : m ≠ n := by omega
      have hMm : M.coeff m = 0 :=
        coeff_prod_X_sub_C_eq_zero_of_lt α Finset.univ (by rw [hcard]; exact hlt)
      simp [hne, hMm]
  have hsum := sum_nodalWeightVec_mul_eval_eq_coeff hα hP_deg
  have heval : ∀ i : Fin n, P.eval (α i) = α i ^ n := fun i ↦ by
    have hMi : M.eval (α i) = 0 := Lagrange.eval_nodal_at_node (v := α) (Finset.mem_univ i)
    simp [P, hMi]
  simp_rw [heval] at hsum; rw [hsum]
  have hne : n - 1 ≠ n := by omega
  have hvieta : M.coeff (n - 1) = - ∑ i : Fin n, α i := by
    simpa [M, hcard, subsetSum_def] using
      coeff_prod_X_sub_C_sub_one α Finset.univ (by rw [hcard]; exact hn)
  simp [P, Polynomial.coeff_X_pow, hne, hvieta]

/-- **Barycentric degree-$(n + 1)$ power-sum identity**:
$\sum_{i=1}^n w_i \alpha_i^{n + 1} = (\sum_{i=1}^n \alpha_i)^2 - \sum_{i < j} \alpha_i \alpha_j$.
-/
theorem sum_nodalWeightVec_mul_pow_succ {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (hn : 1 ≤ n) :
    ∑ i : Fin n, nodalWeightVec α i * α i ^ (n + 1) =
      (∑ i : Fin n, α i) ^ 2 - subsetPairProdSum α Finset.univ := by
  let S : F := subsetSum α Finset.univ; let M : F[X] := ∏ i : Fin n, (X - C (α i))
  let Q : F[X] := (X + C S) * M; let P : F[X] := X ^ (n + 1) - Q
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hMn : M.coeff n = 1 := by simpa [M, hcard] using coeff_prod_X_sub_C_self α Finset.univ
  have hMXn : (M * X).coeff n = -S := by
    simpa [M, S, hcard] using coeff_prod_X_sub_C_mul_X_self α Finset.univ
  have hMXXn : (M * X * X).coeff n = subsetPairProdSum α Finset.univ := by
    simpa [M, hcard] using coeff_prod_X_sub_C_mul_X_mul_X_self α Finset.univ
  have hmul : Q = M * X + C S * M := by simp [Q]; ring
  have hP_deg : P.degree < ↑n := by
    rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hQn : Q.coeff n = 0 := by
        rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hMXn, hMn]; ring
      simp [hQn]
    · by_cases hmn1 : m = n + 1
      · subst hmn1
        have hMn1 : M.coeff (n + 1) = 0 :=
          coeff_prod_X_sub_C_eq_zero_of_lt α Finset.univ (by rw [hcard]; omega)
        have hQn1 : Q.coeff (n + 1) = 1 := by
          rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hMn, hMn1]
          ring
        simp [hQn1]
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hm'ne : m' ≠ n := fun h ↦ hmn1 (by omega)
        have hMm1 : M.coeff m' = 0 :=
          coeff_prod_X_sub_C_eq_zero_of_lt α Finset.univ (by rw [hcard]; omega)
        have hMm2 : M.coeff (m' + 1) = 0 :=
          coeff_prod_X_sub_C_eq_zero_of_lt α Finset.univ (by rw [hcard]; omega)
        have hQm : Q.coeff (m' + 1) = 0 := by
          rw [hmul, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul,
            hMm1, hMm2, mul_zero, add_zero]
        simp [hm'ne, hQm]
  have hsum := sum_nodalWeightVec_mul_eval_eq_coeff hα hP_deg
  have heval : ∀ i : Fin n, P.eval (α i) = α i ^ (n + 1) := fun i ↦ by
    have hMi : M.eval (α i) = 0 := Lagrange.eval_nodal_at_node (v := α) (Finset.mem_univ i)
    simp [P, Q, hMi]
  simp_rw [heval] at hsum; rw [hsum]
  have hne : n - 1 ≠ n + 1 := by omega
  have hQ_sub1 : Q.coeff (n - 1) = subsetPairProdSum α Finset.univ - S ^ 2 := by
    rw [← Polynomial.coeff_mul_X, Nat.sub_add_cancel hn]
    have hmulX : Q * X = M * X * X + C S * (M * X) := by simp [Q]; ring
    rw [hmulX, Polynomial.coeff_add, Polynomial.coeff_C_mul, hMXXn, hMXn]; ring
  simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hne, ↓reduceIte, hQ_sub1, S,
    subsetSum_def]; ring

/-- The extension vector $\mathbf{u} \in F^{n + 2}$ realizing
$\mathcal{C}_2 = \overline{RL(\boldsymbol{\alpha}, \delta, k, n + 2)}(\mathbf{u})$. -/
def c2ExtensionVec {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : Fin (n + 2) → F :=
  Fin.lastCases (τ - ∑ i : Fin n, α i)
    (Fin.lastCases
      (π - (τ - ∑ i : Fin n, α i) * δ + subsetPairProdSum α Finset.univ - (∑ i : Fin n, α i) ^ 2)
      (fun i : Fin n ↦ α i ^ (n + 2 - k) * nodalWeightVec α i))
/-- Defining equation for `c2ExtensionVec`. -/
theorem c2ExtensionVec_def {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (δ τ π : F) (k : ℕ) :
    c2ExtensionVec α δ τ π k = Fin.lastCases (τ - ∑ i : Fin n, α i) (Fin.lastCases
      (π - (τ - ∑ i : Fin n, α i) * δ + subsetPairProdSum α Finset.univ - (∑ i : Fin n, α i) ^ 2)
      (fun i : Fin n ↦ α i ^ (n + 2 - k) * nodalWeightVec α i)) := by rfl
/-- Evaluation of `c2ExtensionVec` on the first `n` coordinates. -/
@[simp, grind =] theorem c2ExtensionVec_castSucc_castSucc {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) (i : Fin n) :
    c2ExtensionVec α δ τ π k i.castSucc.castSucc =
      α i ^ (n + 2 - k) * nodalWeightVec α i := by simp [c2ExtensionVec_def]
/-- Evaluation of `c2ExtensionVec` at coordinate `(Fin.last n).castSucc`. -/
@[simp, grind =] theorem c2ExtensionVec_castSucc_last {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : c2ExtensionVec α δ τ π k (Fin.last n).castSucc =
      π - (τ - ∑ i : Fin n, α i) * δ + subsetPairProdSum α Finset.univ -
        (∑ i : Fin n, α i) ^ 2 := by simp [c2ExtensionVec_def]
/-- Evaluation of `c2ExtensionVec` at the last coordinate `Fin.last (n + 1)`. -/
@[simp, grind =] theorem c2ExtensionVec_last {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) :
    c2ExtensionVec α δ τ π k (Fin.last (n + 1)) = τ - ∑ i : Fin n, α i := by
  simp [c2ExtensionVec_def]

/-- Matrix-vector product identity $G_1 \mathbf{u}^T = (0, \dots, 0, 1, \tau, \pi)^T$. -/
theorem rothLempelMatrix_mulVec_c2ExtensionVec {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n + 1) (r : Fin k) :
    (rothLempelMatrix α δ k *ᵥ c2ExtensionVec α δ τ π k) r =
      if (r : ℕ) = k - 3 then 1 else if (r : ℕ) = k - 2 then τ
        else if (r : ℕ) = k - 1 then π else 0 := by
  have ⟨hn1, h32, h31, h23, h21, h13, h12⟩ :
      1 ≤ n ∧ k - 3 ≠ k - 2 ∧ k - 3 ≠ k - 1 ∧ k - 2 ≠ k - 3 ∧
        k - 2 ≠ k - 1 ∧ k - 1 ≠ k - 3 ∧ k - 1 ≠ k - 2 := by omega
  rw [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Matrix.row_apply, rothLempelMatrix_castSucc_castSucc,
    c2ExtensionVec_castSucc_castSucc, rothLempelMatrix_castSucc_last,
    c2ExtensionVec_castSucc_last, rothLempelMatrix_last, c2ExtensionVec_last]
  have hpow_sum : (∑ i : Fin n, α i ^ (r : ℕ) * (α i ^ (n + 2 - k) * nodalWeightVec α i)) =
      ∑ i : Fin n, nodalWeightVec α i * α i ^ ((r : ℕ) + (n + 2 - k)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
  rw [hpow_sum]
  by_cases hr3 : (r : ℕ) = k - 3
  · have hexp : (r : ℕ) + (n + 2 - k) = n - 1 := by omega
    rw [hexp, sum_nodalWeightVec_mul_pow_sub_one hα hn1, hr3]; simp [h32, h31]
  · by_cases hr2 : (r : ℕ) = k - 2
    · have hexp : (r : ℕ) + (n + 2 - k) = n := by omega
      rw [hexp, sum_nodalWeightVec_mul_pow_self hα hn1, hr2]; simp [h23, h21]
    · by_cases hr1 : (r : ℕ) = k - 1
      · have hexp : (r : ℕ) + (n + 2 - k) = n + 1 := by omega
        rw [hexp, sum_nodalWeightVec_mul_pow_succ hα hn1, hr1]
        simp only [h13, h12, ↓reduceIte, one_mul]; ring
      · have hexp : (r : ℕ) + (n + 2 - k) < n - 1 := by omega
        rw [sum_nodalWeightVec_mul_pow_eq_zero hα hexp]; simp [hr3, hr2, hr1]

/-- **Generator matrix extension identity** for `c2Matrix α δ τ π k`. -/
theorem c2Matrix_eq_extendGeneratorMatrix {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n + 1) : c2Matrix α δ τ π k =
      extendGeneratorMatrix (rothLempelMatrix α δ k) (c2ExtensionVec α δ τ π k) := by
  ext r j; induction j using Fin.lastCases with
  | last =>
    rw [c2Matrix_last, extendGeneratorMatrix_last,
      rothLempelMatrix_mulVec_c2ExtensionVec hα δ τ π hk3 hkn r]
  | cast j₀ => simp

/-- **Extension presentation of $\mathcal{C}_2$**:
$\mathcal{C}_2 = \overline{RL(\boldsymbol{\alpha}, \delta, k, n + 2)}(\mathbf{u})$. -/
theorem c2Code_eq_extendCode_rothLempelCode {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n + 1) : c2Code α δ τ π k =
      extendCode (rothLempelCode α δ k) (c2ExtensionVec α δ τ π k) := by
  rw [c2Code_def, rothLempelCode_def, c2Matrix_eq_extendGeneratorMatrix hα δ τ π hk3 hkn,
    generatedBy_extendGeneratorMatrix]

end CodeC2AndExtension

/-! ### 5. Non-Reed–Solomon-type results for Roth–Lempel codes and $\mathcal{C}_2$ -/

section NonReedSolomonType

/-- **Roth–Lempel codes are of non-Reed–Solomon type** for $3 \le k$ and $k + 1 \le n$. -/
theorem not_isEquivalentReedSolomon_rothLempelCode {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n) :
    ¬ IsEquivalentReedSolomon (rothLempelCode α δ k) := by
  classical
  rw [isEquivalentReedSolomon_iff_exists_grsCode, finrank_rothLempelCode hα δ (by omega)]
  rintro ⟨β, v, hβ, heq⟩
  let ι : Fin n ↪ Fin (n + 2) :=
    ⟨fun i : Fin n ↦ i.castSucc.castSucc,
      (Fin.castSucc_injective (n + 1)).comp (Fin.castSucc_injective n)⟩
  let j₁ : Fin (n + 2) := (Fin.last n).castSucc; let j₂ : Fin (n + 2) := Fin.last (n + 1)
  have hj₁₂ : j₁ ≠ j₂ := Fin.castSucc_ne_last (Fin.last n)
  have hι_ne_j₁ : ∀ i : Fin n, ι i ≠ j₁ := fun i h ↦
    Fin.castSucc_ne_last i (Fin.castSucc_injective (n + 1) h)
  have hι_ne_j₂ : ∀ i : Fin n, ι i ≠ j₂ := fun i ↦ Fin.castSucc_ne_last i.castSucc
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k - 3
  have hS_card : S.card = k - 3 := by
    have hmap : S = (Finset.range (k - 3)).attach.map
        ⟨fun m ↦ ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩,
          fun m₁ m₂ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists]
      exact ⟨fun hi ↦ ⟨i.1, Finset.mem_range.mpr hi, rfl⟩,
        fun ⟨m, hm, hmi⟩ ↦ hmi ▸ Finset.mem_range.mp hm⟩
    rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
  let Q : F[X] := ∏ s ∈ S, (X - C (α s)); let R : F[X] := ∏ s ∈ S, (X - C (β (ι s)))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic S (fun s ↦ X - C (α s))
    fun s _ ↦ Polynomial.monic_X_sub_C (α s)
  have hQ_natDeg : Q.natDegree = k - 3 := by
    rw [Polynomial.natDegree_prod_of_monic (h := fun s _ ↦ Polynomial.monic_X_sub_C (α s))]
    simp [hS_card]
  have hQ_eval_zero : ∀ s ∈ S, Q.eval (α s) = 0 := fun s hs ↦
    Lagrange.eval_nodal_at_node (v := α) hs
  have hQ_eval_ne_zero : ∀ i : Fin n, i ∉ S → Q.eval (α i) ≠ 0 := fun i hiS ↦ by
    change (Lagrange.nodal S α).eval (α i) ≠ 0; rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    exact fun s hs ↦ sub_ne_zero.mpr (hα.ne (fun h ↦ hiS (h ▸ hs)))
  have hR_eval_ne_zero : ∀ i : Fin n, i ∉ S → R.eval (β (ι i)) ≠ 0 := fun i hiS ↦ by
    change (Lagrange.nodal S (β ∘ ι)).eval (β (ι i)) ≠ 0
    rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    exact fun s hs ↦ sub_ne_zero.mpr ((hβ.comp ι.injective).ne (fun h ↦ hiS (h ▸ hs)))
  have hex_f : ∀ P : F[X], P ∈ Polynomial.degreeLT F k →
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        (∀ i : Fin n, (v (ι i) : F) * f.eval (β (ι i)) = P.eval (α i)) ∧
        (v j₁ : F) * f.eval (β j₁) = P.coeff (k - 1) ∧
        (v j₂ : F) * f.eval (β j₂) = P.coeff (k - 2) + P.coeff (k - 1) * δ := fun P hP ↦ by
    let a : Fin k → F := Polynomial.degreeLTEquiv F k ⟨P, hP⟩
    have ha_coeff : ∀ r : Fin k, a r = P.coeff (r : ℕ) := fun _ ↦ rfl
    obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp (heq ▸ (rothLempelCode_def α δ k).symm ▸
      Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
    refine ⟨f, hf, fun i ↦ ?_, ?_, ?_⟩
    · rw [hfx (ι i)]; change (a ᵥ* rothLempelMatrix α δ k) i.castSucc.castSucc = P.eval (α i)
      rw [vecMul_rothLempelMatrix_castSucc_castSucc, LinearEquiv.symm_apply_apply]
    · rw [hfx j₁, vecMul_rothLempelMatrix_castSucc_last α δ (by omega) a, ha_coeff]
    · rw [hfx j₂, vecMul_rothLempelMatrix_last α δ (by omega) a, ha_coeff, ha_coeff]
  let i₀ : Fin n := ⟨k - 3, by omega⟩; let i₁ : Fin n := ⟨k - 2, by omega⟩
  let i₂ : Fin n := ⟨k - 1, by omega⟩; let i₃ : Fin n := ⟨k, by omega⟩
  have ⟨hi₀S, hi₁S, hi₂S, hi₃S⟩ : i₀ ∉ S ∧ i₁ ∉ S ∧ i₂ ∉ S ∧ i₃ ∉ S :=
    ⟨by simp [S, i₀], by simp [S, i₁]; omega, by simp [S, i₂]; omega, by simp [S, i₃]⟩
  have ⟨hi₀₁, hi₂₀, hi₂₁, hi₃₀, hi₃₁, hi₂₃⟩ :
      i₀ ≠ i₁ ∧ i₂ ≠ i₀ ∧ i₂ ≠ i₁ ∧ i₃ ≠ i₀ ∧ i₃ ≠ i₁ ∧ i₂ ≠ i₃ := by
    simp only [ne_eq, Fin.ext_iff, i₀, i₁, i₂, i₃]; omega
  let S' : Finset (Fin (n + 2)) := S.map ι
  have hS'_card : S'.card = k - 3 := (Finset.card_map ι).trans hS_card
  have hR_eq : ∏ j ∈ S', (X - C (β j)) = R := by simp [S', R]
  have hj₁_not_S' : j₁ ∉ S' := by
    simp only [S', Finset.mem_map, not_exists, not_and]; exact fun s _ ↦ hι_ne_j₁ s
  have hj₂_not_S' : j₂ ∉ S' := by
    simp only [S', Finset.mem_map, not_exists, not_and]; exact fun s _ ↦ hι_ne_j₂ s
  have hfac_two : ∀ {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k)
      {u₁ u₂ : Fin (n + 2)} (hu₁₂ : u₁ ≠ u₂) (hu₁S : u₁ ∉ S') (hu₂S : u₂ ∉ S')
      (hrootS : ∀ s ∈ S, f.eval (β (ι s)) = 0)
      (hroot1 : f.eval (β u₁) = 0) (hroot2 : f.eval (β u₂) = 0),
      ∃ c : F, f = C c * ((X - C (β u₁)) * (X - C (β u₂)) * R) :=
    fun {f} hf {u₁ u₂} hu₁₂ hu₁S hu₂S hrootS hroot1 hroot2 ↦ by
      let T : Finset (Fin (n + 2)) := insert u₁ (insert u₂ S')
      have hu₁_not : u₁ ∉ insert u₂ S' := by simp [hu₁₂, hu₁S]
      have hT_card : T.card + 1 = k := by
        rw [Finset.card_insert_of_notMem hu₁_not, Finset.card_insert_of_notMem hu₂S, hS'_card]
        omega
      have hfac := eq_C_mul_prod_of_degreeLT_of_eval_eq_zero hβ T (hT_card.symm ▸ hf) fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hroot1
        · rcases Finset.mem_insert.mp hj' with rfl | hjS'
          · exact hroot2
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hjS'; exact hrootS s hs
      have hprod : ∏ j ∈ T, (X - C (β j)) = (X - C (β u₁)) * (X - C (β u₂)) * R := by
        rw [Finset.prod_insert hu₁_not, Finset.prod_insert hu₂S, hR_eq, mul_assoc]
      rw [hprod] at hfac; exact ⟨f.coeff T.card, hfac⟩
  have hP₁_deg : Q ∈ Polynomial.degreeLT F k := Polynomial.mem_degreeLT.mpr
    (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
  obtain ⟨f₁, hf₁_deg, hf₁_eval, hf₁_j₁, hf₁_j₂⟩ := hex_f Q hP₁_deg
  have hQ_c1 : Q.coeff (k - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ_c2 : Q.coeff (k - 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hQ_c1] at hf₁_j₁; rw [hQ_c2, hQ_c1, zero_mul, add_zero] at hf₁_j₂
  obtain ⟨c₁, hc₁⟩ := hfac_two hf₁_deg hj₁₂ hj₁_not_S' hj₂_not_S'
    (fun s hs ↦ (Units.mul_right_eq_zero (v (ι s))).mp (by rw [hf₁_eval s, hQ_eval_zero s hs]))
    ((Units.mul_right_eq_zero (v j₁)).mp hf₁_j₁) ((Units.mul_right_eq_zero (v j₂)).mp hf₁_j₂)
  have hfac_one : ∀ i : Fin n, i ∉ S → i₂ ≠ i → ∃ (f : F[X]) (c : F),
      (∀ m : Fin n, (v (ι m) : F) * f.eval (β (ι m)) = ((X - C (α i)) * Q).eval (α m)) ∧
      f = C c * ((X - C (β j₁)) * (X - C (β (ι i))) * R) ∧ c ≠ 0 := fun i hiS hi₂i ↦ by
    let P : F[X] := (X - C (α i)) * Q
    have hP_natDeg : P.natDegree = k - 2 := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQ_monic.ne_zero,
        Polynomial.natDegree_X_sub_C, hQ_natDeg]; omega
    have hP_deg : P ∈ Polynomial.degreeLT F k := Polynomial.mem_degreeLT.mpr
      (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
    obtain ⟨f, hf_deg, hf_eval, hf_j₁, -⟩ := hex_f P hP_deg
    have hP_c1 : P.coeff (k - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP_c1] at hf_j₁
    obtain ⟨c, hc⟩ := hfac_two hf_deg (hι_ne_j₁ i).symm hj₁_not_S' (by simp [S', hiS])
      (fun s hs ↦ (Units.mul_right_eq_zero (v (ι s))).mp (by
        rw [hf_eval s]; simp [P, hQ_eval_zero s hs]))
      ((Units.mul_right_eq_zero (v j₁)).mp hf_j₁)
      ((Units.mul_right_eq_zero (v (ι i))).mp (by rw [hf_eval i]; simp [P]))
    refine ⟨f, c, hf_eval, hc, fun hc0 ↦ ?_⟩
    have hev := hf_eval i₂; rw [hc, hc0] at hev
    simp only [map_zero, zero_mul, Polynomial.eval_zero, mul_zero, P,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact mul_ne_zero (sub_ne_zero.mpr (hα.ne hi₂i)) (hQ_eval_ne_zero i₂ hi₂S) hev.symm
  obtain ⟨f₂, c₂, hf₂_eval, hc₂, hc₂_ne⟩ := hfac_one i₀ hi₀S hi₂₀
  obtain ⟨f₃, c₃, hf₃_eval, hc₃, hc₃_ne⟩ := hfac_one i₁ hi₁S hi₂₁
  let P₄ : F[X] := (X - C (α i₀)) * (X - C (α i₁)) * Q
  have hP₄_natDeg : P₄.natDegree = k - 1 := by
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)) hQ_monic.ne_zero,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, hQ_natDeg]; omega
  have hP₄_deg : P₄ ∈ Polynomial.degreeLT F k := Polynomial.mem_degreeLT.mpr
    (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))
  obtain ⟨f₄, hf₄_deg, hf₄_eval, -, -⟩ := hex_f P₄ hP₄_deg
  obtain ⟨c₄, hc₄⟩ := hfac_two hf₄_deg (ι.injective.ne hi₀₁)
    (by simp [S', hi₀S]) (by simp [S', hi₁S])
    (fun s hs ↦ (Units.mul_right_eq_zero (v (ι s))).mp (by
      rw [hf₄_eval s]; simp [P₄, hQ_eval_zero s hs]))
    ((Units.mul_right_eq_zero (v (ι i₀))).mp (by rw [hf₄_eval i₀]; simp [P₄]))
    ((Units.mul_right_eq_zero (v (ι i₁))).mp (by rw [hf₄_eval i₁]; simp [P₄]))
  have hsyz : ∀ i : Fin n,
      f₁.eval (β (ι i)) * f₄.eval (β (ι i)) = f₂.eval (β (ι i)) * f₃.eval (β (ι i)) := fun i ↦ by
    apply mul_left_cancel₀ (mul_ne_zero (Units.ne_zero (v (ι i))) (Units.ne_zero (v (ι i))))
    calc ((v (ι i) : F) * (v (ι i) : F)) * (f₁.eval (β (ι i)) * f₄.eval (β (ι i)))
        = ((v (ι i) : F) * f₁.eval (β (ι i))) * ((v (ι i) : F) * f₄.eval (β (ι i))) := by ring
      _ = Q.eval (α i) * P₄.eval (α i) := by rw [hf₁_eval i, hf₄_eval i]
      _ = ((X - C (α i₀)) * Q).eval (α i) * ((X - C (α i₁)) * Q).eval (α i) := by
          simp only [P₄, Polynomial.eval_mul]; ring
      _ = ((v (ι i) : F) * f₂.eval (β (ι i))) * ((v (ι i) : F) * f₃.eval (β (ι i))) := by
          rw [hf₂_eval i, hf₃_eval i]
      _ = ((v (ι i) : F) * (v (ι i) : F)) * (f₂.eval (β (ι i)) * f₃.eval (β (ι i))) := by ring
  have hcancel : ∀ i : Fin n, i ∉ S → i ≠ i₀ → i ≠ i₁ →
      (c₁ * c₄) * (β (ι i) - β j₂) = (c₂ * c₃) * (β (ι i) - β j₁) := fun i hiS hii₀ hii₁ ↦ by
    have hs := hsyz i; rw [hc₁, hc₂, hc₃, hc₄] at hs
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X] at hs
    let K : F := (β (ι i) - β j₁) * (β (ι i) - β (ι i₀)) * (β (ι i) - β (ι i₁)) *
      (R.eval (β (ι i)) * R.eval (β (ι i)))
    have hK_ne : K ≠ 0 := mul_ne_zero
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hβ.ne (hι_ne_j₁ i)))
        (sub_ne_zero.mpr ((hβ.comp ι.injective).ne hii₀)))
        (sub_ne_zero.mpr ((hβ.comp ι.injective).ne hii₁)))
      (mul_ne_zero (hR_eval_ne_zero i hiS) (hR_eval_ne_zero i hiS))
    apply mul_right_cancel₀ hK_ne
    calc (c₁ * c₄) * (β (ι i) - β j₂) * K
        = (c₁ * ((β (ι i) - β j₁) * (β (ι i) - β j₂) * R.eval (β (ι i)))) *
            (c₄ * ((β (ι i) - β (ι i₀)) * (β (ι i) - β (ι i₁)) * R.eval (β (ι i)))) := by
            dsimp [K]; ring
      _ = (c₂ * ((β (ι i) - β j₁) * (β (ι i) - β (ι i₀)) * R.eval (β (ι i)))) *
            (c₃ * ((β (ι i) - β j₁) * (β (ι i) - β (ι i₁)) * R.eval (β (ι i)))) := hs
      _ = (c₂ * c₃) * (β (ι i) - β j₁) * K := by dsimp [K]; ring
  have heq₂ := hcancel i₂ hi₂S hi₂₀ hi₂₁; have heq₃ := hcancel i₃ hi₃S hi₃₀ hi₃₁
  have hdiff : (c₁ * c₄) * (β (ι i₂) - β (ι i₃)) = (c₂ * c₃) * (β (ι i₂) - β (ι i₃)) := by
    calc (c₁ * c₄) * (β (ι i₂) - β (ι i₃))
        = (c₁ * c₄) * (β (ι i₂) - β j₂) - (c₁ * c₄) * (β (ι i₃) - β j₂) := by ring
      _ = (c₂ * c₃) * (β (ι i₂) - β j₁) - (c₂ * c₃) * (β (ι i₃) - β j₁) := by rw [heq₂, heq₃]
      _ = (c₂ * c₃) * (β (ι i₂) - β (ι i₃)) := by ring
  have hc_eq : c₁ * c₄ = c₂ * c₃ :=
    mul_right_cancel₀ (sub_ne_zero.mpr ((hβ.comp ι.injective).ne hi₂₃)) hdiff
  rw [hc_eq] at heq₂
  have hβ_eq : β (ι i₂) - β j₂ = β (ι i₂) - β j₁ :=
    mul_left_cancel₀ (mul_ne_zero hc₂_ne hc₃_ne) heq₂
  have hj_eq : β j₁ = β j₂ := neg_inj.mp
    (add_left_cancel (a := β (ι i₂)) (by simpa [sub_eq_add_neg] using hβ_eq)).symm
  exact hj₁₂ (hβ hj_eq)

/-- **The extended code $\mathcal{C}_2$ is of non-Reed–Solomon type** for $3 \le k$ and
$k + 1 \le n$. -/
theorem not_isEquivalentReedSolomon_c2Code {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n) :
    ¬ IsEquivalentReedSolomon (c2Code α δ τ π k) := by
  intro h; rw [c2Code_eq_extendCode_rothLempelCode hα δ τ π hk3 (by omega)] at h
  exact not_isEquivalentReedSolomon_rothLempelCode hα δ hk3 hkn
    (isEquivalentReedSolomon_of_extendCode h)

end NonReedSolomonType

end Papers.arxiv_2401_03391
