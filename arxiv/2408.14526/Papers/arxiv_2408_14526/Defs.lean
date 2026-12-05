module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. C. Dorlas, "A Determinantal Identity",
   arXiv:2408.14526, https://arxiv.org/abs/2408.14526. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Core Definitions for Determinantal Identity

This module defines the combinatorial, polynomial, and matrix primitives used throughout the
formalization of Dorlas's determinantal identity:

1. **Subset index sums**: 1-based subset index sums `nu` and shifted index sums `nuSkip`.
2. **Pair products, generalized Vandermonde minors, and normalization ratios**: `pairProd`,
   `subsetVandermondePow`, `subsetVandermonde`, and `subsetGamma`.
3. **Determinant matrix builders**: `powMatrix`, `stepSumMatrix`, `vandermondeLastCol`,
   `vandermondeFirstCol`, and `colPowFirstCol`.
4. **Elementary symmetric polynomials**: total and single-variable-omitted sums `esymmTotal` and
   `esymmExcept`.
5. **Combinatorial tableau sequences and ordered-partition polynomials**: `boxSeqs`, `tildeSeq`,
   `phiSeq`, `psiSeq`, and `orderedPartitionPoly`.

## Main declarations

* `Papers.arxiv_2408_14526.nu`, `Papers.arxiv_2408_14526.nuSkip`
* `Papers.arxiv_2408_14526.pairProd`, `Papers.arxiv_2408_14526.subsetVandermondePow`,
  `Papers.arxiv_2408_14526.subsetVandermonde`, `Papers.arxiv_2408_14526.subsetGamma`
* `Papers.arxiv_2408_14526.powMatrix`, `Papers.arxiv_2408_14526.stepSumMatrix`,
  `Papers.arxiv_2408_14526.vandermondeLastCol`,
  `Papers.arxiv_2408_14526.vandermondeFirstCol`, `Papers.arxiv_2408_14526.colPowFirstCol`
* `Papers.arxiv_2408_14526.esymmTotal`, `Papers.arxiv_2408_14526.esymmExcept`
* `Papers.arxiv_2408_14526.boxSeqs`, `Papers.arxiv_2408_14526.tildeSeq`,
  `Papers.arxiv_2408_14526.phiSeq`, `Papers.arxiv_2408_14526.psiSeq`,
  `Papers.arxiv_2408_14526.orderedPartitionPoly`
-/

public section

namespace Papers.arxiv_2408_14526

open Finset

/-! ### 1. Subset index sums -/

section SubsetSums

/-- The 1-based index sum $\nu(I) = \sum_{i \in I} (i + 1)$ for $I \subseteq \mathrm{Fin}\, n$. -/
def nu {n : ℕ} (I : Finset (Fin n)) : ℕ := ∑ i ∈ I, (i.1 + 1)

/-- Definitional unfolding of `nu`. -/
theorem nu_def {n : ℕ} (I : Finset (Fin n)) : nu I = ∑ i ∈ I, (i.1 + 1) := by rfl

@[simp] theorem nu_empty (n : ℕ) : nu (∅ : Finset (Fin n)) = 0 := by simp [nu_def]

@[simp] theorem nu_singleton {n : ℕ} (i : Fin n) : nu ({i} : Finset (Fin n)) = i.1 + 1 := by
  simp [nu_def]

/-- Inserting an element `i ∉ I` increases `nu` by `i.1 + 1`. -/
theorem nu_insert {n : ℕ} {i : Fin n} {I : Finset (Fin n)} (hi : i ∉ I) :
    nu (insert i I) = i.1 + 1 + nu I := by simp [nu_def, Finset.sum_insert hi]

/-- Adding back an erased element `i ∈ I` recovers `nu I`. -/
theorem nu_erase_add {n : ℕ} {i : Fin n} {I : Finset (Fin n)} (hi : i ∈ I) :
    nu (I.erase i) + (i.1 + 1) = nu I := by
  rw [nu_def, nu_def, add_comm, Finset.add_sum_erase I (fun j ↦ j.1 + 1) hi]

/-- Erasing `i ∈ I` subtracts `i.1 + 1` from `nu I`. -/
theorem nu_erase {n : ℕ} {i : Fin n} {I : Finset (Fin n)} (hi : i ∈ I) :
    nu (I.erase i) = nu I - (i.1 + 1) := by have h := nu_erase_add hi; omega

/-- Twice the total 1-based index sum of `Fin n` is `n * (n + 1)`. -/
theorem two_mul_nu_univ (n : ℕ) : 2 * nu (Finset.univ : Finset (Fin n)) = n * (n + 1) := by
  induction n with
  | zero => simp [nu_def]
  | succ n ih =>
    rw [nu_def, Fin.sum_univ_castSucc]
    have ih' : 2 * ∑ x : Fin n, ((Fin.castSucc x).1 + 1) = n * (n + 1) := by
      simpa [nu_def] using ih
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢; omega

/-- The 1-based index sum of `Finset.univ` on `Fin n` equals `n * (n + 1) / 2`. -/
theorem nu_univ (n : ℕ) : nu (Finset.univ : Finset (Fin n)) = n * (n + 1) / 2 := by
  have h := two_mul_nu_univ n; omega

/-- Complementarity of `nu` on `Finset (Fin n)`. -/
theorem nu_add_nu_compl {n : ℕ} (I : Finset (Fin n)) :
    nu I + nu Iᶜ = nu (Finset.univ : Finset (Fin n)) := by
  rw [nu_def, nu_def, nu_def, Finset.sum_add_sum_compl]

/-- Twice the sum `nu I + nu Iᶜ` equals `n * (n + 1)`. -/
theorem two_mul_nu_add_nu_compl {n : ℕ} (I : Finset (Fin n)) :
    2 * (nu I + nu Iᶜ) = n * (n + 1) := by rw [nu_add_nu_compl, two_mul_nu_univ]

/-- The shifted index sum $\nu_k(I) = \sum_{i \in I,\, i < k} (i + 1) + \sum_{i \in I,\, k < i} i$
obtained by omitting position `k`. -/
def nuSkip {n : ℕ} (k : Fin n) (I : Finset (Fin n)) : ℕ :=
  ∑ i ∈ I with i < k, (i.1 + 1) + ∑ i ∈ I with k < i, i.1

/-- Definitional unfolding of `nuSkip`. -/
theorem nuSkip_def {n : ℕ} (k : Fin n) (I : Finset (Fin n)) :
    nuSkip k I = ∑ i ∈ I with i < k, (i.1 + 1) + ∑ i ∈ I with k < i, i.1 := by rfl

@[simp] theorem nuSkip_empty {n : ℕ} (k : Fin n) : nuSkip k (∅ : Finset (Fin n)) = 0 := by
  simp [nuSkip_def]

/-- Inserting `k` does not change `nuSkip k`. -/
theorem nuSkip_insert_self {n : ℕ} (k : Fin n) (I : Finset (Fin n)) :
    nuSkip k (insert k I) = nuSkip k I := by simp [nuSkip_def, Finset.filter_insert]

/-- When `k ∉ I`, `nuSkip k I` plus the count of elements of `I` above `k` equals `nu I`. -/
theorem nuSkip_add_card_filter_lt {n : ℕ} {k : Fin n} {I : Finset (Fin n)} (hk : k ∉ I) :
    nuSkip k I + (I.filter fun i ↦ k < i).card = nu I := by
  have hfilt : I.filter (fun i ↦ ¬ i < k) = I.filter (fun i ↦ k < i) := by
    ext i; simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨hi, hle⟩ ↦ ⟨hi, lt_of_le_of_ne hle (fun h ↦ hk (h ▸ hi))⟩,
      fun ⟨hi, hlt⟩ ↦ ⟨hi, hlt.le⟩⟩
  have hsplit : nu I = ∑ i ∈ I with i < k, (i.1 + 1) + ∑ i ∈ I with ¬ i < k, (i.1 + 1) := by
    rw [nu_def, Finset.sum_filter_add_sum_filter_not]
  have hadd : ∑ i ∈ I with k < i, (i.1 + 1) =
      (∑ i ∈ I with k < i, i.1) + (I.filter fun i ↦ k < i).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsplit, hfilt, hadd, nuSkip_def]; omega

/-- Reindexing along `k.succAbove` identifies `nuSkip k` with `nu`. -/
theorem nuSkip_image_succAbove {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) :
    nuSkip k (S.image k.succAbove) = nu S := by
  have hlt :
      ∑ x ∈ (S.image k.succAbove).filter (· < k), (x.1 + 1) =
        ∑ s ∈ S.filter (fun s ↦ k.succAbove s < k), (s.1 + 1) := by
    rw [Finset.filter_image, Finset.sum_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : k.succAbove s < k := (Finset.mem_filter.1 hs).2
    have hcas : s.castSucc < k := by
      by_contra h
      have hsucc := Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)
      exact (lt_asymm hsk (hsucc ▸ lt_of_le_of_lt (not_lt.1 h) Fin.castSucc_lt_succ)).elim
    rw [Fin.succAbove_of_castSucc_lt _ _ hcas, Fin.val_castSucc]
  have hgt :
      ∑ x ∈ (S.image k.succAbove).filter (k < ·), x.1 =
        ∑ s ∈ S.filter (fun s ↦ k < k.succAbove s), (s.1 + 1) := by
    rw [Finset.filter_image, Finset.sum_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : k < k.succAbove s := (Finset.mem_filter.1 hs).2
    have hcas : k ≤ s.castSucc := by
      by_contra h
      have hlt' := Fin.succAbove_of_castSucc_lt _ _ (not_le.1 h)
      exact (lt_asymm hsk (hlt' ▸ not_le.1 h)).elim
    rw [Fin.succAbove_of_le_castSucc _ _ hcas, Fin.val_succ]
  have hcompl :
      S.filter (fun s ↦ ¬ k.succAbove s < k) = S.filter (fun s ↦ k < k.succAbove s) := by
    ext s; simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨hs, hle⟩ ↦ ⟨hs, lt_of_le_of_ne hle (Fin.succAbove_ne k s).symm⟩,
      fun ⟨hs, hlt'⟩ ↦ ⟨hs, hlt'.le⟩⟩
  rw [nuSkip_def, hlt, hgt, ← hcompl, Finset.sum_filter_add_sum_filter_not, nu_def]

end SubsetSums

/-! ### 2. Pair products, generalized Vandermonde minors, and `subsetGamma` -/

section VandermondeMinors

private theorem prod_filter_lt_orderEmbOfFin {n k : ℕ} {R : Type*} [CommRing R]
    (J : Finset (Fin n)) (hJ : J.card = k) (f : Fin n → Fin n → R) :
    (∏ r : Fin k, ∏ s ∈ Finset.Ioi r, f (J.orderEmbOfFin hJ r) (J.orderEmbOfFin hJ s)) =
      ∏ i ∈ J, ∏ j ∈ J with i < j, f i j := by
  let e := J.orderEmbOfFin hJ
  have h1 :
      (∏ r : Fin k, ∏ s ∈ Finset.Ioi r, f (e r) (e s)) =
        ∏ r : Fin k, ∏ s : Fin k, if r < s then f (e r) (e s) else 1 := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext s; simp [Finset.mem_Ioi]) fun _ _ ↦ rfl
  have h2 :
      (∏ i ∈ J, ∏ j ∈ J with i < j, f i j) =
        ∏ i ∈ J, ∏ j ∈ J, if i < j then f i j else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by rw [← Finset.prod_filter]
  rw [h1, h2]
  have hsurj : ∀ i ∈ J, ∃ r, ∃ _ : r ∈ (Finset.univ : Finset (Fin k)), e r = i := by
    intro i hi; rw [← Finset.image_orderEmbOfFin_univ J hJ] at hi
    obtain ⟨r, -, hr⟩ := Finset.mem_image.1 hi; exact ⟨r, Finset.mem_univ r, hr⟩
  refine Finset.prod_bij (fun r _ ↦ e r) (fun r _ ↦ Finset.orderEmbOfFin_mem J hJ r)
    (fun _ _ _ _ hr ↦ e.injective hr) hsurj fun r _ ↦ ?_
  refine Finset.prod_bij (fun s _ ↦ e s) (fun s _ ↦ Finset.orderEmbOfFin_mem J hJ s)
    (fun _ _ _ _ hs ↦ e.injective hs) hsurj fun s _ ↦ ?_
  simp [e.lt_iff_lt]

private theorem prod_lt_image_succAbove {n : ℕ} {R : Type*} [CommRing R]
    (k : Fin (n + 1)) (S : Finset (Fin n)) (g : Fin (n + 1) → Fin (n + 1) → R) :
    (∏ i ∈ S.image k.succAbove, ∏ j ∈ S.image k.succAbove with i < j, g i j) =
      ∏ i ∈ S, ∏ j ∈ S with i < j, g (k.succAbove i) (k.succAbove j) := by
  rw [Finset.prod_image (fun x _ y _ h ↦ Fin.succAbove_right_injective h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.filter_image, Finset.prod_image (fun x _ y _ h ↦ Fin.succAbove_right_injective h)]
  refine Finset.prod_congr (by ext j; simp [(Fin.strictMono_succAbove k).lt_iff_lt]) fun _ _ ↦ rfl

/-- The unordered-pair product $\prod_{i < j \in J} (a_i a_j - 1)$ over
$J \subseteq \mathrm{Fin}\, n$. -/
def pairProd {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (J : Finset (Fin n)) : R :=
  ∏ i ∈ J, ∏ j ∈ J with i < j, (a i * a j - 1)

/-- Definitional unfolding of `pairProd`. -/
theorem pairProd_def {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (J : Finset (Fin n)) :
    pairProd a J = ∏ i ∈ J, ∏ j ∈ J with i < j, (a i * a j - 1) := by rfl

@[simp] theorem pairProd_empty {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    pairProd a (∅ : Finset (Fin n)) = 1 := by simp [pairProd_def]

@[simp] theorem pairProd_singleton {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (i : Fin n) :
    pairProd a ({i} : Finset (Fin n)) = 1 := by simp [pairProd_def, Finset.filter_singleton]

@[simp] theorem map_pairProd {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin n → R) (J : Finset (Fin n)) :
    f (pairProd a J) = pairProd (fun i ↦ f (a i)) J := by simp [pairProd_def]

/-- Factorization of `pairProd a Finset.univ` into `pairProd a J`, `pairProd a Jᶜ`, and the cross
product between `J` and `Jᶜ`. -/
theorem pairProd_univ_eq_mul_compl {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) :
    pairProd a Finset.univ =
      pairProd a J * pairProd a Jᶜ * ∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1) := by
  have hinner : ∀ i : Fin n,
      (∏ j ∈ (Finset.univ : Finset (Fin n)) with i < j, (a i * a j - 1)) =
        (∏ j ∈ J with i < j, (a i * a j - 1)) * (∏ j ∈ Jᶜ with i < j, (a i * a j - 1)) := by
    intro i; rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (i < ·)) (· ∈ J)]
    congr 1 <;> refine Finset.prod_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
  have houter :
      pairProd a Finset.univ =
        pairProd a J * pairProd a Jᶜ *
          ((∏ i ∈ J, ∏ j ∈ Jᶜ with i < j, (a i * a j - 1)) *
            (∏ i ∈ Jᶜ, ∏ j ∈ J with i < j, (a i * a j - 1))) := by
    rw [pairProd_def]; simp_rw [hinner]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
    have hJ : Finset.univ.filter (· ∈ J) = J := by ext x; simp
    have hJc : Finset.univ.filter (· ∉ J) = Jᶜ := by ext x; simp
    rw [hJ, hJc, Finset.prod_mul_distrib, Finset.prod_mul_distrib, pairProd_def, pairProd_def]; ring
  have hswap :
      (∏ i ∈ Jᶜ, ∏ j ∈ J with i < j, (a i * a j - 1)) =
        ∏ i ∈ J, ∏ j ∈ Jᶜ with j < i, (a i * a j - 1) := by
    have h1 :
        (∏ i ∈ Jᶜ, ∏ j ∈ J with i < j, (a i * a j - 1)) =
          ∏ i ∈ Jᶜ, ∏ j ∈ J, if i < j then a i * a j - 1 else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← Finset.prod_filter]
    have h2 :
        (∏ i ∈ J, ∏ j ∈ Jᶜ with j < i, (a i * a j - 1)) =
          ∏ i ∈ J, ∏ j ∈ Jᶜ, if j < i then a i * a j - 1 else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by rw [← Finset.prod_filter]
    rw [h1, h2, Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm (a i)]
  have hcross :
      (∏ i ∈ J, ∏ j ∈ Jᶜ with i < j, (a i * a j - 1)) *
          (∏ i ∈ J, ∏ j ∈ Jᶜ with j < i, (a i * a j - 1)) =
        ∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hlt : Jᶜ.filter (i < ·) = Jᶜ.filter (fun j ↦ ¬ j < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_compl, not_lt]
      exact ⟨fun ⟨hj, hij⟩ ↦ ⟨hj, hij.le⟩,
        fun ⟨hj, hji⟩ ↦ ⟨hj, lt_of_le_of_ne hji fun h ↦ hj (h ▸ hi)⟩⟩
    rw [hlt, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  rw [houter, hswap, hcross]

/-- Nonvanishing characterization for `pairProd` over an integral domain. -/
theorem pairProd_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (a : Fin n → R) (J : Finset (Fin n)) :
    pairProd a J ≠ 0 ↔ ∀ i ∈ J, ∀ j ∈ J, i < j → a i * a j ≠ 1 := by
  simp [pairProd_def, Finset.prod_ne_zero_iff, sub_ne_zero]

/-- `pairProd a J` is nonzero whenever `a i * a j ≠ 1` for all distinct `i, j ∈ J`. -/
theorem pairProd_ne_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {a : Fin n → R} {J : Finset (Fin n)}
    (ha : ∀ {i j}, i ∈ J → j ∈ J → i ≠ j → a i * a j ≠ 1) :
    pairProd a J ≠ 0 := (pairProd_ne_zero_iff a J).2 fun _ hi _ hj hij ↦ ha hi hj hij.ne

/-- Reindexing `pairProd` along `k.succAbove`. -/
theorem pairProd_image_succAbove {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin (n + 1) → R) (k : Fin (n + 1)) (S : Finset (Fin n)) :
    pairProd a (S.image k.succAbove) = pairProd (a ∘ k.succAbove) S := by
  rw [pairProd_def, pairProd_def]
  exact prod_lt_image_succAbove k S fun i j ↦ a i * a j - 1

/-- Rewriting `pairProd a J` via the sorted embedding `J.orderEmbOfFin hJ`. -/
theorem pairProd_orderEmbOfFin {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) :
    pairProd a J =
      ∏ r : Fin k, ∏ s ∈ Finset.Ioi r,
        (a (J.orderEmbOfFin hJ r) * a (J.orderEmbOfFin hJ s) - 1) := by
  rw [pairProd_def, prod_filter_lt_orderEmbOfFin J hJ fun i j ↦ a i * a j - 1]

/-- Generalized Vandermonde minor $\Delta_{\underline{m}}(J) = \det (a_{j_r}^{m_c})_{r, c}$
where $J = \{j_0 < \dots < j_{k-1}\}$. -/
def subsetVandermondePow {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) (m : Fin k → ℕ) : R :=
  (Matrix.of fun r c : Fin k ↦ a (J.orderEmbOfFin hJ r) ^ m c).det

/-- Definitional unfolding of `subsetVandermondePow`. -/
theorem subsetVandermondePow_def {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) (m : Fin k → ℕ) :
    subsetVandermondePow a J hJ m =
      (Matrix.of fun r c : Fin k ↦ a (J.orderEmbOfFin hJ r) ^ m c).det := by rfl

@[simp] theorem map_subsetVandermondePow {n k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) (m : Fin k → ℕ) :
    f (subsetVandermondePow a J hJ m) = subsetVandermondePow (fun i ↦ f (a i)) J hJ m := by
  rw [subsetVandermondePow_def, subsetVandermondePow_def, f.map_det]
  congr 1; ext r c; simp

/-- Expressing `subsetVandermondePow` as evaluation of `TauCeti.alternant`. -/
theorem subsetVandermondePow_eq_eval_alternant {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) (m : Fin k → ℕ) :
    subsetVandermondePow a J hJ m =
      MvPolynomial.eval (fun r ↦ a (J.orderEmbOfFin hJ r)) (TauCeti.alternant (Fin k) R m) := by
  rw [subsetVandermondePow_def, TauCeti.alternant_def, RingHom.map_det]
  congr 1; ext r c; simp

/-- A generalized Vandermonde minor vanishes when the exponent tuple `m` is not injective. -/
theorem subsetVandermondePow_eq_zero_of_not_injective {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) {m : Fin k → ℕ}
    (hm : ¬ Function.Injective m) :
    subsetVandermondePow a J hJ m = 0 := by
  simp only [Function.Injective, not_forall] at hm
  obtain ⟨c₁, c₂, hmc, hne⟩ := hm
  rw [subsetVandermondePow_def]
  exact Matrix.det_zero_of_column_eq hne fun r ↦ by simp [hmc]

/-- Permuting the exponent tuple `m` multiplies `subsetVandermondePow` by `Equiv.Perm.sign e`. -/
theorem subsetVandermondePow_comp_perm {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) (m : Fin k → ℕ)
    (e : Equiv.Perm (Fin k)) :
    subsetVandermondePow a J hJ (m ∘ e) =
      Equiv.Perm.sign e • subsetVandermondePow a J hJ m := by
  rw [subsetVandermondePow_def, subsetVandermondePow_def, Units.smul_def, zsmul_eq_mul,
    ← Matrix.det_permute']
  rfl

@[simp] theorem subsetVandermondePow_empty {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (hJ : (∅ : Finset (Fin n)).card = 0) (m : Fin 0 → ℕ) :
    subsetVandermondePow a ∅ hJ m = 1 := by simp [subsetVandermondePow_def]

/-- Single-element specialization of `subsetVandermondePow`. -/
theorem subsetVandermondePow_singleton {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (i : Fin n) (hJ : ({i} : Finset (Fin n)).card = 1) (m : Fin 1 → ℕ) :
    subsetVandermondePow a {i} hJ m = a i ^ m 0 := by
  rw [subsetVandermondePow_def, Matrix.det_unique]; simp [Finset.orderEmbOfFin_singleton]

/-- The standard Vandermonde determinant $\Delta(J)$ for $J \subseteq \mathrm{Fin}\, n$. -/
def subsetVandermonde {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (J : Finset (Fin n)) : R :=
  subsetVandermondePow a J rfl (fun c ↦ (c : ℕ))

/-- Definitional unfolding of `subsetVandermonde`. -/
theorem subsetVandermonde_def {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) :
    subsetVandermonde a J = subsetVandermondePow a J rfl (fun c ↦ (c : ℕ)) := by rfl

/-- Rewriting `subsetVandermonde a J` as `subsetVandermondePow` for any proof `hJ : J.card = k`. -/
theorem subsetVandermonde_eq_subsetVandermondePow {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) (hJ : J.card = k) :
    subsetVandermonde a J = subsetVandermondePow a J hJ (fun c ↦ (c : ℕ)) := by
  subst hJ; exact subsetVandermonde_def a J

@[simp] theorem subsetVandermonde_empty {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    subsetVandermonde a (∅ : Finset (Fin n)) = 1 := by
  rw [subsetVandermonde_eq_subsetVandermondePow a ∅ Finset.card_empty, subsetVandermondePow_empty]

@[simp] theorem subsetVandermonde_singleton {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (i : Fin n) : subsetVandermonde a ({i} : Finset (Fin n)) = 1 := by
  rw [subsetVandermonde_eq_subsetVandermondePow a {i} (Finset.card_singleton i),
    subsetVandermondePow_singleton]; simp

@[simp] theorem map_subsetVandermonde {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Fin n → R) (J : Finset (Fin n)) :
    f (subsetVandermonde a J) = subsetVandermonde (fun i ↦ f (a i)) J := by
  simp [subsetVandermonde_def]

/-- `subsetVandermonde a Finset.univ` equals `(Matrix.vandermonde a).det`. -/
theorem subsetVandermonde_univ {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    subsetVandermonde a Finset.univ = (Matrix.vandermonde a).det := by
  rw [subsetVandermonde_eq_subsetVandermondePow a Finset.univ (Finset.card_fin n),
    subsetVandermondePow_def]
  have he : (fun r : Fin n ↦ r) = Finset.univ.orderEmbOfFin (Finset.card_fin n) :=
    Finset.orderEmbOfFin_unique (Finset.card_fin n) (fun _ ↦ Finset.mem_univ _) fun _ _ h ↦ h
  congr 1; ext r c; rw [← he, Matrix.vandermonde_apply]; rfl

/-- Product formula for `subsetVandermonde` via `Matrix.det_vandermonde`. -/
theorem subsetVandermonde_eq_prod_vandermonde {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (J : Finset (Fin n)) :
    subsetVandermonde a J = ∏ i ∈ J, ∏ j ∈ J with i < j, (a j - a i) := by
  rw [subsetVandermonde_def, subsetVandermondePow_def]
  change (Matrix.vandermonde fun r ↦ a (J.orderEmbOfFin rfl r)).det = _
  rw [Matrix.det_vandermonde]
  exact prod_filter_lt_orderEmbOfFin J rfl fun i j ↦ a j - a i

/-- Reindexing `subsetVandermonde` along `k.succAbove`. -/
theorem subsetVandermonde_image_succAbove {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin (n + 1) → R) (k : Fin (n + 1)) (S : Finset (Fin n)) :
    subsetVandermonde a (S.image k.succAbove) = subsetVandermonde (a ∘ k.succAbove) S := by
  rw [subsetVandermonde_eq_prod_vandermonde, subsetVandermonde_eq_prod_vandermonde]
  exact prod_lt_image_succAbove k S fun i j ↦ a j - a i

/-- Nonvanishing characterization for `subsetVandermonde` over an integral domain. -/
theorem subsetVandermonde_ne_zero_iff {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (a : Fin n → R) (J : Finset (Fin n)) :
    subsetVandermonde a J ≠ 0 ↔ ∀ i ∈ J, ∀ j ∈ J, i < j → a i ≠ a j := by
  rw [subsetVandermonde_eq_prod_vandermonde]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_filter, and_imp, sub_ne_zero]
  exact ⟨fun h i hi j hj hij heq ↦ h i hi j hj hij heq.symm,
    fun h i hi j hj hij heq ↦ h i hi j hj hij heq.symm⟩

/-- `subsetVandermonde a J` is nonzero whenever `a` is injective on `J`. -/
theorem subsetVandermonde_ne_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {a : Fin n → R} {J : Finset (Fin n)} (ha : ∀ {i j}, i ∈ J → j ∈ J → i ≠ j → a i ≠ a j) :
    subsetVandermonde a J ≠ 0 :=
  (subsetVandermonde_ne_zero_iff a J).2 fun _ hi _ hj hij ↦ ha hi hj hij.ne

/-- The normalized minor $\gamma(J) = \Delta(J) / \prod_{i < j \in J} (a_i a_j - 1)$. -/
def subsetGamma {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (J : Finset (Fin n)) : K :=
  subsetVandermonde a J / pairProd a J

/-- Definitional unfolding of `subsetGamma`. -/
theorem subsetGamma_def {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (J : Finset (Fin n)) :
    subsetGamma a J = subsetVandermonde a J / pairProd a J := by rfl

@[simp] theorem subsetGamma_empty {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) :
    subsetGamma a (∅ : Finset (Fin n)) = 1 := by simp [subsetGamma_def]

@[simp] theorem subsetGamma_singleton {n : ℕ} {K : Type*} [Field K] (a : Fin n → K) (i : Fin n) :
    subsetGamma a ({i} : Finset (Fin n)) = 1 := by simp [subsetGamma_def]

/-- Reindexing `subsetGamma` along `k.succAbove`. -/
theorem subsetGamma_image_succAbove {n : ℕ} {K : Type*} [Field K]
    (a : Fin (n + 1) → K) (k : Fin (n + 1)) (S : Finset (Fin n)) :
    subsetGamma a (S.image k.succAbove) = subsetGamma (a ∘ k.succAbove) S := by
  rw [subsetGamma_def, subsetVandermonde_image_succAbove, pairProd_image_succAbove,
    subsetGamma_def]

/-- Clearing denominators in `pairProd a Finset.univ * (subsetGamma a J * subsetGamma a Jᶜ)`. -/
theorem pairProd_univ_mul_subsetGamma_mul_subsetGamma_compl {n : ℕ} {K : Type*} [Field K]
    (a : Fin n → K) (J : Finset (Fin n)) (ha : ∀ {i j}, i ≠ j → a i * a j ≠ 1) :
    pairProd a Finset.univ * (subsetGamma a J * subsetGamma a Jᶜ) =
      (∏ i ∈ J, ∏ j ∈ Jᶜ, (a i * a j - 1)) *
        (subsetVandermonde a J * subsetVandermonde a Jᶜ) := by
  have hJ : pairProd a J ≠ 0 := pairProd_ne_zero fun _ _ hij ↦ ha hij
  have hJc : pairProd a Jᶜ ≠ 0 := pairProd_ne_zero fun _ _ hij ↦ ha hij
  rw [subsetGamma_def, subsetGamma_def, pairProd_univ_eq_mul_compl a J]
  field_simp

end VandermondeMinors

/-! ### 3. Determinant matrix builders -/

section MatrixBuilders

/-- The $n \times n$ matrix $(a_i^{x_j})_{i, j}$. -/
def powMatrix {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (x : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ a i ^ x j

/-- Definitional unfolding of `powMatrix`. -/
theorem powMatrix_def {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (x : Fin n → ℕ) :
    powMatrix a x = Matrix.of fun i j ↦ a i ^ x j := by rfl

@[simp] theorem powMatrix_apply {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (x : Fin n → ℕ) (i j : Fin n) : powMatrix a x i j = a i ^ x j := by rfl

@[simp] theorem map_powMatrix {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin n → R) (x : Fin n → ℕ) :
    (powMatrix a x).map f = powMatrix (fun i ↦ f (a i)) x := by ext i j; simp

/-- The determinant of `powMatrix a x` equals `subsetVandermondePow a Finset.univ _ x`. -/
theorem det_powMatrix_eq_subsetVandermondePow {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (x : Fin n → ℕ) :
    (powMatrix a x).det = subsetVandermondePow a Finset.univ (Finset.card_fin n) x := by
  rw [powMatrix_def, subsetVandermondePow_def]
  have he : (fun r : Fin n ↦ r) = Finset.univ.orderEmbOfFin (Finset.card_fin n) :=
    Finset.orderEmbOfFin_unique (Finset.card_fin n) (fun _ ↦ Finset.mem_univ _) fun _ _ h ↦ h
  congr 1; ext r c; rw [← he]

/-- The shifted-column matrix appearing after summing over the first index $x_1$. -/
def stepSumMatrix {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (x : Fin (n - 1) → ℕ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i (j : Fin n) ↦
    if h0 : 0 < n - 1 then
      if j.1 = 0 then a i ^ x ⟨0, h0⟩ - 1
      else if j.1 = 1 then a i ^ (x ⟨0, h0⟩ + 1) - 1
      else a i ^ x ⟨j.1 - 1, by omega⟩ * (a i - 1)
    else 0

/-- Definitional unfolding of `stepSumMatrix`. -/
theorem stepSumMatrix_def {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (x : Fin (n - 1) → ℕ) :
    stepSumMatrix a x =
      Matrix.of fun i (j : Fin n) ↦
        if h0 : 0 < n - 1 then
          if j.1 = 0 then a i ^ x ⟨0, h0⟩ - 1
          else if j.1 = 1 then a i ^ (x ⟨0, h0⟩ + 1) - 1
          else a i ^ x ⟨j.1 - 1, by omega⟩ * (a i - 1)
        else 0 := by rfl

/-- Entrywise evaluation of `stepSumMatrix`. -/
theorem stepSumMatrix_apply {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (x : Fin (n - 1) → ℕ) (i j : Fin n) :
    stepSumMatrix a x i j =
      if h0 : 0 < n - 1 then
        if j.1 = 0 then a i ^ x ⟨0, h0⟩ - 1
        else if j.1 = 1 then a i ^ (x ⟨0, h0⟩ + 1) - 1
        else a i ^ x ⟨j.1 - 1, by omega⟩ * (a i - 1)
      else 0 := by rfl

@[simp] theorem stepSumMatrix_apply_zero {n : ℕ} {R : Type*} [CommRing R]
    (h0 : 0 < n - 1) (a : Fin n → R) (x : Fin (n - 1) → ℕ) (i : Fin n) {j : Fin n}
    (hj : j.1 = 0) :
    stepSumMatrix a x i j = a i ^ x ⟨0, h0⟩ - 1 := by simp [stepSumMatrix_apply, h0, hj]

@[simp] theorem stepSumMatrix_apply_one {n : ℕ} {R : Type*} [CommRing R]
    (h0 : 0 < n - 1) (a : Fin n → R) (x : Fin (n - 1) → ℕ) (i : Fin n) {j : Fin n}
    (hj : j.1 = 1) :
    stepSumMatrix a x i j = a i ^ (x ⟨0, h0⟩ + 1) - 1 := by simp [stepSumMatrix_apply, h0, hj]

@[simp] theorem stepSumMatrix_apply_ge_two {n : ℕ} {R : Type*} [CommRing R]
    (h0 : 0 < n - 1) (a : Fin n → R) (x : Fin (n - 1) → ℕ) (i : Fin n) {j : Fin n}
    (hj : 2 ≤ j.1) :
    stepSumMatrix a x i j = a i ^ x ⟨j.1 - 1, by omega⟩ * (a i - 1) := by
  have hne0 : j.1 ≠ 0 := by omega
  have hne1 : j.1 ≠ 1 := by omega
  simp [stepSumMatrix_apply, h0, hne0, hne1]

@[simp] theorem stepSumMatrix_apply_not_lt {n : ℕ} {R : Type*} [CommRing R]
    (h0 : ¬ 0 < n - 1) (a : Fin n → R) (x : Fin (n - 1) → ℕ) (i j : Fin n) :
    stepSumMatrix a x i j = 0 := by simp [stepSumMatrix_apply, h0]

@[simp] theorem map_stepSumMatrix {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin n → R) (x : Fin (n - 1) → ℕ) :
    (stepSumMatrix a x).map f = stepSumMatrix (fun i ↦ f (a i)) x := by
  ext i j; rw [Matrix.map_apply, stepSumMatrix_apply, stepSumMatrix_apply]; split_ifs <;> simp

/-- Vandermonde matrix with its last column replaced by `v`. -/
def vandermondeLastCol {n : ℕ} {R : Type*} [CommRing R] (a v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i (j : Fin n) ↦ if (j : ℕ) + 1 < n then a i ^ (j : ℕ) else v i

/-- Definitional unfolding of `vandermondeLastCol`. -/
theorem vandermondeLastCol_def {n : ℕ} {R : Type*} [CommRing R] (a v : Fin n → R) :
    vandermondeLastCol a v =
      Matrix.of fun i (j : Fin n) ↦ if (j : ℕ) + 1 < n then a i ^ (j : ℕ) else v i := by rfl

/-- Entrywise evaluation of `vandermondeLastCol`. -/
theorem vandermondeLastCol_apply {n : ℕ} {R : Type*} [CommRing R]
    (a v : Fin n → R) (i j : Fin n) :
    vandermondeLastCol a v i j = if (j : ℕ) + 1 < n then a i ^ (j : ℕ) else v i := by rfl

@[simp] theorem vandermondeLastCol_apply_lt {n : ℕ} {R : Type*} [CommRing R]
    (a v : Fin n → R) (i : Fin n) {j : Fin n} (hj : (j : ℕ) + 1 < n) :
    vandermondeLastCol a v i j = a i ^ (j : ℕ) := by simp [vandermondeLastCol_apply, hj]

@[simp] theorem vandermondeLastCol_apply_last {n : ℕ} {R : Type*} [CommRing R]
    (a v : Fin n → R) (i : Fin n) {j : Fin n} (hj : (j : ℕ) + 1 = n) :
    vandermondeLastCol a v i j = v i := by simp [vandermondeLastCol_apply, hj]

@[simp] theorem map_vandermondeLastCol {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a v : Fin n → R) :
    (vandermondeLastCol a v).map f =
      vandermondeLastCol (fun i ↦ f (a i)) (fun i ↦ f (v i)) := by
  ext i j; rw [Matrix.map_apply, vandermondeLastCol_apply, vandermondeLastCol_apply]
  split_ifs <;> simp

private theorem vandermondeLastCol_eq_updateCol {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (a w : Fin n → R) :
    vandermondeLastCol a w = (vandermondeLastCol a 0).updateCol ⟨n - 1, by omega⟩ w := by
  ext i j
  by_cases hj : j = ⟨n - 1, by omega⟩
  · subst hj; have hlast : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by simp; omega
    simp [hlast]
  · have hjlt : (j : ℕ) + 1 < n := by
      have hjn := j.2; have hne : j.1 ≠ n - 1 := fun h ↦ hj (Fin.ext h); omega
    simp [Matrix.updateCol_ne hj, hjlt]

/-- If the last column of `vandermondeLastCol a v` is `c * a i ^ r` with `r + 1 < n`, its
determinant vanishes. -/
theorem det_vandermondeLastCol_eq_zero_of_col_mul {n : ℕ} {R : Type*} [CommRing R]
    (a v : Fin n → R) (c : R) {r : ℕ} (hr : r + 1 < n) (hv : ∀ i, v i = c * a i ^ r) :
    (vandermondeLastCol a v).det = 0 := by
  let j₀ : Fin n := ⟨r, by omega⟩
  let jlast : Fin n := ⟨n - 1, by omega⟩
  have hne : j₀ ≠ jlast := fun h ↦ by
    have hv' := congrArg Fin.val h; simp only [j₀, jlast] at hv'; omega
  let M := vandermondeLastCol a v
  have hM : M = M.updateCol jlast (c • fun i ↦ M i j₀) := by
    ext i j
    by_cases hj : j = jlast
    · subst hj
      have hjlast : (jlast : ℕ) + 1 = n := by simp [jlast]; omega
      have hj0 : (j₀ : ℕ) + 1 < n := by simpa [j₀] using hr
      simp [M, hjlast, hj0, hv, j₀]
    · simp [M, Matrix.updateCol_ne hj]
  change M.det = 0
  rw [hM, Matrix.det_updateCol_smul, Matrix.det_updateCol_eq_zero hne, mul_zero]

/-- Additivity of `det (vandermondeLastCol a v)` in the last column `v` when `0 < n`. -/
theorem det_vandermondeLastCol_add {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (a u v : Fin n → R) :
    (vandermondeLastCol a (u + v)).det =
      (vandermondeLastCol a u).det + (vandermondeLastCol a v).det := by
  rw [vandermondeLastCol_eq_updateCol hn a (u + v), vandermondeLastCol_eq_updateCol hn a u,
    vandermondeLastCol_eq_updateCol hn a v, Matrix.det_updateCol_add]

/-- Subtraction of `det (vandermondeLastCol a v)` in the last column `v` when `0 < n`. -/
theorem det_vandermondeLastCol_sub {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (a u v : Fin n → R) :
    (vandermondeLastCol a (u - v)).det =
      (vandermondeLastCol a u).det - (vandermondeLastCol a v).det := by
  have hadd := det_vandermondeLastCol_add hn a (u - v) v
  rw [sub_add_cancel] at hadd; exact eq_sub_of_add_eq hadd.symm

/-- Scalar homogeneity of `det (vandermondeLastCol a v)` in the last column `v` when `0 < n`. -/
theorem det_vandermondeLastCol_smul {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (a : Fin n → R) (c : R) (v : Fin n → R) :
    (vandermondeLastCol a (c • v)).det = c * (vandermondeLastCol a v).det := by
  rw [vandermondeLastCol_eq_updateCol hn a (c • v), vandermondeLastCol_eq_updateCol hn a v,
    Matrix.det_updateCol_smul]

/-- Linearity over finite sums in the last column of `vandermondeLastCol` when `0 < n`. -/
theorem det_vandermondeLastCol_sum {n : ℕ} {ι R : Type*} [CommRing R] (hn : 0 < n)
    (s : Finset ι) (a : Fin n → R) (f : ι → Fin n → R) :
    (vandermondeLastCol a (∑ x ∈ s, f x)).det = ∑ x ∈ s, (vandermondeLastCol a (f x)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    let jlast : Fin n := ⟨n - 1, by omega⟩
    have hlast : (jlast : ℕ) + 1 = n := by simp [jlast]; omega
    exact Matrix.det_eq_zero_of_column_eq_zero jlast fun i ↦ by simp [hlast]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, det_vandermondeLastCol_add hn, ih]

/-- When `v i = a i ^ (n - 1)`, `det (vandermondeLastCol a v)` equals `subsetVandermonde a univ`. -/
theorem det_vandermondeLastCol_pow_last {n : ℕ} {R : Type*} [CommRing R]
    (a v : Fin n → R) (hv : ∀ i, v i = a i ^ (n - 1)) :
    (vandermondeLastCol a v).det = subsetVandermonde a Finset.univ := by
  rw [subsetVandermonde_univ]; congr 1; ext i j
  rw [vandermondeLastCol_apply, Matrix.vandermonde_apply]
  split_ifs with hj
  · rfl
  · have hjeq : (j : ℕ) = n - 1 := by omega
    rw [hjeq, hv i]

/-- Vandermonde matrix with its first column replaced by `v`. -/
def vandermondeFirstCol {n : ℕ} {R : Type*} [CommRing R] (v a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i (j : Fin n) ↦ if (j : ℕ) = 0 then v i else a i ^ (j : ℕ)

/-- Definitional unfolding of `vandermondeFirstCol`. -/
theorem vandermondeFirstCol_def {n : ℕ} {R : Type*} [CommRing R] (v a : Fin n → R) :
    vandermondeFirstCol v a =
      Matrix.of fun i (j : Fin n) ↦ if (j : ℕ) = 0 then v i else a i ^ (j : ℕ) := by rfl

/-- Entrywise evaluation of `vandermondeFirstCol`. -/
theorem vandermondeFirstCol_apply {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (i j : Fin n) :
    vandermondeFirstCol v a i j = if (j : ℕ) = 0 then v i else a i ^ (j : ℕ) := by rfl

@[simp] theorem vandermondeFirstCol_apply_zero {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (i : Fin n) {j : Fin n} (hj : (j : ℕ) = 0) :
    vandermondeFirstCol v a i j = v i := by simp [vandermondeFirstCol_apply, hj]

@[simp] theorem vandermondeFirstCol_apply_pos {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (i : Fin n) {j : Fin n} (hj : 0 < (j : ℕ)) :
    vandermondeFirstCol v a i j = a i ^ (j : ℕ) := by
  simp [vandermondeFirstCol_apply, Nat.pos_iff_ne_zero.1 hj]

@[simp] theorem map_vandermondeFirstCol {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v a : Fin n → R) :
    (vandermondeFirstCol v a).map f =
      vandermondeFirstCol (fun i ↦ f (v i)) (fun i ↦ f (a i)) := by
  ext i j; rw [Matrix.map_apply, vandermondeFirstCol_apply, vandermondeFirstCol_apply]
  split_ifs <;> simp

/-- When `v i = 1`, `det (vandermondeFirstCol v a)` equals `subsetVandermonde a univ`. -/
theorem det_vandermondeFirstCol_pow_zero {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (hv : ∀ i, v i = 1) :
    (vandermondeFirstCol v a).det = subsetVandermonde a Finset.univ := by
  rw [subsetVandermonde_univ]; congr 1; ext i j
  rw [vandermondeFirstCol_apply, Matrix.vandermonde_apply]
  split_ifs with hj
  · rw [hj, pow_zero, hv i]
  · rfl

/-- Matrix with first column `v` and remaining columns `a i ^ m (j - 1)`. -/
def colPowFirstCol {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (m : Fin (n - 1) → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i (j : Fin n) ↦
    if hj : (j : ℕ) = 0 then v i else a i ^ m ⟨(j : ℕ) - 1, by omega⟩

/-- Definitional unfolding of `colPowFirstCol`. -/
theorem colPowFirstCol_def {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (m : Fin (n - 1) → ℕ) :
    colPowFirstCol v a m =
      Matrix.of fun i (j : Fin n) ↦
        if hj : (j : ℕ) = 0 then v i else a i ^ m ⟨(j : ℕ) - 1, by omega⟩ := by rfl

/-- Entrywise evaluation of `colPowFirstCol`. -/
theorem colPowFirstCol_apply {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (m : Fin (n - 1) → ℕ) (i j : Fin n) :
    colPowFirstCol v a m i j =
      if hj : (j : ℕ) = 0 then v i else a i ^ m ⟨(j : ℕ) - 1, by omega⟩ := by rfl

@[simp] theorem colPowFirstCol_apply_zero {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (m : Fin (n - 1) → ℕ) (i : Fin n) {j : Fin n} (hj : (j : ℕ) = 0) :
    colPowFirstCol v a m i j = v i := by simp [colPowFirstCol_apply, hj]

@[simp] theorem colPowFirstCol_apply_pos {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) (m : Fin (n - 1) → ℕ) (i : Fin n) {j : Fin n} (hj : 0 < (j : ℕ)) :
    colPowFirstCol v a m i j = a i ^ m ⟨(j : ℕ) - 1, by omega⟩ := by
  simp [colPowFirstCol_apply, Nat.pos_iff_ne_zero.1 hj]

@[simp] theorem map_colPowFirstCol {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (v a : Fin n → R) (m : Fin (n - 1) → ℕ) :
    (colPowFirstCol v a m).map f = colPowFirstCol (fun i ↦ f (v i)) (fun i ↦ f (a i)) m := by
  ext i j; rw [Matrix.map_apply, colPowFirstCol_apply, colPowFirstCol_apply]; split_ifs <;> simp

/-- `vandermondeFirstCol` is the special case of `colPowFirstCol` with exponents `1, ..., n - 1`. -/
theorem vandermondeFirstCol_eq_colPowFirstCol {n : ℕ} {R : Type*} [CommRing R]
    (v a : Fin n → R) :
    vandermondeFirstCol v a = colPowFirstCol v a (fun j ↦ (j : ℕ) + 1) := by
  ext i j; rw [vandermondeFirstCol_apply, colPowFirstCol_apply]
  split_ifs with hj
  · rfl
  · congr 1; dsimp only; omega

private theorem colPowFirstCol_eq_updateCol {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (w a : Fin n → R) (m : Fin (n - 1) → ℕ) :
    colPowFirstCol w a m = (colPowFirstCol 0 a m).updateCol ⟨0, hn⟩ w := by
  ext i j
  by_cases hj : j = ⟨0, hn⟩
  · subst hj; simp
  · have hpos : 0 < (j : ℕ) := by have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h); omega
    simp [Matrix.updateCol_ne hj, hpos]

/-- Additivity of `det (colPowFirstCol v a m)` in the first column `v` when `0 < n`. -/
theorem det_colPowFirstCol_add {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (u v a : Fin n → R) (m : Fin (n - 1) → ℕ) :
    (colPowFirstCol (u + v) a m).det =
      (colPowFirstCol u a m).det + (colPowFirstCol v a m).det := by
  rw [colPowFirstCol_eq_updateCol hn (u + v) a m, colPowFirstCol_eq_updateCol hn u a m,
    colPowFirstCol_eq_updateCol hn v a m, Matrix.det_updateCol_add]

/-- Subtraction of `det (colPowFirstCol v a m)` in the first column `v` when `0 < n`. -/
theorem det_colPowFirstCol_sub {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (u v a : Fin n → R) (m : Fin (n - 1) → ℕ) :
    (colPowFirstCol (u - v) a m).det =
      (colPowFirstCol u a m).det - (colPowFirstCol v a m).det := by
  have hadd := det_colPowFirstCol_add hn (u - v) v a m
  rw [sub_add_cancel] at hadd; exact eq_sub_of_add_eq hadd.symm

/-- Scalar homogeneity of `det (colPowFirstCol v a m)` in the first column `v` when `0 < n`. -/
theorem det_colPowFirstCol_smul {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (c : R) (v a : Fin n → R) (m : Fin (n - 1) → ℕ) :
    (colPowFirstCol (c • v) a m).det = c * (colPowFirstCol v a m).det := by
  rw [colPowFirstCol_eq_updateCol hn (c • v) a m, colPowFirstCol_eq_updateCol hn v a m,
    Matrix.det_updateCol_smul]

/-- Linearity over finite sums in the first column of `colPowFirstCol` when `0 < n`. -/
theorem det_colPowFirstCol_sum {n : ℕ} {ι R : Type*} [CommRing R] (hn : 0 < n)
    (s : Finset ι) (f : ι → Fin n → R) (a : Fin n → R) (m : Fin (n - 1) → ℕ) :
    (colPowFirstCol (∑ x ∈ s, f x) a m).det = ∑ x ∈ s, (colPowFirstCol (f x) a m).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩ fun i ↦ by simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, det_colPowFirstCol_add hn, ih]

/-- Additivity of `det (vandermondeFirstCol v a)` in the first column `v` when `0 < n`. -/
theorem det_vandermondeFirstCol_add {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (u v a : Fin n → R) :
    (vandermondeFirstCol (u + v) a).det =
      (vandermondeFirstCol u a).det + (vandermondeFirstCol v a).det := by
  simp only [vandermondeFirstCol_eq_colPowFirstCol]; exact det_colPowFirstCol_add hn u v a _

/-- Subtraction of `det (vandermondeFirstCol v a)` in the first column `v` when `0 < n`. -/
theorem det_vandermondeFirstCol_sub {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (u v a : Fin n → R) :
    (vandermondeFirstCol (u - v) a).det =
      (vandermondeFirstCol u a).det - (vandermondeFirstCol v a).det := by
  simp only [vandermondeFirstCol_eq_colPowFirstCol]; exact det_colPowFirstCol_sub hn u v a _

/-- Scalar homogeneity of `det (vandermondeFirstCol v a)` in the first column `v` when `0 < n`. -/
theorem det_vandermondeFirstCol_smul {n : ℕ} {R : Type*} [CommRing R] (hn : 0 < n)
    (c : R) (v a : Fin n → R) :
    (vandermondeFirstCol (c • v) a).det = c * (vandermondeFirstCol v a).det := by
  simp only [vandermondeFirstCol_eq_colPowFirstCol]; exact det_colPowFirstCol_smul hn c v a _

/-- Linearity over finite sums in the first column of `vandermondeFirstCol` when `0 < n`. -/
theorem det_vandermondeFirstCol_sum {n : ℕ} {ι R : Type*} [CommRing R] (hn : 0 < n)
    (s : Finset ι) (f : ι → Fin n → R) (a : Fin n → R) :
    (vandermondeFirstCol (∑ x ∈ s, f x) a).det =
      ∑ x ∈ s, (vandermondeFirstCol (f x) a).det := by
  simp only [vandermondeFirstCol_eq_colPowFirstCol]; exact det_colPowFirstCol_sum hn s f a _

end MatrixBuilders

/-! ### 4. Elementary symmetric polynomials on `Fin n` and `univ.erase i` -/

section ElementarySymmetric

private theorem sum_powersetCard_succ_insert {α R : Type*} [DecidableEq α] [CommRing R]
    (a : α → R) {x : α} {S : Finset α} (hx : x ∉ S) (k : ℕ) :
    (∑ s ∈ Finset.powersetCard (k + 1) (insert x S), ∏ y ∈ s, a y) =
      a x * (∑ s ∈ Finset.powersetCard k S, ∏ y ∈ s, a y) +
        (∑ s ∈ Finset.powersetCard (k + 1) S, ∏ y ∈ s, a y) := by
  rw [Finset.powersetCard_succ_insert hx]
  have hdisj :
      Disjoint (Finset.powersetCard (k + 1) S) ((Finset.powersetCard k S).image (insert x)) := by
    rw [Finset.disjoint_left]; intro s hs1 hs2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hs2
    exact hx ((Finset.mem_powersetCard.1 hs1).1 (Finset.mem_insert_self x t))
  rw [Finset.sum_union hdisj, add_comm]
  congr 1
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    exact Finset.prod_insert fun h ↦ hx ((Finset.mem_powersetCard.1 hs).1 h)
  · intro s₁ hs₁ s₂ hs₂ h
    have hx1 : x ∉ s₁ := fun h1 ↦ hx ((Finset.mem_powersetCard.1 hs₁).1 h1)
    have hx2 : x ∉ s₂ := fun h2 ↦ hx ((Finset.mem_powersetCard.1 hs₂).1 h2)
    rw [← Finset.erase_insert hx1, h, Finset.erase_insert hx2]

/-- The degree-`k` elementary symmetric sum over all variables `Fin n`. -/
def esymmTotal {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (k : ℕ) : R :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ j ∈ s, a j

/-- Definitional unfolding of `esymmTotal`. -/
theorem esymmTotal_def {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (k : ℕ) :
    esymmTotal a k =
      ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ j ∈ s, a j := by rfl

@[simp] theorem esymmTotal_zero {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    esymmTotal a 0 = 1 := by simp [esymmTotal_def]

@[simp] theorem map_esymmTotal {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin n → R) (k : ℕ) :
    f (esymmTotal a k) = esymmTotal (fun i ↦ f (a i)) k := by simp [esymmTotal_def]

/-- `esymmTotal` vanishes above the number of variables. -/
theorem esymmTotal_eq_zero_of_lt {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) {k : ℕ} (hk : n < k) : esymmTotal a k = 0 := by
  rw [esymmTotal_def, Finset.powersetCard_eq_empty.2 (by simpa using hk), Finset.sum_empty]

/-- Evaluation of Mathlib's `MvPolynomial.esymm` coincides with `esymmTotal`. -/
theorem esymmTotal_eq_eval_esymm {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (k : ℕ) :
    esymmTotal a k = MvPolynomial.eval a (MvPolynomial.esymm (Fin n) R k) := by
  rw [esymmTotal_def, MvPolynomial.esymm, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp

/-- The degree-`k` elementary symmetric sum omitting variable `i`. -/
def esymmExcept {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (i : Fin n) (k : ℕ) : R :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ.erase i), ∏ j ∈ s, a j

/-- Definitional unfolding of `esymmExcept`. -/
theorem esymmExcept_def {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (i : Fin n) (k : ℕ) :
    esymmExcept a i k =
      ∑ s ∈ Finset.powersetCard k (Finset.univ.erase i), ∏ j ∈ s, a j := by rfl

@[simp] theorem esymmExcept_zero {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (i : Fin n) :
    esymmExcept a i 0 = 1 := by simp [esymmExcept_def]

@[simp] theorem map_esymmExcept {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin n → R) (i : Fin n) (k : ℕ) :
    f (esymmExcept a i k) = esymmExcept (fun j ↦ f (a j)) i k := by simp [esymmExcept_def]

/-- `esymmExcept` vanishes above `n - 1`. -/
theorem esymmExcept_eq_zero_of_lt {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (i : Fin n) {k : ℕ} (hk : n - 1 < k) : esymmExcept a i k = 0 := by
  have hcard : (Finset.univ.erase i).card < k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; exact hk
  rw [esymmExcept_def, Finset.powersetCard_eq_empty.2 hcard, Finset.sum_empty]

/-- Pascal-type decomposition of `esymmTotal a (k + 1)` with respect to variable `i`. -/
theorem esymmTotal_succ_eq_mul_add {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (i : Fin n) (k : ℕ) :
    esymmTotal a (k + 1) = a i * esymmExcept a i k + esymmExcept a i (k + 1) := by
  have huniv : Finset.univ = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  rw [esymmTotal_def, huniv, sum_powersetCard_succ_insert a (Finset.notMem_erase i Finset.univ)]
  rfl

/-- Top-degree specialization of `esymmExcept` at `k = n - 1`. -/
theorem esymmExcept_pred_card {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) (i : Fin n) :
    esymmExcept a i (n - 1) = ∏ j ∈ Finset.univ.erase i, a j := by
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [esymmExcept_def, ← hcard, Finset.powersetCard_self, Finset.sum_singleton]

/-- Reindexing `esymmTotal` along `j.succAbove` gives `esymmExcept`. -/
theorem esymmTotal_succAbove_eq_esymmExcept {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin (n + 1) → R) (j : Fin (n + 1)) (k : ℕ) :
    esymmTotal (a ∘ j.succAbove) k = esymmExcept a j k := by
  have him : (Finset.univ : Finset (Fin n)).map j.succAboveEmb = Finset.univ.erase j := by
    ext x; simp [Fin.exists_succAbove_eq_iff]
  rw [esymmTotal_def, esymmExcept_def, ← him, Finset.powersetCard_map, Finset.sum_map]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [Finset.prod_map]

/-- Pascal-type decomposition of `esymmExcept a (j.succAbove i) (k + 1)` with respect to `j`. -/
theorem esymmExcept_succAbove_succ {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin (n + 1) → R) (j : Fin (n + 1)) (i : Fin n) (k : ℕ) :
    esymmExcept a (j.succAbove i) (k + 1) =
      a j * esymmExcept (a ∘ j.succAbove) i k + esymmExcept (a ∘ j.succAbove) i (k + 1) := by
  have heq :
      Finset.univ.erase (j.succAbove i) =
        insert j ((Finset.univ.erase i).map j.succAboveEmb) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_map,
      Fin.succAboveEmb_apply]
    constructor
    · intro hx; rcases eq_or_ne x j with rfl | hxj
      · exact Or.inl rfl
      · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hxj
        exact Or.inr ⟨y, fun h ↦ hx (h ▸ rfl), rfl⟩
    · rintro (hxj | ⟨y, hy, rfl⟩)
      · exact hxj ▸ (Fin.succAbove_ne j i).symm
      · exact fun h ↦ hy (Fin.succAbove_right_injective h)
  have hjmem : j ∉ (Finset.univ.erase i).map j.succAboveEmb := by
    simp only [Finset.mem_map, Fin.succAboveEmb_apply]
    rintro ⟨y, _, hy⟩; exact Fin.succAbove_ne j y hy
  have hmap : ∀ d,
      ∑ s ∈ Finset.powersetCard d ((Finset.univ.erase i).map j.succAboveEmb), ∏ y ∈ s, a y =
        esymmExcept (a ∘ j.succAbove) i d := fun d ↦ by
    rw [Finset.powersetCard_map, Finset.sum_map, esymmExcept_def]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Finset.prod_map]
  rw [esymmExcept_def, heq, sum_powersetCard_succ_insert a hjmem, hmap k, hmap (k + 1)]

/-- Pascal-type decomposition of `esymmExcept a (j.succAbove i) d` for `1 ≤ d`. -/
theorem esymmExcept_succAbove {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin (n + 1) → R) (j : Fin (n + 1)) (i : Fin n) {d : ℕ} (hd : 1 ≤ d) :
    esymmExcept a (j.succAbove i) d =
      a j * esymmExcept (a ∘ j.succAbove) i (d - 1) + esymmExcept (a ∘ j.succAbove) i d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact esymmExcept_succAbove_succ a j i k

end ElementarySymmetric

/-! ### 5. Combinatorial sequences and ordered-partition polynomials -/

section CombinatorialSequences

/-- Nondecreasing sequences `u : Fin k → ℕ` bounded by `m`. -/
def boxSeqs (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (m + 1)).filter Monotone

/-- Definitional unfolding of `boxSeqs`. -/
theorem boxSeqs_def (k m : ℕ) :
    boxSeqs k m =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (m + 1)).filter Monotone := by rfl

@[simp] theorem mem_boxSeqs {k m : ℕ} {u : Fin k → ℕ} :
    u ∈ boxSeqs k m ↔ Monotone u ∧ ∀ i : Fin k, u i ≤ m := by
  simp only [boxSeqs_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_comm]

/-- Shifted sequence $\tilde{u}_i = u_i + i$. -/
def tildeSeq {k : ℕ} (u : Fin k → ℕ) : Fin k → ℕ := fun i ↦ u i + i.1

/-- Definitional unfolding of `tildeSeq`. -/
theorem tildeSeq_def {k : ℕ} (u : Fin k → ℕ) : tildeSeq u = fun i ↦ u i + i.1 := by rfl

@[simp] theorem tildeSeq_apply {k : ℕ} (u : Fin k → ℕ) (i : Fin k) :
    tildeSeq u i = u i + i.1 := by rfl

/-- Shifting a monotone sequence by its index gives a strictly monotone sequence. -/
theorem strictMono_tildeSeq {k : ℕ} {u : Fin k → ℕ} (hu : Monotone u) :
    StrictMono (tildeSeq u) := by
  intro i j hij; simp only [tildeSeq_apply]
  have hle : u i ≤ u j := hu hij.le; have hlt : i.1 < j.1 := hij; omega

/-- Sum of `tildeSeq u` over `Fin k`. -/
theorem two_mul_sum_tildeSeq {k : ℕ} (u : Fin k → ℕ) :
    2 * ∑ i : Fin k, tildeSeq u i = 2 * (∑ i : Fin k, u i) + k * (k - 1) := by
  simp only [tildeSeq_apply, Finset.sum_add_distrib]
  have hidx : 2 * ∑ i : Fin k, i.1 = k * (k - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
      cases k with
      | zero => simp
      | succ m =>
        have ih' : 2 * ∑ i : Fin (m + 1), i.1 = (m + 1) * m := by simpa using ih
        have hsub : m + 1 + 1 - 1 = m + 1 := by omega
        have hmul : (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 1) * m + 2 * (m + 1) := by
          rw [hsub]; ring
        omega
  omega

/-- Conjugate tableau sequence $\phi(u)_j = \#\{r \in \mathrm{Fin}\, k : m - 1 - j < u_r\}$. -/
def phiSeq (k m : ℕ) (u : Fin k → ℕ) : Fin m → ℕ :=
  fun j ↦ (Finset.univ.filter fun r : Fin k ↦ m - 1 - j.1 < u r).card

/-- Definitional unfolding of `phiSeq`. -/
theorem phiSeq_def (k m : ℕ) (u : Fin k → ℕ) :
    phiSeq k m u = fun j ↦ (Finset.univ.filter fun r : Fin k ↦ m - 1 - j.1 < u r).card := by rfl

/-- Entrywise evaluation of `phiSeq`. -/
theorem phiSeq_apply (k m : ℕ) (u : Fin k → ℕ) (j : Fin m) :
    phiSeq k m u j = (Finset.univ.filter fun r : Fin k ↦ m - 1 - j.1 < u r).card := by rfl

/-- `phiSeq k m u` always lies in `boxSeqs m k`. -/
theorem mem_boxSeqs_phiSeq (k m : ℕ) (u : Fin k → ℕ) : phiSeq k m u ∈ boxSeqs m k := by
  rw [mem_boxSeqs]
  refine ⟨fun j₁ j₂ hj ↦ ?_, fun j ↦ (Finset.card_filter_le _ _).trans (by simp)⟩
  refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact lt_of_le_of_lt (Nat.sub_le_sub_left hj _) hr

private theorem card_filter_lt_fin {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun r : Fin k ↦ i < r).card = k - 1 - i.1 := by
  have him :
      (Finset.univ.filter fun r : Fin k ↦ i < r).image Fin.val = Finset.Ico (i.1 + 1) k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨r, hir, hr⟩ ↦ hr ▸ ⟨hir, r.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]; omega

private theorem card_filter_le_fin {k : ℕ} (i : Fin k) :
    (Finset.univ.filter fun r : Fin k ↦ i ≤ r).card = k - i.1 := by
  have him :
      (Finset.univ.filter fun r : Fin k ↦ i ≤ r).image Fin.val = Finset.Ico i.1 k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨r, hir, hr⟩ ↦ hr ▸ ⟨hir, r.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]

private theorem lt_phiSeq_iff {k m : ℕ} {u : Fin k → ℕ} (hu : Monotone u)
    (i : Fin k) (j : Fin m) :
    k - 1 - i.1 < phiSeq k m u j ↔ m - 1 - j.1 < u i := by
  rw [phiSeq_apply]; have hik : i.1 < k := i.2
  constructor
  · intro hcard; by_contra hle; rw [not_lt] at hle
    have hsub : (Finset.univ.filter fun r : Fin k ↦ m - 1 - j.1 < u r) ⊆
        Finset.univ.filter fun r : Fin k ↦ i < r := fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      by_contra hri; have hur : u r ≤ u i := hu (not_lt.1 hri); omega
    have hle_card := Finset.card_le_card hsub
    rw [card_filter_lt_fin] at hle_card; omega
  · intro hlt
    have hsub : (Finset.univ.filter fun r : Fin k ↦ i ≤ r) ⊆
        Finset.univ.filter fun r : Fin k ↦ m - 1 - j.1 < u r := fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact lt_of_lt_of_le hlt (hu hr)
    have hle_card := Finset.card_le_card hsub
    rw [card_filter_le_fin] at hle_card; omega

/-- `phiSeq` is an involution on `boxSeqs k m`. -/
theorem phiSeq_phiSeq {k m : ℕ} {u : Fin k → ℕ} (hu : u ∈ boxSeqs k m) :
    phiSeq m k (phiSeq k m u) = u := by
  rw [mem_boxSeqs] at hu; ext i; rw [phiSeq_apply]
  have hfilt :
      (Finset.univ.filter fun j : Fin m ↦ k - 1 - i.1 < phiSeq k m u j) =
        Finset.univ.filter fun j : Fin m ↦ m - 1 - j.1 < u i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_phiSeq_iff hu.1 i j
  have him :
      (Finset.univ.filter fun j : Fin m ↦ m - 1 - j.1 < u i).image Fin.val =
        Finset.Ico (m - u i) m := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    have hui : u i ≤ m := hu.2 i
    constructor
    · rintro ⟨j, hj, rfl⟩; have hjm := j.2; exact ⟨by omega, hjm⟩
    · rintro ⟨h1, h2⟩; refine ⟨⟨x, h2⟩, ?_, rfl⟩; dsimp only; omega
  rw [hfilt, ← Finset.card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]
  have hui : u i ≤ m := hu.2 i; omega

/-- `phiSeq k m` preserves the sum of sequence entries for `u ∈ boxSeqs k m`. -/
theorem sum_phiSeq {k m : ℕ} {u : Fin k → ℕ} (hu : u ∈ boxSeqs k m) :
    ∑ j : Fin m, phiSeq k m u j = ∑ i : Fin k, u i := by
  have hmon : Monotone u := (mem_boxSeqs.1 hu).1
  have hsum : ∀ i : Fin k,
      (Finset.univ.filter fun j : Fin m ↦ m - 1 - j.1 < u i).card = u i := fun i ↦ by
    have hphi := congrFun (phiSeq_phiSeq hu) i; rw [phiSeq_apply] at hphi
    simpa only [lt_phiSeq_iff hmon i] using hphi
  calc
    ∑ j : Fin m, phiSeq k m u j
        = ∑ j : Fin m, ∑ i : Fin k, if m - 1 - j.1 < u i then 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [phiSeq_apply, Finset.card_filter]
    _ = ∑ i : Fin k, ∑ j : Fin m, if m - 1 - j.1 < u i then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin k, u i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.card_filter, hsum i]

/-- Shifted conjugate tableau sequence $\psi(u) = \widetilde{\phi(u)}$. -/
def psiSeq (k m : ℕ) (u : Fin k → ℕ) : Fin m → ℕ := tildeSeq (phiSeq k m u)

/-- Definitional unfolding of `psiSeq`. -/
theorem psiSeq_def (k m : ℕ) (u : Fin k → ℕ) :
    psiSeq k m u = tildeSeq (phiSeq k m u) := by rfl

@[simp] theorem psiSeq_apply (k m : ℕ) (u : Fin k → ℕ) (j : Fin m) :
    psiSeq k m u j = phiSeq k m u j + j.1 := by rfl

/-- `psiSeq k m u` is always strictly monotone. -/
theorem strictMono_psiSeq (k m : ℕ) (u : Fin k → ℕ) : StrictMono (psiSeq k m u) :=
  strictMono_tildeSeq (mem_boxSeqs.1 (mem_boxSeqs_phiSeq k m u)).1

/-- Ordered-partition polynomial $A_{u}(a; I) = \sum_{(I_t)_{t=0}^m \in \Pi(I),\, |I_t| = k_t}
\prod_{t=0}^m \prod_{i \in I_t} a_i^t$, encoded via exponent assignments `d : I → ℕ` with
prescribed fiber sizes. -/
def orderedPartitionPoly {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (m : ℕ) (u : Fin k → ℕ) : R :=
  ∑ d ∈ (Fintype.piFinset fun _ : I ↦ Finset.range (m + 1)).filter
      (fun d ↦ ∀ t ≤ m,
        (Finset.univ.filter fun i : I ↦ d i = t).card =
          (Finset.univ.filter fun r : Fin k ↦ u r = t).card),
    ∏ i : I, a i.1 ^ d i

/-- Definitional unfolding of `orderedPartitionPoly`. -/
theorem orderedPartitionPoly_def {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (m : ℕ) (u : Fin k → ℕ) :
    orderedPartitionPoly a I m u =
      ∑ d ∈ (Fintype.piFinset fun _ : I ↦ Finset.range (m + 1)).filter
          (fun d ↦ ∀ t ≤ m,
            (Finset.univ.filter fun i : I ↦ d i = t).card =
              (Finset.univ.filter fun r : Fin k ↦ u r = t).card),
        ∏ i : I, a i.1 ^ d i := by rfl

@[simp] theorem map_orderedPartitionPoly {n k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Fin n → R) (I : Finset (Fin n)) (m : ℕ) (u : Fin k → ℕ) :
    f (orderedPartitionPoly a I m u) = orderedPartitionPoly (fun i ↦ f (a i)) I m u := by
  simp [orderedPartitionPoly_def]

private def assignToPart {n : ℕ} (I : Finset (Fin n)) (m : ℕ) (d : I → ℕ) :
    Fin (m + 1) → Finset (Fin n) :=
  fun t ↦ (Finset.univ.filter fun i : I ↦ d i = t.1).map (Function.Embedding.subtype _)

private theorem mem_assignToPart_iff {n : ℕ} {I : Finset (Fin n)} {m : ℕ} {d : I → ℕ}
    {t : Fin (m + 1)} {x : Fin n} :
    x ∈ assignToPart I m d t ↔ ∃ hx : x ∈ I, d ⟨x, hx⟩ = t.1 := by
  simp only [assignToPart, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, hx, hd, h⟩ ↦ ⟨h ▸ hx, by subst h; exact hd⟩, fun ⟨hx, hd⟩ ↦ ⟨x, hx, hd, rfl⟩⟩

private theorem assignToPart_disjoint {n : ℕ} (I : Finset (Fin n)) (m : ℕ) (d : I → ℕ)
    {t₁ t₂ : Fin (m + 1)} (hne : t₁ ≠ t₂) :
    Disjoint (assignToPart I m d t₁) (assignToPart I m d t₂) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  obtain ⟨_, h1⟩ := mem_assignToPart_iff.1 hx1
  obtain ⟨_, h2⟩ := mem_assignToPart_iff.1 hx2
  exact hne (Fin.ext (h1.symm.trans h2))

private def partToAssign {n : ℕ} (I : Finset (Fin n)) (m : ℕ)
    (P : Fin (m + 1) → Finset (Fin n)) : I → ℕ :=
  fun i ↦ ∑ t : Fin (m + 1), if i.1 ∈ P t then t.1 else 0

private theorem partToAssign_eq {n : ℕ} {I : Finset (Fin n)} {m : ℕ}
    {P : Fin (m + 1) → Finset (Fin n)}
    (hdisj : ∀ t₁ t₂ : Fin (m + 1), t₁ ≠ t₂ → Disjoint (P t₁) (P t₂))
    {i : I} {t : Fin (m + 1)} (hit : i.1 ∈ P t) :
    partToAssign I m P i = t.1 := by
  simp only [partToAssign]
  rw [Finset.sum_eq_single t]
  · simp [hit]
  · intro s _ hne; simp [Finset.disjoint_left.1 (hdisj t s hne.symm) hit]
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- Equivalence between `orderedPartitionPoly` and the explicit sum over ordered partitions
`(P t)_{t=0}^m` of `I` with prescribed part sizes `#{r | u r = t}`. -/
theorem orderedPartitionPoly_eq_sum_partitions {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (m : ℕ) (u : Fin k → ℕ) :
    orderedPartitionPoly a I m u =
      ∑ P ∈ (Fintype.piFinset fun _ : Fin (m + 1) ↦ I.powerset).filter
          (fun P ↦ (∀ t₁ t₂ : Fin (m + 1), t₁ ≠ t₂ → Disjoint (P t₁) (P t₂)) ∧
            Finset.univ.biUnion P = I ∧
            ∀ t : Fin (m + 1), (P t).card = (Finset.univ.filter fun r : Fin k ↦ u r = t.1).card),
        ∏ t : Fin (m + 1), ∏ i ∈ P t, a i ^ t.1 := by
  rw [orderedPartitionPoly_def]
  refine Finset.sum_nbij' (assignToPart I m) (partToAssign I m) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_powerset] at hd ⊢
    refine ⟨fun t i hi ↦ (mem_assignToPart_iff.1 hi).1,
      ⟨fun _ _ hne ↦ assignToPart_disjoint I m d hne, ?_, ?_⟩⟩
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_assignToPart_iff]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
        ⟨⟨d ⟨x, hx⟩, by have := hd.1 ⟨x, hx⟩; omega⟩, hx, rfl⟩⟩
    · intro t; simp only [assignToPart, Finset.card_map]; exact hd.2 t.1 (by omega)
  · intro P hP
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset, Finset.mem_range,
      Nat.lt_succ_iff] at hP ⊢
    rcases hP with ⟨hsub, hdisj, hcov, hcard⟩
    have huniq : ∀ i : I, ∃ t : Fin (m + 1), i.1 ∈ P t := fun i ↦ by
      have hi : i.1 ∈ Finset.univ.biUnion P := hcov ▸ i.2
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 hi; exact ⟨t, ht⟩
    refine ⟨fun i ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨t₀, ht₀⟩ := huniq i; rw [partToAssign_eq hdisj ht₀]; omega
    · let t' : Fin (m + 1) := ⟨t, by omega⟩
      have hcard' :
          (Finset.univ.filter fun i : I ↦ partToAssign I m P i = t).card = (P t').card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · obtain ⟨t₀, ht₀⟩ := huniq i
          have hval := (Finset.mem_filter.1 hi).2
          rw [partToAssign_eq hdisj ht₀] at hval; rwa [show t' = t₀ from Fin.ext hval.symm]
        · intro x hx
          refine ⟨⟨x, hsub t' hx⟩, ?_, rfl⟩
          simpa using partToAssign_eq hdisj (i := ⟨x, hsub t' hx⟩) hx
      rw [hcard', hcard t']
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd
    ext i
    let t₀ : Fin (m + 1) := ⟨d i, by have := hd.1 i; omega⟩
    exact partToAssign_eq (fun _ _ hne ↦ assignToPart_disjoint I m d hne)
      (mem_assignToPart_iff.2 ⟨i.2, rfl⟩ : i.1 ∈ assignToPart I m d t₀)
  · intro P hP
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hP
    rcases hP with ⟨hsub, hdisj, hcov, _⟩
    ext t x; rw [mem_assignToPart_iff]
    refine ⟨fun ⟨hx, hsum⟩ ↦ ?_,
      fun hxt ↦ ⟨hsub t hxt, partToAssign_eq hdisj (i := ⟨x, hsub t hxt⟩) hxt⟩⟩
    obtain ⟨t₀, _, ht₀⟩ := Finset.mem_biUnion.1 (hcov ▸ hx)
    rw [partToAssign_eq hdisj (i := ⟨x, hx⟩) ht₀] at hsum; rwa [← Fin.ext hsum]
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd
    have hprod : ∀ t : Fin (m + 1),
        (∏ i ∈ assignToPart I m d t, a i ^ t.1) =
          ∏ i ∈ Finset.univ.filter (fun i : I ↦ d i = t.1), a i.1 ^ d i := fun t ↦ by
      simp only [assignToPart, Finset.prod_map, Function.Embedding.coe_subtype]
      exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
    simp_rw [hprod]
    rw [← Finset.prod_fiberwise (Finset.univ : Finset I)
      (fun i : I ↦ (⟨d i, by have := hd.1 i; omega⟩ : Fin (m + 1))) (fun i : I ↦ a i.1 ^ d i)]
    refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i; simp [Fin.ext_iff]

private theorem le_of_mem_filter_add_const {n k : ℕ} {I : Finset (Fin n)} {m c : ℕ}
    {u : Fin k → ℕ} {d' : I → ℕ}
    (hd' : (∀ i : I, d' i ≤ m + c) ∧
      ∀ t ≤ m + c, (Finset.univ.filter fun i : I ↦ d' i = t).card =
        (Finset.univ.filter fun r : Fin k ↦ u r + c = t).card) (i : I) : c ≤ d' i := by
  by_contra hlt; rw [not_le] at hlt
  have hzero : (Finset.univ.filter fun j : I ↦ d' j = d' i).card = 0 := by
    rw [hd'.2 (d' i) (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _; omega
  have hpos : 0 < (Finset.univ.filter fun j : I ↦ d' j = d' i).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩
  omega

/-- Shifting every exponent in `orderedPartitionPoly` by `c` factors out `(∏ i ∈ I, a i) ^ c`. -/
theorem orderedPartitionPoly_add_const {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (m c : ℕ) (u : Fin k → ℕ) :
    orderedPartitionPoly a I (m + c) (fun r ↦ u r + c) =
      (∏ i ∈ I, a i) ^ c * orderedPartitionPoly a I m u := by
  rw [orderedPartitionPoly_def, orderedPartitionPoly_def, Finset.mul_sum]
  refine Finset.sum_nbij' (fun d' i ↦ d' i - c) (fun d i ↦ d i + c) ?_ ?_ ?_ ?_ ?_
  · intro d' hd'
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd' ⊢
    refine ⟨fun i ↦ by have := hd'.1 i; omega, fun t ht ↦ ?_⟩
    have heq : (Finset.univ.filter fun i : I ↦ d' i - c = t) =
        Finset.univ.filter fun i : I ↦ d' i = t + c := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hci := le_of_mem_filter_add_const hd' i; omega
    have heq' : (Finset.univ.filter fun r : Fin k ↦ u r = t) =
        Finset.univ.filter fun r : Fin k ↦ u r + c = t + c := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [heq, heq', hd'.2 (t + c) (by omega)]
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd ⊢
    refine ⟨fun i ↦ by have := hd.1 i; omega, fun t ht ↦ ?_⟩
    by_cases htc : t < c
    · have h1 : (Finset.univ.filter fun i : I ↦ d i + c = t) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun i _ ↦ by omega
      have h2 : (Finset.univ.filter fun r : Fin k ↦ u r + c = t) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun r _ ↦ by omega
      rw [h1, h2, Finset.card_empty, Finset.card_empty]
    · have heq1 : (Finset.univ.filter fun i : I ↦ d i + c = t) =
          Finset.univ.filter fun i : I ↦ d i = t - c := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have heq2 : (Finset.univ.filter fun r : Fin k ↦ u r + c = t) =
          Finset.univ.filter fun r : Fin k ↦ u r = t - c := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [heq1, heq2, hd.2 (t - c) (by omega)]
  · intro d' hd'
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd'
    ext i; dsimp only; have := le_of_mem_filter_add_const hd' i; omega
  · intro d _; ext i; dsimp only; omega
  · intro d' hd'
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd'
    have hprod : ∏ i : I, a i.1 ^ d' i = (∏ i : I, a i.1 ^ c) * ∏ i : I, a i.1 ^ (d' i - c) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add, Nat.add_sub_of_le (le_of_mem_filter_add_const hd' i)]
    rw [hprod, Finset.prod_pow, ← Finset.prod_coe_sort I a]

/-- Constant-exponent specialization of `orderedPartitionPoly`. -/
theorem orderedPartitionPoly_const {n k : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (I : Finset (Fin n)) (hI : I.card = k) {m c : ℕ} (hc : c ≤ m) :
    orderedPartitionPoly a I m (fun _ : Fin k ↦ c) = (∏ i ∈ I, a i) ^ c := by
  rw [orderedPartitionPoly_def, Finset.sum_eq_single (fun _ : I ↦ c)]
  · rw [Finset.prod_pow, ← Finset.prod_coe_sort I a]
  · intro d hd hne; exfalso
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hd
    have hc' := hd.2 c hc
    have h1 : (Finset.univ.filter fun _ : Fin k ↦ c = c).card = k := by simp
    rw [h1, ← hI] at hc'
    have hall : (Finset.univ.filter fun i : I ↦ d i = c) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_coe] using hc')
    exact hne (funext fun i ↦ by
      have hi : i ∈ Finset.univ.filter fun i : I ↦ d i = c := by rw [hall]; exact Finset.mem_univ i
      exact (Finset.mem_filter.1 hi).2)
  · intro hnot; exfalso
    refine hnot (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun _ ↦
      Finset.mem_range.2 (by omega), fun t _ ↦ ?_⟩)
    by_cases htc : c = t
    · subst htc; simp [hI]
    · simp [htc]

@[simp] theorem orderedPartitionPoly_empty {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (m : ℕ) (u : Fin 0 → ℕ) :
    orderedPartitionPoly a (∅ : Finset (Fin n)) m u = 1 := by
  have h := orderedPartitionPoly_const a (∅ : Finset (Fin n)) Finset.card_empty (m := m)
    (Nat.zero_le m)
  convert h using 1
  · congr 1; ext r; exact r.elim0
  · simp

end CombinatorialSequences

end Papers.arxiv_2408_14526

end
