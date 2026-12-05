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

public import Papers.arxiv_2401_03391.MDSCharacterization
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# AMDS, Parity-Check Matrix, and NMDS Characterizations for Extended Roth–Lempel Codes

This module formalizes Section V of Yansheng Wu, Ziling Heng, Chengju Li, and Cunsheng Ding,
*"More MDS codes of non-Reed-Solomon type"* (`arXiv:2401.03391v1`), under standard Lean axioms:
the full-row-rank parity-check matrix $H$ of $\mathcal{C}_2$ (`c2SumA`, `c2SumB`,
`c2ParityCheckMatrix`, `c2Matrix_mul_transpose_c2ParityCheckMatrix_eq_zero`,
`linearIndependent_row_c2ParityCheckMatrix`, `isParityCheckMatrix_c2ParityCheckMatrix`), the
minimum-distance and Almost MDS characterizations of $\mathcal{C}_2^\perp$ and $\mathcal{C}_2$
(`le_hammingMinDist_euclideanDual_c2Code_iff`, `isAMDS_euclideanDual_c2Code_iff`,
`isAMDS_euclideanDual_c2Code_of_case1`, `isAMDS_euclideanDual_c2Code_of_case2`,
`le_hammingMinDist_c2Code_iff`, `le_hammingMinDist_c2Code_iff_compl`, `isAMDS_c2Code_iff`,
`isAMDS_c2Code_iff_compl`, `isAMDS_c2Code_of_case1`, `isAMDS_c2Code_of_case2_repaired`), the
Near MDS characterization (`isNMDS_c2Code_iff`), and concrete witnesses and counterexamples over
$\mathbb{F}_5$ and $\mathbb{F}_7$ (`counterexample_thm8_dual_amds`,
`counterexample_thm10_amds_false_negative`, `counterexample_thm10_amds_false_positive`,
`isNMDS_c2Code_zmod_seven_witness`).

## Source correspondence

* `main.tex`: Section V (lines 630–792), comprising Theorem 8, Theorem 9, Theorem 10, and
  Corollary 11.

## Formalization Notes

* In Theorem 8 (`\label{thm: amds}`, lines 641–649), the proof on line 706 establishes that every
  $k - 1$ columns of $G_2$ are linearly independent if and only if for every subset
  $J \in \binom{[n]}{k-2}$, $\tau \ne \sum_{i \in J} \alpha_i$ or
  $\pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$. In the theorem
  statement, the universal quantifier $\forall J \in \binom{[n]}{k-2}$ is distributed across the
  disjunction into Cases (1) and (2), which are sufficient (`isAMDS_euclideanDual_c2Code_of_case1`,
  `isAMDS_euclideanDual_c2Code_of_case2`) but not necessary (`counterexample_thm8_dual_amds` over
  $\mathbb{F}_5$ with $k = 3, n = 4$). The sharp necessary and sufficient characterization is proved
  in `isAMDS_euclideanDual_c2Code_iff`.
* In Theorem 10 (`\label{thm: amds2}`, lines 766–774), the universal quantifier
  $\forall J \in \binom{[n]}{n+1-k}$ is analogously distributed across the disjunction, and Case (2)
  omits a minus sign on the right-hand side of
  $\pi - b - \delta(\tau - a) \ne -\left(\sum_{i \in J} \alpha_i^2 +
  \sum_{i < j \in J} \alpha_i \alpha_j\right)$
  (`counterexample_thm10_amds_false_negative` over $\mathbb{F}_5$ and
  `counterexample_thm10_amds_false_positive` over $\mathbb{F}_7$, both with $k = 3, n = 4$). The
  sharp characterizations in terms of $I \in \binom{[n]}{k-1}$ and $J = I^c \in \binom{[n]}{n+1-k}$
  are proved in `isAMDS_c2Code_iff` and `isAMDS_c2Code_iff_compl`, and the sign-repaired sufficient
  condition is proved in `isAMDS_c2Code_of_case2_repaired`.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_03391

open Finset Function Matrix Polynomial TauCeti
open scoped Matrix

/-! ### 1. Full-locus symmetric constants $a, b$ and complement-subset identities -/

section ComplementIdentities

/-- The full-locus coordinate sum $a = \sum_{i=1}^n \alpha_i$. -/
def c2SumA {F : Type*} [AddCommMonoid F] {n : ℕ} (α : Fin n → F) : F :=
  ∑ i : Fin n, α i

/-- Defining expansion of `c2SumA`. -/
theorem c2SumA_def {F : Type*} [AddCommMonoid F] {n : ℕ} (α : Fin n → F) :
    c2SumA α = ∑ i : Fin n, α i := by rfl

/-- `c2SumA α` equals `subsetSum α Finset.univ`. -/
@[simp, grind =] theorem subsetSum_univ_eq_c2SumA {F : Type*} [AddCommMonoid F] {n : ℕ}
    (α : Fin n → F) : subsetSum α Finset.univ = c2SumA α := by
  rw [subsetSum_def, c2SumA_def]

/-- The quadratic full-locus constant
$b = -\sum_{1 \le i < j \le n} \alpha_i \alpha_j + \left(\sum_{i=1}^n \alpha_i\right)^2$. -/
def c2SumB {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) : F :=
  -subsetPairProdSum α Finset.univ + (∑ i : Fin n, α i) ^ 2

/-- Defining expansion of `c2SumB`. -/
theorem c2SumB_def {F : Type*} [CommRing F] {n : ℕ} (α : Fin n → F) :
    c2SumB α = -subsetPairProdSum α Finset.univ + (∑ i : Fin n, α i) ^ 2 := by rfl

/-- Complement partition identity `subsetSum α I + subsetSum α Iᶜ = c2SumA α`. -/
theorem subsetSum_add_subsetSum_compl {F : Type*} [AddCommMonoid F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) :
    subsetSum α I + subsetSum α Iᶜ = c2SumA α := by
  rw [subsetSum_def, subsetSum_def, c2SumA_def, Finset.sum_add_sum_compl]

/-- Auxiliary generating polynomial $\prod_{i \in S} (1 + \alpha_i X)$ for elementary symmetric
sums over $S$. -/
private def symGenPoly {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) : F[X] :=
  ∏ i ∈ S, (1 + C (α i) * X)

private lemma coeff_symGenPoly_zero {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) : (symGenPoly α S).coeff 0 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [symGenPoly]
  | @insert a s hanot ih =>
    have hmul : symGenPoly α (insert a s) = symGenPoly α s + C (α a) * (symGenPoly α s * X) := by
      rw [symGenPoly, Finset.prod_insert hanot, ← symGenPoly]; ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_zero,
      mul_zero, add_zero, ih]

private lemma coeff_symGenPoly_one {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) : (symGenPoly α S).coeff 1 = subsetSum α S := by
  induction S using Finset.induction_on with
  | empty => simp [symGenPoly, Polynomial.coeff_one]
  | @insert a s hanot ih =>
    have hmul : symGenPoly α (insert a s) = symGenPoly α s + C (α a) * (symGenPoly α s * X) := by
      rw [symGenPoly, Finset.prod_insert hanot, ← symGenPoly]; ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      ih, coeff_symGenPoly_zero, mul_one, subsetSum_insert α hanot, add_comm]

private lemma coeff_symGenPoly_two {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) : (symGenPoly α S).coeff 2 = subsetPairProdSum α S := by
  induction S using Finset.induction_on_max with
  | empty => simp [symGenPoly, Polynomial.coeff_one]
  | insert a s ha ih =>
    have hanot : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hmul : symGenPoly α (insert a s) = symGenPoly α s + C (α a) * (symGenPoly α s * X) := by
      rw [symGenPoly, Finset.prod_insert hanot, ← symGenPoly]; ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      ih, coeff_symGenPoly_one, subsetPairProdSum_insert_of_lt α ha, mul_comm]

/-- Disjoint-union decomposition of `subsetPairProdSum`:
$\sum_{i < j \in I \cup J} \alpha_i \alpha_j = \sum_{i < j \in I} \alpha_i \alpha_j +
\sum_{i < j \in J} \alpha_i \alpha_j + \left(\sum_{i \in I} \alpha_i\right)
\left(\sum_{j \in J} \alpha_j\right)$. -/
theorem subsetPairProdSum_union {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    subsetPairProdSum α (I ∪ J) =
      subsetPairProdSum α I + subsetPairProdSum α J + subsetSum α I * subsetSum α J := by
  have hprod : symGenPoly α (I ∪ J) = symGenPoly α I * symGenPoly α J :=
    Finset.prod_union hIJ
  have hcoeff := congrArg (fun p : F[X] ↦ p.coeff 2) hprod
  have hant : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [coeff_symGenPoly_two] at hcoeff
  rw [hcoeff, Polynomial.coeff_mul, hant]
  simp [coeff_symGenPoly_zero, coeff_symGenPoly_one, coeff_symGenPoly_two]
  ring

/-- Complement decomposition of `subsetPairProdSum α Finset.univ`. -/
theorem subsetPairProdSum_univ_eq_add_compl {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (I : Finset (Fin n)) :
    subsetPairProdSum α Finset.univ =
      subsetPairProdSum α I + subsetPairProdSum α Iᶜ + subsetSum α I * subsetSum α Iᶜ := by
  have h := subsetPairProdSum_union α (disjoint_compl_right (a := I))
  rwa [Finset.union_compl] at h

/-- **Complement-subset quadratic identity**: for any subset $I \subseteq \mathrm{Fin}\, n$ with
$\sum_{i \in I} \alpha_i = \delta$,
$\left(\sum_{i < j \in I} \alpha_i \alpha_j + \pi - \tau \delta\right) =
\left(\pi - b - \delta (\tau - a)\right) +
\left(\sum_{i \in I^c} \alpha_i^2 + \sum_{i < j \in I^c} \alpha_i \alpha_j\right)$. -/
theorem c2_compl_quad_identity {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) {I : Finset (Fin n)} (hI : subsetSum α I = δ) :
    subsetPairProdSum α I + π - τ * subsetSum α I =
      (π - c2SumB α - δ * (τ - c2SumA α)) +
        (subsetSqSum α Iᶜ + subsetPairProdSum α Iᶜ) := by
  have hA := subsetSum_add_subsetSum_compl α I
  have hU := subsetPairProdSum_univ_eq_add_compl α I
  have hsq := subsetSum_sq α Iᶜ
  rw [c2SumB_def, ← c2SumA_def, ← hA, hU, hI]
  linear_combination hsq

/-- When $\sum_{i \in I} \alpha_i = \delta$, the condition
$\sum_{i < j \in I} \alpha_i \alpha_j + \pi = \tau \sum_{i \in I} \alpha_i$ is equivalent to the
complement condition
$\pi - b - \delta(\tau - a) = -\left(\sum_{i \in I^c} \alpha_i^2 +
\sum_{i < j \in I^c} \alpha_i \alpha_j\right)$. -/
theorem subsetPairProdSum_add_eq_iff_compl {F : Type*} [CommRing F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) {I : Finset (Fin n)} (hI : subsetSum α I = δ) :
    subsetPairProdSum α I + π = τ * subsetSum α I ↔
      π - c2SumB α - δ * (τ - c2SumA α) = -(subsetSqSum α Iᶜ + subsetPairProdSum α Iᶜ) := by
  have hid := c2_compl_quad_identity α δ τ π hI
  constructor <;> intro h
  · linear_combination h - hid
  · linear_combination hid + h

end ComplementIdentities

/-! ### 2. Codeword weight analysis and minimum distance of $\mathcal{C}_2$ -/

section CodewordWeightAnalysis

private lemma vecMul_c2Matrix_castSucc {F : Type*} [CommSemiring F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) (a : Fin k → F) (j₀ : Fin (n + 2)) :
    (a ᵥ* c2Matrix α δ τ π k) j₀.castSucc = (a ᵥ* rothLempelMatrix α δ k) j₀ := by
  simp [Matrix.vecMul_apply, dotProduct]

private lemma hammingNorm_vecMul_c2Matrix {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (a : Fin k → F) :
    hammingNorm (a ᵥ* c2Matrix α δ τ π k) =
      (n - (Finset.univ.filter fun i : Fin n ↦
        ((Polynomial.degreeLTEquiv F k).symm a).1.eval (α i) = 0).card) +
      (if a ⟨k - 1, by omega⟩ = 0 then 0 else 1) +
      (if a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ = 0 then 0 else 1) +
      (if a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π = 0
        then 0 else 1) := by
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  have hfirst : (∑ i : Fin n,
      if (a ᵥ* c2Matrix α δ τ π k) i.castSucc.castSucc.castSucc ≠ 0 then 1 else 0) =
      n - (Finset.univ.filter fun i : Fin n ↦
        ((Polynomial.degreeLTEquiv F k).symm a).1.eval (α i) = 0).card := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ ((Polynomial.degreeLTEquiv F k).symm a).1.eval (α i) = 0)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hsum_eq : (∑ i : Fin n,
        if (a ᵥ* c2Matrix α δ τ π k) i.castSucc.castSucc.castSucc ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun i : Fin n ↦
          ¬ ((Polynomial.degreeLTEquiv F k).symm a).1.eval (α i) = 0).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vecMul_c2Matrix_castSucc, vecMul_rothLempelMatrix_castSucc_castSucc]
    rw [hsum_eq]; omega
  rw [hfirst, vecMul_c2Matrix_castSucc, vecMul_rothLempelMatrix_castSucc_last α δ (by omega) a,
    vecMul_c2Matrix_castSucc, vecMul_rothLempelMatrix_last α δ (by omega) a,
    vecMul_c2Matrix_last α δ τ π hk3 a]
  simp [ite_not]

private lemma card_roots_filter_le_natDegree {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) {p : F[X]} (hp0 : p ≠ 0) :
    (Finset.univ.filter fun i : Fin n ↦ p.eval (α i) = 0).card ≤ p.natDegree := by
  let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ p.eval (α i) = 0
  have himg : Finset.image α Z ⊆ p.roots.toFinset := fun b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb; rw [Finset.mem_filter] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]; exact hi.2
  calc Z.card = (Finset.image α Z).card := (Finset.card_image_of_injective Z hα).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card himg
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- A polynomial $P = \prod_{i \in I} (X - \alpha_i)$ over a subset $I$ of size $k - 1$ belongs to
`Polynomial.degreeLT F k` and has top three coefficients $1$, $-\sum_{i \in I} \alpha_i$, and
$\sum_{i < j \in I} \alpha_i \alpha_j$. -/
private lemma prod_X_sub_C_card_sub_one_props {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) {k : ℕ} (hk3 : 3 ≤ k) {I : Finset (Fin n)} (hI : I.card = k - 1) :
    let P : F[X] := ∏ i ∈ I, (X - C (α i))
    P ∈ Polynomial.degreeLT F k ∧
      P.coeff (k - 1) = 1 ∧
      P.coeff (k - 2) = -subsetSum α I ∧
      P.coeff (k - 3) = subsetPairProdSum α I := by
  intro P
  have hdeg : P ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT]
    have hnat : P.natDegree = k - 1 := by
      rw [Polynomial.natDegree_prod_of_monic (h := fun i _ ↦ Polynomial.monic_X_sub_C (α i))]
      simp [hI]
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  have hc1 : P.coeff (k - 1) = 1 := by simpa [P, hI] using coeff_prod_X_sub_C_self α I
  have hc2 : P.coeff (k - 2) = -subsetSum α I := by
    have hsub : k - 2 + 1 = I.card := by omega
    rw [← Polynomial.coeff_mul_X, hsub, coeff_prod_X_sub_C_mul_X_self]
  have hc3 : P.coeff (k - 3) = subsetPairProdSum α I := by
    have hsub : k - 3 + 1 + 1 = I.card := by omega
    rw [← Polynomial.coeff_mul_X, ← Polynomial.coeff_mul_X, hsub,
      coeff_prod_X_sub_C_mul_X_mul_X_self]
  exact ⟨hdeg, hc1, hc2, hc3⟩

/-- **Exact minimum-distance lower-bound criterion for $\mathcal{C}_2$**: for $3 \le k \le n$ and
injective $\alpha : \mathrm{Fin}\, n \to F$, the code $\mathcal{C}_2$ has minimum Hamming distance
at least $n + 3 - k$ if and only if for every $(k - 1)$-subset $I \subseteq \mathrm{Fin}\, n$,
$\sum_{i \in I} \alpha_i \ne \delta$ or
$\sum_{i < j \in I} \alpha_i \alpha_j + \pi \ne \tau \sum_{i \in I} \alpha_i$. -/
theorem le_hammingMinDist_c2Code_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    n + 3 - k ≤ (c2Code α δ τ π k : Set (Fin (n + 3) → F)).hammingMinDist ↔
      ∀ I : Finset (Fin n), I.card = k - 1 →
        subsetSum α I ≠ δ ∨ subsetPairProdSum α I + π ≠ τ * subsetSum α I := by
  classical
  have hbot : c2Code α δ τ π k ≠ ⊥ := c2Code_ne_bot hα δ τ π (by omega) (by omega)
  have hbot_add : (c2Code α δ τ π k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
  have hle_iff : n + 3 - k ≤ (c2Code α δ τ π k : Set (Fin (n + 3) → F)).hammingMinDist ↔
      ∀ x ∈ c2Code α δ τ π k, x ≠ 0 → n + 3 - k ≤ hammingNorm x := by
    simpa only [Submodule.coe_toAddSubgroup, Submodule.mem_toAddSubgroup] using
      Set.le_hammingMinDist_iff_hammingNorm (E := (c2Code α δ τ π k).toAddSubgroup) hbot_add
        (d := n + 3 - k)
  rw [hle_iff]
  constructor
  · intro hmin I hIcard
    by_contra hnot; push Not at hnot; obtain ⟨hsum, hpair⟩ := hnot
    let P : F[X] := ∏ i ∈ I, (X - C (α i))
    obtain ⟨hP_deg, hc1, hc2, hc3⟩ := prod_X_sub_C_card_sub_one_props α hk3 hIcard
    let a : Fin k → F := Polynomial.degreeLTEquiv F k ⟨P, hP_deg⟩
    have ha_coeff : ∀ r : Fin k, a r = P.coeff (r : ℕ) := fun _ ↦ rfl
    let x : Fin (n + 3) → F := a ᵥ* c2Matrix α δ τ π k
    have hx_mem : x ∈ c2Code α δ τ π k :=
      (c2Code_def α δ τ π k).symm ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have ha1 : a ⟨k - 1, by omega⟩ = 1 := (ha_coeff _).trans hc1
    have hx0 : x ≠ 0 := fun h ↦ zero_ne_one' F (by
      have h1 := congrFun h (Fin.last n).castSucc.castSucc
      dsimp only [x] at h1
      rw [Pi.zero_apply, vecMul_c2Matrix_castSucc,
        vecMul_rothLempelMatrix_castSucc_last α δ (by omega) a, ha1] at h1
      exact h1.symm)
    have ha2 : a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ = 0 := by
      rw [ha_coeff, ha_coeff, hc2, hc1, hsum]; ring
    have ha3 : a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π = 0 := by
      rw [ha_coeff, ha_coeff, ha_coeff, hc3, hc2, hc1]; linear_combination hpair
    let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      ((Polynomial.degreeLTEquiv F k).symm a).1.eval (α i) = 0
    have hIZ : I ⊆ Z := fun i hi ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      dsimp only [a]
      rw [LinearEquiv.symm_apply_apply]
      exact Lagrange.eval_nodal_at_node (v := α) hi
    have hZ_ge : k - 1 ≤ Z.card := hIcard ▸ Finset.card_le_card hIZ
    have hwt := hammingNorm_vecMul_c2Matrix α δ τ π hk3 a
    change hammingNorm x = (n - Z.card) + _ + _ + _ at hwt
    rw [ha3, ha2, ha1] at hwt
    simp only [↓reduceIte, one_ne_zero] at hwt
    have hge := hmin x hx_mem hx0; omega
  · intro hcond x hx hx0
    rw [c2Code_def] at hx; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    let f := (Polynomial.degreeLTEquiv F k).symm a
    have hf_coeff : ∀ r : Fin k, f.1.coeff (r : ℕ) = a r := fun r ↦ by
      change Polynomial.degreeLTEquiv F k f r = a r; rw [LinearEquiv.apply_symm_apply]
    have hf0 : f.1 ≠ 0 := fun h0 ↦ hx0 <| funext fun j ↦ by
      induction j using Fin.lastCases with
      | last =>
        rw [vecMul_c2Matrix_last α δ τ π hk3 a, ← hf_coeff, ← hf_coeff, ← hf_coeff]; simp [h0]
      | cast j₀ =>
        rw [vecMul_c2Matrix_castSucc]
        induction j₀ using Fin.lastCases with
        | last =>
          rw [vecMul_rothLempelMatrix_last α δ (by omega) a, ← hf_coeff, ← hf_coeff]; simp [h0]
        | cast j₁ =>
          induction j₁ using Fin.lastCases with
          | last =>
            rw [vecMul_rothLempelMatrix_castSucc_last α δ (by omega) a, ← hf_coeff]; simp [h0]
          | cast i =>
            rw [vecMul_rothLempelMatrix_castSucc_castSucc α δ k a i]; simp [f, h0]
    let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ f.1.eval (α i) = 0
    have hZ_le_deg : Z.card ≤ f.1.natDegree := card_roots_filter_le_natDegree hα hf0
    have hdeg_le : f.1.natDegree ≤ k - 1 := by
      have hlt := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp f.2)
      omega
    rw [hammingNorm_vecMul_c2Matrix α δ τ π hk3 a]
    change n + 3 - k ≤ (n - Z.card) + _ + _ + _
    by_cases ha1 : a ⟨k - 1, by omega⟩ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha1 h]
      have hdeg2 : f.1.natDegree ≤ k - 2 := by
        rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
        intro m hm; have hm' : k - 2 < m := WithBot.coe_lt_coe.mp hm
        by_cases hmk : m < k
        · rw [hf_coeff ⟨m, hmk⟩]; convert ha1; omega
        · exact Polynomial.coeff_eq_zero_of_degree_lt
            ((Polynomial.mem_degreeLT.mp f.2).trans_le (Nat.cast_le.mpr (by omega)))
      by_cases ha2 : a ⟨k - 2, by omega⟩ = 0
      · have hdeg3 : f.1.natDegree ≤ k - 3 := by
          rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
          intro m hm; have hm' : k - 3 < m := WithBot.coe_lt_coe.mp hm
          by_cases hmk : m < k
          · rw [hf_coeff ⟨m, hmk⟩]; by_cases hm2 : m = k - 2
            · convert ha2
            · convert ha1; omega
          · exact Polynomial.coeff_eq_zero_of_degree_lt
              ((Polynomial.mem_degreeLT.mp f.2).trans_le (Nat.cast_le.mpr (by omega)))
        omega
      · have ha2' : a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ ≠ 0 := by
          simpa [ha1] using ha2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha2']; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha1]
      by_cases ha2 : a ⟨k - 2, by omega⟩ + a ⟨k - 1, by omega⟩ * δ = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha2 h]
        by_cases ha3 :
            a ⟨k - 3, by omega⟩ + a ⟨k - 2, by omega⟩ * τ + a ⟨k - 1, by omega⟩ * π = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha3 h]
          by_contra hnot
          have hZ_eq : Z.card = k - 1 := by omega
          have hf_degLT' : f.1 ∈ Polynomial.degreeLT F (Z.card + 1) := by
            rw [hZ_eq, Nat.sub_add_cancel (by omega)]; exact f.2
          have hfac := eq_C_mul_prod_of_degreeLT_of_eval_eq_zero hα Z hf_degLT'
            (fun i hi ↦ (Finset.mem_filter.mp hi).2)
          obtain ⟨-, _, hc2, hc3⟩ := prod_X_sub_C_card_sub_one_props α hk3 hZ_eq
          have hc1_f : f.1.coeff (k - 1) = a ⟨k - 1, by omega⟩ := hf_coeff ⟨k - 1, by omega⟩
          have hc2_f : f.1.coeff (k - 2) = a ⟨k - 1, by omega⟩ * (-subsetSum α Z) := by
            have := congrArg (fun p : F[X] ↦ p.coeff (k - 2)) hfac
            rwa [hZ_eq, hc1_f, Polynomial.coeff_C_mul, hc2] at this
          have hc3_f : f.1.coeff (k - 3) = a ⟨k - 1, by omega⟩ * subsetPairProdSum α Z := by
            have := congrArg (fun p : F[X] ↦ p.coeff (k - 3)) hfac
            rwa [hZ_eq, hc1_f, Polynomial.coeff_C_mul, hc3] at this
          rw [hf_coeff ⟨k - 2, by omega⟩] at hc2_f
          rw [hf_coeff ⟨k - 3, by omega⟩] at hc3_f
          have hsum_eq : subsetSum α Z = δ := by
            have hmul : a ⟨k - 1, by omega⟩ * (subsetSum α Z - δ) = 0 := by
              linear_combination -ha2 + hc2_f
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha1)
          have hpair_eq : subsetPairProdSum α Z + π = τ * subsetSum α Z := by
            have hmul : a ⟨k - 1, by omega⟩ *
                (subsetPairProdSum α Z + π - τ * subsetSum α Z) = 0 := by
              linear_combination ha3 - hc3_f - τ * hc2_f
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha1)
          rcases hcond Z hZ_eq with hne1 | hne2
          · exact hne1 hsum_eq
          · exact hne2 hpair_eq
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha3]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha2]; omega

/-- **Complement-subset minimum-distance criterion for $\mathcal{C}_2$**: for $3 \le k \le n$ and
injective $\alpha : \mathrm{Fin}\, n \to F$, the code $\mathcal{C}_2$ has minimum Hamming distance
at least $n + 3 - k$ if and only if for every $(n + 1 - k)$-subset $J \subseteq \mathrm{Fin}\, n$,
$\sum_{i \in J} \alpha_i \ne a - \delta$ or
$\pi - b - \delta(\tau - a) \ne -\left(\sum_{i \in J} \alpha_i^2 +
\sum_{i < j \in J} \alpha_i \alpha_j\right)$. -/
theorem le_hammingMinDist_c2Code_iff_compl {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    n + 3 - k ≤ (c2Code α δ τ π k : Set (Fin (n + 3) → F)).hammingMinDist ↔
      ∀ J : Finset (Fin n), J.card = n + 1 - k →
        subsetSum α J ≠ c2SumA α - δ ∨
          π - c2SumB α - δ * (τ - c2SumA α) ≠
            -(subsetSqSum α J + subsetPairProdSum α J) := by
  rw [le_hammingMinDist_c2Code_iff hα δ τ π hk3 hkn]
  constructor
  · intro h J hJcard
    have hIc : Jᶜ.card = k - 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hJcard]; omega
    by_cases hsum : subsetSum α J = c2SumA α - δ
    · right
      have hIsum : subsetSum α Jᶜ = δ := by
        have hA := subsetSum_add_subsetSum_compl α J
        linear_combination hA - hsum
      have hpair := (h Jᶜ hIc).resolve_left (not_not.mpr hIsum)
      intro hquad
      apply hpair
      rw [subsetPairProdSum_add_eq_iff_compl α δ τ π hIsum, compl_compl]
      exact hquad
    · exact Or.inl hsum
  · intro h I hIcard
    have hJc : Iᶜ.card = n + 1 - k := by
      rw [Finset.card_compl, Fintype.card_fin, hIcard]; omega
    by_cases hsum : subsetSum α I = δ
    · right
      have hJsum : subsetSum α Iᶜ = c2SumA α - δ := by
        have hA := subsetSum_add_subsetSum_compl α I
        linear_combination hA - hsum
      have hquad := (h Iᶜ hJc).resolve_left (not_not.mpr hJsum)
      rwa [ne_eq, subsetPairProdSum_add_eq_iff_compl α δ τ π hsum]
    · exact Or.inl hsum

/-- Characterization of when $\mathcal{C}_2$ is **not** MDS (equivalently, contains a nonzero
codeword of Hamming weight at most $n + 3 - k$). -/
private theorem not_isMDS_c2Code_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    ¬ IsMDS (c2Code α δ τ π k) ↔
      (∃ I : Finset (Fin n), I.card = k - 1 ∧
        (subsetSum α I = δ ∨ subsetPairProdSum α I + π = τ * subsetSum α I)) ∨
      (∃ J : Finset (Fin n), J.card = k - 2 ∧
        (subsetSum α J = τ ∨
          π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J)) := by
  rw [isMDS_c2Code_iff hα δ τ π hk3 hkn, isSumAvoidingSet_iff, isSumAvoidingSet_iff]
  push Not
  constructor
  · intro h
    by_cases h1 : ∀ I : Finset (Fin n), I.card = k - 1 → subsetSum α I ≠ δ
    · by_cases h2 : ∀ J : Finset (Fin n), J.card = k - 2 → subsetSum α J ≠ τ
      · by_cases h3 : ∀ I : Finset (Fin n), I.card = k - 1 →
            subsetPairProdSum α I + π ≠ τ * subsetSum α I
        · obtain ⟨J, hJ, h4⟩ := h h1 h2 h3
          exact Or.inr ⟨J, hJ, Or.inr h4⟩
        · push Not at h3; obtain ⟨I, hI, h3⟩ := h3; exact Or.inl ⟨I, hI, Or.inr h3⟩
      · push Not at h2; obtain ⟨J, hJ, h2⟩ := h2; exact Or.inr ⟨J, hJ, Or.inl h2⟩
    · push Not at h1; obtain ⟨I, hI, h1⟩ := h1; exact Or.inl ⟨I, hI, Or.inl h1⟩
  · rintro (⟨I, hI, h1 | h3⟩ | ⟨J, hJ, h2 | h4⟩) hA hB hC
    · exact absurd h1 (hA I hI)
    · exact absurd h3 (hC I hI)
    · exact absurd h2 (hB J hJ)
    · exact ⟨J, hJ, h4⟩

end CodewordWeightAnalysis

/-! ### 3. Parity-check matrix $H$ of $\mathcal{C}_2$ -/

section ParityCheckMatrix

/-- The parity-check matrix $H \in F^{\mathrm{Fin}\,(n+3-k) \times \mathrm{Fin}\,(n+3)}$ of the
extended Roth–Lempel code $\mathcal{C}_2$. -/
def c2ParityCheckMatrix {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) : Matrix (Fin (n + 3 - k)) (Fin (n + 3)) F :=
  Matrix.of fun s : Fin (n + 3 - k) ↦ Fin.lastCases
    (if (s : ℕ) = n + 2 - k then -1 else 0)
    (Fin.lastCases
      (if (s : ℕ) = n + 1 - k then -1 else if (s : ℕ) = n + 2 - k then τ - c2SumA α else 0)
      (Fin.lastCases
        (if (s : ℕ) = n - k then -1 else if (s : ℕ) = n + 1 - k then δ - c2SumA α
          else if (s : ℕ) = n + 2 - k then π - c2SumB α - δ * (τ - c2SumA α) else 0)
        (fun i : Fin n ↦ nodalWeightVec α i * α i ^ (s : ℕ))))

/-- Defining equation for `c2ParityCheckMatrix`. -/
theorem c2ParityCheckMatrix_def {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (δ τ π : F) (k : ℕ) :
    c2ParityCheckMatrix α δ τ π k = Matrix.of fun s : Fin (n + 3 - k) ↦ Fin.lastCases
      (if (s : ℕ) = n + 2 - k then -1 else 0)
      (Fin.lastCases
        (if (s : ℕ) = n + 1 - k then -1 else if (s : ℕ) = n + 2 - k then τ - c2SumA α else 0)
        (Fin.lastCases
          (if (s : ℕ) = n - k then -1 else if (s : ℕ) = n + 1 - k then δ - c2SumA α
            else if (s : ℕ) = n + 2 - k then π - c2SumB α - δ * (τ - c2SumA α) else 0)
          (fun i : Fin n ↦ nodalWeightVec α i * α i ^ (s : ℕ)))) := by rfl

@[simp, grind =] theorem c2ParityCheckMatrix_castSucc_castSucc_castSucc
    {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (δ τ π : F) (k : ℕ)
    (s : Fin (n + 3 - k)) (i : Fin n) :
    c2ParityCheckMatrix α δ τ π k s i.castSucc.castSucc.castSucc =
      nodalWeightVec α i * α i ^ (s : ℕ) := by simp [c2ParityCheckMatrix_def]

@[simp, grind =] theorem c2ParityCheckMatrix_castSucc_castSucc_last
    {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (δ τ π : F) (k : ℕ)
    (s : Fin (n + 3 - k)) :
    c2ParityCheckMatrix α δ τ π k s (Fin.last n).castSucc.castSucc =
      if (s : ℕ) = n - k then -1 else if (s : ℕ) = n + 1 - k then δ - c2SumA α
        else if (s : ℕ) = n + 2 - k then π - c2SumB α - δ * (τ - c2SumA α) else 0 := by
  simp [c2ParityCheckMatrix_def]

@[simp, grind =] theorem c2ParityCheckMatrix_castSucc_last
    {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (δ τ π : F) (k : ℕ)
    (s : Fin (n + 3 - k)) :
    c2ParityCheckMatrix α δ τ π k s (Fin.last (n + 1)).castSucc =
      if (s : ℕ) = n + 1 - k then -1 else if (s : ℕ) = n + 2 - k then τ - c2SumA α else 0 := by
  simp [c2ParityCheckMatrix_def]

@[simp, grind =] theorem c2ParityCheckMatrix_last
    {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (δ τ π : F) (k : ℕ)
    (s : Fin (n + 3 - k)) :
    c2ParityCheckMatrix α δ τ π k s (Fin.last (n + 2)) =
      if (s : ℕ) = n + 2 - k then -1 else 0 := by simp [c2ParityCheckMatrix_def]

/-- Coordinate transposition swapping column $n + 1$ and column $n + 3$. -/
private def c2DualSwap (n : ℕ) : Fin (n + 3) ≃ Fin (n + 3) :=
  Equiv.swap (Fin.last n).castSucc.castSucc (Fin.last (n + 2))

/-- Column multiplier units equal to $w_i$ on the first $n$ coordinates and $-1$ on the last three
extension coordinates. -/
private def c2DualUnit {F : Type*} [Field F] {n : ℕ} {α : Fin n → F}
    (hα : Function.Injective α) : Fin (n + 3) → Fˣ :=
  Fin.lastCases (-1) (Fin.lastCases (-1) (Fin.lastCases (-1) (grsNodalUnit hα)))

private lemma row_c2ParityCheckMatrix_eq_monomialEquiv {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hkn : k ≤ n)
    (s : Fin (n + 3 - k)) :
    (c2ParityCheckMatrix α δ τ π k).row s =
      monomialEquiv (c2DualUnit hα) (c2DualSwap n)
        ((c2Matrix α (c2SumA α - τ) (c2SumA α - δ)
          (c2SumB α - π + δ * (τ - c2SumA α)) (n + 3 - k)).row s) := by
  ext j
  have hsymm : (c2DualSwap n).symm = c2DualSwap n := Equiv.symm_swap _ _
  rw [monomialEquiv_apply, hsymm, Matrix.row_apply, Matrix.row_apply]
  have hsub1 : n + 3 - k - 1 = n + 2 - k := by omega
  have hsub2 : n + 3 - k - 2 = n + 1 - k := by omega
  have hsub3 : n + 3 - k - 3 = n - k := by omega
  induction j using Fin.lastCases with
  | last =>
    have hsw : c2DualSwap n (Fin.last (n + 2)) = (Fin.last n).castSucc.castSucc := by
      simp [c2DualSwap]
    rw [hsw, c2ParityCheckMatrix_last]; simp [c2DualUnit, hsub1]
  | cast j₀ =>
    induction j₀ using Fin.lastCases with
    | last =>
      have hne1 : (Fin.last (n + 1)).castSucc ≠ (Fin.last n).castSucc.castSucc :=
        Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last (Fin.last n)).symm
      have hne2 : (Fin.last (n + 1)).castSucc ≠ Fin.last (n + 2) := Fin.castSucc_ne_last _
      have hsw : c2DualSwap n (Fin.last (n + 1)).castSucc = (Fin.last (n + 1)).castSucc :=
        Equiv.swap_apply_of_ne_of_ne hne1 hne2
      rw [hsw, c2ParityCheckMatrix_castSucc_last]
      simp only [c2DualUnit, Fin.lastCases_castSucc, Fin.lastCases_last, Units.val_neg,
        Units.val_one, c2Matrix_castSucc, rothLempelMatrix_last, hsub2, hsub1]
      split_ifs <;> ring
    | cast j₁ =>
      induction j₁ using Fin.lastCases with
      | last =>
        have hsw : c2DualSwap n (Fin.last n).castSucc.castSucc = Fin.last (n + 2) := by
          simp [c2DualSwap]
        rw [hsw, c2ParityCheckMatrix_castSucc_castSucc_last]
        simp only [c2DualUnit, Fin.lastCases_last, Units.val_neg, Units.val_one,
          c2Matrix_last, hsub3, hsub2, hsub1]
        split_ifs <;> ring
      | cast i =>
        have hne1 : i.castSucc.castSucc.castSucc ≠ (Fin.last n).castSucc.castSucc :=
          Fin.castSucc_inj.not.mpr (Fin.castSucc_inj.not.mpr (Fin.castSucc_ne_last i))
        have hne2 : i.castSucc.castSucc.castSucc ≠ Fin.last (n + 2) := Fin.castSucc_ne_last _
        have hsw : c2DualSwap n i.castSucc.castSucc.castSucc = i.castSucc.castSucc.castSucc :=
          Equiv.swap_apply_of_ne_of_ne hne1 hne2
        rw [hsw, c2ParityCheckMatrix_castSucc_castSucc_castSucc]
        simp [c2DualUnit, nodalWeightVec_eq_coe_grsNodalUnit hα i]

/-- **Row linear independence of `c2ParityCheckMatrix`**: when $\alpha$ is injective and $k \le n$,
the $n + 3 - k$ rows of `c2ParityCheckMatrix α δ τ π k` are linearly independent over $F$. -/
theorem linearIndependent_row_c2ParityCheckMatrix {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hkn : k ≤ n) :
    LinearIndependent F (c2ParityCheckMatrix α δ τ π k).row := by
  have hrow : (c2ParityCheckMatrix α δ τ π k).row =
      (monomialEquiv (c2DualUnit hα) (c2DualSwap n)).toLinearMap ∘
        (c2Matrix α (c2SumA α - τ) (c2SumA α - δ)
          (c2SumB α - π + δ * (τ - c2SumA α)) (n + 3 - k)).row := by
    ext s j; exact congrFun (row_c2ParityCheckMatrix_eq_monomialEquiv hα δ τ π hkn s) j
  rw [hrow]
  exact (LinearMap.linearIndependent_iff (monomialEquiv (c2DualUnit hα) (c2DualSwap n)).toLinearMap
    (LinearEquiv.ker _)).mpr (linearIndependent_row_c2Matrix hα _ _ _ (by omega))

/-- **Orthogonality relation $G_2 H^T = 0$**: for $3 \le k \le n$ and injective $\alpha$,
`c2Matrix α δ τ π k * (c2ParityCheckMatrix α δ τ π k)ᵀ = 0`. -/
theorem c2Matrix_mul_transpose_c2ParityCheckMatrix_eq_zero {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    c2Matrix α δ τ π k * (c2ParityCheckMatrix α δ τ π k)ᵀ = 0 := by
  have hn1 : 1 ≤ n := by omega
  ext r s
  rw [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  simp only [Matrix.transpose_apply, c2Matrix_castSucc, rothLempelMatrix_castSucc_castSucc,
    c2ParityCheckMatrix_castSucc_castSucc_castSucc, rothLempelMatrix_castSucc_last,
    c2ParityCheckMatrix_castSucc_castSucc_last, rothLempelMatrix_last,
    c2ParityCheckMatrix_castSucc_last, c2Matrix_last, c2ParityCheckMatrix_last]
  have hpow : (∑ i : Fin n, α i ^ (r : ℕ) * (nodalWeightVec α i * α i ^ (s : ℕ))) =
      ∑ i : Fin n, nodalWeightVec α i * α i ^ ((r : ℕ) + (s : ℕ)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
  rw [hpow]
  by_cases hr1 : (r : ℕ) = k - 1
  · by_cases hs0 : (s : ℕ) = n - k
    · have hrs : (r : ℕ) + (s : ℕ) = n - 1 := by omega
      rw [hrs, sum_nodalWeightVec_mul_pow_sub_one hα hn1]; split_ifs <;> first | omega | ring
    · by_cases hs1 : (s : ℕ) = n + 1 - k
      · have hrs : (r : ℕ) + (s : ℕ) = n := by omega
        rw [hrs, sum_nodalWeightVec_mul_pow_self hα hn1, ← c2SumA_def]
        split_ifs <;> first | omega | ring
      · by_cases hs2 : (s : ℕ) = n + 2 - k
        · have hrs : (r : ℕ) + (s : ℕ) = n + 1 := by omega
          rw [hrs, sum_nodalWeightVec_mul_pow_succ hα hn1]
          have hb : (∑ i : Fin n, α i) ^ 2 - subsetPairProdSum α Finset.univ = c2SumB α := by
            rw [c2SumB_def]; ring
          rw [hb]; split_ifs <;> first | omega | ring
        · have hlt : (r : ℕ) + (s : ℕ) < n - 1 := by omega
          rw [sum_nodalWeightVec_mul_pow_eq_zero hα hlt]; split_ifs <;> first | omega | ring
  · by_cases hr2 : (r : ℕ) = k - 2
    · by_cases hs1 : (s : ℕ) = n + 1 - k
      · have hrs : (r : ℕ) + (s : ℕ) = n - 1 := by omega
        rw [hrs, sum_nodalWeightVec_mul_pow_sub_one hα hn1]; split_ifs <;> first | omega | ring
      · by_cases hs2 : (s : ℕ) = n + 2 - k
        · have hrs : (r : ℕ) + (s : ℕ) = n := by omega
          rw [hrs, sum_nodalWeightVec_mul_pow_self hα hn1, ← c2SumA_def]
          split_ifs <;> first | omega | ring
        · have hlt : (r : ℕ) + (s : ℕ) < n - 1 := by omega
          rw [sum_nodalWeightVec_mul_pow_eq_zero hα hlt]; split_ifs <;> first | omega | ring
    · by_cases hr3 : (r : ℕ) = k - 3
      · by_cases hs2 : (s : ℕ) = n + 2 - k
        · have hrs : (r : ℕ) + (s : ℕ) = n - 1 := by omega
          rw [hrs, sum_nodalWeightVec_mul_pow_sub_one hα hn1]; split_ifs <;> first | omega | ring
        · have hlt : (r : ℕ) + (s : ℕ) < n - 1 := by omega
          rw [sum_nodalWeightVec_mul_pow_eq_zero hα hlt]; split_ifs <;> first | omega | ring
      · have hlt : (r : ℕ) + (s : ℕ) < n - 1 := by omega
        rw [sum_nodalWeightVec_mul_pow_eq_zero hα hlt]; split_ifs <;> first | omega | ring

/-- The rows of `c2ParityCheckMatrix α δ τ π k` span the Euclidean dual of `c2Code α δ τ π k`. -/
@[simp] theorem generatedBy_c2ParityCheckMatrix {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    (c2ParityCheckMatrix α δ τ π k).generatedBy =
      Submodule.euclideanDual (c2Code α δ τ π k) := by
  have hle : (c2ParityCheckMatrix α δ τ π k).generatedBy ≤
      Submodule.euclideanDual (c2Code α δ τ π k) := by
    rw [c2Code_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.generatedBy_le_checkedBy_iff]
    exact c2Matrix_mul_transpose_c2ParityCheckMatrix_eq_zero hα δ τ π hk3 hkn
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hH_dim : Module.finrank F (c2ParityCheckMatrix α δ τ π k).generatedBy = n + 3 - k := by
    have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (LinearCode.isGeneratorMatrix_def _ _ |>.mpr rfl)
      (linearIndependent_row_c2ParityCheckMatrix hα δ τ π hkn)
    rw [Fintype.card_fin] at hcard; exact hcard.symm
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (c2Code α δ τ π k)
  rw [finrank_c2Code hα δ τ π (by omega), Fintype.card_fin] at hdual_dim
  omega

/-- **Parity-check matrix theorem for $\mathcal{C}_2$**: for $3 \le k \le n$ and injective $\alpha$,
`c2ParityCheckMatrix α δ τ π k` is a parity-check matrix for `c2Code α δ τ π k`. -/
theorem isParityCheckMatrix_c2ParityCheckMatrix {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    (c2Code α δ τ π k).IsParityCheckMatrix (c2ParityCheckMatrix α δ τ π k) := by
  rw [LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    LinearCode.isGeneratorMatrix_def, generatedBy_c2ParityCheckMatrix hα δ τ π hk3 hkn]

/-- Monomial equivalence between the Euclidean dual `(c2Code α δ τ π k).euclideanDual` and the
dual-parameter code `c2Code α (a - τ) (a - δ) (b - π + δ(τ - a)) (n + 3 - k)`. -/
theorem isMonomialEquivalent_c2Code_euclideanDual {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    IsMonomialEquivalent
      (c2Code α (c2SumA α - τ) (c2SumA α - δ)
        (c2SumB α - π + δ * (τ - c2SumA α)) (n + 3 - k))
      (Submodule.euclideanDual (c2Code α δ τ π k)) := by
  rw [isMonomialEquivalent_iff, ← generatedBy_c2ParityCheckMatrix hα δ τ π hk3 hkn, c2Code_def]
  refine ⟨c2DualUnit hα, c2DualSwap n, ?_⟩
  rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact exists_congr fun s ↦ by
    rw [LinearEquiv.coe_coe, ← row_c2ParityCheckMatrix_eq_monomialEquiv hα δ τ π hkn s]

end ParityCheckMatrix

/-! ### 4. When is the dual code $\mathcal{C}_2^\perp$ AMDS? -/

section DualAMDS

/-- **Minimum-distance lower-bound criterion for $\mathcal{C}_2^\perp$**: for $3 \le k \le n$ and
injective $\alpha$, the dual code $\mathcal{C}_2^\perp$ has minimum Hamming distance at least $k$
if and only if for every $(k - 2)$-subset $J \subseteq \mathrm{Fin}\, n$,
$\tau \ne \sum_{i \in J} \alpha_i$ or
$\pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$. -/
theorem le_hammingMinDist_euclideanDual_c2Code_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    k ≤ (Submodule.euclideanDual (c2Code α δ τ π k) : Set (Fin (n + 3) → F)).hammingMinDist ↔
      ∀ J : Finset (Fin n), J.card = k - 2 →
        τ ≠ subsetSum α J ∨ π ≠ subsetSqSum α J + subsetPairProdSum α J := by
  have hmon := isMonomialEquivalent_c2Code_euclideanDual hα δ τ π hk3 hkn
  rw [← hmon.hammingMinDist_eq]
  have hsub1 : n + 3 - (n + 3 - k) = k := by omega
  have hsub2 : n + 1 - (n + 3 - k) = k - 2 := by omega
  have hiff := le_hammingMinDist_c2Code_iff_compl hα (c2SumA α - τ) (c2SumA α - δ)
    (c2SumB α - π + δ * (τ - c2SumA α)) (k := n + 3 - k) (by omega) (by omega)
  rw [hsub1, hsub2] at hiff; rw [hiff]
  refine forall₂_congr fun J _ ↦ ?_
  have h1 : c2SumA α - (c2SumA α - τ) = τ := by ring
  have h2 : c2SumB α - π + δ * (τ - c2SumA α) - c2SumB α -
      (c2SumA α - τ) * (c2SumA α - δ - c2SumA α) = -π := by ring
  rw [h1, h2, ne_comm (a := subsetSum α J), ne_eq (a := -π), neg_inj, ← ne_eq]

/-- **Column-independence criterion for $k - 1$ columns of $G_2$**: for $3 \le k \le n$ and
injective $\alpha$, every $(k - 1)$-element subset of columns of `c2Matrix α δ τ π k` is linearly
independent if and only if for every $(k - 2)$-subset $J \subseteq \mathrm{Fin}\, n$,
$\tau \ne \sum_{i \in J} \alpha_i$ or
$\pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$. -/
theorem forall_card_eq_sub_one_linearIndependent_col_c2Matrix_iff
    {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    (∀ s : Finset (Fin (n + 3)), s.card = k - 1 →
      LinearIndependent F (fun j : s ↦ (c2Matrix α δ τ π k).col j)) ↔
      ∀ J : Finset (Fin n), J.card = k - 2 →
        τ ≠ subsetSum α J ∨ π ≠ subsetSqSum α J + subsetPairProdSum α J := by
  classical
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (c2Code α δ τ π k)
  rw [finrank_c2Code hα δ τ π (by omega), Fintype.card_fin] at hdual_dim
  have hdual_bot : Submodule.euclideanDual (c2Code α δ τ π k) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdual_dim; omega
  have hH : LinearCode.IsParityCheckMatrix
      (Submodule.euclideanDual (c2Code α δ τ π k)) (c2Matrix α δ τ π k) :=
    LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp
      (isGeneratorMatrix_c2Matrix α δ τ π k)
  rw [← le_hammingMinDist_euclideanDual_c2Code_iff hα δ τ π hk3 hkn,
    LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hdual_bot hH (by omega)]
  constructor
  · intro h u hu
    have hu_le : u.card ≤ k - 1 := by omega
    obtain ⟨s, hus, hs_card⟩ := Finset.exists_superset_card_eq hu_le
      (by rw [Fintype.card_fin]; omega)
    have hli : LinearIndepOn F (c2Matrix α δ τ π k).col (s : Set (Fin (n + 3))) := h s hs_card
    exact hli.mono (Finset.coe_subset.mpr hus)
  · intro h s hs; exact h s (by omega)

/-- **Necessary and sufficient AMDS characterization of the dual code $\mathcal{C}_2^\perp$**: for
$3 \le k \le n$ and injective $\alpha$, the dual code `Submodule.euclideanDual (c2Code α δ τ π k)`
is Almost MDS if and only if every $(k - 2)$-subset $J$ satisfies
$\tau \ne \sum_{i \in J} \alpha_i$ or
$\pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$, and $\mathcal{C}_2$ is
not MDS. -/
theorem isAMDS_euclideanDual_c2Code_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    IsAMDS (Submodule.euclideanDual (c2Code α δ τ π k)) ↔
      (∀ J : Finset (Fin n), J.card = k - 2 →
        τ ≠ subsetSum α J ∨ π ≠ subsetSqSum α J + subsetPairProdSum α J) ∧
      ((∃ I : Finset (Fin n), I.card = k - 1 ∧
          (subsetSum α I = δ ∨ subsetPairProdSum α I + π = τ * subsetSum α I)) ∨
        (∃ J : Finset (Fin n), J.card = k - 2 ∧
          (subsetSum α J = τ ∨
            π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J))) := by
  have hbot : c2Code α δ τ π k ≠ ⊥ := c2Code_ne_bot hα δ τ π (by omega) (by omega)
  have hdim := finrank_c2Code hα δ τ π (k := k) (by omega)
  have htop : c2Code α δ τ π k ≠ ⊤ := by
    intro h; rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (c2Code α δ τ π k)
  rw [hdim, Fintype.card_fin] at hdual_dim
  have hdual_dim_eq :
      Module.finrank F (Submodule.euclideanDual (c2Code α δ τ π k)) = n + 3 - k := by omega
  have hdual_bot : Submodule.euclideanDual (c2Code α δ τ π k) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdual_dim; omega
  have hub := finrank_add_hammingMinDist_le_card_add_one hdual_bot
  rw [hdual_dim_eq, Fintype.card_fin] at hub
  have hamds_iff : IsAMDS (Submodule.euclideanDual (c2Code α δ τ π k)) ↔
      k ≤ (Submodule.euclideanDual (c2Code α δ τ π k) : Set (Fin (n + 3) → F)).hammingMinDist ∧
        ¬ IsMDS (c2Code α δ τ π k) := by
    rw [isAMDS_iff_of_ne_bot hdual_bot, isMDS_iff_isMDS_euclideanDual hbot htop,
      isMDS_iff_of_ne_bot hdual_bot]
    simp only [hdual_dim_eq, Fintype.card_fin]; omega
  rw [hamds_iff, le_hammingMinDist_euclideanDual_c2Code_iff hα δ τ π hk3 hkn,
    not_isMDS_c2Code_iff hα δ τ π hk3 hkn]

/-- **Sufficient condition for $\mathcal{C}_2^\perp$ being AMDS (Case 1)**: when $\alpha$ is an
$(n, k - 2, \tau)$-set and one of the remaining three MDS conditions fails. -/
theorem isAMDS_euclideanDual_c2Code_of_case1 {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hτ : IsSumAvoidingSet α (k - 2) τ)
    (hnot : (∃ I : Finset (Fin n), I.card = k - 1 ∧
        (subsetSum α I = δ ∨ subsetPairProdSum α I + π = τ * subsetSum α I)) ∨
      (∃ J : Finset (Fin n), J.card = k - 2 ∧
        π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J)) :
    IsAMDS (Submodule.euclideanDual (c2Code α δ τ π k)) := by
  rw [isAMDS_euclideanDual_c2Code_iff hα δ τ π hk3 hkn]
  refine ⟨fun J hJ ↦ Or.inl (isSumAvoidingSet_iff.mp hτ J hJ).symm, ?_⟩
  rcases hnot with hI | ⟨J, hJ, hquad⟩
  · exact Or.inl hI
  · exact Or.inr ⟨J, hJ, Or.inr hquad⟩

/-- **Sufficient condition for $\mathcal{C}_2^\perp$ being AMDS (Case 2)**: when
$\pi \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$ for all
$J \in \binom{[n]}{k-2}$ and $\mathcal{C}_2$ is not MDS. -/
theorem isAMDS_euclideanDual_c2Code_of_case2 {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hπ : ∀ J : Finset (Fin n), J.card = k - 2 →
      π ≠ subsetSqSum α J + subsetPairProdSum α J)
    (hnot : (∃ I : Finset (Fin n), I.card = k - 1 ∧
        (subsetSum α I = δ ∨ subsetPairProdSum α I + π = τ * subsetSum α I)) ∨
      (∃ J : Finset (Fin n), J.card = k - 2 ∧
        (subsetSum α J = τ ∨
          π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J))) :
    IsAMDS (Submodule.euclideanDual (c2Code α δ τ π k)) := by
  rw [isAMDS_euclideanDual_c2Code_iff hα δ τ π hk3 hkn]
  exact ⟨fun J hJ ↦ Or.inr (hπ J hJ), hnot⟩

end DualAMDS

/-! ### 5. When is $\mathcal{C}_2$ AMDS and NMDS, and counterexamples -/

section PrimalAMDSAndNMDS

/-- **Necessary and sufficient AMDS characterization of $\mathcal{C}_2$ (in terms of
$(k - 1)$-subsets $I$)**: for $3 \le k \le n$ and injective $\alpha$, `c2Code α δ τ π k` is Almost
MDS if and only if every $(k - 1)$-subset $I$ satisfies $\sum_{i \in I} \alpha_i \ne \delta$ or
$\sum_{i < j \in I} \alpha_i \alpha_j + \pi \ne \tau \sum_{i \in I} \alpha_i$, and $\mathcal{C}_2$
is not MDS. -/
theorem isAMDS_c2Code_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    IsAMDS (c2Code α δ τ π k) ↔
      (∀ I : Finset (Fin n), I.card = k - 1 →
        subsetSum α I ≠ δ ∨ subsetPairProdSum α I + π ≠ τ * subsetSum α I) ∧
      ((∃ I : Finset (Fin n), I.card = k - 1 ∧
          (subsetSum α I = δ ∨ subsetPairProdSum α I + π = τ * subsetSum α I)) ∨
        (∃ J : Finset (Fin n), J.card = k - 2 ∧
          (subsetSum α J = τ ∨
            π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J))) := by
  have hbot : c2Code α δ τ π k ≠ ⊥ := c2Code_ne_bot hα δ τ π (by omega) (by omega)
  have hdim := finrank_c2Code hα δ τ π (k := k) (by omega)
  have hub := finrank_add_hammingMinDist_le_card_add_one hbot
  rw [hdim, Fintype.card_fin] at hub
  have hamds_iff : IsAMDS (c2Code α δ τ π k) ↔
      n + 3 - k ≤ (c2Code α δ τ π k : Set (Fin (n + 3) → F)).hammingMinDist ∧
        ¬ IsMDS (c2Code α δ τ π k) := by
    rw [isAMDS_iff_of_ne_bot hbot, isMDS_iff_of_ne_bot hbot]
    simp only [hdim, Fintype.card_fin]; omega
  rw [hamds_iff, le_hammingMinDist_c2Code_iff hα δ τ π hk3 hkn,
    not_isMDS_c2Code_iff hα δ τ π hk3 hkn]

/-- **Necessary and sufficient AMDS characterization of $\mathcal{C}_2$ (in terms of
$(n + 1 - k)$-subsets $J = I^c$)**: for $3 \le k \le n$ and injective $\alpha$, `c2Code α δ τ π k`
is Almost MDS if and only if every $(n + 1 - k)$-subset $J$ satisfies
$\sum_{i \in J} \alpha_i \ne a - \delta$ or
$\pi - b - \delta(\tau - a) \ne -\left(\sum_{i \in J} \alpha_i^2 +
\sum_{i < j \in J} \alpha_i \alpha_j\right)$, and $\mathcal{C}_2$ is not MDS. -/
theorem isAMDS_c2Code_iff_compl {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) :
    IsAMDS (c2Code α δ τ π k) ↔
      (∀ J : Finset (Fin n), J.card = n + 1 - k →
        subsetSum α J ≠ c2SumA α - δ ∨
          π - c2SumB α - δ * (τ - c2SumA α) ≠
            -(subsetSqSum α J + subsetPairProdSum α J)) ∧
      ((∃ I : Finset (Fin n), I.card = k - 1 ∧
          (subsetSum α I = δ ∨ subsetPairProdSum α I + π = τ * subsetSum α I)) ∨
        (∃ J : Finset (Fin n), J.card = k - 2 ∧
          (subsetSum α J = τ ∨
            π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J))) := by
  rw [isAMDS_c2Code_iff hα δ τ π hk3 hkn, ← le_hammingMinDist_c2Code_iff hα δ τ π hk3 hkn,
    le_hammingMinDist_c2Code_iff_compl hα δ τ π hk3 hkn]

/-- **Sufficient condition for $\mathcal{C}_2$ being AMDS (Case 1)**: when $\alpha$ is an
$(n, k - 1, \delta)$-set and one of the remaining three MDS conditions fails. -/
theorem isAMDS_c2Code_of_case1 {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hδ : IsSumAvoidingSet α (k - 1) δ)
    (hnot : (∃ I : Finset (Fin n), I.card = k - 1 ∧
        subsetPairProdSum α I + π = τ * subsetSum α I) ∨
      (∃ J : Finset (Fin n), J.card = k - 2 ∧
        (subsetSum α J = τ ∨
          π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J))) :
    IsAMDS (c2Code α δ τ π k) := by
  rw [isAMDS_c2Code_iff hα δ τ π hk3 hkn]
  refine ⟨fun I hI ↦ Or.inl (isSumAvoidingSet_iff.mp hδ I hI), ?_⟩
  rcases hnot with ⟨I, hI, hpair⟩ | hJ
  · exact Or.inl ⟨I, hI, Or.inr hpair⟩
  · exact Or.inr hJ

/-- **Sign-repaired sufficient condition for $\mathcal{C}_2$ being AMDS (Case 2)**: when
$\pi - b - \delta(\tau - a) \ne -\left(\sum_{i \in J} \alpha_i^2 +
\sum_{i < j \in J} \alpha_i \alpha_j\right)$ for all $J \in \binom{[n]}{n+1-k}$ and $\mathcal{C}_2$
is not MDS. -/
theorem isAMDS_c2Code_of_case2_repaired {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hquad : ∀ J : Finset (Fin n), J.card = n + 1 - k →
      π - c2SumB α - δ * (τ - c2SumA α) ≠
        -(subsetSqSum α J + subsetPairProdSum α J))
    (hnot : (∃ I : Finset (Fin n), I.card = k - 1 ∧
        (subsetSum α I = δ ∨ subsetPairProdSum α I + π = τ * subsetSum α I)) ∨
      (∃ J : Finset (Fin n), J.card = k - 2 ∧
        (subsetSum α J = τ ∨
          π + δ * subsetSum α J = τ * δ + subsetSqSum α J + subsetPairProdSum α J))) :
    IsAMDS (c2Code α δ τ π k) := by
  rw [isAMDS_c2Code_iff_compl hα δ τ π hk3 hkn]
  exact ⟨fun J hJ ↦ Or.inr (hquad J hJ), hnot⟩

/-- **Near MDS characterization of $\mathcal{C}_2$**: when $\alpha$ is both an
$(n, k - 1, \delta)$-set and an $(n, k - 2, \tau)$-set, `c2Code α δ τ π k` is Near MDS if and only
if there exists $I \in \binom{[n]}{k-1}$ with
$\sum_{i < j \in I} \alpha_i \alpha_j + \pi = \tau \sum_{i \in I} \alpha_i$ or there exists
$I \in \binom{[n]}{k-2}$ with
$\pi + \delta \sum_{i \in I} \alpha_i = \tau \delta + \sum_{i \in I} \alpha_i^2 +
\sum_{i < j \in I} \alpha_i \alpha_j$. -/
theorem isNMDS_c2Code_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (δ τ π : F) {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (hδ : IsSumAvoidingSet α (k - 1) δ) (hτ : IsSumAvoidingSet α (k - 2) τ) :
    IsNMDS (c2Code α δ τ π k) ↔
      (∃ I : Finset (Fin n), I.card = k - 1 ∧
        subsetPairProdSum α I + π = τ * subsetSum α I) ∨
      (∃ I : Finset (Fin n), I.card = k - 2 ∧
        π + δ * subsetSum α I = τ * δ + subsetSqSum α I + subsetPairProdSum α I) := by
  rw [isNMDS_def, isAMDS_c2Code_iff hα δ τ π hk3 hkn,
    isAMDS_euclideanDual_c2Code_iff hα δ τ π hk3 hkn]
  have h1 : ∀ I : Finset (Fin n), I.card = k - 1 →
      subsetSum α I ≠ δ ∨ subsetPairProdSum α I + π ≠ τ * subsetSum α I :=
    fun I hI ↦ Or.inl (isSumAvoidingSet_iff.mp hδ I hI)
  have h2 : ∀ J : Finset (Fin n), J.card = k - 2 →
      τ ≠ subsetSum α J ∨ π ≠ subsetSqSum α J + subsetPairProdSum α J :=
    fun J hJ ↦ Or.inl (isSumAvoidingSet_iff.mp hτ J hJ).symm
  constructor
  · rintro ⟨⟨-, (⟨I, hI, hIsum | hIpair⟩ | ⟨J, hJ, hJsum | hJquad⟩)⟩, -⟩
    · exact False.elim (isSumAvoidingSet_iff.mp hδ I hI hIsum)
    · exact Or.inl ⟨I, hI, hIpair⟩
    · exact False.elim (isSumAvoidingSet_iff.mp hτ J hJ hJsum)
    · exact Or.inr ⟨J, hJ, hJquad⟩
  · rintro (⟨I, hI, hIpair⟩ | ⟨J, hJ, hJquad⟩)
    · exact ⟨⟨h1, Or.inl ⟨I, hI, Or.inr hIpair⟩⟩, ⟨h2, Or.inl ⟨I, hI, Or.inr hIpair⟩⟩⟩
    · exact ⟨⟨h1, Or.inr ⟨J, hJ, Or.inr hJquad⟩⟩, ⟨h2, Or.inr ⟨J, hJ, Or.inr hJquad⟩⟩⟩

local instance instFactPrimeFiveNearMDS : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance instFactPrimeSevenNearMDS : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Counterexample to quantifier distribution in the dual AMDS statement**: over $\mathbb{F}_5$
with $k = 3, n = 4$ ($4 \le k + 1 \le n \le q$), $\boldsymbol{\alpha} = (0, 1, 2, 3)$, and
$(\delta, \tau, \pi) = (0, 1, 4)$, the dual code $\mathcal{C}_2^\perp$ is AMDS, yet neither Case (1)
nor Case (2) holds because $\alpha_1 = 1 = \tau$ and $\alpha_2^2 = 4 = \pi$. -/
theorem counterexample_thm8_dual_amds :
    let α : Fin 4 → ZMod 5 := fun i ↦ (i.1 : ZMod 5)
    Function.Injective α ∧
      IsAMDS (Submodule.euclideanDual (c2Code α 0 1 4 3)) ∧
      ¬ IsSumAvoidingSet α 1 1 ∧
      ¬ (∀ J : Finset (Fin 4), J.card = 1 →
        (4 : ZMod 5) ≠ subsetSqSum α J + subsetPairProdSum α J) := by
  intro α
  have hα : Function.Injective α := by decide
  refine ⟨hα, ?_, ?_, ?_⟩
  · rw [isAMDS_euclideanDual_c2Code_iff hα 0 1 4 (k := 3) (by omega) (by omega)]
    simp only [subsetSum_def, subsetSqSum_def, subsetPairProdSum_def]
    decide
  · rw [isSumAvoidingSet_iff]
    simp only [subsetSum_def]
    decide
  · simp only [subsetSqSum_def, subsetPairProdSum_def]
    decide

/-- **False-negative counterexample to the printed primal AMDS statement**: over $\mathbb{F}_5$
with $k = 3, n = 4$ ($4 \le k + 1 \le n \le q$), $\boldsymbol{\alpha} = (0, 1, 2, 3)$, and
$(\delta, \tau, \pi) = (1, 0, 3)$, the code $\mathcal{C}_2$ is AMDS, yet both Case (1)
(`IsSumAvoidingSet α 2 1`, failing at $I = \{0, 1\}$) and Case (2)
($\pi - b - \delta(\tau - a) \ne \sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$,
failing at $J = \{2, 3\}$) fail. -/
theorem counterexample_thm10_amds_false_negative :
    let α : Fin 4 → ZMod 5 := fun i ↦ (i.1 : ZMod 5)
    Function.Injective α ∧
      IsAMDS (c2Code α 1 0 3 3) ∧
      ¬ IsSumAvoidingSet α 2 1 ∧
      ¬ (∀ J : Finset (Fin 4), J.card = 2 →
        (3 : ZMod 5) - c2SumB α - 1 * (0 - c2SumA α) ≠
          subsetSqSum α J + subsetPairProdSum α J) := by
  intro α
  have hα : Function.Injective α := by decide
  refine ⟨hα, ?_, ?_, ?_⟩
  · rw [isAMDS_c2Code_iff hα 1 0 3 (k := 3) (by omega) (by omega)]
    simp only [subsetSum_def, subsetSqSum_def, subsetPairProdSum_def]
    decide
  · rw [isSumAvoidingSet_iff]
    simp only [subsetSum_def]
    decide
  · simp only [c2SumA_def, c2SumB_def, subsetSqSum_def, subsetPairProdSum_def]
    decide

/-- **False-positive counterexample to the printed primal AMDS Case (2)**: over $\mathbb{F}_7$
with $k = 3, n = 4$ ($4 \le k + 1 \le n \le q$), $\boldsymbol{\alpha} = (0, 1, 2, 3)$, and
$(\delta, \tau, \pi) = (4, 0, 4)$, the printed Case (2) hypothesis holds (since
$\pi - b - \delta(\tau - a) = 3$ is never attained by
$\sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j$ on $2$-subsets $J$, and
$\alpha_1 + \alpha_3 = 4 = \delta$), yet $\mathcal{C}_2$ is **not** AMDS (at $J = \{0, 2\}$,
$-\left(\sum_{i \in J} \alpha_i^2 + \sum_{i < j \in J} \alpha_i \alpha_j\right) = -4 = 3$, giving
minimum distance $3 < 4 = n + 3 - k$). -/
theorem counterexample_thm10_amds_false_positive :
    let α : Fin 4 → ZMod 7 := fun i ↦ (i.1 : ZMod 7)
    Function.Injective α ∧
      (∀ J : Finset (Fin 4), J.card = 2 →
        (4 : ZMod 7) - c2SumB α - 4 * (0 - c2SumA α) ≠
          subsetSqSum α J + subsetPairProdSum α J) ∧
      (∃ I : Finset (Fin 4), I.card = 2 ∧ subsetSum α I = 4) ∧
      ¬ IsAMDS (c2Code α 4 0 4 3) := by
  intro α
  have hα : Function.Injective α := by decide
  refine ⟨hα, ?_, ?_, ?_⟩
  · simp only [c2SumA_def, c2SumB_def, subsetSqSum_def, subsetPairProdSum_def]
    decide
  · simp only [subsetSum_def]
    decide
  · rw [isAMDS_c2Code_iff hα 4 0 4 (k := 3) (by omega) (by omega)]
    simp only [subsetSum_def, subsetSqSum_def, subsetPairProdSum_def]
    decide

/-- **Intended-domain non-vacuity witness for the Near MDS characterization**: over $\mathbb{F}_7$
with $k = 3, n = 4$ ($4 \le k + 1 \le n \le q$), $\boldsymbol{\alpha} = (0, 1, 2, 3)$, and
$(\delta, \tau, \pi) = (6, 4, 4)$, the locus $\boldsymbol{\alpha}$ is both a $(4, 2, 6)$-set and a
$(4, 1, 4)$-set, and $\mathcal{C}_2$ is Near MDS. -/
theorem isNMDS_c2Code_zmod_seven_witness :
    let α : Fin 4 → ZMod 7 := fun i ↦ (i.1 : ZMod 7)
    Function.Injective α ∧
      IsSumAvoidingSet α 2 6 ∧
      IsSumAvoidingSet α 1 4 ∧
      IsNMDS (c2Code α 6 4 4 3) := by
  intro α
  have hα : Function.Injective α := by decide
  have hδ : IsSumAvoidingSet α 2 6 := by
    rw [isSumAvoidingSet_iff]; simp only [subsetSum_def]; decide
  have hτ : IsSumAvoidingSet α 1 4 := by
    rw [isSumAvoidingSet_iff]; simp only [subsetSum_def]; decide
  refine ⟨hα, hδ, hτ, ?_⟩
  rw [isNMDS_c2Code_iff hα 6 4 4 (k := 3) (by omega) (by omega) hδ hτ]
  simp only [subsetSum_def, subsetSqSum_def, subsetPairProdSum_def]
  decide

end PrimalAMDSAndNMDS

end Papers.arxiv_2401_03391
