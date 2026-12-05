module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge and Zixiang Xu and Chi Hoi Yip
   and Shengtong Zhang and Xiaochen Zhao, "The Frankl-Pach upper bound is not tight for any
   uniformity", arXiv:2412.11901 (v2), https://arxiv.org/abs/2412.11901 (DOI:
   https://doi.org/10.1016/j.jcta.2025.106078). Original paper copyright (c) 2024-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Polynomial Families, VC-Dimension Preliminaries, and Triangular Independence

Foundational VC-dimension preliminaries, the general triangular linear-independence criterion,
characteristic vectors on the Boolean cube, and the multilinear polynomial families underlying
Gennian Ge, Zixiang Xu, Chi Hoi Yip, Shengtong Zhang, and Xiaochen Zhao's paper
*The Frankl-Pach upper bound is not tight for any uniformity*
(`JCTA_RevisionV1.tex`).

## Main declarations

* `shatters_iff_forall_subset_exists_inter_eq`, `isGreatest_card_shatters_vcDim`,
  `not_isGreatest_card_shatters_vcDim_empty`,
  `exists_nonempty_vcDim_eq_two_and_isGreatest`: bridge between `Finset.Shatters` and the
  subset-intersection formulation `∀ S' ⊆ S, ∃ F ∈ ℱ, F ∩ S = S'`, greatest-cardinality
  characterization of `Finset.vcDim` for nonempty families, sharpness of `ℱ.Nonempty` on `∅`, and
  a `[Nontrivial]` positive witness of VC-dimension `2`.
* `card_le_sum_choose_of_vcDim_le`, `vcDim_and_card_powersetCardLe_univ`: the
  Sauer–Shelah upper bound `#ℱ ≤ ∑ i ∈ range (d + 1), (Fintype.card α).choose i` under
  `ℱ.vcDim ≤ d` and its sharpness on the Hamming ball `Finset.powersetCardLe d univ`.
* `linearIndependent_pi_of_eval_triangular`, `linearIndependent_mvPolynomial_of_eval_triangular`,
  `exists_linearIndependent_eval_triangular_fin_two`: triangular evaluation criterion
  for linear independence over arbitrary integral domains and linearly ordered index types (without
  finiteness assumptions), together with a concrete witness in `MvPolynomial (Fin 2) ℝ`.
* `charVec`, `evalCharVecLinearMap`,
  `evalCharVecLinearMap_mem_multilinearSubmodule_of_totalDegree_le`: `0`-`1` characteristic
  vectors `α → R`, the linear Boolean-cube evaluation map
  `MvPolynomial α R →ₗ[R] (Finset α → R)`, and the general degree-`d` image bound into
  `Finset.multilinearSubmodule K α d`.
* `setMonomialMvPoly`, `forbiddenMvPoly`, `degDropMvPoly`,
  `evalCharVecLinearMap_degDropMvPoly_eq_squarefree`, `card_filter_card_lt_eq_sum_choose`: the
  monomial polynomial `∏ j ∈ G, X j`, the forbidden-intersection polynomial
  `(∏ j ∈ B, X j) * (∏ j ∈ A \ B, (X j - 1)) - ∏ j ∈ A, X j` (unifying both Section 2's `f_{F_i}`
  and Section 3's `y_{Y, Z}`), and the degree-drop polynomial `(∑ j, X j - d - 1) * ∏ j ∈ H, X j`
  indexed by `#H < d` (together with its Boolean-cube equivalence to the squarefree expression in
  `JCTA_RevisionV1.tex`), with complete evaluation, total-degree, and `Finset.multilinearSubmodule`
  membership APIs.
* `finrank_restrictTotalDegree_fin_two_two`,
  `sum_choose_lt_finrank_restrictTotalDegree_fin_two`,
  `degDropMvPoly_notMem_restrictDegree_one_fin_three`: dimension and degree comparisons illustrating
  why `degDropMvPoly` is evaluated in `Finset.multilinearSubmodule` via `evalCharVecLinearMap`.

## Source correspondence

From `JCTA_RevisionV1.tex`:

- Definition 1.1 (lines 134–136): `shatters_iff_forall_subset_exists_inter_eq`,
  `isGreatest_card_shatters_vcDim`, `not_isGreatest_card_shatters_vcDim_empty`,
  `exists_nonempty_vcDim_eq_two_and_isGreatest`.
- Lemma 1.2 and Hamming-ball sharpness (lines 139–143):
  `card_le_sum_choose_of_vcDim_le`, `vcDim_and_card_powersetCardLe_univ`.
- Lemma 2.1 (lines 167–169): `linearIndependent_pi_of_eval_triangular`,
  `linearIndependent_mvPolynomial_of_eval_triangular`,
  `exists_linearIndependent_eval_triangular_fin_two`.
- Notations and polynomial families (lines 162, 180–183, 213–217): `charVec`,
  `charVec_def`, `charVec_apply`, `charVec_apply_of_mem`,
  `charVec_apply_of_notMem`, `charVec_injective`, `sum_charVec_univ`,
  `evalCharVecLinearMap`, `evalCharVecLinearMap_def`,
  `evalCharVecLinearMap_apply`,
  `evalCharVecLinearMap_mem_multilinearSubmodule_of_totalDegree_le`,
  `setMonomialMvPoly`, `setMonomialMvPoly_def`,
  `eval_charVec_setMonomialMvPoly`, `evalCharVecLinearMap_setMonomialMvPoly`,
  `totalDegree_setMonomialMvPoly_le`,
  `evalCharVecLinearMap_setMonomialMvPoly_mem_multilinearSubmodule`,
  `forbiddenMvPoly`, `forbiddenMvPoly_def`,
  `eval_charVec_forbiddenMvPoly_of_subset`, `eval_charVec_forbiddenMvPoly_self`,
  `eval_charVec_forbiddenMvPoly_of_not_subset`,
  `eval_charVec_forbiddenMvPoly_of_card_eq_of_ne`,
  `totalDegree_forbiddenMvPoly_le`,
  `evalCharVecLinearMap_forbiddenMvPoly_mem_multilinearSubmodule`,
  `degDropMvPoly`, `degDropMvPoly_def`, `eval_charVec_degDropMvPoly`,
  `eval_charVec_degDropMvPoly_self`, `eval_charVec_degDropMvPoly_of_card_eq`,
  `totalDegree_degDropMvPoly_le`,
  `evalCharVecLinearMap_degDropMvPoly_mem_multilinearSubmodule`,
  `evalCharVecLinearMap_degDropMvPoly_eq_squarefree`,
  `card_filter_card_lt_eq_sum_choose`.
- Multilinear space `V_{n, d}` dimension comparisons (lines 162, 181, 206):
  `finrank_restrictTotalDegree_fin_two_two`,
  `sum_choose_lt_finrank_restrictTotalDegree_fin_two`,
  `degDropMvPoly_notMem_restrictDegree_one_fin_three`.
-/

@[expose] public section

namespace Papers.arxiv_2412_11901

open Finset

/-! ### VC-dimension and Sauer–Shelah preliminaries -/

section VCDim

variable {α : Type*} [DecidableEq α]

/-- A finite set family `ℱ` shatters `S` if and only if for every subset `S' ⊆ S`, there exists
`F ∈ ℱ` such that `F ∩ S = S'`. -/
theorem shatters_iff_forall_subset_exists_inter_eq {ℱ : Finset (Finset α)} {S : Finset α} :
    ℱ.Shatters S ↔ ∀ S' ⊆ S, ∃ F ∈ ℱ, F ∩ S = S' := by
  refine ⟨fun h S' hS' ↦ ?_, fun h S' hS' ↦ ?_⟩
  · obtain ⟨F, hF, hSF⟩ := h hS'
    exact ⟨F, hF, inter_comm S F ▸ hSF⟩
  · obtain ⟨F, hF, hFS⟩ := h S' hS'
    exact ⟨F, hF, inter_comm F S ▸ hFS⟩

/-- For any nonempty finite set family `ℱ`, `ℱ.vcDim` is the greatest cardinality `#S` among
subsets `S` satisfying `∀ S' ⊆ S, ∃ F ∈ ℱ, F ∩ S = S'`. -/
theorem isGreatest_card_shatters_vcDim {ℱ : Finset (Finset α)} (hℱ : ℱ.Nonempty) :
    IsGreatest {k : ℕ | ∃ S : Finset α, (∀ S' ⊆ S, ∃ F ∈ ℱ, F ∩ S = S') ∧ #S = k} ℱ.vcDim := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hcard, hS⟩ := exists_shatters_card_eq_vcDim hℱ
    exact ⟨S, shatters_iff_forall_subset_exists_inter_eq.mp hS, hcard⟩
  · rintro k ⟨S, hS, rfl⟩
    exact (shatters_iff_forall_subset_exists_inter_eq.mpr hS).card_le_vcDim

/-- Sharpness of `ℱ.Nonempty` in `isGreatest_card_shatters_vcDim`: the empty family has
totalized `∅.vcDim = 0`, whereas the set of cardinalities of sets shattered by `∅` is empty, so
`IsGreatest` fails. -/
theorem not_isGreatest_card_shatters_vcDim_empty :
    (∅ : Finset (Finset α)).vcDim = 0 ∧
      {k : ℕ | ∃ S : Finset α,
        (∀ S' ⊆ S, ∃ F ∈ (∅ : Finset (Finset α)), F ∩ S = S') ∧ #S = k} = ∅ ∧
      ¬ IsGreatest {k : ℕ | ∃ S : Finset α,
        (∀ S' ⊆ S, ∃ F ∈ (∅ : Finset (Finset α)), F ∩ S = S') ∧ #S = k}
        (∅ : Finset (Finset α)).vcDim := by
  refine ⟨vcDim_empty, ?_, ?_⟩
  · ext k
    simp only [Set.mem_ofPred_eq, notMem_empty, false_and, exists_false, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    intro S hS
    exact False.elim (hS ∅ (empty_subset S))
  · rintro ⟨⟨S, hS, _⟩, _⟩
    obtain ⟨F, hF, _⟩ := hS ∅ (empty_subset S)
    exact notMem_empty F hF

/-- Non-vacuous positive witness on any `[Nontrivial α]` ground type: there exists a nonempty set
family `ℱ` of exact VC-dimension `2` attaining `IsGreatest` on shattered-set cardinalities. -/
theorem exists_nonempty_vcDim_eq_two_and_isGreatest [Nontrivial α] :
    ∃ ℱ : Finset (Finset α), ℱ.Nonempty ∧ ℱ.vcDim = 2 ∧
      IsGreatest {k : ℕ | ∃ S : Finset α, (∀ S' ⊆ S, ∃ F ∈ ℱ, F ∩ S = S') ∧ #S = k} ℱ.vcDim := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let X : Finset α := {x, y}
  refine ⟨powersetCardLe 2 X, powersetCardLe_nonempty 2 X, ?_,
    isGreatest_card_shatters_vcDim (powersetCardLe_nonempty 2 X)⟩
  rw [vcDim_powersetCardLe, card_pair hxy, min_self]

/-- **Sauer–Shelah Lemma**: on a finite ground type `α`, every set family `ℱ` of VC-dimension at
most `d` has cardinality at most `∑ i ∈ range (d + 1), (Fintype.card α).choose i`. -/
theorem card_le_sum_choose_of_vcDim_le [Fintype α] {ℱ : Finset (Finset α)} {d : ℕ}
    (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ ∑ i ∈ range (d + 1), (Fintype.card α).choose i := by
  simpa only [trace_univ, card_univ, Nat.range_succ_eq_Iic] using
    card_trace_le_sum_of_vcDim_le hvc (univ : Finset α)

/-- Sharpness of the Sauer–Shelah bound: for `d ≤ Fintype.card α`, the Hamming ball
`powersetCardLe d univ` of radius `d` has exact VC-dimension `d` and cardinality
`∑ i ∈ range (d + 1), (Fintype.card α).choose i`. -/
theorem vcDim_and_card_powersetCardLe_univ [Fintype α] {d : ℕ} (hd : d ≤ Fintype.card α) :
    (powersetCardLe d (univ : Finset α)).vcDim = d ∧
      #(powersetCardLe d (univ : Finset α)) =
        ∑ i ∈ range (d + 1), (Fintype.card α).choose i := by
  refine ⟨?_, ?_⟩
  · rw [vcDim_powersetCardLe, card_univ, min_eq_left hd]
  · rw [card_powersetCardLe, card_univ]

end VCDim

/-! ### Triangular linear-independence criterion -/

section TriangularCriterion

/-- **Triangular Linear Independence Criterion (Function Space)**: over an integral domain `R` and
a linearly ordered index type `ι` (not necessarily finite), if `f : ι → X → R` and points
`v : ι → X` satisfy `f i (v i) ≠ 0` for all `i` and `f i (v j) = 0` whenever `j < i`, then `f` is
`R`-linearly independent. -/
theorem linearIndependent_pi_of_eval_triangular {R ι X : Type*} [CommRing R] [IsDomain R]
    [LinearOrder ι] {f : ι → X → R} {v : ι → X} (hdiag : ∀ i, f i (v i) ≠ 0)
    (htri : ∀ i j, j < i → f i (v j) = 0) :
    LinearIndependent R f := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl0
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
  let j := l.support.min' hsupp
  have hj_mem : j ∈ l.support := Finset.min'_mem l.support hsupp
  have hlj : l j ≠ 0 := Finsupp.mem_support_iff.mp hj_mem
  have heval : (Finsupp.linearCombination R f l) (v j) = 0 := by
    rw [hl, Pi.zero_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Finset.sum_eq_single j] at heval
  · simp only [Pi.smul_apply, smul_eq_mul] at heval
    exact (mul_eq_zero.mp heval).elim hlj (hdiag j)
  · intro i hi hij
    simp only [Pi.smul_apply, smul_eq_mul]
    have hji : j < i := lt_of_le_of_ne (Finset.min'_le l.support i hi) hij.symm
    rw [htri i j hji, mul_zero]
  · intro hj_notMem
    exact (hj_notMem hj_mem).elim

/-- **Triangular Linear Independence Criterion for Multivariate Polynomials**: over an integral
domain `R` and a linearly ordered index type `ι` (not necessarily finite), if polynomials
`f : ι → MvPolynomial σ R` and evaluation points `v : ι → σ → R` satisfy
`MvPolynomial.eval (v i) (f i) ≠ 0` for all `i` and `MvPolynomial.eval (v j) (f i) = 0` whenever
`j < i`, then `f` is `R`-linearly independent. -/
theorem linearIndependent_mvPolynomial_of_eval_triangular {R ι σ : Type*} [CommRing R] [IsDomain R]
    [LinearOrder ι] {f : ι → MvPolynomial σ R} {v : ι → σ → R}
    (hdiag : ∀ i, MvPolynomial.eval (v i) (f i) ≠ 0)
    (htri : ∀ i j, j < i → MvPolynomial.eval (v j) (f i) = 0) :
    LinearIndependent R f := by
  let evalMap : MvPolynomial σ R →ₗ[R] ((σ → R) → R) :=
    { toFun := fun p x ↦ MvPolynomial.eval x p
      map_add' := fun p q ↦ by ext x; simp
      map_smul' := fun c p ↦ by ext x; simp [MvPolynomial.smul_eq_C_mul] }
  have hli : LinearIndependent R (evalMap ∘ f) :=
    linearIndependent_pi_of_eval_triangular hdiag htri
  exact LinearIndependent.of_comp evalMap hli

/-- Non-vacuous witness on `MvPolynomial (Fin 2) ℝ`: the three polynomials `1, X 0, X 1` and three
evaluation points `(0, 0), (1, 0), (0, 1)` satisfy the strict lower-triangular evaluation hypotheses
and hence are `ℝ`-linearly independent. -/
theorem exists_linearIndependent_eval_triangular_fin_two :
    ∃ (f : Fin 3 → MvPolynomial (Fin 2) ℝ) (v : Fin 3 → Fin 2 → ℝ),
      (∀ i, MvPolynomial.eval (v i) (f i) ≠ 0) ∧
      (∀ i j, j < i → MvPolynomial.eval (v j) (f i) = 0) ∧
      LinearIndependent ℝ f := by
  let f : Fin 3 → MvPolynomial (Fin 2) ℝ := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
  let v : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
  have hdiag : ∀ i, MvPolynomial.eval (v i) (f i) ≠ 0 := by
    intro i
    fin_cases i <;> simp [f, v]
  have htri : ∀ i j, j < i → MvPolynomial.eval (v j) (f i) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, v]
  exact ⟨f, v, hdiag, htri, linearIndependent_mvPolynomial_of_eval_triangular hdiag htri⟩

end TriangularCriterion

/-! ### Characteristic vectors and multilinear polynomial families -/

section CharVec

variable {α : Type*}

/-- The `0`-`1` characteristic vector `α → R` of a finite subset `A : Finset α`, sending `j ∈ A` to
`1` and `j ∉ A` to `0`. -/
def charVec (R : Type*) [Zero R] [One R] [DecidableEq α] (A : Finset α) : α → R :=
  fun j ↦ if j ∈ A then 1 else 0

/-- Definitional unfolding of `charVec`. -/
theorem charVec_def (R : Type*) [Zero R] [One R] [DecidableEq α] (A : Finset α) :
    charVec R A = fun j ↦ if j ∈ A then 1 else 0 :=
  rfl

/-- Coordinate evaluation of `charVec`. -/
@[simp, grind =]
theorem charVec_apply (R : Type*) [Zero R] [One R] [DecidableEq α] (A : Finset α) (j : α) :
    charVec R A j = if j ∈ A then 1 else 0 :=
  rfl

/-- Evaluating `charVec R A` at a member `j ∈ A` yields `1`. -/
theorem charVec_apply_of_mem {R : Type*} [Zero R] [One R] [DecidableEq α] {A : Finset α} {j : α}
    (hj : j ∈ A) :
    charVec R A j = 1 :=
  ite_eq_left hj

/-- Evaluating `charVec R A` at a non-member `j ∉ A` yields `0`. -/
theorem charVec_apply_of_notMem {R : Type*} [Zero R] [One R] [DecidableEq α] {A : Finset α}
    {j : α} (hj : j ∉ A) :
    charVec R A j = 0 :=
  ite_eq_right hj

/-- Whenever `(1 : R) ≠ 0`, the characteristic-vector map `charVec R : Finset α → (α → R)` is
injective. -/
theorem charVec_injective (R : Type*) [Zero R] [One R] [NeZero (1 : R)] [DecidableEq α] :
    Function.Injective (charVec R (α := α)) := by
  intro A B hAB
  ext j
  have hj := congr_fun hAB j
  simp only [charVec_apply] at hj
  by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B
  · simp [hjA, hjB]
  · simp only [hjA, hjB, ↓reduceIte] at hj
    exact (one_ne_zero hj).elim
  · simp only [hjA, hjB, ↓reduceIte] at hj
    exact (one_ne_zero hj.symm).elim
  · simp [hjA, hjB]

/-- Summing the coordinates of `charVec R A` over a finite ground type `α` yields `(#A : R)`. -/
theorem sum_charVec_univ (R : Type*) [AddCommMonoidWithOne R] [Fintype α] [DecidableEq α]
    (A : Finset α) :
    ∑ j : α, charVec R A j = (#A : R) := by
  simp only [charVec_apply, sum_boole, filter_mem_eq_inter, univ_inter]

end CharVec

section EvalCharVecLinearMap

/-- The `R`-linear evaluation map `MvPolynomial α R →ₗ[R] (Finset α → R)` sending a multivariate
polynomial `p` to its Boolean-cube evaluation function `fun S ↦ MvPolynomial.eval (charVec R S) p`
on characteristic vectors. -/
noncomputable def evalCharVecLinearMap (R α : Type*) [CommSemiring R] [DecidableEq α] :
    MvPolynomial α R →ₗ[R] (Finset α → R) where
  toFun p S := MvPolynomial.eval (charVec R S) p
  map_add' p q := by ext S; simp
  map_smul' c p := by ext S; simp [MvPolynomial.smul_eq_C_mul]

/-- Definitional unfolding of `evalCharVecLinearMap` on a polynomial `p`. -/
theorem evalCharVecLinearMap_def (R α : Type*) [CommSemiring R] [DecidableEq α]
    (p : MvPolynomial α R) :
    evalCharVecLinearMap R α p = fun S ↦ MvPolynomial.eval (charVec R S) p :=
  rfl

/-- Pointwise evaluation of `evalCharVecLinearMap` at a finite subset `S`. -/
@[simp, grind =]
theorem evalCharVecLinearMap_apply {R α : Type*} [CommSemiring R] [DecidableEq α]
    (p : MvPolynomial α R) (S : Finset α) :
    evalCharVecLinearMap R α p S = MvPolynomial.eval (charVec R S) p :=
  rfl

private lemma evalCharVecLinearMap_monomial_one {R α : Type*} [CommSemiring R] [DecidableEq α]
    (m : α →₀ ℕ) :
    evalCharVecLinearMap R α (MvPolynomial.monomial m 1) = subsetMonomial R m.support := by
  ext S
  rw [evalCharVecLinearMap_apply, MvPolynomial.eval_monomial, one_mul, Finsupp.prod,
    subsetMonomial_apply]
  by_cases hsub : m.support ⊆ S
  · rw [ite_eq_left hsub]
    refine prod_eq_one fun j hj ↦ ?_
    rw [charVec_apply_of_mem (hsub hj), one_pow]
  · rw [ite_eq_right hsub]
    obtain ⟨j, hj_supp, hjS⟩ := not_subset.mp hsub
    refine prod_eq_zero hj_supp ?_
    rw [charVec_apply_of_notMem hjS, zero_pow (Finsupp.mem_support_iff.mp hj_supp)]

/-- Over any field `K` and finite ground type `α`, if `p : MvPolynomial α K` has total degree at
most `d`, then its Boolean-cube evaluation function `evalCharVecLinearMap K α p` lies in
`multilinearSubmodule K α d`. -/
theorem evalCharVecLinearMap_mem_multilinearSubmodule_of_totalDegree_le {K α : Type*} [Field K]
    [Fintype α] [DecidableEq α] {d : ℕ} {p : MvPolynomial α K} (hp : p.totalDegree ≤ d) :
    evalCharVecLinearMap K α p ∈ multilinearSubmodule K α d := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hsmul : MvPolynomial.monomial m (p.coeff m) =
      p.coeff m • MvPolynomial.monomial m (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, evalCharVecLinearMap_monomial_one]
  refine Submodule.smul_mem _ _ (subsetMonomial_mem_multilinearSubmodule ?_)
  have hcard : #m.support ≤ m.sum fun _ e ↦ e := by
    rw [Finsupp.sum, card_eq_sum_ones]
    refine sum_le_sum fun j hj ↦ ?_
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  exact hcard.trans ((MvPolynomial.le_totalDegree hm).trans hp)

end EvalCharVecLinearMap

section SetMonomialMvPoly

variable {α : Type*}

/-- The squarefree set-monomial polynomial `g_G(x) = ∏ j ∈ G, X j` in `MvPolynomial α R` associated
to a finite subset `G : Finset α`. -/
noncomputable def setMonomialMvPoly (R : Type*) [CommSemiring R] (G : Finset α) :
    MvPolynomial α R :=
  ∏ j ∈ G, MvPolynomial.X j

/-- Definitional unfolding of `setMonomialMvPoly`. -/
theorem setMonomialMvPoly_def (R : Type*) [CommSemiring R] (G : Finset α) :
    setMonomialMvPoly R G = ∏ j ∈ G, MvPolynomial.X j :=
  rfl

/-- Evaluating `setMonomialMvPoly R G` at `charVec R S` yields `1` if `G ⊆ S` and `0` otherwise. -/
@[simp, grind =]
theorem eval_charVec_setMonomialMvPoly {R : Type*} [CommSemiring R] [DecidableEq α]
    (G S : Finset α) :
    MvPolynomial.eval (charVec R S) (setMonomialMvPoly R G) = if G ⊆ S then 1 else 0 := by
  rw [setMonomialMvPoly_def, map_prod]
  by_cases hGS : G ⊆ S
  · rw [ite_eq_left hGS]
    refine prod_eq_one fun j hj ↦ ?_
    rw [MvPolynomial.eval_X, charVec_apply_of_mem (hGS hj)]
  · rw [ite_eq_right hGS]
    obtain ⟨j, hjG, hjS⟩ := not_subset.mp hGS
    refine prod_eq_zero hjG ?_
    rw [MvPolynomial.eval_X, charVec_apply_of_notMem hjS]

/-- Under `evalCharVecLinearMap`, `setMonomialMvPoly R G` maps to `subsetMonomial R G`. -/
@[simp]
theorem evalCharVecLinearMap_setMonomialMvPoly {R : Type*} [CommSemiring R] [DecidableEq α]
    (G : Finset α) :
    evalCharVecLinearMap R α (setMonomialMvPoly R G) = subsetMonomial R G := by
  ext S
  rw [evalCharVecLinearMap_apply, eval_charVec_setMonomialMvPoly, subsetMonomial_apply]

private lemma totalDegree_X_le_one {R : Type*} [CommSemiring R] (j : α) :
    (MvPolynomial.X j : MvPolynomial α R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : R)).trans_eq (by simp)

/-- For every finite subset `G : Finset α`, `setMonomialMvPoly R G` has total degree at most
`#G`. -/
theorem totalDegree_setMonomialMvPoly_le {R : Type*} [CommSemiring R] (G : Finset α) :
    (setMonomialMvPoly R G).totalDegree ≤ #G := by
  rw [setMonomialMvPoly_def]
  calc
    (∏ j ∈ G, (MvPolynomial.X j : MvPolynomial α R)).totalDegree
        ≤ ∑ j ∈ G, (MvPolynomial.X j : MvPolynomial α R).totalDegree :=
      MvPolynomial.totalDegree_finsetProd G fun j ↦ MvPolynomial.X j
    _ ≤ ∑ _j ∈ G, 1 := sum_le_sum fun j _ ↦ totalDegree_X_le_one j
    _ = #G := by rw [card_eq_sum_ones]

/-- Over a field `K` and finite ground type `α`, if `#G ≤ d`, then the Boolean-cube evaluation of
`setMonomialMvPoly K G` belongs to `multilinearSubmodule K α d`. -/
theorem evalCharVecLinearMap_setMonomialMvPoly_mem_multilinearSubmodule {K : Type*} [Field K]
    [Fintype α] [DecidableEq α] {d : ℕ} {G : Finset α} (hG : #G ≤ d) :
    evalCharVecLinearMap K α (setMonomialMvPoly K G) ∈ multilinearSubmodule K α d := by
  rw [evalCharVecLinearMap_setMonomialMvPoly]
  exact subsetMonomial_mem_multilinearSubmodule hG

end SetMonomialMvPoly

section ForbiddenMvPoly

variable {α : Type*} [DecidableEq α]

/-- The forbidden-intersection polynomial
`(∏ j ∈ B, X j) * (∏ j ∈ A \ B, (X j - 1)) - ∏ j ∈ A, X j` in `MvPolynomial α R` associated to
finite subsets `A, B : Finset α`. -/
noncomputable def forbiddenMvPoly (R : Type*) [CommRing R] (A B : Finset α) : MvPolynomial α R :=
  (∏ j ∈ B, MvPolynomial.X j) * (∏ j ∈ A \ B, (MvPolynomial.X j - 1)) - ∏ j ∈ A, MvPolynomial.X j

/-- Definitional unfolding of `forbiddenMvPoly`. -/
theorem forbiddenMvPoly_def (R : Type*) [CommRing R] (A B : Finset α) :
    forbiddenMvPoly R A B =
      (∏ j ∈ B, MvPolynomial.X j) * (∏ j ∈ A \ B, (MvPolynomial.X j - 1)) -
        ∏ j ∈ A, MvPolynomial.X j :=
  rfl

/-- For `B ⊆ A` and any `S : Finset α`, evaluating `forbiddenMvPoly R A B` at `charVec R S` gives
`(if A ∩ S = B then (-1) ^ #(A \ B) else 0) - (if A ⊆ S then 1 else 0)`. -/
theorem eval_charVec_forbiddenMvPoly_of_subset {R : Type*} [CommRing R] {A B : Finset α}
    (hBA : B ⊆ A) (S : Finset α) :
    MvPolynomial.eval (charVec R S) (forbiddenMvPoly R A B) =
      (if A ∩ S = B then (-1 : R) ^ #(A \ B) else 0) - if A ⊆ S then 1 else 0 := by
  rw [forbiddenMvPoly_def, map_sub, map_mul, ← setMonomialMvPoly_def, ← setMonomialMvPoly_def,
    eval_charVec_setMonomialMvPoly, eval_charVec_setMonomialMvPoly, map_prod]
  congr 1
  by_cases hAS_eq : A ∩ S = B
  · have hBS : B ⊆ S := hAS_eq ▸ inter_subset_right
    rw [ite_eq_left hAS_eq, ite_eq_left hBS, one_mul]
    have hprod : ∀ j ∈ A \ B,
        MvPolynomial.eval (charVec R S) (MvPolynomial.X j - 1) = (-1 : R) := by
      intro j hj
      have hjA : j ∈ A := (mem_sdiff.mp hj).1
      have hjnotB : j ∉ B := (mem_sdiff.mp hj).2
      have hjnotS : j ∉ S := fun hjS ↦ hjnotB (hAS_eq ▸ mem_inter.mpr ⟨hjA, hjS⟩)
      rw [map_sub, MvPolynomial.eval_X, map_one, charVec_apply_of_notMem hjnotS, zero_sub]
    rw [prod_congr rfl hprod, prod_const]
  · rw [ite_eq_right hAS_eq]
    by_cases hBS : B ⊆ S
    · rw [ite_eq_left hBS, one_mul]
      have hsub : B ⊆ A ∩ S := subset_inter hBA hBS
      have hnot : ¬ A ∩ S ⊆ B := fun h ↦ hAS_eq (Subset.antisymm h hsub)
      obtain ⟨j, hjAS, hjnotB⟩ := not_subset.mp hnot
      have hj_sdiff : j ∈ A \ B := mem_sdiff.mpr ⟨(mem_inter.mp hjAS).1, hjnotB⟩
      refine prod_eq_zero hj_sdiff ?_
      rw [map_sub, MvPolynomial.eval_X, map_one,
        charVec_apply_of_mem (mem_inter.mp hjAS).2, sub_self]
    · rw [ite_eq_right hBS, zero_mul]

/-- When `B ⊂ A`, evaluating `forbiddenMvPoly R A B` at `charVec R A` yields `-1`. -/
@[simp]
theorem eval_charVec_forbiddenMvPoly_self {R : Type*} [CommRing R] {A B : Finset α}
    (hBA : B ⊂ A) :
    MvPolynomial.eval (charVec R A) (forbiddenMvPoly R A B) = -1 := by
  rw [eval_charVec_forbiddenMvPoly_of_subset hBA.subset A, inter_self, ite_eq_right hBA.ne.symm,
    ite_eq_left Subset.rfl, zero_sub]

/-- When `B ⊆ A` and `¬ A ⊆ S`, evaluating `forbiddenMvPoly R A B` at `charVec R S` yields
`(-1) ^ #(A \ B)` if `A ∩ S = B` and `0` otherwise. -/
theorem eval_charVec_forbiddenMvPoly_of_not_subset {R : Type*} [CommRing R] {A B S : Finset α}
    (hBA : B ⊆ A) (hAS : ¬ A ⊆ S) :
    MvPolynomial.eval (charVec R S) (forbiddenMvPoly R A B) =
      if A ∩ S = B then (-1 : R) ^ #(A \ B) else 0 := by
  rw [eval_charVec_forbiddenMvPoly_of_subset hBA S, ite_eq_right hAS, sub_zero]

/-- When `B ⊆ A`, `#S = #A`, and `S ≠ A`, evaluating `forbiddenMvPoly R A B` at `charVec R S`
yields `(-1) ^ #(A \ B)` if `A ∩ S = B` and `0` otherwise. -/
theorem eval_charVec_forbiddenMvPoly_of_card_eq_of_ne {R : Type*} [CommRing R] {A B S : Finset α}
    (hBA : B ⊆ A) (hcard : #S = #A) (hne : S ≠ A) :
    MvPolynomial.eval (charVec R S) (forbiddenMvPoly R A B) =
      if A ∩ S = B then (-1 : R) ^ #(A \ B) else 0 := by
  refine eval_charVec_forbiddenMvPoly_of_not_subset hBA fun hAS ↦ hne.symm ?_
  exact eq_of_subset_of_card_le hAS hcard.le

/-- If `#A = d + 1` and `B ⊂ A`, then `forbiddenMvPoly R A B` has total degree at most `d`,
because expanding `∏ j ∈ A \ B, (X j - 1)` cancels the top-degree monomial `∏ j ∈ A, X j`. -/
theorem totalDegree_forbiddenMvPoly_le {R : Type*} [CommRing R] {d : ℕ} {A B : Finset α}
    (hA : #A = d + 1) (hBA : B ⊂ A) :
    (forbiddenMvPoly R A B).totalDegree ≤ d := by
  have hexpand : forbiddenMvPoly R A B =
      ∑ T ∈ (A \ B).powerset.erase (A \ B),
        setMonomialMvPoly R B * setMonomialMvPoly R T *
          MvPolynomial.C ((-1 : R) ^ #((A \ B) \ T)) := by
    rw [forbiddenMvPoly_def]
    have hsub_eq : ∏ j ∈ A \ B, (MvPolynomial.X j - (1 : MvPolynomial α R)) =
        ∏ j ∈ A \ B, (MvPolynomial.X j + MvPolynomial.C (-1 : R)) := by
      refine prod_congr rfl fun j _ ↦ ?_
      rw [map_neg, map_one, sub_eq_add_neg]
    rw [hsub_eq, prod_add, mul_sum]
    have hcongr : ∑ T ∈ (A \ B).powerset,
          (∏ j ∈ B, (MvPolynomial.X j : MvPolynomial α R)) *
            ((∏ j ∈ T, MvPolynomial.X j) * ∏ _j ∈ (A \ B) \ T, MvPolynomial.C (-1 : R)) =
        ∑ T ∈ (A \ B).powerset,
          setMonomialMvPoly R B * setMonomialMvPoly R T *
            MvPolynomial.C ((-1 : R) ^ #((A \ B) \ T)) := by
      refine sum_congr rfl fun T _ ↦ ?_
      rw [setMonomialMvPoly_def, setMonomialMvPoly_def, prod_const, ← map_pow, mul_assoc]
    rw [hcongr, ← add_sum_erase _ _ (mem_powerset.mpr Subset.rfl)]
    have htop : setMonomialMvPoly R B * setMonomialMvPoly R (A \ B) *
        MvPolynomial.C ((-1 : R) ^ #((A \ B) \ (A \ B))) = ∏ j ∈ A, MvPolynomial.X j := by
      rw [Finset.sdiff_self, card_empty, pow_zero, map_one, mul_one, setMonomialMvPoly_def,
        setMonomialMvPoly_def, ← prod_union disjoint_sdiff_self_right,
        union_sdiff_of_subset hBA.subset]
    rw [htop, add_sub_cancel_left]
  rw [hexpand]
  refine MvPolynomial.totalDegree_finsetSum_le fun T hT ↦ ?_
  have hT_ne : T ≠ A \ B := ne_of_mem_erase hT
  have hT_sub : T ⊆ A \ B := mem_powerset.mp (mem_of_mem_erase hT)
  have hT_ssub : T ⊂ A \ B := Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, hT_ne⟩
  have hT_lt : #T < #(A \ B) := card_lt_card hT_ssub
  have hsum_A : #B + #(A \ B) = d + 1 := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hBA.subset, hA]
  calc
    (setMonomialMvPoly R B * setMonomialMvPoly R T *
        MvPolynomial.C ((-1 : R) ^ #((A \ B) \ T))).totalDegree
        ≤ (setMonomialMvPoly R B * setMonomialMvPoly R T).totalDegree +
            (MvPolynomial.C ((-1 : R) ^ #((A \ B) \ T)) : MvPolynomial α R).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ (setMonomialMvPoly R B).totalDegree + (setMonomialMvPoly R T).totalDegree + 0 := by
      rw [MvPolynomial.totalDegree_C]
      exact Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) 0
    _ ≤ #B + #T := by
      rw [Nat.add_zero]
      exact Nat.add_le_add (totalDegree_setMonomialMvPoly_le B) (totalDegree_setMonomialMvPoly_le T)
    _ ≤ d := by omega

/-- Over any field `K` and finite ground type `α`, if `#A = d + 1` and `B ⊂ A`, then the
Boolean-cube evaluation of `forbiddenMvPoly K A B` belongs to `multilinearSubmodule K α d`. -/
theorem evalCharVecLinearMap_forbiddenMvPoly_mem_multilinearSubmodule {K : Type*} [Field K]
    [Fintype α] {d : ℕ} {A B : Finset α} (hA : #A = d + 1) (hBA : B ⊂ A) :
    evalCharVecLinearMap K α (forbiddenMvPoly K A B) ∈ multilinearSubmodule K α d :=
  evalCharVecLinearMap_mem_multilinearSubmodule_of_totalDegree_le
    (totalDegree_forbiddenMvPoly_le hA hBA)

end ForbiddenMvPoly

section DegDropMvPoly

variable {α : Type*} [Fintype α]

/-- The degree-drop polynomial `((∑ j : α, X j) - d - 1) * ∏ j ∈ H, X j` in `MvPolynomial α R`,
which evaluates to `0` on characteristic vectors of `(d + 1)`-element subsets and to
`(#H : R) - (d : R) - 1` on `charVec R H`. -/
noncomputable def degDropMvPoly (R : Type*) [CommRing R] (d : ℕ) (H : Finset α) :
    MvPolynomial α R :=
  ((∑ j : α, MvPolynomial.X j) - (d : MvPolynomial α R) - 1) * ∏ j ∈ H, MvPolynomial.X j

/-- Definitional unfolding of `degDropMvPoly`. -/
theorem degDropMvPoly_def (R : Type*) [CommRing R] (d : ℕ) (H : Finset α) :
    degDropMvPoly R d H =
      ((∑ j : α, MvPolynomial.X j) - (d : MvPolynomial α R) - 1) * ∏ j ∈ H, MvPolynomial.X j :=
  rfl

/-- Evaluating `degDropMvPoly R d H` at `charVec R S` yields `(#S : R) - (d : R) - 1` if `H ⊆ S`
and `0` otherwise. -/
@[simp, grind =]
theorem eval_charVec_degDropMvPoly {R : Type*} [CommRing R] [DecidableEq α] (d : ℕ)
    (H S : Finset α) :
    MvPolynomial.eval (charVec R S) (degDropMvPoly R d H) =
      if H ⊆ S then ((#S : R) - (d : R) - 1) else 0 := by
  rw [degDropMvPoly_def, ← setMonomialMvPoly_def, map_mul, eval_charVec_setMonomialMvPoly,
    map_sub, map_sub, map_sum, map_natCast, map_one]
  have hsum : ∑ x : α, MvPolynomial.eval (charVec R S) (MvPolynomial.X x) = (#S : R) := by
    simp_rw [MvPolynomial.eval_X]
    exact sum_charVec_univ R S
  rw [hsum, mul_ite, mul_one, mul_zero]

/-- Evaluating `degDropMvPoly R d H` at `charVec R H` yields `(#H : R) - (d : R) - 1`. -/
theorem eval_charVec_degDropMvPoly_self {R : Type*} [CommRing R] [DecidableEq α] (d : ℕ)
    (H : Finset α) :
    MvPolynomial.eval (charVec R H) (degDropMvPoly R d H) = (#H : R) - (d : R) - 1 := by
  rw [eval_charVec_degDropMvPoly, ite_eq_left Subset.rfl]

/-- Evaluating `degDropMvPoly R d H` at the characteristic vector of any `(d + 1)`-element subset
`S` yields `0`. -/
theorem eval_charVec_degDropMvPoly_of_card_eq {R : Type*} [CommRing R] [DecidableEq α] {d : ℕ}
    (H : Finset α) {S : Finset α} (hS : #S = d + 1) :
    MvPolynomial.eval (charVec R S) (degDropMvPoly R d H) = 0 := by
  rw [eval_charVec_degDropMvPoly, hS, Nat.cast_add, Nat.cast_one]
  have hzero : ((d : R) + 1 - (d : R) - 1) = 0 := by ring
  rw [hzero, ite_self]

/-- Whenever `#H < d`, `degDropMvPoly R d H` has total degree at most `d`. -/
theorem totalDegree_degDropMvPoly_le {R : Type*} [CommRing R] {d : ℕ} {H : Finset α}
    (hH : #H < d) :
    (degDropMvPoly R d H).totalDegree ≤ d := by
  rw [degDropMvPoly_def, ← setMonomialMvPoly_def]
  have hlin_eq : (∑ j : α, (MvPolynomial.X j : MvPolynomial α R)) - (d : MvPolynomial α R) - 1 =
      (∑ j : α, MvPolynomial.X j) + MvPolynomial.C (-(d : R) - 1) := by
    rw [← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_1, map_sub, map_neg]
    ring
  have hlin_deg :
      ((∑ j : α, (MvPolynomial.X j : MvPolynomial α R)) - (d : MvPolynomial α R) - 1).totalDegree ≤
        1 := by
    rw [hlin_eq]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ totalDegree_X_le_one j
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
  calc
    (((∑ j : α, MvPolynomial.X j) - (d : MvPolynomial α R) - 1) *
        setMonomialMvPoly R H).totalDegree
        ≤ ((∑ j : α, (MvPolynomial.X j : MvPolynomial α R)) - (d : MvPolynomial α R) -
            1).totalDegree + (setMonomialMvPoly R H).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + #H := Nat.add_le_add hlin_deg (totalDegree_setMonomialMvPoly_le H)
    _ ≤ d := by omega

/-- Over any field `K` and finite ground type `α`, if `#H < d`, then the Boolean-cube evaluation
of `degDropMvPoly K d H` belongs to `multilinearSubmodule K α d`. -/
theorem evalCharVecLinearMap_degDropMvPoly_mem_multilinearSubmodule {K : Type*} [Field K]
    [DecidableEq α] {d : ℕ} {H : Finset α} (hH : #H < d) :
    evalCharVecLinearMap K α (degDropMvPoly K d H) ∈ multilinearSubmodule K α d :=
  evalCharVecLinearMap_mem_multilinearSubmodule_of_totalDegree_le
    (totalDegree_degDropMvPoly_le hH)

/-- On Boolean-cube characteristic vectors, `degDropMvPoly R d H` agrees identically with the
squarefree polynomial `(∑ j ∈ univ \ H, X j) * (∏ j ∈ H, X j) + (#H - d - 1) * ∏ j ∈ H, X j`
used in `JCTA_RevisionV1.tex`. -/
theorem evalCharVecLinearMap_degDropMvPoly_eq_squarefree {R : Type*} [CommRing R]
    [DecidableEq α] (d : ℕ) (H : Finset α) :
    evalCharVecLinearMap R α (degDropMvPoly R d H) =
      evalCharVecLinearMap R α
        ((∑ j ∈ univ \ H, MvPolynomial.X j) * (∏ j ∈ H, MvPolynomial.X j) +
          ((#H : MvPolynomial α R) - (d : MvPolynomial α R) - 1) *
            (∏ j ∈ H, MvPolynomial.X j)) := by
  ext S
  rw [evalCharVecLinearMap_apply, evalCharVecLinearMap_apply, eval_charVec_degDropMvPoly,
    map_add, map_mul, map_mul, ← setMonomialMvPoly_def, eval_charVec_setMonomialMvPoly,
    map_sum, map_sub, map_sub, map_natCast, map_natCast, map_one]
  by_cases hHS : H ⊆ S
  · rw [ite_eq_left hHS, ite_eq_left hHS, mul_one, mul_one]
    have hsplit :
        ∑ j ∈ univ \ H, charVec R S j + ∑ j ∈ H, charVec R S j =
          ∑ j ∈ univ, charVec R S j :=
      sum_sdiff (subset_univ H)
    have hsumH : ∑ j ∈ H, charVec R S j = (#H : R) := by
      calc
        ∑ j ∈ H, charVec R S j = ∑ _j ∈ H, (1 : R) :=
          sum_congr rfl fun j hj ↦ charVec_apply_of_mem (hHS hj)
        _ = (#H : R) := by rw [sum_const, nsmul_eq_mul, mul_one]
    have hsum_sdiff :
        ∑ j ∈ univ \ H, MvPolynomial.eval (charVec R S) (MvPolynomial.X j) + (#H : R) =
          (#S : R) := by
      simp_rw [MvPolynomial.eval_X]
      rw [← hsumH, hsplit, sum_charVec_univ]
    rw [← hsum_sdiff]
    ring
  · rw [ite_eq_right hHS, ite_eq_right hHS, mul_zero, mul_zero, add_zero]

/-- Exact cardinality of the strict Hamming ball `{H : Finset α | #H < d}` as
`∑ i ∈ range d, (Fintype.card α).choose i`, valid uniformly for all `d : ℕ` including `d = 0`. -/
theorem card_filter_card_lt_eq_sum_choose (d : ℕ) :
    #({H : Finset α | #H < d} : Finset (Finset α)) =
      ∑ i ∈ range d, (Fintype.card α).choose i := by
  cases d with
  | zero => simp
  | succ s =>
    have heq : ({H : Finset α | #H < s + 1} : Finset (Finset α)) =
        ({H : Finset α | #H ≤ s} : Finset (Finset α)) := by
      ext H
      simp
    rw [heq, card_filter_card_le_eq_sum_choose]

end DegDropMvPoly

/-! ### Dimension and degree comparisons between formal polynomial spaces and
`multilinearSubmodule` -/

section FormalPolynomialDimension

/-- The `ℝ`-dimension of the formal total-degree-at-most-`2` subspace
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2` equals `6` (spanned by `1, X 0, X 1, X 0 * X 1,
X 0 ^ 2, X 1 ^ 2`). -/
theorem finrank_restrictTotalDegree_fin_two_two :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) = 6 := by
  rw [MvPolynomial.restrictTotalDegree,
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℝ _)]
  let S6 : Finset (ℕ × ℕ) := (Iic 2 ×ˢ Iic 2).filter fun p ↦ p.1 + p.2 ≤ 2
  have hsum_eq : ∀ n : Fin 2 →₀ ℕ, (n.sum fun _ e ↦ e) = n 0 + n 1 := fun n ↦ by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
  let e : {n : Fin 2 →₀ ℕ | (n.sum fun _ e ↦ e) ≤ 2} ≃ ↥S6 :=
    { toFun := fun ⟨n, hn⟩ ↦
        ⟨(n 0, n 1), by
          rw [Set.mem_ofPred_eq, hsum_eq] at hn
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Iic.mpr (by omega), mem_Iic.mpr (by omega)⟩,
            hn⟩⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨Finsupp.equivFunOnFinite.symm ![p.1, p.2], by
          rw [Set.mem_ofPred_eq, hsum_eq]
          simpa using (mem_filter.mp hp).2⟩
      left_inv := fun ⟨n, _⟩ ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by
        ext <;> simp }
  have hcardS6 : #S6 = 6 := by decide
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcardS6]

/-- On `Fin 2` at degree `2`, the `ℝ`-dimension (`6`) of the formal total-degree subspace
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2` strictly exceeds the Boolean-cube multilinear
dimension `∑ i ∈ range (2 + 1), (Fintype.card (Fin 2)).choose i = 4`. -/
theorem sum_choose_lt_finrank_restrictTotalDegree_fin_two :
    ∑ i ∈ range (2 + 1), (Fintype.card (Fin 2)).choose i <
      Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2) := by
  rw [finrank_restrictTotalDegree_fin_two_two]
  decide

/-- On `Fin 3` at `d = 2` and `H = {0}`, `#({0} : Finset (Fin 3)) < 2` and `degDropMvPoly ℝ 2 {0}`
lies in `MvPolynomial.restrictTotalDegree (Fin 3) ℝ 2`, yet its `X 0 ^ 2` coefficient equals `1`,
so `degDropMvPoly ℝ 2 {0} ∉ MvPolynomial.restrictDegree (Fin 3) ℝ 1`; meanwhile, its Boolean-cube
evaluation under `evalCharVecLinearMap ℝ (Fin 3)` lies in `multilinearSubmodule ℝ (Fin 3) 2` of
dimension `∑ i ∈ range 3, (Fintype.card (Fin 3)).choose i`. -/
theorem degDropMvPoly_notMem_restrictDegree_one_fin_three :
    #({0} : Finset (Fin 3)) < 2 ∧
      degDropMvPoly ℝ 2 ({0} : Finset (Fin 3)) ∈
        MvPolynomial.restrictTotalDegree (Fin 3) ℝ 2 ∧
      (degDropMvPoly ℝ 2 ({0} : Finset (Fin 3))).coeff (Finsupp.single (0 : Fin 3) 2) = 1 ∧
      degDropMvPoly ℝ 2 ({0} : Finset (Fin 3)) ∉ MvPolynomial.restrictDegree (Fin 3) ℝ 1 ∧
      evalCharVecLinearMap ℝ (Fin 3) (degDropMvPoly ℝ 2 ({0} : Finset (Fin 3))) ∈
        multilinearSubmodule ℝ (Fin 3) 2 ∧
      Module.finrank ℝ (multilinearSubmodule ℝ (Fin 3) 2) =
        ∑ i ∈ range 3, (Fintype.card (Fin 3)).choose i := by
  have hH : #({0} : Finset (Fin 3)) < 2 := by simp
  have htot : degDropMvPoly ℝ 2 ({0} : Finset (Fin 3)) ∈
      MvPolynomial.restrictTotalDegree (Fin 3) ℝ 2 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 3) 2 _).mpr (totalDegree_degDropMvPoly_le hH)
  have hcoeff :
      (degDropMvPoly ℝ 2 ({0} : Finset (Fin 3))).coeff (Finsupp.single (0 : Fin 3) 2) = 1 := by
    have hexp : degDropMvPoly ℝ 2 ({0} : Finset (Fin 3)) =
        MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (0 : Fin 3) +
          MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (0 : Fin 3) +
          MvPolynomial.X (2 : Fin 3) * MvPolynomial.X (0 : Fin 3) -
          MvPolynomial.C 3 * MvPolynomial.X (0 : Fin 3) := by
      rw [degDropMvPoly_def, Fin.sum_univ_three, prod_singleton, ← MvPolynomial.C_eq_natCast,
        ← MvPolynomial.C_1, sub_sub, ← map_add]
      norm_num
      ring
    rw [hexp]
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one,
      ← Finsupp.single_add]
    have h10 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single (0 : Fin 3) 1 ≠
        Finsupp.single (0 : Fin 3) 2 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    have h20 : Finsupp.single (2 : Fin 3) 1 + Finsupp.single (0 : Fin 3) 1 ≠
        Finsupp.single (0 : Fin 3) 2 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    have h01 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 2 := by
      intro h
      have h0 := DFunLike.congr_fun h 0
      simp at h0
    simp [h10, h20, h01]
  have hnotMem : degDropMvPoly ℝ 2 ({0} : Finset (Fin 3)) ∉
      MvPolynomial.restrictDegree (Fin 3) ℝ 1 := by
    intro hmem
    have hsupp : Finsupp.single (0 : Fin 3) 2 ∈
        (degDropMvPoly ℝ 2 ({0} : Finset (Fin 3))).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle := (MvPolynomial.mem_restrictDegree (Fin 3) _ 1).mp hmem _ hsupp 0
    simp at hle
  exact ⟨hH, htot, hcoeff, hnotMem,
    evalCharVecLinearMap_degDropMvPoly_mem_multilinearSubmodule hH,
    finrank_multilinearSubmodule 2⟩

end FormalPolynomialDimension

end Papers.arxiv_2412_11901
