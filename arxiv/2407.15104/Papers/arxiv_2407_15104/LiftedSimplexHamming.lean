module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunsheng Ding, Zhonghua Sun, Qianqian Yan,
   "The Support Designs of Several Families of Lifted Linear Codes", arXiv:2407.15104 (v3),
   https://arxiv.org/abs/2407.15104. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveAction
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2407_15104.LiftedCode

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Lifted Simplex and Hamming Codes and Their Support $2$-Designs

This module formalizes Section 4.2 (general theorems and Examples 21 and 22) of Cunsheng Ding,
Zhonghua Sun, and Qianqian Yan, *The Support Designs of Several Families of Lifted Linear Codes*
(`arXiv:2407.15104v3`), strictly under standard Lean axioms:

1. **Parameters of lifted Simplex and Hamming codes** (`\label{thm-paramSimplex}`):
   length `(q^m - 1)/(q - 1)`, dimension `m`, and minimum distance `q^(m - 1)` for
   `liftedCode K (TauCeti.simplexCode F (Fin m → F))`, and parameters `[n, n - m, 3]_{q^ℓ}` for
   its Euclidean dual `liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F))`, with monomial
   equivalence invariance.
2. **Weight distribution and weight enumerator of lifted Simplex codes**
   (`\label{thm-liftedSimplexWD}`): `A_0 = 1`, `A_{w_r} = Matrix.rankCount q ℓ m r` at weights
   `w_r = q^(m - r) * (q^r - 1) / (q - 1)` (`1 ≤ r ≤ ℓ ≤ m`), the rational product formula, and
   univariate/bivariate weight enumerators.
3. **Two-weight and three-weight corollaries** (`\label{cor-2wtcode}`, `\label{cor-3wtcode}`):
   explicit weight polynomials for `ℓ = 2` (`m ≥ 2`) and `ℓ = 3` (`m ≥ 3`).
4. **Support $2$-designs, subspace classification, exact $\lambda_r$, and Examples 21–22**
   (`\label{thm-liftedSimplexCodeDesigns2}`, Remark `main.tex:834–843`, Example 21, and
   `\label{exam-simplex}`): `2-(n, w_r, λ_r)` designs for `1 ≤ r ≤ ℓ ≤ m`, equality of
   weight-`q^(m - 1)` support blocks with the base Simplex code, bijection with
   `(m - r)`-dimensional subspaces of `F^m`, closed-form `λ_r`, and concrete examples `(2, 4, 2)`
   and `(3, 4, 3)`.
5. **Lifted Hamming weight enumerator and support $2$-designs** (`\label{thm-liftedHammingWD}`,
   `\label{thm-liftedHammingCodeDesigns}`): MacWilliams identity in `ℤ[X₀, X₁]`, `ℚ[X]`, and any
   characteristic-`0` field, plus `pglPermSubgroup` $2$-designs for occurring weights `i ≥ 3`.

## Source correspondence

* `main.tex` (`arXiv:2407.15104v3`, Section 4.2, `753–922`):
  * `\label{thm-paramSimplex}`: `liftedSimplexCode_parameters`,
    `liftedSimplexCode_parameters_of_isMonomialEquivalent`.
  * `\label{thm-liftedSimplexWD}`: `weightDistribution_liftedSimplexCode`,
    `weightPolynomial_liftedSimplexCode`, `weightPolynomial_liftedSimplexCode_map_rat`,
    `weightEnumerator_liftedSimplexCode`.
  * `\label{cor-2wtcode}`: `weightPolynomial_liftedSimplexCode_two`.
  * `\label{cor-3wtcode}`: `weightPolynomial_liftedSimplexCode_three`.
  * `\label{thm-liftedSimplexCodeDesigns2}` & Remark (`834–843`):
    `liftedSimplexCode_supportBlocks_isTDesign_two`,
    `liftedSimplexCode_supportBlocks_isTDesign_two_lambda`,
    `supportBlocks_liftedSimplexCode_minWeight`.
  * Example 21 (`845–853`): `liftedSimplexCode_two_four_two_example`,
    `liftedSimplexCode_two_four_two_galoisField_benchmark`.
  * Example 22 (`\label{exam-simplex}`, `855–863`): `liftedSimplexCode_three_four_three_example`,
    `liftedSimplexCode_three_four_three_galoisField_benchmark`.
  * `\label{thm-liftedHammingWD}` (`885–895`): `liftedHammingCode_parameters`,
    `natCard_mul_weightEnumerator_liftedHammingCode`,
    `weightPolynomial_liftedHammingCode_map_rat`, `aeval_weightPolynomial_liftedHammingCode`.
  * `\label{thm-liftedHammingCodeDesigns}`:
    `pglPermSubgroup_le_coordPermMonomialAut_projectiveHammingCode`,
    `liftedHammingCode_supportBlocks_isTDesign_two`.
-/

public section

namespace Papers.arxiv_2407_15104

open Finset Function Matrix Submodule
open scoped BigOperators

/-! ### 1. Parameters of lifted Simplex and Hamming codes -/

section Parameters

private lemma card_projectivization (F : Type*) [Field F] [Fintype F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] :
    Fintype.card (Projectivization F (Fin m → F)) =
      (Fintype.card F ^ m - 1) / (Fintype.card F - 1) := by
  cases m with
  | zero => simp
  | succ n => exact ProjectiveReedMuller.card_projectivization_fin_eq_div F n

/-- **Parameters of lifted Simplex codes and their duals** (`\label{thm-paramSimplex}`):
for `m ≥ 2` and a field extension `K / F` (`F` finite, `q = |F|`),
`liftedCode K (simplexCode F (Fin m → F))` has length `(q^m - 1)/(q - 1)`, `K`-dimension `m`, and
minimum Hamming distance `q^(m - 1)`, while its Euclidean dual
`liftedCode K (projectiveHammingCode F (Fin m → F))` has `K`-dimension `(q^m - 1)/(q - 1) - m`
and minimum Hamming distance `3`. -/
theorem liftedSimplexCode_parameters (F K : Type*) [Field F] [Fintype F]
    [Field K] [DecidableEq K] [Algebra F K] {m : ℕ} (hm : 2 ≤ m)
    [Fintype (Projectivization F (Fin m → F))] :
    let S := liftedCode K (TauCeti.simplexCode F (Fin m → F))
    let q := Fintype.card F
    Fintype.card (Projectivization F (Fin m → F)) = (q ^ m - 1) / (q - 1) ∧
      Module.finrank K S = m ∧
      (S : Set (Projectivization F (Fin m → F) → K)).hammingMinDist = q ^ (m - 1) ∧
      Submodule.euclideanDual S = liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) ∧
      Module.finrank K (Submodule.euclideanDual S) = (q ^ m - 1) / (q - 1) - m ∧
      (Submodule.euclideanDual S :
        Set (Projectivization F (Fin m → F) → K)).hammingMinDist = 3 := by
  classical
  dsimp only
  have hn : Fintype.card (Projectivization F (Fin m → F)) =
      (Fintype.card F ^ m - 1) / (Fintype.card F - 1) :=
    card_projectivization F m
  have : NeZero m := ⟨by omega⟩
  have hfin : Module.finrank F (Fin m → F) = m := Module.finrank_fin_fun F
  have h2 : 2 ≤ Module.finrank F (Fin m → F) := by omega
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finrank_liftedCode, TauCeti.finrank_simplexCode, hfin]
  · rw [hammingMinDist_liftedCode, TauCeti.hammingMinDist_simplexCode, hfin]
  · rw [euclideanDual_liftedCode, TauCeti.euclideanDual_simplexCode]
  · rw [euclideanDual_liftedCode, TauCeti.euclideanDual_simplexCode, finrank_liftedCode,
      TauCeti.finrank_projectiveHammingCode, hn, hfin]
  · rw [euclideanDual_liftedCode, TauCeti.euclideanDual_simplexCode, hammingMinDist_liftedCode,
      TauCeti.hammingMinDist_projectiveHammingCode h2]

/-- **Monomial-equivalence invariance of lifted Simplex parameters**: any linear code `C` over `F`
monomially equivalent to `TauCeti.simplexCode F (Fin m → F)` lifts to a code with parameters
`[(q^m - 1)/(q - 1), m, q^(m - 1)]` and dual `[(q^m - 1)/(q - 1), n - m, 3]`. -/
theorem liftedSimplexCode_parameters_of_isMonomialEquivalent {F K ι : Type*} [Field F] [Fintype F]
    [Field K] [DecidableEq K] [Algebra F K] [Fintype ι] {m : ℕ} (hm : 2 ≤ m)
    {C : TauCeti.LinearCode F ι}
    (hC : TauCeti.IsMonomialEquivalent C (TauCeti.simplexCode F (Fin m → F))) :
    let q := Fintype.card F
    Fintype.card ι = (q ^ m - 1) / (q - 1) ∧
      Module.finrank K (liftedCode K C) = m ∧
      (liftedCode K C : Set (ι → K)).hammingMinDist = q ^ (m - 1) ∧
      Module.finrank K (Submodule.euclideanDual (liftedCode K C)) = (q ^ m - 1) / (q - 1) - m ∧
      (Submodule.euclideanDual (liftedCode K C) : Set (ι → K)).hammingMinDist = 3 := by
  classical
  dsimp only
  let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  have hp := liftedSimplexCode_parameters F K hm
  dsimp only at hp
  have hL := isMonomialEquivalent_liftedCode K hC
  have hLD := hL.euclideanDual
  have hcard : Fintype.card ι = Fintype.card (Projectivization F (Fin m → F)) := by
    obtain ⟨_, e, _⟩ := TauCeti.isMonomialEquivalent_iff.mp hC
    exact Fintype.card_congr e
  exact ⟨hcard.trans hp.1, hL.finrank_eq.trans hp.2.1, hL.hammingMinDist_eq.trans hp.2.2.1,
    hLD.finrank_eq.trans hp.2.2.2.2.1, hLD.hammingMinDist_eq.trans hp.2.2.2.2.2⟩

end Parameters

/-! ### 2. Weight distribution and weight enumerator of lifted Simplex codes -/

section LiftedSimplexWD

/-- The weight `w_r = q^(m - r) * (q^r - 1) / (q - 1)` of codewords corresponding to rank-`r`
matrices in the lifted Simplex code `S_{(q, m)}(q | q^ℓ)`. -/
def simplexWeight (q m r : ℕ) : ℕ :=
  q ^ (m - r) * (q ^ r - 1) / (q - 1)

/-- Definitional expansion of `simplexWeight`. -/
theorem simplexWeight_def (q m r : ℕ) :
    simplexWeight q m r = q ^ (m - r) * (q ^ r - 1) / (q - 1) := by rfl

private lemma div_sub_one_eq_sum_range {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (q ^ k - 1) / (q - 1) = ∑ i ∈ Finset.range k, q ^ i := by
  have hmul : qBinom q k 1 * (q - 1) = q ^ k - 1 := qBinom_one_right_mul_sub_one q k
  rw [← hmul, Nat.mul_div_left _ (by omega), qBinom_one_right]

private lemma simplexWeight_eq_mul_sum_range {q m r : ℕ} (hq : 2 ≤ q) :
    simplexWeight q m r = q ^ (m - r) * ∑ i ∈ Finset.range r, q ^ i := by
  have hdvd : (q - 1) ∣ (q ^ r - 1) := by
    rw [← qBinom_one_right_mul_sub_one q r]
    exact dvd_mul_left _ _
  rw [simplexWeight_def, Nat.mul_div_assoc _ hdvd, div_sub_one_eq_sum_range hq r]

private lemma simplexWeight_eq_sub {q m r : ℕ} (hq : 2 ≤ q) (hr : r ≤ m) :
    simplexWeight q m r = (q ^ m - 1) / (q - 1) - (q ^ (m - r) - 1) / (q - 1) := by
  rw [simplexWeight_eq_mul_sum_range hq, div_sub_one_eq_sum_range hq m,
    div_sub_one_eq_sum_range hq (m - r)]
  have hsplit : ∑ i ∈ Finset.range m, q ^ i =
      ∑ i ∈ Finset.range (m - r), q ^ i + ∑ i ∈ Finset.Ico (m - r) m, q ^ i :=
    (Finset.sum_range_add_sum_Ico _ (Nat.sub_le m r)).symm
  have hshift : ∑ i ∈ Finset.Ico (m - r) m, q ^ i =
      q ^ (m - r) * ∑ i ∈ Finset.range r, q ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - (m - r))
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨(m - r) + j, Finset.mem_Ico.mpr ⟨by omega,
        by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi; rw [← pow_add, Nat.add_sub_cancel' hi.1])
  omega

private lemma simplexWeight_zero (q m : ℕ) : simplexWeight q m 0 = 0 := by
  simp [simplexWeight_def]

private lemma simplexWeight_pos {q m r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    0 < simplexWeight q m r := by
  rw [simplexWeight_eq_mul_sum_range hq]
  exact mul_pos (pow_pos (by omega) _) (lt_of_lt_of_le (by simp : 0 < q ^ 0)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hr)))

private lemma simplexWeight_le_card {q m r : ℕ} (hq : 2 ≤ q) (hr : r ≤ m) :
    simplexWeight q m r ≤ (q ^ m - 1) / (q - 1) := by
  rw [simplexWeight_eq_sub hq hr]
  exact Nat.sub_le _ _

private lemma sum_range_strictMono {q : ℕ} (hq : 2 ≤ q) {a b : ℕ} (hab : a < b) :
    ∑ i ∈ Finset.range a, q ^ i < ∑ i ∈ Finset.range b, q ^ i := by
  have h1 : ∑ i ∈ Finset.range a, q ^ i ≤ ∑ i ∈ Finset.range (b - 1), q ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : ∑ i ∈ Finset.range b, q ^ i = ∑ i ∈ Finset.range (b - 1), q ^ i + q ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, Finset.sum_range_succ]
  have hpos : 0 < q ^ (b - 1) := pow_pos (by omega) _
  omega

private lemma simplexWeight_strictMono {q m : ℕ} (hq : 2 ≤ q) :
    ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ ≤ m → simplexWeight q m r₁ < simplexWeight q m r₂ := by
  intro r₁ r₂ hr₁₂ hr₂m
  rw [simplexWeight_eq_sub hq (hr₁₂.le.trans hr₂m), simplexWeight_eq_sub hq hr₂m,
    div_sub_one_eq_sum_range hq m, div_sub_one_eq_sum_range hq (m - r₁),
    div_sub_one_eq_sum_range hq (m - r₂)]
  have hlt := sum_range_strictMono hq (by omega : m - r₂ < m - r₁)
  have hle : ∑ i ∈ Finset.range (m - r₁), q ^ i ≤ ∑ i ∈ Finset.range m, q ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le m r₁))
  omega

private lemma simplexWeight_injOn (q m : ℕ) (hq : 2 ≤ q) :
    Set.InjOn (simplexWeight q m) {r : ℕ | r ≤ m} := by
  intro r₁ hr₁ r₂ hr₂ heq
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · exact absurd heq (simplexWeight_strictMono hq h hr₂).ne
  · rfl
  · exact absurd heq.symm (simplexWeight_strictMono hq h hr₁).ne

private noncomputable def simplexGenMatrix (F : Type*) [Field F] (m : ℕ) :
    Matrix (Fin m) (Projectivization F (Fin m → F)) F :=
  fun r p ↦ p.rep r

private lemma simplexGenMatrix_col (F : Type*) [Field F] (m : ℕ)
    (p : Projectivization F (Fin m → F)) :
    (simplexGenMatrix F m).col p = p.rep := rfl

private lemma simplexGenMatrix_isGeneratorMatrix (F : Type*) [Field F] (m : ℕ) :
    (TauCeti.simplexCode F (Fin m → F)).IsGeneratorMatrix (simplexGenMatrix F m) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def]
  ext w
  rw [Matrix.mem_generatedBy_iff, TauCeti.mem_simplexCode]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨∑ r : Fin m, a r • LinearMap.proj r, ?_⟩
    ext p
    simp [Matrix.vecMul, dotProduct, simplexGenMatrix]
  · rintro ⟨φ, rfl⟩
    refine ⟨fun r ↦ φ (Pi.single r 1), ?_⟩
    ext p
    have hp : p.rep = ∑ r : Fin m, p.rep r • Pi.single r (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    simp only [TauCeti.projectiveEvalLinearMap_apply]
    conv_rhs => rw [hp, map_sum]
    simp [Matrix.vecMul, dotProduct, simplexGenMatrix, mul_comm]

private lemma simplexGenMatrix_linearIndependent (F : Type*) [Field F] (m : ℕ) :
    LinearIndependent F (simplexGenMatrix F m).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha r
  let φ : Module.Dual F (Fin m → F) := ∑ i : Fin m, a i • LinearMap.proj i
  have hφ : TauCeti.projectiveEvalLinearMap F (Fin m → F) φ = 0 := by
    ext p
    simpa [φ, Finset.sum_apply, simplexGenMatrix] using congrFun ha p
  have hφ0 : φ = 0 := TauCeti.projectiveEvalLinearMap_injective (by simpa using hφ)
  have hr0 := LinearMap.congr_fun hφ0 (Pi.single r 1)
  simpa [φ, Pi.single_apply] using hr0

private lemma card_filter_rep_mem_submodule {F : Type*} [Field F] [Fintype F] {m : ℕ}
    [Fintype (Projectivization F (Fin m → F))] (W : Submodule F (Fin m → F))
    [DecidablePred fun p : Projectivization F (Fin m → F) ↦ p.rep ∈ W] :
    #(Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦ p.rep ∈ W) =
      (Fintype.card F ^ Module.finrank F W - 1) / (Fintype.card F - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  let ιW := Projectivization.map W.subtype W.subtype_injective
  have hιW_inj : Function.Injective ιW :=
    Projectivization.map_injective W.subtype W.subtype_injective
  have : Finite (Projectivization F W) := Finite.of_injective ιW hιW_inj
  let _ : Fintype (Projectivization F W) := Fintype.ofFinite _
  have himg : Finset.univ.image ιW =
      Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦ p.rep ∈ W := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Projectivization.ind with | h w hw =>
      dsimp only [ιW]
      rw [Projectivization.map_mk]
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (W.subtype w) (by simpa using hw)
      have hrep : (Projectivization.mk F (W.subtype w) (by simpa using hw)).rep =
          (a : F) • w.1 := by
        simpa [Units.smul_def] using ha.symm
      rw [hrep]
      exact W.smul_mem _ w.2
    · intro hp
      exact ⟨Projectivization.mk F ⟨p.rep, hp⟩ (by simpa [Subtype.ext_iff] using p.rep_ne_zero),
        by simp [ιW, Projectivization.map_mk]⟩
  rw [← himg, Finset.card_image_of_injective _ hιW_inj, Finset.card_univ]
  have hcard := Projectivization.card'' F W
  rw [Module.natCard_eq_pow_finrank (K := F) (V := W),
    Nat.card_eq_fintype_card (α := Projectivization F W),
    Nat.card_eq_fintype_card (α := F)] at hcard
  exact hcard

private lemma finrank_ker_mulVecLin {F : Type*} [Field F] {ℓ m : ℕ}
    (B : Matrix (Fin ℓ) (Fin m) F) :
    Module.finrank F (LinearMap.ker B.mulVecLin) = m - B.rank := by
  have h := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  have hr : Module.finrank F (LinearMap.range B.mulVecLin) = B.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.range_mulVecLin]
  omega

private lemma hammingNorm_codewordOfMatrix_simplex {F K : Type*} [Field F] [Fintype F]
    [Field K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ}
    [Fintype (Projectivization F (Fin m → F))]
    (b : Module.Basis (Fin ℓ) F K) (B : Matrix (Fin ℓ) (Fin m) F) :
    hammingNorm (codewordOfMatrix b (simplexGenMatrix F m) B) =
      simplexWeight (Fintype.card F) m B.rank := by
  classical
  have hfilt : (Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦
      B *ᵥ (simplexGenMatrix F m).col p = 0) =
      (Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦
        p.rep ∈ LinearMap.ker B.mulVecLin) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [simplexGenMatrix_col, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [hammingNorm_codewordOfMatrix, card_projectivization, hfilt,
    card_filter_rep_mem_submodule, finrank_ker_mulVecLin, simplexWeight_eq_sub Fintype.one_lt_card
      (by simpa using B.rank_le_card_width)]

private lemma rankCount_rat_prod_Icc {q : ℕ} (hq : 2 ≤ q) (ℓ m r : ℕ) :
    (Matrix.rankCount q ℓ m r : ℚ) =
      ∏ j ∈ Finset.Icc 1 r,
        (((q : ℚ) ^ ℓ - (q : ℚ) ^ (j - 1)) * ((q : ℚ) ^ m - (q : ℚ) ^ (j - 1)) /
          ((q : ℚ) ^ (j - 1) * ((q : ℚ) ^ j - 1))) := by
  rw [Matrix.rankCount_rat_eq_prod_div hq, Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hnum : ∏ i ∈ Finset.range r, (((q : ℚ) ^ ℓ - (q : ℚ) ^ i) * ((q : ℚ) ^ m - (q : ℚ) ^ i)) =
      ∏ j ∈ Finset.Icc 1 r,
        (((q : ℚ) ^ ℓ - (q : ℚ) ^ (j - 1)) * ((q : ℚ) ^ m - (q : ℚ) ^ (j - 1))) := by
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ by simp)
  have hden : ∏ i ∈ Finset.range r, ((q : ℚ) ^ r - (q : ℚ) ^ i) =
      ∏ j ∈ Finset.Icc 1 r, ((q : ℚ) ^ (j - 1) * ((q : ℚ) ^ j - 1)) := by
    have hsplit : ∏ i ∈ Finset.range r, ((q : ℚ) ^ r - (q : ℚ) ^ i) =
        (∏ i ∈ Finset.range r, (q : ℚ) ^ i) *
          (∏ i ∈ Finset.range r, ((q : ℚ) ^ (r - i) - 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpow : (q : ℚ) ^ r = (q : ℚ) ^ i * (q : ℚ) ^ (r - i) := by
        rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hi).le]
      rw [hpow]; ring
    have hrefl : ∏ i ∈ Finset.range r, ((q : ℚ) ^ (r - i) - 1) =
        ∏ i ∈ Finset.range r, ((q : ℚ) ^ (i + 1) - 1) := by
      rw [← Finset.prod_range_reflect (fun k ↦ (q : ℚ) ^ (k + 1) - 1) r]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hir : i < r := Finset.mem_range.mp hi
      rw [show r - 1 - i + 1 = r - i by omega]
    rw [hsplit, hrefl, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ by simp)
  rw [hnum, hden]

private lemma rankCount_cast_prod_Icc {R : Type*} [Field R] [CharZero R] {q : ℕ} (hq : 2 ≤ q)
    (ℓ m r : ℕ) :
    ((Matrix.rankCount q ℓ m r : ℕ) : R) =
      ∏ j ∈ Finset.Icc 1 r,
        (((q : R) ^ ℓ - (q : R) ^ (j - 1)) * ((q : R) ^ m - (q : R) ^ (j - 1)) /
          ((q : R) ^ (j - 1) * ((q : R) ^ j - 1))) := by
  simpa using congrArg (Rat.cast : ℚ → R) (rankCount_rat_prod_Icc hq ℓ m r)

/-- **Weight distribution of the lifted Simplex code** (`\label{thm-liftedSimplexWD}`):
for `1 ≤ ℓ ≤ m` and a finite field extension `K / F` of degree `ℓ` (`q = |F|`),
`liftedCode K (TauCeti.simplexCode F (Fin m → F))` has `A_0 = 1`,
`A_{w_r} = Matrix.rankCount q ℓ m r` (and its rational product formula) for `1 ≤ r ≤ ℓ`, and
`A_i = 0` for all other weights. -/
theorem weightDistribution_liftedSimplexCode (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    S.weightDistribution 0 = 1 ∧
      (∀ r ∈ Finset.Icc 1 ℓ,
        S.weightDistribution (simplexWeight q m r) = Matrix.rankCount q ℓ m r ∧
        (S.weightDistribution (simplexWeight q m r) : ℚ) =
          ∏ j ∈ Finset.Icc 1 r,
            (((q : ℚ) ^ ℓ - (q : ℚ) ^ (j - 1)) * ((q : ℚ) ^ m - (q : ℚ) ^ (j - 1)) /
              ((q : ℚ) ^ (j - 1) * ((q : ℚ) ^ j - 1)))) ∧
      (∀ i : ℕ, i ≠ 0 → (∀ r ∈ Finset.Icc 1 ℓ, i ≠ simplexWeight q m r) →
        S.weightDistribution i = 0) := by
  classical
  dsimp only
  set S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K))
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have : Module.Finite F K := Module.Finite.of_finite
  let b : Module.Basis (Fin ℓ) F K := (Module.finBasis F K).reindex (finCongr hdimK)
  have hG := simplexGenMatrix_isGeneratorMatrix F m
  have hli := simplexGenMatrix_linearIndependent F m
  have hnorm_eq : ∀ B : Matrix (Fin ℓ) (Fin m) F,
      #(Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦
          B *ᵥ (simplexGenMatrix F m).col p ≠ 0) = simplexWeight q m B.rank := fun B ↦ by
    have hnorm : #(Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦
        B *ᵥ (simplexGenMatrix F m).col p ≠ 0) =
        hammingNorm (codewordOfMatrix b (simplexGenMatrix F m) B) := by simp [hammingNorm]
    rw [hnorm, hammingNorm_codewordOfMatrix_simplex]
  refine ⟨Set.weightDistribution_zero (liftedCode K _).zero_mem,
    fun r hr ↦ ?_, fun i hi0 hir ↦ ?_⟩
  · have hrℓ := (Finset.mem_Icc.mp hr).2
    have hnat : S.weightDistribution (simplexWeight q m r) = Matrix.rankCount q ℓ m r := by
      rw [weightDistribution_liftedCode_eq_card_matrices_ne_zero b hG hli]
      have hfilt : (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin m) F ↦
          #(Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦
            B *ᵥ (simplexGenMatrix F m).col p ≠ 0) = simplexWeight q m r) =
          (Finset.univ.filter fun B : Matrix (Fin ℓ) (Fin m) F ↦ B.rank = r) := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnorm_eq B]
        exact ⟨fun heq ↦ simplexWeight_injOn q m hq2 (by simpa using B.rank_le_card_width)
          (hrℓ.trans hℓm) heq, fun heq ↦ by rw [heq]⟩
      rw [hfilt, ← Matrix.natCard_fin_rank_eq (F := F) ℓ m r, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    exact ⟨hnat, by rw [hnat, rankCount_rat_prod_Icc hq2]⟩
  · rw [weightDistribution_liftedCode_eq_card_matrices_ne_zero b hG hli, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro B _ hB
    rw [hnorm_eq B] at hB
    have hrank_le : B.rank ≤ ℓ := by simpa using B.rank_le_card_height
    by_cases h0 : B.rank = 0
    · rw [h0, simplexWeight_zero] at hB
      exact hi0 hB.symm
    · exact hir B.rank (Finset.mem_Icc.mpr ⟨by omega, hrank_le⟩) hB.symm

private lemma sum_range_simplexWeights {M : Type*} [AddCommMonoid M]
    {q m ℓ n : ℕ} (hq : 2 ≤ q) (hℓm : ℓ ≤ m) (hn : n = (q ^ m - 1) / (q - 1))
    (g : ℕ → M) (hzero : ∀ w, w ≠ 0 → (∀ r ∈ Finset.Icc 1 ℓ, w ≠ simplexWeight q m r) → g w = 0) :
    ∑ w ∈ Finset.range (n + 1), g w = g 0 + ∑ r ∈ Finset.Icc 1 ℓ, g (simplexWeight q m r) := by
  let S_img : Finset ℕ := (Finset.Icc 1 ℓ).image (simplexWeight q m)
  let T : Finset ℕ := insert 0 S_img
  have hf_inj : Set.InjOn (simplexWeight q m) (Finset.Icc 1 ℓ : Set ℕ) := fun r₁ hr₁ r₂ hr₂ ↦
    simplexWeight_injOn q m hq ((Finset.mem_Icc.mp hr₁).2.trans hℓm)
      ((Finset.mem_Icc.mp hr₂).2.trans hℓm)
  have hT_sub : T ⊆ Finset.range (n + 1) := fun w hw ↦ by
    simp only [T, S_img, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hw
    rw [Finset.mem_range, hn]
    rcases hw with rfl | ⟨r, ⟨_, hrℓ⟩, rfl⟩
    · omega
    · exact Nat.lt_succ_of_le (simplexWeight_le_card hq (hrℓ.trans hℓm))
  have hsum_T : ∑ w ∈ Finset.range (n + 1), g w = ∑ w ∈ T, g w := by
    symm
    refine Finset.sum_subset hT_sub fun w _ hwT ↦ ?_
    simp only [T, S_img, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hwT
    exact hzero w hwT.1 fun r hr heq ↦ hwT.2 r hr heq.symm
  have h0_not_S : 0 ∉ S_img := by
    simp only [S_img, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    exact fun r hr heq ↦ (simplexWeight_pos hq hr.1).ne' heq
  rw [hsum_T, Finset.sum_insert h0_not_S, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ ↦ hf_inj hr₁ hr₂)]

/-- **Univariate weight polynomial of the lifted Simplex code** (`\label{thm-liftedSimplexWD}`):
for `ℓ ≤ m` and `Module.finrank F K = ℓ`, `weightPolynomial` equals
`1 + ∑ r ∈ Finset.Icc 1 ℓ, C (Matrix.rankCount q ℓ m r : ℤ) * X ^ (simplexWeight q m r)`. -/
theorem weightPolynomial_liftedSimplexCode (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    S.weightPolynomial =
      1 + ∑ r ∈ Finset.Icc 1 ℓ,
        Polynomial.C (Matrix.rankCount q ℓ m r : ℤ) * Polynomial.X ^ (simplexWeight q m r) := by
  dsimp only
  set S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K))
  have ⟨h0, hmid, hother⟩ := weightDistribution_liftedSimplexCode F K hℓm hdimK
  rw [Set.weightPolynomial_def, sum_range_simplexWeights Fintype.one_lt_card hℓm
    (card_projectivization F m)
    (fun w ↦ Polynomial.monomial w (S.weightDistribution w : ℤ))
    (fun w hw1 hw2 ↦ by rw [hother w hw1 hw2]; simp), h0]
  simp only [Nat.cast_one, Polynomial.monomial_zero_left]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [(hmid r hr).1, Polynomial.C_mul_X_pow_eq_monomial]

/-- **Rational weight polynomial of the lifted Simplex code** (`\label{thm-liftedSimplexWD}`):
exact formula in `ℚ[X]` with the product-over-`j` coefficients from the paper. -/
theorem weightPolynomial_liftedSimplexCode_map_rat (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    S.weightPolynomial.map (Int.castRingHom ℚ) =
      1 + ∑ r ∈ Finset.Icc 1 ℓ,
        Polynomial.C (∏ j ∈ Finset.Icc 1 r,
          (((q : ℚ) ^ ℓ - (q : ℚ) ^ (j - 1)) * ((q : ℚ) ^ m - (q : ℚ) ^ (j - 1)) /
            ((q : ℚ) ^ (j - 1) * ((q : ℚ) ^ j - 1)))) *
          Polynomial.X ^ (simplexWeight q m r) := by
  dsimp only
  rw [weightPolynomial_liftedSimplexCode F K hℓm hdimK, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_natCast,
    rankCount_rat_prod_Icc Fintype.one_lt_card]

/-- **Bivariate homogeneous weight enumerator of the lifted Simplex code**
(`\label{thm-liftedSimplexWD}`). -/
theorem weightEnumerator_liftedSimplexCode (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    let n := Fintype.card (Projectivization F (Fin m → F))
    S.weightEnumerator =
      MvPolynomial.X 0 ^ n +
        ∑ r ∈ Finset.Icc 1 ℓ,
          MvPolynomial.C (Matrix.rankCount q ℓ m r : ℤ) *
            MvPolynomial.X 0 ^ (n - simplexWeight q m r) *
            MvPolynomial.X 1 ^ simplexWeight q m r := by
  dsimp only
  set S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K))
  set n := Fintype.card (Projectivization F (Fin m → F))
  have ⟨h0, hmid, hother⟩ := weightDistribution_liftedSimplexCode F K hℓm hdimK
  rw [Set.weightEnumerator_def, sum_range_simplexWeights Fintype.one_lt_card hℓm
    (card_projectivization F m)
    (fun w ↦ MvPolynomial.C (S.weightDistribution w : ℤ) *
      MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w)
    (fun w hw1 hw2 ↦ by rw [hother w hw1 hw2]; simp), h0]
  simp only [Nat.cast_one, map_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [(hmid r hr).1]

end LiftedSimplexWD

/-! ### 3. Two-weight (`ℓ = 2`) and three-weight (`ℓ = 3`) lifted Simplex codes -/

section TwoAndThreeWeightCorollaries

private lemma simplexWeight_one {q m : ℕ} (hq : 2 ≤ q) :
    simplexWeight q m 1 = q ^ (m - 1) := by
  simp [simplexWeight_eq_mul_sum_range hq]

private lemma simplexWeight_two {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) :
    simplexWeight q m 2 = q ^ (m - 1) + q ^ (m - 2) := by
  rw [simplexWeight_eq_mul_sum_range hq, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
    pow_one, mul_add, mul_one, ← pow_succ, show m - 2 + 1 = m - 1 by omega, add_comm]

private lemma simplexWeight_three {q m : ℕ} (hq : 2 ≤ q) (hm : 3 ≤ m) :
    simplexWeight q m 3 = q ^ (m - 1) + q ^ (m - 2) + q ^ (m - 3) := by
  rw [simplexWeight_eq_mul_sum_range hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, mul_add, mul_add, mul_one]
  have h1 : q ^ (m - 3) * q = q ^ (m - 2) := by
    rw [← pow_succ, show m - 3 + 1 = m - 2 by omega]
  have h2 : q ^ (m - 3) * q ^ 2 = q ^ (m - 1) := by
    rw [← pow_add, show m - 3 + 2 = m - 1 by omega]
  rw [h1, h2]
  omega

private lemma rankCount_two_one (q m : ℕ) :
    Matrix.rankCount q 2 m 1 = (q + 1) * (q ^ m - 1) := by
  rw [Matrix.rankCount_eq_qBinom_mul_prod, qBinom_one_right, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one, Finset.prod_range_one, pow_zero, add_comm]

private lemma rankCount_two_two (q m : ℕ) :
    Matrix.rankCount q 2 m 2 = (q ^ m - q) * (q ^ m - 1) := by
  rw [Matrix.rankCount_eq_qBinom_mul_prod, qBinom_self, one_mul, Finset.prod_range_succ,
    Finset.prod_range_one, pow_zero, pow_one, mul_comm]

private lemma rankCount_three_one (q m : ℕ) :
    Matrix.rankCount q 3 m 1 = (q ^ 2 + q + 1) * (q ^ m - 1) := by
  rw [Matrix.rankCount_eq_qBinom_mul_prod, qBinom_one_right, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Finset.prod_range_one,
    pow_zero]
  ring

private lemma rankCount_three_two (q m : ℕ) :
    Matrix.rankCount q 3 m 2 = (q ^ 2 + q + 1) * (q ^ m - 1) * (q ^ m - q) := by
  rw [Matrix.rankCount_eq_qBinom_mul_prod, show (2 : ℕ) = 3 - 1 by rfl,
    qBinom_symm q (by omega : 1 ≤ 3), qBinom_one_right, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Finset.prod_range_succ,
    Finset.prod_range_one, pow_zero, pow_one]
  ring

private lemma rankCount_three_three (q m : ℕ) :
    Matrix.rankCount q 3 m 3 = (q ^ m - 1) * (q ^ m - q) * (q ^ m - q ^ 2) := by
  rw [Matrix.rankCount_eq_qBinom_mul_prod, qBinom_self, one_mul, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one]

/-- **Two-weight lifted Simplex code** (`\label{cor-2wtcode}`): for `m ≥ 2` and a quadratic
extension `K / F` (`q = |F|`), `liftedCode K (simplexCode F (Fin m → F))` has weight polynomial
`1 + (q + 1)(q^m - 1) X^(q^(m-1)) + (q^m - q)(q^m - 1) X^(q^(m-1) + q^(m-2))`. -/
theorem weightPolynomial_liftedSimplexCode_two (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m : ℕ} (hm : 2 ≤ m)
    (hdimK : Module.finrank F K = 2) [Fintype (Projectivization F (Fin m → F))] :
    let S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    S.weightPolynomial =
      1 + Polynomial.C (((q + 1) * (q ^ m - 1) : ℕ) : ℤ) * Polynomial.X ^ (q ^ (m - 1)) +
        Polynomial.C (((q ^ m - q) * (q ^ m - 1) : ℕ) : ℤ) *
          Polynomial.X ^ (q ^ (m - 1) + q ^ (m - 2)) := by
  dsimp only
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hwp := weightPolynomial_liftedSimplexCode F K hm hdimK
  dsimp only at hwp
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hwp, hIcc, Finset.sum_pair (by decide), simplexWeight_one hq2, simplexWeight_two hq2 hm,
    rankCount_two_one, rankCount_two_two]
  ring

/-- **Three-weight lifted Simplex code** (`\label{cor-3wtcode}`): for `m ≥ 3` and a cubic
extension `K / F` (`q = |F|`), `liftedCode K (simplexCode F (Fin m → F))` has weight polynomial
`1 + (q^2 + q + 1)(q^m - 1) X^(q^(m-1)) + (q^2 + q + 1)(q^m - 1)(q^m - q) X^(q^(m-1) + q^(m-2)) +
(q^m - 1)(q^m - q)(q^m - q^2) X^(q^(m-1) + q^(m-2) + q^(m-3))`. -/
theorem weightPolynomial_liftedSimplexCode_three (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m : ℕ} (hm : 3 ≤ m)
    (hdimK : Module.finrank F K = 3) [Fintype (Projectivization F (Fin m → F))] :
    let S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    S.weightPolynomial =
      1 +
        Polynomial.C (((q ^ 2 + q + 1) * (q ^ m - 1) : ℕ) : ℤ) * Polynomial.X ^ (q ^ (m - 1)) +
        Polynomial.C (((q ^ 2 + q + 1) * (q ^ m - 1) * (q ^ m - q) : ℕ) : ℤ) *
          Polynomial.X ^ (q ^ (m - 1) + q ^ (m - 2)) +
        Polynomial.C (((q ^ m - 1) * (q ^ m - q) * (q ^ m - q ^ 2) : ℕ) : ℤ) *
          Polynomial.X ^ (q ^ (m - 1) + q ^ (m - 2) + q ^ (m - 3)) := by
  dsimp only
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hwp := weightPolynomial_liftedSimplexCode F K hm hdimK
  dsimp only at hwp
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hwp, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    simplexWeight_one hq2, simplexWeight_two hq2 (by omega), simplexWeight_three hq2 hm,
    rankCount_three_one, rankCount_three_two, rankCount_three_three]
  ring

end TwoAndThreeWeightCorollaries

/-! ### 4. Support $2$-designs, subspace classification, exact $\lambda_r$, and Examples 21–22 -/

section LiftedSimplexDesigns

/-- Closed-form intersection multiplicity `λ_r` for the $2$-design of weight-`w_r` support blocks
of `S_{(q, m)}(q | q^ℓ)` (`1 ≤ r ≤ ℓ ≤ m`), counting `(m - r)`-dimensional subspaces of `F^m`
avoiding two given points of `PG(m - 1, F)`. -/
def liftedSimplexLambda (q m r : ℕ) : ℕ :=
  qBinom q m (m - r) + (if 2 ≤ m - r then qBinom q (m - 2) (m - r - 2) else 0) -
    2 * (if 1 ≤ m - r then qBinom q (m - 1) (m - r - 1) else 0)

/-- Definitional expansion of `liftedSimplexLambda`. -/
theorem liftedSimplexLambda_def (q m r : ℕ) :
    liftedSimplexLambda q m r =
      qBinom q m (m - r) + (if 2 ≤ m - r then qBinom q (m - 2) (m - r - 2) else 0) -
        2 * (if 1 ≤ m - r then qBinom q (m - 1) (m - r - 1) else 0) := by rfl

/-- Projective complement of a subspace `W ≤ F^m` inside `Projectivization F (Fin m → F)`. -/
noncomputable def projCompl (F : Type*) [Field F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] (W : Submodule F (Fin m → F)) :
    Finset (Projectivization F (Fin m → F)) :=
  (by classical exact Finset.univ.filter fun p ↦ p.rep ∉ W)

/-- Definitional expansion of `projCompl`. -/
theorem projCompl_def (F : Type*) [Field F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] (W : Submodule F (Fin m → F)) :
    projCompl F m W = (by classical exact Finset.univ.filter fun p ↦ p.rep ∉ W) := by rfl

/-- Membership in `projCompl F m W` holds iff `p.rep ∉ W`. -/
@[simp, grind =]
theorem mem_projCompl (F : Type*) [Field F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))]
    {W : Submodule F (Fin m → F)} {p : Projectivization F (Fin m → F)} :
    p ∈ projCompl F m W ↔ p.rep ∉ W := by
  classical
  rw [projCompl_def]
  simp

private lemma projCompl_injective (F : Type*) [Field F] (m : ℕ)
    [Fintype (Projectivization F (Fin m → F))] :
    Function.Injective (projCompl F m) := by
  intro W₁ W₂ h
  ext v
  by_cases hv : v = 0
  · subst hv; simp
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
    set p := Projectivization.mk F v hv
    have hp : (a : F) • v = p.rep := by simpa [Units.smul_def] using ha
    have hmem : p.rep ∈ W₁ ↔ p.rep ∈ W₂ := by
      have hp1 := Finset.ext_iff.mp h p
      rw [mem_projCompl, mem_projCompl] at hp1
      tauto
    have hW : ∀ W : Submodule F (Fin m → F), v ∈ W ↔ p.rep ∈ W := fun W ↦ by
      rw [← hp]
      exact ⟨fun hvW ↦ W.smul_mem _ hvW, fun hav ↦ by
        simpa [inv_smul_smul₀ a.ne_zero] using W.smul_mem (a⁻¹ : F) hav⟩
    exact (hW W₁).trans (hmem.trans (hW W₂).symm)

private lemma exists_matrix_ker_eq {F : Type*} [Field F] {m ℓ r : ℕ} (hrℓ : r ≤ ℓ)
    {W : Submodule F (Fin m → F)} (hW : Module.finrank F W = m - r) (hrm : r ≤ m) :
    ∃ B : Matrix (Fin ℓ) (Fin m) F, LinearMap.ker B.mulVecLin = W := by
  have hdimQ : Module.finrank F ((Fin m → F) ⧸ W) = r := by
    have h := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hW] at h
    omega
  let e : ((Fin m → F) ⧸ W) ≃ₗ[F] (Fin r → F) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hdimQ])
  let ι : (Fin r → F) →ₗ[F] (Fin ℓ → F) :=
    { toFun := fun v i ↦ if h : i.1 < r then v ⟨i.1, h⟩ else 0
      map_add' := fun u v ↦ by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c v ↦ by ext i; dsimp; split_ifs <;> simp }
  have hι : Function.Injective ι := fun u v huv ↦ by
    ext j
    simpa [ι, j.2] using congrFun huv ⟨j.1, j.2.trans_le hrℓ⟩
  let T : (Fin m → F) →ₗ[F] (Fin ℓ → F) := ι.comp (e.toLinearMap.comp W.mkQ)
  let B : Matrix (Fin ℓ) (Fin m) F := fun i j ↦ T (Pi.single j 1) i
  refine ⟨B, ?_⟩
  have hBT : B.mulVecLin = T := LinearMap.ext fun v ↦ funext fun i ↦ by
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [Matrix.mulVecLin_apply]
    conv_rhs => rw [hv, map_sum]
    simp [B, Matrix.mulVec, dotProduct, mul_comm]
  rw [hBT]
  ext x
  simp only [T, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [show ι (e (W.mkQ x)) = 0 ↔ e (W.mkQ x) = 0 from map_eq_zero_iff ι hι,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- **Subspace classification of support blocks of the lifted Simplex code**:
for `1 ≤ r ≤ ℓ ≤ m` and `[Module.finrank F K = ℓ]`, a subset `S` is a weight-`w_r` support block
of `liftedCode K (TauCeti.simplexCode F (Fin m → F))` iff `S = projCompl F m W` for an
`(m - r)`-dimensional subspace `W ≤ F^m`. -/
theorem supportBlocks_liftedSimplexCode_iff_exists_finrank (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {m ℓ r : ℕ} (_hr : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))]
    (S : Finset (Projectivization F (Fin m → F))) :
    S ∈ (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).supportBlocks
        (simplexWeight (Fintype.card F) m r) ↔
      ∃ W : Submodule F (Fin m → F), Module.finrank F W = m - r ∧ S = projCompl F m W := by
  classical
  have : Module.Finite F K := Module.Finite.of_finite
  let _ : DecidableEq K := Classical.decEq K
  let b : Module.Basis (Fin ℓ) F K := (Module.finBasis F K).reindex (finCongr hdimK)
  have hG := simplexGenMatrix_isGeneratorMatrix F m
  have hli := simplexGenMatrix_linearIndependent F m
  rw [Set.mem_supportBlocks_iff_hammingNorm]
  constructor
  · rintro ⟨x, hx, hwt, rfl⟩
    let B : Matrix (Fin ℓ) (Fin m) F := (matrixToLiftedCodeEquiv b hG hli).symm ⟨x, hx⟩
    have hx_eq : x = codewordOfMatrix b (simplexGenMatrix F m) B := by
      have h := congrArg Subtype.val ((matrixToLiftedCodeEquiv b hG hli).apply_symm_apply ⟨x, hx⟩)
      rw [coe_matrixToLiftedCodeEquiv_apply] at h
      exact h.symm
    rw [hx_eq] at hwt ⊢
    rw [hammingNorm_codewordOfMatrix_simplex] at hwt
    have hrank : B.rank = r := simplexWeight_injOn (Fintype.card F) m Fintype.one_lt_card
      (by simpa using B.rank_le_card_width) (hrℓ.trans hℓm) hwt
    refine ⟨LinearMap.ker B.mulVecLin, by rw [finrank_ker_mulVecLin, hrank], ?_⟩
    ext p
    rw [Function.mem_hammingSupport, mem_projCompl, ne_eq, codewordOfMatrix_apply_eq_zero_iff,
      simplexGenMatrix_col, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨B, hker⟩ := exists_matrix_ker_eq hrℓ hW (hrℓ.trans hℓm)
    have hrank : B.rank = r := by
      have h := finrank_ker_mulVecLin B
      rw [hker, hW] at h
      have hle : B.rank ≤ m := by simpa using B.rank_le_card_width
      have hrm : r ≤ m := hrℓ.trans hℓm
      omega
    refine ⟨codewordOfMatrix b (simplexGenMatrix F m) B,
      by rw [← coe_matrixToLiftedCodeEquiv_apply b hG hli B]; exact Subtype.prop _,
      by rw [hammingNorm_codewordOfMatrix_simplex, hrank], ?_⟩
    ext p
    rw [Function.mem_hammingSupport, mem_projCompl, ne_eq, codewordOfMatrix_apply_eq_zero_iff,
      simplexGenMatrix_col, ← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- **Exact block count of support designs of lifted Simplex codes**: for `1 ≤ r ≤ ℓ ≤ m`,
`#(supportBlocks w_r) = qBinom q m (m - r)`. -/
theorem card_supportBlocks_liftedSimplexCode (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {m ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    #((liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).supportBlocks
        (simplexWeight (Fintype.card F) m r)) =
      qBinom (Fintype.card F) m (m - r) := by
  classical
  have hset : (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).supportBlocks
        (simplexWeight (Fintype.card F) m r) =
      (Finset.univ.filter fun W : Submodule F (Fin m → F) ↦
        Module.finrank F W = m - r).image (projCompl F m) := by
    ext S
    rw [supportBlocks_liftedSimplexCode_iff_exists_finrank F K hr hrℓ hℓm hdimK]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨W, hW, hS⟩ ↦ ⟨W, hW, hS.symm⟩, fun ⟨W, hW, hS⟩ ↦ ⟨W, hW, hS.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ (projCompl_injective F m),
    Submodule.card_finrank_eq (m - r), Module.finrank_fin_fun]

private lemma card_filter_le_and_finrank_eq {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (U : Submodule F (Fin m → F)) {d k : ℕ} (hU : Module.finrank F U = d)
    [DecidablePred fun W : Submodule F (Fin m → F) ↦ U ≤ W ∧ Module.finrank F W = k] :
    #(Finset.univ.filter fun W : Submodule F (Fin m → F) ↦ U ≤ W ∧ Module.finrank F W = k) =
      if d ≤ k then qBinom (Fintype.card F) (m - d) (k - d) else 0 := by
  classical
  rw [Finset.filter_congr_decidable]
  by_cases hdk : d ≤ k
  · simp only [hdk, ↓reduceIte]
    have hflt : (Finset.univ.filter fun W : Submodule F (Fin m → F) ↦
        U ≤ W ∧ Module.finrank F W = k) =
        (Finset.univ.filter fun W : Submodule F (Fin m → F) ↦
          U ≤ W ∧ W ≤ ⊤ ∧ Module.finrank F W = Module.finrank F U + (k - d)) := by
      ext W; simp [hU, Nat.add_sub_of_le hdk]
    rw [hflt, Submodule.card_le_and_le_and_finrank_eq le_top (k - d),
      finrank_top, Module.finrank_fin_fun, hU]
  · simp only [hdk, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro W _ ⟨hle, hW⟩
    have hmon := Submodule.finrank_mono hle
    omega

private lemma exists_finrank_notMem_pair {F : Type*} [Field F] {m r : ℕ} (hr : 1 ≤ r)
    (hrm : r ≤ m) {p₁ p₂ : Projectivization F (Fin m → F)} (hne : p₁ ≠ p₂) :
    ∃ W : Submodule F (Fin m → F), Module.finrank F W = m - r ∧
      ¬ (p₁.submodule ≤ W) ∧ ¬ (p₂.submodule ≤ W) := by
  have hli : LinearIndependent F ![p₁.rep, p₂.rep] :=
    Projectivization.linearIndependent_pair_iff_ne.mpr hne
  let S₁₂ := Submodule.span F (Set.range ![p₁.rep, p₂.rep])
  let b₁₂ : Module.Basis (Fin 2) F S₁₂ := Module.Basis.span hli
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S₁₂
  let ψ : S₁₂ →ₗ[F] F := b₁₂.constr F ![1, 1]
  let φ : (Fin m → F) →ₗ[F] F :=
    ψ.comp ((LinearMap.fst F S₁₂ C).comp (Submodule.prodEquivOfIsCompl S₁₂ C hC).symm.toLinearMap)
  have heval : ∀ (j : Fin 2) (v : Fin m → F) (hv : v = ![p₁.rep, p₂.rep] j), φ v = 1 := by
    intro j v hv
    subst hv
    have hm : ![p₁.rep, p₂.rep] j ∈ S₁₂ := Submodule.subset_span ⟨j, rfl⟩
    have hs : (Submodule.prodEquivOfIsCompl S₁₂ C hC).symm (![p₁.rep, p₂.rep] j) =
        (⟨![p₁.rep, p₂.rep] j, hm⟩, 0) :=
      (Submodule.prodEquivOfIsCompl S₁₂ C hC).symm_apply_eq.mpr (by simp)
    have hbj : b₁₂ j = ⟨![p₁.rep, p₂.rep] j, hm⟩ := Module.Basis.span_apply hli j
    change ψ ((LinearMap.fst F S₁₂ C)
      ((Submodule.prodEquivOfIsCompl S₁₂ C hC).symm (![p₁.rep, p₂.rep] j))) = 1
    rw [hs, LinearMap.fst_apply, ← hbj, Module.Basis.constr_basis]
    fin_cases j <;> rfl
  have hφ1 : φ p₁.rep = 1 := heval 0 p₁.rep rfl
  have hφ2 : φ p₂.rep = 1 := heval 1 p₂.rep rfl
  have hker : Module.finrank F (LinearMap.ker φ) = m - 1 := by
    have hsurj : Function.Surjective φ := fun a ↦ ⟨a • p₁.rep, by simp [hφ1]⟩
    have hrk := φ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrk
    omega
  obtain ⟨W, hW_le, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (LinearMap.ker φ)
    (by rw [hker]; omega : m - r ≤ Module.finrank F (LinearMap.ker φ))
  refine ⟨W, hW_dim, fun hp₁ ↦ ?_, fun hp₂ ↦ ?_⟩
  · have hmem : p₁.rep ∈ W := hp₁ (by
      rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
    exact one_ne_zero (hφ1 ▸ LinearMap.mem_ker.mp (hW_le hmem))
  · have hmem : p₂.rep ∈ W := hp₂ (by
      rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _)
    exact one_ne_zero (hφ2 ▸ LinearMap.mem_ker.mp (hW_le hmem))

/-- **Exact $2$-design theorem for lifted Simplex codes**
(strengthening `\label{thm-liftedSimplexCodeDesigns2}` with the exact closed-form `λ_r`):
for `m ≥ 2`, `1 ≤ r ≤ ℓ ≤ m`, and `[Module.finrank F K = ℓ]`, the weight-`w_r` support blocks of
`liftedCode K (TauCeti.simplexCode F (Fin m → F))` form a simple
`2-((q^m - 1)/(q - 1), w_r, liftedSimplexLambda q m r)` design. -/
theorem liftedSimplexCode_supportBlocks_isTDesign_two_lambda (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {m ℓ r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrℓ : r ≤ ℓ)
    (hℓm : ℓ ≤ m) (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let q := Fintype.card F
    ((liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).supportBlocks
        (simplexWeight q m r)).IsTDesign
      2 ((q ^ m - 1) / (q - 1)) (simplexWeight q m r) (liftedSimplexLambda q m r) := by
  classical
  dsimp only
  set q := Fintype.card F
  set B := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K)).supportBlocks (simplexWeight q m r)
  have hcard_V : Fintype.card (Projectivization F (Fin m → F)) = (q ^ m - 1) / (q - 1) :=
    card_projectivization F m
  have hpair : ∀ T : Finset (Projectivization F (Fin m → F)), #T = 2 →
      #(B.filter (T ⊆ ·)) = liftedSimplexLambda q m r ∧ 0 < #(B.filter (T ⊆ ·)) := by
    intro T hT
    obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
    let U : Finset (Submodule F (Fin m → F)) :=
      Finset.univ.filter fun W ↦ Module.finrank F W = m - r
    let P₁ : Finset (Submodule F (Fin m → F)) :=
      Finset.univ.filter fun W ↦ p₁.submodule ≤ W ∧ Module.finrank F W = m - r
    let P₂ : Finset (Submodule F (Fin m → F)) :=
      Finset.univ.filter fun W ↦ p₂.submodule ≤ W ∧ Module.finrank F W = m - r
    have hsub_iff : ∀ S, S ∈ B ↔
        ∃ W : Submodule F (Fin m → F), Module.finrank F W = m - r ∧ S = projCompl F m W :=
      supportBlocks_liftedSimplexCode_iff_exists_finrank F K hr hrℓ hℓm hdimK
    have hmem_sub : ∀ (p : Projectivization F (Fin m → F)) (W : Submodule F (Fin m → F)),
        p ∈ projCompl F m W ↔ ¬ (p.submodule ≤ W) := fun p W ↦ by
      rw [mem_projCompl, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    have hbij : #(B.filter ({p₁, p₂} ⊆ ·)) = #(U \ (P₁ ∪ P₂)) := by
      refine Finset.card_bij'
        (fun S hS ↦ Classical.choose ((hsub_iff S).mp (Finset.mem_filter.mp hS).1))
        (fun W _ ↦ projCompl F m W) ?_ ?_ ?_ ?_
      · intro S hS
        have hS' := Finset.mem_filter.mp hS
        have hspec := Classical.choose_spec ((hsub_iff S).mp hS'.1)
        simp only [U, P₁, P₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, hspec.1⟩, ?_⟩
        rintro (⟨_, hp₁, _⟩ | ⟨_, hp₂, _⟩)
        · exact (hmem_sub p₁ _).mp (hspec.2 ▸ hS'.2 (Finset.mem_insert_self p₁ {p₂})) hp₁
        · exact (hmem_sub p₂ _).mp
            (hspec.2 ▸ hS'.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))) hp₂
      · intro W hW
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
          Finset.mem_filter] at hW
        refine Finset.mem_filter.mpr ⟨(hsub_iff _).mpr ⟨W, hW.1.2, rfl⟩, fun p hp ↦ ?_⟩
        rw [hmem_sub]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact fun hp₁ ↦ hW.2 (Or.inl ⟨Finset.mem_univ _, hp₁, hW.1.2⟩)
        · exact fun hp₂ ↦ hW.2 (Or.inr ⟨Finset.mem_univ _, hp₂, hW.1.2⟩)
      · intro S hS
        exact (Classical.choose_spec ((hsub_iff S).mp (Finset.mem_filter.mp hS).1)).2.symm
      · intro W hW
        rw [Finset.mem_sdiff, Finset.mem_filter] at hW
        exact projCompl_injective F m (Classical.choose_spec
          ((hsub_iff (projCompl F m W)).mp ((hsub_iff _).mpr ⟨W, hW.1.2, rfl⟩))).2.symm
    have hU : #U = qBinom q m (m - r) := by
      simpa [U, Module.finrank_fin_fun] using
        Submodule.card_finrank_eq (F := F) (V := Fin m → F) (m - r)
    have hP1 : #P₁ = if 1 ≤ m - r then qBinom q (m - 1) (m - r - 1) else 0 :=
      card_filter_le_and_finrank_eq p₁.submodule p₁.finrank_submodule
    have hP2 : #P₂ = if 1 ≤ m - r then qBinom q (m - 1) (m - r - 1) else 0 :=
      card_filter_le_and_finrank_eq p₂.submodule p₂.finrank_submodule
    have hP12 : #(P₁ ∩ P₂) = if 2 ≤ m - r then qBinom q (m - 2) (m - r - 2) else 0 := by
      let S₁₂ := Submodule.span F (Set.range ![p₁.rep, p₂.rep])
      have hS₁₂_eq : p₁.submodule ⊔ p₂.submodule = S₁₂ := by
        rw [p₁.submodule_eq, p₂.submodule_eq, ← Submodule.span_union]
        congr 1; ext x; simp [Set.range, Fin.exists_fin_two, eq_comm, or_comm]
      have hS₁₂_dim : Module.finrank F S₁₂ = 2 := by
        rw [← Fintype.card_fin 2]
        exact finrank_span_eq_card (Projectivization.linearIndependent_pair_iff_ne.mpr hne)
      have hinter : P₁ ∩ P₂ = Finset.univ.filter fun W : Submodule F (Fin m → F) ↦
          S₁₂ ≤ W ∧ Module.finrank F W = m - r := by
        ext W; simp only [P₁, P₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, ← hS₁₂_eq, sup_le_iff]; tauto
      rw [hinter, card_filter_le_and_finrank_eq S₁₂ hS₁₂_dim]
    have hP1_sub : P₁ ⊆ U := fun _ hW ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2.2⟩
    have hP2_sub : P₂ ⊆ U := fun _ hW ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2.2⟩
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hP1_sub hP2_sub)
    have hunion := Finset.card_union_add_card_inter P₁ P₂
    have hcard_eq : #(U \ (P₁ ∪ P₂)) = liftedSimplexLambda q m r := by
      have hP1P2 : #P₁ = #P₂ := hP1.trans hP2.symm
      have heq_sub : #(U \ (P₁ ∪ P₂)) = #U + #(P₁ ∩ P₂) - 2 * #P₁ := by omega
      rw [heq_sub, liftedSimplexLambda_def, hU, hP12, hP1]
    obtain ⟨W, hW_dim, hW1, hW2⟩ := exists_finrank_notMem_pair hr (hrℓ.trans hℓm) hne
    have hne_set : (U \ (P₁ ∪ P₂)).Nonempty := ⟨W, Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_dim⟩, by
        simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto⟩⟩
    rw [hbij]
    exact ⟨hcard_eq, hne_set.card_pos⟩
  have h2 : 2 ≤ Fintype.card (Projectivization F (Fin m → F)) := by
    rw [hcard_V, div_sub_one_eq_sum_range (show 2 ≤ q from Fintype.one_lt_card) m]
    have hsub : {0, 1} ⊆ Finset.range m := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hs := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) hsub
    rw [Finset.sum_pair (by decide), pow_zero, pow_one] at hs
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    omega
  obtain ⟨T₀, _, hT₀⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using h2)
  have hpos : 0 < liftedSimplexLambda q m r := by
    have ⟨heq, hpos⟩ := hpair T₀ hT₀; omega
  exact Finset.isTDesign_iff.mpr ⟨hcard_V, hpos, fun _ hβ ↦ Set.card_of_mem_supportBlocks hβ,
    fun T hT ↦ (hpair T hT).1⟩

/-- **Support $2$-designs of lifted Simplex codes** (`\label{thm-liftedSimplexCodeDesigns2}`):
for `m ≥ 2`, `1 ≤ r ≤ ℓ ≤ m`, and `[Module.finrank F K = ℓ]`, the weight-`w_r` support blocks of
`liftedCode K (TauCeti.simplexCode F (Fin m → F))` form a simple $2$-design. -/
theorem liftedSimplexCode_supportBlocks_isTDesign_two (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [Algebra F K] {m ℓ r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) (hrℓ : r ≤ ℓ)
    (hℓm : ℓ ≤ m) (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let q := Fintype.card F
    ∃ l : ℕ, ((liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).supportBlocks
        (simplexWeight q m r)).IsTDesign
      2 ((q ^ m - 1) / (q - 1)) (simplexWeight q m r) l :=
  ⟨liftedSimplexLambda (Fintype.card F) m r,
    liftedSimplexCode_supportBlocks_isTDesign_two_lambda F K hm hr hrℓ hℓm hdimK⟩

/-- **Minimum-weight support blocks of lifted Simplex codes** (Remark `main.tex:834–843`):
for `m ≥ 1`, the weight-`q^(m - 1)` support blocks of `liftedCode K (simplexCode F (Fin m → F))`
coincide with those of the base Simplex code `simplexCode F (Fin m → F)`. -/
theorem supportBlocks_liftedSimplexCode_minWeight (F K : Type*) [Field F] [Fintype F]
    [Field K] [Algebra F K] {m : ℕ} (hm : 1 ≤ m)
    [Fintype (Projectivization F (Fin m → F))] :
    (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).supportBlocks (Fintype.card F ^ (m - 1)) =
      (TauCeti.simplexCode F (Fin m → F) :
        Set (Projectivization F (Fin m → F) → F)).supportBlocks (Fintype.card F ^ (m - 1)) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hd : (TauCeti.simplexCode F (Fin m → F) :
      Set (Projectivization F (Fin m → F) → F)).hammingMinDist =
      Fintype.card F ^ (m - 1) := by
    rw [TauCeti.hammingMinDist_simplexCode, Module.finrank_fin_fun]
  simpa [hd] using supportBlocks_liftedCode_minDist K (TauCeti.simplexCode F (Fin m → F))

/-- **Example 21 (`main.tex:845–853`)**: for `(q, m, ℓ) = (2, 4, 2)` and any quadratic extension
`K` of `ZMod 2`, `liftedCode K (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2))` has parameters
`[15, 4, 8]_4`, weight polynomial `1 + 45 X^8 + 210 X^12`, weight-`8` support blocks forming a
`2-(15, 8, 4)` design, and weight-`12` support blocks forming a `2-(15, 12, 22)` design. -/
theorem liftedSimplexCode_two_four_two_example (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)),
      let S := liftedCode K (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2))
      Fintype.card K = 4 ∧
        Fintype.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 ∧
        Module.finrank K S = 4 ∧
        (S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K)).hammingMinDist = 8 ∧
        (S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K)).weightPolynomial =
          1 + Polynomial.C (45 : ℤ) * Polynomial.X ^ 8 +
            Polynomial.C (210 : ℤ) * Polynomial.X ^ 12 ∧
        ((S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K)).supportBlocks 8).IsTDesign
          2 15 8 4 ∧
        ((S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → K)).supportBlocks 12).IsTDesign
          2 15 12 22 := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  have hcardK : Fintype.card K = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdimK]; norm_num
  have hp := liftedSimplexCode_parameters (ZMod 2) K (m := 4) (by omega)
  dsimp only at hp
  rw [ZMod.card] at hp
  have hwp := weightPolynomial_liftedSimplexCode_two (ZMod 2) K (m := 4) (by omega) hdimK
  dsimp only at hwp
  rw [ZMod.card] at hwp
  have hd1 := liftedSimplexCode_supportBlocks_isTDesign_two_lambda (ZMod 2) K (m := 4) (ℓ := 2)
    (r := 1) (by omega) (by omega) (by omega) (by omega) hdimK
  have hd2 := liftedSimplexCode_supportBlocks_isTDesign_two_lambda (ZMod 2) K (m := 4) (ℓ := 2)
    (r := 2) (by omega) (by omega) (by omega) (by omega) hdimK
  dsimp only at hd1 hd2
  rw [ZMod.card, show simplexWeight 2 4 1 = 8 by decide,
    show liftedSimplexLambda 2 4 1 = 4 by decide,
    show (2 ^ 4 - 1) / (2 - 1) = 15 by decide] at hd1
  rw [ZMod.card, show simplexWeight 2 4 2 = 12 by decide,
    show liftedSimplexLambda 2 4 2 = 22 by decide,
    show (2 ^ 4 - 1) / (2 - 1) = 15 by decide] at hd2
  refine ⟨hcardK, by simpa using hp.1, hp.2.1, by simp [hp.2.2.1], ?_, hd1, hd2⟩
  convert hwp using 1

/-- Concrete non-vacuity benchmark for Example 21 on `GaloisField 2 2`. -/
theorem liftedSimplexCode_two_four_two_galoisField_benchmark :
    ∃ (inst : DecidableEq (GaloisField 2 2)) (_ : Fintype (GaloisField 2 2))
      (_ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2))),
      let S := liftedCode (GaloisField 2 2) (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2))
      Fintype.card (GaloisField 2 2) = 4 ∧
        Fintype.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 ∧
        Module.finrank (GaloisField 2 2) S = 4 ∧
        @Set.hammingMinDist (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) _ _ (fun _ ↦ inst)
          (S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → GaloisField 2 2)) = 8 ∧
        @Set.weightPolynomial (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) _ _ _ (fun _ ↦ inst)
          (S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → GaloisField 2 2)) =
          1 + Polynomial.C (45 : ℤ) * Polynomial.X ^ 8 +
            Polynomial.C (210 : ℤ) * Polynomial.X ^ 12 ∧
        ((S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → GaloisField 2 2)).supportBlocks
          8).IsTDesign 2 15 8 4 ∧
        ((S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2) → GaloisField 2 2)).supportBlocks
          12).IsTDesign 2 15 12 22 := by
  let instK : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  let instKF : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨instP, hex⟩ := liftedSimplexCode_two_four_two_example (GaloisField 2 2)
    (GaloisField.finrank 2 (by decide))
  exact ⟨instK, instKF, instP, hex⟩

/-- **Example 22 (`\label{exam-simplex}`, `main.tex:855–863`)**: for `(q, m, ℓ) = (3, 4, 3)` and
any cubic extension `K` of `ZMod 3`,
`liftedCode K (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3))` has parameters `[40, 4, 27]_{27}`,
weight polynomial `1 + 1040 X^27 + 81120 X^36 + 449280 X^39`, support $2$-designs
`2-(40, 27, 18)`, `2-(40, 36, 105)`, and `2-(40, 39, 38)`, and its weight-`39` support blocks
form the complete design `Finset.univ.powersetCard 39`. -/
theorem liftedSimplexCode_three_four_three_example (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 3) K] (hdimK : Module.finrank (ZMod 3) K = 3) :
    ∃ _ : Fintype (Projectivization (ZMod 3) (Fin 4 → ZMod 3)),
      let S := liftedCode K (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3))
      Fintype.card K = 27 ∧
        Fintype.card (Projectivization (ZMod 3) (Fin 4 → ZMod 3)) = 40 ∧
        Module.finrank K S = 4 ∧
        (S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)).hammingMinDist = 27 ∧
        (S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)).weightPolynomial =
          1 + Polynomial.C (1040 : ℤ) * Polynomial.X ^ 27 +
            Polynomial.C (81120 : ℤ) * Polynomial.X ^ 36 +
            Polynomial.C (449280 : ℤ) * Polynomial.X ^ 39 ∧
        ((S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)).supportBlocks 27).IsTDesign
          2 40 27 18 ∧
        ((S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)).supportBlocks 36).IsTDesign
          2 40 36 105 ∧
        ((S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)).supportBlocks 39).IsTDesign
          2 40 39 38 ∧
        (S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)).supportBlocks 39 =
          Finset.univ.powersetCard 39 := by
  let _ : Fintype (Projectivization (ZMod 3) (Fin 4 → ZMod 3)) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  have hcardK : Fintype.card K = 27 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, hdimK]; norm_num
  have hp := liftedSimplexCode_parameters (ZMod 3) K (m := 4) (by omega)
  dsimp only at hp
  rw [ZMod.card] at hp
  have hn40 : Fintype.card (Projectivization (ZMod 3) (Fin 4 → ZMod 3)) = 40 := by
    simpa using hp.1
  have hwp := weightPolynomial_liftedSimplexCode_three (ZMod 3) K (m := 4) (by omega) hdimK
  dsimp only at hwp
  rw [ZMod.card] at hwp
  have hd1 := liftedSimplexCode_supportBlocks_isTDesign_two_lambda (ZMod 3) K (m := 4) (ℓ := 3)
    (r := 1) (by omega) (by omega) (by omega) (by omega) hdimK
  have hd2 := liftedSimplexCode_supportBlocks_isTDesign_two_lambda (ZMod 3) K (m := 4) (ℓ := 3)
    (r := 2) (by omega) (by omega) (by omega) (by omega) hdimK
  have hd3 := liftedSimplexCode_supportBlocks_isTDesign_two_lambda (ZMod 3) K (m := 4) (ℓ := 3)
    (r := 3) (by omega) (by omega) (by omega) (by omega) hdimK
  dsimp only at hd1 hd2 hd3
  rw [ZMod.card, show simplexWeight 3 4 1 = 27 by decide,
    show liftedSimplexLambda 3 4 1 = 18 by decide,
    show (3 ^ 4 - 1) / (3 - 1) = 40 by decide] at hd1
  rw [ZMod.card, show simplexWeight 3 4 2 = 36 by decide,
    show liftedSimplexLambda 3 4 2 = 105 by decide,
    show (3 ^ 4 - 1) / (3 - 1) = 40 by decide] at hd2
  rw [ZMod.card, show simplexWeight 3 4 3 = 39 by decide,
    show liftedSimplexLambda 3 4 3 = 38 by decide,
    show (3 ^ 4 - 1) / (3 - 1) = 40 by decide] at hd3
  have hcompl : (liftedCode K (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) :
      Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)).supportBlocks 39 =
      Finset.univ.powersetCard 39 := by
    have hsub := Set.supportBlocks_subset_powersetCard
      (liftedCode K (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) :
        Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → K)) 39
    have hcard_b := card_supportBlocks_liftedSimplexCode (ZMod 3) K (m := 4) (ℓ := 3) (r := 3)
      (by omega) (by omega) (by omega) hdimK
    rw [ZMod.card, show simplexWeight 3 4 3 = 39 by decide] at hcard_b
    have hcard_p : #(Finset.univ.powersetCard 39 :
        Finset (Finset (Projectivization (ZMod 3) (Fin 4 → ZMod 3)))) = 40 := by
      rw [Finset.card_powersetCard, Finset.card_univ, hn40]; decide
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard_b, show qBinom 3 4 (4 - 3) = 40 by decide, hcard_p])
  refine ⟨hcardK, hn40, hp.2.1, by simp [hp.2.2.1], ?_, hd1, hd2, hd3, hcompl⟩
  convert hwp using 1

/-- Concrete non-vacuity benchmark for Example 22 on `GaloisField 3 3`. -/
theorem liftedSimplexCode_three_four_three_galoisField_benchmark :
    ∃ (inst : DecidableEq (GaloisField 3 3)) (_ : Fintype (GaloisField 3 3))
      (_ : Fintype (Projectivization (ZMod 3) (Fin 4 → ZMod 3))),
      let S := liftedCode (GaloisField 3 3) (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3))
      Fintype.card (GaloisField 3 3) = 27 ∧
        Fintype.card (Projectivization (ZMod 3) (Fin 4 → ZMod 3)) = 40 ∧
        Module.finrank (GaloisField 3 3) S = 4 ∧
        @Set.hammingMinDist (Projectivization (ZMod 3) (Fin 4 → ZMod 3)) _ _ (fun _ ↦ inst)
          (S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → GaloisField 3 3)) = 27 ∧
        @Set.weightPolynomial (Projectivization (ZMod 3) (Fin 4 → ZMod 3)) _ _ _ (fun _ ↦ inst)
          (S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → GaloisField 3 3)) =
          1 + Polynomial.C (1040 : ℤ) * Polynomial.X ^ 27 +
            Polynomial.C (81120 : ℤ) * Polynomial.X ^ 36 +
            Polynomial.C (449280 : ℤ) * Polynomial.X ^ 39 ∧
        ((S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → GaloisField 3 3)).supportBlocks
          27).IsTDesign 2 40 27 18 ∧
        ((S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → GaloisField 3 3)).supportBlocks
          36).IsTDesign 2 40 36 105 ∧
        ((S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) → GaloisField 3 3)).supportBlocks
          39).IsTDesign 2 40 39 38 ∧
        (S : Set (Projectivization (ZMod 3) (Fin 4 → ZMod 3) →
          GaloisField 3 3)).supportBlocks 39 = Finset.univ.powersetCard 39 := by
  let instK : DecidableEq (GaloisField 3 3) := Classical.decEq (GaloisField 3 3)
  let instKF : Fintype (GaloisField 3 3) := Fintype.ofFinite _
  obtain ⟨instP, hex⟩ := liftedSimplexCode_three_four_three_example (GaloisField 3 3)
    (GaloisField.finrank 3 (by decide))
  exact ⟨instK, instKF, instP, hex⟩

end LiftedSimplexDesigns

/-! ### 5. Weight enumerator and support $2$-designs of lifted Hamming codes -/

section LiftedHamming

/-- **Parameters of lifted Hamming codes** (`\label{thm-liftedHammingWD}`):
for `m ≥ 2` and a field extension `K / F` (`F` finite, `q = |F|`),
`liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F))` has length `(q^m - 1)/(q - 1)`,
`K`-dimension `(q^m - 1)/(q - 1) - m`, and minimum Hamming distance `3`. -/
theorem liftedHammingCode_parameters (F K : Type*) [Field F] [Fintype F]
    [Field K] [DecidableEq K] [Algebra F K] {m : ℕ} (hm : 2 ≤ m)
    [Fintype (Projectivization F (Fin m → F))] :
    let H := liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F))
    let q := Fintype.card F
    Fintype.card (Projectivization F (Fin m → F)) = (q ^ m - 1) / (q - 1) ∧
      Module.finrank K H = (q ^ m - 1) / (q - 1) - m ∧
      (H : Set (Projectivization F (Fin m → F) → K)).hammingMinDist = 3 := by
  have hp := liftedSimplexCode_parameters F K hm
  dsimp only at hp ⊢
  rw [← hp.2.2.2.1]
  exact ⟨hp.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

private lemma natCard_liftedSimplexCode (F K : Type*) [Field F] [Fintype F] [Field K] [Finite K]
    [Algebra F K] {m ℓ : ℕ} (hdimK : Module.finrank F K = ℓ) :
    Nat.card (liftedCode K (TauCeti.simplexCode F (Fin m → F))) = Fintype.card F ^ (ℓ * m) := by
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = Fintype.card F ^ ℓ := by
    rw [Module.card_eq_pow_finrank (K := F), hdimK]
  have hdimS : Module.finrank K (liftedCode K (TauCeti.simplexCode F (Fin m → F))) = m := by
    rw [finrank_liftedCode, TauCeti.finrank_simplexCode, Module.finrank_fin_fun]
  have : Finite (liftedCode K (TauCeti.simplexCode F (Fin m → F))) := by
    let _ : Finite (Fin m → F) := inferInstance
    let _ : Finite (Projectivization F (Fin m → F)) := inferInstance
    exact Subtype.finite
  let _ : Fintype (liftedCode K (TauCeti.simplexCode F (Fin m → F))) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hcardK, hdimS, ← pow_mul]

/-- **Bivariate MacWilliams identity for lifted Hamming codes** (`\label{thm-liftedHammingWD}`):
`q^(ℓ * m) * W_{H(q|q^ℓ)}(X₀, X₁) = W_{S(q|q^ℓ)}(X₀ + (q^ℓ - 1) X₁, X₀ - X₁)` in `ℤ[X₀, X₁]`. -/
theorem natCard_mul_weightEnumerator_liftedHammingCode (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ}
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let q := Fintype.card F
    ((q ^ (ℓ * m) : ℕ) : MvPolynomial (Fin 2) ℤ) *
        (liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
          Set (Projectivization F (Fin m → F) → K)).weightEnumerator =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + ((q ^ ℓ : ℕ) - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
        (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
          Set (Projectivization F (Fin m → F) → K)).weightEnumerator := by
  dsimp only
  let _ : Fintype K := Fintype.ofFinite K
  have hdual : Submodule.euclideanDual (liftedCode K (TauCeti.simplexCode F (Fin m → F))) =
      liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) := by
    rw [euclideanDual_liftedCode, TauCeti.euclideanDual_simplexCode]
  have hcardS : Nat.card (liftedCode K (TauCeti.simplexCode F (Fin m → F))) =
      Fintype.card F ^ (ℓ * m) := natCard_liftedSimplexCode F K hdimK
  have hcardK : Nat.card K = Fintype.card F ^ ℓ := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), hdimK]
  have hmw := Submodule.natCard_mul_weightEnumerator_euclideanDual
    (liftedCode K (TauCeti.simplexCode F (Fin m → F)))
  rwa [hdual, hcardS, hcardK] at hmw

/-- **Rational univariate weight polynomial of the lifted Hamming code**
(`\label{thm-liftedHammingWD}`): expresses `(weightPolynomial H).map (Int.castRingHom ℚ)`
explicitly via MacWilliams transformation of the lifted Simplex weight polynomial. -/
theorem weightPolynomial_liftedHammingCode_map_rat (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))] :
    let H := (liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    let n := Fintype.card (Projectivization F (Fin m → F))
    H.weightPolynomial.map (Int.castRingHom ℚ) =
      Polynomial.C (((q : ℚ) ^ (ℓ * m))⁻¹) *
        ((1 + Polynomial.C ((q : ℚ) ^ ℓ - 1) * Polynomial.X) ^ n +
          ∑ r ∈ Finset.Icc 1 ℓ,
            Polynomial.C (∏ j ∈ Finset.Icc 1 r,
              (((q : ℚ) ^ ℓ - (q : ℚ) ^ (j - 1)) * ((q : ℚ) ^ m - (q : ℚ) ^ (j - 1)) /
                ((q : ℚ) ^ (j - 1) * ((q : ℚ) ^ j - 1)))) *
              (1 + Polynomial.C ((q : ℚ) ^ ℓ - 1) * Polynomial.X) ^ (n - simplexWeight q m r) *
              (1 - Polynomial.X) ^ (simplexWeight q m r)) := by
  dsimp only
  set H := (liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K))
  set S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K))
  set q := Fintype.card F
  set n := Fintype.card (Projectivization F (Fin m → F))
  have hmw := natCard_mul_weightEnumerator_liftedHammingCode F K (m := m) hdimK
  have hev := TauCeti.aeval_macWilliams_identity hmw (A := Polynomial ℚ) 1 Polynomial.X
  have hlhs : MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) H.weightEnumerator =
      H.weightPolynomial.map (Int.castRingHom ℚ) := by
    rw [Set.weightEnumerator_def, Set.weightPolynomial_def, map_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  change ((q ^ (ℓ * m) : ℕ) : Polynomial ℚ) *
      MvPolynomial.aeval (![1, Polynomial.X] : Fin 2 → Polynomial ℚ) H.weightEnumerator =
      MvPolynomial.aeval ![1 + ((q ^ ℓ : ℕ) - 1 : Polynomial ℚ) * Polynomial.X,
        1 - Polynomial.X] S.weightEnumerator at hev
  rw [hlhs] at hev
  have hrhs : MvPolynomial.aeval
      ![1 + ((q ^ ℓ : ℕ) - 1 : Polynomial ℚ) * Polynomial.X, 1 - Polynomial.X]
        S.weightEnumerator =
      (1 + Polynomial.C ((q : ℚ) ^ ℓ - 1) * Polynomial.X) ^ n +
        ∑ r ∈ Finset.Icc 1 ℓ,
          Polynomial.C (∏ j ∈ Finset.Icc 1 r,
            (((q : ℚ) ^ ℓ - (q : ℚ) ^ (j - 1)) * ((q : ℚ) ^ m - (q : ℚ) ^ (j - 1)) /
              ((q : ℚ) ^ (j - 1) * ((q : ℚ) ^ j - 1)))) *
            (1 + Polynomial.C ((q : ℚ) ^ ℓ - 1) * Polynomial.X) ^ (n - simplexWeight q m r) *
            (1 - Polynomial.X) ^ (simplexWeight q m r) := by
    have hwe := weightEnumerator_liftedSimplexCode F K hℓm hdimK
    dsimp only at hwe
    rw [hwe, map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, map_sum]
    have hcoef : (1 + ((q ^ ℓ : ℕ) - 1 : Polynomial ℚ) * Polynomial.X) =
        1 + Polynomial.C ((q : ℚ) ^ ℓ - 1) * Polynomial.X := by
      simp [Polynomial.C_sub, Polynomial.C_pow]
    rw [hcoef]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_natCast]
    rw [← Polynomial.C_eq_natCast, rankCount_rat_prod_Icc Fintype.one_lt_card]
  rw [hrhs] at hev
  have hq_pos : 0 < (q : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : ((q ^ (ℓ * m) : ℕ) : Polynomial ℚ) = Polynomial.C ((q : ℚ) ^ (ℓ * m)) := by
    simp [Polynomial.C_pow]
  rw [hcast] at hev
  calc H.weightPolynomial.map (Int.castRingHom ℚ)
      = Polynomial.C (((q : ℚ) ^ (ℓ * m))⁻¹) *
          (Polynomial.C ((q : ℚ) ^ (ℓ * m)) * H.weightPolynomial.map (Int.castRingHom ℚ)) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ (pow_pos hq_pos _).ne',
          Polynomial.C_1, one_mul]
    _ = _ := by rw [hev]

/-- **Rational substitution MacWilliams formula for the lifted Hamming code**
(`\label{thm-liftedHammingWD}`, `main.tex:885–895`): for every field `R` of characteristic `0` and
every `z : R` with `1 + ((q : R) ^ ℓ - 1) * z ≠ 0`,
`W_{H(q|q^ℓ)}(z) = q^(-ℓ m) (1 + (q^ℓ - 1) z)^n A((1 - z) / (1 + (q^ℓ - 1) z))`. -/
theorem aeval_weightPolynomial_liftedHammingCode (F K : Type*) [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank F K = ℓ) [Fintype (Projectivization F (Fin m → F))]
    {R : Type*} [Field R] [CharZero R] (z : R)
    (hz : 1 + ((Fintype.card F : R) ^ ℓ - 1) * z ≠ 0) :
    let H := (liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K))
    let q := Fintype.card F
    let n := Fintype.card (Projectivization F (Fin m → F))
    Polynomial.aeval z H.weightPolynomial =
      ((q : R) ^ (ℓ * m))⁻¹ * (1 + ((q : R) ^ ℓ - 1) * z) ^ n *
        Polynomial.aeval ((1 - z) / (1 + ((q : R) ^ ℓ - 1) * z)) S.weightPolynomial ∧
      Polynomial.aeval z H.weightPolynomial =
        ((q : R) ^ (ℓ * m))⁻¹ * (1 + ((q : R) ^ ℓ - 1) * z) ^ n *
          (1 + ∑ r ∈ Finset.Icc 1 ℓ,
            (∏ j ∈ Finset.Icc 1 r,
              (((q : R) ^ ℓ - (q : R) ^ (j - 1)) * ((q : R) ^ m - (q : R) ^ (j - 1)) /
                ((q : R) ^ (j - 1) * ((q : R) ^ j - 1)))) *
              ((1 - z) / (1 + ((q : R) ^ ℓ - 1) * z)) ^ (simplexWeight q m r)) := by
  dsimp only
  set H := (liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K))
  set S := (liftedCode K (TauCeti.simplexCode F (Fin m → F)) :
    Set (Projectivization F (Fin m → F) → K))
  set q := Fintype.card F
  set n := Fintype.card (Projectivization F (Fin m → F))
  have hmw := natCard_mul_weightEnumerator_liftedHammingCode F K (m := m) hdimK
  have hev := TauCeti.aeval_macWilliams_identity hmw (A := R) 1 z
  have haeval_wp : ∀ (C : Set (Projectivization F (Fin m → F) → K)) (x : R),
      MvPolynomial.aeval ![1, x] C.weightEnumerator = Polynomial.aeval x C.weightPolynomial := by
    intro C x
    rw [Set.weightEnumerator_def, Set.weightPolynomial_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ by simp [Polynomial.aeval_monomial]
  rw [haeval_wp H z] at hev
  have hrhs : MvPolynomial.aeval ![1 + ((q ^ ℓ : ℕ) - 1 : R) * z, 1 - z] S.weightEnumerator =
      (1 + ((q : R) ^ ℓ - 1) * z) ^ n *
        Polynomial.aeval ((1 - z) / (1 + ((q : R) ^ ℓ - 1) * z)) S.weightPolynomial := by
    set u : R := 1 + ((q : R) ^ ℓ - 1) * z
    have hu_eq : 1 + ((q ^ ℓ : ℕ) - 1 : R) * z = u := by simp [u]
    rw [hu_eq, Set.weightEnumerator_def, Set.weightPolynomial_def, map_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwle : w ≤ n := by rw [Finset.mem_range] at hw; omega
    simp only [map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Polynomial.aeval_monomial]
    change (S.weightDistribution w : R) * u ^ (n - w) * (1 - z) ^ w =
      u ^ n * ((S.weightDistribution w : R) * ((1 - z) / u) ^ w)
    rw [div_pow, show u ^ n = u ^ (n - w) * u ^ w by rw [← pow_add, Nat.sub_add_cancel hwle]]
    have hupow : u ^ w ≠ 0 := pow_ne_zero w hz
    field_simp [hupow]
  rw [hrhs] at hev
  have hqne : ((q : R) ^ (ℓ * m)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  rw [show ((q ^ (ℓ * m) : ℕ) : R) = (q : R) ^ (ℓ * m) by push_cast; rfl] at hev
  have hmain : Polynomial.aeval z H.weightPolynomial =
      ((q : R) ^ (ℓ * m))⁻¹ * (1 + ((q : R) ^ ℓ - 1) * z) ^ n *
        Polynomial.aeval ((1 - z) / (1 + ((q : R) ^ ℓ - 1) * z)) S.weightPolynomial := by
    calc Polynomial.aeval z H.weightPolynomial
        = ((q : R) ^ (ℓ * m))⁻¹ *
            (((q : R) ^ (ℓ * m)) * Polynomial.aeval z H.weightPolynomial) := by
          field_simp [hqne]
      _ = _ := by rw [hev]; ring
  refine ⟨hmain, ?_⟩
  rw [hmain, weightPolynomial_liftedSimplexCode F K hℓm hdimK]
  simp only [map_add, map_one, map_sum, map_mul, map_pow, map_natCast, Polynomial.aeval_X]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rankCount_cast_prod_Icc Fintype.one_lt_card]

/-- `pglPermSubgroup m F` is contained in the coordinate-permutation monomial automorphism group
of `TauCeti.projectiveHammingCode F (Fin m → F)` (via Berger's lemma and Euclidean duality). -/
theorem pglPermSubgroup_le_coordPermMonomialAut_projectiveHammingCode (F : Type*) [Field F]
    (m : ℕ) [Fintype (Projectivization F (Fin m → F))] :
    ProjectiveReedMuller.pglPermSubgroup m F ≤
      (TauCeti.projectiveHammingCode F (Fin m → F)).coordPermMonomialAut := by
  cases m with
  | zero =>
    intro e _
    have he1 : e = 1 := by
      ext P
      exact (P.rep_ne_zero (Subsingleton.elim P.rep 0)).elim
    rw [he1]
    exact Subgroup.one_mem _
  | succ n =>
    rw [← TauCeti.euclideanDual_simplexCode, Submodule.coordPermMonomialAut_euclideanDual,
      ← ProjectiveReedMuller.codeWith_one_rep_eq_simplexCode]
    exact ProjectiveReedMuller.pglPermSubgroup_le_coordPermMonomialAut_codeWith fun P ↦
      ⟨P.rep_ne_zero, P.mk_rep⟩

/-- **Support $2$-designs of lifted Hamming codes** (`\label{thm-liftedHammingCodeDesigns}`):
for any finite field extension `K / F` and every weight `i ≥ 3` with
`0 < A_i(liftedCode K (projectiveHammingCode F (Fin m → F)))`, the support blocks form a simple
`2-(n, i, λ_i)` design. -/
theorem liftedHammingCode_supportBlocks_isTDesign_two (F K : Type*) [Field F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] {m i : ℕ} (hi : 3 ≤ i)
    [Fintype (Projectivization F (Fin m → F))]
    (hAi : 0 < (liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).weightDistribution i) :
    ∃ l : ℕ, ((liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).supportBlocks i).IsTDesign
      2 (Fintype.card (Projectivization F (Fin m → F))) i l :=
  liftedCode_supportBlocks_isTDesign_of_isTTransitive K
    (TauCeti.projectiveHammingCode F (Fin m → F))
    (pglPermSubgroup_le_coordPermMonomialAut_projectiveHammingCode F m)
    (ProjectiveReedMuller.isMultiplyPretransitive_two_pglPermSubgroup m F) (by omega) hAi.ne'

/-- **Monomial-equivalence invariance of lifted Hamming support $2$-designs**: holds for any
linear code `C` monomially equivalent to `TauCeti.projectiveHammingCode F (Fin m → F)`. -/
theorem liftedHammingCode_supportBlocks_isTDesign_two_of_isMonomialEquivalent {F K ι : Type*}
    [Field F] [Field K] [Finite K] [DecidableEq K] [Algebra F K] [Fintype ι] {m i : ℕ}
    (hi : 3 ≤ i) [Fintype (Projectivization F (Fin m → F))] {C : TauCeti.LinearCode F ι}
    (hC : TauCeti.IsMonomialEquivalent C (TauCeti.projectiveHammingCode F (Fin m → F)))
    (hAi : 0 < (liftedCode K C : Set (ι → K)).weightDistribution i) :
    ∃ l : ℕ, ((liftedCode K C : Set (ι → K)).supportBlocks i).IsTDesign
      2 (Fintype.card ι) i l := by
  have hL := isMonomialEquivalent_liftedCode K hC
  have hAi' : 0 < (liftedCode K (TauCeti.projectiveHammingCode F (Fin m → F)) :
      Set (Projectivization F (Fin m → F) → K)).weightDistribution i := by
    rwa [← hL.weightDistribution_eq i]
  obtain ⟨l, hl⟩ := liftedHammingCode_supportBlocks_isTDesign_two F K hi hAi'
  have hcard : Fintype.card ι = Fintype.card (Projectivization F (Fin m → F)) := by
    obtain ⟨_, e, _⟩ := TauCeti.isMonomialEquivalent_iff.mp hC
    exact Fintype.card_congr e
  refine ⟨l, ?_⟩
  rw [hcard]
  exact hL.supportBlocks_isTDesign_iff.mpr hl

end LiftedHamming

end Papers.arxiv_2407_15104

end
