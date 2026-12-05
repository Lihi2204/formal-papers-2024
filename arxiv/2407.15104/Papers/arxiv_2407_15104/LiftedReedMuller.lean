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

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
public import Papers.arxiv_2407_15104.LiftedCode

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Lifted Binary Reed–Muller Codes and Their Support Designs

This module formalizes Section 5 of Cunsheng Ding, Zhonghua Sun, and Qianqian Yan, *The Support
Designs of Several Families of Lifted Linear Codes* (`arXiv:2407.15104v3`), together with an
unconditional proof of the paper's conjecture on the $\lambda_m$-parameter of the weight-
$3 \cdot 2^{m-2}$ $3$-design of $\mathrm{RM}_2(1, m)(2 \mid 2^2)$, strictly under standard Lean
axioms:

1. **Parameters and Euclidean duality** (Theorem 28, `main.tex:982–995`): dimension
   $\sum_{i=0}^r \binom{m}{i}$, minimum distance $2^{m-r}$, and Euclidean dual
   $\mathrm{RM}_2(r, m)(2 \mid 2^\ell)^\perp = \mathrm{RM}_2(m - 1 - r, m)(2 \mid 2^\ell)$ with
   parameters $[2^m, 2^m - \sum_{i=0}^r \binom{m}{i}, 2^{r+1}]_{2^\ell}$.
2. **Triple transitivity of $\mathrm{AGL}_m(\mathbb{F}_2)$ and $3$-designs** (`\label{thm-last}`):
   $\mathrm{AGL}_m(\mathbb{F}_2)$ acts $3$-transitively on $\mathbb{F}_2^m$ for $m \ge 2$ and
   preserves $\mathrm{RM}_2(r, m)$, yielding simple $3$-$(2^m, i, \lambda_i)$ designs for every
   weight $i \ge 3$ with $A_i > 0$.
3. **Weight distribution of $\mathrm{RM}_2(1, m)(2 \mid 2^\ell)$ and $3$-designs**
   (`\label{thm-july241wtd}`, `\label{cor-july24design3}`): exact weight distribution via
   $A_{2^m - 2^{m-h}} = 2^h \cdot \mathrm{rankCount}(2, \ell, m, h)$ and its rational product
   expression, together with the induced simple $3$-designs.
4. **Three-weight lifted code over $\mathbb{F}_4$, unconditional $\lambda_m$ theorem, and
   Example 36 ($m = 4$)** (`\label{cor-3wtcoderm}`, Conjecture 35 `\label{conj-august31}` at
   `main.tex:1116–1122`, Example 36 at `main.tex:1124–1130`): exact three-weight enumerator for
   $\ell = 2$, exact multiplicity $|\mathrm{GL}_2(\mathbb{F}_2)| = 6$ per support block at weight
   $3 \cdot 2^{m-2}$ proving the conjectured formula for $\lambda_m$ unconditionally, and
   specialization to the $[16, 5, 8]_4$ code and $3$-$(16, 12, 55)$ design.
5. **Weight enumerator of $\mathrm{RM}_2(m - 2, m)(2 \mid 2^\ell)$** (`\label{thm-liftedRMWD2}`):
   MacWilliams identity relating the weight enumerator and weight polynomial of
   $\mathrm{RM}_2(m - 2, m)(2 \mid 2^\ell)$ to those of $\mathrm{RM}_2(1, m)(2 \mid 2^\ell)$.

## Main declarations

* `Papers.«arxiv-2407.15104».finrank_reedMullerCode_zmod_two`,
  `Papers.«arxiv-2407.15104».finrank_liftedReedMullerCode`,
  `Papers.«arxiv-2407.15104».hammingMinDist_liftedReedMullerCode`,
  `Papers.«arxiv-2407.15104».euclideanDual_liftedReedMullerCode`,
  `Papers.«arxiv-2407.15104».liftedReedMullerCode_parameters`.
* `Papers.«arxiv-2407.15104».aglPermHom`,
  `Papers.«arxiv-2407.15104».aglPermHom_range_le_coordPermPermutationAut`,
  `Papers.«arxiv-2407.15104».aglPermHom_range_isMultiplyPretransitive_three`,
  `Papers.«arxiv-2407.15104».liftedReedMullerCode_supportBlocks_isTDesign_three`.
* `Papers.«arxiv-2407.15104».weightDistribution_liftedReedMuller_one_mid`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedReedMuller_one_mid_rat`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedReedMuller_one_other`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedReedMuller_one_full`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedReedMuller_one`,
  `Papers.«arxiv-2407.15104».weightPolynomial_liftedReedMuller_one`,
  `Papers.«arxiv-2407.15104».liftedReedMuller_one_supportBlocks_isTDesign_three`,
  `Papers.«arxiv-2407.15104».supportBlocks_liftedReedMuller_one_minWeight`.
* `Papers.«arxiv-2407.15104».weightDistribution_liftedReedMuller_one_gf_four`,
  `Papers.«arxiv-2407.15104».weightPolynomial_liftedReedMuller_one_gf_four`,
  `Papers.«arxiv-2407.15104».weightEnumerator_liftedReedMuller_one_gf_four`,
  `Papers.«arxiv-2407.15104».card_supportBlocks_liftedReedMuller_one_gf_four`,
  `Papers.«arxiv-2407.15104».threeDesign_liftedReedMuller_one_gf_four_lambda`,
  `Papers.«arxiv-2407.15104».liftedReedMuller_one_four_gf_four_example`,
  `Papers.«arxiv-2407.15104».liftedReedMuller_one_four_galoisField_benchmark`.
* `Papers.«arxiv-2407.15104».natCard_mul_weightEnumerator_liftedReedMuller_sub_two`,
  `Papers.«arxiv-2407.15104».weightPolynomial_liftedReedMuller_sub_two_map_rat`,
  `Papers.«arxiv-2407.15104».aeval_weightPolynomial_liftedReedMuller_sub_two`.

## Source correspondence

* `main.tex` (`arXiv:2407.15104v3`):
  * Unlabelled Theorem (Theorem 28, `main.tex:982–995`): `liftedReedMullerCode_parameters`.
  * `\label{thm-last}` (`main.tex:1000–1003`):
    `liftedReedMullerCode_supportBlocks_isTDesign_three`.
  * `\label{thm-july241wtd}` (`main.tex:1021–1029`): `weightDistribution_liftedReedMuller_one`,
    `weightPolynomial_liftedReedMuller_one`.
  * `\label{cor-july24design3}` (`main.tex:1090–1092`) and Remark (`main.tex:1099–1104`):
    `liftedReedMuller_one_supportBlocks_isTDesign_three`,
    `supportBlocks_liftedReedMuller_one_minWeight`.
  * `\label{cor-3wtcoderm}` (`main.tex:1109–1114`):
    `weightDistribution_liftedReedMuller_one_gf_four`,
    `weightPolynomial_liftedReedMuller_one_gf_four`,
    `weightEnumerator_liftedReedMuller_one_gf_four`.
  * Conjecture 35 (`\label{conj-august31}`, `main.tex:1116–1122`, proved unconditionally):
    `threeDesign_liftedReedMuller_one_gf_four_lambda`.
  * Example 36 (`main.tex:1124–1130`): `liftedReedMuller_one_four_gf_four_example`,
    `liftedReedMuller_one_four_galoisField_benchmark`.
  * `\label{thm-liftedRMWD2}` (`main.tex:1137–1148`):
    `natCard_mul_weightEnumerator_liftedReedMuller_sub_two`,
    `weightPolynomial_liftedReedMuller_sub_two_map_rat`,
    `aeval_weightPolynomial_liftedReedMuller_sub_two`.
-/

public section

namespace Papers.arxiv_2407_15104

open Finset Function Matrix Submodule
open scoped BigOperators

/-! ### 1. Parameters and Euclidean duality of lifted binary Reed–Muller codes -/

section Parameters

/-- The dimension of `RM_2(r, m)` over `ZMod 2` equals
`∑ i ∈ Finset.range (r + 1), m.choose i`. -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  rw [TauCeti.finrank_reedMullerCode, ZMod.card, ← TauCeti.reducedExponentsLE_def]
  have hbij : #(TauCeti.reducedExponentsLE 2 (r : ℤ) m) =
      #((Finset.univ : Finset (Fin m)).powerset.filter fun S ↦ #S ≤ r) := by
    refine Finset.card_bij (fun e _ ↦ Finset.univ.filter fun j : Fin m ↦ e j = 1) ?_ ?_ ?_
    · intro e he
      rw [TauCeti.mem_reducedExponentsLE_iff] at he
      have hle : ∑ j : Fin m, e j ≤ r := by
        have h := he.2; rw [← Nat.cast_sum] at h; exact_mod_cast h
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have hsum : #(Finset.univ.filter fun j : Fin m ↦ e j = 1) = ∑ j : Fin m, e j := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := he.1 j; split_ifs <;> omega
      omega
    · intro e₁ he₁ e₂ he₂ heq
      rw [TauCeti.mem_reducedExponentsLE_iff] at he₁ he₂
      ext j
      have hj : (e₁ j = 1) ↔ (e₂ j = 1) := by simpa using Finset.ext_iff.mp heq j
      have h1 := he₁.1 j; have h2 := he₂.1 j; omega
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨fun j ↦ if j ∈ S then 1 else 0, ?_, by ext j; simp⟩
      rw [TauCeti.mem_reducedExponentsLE_iff]
      refine ⟨fun j ↦ by split_ifs <;> omega, ?_⟩
      have hsum : ∑ j : Fin m, (if j ∈ S then (1 : ℕ) else 0) = #S := by simp
      rw [← Nat.cast_sum, hsum]; exact_mod_cast hS.2
  rw [hbij]
  have hdisj : (Finset.univ : Finset (Fin m)).powerset.filter (fun S ↦ #S ≤ r) =
      (Finset.range (r + 1)).biUnion fun i ↦ (Finset.univ : Finset (Fin m)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h ↦ ⟨#S, by omega, rfl⟩, fun ⟨i, hi, hc⟩ ↦ by omega⟩
  rw [hdisj, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ by simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun S hi hj ↦
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

/-- Dimension of the lifted binary Reed–Muller code `liftedCode K (RM_2(r, m))`. -/
theorem finrank_liftedReedMullerCode (K : Type*) [Field K] [Algebra (ZMod 2) K] (r m : ℕ) :
    Module.finrank K (liftedCode K (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)) =
      ∑ i ∈ Finset.range (r + 1), m.choose i := by
  rw [finrank_liftedCode, finrank_reedMullerCode_zmod_two]

/-- Minimum Hamming distance of `liftedCode K (RM_2(r, m))` for `r ≤ m`. -/
theorem hammingMinDist_liftedReedMullerCode (K : Type*) [Field K] [DecidableEq K]
    [Algebra (ZMod 2) K] {r m : ℕ} (hrm : r ≤ m) :
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :
      Set ((Fin m → ZMod 2) → K)).hammingMinDist = 2 ^ (m - r) := by
  rw [hammingMinDist_liftedCode, TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm]

/-- The Euclidean dual of `liftedCode K (RM_2(r, m))` equals `liftedCode K (RM_2(m - 1 - r, m))`
for `r < m`. -/
theorem euclideanDual_liftedReedMullerCode (K : Type*) [Field K] [Algebra (ZMod 2) K]
    {r m : ℕ} (hr : r < m) :
    Submodule.euclideanDual (liftedCode K (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)) =
      liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 1 - r : ℕ) : ℤ) m) := by
  rw [euclideanDual_liftedCode, TauCeti.euclideanDual_reedMullerCode, ZMod.card]
  have hcast : ((m : ℤ) * ((2 : ℕ) - 1) - 1 - (r : ℤ)) = ((m - 1 - r : ℕ) : ℤ) := by omega
  rw [hcast]

/-- **Parameters of lifted binary Reed–Muller codes and their Euclidean duals**
(Theorem 28, `main.tex:982–995`): for `m ≥ 3` and `r < m`, `liftedCode K (RM_2(r, m))` has
length `2 ^ m`, dimension `∑ i ∈ Finset.range (r + 1), m.choose i`, minimum distance `2 ^ (m - r)`,
and Euclidean dual equal to `liftedCode K (RM_2(m - 1 - r, m))` of dimension
`2 ^ m - ∑ i ∈ Finset.range (r + 1), m.choose i` and minimum distance `2 ^ (r + 1)`. -/
theorem liftedReedMullerCode_parameters (K : Type*) [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    {m r : ℕ} (_hm : 3 ≤ m) (hr : r < m) :
    let C := liftedCode K (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)
    Fintype.card (Fin m → ZMod 2) = 2 ^ m ∧
      Module.finrank K C = ∑ i ∈ Finset.range (r + 1), m.choose i ∧
      (C : Set ((Fin m → ZMod 2) → K)).hammingMinDist = 2 ^ (m - r) ∧
      Module.finrank K (Submodule.euclideanDual C) =
        2 ^ m - ∑ i ∈ Finset.range (r + 1), m.choose i ∧
      (Submodule.euclideanDual C : Set ((Fin m → ZMod 2) → K)).hammingMinDist = 2 ^ (r + 1) ∧
      Submodule.euclideanDual C =
        liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 1 - r : ℕ) : ℤ) m) := by
  dsimp only
  have hlen : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp
  have hdim := finrank_liftedReedMullerCode K r m
  have hmin := hammingMinDist_liftedReedMullerCode K hr.le
  have hdual := euclideanDual_liftedReedMullerCode K hr
  have hdim_dual : Module.finrank K
      (Submodule.euclideanDual (liftedCode K (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m))) =
      2 ^ m - ∑ i ∈ Finset.range (r + 1), m.choose i := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual
      (liftedCode K (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m))
    rw [hdim, hlen] at hsum; omega
  have hmin_dual : (Submodule.euclideanDual
      (liftedCode K (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m)) :
      Set ((Fin m → ZMod 2) → K)).hammingMinDist = 2 ^ (r + 1) := by
    rw [hdual, hammingMinDist_liftedReedMullerCode K (by omega : m - 1 - r ≤ m)]
    congr 1; omega
  exact ⟨hlen, hdim, hmin, hdim_dual, hmin_dual, hdual⟩

end Parameters

/-! ### 2. Triple transitivity of $\mathrm{AGL}_m(\mathbb{F}_2)$ and $3$-designs -/

section AffineDesigns

/-- Left permutation action of `TauCeti.affineGeneralLinearGroup m (ZMod 2)` on `Fin m → ZMod 2`,
mapping `σ` to `x ↦ TauCeti.aglActVec σ⁻¹ x`. -/
def aglPermHom (m : ℕ) :
    TauCeti.affineGeneralLinearGroup m (ZMod 2) →* Equiv.Perm (Fin m → ZMod 2) where
  toFun σ :=
    { toFun := TauCeti.aglActVec σ⁻¹
      invFun := TauCeti.aglActVec σ
      left_inv := TauCeti.aglActVec_apply_inv σ
      right_inv := TauCeti.aglActVec_inv_apply σ }
  map_one' := by ext x; simp [TauCeti.aglActVec_one]
  map_mul' σ τ := by ext x; simp [_root_.mul_inv_rev, TauCeti.aglActVec_mul]

/-- Definitional expansion of `aglPermHom`. -/
theorem aglPermHom_def (m : ℕ) (σ : TauCeti.affineGeneralLinearGroup m (ZMod 2)) :
    aglPermHom m σ =
      { toFun := TauCeti.aglActVec σ⁻¹
        invFun := TauCeti.aglActVec σ
        left_inv := TauCeti.aglActVec_apply_inv σ
        right_inv := TauCeti.aglActVec_inv_apply σ } := by rfl

@[simp, grind =]
theorem aglPermHom_apply (m : ℕ) (σ : TauCeti.affineGeneralLinearGroup m (ZMod 2))
    (x : Fin m → ZMod 2) : aglPermHom m σ x = TauCeti.aglActVec σ⁻¹ x := by rfl

@[simp, grind =]
theorem aglPermHom_symm_apply (m : ℕ) (σ : TauCeti.affineGeneralLinearGroup m (ZMod 2))
    (x : Fin m → ZMod 2) : (aglPermHom m σ).symm x = TauCeti.aglActVec σ x := by rfl

/-- Every affine permutation in `(aglPermHom m).range` belongs to the permutation automorphism
group of `TauCeti.reedMullerCode (ZMod 2) r m`. -/
theorem aglPermHom_range_le_coordPermPermutationAut (r : ℤ) (m : ℕ) :
    (aglPermHom m).range ≤ (TauCeti.reedMullerCode (ZMod 2) r m).coordPermPermutationAut := by
  rintro _ ⟨σ, rfl⟩
  rw [Submodule.mem_coordPermPermutationAut, TauCeti.mem_permutationAut]
  refine ⟨TauCeti.funCongrLeft_mem_permutationGroup _, le_antisymm ?_ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hfun : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (aglPermHom m σ).symm :
        ((Fin m → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2)) f =
        TauCeti.aglFuncRep (ZMod 2) m σ f := by
      ext x; simp [LinearEquiv.funCongrLeft_apply, TauCeti.aglFuncRep_apply]
    rw [hfun]
    exact TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2) σ hf
  · intro g hg
    refine ⟨TauCeti.aglFuncRep (ZMod 2) m σ⁻¹ g,
      TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2) σ⁻¹ hg, ?_⟩
    ext x
    simp [LinearEquiv.funCongrLeft_apply, TauCeti.aglFuncRep_apply, TauCeti.aglActVec_inv_apply]

private lemma linearIndependent_pair_zmod_two {m : ℕ} {u₀ u₁ : Fin m → ZMod 2}
    (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hne : u₀ ≠ u₁) :
    LinearIndependent (ZMod 2) (![u₀, u₁] : Fin 2 → Fin m → ZMod 2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • u₀ + g 1 • u₁ = 0 := by simpa [Fin.sum_univ_two] using hg
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases (g 0) with h0 | h0 <;> rcases hcases (g 1) with h1 | h1
  · intro i; fin_cases i <;> assumption
  · rw [h0, h1, zero_smul, zero_add, one_smul] at hsum; exact absurd hsum hu₁
  · rw [h0, h1, zero_smul, add_zero, one_smul] at hsum; exact absurd hsum hu₀
  · rw [h0, h1, one_smul, one_smul] at hsum
    exact absurd (funext fun j ↦ (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b)
      (u₀ j) (u₁ j) (by simpa using congrFun hsum j)) hne

private lemma exists_gl_vecMul_single_pair {m : ℕ} (hm : 2 ≤ m) {u₀ u₁ : Fin m → ZMod 2}
    (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hne : u₀ ≠ u₁) :
    ∃ A : GL (Fin m) (ZMod 2),
      Pi.single (⟨0, by omega⟩ : Fin m) 1 ᵥ* A.val = u₀ ∧
      Pi.single (⟨1, by omega⟩ : Fin m) 1 ᵥ* A.val = u₁ := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let W := Submodule.span (ZMod 2) (Set.range ![u₀, u₁])
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let bW := Module.Basis.span (linearIndependent_pair_zmod_two hu₀ hu₁ hne)
  have hfinW' : Module.finrank (ZMod 2) W' = m - 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW'
    rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis bW, Fintype.card_fin] at hadd
    omega
  let bW' := (Module.finBasis (ZMod 2) W').reindex (finCongr hfinW')
  let eFin : Fin 2 ⊕ Fin (m - 2) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (m - 2) = m))
  let bAll : Module.Basis (Fin m) (ZMod 2) (Fin m → ZMod 2) :=
    ((bW.prod bW').map (Submodule.prodEquivOfIsCompl W W' hW')).reindex eFin
  let eLin : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    (Pi.basisFun (ZMod 2) (Fin m)).equiv bAll (Equiv.refl (Fin m))
  let f : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := eLin
  let g : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) := eLin.symm
  have hM : (LinearMap.toMatrix' f)ᵀ * (LinearMap.toMatrix' g)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp,
      show g.comp f = LinearMap.id by ext x j; dsimp [f, g]; simp,
      LinearMap.toMatrix'_id, Matrix.transpose_one]
  have hM' : (LinearMap.toMatrix' g)ᵀ * (LinearMap.toMatrix' f)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp,
      show f.comp g = LinearMap.id by ext x j; dsimp [f, g]; simp,
      LinearMap.toMatrix'_id, Matrix.transpose_one]
  let A : GL (Fin m) (ZMod 2) :=
    ⟨(LinearMap.toMatrix' f)ᵀ, (LinearMap.toMatrix' g)ᵀ, hM, hM'⟩
  have hvec : ∀ x : Fin m → ZMod 2, x ᵥ* A.val = eLin x := fun x ↦ by
    change x ᵥ* (LinearMap.toMatrix' f)ᵀ = f x
    rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  have hi₀ : eFin (Sum.inl 0) = i₀ := by ext; simp [eFin, i₀]
  have hi₁ : eFin (Sum.inl 1) = i₁ := by ext; simp [eFin, i₁]
  refine ⟨A, ?_, ?_⟩
  · rw [hvec, ← Pi.basisFun_apply (ZMod 2) (Fin m) i₀, Module.Basis.equiv_apply, Equiv.refl_apply,
      ← hi₀]
    simp [bAll, bW, Submodule.coe_prodEquivOfIsCompl']
  · rw [hvec, ← Pi.basisFun_apply (ZMod 2) (Fin m) i₁, Module.Basis.equiv_apply, Equiv.refl_apply,
      ← hi₁]
    simp [bAll, bW, Submodule.coe_prodEquivOfIsCompl']

/-- For `m ≥ 2`, `(aglPermHom m).range` acts `3`-transitively on `Fin m → ZMod 2`. -/
theorem aglPermHom_range_isMultiplyPretransitive_three {m : ℕ} (hm : 2 ≤ m) :
    MulAction.IsMultiplyPretransitive (aglPermHom m).range (Fin m → ZMod 2) 3 := by
  rw [MulAction.isMultiplyPretransitive_iff]
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let p : Fin 3 → (Fin m → ZMod 2) := ![0, Pi.single i₀ 1, Pi.single i₁ 1]
  have hex : ∀ f : Fin 3 ↪ (Fin m → ZMod 2),
      ∃ g ∈ (aglPermHom m).range, ∀ j : Fin 3, g (p j) = f j := fun f ↦ by
    have h01 : f 1 - f 0 ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by decide))
    have h02 : f 2 - f 0 ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by decide))
    have h12 : f 1 - f 0 ≠ f 2 - f 0 := fun h ↦
      (f.injective.ne (by decide : (1 : Fin 3) ≠ 2)) (sub_left_inj.mp h)
    obtain ⟨A, hA0, hA1⟩ := exists_gl_vecMul_single_pair hm h01 h02 h12
    let σ := TauCeti.aglOfBlock A (f 0)
    refine ⟨aglPermHom m σ⁻¹, ⟨σ⁻¹, rfl⟩, fun j ↦ ?_⟩
    fin_cases j
    · simp [p, σ, TauCeti.aglActVec_ofBlock]
    · change TauCeti.aglActVec σ⁻¹⁻¹ (Pi.single i₀ 1) = f 1
      rw [inv_inv, TauCeti.aglActVec_ofBlock, hA0, sub_add_cancel]
    · change TauCeti.aglActVec σ⁻¹⁻¹ (Pi.single i₁ 1) = f 2
      rw [inv_inv, TauCeti.aglActVec_ofBlock, hA1, sub_add_cancel]
  intro f₁ f₂
  obtain ⟨g₁, hg₁, h₁⟩ := hex f₁
  obtain ⟨g₂, hg₂, h₂⟩ := hex f₂
  refine ⟨⟨g₂ * g₁⁻¹, (aglPermHom m).range.mul_mem hg₂ ((aglPermHom m).range.inv_mem hg₁)⟩, ?_⟩
  exact Function.Embedding.ext fun j ↦ by
    have hinv : g₁⁻¹ (f₁ j) = p j := by rw [← h₁ j]; simp
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def, Equiv.Perm.mul_apply, hinv] using h₂ j

/-- **Support $3$-designs of lifted binary Reed–Muller codes** (`\label{thm-last}`):
for `m ≥ 3`, every finite extension `K / ZMod 2`, every order `r : ℤ`, and every weight `i ≥ 3`
with nonzero weight distribution in `liftedCode K (RM_2(r, m))`, the weight-`i` support blocks
form a simple $3$-$(2^m, i, \lambda_i)$ design for some positive integer $\lambda_i$. -/
theorem liftedReedMullerCode_supportBlocks_isTDesign_three (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m : ℕ} (hm : 3 ≤ m) (r : ℤ) {i : ℕ} (hi : 3 ≤ i)
    (hAi : (liftedCode K (TauCeti.reedMullerCode (ZMod 2) r m) :
      Set ((Fin m → ZMod 2) → K)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((liftedCode K (TauCeti.reedMullerCode (ZMod 2) r m) :
      Set ((Fin m → ZMod 2) → K)).supportBlocks i).IsTDesign 3 (2 ^ m) i l := by
  have hle : (aglPermHom m).range ≤
      (TauCeti.reedMullerCode (ZMod 2) r m).coordPermMonomialAut :=
    (aglPermHom_range_le_coordPermPermutationAut r m).trans
      (TauCeti.reedMullerCode (ZMod 2) r m).coordPermPermutationAut_le_coordPermMonomialAut
  simpa using liftedCode_supportBlocks_isTDesign_of_isTTransitive K
    (TauCeti.reedMullerCode (ZMod 2) r m) hle
    (aglPermHom_range_isMultiplyPretransitive_three (by omega : 2 ≤ m)) hi hAi

end AffineDesigns

/-! ### 3. Weight distribution of $\mathrm{RM}_2(1, m)(2 \mid 2^\ell)$ and induced $3$-designs -/

section FirstOrderWeightDist

private def rmOneGenMatrix (m : ℕ) : Matrix (Option (Fin m)) (Fin m → ZMod 2) (ZMod 2)
  | none, _ => 1
  | some j, x => x j

private lemma rmOneGenMatrix_row_none (m : ℕ) :
    (rmOneGenMatrix m).row none = TauCeti.monomialFun (ZMod 2) (0 : Fin m → ℕ) := by
  ext x; simp [rmOneGenMatrix]

private lemma rmOneGenMatrix_row_some (m : ℕ) (j : Fin m) :
    (rmOneGenMatrix m).row (some j) = TauCeti.monomialFun (ZMod 2) (Pi.single j 1) := by
  ext x
  simp only [Matrix.row_apply, rmOneGenMatrix, TauCeti.monomialFun_apply]
  rw [Finset.prod_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

private noncomputable def rmOneExpEquiv (m : ℕ) :
    Option (Fin m) ≃
      {e : Fin m → ℕ // e ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) 1 m} where
  toFun
    | none => ⟨0, by rw [TauCeti.mem_reducedExponentsLE_iff, ZMod.card]; simp⟩
    | some j =>
      ⟨Pi.single j 1, by
        rw [TauCeti.mem_reducedExponentsLE_iff, ZMod.card]
        refine ⟨fun k ↦ by by_cases h : k = j <;> simp [h], ?_⟩
        rw [← Nat.cast_sum]; simp [Pi.single_apply]⟩
  invFun e := if h : ∃ j : Fin m, e.1 j = 1 then some h.choose else none
  left_inv o := by
    cases o with
    | none => simp
    | some j =>
      have hex : ∃ k : Fin m, (Pi.single j (1 : ℕ) : Fin m → ℕ) k = 1 := ⟨j, by simp⟩
      dsimp only
      rw [dite_eq_left hex]
      congr 1
      have hspec := hex.choose_spec
      by_contra hne; simp [Pi.single_eq_of_ne hne] at hspec
  right_inv e := by
    obtain ⟨e, he⟩ := e
    rw [TauCeti.mem_reducedExponentsLE_iff, ZMod.card] at he
    have hsum : ∑ i : Fin m, e i ≤ 1 := by
      have h := he.2; rw [← Nat.cast_sum] at h; exact_mod_cast h
    by_cases hex : ∃ j : Fin m, e j = 1
    · dsimp only; rw [dite_eq_left hex]
      ext k
      have hk := hex.choose_spec
      by_cases hkj : k = hex.choose
      · subst hkj; simp [hk]
      · simp only [Pi.single_eq_of_ne hkj]
        have hle := Finset.sum_le_sum_of_subset (f := e)
          (Finset.subset_univ ({k, hex.choose} : Finset (Fin m)))
        rw [Finset.sum_pair hkj] at hle; omega
    · dsimp only; rw [dite_eq_right hex]
      ext k
      have hk1 := he.1 k
      have hk2 : e k ≠ 1 := fun h ↦ hex ⟨k, h⟩
      change (0 : Fin m → ℕ) k = e k; simp; omega

private lemma rmOneGenMatrix_isGeneratorMatrix_and_linearIndependent (m : ℕ) :
    (TauCeti.reedMullerCode (ZMod 2) 1 m).IsGeneratorMatrix (rmOneGenMatrix m) ∧
      LinearIndependent (ZMod 2) (rmOneGenMatrix m).row := by
  let b := (TauCeti.reedMullerCodeBasis (ZMod 2) 1 m).reindex (rmOneExpEquiv m).symm
  have hrow : ∀ o : Option (Fin m),
      (rmOneGenMatrix m).row o = (b o : (Fin m → ZMod 2) → ZMod 2) := fun o ↦ by
    cases o with
    | none =>
      dsimp only [b]
      rw [rmOneGenMatrix_row_none, Module.Basis.reindex_apply, Equiv.symm_symm,
        TauCeti.coe_reedMullerCodeBasis_apply]; rfl
    | some j =>
      dsimp only [b]
      rw [rmOneGenMatrix_row_some, Module.Basis.reindex_apply, Equiv.symm_symm,
        TauCeti.coe_reedMullerCodeBasis_apply]; rfl
  have hli : LinearIndependent (ZMod 2) (rmOneGenMatrix m).row := by
    have h := b.linearIndependent.map' (TauCeti.reedMullerCode (ZMod 2) 1 m).subtype
      (TauCeti.reedMullerCode (ZMod 2) 1 m).ker_subtype
    convert h using 1; ext o x; exact congrFun (hrow o) x
  have hgen : (TauCeti.reedMullerCode (ZMod 2) 1 m).IsGeneratorMatrix (rmOneGenMatrix m) := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
    have hspan := congrArg (Submodule.map (TauCeti.reedMullerCode (ZMod 2) 1 m).subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hspan
    rw [← hspan]; congr 1; ext f; simp [hrow]
  exact ⟨hgen, hli⟩

private def splitMatrixEquiv (ℓ m : ℕ) :
    Matrix (Fin ℓ) (Option (Fin m)) (ZMod 2) ≃
      Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2) where
  toFun B := (fun i j ↦ B i (some j), fun i ↦ B i none)
  invFun p i o := match o with
    | none => p.2 i
    | some j => p.1 i j
  left_inv B := by ext i o; cases o <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

private lemma splitMatrixEquiv_fst_apply {ℓ m : ℕ}
    (B : Matrix (Fin ℓ) (Option (Fin m)) (ZMod 2)) (i : Fin ℓ) (j : Fin m) :
    (splitMatrixEquiv ℓ m B).1 i j = B i (some j) := rfl

private lemma splitMatrixEquiv_snd_apply {ℓ m : ℕ}
    (B : Matrix (Fin ℓ) (Option (Fin m)) (ZMod 2)) (i : Fin ℓ) :
    (splitMatrixEquiv ℓ m B).2 i = B i none := rfl

private lemma mulVec_rmOneGenMatrix_col_eq_zero_iff {ℓ m : ℕ}
    (B : Matrix (Fin ℓ) (Option (Fin m)) (ZMod 2)) (x : Fin m → ZMod 2) :
    B *ᵥ (rmOneGenMatrix m).col x = 0 ↔
      (splitMatrixEquiv ℓ m B).1 *ᵥ x = (splitMatrixEquiv ℓ m B).2 := by
  have hadd : ∀ a b : ZMod 2, a + b = 0 ↔ b = a := by decide
  constructor
  · intro h; ext i
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.col_apply, rmOneGenMatrix,
      mul_one, Pi.zero_apply] at hi
    exact (hadd _ _).mp hi
  · intro h; ext i
    have hi := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.col_apply, rmOneGenMatrix,
      mul_one, Pi.zero_apply]
    exact (hadd _ _).mpr hi

private lemma card_sol_mulVec_eq_of_mem {ℓ m : ℕ} {B₁ : Matrix (Fin ℓ) (Fin m) (ZMod 2)}
    {b₂ : Fin ℓ → ZMod 2} (hb : b₂ ∈ LinearMap.range B₁.mulVecLin) :
    #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦ B₁ *ᵥ x = b₂) = 2 ^ (m - B₁.rank) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hb
  have hx₀' : B₁ *ᵥ x₀ = b₂ := hx₀
  have hbij : #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦ B₁ *ᵥ x = b₂) =
      Fintype.card (LinearMap.ker B₁.mulVecLin) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1 - x₀, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, x.2, hx₀', sub_self]⟩
        invFun := fun y ↦ ⟨y.1 + x₀, by
          have hy : B₁ *ᵥ y.1 = 0 := LinearMap.mem_ker.mp y.2
          rw [Matrix.mulVec_add, hy, zero_add, hx₀']⟩
        left_inv := fun x ↦ by ext j; simp
        right_inv := fun y ↦ by ext j; simp }
  rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker B₁.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrank : B₁.rank = Module.finrank (ZMod 2) (LinearMap.range B₁.mulVecLin) := rfl
  omega

private lemma card_sol_mulVec_eq_zero_of_not_mem {ℓ m : ℕ} {B₁ : Matrix (Fin ℓ) (Fin m) (ZMod 2)}
    {b₂ : Fin ℓ → ZMod 2} (hb : b₂ ∉ LinearMap.range B₁.mulVecLin) :
    #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦ B₁ *ᵥ x = b₂) = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ hb ⟨x, hx⟩)

private lemma prod_Icc_one_sub_one (f : ℕ → ℚ) (h : ℕ) :
    ∏ j ∈ Finset.Icc 1 h, f (j - 1) = ∏ i ∈ Finset.range h, f i :=
  Finset.prod_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩,
      by omega⟩)
    (fun _ _ ↦ rfl)

private lemma rankCount_two_rat_eq_prod_Icc (ℓ m h : ℕ) :
    (Matrix.rankCount 2 ℓ m h : ℚ) =
      ∏ j ∈ Finset.Icc 1 h,
        (((2 : ℚ) ^ ℓ - (2 : ℚ) ^ (j - 1)) * ((2 : ℚ) ^ m - (2 : ℚ) ^ (j - 1)) /
          ((2 : ℚ) ^ (j - 1) * ((2 : ℚ) ^ j - 1))) := by
  rw [Matrix.rankCount_rat_eq_prod_div (by decide : 2 ≤ 2) ℓ m h, Finset.prod_div_distrib,
    Finset.prod_div_distrib]
  simp only [Nat.cast_ofNat]
  have hnum := prod_Icc_one_sub_one
    (fun i ↦ ((2 : ℚ) ^ ℓ - (2 : ℚ) ^ i) * ((2 : ℚ) ^ m - (2 : ℚ) ^ i)) h
  have hden1 := prod_Icc_one_sub_one (fun i ↦ (2 : ℚ) ^ i) h
  have hden2 : (∏ j ∈ Finset.Icc 1 h, ((2 : ℚ) ^ j - 1)) =
      ∏ i ∈ Finset.range h, ((2 : ℚ) ^ (i + 1) - 1) := by
    rw [← prod_Icc_one_sub_one (fun i ↦ (2 : ℚ) ^ (i + 1) - 1) h]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
  conv_rhs =>
    rw [hnum]
    rhs
    rw [Finset.prod_mul_distrib, hden1, hden2]
  congr 1
  have hfac : (∏ i ∈ Finset.range h, ((2 : ℚ) ^ h - (2 : ℚ) ^ i)) =
      (∏ i ∈ Finset.range h, (2 : ℚ) ^ i) * ∏ i ∈ Finset.range h, ((2 : ℚ) ^ (h - i) - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hi.le]
  rw [hfac]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ h - 1 - i)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨h - 1 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      by rw [Finset.mem_range] at hj; omega⟩)
    (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [show h - 1 - i + 1 = h - i by omega])

/-- Weight count `A_{2^m - 2^(m - h)}` of `liftedCode K (RM_2(1, m))` for `1 ≤ h ≤ ℓ ≤ m`,
expressed in terms of `Matrix.rankCount 2 ℓ m h`. -/
theorem weightDistribution_liftedReedMuller_one_mid (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ h : ℕ} (_hh : 1 ≤ h) (hhℓ : h ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).weightDistribution (2 ^ m - 2 ^ (m - h)) =
      2 ^ h * Matrix.rankCount 2 ℓ m h := by
  classical
  have _ : Fintype K := Fintype.ofFinite K
  let b : Module.Basis (Fin ℓ) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hdimK)
  obtain ⟨hG, hli⟩ := rmOneGenMatrix_isGeneratorMatrix_and_linearIndependent m
  have hpow : 2 ^ (m - h) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m h)
  have hwle : 2 ^ m - 2 ^ (m - h) ≤ Fintype.card (Fin m → ZMod 2) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.sub_le _ _
  rw [weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix b hG hli hwle]
  have hsub : Fintype.card (Fin m → ZMod 2) - (2 ^ m - 2 ^ (m - h)) = 2 ^ (m - h) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.sub_sub_self hpow]
  rw [hsub]
  let S : Finset (Matrix (Fin ℓ) (Fin m) (ZMod 2) × (Fin ℓ → ZMod 2)) :=
    Finset.univ.filter fun p ↦ p.1.rank = h ∧ p.2 ∈ LinearMap.range p.1.mulVecLin
  have hcard_eq : #(Finset.univ.filter fun B : Matrix (Fin ℓ) (Option (Fin m)) (ZMod 2) ↦
      #(Finset.univ.filter fun j : Fin m → ZMod 2 ↦ B *ᵥ (rmOneGenMatrix m).col j = 0) =
        2 ^ (m - h)) = #S := by
    refine Finset.card_bij (fun B _ ↦ splitMatrixEquiv ℓ m B) ?_
      (fun _ _ _ _ heq ↦ (splitMatrixEquiv ℓ m).injective heq) ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      have hsol : #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦
          (splitMatrixEquiv ℓ m B).1 *ᵥ x = (splitMatrixEquiv ℓ m B).2) = 2 ^ (m - h) := by
        simpa only [mulVec_rmOneGenMatrix_col_eq_zero_iff] using hB
      by_cases hmem : (splitMatrixEquiv ℓ m B).2 ∈
          LinearMap.range (splitMatrixEquiv ℓ m B).1.mulVecLin
      · rw [card_sol_mulVec_eq_of_mem hmem] at hsol
        have hexp := Nat.pow_right_injective (by omega : 2 ≤ 2) hsol
        have hrank_le : (splitMatrixEquiv ℓ m B).1.rank ≤ m := by
          simpa using Matrix.rank_le_width (splitMatrixEquiv ℓ m B).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hmem⟩
      · rw [card_sol_mulVec_eq_zero_of_not_mem hmem] at hsol
        exact absurd hsol.symm (by positivity)
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(splitMatrixEquiv ℓ m).symm p, ?_, (splitMatrixEquiv ℓ m).apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsol : #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦ p.1 *ᵥ x = p.2) =
          2 ^ (m - h) := by
        rw [card_sol_mulVec_eq_of_mem hp.2, hp.1]
      simpa only [mulVec_rmOneGenMatrix_col_eq_zero_iff, Equiv.apply_symm_apply] using hsol
  rw [hcard_eq]
  let R : Finset (Matrix (Fin ℓ) (Fin m) (ZMod 2)) := Finset.univ.filter fun B₁ ↦ B₁.rank = h
  have hS_sigma : #S = ∑ B₁ ∈ R,
      #(Finset.univ.filter fun b₂ : Fin ℓ → ZMod 2 ↦ b₂ ∈ LinearMap.range B₁.mulVecLin) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩)
      (fun p₁ _ p₂ _ heq ↦ by cases p₁; cases p₂; cases heq; rfl)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, R, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2⟩, rfl⟩)
  rw [hS_sigma]
  have hinner : ∀ B₁ ∈ R,
      #(Finset.univ.filter fun b₂ : Fin ℓ → ZMod 2 ↦ b₂ ∈ LinearMap.range B₁.mulVecLin) =
        2 ^ h := fun B₁ hB₁ ↦ by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hB₁
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    congr 1
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have hR : #R = Nat.card {X : Matrix (Fin ℓ) (Fin m) (ZMod 2) // X.rank = h} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hR, Matrix.natCard_fin_rank_eq, ZMod.card]

/-- Rational product formula for `A_{2^m - 2^(m - h)}` of `liftedCode K (RM_2(1, m))`. -/
theorem weightDistribution_liftedReedMuller_one_mid_rat (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ h : ℕ} (hh : 1 ≤ h) (hhℓ : h ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    ((liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).weightDistribution (2 ^ m - 2 ^ (m - h)) : ℚ) =
      (2 : ℚ) ^ h * ∏ j ∈ Finset.Icc 1 h,
        (((2 : ℚ) ^ ℓ - (2 : ℚ) ^ (j - 1)) * ((2 : ℚ) ^ m - (2 : ℚ) ^ (j - 1)) /
          ((2 : ℚ) ^ (j - 1) * ((2 : ℚ) ^ j - 1))) := by
  rw [weightDistribution_liftedReedMuller_one_mid K hh hhℓ hℓm hdimK]
  push_cast
  rw [rankCount_two_rat_eq_prod_Icc]

/-- Every weight of `liftedCode K (RM_2(1, m))` outside `{0, 2^m} ∪ {2^m - 2^(m - h) | 1 ≤ h ≤ ℓ}`
has weight count zero. -/
theorem weightDistribution_liftedReedMuller_one_other (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ i : ℕ} (hdimK : Module.finrank (ZMod 2) K = ℓ)
    (hi0 : i ≠ 0) (hiFull : i ≠ 2 ^ m) (hiMid : ∀ h ∈ Finset.Icc 1 ℓ, i ≠ 2 ^ m - 2 ^ (m - h)) :
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).weightDistribution i = 0 := by
  classical
  have _ : Fintype K := Fintype.ofFinite K
  by_cases hgt : 2 ^ m < i
  · exact Set.weightDistribution_eq_zero_of_card_lt (by simpa using hgt)
  · have hle : i ≤ Fintype.card (Fin m → ZMod 2) := by simp; omega
    let b : Module.Basis (Fin ℓ) (ZMod 2) K :=
      (Module.finBasis (ZMod 2) K).reindex (finCongr hdimK)
    obtain ⟨hG, hli⟩ := rmOneGenMatrix_isGeneratorMatrix_and_linearIndependent m
    rw [weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix b hG hli hle,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ hB
    have hsol : #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦
        (splitMatrixEquiv ℓ m B).1 *ᵥ x = (splitMatrixEquiv ℓ m B).2) = 2 ^ m - i := by
      simpa only [mulVec_rmOneGenMatrix_col_eq_zero_iff, Fintype.card_fun, ZMod.card,
        Fintype.card_fin] using hB
    by_cases hmem : (splitMatrixEquiv ℓ m B).2 ∈
        LinearMap.range (splitMatrixEquiv ℓ m B).1.mulVecLin
    · rw [card_sol_mulVec_eq_of_mem hmem] at hsol
      set h := (splitMatrixEquiv ℓ m B).1.rank
      have hrank_le_l : h ≤ ℓ := by
        simpa [h] using Matrix.rank_le_height (splitMatrixEquiv ℓ m B).1
      have hpow_le : 2 ^ (m - h) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m h)
      by_cases hh0 : h = 0
      · rw [hh0, Nat.sub_zero] at hsol; omega
      · exact hiMid h (Finset.mem_Icc.mpr ⟨by omega, hrank_le_l⟩) (by omega)
    · rw [card_sol_mulVec_eq_zero_of_not_mem hmem] at hsol; omega

private lemma natCard_liftedReedMuller_one (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K]
    {m ℓ : ℕ} (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    Nat.card (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)) = 2 ^ (ℓ * (m + 1)) := by
  classical
  have _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ ℓ := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdimK]
  have hdimC : Module.finrank K (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)) = m + 1 := by
    change Module.finrank K (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((1 : ℕ) : ℤ) m)) = _
    rw [finrank_liftedReedMullerCode, Finset.sum_range_succ, Finset.sum_range_one]; simp; ring
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hcardK, hdimC, ← pow_mul]

private lemma sum_liftedReedMuller_one_support {α : Type*} [AddCommMonoid α]
    (K : Type*) [Field K] [Finite K] [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ : ℕ}
    (hℓm : ℓ ≤ m) (hdimK : Module.finrank (ZMod 2) K = ℓ)
    (g : ℕ → ℕ → α) (hg0 : ∀ w, g w 0 = 0) :
    let C := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
    ∑ w ∈ Finset.range (2 ^ m + 1), g w (C.weightDistribution w) =
      g 0 1 +
        (∑ h ∈ Finset.Icc 1 ℓ, g (2 ^ m - 2 ^ (m - h))
          (C.weightDistribution (2 ^ m - 2 ^ (m - h)))) +
        g (2 ^ m) (C.weightDistribution (2 ^ m)) := by
  classical
  dsimp only
  set C := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
  let f : ℕ → ℕ := fun h ↦ 2 ^ m - 2 ^ (m - h)
  have hf_inj : Set.InjOn f (Finset.Icc 1 ℓ : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hh₁ hh₂
    have hp1 : 2 ^ (m - h₁) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m h₁)
    have hp2 : 2 ^ (m - h₂) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m h₂)
    have hp_eq : 2 ^ (m - h₁) = 2 ^ (m - h₂) := by dsimp [f] at heq; omega
    have hsub_eq := Nat.pow_right_injective (by omega : 2 ≤ 2) hp_eq
    omega
  let M : Finset ℕ := (Finset.Icc 1 ℓ).image f
  let T : Finset ℕ := insert 0 (insert (2 ^ m) M)
  have hT_sub : T ⊆ Finset.range (2 ^ m + 1) := by
    intro w hw
    simp only [T, M, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc] at hw
    rw [Finset.mem_range]
    rcases hw with rfl | rfl | ⟨h, ⟨hh1, hhℓ⟩, rfl⟩
    · positivity
    · omega
    · dsimp [f]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  have hsum_T : ∑ w ∈ Finset.range (2 ^ m + 1), g w (C.weightDistribution w) =
      ∑ w ∈ T, g w (C.weightDistribution w) := by
    symm
    refine Finset.sum_subset hT_sub fun w _ hwT ↦ ?_
    simp only [T, M, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hwT
    rw [weightDistribution_liftedReedMuller_one_other K hdimK hwT.1 hwT.2.1
      (fun h hh heq ↦ hwT.2.2 h hh heq.symm), hg0]
  have h0_not_M : 0 ∉ M := by
    simp only [M, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro h hh heq
    have hlt : 2 ^ (m - h) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    dsimp [f] at heq; omega
  have hfull_not_M : 2 ^ m ∉ M := by
    simp only [M, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro h hh heq
    have hpos : 0 < 2 ^ (m - h) := by positivity
    have hle : 2 ^ (m - h) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m h)
    dsimp [f] at heq; omega
  have h0_ne_full : (0 : ℕ) ≠ 2 ^ m := by positivity
  rw [hsum_T]
  simp only [T, Finset.sum_insert (show 0 ∉ insert (2 ^ m) M by simp [h0_ne_full, h0_not_M]),
    Finset.sum_insert hfull_not_M]
  have hA0 : C.weightDistribution 0 = 1 :=
    Set.weightDistribution_zero (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)).zero_mem
  have hsum_M : ∑ w ∈ M, g w (C.weightDistribution w) =
      ∑ h ∈ Finset.Icc 1 ℓ, g (f h) (C.weightDistribution (f h)) :=
    Finset.sum_image fun h₁ hh₁ h₂ hh₂ heq ↦ hf_inj hh₁ hh₂ heq
  rw [hA0, hsum_M, add_left_comm, add_assoc]
  dsimp only [f]; abel

/-- The full-weight count `A_{2^m}` of `liftedCode K (RM_2(1, m))` for `1 ≤ ℓ ≤ m`. -/
theorem weightDistribution_liftedReedMuller_one_full (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ : ℕ} (_hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).weightDistribution (2 ^ m) =
      2 ^ (ℓ * (m + 1)) - 1 -
        ∑ h ∈ Finset.Icc 1 ℓ,
          (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
            Set ((Fin m → ZMod 2) → K)).weightDistribution (2 ^ m - 2 ^ (m - h)) := by
  set C := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
  have hsum := Set.sum_weightDistribution (C := C) (Set.toFinite C)
  dsimp only [C] at hsum ⊢
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, SetLike.coe_sort_coe,
    natCard_liftedReedMuller_one K hdimK] at hsum
  have hred := sum_liftedReedMuller_one_support K hℓm hdimK (fun _ a ↦ a) (fun _ ↦ rfl)
  dsimp only at hred
  rw [hred] at hsum
  omega

/-- **Weight distribution of $\mathrm{RM}_2(1, m)(2 \mid 2^\ell)$** (`\label{thm-july241wtd}`):
for `m ≥ 3`, `1 ≤ ℓ ≤ m`, and a finite field `K` of degree `ℓ` over `ZMod 2`, gives the complete
weight distribution `A_0`, `A_{2^m - 2^(m - h)}` (via both `Matrix.rankCount` and the rational
product formula), `A_{2^m}`, and `A_i = 0` for all other weights. -/
theorem weightDistribution_liftedReedMuller_one (K : Type*) [Field K] [Finite K] [DecidableEq K]
    [Algebra (ZMod 2) K] {m ℓ : ℕ} (_hm : 3 ≤ m) (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    let C := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
    C.weightDistribution 0 = 1 ∧
      (∀ h ∈ Finset.Icc 1 ℓ,
        C.weightDistribution (2 ^ m - 2 ^ (m - h)) = 2 ^ h * Matrix.rankCount 2 ℓ m h ∧
        (C.weightDistribution (2 ^ m - 2 ^ (m - h)) : ℚ) =
          (2 : ℚ) ^ h * ∏ j ∈ Finset.Icc 1 h,
            (((2 : ℚ) ^ ℓ - (2 : ℚ) ^ (j - 1)) * ((2 : ℚ) ^ m - (2 : ℚ) ^ (j - 1)) /
              ((2 : ℚ) ^ (j - 1) * ((2 : ℚ) ^ j - 1)))) ∧
      C.weightDistribution (2 ^ m) =
        2 ^ (ℓ * (m + 1)) - 1 - ∑ h ∈ Finset.Icc 1 ℓ, C.weightDistribution (2 ^ m - 2 ^ (m - h)) ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 2 ^ m → (∀ h ∈ Finset.Icc 1 ℓ, i ≠ 2 ^ m - 2 ^ (m - h)) →
        C.weightDistribution i = 0) :=
  ⟨Set.weightDistribution_zero (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)).zero_mem,
    fun _ hh ↦
      ⟨weightDistribution_liftedReedMuller_one_mid K (Finset.mem_Icc.mp hh).1
          (Finset.mem_Icc.mp hh).2 hℓm hdimK,
        weightDistribution_liftedReedMuller_one_mid_rat K (Finset.mem_Icc.mp hh).1
          (Finset.mem_Icc.mp hh).2 hℓm hdimK⟩,
    weightDistribution_liftedReedMuller_one_full K hℓ hℓm hdimK,
    fun _ hi0 hiF hiM ↦ weightDistribution_liftedReedMuller_one_other K hdimK hi0 hiF hiM⟩

/-- Explicit univariate weight polynomial of `liftedCode K (RM_2(1, m))`. -/
theorem weightPolynomial_liftedReedMuller_one (K : Type*) [Field K] [Finite K] [DecidableEq K]
    [Algebra (ZMod 2) K] {m ℓ : ℕ} (_hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    let C := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
    C.weightPolynomial =
      1 +
        (∑ h ∈ Finset.Icc 1 ℓ,
          Polynomial.C (C.weightDistribution (2 ^ m - 2 ^ (m - h)) : ℤ) *
            Polynomial.X ^ (2 ^ m - 2 ^ (m - h))) +
        Polynomial.C (C.weightDistribution (2 ^ m) : ℤ) * Polynomial.X ^ (2 ^ m) := by
  dsimp only
  rw [Set.weightPolynomial_def, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hred := sum_liftedReedMuller_one_support K hℓm hdimK
    (fun w a ↦ Polynomial.monomial w (a : ℤ)) (fun _ ↦ by simp)
  dsimp only at hred
  rw [hred]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, Nat.cast_one, map_one, pow_zero, mul_one]

/-- **Support $3$-designs of $\mathrm{RM}_2(1, m)(2 \mid 2^\ell)$** (`\label{cor-july24design3}`):
for `m ≥ 3` and `1 ≤ h ≤ ℓ ≤ m`, the weight-`2^m - 2^(m - h)` support blocks form a simple
$3$-$(2^m, 2^m - 2^{m-h}, \lambda_h)$ design for some positive integer $\lambda_h$. -/
theorem liftedReedMuller_one_supportBlocks_isTDesign_three (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m ℓ h : ℕ} (hm : 3 ≤ m) (hh : 1 ≤ h) (hhℓ : h ≤ ℓ) (hℓm : ℓ ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    ∃ l : ℕ, ((liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).supportBlocks (2 ^ m - 2 ^ (m - h))).IsTDesign
        3 (2 ^ m) (2 ^ m - 2 ^ (m - h)) l := by
  classical
  have hAi : (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).weightDistribution (2 ^ m - 2 ^ (m - h)) ≠ 0 := by
    rw [weightDistribution_liftedReedMuller_one_mid K hh hhℓ hℓm hdimK]
    exact mul_ne_zero (by positivity)
      (Matrix.rankCount_pos (by decide : 2 ≤ 2) hhℓ (hhℓ.trans hℓm)).ne'
  have hi : 3 ≤ 2 ^ m - 2 ^ (m - h) := by
    have h1 : 2 ^ (m - h) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h3 : 4 ≤ 2 ^ (m - 1) :=
      (show 4 = 2 ^ 2 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact liftedReedMullerCode_supportBlocks_isTDesign_three K hm 1 hi hAi

/-- Minimum-weight support blocks of `liftedCode K (RM_2(1, m))` coincide with those of
`RM_2(1, m)` (Remark `main.tex:1099–1104`). -/
theorem supportBlocks_liftedReedMuller_one_minWeight (K : Type*) [Field K] [Algebra (ZMod 2) K]
    {m : ℕ} (hm : 1 ≤ m) :
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).supportBlocks (2 ^ (m - 1)) =
      (TauCeti.reedMullerCode (ZMod 2) 1 m :
        Set ((Fin m → ZMod 2) → ZMod 2)).supportBlocks (2 ^ (m - 1)) := by
  have hd : (TauCeti.reedMullerCode (ZMod 2) 1 m :
      Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (m - 1) :=
    TauCeti.hammingMinDist_reedMullerCode_zmod_two hm
  simpa [hd] using supportBlocks_liftedCode_minDist K (TauCeti.reedMullerCode (ZMod 2) 1 m)

end FirstOrderWeightDist

/-! ### 4. Three-weight lifted code over $\mathbb{F}_4$, unconditional $\lambda_m$ theorem, and
example -/

section GFFourAndConjecture

private lemma rankCount_two_two_one (m : ℕ) : Matrix.rankCount 2 2 m 1 = 3 * (2 ^ m - 1) := by
  rw [Matrix.rankCount_eq_qBinom_mul_prod, show qBinom 2 2 1 = 3 by decide, Finset.prod_range_one,
    pow_zero]

private lemma rankCount_two_two_two (m : ℕ) :
    Matrix.rankCount 2 2 m 2 = (2 ^ m - 1) * (2 ^ m - 2) := by
  rw [Matrix.rankCount_eq_qBinom_mul_prod, show qBinom 2 2 2 = 1 by decide, one_mul,
    Finset.prod_range_succ, Finset.prod_range_one, pow_zero, pow_one]

private lemma two_pow_sub_pred_eq {m : ℕ} (hm : 1 ≤ m) : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := by
  have h : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

private lemma two_pow_sub_two_eq {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m - 2 ^ (m - 2) = 3 * 2 ^ (m - 2) := by
  have h : 2 ^ m = 4 * 2 ^ (m - 2) := by
    conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
    ring
  omega

/-- Exact weight distribution of the three-weight lifted code `RM_2(1, m)(2 | 2^2)`
for `m ≥ 3`. -/
theorem weightDistribution_liftedReedMuller_one_gf_four (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m : ℕ} (hm : 3 ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = 2) :
    let C := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
    C.weightDistribution 0 = 1 ∧
      C.weightDistribution (2 ^ (m - 1)) = 3 * (2 ^ (m + 1) - 2) ∧
      C.weightDistribution (3 * 2 ^ (m - 2)) = 4 * (2 ^ m - 1) * (2 ^ m - 2) ∧
      C.weightDistribution (2 ^ m) = 3 * (2 ^ (m + 1) - 1) ∧
      (∀ i : ℕ, i ≠ 0 → i ≠ 2 ^ (m - 1) → i ≠ 3 * 2 ^ (m - 2) → i ≠ 2 ^ m →
        C.weightDistribution i = 0) := by
  dsimp only
  set C := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
  have h0 : C.weightDistribution 0 = 1 :=
    Set.weightDistribution_zero (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)).zero_mem
  have h1 : C.weightDistribution (2 ^ (m - 1)) = 3 * (2 ^ (m + 1) - 2) := by
    have hm1 := weightDistribution_liftedReedMuller_one_mid K (m := m) (ℓ := 2) (h := 1)
      (by omega) (by omega) (by omega) hdimK
    rw [two_pow_sub_pred_eq (by omega), rankCount_two_two_one] at hm1
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    dsimp only [C]; rw [hm1, hpow]; omega
  have h2 : C.weightDistribution (3 * 2 ^ (m - 2)) = 4 * (2 ^ m - 1) * (2 ^ m - 2) := by
    have hm2 := weightDistribution_liftedReedMuller_one_mid K (m := m) (ℓ := 2) (h := 2)
      (by omega) (by omega) (by omega) hdimK
    rw [two_pow_sub_two_eq (by omega), rankCount_two_two_two] at hm2
    rw [hm2]; ring
  have hfull : C.weightDistribution (2 ^ m) = 3 * (2 ^ (m + 1) - 1) := by
    have hf := weightDistribution_liftedReedMuller_one_full K (m := m) (ℓ := 2)
      (by omega) (by omega) hdimK
    have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), two_pow_sub_pred_eq (by omega),
      two_pow_sub_two_eq (by omega), h1, h2] at hf
    have hX : 2 ≤ 2 ^ m :=
      (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hpow2 : 2 ^ (2 * (m + 1)) = 4 * (2 ^ m) ^ 2 := by
      rw [mul_comm, pow_mul, pow_succ']; ring
    have hsum_eq : 1 + (3 * (2 ^ (m + 1) - 2) + 4 * (2 ^ m - 1) * (2 ^ m - 2)) +
        3 * (2 ^ (m + 1) - 1) = 2 ^ (2 * (m + 1)) := by
      rw [hpow1, hpow2]
      zify [hX, show 1 ≤ 2 ^ m by omega, show 2 ≤ 2 * 2 ^ m by omega,
        show 1 ≤ 2 * 2 ^ m by omega]
      ring
    rw [hf, ← hsum_eq]
    omega
  have hother : ∀ i : ℕ, i ≠ 0 → i ≠ 2 ^ (m - 1) → i ≠ 3 * 2 ^ (m - 2) → i ≠ 2 ^ m →
      C.weightDistribution i = 0 := fun i hi0 hi1 hi2 hiF ↦
    weightDistribution_liftedReedMuller_one_other K hdimK hi0 hiF fun h hh ↦ by
      have hh' : h = 1 ∨ h = 2 := by rw [Finset.mem_Icc] at hh; omega
      rcases hh' with rfl | rfl
      · rwa [two_pow_sub_pred_eq (by omega)]
      · rwa [two_pow_sub_two_eq (by omega)]
  exact ⟨h0, h1, h2, hfull, hother⟩

/-- **Three-weight polynomial of $\mathrm{RM}_2(1, m)(2 \mid 2^2)$** (`\label{cor-3wtcoderm}`):
for `m ≥ 3` and `[Module.finrank (ZMod 2) K = 2]`, the univariate weight polynomial is
`1 + 3(2^(m+1) - 2) X^(2^(m-1)) + 4(2^m - 1)(2^m - 2) X^(3 * 2^(m-2))`
`+ 3(2^(m+1) - 1) X^(2^m)`. -/
theorem weightPolynomial_liftedReedMuller_one_gf_four (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m : ℕ} (hm : 3 ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = 2) :
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).weightPolynomial =
      1 +
        Polynomial.C ((3 * (2 ^ (m + 1) - 2) : ℕ) : ℤ) * Polynomial.X ^ (2 ^ (m - 1)) +
        Polynomial.C ((4 * (2 ^ m - 1) * (2 ^ m - 2) : ℕ) : ℤ) *
          Polynomial.X ^ (3 * 2 ^ (m - 2)) +
        Polynomial.C ((3 * (2 ^ (m + 1) - 1) : ℕ) : ℤ) * Polynomial.X ^ (2 ^ m) := by
  have hwp := weightPolynomial_liftedReedMuller_one K (m := m) (ℓ := 2)
    (by omega) (by omega) hdimK
  have ⟨_, h1, h2, hfull, _⟩ := weightDistribution_liftedReedMuller_one_gf_four K hm hdimK
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  dsimp only at hwp
  rw [hwp, hIcc, Finset.sum_pair (by decide), two_pow_sub_pred_eq (by omega),
    two_pow_sub_two_eq (by omega), h1, h2, hfull]
  ring

/-- Homogeneous bivariate weight enumerator of `RM_2(1, m)(2 | 2^2)` for `m ≥ 3`. -/
theorem weightEnumerator_liftedReedMuller_one_gf_four (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m : ℕ} (hm : 3 ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = 2) :
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).weightEnumerator =
      MvPolynomial.X 0 ^ (2 ^ m) +
        MvPolynomial.C ((3 * (2 ^ (m + 1) - 2) : ℕ) : ℤ) *
          MvPolynomial.X 0 ^ (2 ^ (m - 1)) * MvPolynomial.X 1 ^ (2 ^ (m - 1)) +
        MvPolynomial.C ((4 * (2 ^ m - 1) * (2 ^ m - 2) : ℕ) : ℤ) *
          MvPolynomial.X 0 ^ (2 ^ (m - 2)) * MvPolynomial.X 1 ^ (3 * 2 ^ (m - 2)) +
        MvPolynomial.C ((3 * (2 ^ (m + 1) - 1) : ℕ) : ℤ) * MvPolynomial.X 1 ^ (2 ^ m) := by
  have ⟨_, h1, h2, hfull, _⟩ := weightDistribution_liftedReedMuller_one_gf_four K hm hdimK
  rw [Set.weightEnumerator_def, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hred := sum_liftedReedMuller_one_support K (m := m) (ℓ := 2) (by omega) hdimK
    (fun w a ↦ MvPolynomial.C (a : ℤ) *
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (2 ^ m - w) * MvPolynomial.X 1 ^ w)
    (fun _ ↦ by simp)
  dsimp only at hred
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hsub1 : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := two_pow_sub_pred_eq (by omega)
  have hsub2 : 2 ^ m - 3 * 2 ^ (m - 2) = 2 ^ (m - 2) := by
    have h := two_pow_sub_two_eq (by omega : 2 ≤ m)
    have hp : 2 ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 2)
    omega
  conv_lhs => rw [hred]
  rw [hIcc, Finset.sum_pair (by decide), two_pow_sub_pred_eq (by omega),
    two_pow_sub_two_eq (by omega), h1, h2, hfull, Nat.sub_zero, Nat.sub_self, hsub1, hsub2]
  simp [add_assoc]

private lemma mulVecLin_surjective_of_rank_two {m : ℕ}
    {B₁ : Matrix (Fin 2) (Fin m) (ZMod 2)} (hrank : B₁.rank = 2) :
    Function.Surjective B₁.mulVecLin :=
  LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
    have h : Module.finrank (ZMod 2) (LinearMap.range B₁.mulVecLin) = 2 := hrank
    rw [h, Module.finrank_fin_fun]))

private lemma exists_gl_mul_eq_of_same_zero_set {m : ℕ}
    {B B' : Matrix (Fin 2) (Option (Fin m)) (ZMod 2)}
    (hB : (splitMatrixEquiv 2 m B).1.rank = 2) (hB' : (splitMatrixEquiv 2 m B').1.rank = 2)
    (hsame : ∀ x : Fin m → ZMod 2,
      B' *ᵥ (rmOneGenMatrix m).col x = 0 ↔ B *ᵥ (rmOneGenMatrix m).col x = 0) :
    ∃ U : GL (Fin 2) (ZMod 2), U.val * B = B' := by
  set B₁ := (splitMatrixEquiv 2 m B).1
  set b₂ := (splitMatrixEquiv 2 m B).2
  set B'₁ := (splitMatrixEquiv 2 m B').1
  set b'₂ := (splitMatrixEquiv 2 m B').2
  have hsurj : Function.Surjective B₁.mulVecLin := mulVecLin_surjective_of_rank_two hB
  have hsurj' : Function.Surjective B'₁.mulVecLin := mulVecLin_surjective_of_rank_two hB'
  have hiff : ∀ x : Fin m → ZMod 2, B'₁ *ᵥ x = b'₂ ↔ B₁ *ᵥ x = b₂ := fun x ↦ by
    simpa only [mulVec_rmOneGenMatrix_col_eq_zero_iff] using hsame x
  obtain ⟨x₀, hx₀_lin⟩ := hsurj b₂
  have hx₀ : B₁ *ᵥ x₀ = b₂ := hx₀_lin
  have hx₀' : B'₁ *ᵥ x₀ = b'₂ := (hiff x₀).mpr hx₀
  have hker : ∀ v : Fin m → ZMod 2, B₁ *ᵥ v = 0 → B'₁ *ᵥ v = 0 := fun v hv ↦ by
    have h2 : B'₁ *ᵥ (x₀ + v) = b'₂ :=
      (hiff (x₀ + v)).mpr (by rw [Matrix.mulVec_add, hx₀, hv, add_zero])
    rw [Matrix.mulVec_add, hx₀'] at h2
    exact add_left_cancel (a := b'₂) (by rw [add_zero]; exact h2)
  choose xvec hxvec using fun j : Fin 2 ↦ hsurj (Pi.single j 1)
  let U : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ (B'₁ *ᵥ xvec j) i
  have hUB₁ : ∀ v : Fin m → ZMod 2, U *ᵥ (B₁ *ᵥ v) = B'₁ *ᵥ v := fun v ↦ by
    let w : Fin m → ZMod 2 := v - ∑ j : Fin 2, (B₁ *ᵥ v) j • xvec j
    have hw : B₁ *ᵥ w = 0 := by
      have hlin : B₁ *ᵥ w = B₁ *ᵥ v - ∑ j : Fin 2, (B₁ *ᵥ v) j • (B₁ *ᵥ xvec j) := by
        change B₁.mulVecLin (v - ∑ j : Fin 2, (B₁ *ᵥ v) j • xvec j) = _
        rw [map_sub, map_sum]
        simp only [map_smul, Matrix.mulVecLin_apply]
      rw [hlin]
      have hsum : (∑ j : Fin 2, (B₁ *ᵥ v) j • (B₁ *ᵥ xvec j)) = B₁ *ᵥ v := by
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hxj : ∀ j : Fin 2, (B₁ *ᵥ xvec j) i = if i = j then 1 else 0 := fun j ↦ by
          simpa [Pi.single_apply] using congrFun (hxvec j) i
        simp [hxj]
      rw [hsum, sub_self]
    have hw' := hker w hw
    have hlin' : B'₁ *ᵥ w = B'₁ *ᵥ v - ∑ j : Fin 2, (B₁ *ᵥ v) j • (B'₁ *ᵥ xvec j) := by
      change B'₁.mulVecLin (v - ∑ j : Fin 2, (B₁ *ᵥ v) j • xvec j) = _
      rw [map_sub, map_sum]
      simp only [map_smul, Matrix.mulVecLin_apply]
    rw [sub_eq_zero.mp (hlin'.symm.trans hw')]
    ext i; simp [U, Matrix.mulVec, dotProduct, mul_comm]
  have hUB₁_mat : U * B₁ = B'₁ := Matrix.mulVec_injective (by
    ext v i; simpa [Matrix.mulVec_mulVec] using congrFun (hUB₁ v) i)
  have hUb₂ : U *ᵥ b₂ = b'₂ := by rw [← hx₀, hUB₁ x₀, hx₀']
  have hUB : U * B = B' := by
    ext i o
    cases o with
    | none =>
      have hi := congrFun hUb₂ i
      simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, b₂, b'₂,
        splitMatrixEquiv_snd_apply] using hi
    | some j =>
      have hij := congrFun (congrFun hUB₁_mat i) j
      simpa only [Matrix.mul_apply, B₁, B'₁, splitMatrixEquiv_fst_apply] using hij
  have hUsurj : Function.Surjective U.mulVecLin := fun y ↦ by
    obtain ⟨v, hv⟩ := hsurj' y
    exact ⟨B₁ *ᵥ v, by simpa [Matrix.mulVecLin_apply, hUB₁ v] using hv⟩
  let eU : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    LinearEquiv.ofBijective U.mulVecLin ⟨LinearMap.injective_iff_surjective.mpr hUsurj, hUsurj⟩
  let V : Matrix (Fin 2) (Fin 2) (ZMod 2) := LinearMap.toMatrix' (eU.symm : _ →ₗ[ZMod 2] _)
  have hUV : U * V = 1 := Matrix.mulVec_injective (by
    ext y i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    rw [show V *ᵥ y = eU.symm y from LinearMap.toMatrix'_mulVec _ y]
    exact congrFun (eU.apply_symm_apply y) i)
  have hVU : V * U = 1 := Matrix.mulVec_injective (by
    ext y i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    rw [show V *ᵥ (U *ᵥ y) = eU.symm (eU y) from LinearMap.toMatrix'_mulVec _ (U *ᵥ y)]
    exact congrFun (eU.symm_apply_apply y) i)
  exact ⟨⟨U, V, hUV, hVU⟩, hUB⟩

/-- Exact block-count relation at weight `3 * 2^(m - 2)` in `RM_2(1, m)(2 | 2^2)`: each support
block arises from exactly `|GL(2, F₂)| = 6` codewords, so
`6 * #((liftedCode K (RM_2(1, m))).supportBlocks (3 * 2^(m - 2))) = 4 * (2^m - 1) * (2^m - 2)`. -/
theorem card_supportBlocks_liftedReedMuller_one_gf_four (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 3 ≤ m) (hdimK : Module.finrank (ZMod 2) K = 2) :
    6 * #((liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
        Set ((Fin m → ZMod 2) → K)).supportBlocks (3 * 2 ^ (m - 2))) =
      4 * (2 ^ m - 1) * (2 ^ m - 2) := by
  classical
  have _ : Fintype K := Fintype.ofFinite K
  set w := 3 * 2 ^ (m - 2)
  set C := liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)
  let b : Module.Basis (Fin 2) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hdimK)
  obtain ⟨hG, hli⟩ := rmOneGenMatrix_isGeneratorMatrix_and_linearIndependent m
  let M : Finset (Matrix (Fin 2) (Option (Fin m)) (ZMod 2)) :=
    Finset.univ.filter fun B ↦
      #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦ B *ᵥ (rmOneGenMatrix m).col x = 0) =
        2 ^ (m - 2)
  have hM_mem : ∀ B : Matrix (Fin 2) (Option (Fin m)) (ZMod 2),
      B ∈ M ↔ (splitMatrixEquiv 2 m B).1.rank = 2 := fun B ↦ by
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hsol : #(Finset.univ.filter fun x : Fin m → ZMod 2 ↦
          (splitMatrixEquiv 2 m B).1 *ᵥ x = (splitMatrixEquiv 2 m B).2) = 2 ^ (m - 2) := by
        simpa only [mulVec_rmOneGenMatrix_col_eq_zero_iff] using h
      by_cases hmem : (splitMatrixEquiv 2 m B).2 ∈
          LinearMap.range (splitMatrixEquiv 2 m B).1.mulVecLin
      · rw [card_sol_mulVec_eq_of_mem hmem] at hsol
        have hexp := Nat.pow_right_injective (by omega : 2 ≤ 2) hsol
        have hle : (splitMatrixEquiv 2 m B).1.rank ≤ m := by
          simpa using Matrix.rank_le_width (splitMatrixEquiv 2 m B).1
        omega
      · rw [card_sol_mulVec_eq_zero_of_not_mem hmem] at hsol
        exact absurd hsol.symm (by positivity)
    · intro hrank
      have hmem : (splitMatrixEquiv 2 m B).2 ∈
          LinearMap.range (splitMatrixEquiv 2 m B).1.mulVecLin :=
        LinearMap.range_eq_top.mpr (mulVecLin_surjective_of_rank_two hrank) ▸ Submodule.mem_top
      have hsol := card_sol_mulVec_eq_of_mem hmem
      rw [hrank] at hsol
      simpa only [mulVec_rmOneGenMatrix_col_eq_zero_iff] using hsol
  have hcardM : #M = 4 * (2 ^ m - 1) * (2 ^ m - 2) := by
    have hsub_eq := two_pow_sub_two_eq (by omega : 2 ≤ m)
    have hp : 2 ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 2)
    have hwle : w ≤ Fintype.card (Fin m → ZMod 2) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; omega
    have hwd := weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix b hG hli hwle
    have hsub : Fintype.card (Fin m → ZMod 2) - w = 2 ^ (m - 2) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; omega
    rw [hsub] at hwd
    exact hwd.symm.trans (weightDistribution_liftedReedMuller_one_gf_four K hm hdimK).2.2.1
  let suppOf : Matrix (Fin 2) (Option (Fin m)) (ZMod 2) → Finset (Fin m → ZMod 2) :=
    fun B ↦ Function.hammingSupport (codewordOfMatrix b (rmOneGenMatrix m) B)
  have himg : M.image suppOf = (C : Set ((Fin m → ZMod 2) → K)).supportBlocks w := by
    ext S
    rw [Finset.mem_image, Set.mem_supportBlocks_iff_hammingNorm]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨codewordOfMatrix b (rmOneGenMatrix m) B,
        by rw [← coe_matrixToLiftedCodeEquiv_apply b hG hli B]
           exact (matrixToLiftedCodeEquiv b hG hli B).2, ?_, rfl⟩
      rw [hammingNorm_codewordOfMatrix]
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      rw [hB, Fintype.card_fun, ZMod.card, Fintype.card_fin, two_pow_sub_two_eq (by omega)]
    · rintro ⟨x, hx, hwt, rfl⟩
      let B := (matrixToLiftedCodeEquiv b hG hli).symm ⟨x, hx⟩
      have hx_eq : codewordOfMatrix b (rmOneGenMatrix m) B = x := by
        have h :=
          congrArg Subtype.val ((matrixToLiftedCodeEquiv b hG hli).apply_symm_apply ⟨x, hx⟩)
        rwa [coe_matrixToLiftedCodeEquiv_apply] at h
      refine ⟨B, ?_, by simp [suppOf, hx_eq]⟩
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnorm := hammingNorm_codewordOfMatrix b (rmOneGenMatrix m) B
      rw [hx_eq, hwt, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hnorm
      have hcard_le : #(Finset.univ.filter fun j : Fin m → ZMod 2 ↦
          B *ᵥ (rmOneGenMatrix m).col j = 0) ≤ 2 ^ m := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m → ZMod 2)) _
      have h := two_pow_sub_two_eq (by omega : 2 ≤ m)
      have hp : 2 ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m 2)
      omega
  have hfiber : ∀ S ∈ M.image suppOf, #(M.filter fun B' ↦ suppOf B' = S) = 6 := by
    intro S hS
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
    have hrankB : (splitMatrixEquiv 2 m B).1.rank = 2 := (hM_mem B).mp hB
    have hsurjB : Function.Surjective (splitMatrixEquiv 2 m B).1.mulVecLin :=
      mulVecLin_surjective_of_rank_two hrankB
    have hcardGL : Fintype.card (GL (Fin 2) (ZMod 2)) = 6 := by
      have h := Matrix.natCard_GL_eq_cardGL (F := ZMod 2) 2
      rw [Nat.card_eq_fintype_card, ZMod.card] at h
      rw [h, Matrix.cardGL_def]; decide
    rw [← hcardGL, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (U : GL (Fin 2) (ZMod 2)) _ ↦ U.val * B) ?_ ?_ ?_
    · intro U _
      have hsame : ∀ x : Fin m → ZMod 2,
          (U.val * B) *ᵥ (rmOneGenMatrix m).col x = 0 ↔ B *ᵥ (rmOneGenMatrix m).col x = 0 := by
        intro x
        rw [← Matrix.mulVec_mulVec]
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
        have h1 := congrArg (fun v ↦ (U⁻¹).val *ᵥ v) h0
        simpa [Matrix.mulVec_mulVec] using h1
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
        simpa only [hsame] using hB
      · ext x
        simp only [suppOf, Function.mem_hammingSupport, ne_eq,
          codewordOfMatrix_apply_eq_zero_iff, hsame]
    · intro U₁ _ U₂ _ heq
      ext i j
      obtain ⟨v, hv⟩ := hsurjB (Pi.single j 1)
      have hv' : (splitMatrixEquiv 2 m B).1 *ᵥ v = Pi.single j 1 := hv
      have hB1 : U₁.val * (splitMatrixEquiv 2 m B).1 = U₂.val * (splitMatrixEquiv 2 m B).1 := by
        ext r c
        have hrc := congrFun (congrFun heq r) (some c)
        simpa only [Matrix.mul_apply, splitMatrixEquiv_fst_apply] using hrc
      have hmul := congrArg (fun M' ↦ (M' *ᵥ v) i) hB1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv'] at hmul
      simpa [Matrix.mulVec_single] using hmul
    · intro B' hB'
      rw [Finset.mem_filter] at hB'
      have hsame : ∀ x : Fin m → ZMod 2,
          B' *ᵥ (rmOneGenMatrix m).col x = 0 ↔ B *ᵥ (rmOneGenMatrix m).col x = 0 := fun x ↦ by
        have hx := Finset.ext_iff.mp hB'.2 x
        simp only [suppOf, Function.mem_hammingSupport, ne_eq,
          codewordOfMatrix_apply_eq_zero_iff] at hx
        exact not_iff_not.mp hx
      obtain ⟨U, hUB⟩ := exists_gl_mul_eq_of_same_zero_set hrankB ((hM_mem B').mp hB'.1) hsame
      exact ⟨U, Finset.mem_univ U, hUB⟩
  have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := suppOf) (s := M) (t := M.image suppOf)
    (fun B hB ↦ Finset.mem_image_of_mem suppOf hB)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, himg, mul_comm] at hsum_fib
  exact hsum_fib.symm.trans hcardM

/-- **Unconditional resolution of Conjecture 35 (`\label{conj-august31}`, `main.tex:1116–1122`)**:
for `m ≥ 3` and any finite field `K` of degree `2` over `ZMod 2`, the weight-`3 * 2^(m - 2)`
support blocks of `liftedCode K (RM_2(1, m))` form a simple `3-(2^m, 3 * 2^(m - 2), λ_m)` design
with exact integer parameter
`λ_m = (2 * (3 * 2^(m - 2)).choose 3 * (2^m - 1) * (2^m - 2)) / (3 * (2^m).choose 3)`,
and `3 * (2^m).choose 3` divides `2 * (3 * 2^(m - 2)).choose 3 * (2^m - 1) * (2^m - 2)`. -/
theorem threeDesign_liftedReedMuller_one_gf_four_lambda (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod 2) K] {m : ℕ} (hm : 3 ≤ m) (hdimK : Module.finrank (ZMod 2) K = 2) :
    ((liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
      Set ((Fin m → ZMod 2) → K)).supportBlocks (3 * 2 ^ (m - 2))).IsTDesign
        3 (2 ^ m) (3 * 2 ^ (m - 2))
        ((2 * (3 * 2 ^ (m - 2)).choose 3 * (2 ^ m - 1) * (2 ^ m - 2)) /
          (3 * (2 ^ m).choose 3)) ∧
      (3 * (2 ^ m).choose 3) ∣
        (2 * (3 * 2 ^ (m - 2)).choose 3 * (2 ^ m - 1) * (2 ^ m - 2)) := by
  obtain ⟨l, hl⟩ := liftedReedMuller_one_supportBlocks_isTDesign_three K (m := m) (ℓ := 2)
    (h := 2) hm (by omega) (by omega) (by omega) hdimK
  rw [two_pow_sub_two_eq (by omega)] at hl
  have hcnt := hl.card_mul_choose_eq
  have hblk := card_supportBlocks_liftedReedMuller_one_gf_four K hm hdimK
  have hmul : (3 * (2 ^ m).choose 3) * l =
      2 * (3 * 2 ^ (m - 2)).choose 3 * (2 ^ m - 1) * (2 ^ m - 2) := by
    have h6 : 6 * (l * (2 ^ m).choose 3) =
        4 * (2 ^ m - 1) * (2 ^ m - 2) * (3 * 2 ^ (m - 2)).choose 3 := by
      rw [← hcnt, ← mul_assoc, hblk]
    linarith
  have hden_pos : 0 < 3 * (2 ^ m).choose 3 :=
    Nat.mul_pos (by omega) (Nat.choose_pos
      ((show 3 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right (by omega) hm)))
  have hl_eq : l = (2 * (3 * 2 ^ (m - 2)).choose 3 * (2 ^ m - 1) * (2 ^ m - 2)) /
      (3 * (2 ^ m).choose 3) :=
    Nat.eq_div_of_mul_eq_right hden_pos.ne' hmul
  exact ⟨hl_eq ▸ hl, ⟨l, hmul.symm⟩⟩

/-- **Example 36 (`main.tex:1124–1130`)**: for any finite field `K` of degree `2` over `ZMod 2`,
`liftedCode K (RM_2(1, 4))` has parameters `[16, 5, 8]_4`, weight polynomial
`1 + 90 X^8 + 840 X^12 + 93 X^16`, and weight-`12` support blocks forming a simple
`3-(16, 12, 55)` design. -/
theorem liftedReedMuller_one_four_gf_four_example (K : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] (hdimK : Module.finrank (ZMod 2) K = 2) :
    let C := liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 4)
    Fintype.card K = 4 ∧
      Fintype.card (Fin 4 → ZMod 2) = 16 ∧
      Module.finrank K C = 5 ∧
      (C : Set ((Fin 4 → ZMod 2) → K)).hammingMinDist = 8 ∧
      (C : Set ((Fin 4 → ZMod 2) → K)).weightPolynomial =
        1 + Polynomial.C (90 : ℤ) * Polynomial.X ^ 8 +
          Polynomial.C (840 : ℤ) * Polynomial.X ^ 12 +
          Polynomial.C (93 : ℤ) * Polynomial.X ^ 16 ∧
      ((C : Set ((Fin 4 → ZMod 2) → K)).supportBlocks 12).IsTDesign 3 16 12 55 := by
  dsimp only
  have hcardK : Fintype.card K = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdimK]; norm_num
  have hparam := liftedReedMullerCode_parameters K (m := 4) (r := 1) (by omega) (by omega)
  dsimp only at hparam
  have hwp := weightPolynomial_liftedReedMuller_one_gf_four K (m := 4) (by omega) hdimK
  have hdes := (threeDesign_liftedReedMuller_one_gf_four_lambda K (m := 4) (by omega) hdimK).1
  refine ⟨hcardK, by simp, ?_, ?_, ?_, ?_⟩
  · change Module.finrank K (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((1 : ℕ) : ℤ) 4)) = 5
    rw [hparam.2.1]; decide
  · change (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((1 : ℕ) : ℤ) 4) :
      Set ((Fin 4 → ZMod 2) → K)).hammingMinDist = 8
    rw [hparam.2.2.1]; norm_num
  · rw [hwp]; norm_num
  · convert hdes using 1; decide

/-- Concrete non-vacuity instantiation of Example 36 (`m = 4`) on `GaloisField 2 2`. -/
theorem liftedReedMuller_one_four_galoisField_benchmark :
    ∃ (inst : DecidableEq (GaloisField 2 2)),
      let C := liftedCode (GaloisField 2 2) (TauCeti.reedMullerCode (ZMod 2) 1 4)
      Nat.card (GaloisField 2 2) = 4 ∧
        Module.finrank (GaloisField 2 2) C = 5 ∧
        @Set.hammingMinDist (Fin 4 → ZMod 2) _ _ (fun _ ↦ inst)
          (C : Set ((Fin 4 → ZMod 2) → GaloisField 2 2)) = 8 ∧
        @Set.weightPolynomial (Fin 4 → ZMod 2) _ _ _ (fun _ ↦ inst)
          (C : Set ((Fin 4 → ZMod 2) → GaloisField 2 2)) =
          1 + Polynomial.C (90 : ℤ) * Polynomial.X ^ 8 +
            Polynomial.C (840 : ℤ) * Polynomial.X ^ 12 +
            Polynomial.C (93 : ℤ) * Polynomial.X ^ 16 ∧
        ((C : Set ((Fin 4 → ZMod 2) → GaloisField 2 2)).supportBlocks 12).IsTDesign
          3 16 12 55 := by
  let instK : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  refine ⟨instK, ?_⟩
  let _ : DecidableEq (GaloisField 2 2) := instK
  have h := liftedReedMuller_one_four_gf_four_example (GaloisField 2 2)
    (GaloisField.finrank 2 (by decide))
  exact ⟨by rw [Nat.card_eq_fintype_card]; exact h.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

end GFFourAndConjecture

/-! ### 5. Weight enumerator of $\mathrm{RM}_2(m - 2, m)(2 \mid 2^\ell)$ via MacWilliams -/

section DualOrderWeightEnum

private lemma aeval_weightEnumerator_one_eq_aeval_weightPolynomial {ι β A : Type*} [Fintype ι]
    [Zero β] [DecidableEq β] [CommRing A] (C : Set (ι → β)) (x : A) :
    MvPolynomial.aeval ![1, x] C.weightEnumerator = Polynomial.aeval x C.weightPolynomial := by
  rw [Set.weightEnumerator_def, Set.weightPolynomial_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [Polynomial.aeval_monomial]

/-- **MacWilliams relation for $\mathrm{RM}_2(m - 2, m)(2 \mid 2^\ell)$**
(`\label{thm-liftedRMWD2}`, `main.tex:1137–1148`, bivariate form):
`2^(ℓ * (m + 1)) * W_{RM_2(m-2, m)(2|2^ℓ)}(X₀, X₁) =`
`W_{RM_2(1, m)(2|2^ℓ)}(X₀ + (2^ℓ - 1) X₁, X₀ - X₁)`. -/
theorem natCard_mul_weightEnumerator_liftedReedMuller_sub_two (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ : ℕ} (hm : 3 ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    ((2 ^ (ℓ * (m + 1)) : ℕ) : MvPolynomial (Fin 2) ℤ) *
        (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m) :
          Set ((Fin m → ZMod 2) → K)).weightEnumerator =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + ((2 ^ ℓ : ℕ) - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
        (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) :
          Set ((Fin m → ZMod 2) → K)).weightEnumerator := by
  have _ : Fintype K := Fintype.ofFinite K
  have hdual : Submodule.euclideanDual (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)) =
      liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m) := by
    have h := euclideanDual_liftedReedMullerCode K (r := 1) (m := m) (by omega)
    have hm2 : m - 1 - 1 = m - 2 := by omega
    simpa [hm2] using h
  have hcardC : Nat.card (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m)) =
      2 ^ (ℓ * (m + 1)) := natCard_liftedReedMuller_one K hdimK
  have hcardK : Nat.card K = 2 ^ ℓ := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdimK]
  have hmw := Submodule.natCard_mul_weightEnumerator_euclideanDual
    (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m))
  rwa [hdual, hcardC, hcardK] at hmw

/-- **Weight polynomial of $\mathrm{RM}_2(m - 2, m)(2 \mid 2^\ell)$ over $\mathbb{Q}$**
(`\label{thm-liftedRMWD2}`, `main.tex:1137–1148`, polynomial form): expresses the mapped
univariate weight polynomial in terms of the weight distribution `A_w` of
`RM_2(1, m)(2 | 2^ℓ)` from Theorem `\ref{thm-july241wtd}`. -/
theorem weightPolynomial_liftedReedMuller_sub_two_map_rat (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ : ℕ} (hm : 3 ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ) :
    let C₁ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
    let C₂ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m) :
      Set ((Fin m → ZMod 2) → K))
    C₂.weightPolynomial.map (Int.castRingHom ℚ) =
      Polynomial.C (((2 : ℚ) ^ (ℓ * (m + 1)))⁻¹) *
        ∑ w ∈ Finset.range (2 ^ m + 1),
          Polynomial.C (C₁.weightDistribution w : ℚ) *
            (1 + Polynomial.C ((2 : ℚ) ^ ℓ - 1) * Polynomial.X) ^ (2 ^ m - w) *
            (1 - Polynomial.X) ^ w := by
  dsimp only
  set C₁ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
  set C₂ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m) :
    Set ((Fin m → ZMod 2) → K))
  have hmw : ((2 ^ (ℓ * (m + 1)) : ℕ) : MvPolynomial (Fin 2) ℤ) * C₂.weightEnumerator =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + ((2 ^ ℓ : ℕ) - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
        C₁.weightEnumerator :=
    natCard_mul_weightEnumerator_liftedReedMuller_sub_two K hm hdimK
  have hev := TauCeti.aeval_macWilliams_identity hmw (A := Polynomial ℚ) 1 Polynomial.X
  have halg (inst : Algebra ℤ (Polynomial ℚ)) :
      @algebraMap ℤ (Polynomial ℚ) _ _ inst = Int.castRingHom (Polynomial ℚ) :=
    RingHom.ext_int _ _
  simp only [MvPolynomial.aeval_eq_eval₂Hom] at hev
  rw [halg _] at hev
  have hlhs : MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℚ)) ![1, Polynomial.X]
      C₂.weightEnumerator = C₂.weightPolynomial.map (Int.castRingHom ℚ) := by
    rw [Set.weightEnumerator_def, Set.weightPolynomial_def, map_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  have hrhs : MvPolynomial.eval₂Hom (Int.castRingHom (Polynomial ℚ))
      ![1 + ((2 ^ ℓ : ℕ) - 1 : Polynomial ℚ) * Polynomial.X, 1 - Polynomial.X]
      C₁.weightEnumerator =
      ∑ w ∈ Finset.range (2 ^ m + 1),
        Polynomial.C (C₁.weightDistribution w : ℚ) *
          (1 + Polynomial.C ((2 : ℚ) ^ ℓ - 1) * Polynomial.X) ^ (2 ^ m - w) *
          (1 - Polynomial.X) ^ w := by
    rw [Set.weightEnumerator_def, Fintype.card_fun, ZMod.card, Fintype.card_fin, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Polynomial.C_ofNat]
  rw [hlhs, hrhs] at hev
  have h2ne : (2 : ℚ) ^ (ℓ * (m + 1)) ≠ 0 := by positivity
  have hC : ((2 ^ (ℓ * (m + 1)) : ℕ) : Polynomial ℚ) =
      Polynomial.C ((2 : ℚ) ^ (ℓ * (m + 1))) := by simp [Polynomial.C_ofNat]
  rw [hC] at hev
  calc C₂.weightPolynomial.map (Int.castRingHom ℚ)
      = Polynomial.C (((2 : ℚ) ^ (ℓ * (m + 1)))⁻¹) *
          (Polynomial.C ((2 : ℚ) ^ (ℓ * (m + 1))) *
            C₂.weightPolynomial.map (Int.castRingHom ℚ)) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ h2ne, map_one, one_mul]
    _ = _ := by rw [hev]

/-- **Weight enumerator evaluation formula for $\mathrm{RM}_2(m - 2, m)(2 \mid 2^\ell)$**
(`\label{thm-liftedRMWD2}`, `main.tex:1137–1148`, rational substitution form): for every field `R`
of characteristic `0` and every `z : R` with `1 + (2^ℓ - 1) z ≠ 0`,
`W_{RM_2(m-2, m)(2|2^ℓ)}(z) = 2^(-ℓ(m+1)) (1 + (2^ℓ - 1) z)^(2^m) A((1 - z) / (1 + (2^ℓ - 1) z))`
where `A` is the weight polynomial of `RM_2(1, m)(2 | 2^ℓ)`. -/
theorem aeval_weightPolynomial_liftedReedMuller_sub_two (K : Type*) [Field K] [Finite K]
    [DecidableEq K] [Algebra (ZMod 2) K] {m ℓ : ℕ} (hm : 3 ≤ m)
    (hdimK : Module.finrank (ZMod 2) K = ℓ)
    {R : Type*} [Field R] [CharZero R] (z : R) (hz : 1 + ((2 : R) ^ ℓ - 1) * z ≠ 0) :
    let C₁ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
    let C₂ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m) :
      Set ((Fin m → ZMod 2) → K))
    Polynomial.aeval z C₂.weightPolynomial =
      ((2 : R) ^ (ℓ * (m + 1)))⁻¹ * (1 + ((2 : R) ^ ℓ - 1) * z) ^ (2 ^ m) *
        Polynomial.aeval ((1 - z) / (1 + ((2 : R) ^ ℓ - 1) * z)) C₁.weightPolynomial := by
  dsimp only
  set C₁ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) 1 m) : Set ((Fin m → ZMod 2) → K))
  set C₂ := (liftedCode K (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m) :
    Set ((Fin m → ZMod 2) → K))
  have hmw : ((2 ^ (ℓ * (m + 1)) : ℕ) : MvPolynomial (Fin 2) ℤ) * C₂.weightEnumerator =
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + ((2 ^ ℓ : ℕ) - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
        C₁.weightEnumerator :=
    natCard_mul_weightEnumerator_liftedReedMuller_sub_two K hm hdimK
  have hev := TauCeti.aeval_macWilliams_identity hmw (A := R) 1 z
  rw [aeval_weightEnumerator_one_eq_aeval_weightPolynomial] at hev
  have hrhs : MvPolynomial.aeval ![1 + ((2 ^ ℓ : ℕ) - 1 : R) * z, 1 - z] C₁.weightEnumerator =
      (1 + ((2 : R) ^ ℓ - 1) * z) ^ (2 ^ m) *
        Polynomial.aeval ((1 - z) / (1 + ((2 : R) ^ ℓ - 1) * z)) C₁.weightPolynomial := by
    set u : R := 1 + ((2 : R) ^ ℓ - 1) * z
    have hu_eq : 1 + ((2 ^ ℓ : ℕ) - 1 : R) * z = u := by simp [u]
    rw [hu_eq, Set.weightEnumerator_def, Set.weightPolynomial_def,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwle : w ≤ 2 ^ m := by rw [Finset.mem_range] at hw; omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.aeval_monomial, algebraMap_int_eq, eq_intCast, map_intCast]
    rw [div_pow, show u ^ (2 ^ m) = u ^ (2 ^ m - w) * u ^ w by
      rw [← pow_add, Nat.sub_add_cancel hwle]]
    have hupow : u ^ w ≠ 0 := pow_ne_zero w hz
    field_simp [hupow]
  rw [hrhs] at hev
  have h2ne : (2 : R) ^ (ℓ * (m + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcast : ((2 ^ (ℓ * (m + 1)) : ℕ) : R) = (2 : R) ^ (ℓ * (m + 1)) := by push_cast; rfl
  rw [hcast] at hev
  calc Polynomial.aeval z C₂.weightPolynomial
      = ((2 : R) ^ (ℓ * (m + 1)))⁻¹ * (((2 : R) ^ (ℓ * (m + 1))) *
          Polynomial.aeval z C₂.weightPolynomial) := by field_simp [h2ne]
    _ = ((2 : R) ^ (ℓ * (m + 1)))⁻¹ * (1 + ((2 : R) ^ ℓ - 1) * z) ^ (2 ^ m) *
          Polynomial.aeval ((1 - z) / (1 + ((2 : R) ^ ℓ - 1) * z)) C₁.weightPolynomial := by
        rw [hev]; ring

end DualOrderWeightEnum

end Papers.arxiv_2407_15104

end
