module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfei Jin, Liming Ma, Chaoping Xing,
   Haiyan Zhou, "New Families of Non-Reed–Solomon MDS Codes", arXiv:2411.14779,
   https://arxiv.org/abs/2411.14779, DOI: https://doi.org/10.1109/tit.2025.3647222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.OrderedSumset
public import PaperLib.InformationTheory.Coding.SchurProduct

/-!
# General Framework for Non-Reed–Solomon MDS Evaluation Codes

This module formalizes Sections 2 and 3 of `main.tex` — integer
doubling sumset bounds, the Schur-square non-Reed–Solomon criterion for MDS codes, subset-indexed
monomial evaluation codes `C(T, I)`, zero-set obstruction families `S`, the unconditional MDS part
of Proposition 3.1, the `[6, 3]_7` counterexample `I = {0, 1, 8}` over `ZMod 7` refuting the
unedited Part 2 claim, and its sharp `2 * i < n` repair — together with the shared
punctured-interval, Vieta elementary-symmetric, Schur-square boundary, and Generalized Reed–Solomon
matrix-certificate infrastructure used across Sections 4, 5, and 6.

## Main declarations

* `card_add_self_ge_two_mul_sub_one_int`, `isArithProgression_of_card_add_self_eq_int`,
  `two_mul_le_card_add_self_of_not_isArithProgression_int`,
  `two_mul_le_card_add_self_of_not_isArithProgression_nat`, `finrank_grsCode_sq_of_le_card_div_two`,
  `not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq`.
* `isMDS_and_not_isEquivalentReedSolomon_polySubspaceEvalCode`, `reindex_polySubspaceEvalCode`,
  `reindex_monomialEvalCode`, `finsetMonomialEvalCode`,
  `isPermutationEquivalent_monomialEvalCode_finsetMonomialEvalCode`,
  `exists_finLinearCode_of_finsetMonomialEvalCode`, `polyZeroFinset`, `zeroSubsetFamily`,
  `disjoint_powersetCard_zeroSubsetFamily_iff`.
* `isMDS_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily`,
  `finsetMonomialEvalCode_counterexample_zmod_seven_eq_reedSolomonCode`,
  `counterexample_finsetMonomialEvalCode_zmod_seven`, `not_forall_prop_3_1_part2`,
  `two_mul_le_finrank_finsetMonomialEvalCode_sq_of_not_isArithProgression`,
  `not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily`,
  `two_mul_le_finrank_finsetMonomialEvalCode_sq_of_two_mul_max'_lt`,
  `not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_two_mul_max'_lt`.
* `puncturedInterval`, `finsetEsymm`, `coeff_prod_X_sub_C_eq_finsetEsymm`,
  `mem_zeroSubsetFamily_puncturedInterval_iff`,
  `disjoint_powersetCard_zeroSubsetFamily_puncturedInterval_iff`,
  `two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff`,
  `isMDS_finsetMonomialEvalCode_puncturedInterval`,
  `not_isEquivalentReedSolomon_finsetMonomialEvalCode_puncturedInterval`,
  `monomialEvalCode_eq_grsCode_of_matrix_mul`,
  `isEquivalentReedSolomon_monomialEvalCode_of_matrix_mul`,
  `isEquivalentReedSolomon_finsetMonomialEvalCode_of_matrix_mul`.

## Source correspondence

Corresponds to `main.tex`:
* Subsection 2.2 (`\label{sub:2.2}`, Lemma 2.1 `\label{lem:2.1}`, lines 380–391):
  `card_add_self_ge_two_mul_sub_one_int`, `isArithProgression_of_card_add_self_eq_int`,
  `two_mul_le_card_add_self_of_not_isArithProgression_int`,
  `two_mul_le_card_add_self_of_not_isArithProgression_nat`.
* Subsection 2.3 (`\label{sub:2.3}`, Definition 1 `[Schur product]`, lines 398–403; Lemma 2.2
  `\label{lem:2.2}`, lines 413–426): Definition 1 is modeled directly by `x * y` on `ι → F`,
  `C₁ * C₂` (`TauCeti.LinearCode.mul_eq_span_image2`), and `C ^ 2`
  (`TauCeti.LinearCode.sq_eq_mul_self`); Lemma 2.2 is formalized by
  `not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq` and
  `finrank_grsCode_sq_of_le_card_div_two`.
* Section 3 (`\label{sec:3}`, Equation `\eqref{eq:1}`, lines 444–464; notations, lines 470–479;
  Proposition 3.1 `\label{prop:3.1}`, lines 482–494):
  `isMDS_and_not_isEquivalentReedSolomon_polySubspaceEvalCode`, `finsetMonomialEvalCode`,
  `polyZeroFinset`, `zeroSubsetFamily`, `disjoint_powersetCard_zeroSubsetFamily_iff`,
  `isMDS_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily`,
  `counterexample_finsetMonomialEvalCode_zmod_seven`, `not_forall_prop_3_1_part2`,
  `not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily`,
  `not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_two_mul_max'_lt`.
* Shared infrastructure for Sections 4, 5, and 6: `puncturedInterval`, `finsetEsymm`,
  `mem_zeroSubsetFamily_puncturedInterval_iff`,
  `two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff`,
  `isEquivalentReedSolomon_finsetMonomialEvalCode_of_matrix_mul`.

## Formalization Notes

* **Proposition 3.1 Part 2 (`\label{prop:3.1}`, lines 485–494)**: Over `ZMod 7` with `k = 3`,
  `n = 6`, `I = {0, 1, 8}`, and `T = {0, 1, 2, 3, 4, 5}`, `a ^ 8 = a ^ 2` gives `S = ∅` and
  `C(T, I) = RS_3(T)`, refuting the claim that arbitrary non-AP `I` give non-RS codes
  (`counterexample_finsetMonomialEvalCode_zmod_seven`, `not_forall_prop_3_1_part2`). Adding
  `∀ i ∈ I, 2 * i < n` sharply restores `2 * k ≤ dim C^{\star 2}(T, I)` and non-RS inequivalence,
  while `two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff` gives the exact
  `n = 2 * k` boundary criterion for `I = {0, ..., k} \ {k - r}`.
-/

public section
noncomputable section

open Polynomial TauCeti CodingTheory
open scoped Matrix Pointwise

namespace Papers.arxiv_2411_14779

/-! ### Section 2 Preliminaries: Integer Sumsets and the MDS Schur-Square Criterion -/

section Preliminaries

/-- For `I : Finset ℤ` with `I.card = ℓ`, `2 * ℓ - 1 ≤ (I + I).card`. -/
theorem card_add_self_ge_two_mul_sub_one_int {I : Finset ℤ} {ℓ : ℕ} (hI : I.card = ℓ) :
    2 * ℓ - 1 ≤ (I + I).card := hI ▸ Finset.two_mul_card_sub_one_le_card_add_self I

/-- If `I : Finset ℤ` of cardinality `ℓ ≥ 1` has `(I + I).card = 2 * ℓ - 1`, then `I` is an AP. -/
theorem isArithProgression_of_card_add_self_eq_int {I : Finset ℤ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hI : I.card = ℓ) (hsum : (I + I).card = 2 * ℓ - 1) : I.IsArithProgression :=
  (Finset.card_add_self_eq_iff_isArithProgression (Finset.card_pos.mp (by omega))).mp (by rwa [hI])

/-- Every non-AP `I : Finset ℤ` with `I.card = ℓ` satisfies `2 * ℓ ≤ (I + I).card`. -/
theorem two_mul_le_card_add_self_of_not_isArithProgression_int {I : Finset ℤ} {ℓ : ℕ}
    (hI : I.card = ℓ) (hAP : ¬ I.IsArithProgression) : 2 * ℓ ≤ (I + I).card :=
  hI ▸ Finset.two_mul_card_le_card_add_self_of_not_isArithProgression hAP

/-- Every non-AP `I : Finset ℕ` with `I.card = ℓ` satisfies `2 * ℓ ≤ (I + I).card`. -/
theorem two_mul_le_card_add_self_of_not_isArithProgression_nat {I : Finset ℕ} {ℓ : ℕ}
    (hI : I.card = ℓ) (hAP : ¬ I.IsArithProgression) : 2 * ℓ ≤ (I + I).card :=
  hI ▸ Finset.two_mul_card_le_card_add_self_of_not_isArithProgression_nat hAP

/-- For `1 ≤ k ≤ |ι| / 2` and injective `α`, `finrank F ↥((grsCode α v k) ^ 2) = 2 * k - 1`. -/
theorem finrank_grsCode_sq_of_le_card_div_two {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι / 2) :
    Module.finrank F ↥((grsCode α v k) ^ 2) = 2 * k - 1 := by
  rw [finrank_grsCode_sq hα v hk1, min_eq_right (by omega)]

/-- Any MDS code `C ≤ ι → F` with `dim C ≤ |ι| / 2` and `2 * dim C ≤ dim (C ^ 2)` is not
monomially equivalent to a Reed–Solomon code. -/
theorem not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F] {C : LinearCode F ι}
    (hMDS : IsMDS C) (hdim : Module.finrank F C ≤ Fintype.card ι / 2)
    (hsq : 2 * Module.finrank F C ≤ Module.finrank F ↥(C ^ 2)) :
    ¬ IsEquivalentReedSolomon C := by
  intro hRS; obtain ⟨α, hα, hme⟩ := (isEquivalentReedSolomon_def C).mp hRS
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hMDS.ne_bot
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hle : 2 * Module.finrank F C - 1 ≤ Fintype.card ι := by omega
  have hsq_eq : Module.finrank F ↥(C ^ 2) = 2 * Module.finrank F C - 1 := by
    rw [hme.finrank_sq_eq, finrank_reedSolomonCode_sq hα hk1, min_eq_right hle]
  omega

end Preliminaries

/-! ### Section 3 General Framework: Subspace and Subset Monomial Evaluation Codes -/

section SubspaceFramework

section CommSemiring
variable {R : Type*} [CommSemiring R]

/-- Subset-indexed monomial evaluation code `C(T, I) ≤ T → R`, evaluating polynomials in
`monomialSpan R I` on a finite subset `T : Finset R` via `Subtype.val : T → R`. -/
def finsetMonomialEvalCode (T : Finset R) (I : Finset ℕ) : LinearCode R T :=
  monomialEvalCode (Subtype.val : T → R) I

theorem finsetMonomialEvalCode_def (T : Finset R) (I : Finset ℕ) :
    finsetMonomialEvalCode T I = monomialEvalCode (Subtype.val : T → R) I := (rfl)

@[simp, grind =]
theorem mem_finsetMonomialEvalCode {T : Finset R} {I : Finset ℕ} {x : T → R} :
    x ∈ finsetMonomialEvalCode T I ↔
      ∃ f : R[X], f.support ⊆ I ∧ ∀ a : T, f.eval (a : R) = x a := by
  rw [finsetMonomialEvalCode_def, mem_monomialEvalCode]

@[gcongr]
theorem finsetMonomialEvalCode_mono (T : Finset R) {I J : Finset ℕ} (hIJ : I ⊆ J) :
    finsetMonomialEvalCode T I ≤ finsetMonomialEvalCode T J := by
  rw [finsetMonomialEvalCode_def, finsetMonomialEvalCode_def, monomialEvalCode_def,
    monomialEvalCode_def]
  exact polySubspaceEvalCode_mono (fun _ hf ↦ mem_monomialSpan_iff.mpr
    ((mem_monomialSpan_iff.mp hf).trans hIJ)) _

@[simp]
theorem finsetMonomialEvalCode_mul (T : Finset R) (I J : Finset ℕ) :
    finsetMonomialEvalCode T I * finsetMonomialEvalCode T J = finsetMonomialEvalCode T (I + J) := by
  rw [finsetMonomialEvalCode_def, finsetMonomialEvalCode_def, finsetMonomialEvalCode_def,
    monomialEvalCode_mul]

@[simp]
theorem finsetMonomialEvalCode_sq (T : Finset R) (I : Finset ℕ) :
    (finsetMonomialEvalCode T I) ^ 2 = finsetMonomialEvalCode T (I + I) := by
  rw [finsetMonomialEvalCode_def, finsetMonomialEvalCode_def, monomialEvalCode_sq]

end CommSemiring

section Field
variable {F ι κ : Type*} [Field F]

/-- **General polynomial-subspace evaluation framework**: if `α : ι → F` is injective, `V ≤ F[X]`
has dimension `k` with `1 ≤ k ≤ Fintype.card ι / 2`, every nonzero `f ∈ V` satisfies
`natDegree (gcd f (∏ i, (X - C (α i)))) ≤ k - 1`, and
`2 * k ≤ finrank F ↥((polySubspaceEvalCode V α) ^ 2)`, then `polySubspaceEvalCode V α` has
dimension `k`, is MDS, and is not equivalent to a Reed–Solomon code. -/
theorem isMDS_and_not_isEquivalentReedSolomon_polySubspaceEvalCode [Fintype ι] [DecidableEq F]
    {V : Submodule F F[X]} {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk1 : 1 ≤ k) (hdim : Module.finrank F V = k) (hk : k ≤ Fintype.card ι / 2)
    (hgcd : ∀ f ∈ V, f ≠ 0 → Polynomial.natDegree
      (EuclideanDomain.gcd f (∏ i : ι, (Polynomial.X - Polynomial.C (α i)))) ≤ k - 1)
    (hsq : 2 * k ≤ Module.finrank F ↥((polySubspaceEvalCode V α) ^ 2)) :
    Module.finrank F (polySubspaceEvalCode V α) = k ∧
      IsMDS (polySubspaceEvalCode V α) ∧
      ¬ IsEquivalentReedSolomon (polySubspaceEvalCode V α) := by
  have hkn : k ≤ Fintype.card ι := hk.trans (Nat.div_le_self _ 2)
  have hroots : ∀ f ∈ V, f ≠ 0 → (Finset.univ.filter fun i ↦ f.eval (α i) = 0).card ≤ k - 1 :=
    fun f hfV hf0 ↦ (card_filter_eval_eq_zero_le_iff_natDegree_gcd_le hα f k).mpr (hgcd f hfV hf0)
  have hrank := finrank_polySubspaceEvalCode_of_card_filter_eval_le hdim hk1 hkn hroots
  have hMDS := isMDS_polySubspaceEvalCode_of_card_filter_eval_le hdim hk1 hkn hroots
  exact ⟨hrank, hMDS,
    not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq hMDS (hrank ▸ hk) (hrank ▸ hsq)⟩

@[simp]
theorem reindex_polySubspaceEvalCode (V : Submodule F F[X]) (α : ι → F) (e : κ ≃ ι) :
    reindex (polySubspaceEvalCode V α) e = polySubspaceEvalCode V (α ∘ e) := by
  ext y; rw [mem_reindex, mem_polySubspaceEvalCode]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨f, hf, hfy⟩ ↦ ?_⟩
  · obtain ⟨f, hf, hfx⟩ := mem_polySubspaceEvalCode.mp hx
    exact ⟨f, hf, fun j ↦ by simpa only [Function.comp_apply, hxy j] using hfx (e j)⟩
  · exact ⟨fun i ↦ f.eval (α i), mem_polySubspaceEvalCode.mpr ⟨f, hf, fun _ ↦ rfl⟩, hfy⟩

@[simp]
theorem reindex_monomialEvalCode (α : ι → F) (I : Finset ℕ) (e : κ ≃ ι) :
    reindex (monomialEvalCode α I) e = monomialEvalCode (α ∘ e) I := by
  rw [monomialEvalCode_def, monomialEvalCode_def, reindex_polySubspaceEvalCode]

@[simp]
theorem finsetMonomialEvalCode_range_eq_reedSolomonCode (T : Finset F) (k : ℕ) :
    finsetMonomialEvalCode T (Finset.range k) = reedSolomonCode (Subtype.val : T → F) k := by
  rw [finsetMonomialEvalCode_def, monomialEvalCode_range_eq_reedSolomonCode]

/-- When every exponent `i ∈ I` satisfies `i < T.card`, `finsetMonomialEvalCode T I` has exact
dimension `I.card`. -/
theorem finrank_finsetMonomialEvalCode_of_lt_card {T : Finset F} {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < T.card) :
    Module.finrank F (finsetMonomialEvalCode T I) = I.card := by
  rw [finsetMonomialEvalCode_def]
  exact finrank_monomialEvalCode_of_lt_card Subtype.val_injective fun i hi ↦
    Fintype.card_coe T ▸ hI i hi

/-- For an injective evaluation tuple `α : ι → F`, the tuple-indexed code `monomialEvalCode α I` is
permutation-equivalent to `finsetMonomialEvalCode (Finset.univ.image α) I`. -/
theorem isPermutationEquivalent_monomialEvalCode_finsetMonomialEvalCode [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (I : Finset ℕ) :
    IsPermutationEquivalent (monomialEvalCode α I)
      (finsetMonomialEvalCode (Finset.univ.image α) I) := by
  let e : ι ≃ ↥(Finset.univ.image α) := Equiv.ofBijective
    (fun i ↦ ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩)
    ⟨fun i j hij ↦ hα (Subtype.mk.inj hij), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
  have hre : reindex (finsetMonomialEvalCode (Finset.univ.image α) I) e = monomialEvalCode α I := by
    rw [finsetMonomialEvalCode_def, reindex_monomialEvalCode]; rfl
  exact hre ▸ isPermutationEquivalent_reindex _ e

@[simp]
theorem finrank_monomialEvalCode_eq_finsetMonomialEvalCode [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (I : Finset ℕ) :
    Module.finrank F (monomialEvalCode α I) =
      Module.finrank F (finsetMonomialEvalCode (Finset.univ.image α) I) :=
  (isPermutationEquivalent_monomialEvalCode_finsetMonomialEvalCode hα I).finrank_eq

@[simp]
theorem isMDS_monomialEvalCode_iff_finsetMonomialEvalCode [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (I : Finset ℕ) :
    IsMDS (monomialEvalCode α I) ↔ IsMDS (finsetMonomialEvalCode (Finset.univ.image α) I) :=
  (isPermutationEquivalent_monomialEvalCode_finsetMonomialEvalCode
    hα I).isMonomialEquivalent.isMDS_iff

@[simp]
theorem finrank_monomialEvalCode_sq_eq_finsetMonomialEvalCode_sq [Fintype ι] [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (I : Finset ℕ) :
    Module.finrank F ↥((monomialEvalCode α I) ^ 2) =
      Module.finrank F ↥((finsetMonomialEvalCode (Finset.univ.image α) I) ^ 2) :=
  (isPermutationEquivalent_monomialEvalCode_finsetMonomialEvalCode
    hα I).isMonomialEquivalent.finrank_sq_eq

@[simp]
theorem isEquivalentReedSolomon_monomialEvalCode_iff_finsetMonomialEvalCode
    [Fintype ι] [DecidableEq F] {α : ι → F} (hα : Function.Injective α) (I : Finset ℕ) :
    IsEquivalentReedSolomon (monomialEvalCode α I) ↔
      IsEquivalentReedSolomon (finsetMonomialEvalCode (Finset.univ.image α) I) :=
  (isPermutationEquivalent_monomialEvalCode_finsetMonomialEvalCode
    hα I).isMonomialEquivalent.isEquivalentReedSolomon_iff

/-- Any non-RS MDS subset evaluation code `finsetMonomialEvalCode T I` (`T.card = n`, dim `k`)
transfers along `Fin n ≃ T` to a non-RS MDS code in `LinearCode F (Fin n)` of dimension `k`. -/
theorem exists_finLinearCode_of_finsetMonomialEvalCode [DecidableEq F]
    {T : Finset F} {I : Finset ℕ} {n k : ℕ} (hT : T.card = n)
    (hdim : Module.finrank F (finsetMonomialEvalCode T I) = k)
    (hMDS : IsMDS (finsetMonomialEvalCode T I))
    (hnonRS : ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T I)) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ IsMDS C ∧ ¬ IsEquivalentReedSolomon C := by
  let e : Fin n ≃ T := (T.equivFinOfCardEq hT).symm
  have hpe := isPermutationEquivalent_reindex (finsetMonomialEvalCode T I) e
  refine ⟨reindex (finsetMonomialEvalCode T I) e, hpe.finrank_eq.trans hdim,
    hpe.isMonomialEquivalent.isMDS_iff.mpr hMDS, ?_⟩
  rwa [hpe.isMonomialEquivalent.isEquivalentReedSolomon_iff]

end Field
end SubspaceFramework

/-! ### Section 3 Zero Finsets, Obstruction Family `S`, and Proposition 3.1 -/

section ZeroSubsetFamily

private lemma finrank_and_isMDS_finsetMonomialEvalCode_of_card_filter_le
    {F : Type*} [Field F] [DecidableEq F] {I : Finset ℕ} {T : Finset F} {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hI : I.card = k) (hT : T.card = n)
    (hroots_T : ∀ f ∈ monomialSpan F I, f ≠ 0 → (T.filter fun a ↦ f.eval a = 0).card ≤ k - 1) :
    Module.finrank F (finsetMonomialEvalCode T I) = k ∧ IsMDS (finsetMonomialEvalCode T I) := by
  have hkT : k ≤ Fintype.card T := by rw [Fintype.card_coe, hT]; exact hkn
  have hVdim : Module.finrank F (monomialSpan F I) = k := (finrank_monomialSpan F I).trans hI
  have hroots : ∀ f ∈ monomialSpan F I, f ≠ 0 →
      (Finset.univ.filter fun a : T ↦ f.eval (a : F) = 0).card ≤ k - 1 := fun f hfI hf0 ↦ by
    have himg : (Finset.univ.filter fun a : T ↦ f.eval (a : F) = 0).image Subtype.val =
        T.filter fun a ↦ f.eval a = 0 := by
      ext b
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists,
        exists_and_left, exists_prop]
      exact ⟨fun ⟨_, hbf, hbT, hEq⟩ ↦ hEq ▸ ⟨hbT, hbf⟩, fun ⟨hbT, hbf⟩ ↦ ⟨b, hbf, hbT, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    exact hroots_T f hfI hf0
  rw [finsetMonomialEvalCode_def, monomialEvalCode_def]
  exact ⟨finrank_polySubspaceEvalCode_of_card_filter_eval_le hVdim hk1 hkT hroots,
    isMDS_polySubspaceEvalCode_of_card_filter_eval_le hVdim hk1 hkT hroots⟩

section FiniteField
variable {F : Type*} [Field F] [Fintype F]

/-- The finite set `Z(f) = {a ∈ F : f.eval a = 0}` of field roots of `f : F[X]`. -/
def polyZeroFinset (f : F[X]) : Finset F :=
  let _ := Classical.decEq F; Finset.univ.filter fun a : F ↦ f.eval a = 0

theorem polyZeroFinset_def (f : F[X]) :
    polyZeroFinset f = (let _ := Classical.decEq F; Finset.univ.filter fun a : F ↦ f.eval a = 0) :=
  (rfl)

@[simp, grind =]
theorem mem_polyZeroFinset {f : F[X]} {a : F} : a ∈ polyZeroFinset f ↔ f.eval a = 0 := by
  rw [polyZeroFinset_def]; dsimp only; simp

@[simp]
theorem subset_polyZeroFinset_iff {f : F[X]} {A : Finset F} :
    A ⊆ polyZeroFinset f ↔ ∀ a ∈ A, f.eval a = 0 := by
  simp only [Finset.subset_iff, mem_polyZeroFinset]

/-- Every nonzero `f : F[X]` over a finite field has `(polyZeroFinset f).card ≤ f.natDegree`. -/
theorem card_polyZeroFinset_le_natDegree {f : F[X]} (hf : f ≠ 0) :
    (polyZeroFinset f).card ≤ f.natDegree := by
  classical
  have hsub : polyZeroFinset f ⊆ f.roots.toFinset := fun a ha ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
    exact mem_polyZeroFinset.mp ha
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))

variable (F) in
/-- Obstruction family `S = {A ⊆ F : |A| = k ∧ ∃ f ∈ V_I \ {0}, A ⊆ Z(f)}` over finite `F`. -/
def zeroSubsetFamily (I : Finset ℕ) (k : ℕ) : Finset (Finset F) :=
  let _ := Classical.decPred fun A : Finset F ↦ ∃ f ∈ monomialSpan F I, f ≠ 0 ∧ A ⊆ polyZeroFinset f
  ((Finset.univ : Finset F).powersetCard k).filter fun A ↦
    ∃ f ∈ monomialSpan F I, f ≠ 0 ∧ A ⊆ polyZeroFinset f

variable (F) in
theorem zeroSubsetFamily_def (I : Finset ℕ) (k : ℕ) :
    zeroSubsetFamily F I k =
      let _ := Classical.decPred fun A : Finset F ↦
        ∃ f ∈ monomialSpan F I, f ≠ 0 ∧ A ⊆ polyZeroFinset f
      ((Finset.univ : Finset F).powersetCard k).filter fun A ↦
        ∃ f ∈ monomialSpan F I, f ≠ 0 ∧ A ⊆ polyZeroFinset f := (rfl)

@[simp, grind =]
theorem mem_zeroSubsetFamily {I : Finset ℕ} {k : ℕ} {A : Finset F} :
    A ∈ zeroSubsetFamily F I k ↔
      A.card = k ∧ ∃ f ∈ monomialSpan F I, f ≠ 0 ∧ A ⊆ polyZeroFinset f := by
  rw [zeroSubsetFamily_def]; dsimp only; simp only [Finset.mem_filter, Finset.mem_powersetCard_univ]

/-- For `1 ≤ k`, `Disjoint (T.powersetCard k) (zeroSubsetFamily F I k)` holds iff every nonzero
`f ∈ monomialSpan F I` has at most `k - 1` roots in `T`. -/
theorem disjoint_powersetCard_zeroSubsetFamily_iff [DecidableEq F] {T : Finset F} {I : Finset ℕ}
    {k : ℕ} (hk1 : 1 ≤ k) :
    Disjoint (T.powersetCard k) (zeroSubsetFamily F I k) ↔
      ∀ f ∈ monomialSpan F I, f ≠ 0 → (T.filter fun a ↦ f.eval a = 0).card ≤ k - 1 := by
  rw [Finset.disjoint_left]
  refine ⟨fun hdisj f hfI hf0 ↦ ?_, fun hroots A hAT hAS ↦ ?_⟩
  · by_contra hgt
    have hle : k ≤ (T.filter fun a ↦ f.eval a = 0).card := by omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle
    exact hdisj (Finset.mem_powersetCard.mpr ⟨hAsub.trans (Finset.filter_subset _ T), hAcard⟩)
      (mem_zeroSubsetFamily.mpr ⟨hAcard, f, hfI, hf0, subset_polyZeroFinset_iff.mpr fun a ha ↦
        (Finset.mem_filter.mp (hAsub ha)).2⟩)
  · obtain ⟨hATsub, _⟩ := Finset.mem_powersetCard.mp hAT
    obtain ⟨hAcard, f, hfI, hf0, hAf⟩ := mem_zeroSubsetFamily.mp hAS
    have hsub : A ⊆ T.filter fun a ↦ f.eval a = 0 := fun a ha ↦
      Finset.mem_filter.mpr ⟨hATsub ha, subset_polyZeroFinset_iff.mp hAf a ha⟩
    have hcard_le : k ≤ (T.filter fun a ↦ f.eval a = 0).card := hAcard ▸ Finset.card_le_card hsub
    have hcard_ub := hroots f hfI hf0; omega

/-- **Unconditional MDS theorem for `finsetMonomialEvalCode`**: if `3 ≤ k ≤ n / 2`, `I.card = k`,
`T.card = n`, and `Disjoint (T.powersetCard k) (zeroSubsetFamily F I k)`, then
`finsetMonomialEvalCode T I` has dimension `k` and is MDS. -/
theorem isMDS_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily [DecidableEq F]
    {I : Finset ℕ} {T : Finset F} {n k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hI : I.card = k) (hT : T.card = n)
    (hdisj : Disjoint (T.powersetCard k) (zeroSubsetFamily F I k)) :
    Module.finrank F (finsetMonomialEvalCode T I) = k ∧ IsMDS (finsetMonomialEvalCode T I) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 3) hk3
  exact finrank_and_isMDS_finsetMonomialEvalCode_of_card_filter_le hk1
    (hkn.trans (Nat.div_le_self n 2)) hI hT
    ((disjoint_powersetCard_zeroSubsetFamily_iff hk1).mp hdisj)

end FiniteField
end ZeroSubsetFamily

/-! ### Counterexample Over `ZMod 7` and Sharp Repaired Non-RS Theorem -/

section CounterexampleAndRepair

local instance instFactPrimeSevenFramework : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma zmod7_pow_eight_eq_sq : ∀ a : ZMod 7, a ^ 8 = a ^ 2 := by decide

private lemma poly_eq_sum_zero_one_eight {R : Type*} [Semiring R] {f : R[X]}
    (hf : f.support ⊆ ({0, 1, 8} : Finset ℕ)) :
    f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 8) * Polynomial.X ^ 8 := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
  rw [Finset.sum_subset hf (fun i _ hi ↦ by
    rw [Polynomial.notMem_support_iff.mp hi, Polynomial.C_0, zero_mul]),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), pow_zero, mul_one, pow_one,
    add_assoc]

private lemma zmod7_quad_surrogate {f : (ZMod 7)[X]}
    (hf : f.support ⊆ ({0, 1, 8} : Finset ℕ)) :
    ∃ g : (ZMod 7)[X], g ∈ Polynomial.degreeLT (ZMod 7) 3 ∧ (f ≠ 0 → g ≠ 0) ∧
      ∀ a : ZMod 7, f.eval a = g.eval a := by
  let g : (ZMod 7)[X] := Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X +
    Polynomial.C (f.coeff 8) * Polynomial.X ^ 2
  have hg_deg : g ∈ Polynomial.degreeLT (ZMod 7) 3 := by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;> rw [Polynomial.mem_degreeLT]
    · exact Polynomial.degree_C_le.trans_lt (by decide)
    · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by decide)
    · exact (Polynomial.degree_C_mul_X_pow_le 2 _).trans_lt (by decide)
  have hf_eq := poly_eq_sum_zero_one_eight hf
  refine ⟨g, hg_deg, fun hf0 hg0 ↦ hf0 ?_, fun a ↦ ?_⟩
  · have hc0 : f.coeff 0 = 0 := by simpa [g] using congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 0) hg0
    have hc1 : f.coeff 1 = 0 := by simpa [g] using congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 1) hg0
    have hc8 : f.coeff 8 = 0 := by simpa [g] using congrArg (fun p : (ZMod 7)[X] ↦ p.coeff 2) hg0
    rw [hf_eq, hc0, hc1, hc8]; simp
  · conv_lhs => rw [hf_eq]
    simp only [g, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, zmod7_pow_eight_eq_sq]

/-- Over `ZMod 7`, Fermat's identity `a ^ 8 = a ^ 2` collapses the monomial evaluation code
`finsetMonomialEvalCode T {0, 1, 8}` onto `reedSolomonCode Subtype.val 3` for every `T`. -/
theorem finsetMonomialEvalCode_counterexample_zmod_seven_eq_reedSolomonCode
    (T : Finset (ZMod 7)) :
    finsetMonomialEvalCode T ({0, 1, 8} : Finset ℕ) =
      reedSolomonCode (Subtype.val : T → ZMod 7) 3 := by
  ext x; rw [mem_finsetMonomialEvalCode, mem_reedSolomonCode]
  constructor
  · rintro ⟨f, hf, hfx⟩
    obtain ⟨g, hg, -, heval⟩ := zmod7_quad_surrogate hf
    exact ⟨g, hg, fun a ↦ (heval a).symm.trans (hfx a)⟩
  · rintro ⟨g, hg, hgx⟩
    have hsupp : g.support ⊆ Finset.range 3 := by
      rwa [← mem_monomialSpan_iff, monomialSpan_range_eq_degreeLT]
    have hg_eq : g = Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X +
        Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow g]
      rw [Finset.sum_subset hsupp (fun i _ hi ↦ by
        rw [Polynomial.notMem_support_iff.mp hi, Polynomial.C_0, zero_mul])]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        mul_one, pow_one]
    let f : (ZMod 7)[X] := Polynomial.C (g.coeff 0) + Polynomial.C (g.coeff 1) * Polynomial.X +
      Polynomial.C (g.coeff 2) * Polynomial.X ^ 8
    have hf_mem : f ∈ monomialSpan (ZMod 7) ({0, 1, 8} : Finset ℕ) := by
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;> rw [mem_monomialSpan_iff]
      · rw [← mul_one (Polynomial.C (g.coeff 0)), ← pow_zero Polynomial.X]
        exact (Polynomial.support_C_mul_X_pow_subset 0 (g.coeff 0)).trans
          (by decide : ({0} : Finset ℕ) ⊆ {0, 1, 8})
      · rw [← pow_one Polynomial.X]
        exact (Polynomial.support_C_mul_X_pow_subset 1 (g.coeff 1)).trans
          (by decide : ({1} : Finset ℕ) ⊆ {0, 1, 8})
      · exact (Polynomial.support_C_mul_X_pow_subset 8 (g.coeff 2)).trans
          (by decide : ({8} : Finset ℕ) ⊆ {0, 1, 8})
    refine ⟨f, mem_monomialSpan_iff.mp hf_mem, fun a ↦ ?_⟩
    have heval : f.eval (a : ZMod 7) = g.eval (a : ZMod 7) := by
      conv_rhs => rw [hg_eq]
      simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, zmod7_pow_eight_eq_sq]
    exact heval.trans (hgx a)

/-- Concrete `[6, 3]_7` counterexample over `ZMod 7`: `I = {0, 1, 8}` and `T = {0, 1, 2, 3, 4, 5}`
satisfy all remaining hypotheses, yet `finsetMonomialEvalCode T I` IS Reed–Solomon equivalent. -/
theorem counterexample_finsetMonomialEvalCode_zmod_seven :
    3 ≤ 3 ∧ 3 ≤ 6 / 2 ∧ ({0, 1, 8} : Finset ℕ).card = 3 ∧
      ¬ ({0, 1, 8} : Finset ℕ).IsArithProgression ∧
      ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)).card = 6 ∧
      Disjoint (({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)).powersetCard 3)
        (zeroSubsetFamily (ZMod 7) ({0, 1, 8} : Finset ℕ) 3) ∧
      IsMDS (finsetMonomialEvalCode ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7))
        ({0, 1, 8} : Finset ℕ)) ∧
      IsEquivalentReedSolomon (finsetMonomialEvalCode ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7))
        ({0, 1, 8} : Finset ℕ)) := by
  have hIcard : ({0, 1, 8} : Finset ℕ).card = 3 := by decide
  have hAP : ¬ ({0, 1, 8} : Finset ℕ).IsArithProgression := fun h ↦ by
    have hsum := h.card_add_self (by decide : ({0, 1, 8} : Finset ℕ).Nonempty)
    have h6 : (({0, 1, 8} : Finset ℕ) + {0, 1, 8}).card = 6 := by decide
    rw [h6, hIcard] at hsum; omega
  have hTcard : ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)).card = 6 := by decide
  have hdisj : Disjoint (({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)).powersetCard 3)
      (zeroSubsetFamily (ZMod 7) ({0, 1, 8} : Finset ℕ) 3) := by
    rw [Finset.disjoint_left]; intro A _ hAS
    obtain ⟨hAcard, f, hfI, hf0, hAf⟩ := mem_zeroSubsetFamily.mp hAS
    obtain ⟨g, hgLT, hg0_imp, heval⟩ := zmod7_quad_surrogate (mem_monomialSpan_iff.mp hfI)
    have hg0 : g ≠ 0 := hg0_imp hf0
    have hg_deg : g.natDegree < 3 :=
      (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hgLT)
    have hAg : A ⊆ polyZeroFinset g := subset_polyZeroFinset_iff.mpr fun a ha ↦
      (heval a).symm.trans (subset_polyZeroFinset_iff.mp hAf a ha)
    have hle := (Finset.card_le_card hAg).trans (card_polyZeroFinset_le_natDegree hg0); omega
  have hMDS := (isMDS_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily
    (by decide) (by decide) hIcard hTcard hdisj).2
  have hRS : IsEquivalentReedSolomon
      (finsetMonomialEvalCode ({0, 1, 2, 3, 4, 5} : Finset (ZMod 7)) ({0, 1, 8} : Finset ℕ)) := by
    rw [finsetMonomialEvalCode_counterexample_zmod_seven_eq_reedSolomonCode]
    exact isEquivalentReedSolomon_reedSolomonCode Subtype.val_injective 3
  exact ⟨by decide, by decide, hIcard, hAP, hTcard, hdisj, hMDS, hRS⟩

/-- Formal refutation of the unrestricted non-Reed–Solomon claim for `finsetMonomialEvalCode`
without an exponent bound on the non-arithmetic progression `I`. -/
theorem not_forall_prop_3_1_part2 :
    ¬ ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (I : Finset ℕ) (T : Finset F) (n k : ℕ),
        3 ≤ k → k ≤ n / 2 → I.card = k → ¬ I.IsArithProgression → T.card = n →
        Disjoint (T.powersetCard k) (zeroSubsetFamily F I k) →
        ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T I) := by
  intro hall
  obtain ⟨hk3, hkn, hI, hAP, hT, hdisj, -, hRS⟩ := counterexample_finsetMonomialEvalCode_zmod_seven
  exact hall (ZMod 7) {0, 1, 8} {0, 1, 2, 3, 4, 5} 6 3 hk3 hkn hI hAP hT hdisj hRS

/-- **Sharp Schur-square dimension lower bound**: if `I : Finset ℕ` has cardinality `k`, is not an
arithmetic progression, and satisfies `∀ i ∈ I, 2 * i < n` where `T.card = n`, then
`2 * k ≤ Module.finrank F ↥((finsetMonomialEvalCode T I) ^ 2)`. -/
theorem two_mul_le_finrank_finsetMonomialEvalCode_sq_of_not_isArithProgression
    {F : Type*} [Field F] {I : Finset ℕ} {T : Finset F} {n k : ℕ}
    (hI : I.card = k) (hAP : ¬ I.IsArithProgression) (hT : T.card = n) (hmax : ∀ i ∈ I, 2 * i < n) :
    2 * k ≤ Module.finrank F ↥((finsetMonomialEvalCode T I) ^ 2) := by
  rw [finsetMonomialEvalCode_sq, finrank_finsetMonomialEvalCode_of_lt_card]
  · exact two_mul_le_card_add_self_of_not_isArithProgression_nat hI hAP
  · intro s hs; obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hs
    have hi2 := hmax i hi; have hj2 := hmax j hj; omega

/-- **Sharp repaired non-Reed–Solomon theorem for `finsetMonomialEvalCode`**: under `3 ≤ k ≤ n / 2`,
`I.card = k`, `¬ I.IsArithProgression`, `T.card = n`, `∀ i ∈ I, 2 * i < n`, and
`Disjoint (T.powersetCard k) (zeroSubsetFamily F I k)`, `finsetMonomialEvalCode T I` is non-RS. -/
theorem not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily
    {F : Type*} [Field F] [Fintype F] {I : Finset ℕ} {T : Finset F} {n k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hI : I.card = k) (hAP : ¬ I.IsArithProgression)
    (hT : T.card = n) (hmax : ∀ i ∈ I, 2 * i < n)
    (hdisj : Disjoint (T.powersetCard k) (zeroSubsetFamily F I k)) :
    ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T I) := by
  classical
  obtain ⟨hdim, hMDS⟩ :=
    isMDS_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily hk3 hkn hI hT hdisj
  have hsq := two_mul_le_finrank_finsetMonomialEvalCode_sq_of_not_isArithProgression hI hAP hT hmax
  have hdim_le : Module.finrank F (finsetMonomialEvalCode T I) ≤ Fintype.card T / 2 := by
    rw [hdim, Fintype.card_coe, hT]; exact hkn
  exact not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq hMDS hdim_le (hdim.symm ▸ hsq)

/-- `Finset.max'` form of `two_mul_le_finrank_finsetMonomialEvalCode_sq_of_not_isArithProgression`
under `2 * I.max' hIne < n`. -/
theorem two_mul_le_finrank_finsetMonomialEvalCode_sq_of_two_mul_max'_lt
    {F : Type*} [Field F] {I : Finset ℕ} {T : Finset F} {n k : ℕ}
    (hIne : I.Nonempty) (hI : I.card = k) (hAP : ¬ I.IsArithProgression)
    (hT : T.card = n) (hmax : 2 * I.max' hIne < n) :
    2 * k ≤ Module.finrank F ↥((finsetMonomialEvalCode T I) ^ 2) :=
  two_mul_le_finrank_finsetMonomialEvalCode_sq_of_not_isArithProgression hI hAP hT fun i hi ↦
    (Nat.mul_le_mul_left 2 (Finset.le_max' I i hi)).trans_lt hmax

/-- `Finset.max'` form of
`not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily` under
`2 * I.max' hIne < n`. -/
theorem not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_two_mul_max'_lt
    {F : Type*} [Field F] [Fintype F] {I : Finset ℕ} {T : Finset F} {n k : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hIne : I.Nonempty) (hI : I.card = k)
    (hAP : ¬ I.IsArithProgression) (hT : T.card = n) (hmax : 2 * I.max' hIne < n)
    (hdisj : Disjoint (T.powersetCard k) (zeroSubsetFamily F I k)) :
    ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T I) :=
  not_isEquivalentReedSolomon_finsetMonomialEvalCode_of_disjoint_zeroSubsetFamily hk3 hkn hI hAP hT
    (fun i hi ↦ (Nat.mul_le_mul_left 2 (Finset.le_max' I i hi)).trans_lt hmax) hdisj

end CounterexampleAndRepair

/-! ### Punctured Intervals, Vieta `finsetEsymm`, and Schur-Square Boundary Characterization -/

section PuncturedIntervalAndVieta

/-- The singly punctured discrete interval `{0, 1, ..., k} \ {k - r}` of cardinality `k`. -/
def puncturedInterval (k r : ℕ) : Finset ℕ := (Finset.range (k + 1)).erase (k - r)

theorem puncturedInterval_def (k r : ℕ) :
    puncturedInterval k r = (Finset.range (k + 1)).erase (k - r) := (rfl)

@[simp, grind =]
theorem mem_puncturedInterval {k r i : ℕ} :
    i ∈ puncturedInterval k r ↔ i ≠ k - r ∧ i < k + 1 := by
  rw [puncturedInterval_def, Finset.mem_erase, Finset.mem_range]

@[simp]
theorem card_puncturedInterval (k r : ℕ) : (puncturedInterval k r).card = k := by
  rw [puncturedInterval_def]; exact Finset.card_range_succ_erase (Nat.sub_le k r)

/-- At `r = 1`, `puncturedInterval k 1` is `(Finset.range (k + 1)).erase (k - 1)`. -/
theorem puncturedInterval_one (k : ℕ) :
    puncturedInterval k 1 = (Finset.range (k + 1)).erase (k - 1) := (rfl)

/-- For `1 ≤ k`, `puncturedInterval k (k - 1)` is `(Finset.range (k + 1)).erase 1`. -/
theorem puncturedInterval_sub_one {k : ℕ} (hk : 1 ≤ k) :
    puncturedInterval k (k - 1) = (Finset.range (k + 1)).erase 1 := by
  rw [puncturedInterval_def, show k - (k - 1) = 1 by omega]

/-- For `1 ≤ k` and `1 ≤ r`, `puncturedInterval k r` is nonempty and has maximum element `k`. -/
theorem max'_puncturedInterval {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hne : (puncturedInterval k r).Nonempty :=
      ⟨k, mem_puncturedInterval.mpr ⟨by omega, Nat.lt_succ_self k⟩⟩) :
    (puncturedInterval k r).max' hne = k := by
  simp only [puncturedInterval_def] at hne ⊢; exact Finset.max'_range_succ_erase (by omega) hne

/-- For `3 ≤ k` and `1 ≤ r ≤ k - 1`, `puncturedInterval k r` is not an arithmetic progression. -/
theorem not_isArithProgression_puncturedInterval {k r : ℕ} (hk3 : 3 ≤ k) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) : ¬ (puncturedInterval k r).IsArithProgression := by
  rw [puncturedInterval_def]
  exact Finset.not_isArithProgression_range_succ_erase hk3 (by omega) (by omega)

/-- For `3 ≤ k` and `1 ≤ r ≤ k - 1`, the doubling sumset of `puncturedInterval k r` has cardinality
at least `2 * k`. -/
theorem two_mul_le_card_add_self_puncturedInterval {k r : ℕ} (hk3 : 3 ≤ k) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) : 2 * k ≤ (puncturedInterval k r + puncturedInterval k r).card := by
  rw [puncturedInterval_def]
  exact Finset.two_mul_le_card_add_self_range_succ_erase hk3 (by omega) (by omega)

section Esymm
variable {R : Type*} [CommSemiring R]

/-- The `r`-th elementary symmetric sum `∑_{B ∈ A.powersetCard r} ∏_{a ∈ B} a` of `A : Finset R`. -/
def finsetEsymm (A : Finset R) (r : ℕ) : R := ∑ B ∈ A.powersetCard r, ∏ a ∈ B, a

theorem finsetEsymm_def (A : Finset R) (r : ℕ) :
    finsetEsymm A r = ∑ B ∈ A.powersetCard r, ∏ a ∈ B, a := (rfl)

@[simp]
theorem finsetEsymm_zero (A : Finset R) : finsetEsymm A 0 = 1 := by
  rw [finsetEsymm_def, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]

@[simp]
theorem finsetEsymm_one (A : Finset R) : finsetEsymm A 1 = ∑ a ∈ A, a := by
  rw [finsetEsymm_def, Finset.powersetCard_one, Finset.sum_map]; simp

theorem finsetEsymm_of_card_lt {A : Finset R} {r : ℕ} (h : A.card < r) : finsetEsymm A r = 0 := by
  rw [finsetEsymm_def, Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

@[simp]
theorem finsetEsymm_card (A : Finset R) : finsetEsymm A A.card = ∏ a ∈ A, a := by
  rw [finsetEsymm_def, Finset.powersetCard_self, Finset.sum_singleton]

/-- `finsetEsymm A r` agrees with `Multiset.esymm` on the underlying multiset `A.val`. -/
theorem finsetEsymm_eq_esymm_val (A : Finset R) (r : ℕ) : finsetEsymm A r = A.val.esymm r := by
  have h := Finset.esymm_map_val (id : R → R) A r
  rw [Multiset.map_id] at h; simpa only [finsetEsymm_def, id_eq] using h.symm

end Esymm

/-- **Vieta's coefficient formula on finsets**: for `r ≤ A.card` in a commutative ring `R`, the
`(A.card - r)`-th coefficient of `∏ a ∈ A, (X - C a)` equals `(-1) ^ r * finsetEsymm A r`. -/
theorem coeff_prod_X_sub_C_eq_finsetEsymm {R : Type*} [CommRing R] (A : Finset R) {r : ℕ}
    (hr : r ≤ A.card) :
    (∏ a ∈ A, (Polynomial.X - Polynomial.C a)).coeff (A.card - r) = (-1) ^ r * finsetEsymm A r := by
  have hle : A.card - r ≤ Multiset.card A.val := Finset.card_val A ▸ Nat.sub_le _ _
  have hsub : Multiset.card A.val - (A.card - r) = r := Finset.card_val A ▸ Nat.sub_sub_self hr
  rw [Finset.prod_eq_multiset_prod, Multiset.prod_X_sub_C_coeff A.val hle, hsub,
    ← finsetEsymm_eq_esymm_val]

private lemma prod_X_sub_C_dvd_of_forall_eval_zero {F : Type*} [Field F] {A : Finset F}
    {f : F[X]} (hroots : ∀ a ∈ A, f.eval a = 0) :
    (∏ a ∈ A, (Polynomial.X - Polynomial.C a)) ∣ f := by
  classical
  exact Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
    fun a ha ↦ Polynomial.dvd_iff_isRoot.mpr (hroots a ha)

private lemma eq_C_leadingCoeff_mul_of_monic_dvd {F : Type*} [Field F] {P f : F[X]}
    (hPm : P.Monic) (hdvd : P ∣ f) (hf0 : f ≠ 0) (hdeg : f.natDegree ≤ P.natDegree) :
    f = Polynomial.C f.leadingCoeff * P := by
  rcases hdvd with ⟨q, rfl⟩
  have hqdeg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hPm.ne_zero (right_ne_zero_of_mul hf0); omega
  have hqC : q = Polynomial.C (P * q).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul, Polynomial.leadingCoeff, hqdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  conv_lhs => rw [hqC, mul_comm]

private lemma natDegree_le_of_mem_monomialSpan_range_succ_erase {R : Type*} [Semiring R]
    {N m : ℕ} {f : R[X]} (hf : f ∈ monomialSpan R ((Finset.range (N + 1)).erase m)) :
    f.natDegree ≤ N := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hmem := mem_monomialSpan_iff.mp hf (Polynomial.natDegree_mem_support_of_ne_zero hf0)
    have hlt := Finset.mem_range.mp (Finset.mem_of_mem_erase hmem); omega

section VietaField
variable {F : Type*} [Field F]

private lemma finsetEsymm_eq_zero_of_mem_monomialSpan_puncturedInterval
    {k r : ℕ} (hrk : r ≤ k) {A : Finset F} (hA : A.card = k) {f : F[X]}
    (hfI : f ∈ monomialSpan F (puncturedInterval k r)) (hf0 : f ≠ 0)
    (hroots : ∀ a ∈ A, f.eval a = 0) : finsetEsymm A r = 0 := by
  let P : F[X] := ∏ a ∈ A, (Polynomial.X - Polynomial.C a)
  have hPm : P.Monic := Polynomial.monic_prod_X_sub_C id A
  have hPdeg : P.natDegree = k := (Polynomial.natDegree_finsetProd_X_sub_C_eq_card A id).trans hA
  have hPcoeff : P.coeff (k - r) = (-1) ^ r * finsetEsymm A r :=
    hA ▸ coeff_prod_X_sub_C_eq_finsetEsymm A (hA ▸ hrk)
  have hfeq : f = Polynomial.C f.leadingCoeff * P :=
    eq_C_leadingCoeff_mul_of_monic_dvd hPm (prod_X_sub_C_dvd_of_forall_eval_zero hroots) hf0
      (hPdeg.symm ▸ natDegree_le_of_mem_monomialSpan_range_succ_erase
        (puncturedInterval_def k r ▸ hfI))
  have hfc0 : f.coeff (k - r) = 0 := Polynomial.notMem_support_iff.mp fun hmem ↦
    (mem_puncturedInterval.mp (mem_monomialSpan_iff.mp hfI hmem)).1 rfl
  have hmul0 : f.leadingCoeff * ((-1) ^ r * finsetEsymm A r) = 0 := by
    rw [← hPcoeff, ← Polynomial.coeff_C_mul, ← hfeq, hfc0]
  have hlead_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hsign_ne : (-1 : F) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr (one_ne_zero (α := F)))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hlead_ne)).resolve_left hsign_ne

/-- **Vieta root-set characterization for `puncturedInterval k r`**: for `r ≤ k` and a `k`-element
subset `A : Finset F`, `A ∈ zeroSubsetFamily F (puncturedInterval k r) k ↔ finsetEsymm A r = 0`. -/
theorem mem_zeroSubsetFamily_puncturedInterval_iff [Fintype F]
    {k r : ℕ} (hrk : r ≤ k) {A : Finset F} (hA : A.card = k) :
    A ∈ zeroSubsetFamily F (puncturedInterval k r) k ↔ finsetEsymm A r = 0 := by
  rw [mem_zeroSubsetFamily, and_iff_right hA]
  refine ⟨fun ⟨f, hfI, hf0, hAf⟩ ↦ finsetEsymm_eq_zero_of_mem_monomialSpan_puncturedInterval hrk hA
    hfI hf0 (subset_polyZeroFinset_iff.mp hAf), fun hesymm ↦ ?_⟩
  let P : F[X] := ∏ a ∈ A, (Polynomial.X - Polynomial.C a)
  have hPm : P.Monic := Polynomial.monic_prod_X_sub_C id A
  have hPdeg : P.natDegree = k := (Polynomial.natDegree_finsetProd_X_sub_C_eq_card A id).trans hA
  have hPcoeff : P.coeff (k - r) = (-1) ^ r * finsetEsymm A r :=
    hA ▸ coeff_prod_X_sub_C_eq_finsetEsymm A (hA ▸ hrk)
  refine ⟨P, mem_monomialSpan_iff.mpr fun i hi ↦ mem_puncturedInterval.mpr ⟨?_, ?_⟩,
    hPm.ne_zero, subset_polyZeroFinset_iff.mpr fun a ha ↦ ?_⟩
  · exact fun hikr ↦ Polynomial.mem_support_iff.mp hi (by rw [hikr, hPcoeff, hesymm, mul_zero])
  · have hle := Polynomial.le_natDegree_of_mem_supp i hi; omega
  · dsimp only [P]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero ha (by simp)

/-- For `r ≤ k`, `Disjoint (T.powersetCard k) (zeroSubsetFamily F (puncturedInterval k r) k)` holds
iff every `k`-element subset `A ⊆ T` satisfies `finsetEsymm A r ≠ 0`. -/
theorem disjoint_powersetCard_zeroSubsetFamily_puncturedInterval_iff [Fintype F]
    {k r : ℕ} (hrk : r ≤ k) (T : Finset F) :
    Disjoint (T.powersetCard k) (zeroSubsetFamily F (puncturedInterval k r) k) ↔
      ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0 := by
  rw [Finset.disjoint_left]
  exact forall₂_congr fun A hAT ↦ not_congr
    (mem_zeroSubsetFamily_puncturedInterval_iff hrk (Finset.mem_powersetCard.mp hAT).2)

private lemma card_le_finrank_finsetMonomialEvalCode_range_succ_erase_iff
    {T : Finset F} {N m : ℕ} (hT : T.card = N) (hm : m < N) :
    N ≤ Module.finrank F (finsetMonomialEvalCode T ((Finset.range (N + 1)).erase m)) ↔
      (∏ a ∈ T, (Polynomial.X - Polynomial.C a)).coeff m ≠ 0 := by
  let J := (Finset.range (N + 1)).erase m
  let _ : Module.Finite F (monomialSpan F J) := Module.Finite.of_basis (monomialSpanBasis F J)
  let L := polySubspaceEvalLinearMap (monomialSpan F J) (Subtype.val : T → F)
  have hVdim : Module.finrank F (monomialSpan F J) = N :=
    (finrank_monomialSpan F J).trans (Finset.card_range_succ_erase hm.le)
  have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [hVdim] at hrn
  have hcode : finsetMonomialEvalCode T J = LinearMap.range L := by
    rw [finsetMonomialEvalCode_def, monomialEvalCode_def, polySubspaceEvalCode_def]
  let P : F[X] := ∏ a ∈ T, (Polynomial.X - Polynomial.C a)
  have hPm : P.Monic := Polynomial.monic_prod_X_sub_C id T
  have hPdeg : P.natDegree = N := (Polynomial.natDegree_finsetProd_X_sub_C_eq_card T id).trans hT
  constructor
  · intro hge hP0
    have hPJ : P ∈ monomialSpan F J := mem_monomialSpan_iff.mpr fun i hi ↦ by
      rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨fun him ↦ Polynomial.mem_support_iff.mp hi (him ▸ hP0), ?_⟩
      have hle := Polynomial.le_natDegree_of_mem_supp i hi; omega
    have hker_mem : (⟨P, hPJ⟩ : monomialSpan F J) ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]; ext a; rw [polySubspaceEvalLinearMap_apply, Pi.zero_apply]
      dsimp only [P]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero a.2 (by simp)
    have hker_ne : (⟨P, hPJ⟩ : monomialSpan F J) ≠ 0 :=
      fun h0 ↦ hPm.ne_zero (congrArg Subtype.val h0)
    have hpos : 1 ≤ Module.finrank F (LinearMap.ker L) := by
      rw [← finrank_span_singleton (K := F) hker_ne]
      exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker_mem))
    rw [hcode] at hge; omega
  · intro hPne
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; rintro ⟨f, hfJ⟩ hLf; by_contra hfne
      have hf0 : f ≠ 0 := fun h ↦ hfne (Subtype.ext h)
      have hroots : ∀ a ∈ T, f.eval a = 0 := fun a ha ↦ by
        simpa only [L, polySubspaceEvalLinearMap_apply, Pi.zero_apply] using congrFun hLf ⟨a, ha⟩
      have hfeq : f = Polynomial.C f.leadingCoeff * P :=
        eq_C_leadingCoeff_mul_of_monic_dvd hPm (prod_X_sub_C_dvd_of_forall_eval_zero hroots) hf0
          (hPdeg.symm ▸ natDegree_le_of_mem_monomialSpan_range_succ_erase hfJ)
      have hfm0 : f.coeff m = 0 := Polynomial.notMem_support_iff.mp fun hmem ↦
        (Finset.mem_erase.mp (mem_monomialSpan_iff.mp hfJ hmem)).1 rfl
      have hmul0 : f.leadingCoeff * P.coeff m = 0 := by
        rw [← Polynomial.coeff_C_mul, ← hfeq, hfm0]
      exact hPne ((mul_eq_zero.mp hmul0).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    rw [hcode, LinearMap.finrank_range_of_inj hinj, hVdim]

/-- **Exact Schur-square dimension `2 * k` characterization for `puncturedInterval k r`**: for
`3 ≤ k`, `1 ≤ r ≤ k - 1`, and `2 * k ≤ T.card`, the Schur square of
`finsetMonomialEvalCode T (puncturedInterval k r)` has dimension `≥ 2 * k` iff `2 * k < T.card`,
`2 ≤ r ≤ k - 2`, `r = 1 ∧ ∑ a ∈ T, a ≠ 0`, or `r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0`. -/
theorem two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff
    {k r : ℕ} (hk3 : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) {T : Finset F} (hT : 2 * k ≤ T.card) :
    2 * k ≤ Module.finrank F ↥((finsetMonomialEvalCode T (puncturedInterval k r)) ^ 2) ↔
      2 * k < T.card ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
        (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0) := by
  by_cases hgt : 2 * k < T.card
  · refine iff_of_true ?_ (Or.inl hgt)
    refine two_mul_le_finrank_finsetMonomialEvalCode_sq_of_not_isArithProgression
      (card_puncturedInterval k r) (not_isArithProgression_puncturedInterval hk3 hr1 hrk) rfl ?_
    intro i hi; have hlt := (mem_puncturedInterval.mp hi).2; omega
  · have hTeq : T.card = 2 * k := by omega
    by_cases hint : 2 ≤ r ∧ r ≤ k - 2
    · refine iff_of_true ?_ (Or.inr (Or.inl hint))
      rw [finsetMonomialEvalCode_sq, puncturedInterval_def,
        Finset.add_self_range_succ_erase_of_interior (by omega) (by omega) (by omega)]
      have hsub := finsetMonomialEvalCode_mono T (Finset.range_mono (Nat.le_succ (2 * k)))
      have hdim2k : Module.finrank F (finsetMonomialEvalCode T (Finset.range (2 * k))) = 2 * k := by
        rw [finsetMonomialEvalCode_range_eq_reedSolomonCode,
          finrank_reedSolomonCode Subtype.val_injective (by rwa [Fintype.card_coe])]
      exact hdim2k.symm.le.trans (Submodule.finrank_mono hsub)
    · rcases (by omega : r = 1 ∨ r = k - 1) with rfl | rfl
      · have hrhs : (2 * k < T.card ∨ (2 ≤ 1 ∧ 1 ≤ k - 2) ∨ (1 = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
            (1 = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0)) ↔ ∑ a ∈ T, a ≠ 0 := by
          have hne : 1 ≠ k - 1 := by omega
          simp [hgt, hne]
        rw [hrhs, finsetMonomialEvalCode_sq, puncturedInterval_one,
          Finset.add_self_range_succ_erase_pred hk3,
          card_le_finrank_finsetMonomialEvalCode_range_succ_erase_iff hTeq (by omega)]
        have hc := coeff_prod_X_sub_C_eq_finsetEsymm T (r := 1) (by omega)
        rw [hTeq, pow_one, neg_one_mul, finsetEsymm_one] at hc; rw [hc, neg_ne_zero]
      · have hrhs : (2 * k < T.card ∨ (2 ≤ k - 1 ∧ k - 1 ≤ k - 2) ∨
            (k - 1 = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
            (k - 1 = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0)) ↔
            finsetEsymm T (2 * k - 1) ≠ 0 := by
          have hne1 : k - 1 ≠ 1 := by omega
          have hnotle : ¬ (k - 1 ≤ k - 2) := by omega
          simp [hgt, hne1, hnotle]
        rw [hrhs, finsetMonomialEvalCode_sq, puncturedInterval_sub_one (by omega),
          Finset.add_self_range_succ_erase_one hk3,
          card_le_finrank_finsetMonomialEvalCode_range_succ_erase_iff hTeq (by omega)]
        have hc := coeff_prod_X_sub_C_eq_finsetEsymm T (r := 2 * k - 1) (by omega)
        rw [hTeq, show 2 * k - (2 * k - 1) = 1 by omega] at hc; rw [hc]
        exact mul_ne_zero_iff_left (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero (α := F))))

/-- **MDS theorem for `puncturedInterval k r` via Vieta elementary symmetric sums**: if
`3 ≤ k ≤ n / 2`, `r ≤ k`, `T.card = n`, and `finsetEsymm A r ≠ 0` for all `A ∈ T.powersetCard k`,
then `finsetMonomialEvalCode T (puncturedInterval k r)` has dimension `k` and is MDS. -/
theorem isMDS_finsetMonomialEvalCode_puncturedInterval [DecidableEq F]
    {T : Finset F} {n k r : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hrk : r ≤ k)
    (hT : T.card = n) (hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  refine finrank_and_isMDS_finsetMonomialEvalCode_of_card_filter_le
    (Nat.le_trans (by decide : 1 ≤ 3) hk3) (hkn.trans (Nat.div_le_self n 2))
    (card_puncturedInterval k r) hT fun f hfI hf0 ↦ ?_
  by_contra hgt
  have hle : k ≤ (T.filter fun a ↦ f.eval a = 0).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hle
  exact hesymm A (Finset.mem_powersetCard.mpr ⟨hAsub.trans (Finset.filter_subset _ T), hAcard⟩)
    (finsetEsymm_eq_zero_of_mem_monomialSpan_puncturedInterval hrk hAcard hfI hf0 fun a ha ↦
      (Finset.mem_filter.mp (hAsub ha)).2)

/-- **Sharp non-Reed–Solomon MDS theorem for `puncturedInterval k r`**: under `3 ≤ k ≤ n / 2`,
`1 ≤ r ≤ k - 1`, `T.card = n`, `∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0`, and the exact
Schur-square boundary condition, `finsetMonomialEvalCode T (puncturedInterval k r)` is an `[n, k]`
non-Reed–Solomon MDS code. -/
theorem not_isEquivalentReedSolomon_finsetMonomialEvalCode_puncturedInterval [DecidableEq F]
    {T : Finset F} {n k r : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) (hT : T.card = n)
    (hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0)
    (hsq_cond : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
      (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0)) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  obtain ⟨hdim, hMDS⟩ :=
    isMDS_finsetMonomialEvalCode_puncturedInterval hk3 hkn (by omega) hT hesymm
  have hsq := (two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff hk3 hr1 hrk
    (by omega : 2 * k ≤ T.card)).mpr (hT.symm ▸ hsq_cond)
  have hdim_le : Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) ≤
      Fintype.card T / 2 := by rw [hdim, Fintype.card_coe, hT]; exact hkn
  exact ⟨hdim, hMDS,
    not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq hMDS hdim_le (hdim.symm ▸ hsq)⟩

end VietaField
end PuncturedIntervalAndVieta

/-! ### Reusable Matrix-Certificate Infrastructure for GRS / Reed–Solomon Equivalence -/

section GRSCertificate
variable {F : Type*} [Field F]

private lemma generatedBy_pow_matrix_eq_monomialEvalCode {ι : Type*} {k : ℕ}
    (α : ι → F) {e : Fin k → ℕ} (he : Function.Injective e) :
    (Matrix.of fun (r : Fin k) (j : ι) ↦ α j ^ e r).generatedBy =
      monomialEvalCode α (Finset.univ.image e) := by
  ext x; rw [Matrix.mem_generatedBy_iff, mem_monomialEvalCode]
  constructor
  · rintro ⟨c, rfl⟩
    let f : F[X] := ∑ r : Fin k, Polynomial.C (c r) * Polynomial.X ^ e r
    have hf_mem : f ∈ monomialSpan F (Finset.univ.image e) := Submodule.sum_mem _ fun r _ ↦ by
      rw [mem_monomialSpan_iff]
      exact (Polynomial.support_C_mul_X_pow_subset (e r) (c r)).trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem e (Finset.mem_univ r)))
    refine ⟨f, mem_monomialSpan_iff.mp hf_mem, fun j ↦ ?_⟩
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      Matrix.of_apply]
  · rintro ⟨f, hsupp, hfx⟩
    refine ⟨fun r ↦ f.coeff (e r), ?_⟩; ext j; rw [← hfx j]
    have hf_eq : f = ∑ r : Fin k, Polynomial.C (f.coeff (e r)) * Polynomial.X ^ e r := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
      rw [Finset.sum_subset hsupp (fun i _ hi ↦ by
        rw [Polynomial.notMem_support_iff.mp hi, Polynomial.C_0, zero_mul]),
        Finset.sum_image fun _ _ _ _ h ↦ he h]
    conv_rhs => rw [hf_eq]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      Matrix.of_apply]

/-- **Matrix row-equivalence certificate for `monomialEvalCode = grsCode`**: if `e : Fin k → ℕ` is
injective and `Minv * M = 1` with `M * grsVandermonde β v k = Matrix.of (fun r j ↦ α j ^ e r)`, then
`monomialEvalCode α (Finset.univ.image e) = grsCode β v k`. -/
theorem monomialEvalCode_eq_grsCode_of_matrix_mul {n k : ℕ}
    (α β : Fin n → F) (v : Fin n → Fˣ) {e : Fin k → ℕ} (he : Function.Injective e)
    {M Minv : Matrix (Fin k) (Fin k) F} (hMinv : Minv * M = 1)
    (hM : M * grsVandermonde β v k = Matrix.of fun r j ↦ α j ^ e r) :
    monomialEvalCode α (Finset.univ.image e) = grsCode β v k := by
  rw [← generatedBy_pow_matrix_eq_monomialEvalCode α he, ← generatedBy_grsVandermonde, ← hM]
  ext x; rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ᵥ* M, by rwa [Matrix.vecMul_vecMul]⟩, fun ⟨d, hd⟩ ↦ ⟨d ᵥ* Minv, ?_⟩⟩
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hMinv, Matrix.one_mul, hd]

/-- If `β : Fin n → F` and `e : Fin k → ℕ` are injective and `Minv * M = 1` with
`M * grsVandermonde β v k = Matrix.of (fun r j ↦ α j ^ e r)`, then
`monomialEvalCode α (Finset.univ.image e)` is equivalent to a Reed–Solomon code. -/
theorem isEquivalentReedSolomon_monomialEvalCode_of_matrix_mul {n k : ℕ}
    (α : Fin n → F) {β : Fin n → F} (hβ : Function.Injective β) (v : Fin n → Fˣ)
    {e : Fin k → ℕ} (he : Function.Injective e)
    {M Minv : Matrix (Fin k) (Fin k) F} (hMinv : Minv * M = 1)
    (hM : M * grsVandermonde β v k = Matrix.of fun r j ↦ α j ^ e r) :
    IsEquivalentReedSolomon (monomialEvalCode α (Finset.univ.image e)) := by
  rw [monomialEvalCode_eq_grsCode_of_matrix_mul α β v he hMinv hM]
  exact isEquivalentReedSolomon_grsCode hβ v k

/-- Subset-code GRS certificate: if `α, β : Fin n → F` and `e : Fin k → ℕ` are injective and
`Minv * M = 1` with `M * grsVandermonde β v k = Matrix.of (fun r j ↦ α j ^ e r)`, then
`finsetMonomialEvalCode (Finset.univ.image α) (Finset.univ.image e)` is Reed–Solomon equivalent. -/
theorem isEquivalentReedSolomon_finsetMonomialEvalCode_of_matrix_mul [DecidableEq F] {n k : ℕ}
    {α β : Fin n → F} (hα : Function.Injective α) (hβ : Function.Injective β)
    (v : Fin n → Fˣ) {e : Fin k → ℕ} (he : Function.Injective e)
    {M Minv : Matrix (Fin k) (Fin k) F} (hMinv : Minv * M = 1)
    (hM : M * grsVandermonde β v k = Matrix.of fun r j ↦ α j ^ e r) :
    IsEquivalentReedSolomon
      (finsetMonomialEvalCode (Finset.univ.image α) (Finset.univ.image e)) :=
  (isEquivalentReedSolomon_monomialEvalCode_iff_finsetMonomialEvalCode hα _).mp
    (isEquivalentReedSolomon_monomialEvalCode_of_matrix_mul α hβ v he hMinv hM)

end GRSCertificate

end Papers.arxiv_2411_14779
