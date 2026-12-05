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

public import PaperLib.InformationTheory.Coding.AssmusMattson
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import PaperLib.InformationTheory.Coding.SubfieldSubcode
public import PaperLib.InformationTheory.Coding.SupportDesign
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Lifted Linear Codes, Automorphism Support Designs, and Fundamental Theorems

This module formalizes Sections 1.1–1.3 and Section 2 of Cunsheng Ding, Zhonghua Sun, and Qianqian
Yan, *The Support Designs of Several Families of Lifted Linear Codes* (`arXiv:2407.15104v3`), under
standard Lean axioms:

1. **Lifted linear codes, subfield subcodes, and projective codes**: coordinatewise scalar
   embedding `embedWord` (`TauCeti.LinearCode.embedCodeword`), the lifted code `liftedCode K C`
   (`TauCeti.LinearCode.extendScalars`) over a field extension `K / F` and its generator-matrix
   characterization `generatedBy_map_algebraMap`, the subfield subcode retraction
   `subfieldSubcode_liftedCode` (via `subfieldSubcode` / `TauCeti.LinearCode.subfieldSubcode`),
   and `IsProjectiveCode` (`TauCeti.LinearCode.IsProjective`) with column injectivity
   `injective_col_of_isProjectiveCode`.
2. **Assmus–Mattson and automorphism support $t$-design criteria**: primal and dual Assmus–Mattson
   $t$-designs `supportBlocks_isTDesign_of_assmusMattson` and
   `supportBlocks_euclideanDual_isTDesign_of_assmusMattson` (with complement form and `[6, 1, 6]_2`
   counterexample at `t = 3, i = 2` for the unguarded dual claim), simple $t$-designs from
   $t$-homogeneous or $t$-transitive code automorphism groups, scalar lifting of monomial
   automorphisms via `liftMonomialEquiv`, and support $t$-designs of lifted linear codes.
3. **Fundamental theorems on lifted linear codes**: basis expansion `liftedCodeBasisEquiv` and
   support-union identity `hammingSupport_sum_basis_smul_embedWord`, preservation of dimension
   `finrank_liftedCode` and minimum Hamming distance `hammingMinDist_liftedCode`, classification and
   enumeration of minimum-weight codewords `mem_liftedCode_hammingNorm_eq_minDist_iff` and
   `weightDistribution_liftedCode_minDist`, coordinate-indexed and projective column-set matrix
   weight-distribution formulas `weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix`
   and `weightDistribution_liftedCode_eq_card_matrices`, Euclidean duality
   `euclideanDual_liftedCode`, and the Helleseth–Kløve–Mykkeltveit weight enumerator formula
   `weightPolynomial_liftedCode_eq_hkm` (`\label{thm-HKM76}`).

## Main declarations

* `Papers.«arxiv-2407.15104».embedWord`, `Papers.«arxiv-2407.15104».liftedCode`,
  `Papers.«arxiv-2407.15104».generatedBy_map_algebraMap`,
  `Papers.«arxiv-2407.15104».subfieldSubcode`,
  `Papers.«arxiv-2407.15104».subfieldSubcode_liftedCode`,
  `Papers.«arxiv-2407.15104».IsProjectiveCode`,
  `Papers.«arxiv-2407.15104».injective_col_of_isProjectiveCode`.
* `Papers.«arxiv-2407.15104».supportBlocks_isTDesign_of_assmusMattson`,
  `Papers.«arxiv-2407.15104».supportBlocks_euclideanDual_complBlocks_isTDesign_of_assmusMattson`,
  `Papers.«arxiv-2407.15104».supportBlocks_euclideanDual_isTDesign_of_assmusMattson`,
  `Papers.«arxiv-2407.15104».assmusMattson_dual_missing_le_counterexample`,
  `Papers.«arxiv-2407.15104».supportBlocks_isTDesign_of_automorphism_homogeneous`,
  `Papers.«arxiv-2407.15104».supportBlocks_isTDesign_of_automorphism_transitive`,
  `Papers.«arxiv-2407.15104».liftMonomialEquiv`,
  `Papers.«arxiv-2407.15104».coordPermMonomialAut_le_liftedCode`,
  `Papers.«arxiv-2407.15104».liftedCode_supportBlocks_isTDesign_of_isTHomogeneous`,
  `Papers.«arxiv-2407.15104».liftedCode_supportBlocks_isTDesign_of_isTTransitive`.
* `Papers.«arxiv-2407.15104».liftedCodeBasisEquiv`,
  `Papers.«arxiv-2407.15104».mem_liftedCode_iff_basis`,
  `Papers.«arxiv-2407.15104».finrank_liftedCode`,
  `Papers.«arxiv-2407.15104».hammingMinDist_liftedCode`,
  `Papers.«arxiv-2407.15104».mem_liftedCode_hammingNorm_eq_minDist_iff`,
  `Papers.«arxiv-2407.15104».supportBlocks_liftedCode_minDist`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedCode_minDist`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedCode_eq_card_matrices`,
  `Papers.«arxiv-2407.15104».euclideanDual_liftedCode`,
  `Papers.«arxiv-2407.15104».isProjectiveCode_liftedCode_iff`,
  `Papers.«arxiv-2407.15104».hkmSubspaceCount`,
  `Papers.«arxiv-2407.15104».weightDistribution_liftedCode_eq_hkm`,
  `Papers.«arxiv-2407.15104».weightPolynomial_liftedCode_eq_hkm`.

## Source correspondence

* `main.tex` (`arXiv:2407.15104v3`):
  * `\label{thm-designAMtheorem}` (`main.tex:287–302`):
    `supportBlocks_isTDesign_of_assmusMattson`,
    `supportBlocks_euclideanDual_complBlocks_isTDesign_of_assmusMattson`,
    `supportBlocks_euclideanDual_isTDesign_of_assmusMattson`,
    `assmusMattson_dual_missing_le_counterexample`.
  * `\label{thm-designCodeAutm}` (`main.tex:377–381`):
    `supportBlocks_isTDesign_of_automorphism_homogeneous`,
    `supportBlocks_isTDesign_of_automorphism_transitive`.
  * Section 1.2 (`main.tex:392–403`): `embedWord`, `liftedCode`, `generatedBy_map_algebraMap`,
    `isGeneratorMatrix_map_of_isGeneratorMatrix`, `linearIndependent_row_map_algebraMap`,
    `subfieldSubcode`, `subfieldSubcode_liftedCode`.
  * `\label{thm-main}` (`main.tex:421–430`): `liftMonomialEquiv`,
    `map_liftMonomialEquiv_liftedCode_eq_self`, `liftMonomialEquiv_mem_monomialAut`,
    `coordPermMonomialAut_le_liftedCode`, `liftedCode_supportBlocks_isTDesign_of_isTHomogeneous`,
    `liftedCode_supportBlocks_isTDesign_of_isTTransitive`.
  * `\label{thm-fundam2}` and `\label{eq:1}`–`\label{eq:5}` (`main.tex:474–539`):
    `IsProjectiveCode`, `injective_col_of_isProjectiveCode`, `liftedCodeBasisEquiv`,
    `mem_liftedCode_iff_basis`, `hammingSupport_sum_basis_smul_embedWord`, `finrank_liftedCode`,
    `hammingMinDist_liftedCode`, `mem_liftedCode_hammingNorm_eq_minDist_iff`,
    `supportBlocks_liftedCode_minDist`, `weightDistribution_liftedCode_minDist_mul`,
    `weightDistribution_liftedCode_minDist`, `codewordOfMatrix`, `matrixToLiftedCodeEquiv`,
    `weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix`,
    `weightDistribution_liftedCode_eq_card_matrices`.
  * `\label{thm-fundam3}` (`main.tex:546–558`): `euclideanDual_liftedCode`,
    `isProjectiveCode_liftedCode_iff`.
  * `\label{thm-HKM76}` and `\label{eqn-HKM76}` (`main.tex:563–570`): `hkmSubspaceCount`,
    `weightDistribution_liftedCode_eq_hkm`, `weightPolynomial_liftedCode_eq_hkm`,
    `hkm_fin_three_gf_four_check`.

## Formalization Notes

* `\label{thm-designAMtheorem}` (`main.tex:299–300`): the dual statement omits the condition
  `t ≤ i` (assuming `d^⊥ ≤ i ≤ min (v - t) w^⊥` alone), which fails on the `[6, 1, 6]_2`
  binary repetition code at `t = 3`, `i = 2` since `d^⊥ = 2 < 3 = t`
  (`assmusMattson_dual_missing_le_counterexample`). Repaired with `t ≤ i` in
  `supportBlocks_euclideanDual_isTDesign_of_assmusMattson` (and unconditionally for blockwise
  complements in `supportBlocks_euclideanDual_complBlocks_isTDesign_of_assmusMattson`).
-/

public section

namespace Papers.arxiv_2407_15104

open Finset Function Matrix Submodule
open scoped BigOperators

/-! ### 1. Coordinate embedding, lifted codes, subfield subcodes, and projective codes -/

section EmbedWord

variable (F K : Type*) {ι : Type*}

/-- Coordinatewise `F`-linear embedding `(ι → F) →ₗ[F] (ι → K)` induced by `algebraMap F K`,
re-exported from `TauCeti.LinearCode.embedCodeword`. -/
abbrev embedWord [Field F] [Field K] [Algebra F K] : (ι → F) →ₗ[F] (ι → K) :=
  TauCeti.LinearCode.embedCodeword F K ι

@[simp, grind =]
theorem embedWord_apply [Field F] [Field K] [Algebra F K] (c : ι → F) (j : ι) :
    embedWord F K c j = algebraMap F K (c j) :=
  TauCeti.LinearCode.embedCodeword_apply F K c j

/-- Over a field extension `K / F`, `embedWord F K` is injective. -/
theorem embedWord_injective [Field F] [Field K] [Algebra F K] :
    Function.Injective (embedWord F K (ι := ι)) :=
  TauCeti.LinearCode.injective_embedCodeword F K

@[simp]
theorem hammingSupport_embedWord [Field F] [Field K] [Algebra F K]
    [Fintype ι] (c : ι → F) :
    Function.hammingSupport (embedWord F K c) = Function.hammingSupport c := by
  ext j; simp [map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective]

@[simp]
theorem hammingNorm_embedWord [Field F] [DecidableEq F] [Field K]
    [DecidableEq K] [Algebra F K] [Fintype ι] (c : ι → F) :
    hammingNorm (embedWord F K c) = hammingNorm c := by
  rw [← Function.card_hammingSupport, hammingSupport_embedWord, Function.card_hammingSupport]

@[simp]
theorem hammingDist_embedWord [Field F] [DecidableEq F] [Field K]
    [DecidableEq K] [Algebra F K] [Fintype ι] (c₁ c₂ : ι → F) :
    hammingDist (embedWord F K c₁) (embedWord F K c₂) = hammingDist c₁ c₂ := by
  simp only [hammingDist]; congr 1; ext j; simp [(algebraMap F K).injective.eq_iff]

end EmbedWord

section LiftBasic

variable (K : Type*) {F ρ ι : Type*}

/-- The lifted linear code of `C` over a field extension `K / F`, re-exported from
`TauCeti.LinearCode.extendScalars`. -/
abbrev liftedCode [Field F] [Field K] [Algebra F K]
    (C : TauCeti.LinearCode F ι) : TauCeti.LinearCode K ι :=
  TauCeti.LinearCode.extendScalars K C

/-- Every codeword of `C` embeds into `liftedCode K C`. -/
theorem embedWord_mem_liftedCode [Field F] [Field K] [Algebra F K]
    {C : TauCeti.LinearCode F ι} {c : ι → F} (hc : c ∈ C) : embedWord F K c ∈ liftedCode K C :=
  TauCeti.LinearCode.embedCodeword_mem_extendScalars K hc

@[simp]
theorem liftedCode_bot [Field F] [Field K] [Algebra F K] :
    liftedCode K (⊥ : TauCeti.LinearCode F ι) = ⊥ := by
  dsimp only [liftedCode]; rw [TauCeti.LinearCode.extendScalars_def]; simp

/-- Monotonicity of `liftedCode K` with respect to code inclusion. -/
theorem liftedCode_mono [Field F] [Field K] [Algebra F K]
    {C₁ C₂ : TauCeti.LinearCode F ι} (h : C₁ ≤ C₂) : liftedCode K C₁ ≤ liftedCode K C₂ :=
  TauCeti.LinearCode.extendScalars_mono K h

/-- Lifting an `F`-span of words equals the `K`-span of their `embedWord F K` images. -/
theorem liftedCode_span [Field F] [Field K] [Algebra F K] (S : Set (ι → F)) :
    liftedCode K (Submodule.span F S) = Submodule.span K (Set.image (embedWord F K) S) := by
  dsimp only [liftedCode]; rw [TauCeti.LinearCode.extendScalars_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono subset_span))
  rintro _ ⟨c, hc, rfl⟩
  induction hc using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add _ _ _ _ ihx ihy => simpa [map_add] using add_mem ihx ihy
  | smul a _ _ ihx =>
    rw [map_smul, algebra_compatible_smul K a]
    exact Submodule.smul_mem _ (algebraMap F K a) ihx

@[simp]
theorem liftedCode_eq_bot_iff [Field F] [Field K] [Algebra F K]
    {C : TauCeti.LinearCode F ι} : liftedCode K C = ⊥ ↔ C = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun c hc ↦ ?_, fun h ↦ h ▸ liftedCode_bot K⟩
  have hmem : embedWord F K c ∈ (⊥ : TauCeti.LinearCode K ι) := h ▸ embedWord_mem_liftedCode K hc
  rw [Submodule.mem_bot] at hmem
  exact embedWord_injective F K (by simpa using hmem)

/-- Mapping a matrix `G` entrywise along `algebraMap F K` generates `liftedCode K G.generatedBy`. -/
theorem generatedBy_map_algebraMap [Field F] [Field K] [Algebra F K] [Fintype ρ]
    (G : Matrix ρ ι F) : (G.map (algebraMap F K)).generatedBy = liftedCode K G.generatedBy :=
  (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
    (TauCeti.LinearCode.isGeneratorMatrix_extendScalars K (Matrix.isGeneratorMatrix_generatedBy G))

/-- Mapping a generator matrix of `C` along `algebraMap F K` yields a generator matrix of
`liftedCode K C`. -/
theorem isGeneratorMatrix_map_of_isGeneratorMatrix [Field F] [Field K] [Algebra F K] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) :
    (liftedCode K C).IsGeneratorMatrix (G.map (algebraMap F K)) :=
  TauCeti.LinearCode.isGeneratorMatrix_extendScalars K hG

private lemma basis_coord_mul_algebraMap {κ : Type*} [CommSemiring F] [CommSemiring K]
    [Algebra F K] (b : Module.Basis κ F K) (i : κ) (α : K) (a : F) :
    b.coord i (α * algebraMap F K a) = b.coord i α * a := by
  have h : α * algebraMap F K a = a • α := by rw [Algebra.smul_def, mul_comm]
  rw [h, map_smul, smul_eq_mul, mul_comm]

/-- Over a field extension `K / F`, `G.map (algebraMap F K)` has `K`-linearly independent rows if
`G` has `F`-linearly independent rows. -/
theorem linearIndependent_row_map_algebraMap [Field F] [Field K] [Algebra F K] {G : Matrix ρ ι F}
    (hli : LinearIndependent F G.row) : LinearIndependent K (G.map (algebraMap F K)).row := by
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg r hr
  let b := Module.Basis.ofVectorSpace F K
  apply b.ext_elem; intro i; simp only [map_zero, Finsupp.zero_apply]
  refine hli s (fun r' ↦ b.coord i (g r')) (funext fun j ↦ ?_) r hr
  have hmap := congrArg (b.coord i) (congrFun hg j)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.row_apply,
    Matrix.map_apply, map_sum, map_zero, basis_coord_mul_algebraMap K] at hmap ⊢
  exact hmap

/-- `G.map (algebraMap F K)` has `K`-linearly independent rows if and only if `G` has
`F`-linearly independent rows. -/
theorem linearIndependent_row_map_algebraMap_iff [Field F] [Field K] [Algebra F K]
    {G : Matrix ρ ι F} :
    LinearIndependent K (G.map (algebraMap F K)).row ↔ LinearIndependent F G.row := by
  refine ⟨fun hli ↦ linearIndependent_iff'.mpr fun s g hg r hr ↦ ?_,
    linearIndependent_row_map_algebraMap K⟩
  have hgK : ∑ r' ∈ s, algebraMap F K (g r') • (G.map (algebraMap F K)).row r' = 0 := by
    ext j
    have hj := congrArg (algebraMap F K) (congrFun hg j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.row_apply,
      Matrix.map_apply, map_sum, map_mul, map_zero] at hj ⊢
    exact hj
  exact (algebraMap F K).injective
    (by simpa using linearIndependent_iff'.mp hli s (fun r' ↦ algebraMap F K (g r')) hgK r hr)

end LiftBasic

private lemma basis_repr_mem_of_mem_liftedCode {F K ι κ : Type*} [Field F] [Field K]
    [Algebra F K] (b : Module.Basis κ F K) {C : TauCeti.LinearCode F ι} {x : ι → K}
    (hx : x ∈ liftedCode K C) (i : κ) : (fun j ↦ b.repr (x j) i) ∈ C := by
  dsimp only [liftedCode] at hx
  rw [TauCeti.LinearCode.extendScalars_def, Finsupp.mem_span_image_iff_linearCombination] at hx
  obtain ⟨l, hlC, rfl⟩ := hx
  have h_eq : (fun j ↦ b.repr (Finsupp.linearCombination K (embedWord F K) l j) i) =
      ∑ c ∈ l.support, b.coord i (l c) • c := by
    ext j
    rw [← Module.Basis.coord_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedWord_apply, map_sum,
      basis_coord_mul_algebraMap K]
  rw [h_eq]
  exact C.sum_mem fun c hc ↦ C.smul_mem _ (hlC hc)

/-- The subfield subcode over `F` of a `K`-linear code `D`, re-exported from
`TauCeti.LinearCode.subfieldSubcode`. -/
abbrev subfieldSubcode (F : Type*) {K ι : Type*} [Field F] [Field K] [Algebra F K]
    (D : TauCeti.LinearCode K ι) : TauCeti.LinearCode F ι :=
  TauCeti.LinearCode.subfieldSubcode F D

theorem mem_subfieldSubcode (F : Type*) {K ι : Type*} [Field F] [Field K]
    [Algebra F K] {D : TauCeti.LinearCode K ι} {c : ι → F} :
    c ∈ subfieldSubcode F D ↔ embedWord F K c ∈ D :=
  TauCeti.LinearCode.mem_subfieldSubcode_iff F

/-- Over any field extension `K / F`, `C` is the subfield subcode over `F` of `liftedCode K C`. -/
@[simp]
theorem subfieldSubcode_liftedCode (K : Type*) {F ι : Type*} [Field F] [Field K] [Algebra F K]
    (C : TauCeti.LinearCode F ι) : subfieldSubcode F (liftedCode K C) = C := by
  refine le_antisymm (fun c hc ↦ ?_) fun c hc ↦
    (mem_subfieldSubcode F).mpr (embedWord_mem_liftedCode K hc)
  let b := Module.Basis.ofVectorSpace F K
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp (by simp : b.repr (1 : K) ≠ 0)
  have hmem := basis_repr_mem_of_mem_liftedCode b ((mem_subfieldSubcode F).mp hc) i₀
  have h_eq : c = (b.repr (1 : K) i₀)⁻¹ • (fun j ↦ b.repr (embedWord F K c j) i₀) := by
    ext j
    have hj : algebraMap F K (c j) = c j • (1 : K) := by simp [Algebra.smul_def]
    simp [hj, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hi₀]
  exact h_eq ▸ C.smul_mem _ hmem

private lemma toAddSubgroup_ne_bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (hS : S ≠ ⊥) : S.toAddSubgroup ≠ ⊥ := fun h ↦
  hS (eq_bot_iff.mpr fun _ hx ↦ AddSubgroup.mem_bot.mp (h ▸ hx))

/-- A linear code `C` is *projective*, re-exported from `TauCeti.LinearCode.IsProjective`. -/
abbrev IsProjectiveCode {F ι : Type*} [Semiring F] (C : TauCeti.LinearCode F ι) : Prop :=
  TauCeti.LinearCode.IsProjective C

section ProjectiveCode

variable {F ρ ι : Type*} [Field F]

theorem isProjectiveCode_iff [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι} :
    IsProjectiveCode C ↔ ∀ x ∈ Submodule.euclideanDual C, x ≠ 0 → 3 ≤ hammingNorm x :=
  TauCeti.LinearCode.isProjective_iff_euclideanDual

/-- When `Submodule.euclideanDual C ≠ ⊥`, `IsProjectiveCode C` is equivalent to
`3 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist`. -/
theorem isProjectiveCode_iff_three_le_hammingMinDist [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} (hdual : Submodule.euclideanDual C ≠ ⊥) :
    IsProjectiveCode C ↔ 3 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist :=
  TauCeti.LinearCode.isProjective_iff_three_le_hammingMinDist_euclideanDual hdual

/-- Every column of a generator matrix of a projective code is nonzero. -/
theorem col_ne_zero_of_isProjectiveCode [Fintype ρ] {C : TauCeti.LinearCode F ι}
    {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) (hproj : IsProjectiveCode C) (j : ι) :
    G.col j ≠ 0 := by
  intro hj
  obtain ⟨c, hc, hcj⟩ := TauCeti.LinearCode.isFullLength_iff.mp hproj.isFullLength j
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp
    ((TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG ▸ hc)
  have hcol : (a ᵥ* G) j = a ⬝ᵥ G.col j := rfl
  exact hcj (by simp [hcol, hj])

/-- No two distinct columns of a generator matrix of a projective code are scalar multiples. -/
theorem not_smul_col_eq_of_isProjectiveCode [Fintype ρ] {C : TauCeti.LinearCode F ι}
    {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) (hproj : IsProjectiveCode C) {i j : ι}
    (hij : i ≠ j) (a : F) : G.col i ≠ a • G.col j := by
  intro hcol
  refine (TauCeti.LinearCode.isProjective_iff.mp hproj).2 i j hij ⟨a, fun c hc ↦ ?_⟩
  obtain ⟨v, rfl⟩ := Matrix.mem_generatedBy_iff.mp
    ((TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG ▸ hc)
  have hi : (v ᵥ* G) i = v ⬝ᵥ G.col i := rfl
  have hj : (v ᵥ* G) j = v ⬝ᵥ G.col j := rfl
  simp [hi, hj, hcol, dotProduct_smul, smul_eq_mul]

/-- Columns of any generator matrix of a projective code are pairwise distinct. -/
theorem injective_col_of_isProjectiveCode [Fintype ρ] {C : TauCeti.LinearCode F ι}
    {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) (hproj : IsProjectiveCode C) :
    Function.Injective G.col := fun _ _ hij ↦
  by_contra fun hne ↦ not_smul_col_eq_of_isProjectiveCode hG hproj hne 1 (by simpa using hij)

end ProjectiveCode

/-! ### 2. Assmus–Mattson and automorphism support $t$-design theorems -/

/-- **Assmus–Mattson theorem (primal support blocks)**: if `1 ≤ t < d(C)` and at most
`d(C) - t` nonzero weights of `euclideanDual C` lie in `1, ..., |ι| - t`, then for every weight
`i` with `d(C) ≤ i ≤ C.assmusMattsonBound` and nonzero weight count,
`(C : Set (ι → F)).supportBlocks i` forms a simple $t$-design. -/
theorem supportBlocks_isTDesign_of_assmusMattson {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) {t i : ℕ} (ht : 1 ≤ t)
    (htd : t < (C : Set (ι → F)).hammingMinDist)
    (hs : #((Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
      (Submodule.euclideanDual C : Set (ι → F)).weightDistribution j ≠ 0) ≤
        (C : Set (ι → F)).hammingMinDist - t)
    (hmin : (C : Set (ι → F)).hammingMinDist ≤ i) (hi : i ≤ C.assmusMattsonBound)
    (hAi : (C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((C : Set (ι → F)).supportBlocks i).IsTDesign t (Fintype.card ι) i l :=
  C.assmus_mattson_primal ht htd hs hmin hi hAi

/-- **Assmus–Mattson theorem (dual complement blocks)**: under the same dual-weight bound at
`1 ≤ t < d(C)`, for every weight `i` with `d(C⊥) ≤ i ≤ min (|ι| - t) (C⊥.assmusMattsonBound)` and
nonzero dual weight count, the complemented dual support block family
`((Submodule.euclideanDual C : Set _).supportBlocks i).complBlocks` forms a simple $t$-design. -/
theorem supportBlocks_euclideanDual_complBlocks_isTDesign_of_assmusMattson {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) {t i : ℕ} (ht : 1 ≤ t)
    (htd : t < (C : Set (ι → F)).hammingMinDist)
    (hs : #((Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
      (Submodule.euclideanDual C : Set (ι → F)).weightDistribution j ≠ 0) ≤
        (C : Set (ι → F)).hammingMinDist - t)
    (hmin : (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist ≤ i)
    (hi : i ≤ min (Fintype.card ι - t) (Submodule.euclideanDual C).assmusMattsonBound)
    (hAi : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l' : ℕ, (((Submodule.euclideanDual C : Set (ι → F)).supportBlocks i).complBlocks).IsTDesign
      t (Fintype.card ι) (Fintype.card ι - i) l' :=
  C.assmus_mattson_dual_complBlocks ht htd hs hmin hi hAi

/-- **Assmus–Mattson theorem (dual support blocks, repaired with `t ≤ i`)**: adding the
missing lower bound `t ≤ i` to the dual Assmus–Mattson hypotheses ensures that
`((Submodule.euclideanDual C : Set (ι → F)).supportBlocks i)` itself forms a simple $t$-design. -/
theorem supportBlocks_euclideanDual_isTDesign_of_assmusMattson {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) {t i : ℕ} (ht : 1 ≤ t)
    (htd : t < (C : Set (ι → F)).hammingMinDist)
    (hs : #((Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
      (Submodule.euclideanDual C : Set (ι → F)).weightDistribution j ≠ 0) ≤
        (C : Set (ι → F)).hammingMinDist - t)
    (hti : t ≤ i) (hmin : (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist ≤ i)
    (hi : i ≤ min (Fintype.card ι - t) (Submodule.euclideanDual C).assmusMattsonBound)
    (hAi : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((Submodule.euclideanDual C : Set (ι → F)).supportBlocks i).IsTDesign
      t (Fintype.card ι) i l :=
  C.assmus_mattson_dual ht htd hs hti hmin hi hAi

/-- **Counterexample to unguarded dual Assmus–Mattson**: on the `[6, 1, 6]_2` binary repetition
code `C = span (ZMod 2) {1}` in `Fin 6 → ZMod 2` at `t = 3` and `i = 2`, the dual hypotheses
(without `t ≤ i`) all hold — `1 ≤ 3 < 6`, `s = 1 ≤ 3`, `d⊥ = 2 ≤ min (6 - 3) 6`, and
`A_2(C⊥) = 15 ≠ 0` — yet `(Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).supportBlocks 2` is
not a $3$-design for any `l : ℕ`. -/
theorem assmusMattson_dual_missing_le_counterexample :
    ∃ (C : TauCeti.LinearCode (ZMod 2) (Fin 6)),
      let t := 3
      let i := 2
      1 ≤ t ∧
      t < (C : Set (Fin 6 → ZMod 2)).hammingMinDist ∧
      #((Finset.Icc 1 (Fintype.card (Fin 6) - t)).filter fun j ↦
        (Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).weightDistribution j ≠ 0) ≤
          (C : Set (Fin 6 → ZMod 2)).hammingMinDist - t ∧
      (Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).hammingMinDist ≤ i ∧
      i ≤ min (Fintype.card (Fin 6) - t) (Submodule.euclideanDual C).assmusMattsonBound ∧
      (Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).weightDistribution i ≠ 0 ∧
      ¬ ∃ l : ℕ, ((Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).supportBlocks i).IsTDesign
        t (Fintype.card (Fin 6)) i l := by
  let C : TauCeti.LinearCode (ZMod 2) (Fin 6) := Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)}
  have hprimal := PaperLib.assmus_mattson_primal_repetition_fin_six_zmod_two
  have hdual := PaperLib.assmus_mattson_dual_sharpness_fin_six_zmod_two
  have hc1_mem : (1 : Fin 6 → ZMod 2) ∈ C := Submodule.subset_span (Set.mem_singleton _)
  have hc1_ne : (1 : Fin 6 → ZMod 2) ≠ 0 := by decide
  have hC_ne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ hc1_ne <| by
    have hm : (1 : Fin 6 → ZMod 2) ∈ C.toAddSubgroup := hc1_mem; rwa [hbot] at hm
  have hdC : (C : Set (Fin 6 → ZMod 2)).hammingMinDist = 6 := by
    refine le_antisymm ?_ ?_
    · exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hc1_mem hc1_ne).trans_eq (by decide)
    · rw [show (C : Set (Fin 6 → ZMod 2)) = (C.toAddSubgroup : Set _) from rfl,
        Set.le_hammingMinDist_iff_hammingNorm hC_ne]
      intro x hx hx0
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have ha : a = 0 ∨ a = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a
      rcases ha with rfl | rfl
      · exact absurd (zero_smul (ZMod 2) _) hx0
      · rw [one_smul]; decide
  have he2 : (fun j : Fin 6 ↦ if j = 0 ∨ j = 1 then (1 : ZMod 2) else 0) ∈
      Submodule.euclideanDual C := by
    rw [Submodule.mem_euclideanDual_span, Set.forall_mem_singleton, dotProduct]; decide
  have he2_ne : (fun j : Fin 6 ↦ if j = 0 ∨ j = 1 then (1 : ZMod 2) else 0) ≠ 0 := by decide
  have hdual_ne : (Submodule.euclideanDual C).toAddSubgroup ≠ ⊥ := fun hbot ↦ he2_ne <| by
    have hm : (fun j : Fin 6 ↦ if j = 0 ∨ j = 1 then (1 : ZMod 2) else 0) ∈
        (Submodule.euclideanDual C).toAddSubgroup := he2
    rwa [hbot] at hm
  have hd_dual : (Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).hammingMinDist = 2 := by
    refine le_antisymm ?_ ?_
    · exact (Set.hammingMinDist_le_hammingNorm (Submodule.euclideanDual C).zero_mem he2
        he2_ne).trans_eq (by decide)
    · rw [show (Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)) =
          ((Submodule.euclideanDual C).toAddSubgroup : Set _) from rfl,
        Set.le_hammingMinDist_iff_hammingNorm hdual_ne]
      intro y hy hy0
      have hdot : (1 : Fin 6 → ZMod 2) ⬝ᵥ y = 0 :=
        Submodule.mem_euclideanDual.mp hy 1 hc1_mem
      have hwt_pos : 0 < hammingNorm y := hammingNorm_pos_iff.mpr hy0
      have hne1 : hammingNorm y ≠ 1 := fun h1 ↦ by
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
        have hyk : ∀ j, j ≠ k → y j = 0 := fun j hjk ↦ by
          by_contra hyj
          have hmem : j ∈ Finset.univ.filter fun i ↦ y i ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyj⟩
          rw [hk, Finset.mem_singleton] at hmem
          exact hjk hmem
        have hsum : (1 : Fin 6 → ZMod 2) ⬝ᵥ y = y k := by
          rw [dotProduct, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hyk j hj])
            (fun hk' ↦ absurd (Finset.mem_univ k) hk')]
          simp
        rw [hsum] at hdot
        have hmemk : k ∈ Finset.univ.filter fun i ↦ y i ≠ 0 := by rw [hk]; simp
        exact (Finset.mem_filter.mp hmemk).2 hdot
      omega
  have hbound : 2 ≤ (Submodule.euclideanDual C).assmusMattsonBound := by
    have hmem : (2 : ℕ) ∈ {w : ℕ | w ≤ Fintype.card (Fin 6) ∧
        w - (w + Fintype.card (ZMod 2) - 2) / (Fintype.card (ZMod 2) - 1) <
          (Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).hammingMinDist} := by
      rw [Set.mem_ofPred_eq, Fintype.card_fin, ZMod.card, hd_dual]
      decide
    exact (Submodule.isGreatest_assmusMattsonBound (Submodule.euclideanDual C)
      (by rw [hd_dual]; decide)).2 hmem
  have hA2 : (Submodule.euclideanDual C : Set (Fin 6 → ZMod 2)).weightDistribution 2 ≠ 0 :=
    (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr
      ⟨_, he2, by decide⟩
  exact ⟨C, by decide, by rw [hdC]; decide, hprimal.1, by rw [hd_dual],
    le_min (by simp) hbound, hA2, hdual.2⟩

/-- If `C.coordPermSemilinearAut` is $t$-homogeneous, then for every weight `i ≥ t` with nonzero
weight distribution, `(C : Set (ι → F)).supportBlocks i` forms a simple $t$-design. -/
theorem supportBlocks_isTDesign_of_automorphism_homogeneous {F ι : Type*} [CommSemiring F]
    [Finite F] [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) {t i : ℕ}
    (hAut : C.coordPermSemilinearAut.IsTHomogeneous t) (hti : t ≤ i)
    (hAi : (C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((C : Set (ι → F)).supportBlocks i).IsTDesign t (Fintype.card ι) i l :=
  C.supportBlocks_isTDesign_of_isTHomogeneous le_rfl hAut hti hAi

/-- If `C.coordPermSemilinearAut` is $t$-multiply pretransitive, then for every weight `i ≥ t` with
nonzero weight distribution, `(C : Set (ι → F)).supportBlocks i` forms a simple $t$-design. -/
theorem supportBlocks_isTDesign_of_automorphism_transitive {F ι : Type*} [CommSemiring F]
    [Finite F] [DecidableEq F] [Fintype ι] (C : TauCeti.LinearCode F ι) {t i : ℕ}
    (hAut : MulAction.IsMultiplyPretransitive C.coordPermSemilinearAut ι t) (hti : t ≤ i)
    (hAi : (C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((C : Set (ι → F)).supportBlocks i).IsTDesign t (Fintype.card ι) i l :=
  C.supportBlocks_isTDesign_of_isMultiplyPretransitive le_rfl hAut hti hAi

section LiftAutomorphism

variable (K : Type*) {F ι κ : Type*} [Field F] [Field K] [Algebra F K]

/-- Scalar extension of an `F`-monomial equivalence `TauCeti.monomialEquiv u e` to `K`. -/
def liftMonomialEquiv (u : ι → Fˣ) (e : ι ≃ κ) : (ι → K) ≃ₗ[K] (κ → K) :=
  TauCeti.monomialEquiv (fun i ↦ Units.map (algebraMap F K).toMonoidHom (u i)) e

/-- Definitional expansion of `liftMonomialEquiv`. -/
theorem liftMonomialEquiv_def (u : ι → Fˣ) (e : ι ≃ κ) :
    liftMonomialEquiv K u e =
      TauCeti.monomialEquiv (fun i ↦ Units.map (algebraMap F K).toMonoidHom (u i)) e := by rfl

@[simp, grind =]
theorem liftMonomialEquiv_apply (u : ι → Fˣ) (e : ι ≃ κ) (x : ι → K) (j : κ) :
    liftMonomialEquiv K u e x j = algebraMap F K (u (e.symm j)) * x (e.symm j) := by
  rw [liftMonomialEquiv_def, TauCeti.monomialEquiv_apply]; rfl

@[simp]
theorem liftMonomialEquiv_embedWord (u : ι → Fˣ) (e : ι ≃ κ) (c : ι → F) :
    liftMonomialEquiv K u e (embedWord F K c) = embedWord F K (TauCeti.monomialEquiv u e c) := by
  ext j; simp [TauCeti.monomialEquiv_apply]

/-- `liftMonomialEquiv K u e` intertwines `liftedCode K` with `TauCeti.monomialEquiv u e`. -/
theorem map_liftMonomialEquiv_liftedCode (u : ι → Fˣ) (e : ι ≃ κ) (C : TauCeti.LinearCode F ι) :
    (liftedCode K C).map (liftMonomialEquiv K u e : (ι → K) →ₗ[K] (κ → K)) =
      liftedCode K (C.map (TauCeti.monomialEquiv u e : (ι → F) →ₗ[F] (κ → F))) := by
  dsimp only [liftedCode]
  rw [TauCeti.LinearCode.extendScalars_def, TauCeti.LinearCode.extendScalars_def,
    Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨TauCeti.monomialEquiv u e c, ⟨c, hc, rfl⟩, (liftMonomialEquiv_embedWord K u e c).symm⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨embedWord F K c, ⟨c, hc, rfl⟩, liftMonomialEquiv_embedWord K u e c⟩

/-- Monomial equivalence of linear codes over `F` lifts to monomial equivalence over `K`. -/
theorem isMonomialEquivalent_liftedCode {C : TauCeti.LinearCode F ι} {D : TauCeti.LinearCode F κ}
    (h : TauCeti.IsMonomialEquivalent C D) :
    TauCeti.IsMonomialEquivalent (liftedCode K C) (liftedCode K D) := by
  rw [TauCeti.isMonomialEquivalent_iff] at h ⊢
  obtain ⟨u, e, rfl⟩ := h
  exact ⟨fun i ↦ Units.map (algebraMap F K).toMonoidHom (u i), e,
    map_liftMonomialEquiv_liftedCode K u e C⟩

/-- Every monomial automorphism of `C` fixes `liftedCode K C` after scalar extension to `K`. -/
theorem map_liftMonomialEquiv_liftedCode_eq_self {C : TauCeti.LinearCode F ι} {u : ι → Fˣ}
    {e : Equiv.Perm ι} (hu : TauCeti.monomialEquiv u e ∈ TauCeti.monomialAut C) :
    (liftedCode K C).map (liftMonomialEquiv K u e : (ι → K) →ₗ[K] (ι → K)) = liftedCode K C := by
  rw [map_liftMonomialEquiv_liftedCode, (TauCeti.mem_monomialAut.mp hu).2]

/-- Every monomial automorphism of `C` lifts to `TauCeti.monomialAut (liftedCode K C)`. -/
theorem liftMonomialEquiv_mem_monomialAut {C : TauCeti.LinearCode F ι} {u : ι → Fˣ}
    {e : Equiv.Perm ι} (hu : TauCeti.monomialEquiv u e ∈ TauCeti.monomialAut C) :
    liftMonomialEquiv K u e ∈ TauCeti.monomialAut (liftedCode K C) :=
  TauCeti.mem_monomialAut.mpr ⟨liftMonomialEquiv_def K u e ▸
    TauCeti.monomialEquiv_mem_monomialGroup _ e, map_liftMonomialEquiv_liftedCode_eq_self K hu⟩

/-- Monomial coordinate permutations of `C` remain monomial coordinate permutations of
`liftedCode K C`. -/
theorem coordPermMonomialAut_le_liftedCode (C : TauCeti.LinearCode F ι) :
    C.coordPermMonomialAut ≤ (liftedCode K C).coordPermMonomialAut := fun e he ↦ by
  obtain ⟨u, hu⟩ := Submodule.mem_coordPermMonomialAut.mp he
  exact Submodule.mem_coordPermMonomialAut.mpr
    ⟨fun i ↦ Units.map (algebraMap F K).toMonoidHom (u i),
      liftMonomialEquiv_def K u e ▸ liftMonomialEquiv_mem_monomialAut K hu⟩

/-- If a subgroup `E ≤ C.coordPermMonomialAut` is $t$-homogeneous, then for every `i ≥ t` with
nonzero weight distribution in `liftedCode K C`, the weight-`i` support blocks of `liftedCode K C`
form a simple $t$-design. -/
theorem liftedCode_supportBlocks_isTDesign_of_isTHomogeneous [Finite K] [DecidableEq K]
    [Fintype ι] (C : TauCeti.LinearCode F ι) {E : Subgroup (Equiv.Perm ι)}
    (hEC : E ≤ C.coordPermMonomialAut) {t i : ℕ} (hE : E.IsTHomogeneous t) (hti : t ≤ i)
    (hAi : (liftedCode K C : Set (ι → K)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((liftedCode K C : Set (ι → K)).supportBlocks i).IsTDesign t (Fintype.card ι) i l :=
  (liftedCode K C).supportBlocks_isTDesign_of_isTHomogeneous
    (hEC.trans ((coordPermMonomialAut_le_liftedCode K C).trans
      (liftedCode K C).coordPermMonomialAut_le_coordPermSemilinearAut)) hE hti hAi

/-- If a subgroup `E ≤ C.coordPermMonomialAut` is $t$-multiply pretransitive, then for every
`i ≥ t` with nonzero weight distribution in `liftedCode K C`, the weight-`i` support blocks of
`liftedCode K C` form a simple $t$-design. -/
theorem liftedCode_supportBlocks_isTDesign_of_isTTransitive [Finite K] [DecidableEq K]
    [Fintype ι] (C : TauCeti.LinearCode F ι) {E : Subgroup (Equiv.Perm ι)}
    (hEC : E ≤ C.coordPermMonomialAut) {t i : ℕ}
    (hE : MulAction.IsMultiplyPretransitive E ι t) (hti : t ≤ i)
    (hAi : (liftedCode K C : Set (ι → K)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((liftedCode K C : Set (ι → K)).supportBlocks i).IsTDesign t (Fintype.card ι) i l :=
  liftedCode_supportBlocks_isTDesign_of_isTHomogeneous K C hEC
    (Subgroup.isTHomogeneous_of_isMultiplyPretransitive hE) hti hAi

end LiftAutomorphism

/-! ### 3. Fundamental theorems on lifted linear codes -/

section BasisExpansion

variable {F K ι κ ρ : Type*} [Field F] [Field K] [Algebra F K] [Fintype κ]

private lemma repr_sum_basis_smul_embedWord (b : Module.Basis κ F K) (c : κ → ι → F) (j : ι)
    (i : κ) : b.repr ((∑ r : κ, b r • embedWord F K (c r)) j) i = c i j := by
  classical
  have hj : (∑ r : κ, b r • embedWord F K (c r)) j = ∑ r : κ, c r j • b r := by
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
  rw [hj, map_sum]; simp [Module.Basis.repr_self, Finsupp.single_apply]

/-- Given a finite `F`-basis `b : Module.Basis κ F K`, `(κ → C)` is `F`-linearly equivalent to
`liftedCode K C` via `c ↦ ∑ i, b i • embedWord F K (c i)`. -/
noncomputable def liftedCodeBasisEquiv (b : Module.Basis κ F K) (C : TauCeti.LinearCode F ι) :
    (κ → C) ≃ₗ[F] liftedCode K C where
  toFun c := ⟨∑ i : κ, b i • embedWord F K (c i).1,
    (liftedCode K C).sum_mem fun i _ ↦
      (liftedCode K C).smul_mem (b i) (embedWord_mem_liftedCode K (c i).2)⟩
  map_add' _ _ := by ext j; simp [Finset.sum_add_distrib, smul_add]
  map_smul' a c := by
    ext j
    change (∑ i : κ, b i • embedWord F K (a • (c i).1)) j =
      (a • ∑ i : κ, b i • embedWord F K (c i).1) j
    simp [Finset.sum_apply, Finset.mul_sum, Algebra.smul_def, mul_left_comm]
  invFun x i := ⟨fun j ↦ b.repr (x.1 j) i, basis_repr_mem_of_mem_liftedCode b x.2 i⟩
  left_inv c := by ext i j; exact repr_sum_basis_smul_embedWord b (fun r ↦ (c r).1) j i
  right_inv x := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, embedWord_apply]
    have hcomm : ∀ i : κ, b i * algebraMap F K (b.repr (x.1 j) i) = b.repr (x.1 j) i • b i :=
      fun _ ↦ by rw [Algebra.smul_def, mul_comm]
    simp [hcomm]

/-- Definitional expansion of `liftedCodeBasisEquiv`. -/
theorem liftedCodeBasisEquiv_def (b : Module.Basis κ F K) (C : TauCeti.LinearCode F ι) :
    (liftedCodeBasisEquiv b C : (κ → C) → liftedCode K C) =
      fun c ↦ ⟨∑ i : κ, b i • embedWord F K (c i).1,
        (liftedCode K C).sum_mem fun i _ ↦
          (liftedCode K C).smul_mem (b i) (embedWord_mem_liftedCode K (c i).2)⟩ := by rfl

@[simp, grind =]
theorem coe_liftedCodeBasisEquiv_apply (b : Module.Basis κ F K) (C : TauCeti.LinearCode F ι)
    (c : κ → C) :
    ((liftedCodeBasisEquiv b C c : liftedCode K C) : ι → K) =
      ∑ i : κ, b i • embedWord F K (c i).1 := by rfl

@[simp, grind =]
theorem coe_liftedCodeBasisEquiv_symm_apply (b : Module.Basis κ F K) (C : TauCeti.LinearCode F ι)
    (x : liftedCode K C) (i : κ) (j : ι) :
    (((liftedCodeBasisEquiv b C).symm x i : C) : ι → F) j = b.repr (x.1 j) i := by rfl

/-- Given a finite `F`-basis `b : Module.Basis κ F K`, a word `x : ι → K` lies in `liftedCode K C`
if and only if `x = ∑ i, b i • embedWord F K (c i)` for some `c : κ → ι → F` with `∀ i, c i ∈ C`. -/
theorem mem_liftedCode_iff_basis (b : Module.Basis κ F K) {C : TauCeti.LinearCode F ι}
    {x : ι → K} :
    x ∈ liftedCode K C ↔
      ∃ c : κ → ι → F, (∀ i, c i ∈ C) ∧ x = ∑ i, b i • embedWord F K (c i) := by
  refine ⟨fun hx ↦ ⟨fun i ↦ ((liftedCodeBasisEquiv b C).symm ⟨x, hx⟩ i).1,
    fun _ ↦ Subtype.prop _, ?_⟩,
    fun ⟨c, hc, h⟩ ↦ h ▸ (liftedCodeBasisEquiv b C fun i ↦ ⟨c i, hc i⟩).2⟩
  have h := congrArg Subtype.val ((liftedCodeBasisEquiv b C).apply_symm_apply ⟨x, hx⟩)
  rw [coe_liftedCodeBasisEquiv_apply] at h; exact h.symm

/-- For a finite `F`-basis `b : Module.Basis κ F K`, the support of `∑ i, b i • embedWord F K (c i)`
equals the union of the supports of `c i`. -/
theorem hammingSupport_sum_basis_smul_embedWord [Fintype ι] [DecidableEq ι]
    (b : Module.Basis κ F K) (c : κ → ι → F) :
    Function.hammingSupport (∑ i, b i • embedWord F K (c i)) =
      Finset.univ.biUnion fun i ↦ Function.hammingSupport (c i) := by
  ext j
  simp only [Function.mem_hammingSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun hj ↦ ?_, fun ⟨i, hij⟩ hzero ↦ ?_⟩
  · by_contra! hall; exact hj (by simp [Finset.sum_apply, hall])
  · have hrepr := repr_sum_basis_smul_embedWord b c j i
    rw [hzero, map_zero, Finsupp.zero_apply] at hrepr; exact hij hrepr.symm

/-- Each component word `c i₀` has Hamming weight at most that of
`∑ i, b i • embedWord F K (c i)`. -/
theorem hammingNorm_le_hammingNorm_sum_basis_smul_embedWord [DecidableEq F] [DecidableEq K]
    [Fintype ι] (b : Module.Basis κ F K) (c : κ → ι → F) (i₀ : κ) :
    hammingNorm (c i₀) ≤ hammingNorm (∑ i, b i • embedWord F K (c i)) := by
  rw [← Function.card_hammingSupport, ← Function.card_hammingSupport]
  refine Finset.card_le_card fun j hj ↦ Function.mem_hammingSupport.mpr fun hzero ↦ ?_
  have hrepr := repr_sum_basis_smul_embedWord b c j i₀
  rw [hzero, map_zero, Finsupp.zero_apply] at hrepr
  exact Function.mem_hammingSupport.mp hj hrepr.symm

/-- Codeword in `ι → K` associated to `B : Matrix κ ρ F` with respect to an `F`-basis `b` of `K`
and a matrix `G : Matrix ρ ι F`. -/
noncomputable def codewordOfMatrix [Fintype ρ] (b : Module.Basis κ F K) (G : Matrix ρ ι F)
    (B : Matrix κ ρ F) : ι → K :=
  ∑ i : κ, b i • embedWord F K (B.row i ᵥ* G)

/-- Definitional expansion of `codewordOfMatrix`. -/
theorem codewordOfMatrix_def [Fintype ρ] (b : Module.Basis κ F K) (G : Matrix ρ ι F)
    (B : Matrix κ ρ F) :
    codewordOfMatrix b G B = ∑ i : κ, b i • embedWord F K (B.row i ᵥ* G) := by rfl

/-- Coordinate evaluation of `codewordOfMatrix b G B` in the basis `b`. -/
theorem codewordOfMatrix_apply [Fintype ρ] (b : Module.Basis κ F K) (G : Matrix ρ ι F)
    (B : Matrix κ ρ F) (j : ι) : codewordOfMatrix b G B j = ∑ i : κ, ((B *ᵥ G.col j) i) • b i := by
  simp [codewordOfMatrix_def, Matrix.vecMul, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm]

@[simp, grind =]
theorem codewordOfMatrix_apply_eq_zero_iff [Fintype ρ] (b : Module.Basis κ F K) (G : Matrix ρ ι F)
    (B : Matrix κ ρ F) (j : ι) : codewordOfMatrix b G B j = 0 ↔ B *ᵥ G.col j = 0 := by
  refine ⟨fun hj ↦ funext fun i ↦ ?_, fun hj ↦ by rw [codewordOfMatrix_apply, hj]; simp⟩
  have hrepr := repr_sum_basis_smul_embedWord b (fun r ↦ B.row r ᵥ* G) j i
  rw [← codewordOfMatrix_def, hj, map_zero, Finsupp.zero_apply] at hrepr
  simpa [Matrix.vecMul, Matrix.mulVec, dotProduct] using hrepr.symm

end BasisExpansion

private lemma eq_smul_of_hammingSupport_subset_of_hammingNorm_eq_minDist {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι} {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C)
    (hc₂ : c₂ ∈ C) (hc₁_ne : c₁ ≠ 0) (hwt₁ : hammingNorm c₁ = (C : Set (ι → F)).hammingMinDist)
    (hsub : Function.hammingSupport c₂ ⊆ Function.hammingSupport c₁) :
    ∃ a : F, c₂ = a • c₁ := by
  classical
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr
    (Function.hammingSupport_eq_empty_iff.not.mpr hc₁_ne)
  have hcj₀ : c₁ j₀ ≠ 0 := Function.mem_hammingSupport.mp hj₀
  let a : F := c₂ j₀ * (c₁ j₀)⁻¹
  refine ⟨a, by_contra fun hne ↦ ?_⟩
  have hd_le := Set.hammingMinDist_le_hammingNorm C.zero_mem
    (C.sub_mem hc₂ (C.smul_mem a hc₁)) (sub_ne_zero.mpr hne)
  have hsupp_sub : Function.hammingSupport (c₂ - a • c₁) ⊆
      (Function.hammingSupport c₁).erase j₀ := fun j hj ↦ by
    rw [Function.mem_hammingSupport] at hj
    refine Finset.mem_erase.mpr
      ⟨fun h ↦ hj (by subst h; simp [a, mul_assoc, inv_mul_cancel₀ hcj₀]),
        by_contra fun hj₁ ↦ ?_⟩
    have hj₂ : j ∉ Function.hammingSupport c₂ := fun hc ↦ hj₁ (hsub hc)
    rw [Function.mem_hammingSupport, not_not] at hj₁ hj₂
    exact hj (by simp [hj₁, hj₂])
  have hlt : hammingNorm (c₂ - a • c₁) < (C : Set (ι → F)).hammingMinDist := by
    rw [← hwt₁, ← Function.card_hammingSupport, ← Function.card_hammingSupport]
    exact (Finset.card_le_card hsupp_sub).trans_lt (Finset.card_erase_lt_of_mem hj₀)
  omega

private lemma exists_basis_coord_word_ne_zero {F K ι κ : Type*} [Field F] [Field K]
    [Algebra F K] (b : Module.Basis κ F K) {C : TauCeti.LinearCode F ι} {x : ι → K}
    (hx : x ∈ liftedCode K C) (hx_ne : x ≠ 0) :
    ∃ i₀ : κ, (fun j ↦ b.repr (x j) i₀) ∈ C ∧ (fun j ↦ b.repr (x j) i₀) ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx_ne
  have hrepr_ne : b.repr (x j₀) ≠ 0 := fun h0 ↦ hj₀ (b.repr.injective (by simpa using h0))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hrepr_ne
  exact ⟨i₀, basis_repr_mem_of_mem_liftedCode b hx i₀, fun h0 ↦ hi₀ (congrFun h0 j₀)⟩

section LiftParameters

variable (K : Type*) {F ι : Type*} [Field F] [Field K] [Algebra F K]

/-- Over any field extension `K / F`, `liftedCode K C` has the same dimension over `K` as `C` has
over `F`. -/
@[simp]
theorem finrank_liftedCode [Finite ι] (C : TauCeti.LinearCode F ι) :
    Module.finrank K (liftedCode K C) = Module.finrank F C :=
  TauCeti.LinearCode.finrank_extendScalars K C

/-- Over any field extension `K / F`, `liftedCode K C` has the same minimum Hamming distance as
`C`. -/
@[simp]
theorem hammingMinDist_liftedCode [DecidableEq F] [DecidableEq K] [Fintype ι]
    (C : TauCeti.LinearCode F ι) :
    (liftedCode K C : Set (ι → K)).hammingMinDist = (C : Set (ι → F)).hammingMinDist := by
  by_cases hC : C = ⊥
  · subst hC; simp [Set.hammingMinDist_eq_zero_of_subsingleton]
  · refine le_antisymm ?_ ?_
    · obtain ⟨c, hc, hc_ne, hwt⟩ :=
        Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hC)
      have hemb_ne : embedWord F K c ≠ 0 := fun h0 ↦
        hc_ne (embedWord_injective F K (by simpa using h0))
      simpa [hwt] using Set.hammingMinDist_le_hammingNorm (liftedCode K C).zero_mem
        (embedWord_mem_liftedCode K hc) hemb_ne
    · change (C : Set (ι → F)).hammingMinDist ≤
        ((liftedCode K C).toAddSubgroup : Set (ι → K)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm
        (toAddSubgroup_ne_bot ((liftedCode_eq_bot_iff K).not.mpr hC))]
      intro x hx hx_ne
      let b := Module.Basis.ofVectorSpace F K
      obtain ⟨i₀, hc₀, hc₀_ne⟩ := exists_basis_coord_word_ne_zero b hx hx_ne
      have hsub : Function.hammingSupport (fun j ↦ b.repr (x j) i₀) ⊆ Function.hammingSupport x :=
        fun j hj ↦ Function.mem_hammingSupport.mpr fun hxj ↦
          Function.mem_hammingSupport.mp hj (by simp [hxj])
      exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hc₀ hc₀_ne).trans
        (by simpa using Finset.card_le_card hsub)

/-- For `C ≠ ⊥`, the minimum-weight codewords of `liftedCode K C` are precisely the `Kˣ`-scalar
multiples of embedded minimum-weight codewords of `C`. -/
theorem mem_liftedCode_hammingNorm_eq_minDist_iff [DecidableEq F] [DecidableEq K] [Fintype ι]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) {x : ι → K} :
    x ∈ liftedCode K C ∧ hammingNorm x = (C : Set (ι → F)).hammingMinDist ↔
      ∃ c ∈ C, hammingNorm c = (C : Set (ι → F)).hammingMinDist ∧
        ∃ u : Kˣ, x = (u : K) • embedWord F K c := by
  classical
  set d := (C : Set (ι → F)).hammingMinDist
  obtain ⟨c_nz, hc_nz, hc_nz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hd_pos : 0 < d := Set.hammingMinDist_pos_iff.mpr ⟨0, C.zero_mem, c_nz, hc_nz, hc_nz0.symm⟩
  constructor
  · rintro ⟨hx, hwt⟩
    have hx_ne : x ≠ 0 := by rintro rfl; simp at hwt; omega
    let b := Module.Basis.ofVectorSpace F K
    let c : Module.Basis.ofVectorSpaceIndex F K → (ι → F) := fun i j ↦ b.repr (x j) i
    obtain ⟨i₁, hc₁_mem, hc₁_ne⟩ := exists_basis_coord_word_ne_zero b hx hx_ne
    have hc_mem : ∀ i, c i ∈ C := fun i ↦ basis_repr_mem_of_mem_liftedCode b hx i
    have hsub_all : ∀ i, Function.hammingSupport (c i) ⊆ Function.hammingSupport x := fun i j hj ↦
      Function.mem_hammingSupport.mpr fun hxj ↦ Function.mem_hammingSupport.mp hj (by simp [c, hxj])
    have hd_le_c₁ := Set.hammingMinDist_le_hammingNorm C.zero_mem hc₁_mem hc₁_ne
    have hsupp_eq := Finset.eq_of_subset_of_card_le (hsub_all i₁) (by simpa [hwt] using hd_le_c₁)
    have hwt_c₁ : hammingNorm (c i₁) = d := by
      rw [← Function.card_hammingSupport, hsupp_eq, Function.card_hammingSupport, hwt]
    choose a ha using fun i ↦ eq_smul_of_hammingSupport_subset_of_hammingNorm_eq_minDist
      hc₁_mem (hc_mem i) hc₁_ne hwt_c₁ (hsupp_eq ▸ hsub_all i)
    let S := Finset.univ.biUnion fun j ↦ (b.repr (x j)).support
    let u₀ : K := ∑ i ∈ S, a i • b i
    have hx_eq : x = u₀ • embedWord F K (c i₁) := by
      ext j
      have hsubS := Finset.subset_biUnion_of_mem
        (fun j' ↦ (b.repr (x j')).support) (Finset.mem_univ j)
      have htot := b.linearCombination_repr (x j)
      rw [Finsupp.linearCombination_apply] at htot
      have hxj : x j = ∑ i ∈ S, c i j • b i := htot.symm.trans
        (Finsupp.sum_of_support_subset _ hsubS _ (fun i _ ↦ zero_smul F (b i)))
      rw [hxj, Pi.smul_apply, embedWord_apply, smul_eq_mul]
      simp only [u₀, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hai := congrFun (ha i) j
      simp only [Pi.smul_apply, smul_eq_mul] at hai
      rw [hai, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    have hu₀_ne : u₀ ≠ 0 := fun hu₀ ↦ hx_ne (by rw [hu₀, zero_smul] at hx_eq; exact hx_eq)
    exact ⟨c i₁, hc₁_mem, hwt_c₁, ⟨Units.mk0 u₀ hu₀_ne, hx_eq⟩⟩
  · rintro ⟨c, hc, hwt, u, rfl⟩
    refine ⟨(liftedCode K C).smul_mem (u : K) (embedWord_mem_liftedCode K hc), ?_⟩
    rw [← Function.card_hammingSupport, Function.hammingSupport_smul_unit,
      Function.card_hammingSupport, hammingNorm_embedWord, hwt]

/-- Minimum-weight support blocks of `liftedCode K C` coincide with those of `C`. -/
@[simp]
theorem supportBlocks_liftedCode_minDist [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) :
    (liftedCode K C : Set (ι → K)).supportBlocks (C : Set (ι → F)).hammingMinDist =
      (C : Set (ι → F)).supportBlocks (C : Set (ι → F)).hammingMinDist := by
  classical
  by_cases hC : C = ⊥
  · subst hC; simp [Set.hammingMinDist_eq_zero_of_subsingleton]
  · ext S
    rw [Set.mem_supportBlocks_iff_hammingNorm, Set.mem_supportBlocks_iff_hammingNorm]
    refine ⟨fun ⟨x, hx, hwt, hS⟩ ↦ ?_, fun ⟨c, hc, hwt, hS⟩ ↦
      ⟨embedWord F K c, embedWord_mem_liftedCode K hc, by simpa using hwt, by simpa using hS⟩⟩
    obtain ⟨c, hc, hwt_c, u, rfl⟩ := (mem_liftedCode_hammingNorm_eq_minDist_iff K hC).mp ⟨hx, hwt⟩
    exact ⟨c, hc, hwt_c, by simpa using hS⟩

/-- Lifting a linear code over `F` to an extension field `K` commutes with Euclidean duality. -/
@[simp]
theorem euclideanDual_liftedCode [Fintype ι] (C : TauCeti.LinearCode F ι) :
    Submodule.euclideanDual (liftedCode K C) = liftedCode K (Submodule.euclideanDual C) :=
  (TauCeti.LinearCode.extendScalars_euclideanDual K C).symm

/-- A lifted code `liftedCode K C` is projective if and only if `C` is projective. -/
theorem isProjectiveCode_liftedCode_iff [Finite ι] (C : TauCeti.LinearCode F ι) :
    IsProjectiveCode (liftedCode K C) ↔ IsProjectiveCode C := by
  classical
  let _ := Fintype.ofFinite ι
  by_cases hdual : Submodule.euclideanDual C = ⊥
  · rw [isProjectiveCode_iff, isProjectiveCode_iff, euclideanDual_liftedCode, hdual]; simp
  · rw [isProjectiveCode_iff_three_le_hammingMinDist (by
        rw [euclideanDual_liftedCode, ne_eq, liftedCode_eq_bot_iff]; exact hdual),
      isProjectiveCode_iff_three_le_hammingMinDist hdual, euclideanDual_liftedCode,
      hammingMinDist_liftedCode]

end LiftParameters

/-- For finite fields `F` and `K` with `[Algebra F K]`, `Fintype.card F - 1` divides
`Fintype.card K - 1`. -/
theorem card_sub_one_dvd_card_sub_one (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] : (Fintype.card F - 1) ∣ (Fintype.card K - 1) := by
  classical
  let f : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have hcardF : Nat.card f.range = Fintype.card F - 1 := by
    change Nat.card (Set.range f) = Fintype.card F - 1
    rw [Nat.card_range_of_injective (Units.map_injective (algebraMap F K).injective),
      Nat.card_eq_fintype_card, Fintype.card_units]
  have hcardK : Nat.card Kˣ = Fintype.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hdvd := f.range.card_subgroup_dvd_card
  rwa [hcardF, hcardK] at hdvd

private lemma card_supportBlocks_minDist_mul_pred {L ι : Type*} [Field L] [Fintype L]
    [DecidableEq L] [Fintype ι] {D : TauCeti.LinearCode L ι} (hD : D ≠ ⊥) :
    #((D : Set (ι → L)).supportBlocks (D : Set (ι → L)).hammingMinDist) * (Fintype.card L - 1) =
      (D : Set (ι → L)).weightDistribution (D : Set (ι → L)).hammingMinDist := by
  obtain ⟨c, hc, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  have hd : 1 ≤ (D : Set (ι → L)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ⟨0, D.zero_mem, c, hc, hc_ne.symm⟩
  refine D.card_supportBlocks_mul_pred_card_eq_weightDistribution hd fun c₁ hc₁ c₂ hc₂ hs hcard ↦ ?_
  have hc₂_ne : c₂ ≠ 0 := by
    rintro rfl; rw [Function.hammingSupport_zero] at hs; rw [hs, Finset.card_empty] at hcard; omega
  exact eq_smul_of_hammingSupport_subset_of_hammingNorm_eq_minDist hc₂ hc₁ hc₂_ne
    (by rw [← Function.card_hammingSupport, ← hs, hcard]) hs.subset

/-- Multiplicative minimum-weight enumerator relation between `liftedCode K C` and `C ≠ ⊥`. -/
theorem weightDistribution_liftedCode_minDist_mul (K : Type*) {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Fintype ι]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    (liftedCode K C : Set (ι → K)).weightDistribution (C : Set (ι → F)).hammingMinDist *
        (Fintype.card F - 1) =
      (Fintype.card K - 1) *
        (C : Set (ι → F)).weightDistribution (C : Set (ι → F)).hammingMinDist := by
  have hAF := card_supportBlocks_minDist_mul_pred hC
  have hAK := card_supportBlocks_minDist_mul_pred ((liftedCode_eq_bot_iff K).not.mpr hC)
  rw [hammingMinDist_liftedCode, supportBlocks_liftedCode_minDist] at hAK
  rw [← hAK, ← hAF]; ring

/-- Exact minimum-weight count of `liftedCode K C` in terms of that of `C ≠ ⊥`. -/
theorem weightDistribution_liftedCode_minDist (K : Type*) {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Fintype ι]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    (liftedCode K C : Set (ι → K)).weightDistribution (C : Set (ι → F)).hammingMinDist =
      ((Fintype.card K - 1) / (Fintype.card F - 1)) *
        (C : Set (ι → F)).weightDistribution (C : Set (ι → F)).hammingMinDist := by
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < Fintype.card F - 1) ?_
  rw [weightDistribution_liftedCode_minDist_mul K hC, mul_right_comm,
    Nat.div_mul_cancel (card_sub_one_dvd_card_sub_one F K)]

private lemma card_filter_eq_zero_add_ne_zero {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (f : ι → α) :
    #(Finset.univ.filter fun j : ι ↦ f j = 0) +
      #(Finset.univ.filter fun j : ι ↦ f j ≠ 0) = Fintype.card ι := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h0 hne ↦ hne h0)]
  have hunion : (Finset.univ.filter fun j : ι ↦ f j = 0) ∪
      (Finset.univ.filter fun j : ι ↦ f j ≠ 0) = Finset.univ := by ext j; simp [em]
  rw [hunion, Finset.card_univ]

/-- The Hamming weight of `codewordOfMatrix b G B` equals `Fintype.card ι` minus the number of
column indices `j : ι` with `B *ᵥ G.col j = 0`. -/
theorem hammingNorm_codewordOfMatrix {F K ι κ ρ : Type*} [Field F] [DecidableEq F]
    [Field K] [DecidableEq K] [Algebra F K] [Fintype ι] [Fintype κ] [Fintype ρ]
    (b : Module.Basis κ F K) (G : Matrix ρ ι F) (B : Matrix κ ρ F) :
    hammingNorm (codewordOfMatrix b G B) =
      Fintype.card ι - #(Finset.univ.filter fun j : ι ↦ B *ᵥ G.col j = 0) := by
  have hne : hammingNorm (codewordOfMatrix b G B) =
      #(Finset.univ.filter fun j : ι ↦ B *ᵥ G.col j ≠ 0) := by
    rw [hammingNorm]; congr 1; ext j; simp
  have hcompl := card_filter_eq_zero_add_ne_zero (fun j : ι ↦ B *ᵥ G.col j)
  omega

section MatrixWeightFormula

variable {F K ι κ ρ : Type*} [Field F] [Field K] [Algebra F K] [Fintype κ] [Fintype ρ]

/-- `F`-linear equivalence `Matrix κ ρ F ≃ₗ[F] liftedCode K C` induced by an `F`-basis `b` of `K`
and a row-independent generator matrix `G` of `C`. -/
noncomputable def matrixToLiftedCodeEquiv (b : Module.Basis κ F K) {C : TauCeti.LinearCode F ι}
    {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    Matrix κ ρ F ≃ₗ[F] liftedCode K C :=
  ((Matrix.ofLinearEquiv F : (κ → ρ → F) ≃ₗ[F] Matrix κ ρ F).symm.trans
    (LinearEquiv.piCongrRight fun _ : κ ↦ hG.encodingEquiv hli)).trans (liftedCodeBasisEquiv b C)

/-- Definitional expansion of `matrixToLiftedCodeEquiv`. -/
theorem matrixToLiftedCodeEquiv_def (b : Module.Basis κ F K) {C : TauCeti.LinearCode F ι}
    {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    matrixToLiftedCodeEquiv b hG hli =
      ((Matrix.ofLinearEquiv F : (κ → ρ → F) ≃ₗ[F] Matrix κ ρ F).symm.trans
        (LinearEquiv.piCongrRight fun _ : κ ↦ hG.encodingEquiv hli)).trans
        (liftedCodeBasisEquiv b C) := by rfl

@[simp, grind =]
theorem coe_matrixToLiftedCodeEquiv_apply (b : Module.Basis κ F K) {C : TauCeti.LinearCode F ι}
    {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (B : Matrix κ ρ F) :
    ((matrixToLiftedCodeEquiv b hG hli B : liftedCode K C) : ι → K) = codewordOfMatrix b G B := by
  ext j; rw [matrixToLiftedCodeEquiv_def]
  simp only [LinearEquiv.trans_apply, coe_liftedCodeBasisEquiv_apply, Finset.sum_apply,
    Pi.smul_apply, embedWord_apply, smul_eq_mul, codewordOfMatrix_def, Matrix.row]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 2
  exact congrFun (hG.coe_encodingEquiv_apply hli (B x)) j

/-- For any row-independent generator matrix `G` of `C` and any `w : ℕ`, the weight distribution of
`liftedCode K C` at `w` counts matrices `B : Matrix κ ρ F` with `w` coordinates `j : ι` satisfying
`B *ᵥ G.col j ≠ 0`. -/
theorem weightDistribution_liftedCode_eq_card_matrices_ne_zero [Fintype F] [DecidableEq F]
    [DecidableEq K] [Fintype ι] [DecidableEq κ] [DecidableEq ρ] (b : Module.Basis κ F K)
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (w : ℕ) :
    (liftedCode K C : Set (ι → K)).weightDistribution w =
      #(Finset.univ.filter fun B : Matrix κ ρ F ↦
        #(Finset.univ.filter fun j : ι ↦ B *ᵥ G.col j ≠ 0) = w) := by
  rw [Set.weightDistribution_def]
  let e₁ : {x : ι → K // x ∈ (liftedCode K C : Set (ι → K)) ∧ hammingNorm x = w} ≃
      {x : liftedCode K C // hammingNorm (x : ι → K) = w} :=
    ⟨fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₂ : {B : Matrix κ ρ F // hammingNorm (codewordOfMatrix b G B) = w} ≃
      {x : liftedCode K C // hammingNorm (x : ι → K) = w} :=
    Equiv.subtypeEquiv (matrixToLiftedCodeEquiv b hG hli).toEquiv fun _ ↦ by simp
  rw [Nat.card_congr (e₁.trans e₂.symm), Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext B
  simp [hammingNorm]

/-- Coordinate-indexed matrix formula for `weightDistribution` of `liftedCode K C`: for any
row-independent generator matrix `G` of `C` and `w ≤ Fintype.card ι`, the number of weight-`w`
codewords equals the number of matrices `B : Matrix κ ρ F` annihilating `Fintype.card ι - w`
columns of `G` counted with coordinate multiplicity. -/
theorem weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix [Fintype F]
    [DecidableEq F] [DecidableEq K] [Fintype ι] [DecidableEq κ] [DecidableEq ρ]
    (b : Module.Basis κ F K) {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) {w : ℕ}
    (hw : w ≤ Fintype.card ι) :
    (liftedCode K C : Set (ι → K)).weightDistribution w =
      #(Finset.univ.filter fun B : Matrix κ ρ F ↦
        #(Finset.univ.filter fun j : ι ↦ B *ᵥ G.col j = 0) = Fintype.card ι - w) := by
  rw [weightDistribution_liftedCode_eq_card_matrices_ne_zero b hG hli w]
  congr 1; ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcompl := card_filter_eq_zero_add_ne_zero (fun j : ι ↦ B *ᵥ G.col j)
  omega

/-- Projective column-set matrix formula for `weightDistribution` of `liftedCode K C`: when `C` is
projective and `G` is a row-independent generator matrix of `C`, for every `w ≤ Fintype.card ι`,
the number of weight-`w` codewords equals the number of matrices `B : Matrix κ ρ F` whose right
kernel intersects the column set of `G` in `Fintype.card ι - w` vectors. -/
theorem weightDistribution_liftedCode_eq_card_matrices [Fintype F] [DecidableEq F] [DecidableEq K]
    [Fintype ι] [DecidableEq κ] [DecidableEq ρ] (b : Module.Basis κ F K)
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (hproj : IsProjectiveCode C) {w : ℕ}
    (hw : w ≤ Fintype.card ι) :
    (liftedCode K C : Set (ι → K)).weightDistribution w =
      #(Finset.univ.filter fun B : Matrix κ ρ F ↦
        #((Finset.univ.image G.col).filter fun g ↦ B *ᵥ g = 0) = Fintype.card ι - w) := by
  rw [weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix b hG hli hw]
  have hinj := injective_col_of_isProjectiveCode hG hproj
  congr 1; ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]

end MatrixWeightFormula

section HKMWeightFormula

/-- Number of `(Fintype.card ρ - j)`-dimensional subspaces of `ρ → F` containing exactly
`Fintype.card ι - i` columns (indexed with multiplicity) of `G : Matrix ρ ι F`. -/
noncomputable def hkmSubspaceCount {F ρ ι : Type*} [Field F]
    [Fintype ρ] [Fintype ι] (G : Matrix ρ ι F) (i j : ℕ) : ℕ :=
  Nat.card {W : Submodule F (ρ → F) //
    Module.finrank F W = Fintype.card ρ - j ∧
    Nat.card {r : ι // G.col r ∈ W} = Fintype.card ι - i}

/-- Definitional expansion of `hkmSubspaceCount`. -/
theorem hkmSubspaceCount_def {F ρ ι : Type*} [Field F]
    [Fintype ρ] [Fintype ι] (G : Matrix ρ ι F) (i j : ℕ) :
    hkmSubspaceCount G i j =
      Nat.card {W : Submodule F (ρ → F) //
        Module.finrank F W = Fintype.card ρ - j ∧
        Nat.card {r : ι // G.col r ∈ W} = Fintype.card ι - i} := by rfl

private lemma natCard_linearIndependent_fin {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] (j : ℕ) :
    Nat.card {s : Fin j → V // LinearIndependent F s} =
      ∏ t ∈ Finset.range j, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ t) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  induction j with
  | zero =>
    have : Unique {s : Fin 0 → V // LinearIndependent F s} :=
      ⟨⟨⟨fun i ↦ i.elim0, linearIndependent_empty_type⟩⟩,
        fun s ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    simp
  | succ n ih =>
    rw [Nat.card_congr (equiv_linearIndependent n), Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ s : {s : Fin n → V // LinearIndependent F s},
        Fintype.card ((Submodule.span F (Set.range (s : Fin n → V)))ᶜ : Set V) =
          Fintype.card F ^ Module.finrank F V - Fintype.card F ^ n := fun s ↦ by
      let S := Submodule.span F (Set.range (s : Fin n → V))
      have hV : Fintype.card V = Fintype.card F ^ Module.finrank F V := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
          Nat.card_eq_fintype_card]
      have hS : Fintype.card S = Fintype.card F ^ n := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
          Nat.card_eq_fintype_card, finrank_span_eq_card s.2, Fintype.card_fin]
      rw [show Fintype.card (Sᶜ : Set V) = Fintype.card {v : V // v ∉ S} from rfl,
        Fintype.card_subtype_compl, hV, hS]
    simp_rw [hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ih, Nat.card_eq_fintype_card, Finset.prod_range_succ]

private lemma natCard_injective_linearMap_fin {F : Type*} [Field F] [Fintype F] (j ℓ : ℕ) :
    Nat.card {f : (Fin j → F) →ₗ[F] (Fin ℓ → F) // Function.Injective f} =
      ∏ t ∈ Finset.range j, (Fintype.card F ^ ℓ - Fintype.card F ^ t) := by
  classical
  let b := Pi.basisFun F (Fin j)
  let e : {f : (Fin j → F) →ₗ[F] (Fin ℓ → F) // Function.Injective f} ≃
      {s : Fin j → (Fin ℓ → F) // LinearIndependent F s} :=
    { toFun := fun f ↦ ⟨fun t ↦ f.1 (b t),
      b.linearIndependent.map' f.1 (LinearMap.ker_eq_bot.mpr f.2)⟩
      invFun := fun s ↦ ⟨b.constr F s.1, LinearMap.ker_eq_bot.mp <|
        (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
          have hbx : x = ∑ t : Fin j, x t • b t := by
            ext i; simp [b, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
          have hcomb : ∑ t : Fin j, x t • s.1 t = 0 := by
            calc ∑ t : Fin j, x t • s.1 t
                = ∑ t : Fin j, x t • (b.constr F s.1) (b t) := by simp
              _ = (b.constr F s.1) (∑ t : Fin j, x t • b t) := by simp [map_sum, map_smul]
              _ = (b.constr F s.1) x := by rw [← hbx]
              _ = 0 := LinearMap.mem_ker.mp hx
          ext t; exact Fintype.linearIndependent_iff.mp s.2 x hcomb t⟩
      left_inv := fun f ↦ Subtype.ext <| b.ext fun t ↦ by simp
      right_inv := fun s ↦ Subtype.ext <| funext fun t ↦ by simp }
  rw [Nat.card_congr e, natCard_linearIndependent_fin, Module.finrank_fin_fun]

private lemma natCard_matrix_ker_eq {F ρ : Type*} [Field F] [Fintype F] [Fintype ρ]
    {ℓ j : ℕ} {W : Submodule F (ρ → F)} (hj : j ≤ Fintype.card ρ)
    (hW : Module.finrank F W = Fintype.card ρ - j) :
    Nat.card {B : Matrix (Fin ℓ) ρ F // LinearMap.ker B.mulVecLin = W} =
      ∏ t ∈ Finset.range j, (Fintype.card F ^ ℓ - Fintype.card F ^ t) := by
  classical
  have hdimQ : Module.finrank F ((ρ → F) ⧸ W) = Module.finrank F (Fin j → F) := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fintype_fun_eq_card] at hadd ⊢
    rw [Fintype.card_fin]
    omega
  let eQ : ((ρ → F) ⧸ W) ≃ₗ[F] (Fin j → F) := LinearEquiv.ofFinrankEq _ _ hdimQ
  let e : {B : Matrix (Fin ℓ) ρ F // LinearMap.ker B.mulVecLin = W} ≃
      {f : (Fin j → F) →ₗ[F] (Fin ℓ → F) // Function.Injective f} :=
    { toFun := fun B ↦
        ⟨(W.liftQ B.1.mulVecLin B.2.ge).comp eQ.symm.toLinearMap, by
          have hinjQ : Function.Injective (W.liftQ B.1.mulVecLin B.2.ge) :=
            LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot W B.1.mulVecLin B.2.ge B.2.le)
          exact hinjQ.comp eQ.symm.injective⟩
      invFun := fun f ↦
        ⟨LinearMap.toMatrix' (f.1.comp (eQ.toLinearMap.comp W.mkQ)), by
          have hlin : (LinearMap.toMatrix' (f.1.comp (eQ.toLinearMap.comp W.mkQ))).mulVecLin =
              f.1.comp (eQ.toLinearMap.comp W.mkQ) :=
            LinearMap.toMatrix'.symm_apply_apply _
          rw [hlin]
          ext x
          rw [LinearMap.mem_ker]
          change f.1 (eQ (W.mkQ x)) = 0 ↔ x ∈ W
          rw [← map_zero f.1, f.2.eq_iff, ← map_zero eQ, eQ.injective.eq_iff,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]⟩
      left_inv := fun B ↦ Subtype.ext <| LinearMap.toMatrix'.symm.injective <| by
        change (LinearMap.toMatrix' _).mulVecLin = B.1.mulVecLin
        rw [show (LinearMap.toMatrix' ((W.liftQ B.1.mulVecLin B.2.ge).comp
            eQ.symm.toLinearMap |>.comp (eQ.toLinearMap.comp W.mkQ))).mulVecLin =
            ((W.liftQ B.1.mulVecLin B.2.ge).comp eQ.symm.toLinearMap).comp
              (eQ.toLinearMap.comp W.mkQ) from LinearMap.toMatrix'.symm_apply_apply _]
        ext x i
        simp [Submodule.liftQ_apply]
      right_inv := fun f ↦ Subtype.ext <| LinearMap.ext fun y ↦ by
        obtain ⟨x, hx⟩ := W.mkQ_surjective (eQ.symm y)
        dsimp only
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← hx, Submodule.mkQ_apply,
          Submodule.liftQ_apply]
        have hlin : (LinearMap.toMatrix' (f.1.comp (eQ.toLinearMap.comp W.mkQ))).mulVecLin =
            f.1.comp (eQ.toLinearMap.comp W.mkQ) :=
          LinearMap.toMatrix'.symm_apply_apply _
        rw [hlin]
        simp [hx] }
  rw [Nat.card_congr e, natCard_injective_linearMap_fin]

/-- **Weight distribution formula of Helleseth–Kløve–Mykkeltveit (`\label{thm-HKM76}`)**
for a lifted linear code `liftedCode K C`: for every `1 ≤ i ≤ Fintype.card ι`,
`A_i(C(q | q^ℓ)) = ∑ j ∈ Icc 1 k, N_i^(j) * ∏ t ∈ range j, (q^ℓ - q^t)`. -/
theorem weightDistribution_liftedCode_eq_hkm (K : Type*) {F ρ ι : Type*} [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] [Fintype ρ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {ℓ i : ℕ} (hdimK : Module.finrank F K = ℓ) (hi1 : 1 ≤ i) (hin : i ≤ Fintype.card ι) :
    let q := Fintype.card F
    let k := Module.finrank F C
    (liftedCode K C : Set (ι → K)).weightDistribution i =
      ∑ j ∈ Finset.Icc 1 k,
        hkmSubspaceCount G i j * ∏ t ∈ Finset.range j, (q ^ ℓ - q ^ t) := by
  classical
  dsimp only
  have hk : Module.finrank F C = Fintype.card ρ :=
    (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  have : Module.Finite F K := Module.Finite.of_finite
  let b : Module.Basis (Fin ℓ) F K := (Module.finBasis F K).reindex (finCongr hdimK)
  rw [weightDistribution_liftedCode_eq_card_matrices_of_generatorMatrix b hG hli hin, hk]
  let S : Finset (Matrix (Fin ℓ) ρ F) := Finset.univ.filter fun B ↦
    #(Finset.univ.filter fun r : ι ↦ B *ᵥ G.col r = 0) = Fintype.card ι - i
  let T : Finset (Submodule F (ρ → F)) := Finset.univ.filter fun W ↦
    Module.finrank F W < Fintype.card ρ ∧
    #(Finset.univ.filter fun r : ι ↦ G.col r ∈ W) = Fintype.card ι - i
  have hmaps : ∀ B ∈ S, LinearMap.ker B.mulVecLin ∈ T := fun B hB ↦ by
    rw [Finset.mem_filter] at hB
    have hcnt : #(Finset.univ.filter fun r : ι ↦ G.col r ∈ LinearMap.ker B.mulVecLin) =
        Fintype.card ι - i := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hB.2
    have hne_top : LinearMap.ker B.mulVecLin ≠ ⊤ := fun htop ↦ by
      have hall : Finset.univ.filter (fun r : ι ↦ G.col r ∈ LinearMap.ker B.mulVecLin) =
          Finset.univ := by ext r; simp [htop]
      rw [hall, Finset.card_univ] at hcnt
      omega
    have hlt : Module.finrank F (LinearMap.ker B.mulVecLin) < Fintype.card ρ := by
      have hle := Submodule.finrank_le (LinearMap.ker B.mulVecLin)
      rw [Module.finrank_fintype_fun_eq_card] at hle
      refine lt_of_le_of_ne hle fun heq ↦ hne_top (Submodule.eq_top_of_finrank_eq ?_)
      simpa [Module.finrank_fintype_fun_eq_card] using heq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcnt⟩
  change #S = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  let slice : ℕ → Finset (Submodule F (ρ → F)) := fun j ↦ Finset.univ.filter fun W ↦
    Module.finrank F W = Fintype.card ρ - j ∧
    #(Finset.univ.filter fun r : ι ↦ G.col r ∈ W) = Fintype.card ι - i
  have hT_eq : T = (Finset.Icc 1 (Fintype.card ρ)).biUnion slice := by
    ext W
    simp only [T, slice, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hlt, hc⟩ ↦ ⟨Fintype.card ρ - Module.finrank F W, ⟨by omega, by omega⟩,
      by omega, hc⟩, ?_⟩
    rintro ⟨j, ⟨hj1, hjk⟩, hdim, hc⟩
    exact ⟨by omega, hc⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (Fintype.card ρ) : Set ℕ) slice := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine Finset.disjoint_left.mpr fun W hW₁ hW₂ ↦ hne ?_
    rw [Finset.mem_filter] at hW₁ hW₂
    rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    omega
  rw [hT_eq, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ Fintype.card ρ := (Finset.mem_Icc.mp hj).2
  have hfib : ∀ W ∈ slice j,
      #(S.filter fun B ↦ LinearMap.ker B.mulVecLin = W) =
        ∏ t ∈ Finset.range j, (Fintype.card F ^ ℓ - Fintype.card F ^ t) := fun W hW ↦ by
    rw [Finset.mem_filter] at hW
    have hS_sub : S.filter (fun B ↦ LinearMap.ker B.mulVecLin = W) =
        Finset.univ.filter (fun B : Matrix (Fin ℓ) ρ F ↦ LinearMap.ker B.mulVecLin = W) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, and_iff_right_iff_imp]
      intro hker
      simpa [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply] using hW.2.2
    rw [hS_sub, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_matrix_ker_eq hjk hW.2.1]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [hkmSubspaceCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext W
  simp [slice, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Weight enumerator formula of Helleseth–Kløve–Mykkeltveit (`\label{thm-HKM76}`,
`eqn-HKM76`)**: expresses `(liftedCode K C : Set (ι → K)).weightPolynomial` in terms of
`hkmSubspaceCount G i j` and `(q^ℓ - 1)(q^ℓ - q)⋯(q^ℓ - q^(j - 1))`. -/
theorem weightPolynomial_liftedCode_eq_hkm (K : Type*) {F ρ ι : Type*} [Field F] [Fintype F]
    [Field K] [Finite K] [DecidableEq K] [Algebra F K] [Fintype ρ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {ℓ : ℕ} (hdimK : Module.finrank F K = ℓ) :
    let q := Fintype.card F
    let n := Fintype.card ι
    let k := Module.finrank F C
    (liftedCode K C : Set (ι → K)).weightPolynomial =
      1 + ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
        Polynomial.C ((hkmSubspaceCount G i j *
          ∏ t ∈ Finset.range j, (q ^ ℓ - q ^ t) : ℕ) : ℤ) * Polynomial.X ^ i := by
  dsimp only
  rw [Set.weightPolynomial_def]
  have hsplit : Finset.range (Fintype.card ι + 1) = insert 0 (Finset.Icc 1 (Fintype.card ι)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Set.weightDistribution_zero (liftedCode K C).zero_mem,
    Nat.cast_one, Polynomial.monomial_zero_left]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  rw [weightDistribution_liftedCode_eq_hkm K hG hli hdimK hi'.1 hi'.2, Nat.cast_sum,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.sum_mul]

end HKMWeightFormula

/-! ### 4. Concrete non-vacuity benchmark over $\mathrm{GF}(2)$ and $\mathrm{GF}(2^2)$ -/

/-- Joint non-vacuity benchmark on the projective `[3, 2, 2]_2` Simplex code lifted to
`GaloisField 2 2`, verifying projectivity, dimension `2`, minimum distance `2`, minimum-weight
count `9`, emergence of weight-`3` codewords (`6 ≠ 0` while the base code has `0`), and simple
$2$-designs at weights `2` and `3`. -/
theorem liftedSimplex_fin_three_gf_four_benchmark :
    ∃ (inst : DecidableEq (GaloisField 2 2)),
      let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
      let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := G.generatedBy
      let L : TauCeti.LinearCode (GaloisField 2 2) (Fin 3) := liftedCode (GaloisField 2 2) C
      IsProjectiveCode C ∧
        IsProjectiveCode L ∧
        Module.finrank (GaloisField 2 2) L = 2 ∧
        @Set.hammingMinDist (Fin 3) _ _ (fun _ ↦ inst) (L : Set (Fin 3 → GaloisField 2 2)) = 2 ∧
        (C : Set (Fin 3 → ZMod 2)).weightDistribution 3 = 0 ∧
        @Set.weightDistribution (Fin 3) _ _ _ (fun _ ↦ inst)
          (L : Set (Fin 3 → GaloisField 2 2)) 2 = 9 ∧
        @Set.weightDistribution (Fin 3) _ _ _ (fun _ ↦ inst)
          (L : Set (Fin 3 → GaloisField 2 2)) 3 = 6 ∧
        (∃ l₂ : ℕ, ((L : Set (Fin 3 → GaloisField 2 2)).supportBlocks 2).IsTDesign 2 3 2 l₂) ∧
        (∃ l₃ : ℕ, ((L : Set (Fin 3 → GaloisField 2 2)).supportBlocks 3).IsTDesign 2 3 3 l₃) := by
  let instK : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  refine ⟨instK, ?_⟩
  let _ : DecidableEq (GaloisField 2 2) := instK
  set G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
  set C : TauCeti.LinearCode (ZMod 2) (Fin 3) := G.generatedBy
  set L : TauCeti.LinearCode (GaloisField 2 2) (Fin 3) := liftedCode (GaloisField 2 2) C
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hli : LinearIndependent (ZMod 2) G.row := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have h0 := congrFun ha 0; have h1 := congrFun ha 1
    simp [G] at h0 h1; fin_cases i <;> assumption
  have hproj : IsProjectiveCode C := isProjectiveCode_iff.mpr fun x hx hx_ne ↦
    (by decide : ∀ y : Fin 3 → ZMod 2, y ≠ 0 →
      (Matrix.of ![![1, 0, 1], ![0, 1, 1]]).row 0 ⬝ᵥ y = 0 →
      (Matrix.of ![![1, 0, 1], ![0, 1, 1]]).row 1 ⬝ᵥ y = 0 →
      3 ≤ hammingNorm y) x hx_ne
      (Submodule.mem_euclideanDual.mp hx _ (Matrix.row_mem_generatedBy G 0))
      (Submodule.mem_euclideanDual.mp hx _ (Matrix.row_mem_generatedBy G 1))
  have hfinrankC : Module.finrank (ZMod 2) C = 2 := by
    simpa using (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      hG hli).symm
  have hminC : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
    refine le_antisymm ?_ ?_
    · simpa [show hammingNorm (G.row 0) = 2 by decide] using
        Set.hammingMinDist_le_hammingNorm C.zero_mem (Matrix.row_mem_generatedBy G 0) (by decide)
    · change 2 ≤ (C.toAddSubgroup : Set (Fin 3 → ZMod 2)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot fun hbot ↦ by
        rw [hbot, finrank_bot] at hfinrankC; omega)]
      intro x hx hx_ne; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      exact (by decide : ∀ b : Fin 2 → ZMod 2, b ᵥ* Matrix.of ![![1, 0, 1], ![0, 1, 1]] ≠ 0 →
        2 ≤ hammingNorm (b ᵥ* Matrix.of ![![1, 0, 1], ![0, 1, 1]])) a hx_ne
  have hA3C : (C : Set (Fin 3 → ZMod 2)).weightDistribution 3 = 0 := by
    by_contra hne
    obtain ⟨_, hx, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    exact (by decide : ∀ b : Fin 2 → ZMod 2,
      hammingNorm (b ᵥ* Matrix.of ![![1, 0, 1], ![0, 1, 1]]) ≠ 3) a hwt
  let b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    (Module.finBasis (ZMod 2) (GaloisField 2 2)).reindex
      (finCongr (GaloisField.finrank 2 (by decide)))
  have hA2L : (L : Set (Fin 3 → GaloisField 2 2)).weightDistribution 2 = 9 := by
    rw [weightDistribution_liftedCode_eq_card_matrices b hG hli hproj (by decide)]; decide
  have hA3L : (L : Set (Fin 3 → GaloisField 2 2)).weightDistribution 3 = 6 := by
    rw [weightDistribution_liftedCode_eq_card_matrices b hG hli hproj (by decide)]; decide
  have hperm : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≤ C.coordPermMonomialAut := by
    refine le_trans (fun e _ ↦ Submodule.mem_coordPermPermutationAut.mpr
      (TauCeti.mem_permutationAut.mpr ⟨TauCeti.funCongrLeft_mem_permutationGroup e,
        le_antisymm ?_ ?_⟩)) C.coordPermPermutationAut_le_coordPermMonomialAut
    · rintro _ ⟨x, hx, rfl⟩; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
      exact Matrix.mem_generatedBy_iff.mpr ((by decide : ∀ e' : Equiv.Perm (Fin 3),
        ∀ a' : Fin 2 → ZMod 2, ∃ b' : Fin 2 → ZMod 2,
          b' ᵥ* Matrix.of ![![1, 0, 1], ![0, 1, 1]] =
            LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e'.symm
              (a' ᵥ* Matrix.of ![![1, 0, 1], ![0, 1, 1]])) e a)
    · intro y hy; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
      refine ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e (a ᵥ* G),
        Matrix.mem_generatedBy_iff.mpr ((by decide : ∀ e' : Equiv.Perm (Fin 3),
          ∀ a' : Fin 2 → ZMod 2, ∃ b' : Fin 2 → ZMod 2,
            b' ᵥ* Matrix.of ![![1, 0, 1], ![0, 1, 1]] =
              LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e'
                (a' ᵥ* Matrix.of ![![1, 0, 1], ![0, 1, 1]])) e a),
        by ext i; simp⟩
  have htrans : MulAction.IsMultiplyPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) 2 :=
    MulAction.isMultiplyPretransitive_iff.mpr fun f₁ f₂ ↦ by
      obtain ⟨g, hg0, hg1⟩ := (by decide : ∀ a₁ b₁ a₂ b₂ : Fin 3, a₁ ≠ b₁ → a₂ ≠ b₂ →
          ∃ g : Equiv.Perm (Fin 3), g a₁ = a₂ ∧ g b₁ = b₂) (f₁ 0) (f₁ 1) (f₂ 0) (f₂ 1)
        (fun h ↦ by simpa using f₁.injective h) (fun h ↦ by simpa using f₂.injective h)
      exact ⟨⟨g, trivial⟩, Function.Embedding.ext fun j ↦ by
        fin_cases j <;> simpa [Subgroup.smul_def, Equiv.Perm.smul_def]⟩
  exact ⟨hproj, (isProjectiveCode_liftedCode_iff (GaloisField 2 2) C).mpr hproj,
    (finrank_liftedCode (GaloisField 2 2) C).trans hfinrankC,
    (hammingMinDist_liftedCode (GaloisField 2 2) C).trans hminC, hA3C, hA2L, hA3L,
    liftedCode_supportBlocks_isTDesign_of_isTTransitive (GaloisField 2 2) C hperm htrans
      (by decide) (by rw [hA2L]; decide),
    liftedCode_supportBlocks_isTDesign_of_isTTransitive (GaloisField 2 2) C hperm htrans
      (by decide) (by rw [hA3L]; decide)⟩

/-- Concrete HKM formula verification on the `[3, 2, 2]_2` Simplex code lifted to
`GaloisField 2 2`. -/
theorem hkm_fin_three_gf_four_check :
    ∃ (inst : DecidableEq (GaloisField 2 2)),
      let G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
      let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := G.generatedBy
      let L : TauCeti.LinearCode (GaloisField 2 2) (Fin 3) := liftedCode (GaloisField 2 2) C
      @Set.weightPolynomial (Fin 3) _ _ _ (fun _ ↦ inst)
          (L : Set (Fin 3 → GaloisField 2 2)) =
        1 + ∑ i ∈ Finset.Icc 1 3, ∑ j ∈ Finset.Icc 1 (Module.finrank (ZMod 2) C),
          Polynomial.C ((hkmSubspaceCount G i j *
            ∏ t ∈ Finset.range j, (2 ^ 2 - 2 ^ t) : ℕ) : ℤ) * Polynomial.X ^ i := by
  let instK : DecidableEq (GaloisField 2 2) := Classical.decEq (GaloisField 2 2)
  have _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  refine ⟨instK, ?_⟩
  let _ : DecidableEq (GaloisField 2 2) := instK
  set G : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
  set C : TauCeti.LinearCode (ZMod 2) (Fin 3) := G.generatedBy
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hli : LinearIndependent (ZMod 2) G.row := Fintype.linearIndependent_iff.mpr fun a ha i ↦ by
    have h0 := congrFun ha 0; have h1 := congrFun ha 1
    simp [G] at h0 h1; fin_cases i <;> assumption
  dsimp only
  rw [weightPolynomial_liftedCode_eq_hkm (GaloisField 2 2) hG hli
    (GaloisField.finrank 2 (by decide)), ZMod.card, Fintype.card_fin]

end Papers.arxiv_2407_15104

end
