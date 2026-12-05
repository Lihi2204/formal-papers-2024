module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2401_15722.AverageExpectation
public import TauCeti.InformationTheory.Coding.Binary.Golay.Punctured

import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Puncture.Coherence

/-!
# Transitive Permutation Automorphism Groups and Recovery Balance

Formalization of Section 5.1 ( through Corollary  and the
binary-family corollary, `L972–1130`) of Gruica, Bar-Lev, Ravagnani, and Yaakobi
(*A Combinatorial Perspective on Random Access Efficiency for DNA Storage*, `arXiv:2401.15722`):

- Transitivity of the canonical permutation automorphism group `TauCeti.permutationAut C`
  (`IsTransitivePermutationAut`, `isTransitivePermutationAut_iff_permMulEquiv`,
  `isGeneratorMatrix_submatrix_of_mem_permutationAut`, and transport under coordinate reindexing
  and Euclidean duality).
- Invariance of encoded-strand expected recovery times under permutation automorphisms
  (`expTauTilde_eq_of_mem_permutationAut`, Lemma ).
- Recovery balance for every code with a transitive permutation automorphism group
  (`isRecoveryBalanced_of_isTransitivePermutationAut`, Corollary ).
- Explicit `[4, 2, 3]_3` ternary MDS code whose permutation automorphism group is not transitive
  (`exNonTransMDSGen`, `exNonTransMDSCode`, `isMDS_exNonTransMDSCode`,
  `not_isTransitivePermutationAut_exNonTransMDSCode`).
- Transitivity and recovery balance for binary Hamming codes, binary simplex codes (both on
  coordinate spaces and general nontrivial finite-dimensional `ZMod 2`-modules), binary
  Reed-Muller codes, the `[24, 12, 8]_2` extended binary Golay code, and the `[23, 12, 7]_2`
  punctured binary Golay codes.

## Main declarations

- `IsTransitivePermutationAut`, `isTransitivePermutationAut_def`,
  `isTransitivePermutationAut_iff_permMulEquiv`,
  `isGeneratorMatrix_submatrix_of_mem_permutationAut`,
  `isTransitivePermutationAut_reindex`, `isTransitivePermutationAut_euclideanDual_iff`.
- `expTauTilde_eq_of_mem_permutationAut`, `isRecoveryBalanced_of_isTransitivePermutationAut`.
- `exNonTransMDSGen`, `exNonTransMDSGen_def`, `exNonTransMDSGen_apply`,
  `exNonTransMDSCode`, `exNonTransMDSCode_def`, `isMDS_exNonTransMDSCode`,
  `not_isTransitivePermutationAut_exNonTransMDSCode`.
- `isTransitivePermutationAut_binaryHammingCode`, `isRecoveryBalanced_binaryHammingCode`.
- `isTransitivePermutationAut_simplexCode_fin`, `isRecoveryBalanced_simplexCode_fin`,
  `isTransitivePermutationAut_simplexCode`, `isRecoveryBalanced_simplexCode`.
- `isTransitivePermutationAut_reedMullerCode`, `isRecoveryBalanced_reedMullerCode`.
- `golayShiftPerm`, `golaySwapPerm`, `golayStabInvPerm`, `golayInvPerm`,
  `golayInvPerm_mem_permutationAut`, `isTransitivePermutationAut_binaryGolayCode`,
  `isRecoveryBalanced_binaryGolayCode`, `isTransitivePermutationAut_punctureAt_binaryGolayCode`,
  `isRecoveryBalanced_punctureAt_binaryGolayCode`.

## Source correspondence

- `main.tex` (`arXiv:2401.15722`, Section 5.1 `L972–1130`):
  - Definition (L981–983): `IsTransitivePermutationAut`.
  - Lemma  (L988–1011): `expTauTilde_eq_of_mem_permutationAut`.
  - Corollary  (L1078–1083): `isRecoveryBalanced_of_isTransitivePermutationAut`.
  - Example (L1102–1117): `exNonTransMDSGen`, `exNonTransMDSCode`, `isMDS_exNonTransMDSCode`,
    `not_isTransitivePermutationAut_exNonTransMDSCode`.
  - Binary families Corollary (L1124–1126): `isRecoveryBalanced_binaryHammingCode`,
    `isRecoveryBalanced_simplexCode_fin`, `isRecoveryBalanced_simplexCode`,
    `isRecoveryBalanced_reedMullerCode`, `isRecoveryBalanced_binaryGolayCode`,
    `isRecoveryBalanced_punctureAt_binaryGolayCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

section TransitivePermutationAut

/-- A linear code `C` has a transitive permutation automorphism group if for every pair of
coordinates `i` and `j`, some coordinate permutation mapping `C` onto itself carries `i` to
`j`. -/
def IsTransitivePermutationAut {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) : Prop :=
  ∀ i j : ι, ∃ π : Equiv.Perm ι,
    (LinearEquiv.funCongrLeft F F π : (ι → F) ≃ₗ[F] (ι → F)) ∈ TauCeti.permutationAut C ∧
      π i = j

/-- Definitional expansion of `IsTransitivePermutationAut`. -/
theorem isTransitivePermutationAut_def {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) :
    IsTransitivePermutationAut C ↔
      ∀ i j : ι, ∃ π : Equiv.Perm ι,
        (LinearEquiv.funCongrLeft F F π : (ι → F) ≃ₗ[F] (ι → F)) ∈ TauCeti.permutationAut C ∧
          π i = j := by
  rw [IsTransitivePermutationAut]

/-- Equivalence between `IsTransitivePermutationAut` and transitivity phrased via the canonical
group isomorphism `TauCeti.permMulEquivPermutationGroup`. -/
theorem isTransitivePermutationAut_iff_permMulEquiv {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) :
    IsTransitivePermutationAut C ↔
      ∀ i j : ι, ∃ π : Equiv.Perm ι,
        ((TauCeti.permMulEquivPermutationGroup F ι π : TauCeti.permutationGroup F ι) :
          (ι → F) ≃ₗ[F] (ι → F)) ∈ TauCeti.permutationAut C ∧ π i = j := by
  rw [isTransitivePermutationAut_def]
  constructor <;> intro h i j
  · obtain ⟨π, hπ, hji⟩ := h j i
    refine ⟨π.symm, ?_, by rw [← hji, Equiv.symm_apply_apply]⟩
    simpa [TauCeti.permMulEquivPermutationGroup_apply_coe] using hπ
  · obtain ⟨π, hπ, hji⟩ := h j i
    refine ⟨π.symm, ?_, by rw [← hji, Equiv.symm_apply_apply]⟩
    simpa [TauCeti.permMulEquivPermutationGroup_apply_coe] using hπ

/-- Permuting the columns of a generator matrix `G` of `C` by a permutation automorphism of `C`
produces another generator matrix of `C`. -/
theorem isGeneratorMatrix_submatrix_of_mem_permutationAut {F κ ι : Type*} [Field F] [Fintype κ]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    {π : Equiv.Perm ι}
    (hπ : (LinearEquiv.funCongrLeft F F π : (ι → F) ≃ₗ[F] (ι → F)) ∈
      TauCeti.permutationAut C) :
    C.IsGeneratorMatrix (G.submatrix id π) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG ⊢
  rw [Matrix.generatedBy_submatrix_equiv, hG]
  exact (TauCeti.mem_permutationAut.mp hπ).2

/-- Reindexing coordinates along a bijection preserves transitivity of the permutation
automorphism group. -/
theorem isTransitivePermutationAut_reindex {F ι κ : Type*} [Field F]
    {C : TauCeti.LinearCode F ι} (hC : IsTransitivePermutationAut C) (e : κ ≃ ι) :
    IsTransitivePermutationAut (TauCeti.reindex C e) := by
  rw [isTransitivePermutationAut_def] at hC ⊢
  intro k₁ k₂
  obtain ⟨π, hπ, hpi⟩ := hC (e k₁) (e k₂)
  let σ : Equiv.Perm κ := (e.trans π).trans e.symm
  refine ⟨σ, TauCeti.mem_permutationAut.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa using TauCeti.funCongrLeft_mem_permutationGroup (R := F) σ.symm
  · have hσe : σ.trans e = e.trans π := by
      ext k
      simp [σ]
    have hπC : TauCeti.reindex C π = C := by
      rw [TauCeti.reindex_def]
      exact (TauCeti.mem_permutationAut.mp hπ).2
    change (TauCeti.reindex C e).map (LinearEquiv.funCongrLeft F F σ).toLinearMap =
      TauCeti.reindex C e
    rw [← TauCeti.reindex_def, TauCeti.reindex_reindex, hσe, ← TauCeti.reindex_reindex, hπC]
  · simp [σ, hpi]

/-- A finite-length linear code has a transitive permutation automorphism group if and only if
its Euclidean dual does. -/
theorem isTransitivePermutationAut_euclideanDual_iff {F ι : Type*} [Field F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) :
    IsTransitivePermutationAut (Submodule.euclideanDual C) ↔
      IsTransitivePermutationAut C := by
  simp_rw [isTransitivePermutationAut_def, TauCeti.permutationAut_euclideanDual]

/-- Coordinates lying in the same orbit of the permutation automorphism group have identical
expected encoded-strand recovery depths for every generator matrix of `C`. -/
theorem expTauTilde_eq_of_mem_permutationAut {F κ ι : Type*} [Field F] [Fintype κ]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) {π : Equiv.Perm ι}
    (hπ : (LinearEquiv.funCongrLeft F F π : (ι → F) ≃ₗ[F] (ι → F)) ∈
      TauCeti.permutationAut C)
    {i j : ι} (hij : π i = j) :
    expTauTilde G i = expTauTilde G j := by
  have hG' : C.IsGeneratorMatrix (G.submatrix id π) :=
    isGeneratorMatrix_submatrix_of_mem_permutationAut hG hπ
  calc
    expTauTilde G i = expTauTilde (G.submatrix id π) i :=
      expTauTilde_eq_of_isGeneratorMatrix hG hG' i
    _ = expTauTilde G (π i) := expTauTilde_submatrix_equiv G π i
    _ = expTauTilde G j := by rw [hij]

/-- Every linear code with a transitive permutation automorphism group is recovery balanced. -/
theorem isRecoveryBalanced_of_isTransitivePermutationAut {F ι : Type*} [Field F]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι}
    (hC : IsTransitivePermutationAut C) :
    IsRecoveryBalanced C := by
  rw [isRecoveryBalanced_def]
  intro i j
  obtain ⟨π, hπ, hij⟩ := hC i j
  exact expTauTilde_eq_of_mem_permutationAut
    (canonicalGeneratorMatrix_isGeneratorMatrix C) hπ hij

end TransitivePermutationAut

section NonTransitiveMDSExample

/-- Generator matrix over `ZMod 3` for the `[4, 2, 3]_3` MDS code with non-transitive
permutation automorphism group. -/
def exNonTransMDSGen : Matrix (Fin 2) (Fin 4) (ZMod 3) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else 1)
    else (if j = 0 then 0 else if j = 3 then 2 else 1)

/-- Definitional expansion of `exNonTransMDSGen`. -/
theorem exNonTransMDSGen_def :
    exNonTransMDSGen = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else 1)
      else (if j = 0 then 0 else if j = 3 then 2 else 1) := by
  rw [exNonTransMDSGen]

/-- Entry evaluation lemma for `exNonTransMDSGen`. -/
@[simp]
theorem exNonTransMDSGen_apply (i : Fin 2) (j : Fin 4) :
    exNonTransMDSGen i j =
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else 1)
      else (if j = 0 then 0 else if j = 3 then 2 else 1) := by
  rw [exNonTransMDSGen_def, Matrix.of_apply]

/-- The `[4, 2, 3]_3` ternary linear code generated by `exNonTransMDSGen`. -/
noncomputable def exNonTransMDSCode : TauCeti.LinearCode (ZMod 3) (Fin 4) :=
  exNonTransMDSGen.generatedBy

/-- Definitional expansion of `exNonTransMDSCode`. -/
theorem exNonTransMDSCode_def :
    exNonTransMDSCode = exNonTransMDSGen.generatedBy := by
  rw [exNonTransMDSCode]

private lemma exNonTransMDSGen_linearIndependent_row :
    LinearIndependent (ZMod 3) exNonTransMDSGen.row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  have h00 : exNonTransMDSGen 0 0 = 1 := by decide
  have h01 : exNonTransMDSGen 0 1 = 0 := by decide
  have h10 : exNonTransMDSGen 1 0 = 0 := by decide
  have h11 : exNonTransMDSGen 1 1 = 1 := by decide
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Fin.sum_univ_two,
    h00, h01, h10, h11] at h0 h1
  fin_cases i
  · simpa using h0
  · simpa using h1

private lemma exNonTransMDSGen_col_pair_indep :
    ∀ (i j : Fin 4) (a b : ZMod 3), i ≠ j →
      a * exNonTransMDSGen 0 i + b * exNonTransMDSGen 0 j = 0 →
      a * exNonTransMDSGen 1 i + b * exNonTransMDSGen 1 j = 0 →
      a = 0 ∧ b = 0 := by
  decide

/-- The ternary code `exNonTransMDSCode` is Maximum Distance Separable (`[4, 2, 3]_3`). -/
theorem isMDS_exNonTransMDSCode : TauCeti.IsMDS exNonTransMDSCode := by
  have hG : exNonTransMDSCode.IsGeneratorMatrix exNonTransMDSGen := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, exNonTransMDSCode_def]
  have hli := exNonTransMDSGen_linearIndependent_row
  have hdim : Module.finrank (ZMod 3) exNonTransMDSCode = 2 := by
    simpa using
      (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  have hne : exNonTransMDSCode ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne hG hli, hdim]
  intro s hs
  obtain ⟨i, j, hij, rfl⟩ := Set.ncard_eq_two.mp hs
  rw [linearIndepOn_iff']
  intro t g hts hsum k hkt
  classical
  let a : ZMod 3 := if i ∈ t then g i else 0
  let b : ZMod 3 := if j ∈ t then g j else 0
  have hts' : t ⊆ ({i, j} : Finset (Fin 4)) := fun x hx ↦ by simpa using hts hx
  have hsum' : a • exNonTransMDSGen.col i + b • exNonTransMDSGen.col j = 0 := by
    have h1 : ∑ x ∈ ({i, j} : Finset (Fin 4)),
        (if x ∈ t then g x else 0) • exNonTransMDSGen.col x = 0 := by
      calc ∑ x ∈ ({i, j} : Finset (Fin 4)),
          (if x ∈ t then g x else 0) • exNonTransMDSGen.col x
          = ∑ x ∈ t, (if x ∈ t then g x else 0) • exNonTransMDSGen.col x := by
            symm
            refine Finset.sum_subset hts' fun x _ hxt ↦ ?_
            simp [hxt]
        _ = ∑ x ∈ t, g x • exNonTransMDSGen.col x := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp [hx]
        _ = 0 := hsum
    rw [Finset.sum_pair hij] at h1
    exact h1
  have hr0 := congrFun hsum' 0
  have hr1 := congrFun hsum' 1
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
    Pi.zero_apply] at hr0 hr1
  obtain ⟨ha0, hb0⟩ := exNonTransMDSGen_col_pair_indep i j a b hij hr0 hr1
  rcases hts hkt with rfl | rfl
  · simpa [a, hkt] using ha0
  · simpa [b, hkt] using hb0

/-- The ternary MDS code `exNonTransMDSCode` does not have a transitive permutation automorphism
group: no permutation automorphism maps coordinate `0` to coordinate `1`. -/
theorem not_isTransitivePermutationAut_exNonTransMDSCode :
    ¬ IsTransitivePermutationAut exNonTransMDSCode := by
  intro h
  obtain ⟨π, hπ, h01⟩ := h 0 1
  let x : Fin 4 → ZMod 3 := exNonTransMDSGen.row 0
  have hx : x ∈ exNonTransMDSCode := by
    rw [exNonTransMDSCode_def]
    exact exNonTransMDSGen.row_mem_generatedBy 0
  let y : Fin 4 → ZMod 3 := LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) π x
  have hy : y ∈ exNonTransMDSCode := TauCeti.apply_mem_of_mem_permutationAut hπ hx
  have hx_ne2 : ∀ m : Fin 4, x m ≠ 2 := by decide
  have hy_ne2 : ∀ k : Fin 4, y k ≠ 2 := fun k ↦ by
    change x (π k) ≠ 2
    exact hx_ne2 (π k)
  have hy0 : y 0 = 0 := by
    change x (π 0) = 0
    rw [h01]
    decide
  rw [exNonTransMDSCode_def, Matrix.mem_generatedBy_iff] at hy
  obtain ⟨a, ha⟩ := hy
  have ha0 : a 0 = 0 := by
    have h0 := congrFun ha 0
    have h00 : exNonTransMDSGen 0 0 = 1 := by decide
    have h10 : exNonTransMDSGen 1 0 = 0 := by decide
    simp only [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, h00, h10,
      mul_one, mul_zero, add_zero] at h0
    rw [h0, hy0]
  have hz3 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases hz3 (a 1) with hb | hb | hb
  · have hcoord := congrFun ha (π.symm 0)
    have ha_zero : a = 0 := funext fun r ↦ by fin_cases r <;> assumption
    rw [ha_zero, Matrix.zero_vecMul, Pi.zero_apply] at hcoord
    have hy_one : y (π.symm 0) = 1 := by
      change x (π (π.symm 0)) = 1
      rw [π.apply_symm_apply]
      decide
    rw [hy_one] at hcoord
    exact one_ne_zero hcoord.symm
  · have h3 := congrFun ha 3
    have h13 : exNonTransMDSGen 1 3 = 2 := by decide
    simp only [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, ha0, hb,
      h13, zero_mul, one_mul, zero_add] at h3
    exact hy_ne2 3 h3.symm
  · have h1 := congrFun ha 1
    have h11 : exNonTransMDSGen 1 1 = 1 := by decide
    simp only [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two, Matrix.col_apply, ha0, hb,
      h11, zero_mul, mul_one, zero_add] at h1
    exact hy_ne2 1 h1.symm

end NonTransitiveMDSExample

section BinaryHammingAndSimplex

/-- The binary Hamming code `TauCeti.binaryHammingCode m` has a transitive permutation
automorphism group for every `m : ℕ`. -/
theorem isTransitivePermutationAut_binaryHammingCode (m : ℕ) :
    IsTransitivePermutationAut (TauCeti.binaryHammingCode m) := by
  rw [isTransitivePermutationAut_def]
  intro u v
  obtain ⟨π, hπ, hvu⟩ := TauCeti.exists_mem_permutationAut_binaryHammingCode_eq v u
  exact ⟨π.symm, hπ, by rw [← hvu, Equiv.symm_apply_apply]⟩

/-- For every `1 ≤ m`, the binary Hamming code `TauCeti.binaryHammingCode m` is recovery
balanced. -/
theorem isRecoveryBalanced_binaryHammingCode {m : ℕ} (hm : 1 ≤ m) :
    have _ : Nonempty (TauCeti.NonzeroBitVec m) :=
      ⟨⟨Pi.single ⟨0, hm⟩ 1, fun h ↦ by simpa using congrFun h ⟨0, hm⟩⟩⟩
    IsRecoveryBalanced (TauCeti.binaryHammingCode m) := by
  have _ : Nonempty (TauCeti.NonzeroBitVec m) :=
    ⟨⟨Pi.single ⟨0, hm⟩ 1, fun h ↦ by simpa using congrFun h ⟨0, hm⟩⟩⟩
  exact isRecoveryBalanced_of_isTransitivePermutationAut
    (isTransitivePermutationAut_binaryHammingCode m)

/-- The binary simplex code `TauCeti.simplexCode (ZMod 2) (Fin m → ZMod 2)` has a transitive
permutation automorphism group for every `m : ℕ`. -/
theorem isTransitivePermutationAut_simplexCode_fin (m : ℕ) :
    IsTransitivePermutationAut (TauCeti.simplexCode (ZMod 2) (Fin m → ZMod 2)) := by
  have _ : Finite (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
    Finite.of_equiv _ (TauCeti.nonzeroBitVecEquivProj m)
  let _ : Fintype (Projectivization (ZMod 2) (Fin m → ZMod 2)) := Fintype.ofFinite _
  have hproj :
      TauCeti.reindex (TauCeti.binaryHammingCode m) (TauCeti.nonzeroBitVecEquivProj m).symm =
        TauCeti.projectiveHammingCode (ZMod 2) (Fin m → ZMod 2) := by
    rw [TauCeti.binaryHammingCode_eq_reindex_projectiveHammingCode m, TauCeti.reindex_reindex,
      Equiv.symm_trans_self, TauCeti.reindex_refl]
  have hproj_trans :
      IsTransitivePermutationAut (TauCeti.projectiveHammingCode (ZMod 2) (Fin m → ZMod 2)) := by
    rw [← hproj]
    exact isTransitivePermutationAut_reindex (isTransitivePermutationAut_binaryHammingCode m) _
  rw [← TauCeti.euclideanDual_projectiveHammingCode,
    isTransitivePermutationAut_euclideanDual_iff]
  exact hproj_trans

/-- For every `1 ≤ m`, the binary simplex code on `Fin m → ZMod 2` is recovery balanced. -/
theorem isRecoveryBalanced_simplexCode_fin {m : ℕ} (hm : 1 ≤ m) :
    have _ : Finite (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
      Finite.of_equiv _ (TauCeti.nonzeroBitVecEquivProj m)
    have _ : Nonempty (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
      ⟨Projectivization.mk (ZMod 2) (Pi.single ⟨0, hm⟩ 1)
        (fun h ↦ by simpa using congrFun h ⟨0, hm⟩)⟩
    IsRecoveryBalanced (TauCeti.simplexCode (ZMod 2) (Fin m → ZMod 2)) := by
  have _ : Finite (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
    Finite.of_equiv _ (TauCeti.nonzeroBitVecEquivProj m)
  have _ : Nonempty (Projectivization (ZMod 2) (Fin m → ZMod 2)) :=
    ⟨Projectivization.mk (ZMod 2) (Pi.single ⟨0, hm⟩ 1)
      (fun h ↦ by simpa using congrFun h ⟨0, hm⟩)⟩
  exact isRecoveryBalanced_of_isTransitivePermutationAut
    (isTransitivePermutationAut_simplexCode_fin m)

/-- For every finite-dimensional `ZMod 2`-vector space `V`, the binary simplex code
`TauCeti.simplexCode (ZMod 2) V` has a transitive permutation automorphism group. -/
theorem isTransitivePermutationAut_simplexCode {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] :
    IsTransitivePermutationAut (TauCeti.simplexCode (ZMod 2) V) := by
  let m := Module.finrank (ZMod 2) V
  let eV : V ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofFinrankEq V (Fin m → ZMod 2) (by simp [m])
  let eP : Projectivization (ZMod 2) V ≃ Projectivization (ZMod 2) (Fin m → ZMod 2) :=
    { toFun := Projectivization.map eV.toLinearMap eV.injective
      invFun := Projectivization.map eV.symm.toLinearMap eV.symm.injective
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        simp
      right_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv =>
        rw [Projectivization.map_mk, Projectivization.map_mk]
        simp }
  have hrep : ∀ p : Projectivization (ZMod 2) V, (eP p).rep = eV p.rep := fun p ↦ by
    have hmk : eP p = Projectivization.mk (ZMod 2) (eV p.rep)
        ((map_ne_zero_iff eV eV.injective).mpr p.rep_ne_zero) := by
      conv_lhs => rw [← p.mk_rep]
      rfl
    rw [hmk]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) (eV p.rep)
      ((map_ne_zero_iff eV eV.injective).mpr p.rep_ne_zero)
    have ha1 : a = 1 := Subsingleton.elim a 1
    simpa [ha1] using ha.symm
  have hcode : TauCeti.simplexCode (ZMod 2) V =
      TauCeti.reindex (TauCeti.simplexCode (ZMod 2) (Fin m → ZMod 2)) eP := by
    ext w
    rw [TauCeti.mem_simplexCode, TauCeti.mem_reindex]
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨TauCeti.projectiveEvalLinearMap (ZMod 2) (Fin m → ZMod 2)
          (φ.comp eV.symm.toLinearMap),
        (TauCeti.mem_simplexCode _ _).mpr ⟨φ.comp eV.symm.toLinearMap, rfl⟩, fun p ↦ ?_⟩
      simp [hrep p]
    · rintro ⟨u, hu, huw⟩
      obtain ⟨ψ, rfl⟩ := (TauCeti.mem_simplexCode _ _).mp hu
      refine ⟨ψ.comp eV.toLinearMap, funext fun p ↦ ?_⟩
      simpa [hrep p] using huw p
  rw [hcode]
  exact isTransitivePermutationAut_reindex (isTransitivePermutationAut_simplexCode_fin m) eP

/-- For every nontrivial finite-dimensional `ZMod 2`-vector space `V`, the binary simplex code
`TauCeti.simplexCode (ZMod 2) V` is recovery balanced. -/
theorem isRecoveryBalanced_simplexCode {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] [Nontrivial V] :
    have _ : Finite (Projectivization (ZMod 2) V) :=
      @Projectivization.finite_of_finite (ZMod 2) V _ _ _ (Module.finite_of_finite (ZMod 2))
    IsRecoveryBalanced (TauCeti.simplexCode (ZMod 2) V) := by
  have _ : Finite (Projectivization (ZMod 2) V) :=
    @Projectivization.finite_of_finite (ZMod 2) V _ _ _ (Module.finite_of_finite (ZMod 2))
  exact isRecoveryBalanced_of_isTransitivePermutationAut isTransitivePermutationAut_simplexCode

end BinaryHammingAndSimplex

section BinaryReedMuller

/-- Every binary Reed-Muller code `TauCeti.reedMullerCode (ZMod 2) r m` has a transitive
permutation automorphism group via coordinate translations. -/
theorem isTransitivePermutationAut_reedMullerCode (r : ℤ) (m : ℕ) :
    IsTransitivePermutationAut (TauCeti.reedMullerCode (ZMod 2) r m) := by
  rw [isTransitivePermutationAut_def]
  intro u v
  let e : Equiv.Perm (Fin m → ZMod 2) := Equiv.addRight (v - u)
  refine ⟨e, TauCeti.mem_permutationAut.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa using TauCeti.funCongrLeft_mem_permutationGroup (R := ZMod 2) e.symm
  · have he_act : ∀ f : (Fin m → ZMod 2) → ZMod 2,
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e f =
          TauCeti.aglFuncRep (ZMod 2) m (TauCeti.aglPureTranslation (v - u)) f := fun f ↦ by
      ext x
      simp [e, LinearMap.funLeft_apply]
    have he_symm_act : ∀ f : (Fin m → ZMod 2) → ZMod 2,
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm f =
          TauCeti.aglFuncRep (ZMod 2) m (TauCeti.aglPureTranslation (-(v - u))) f := fun f ↦ by
      ext x
      have hx : e.symm x = x + -(v - u) := by
        rw [← sub_eq_add_neg]
        exact eq_sub_of_add_eq (e.apply_symm_apply x)
      rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hx,
        TauCeti.aglFuncRep_apply, TauCeti.aglActVec_pureTranslation]
    ext g
    rw [Submodule.mem_map_equiv]
    constructor
    · intro hg
      have hg' := TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2)
        (TauCeti.aglPureTranslation (v - u)) hg
      rw [← he_act] at hg'
      rwa [LinearEquiv.apply_symm_apply] at hg'
    · intro hg
      rw [LinearEquiv.funCongrLeft_symm, he_symm_act]
      exact TauCeti.aglFuncRep_mem_reedMullerCode (ZMod 2)
        (TauCeti.aglPureTranslation (-(v - u))) hg
  · simp [e]

/-- Every binary Reed-Muller code `TauCeti.reedMullerCode (ZMod 2) r m` is recovery balanced. -/
theorem isRecoveryBalanced_reedMullerCode (r : ℤ) (m : ℕ) :
    IsRecoveryBalanced (TauCeti.reedMullerCode (ZMod 2) r m) :=
  isRecoveryBalanced_of_isTransitivePermutationAut
    (isTransitivePermutationAut_reedMullerCode r m)

end BinaryReedMuller

section BinaryGolayAndPunctured

private def golayShiftFun (i : Fin 24) : Fin 24 :=
  if i.1 = 0 then 0
  else if i.1 = 12 then 12
  else if i.1 < 12 then ⟨1 + i.1 % 11, by omega⟩
  else ⟨13 + (i.1 - 13 + 10) % 11, by omega⟩

private def golayShiftInvFun (i : Fin 24) : Fin 24 :=
  if i.1 = 0 then 0
  else if i.1 = 12 then 12
  else if i.1 < 12 then ⟨1 + (i.1 - 1 + 10) % 11, by omega⟩
  else ⟨13 + (i.1 - 13 + 1) % 11, by omega⟩

/-- Permutation of `Fin 24` fixing `0` and `12`, cycling `1..11` by `+1 mod 11`, and cycling
`13..23` by `-1 mod 11`, preserving `TauCeti.BinaryGolay.code`. -/
def golayShiftPerm : Equiv.Perm (Fin 24) where
  toFun := golayShiftFun
  invFun := golayShiftInvFun
  left_inv := by decide
  right_inv := by decide

private def golaySwapFun (i : Fin 24) : Fin 24 := ⟨(i.1 + 12) % 24, by omega⟩

/-- Involution of `Fin 24` swapping the information block `0..11` with the parity block `12..23`,
preserving `TauCeti.BinaryGolay.code`. -/
def golaySwapPerm : Equiv.Perm (Fin 24) where
  toFun := golaySwapFun
  invFun := golaySwapFun
  left_inv := by decide
  right_inv := by decide

private def golayStabInvFun (i : Fin 24) : Fin 24 :=
  (#[0, 12, 2, 3, 13, 8, 22, 14, 5, 11, 17, 9,
     1, 4, 7, 15, 16, 10, 18, 19, 21, 20, 6, 23] : Array (Fin 24))[i.1]!

/-- Involutive permutation of `Fin 24` fixing `0` and exchanging `1 ↔ 12` and `4 ↔ 13`,
preserving `TauCeti.BinaryGolay.code`. -/
def golayStabInvPerm : Equiv.Perm (Fin 24) where
  toFun := golayStabInvFun
  invFun := golayStabInvFun
  left_inv := by decide
  right_inv := by decide

private def golayInvFun (i : Fin 24) : Fin 24 :=
  (#[13, 12, 11, 6, 8, 9, 3, 10, 4, 5, 7, 2,
     1, 0, 23, 18, 20, 21, 15, 22, 16, 17, 19, 14] : Array (Fin 24))[i.1]!

/-- Involutive permutation of `Fin 24` exchanging `0 ↔ 13` and `1 ↔ 12`, preserving
`TauCeti.BinaryGolay.code`. -/
def golayInvPerm : Equiv.Perm (Fin 24) where
  toFun := golayInvFun
  invFun := golayInvFun
  left_inv := by decide
  right_inv := by decide

private def golayBlockFun (i j : Fin 12) : ZMod 2 :=
  if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 1 else
    match (i.1 + j.1 - 2) % 11 with
    | 0 | 1 | 3 | 4 | 5 | 9 => 1
    | _ => 0

private def golayGen : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  Matrix.of fun i j ↦
    if h : j.1 < 12 then (if i.1 = j.1 then 1 else 0)
    else golayBlockFun i ⟨j.1 - 12, by omega⟩

private lemma golayGen_eq_generator : golayGen = TauCeti.BinaryGolay.generator := by
  ext i j
  refine Fin.addCases (m := 12) (n := 12) (fun k ↦ ?_) (fun k ↦ ?_) j
  · simp [golayGen, k.isLt, Fin.ext_iff]
  · have hblk : golayBlockFun i k = TauCeti.BinaryGolay.block i k := by
      rw [TauCeti.BinaryGolay.block_apply]
      revert i k
      decide
    simp [golayGen, Fin.natAdd_eq_addNat, hblk]

private lemma golayShiftPerm_orth :
    golayGen * (golayGen.submatrix id golayShiftPerm).transpose = 0 := by
  decide +kernel

private lemma golaySwapPerm_orth :
    golayGen * (golayGen.submatrix id golaySwapPerm).transpose = 0 := by
  decide +kernel

private lemma golayStabInvPerm_orth :
    golayGen * (golayGen.submatrix id golayStabInvPerm).transpose = 0 := by
  decide +kernel

private lemma golayInvPerm_orth :
    golayGen * (golayGen.submatrix id golayInvPerm).transpose = 0 := by
  decide +kernel

private lemma funCongrLeft_mem_permutationAut_binaryGolayCode {π : Equiv.Perm (Fin 24)}
    (horth : golayGen * (golayGen.submatrix id π).transpose = 0) :
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π :
      (Fin 24 → ZMod 2) ≃ₗ[ZMod 2] (Fin 24 → ZMod 2)) ∈
      TauCeti.permutationAut TauCeti.BinaryGolay.code := by
  rw [golayGen_eq_generator] at horth
  refine TauCeti.mem_permutationAut.mpr
    ⟨by simpa using TauCeti.funCongrLeft_mem_permutationGroup (R := ZMod 2) π.symm, ?_⟩
  have hle : (TauCeti.BinaryGolay.generator.submatrix id π).generatedBy ≤
      TauCeti.BinaryGolay.code := by
    rw [← TauCeti.BinaryGolay.checkedBy_generator]
    exact Matrix.generatedBy_le_checkedBy_iff.mpr horth
  have hmap : TauCeti.BinaryGolay.code.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π).toLinearMap =
      (TauCeti.BinaryGolay.generator.submatrix id π).generatedBy := by
    rw [TauCeti.BinaryGolay.code_def, Matrix.generatedBy_submatrix_equiv]
  change TauCeti.BinaryGolay.code.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π).toLinearMap =
      TauCeti.BinaryGolay.code
  rw [hmap]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [Matrix.generatedBy_submatrix_equiv, ← TauCeti.BinaryGolay.code_def,
    LinearEquiv.finrank_map_eq]

private def IsGolayPerm (π : Equiv.Perm (Fin 24)) : Prop :=
  (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π :
    (Fin 24 → ZMod 2) ≃ₗ[ZMod 2] (Fin 24 → ZMod 2)) ∈
    TauCeti.permutationAut TauCeti.BinaryGolay.code

/-- The involution `golayInvPerm` belongs to the permutation automorphism group of
`TauCeti.BinaryGolay.code`. -/
theorem golayInvPerm_mem_permutationAut :
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) golayInvPerm :
      (Fin 24 → ZMod 2) ≃ₗ[ZMod 2] (Fin 24 → ZMod 2)) ∈
      TauCeti.permutationAut TauCeti.BinaryGolay.code :=
  funCongrLeft_mem_permutationAut_binaryGolayCode golayInvPerm_orth

private lemma isGolayPerm_one : IsGolayPerm 1 := by
  change LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.refl (Fin 24)) ∈
    TauCeti.permutationAut TauCeti.BinaryGolay.code
  rw [LinearEquiv.funCongrLeft_id]
  exact one_mem _

private lemma isGolayPerm_inv {π : Equiv.Perm (Fin 24)} (hπ : IsGolayPerm π) :
    IsGolayPerm π⁻¹ := by
  change LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) π.symm ∈
    TauCeti.permutationAut TauCeti.BinaryGolay.code
  rw [← LinearEquiv.funCongrLeft_symm]
  exact inv_mem hπ

private lemma isGolayPerm_mul {σ τ : Equiv.Perm (Fin 24)} (hσ : IsGolayPerm σ)
    (hτ : IsGolayPerm τ) : IsGolayPerm (σ * τ) := by
  have heq : LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (σ * τ) =
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) τ) *
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ) := by
    ext x i
    simp [LinearMap.funLeft_apply]
  change LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (σ * τ) ∈
    TauCeti.permutationAut TauCeti.BinaryGolay.code
  rw [heq]
  exact mul_mem hτ hσ

private lemma isGolayPerm_pow {π : Equiv.Perm (Fin 24)} (hπ : IsGolayPerm π) (k : ℕ) :
    IsGolayPerm (π ^ k) := by
  induction k with
  | zero => simpa using isGolayPerm_one
  | succ k ih => rw [pow_succ]; exact isGolayPerm_mul ih hπ

private def golayToNZ (j : Fin 24) : Equiv.Perm (Fin 24) :=
  if j.1 = 12 then golayStabInvPerm
  else if j.1 ≤ 11 then golayShiftPerm ^ (j.1 - 1)
  else golayShiftPerm ^ (24 - j.1) * golayStabInvPerm * golayShiftPerm ^ 3

private lemma isGolayPerm_golayToNZ (j : Fin 24) : IsGolayPerm (golayToNZ j) := by
  have hsh : IsGolayPerm golayShiftPerm :=
    funCongrLeft_mem_permutationAut_binaryGolayCode golayShiftPerm_orth
  have hst : IsGolayPerm golayStabInvPerm :=
    funCongrLeft_mem_permutationAut_binaryGolayCode golayStabInvPerm_orth
  rw [golayToNZ]
  split_ifs
  · exact hst
  · exact isGolayPerm_pow hsh _
  · exact isGolayPerm_mul (isGolayPerm_mul (isGolayPerm_pow hsh _) hst) (isGolayPerm_pow hsh 3)

private lemma golayToNZ_spec (j : Fin 24) :
    golayToNZ j 0 = 0 ∧ (j ≠ 0 → golayToNZ j 1 = j) := by
  revert j
  decide

private def golayFromZero (j : Fin 24) : Equiv.Perm (Fin 24) :=
  if j = 0 then 1 else golayToNZ j * golayStabInvPerm * golaySwapPerm

private lemma isGolayPerm_golayFromZero (j : Fin 24) : IsGolayPerm (golayFromZero j) := by
  have hsw : IsGolayPerm golaySwapPerm :=
    funCongrLeft_mem_permutationAut_binaryGolayCode golaySwapPerm_orth
  have hst : IsGolayPerm golayStabInvPerm :=
    funCongrLeft_mem_permutationAut_binaryGolayCode golayStabInvPerm_orth
  rw [golayFromZero]
  split_ifs
  · exact isGolayPerm_one
  · exact isGolayPerm_mul (isGolayPerm_mul (isGolayPerm_golayToNZ j) hst) hsw

private lemma golayFromZero_apply_zero (j : Fin 24) : golayFromZero j 0 = j := by
  rw [golayFromZero]
  split_ifs with hj
  · simp [hj]
  · have hsw0 : golaySwapPerm 0 = 12 := by decide
    have hst12 : golayStabInvPerm 12 = 1 := by decide
    simp only [Equiv.Perm.mul_apply, hsw0, hst12]
    exact (golayToNZ_spec j).2 hj

/-- The `[24, 12, 8]_2` extended binary Golay code has a transitive permutation automorphism
group. -/
theorem isTransitivePermutationAut_binaryGolayCode :
    IsTransitivePermutationAut TauCeti.BinaryGolay.code := by
  rw [isTransitivePermutationAut_def]
  intro i j
  refine ⟨golayFromZero j * (golayFromZero i)⁻¹,
    isGolayPerm_mul (isGolayPerm_golayFromZero j) (isGolayPerm_inv (isGolayPerm_golayFromZero i)),
    ?_⟩
  have hi0 : (golayFromZero i)⁻¹ i = 0 :=
    Equiv.Perm.inv_eq_iff_eq.mpr (golayFromZero_apply_zero i).symm
  rw [Equiv.Perm.mul_apply, hi0, golayFromZero_apply_zero j]

/-- The `[24, 12, 8]_2` extended binary Golay code is recovery balanced. -/
theorem isRecoveryBalanced_binaryGolayCode :
    IsRecoveryBalanced TauCeti.BinaryGolay.code :=
  isRecoveryBalanced_of_isTransitivePermutationAut isTransitivePermutationAut_binaryGolayCode

private lemma isTransitivePermutationAut_punctureAt_binaryGolayCode_zero :
    IsTransitivePermutationAut (TauCeti.punctureAt TauCeti.BinaryGolay.code 0) := by
  rw [isTransitivePermutationAut_def]
  intro u v
  let σ : Equiv.Perm (Fin 24) := golayToNZ v.1 * (golayToNZ u.1)⁻¹
  have hσ_mem : IsGolayPerm σ :=
    isGolayPerm_mul (isGolayPerm_golayToNZ v.1) (isGolayPerm_inv (isGolayPerm_golayToNZ u.1))
  have hσ0 : σ 0 = 0 := by
    have hu0 : (golayToNZ u.1)⁻¹ 0 = 0 :=
      Equiv.Perm.inv_eq_iff_eq.mpr (golayToNZ_spec u.1).1.symm
    simp only [σ, Equiv.Perm.mul_apply, hu0, (golayToNZ_spec v.1).1]
  have hσ_iff : ∀ k : Fin 24, k ∈ ({(0 : Fin 24)}ᶜ : Set (Fin 24)) ↔
      σ k ∈ ({(0 : Fin 24)}ᶜ : Set (Fin 24)) := fun k ↦ by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_iff_not]
    constructor
    · rintro rfl
      exact hσ0
    · intro hk
      exact σ.injective (hk.trans hσ0.symm)
  let σ₀ : Equiv.Perm ({(0 : Fin 24)}ᶜ : Set (Fin 24)) := σ.subtypeEquiv hσ_iff
  have hu0 : u.1 ≠ 0 := Set.mem_compl_singleton_iff.mp u.2
  have hv0 : v.1 ≠ 0 := Set.mem_compl_singleton_iff.mp v.2
  have hσuv : σ u.1 = v.1 := by
    have h1 : (golayToNZ u.1)⁻¹ u.1 = 1 :=
      Equiv.Perm.inv_eq_iff_eq.mpr ((golayToNZ_spec u.1).2 hu0).symm
    simp only [σ, Equiv.Perm.mul_apply, h1]
    exact (golayToNZ_spec v.1).2 hv0
  refine ⟨σ₀, TauCeti.mem_permutationAut.mpr ⟨?_, ?_⟩, Subtype.ext hσuv⟩
  · simpa using TauCeti.funCongrLeft_mem_permutationGroup (R := ZMod 2) σ₀.symm
  · ext y
    rw [Submodule.mem_map_equiv, LinearEquiv.funCongrLeft_symm, TauCeti.mem_punctureAt,
      TauCeti.mem_punctureAt]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ x,
        TauCeti.apply_mem_of_mem_permutationAut hσ_mem hx, fun j ↦ ?_⟩
      have hj := hxy (σ₀ j)
      simpa [σ₀, LinearMap.funLeft_apply] using hj
    · rintro ⟨x, hx, hxy⟩
      refine ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm x,
        TauCeti.apply_mem_of_mem_permutationAut (isGolayPerm_inv hσ_mem) hx, fun j ↦ ?_⟩
      have hj := hxy (σ₀.symm j)
      simpa [σ₀, LinearMap.funLeft_apply] using hj

/-- Every `[23, 12, 7]_2` punctured binary Golay code `TauCeti.punctureAt BinaryGolay.code i`
has a transitive permutation automorphism group. -/
theorem isTransitivePermutationAut_punctureAt_binaryGolayCode (i : Fin 24) :
    IsTransitivePermutationAut (TauCeti.punctureAt TauCeti.BinaryGolay.code i) := by
  obtain ⟨π, hπ, hi0⟩ :=
    (isTransitivePermutationAut_def _).mp isTransitivePermutationAut_binaryGolayCode i 0
  have hcode : TauCeti.reindex TauCeti.BinaryGolay.code π = TauCeti.BinaryGolay.code := by
    rw [TauCeti.reindex_def]
    exact (TauCeti.mem_permutationAut.mp hπ).2
  have hpunc := TauCeti.punctureAt_reindex TauCeti.BinaryGolay.code π i
  rw [hcode] at hpunc
  rw [hpunc]
  refine isTransitivePermutationAut_reindex ?_ _
  rw [hi0]
  exact isTransitivePermutationAut_punctureAt_binaryGolayCode_zero

/-- Every `[23, 12, 7]_2` punctured binary Golay code `TauCeti.punctureAt BinaryGolay.code i`
is recovery balanced. -/
theorem isRecoveryBalanced_punctureAt_binaryGolayCode (i : Fin 24) :
    IsRecoveryBalanced (TauCeti.punctureAt TauCeti.BinaryGolay.code i) :=
  isRecoveryBalanced_of_isTransitivePermutationAut
    (isTransitivePermutationAut_punctureAt_binaryGolayCode i)

end BinaryGolayAndPunctured

end Papers.arxiv_2401_15722
