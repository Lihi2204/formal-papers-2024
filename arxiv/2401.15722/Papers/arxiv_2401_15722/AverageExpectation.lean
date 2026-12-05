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

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2401_15722.Defs
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import PaperLib.InformationTheory.Coding.BinaryHamming
import Mathlib.Tactic.FinCases

/-!
# Average Random Access Expectation and Generator Matrix Invariance

Formalization of Section  of `arXiv:2401.15722`: dual characterization of
recovery sets, generator-matrix invariance of encoded-strand expectations, the average expectation
theorem, the 4-dimensional binary simplex example, and systematic recovery-balanced depth.

## Main declarations

- Claim : `isRecoverySet_col_iff_exists_mem_euclideanDual`,
  `isMinimalRecoverySet_col_iff_exists_minimal_support_mem_euclideanDual`,
  `isMinimalRecoverySet_col_singleton_iff`,
  `isRecoverySet_stdBasisVec_iff_exists_mem_euclideanDual_of_isSystematicOn`,
  `isMinimalRecoverySet_stdBasisVec_iff_of_isSystematicOn`.
- Claim : `spanCols_col_mem_iff_of_isGeneratorMatrix`,
  `col_mem_spanCols_iff_of_isGeneratorMatrix`, `alphaTilde_eq_of_isGeneratorMatrix`,
  `expTauTilde_eq_of_isGeneratorMatrix`, `isRecoveryBalanced_iff_of_isGeneratorMatrix`.
- Theorem  & `\eqref{eq:rewrite}`: `prefixSpanDim`, `prefixSpanDim_snoc`,
  `sum_expTauTilde_eq_finrank_mul_card`, `sum_expTauTilde_canonicalGeneratorMatrix`, `spanColsAt`,
  `indepHittingTime`, `stepHittingTime`, `expStepHittingTime`, `deltaStep`, `cumRecovered`,
  `sum_tauTilde_eq_sum_delta_mul_hittingTime`, `sum_deltaStep_eq_card_of_col_ne_zero`.
- Example : `card_projectivization_fin_four_zmod_two`, `finrank_binarySimplex4`,
  `expTauTilde_sum_binarySimplex4`, `deltaStep_binarySimplex4`,
  `expStepHittingTime_binarySimplex4`.
- Corollary : `expTauTilde_eq_finrank_of_isRecoveryBalanced`,
  `expTau_eq_of_isRecoveryBalanced_isSystematic`, `TMax_eq_of_isRecoveryBalanced_isSystematic`.

## Formalization Notes

In Claim , the converse direction for minimal recovery sets requires
`x ∈ C.euclideanDual` to have minimal nonempty support among nonzero dual codewords, proved in
`isMinimalRecoverySet_col_iff_exists_minimal_support_mem_euclideanDual`.
-/

public section

namespace Papers.arxiv_2401_15722

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

section DualCharacterization

private lemma mulVec_eq_zero_iff_sum_smul_col {F κ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix κ ι F) (x : ι → F) :
    G.mulVec x = 0 ↔ ∑ l : ι, x l • G.col l = 0 := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun r ↦ ?_
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply, Finset.sum_apply,
    Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_comm]

private lemma mem_euclideanDual_iff_sum_smul_col {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (x : ι → F) :
    x ∈ C.euclideanDual ↔ ∑ l : ι, x l • G.col l = 0 := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  rw [← hG, ← Matrix.checkedBy_eq_euclideanDual_generatedBy G, Matrix.mem_checkedBy_iff,
    mulVec_eq_zero_iff_sum_smul_col]

/-- For a generator matrix `G` of `C`, `j ∉ R`, and `R : Set ι`, `R` is a recovery set for
`G.col j` iff some dual codeword `x ∈ C.euclideanDual` satisfies `j ∈ support x` and
`support x \ {j} ⊆ R`. -/
theorem isRecoverySet_col_iff_exists_mem_euclideanDual {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) {j : ι} {R : Set ι} (hj : j ∉ R) :
    IsRecoverySet G (G.col j) R ↔
      ∃ x ∈ C.euclideanDual, j ∈ Function.support x ∧ Function.support x \ {j} ⊆ R := by
  classical
  let S : Finset ι := Finset.univ.filter (· ∈ R)
  have hSR : (S : Set ι) = R := by ext l; simp [S]
  have hjS : j ∉ S := by simpa [← Finset.mem_coe, hSR] using hj
  rw [isRecoverySet_iff, ← hSR, mem_spanCols_finset_iff]
  constructor
  · rintro ⟨c, hc⟩
    let x : ι → F := fun l ↦ if l = j then -1 else if l ∈ S then c l else 0
    refine ⟨x, ?_, by simp [x], fun l hl ↦ ?_⟩
    · rw [mem_euclideanDual_iff_sum_smul_col hG, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hsub : S ⊆ Finset.univ.erase j := fun l hl ↦
        Finset.mem_erase.mpr ⟨fun hlj ↦ hjS (hlj ▸ hl), Finset.mem_univ l⟩
      have hzero : ∀ l ∈ Finset.univ.erase j, l ∉ S → x l • G.col l = 0 := fun l hl hnot ↦ by
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1; simp [x, hlj, hnot]
      have hsum : ∑ l ∈ Finset.univ.erase j, x l • G.col l = ∑ l ∈ S, c l • G.col l := by
        rw [← Finset.sum_subset hsub hzero]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := fun hlj ↦ hjS (hlj ▸ hl); simp [x, hlj, hl]
      rw [show x j = -1 by simp [x], neg_one_smul, hsum, ← hc, neg_add_cancel]
    · rw [Set.mem_sdiff, Function.mem_support, Set.mem_singleton_iff] at hl
      have hlS : l ∈ S := by_contra fun hnot ↦ hl.1 (by simp [x, hl.2, hnot])
      simpa [S] using hlS
  · rintro ⟨x, hx, hjx, hsupp⟩
    rw [mem_euclideanDual_iff_sum_smul_col hG, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      at hx
    have h2 := congrArg ((x j)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hx)
    rw [inv_smul_smul₀ (Function.mem_support.mp hjx), smul_neg, ← neg_smul,
      Finset.smul_sum] at h2
    refine ⟨fun l ↦ -(x j)⁻¹ * x l, ?_⟩
    rw [h2]; simp_rw [smul_smul, neg_mul]
    symm
    refine Finset.sum_subset (fun l hl ↦ Finset.mem_erase.mpr
      ⟨fun hlj ↦ hjS (hlj ▸ hl), Finset.mem_univ l⟩) fun l hl hnot ↦ ?_
    have hxl : x l = 0 := by_contra fun hne ↦
      hnot (by simpa [S] using hsupp ⟨hne, (Finset.mem_erase.mp hl).1⟩)
    simp [hxl]

/-- If a minimal recovery set for `G.col j` contains `j`, then it must equal `{j}`. -/
theorem eq_singleton_of_isMinimalRecoverySet_col_mem {F κ ι : Type*} [Semiring F]
    {G : Matrix κ ι F} {j : ι} {R : Set ι}
    (hmin : IsMinimalRecoverySet G (G.col j) R) (hj : j ∈ R) : R = {j} := by
  by_contra hne
  have hsub : ({j} : Set ι) ⊂ R := ⟨Set.singleton_subset_iff.mpr hj, fun hR ↦
    hne (Set.Subset.antisymm hR (Set.singleton_subset_iff.mpr hj))⟩
  exact (isMinimalRecoverySet_iff.mp hmin).2 hsub (isRecoverySet_col_self G (Set.mem_singleton j))

/-- The singleton `{j}` is a minimal recovery set for `G.col j` iff `G.col j ≠ 0`. -/
theorem isMinimalRecoverySet_col_singleton_iff {F κ ι : Type*} [Semiring F]
    (G : Matrix κ ι F) (j : ι) :
    IsMinimalRecoverySet G (G.col j) {j} ↔ G.col j ≠ 0 := by
  rw [isMinimalRecoverySet_iff]
  constructor
  · rintro ⟨-, hmin⟩ h0
    apply hmin (Set.empty_ssubset.mpr ⟨j, Set.mem_singleton j⟩)
    rw [isRecoverySet_iff, spanCols_empty, Submodule.mem_bot]; exact h0
  · intro hne
    refine ⟨isRecoverySet_col_self G (Set.mem_singleton j), fun T hT hTrec ↦ ?_⟩
    have hT_empty : T = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      obtain rfl : x = j := Set.mem_singleton_iff.mp (hT.1 hx)
      exact hT.2 (Set.singleton_subset_iff.mpr hx)
    rw [hT_empty, isRecoverySet_iff, spanCols_empty, Submodule.mem_bot] at hTrec
    exact hne hTrec

/-- For `j ∉ R`, `R` is a minimal recovery set for `G.col j` iff `R = support x \ {j}` for
some dual codeword `x ∈ C.euclideanDual` with `j ∈ support x` of minimal nonempty support. -/
theorem isMinimalRecoverySet_col_iff_exists_minimal_support_mem_euclideanDual
    {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) {j : ι} {R : Set ι} (hj : j ∉ R) :
    IsMinimalRecoverySet G (G.col j) R ↔
      ∃ x ∈ C.euclideanDual, j ∈ Function.support x ∧ R = Function.support x \ {j} ∧
        ∀ y ∈ C.euclideanDual, y ≠ 0 → Function.support y ⊆ Function.support x →
          Function.support y = Function.support x := by
  classical
  rw [isMinimalRecoverySet_iff]
  constructor
  · rintro ⟨hrec, hmin⟩
    obtain ⟨x, hx, hjx, hsub⟩ := (isRecoverySet_col_iff_exists_mem_euclideanDual hG hj).mp hrec
    have hR : R = Function.support x \ {j} := by
      refine Set.Subset.antisymm ?_ hsub
      by_contra hnot
      exact hmin ⟨hsub, hnot⟩ ((isRecoverySet_col_iff_exists_mem_euclideanDual hG
        (fun (h : j ∈ Function.support x \ {j}) ↦ h.2 rfl)).mpr ⟨x, hx, hjx, Set.Subset.rfl⟩)
    refine ⟨x, hx, hjx, hR, fun y hy hy0 hyx ↦ ?_⟩
    by_contra hne
    by_cases hjy : j ∈ Function.support y
    · have hssR : Function.support y \ {j} ⊂ R := by
        rw [hR]
        refine ⟨Set.sdiff_subset_sdiff_left hyx, fun hsub' ↦ hne ?_⟩
        exact Set.Subset.antisymm hyx fun l hl ↦
          if hlj : l = j then hlj ▸ hjy else (hsub' ⟨hl, hlj⟩).1
      exact hmin hssR ((isRecoverySet_col_iff_exists_mem_euclideanDual hG
        (fun (h : j ∈ Function.support y \ {j}) ↦ h.2 rfl)).mpr ⟨y, hy, hjy, Set.Subset.rfl⟩)
    · obtain ⟨k, hky⟩ := Function.support_nonempty_iff.mpr hy0
      have hkR : k ∈ R := hR ▸ ⟨hyx hky, fun h ↦ hjy (h ▸ hky)⟩
      let z : ι → F := x - (x k / y k) • y
      have hz : z ∈ C.euclideanDual := C.euclideanDual.sub_mem hx (C.euclideanDual.smul_mem _ hy)
      have hjz : j ∈ Function.support z := by
        rw [Function.mem_support]
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Function.notMem_support.mp hjy, mul_zero, sub_zero]
        exact Function.mem_support.mp hjx
      have hkz : k ∉ Function.support z := by
        rw [Function.mem_support, not_not]
        simp [z, div_mul_cancel₀ _ (Function.mem_support.mp hky)]
      have hzsub : Function.support z \ {j} ⊆ R \ {k} := fun l hl ↦ by
        refine ⟨hR ▸ ⟨?_, hl.2⟩, fun hlk ↦ hkz (hlk ▸ hl.1)⟩
        by_contra hlx
        exact hl.1 (by simp [z, Function.notMem_support.mp hlx,
          Function.notMem_support.mp fun h ↦ hlx (hyx h)])
      exact hmin ⟨Set.sdiff_subset, fun hsub' ↦ (hsub' hkR).2 rfl⟩
        ((isRecoverySet_col_iff_exists_mem_euclideanDual hG
          (fun (h : j ∈ R \ {k}) ↦ hj h.1)).mpr ⟨z, hz, hjz, hzsub⟩)
  · rintro ⟨x, hx, hjx, rfl, hmin_supp⟩
    refine ⟨(isRecoverySet_col_iff_exists_mem_euclideanDual hG hj).mpr
      ⟨x, hx, hjx, Set.Subset.rfl⟩, fun T hT hTrec ↦ ?_⟩
    obtain ⟨y, hy, hjy, hyT⟩ :=
      (isRecoverySet_col_iff_exists_mem_euclideanDual hG (fun h ↦ hj (hT.1 h))).mp hTrec
    have hyx : Function.support y ⊆ Function.support x := fun l hl ↦
      if hlj : l = j then hlj ▸ hjx else (hT.1 (hyT ⟨hl, hlj⟩)).1
    have hsub : Function.support x \ {j} ⊆ T := by
      rw [← hmin_supp y hy (Function.support_nonempty_iff.mp ⟨j, hjy⟩) hyx]; exact hyT
    exact hT.2 hsub

/-- Systematic specialization of the recovery-set dual characterization (`e i ∉ R`). -/
theorem isRecoverySet_stdBasisVec_iff_exists_mem_euclideanDual_of_isSystematicOn
    {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) {e : κ ↪ ι}
    (hsys : IsSystematicOn G e) {i : κ} {R : Set ι} (hi : e i ∉ R) :
    IsRecoverySet G (stdBasisVec κ F i) R ↔
      ∃ x ∈ C.euclideanDual, e i ∈ Function.support x ∧ Function.support x \ {e i} ⊆ R := by
  rw [← col_eq_stdBasisVec_of_isSystematicOn hsys i]
  exact isRecoverySet_col_iff_exists_mem_euclideanDual hG hi

/-- Systematic specialization of the minimal recovery-set dual characterization (`e i ∉ R`). -/
theorem isMinimalRecoverySet_stdBasisVec_iff_of_isSystematicOn
    {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) {e : κ ↪ ι}
    (hsys : IsSystematicOn G e) {i : κ} {R : Set ι} (hi : e i ∉ R) :
    IsMinimalRecoverySet G (stdBasisVec κ F i) R ↔
      ∃ x ∈ C.euclideanDual, e i ∈ Function.support x ∧ R = Function.support x \ {e i} ∧
        ∀ y ∈ C.euclideanDual, y ≠ 0 → Function.support y ⊆ Function.support x →
          Function.support y = Function.support x := by
  rw [← col_eq_stdBasisVec_of_isSystematicOn hsys i]
  exact isMinimalRecoverySet_col_iff_exists_minimal_support_mem_euclideanDual hG hi

/-- The systematic coordinate `{e i}` is always a minimal recovery set for `stdBasisVec κ F i`
over a field. -/
theorem isMinimalRecoverySet_stdBasisVec_singleton_of_isSystematicOn
    {F κ ι : Type*} [Field F] {G : Matrix κ ι F} {e : κ ↪ ι}
    (hsys : IsSystematicOn G e) (i : κ) :
    IsMinimalRecoverySet G (stdBasisVec κ F i) {e i} := by
  rw [← col_eq_stdBasisVec_of_isSystematicOn hsys i, isMinimalRecoverySet_col_singleton_iff,
    col_eq_stdBasisVec_of_isSystematicOn hsys i]
  exact stdBasisVec_ne_zero κ F i

end DualCharacterization

section GeneratorInvariance

/-- Membership `G.col j ∈ spanCols G S` depends only on `C` and `C.euclideanDual`. -/
theorem spanCols_col_mem_iff_of_isGeneratorMatrix {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (j : ι) (S : Set ι) :
    G.col j ∈ spanCols G S ↔
      j ∈ S ∨ ∃ x ∈ C.euclideanDual, j ∈ Function.support x ∧ Function.support x \ {j} ⊆ S := by
  by_cases hj : j ∈ S
  · exact iff_of_true (col_mem_spanCols G hj) (Or.inl hj)
  · rw [← isRecoverySet_iff, isRecoverySet_col_iff_exists_mem_euclideanDual hG hj]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hj⟩

/-- Two generator matrices of the same linear code have identical column-span membership
relations across all coordinate subsets `S`. -/
theorem col_mem_spanCols_iff_of_isGeneratorMatrix {F κ₁ κ₂ ι : Type*} [Field F] [Fintype κ₁]
    [Fintype κ₂] [Finite ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ₁ ι F}
    {G' : Matrix κ₂ ι F} (hG : C.IsGeneratorMatrix G) (hG' : C.IsGeneratorMatrix G')
    (j : ι) (S : Set ι) :
    G.col j ∈ spanCols G S ↔ G'.col j ∈ spanCols G' S := by
  cases nonempty_fintype ι
  rw [spanCols_col_mem_iff_of_isGeneratorMatrix hG j S,
    spanCols_col_mem_iff_of_isGeneratorMatrix hG' j S]

/-- `alphaTilde G j s` is invariant across all generator matrices of the same linear code `C`. -/
theorem alphaTilde_eq_of_isGeneratorMatrix {F κ₁ κ₂ ι : Type*} [Field F] [Fintype κ₁]
    [Fintype κ₂] [Finite ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ₁ ι F}
    {G' : Matrix κ₂ ι F} (hG : C.IsGeneratorMatrix G) (hG' : C.IsGeneratorMatrix G')
    (j : ι) (s : ℕ) :
    alphaTilde G j s = alphaTilde G' j s := by
  rw [alphaTilde_def, alphaTilde_def, alphaSubspace_def, alphaSubspace_def]
  simp_rw [Submodule.span_singleton_le_iff_mem,
    col_mem_spanCols_iff_of_isGeneratorMatrix hG hG' j]

/-- `expTauTilde G j` is invariant across all generator matrices of the same linear code `C`. -/
theorem expTauTilde_eq_of_isGeneratorMatrix {F κ₁ κ₂ ι : Type*} [Field F] [Fintype κ₁]
    [Fintype κ₂] [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ₁ ι F}
    {G' : Matrix κ₂ ι F} (hG : C.IsGeneratorMatrix G) (hG' : C.IsGeneratorMatrix G')
    (j : ι) :
    expTauTilde G j = expTauTilde G' j := by
  have hW : F ∙ G.col j ≤ spanCols G Set.univ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (col_mem_spanCols G (Set.mem_univ j))
  have hW' : F ∙ G'.col j ≤ spanCols G' Set.univ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (col_mem_spanCols G' (Set.mem_univ j))
  rw [expTauTilde_def, expTauTilde_def, expRecoveryTime_def, expRecoveryTime_def,
    expRecoveryTimeSubspace_eq_tsum hW, expRecoveryTimeSubspace_eq_tsum hW']
  refine tsum_congr fun r ↦ ?_
  rw [succ_le_recoveryTimeSubspace_eq_prefix_event, succ_le_recoveryTimeSubspace_eq_prefix_event,
    probEvent_eq_card_div_pow r (fun f ↦ ¬F ∙ G.col j ≤ spanCols G (Set.range f)),
    probEvent_eq_card_div_pow r (fun f ↦ ¬F ∙ G'.col j ≤ spanCols G' (Set.range f))]
  simp_rw [Submodule.span_singleton_le_iff_mem,
    col_mem_spanCols_iff_of_isGeneratorMatrix hG hG' j]

/-- A linear code `C` is recovery balanced iff any generator matrix `G` of `C` has constant
`expTauTilde G j` across all coordinates `j`. -/
theorem isRecoveryBalanced_iff_of_isGeneratorMatrix {F κ ι : Type*} [Field F] [Fintype κ]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) :
    IsRecoveryBalanced C ↔ ∀ i j : ι, expTauTilde G i = expTauTilde G j := by
  rw [isRecoveryBalanced_def]
  simp_rw [expTauTilde_eq_of_isGeneratorMatrix (canonicalGeneratorMatrix_isGeneratorMatrix C) hG]

end GeneratorInvariance

section AverageExpectationTheorem

/-- Dimension of the span of columns of `G` indexed by a finite prefix `f : Fin r → ι`. -/
noncomputable def prefixSpanDim {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (r : ℕ)
    (f : Fin r → ι) : ℕ :=
  Module.finrank F (spanCols G (Set.range f))

/-- Definitional expansion of `prefixSpanDim`. -/
theorem prefixSpanDim_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (r : ℕ)
    (f : Fin r → ι) :
    prefixSpanDim G r f = Module.finrank F (spanCols G (Set.range f)) := by rw [prefixSpanDim]

private lemma range_snoc {α : Type*} {r : ℕ} (f : Fin r → α) (x : α) :
    Set.range (Fin.snoc f x) = insert x (Set.range f) := by
  ext y; simp only [Set.mem_range, Set.mem_insert_iff]; constructor
  · rintro ⟨m, rfl⟩; exact Fin.lastCases (Or.inl (by simp)) (fun i ↦ Or.inr ⟨i, by simp⟩) m
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last r, by simp⟩
    · exact ⟨i.castSucc, by simp⟩

private lemma finrank_span_singleton_sup_eq {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (v : V) (U : Submodule F V) :
    Module.finrank F ↥((F ∙ v : Submodule F V) ⊔ U) =
      Module.finrank F U + @ite ℕ (v ∈ U) (Classical.propDecidable _) 0 1 := by
  classical
  by_cases hv : v ∈ U
  · have hsup : (F ∙ v : Submodule F V) ⊔ U = U :=
      sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    rw [hsup, show @ite ℕ (v ∈ U) (Classical.propDecidable _) 0 1 = 0 by simp [hv], add_zero]
  · have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ U.zero_mem)
    have hinf : (F ∙ v : Submodule F V) ⊓ U = ⊥ := by
      rw [eq_bot_iff]; intro w hw; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw.1
      by_cases hc : c = 0
      · simp [hc]
      · exfalso; exact hv (by rw [← inv_smul_smul₀ hc v]; exact U.smul_mem c⁻¹ hw.2)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ v : Submodule F V) U
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0, add_comm] at hdim
    rw [hdim, show @ite ℕ (v ∈ U) (Classical.propDecidable _) 0 1 = 1 by simp [hv]]

/-- Appending one column index `x` to a prefix `f` increases `prefixSpanDim` by `1` if
`G.col x` lies outside the current span and by `0` otherwise. -/
theorem prefixSpanDim_snoc {F κ ι : Type*} [Field F] [Finite κ] (G : Matrix κ ι F)
    {r : ℕ} (f : Fin r → ι) (x : ι) :
    prefixSpanDim G (r + 1) (Fin.snoc f x) =
      prefixSpanDim G r f +
        @ite ℕ (G.col x ∈ spanCols G (Set.range f)) (Classical.propDecidable _) 0 1 := by
  rw [prefixSpanDim_def, prefixSpanDim_def, range_snoc, spanCols_insert]
  exact finrank_span_singleton_sup_eq (G.col x) (spanCols G (Set.range f))

private noncomputable def expectedPrefixSpanDim {F κ ι : Type*} [Semiring F]
    [Fintype ι] (G : Matrix κ ι F) (r : ℕ) : ℝ :=
  (∑ f : Fin r → ι, (prefixSpanDim G r f : ℝ)) / (Fintype.card ι : ℝ) ^ r

private lemma expectedPrefixSpanDim_zero {F κ ι : Type*} [Field F] [Fintype ι]
    (G : Matrix κ ι F) : expectedPrefixSpanDim G 0 = 0 := by
  rw [expectedPrefixSpanDim, pow_zero, div_one, Finset.sum_eq_zero]; intro f _
  rw [prefixSpanDim_def, Set.range_eq_empty f, spanCols_empty, finrank_bot, Nat.cast_zero]

private lemma image_Iio_eq_range {α : Type*} (ω : ℕ → α) (r : ℕ) :
    ω '' Set.Iio r = Set.range (fun m : Fin r ↦ ω m.1) := by
  ext j; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
  exact ⟨fun ⟨m, hm, hmj⟩ ↦ ⟨⟨m, hm⟩, hmj⟩, fun ⟨m, hmj⟩ ↦ ⟨m.1, m.2, hmj⟩⟩

private lemma expectedPrefixSpanDim_succ_diff {F κ ι : Type*} [Field F] [Finite κ]
    [Fintype ι] [Nonempty ι] (G : Matrix κ ι F) (r : ℕ) :
    ∑ j : ι, probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ tauTilde G j ω} =
      (Fintype.card ι : ℝ) *
        (expectedPrefixSpanDim G (r + 1) - expectedPrefixSpanDim G r) := by
  classical
  let e : (Fin (r + 1) → ι) ≃ (Fin r → ι) × ι :=
    { toFun := fun g ↦ (Fin.init g, g (Fin.last r))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun g ↦ Fin.snoc_init_self g
      right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
  have hsum_step :
      ∑ g : Fin (r + 1) → ι, (prefixSpanDim G (r + 1) g : ℝ) =
        (Fintype.card ι : ℝ) * (∑ f : Fin r → ι, (prefixSpanDim G r f : ℝ)) +
          ∑ j : ι, (Nat.card {f : Fin r → ι // G.col j ∉ spanCols G (Set.range f)} : ℝ) := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hpt : ∀ (p : (Fin r → ι) × ι), (prefixSpanDim G (r + 1) (e.symm p) : ℝ) =
        (prefixSpanDim G r p.1 : ℝ) +
          if G.col p.2 ∈ spanCols G (Set.range p.1) then (0 : ℝ) else 1 := fun p ↦ by
      change (prefixSpanDim G (r + 1) (Fin.snoc p.1 p.2) : ℝ) = _
      rw [prefixSpanDim_snoc]; split_ifs <;> simp
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, add_right_inj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp
  have hn_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hpow_ne : (Fintype.card ι : ℝ) ^ r ≠ 0 := pow_ne_zero r hn_pos.ne'
  have hprob : ∀ j : ι,
      probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ tauTilde G j ω} =
        (Nat.card {f : Fin r → ι // G.col j ∉ spanCols G (Set.range f)} : ℝ) /
          (Fintype.card ι : ℝ) ^ r := fun j ↦ by
    have hset : {ω : ℕ → ι | ((r + 1 : ℕ) : ℕ∞) ≤ tauTilde G j ω} =
        {ω : ℕ → ι | (fun f : Fin r → ι ↦ G.col j ∉ spanCols G (Set.range f))
          (fun m : Fin r ↦ ω m.1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, tauTilde_def, recoveryTime_def]
      rw [← Set.mem_ofPred_eq (p := fun ω ↦ ((r + 1 : ℕ) : ℕ∞) ≤ _),
        succ_le_recoveryTimeSubspace_eq_prefix_event]
      simp [Submodule.span_singleton_le_iff_mem]
    rw [hset, probEvent_eq_card_div_pow r (fun f ↦ G.col j ∉ spanCols G (Set.range f))]
    simp_rw [Nat.card_eq_fintype_card]
  simp_rw [hprob, ← Finset.sum_div, expectedPrefixSpanDim, pow_succ']
  rw [hsum_step]; field_simp [hn_pos.ne', hpow_ne]; ring

private lemma tendsto_expectedPrefixSpanDim {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) :
    Tendsto (expectedPrefixSpanDim G) atTop (nhds (Module.finrank F C : ℝ)) := by
  classical
  let k : ℕ := Module.finrank F C
  have hdim_univ : Module.finrank F (spanCols G Set.univ) = k := by
    rw [finrank_spanCols_univ G, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  have hle_k : ∀ (R : ℕ) (f : Fin R → ι), prefixSpanDim G R f ≤ k := fun R f ↦ by
    rw [prefixSpanDim_def, ← hdim_univ]
    exact Submodule.finrank_mono (spanCols_mono G (Set.subset_univ _))
  have hlower : ∀ R : ℕ, expectedPrefixSpanDim G R ≤ (k : ℝ) := fun R ↦ by
    rw [expectedPrefixSpanDim, div_le_iff₀ (by positivity)]
    calc ∑ f : Fin R → ι, (prefixSpanDim G R f : ℝ)
        ≤ ∑ _f : Fin R → ι, (k : ℝ) := Finset.sum_le_sum fun f _ ↦ by exact_mod_cast hle_k R f
      _ = (k : ℝ) * (Fintype.card ι : ℝ) ^ R := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, mul_comm, Nat.cast_pow]
  have hupper : ∀ R : ℕ, (k : ℝ) - expectedPrefixSpanDim G R ≤
      (k : ℝ) * ((Fintype.card ι : ℝ) *
        (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) ^ R) := fun R ↦ by
    have hpow_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ R := by positivity
    have hdiff : (k : ℝ) - expectedPrefixSpanDim G R =
        (∑ f : Fin R → ι, ((k : ℝ) - (prefixSpanDim G R f : ℝ))) /
          (Fintype.card ι : ℝ) ^ R := by
      rw [expectedPrefixSpanDim, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sub_div,
        mul_div_cancel_left₀ _ hpow_pos.ne']
    have hsum_le : ∑ f : Fin R → ι, ((k : ℝ) - (prefixSpanDim G R f : ℝ)) ≤
        (k : ℝ) * (Nat.card {f : Fin R → ι // Set.range f ≠ Set.univ} : ℝ) := by
      calc ∑ f : Fin R → ι, ((k : ℝ) - (prefixSpanDim G R f : ℝ))
          ≤ ∑ f : Fin R → ι, (if Set.range f ≠ Set.univ then (k : ℝ) else 0) :=
            Finset.sum_le_sum fun f _ ↦ by
              by_cases hf : Set.range f = Set.univ
              · have hpf : prefixSpanDim G R f = k := by rw [prefixSpanDim_def, hf, hdim_univ]
                simp [hf, hpf]
              · simp [hf]
        _ = (k : ℝ) * (Nat.card {f : Fin R → ι // Set.range f ≠ Set.univ} : ℝ) := by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
                Nat.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ ↦ by split_ifs <;> simp
    have hprob_miss :
        (Nat.card {f : Fin R → ι // Set.range f ≠ Set.univ} : ℝ) / (Nat.card ι : ℝ) ^ R ≤
          (Fintype.card ι : ℝ) * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) ^ R := by
      rw [← probEvent_eq_card_div_pow R (fun f : Fin R → ι ↦ Set.range f ≠ Set.univ)]
      refine (probEvent_mono (F := ⋃ j : ι, {ω : ℕ → ι | ∀ m < R, ω m ≠ j}) fun ω hω ↦ ?_).trans
        ((probEvent_iUnion_fintype_le _).trans_eq ?_)
      · rw [Set.mem_ofPred_eq] at hω
        obtain ⟨j, hj⟩ : ∃ j : ι, j ∉ Set.range (fun m : Fin R ↦ ω m.1) := by
          by_contra hall; push Not at hall
          exact hω (Set.eq_univ_iff_forall.mpr hall)
        exact Set.mem_iUnion.mpr ⟨j, fun m hm heq ↦ hj ⟨⟨m, hm⟩, heq⟩⟩
      · simp only [probEvent_prefix_complement_le, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Nat.card_eq_fintype_card]
    calc (k : ℝ) - expectedPrefixSpanDim G R
        ≤ ((k : ℝ) * (Nat.card {f : Fin R → ι // Set.range f ≠ Set.univ} : ℝ)) /
            (Fintype.card ι : ℝ) ^ R := hdiff ▸ div_le_div_of_nonneg_right hsum_le hpow_pos.le
      _ = (k : ℝ) * ((Nat.card {f : Fin R → ι // Set.range f ≠ Set.univ} : ℝ) /
            (Nat.card ι : ℝ) ^ R) := by rw [mul_div_assoc, Nat.card_eq_fintype_card (α := ι)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hprob_miss (Nat.cast_nonneg k)
  have hbound : Tendsto (fun R : ℕ ↦ (k : ℝ) - (k : ℝ) * ((Fintype.card ι : ℝ) *
      (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) ^ R)) atTop (nhds (k : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hq0 : 0 ≤ ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) :=
      div_nonneg (sub_nonneg.mpr hn1) (by positivity)
    have hq1 : ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    simpa using tendsto_const_nhds.sub (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul
      (Fintype.card ι : ℝ)).const_mul (k : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hbound tendsto_const_nhds
    (fun R ↦ by linarith [hupper R]) hlower

/-- **Average random access expectation theorem**: for every generator matrix `G` of a linear
code `C`, `∑ j, expTauTilde G j = (finrank F C) * |ι|`. -/
theorem sum_expTauTilde_eq_finrank_mul_card {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) :
    ∑ j : ι, expTauTilde G j = (Module.finrank F C : ℝ) * (Nat.card ι : ℝ) := by
  have hLHS : Tendsto
      (fun R : ℕ ↦ ∑ j : ι, ∑ r ∈ Finset.range R,
        probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ tauTilde G j ω})
      atTop (nhds (∑ j : ι, expTauTilde G j)) := by
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hW : F ∙ G.col j ≤ spanCols G Set.univ :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (col_mem_spanCols G (Set.mem_univ j))
    have hsum := summable_probEvent_succ_le_recoveryTimeSubspace hW
    simp_rw [tauTilde_def, recoveryTime_def]
    rw [expTauTilde_def, expRecoveryTime_def, expRecoveryTimeSubspace_eq_tsum hW]
    exact hsum.hasSum.tendsto_sum_nat
  have hRHS : Tendsto
      (fun R : ℕ ↦ (Fintype.card ι : ℝ) * expectedPrefixSpanDim G R)
      atTop (nhds ((Module.finrank F C : ℝ) * (Nat.card ι : ℝ))) := by
    rw [Nat.card_eq_fintype_card, mul_comm]
    exact (tendsto_expectedPrefixSpanDim hG).const_mul (Fintype.card ι : ℝ)
  have heq : ∀ R : ℕ,
      (∑ j : ι, ∑ r ∈ Finset.range R,
        probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ tauTilde G j ω}) =
        (Fintype.card ι : ℝ) * expectedPrefixSpanDim G R := fun R ↦ by
    rw [Finset.sum_comm]
    simp_rw [expectedPrefixSpanDim_succ_diff, ← Finset.mul_sum,
      Finset.sum_range_sub (fun r ↦ expectedPrefixSpanDim G r), expectedPrefixSpanDim_zero,
      sub_zero]
  exact tendsto_nhds_unique (hLHS.congr heq) hRHS

/-- Average random access expectation identity specialized to `canonicalGeneratorMatrix C`. -/
theorem sum_expTauTilde_canonicalGeneratorMatrix {F ι : Type*} [Field F] [Fintype ι]
    [Nonempty ι] (C : TauCeti.LinearCode F ι) :
    ∑ j : ι, expTauTilde (canonicalGeneratorMatrix C) j =
      (Module.finrank F C : ℝ) * (Nat.card ι : ℝ) :=
  sum_expTauTilde_eq_finrank_mul_card (canonicalGeneratorMatrix_isGeneratorMatrix C)

/-- Column span of `G` generated by all samples occurring strictly before time `t : ℕ∞`. -/
def spanColsAt {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ω : ℕ → ι) (t : ℕ∞) :
    Submodule F (κ → F) :=
  spanCols G {j : ι | ∃ m : ℕ, (m : ℕ∞) < t ∧ ω m = j}

/-- Definitional expansion of `spanColsAt`. -/
theorem spanColsAt_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ω : ℕ → ι) (t : ℕ∞) :
    spanColsAt G ω t = spanCols G {j : ι | ∃ m : ℕ, (m : ℕ∞) < t ∧ ω m = j} := by rw [spanColsAt]

@[simp]
theorem spanColsAt_coe {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ω : ℕ → ι) (r : ℕ) :
    spanColsAt G ω (r : ℕ∞) = spanCols G (ω '' Set.Iio r) := by
  rw [spanColsAt_def]; congr 1; ext j; simp [Nat.cast_lt]

@[simp]
theorem spanColsAt_zero {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ω : ℕ → ι) :
    spanColsAt G ω 0 = ⊥ := by rw [← Nat.cast_zero, spanColsAt_coe]; simp

theorem spanColsAt_mono {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ω : ℕ → ι)
    {t₁ t₂ : ℕ∞} (ht : t₁ ≤ t₂) : spanColsAt G ω t₁ ≤ spanColsAt G ω t₂ := by
  rw [spanColsAt_def, spanColsAt_def]
  exact spanCols_mono G fun j ⟨m, hm, hmj⟩ ↦ ⟨m, lt_of_lt_of_le hm ht, hmj⟩

/-- `T_i(G)(ω)`: first draw time at which the span of sampled columns has dimension `≥ i`. -/
noncomputable def indepHittingTime {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : ℕ)
    (ω : ℕ → ι) : ℕ∞ :=
  sInf ((↑) '' {r : ℕ | i ≤ Module.finrank F (spanCols G (ω '' Set.Iio r))})

/-- Definitional expansion of `indepHittingTime`. -/
theorem indepHittingTime_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : ℕ)
    (ω : ℕ → ι) :
    indepHittingTime G i ω =
      sInf ((↑) '' {r : ℕ | i ≤ Module.finrank F (spanCols G (ω '' Set.Iio r))}) := by
  rw [indepHittingTime]

@[simp]
theorem indepHittingTime_zero {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ω : ℕ → ι) :
    indepHittingTime G 0 ω = 0 := by
  rw [indepHittingTime_def]; exact le_antisymm (sInf_le ⟨0, Nat.zero_le _, rfl⟩) bot_le

theorem indepHittingTime_mono {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ω : ℕ → ι) :
    Monotone (fun i ↦ indepHittingTime G i ω) := by
  intro i₁ i₂ hi; dsimp only; rw [indepHittingTime_def, indepHittingTime_def]
  exact sInf_le_sInf fun _ ⟨r, hr, hr_eq⟩ ↦ ⟨r, hi.trans hr, hr_eq⟩

/-- `t_ℓ(G)(ω)`: incremental number of draws between reaching dimension `ℓ - 1` and `ℓ`. -/
noncomputable def stepHittingTime {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ℓ : ℕ)
    (ω : ℕ → ι) : ℕ∞ :=
  indepHittingTime G ℓ ω - indepHittingTime G (ℓ - 1) ω

/-- Definitional expansion of `stepHittingTime`. -/
theorem stepHittingTime_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ℓ : ℕ) (ω : ℕ → ι) :
    stepHittingTime G ℓ ω = indepHittingTime G ℓ ω - indepHittingTime G (ℓ - 1) ω := by
  rw [stepHittingTime]

theorem sum_stepHittingTime_eq_indepHittingTime {F κ ι : Type*} [Semiring F]
    (G : Matrix κ ι F) (i : ℕ) (ω : ℕ → ι) :
    ∑ ℓ ∈ Finset.Icc 1 i, stepHittingTime G ℓ ω = indepHittingTime G i ω := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, add_comm, stepHittingTime_def, Nat.add_sub_cancel]
    exact add_tsub_cancel_of_le (indepHittingTime_mono G ω (Nat.le_succ i))

/-- Expectation `E[t_ℓ(G)]` of the `ℓ`-th incremental hitting time under `iidUniformMeasure`. -/
noncomputable def expStepHittingTime {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (ℓ : ℕ) : ℝ :=
  ENNReal.toReal (@lintegral (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι)
    fun ω ↦ (stepHittingTime G ℓ ω : ℝ≥0∞))

/-- Definitional expansion of `expStepHittingTime`. -/
theorem expStepHittingTime_def {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (ℓ : ℕ) :
    expStepHittingTime G ℓ =
      ENNReal.toReal (@lintegral (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι)
        fun ω ↦ (stepHittingTime G ℓ ω : ℝ≥0∞)) := by rw [expStepHittingTime]

/-- `δ_i(G)(ω)`: number of columns newly recovered upon reaching dimension `i`. -/
noncomputable def deltaStep {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : ℕ)
    (ω : ℕ → ι) : ℕ :=
  Nat.card {j : ι | G.col j ∈ spanColsAt G ω (indepHittingTime G i ω) ∧
    G.col j ∉ spanColsAt G ω (indepHittingTime G (i - 1) ω)}

/-- Definitional expansion of `deltaStep`. -/
theorem deltaStep_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (i : ℕ) (ω : ℕ → ι) :
    deltaStep G i ω = Nat.card {j : ι | G.col j ∈ spanColsAt G ω (indepHittingTime G i ω) ∧
      G.col j ∉ spanColsAt G ω (indepHittingTime G (i - 1) ω)} := by rw [deltaStep]

/-- `Δ_ℓ(G)(ω)`: cumulative count `∑_{i=1}^{ℓ-1} δ_i(G)(ω)` of columns recovered in the first
`ℓ - 1` independent stages. -/
noncomputable def cumRecovered {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ℓ : ℕ)
    (ω : ℕ → ι) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (ℓ - 1), deltaStep G i ω

/-- Definitional expansion of `cumRecovered`. -/
theorem cumRecovered_def {F κ ι : Type*} [Semiring F] (G : Matrix κ ι F) (ℓ : ℕ) (ω : ℕ → ι) :
    cumRecovered G ℓ ω = ∑ i ∈ Finset.Icc 1 (ℓ - 1), deltaStep G i ω := by rw [cumRecovered]

private lemma spanDim_Iio_succ {F κ ι : Type*} [Field F] [Finite κ] (G : Matrix κ ι F)
    (ω : ℕ → ι) (r : ℕ) :
    Module.finrank F (spanCols G (ω '' Set.Iio (r + 1))) =
      Module.finrank F (spanCols G (ω '' Set.Iio r)) +
        @ite ℕ (G.col (ω r) ∈ spanCols G (ω '' Set.Iio r)) (Classical.propDecidable _) 0 1 := by
  have himg : ω '' Set.Iio (r + 1) = insert (ω r) (ω '' Set.Iio r) := by
    ext j; simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]; constructor
    · rintro ⟨m, hm, rfl⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hm).elim
        (fun h ↦ Or.inr ⟨m, h, rfl⟩) (fun h ↦ Or.inl (h ▸ rfl))
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨r, Nat.lt_succ_self r, rfl⟩
      · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
  rw [himg, spanCols_insert]
  exact finrank_span_singleton_sup_eq (G.col (ω r)) (spanCols G (ω '' Set.Iio r))

private lemma exists_Iio_eq_univ_of_surj {ι : Type*} [Finite ι] {ω : ℕ → ι}
    (hcov : ∀ j : ι, ∃ m : ℕ, ω m = j) : ∃ R : ℕ, ω '' Set.Iio R = Set.univ := by
  cases nonempty_fintype ι; choose m hm using hcov
  refine ⟨Finset.univ.sup (fun j ↦ m j + 1), Set.eq_univ_iff_forall.mpr fun j ↦ ?_⟩
  exact ⟨m j, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun j ↦ m j + 1) (Finset.mem_univ j)), hm j⟩

private lemma indepHittingTime_spec_of_cov {F κ ι : Type*} [Field F] [Fintype κ] [Finite ι]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    {ω : ℕ → ι} (hcov : ∀ j : ι, ∃ m : ℕ, ω m = j) {i : ℕ}
    (hi : i ≤ Module.finrank F C) :
    ∃ t : ℕ, indepHittingTime G i ω = (t : ℕ∞) ∧
      Module.finrank F (spanCols G (ω '' Set.Iio t)) = i ∧
      ∀ r < t, Module.finrank F (spanCols G (ω '' Set.Iio r)) < i := by
  obtain ⟨R, hR⟩ := exists_Iio_eq_univ_of_surj hcov
  let d : ℕ → ℕ := fun r ↦ Module.finrank F (spanCols G (ω '' Set.Iio r))
  have hd_univ : d R = Module.finrank F C := by
    dsimp only [d]
    rw [hR, finrank_spanCols_univ G, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  have hd_nonempty : {r : ℕ | i ≤ d r}.Nonempty := ⟨R, by change i ≤ d R; omega⟩
  obtain ⟨t, ht_le, hteq⟩ := csInf_mem (hd_nonempty.image (Nat.cast : ℕ → ℕ∞))
  have ht_inf : indepHittingTime G i ω = (t : ℕ∞) := by rw [indepHittingTime_def]; exact hteq.symm
  have hlt : ∀ r < t, d r < i := fun r hr ↦ by
    by_contra hnot; push Not at hnot
    have hle : (t : ℕ∞) ≤ (r : ℕ∞) := by
      rw [← ht_inf, indepHittingTime_def]; exact sInf_le ⟨r, hnot, rfl⟩
    have htr := Nat.cast_le.mp hle; omega
  have hdt : d t = i := by
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · have ht0 : t = 0 := Nat.cast_injective (ht_inf ▸ indepHittingTime_zero G ω)
      subst ht0; simp [d]
    · have htpos : 0 < t := by
        by_contra h0; obtain rfl : t = 0 := by omega
        have hd0 : d 0 = 0 := by simp [d]
        change i ≤ d 0 at ht_le; omega
      have hprev : d (t - 1) < i := hlt (t - 1) (Nat.sub_lt htpos zero_lt_one)
      have hstep : d t ≤ d (t - 1) + 1 := by
        have hstep' := spanDim_Iio_succ G ω (t - 1)
        rw [Nat.sub_add_cancel htpos] at hstep'
        change d t = d (t - 1) + _ at hstep'
        by_cases hmem : G.col (ω (t - 1)) ∈ spanCols G (ω '' Set.Iio (t - 1)) <;>
          simp [hmem] at hstep' <;> omega
      change i ≤ d t at ht_le; omega
  exact ⟨t, ht_inf, hdt, hlt⟩

private lemma spanCols_Iio_eq_of_finrank_eq {F κ ι : Type*} [Field F] [Finite κ]
    (G : Matrix κ ι F) (ω : ℕ → ι) {a b : ℕ} (hab : a ≤ b)
    (hdim : Module.finrank F (spanCols G (ω '' Set.Iio b)) =
      Module.finrank F (spanCols G (ω '' Set.Iio a))) :
    spanCols G (ω '' Set.Iio b) = spanCols G (ω '' Set.Iio a) :=
  (Submodule.eq_of_le_of_finrank_eq
    (spanCols_mono G (Set.image_mono (Set.Iio_subset_Iio hab))) hdim.symm).symm

private noncomputable def deltaFinset {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (ω : ℕ → ι) (i : ℕ) : Finset ι :=
  @Finset.filter ι (fun j : ι ↦
    G.col j ∈ spanColsAt G ω (indepHittingTime G i ω) ∧
    G.col j ∉ spanColsAt G ω (indepHittingTime G (i - 1) ω)) (Classical.decPred _) Finset.univ

private lemma mem_deltaFinset_iff {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (ω : ℕ → ι) (i : ℕ) (j : ι) :
    j ∈ deltaFinset G ω i ↔
      G.col j ∈ spanColsAt G ω (indepHittingTime G i ω) ∧
      G.col j ∉ spanColsAt G ω (indepHittingTime G (i - 1) ω) := by
  simp [deltaFinset]

private noncomputable def nonzeroColsFinset {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) : Finset ι :=
  @Finset.filter ι (fun j : ι ↦ G.col j ≠ 0) (Classical.decPred _) Finset.univ

private lemma mem_nonzeroColsFinset_iff {F κ ι : Type*} [Semiring F] [Fintype ι]
    (G : Matrix κ ι F) (j : ι) : j ∈ nonzeroColsFinset G ↔ G.col j ≠ 0 := by
  simp [nonzeroColsFinset]

private lemma deltaFinset_spec {F κ ι : Type*} [Field F] [Fintype κ] [Fintype ι]
    [DecidableEq ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) {ω : ℕ → ι} (hcov : ∀ j : ι, ∃ m : ℕ, ω m = j) :
    let k := Module.finrank F C
    ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint (deltaFinset G ω) ∧
    (∀ i : ℕ, (deltaFinset G ω i).card = deltaStep G i ω) ∧
    nonzeroColsFinset G = (Finset.Icc 1 k).biUnion (deltaFinset G ω) ∧
    (∀ i ∈ Finset.Icc 1 k, ∀ j ∈ deltaFinset G ω i,
      tauTilde G j ω = indepHittingTime G i ω) := by
  classical
  let k : ℕ := Module.finrank F C
  choose t ht_inf ht_dim ht_lt using fun (i : ℕ) (hi : i ≤ k) ↦
    indepHittingTime_spec_of_cov hG hcov hi
  have hspan_top : spanColsAt G ω (indepHittingTime G k ω) = spanCols G Set.univ := by
    rw [ht_inf k le_rfl, spanColsAt_coe]
    refine Submodule.eq_of_le_of_finrank_eq (spanCols_mono G (Set.subset_univ _)) ?_
    rw [ht_dim k le_rfl, finrank_spanCols_univ G,
      (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  have hdisj : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ).PairwiseDisjoint (deltaFinset G ω) := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
    have hm₁ := (mem_deltaFinset_iff G ω i₁ j).mp hj₁
    have hm₂ := (mem_deltaFinset_iff G ω i₂ j).mp hj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hm₂.2 (spanColsAt_mono G ω (indepHittingTime_mono G ω (by omega)) hm₁.1)
    · exact hm₁.2 (spanColsAt_mono G ω (indepHittingTime_mono G ω (by omega)) hm₂.1)
  have hcard : ∀ i : ℕ, (deltaFinset G ω i).card = deltaStep G i ω := fun i ↦ by
    rw [deltaStep_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext j; simp [mem_deltaFinset_iff]
  have hnz : nonzeroColsFinset G = (Finset.Icc 1 k).biUnion (deltaFinset G ω) := by
    ext j
    simp only [mem_nonzeroColsFinset_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_deltaFinset_iff]
    constructor
    · intro hj0
      have hj_univ : G.col j ∈ spanColsAt G ω (indepHittingTime G k ω) :=
        hspan_top ▸ col_mem_spanCols G (Set.mem_univ j)
      have hk_pos : 1 ≤ k := by
        by_contra hk0; have hk0' : k = 0 := by omega
        rw [hk0', indepHittingTime_zero, spanColsAt_zero, Submodule.mem_bot] at hj_univ
        exact hj0 hj_univ
      have hex_m : ∃ i, 1 ≤ i ∧ G.col j ∈ spanColsAt G ω (indepHittingTime G i ω) :=
        ⟨k, hk_pos, hj_univ⟩
      have hi₀_spec := Nat.find_spec hex_m
      refine ⟨Nat.find hex_m, ⟨hi₀_spec.1, Nat.find_min' hex_m ⟨hk_pos, hj_univ⟩⟩, hi₀_spec.2, ?_⟩
      rcases Nat.eq_or_lt_of_le hi₀_spec.1 with h1 | hlt1
      · rw [← h1, Nat.sub_self, indepHittingTime_zero, spanColsAt_zero, Submodule.mem_bot]
        exact hj0
      · exact fun hprev ↦
          Nat.find_min hex_m (Nat.sub_lt hi₀_spec.1 zero_lt_one) ⟨by omega, hprev⟩
    · rintro ⟨i, -, -, hj2⟩ hj0
      exact hj2 (hj0 ▸ (spanColsAt G ω (indepHittingTime G (i - 1) ω)).zero_mem)
  have htau : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ deltaFinset G ω i,
      tauTilde G j ω = indepHittingTime G i ω := by
    intro i hi j hj
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    have hjm := (mem_deltaFinset_iff G ω i j).mp hj
    have hm1 : G.col j ∈ spanCols G (ω '' Set.Iio (t i hik)) := by
      simpa [ht_inf i hik] using hjm.1
    have hm2 : G.col j ∉ spanCols G (ω '' Set.Iio (t (i - 1) (by omega))) := by
      simpa [ht_inf (i - 1) (by omega)] using hjm.2
    rw [ht_inf i hik]
    refine le_antisymm ?_ ?_
    · rw [tauTilde_def, recoveryTime_def, recoveryTimeSubspace_le_coe_iff,
        Submodule.span_singleton_le_iff_mem]
      exact hm1
    · by_contra hlt; rw [not_le] at hlt
      obtain ⟨r, hrt, hreq⟩ : ∃ r : ℕ, r < t i hik ∧ tauTilde G j ω = (r : ℕ∞) := by
        cases hval : tauTilde G j ω with
        | top => simp [hval] at hlt
        | coe r => rw [hval, Nat.cast_lt] at hlt; exact ⟨r, hlt, rfl⟩
      have hrec_r : G.col j ∈ spanCols G (ω '' Set.Iio r) := by
        rw [← Submodule.span_singleton_le_iff_mem, ← recoveryTimeSubspace_le_coe_iff,
          ← recoveryTime_def, ← tauTilde_def, hreq]
      rcases le_or_gt r (t (i - 1) (by omega)) with hle | hgt
      · exact hm2 (spanCols_mono G (Set.image_mono (Set.Iio_subset_Iio hle)) hrec_r)
      · have hd_le := ht_lt i hik r hrt
        have hd_ge : i - 1 ≤ Module.finrank F (spanCols G (ω '' Set.Iio r)) := by
          rw [← ht_dim (i - 1) (by omega)]
          exact Submodule.finrank_mono
            (spanCols_mono G (Set.image_mono (Set.Iio_subset_Iio hgt.le)))
        have hdim_eq : Module.finrank F (spanCols G (ω '' Set.Iio r)) =
            Module.finrank F (spanCols G (ω '' Set.Iio (t (i - 1) (by omega)))) := by
          rw [ht_dim (i - 1) (by omega)]; omega
        rw [spanCols_Iio_eq_of_finrank_eq G ω hgt.le hdim_eq] at hrec_r; exact hm2 hrec_r
  exact ⟨hdisj, hcard, hnz, htau⟩

/-- Deterministic trajectory decomposition `\eqref{eq:rewrite}`: for any covering sequence `ω`,
`∑ j, τ̃_j(G)(ω) = ∑ i=1^k δ_i(G)(ω) * T_i(G)(ω) = ∑ i=1^k δ_i(G)(ω) * ∑ ℓ=1^i t_ℓ(G)(ω)`. -/
theorem sum_tauTilde_eq_sum_delta_mul_hittingTime {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) {ω : ℕ → ι} (hcov : ∀ j : ι, ∃ m : ℕ, ω m = j) :
    ∑ j : ι, tauTilde G j ω =
        ∑ i ∈ Finset.Icc 1 (Module.finrank F C),
          (deltaStep G i ω : ℕ∞) * indepHittingTime G i ω ∧
      ∑ i ∈ Finset.Icc 1 (Module.finrank F C),
          (deltaStep G i ω : ℕ∞) * indepHittingTime G i ω =
        ∑ i ∈ Finset.Icc 1 (Module.finrank F C),
          (deltaStep G i ω : ℕ∞) * ∑ ℓ ∈ Finset.Icc 1 i, stepHittingTime G ℓ ω := by
  classical
  obtain ⟨hdisj, hcard, hnz, htau⟩ := deltaFinset_spec hG hcov
  have htau_zero : ∀ j : ι, G.col j = 0 → tauTilde G j ω = 0 := fun j hj ↦ by
    refine le_antisymm ?_ bot_le
    rw [← Nat.cast_zero, tauTilde_def, recoveryTime_def, recoveryTimeSubspace_le_coe_iff,
      Submodule.span_singleton_le_iff_mem, hj]
    exact (spanCols G (ω '' Set.Iio 0)).zero_mem
  refine ⟨?_, Finset.sum_congr rfl fun i _ ↦ by rw [sum_stepHittingTime_eq_indepHittingTime]⟩
  have hsplit : ∑ j : ι, tauTilde G j ω = ∑ j ∈ nonzeroColsFinset G, tauTilde G j ω := by
    symm
    refine Finset.sum_subset (by simp [nonzeroColsFinset]) fun j _ hj ↦ ?_
    rw [mem_nonzeroColsFinset_iff, not_not] at hj; exact htau_zero j hj
  rw [hsplit, hnz, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_congr rfl (htau i hi), Finset.sum_const, nsmul_eq_mul, hcard i]

/-- When `G` has no zero columns and `ω` covers every coordinate, the `deltaStep` counts sum
to `Fintype.card ι`. -/
theorem sum_deltaStep_eq_card_of_col_ne_zero {F κ ι : Type*} [Field F] [Fintype κ]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) {ω : ℕ → ι} (hcov : ∀ j : ι, ∃ m : ℕ, ω m = j)
    (hcol : ∀ j : ι, G.col j ≠ 0) :
    ∑ i ∈ Finset.Icc 1 (Module.finrank F C), deltaStep G i ω = Fintype.card ι := by
  classical
  obtain ⟨hdisj, hcard, hnz, -⟩ := deltaFinset_spec hG hcov
  have huniv : Finset.univ = (Finset.Icc 1 (Module.finrank F C)).biUnion (deltaFinset G ω) := by
    rw [← hnz]; ext j; simp [mem_nonzeroColsFinset_iff, hcol j]
  calc ∑ i ∈ Finset.Icc 1 (Module.finrank F C), deltaStep G i ω
      = ∑ i ∈ Finset.Icc 1 (Module.finrank F C), (deltaFinset G ω i).card :=
        Finset.sum_congr rfl fun i _ ↦ (hcard i).symm
    _ = ((Finset.Icc 1 (Module.finrank F C)).biUnion (deltaFinset G ω)).card :=
        (Finset.card_biUnion hdisj).symm
    _ = Fintype.card ι := by rw [← huniv, Finset.card_univ]

end AverageExpectationTheorem

section BinarySimplexFourExample

private noncomputable def binarySimplex4GenMatrix :
    Matrix (Fin 4) (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2) :=
  Matrix.of fun a p ↦ p.rep a

private lemma isGeneratorMatrix_binarySimplex4GenMatrix :
    (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix
      binarySimplex4GenMatrix := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  constructor
  · intro w hw
    rw [TauCeti.mem_simplexCode] at hw; obtain ⟨φ, rfl⟩ := hw
    refine ⟨fun a ↦ φ (Pi.single a (1 : ZMod 2)), ?_⟩
    ext p
    have hrep : p.rep = ∑ a : Fin 4, p.rep a • Pi.single a (1 : ZMod 2) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [Matrix.vecMul_eq_sum, TauCeti.projectiveEvalLinearMap_apply]
    conv_rhs => rw [hrep, map_sum]
    simp [binarySimplex4GenMatrix, mul_comm]
  · intro c
    rw [TauCeti.mem_simplexCode]
    let φ : Module.Dual (ZMod 2) (Fin 4 → ZMod 2) :=
      { toFun := fun v ↦ ∑ a : Fin 4, c a * v a
        map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring }
    exact ⟨φ, funext fun p ↦ by
      rw [TauCeti.projectiveEvalLinearMap_apply, Matrix.vecMul_eq_sum]; rfl⟩

private lemma finrank_spanCols_eq_of_isGeneratorMatrix {F κ₁ κ₂ ι : Type*} [Field F]
    [Fintype κ₁] [Fintype κ₂] [Finite ι] {C : TauCeti.LinearCode F ι}
    {G : Matrix κ₁ ι F} {G' : Matrix κ₂ ι F}
    (hG : C.IsGeneratorMatrix G) (hG' : C.IsGeneratorMatrix G') (S : Set ι) :
    Module.finrank F (spanCols G S) = Module.finrank F (spanCols G' S) := by
  classical
  cases nonempty_fintype ι
  let T : Finset ι := Finset.univ.filter (· ∈ S)
  have hTS : (T : Set ι) = S := by ext j; simp [T]
  rw [← hTS]
  induction T using Finset.induction_on with
  | empty => rw [Finset.coe_empty, spanCols_empty, spanCols_empty, finrank_bot, finrank_bot]
  | @insert x T hx ih =>
    rw [Finset.coe_insert, spanCols_insert, spanCols_insert,
      finrank_span_singleton_sup_eq, finrank_span_singleton_sup_eq, ih]
    congr 1
    by_cases hmem : G.col x ∈ spanCols G (T : Set ι)
    · have hmem' := (col_mem_spanCols_iff_of_isGeneratorMatrix hG hG' x (T : Set ι)).mp hmem
      simp [hmem, hmem']
    · have hmem' : G'.col x ∉ spanCols G' (T : Set ι) := fun h ↦
        hmem ((col_mem_spanCols_iff_of_isGeneratorMatrix hG hG' x (T : Set ι)).mpr h)
      simp [hmem, hmem']

private lemma card_col_mem_spanCols_binarySimplex4 {κ : Type*} [Fintype κ]
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix G)
    (S : Set (Projectivization (ZMod 2) (Fin 4 → ZMod 2))) :
    Nat.card {p : Projectivization (ZMod 2) (Fin 4 → ZMod 2) // G.col p ∈ spanCols G S} =
      2 ^ Module.finrank (ZMod 2) (spanCols G S) - 1 := by
  classical
  let ι := Projectivization (ZMod 2) (Fin 4 → ZMod 2)
  let _ : Fintype ι := Fintype.ofFinite ι
  let G₀ := binarySimplex4GenMatrix
  have hG₀ := isGeneratorMatrix_binarySimplex4GenMatrix
  let U := spanCols G₀ S
  have hmem : ∀ p : ι, G.col p ∈ spanCols G S ↔ p.rep ∈ U := fun p ↦ by
    rw [col_mem_spanCols_iff_of_isGeneratorMatrix hG hG₀ p S]; rfl
  have hdim : Module.finrank (ZMod 2) (spanCols G S) = Module.finrank (ZMod 2) U :=
    finrank_spanCols_eq_of_isGeneratorMatrix hG hG₀ S
  have hrep_mk : ∀ (v : U) (hv : v ≠ 0),
      (Projectivization.mk (ZMod 2) v.1 (fun h0 ↦ hv (Subtype.ext h0))).rep = v.1 :=
    fun v hv ↦ by
      obtain ⟨a, ha⟩ :=
        Projectivization.exists_smul_eq_mk_rep (ZMod 2) v.1 (fun h0 ↦ hv (Subtype.ext h0))
      simpa [Subsingleton.elim a 1] using ha.symm
  let φ : {p : ι // G.col p ∈ spanCols G S} ≃ {v : U // v ≠ 0} :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨⟨p.rep, (hmem p).mp hp⟩, fun h0 ↦
        p.rep_ne_zero (congrArg Subtype.val h0)⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨Projectivization.mk (ZMod 2) v.1 (fun h0 ↦ hv (Subtype.ext h0)), by
          rw [hmem, hrep_mk v hv]; exact v.2⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (Projectivization.mk_rep p)
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Subtype.ext (hrep_mk v hv)) }
  have hzero : Fintype.card {v : U // v = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨v, hv⟩ ↦ Subtype.ext hv⟩
  rw [Nat.card_congr φ, hdim, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hzero,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_eq_fintype_card, ZMod.card]

/-- The projective space over `ZMod 2` of dimension `4` has cardinality `15`. -/
theorem card_projectivization_fin_four_zmod_two :
    Nat.card (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) = 15 := by
  rw [Nat.card_congr (TauCeti.nonzeroBitVecEquivProj 4).symm, TauCeti.natCard_nonzeroBitVec]
  decide

/-- The 4-dimensional binary simplex code has dimension `4`. -/
theorem finrank_binarySimplex4 :
    Module.finrank (ZMod 2) (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)) = 4 := by
  simp

/-- The sum of `expTauTilde` over all `15` coordinates of the 4-dimensional binary simplex code
equals `60`. -/
theorem expTauTilde_sum_binarySimplex4 :
    ∑' j : Projectivization (ZMod 2) (Fin 4 → ZMod 2),
      expTauTilde (canonicalGeneratorMatrix (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2))) j =
      60 := by
  let _ : Fintype (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) := Fintype.ofFinite _
  rw [tsum_fintype, sum_expTauTilde_canonicalGeneratorMatrix, finrank_binarySimplex4,
    card_projectivization_fin_four_zmod_two]
  norm_num

private lemma deltaStep_binarySimplex4_aux {κ : Type*} [Fintype κ]
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix G)
    {ω : ℕ → Projectivization (ZMod 2) (Fin 4 → ZMod 2)}
    (hcov : ∀ j : Projectivization (ZMod 2) (Fin 4 → ZMod 2), ∃ m : ℕ, ω m = j)
    {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    deltaStep G i ω = 2 ^ (i - 1) := by
  classical
  let ι := Projectivization (ZMod 2) (Fin 4 → ZMod 2)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hdim_C : Module.finrank (ZMod 2) (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)) = 4 :=
    finrank_binarySimplex4
  obtain ⟨ti, hti, hdim_i, _⟩ := indepHittingTime_spec_of_cov hG hcov (by omega : i ≤ _)
  obtain ⟨tp, htp, hdim_p, _⟩ := indepHittingTime_spec_of_cov hG hcov (by omega : i - 1 ≤ _)
  have hsub : spanCols G (ω '' Set.Iio tp) ≤ spanCols G (ω '' Set.Iio ti) := by
    have hle := indepHittingTime_mono G ω (Nat.sub_le i 1); dsimp only at hle
    rw [hti, htp, Nat.cast_le] at hle
    exact spanCols_mono G (Set.image_mono (Set.Iio_subset_Iio hle))
  let A : Finset ι := Finset.univ.filter fun j ↦ G.col j ∈ spanCols G (ω '' Set.Iio ti)
  let B : Finset ι := Finset.univ.filter fun j ↦ G.col j ∈ spanCols G (ω '' Set.Iio tp)
  have hBA : B ⊆ A := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub (Finset.mem_filter.mp hj).2⟩
  have hdelta_eq : deltaStep G i ω = (A \ B).card := by
    rw [deltaStep_def, hti, htp, spanColsAt_coe, spanColsAt_coe, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1; ext j; simp [A, B, Finset.mem_sdiff, Finset.mem_filter]
  have hA : A.card = 2 ^ i - 1 := by
    have hc := card_col_mem_spanCols_binarySimplex4 hG (ω '' Set.Iio ti)
    rwa [hdim_i, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  have hB : B.card = 2 ^ (i - 1) - 1 := by
    have hc := card_col_mem_spanCols_binarySimplex4 hG (ω '' Set.Iio tp)
    rwa [hdim_p, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  rw [hdelta_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA, hA, hB]
  have hpow1 : 1 ≤ 2 ^ (i - 1) := Nat.one_le_pow (i - 1) 2 (by decide)
  have hpow2 : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ, mul_two]
  omega

/-- For any generator matrix `G` of the 4-dimensional binary simplex code and any covering
sequence `ω`, `deltaStep G i ω` (`i = 1, 2, 3, 4`) equals `1, 2, 4, 8`. -/
theorem deltaStep_binarySimplex4 {κ : Type*} [Fintype κ]
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix G)
    {ω : ℕ → Projectivization (ZMod 2) (Fin 4 → ZMod 2)}
    (hcov : ∀ j : Projectivization (ZMod 2) (Fin 4 → ZMod 2), ∃ m : ℕ, ω m = j) :
    deltaStep G 1 ω = 1 ∧ deltaStep G 2 ω = 2 ∧ deltaStep G 3 ω = 4 ∧ deltaStep G 4 ω = 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [deltaStep_binarySimplex4_aux hG hcov (by decide) (by decide)]; norm_num

private lemma lintegral_enat_eq_tsum_local {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℕ∞) (hT : ∀ r : ℕ, MeasurableSet {ω : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω}) :
    ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ = ∑' r : ℕ, μ {ω : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω} := by
  have hpoint : ∀ ω : Ω, (T ω : ℝ≥0∞) =
      ∑' r : ℕ, ({ω' : Ω | ((r + 1 : ℕ) : ℕ∞) ≤ T ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω; cases h : T ω with
    | top =>
      have htop : ∀ r : ℕ, ((r + 1 : ℕ) : ℕ∞) ≤ (⊤ : ℕ∞) := fun _ ↦ le_top
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, htop, ite_true, ENat.toENNReal_top]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    | coe k =>
      have hk : ∀ r : ℕ, ((r + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) ↔ r ∈ Finset.range k := fun r ↦ by
        rw [Nat.cast_le, Finset.mem_range]; omega
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, hk]
      rw [tsum_eq_sum (s := Finset.range k)]
      · simp [Finset.filter_true_of_mem fun x hx ↦ Finset.mem_range.mp hx]
      · intro r hr; exact ite_eq_right hr
  rw [lintegral_congr hpoint,
    lintegral_tsum fun r ↦ (measurable_const.indicator (hT r)).aemeasurable]
  exact tsum_congr fun r ↦ lintegral_indicator_one (hT r)

private lemma indepHittingTime_eq_prefix_pred {F κ ι : Type*} [Field F]
    (G : Matrix κ ι F) (i r : ℕ) (ω : ℕ → ι) :
    indepHittingTime G i ω = (r : ℕ∞) ↔
      (i ≤ prefixSpanDim G r (fun m : Fin r ↦ ω m.1) ∧
        ∀ r' < r, ¬ (i ≤ Module.finrank F
          (spanCols G ((fun m : Fin r ↦ ω m.1) '' {m : Fin r | m.1 < r'})))) := by
  have himg_lt : ∀ r' < r,
      ω '' Set.Iio r' = (fun m : Fin r ↦ ω m.1) '' {m : Fin r | m.1 < r'} := fun r' hr' ↦ by
    ext j; simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, hm, hmj⟩ ↦ ⟨⟨m, hm.trans hr'⟩, hm, hmj⟩, fun ⟨m, hm, hmj⟩ ↦ ⟨m.1, hm, hmj⟩⟩
  rw [prefixSpanDim_def, ← image_Iio_eq_range]
  constructor
  · intro h
    have hne : {m : ℕ | i ≤ Module.finrank F (spanCols G (ω '' Set.Iio m))}.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [indepHittingTime_def, hemp, Set.image_empty, sInf_empty] at h; simp at h
    obtain ⟨m, hm, hmeq⟩ := csInf_mem (hne.image (Nat.cast : ℕ → ℕ∞))
    rw [← indepHittingTime_def, h] at hmeq; rw [Nat.cast_injective hmeq] at hm
    refine ⟨hm, fun r' hr' hbad ↦ ?_⟩
    rw [← himg_lt r' hr'] at hbad
    have hle : (r : ℕ∞) ≤ (r' : ℕ∞) := by
      rw [← h, indepHittingTime_def]; exact sInf_le ⟨r', hbad, rfl⟩
    have hrr' := Nat.cast_le.mp hle; omega
  · rintro ⟨hr, hlt⟩
    rw [indepHittingTime_def]
    refine le_antisymm (sInf_le ⟨r, hr, rfl⟩) (le_csInf (Set.Nonempty.image Nat.cast ⟨r, hr⟩) ?_)
    rintro _ ⟨r', hr', rfl⟩; rw [Nat.cast_le]; by_contra hcon; push Not at hcon
    change i ≤ Module.finrank F (spanCols G (ω '' Set.Iio r')) at hr'
    rw [himg_lt r' hcon] at hr'; exact hlt r' hcon hr'

private lemma succ_le_indepHittingTime_iff {F κ ι : Type*} [Field F] [Finite κ]
    (G : Matrix κ ι F) (i r : ℕ) (ω : ℕ → ι) :
    ((r + 1 : ℕ) : ℕ∞) ≤ indepHittingTime G i ω ↔
      ¬ (i ≤ prefixSpanDim G r (fun m : Fin r ↦ ω m.1)) := by
  rw [prefixSpanDim_def, ← image_Iio_eq_range]
  constructor
  · intro h hle
    have hbad : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) :=
      h.trans (by rw [indepHittingTime_def]; exact sInf_le ⟨r, hle, rfl⟩)
    rw [Nat.cast_le] at hbad; omega
  · intro hnot; by_contra hlt; rw [not_le] at hlt
    obtain ⟨m, hm, hmeq⟩ : ∃ m ≤ r, indepHittingTime G i ω = (m : ℕ∞) := by
      cases hval : indepHittingTime G i ω with
      | top => simp [hval] at hlt
      | coe m => rw [hval, Nat.cast_lt] at hlt; exact ⟨m, Nat.lt_succ_iff.mp hlt, rfl⟩
    have hne : {k : ℕ | i ≤ Module.finrank F (spanCols G (ω '' Set.Iio k))}.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [indepHittingTime_def, hemp, Set.image_empty, sInf_empty] at hmeq; simp at hmeq
    obtain ⟨k, hk, hkeq⟩ := csInf_mem (hne.image (Nat.cast : ℕ → ℕ∞))
    rw [← indepHittingTime_def, hmeq] at hkeq; rw [Nat.cast_injective hkeq] at hk
    exact hnot (hk.trans (Submodule.finrank_mono
      (spanCols_mono G (Set.image_mono (Set.Iio_subset_Iio hm)))))

private lemma iidUniformMeasure_univ (ι : Type*) [Finite ι] [Nonempty ι] :
    iidUniformMeasure ι Set.univ = 1 := by
  have h0 := probEvent_univ ι; rw [probEvent_def, Measure.real] at h0
  have hne : iidUniformMeasure ι Set.univ ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.toReal_top] at h0; exact zero_ne_one h0
  rw [← ENNReal.ofReal_toReal hne, h0, ENNReal.ofReal_one]

private lemma iidUniformMeasure_indepHittingTime_eq_top_zero {F κ ι : Type*} [Field F]
    [Fintype κ] [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) {i : ℕ} (hi : i ≤ Module.finrank F C) :
    iidUniformMeasure ι {ω : ℕ → ι | indepHittingTime G i ω = ⊤} = 0 := by
  cases nonempty_fintype ι
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have htop_sub : ∀ R : ℕ, {ω : ℕ → ι | indepHittingTime G i ω = ⊤} ⊆
      ⋃ j : ι, {ω : ℕ → ι | ∀ m < R, ω m ≠ j} := fun R ω hω ↦ by
    by_contra hmem
    rw [Set.mem_iUnion, not_exists] at hmem; simp only [Set.mem_ofPred_eq] at hmem
    push Not at hmem
    have huniv : ω '' Set.Iio R = Set.univ := by
      ext j; simp only [Set.mem_image, Set.mem_Iio, Set.mem_univ, iff_true]; exact hmem j
    have hdim : i ≤ Module.finrank F (spanCols G (ω '' Set.Iio R)) := by
      rw [huniv, finrank_spanCols_univ G, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
      exact hi
    have hle : indepHittingTime G i ω ≤ (R : ℕ∞) := by
      rw [indepHittingTime_def]; exact sInf_le ⟨R, hdim, rfl⟩
    rw [Set.mem_ofPred_eq] at hω; rw [hω] at hle
    exact not_le_of_gt (ENat.natCast_lt_top R) hle
  have hprob_zero : probEvent ι {ω : ℕ → ι | indepHittingTime G i ω = ⊤} = 0 := by
    refine le_antisymm ?_ (probEvent_nonneg _)
    have hle_R : ∀ R : ℕ, probEvent ι {ω : ℕ → ι | indepHittingTime G i ω = ⊤} ≤
        (Fintype.card ι : ℝ) * (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) ^ R := fun R ↦
      (probEvent_mono (htop_sub R)).trans ((probEvent_iUnion_fintype_le _).trans_eq (by
        simp only [probEvent_prefix_complement_le, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Nat.card_eq_fintype_card]))
    have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hq0 : 0 ≤ ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) :=
      div_nonneg (sub_nonneg.mpr hn1) (by positivity)
    have hq1 : ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hlim : Tendsto (fun R : ℕ ↦ (Fintype.card ι : ℝ) *
        (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) ^ R) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (Fintype.card ι : ℝ)
    exact ge_of_tendsto hlim (Eventually.of_forall hle_R)
  have hne : iidUniformMeasure ι {ω : ℕ → ι | indepHittingTime G i ω = ⊤} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq (iidUniformMeasure_univ ι))
  rw [probEvent_def, Measure.real] at hprob_zero
  rw [← ENNReal.ofReal_toReal hne, hprob_zero, ENNReal.ofReal_zero]

private lemma prefixSpanDim_eq_of_prefixPred {F κ ι : Type*} [Field F] [Finite κ]
    (G : Matrix κ ι F) {d r : ℕ} {f : Fin r → ι}
    (hf : d ≤ prefixSpanDim G r f ∧
      ∀ r' < r, ¬ d ≤ Module.finrank F (spanCols G (f '' {m : Fin r | m.1 < r'}))) :
    prefixSpanDim G r f = d := by
  rcases hf with ⟨hge, hlt⟩
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [prefixSpanDim_def, Set.range_eq_empty f, spanCols_empty, finrank_bot]
    · exact False.elim (hlt 0 hrpos (Nat.zero_le _))
  · have hrpos : 0 < r := by
      by_contra hr0; obtain rfl : r = 0 := by omega
      rw [prefixSpanDim_def, Set.range_eq_empty f, spanCols_empty, finrank_bot] at hge; omega
    let f' : Fin (r - 1) → ι := fun m ↦ f ⟨m.1, by omega⟩
    have himg : f '' {m : Fin r | m.1 < r - 1} = Set.range f' := by
      ext j; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨m, hm, hmj⟩ ↦ ⟨⟨m.1, hm⟩, hmj⟩, fun ⟨m, hmj⟩ ↦ ⟨⟨m.1, by omega⟩, m.2, hmj⟩⟩
    have hprev := hlt (r - 1) (Nat.sub_lt hrpos zero_lt_one)
    rw [himg] at hprev
    have hrange : Set.range f =
        insert (f ⟨r - 1, Nat.sub_lt hrpos zero_lt_one⟩) (Set.range f') := by
      ext j; simp only [Set.mem_range, Set.mem_insert_iff]; constructor
      · rintro ⟨⟨m, hm⟩, rfl⟩
        exact (Nat.lt_or_eq_of_le (Nat.le_pred_of_lt hm)).elim
          (fun hm' ↦ Or.inr ⟨⟨m, hm'⟩, rfl⟩) (fun h ↦ Or.inl (by subst h; rfl))
      · rintro (rfl | ⟨⟨m, hm⟩, rfl⟩)
        · exact ⟨⟨r - 1, Nat.sub_lt hrpos zero_lt_one⟩, rfl⟩
        · exact ⟨⟨m, by omega⟩, rfl⟩
    have hstep : prefixSpanDim G r f ≤ Module.finrank F (spanCols G (Set.range f')) + 1 := by
      rw [prefixSpanDim_def, hrange, spanCols_insert]
      have hle := finrank_span_singleton_sup_eq
        (G.col (f ⟨r - 1, Nat.sub_lt hrpos zero_lt_one⟩)) (spanCols G (Set.range f'))
      split_ifs at hle <;> omega
    omega

private lemma measurableSet_indepHittingTime_eq_nat {F κ ι : Type*} [Field F] [Finite ι]
    (G : Matrix κ ι F) (d r : ℕ) :
    @MeasurableSet (ℕ → ι) (sampleMeasSpace ι)
      {ω : ℕ → ι | indepHittingTime G d ω = (r : ℕ∞)} := by
  let P : (Fin r → ι) → Prop := fun f ↦ d ≤ prefixSpanDim G r f ∧
    ∀ r' < r, ¬ d ≤ Module.finrank F (spanCols G (f '' {m : Fin r | m.1 < r'}))
  have heq : {ω : ℕ → ι | indepHittingTime G d ω = (r : ℕ∞)} =
      {ω : ℕ → ι | P (fun m : Fin r ↦ ω m.1)} := by
    ext ω; simp only [Set.mem_ofPred_eq, indepHittingTime_eq_prefix_pred, P]
  rw [heq]; exact measurableSet_prefix_event r P

private lemma stepHittingTime_ge_succ_eq {F κ ι : Type*} [Semiring F]
    (G : Matrix κ ι F) (i s : ℕ) :
    {ω : ℕ → ι | ((s + 1 : ℕ) : ℕ∞) ≤ stepHittingTime G i ω} =
      ⋃ r : ℕ, {ω : ℕ → ι | indepHittingTime G (i - 1) ω = (r : ℕ∞) ∧
        ((r + s + 1 : ℕ) : ℕ∞) ≤ indepHittingTime G i ω} := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, stepHittingTime_def]; constructor
  · intro hs
    cases hp : indepHittingTime G (i - 1) ω with
    | top =>
      have htop : indepHittingTime G i ω = ⊤ :=
        top_le_iff.mp (hp ▸ indepHittingTime_mono G ω (Nat.sub_le i 1))
      rw [hp, htop] at hs; simp at hs
    | coe r =>
      refine ⟨r, rfl, ?_⟩
      cases hq : indepHittingTime G i ω with
      | top => exact le_top
      | coe m =>
        have hle := indepHittingTime_mono G ω (Nat.sub_le i 1); dsimp only at hle
        rw [hp, hq, Nat.cast_le] at hle
        rw [hp, hq, ← ENat.natCast_sub, Nat.cast_le] at hs; rw [Nat.cast_le]; omega
  · rintro ⟨r, hpr, hs⟩; rw [hpr]
    cases hq : indepHittingTime G i ω with
    | top => simp
    | coe m => rw [hq, Nat.cast_le] at hs; rw [← ENat.natCast_sub, Nat.cast_le]; omega

private def splitPre {ι : Type*} (r s : ℕ) (f : Fin (r + s) → ι) : Fin r → ι :=
  fun m ↦ f ⟨m.1, by omega⟩

private def splitSuf {ι : Type*} (r s : ℕ) (f : Fin (r + s) → ι) : Fin s → ι :=
  fun l ↦ f ⟨r + l.1, by omega⟩

private def joinPreSuf {ι : Type*} (r s : ℕ) (g : Fin r → ι) (h : Fin s → ι) : Fin (r + s) → ι :=
  fun m ↦ if hm : m.1 < r then g ⟨m.1, hm⟩ else h ⟨m.1 - r, by omega⟩

private lemma splitPre_join {ι : Type*} (r s : ℕ) (g : Fin r → ι) (h : Fin s → ι) :
    splitPre r s (joinPreSuf r s g h) = g := by ext m; simp [splitPre, joinPreSuf, m.2]

private lemma splitSuf_join {ι : Type*} (r s : ℕ) (g : Fin r → ι) (h : Fin s → ι) :
    splitSuf r s (joinPreSuf r s g h) = h := by ext ⟨l, hl⟩; simp [splitSuf, joinPreSuf]

private lemma join_split {ι : Type*} (r s : ℕ) (f : Fin (r + s) → ι) :
    joinPreSuf r s (splitPre r s f) (splitSuf r s f) = f := by
  ext ⟨m, hm⟩; by_cases hmr : m < r
  · simp [splitPre, joinPreSuf, hmr]
  · simp [splitSuf, joinPreSuf, hmr, Nat.add_sub_of_le (not_lt.mp hmr)]

private lemma range_joinPreSuf {ι : Type*} (r s : ℕ) (g : Fin r → ι) (h : Fin s → ι) :
    Set.range (joinPreSuf r s g h) = Set.range g ∪ Set.range h := by
  ext j; simp only [Set.mem_range, Set.mem_union]; constructor
  · rintro ⟨⟨m, hm⟩, rfl⟩
    exact if hmr : m < r then Or.inl ⟨⟨m, hmr⟩, by simp [joinPreSuf, hmr]⟩
      else Or.inr ⟨⟨m - r, by omega⟩, by simp [joinPreSuf, hmr]⟩
  · rintro (⟨⟨m, hm⟩, rfl⟩ | ⟨⟨l, hl⟩, rfl⟩)
    exacts [⟨⟨m, by omega⟩, by simp [joinPreSuf, hm]⟩,
      ⟨⟨r + l, by omega⟩, by simp [joinPreSuf]⟩]

private lemma iidUniformMeasure_stepHittingTime_binarySimplex4 {κ : Type*} [Fintype κ]
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix G)
    {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) (s : ℕ) :
    iidUniformMeasure (Projectivization (ZMod 2) (Fin 4 → ZMod 2))
      {ω | ((s + 1 : ℕ) : ℕ∞) ≤ stepHittingTime G i ω} =
      (((2 ^ (i - 1) - 1 : ℕ) : ℝ≥0∞) / 15) ^ s := by
  classical
  let ι := Projectivization (ZMod 2) (Fin 4 → ZMod 2)
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have hcard15 : Nat.card ι = 15 := card_projectivization_fin_four_zmod_two
  let A : ℕ → Set (ℕ → ι) := fun r ↦ {ω | indepHittingTime G (i - 1) ω = (r : ℕ∞) ∧
    ((r + s + 1 : ℕ) : ℕ∞) ≤ indepHittingTime G i ω}
  have hdisj : Pairwise fun r₁ r₂ ↦ Disjoint (A r₁) (A r₂) := fun r₁ r₂ hne ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (Nat.cast_injective (h₁.1.symm.trans h₂.1))
  let P : (r : ℕ) → (Fin r → ι) → Prop := fun r f ↦ i - 1 ≤ prefixSpanDim G r f ∧
    ∀ r' < r, ¬ (i - 1 ≤ Module.finrank (ZMod 2) (spanCols G (f '' {m : Fin r | m.1 < r'})))
  let Q : (r : ℕ) → (Fin (r + s) → ι) → Prop := fun r f ↦
    P r (splitPre r s f) ∧ ¬ i ≤ prefixSpanDim G (r + s) f
  have hA_eq : ∀ r : ℕ, A r = {ω : ℕ → ι | Q r (fun m : Fin (r + s) ↦ ω m.1)} := fun r ↦ by
    ext ω; dsimp only [Set.mem_ofPred_eq, A, Q, P]
    rw [show splitPre r s (fun m : Fin (r + s) ↦ ω m.1) = (fun m : Fin r ↦ ω m.1) from rfl]
    simp only [indepHittingTime_eq_prefix_pred, succ_le_indepHittingTime_iff]
  have hA_meas : ∀ r : ℕ, MeasurableSet (A r) := fun r ↦ by
    rw [hA_eq r]; exact measurableSet_prefix_event (r + s) (Q r)
  have hcard_eq : ∀ r : ℕ, Nat.card {f : Fin (r + s) → ι // Q r f} =
      Nat.card {g : Fin r → ι // P r g} * (2 ^ (i - 1) - 1) ^ s := fun r ↦ by
    have hcond_iff : ∀ g (hg : P r g) h,
        ¬ i ≤ prefixSpanDim G (r + s) (joinPreSuf r s g h) ↔
          ∀ l : Fin s, G.col (h l) ∈ spanCols G (Set.range g) := fun g hg h ↦ by
      have hdim_g : prefixSpanDim G r g = i - 1 := prefixSpanDim_eq_of_prefixPred G hg
      have hsub_g : spanCols G (Set.range g) ≤ spanCols G (Set.range (joinPreSuf r s g h)) := by
        rw [range_joinPreSuf]; exact spanCols_mono G Set.subset_union_left
      constructor
      · intro hnot l
        have hdim_le : Module.finrank (ZMod 2) (spanCols G (Set.range (joinPreSuf r s g h))) ≤
            Module.finrank (ZMod 2) (spanCols G (Set.range g)) := by
          rw [← prefixSpanDim_def G r g, hdim_g]; rw [prefixSpanDim_def] at hnot; omega
        rw [Submodule.eq_of_le_of_finrank_le hsub_g hdim_le]
        exact col_mem_spanCols G (by rw [range_joinPreSuf]; exact Or.inr (Set.mem_range_self l))
      · intro hall
        have hle_span :
            spanCols G (Set.range (joinPreSuf r s g h)) ≤ spanCols G (Set.range g) := by
          rw [spanCols_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
          rw [range_joinPreSuf] at hj; rcases hj with ⟨m, rfl⟩ | ⟨l, rfl⟩
          · exact col_mem_spanCols G (Set.mem_range_self m)
          · exact hall l
        have hdim_le : prefixSpanDim G (r + s) (joinPreSuf r s g h) ≤ prefixSpanDim G r g :=
          Submodule.finrank_mono hle_span
        rw [hdim_g] at hdim_le; omega
    let φ : {f : Fin (r + s) → ι // Q r f} ≃
        Σ g : {g : Fin r → ι // P r g},
          (Fin s → {j : ι // G.col j ∈ spanCols G (Set.range g.1)}) :=
      { toFun := fun ⟨f, hf⟩ ↦ ⟨⟨splitPre r s f, hf.1⟩, fun l ↦ ⟨splitSuf r s f l, by
          have hf' := hf.2; rw [← join_split r s f] at hf'
          exact (hcond_iff (splitPre r s f) hf.1 (splitSuf r s f)).mp hf' l⟩⟩
        invFun := fun ⟨⟨g, hg⟩, h⟩ ↦ ⟨joinPreSuf r s g (fun l ↦ (h l).1), by
          refine ⟨by rw [splitPre_join]; exact hg, ?_⟩
          exact (hcond_iff g hg (fun l ↦ (h l).1)).mpr fun l ↦ (h l).2⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (join_split r s f)
        right_inv := fun ⟨⟨g, hg⟩, h⟩ ↦ by
          have hheq : ∀ (g₁ : Fin r → ι) (hg₁ : P r g₁)
              (h₁ : Fin s → {j : ι // G.col j ∈ spanCols G (Set.range g₁)})
              (hg_eq : g₁ = g), (∀ l, (h₁ l).1 = (h l).1) →
              (⟨⟨g₁, hg₁⟩, h₁⟩ : Σ g' : {g' : Fin r → ι // P r g'},
                Fin s → {j : ι // G.col j ∈ spanCols G (Set.range g'.1)}) =
                ⟨⟨g, hg⟩, h⟩ := fun g₁ hg₁ h₁ hg_eq h_eq ↦ by
            subst hg_eq; exact Sigma.ext rfl (heq_of_eq (funext fun l ↦ Subtype.ext (h_eq l)))
          exact hheq _ _ _ (splitPre_join r s g (fun l ↦ (h l).1))
            fun l ↦ congrFun (splitSuf_join r s g (fun l ↦ (h l).1)) l }
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ g : {g : Fin r → ι // P r g},
        Fintype.card (Fin s → {j : ι // G.col j ∈ spanCols G (Set.range g.1)}) =
          (2 ^ (i - 1) - 1) ^ s := fun g ↦ by
      rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
        card_col_mem_spanCols_binarySimplex4 hG, ← prefixSpanDim_def G r g.1,
        prefixSpanDim_eq_of_prefixPred G g.2]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  let B : ℕ → Set (ℕ → ι) := fun r ↦ {ω : ℕ → ι | indepHittingTime G (i - 1) ω = (r : ℕ∞)}
  have hB_eq : ∀ r : ℕ, iidUniformMeasure ι (B r) =
      (Nat.card {g : Fin r → ι // P r g} : ℝ≥0∞) / 15 ^ r := fun r ↦ by
    have hset : B r = {ω : ℕ → ι | P r (fun m : Fin r ↦ ω m.1)} := by
      ext ω; simp only [Set.mem_ofPred_eq, B, P, indepHittingTime_eq_prefix_pred]
    rw [hset, iidUniformMeasure_prefix_event, hcard15]; norm_num
  have hB_sum : ∑' r : ℕ, iidUniformMeasure ι (B r) = 1 := by
    have hB_disj : Pairwise fun r₁ r₂ ↦ Disjoint (B r₁) (B r₂) := fun r₁ r₂ hne ↦
      Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (Nat.cast_injective (h₁.symm.trans h₂))
    have hB_meas : ∀ r : ℕ, MeasurableSet (B r) :=
      measurableSet_indepHittingTime_eq_nat G (i - 1)
    have htop_eq : {ω : ℕ → ι | indepHittingTime G (i - 1) ω = ⊤} = (⋃ r : ℕ, B r)ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, B]
      cases indepHittingTime G (i - 1) ω <;> simp
    have hadd := measure_union (μ := iidUniformMeasure ι) (htop_eq.symm ▸ disjoint_compl_right)
      (htop_eq.symm ▸ (MeasurableSet.iUnion hB_meas).compl)
    rw [show (⋃ r : ℕ, B r) ∪ {ω : ℕ → ι | indepHittingTime G (i - 1) ω = ⊤} = Set.univ from
        htop_eq.symm ▸ Set.union_compl_self _,
      iidUniformMeasure_univ ι, measure_iUnion hB_disj hB_meas,
      iidUniformMeasure_indepHittingTime_eq_top_zero hG (by rw [finrank_binarySimplex4]; omega),
      add_zero] at hadd
    exact hadd.symm
  have hA_val : ∀ r : ℕ, iidUniformMeasure ι (A r) =
      iidUniformMeasure ι (B r) * (((2 ^ (i - 1) - 1 : ℕ) : ℝ≥0∞) / 15) ^ s := fun r ↦ by
    have h15r0 : (15 : ℝ≥0∞) ^ r ≠ 0 := by positivity
    have h15rt : (15 : ℝ≥0∞) ^ r ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    rw [hA_eq r, iidUniformMeasure_prefix_event, hcard15, hcard_eq r, hB_eq r, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_add, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      mul_pow, ENNReal.mul_inv (Or.inl h15r0) (Or.inl h15rt)]
    simp_rw [ENNReal.inv_pow]; ring
  rw [stepHittingTime_ge_succ_eq]
  change iidUniformMeasure ι (⋃ r : ℕ, A r) = _
  rw [measure_iUnion hdisj hA_meas]; simp_rw [hA_val]
  rw [ENNReal.tsum_mul_right, hB_sum, one_mul]

private lemma lintegral_stepHittingTime_binarySimplex4 {κ : Type*} [Fintype κ]
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix G)
    {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    @lintegral (ℕ → Projectivization (ZMod 2) (Fin 4 → ZMod 2))
        (sampleMeasSpace _) (iidUniformMeasure _) (fun ω ↦ (stepHittingTime G i ω : ℝ≥0∞)) =
      (1 - (((2 ^ (i - 1) - 1 : ℕ) : ℝ≥0∞) / 15))⁻¹ := by
  let ι := Projectivization (ZMod 2) (Fin 4 → ZMod 2)
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have hmeas : ∀ s : ℕ, MeasurableSet {ω : ℕ → ι | ((s + 1 : ℕ) : ℕ∞) ≤ stepHittingTime G i ω} :=
    fun s ↦ by
      rw [stepHittingTime_ge_succ_eq]
      refine MeasurableSet.iUnion fun r ↦ ?_
      rw [Set.ofPred_and]
      refine (measurableSet_indepHittingTime_eq_nat G (i - 1) r).inter ?_
      have hsucc : {ω : ℕ → ι | ((r + s + 1 : ℕ) : ℕ∞) ≤ indepHittingTime G i ω} =
          {ω : ℕ → ι | ¬ (i ≤ prefixSpanDim G (r + s) (fun m : Fin (r + s) ↦ ω m.1))} := by
        ext ω; simp only [Set.mem_ofPred_eq, succ_le_indepHittingTime_iff]
      rw [hsucc]
      exact measurableSet_prefix_event (r + s) (fun f ↦ ¬ (i ≤ prefixSpanDim G (r + s) f))
  rw [lintegral_enat_eq_tsum_local (iidUniformMeasure ι) (stepHittingTime G i) hmeas]
  dsimp only [ι]; simp_rw [iidUniformMeasure_stepHittingTime_binarySimplex4 hG hi1 hi4]
  exact ENNReal.tsum_geometric _

private lemma ennr_geom_toReal (m : ℕ) (hm : m < 15) :
    ENNReal.toReal ((1 - ((m : ℝ≥0∞) / 15))⁻¹) = 15 / (15 - (m : ℝ)) := by
  have hm_r : (m : ℝ) < 15 := by exact_mod_cast hm
  have hpos : 0 < 1 - (m : ℝ) / 15 := by linarith
  have hsub : 1 - ((m : ℝ≥0∞) / 15) = ENNReal.ofReal (1 - (m : ℝ) / 15) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 15), ENNReal.ofReal_natCast,
      show ENNReal.ofReal (15 : ℝ) = 15 by norm_num]
  rw [hsub, ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
  field_simp

private lemma expStepHittingTime_binarySimplex4_eq {κ : Type*} [Fintype κ]
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix G)
    {i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    expStepHittingTime G i = 15 / (16 - (2 ^ (i - 1) : ℝ)) := by
  have hlt15 : (2 : ℕ) ^ (i - 1) - 1 < 15 := by
    have hpow_le : (2 : ℕ) ^ (i - 1) ≤ 8 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i - 1 ≤ 3)
    omega
  have hpow1 : 1 ≤ (2 : ℕ) ^ (i - 1) := Nat.one_le_pow (i - 1) 2 (by decide)
  rw [expStepHittingTime_def, lintegral_stepHittingTime_binarySimplex4 hG hi1 hi4,
    ennr_geom_toReal ((2 : ℕ) ^ (i - 1) - 1) hlt15, Nat.cast_sub hpow1, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Expected incremental hitting times `E[t_i(G)]` (`i = 1, 2, 3, 4`) for any generator matrix
`G` of the 4-dimensional binary simplex code equal `15/15, 15/14, 15/12, 15/8`. -/
theorem expStepHittingTime_binarySimplex4 {κ : Type*} [Fintype κ]
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 4 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.simplexCode (ZMod 2) (Fin 4 → ZMod 2)).IsGeneratorMatrix G) :
    expStepHittingTime G 1 = 15 / 15 ∧ expStepHittingTime G 2 = 15 / 14 ∧
      expStepHittingTime G 3 = 15 / 12 ∧ expStepHittingTime G 4 = 15 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [expStepHittingTime_binarySimplex4_eq hG (by decide) (by decide)]; norm_num

end BinarySimplexFourExample

section RecoveryBalancedSystematic

/-- Any matrix systematic on an embedding `e : κ ↪ ι` has linearly independent rows. -/
theorem linearIndependent_row_of_isSystematicOn {F κ ι : Type*} [Semiring F]
    {G : Matrix κ ι F} {e : κ ↪ ι} (hsys : IsSystematicOn G e) :
    LinearIndependent F G.row := by
  classical
  rw [linearIndependent_iff'ₛ]
  intro s f g hfg j hj
  have h1 := congrFun hfg (e j)
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
    (isSystematicOn_def G e).mp hsys] at h1
  simpa [hj] using h1

/-- For a recovery balanced code `C` and any generator matrix `G` of `C`, every coordinate `j`
has expected encoded-strand recovery time equal to `Module.finrank F C`. -/
theorem expTauTilde_eq_finrank_of_isRecoveryBalanced {F κ ι : Type*} [Field F] [Fintype κ]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} (hbal : IsRecoveryBalanced C)
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (j : ι) :
    expTauTilde G j = (Module.finrank F C : ℝ) := by
  cases nonempty_fintype ι
  have hconst : ∀ i : ι, expTauTilde G i = expTauTilde G j :=
    fun i ↦ (isRecoveryBalanced_iff_of_isGeneratorMatrix hG).mp hbal i j
  have hsum := sum_expTauTilde_eq_finrank_mul_card hG
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card] at hsum
  have hne : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Module.finrank F C : ℝ)] at hsum
  exact mul_left_cancel₀ hne hsum

/-- For a recovery balanced code `C` and a generator matrix `G` systematic on `e : κ ↪ ι`,
every information strand `i : κ` has `expTau G i = Fintype.card κ`. -/
theorem expTau_eq_of_isRecoveryBalanced_isSystematicOn {F κ ι : Type*} [Field F] [Fintype κ]
    [Finite ι] [Nonempty ι] {C : TauCeti.LinearCode F ι} (hbal : IsRecoveryBalanced C)
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) {e : κ ↪ ι}
    (hsys : IsSystematicOn G e) (i : κ) :
    expTau G i = (Fintype.card κ : ℝ) := by
  cases nonempty_fintype ι
  rw [expTau_eq_expTauTilde_of_isSystematicOn hsys i,
    expTauTilde_eq_finrank_of_isRecoveryBalanced hbal hG (e i),
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG
      (linearIndependent_row_of_isSystematicOn hsys)]

/-- For a recovery balanced code `C` and a systematic generator matrix `G` of size `k × n`,
every information strand `i : Fin k` satisfies `expTau G i = k`. -/
theorem expTau_eq_of_isRecoveryBalanced_isSystematic {F : Type*} [Field F] {k n : ℕ}
    [NeZero n] {C : TauCeti.LinearCode F (Fin n)} (hbal : IsRecoveryBalanced C)
    {G : Matrix (Fin k) (Fin n) F} (hG : C.IsGeneratorMatrix G) (hsys : IsSystematic G)
    (i : Fin k) :
    expTau G i = (k : ℝ) := by
  simpa using expTau_eq_of_isRecoveryBalanced_isSystematicOn hbal hG hsys.isSystematicOn i

/-- For a recovery balanced code `C` and a systematic generator matrix `G` of size `k × n`,
the minimax coverage depth satisfies `TMax G = k`. -/
theorem TMax_eq_of_isRecoveryBalanced_isSystematic {F : Type*} [Field F] {k n : ℕ}
    [NeZero n] {C : TauCeti.LinearCode F (Fin n)} (hbal : IsRecoveryBalanced C)
    {G : Matrix (Fin k) (Fin n) F} (hG : C.IsGeneratorMatrix G) (hsys : IsSystematic G) :
    TMax G = (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [TMax_def, Nat.cast_zero, Set.range_eq_empty (expTau G), Real.sSup_empty]
  · have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact TMax_eq_of_const (expTau_eq_of_isRecoveryBalanced_isSystematic hbal hG hsys)

end RecoveryBalancedSystematic

end Papers.arxiv_2401_15722
