module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, Rubén
   Rodríguez-Ballesteros, "Linear codes in the folded Hamming distance and the quasi MDS
   property", arXiv:2406.13355 (v1), https://arxiv.org/abs/2406.13355. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.13355/README.md.
-/

public import Papers.arxiv_2406_13355.Defs
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Generator and Parity-Check Matrices, MDS Duality, and Distance-Sum Dichotomy

This module develops the matrix characterizations of minimum folded Hamming distance and QMDS /
dually QMDS codes, establishes MDS duality and the distance-sum dichotomy, and verifies the
`[3, 3, 4, 2]` QMDS counterexample (`arXiv:2406.13355v1`, Section 3).

## Main declarations

* `IsFoldedGeneratorMatrix`, `IsFoldedParityCheckMatrix`, `blockCols`: generator and parity-check
  matrices of folded linear codes and column-block submatrices.
* `le_foldedMinDist_iff_forall_blockCols_gen_rank`,
  `le_foldedMinDist_iff_forall_blockCols_parity_rank`: minimum folded distance from column-block
  ranks of generator and parity-check matrices (Proposition 15,
  `\label{prop d from generator and parity matrices}`).
* `isQMDS_iff_forall_blockCols_gen_rank`, `isQMDS_iff_forall_blockCols_parity_rank`,
  `isDuallyQMDS_iff_forall_blockCols_gen_rank`: generator and parity-check characterizations of
  QMDS and dually QMDS codes (Corollary 16, `\label{cor gen matrices QMDS}`).
* `isFoldedMDS_foldedDual_iff`: `C` is MDS iff `C^⊥` is MDS (Proposition 9,
  `\label{prop dual of MDS}`).
* `foldedMinDist_add_foldedDual_cases`, `isFoldedMDS_iff_foldedMinDist_add_foldedDual`,
  `isDuallyQMDS_and_not_dvd_iff_foldedMinDist_add_foldedDual`: distance-sum dichotomy and
  characterizations (Proposition 14, `\label{prop d+d dual}`).
* `example10Code`, `isQMDS_example10Code`, `not_isQMDS_foldedDual_example10Code`: explicit
  `[3, 3, 4, 2]` QMDS code over any field whose dual is `[3, 3, 5, 1]` (Example 10,
  `\label{example qmds 1}`).
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

/-! ### 1. Generator and parity-check matrices of folded linear codes -/

section MatrixCharacterization

variable {F : Type*} [Field F] {n r k m : ℕ}

/-- A `k × (rn)` matrix `G` is a generator matrix of `C : LinearArrayCode F (Fin n) (Fin r)` if
its rows generate `flattenCode C`. -/
def IsFoldedGeneratorMatrix (G : Matrix (Fin k) (Fin n × Fin r) F)
    (C : LinearArrayCode F (Fin n) (Fin r)) : Prop :=
  (flattenCode C).IsGeneratorMatrix G

/-- An `m × (rn)` matrix `H` is a parity-check matrix of `C : LinearArrayCode F (Fin n) (Fin r)`
if `flattenCode C` is its right kernel. -/
def IsFoldedParityCheckMatrix (H : Matrix (Fin m) (Fin n × Fin r) F)
    (C : LinearArrayCode F (Fin n) (Fin r)) : Prop :=
  (flattenCode C).IsParityCheckMatrix H

/-- Definitional equation for `IsFoldedGeneratorMatrix`. -/
theorem isFoldedGeneratorMatrix_def {G : Matrix (Fin k) (Fin n × Fin r) F}
    {C : LinearArrayCode F (Fin n) (Fin r)} :
    IsFoldedGeneratorMatrix G C ↔ G.generatedBy = flattenCode C := by
  rw [IsFoldedGeneratorMatrix, LinearCode.isGeneratorMatrix_def]

theorem IsFoldedGeneratorMatrix.eq {G : Matrix (Fin k) (Fin n × Fin r) F}
    {C : LinearArrayCode F (Fin n) (Fin r)} (hG : IsFoldedGeneratorMatrix G C) :
    G.generatedBy = flattenCode C :=
  isFoldedGeneratorMatrix_def.mp hG

/-- Definitional equation for `IsFoldedParityCheckMatrix`. -/
theorem isFoldedParityCheckMatrix_def {H : Matrix (Fin m) (Fin n × Fin r) F}
    {C : LinearArrayCode F (Fin n) (Fin r)} :
    IsFoldedParityCheckMatrix H C ↔ H.checkedBy = flattenCode C := by
  rw [IsFoldedParityCheckMatrix, LinearCode.isParityCheckMatrix_def]

theorem IsFoldedParityCheckMatrix.eq {H : Matrix (Fin m) (Fin n × Fin r) F}
    {C : LinearArrayCode F (Fin n) (Fin r)} (hH : IsFoldedParityCheckMatrix H C) :
    H.checkedBy = flattenCode C :=
  isFoldedParityCheckMatrix_def.mp hH

/-- A matrix checks `C` iff it generates `foldedDual C`. -/
theorem isFoldedParityCheckMatrix_iff_isFoldedGeneratorMatrix_foldedDual
    {H : Matrix (Fin m) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)} :
    IsFoldedParityCheckMatrix H C ↔ IsFoldedGeneratorMatrix H (foldedDual C) := by
  rw [IsFoldedParityCheckMatrix, IsFoldedGeneratorMatrix, flattenCode_foldedDual]
  exact LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual

/-- A matrix generates `C` iff it checks `foldedDual C`. -/
theorem isFoldedGeneratorMatrix_iff_isFoldedParityCheckMatrix_foldedDual
    {G : Matrix (Fin k) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)} :
    IsFoldedGeneratorMatrix G C ↔ IsFoldedParityCheckMatrix G (foldedDual C) := by
  rw [IsFoldedGeneratorMatrix, IsFoldedParityCheckMatrix, flattenCode_foldedDual]
  exact LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual

/-- Every folded linear code of dimension `k` admits a `k × (rn)` generator matrix. -/
theorem exists_isFoldedGeneratorMatrix (C : LinearArrayCode F (Fin n) (Fin r)) :
    ∃ G : Matrix (Fin (Module.finrank F C)) (Fin n × Fin r) F,
      IsFoldedGeneratorMatrix G C ∧ G.rank = Module.finrank F C := by
  obtain ⟨G, hG, _⟩ := LinearCode.exists_isGeneratorMatrix (flattenCode C)
  let e : Fin (Module.finrank F C) ≃ Fin (Module.finrank F (flattenCode C)) :=
    finCongr (finrank_flattenCode C).symm
  let G' : Matrix (Fin (Module.finrank F C)) (Fin n × Fin r) F := G.submatrix e id
  have hG' : IsFoldedGeneratorMatrix G' C := by
    rw [isFoldedGeneratorMatrix_def]
    ext x
    rw [Matrix.mem_generatedBy_iff]
    have h1 : x ∈ flattenCode C ↔ ∃ a, a ᵥ* G = x := by
      have hG_eq : G.generatedBy = flattenCode C :=
        (LinearCode.isGeneratorMatrix_def (flattenCode C) G).mp hG
      have hmem : x ∈ flattenCode C ↔ x ∈ G.generatedBy := by rw [hG_eq]
      exact hmem.trans Matrix.mem_generatedBy_iff
    rw [h1]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e.symm, ?_⟩
      ext p
      simp only [G', Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← e.sum_comp]
      simp
    · rintro ⟨a, rfl⟩
      refine ⟨a ∘ e, ?_⟩
      ext p
      simp only [G', Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← e.sum_comp]
  refine ⟨G', hG', ?_⟩
  rw [← Matrix.finrank_generatedBy, hG'.eq, finrank_flattenCode]

/-- Every folded linear code of dimension `k` admits an `(rn - k) × (rn)` parity-check matrix. -/
theorem exists_isFoldedParityCheckMatrix (C : LinearArrayCode F (Fin n) (Fin r)) :
    ∃ H : Matrix (Fin (r * n - Module.finrank F C)) (Fin n × Fin r) F,
      IsFoldedParityCheckMatrix H C ∧ H.rank = r * n - Module.finrank F C := by
  have hcard : Fintype.card (Fin n × Fin r) - Module.finrank F (flattenCode C) =
      r * n - Module.finrank F C := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, finrank_flattenCode]
  obtain ⟨H, hH, _⟩ := LinearCode.exists_isParityCheckMatrix (flattenCode C)
  let e : Fin (r * n - Module.finrank F C) ≃
      Fin (Fintype.card (Fin n × Fin r) - Module.finrank F (flattenCode C)) :=
    finCongr hcard.symm
  let H' : Matrix (Fin (r * n - Module.finrank F C)) (Fin n × Fin r) F :=
    H.submatrix e id
  have hH' : IsFoldedParityCheckMatrix H' C := by
    rw [isFoldedParityCheckMatrix_def]
    ext x
    rw [Matrix.mem_checkedBy_iff]
    have h1 : x ∈ flattenCode C ↔ H *ᵥ x = 0 := by
      have hH_eq : H.checkedBy = flattenCode C :=
        (LinearCode.isParityCheckMatrix_def (flattenCode C) H).mp hH
      have hmem : x ∈ flattenCode C ↔ x ∈ H.checkedBy := by rw [hH_eq]
      exact hmem.trans Matrix.mem_checkedBy_iff
    rw [h1]
    constructor
    · intro hx
      ext i
      have := congrFun hx (e.symm i)
      simpa [H', Matrix.mulVec, dotProduct] using this
    · intro hx
      ext i
      have := congrFun hx (e i)
      simpa [H', Matrix.mulVec, dotProduct] using this
  refine ⟨H', hH', ?_⟩
  have hdim := Matrix.finrank_checkedBy H'
  rw [hH'.eq, finrank_flattenCode, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm] at hdim
  have hrk_le : H'.rank ≤ r * n := by
    rw [← Matrix.finrank_generatedBy]
    calc Module.finrank F H'.generatedBy ≤ Module.finrank F ((Fin n × Fin r) → F) :=
          Submodule.finrank_le _
      _ = Fintype.card (Fin n × Fin r) := Module.finrank_fintype_fun_eq_card F
      _ = r * n := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  omega

/-- If `IsFoldedGeneratorMatrix G C`, then `G.rank = Module.finrank F C`. -/
theorem IsFoldedGeneratorMatrix.rank_eq {G : Matrix (Fin k) (Fin n × Fin r) F}
    {C : LinearArrayCode F (Fin n) (Fin r)} (hG : IsFoldedGeneratorMatrix G C) :
    G.rank = Module.finrank F C := by
  rw [← Matrix.finrank_generatedBy, hG.eq, finrank_flattenCode]

/-- The submatrix of `M : Matrix (Fin m) (Fin n × Fin r) F` formed by the column blocks in
`I : Finset (Fin n)`. -/
def blockCols (M : Matrix (Fin m) (Fin n × Fin r) F) (I : Finset (Fin n)) :
    Matrix (Fin m) (I × Fin r) F :=
  M.submatrix id (fun p ↦ (p.1.1, p.2))

omit [Field F] in
@[simp]
theorem blockCols_apply (M : Matrix (Fin m) (Fin n × Fin r) F) (I : Finset (Fin n))
    (a : Fin m) (p : I × Fin r) :
    blockCols M I a p = M a (p.1.1, p.2) := rfl

private lemma vecMul_blockCols_eq_zero_iff (G : Matrix (Fin k) (Fin n × Fin r) F)
    (I : Finset (Fin n)) (a : Fin k → F) :
    a ᵥ* blockCols G I = 0 ↔
      ∀ i ∈ I, (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (a ᵥ* G) i = 0 := by
  constructor
  · intro h i hi
    ext j
    have hp := congrFun h (⟨i, hi⟩, j)
    simpa [Matrix.vecMul, dotProduct, blockCols] using hp
  · intro h
    ext ⟨⟨i, hi⟩, j⟩
    have hj := congrFun (h i hi) j
    simpa [Matrix.vecMul, dotProduct, blockCols] using hj

private lemma blockCols_rank_eq_iff_ker_eq_bot (G : Matrix (Fin k) (Fin n × Fin r) F)
    (I : Finset (Fin n)) :
    (blockCols G I).rank = k ↔ ∀ a : Fin k → F, a ᵥ* blockCols G I = 0 → a = 0 := by
  have hrk : Module.finrank F (LinearMap.range (blockCols G I).vecMulLinear) +
      Module.finrank F (LinearMap.ker (blockCols G I).vecMulLinear) = k := by
    have h := (blockCols G I).vecMulLinear.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy] at hrk
  constructor
  · intro hr a ha
    have hker0 : Module.finrank F (LinearMap.ker (blockCols G I).vecMulLinear) = 0 := by omega
    have hbot : LinearMap.ker (blockCols G I).vecMulLinear = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    have hmem : a ∈ LinearMap.ker (blockCols G I).vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      exact ha
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · intro hinj
    have hbot : LinearMap.ker (blockCols G I).vecMulLinear = ⊥ := by
      ext a
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Submodule.mem_bot]
      exact ⟨hinj a, fun h ↦ h ▸ Matrix.zero_vecMul _⟩
    have hker0 : Module.finrank F (LinearMap.ker (blockCols G I).vecMulLinear) = 0 := by
      rw [hbot]; simp
    omega

/-- **Proposition 15, Item 1 (`\label{prop d from generator and parity matrices}`)**: for a
nonzero folded linear code `C` of type `[n, r, k, d]` (`dim(C) = k`) with `k × (rn)` generator
matrix `G` and `s ≤ n`, `n - s + 1 ≤ foldedMinDist C` iff every `k × (rs)` column-block submatrix
of `G` has rank `k`. -/
theorem sub_add_one_le_foldedMinDist_iff_forall_blockCols_rank
    {G : Matrix (Fin k) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hk : Module.finrank F C = k) (hC : C ≠ ⊥)
    {s : ℕ} (hs : s ≤ n) :
    n - s + 1 ≤ foldedMinDist C ↔
      ∀ I : Finset (Fin n), I.card = s → (blockCols G I).rank = k := by
  classical
  have hG_inj : ∀ a : Fin k → F, a ᵥ* G = 0 → a = 0 := by
    have hrk : G.rank = k := hG.rank_eq.trans hk
    intro a ha
    have hrk' : Module.finrank F (LinearMap.range G.vecMulLinear) +
        Module.finrank F (LinearMap.ker G.vecMulLinear) = k := by
      have h := G.vecMulLinear.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      exact h
    rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, hrk] at hrk'
    have hker0 : Module.finrank F (LinearMap.ker G.vecMulLinear) = 0 := by omega
    have hbot : LinearMap.ker G.vecMulLinear = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hmem : a ∈ LinearMap.ker G.vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]; exact ha
    rwa [hbot, Submodule.mem_bot] at hmem
  rw [le_foldedMinDist_iff hC]
  simp only [blockCols_rank_eq_iff_ker_eq_bot, vecMul_blockCols_eq_zero_iff]
  constructor
  · intro hd I hI a ha
    let c : Fin n → (Fin r → F) := (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (a ᵥ* G)
    have hc : c ∈ C := by
      dsimp only [c]
      rw [← mem_flattenCode, ← hG.eq, Matrix.mem_generatedBy_iff]
      exact ⟨a, rfl⟩
    have hc0 : c = 0 := by
      by_contra hne
      have hwt := hd c hc hne
      have hsub : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) ⊆ Finset.univ \ I := by
        intro i hi
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ i, fun hiI ↦ ?_⟩
        exact (Finset.mem_filter.mp hi).2 (ha i hiI)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
        hI, ← foldedWeight_eq_card_filter] at hcard
      omega
    apply hG_inj
    have hflat0 := congrArg (arrayFlattenLinearEquiv F (Fin n) (Fin r)) hc0
    simpa [c] using hflat0
  · intro hall c hc hc0
    have hflat : arrayFlattenLinearEquiv F (Fin n) (Fin r) c ∈ G.generatedBy := by
      rw [hG.eq, mem_flattenCode, LinearEquiv.symm_apply_apply]
      exact hc
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
    have ha_ne : a ≠ 0 := by
      rintro rfl
      rw [Matrix.zero_vecMul] at ha
      apply hc0
      have := congrArg (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm ha
      simpa using this.symm
    by_contra hlt
    have hlt' : foldedWeight c < n - s + 1 := Nat.lt_of_not_ge hlt
    let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ c i = 0
    have hZ_card : s ≤ Z.card := by
      have hcomp : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) ∪ Z = Finset.univ := by
        ext i
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h : c i = 0 <;> simp [h]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) Z := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1 h2
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hcomp, Finset.card_univ, Fintype.card_fin, ← foldedWeight_eq_card_filter] at hsum
      omega
    obtain ⟨I, hIZ, hI⟩ := Finset.exists_subset_card_eq hZ_card
    apply ha_ne
    apply hall I hI
    intro i hi
    have hiZ : c i = 0 := (Finset.mem_filter.mp (hIZ hi)).2
    have hc_eq : (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (a ᵥ* G) = c := by
      rw [ha, LinearEquiv.symm_apply_apply]
    rw [hc_eq]
    exact hiZ

/-- **Proposition 15, Item 1 (distance form)**: for `C ≠ ⊥` (`dim(C) = k`) with `k × (rn)`
generator matrix `G` and `1 ≤ d ≤ n + 1`, `d ≤ foldedMinDist C` iff every `k × r(n - d + 1)`
column-block submatrix of `G` has rank `k`. -/
theorem le_foldedMinDist_iff_forall_blockCols_gen_rank
    {G : Matrix (Fin k) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hk : Module.finrank F C = k) (hC : C ≠ ⊥)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n + 1) :
    d ≤ foldedMinDist C ↔
      ∀ I : Finset (Fin n), I.card = n + 1 - d → (blockCols G I).rank = k := by
  have hk_pos : 0 < Module.finrank F C := by
    have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    exact Module.finrank_pos
  have hk_le : Module.finrank F C ≤ r * n := finrank_le_mul C
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    have hmul0 : r * n = 0 := by rw [hn0, mul_zero]
    rw [hmul0] at hk_le
    omega
  have hs : n + 1 - d ≤ n := by omega
  have h := sub_add_one_le_foldedMinDist_iff_forall_blockCols_rank hG hk hC hs
  have heq : n - (n + 1 - d) + 1 = d := by omega
  rwa [heq] at h

private lemma blockCols_mulVec_eq_zero_iff (H : Matrix (Fin m) (Fin n × Fin r) F)
    (I : Finset (Fin n)) (y : I × Fin r → F) :
    blockCols H I *ᵥ y = 0 ↔
      (fun p : Fin n × Fin r ↦ if hp : p.1 ∈ I then y (⟨p.1, hp⟩, p.2) else 0) ∈ H.checkedBy := by
  rw [Matrix.mem_checkedBy_iff]
  have hsum_eq : ∀ a : Fin m,
      (∑ p : Fin n × Fin r, H a p * (if hp : p.1 ∈ I then y (⟨p.1, hp⟩, p.2) else 0)) =
        ∑ q : I × Fin r, blockCols H I a q * y q := by
    intro a
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsub : ∑ i : Fin n, ∑ j : Fin r, H a (i, j) * (if hp : i ∈ I then y (⟨i, hp⟩, j) else 0) =
        ∑ i ∈ I.attach, ∑ j : Fin r, H a (i.1, j) * y (i, j) := by
      rw [← Finset.sum_subset (Finset.subset_univ I), ← Finset.sum_attach I]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.2]
      · intro i _ hi
        simp [hi]
    exact hsub
  constructor
  · intro hy
    ext a
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, hsum_eq a]
    exact congrFun hy a
  · intro hx
    ext a
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hsum_eq a]
    exact congrFun hx a

private lemma blockCols_rank_eq_mul_iff_mulVec_eq_zero (H : Matrix (Fin m) (Fin n × Fin r) F)
    (I : Finset (Fin n)) :
    (blockCols H I).rank = r * I.card ↔
      ∀ y : I × Fin r → F, blockCols H I *ᵥ y = 0 → y = 0 := by
  have hrk : Module.finrank F (LinearMap.range (blockCols H I)ᵀ.vecMulLinear) +
      Module.finrank F (LinearMap.ker (blockCols H I).mulVecLin) = r * I.card := by
    have h := (blockCols H I).mulVecLin.finrank_range_add_finrank_ker
    have hlin : (blockCols H I).mulVecLin = (blockCols H I)ᵀ.vecMulLinear := by
      rw [← Matrix.mulVecLin_transpose, Matrix.transpose_transpose]
    have h1 : Module.finrank F (LinearMap.range (blockCols H I).mulVecLin) =
        Module.finrank F (LinearMap.range (blockCols H I)ᵀ.vecMulLinear) := by
      rw [hlin]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      mul_comm, h1] at h
    exact h
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, Matrix.rank_transpose] at hrk
  constructor
  · intro hr y hy
    have hker0 : Module.finrank F (LinearMap.ker (blockCols H I).mulVecLin) = 0 := by omega
    have hbot : LinearMap.ker (blockCols H I).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    have hmem : y ∈ LinearMap.ker (blockCols H I).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hy
    rwa [hbot, Submodule.mem_bot] at hmem
  · intro hinj
    have hbot : LinearMap.ker (blockCols H I).mulVecLin = ⊥ := by
      ext y
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
      exact ⟨hinj y, fun h ↦ h ▸ Matrix.mulVec_zero _⟩
    have hker0 : Module.finrank F (LinearMap.ker (blockCols H I).mulVecLin) = 0 := by
      rw [hbot]; simp
    omega

/-- **Proposition 15, Item 2 (`\label{prop d from generator and parity matrices}`)**: for a
nonzero folded linear code `C` of type `[n, r, k, d]` with `m × (rn)` parity-check matrix `H` and
`1 ≤ d ≤ n + 1`, `d ≤ foldedMinDist C` iff every `m × r(d - 1)` column-block submatrix of `H` has
full column rank `r * (d - 1)`. -/
theorem le_foldedMinDist_iff_forall_blockCols_parity_rank
    {H : Matrix (Fin m) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)}
    (hH : IsFoldedParityCheckMatrix H C) (hC : C ≠ ⊥) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n + 1) :
    d ≤ foldedMinDist C ↔
      ∀ I : Finset (Fin n), I.card = d - 1 → (blockCols H I).rank = r * (d - 1) := by
  classical
  rw [le_foldedMinDist_iff hC]
  constructor
  · intro hd I hI
    rw [← hI, blockCols_rank_eq_mul_iff_mulVec_eq_zero]
    intro y hy
    rw [blockCols_mulVec_eq_zero_iff, hH.eq] at hy
    let x : Fin n × Fin r → F := fun p ↦ if hp : p.1 ∈ I then y (⟨p.1, hp⟩, p.2) else 0
    let c : Fin n → (Fin r → F) := (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm x
    have hc : c ∈ C := by rwa [← mem_flattenCode]
    have hc0 : c = 0 := by
      by_contra hne
      have hwt := hd c hc hne
      have hsub : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) ⊆ I := by
        intro i hi
        by_contra hiI
        have hci0 : c i = 0 := by
          ext j
          simp [c, x, hiI]
        exact (Finset.mem_filter.mp hi).2 hci0
      have hcard := Finset.card_le_card hsub
      rw [← foldedWeight_eq_card_filter, hI] at hcard
      omega
    ext ⟨⟨i, hi⟩, j⟩
    have hci0 := congrFun (congrFun hc0 i) j
    simpa [c, x, hi] using hci0
  · intro hall c hc hc0
    by_contra hlt
    have hlt' : foldedWeight c < d := Nat.lt_of_not_ge hlt
    let supp : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ c i ≠ 0
    have hsupp_le : supp.card ≤ d - 1 := by
      rw [← foldedWeight_eq_card_filter]
      omega
    have hd_sub_le : d - 1 ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨I, hsuppI, hI⟩ := Finset.exists_superset_card_eq hsupp_le hd_sub_le
    have hrk := hall I hI
    rw [← hI, blockCols_rank_eq_mul_iff_mulVec_eq_zero] at hrk
    let y : I × Fin r → F := fun p ↦ c p.1.1 p.2
    have hy0 : y = 0 := by
      apply hrk
      rw [blockCols_mulVec_eq_zero_iff, hH.eq, mem_flattenCode]
      have hflat : (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm
          (fun p : Fin n × Fin r ↦ if hp : p.1 ∈ I then y (⟨p.1, hp⟩, p.2) else 0) = c := by
        ext i j
        by_cases hiI : i ∈ I
        · simp [y, hiI]
        · have hi_supp : i ∉ supp := fun h ↦ hiI (hsuppI h)
          have hci0 : c i = 0 := by
            by_contra hne
            exact hi_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hiI, hci0]
      rw [hflat]
      exact hc
    apply hc0
    ext i j
    by_cases hiI : i ∈ I
    · simpa [y] using congrFun hy0 (⟨i, hiI⟩, j)
    · have hi_supp : i ∉ supp := fun h ↦ hiI (hsuppI h)
      have hci0 : c i = 0 := by
        by_contra hne
        exact hi_supp (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hci0]

/-- **Corollary 16, Item 1 (`\label{cor gen matrices QMDS}`)**: for `1 ≤ r` and a nonzero folded
linear code `C` of dimension `k` with `k × (rn)` generator matrix `G`, `C` is QMDS iff every
`k × r((k - 1)/r + 1)` column-block submatrix of `G` has rank `k`. -/
theorem isQMDS_iff_forall_blockCols_gen_rank
    {G : Matrix (Fin k) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hk : Module.finrank F C = k) (hr : 1 ≤ r) (hC : C ≠ ⊥) :
    IsQMDS C ↔
      ∀ I : Finset (Fin n), I.card = (Module.finrank F C - 1) / r + 1 →
        (blockCols G I).rank = k := by
  have hk_pos : 0 < Module.finrank F C := by
    have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    exact Module.finrank_pos
  have hk_le : Module.finrank F C ≤ r * n := finrank_le_mul C
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  set q := (Module.finrank F C - 1) / r
  have hq_lt : q < n := by
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  have hd_le : foldedMinDist C ≤ n - q :=
    folded_singleton_bound_dist hC hr
  have hs_le : q + 1 ≤ n := by omega
  have hprop := sub_add_one_le_foldedMinDist_iff_forall_blockCols_rank hG hk hC hs_le
  have heq : n - (q + 1) + 1 = n - q := by omega
  rw [heq] at hprop
  rw [isQMDS_def]
  simp only [hr, true_and]
  refine (and_iff_right hC).trans ⟨fun h ↦ hprop.mp (by omega), fun h ↦ ?_⟩
  have hge := hprop.mpr h
  omega

/-- **Corollary 16, Item 2 (`\label{cor gen matrices QMDS}`)**: for `1 ≤ r` and a nonzero folded
linear code `C` with `m × (rn)` parity-check matrix `H`, `C` is QMDS iff every
`m × r(n - (k - 1)/r - 1)` column-block submatrix of `H` has full column rank. -/
theorem isQMDS_iff_forall_blockCols_parity_rank
    {H : Matrix (Fin m) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)}
    (hH : IsFoldedParityCheckMatrix H C) (hr : 1 ≤ r) (hC : C ≠ ⊥) :
    IsQMDS C ↔
      ∀ I : Finset (Fin n), I.card = n - (Module.finrank F C - 1) / r - 1 →
        (blockCols H I).rank = r * (n - (Module.finrank F C - 1) / r - 1) := by
  have hk_pos : 0 < Module.finrank F C := by
    have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    exact Module.finrank_pos
  have hk_le : Module.finrank F C ≤ r * n := finrank_le_mul C
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  set q := (Module.finrank F C - 1) / r
  have hq_lt : q < n := by
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  have hd_le : foldedMinDist C ≤ n - q :=
    folded_singleton_bound_dist hC hr
  have hd1 : 1 ≤ n - q := by omega
  have hd2 : n - q ≤ n + 1 := (Nat.sub_le n q).trans (Nat.le_succ n)
  have hprop := le_foldedMinDist_iff_forall_blockCols_parity_rank hH hC hd1 hd2
  rw [isQMDS_def]
  simp only [hr, true_and]
  refine (and_iff_right hC).trans ⟨fun h ↦ hprop.mp (by omega), fun h ↦ ?_⟩
  have hge := hprop.mpr h
  omega

/-- **Corollary 16, Item 3 (`\label{cor gen matrices QMDS}`)**: for `1 ≤ r` and a nontrivial
proper folded linear code `C` (`dim(C) = k`, `0 < k < r * n`) with `k × (rn)` generator matrix `G`,
`C` is dually QMDS iff every `k × r((k - 1)/r + 1)` column-block submatrix of `G` has rank `k` and
every `k × r(k / r)` column-block submatrix of `G` has full column rank `r * (k / r)`. -/
theorem isDuallyQMDS_iff_forall_blockCols_gen_rank
    {G : Matrix (Fin k) (Fin n × Fin r) F} {C : LinearArrayCode F (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hk : Module.finrank F C = k)
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    IsDuallyQMDS C ↔
      (∀ I : Finset (Fin n), I.card = (Module.finrank F C - 1) / r + 1 →
        (blockCols G I).rank = k) ∧
      (∀ I : Finset (Fin n), I.card = Module.finrank F C / r →
        (blockCols G I).rank = r * (Module.finrank F C / r)) := by
  have hk_lt : Module.finrank F C < r * n := by
    by_contra hge
    have hfin2 := finrank_foldedDual C
    have h0 : Module.finrank F (foldedDual C) = 0 := by omega
    exact hCdual (Submodule.finrank_eq_zero.mp h0)
  have hGdual : IsFoldedParityCheckMatrix G (foldedDual C) :=
    isFoldedGeneratorMatrix_iff_isFoldedParityCheckMatrix_foldedDual.mp hG
  have h1 := isQMDS_iff_forall_blockCols_gen_rank hG hk hr hC
  have h2 := isQMDS_iff_forall_blockCols_parity_rank hGdual hr hCdual
  have hfin2 := finrank_foldedDual C
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  have hq_lt : Module.finrank F C / r < n := by
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  have hsub : n - (Module.finrank F (foldedDual C) - 1) / r - 1 = Module.finrank F C / r := by
    rw [hfin2]
    have hmod : Module.finrank F C = r * (Module.finrank F C / r) + Module.finrank F C % r :=
      (Nat.div_add_mod _ r).symm
    have hrem : Module.finrank F C % r < r := Nat.mod_lt _ hr
    have hnum : r * n - Module.finrank F C - 1 =
        (r - 1 - Module.finrank F C % r) + (n - 1 - Module.finrank F C / r) * r := by
      have hsum_n : Module.finrank F C / r + 1 + (n - 1 - Module.finrank F C / r) = n := by omega
      have hrn : r * n = r * (Module.finrank F C / r + 1 + (n - 1 - Module.finrank F C / r)) :=
        congrArg (r * ·) hsum_n.symm
      rw [hrn, mul_add, mul_add, mul_one, mul_comm r (n - 1 - Module.finrank F C / r)]
      omega
    have hdiv : (r * n - Module.finrank F C - 1) / r = n - 1 - Module.finrank F C / r := by
      rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv]
    generalize Module.finrank F C / r = q at hq_lt
    omega
  rw [hsub] at h2
  rw [isDuallyQMDS_def, h1, h2]

end MatrixCharacterization

/-! ### 2. MDS duality (Proposition 9) and distance-sum dichotomy (Proposition 14) -/

section MDSDualityAndDistanceSum

variable {F : Type*} [Field F] {n r : ℕ}

private lemma pred_div_eq_div_sub_one_of_dvd {k r : ℕ} (hr : 1 ≤ r) (hk : 0 < k) (hdvd : r ∣ k) :
    (k - 1) / r = k / r - 1 := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 1 ≤ m := by
    rcases m with _ | m
    · simp at hk
    · omega
  rw [Nat.mul_div_right m hr]
  have hnum : r * m - 1 = (r - 1) + (m - 1) * r := by
    have hm_s : m - 1 + 1 = m := by omega
    conv_lhs => rw [← hm_s, mul_add, mul_one, mul_comm r (m - 1)]
    omega
  rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]

/-- **Proposition 9 (`\label{prop dual of MDS}`)**: a nontrivial proper folded linear code `C`
(`C ≠ ⊥` and `C^⊥ ≠ ⊥`) is MDS iff its Euclidean dual `C^⊥` is MDS. -/
theorem isFoldedMDS_foldedDual_iff {C : LinearArrayCode F (Fin n) (Fin r)}
    (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    IsFoldedMDS (foldedDual C) ↔ IsFoldedMDS C := by
  have hfwd : ∀ D : LinearArrayCode F (Fin n) (Fin r),
      D ≠ ⊥ → foldedDual D ≠ ⊥ → IsFoldedMDS D → IsFoldedMDS (foldedDual D) := by
    rintro D hD hDdual ⟨⟨hr, _, hdD⟩, hdvd⟩
    have hk_pos : 0 < Module.finrank F D := by
      have hnt : Nontrivial D := Submodule.nontrivial_iff_ne_bot.mpr hD
      exact Module.finrank_pos
    have hk2_pos : 0 < Module.finrank F (foldedDual D) := by
      have hnt : Nontrivial (foldedDual D) := Submodule.nontrivial_iff_ne_bot.mpr hDdual
      exact Module.finrank_pos
    have hk_le : Module.finrank F D ≤ r * n := finrank_le_mul D
    have hfin2 := finrank_foldedDual D
    have hdvd2 : r ∣ Module.finrank F (foldedDual D) := by
      rw [hfin2]; exact Nat.dvd_sub (dvd_mul_right r n) hdvd
    obtain ⟨G, hG, _⟩ := exists_isFoldedGeneratorMatrix D
    have hGdual : IsFoldedParityCheckMatrix G (foldedDual D) :=
      isFoldedGeneratorMatrix_iff_isFoldedParityCheckMatrix_foldedDual.mp hG
    refine ⟨?_, hdvd2⟩
    rw [isQMDS_iff_forall_blockCols_parity_rank hGdual hr hDdual]
    have hQMDS_G := (isQMDS_iff_forall_blockCols_gen_rank hG rfl hr hD).mp ⟨hr, hD, hdD⟩
    obtain ⟨m, hm⟩ := hdvd
    have hm_pos : 1 ≤ m := by
      rcases m with _ | m
      · simp [hm] at hk_pos
      · omega
    have hdiv1 : (Module.finrank F D - 1) / r = m - 1 := by
      have h := pred_div_eq_div_sub_one_of_dvd hr hk_pos ⟨m, hm⟩
      rw [hm, Nat.mul_div_right m hr] at h
      rw [hm]; exact h
    have hdiv2 : (Module.finrank F (foldedDual D) - 1) / r = n - m - 1 := by
      have hfin_eq : Module.finrank F (foldedDual D) = r * (n - m) := by
        rw [hfin2, hm, Nat.mul_sub]
      have h := pred_div_eq_div_sub_one_of_dvd hr hk2_pos ⟨n - m, hfin_eq⟩
      rw [hfin_eq, Nat.mul_div_right (n - m) hr] at h
      rw [hfin_eq]; exact h
    have hm_lt : m < n := by
      by_contra hge
      have hnm : n ≤ m := Nat.not_lt.mp hge
      have : r * n ≤ r * m := Nat.mul_le_mul_left r hnm
      omega
    have hcard_eq : n - (Module.finrank F (foldedDual D) - 1) / r - 1 =
        (Module.finrank F D - 1) / r + 1 := by
      rw [hdiv1, hdiv2]; omega
    intro I hI
    rw [hcard_eq] at hI ⊢
    have hrk_I := hQMDS_G I hI
    have hsz : r * ((Module.finrank F D - 1) / r + 1) = Module.finrank F D := by
      rw [hdiv1, hm]; congr 1; omega
    rw [hrk_I, hsz]
  refine ⟨fun h ↦ ?_, hfwd C hC hCdual⟩
  have h2 := hfwd (foldedDual C) hCdual (by rwa [foldedDual_foldedDual]) h
  rwa [foldedDual_foldedDual] at h2

private lemma proper_nontrivial_code_params {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    0 < Module.finrank F C ∧ 0 < Module.finrank F (foldedDual C) ∧
      Module.finrank F C < r * n ∧ Module.finrank F C / r < n ∧
      foldedMinDist C ≤ n - (Module.finrank F C - 1) / r ∧
      foldedMinDist (foldedDual C) ≤ Module.finrank F C / r + 1 := by
  have hk_pos : 0 < Module.finrank F C := by
    have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    exact Module.finrank_pos
  have hk2_pos : 0 < Module.finrank F (foldedDual C) := by
    have hnt : Nontrivial (foldedDual C) := Submodule.nontrivial_iff_ne_bot.mpr hCdual
    exact Module.finrank_pos
  have hfin2 := finrank_foldedDual C
  have hk_lt : Module.finrank F C < r * n := by omega
  have hd1 := folded_singleton_bound_dist hC hr
  have hd2 := folded_singleton_bound_dual_dist hCdual hr
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  have hq_lt : Module.finrank F C / r < n := by
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  exact ⟨hk_pos, hk2_pos, hk_lt, hq_lt, hd1, hd2⟩

/-- **Proposition 14 (`\label{prop d+d dual}`, distance-sum dichotomy)**: for a nontrivial proper
folded linear code `C` (`0 < dim(C) < r * n`) with `1 ≤ r`:
- if `r ∣ dim(C)`, then `d + d^⊥ = n + 2` or `d + d^⊥ ≤ n`;
- if `¬ (r ∣ dim(C))`, then `d + d^⊥ ≤ n + 1`. -/
theorem foldedMinDist_add_foldedDual_cases {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    (r ∣ Module.finrank F C ∧
      (foldedMinDist C + foldedMinDist (foldedDual C) = n + 2 ∨
        foldedMinDist C + foldedMinDist (foldedDual C) ≤ n)) ∨
    (¬ r ∣ Module.finrank F C ∧
      foldedMinDist C + foldedMinDist (foldedDual C) ≤ n + 1) := by
  obtain ⟨hk_pos, hk2_pos, hk_lt, hq_lt, hd1, hd2⟩ := proper_nontrivial_code_params hr hC hCdual
  have hfin2 := finrank_foldedDual C
  by_cases hdvd : r ∣ Module.finrank F C
  · refine Or.inl ⟨hdvd, ?_⟩
    have hq_pos : 1 ≤ Module.finrank F C / r := Nat.div_pos (Nat.le_of_dvd hk_pos hdvd) hr
    have hpred := pred_div_eq_div_sub_one_of_dvd hr hk_pos hdvd
    rw [hpred] at hd1
    have hsum : foldedMinDist C + foldedMinDist (foldedDual C) ≤ n + 2 := by
      generalize Module.finrank F C / r = q at hq_pos hq_lt hd1 hd2
      omega
    by_cases heq : foldedMinDist C + foldedMinDist (foldedDual C) = n + 2
    · exact Or.inl heq
    · by_cases heq1 : foldedMinDist C + foldedMinDist (foldedDual C) = n + 1
      · exfalso
        have hdvd2 : r ∣ Module.finrank F (foldedDual C) := by
          rw [hfin2]; exact Nat.dvd_sub (dvd_mul_right r n) hdvd
        have hpred2 := pred_div_eq_div_sub_one_of_dvd hr hk2_pos hdvd2
        have hdiv2 : Module.finrank F (foldedDual C) / r = n - Module.finrank F C / r := by
          obtain ⟨m, hm⟩ := hdvd
          have hsub_mul : r * n - r * m = r * (n - m) := (Nat.mul_sub r n m).symm
          rw [hfin2, hm, hsub_mul, Nat.mul_div_right _ hr, Nat.mul_div_right m hr]
        have hd2_bound := folded_singleton_bound_dist hCdual hr
        rw [hpred2, hdiv2] at hd2_bound
        have hcases_eq :
            (foldedMinDist C = n - (Module.finrank F C / r - 1) ∧
              foldedMinDist (foldedDual C) = Module.finrank F C / r) ∨
            (foldedMinDist C = n - Module.finrank F C / r ∧
              foldedMinDist (foldedDual C) = Module.finrank F C / r + 1) := by
          generalize Module.finrank F C / r = q at hq_pos hq_lt hd1 hd2 hd2_bound heq1
          omega
        rcases hcases_eq with ⟨hC_mds, hD_not⟩ | ⟨hC_not, hD_mds⟩
        · have hMDS : IsFoldedMDS C := ⟨⟨hr, hC, by rw [hpred]; exact hC_mds⟩, hdvd⟩
          have hMDS2 : IsFoldedMDS (foldedDual C) := (isFoldedMDS_foldedDual_iff hC hCdual).mpr hMDS
          have hd2_eq := hMDS2.1.2.2
          rw [hpred2, hdiv2] at hd2_eq
          generalize Module.finrank F C / r = q at hq_pos hq_lt hd2_eq hD_not
          omega
        · have hMDS2 : IsFoldedMDS (foldedDual C) :=
            ⟨⟨hr, hCdual, by
              rw [hpred2, hdiv2]
              generalize Module.finrank F C / r = q at hq_pos hq_lt hD_mds ⊢
              omega⟩, hdvd2⟩
          have hMDS : IsFoldedMDS C := (isFoldedMDS_foldedDual_iff hC hCdual).mp hMDS2
          have hd1_eq := hMDS.1.2.2
          rw [hpred] at hd1_eq
          generalize Module.finrank F C / r = q at hq_pos hq_lt hd1_eq hC_not
          omega
      · exact Or.inr (by omega)
  · refine Or.inr ⟨hdvd, ?_⟩
    rw [(pred_div_eq_div_iff_not_dvd hr hk_pos).mpr hdvd] at hd1
    generalize Module.finrank F C / r = q at hq_lt hd1 hd2
    omega

/-- **Proposition 14, Item 1 (`\label{prop d+d dual}`)**: for `1 ≤ r` and a nontrivial proper
folded linear code `C`, `C` is MDS iff `d + d^⊥ = n + 2`. -/
theorem isFoldedMDS_iff_foldedMinDist_add_foldedDual {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    IsFoldedMDS C ↔ foldedMinDist C + foldedMinDist (foldedDual C) = n + 2 := by
  obtain ⟨hk_pos, hk2_pos, hk_lt, hq_lt, hd1, hd2⟩ := proper_nontrivial_code_params hr hC hCdual
  have hfin2 := finrank_foldedDual C
  constructor
  · rintro ⟨⟨_, _, heq1⟩, hdvd⟩
    have hMDS2 := (isFoldedMDS_foldedDual_iff hC hCdual).mpr ⟨⟨hr, hC, heq1⟩, hdvd⟩
    have heq2 := hMDS2.1.2.2
    have hq_pos : 1 ≤ Module.finrank F C / r := Nat.div_pos (Nat.le_of_dvd hk_pos hdvd) hr
    have hpred := pred_div_eq_div_sub_one_of_dvd hr hk_pos hdvd
    have hdvd2 : r ∣ Module.finrank F (foldedDual C) := by
      rw [hfin2]; exact Nat.dvd_sub (dvd_mul_right r n) hdvd
    have hpred2 := pred_div_eq_div_sub_one_of_dvd hr hk2_pos hdvd2
    have hdiv2 : Module.finrank F (foldedDual C) / r = n - Module.finrank F C / r := by
      obtain ⟨m, hm⟩ := hdvd
      have hsub_mul : r * n - r * m = r * (n - m) := (Nat.mul_sub r n m).symm
      rw [hfin2, hm, hsub_mul, Nat.mul_div_right _ hr, Nat.mul_div_right m hr]
    rw [hpred] at heq1
    rw [hpred2, hdiv2] at heq2
    generalize Module.finrank F C / r = q at hq_pos hq_lt heq1 heq2
    omega
  · intro hsum
    have hcases := foldedMinDist_add_foldedDual_cases hr hC hCdual
    rcases hcases with ⟨hdvd, _⟩ | ⟨_, hle⟩
    · refine ⟨⟨hr, hC, ?_⟩, hdvd⟩
      have hq_pos : 1 ≤ Module.finrank F C / r := Nat.div_pos (Nat.le_of_dvd hk_pos hdvd) hr
      have hpred := pred_div_eq_div_sub_one_of_dvd hr hk_pos hdvd
      rw [hpred] at hd1 ⊢
      generalize Module.finrank F C / r = q at hq_pos hq_lt hd1 hd2
      omega
    · omega

/-- **Proposition 14, Item 2 (`\label{prop d+d dual}`)**: for `1 ≤ r` and a nontrivial proper
folded linear code `C`, `C` is dually QMDS and `¬ (r ∣ dim(C))` iff `d + d^⊥ = n + 1`. -/
theorem isDuallyQMDS_and_not_dvd_iff_foldedMinDist_add_foldedDual
    {C : LinearArrayCode F (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hC : C ≠ ⊥) (hCdual : foldedDual C ≠ ⊥) :
    (IsDuallyQMDS C ∧ ¬ r ∣ Module.finrank F C) ↔
      foldedMinDist C + foldedMinDist (foldedDual C) = n + 1 := by
  obtain ⟨hk_pos, _, hk_lt, hq_lt, hd1, hd2⟩ := proper_nontrivial_code_params hr hC hCdual
  have hfin2 := finrank_foldedDual C
  have hmul_comm : n * r = r * n := Nat.mul_comm n r
  have hpred2 : (Module.finrank F (foldedDual C) - 1) / r = n - 1 - Module.finrank F C / r := by
    rw [hfin2]
    have hmod : Module.finrank F C = r * (Module.finrank F C / r) + Module.finrank F C % r :=
      (Nat.div_add_mod _ r).symm
    have hrem : Module.finrank F C % r < r := Nat.mod_lt _ hr
    have hnum : r * n - Module.finrank F C - 1 =
        (r - 1 - Module.finrank F C % r) + (n - 1 - Module.finrank F C / r) * r := by
      have hsum_n : Module.finrank F C / r + 1 + (n - 1 - Module.finrank F C / r) = n := by omega
      have hrn : r * n = r * (Module.finrank F C / r + 1 + (n - 1 - Module.finrank F C / r)) :=
        congrArg (r * ·) hsum_n.symm
      rw [hrn, mul_add, mul_add, mul_one, mul_comm r (n - 1 - Module.finrank F C / r)]
      omega
    rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
  constructor
  · rintro ⟨⟨⟨_, _, heq1⟩, ⟨_, _, heq2⟩⟩, hndvd⟩
    rw [(pred_div_eq_div_iff_not_dvd hr hk_pos).mpr hndvd] at heq1
    rw [hpred2] at heq2
    generalize Module.finrank F C / r = q at hq_lt heq1 heq2
    omega
  · intro hsum
    have hcases := foldedMinDist_add_foldedDual_cases hr hC hCdual
    rcases hcases with ⟨hdvd, heq2 | hle⟩ | ⟨hndvd, _⟩
    · omega
    · omega
    · rw [(pred_div_eq_div_iff_not_dvd hr hk_pos).mpr hndvd] at hd1
      refine ⟨⟨⟨hr, hC, ?_⟩, ⟨hr, hCdual, ?_⟩⟩, hndvd⟩
      · rw [(pred_div_eq_div_iff_not_dvd hr hk_pos).mpr hndvd]
        generalize Module.finrank F C / r = q at hq_lt hd1 hd2
        omega
      · rw [hpred2]
        generalize Module.finrank F C / r = q at hq_lt hd1 hd2
        omega

end MDSDualityAndDistanceSum

/-! ### 3. Example 10: a `[3, 3, 4, 2]` QMDS code whose dual is not QMDS -/

section Example10

variable (F : Type*) [Field F]

/-- Generator matrix `G` of the `[3, 3, 4, 2]` QMDS code from Example 10
(`\label{example qmds 1}`). -/
def example10GenMatrix : Matrix (Fin 4) (Fin 3 × Fin 3) F :=
  Matrix.of fun row p ↦
    match row.1, p.1.1, p.2.1 with
    | 0, 0, 0 => 1 | 0, 1, 0 => 1
    | 1, 0, 1 => 1 | 1, 1, 1 => 1
    | 2, 0, 2 => 1 | 2, 2, 1 => 1
    | 3, 0, 0 => 1 | 3, 1, 1 => 1 | 3, 2, 0 => 1
    | _, _, _ => 0

@[simp]
theorem example10GenMatrix_apply (row : Fin 4) (p : Fin 3 × Fin 3) :
    example10GenMatrix F row p =
      match row.1, p.1.1, p.2.1 with
      | 0, 0, 0 => 1 | 0, 1, 0 => 1
      | 1, 0, 1 => 1 | 1, 1, 1 => 1
      | 2, 0, 2 => 1 | 2, 2, 1 => 1
      | 3, 0, 0 => 1 | 3, 1, 1 => 1 | 3, 2, 0 => 1
      | _, _, _ => 0 := rfl

/-- The `[3, 3, 4, 2]` folded linear code over `F` from Example 10 (`\label{example qmds 1}`). -/
noncomputable def example10Code : LinearArrayCode F (Fin 3) (Fin 3) :=
  (example10GenMatrix F).generatedBy.comap
    (arrayFlattenLinearEquiv F (Fin 3) (Fin 3)).toLinearMap

theorem isFoldedGeneratorMatrix_example10Code :
    IsFoldedGeneratorMatrix (example10GenMatrix F) (example10Code F) := by
  rw [isFoldedGeneratorMatrix_def, flattenCode_def, example10Code,
    Submodule.map_comap_eq_of_surjective (arrayFlattenLinearEquiv F (Fin 3) (Fin 3)).surjective]

theorem finrank_example10Code : Module.finrank F (example10Code F) = 4 := by
  rw [← (isFoldedGeneratorMatrix_example10Code F).rank_eq]
  have hli : LinearIndependent F (example10GenMatrix F).row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h02 := congrFun ha (0, 2)
    have h01 := congrFun ha (0, 1)
    have h20 := congrFun ha (2, 0)
    have h10 := congrFun ha (1, 0)
    simp [Fin.sum_univ_four, example10GenMatrix] at h02 h01 h20 h10
    fin_cases i <;> simp [h02, h01, h20, h10]
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_unique_block_of_weight_one {w : Fin 3 → (Fin 3 → F)}
    (hw : foldedWeight w = 1) : ∃! i : Fin 3, w i ≠ 0 := by
  classical
  rw [foldedWeight_eq_card_filter, Finset.card_eq_one] at hw
  obtain ⟨i, hi⟩ := hw
  refine ⟨i, ?_, fun k hk ↦ ?_⟩
  · have : i ∈ Finset.univ.filter fun x ↦ w x ≠ 0 := by rw [hi]; exact Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp this).2
  · have : k ∈ Finset.univ.filter fun x ↦ w x ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hi, Finset.mem_singleton] at this
    exact this

theorem foldedMinDist_example10Code : foldedMinDist (example10Code F) = 2 := by
  have hne : example10Code F ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank F (example10Code F) = 0 := by rw [hbot]; simp
    have h4 := finrank_example10Code F
    omega
  have hub : foldedMinDist (example10Code F) ≤ 2 := by
    have hle := folded_singleton_bound_dist hne (by decide : 1 ≤ 3)
    rw [finrank_example10Code F] at hle
    omega
  have hlb : 2 ≤ foldedMinDist (example10Code F) := by
    rw [le_foldedMinDist_iff hne]
    intro c hc hc0
    have hflat : arrayFlattenLinearEquiv F (Fin 3) (Fin 3) c ∈
        (example10GenMatrix F).generatedBy := by
      rw [(isFoldedGeneratorMatrix_example10Code F).eq,
        mem_flattenCode, LinearEquiv.symm_apply_apply]
      exact hc
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
    have hc_entry : ∀ i j : Fin 3, c i j = (a ᵥ* example10GenMatrix F) (i, j) := by
      intro i j
      have := congrFun ha (i, j)
      simpa using this.symm
    have ha_ne : a ≠ 0 := by
      rintro rfl
      apply hc0
      ext i j
      rw [hc_entry i j]
      simp
    by_contra hlt
    have hlt' : foldedWeight c < 2 := Nat.lt_of_not_ge hlt
    have hwt1 : foldedWeight c = 1 := by
      have hpos : 0 < foldedWeight c := by
        by_contra h0
        have : foldedWeight c = 0 := by omega
        exact hc0 (foldedWeight_eq_zero_iff.mp this)
      omega
    obtain ⟨i0, _, hi0_uniq⟩ := exists_unique_block_of_weight_one F hwt1
    fin_cases i0
    · have hb1 : c 1 = 0 := by
        by_contra h1; exact absurd (hi0_uniq 1 h1) (by decide)
      have hb2 : c 2 = 0 := by
        by_contra h2; exact absurd (hi0_uniq 2 h2) (by decide)
      have h10 := congrFun hb1 0
      have h11 := congrFun hb1 1
      have h20 := congrFun hb2 0
      have h21 := congrFun hb2 1
      rw [hc_entry 1 0] at h10
      rw [hc_entry 1 1] at h11
      rw [hc_entry 2 0] at h20
      rw [hc_entry 2 1] at h21
      have ha0 : a 0 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h10
      have ha2 : a 2 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h21
      have ha3 : a 3 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h20
      have ha13 : a 1 + a 3 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h11
      have ha1 : a 1 = 0 := by rw [ha3, add_zero] at ha13; exact ha13
      apply ha_ne
      ext r
      fin_cases r
      · exact ha0
      · exact ha1
      · exact ha2
      · exact ha3
    · have hb0 : c 0 = 0 := by
        by_contra h0; exact absurd (hi0_uniq 0 h0) (by decide)
      have hb2 : c 2 = 0 := by
        by_contra h2; exact absurd (hi0_uniq 2 h2) (by decide)
      have h00 := congrFun hb0 0
      have h01 := congrFun hb0 1
      have h02 := congrFun hb0 2
      have h20 := congrFun hb2 0
      rw [hc_entry 0 0] at h00
      rw [hc_entry 0 1] at h01
      rw [hc_entry 0 2] at h02
      rw [hc_entry 2 0] at h20
      have ha1 : a 1 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h01
      have ha2 : a 2 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h02
      have ha3 : a 3 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h20
      have ha03 : a 0 + a 3 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h00
      have ha0 : a 0 = 0 := by rw [ha3, add_zero] at ha03; exact ha03
      apply ha_ne
      ext r
      fin_cases r
      · exact ha0
      · exact ha1
      · exact ha2
      · exact ha3
    · have hb0 : c 0 = 0 := by
        by_contra h0; exact absurd (hi0_uniq 0 h0) (by decide)
      have hb1 : c 1 = 0 := by
        by_contra h1; exact absurd (hi0_uniq 1 h1) (by decide)
      have h00 := congrFun hb0 0
      have h01 := congrFun hb0 1
      have h02 := congrFun hb0 2
      have h10 := congrFun hb1 0
      rw [hc_entry 0 0] at h00
      rw [hc_entry 0 1] at h01
      rw [hc_entry 0 2] at h02
      rw [hc_entry 1 0] at h10
      have ha0 : a 0 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h10
      have ha1 : a 1 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h01
      have ha2 : a 2 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h02
      have ha03 : a 0 + a 3 = 0 := by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four, example10GenMatrix] using h00
      have ha3 : a 3 = 0 := by rw [ha0, zero_add] at ha03; exact ha03
      apply ha_ne
      ext r
      fin_cases r
      · exact ha0
      · exact ha1
      · exact ha2
      · exact ha3
  omega

/-- Example 10 (`\label{example qmds 1}`): `example10Code F` is QMDS of type `[3, 3, 4, 2]`. -/
theorem isQMDS_example10Code : IsQMDS (example10Code F) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hbot
    have h0 : Module.finrank F (example10Code F) = 0 := by rw [hbot]; simp
    have h4 := finrank_example10Code F
    omega
  · rw [foldedMinDist_example10Code F, finrank_example10Code F]

/-- Example 10 (`\label{example qmds 1}`): the dual of `example10Code F` has parameters
`[3, 3, 5, 1]` and is not QMDS. -/
theorem not_isQMDS_foldedDual_example10Code : ¬ IsQMDS (foldedDual (example10Code F)) := by
  rintro ⟨_, _, hd⟩
  have hfin2 : Module.finrank F (foldedDual (example10Code F)) = 5 := by
    rw [finrank_foldedDual, finrank_example10Code F]
  let w : Fin 3 → (Fin 3 → F) := fun i j ↦ if i.1 = 1 ∧ j.1 = 2 then 1 else 0
  have hw_mem : w ∈ foldedDual (example10Code F) := by
    rw [mem_foldedDual]
    intro c hc
    have hflat : arrayFlattenLinearEquiv F (Fin 3) (Fin 3) c ∈
        (example10GenMatrix F).generatedBy := by
      rw [(isFoldedGeneratorMatrix_example10Code F).eq,
        mem_flattenCode, LinearEquiv.symm_apply_apply]
      exact hc
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
    have h12 : c 1 2 = 0 := by
      have := congrFun ha (1, 2)
      simp [Matrix.vecMul, dotProduct, example10GenMatrix] at this
      simpa using this.symm
    simp [Fin.sum_univ_three, dotProduct, w, h12]
  have hw_ne : w ≠ 0 := by
    intro h
    have := congrFun (congrFun h 1) 2
    simp [w] at this
  have hwt1 : foldedWeight w = 1 := by
    classical
    have hflt : (Finset.univ.filter fun i : Fin 3 ↦ w i ≠ 0) = {1} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      fin_cases i
      · simp [w, funext_iff]
      · simp only [Finset.mem_univ, true_and, ne_eq]
        refine ⟨fun _ ↦ rfl, fun _ h ↦ ?_⟩
        have := congrFun h 2
        simp [w] at this
      · simp [w, funext_iff]
    rw [foldedWeight_eq_card_filter, hflt, Finset.card_singleton]
  have hd_le := foldedMinDist_le_foldedWeight hw_mem hw_ne
  rw [hwt1, hd, hfin2] at hd_le
  omega

end Example10

end Papers.arxiv_2406_13355
