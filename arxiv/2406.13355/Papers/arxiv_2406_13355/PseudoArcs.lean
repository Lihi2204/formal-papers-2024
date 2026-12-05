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

public import Papers.arxiv_2406_13355.MatrixCharacterization

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Pseudo Arcs: Geometric Correspondence and Equivalence Bijection

This module formalizes Section 7 (`\label{sec pseudo arcs}`) of `arXiv:2406.13355v1`, establishing
the finite-geometry correspondence between linear codes in the folded Hamming distance and
nondegenerate pseudo arcs.

## Main declarations

* `HasDirectSumSubspaces`, `IsPseudoArc`, `IsNondegeneratePseudoArc`: pseudo arcs of type
  `[n, r, m, t]` and nondegeneracy (Definitions 46 and 49, `\label{def pseudo arcs}`,
  `\label{def degenerate pseudo arc}`).
* `IsPseudoArcBasis`, `pseudoArcParityMatrix`, `codeOfPseudoArcBasis`, `pseudoArcOfParityMatrix`:
  the bidirectional correspondence between pseudo arcs with chosen bases and folded linear codes
  with parity-check matrices (Definition 50, `\label{def corresp pseudo arcs}`).
* `isPseudoArc_codeOfPseudoArcBasis_params`, `isPseudoArc_pseudoArcOfParityMatrix`: exact
  parameter correspondence `k = r * n - m` and `d = t + 1` (Theorem 10,
  `\label{th parameters pseudo arcs}`).
* `IsPseudoArcEquivalent`, `pseudoArcEquivSetoid`: equivalence of pseudo arcs and invariance of
  pseudo-arc parameters and nondegeneracy (Definition 52, `\label{def equivalence pseudo arcs}`).
* `IsPseudoArcEquivalent.isFoldedEquivalent_codeOfPseudoArcBasis`,
  `IsFoldedEquivalent.isPseudoArcEquivalent_pseudoArcOfParityMatrix`: equivalence preservation in
  both directions (Theorem 11, `\label{th bijection pseudo arcs}`).
* `foldedCodePseudoArcEquiv`: explicit bijection between equivalence classes of folded linear
  codes of type `[n, r, k, d]` (`1 ≤ r`, `k < r * n`, `2 ≤ d`) and equivalence classes of
  nondegenerate pseudo arcs of type `[n, r, r * n - k, d - 1]` (Corollary 53).

## Source correspondence

* `main.tex` (`arXiv:2406.13355v1`), Section 7
  (`\label{sec pseudo arcs}`): Definition 46 (`\label{def pseudo arcs}`), Definition 49
  (`\label{def degenerate pseudo arc}`), Definition 50 (`\label{def corresp pseudo arcs}`),
  Theorem 10 (`\label{th parameters pseudo arcs}`), Definition 52
  (`\label{def equivalence pseudo arcs}`), Theorem 11 (`\label{th bijection pseudo arcs}`),
  Corollary 53.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

/-! ### 1. Pseudo arcs and nondegeneracy (Definitions 46 and 49) -/

section PseudoArcDefs

variable {F : Type*} [Field F] {n m r t : ℕ}

/-- A family `H : Fin n → Submodule F (Fin m → F)` has **any `t` subspaces in direct sum**
(`\label{def pseudo arcs}`) if for every `i : Fin n` and every `(t - 1)`-element subset `J` of
`Fin n` avoiding `i`, `H i` is disjoint from `⨆ j ∈ J, H j`. -/
def HasDirectSumSubspaces (H : Fin n → Submodule F (Fin m → F)) (t : ℕ) : Prop :=
  ∀ (i : Fin n) (J : Finset (Fin n)),
    i ∉ J → J.card = t - 1 → Disjoint (H i) (⨆ j ∈ J, H j)

/-- Any family of subspaces trivially has any `1` subspace in direct sum. -/
theorem hasDirectSumSubspaces_one (H : Fin n → Submodule F (Fin m → F)) :
    HasDirectSumSubspaces H 1 := by
  intro i J _ hJ
  obtain rfl : J = ∅ := Finset.card_eq_zero.mp hJ
  simp

private lemma mem_iSup_finset_iff_exists_sum {J : Finset (Fin n)}
    {H : Fin n → Submodule F (Fin m → F)} {x : Fin m → F} :
    x ∈ ⨆ j ∈ J, H j ↔ ∃ w : Fin n → (Fin m → F), (∀ j ∈ J, w j ∈ H j) ∧ ∑ j ∈ J, w j = x := by
  classical
  induction J using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot, IsEmpty.forall_iff,
      implies_true, Finset.sum_empty, true_and]
    exact ⟨fun hx ↦ ⟨fun _ ↦ 0, hx.symm⟩, fun ⟨_, hw⟩ ↦ hw.symm⟩
  | @insert a S ha ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ := ih.mp hv
      refine ⟨fun j ↦ if j = a then u else w j, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hjS
        · simp [hu]
        · have hne : j ≠ a := fun h ↦ ha (h ▸ hjS)
          simp [hne, hw j hjS]
      · rw [Finset.sum_insert ha]
        simp only [↓reduceIte, add_right_inj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
        simp [hne]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w a, hw a (Finset.mem_insert_self a S), ∑ j ∈ S, w j,
        ih.mpr ⟨w, fun j hj ↦ hw j (Finset.mem_insert_of_mem hj), rfl⟩,
        (Finset.sum_insert ha).symm⟩

/-- For `1 ≤ t`, `HasDirectSumSubspaces H t` holds iff on every `t`-element subset `I` of `Fin n`,
any family of vectors `v idx ∈ H idx.1` summing to `0` vanishes identically. -/
theorem hasDirectSumSubspaces_iff_forall_sum_eq_zero
    {H : Fin n → Submodule F (Fin m → F)} {t : ℕ} (ht : 1 ≤ t) :
    HasDirectSumSubspaces H t ↔
      ∀ I : Finset (Fin n), I.card = t →
        ∀ v : I → (Fin m → F), (∀ idx : I, v idx ∈ H idx.1) →
          ∑ idx : I, v idx = 0 → ∀ idx : I, v idx = 0 := by
  classical
  constructor
  · intro hds I hI v hv hsum idx₀
    let J : Finset (Fin n) := I.erase idx₀.1
    have hiJ : idx₀.1 ∉ J := Finset.notMem_erase idx₀.1 I
    have hJ : J.card = t - 1 := by rw [Finset.card_erase_of_mem idx₀.2, hI]
    have hv_eq : v idx₀ = -∑ idx ∈ Finset.univ.erase idx₀, v idx := by
      have hadd := Finset.add_sum_erase Finset.univ v (Finset.mem_univ idx₀)
      rw [hsum] at hadd; exact eq_neg_of_add_eq_zero_left hadd
    have hv_sup : v idx₀ ∈ ⨆ j ∈ J, H j := by
      rw [hv_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun idx hidx ↦ ?_)
      have hne : idx.1 ≠ idx₀.1 := fun h ↦ (Finset.mem_erase.mp hidx).1 (Subtype.ext h)
      exact Submodule.mem_iSup_of_mem idx.1
        (Submodule.mem_iSup_of_mem (Finset.mem_erase.mpr ⟨hne, idx.2⟩) (hv idx))
    have hmem_inf : v idx₀ ∈ H idx₀.1 ⊓ (⨆ j ∈ J, H j) := ⟨hv idx₀, hv_sup⟩
    rw [disjoint_iff.mp (hds idx₀.1 J hiJ hJ)] at hmem_inf
    exact (Submodule.mem_bot F).mp hmem_inf
  · intro hall i J hiJ hJ
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hx_i, hx_sup⟩
    obtain ⟨w, hw, rfl⟩ := mem_iSup_finset_iff_exists_sum.mp hx_sup
    let I : Finset (Fin n) := insert i J
    have hI : I.card = t := by rw [Finset.card_insert_of_notMem hiJ, hJ]; omega
    let v : I → (Fin m → F) := fun idx ↦ if idx.1 = i then -∑ j ∈ J, w j else w idx.1
    have hv_mem : ∀ idx : I, v idx ∈ H idx.1 := by
      intro idx; dsimp only [v]; split_ifs with h
      · rw [h]; exact Submodule.neg_mem _ hx_i
      · exact hw idx.1 ((Finset.mem_insert.mp idx.2).resolve_left h)
    have hsum : ∑ idx : I, v idx = 0 := by
      let idx_i : I := ⟨i, Finset.mem_insert_self i J⟩
      rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ idx_i)]
      have hfirst : v idx_i = -∑ j ∈ J, w j := by simp [v, idx_i]
      have hrest : ∑ idx ∈ Finset.univ.erase idx_i, v idx = ∑ j ∈ J, w j := by
        refine Finset.sum_bij (fun (idx : I) _ ↦ idx.1) (fun idx hidx ↦ ?_)
          (fun _ _ _ _ hab ↦ Subtype.ext hab) (fun j hj ↦ ?_) (fun idx hidx ↦ ?_)
        · have hne : idx.1 ≠ i := fun h ↦ (Finset.mem_erase.mp hidx).1 (Subtype.ext h)
          exact (Finset.mem_insert.mp idx.2).resolve_left hne
        · refine ⟨⟨j, Finset.mem_insert_of_mem hj⟩, ?_, rfl⟩
          rw [Finset.mem_erase]
          exact ⟨fun h ↦ hiJ ((show j = i from congrArg Subtype.val h) ▸ hj), Finset.mem_univ _⟩
        · have hne : idx.1 ≠ i := fun h ↦ (Finset.mem_erase.mp hidx).1 (Subtype.ext h)
          simp [v, hne]
      rw [hfirst, hrest, neg_add_cancel]
    simpa [v] using hall I hI v hv_mem hsum ⟨i, Finset.mem_insert_self i J⟩

/-- **Definition 46 (`\label{def pseudo arcs}`)**: a family `H : Fin n → Submodule F (Fin m → F)`
is a **pseudo arc of type `[n, r, m, t]`** if `1 ≤ r`, `1 ≤ t ≤ n`, each `H i` has dimension `r`,
any `t` of the subspaces are in direct sum, and `t` is the maximum positive integer (`≤ n`) with
this property. -/
def IsPseudoArc (H : Fin n → Submodule F (Fin m → F)) (r t : ℕ) : Prop :=
  1 ≤ r ∧ 1 ≤ t ∧ t ≤ n ∧ (∀ i : Fin n, Module.finrank F (H i) = r) ∧
    HasDirectSumSubspaces H t ∧ ∀ t' : ℕ, t' ≤ n → HasDirectSumSubspaces H t' → t' ≤ t

/-- **Definition 49 (`\label{def degenerate pseudo arc}`)**: a pseudo arc
`H : Fin n → Submodule F (Fin m → F)` is **nondegenerate** if `∑ i, H i = F^m` (`⨆ i, H i = ⊤`). -/
def IsNondegeneratePseudoArc (H : Fin n → Submodule F (Fin m → F)) : Prop :=
  (⨆ i : Fin n, H i) = ⊤

/-- Definitional equation for `IsNondegeneratePseudoArc`. -/
theorem isNondegeneratePseudoArc_def (H : Fin n → Submodule F (Fin m → F)) :
    IsNondegeneratePseudoArc H ↔ (⨆ i : Fin n, H i) = ⊤ := Iff.rfl

end PseudoArcDefs

/-! ### 2. Correspondence with folded linear codes and parameters (Def. 50, Thm. 10) -/

section PseudoArcCorrespondence

variable {F : Type*} [Field F] {n m r t k : ℕ}

/-- **Definition 50 (`\label{def corresp pseudo arcs}`, basis of a pseudo arc)**:
`h : Fin n → Fin r → (Fin m → F)` is a basis of `H : Fin n → Submodule F (Fin m → F)` if for
every `i : Fin n`, `h i 0, ..., h i (r - 1)` are linearly independent and span `H i`. -/
def IsPseudoArcBasis (H : Fin n → Submodule F (Fin m → F)) (r : ℕ)
    (h : Fin n → Fin r → (Fin m → F)) : Prop :=
  ∀ i : Fin n, LinearIndependent F (h i) ∧ Submodule.span F (Set.range (h i)) = H i

/-- Every family of `r`-dimensional subspaces `H : Fin n → Submodule F (Fin m → F)` admits a
basis `h : Fin n → Fin r → (Fin m → F)`. -/
theorem exists_isPseudoArcBasis {H : Fin n → Submodule F (Fin m → F)}
    (hdim : ∀ i : Fin n, Module.finrank F (H i) = r) :
    ∃ h : Fin n → Fin r → (Fin m → F), IsPseudoArcBasis H r h := by
  let b : ∀ i : Fin n, Module.Basis (Fin r) F (H i) :=
    fun i ↦ (Module.finBasis F (H i)).reindex (finCongr (hdim i))
  refine ⟨fun i j ↦ ((b i) j : Fin m → F), fun i ↦ ⟨?_, ?_⟩⟩
  · exact (b i).linearIndependent.map' (H i).subtype (Submodule.ker_subtype (H i))
  · have hrange : Set.range (fun j : Fin r ↦ ((b i) j : Fin m → F)) =
        (H i).subtype '' Set.range (b i) := by ext x; simp [Set.mem_image]
    rw [hrange, Submodule.span_image, (b i).span_eq, Submodule.map_top, Submodule.range_subtype]

/-- **Definition 50 (`\label{def corresp pseudo arcs}`, `H_h`)**: the `m × (rn)` matrix whose
`((i, j))`-th column is `h i j`. -/
def pseudoArcParityMatrix (h : Fin n → Fin r → (Fin m → F)) :
    Matrix (Fin m) (Fin n × Fin r) F :=
  Matrix.of fun row p ↦ h p.1 p.2 row

omit [Field F] in
/-- Entry evaluation of `pseudoArcParityMatrix`. -/
@[simp]
theorem pseudoArcParityMatrix_apply (h : Fin n → Fin r → (Fin m → F))
    (row : Fin m) (p : Fin n × Fin r) :
    pseudoArcParityMatrix h row p = h p.1 p.2 row := rfl

/-- **Definition 50 (`\label{def corresp pseudo arcs}`, `C_h`)**: the folded linear code in
`Fin n → (Fin r → F)` with parity-check matrix `pseudoArcParityMatrix h`. -/
noncomputable def codeOfPseudoArcBasis (h : Fin n → Fin r → (Fin m → F)) :
    LinearArrayCode F (Fin n) (Fin r) :=
  (pseudoArcParityMatrix h).checkedBy.comap
    (arrayFlattenLinearEquiv F (Fin n) (Fin r)).toLinearMap

/-- `pseudoArcParityMatrix h` is a parity-check matrix of `codeOfPseudoArcBasis h`. -/
theorem isFoldedParityCheckMatrix_pseudoArcParityMatrix (h : Fin n → Fin r → (Fin m → F)) :
    IsFoldedParityCheckMatrix (pseudoArcParityMatrix h) (codeOfPseudoArcBasis h) := by
  rw [isFoldedParityCheckMatrix_def, flattenCode_def, codeOfPseudoArcBasis,
    Submodule.map_comap_eq_of_surjective (arrayFlattenLinearEquiv F (Fin n) (Fin r)).surjective]

/-- **Definition 50 (`\label{def corresp pseudo arcs}`, `H_H`)**: the tuple of subspaces in
`Fin m → F` spanned by the `n` column blocks of an `m × (rn)` matrix `H`. -/
def pseudoArcOfParityMatrix (H : Matrix (Fin m) (Fin n × Fin r) F) :
    Fin n → Submodule F (Fin m → F) :=
  fun i ↦ Submodule.span F (Set.range fun j : Fin r ↦ fun row ↦ H row (i, j))

/-- Recovering `H` from `pseudoArcOfParityMatrix (pseudoArcParityMatrix h)`. -/
theorem pseudoArcOfParityMatrix_pseudoArcParityMatrix
    {H : Fin n → Submodule F (Fin m → F)} {h : Fin n → Fin r → (Fin m → F)}
    (hh : IsPseudoArcBasis H r h) :
    pseudoArcOfParityMatrix (pseudoArcParityMatrix h) = H :=
  funext fun i ↦ (hh i).2

/-- `pseudoArcOfParityMatrix H` is nondegenerate iff `H` has full row rank `m`. -/
theorem isNondegeneratePseudoArc_pseudoArcOfParityMatrix_iff
    (H : Matrix (Fin m) (Fin n × Fin r) F) :
    IsNondegeneratePseudoArc (pseudoArcOfParityMatrix H) ↔ H.rank = m := by
  have hsup : (⨆ i : Fin n, pseudoArcOfParityMatrix H i) = Hᵀ.generatedBy := by
    ext v
    rw [Matrix.mem_generatedBy_iff]
    have hsup_univ : (⨆ i : Fin n, pseudoArcOfParityMatrix H i) =
        ⨆ i ∈ (Finset.univ : Finset (Fin n)), pseudoArcOfParityMatrix H i := by
      refine iSup_congr fun i ↦ ?_
      simp
    rw [hsup_univ, mem_iSup_finset_iff_exists_sum]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hex : ∀ i : Fin n, ∃ c : Fin r → F,
          ∑ j : Fin r, c j • (fun row : Fin m ↦ H row (i, j)) = w i := by
        intro i
        have hmem := hw i (Finset.mem_univ i)
        rw [pseudoArcOfParityMatrix, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
        obtain ⟨c, hc⟩ := hmem
        exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
      choose c hc using hex
      refine ⟨fun p : Fin n × Fin r ↦ c p.1 p.2, ?_⟩
      ext row
      simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hc i, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul]
    · rintro ⟨a, rfl⟩
      refine ⟨fun i : Fin n ↦ ∑ j : Fin r, a (i, j) • (fun row : Fin m ↦ H row (i, j)),
        fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
      ext row
      simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [isNondegeneratePseudoArc_def, hsup]
  constructor
  · intro htop
    have hfin := congrArg (fun S : Submodule F (Fin m → F) ↦ Module.finrank F S) htop
    rwa [Matrix.finrank_generatedBy, Matrix.rank_transpose, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfin
  · intro hrk
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_generatedBy, Matrix.rank_transpose, hrk,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Each subspace of `pseudoArcOfParityMatrix H` has dimension `r` iff the corresponding `r`
columns of `H` are linearly independent. -/
theorem finrank_pseudoArcOfParityMatrix_eq_iff
    (H : Matrix (Fin m) (Fin n × Fin r) F) (i : Fin n) :
    Module.finrank F (pseudoArcOfParityMatrix H i) = r ↔
      LinearIndependent F (fun j : Fin r ↦ fun row : Fin m ↦ H row (i, j)) := by
  refine ⟨fun h ↦ linearIndependent_iff_card_eq_finrank_span.mpr ?_,
    fun h ↦ (finrank_span_eq_card h).trans (Fintype.card_fin r)⟩
  rw [Set.finrank]
  exact (Fintype.card_fin r).trans h.symm

private lemma blockCols_rank_eq_mul_iff_mulVec_eq_zero'
    (H : Matrix (Fin m) (Fin n × Fin r) F) (I : Finset (Fin n)) :
    (blockCols H I).rank = r * I.card ↔
      ∀ y : I × Fin r → F, blockCols H I *ᵥ y = 0 → y = 0 := by
  have hrk : Module.finrank F (LinearMap.range (blockCols H I)ᵀ.vecMulLinear) +
      Module.finrank F (LinearMap.ker (blockCols H I).mulVecLin) = r * I.card := by
    have h := (blockCols H I).mulVecLin.finrank_range_add_finrank_ker
    have h1 : Module.finrank F (LinearMap.range (blockCols H I).mulVecLin) =
        Module.finrank F (LinearMap.range (blockCols H I)ᵀ.vecMulLinear) := by
      rw [← Matrix.mulVecLin_transpose, Matrix.transpose_transpose]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      mul_comm, h1] at h
    exact h
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, Matrix.rank_transpose] at hrk
  constructor
  · intro hr y hy
    have hbot : LinearMap.ker (blockCols H I).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hmem : y ∈ LinearMap.ker (blockCols H I).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hy
    rwa [hbot, Submodule.mem_bot] at hmem
  · intro hinj
    have hbot : LinearMap.ker (blockCols H I).mulVecLin = ⊥ := by
      ext y; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
      exact ⟨hinj y, fun h ↦ h ▸ Matrix.mulVec_zero _⟩
    have hker0 : Module.finrank F (LinearMap.ker (blockCols H I).mulVecLin) = 0 := by
      rw [hbot]; simp
    omega

/-- **Key bridge lemma**: when each column block of `H` spans an `r`-dimensional subspace,
`HasDirectSumSubspaces (pseudoArcOfParityMatrix H) s` holds (`1 ≤ s`) iff every `s`-block
submatrix `blockCols H I` has full column rank `r * s`. -/
theorem hasDirectSumSubspaces_pseudoArcOfParityMatrix_iff
    (H : Matrix (Fin m) (Fin n × Fin r) F)
    (hdim : ∀ i : Fin n, Module.finrank F (pseudoArcOfParityMatrix H i) = r)
    {s : ℕ} (hs : 1 ≤ s) :
    HasDirectSumSubspaces (pseudoArcOfParityMatrix H) s ↔
      ∀ I : Finset (Fin n), I.card = s → (blockCols H I).rank = r * s := by
  have hli : ∀ i : Fin n, LinearIndependent F (fun j : Fin r ↦ fun row : Fin m ↦ H row (i, j)) :=
    fun i ↦ (finrank_pseudoArcOfParityMatrix_eq_iff H i).mp (hdim i)
  rw [hasDirectSumSubspaces_iff_forall_sum_eq_zero hs]
  refine forall₂_congr fun I hI ↦ ?_
  rw [← hI, blockCols_rank_eq_mul_iff_mulVec_eq_zero']
  have hmul_eq : ∀ y : I × Fin r → F,
      blockCols H I *ᵥ y = ∑ idx : I, ∑ j : Fin r,
        y (idx, j) • (fun row : Fin m ↦ H row (idx.1, j)) := by
    intro y; ext row
    simp only [Matrix.mulVec, dotProduct, blockCols_apply, Fintype.sum_prod_type, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  constructor
  · intro hall y hy
    rw [hmul_eq] at hy
    have hv_zero := hall (fun idx : I ↦ ∑ j : Fin r, y (idx, j) • (fun row ↦ H row (idx.1, j)))
      (fun idx ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hy
    ext ⟨idx, j⟩
    exact Fintype.linearIndependent_iff.mp (hli idx.1) (fun j' ↦ y (idx, j')) (hv_zero idx) j
  · intro hall v hv hsum
    have hex : ∀ idx : I, ∃ c : Fin r → F,
        ∑ j : Fin r, c j • (fun row : Fin m ↦ H row (idx.1, j)) = v idx := by
      intro idx
      have hmem :
          v idx ∈ Submodule.span F (Set.range fun j : Fin r ↦ fun row ↦ H row (idx.1, j)) :=
        hv idx
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
    choose c hc using hex
    have hy0 : (fun p : I × Fin r ↦ c p.1 p.2) = 0 := by
      apply hall; rw [hmul_eq]; simp_rw [hc]; exact hsum
    intro idx; rw [← hc idx]
    have hc0 : c idx = 0 := funext fun j ↦ congrFun hy0 (idx, j)
    simp [hc0]

/-- **Theorem 10, Item 1 (`\label{th parameters pseudo arcs}`)**: if `H` is a nondegenerate
pseudo arc of type `[n, r, m, t]` (`m < r * n`) with basis `h`, then `pseudoArcParityMatrix h` is
a parity-check matrix of `codeOfPseudoArcBasis h`, `dim(codeOfPseudoArcBasis h) = r * n - m`, and
`foldedMinDist (codeOfPseudoArcBasis h) = t + 1`. -/
theorem isPseudoArc_codeOfPseudoArcBasis_params
    {H : Fin n → Submodule F (Fin m → F)} {h : Fin n → Fin r → (Fin m → F)}
    (hH : IsPseudoArc H r t) (hnd : IsNondegeneratePseudoArc H)
    (hm : m < r * n) (hh : IsPseudoArcBasis H r h) :
    IsFoldedParityCheckMatrix (pseudoArcParityMatrix h) (codeOfPseudoArcBasis h) ∧
      Module.finrank F (codeOfPseudoArcBasis h) = r * n - m ∧
      foldedMinDist (codeOfPseudoArcBasis h) = t + 1 := by
  obtain ⟨_, ht1, htn, hdim, hds, hmax⟩ := hH
  let M := pseudoArcParityMatrix h
  let C := codeOfPseudoArcBasis h
  have hM : IsFoldedParityCheckMatrix M C := isFoldedParityCheckMatrix_pseudoArcParityMatrix h
  have hH_eq : pseudoArcOfParityMatrix M = H := pseudoArcOfParityMatrix_pseudoArcParityMatrix hh
  have hrkM : M.rank = m := by
    rw [← isNondegeneratePseudoArc_pseudoArcOfParityMatrix_iff, hH_eq]; exact hnd
  have hfinC : Module.finrank F C = r * n - m := by
    have hchk := Matrix.finrank_checkedBy M
    rw [hM.eq, finrank_flattenCode, hrkM, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm] at hchk
    omega
  have hC_ne : C ≠ ⊥ := by
    intro hbot; have h0 : Module.finrank F C = 0 := by rw [hbot]; simp
    omega
  have hdimM : ∀ i : Fin n, Module.finrank F (pseudoArcOfParityMatrix M i) = r := by
    rw [hH_eq]; exact hdim
  have hd_ge : t + 1 ≤ foldedMinDist C := by
    rw [le_foldedMinDist_iff_forall_blockCols_parity_rank hM hC_ne (by omega) (by omega)]
    have heq : t + 1 - 1 = t := by omega
    rw [heq, ← hasDirectSumSubspaces_pseudoArcOfParityMatrix_iff M hdimM ht1, hH_eq]
    exact hds
  have hd_le_n : foldedMinDist C ≤ n := foldedMinDist_le_length C
  have hd_le : foldedMinDist C ≤ t + 1 := by
    let s := foldedMinDist C - 1
    have hs1 : 1 ≤ s := by omega
    have hrank_s : ∀ I : Finset (Fin n), I.card = s → (blockCols M I).rank = r * s :=
      (le_foldedMinDist_iff_forall_blockCols_parity_rank hM hC_ne
        (by omega : 1 ≤ foldedMinDist C) (by omega : foldedMinDist C ≤ n + 1)).mp le_rfl
    have hds_s : HasDirectSumSubspaces H s := by
      rw [← hH_eq]
      exact (hasDirectSumSubspaces_pseudoArcOfParityMatrix_iff M hdimM hs1).mpr hrank_s
    have hs_le_t : s ≤ t := hmax s (by omega) hds_s
    omega
  exact ⟨hM, hfinC, le_antisymm hd_le hd_ge⟩

/-- **Theorem 10, Item 2 (`\label{th parameters pseudo arcs}`)**: if `C` is a folded linear code
of type `[n, r, k, d]` (`1 ≤ r`, `k < r * n`, `2 ≤ d`) with `(r * n - k) × (rn)` parity-check
matrix `H`, then `pseudoArcOfParityMatrix H` is a nondegenerate pseudo arc of type
`[n, r, r * n - k, d - 1]`. -/
theorem isPseudoArc_pseudoArcOfParityMatrix
    {C : LinearArrayCode F (Fin n) (Fin r)} {H : Matrix (Fin (r * n - k)) (Fin n × Fin r) F}
    (hk_eq : Module.finrank F C = k) (hk : k < r * n) (hd : 2 ≤ foldedMinDist C) (hr : 1 ≤ r)
    (hH : IsFoldedParityCheckMatrix H C) :
    IsNondegeneratePseudoArc (pseudoArcOfParityMatrix H) ∧
      IsPseudoArc (pseudoArcOfParityMatrix H) r (foldedMinDist C - 1) := by
  have hC_ne : C ≠ ⊥ := foldedMinDist_pos_iff.mp (by omega)
  have hd_le_n : foldedMinDist C ≤ n := foldedMinDist_le_length C
  have hrkH : H.rank = r * n - k := by
    have hchk := Matrix.finrank_checkedBy H
    rw [hH.eq, finrank_flattenCode, hk_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_comm] at hchk
    have hrk_le : H.rank ≤ r * n - k := by simpa using Matrix.rank_le_card_height H
    omega
  have hnd : IsNondegeneratePseudoArc (pseudoArcOfParityMatrix H) :=
    (isNondegeneratePseudoArc_pseudoArcOfParityMatrix_iff H).mpr hrkH
  have hrank_d : ∀ I : Finset (Fin n), I.card = foldedMinDist C - 1 →
      (blockCols H I).rank = r * (foldedMinDist C - 1) :=
    (le_foldedMinDist_iff_forall_blockCols_parity_rank hH hC_ne
      (by omega : 1 ≤ foldedMinDist C) (by omega : foldedMinDist C ≤ n + 1)).mp le_rfl
  have hdim : ∀ i : Fin n, Module.finrank F (pseudoArcOfParityMatrix H i) = r := by
    intro i
    have hcard_le : ({i} : Finset (Fin n)).card ≤ foldedMinDist C - 1 := by simp; omega
    have hsub_le : foldedMinDist C - 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨I, hiI, hI⟩ := Finset.exists_superset_card_eq hcard_le hsub_le
    have hi_mem : i ∈ I := hiI (Finset.mem_singleton_self i)
    rw [finrank_pseudoArcOfParityMatrix_eq_iff, Fintype.linearIndependent_iff]
    intro a ha j
    let y : I × Fin r → F := fun p ↦ if p.1.1 = i then a p.2 else 0
    have hy0 : y = 0 := by
      apply (blockCols_rank_eq_mul_iff_mulVec_eq_zero' H I).mp (by rw [hI]; exact hrank_d I hI)
      ext row
      simp only [Matrix.mulVec, dotProduct, blockCols_apply, y, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ⟨i, hi_mem⟩
        (fun idx _ hne ↦ by
          have hne' : idx.1 ≠ i := fun h ↦ hne (Subtype.ext h)
          simp [hne'])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simpa [mul_comm] using congrFun ha row
    simpa [y] using congrFun hy0 (⟨i, hi_mem⟩, j)
  have hds : HasDirectSumSubspaces (pseudoArcOfParityMatrix H) (foldedMinDist C - 1) :=
    (hasDirectSumSubspaces_pseudoArcOfParityMatrix_iff H hdim (by omega)).mpr hrank_d
  have hmax : ∀ t' : ℕ, t' ≤ n → HasDirectSumSubspaces (pseudoArcOfParityMatrix H) t' →
      t' ≤ foldedMinDist C - 1 := by
    intro t' ht'n hds'
    rcases Nat.eq_zero_or_pos t' with rfl | ht'1
    · omega
    · have hrank' := (hasDirectSumSubspaces_pseudoArcOfParityMatrix_iff H hdim ht'1).mp hds'
      have ht'd : t' + 1 ≤ foldedMinDist C := by
        rw [le_foldedMinDist_iff_forall_blockCols_parity_rank hH hC_ne (by omega) (by omega)]
        have heq : t' + 1 - 1 = t' := by omega
        rw [heq]; exact hrank'
      omega
  exact ⟨hnd, hr, by omega, by omega, hdim, hds, hmax⟩

end PseudoArcCorrespondence

/-! ### 3. Equivalence of pseudo arcs and bijection of classes (Def. 52, Thm. 11, Cor. 53) -/

section PseudoArcEquivalence

variable {F : Type*} [Field F] {n m r t k d : ℕ}

/-- **Definition 52 (`\label{def equivalence pseudo arcs}`)**: two tuples of subspaces
`H, H' : Fin n → Submodule F (Fin m → F)` are **equivalent** if there exist a linear automorphism
`φ : (Fin m → F) ≃ₗ[F] (Fin m → F)` and a permutation `σ : Equiv.Perm (Fin n)` such that
`H' (σ i) = (H i).map φ.toLinearMap` for all `i : Fin n`. -/
def IsPseudoArcEquivalent (H H' : Fin n → Submodule F (Fin m → F)) : Prop :=
  ∃ (φ : (Fin m → F) ≃ₗ[F] (Fin m → F)) (σ : Equiv.Perm (Fin n)),
    ∀ i : Fin n, H' (σ i) = (H i).map φ.toLinearMap

/-- Pseudo-arc equivalence is reflexive. -/
theorem IsPseudoArcEquivalent.refl (H : Fin n → Submodule F (Fin m → F)) :
    IsPseudoArcEquivalent H H :=
  ⟨LinearEquiv.refl F _, Equiv.refl _, fun _ ↦ (Submodule.map_id _).symm⟩

/-- Pseudo-arc equivalence is symmetric. -/
theorem IsPseudoArcEquivalent.symm {H H' : Fin n → Submodule F (Fin m → F)}
    (h : IsPseudoArcEquivalent H H') : IsPseudoArcEquivalent H' H := by
  obtain ⟨φ, σ, hφσ⟩ := h
  refine ⟨φ.symm, σ.symm, fun i ↦ ?_⟩
  have h1 := hφσ (σ.symm i)
  rw [σ.apply_symm_apply] at h1
  rw [h1, ← Submodule.map_comp]
  ext x; simp

/-- Pseudo-arc equivalence is transitive. -/
theorem IsPseudoArcEquivalent.trans {H₁ H₂ H₃ : Fin n → Submodule F (Fin m → F)}
    (h12 : IsPseudoArcEquivalent H₁ H₂) (h23 : IsPseudoArcEquivalent H₂ H₃) :
    IsPseudoArcEquivalent H₁ H₃ := by
  obtain ⟨φ₁, σ₁, h1⟩ := h12
  obtain ⟨φ₂, σ₂, h2⟩ := h23
  refine ⟨φ₁.trans φ₂, σ₁.trans σ₂, fun i ↦ ?_⟩
  simp only [Equiv.trans_apply, h2 (σ₁ i), h1 i, ← Submodule.map_comp]
  rfl

end PseudoArcEquivalence

/-- Setoid of pseudo-arc equivalence on `Fin n → Submodule F (Fin m → F)`. -/
def pseudoArcEquivSetoid (F : Type*) [Field F] (n m : ℕ) :
    Setoid (Fin n → Submodule F (Fin m → F)) where
  r := IsPseudoArcEquivalent
  iseqv := ⟨IsPseudoArcEquivalent.refl, IsPseudoArcEquivalent.symm, IsPseudoArcEquivalent.trans⟩

section PseudoArcEquivalenceProps

variable {F : Type*} [Field F] {n m r t k d : ℕ}

/-- Equivalent pseudo arcs have the same nondegeneracy property. -/
theorem IsPseudoArcEquivalent.isNondegeneratePseudoArc
    {H H' : Fin n → Submodule F (Fin m → F)} (h : IsPseudoArcEquivalent H H')
    (hnd : IsNondegeneratePseudoArc H) :
    IsNondegeneratePseudoArc H' := by
  obtain ⟨φ, σ, hφσ⟩ := h
  rw [isNondegeneratePseudoArc_def] at hnd ⊢
  calc (⨆ i : Fin n, H' i) = ⨆ i : Fin n, H' (σ i) := (Equiv.iSup_comp (g := H') σ).symm
    _ = ⨆ i : Fin n, (H i).map φ.toLinearMap := iSup_congr hφσ
    _ = (⨆ i : Fin n, H i).map φ.toLinearMap := (Submodule.map_iSup _ _).symm
    _ = (⊤ : Submodule F (Fin m → F)).map φ.toLinearMap := by rw [hnd]
    _ = ⊤ := by ext x; simp

/-- Equivalent families of subspaces preserve `HasDirectSumSubspaces`. -/
theorem IsPseudoArcEquivalent.hasDirectSumSubspaces
    {H H' : Fin n → Submodule F (Fin m → F)} (h : IsPseudoArcEquivalent H H')
    {s : ℕ} (hds : HasDirectSumSubspaces H s) :
    HasDirectSumSubspaces H' s := by
  obtain ⟨φ, σ, hφσ⟩ := h
  intro i' J' hiJ' hJ'
  let i : Fin n := σ.symm i'
  let J : Finset (Fin n) := J'.map σ.symm.toEmbedding
  have hiJ : i ∉ J := by simp [i, J, hiJ']
  have hJ : J.card = s - 1 := by simp [J, hJ']
  have hHi' : H' i' = (H i).map φ.toLinearMap := by have := hφσ i; simpa [i] using this
  have hHJ' : (⨆ j' ∈ J', H' j') = (⨆ j ∈ J, H j).map φ.toLinearMap := by
    have hmap : (⨆ j ∈ J, H j).map φ.toLinearMap = ⨆ j ∈ J, (H j).map φ.toLinearMap := by
      simp_rw [Submodule.map_iSup]
    rw [hmap]; simp_rw [← hφσ]
    apply le_antisymm
    · refine iSup₂_le fun j' hj' ↦ ?_
      have hjJ : σ.symm j' ∈ J := Finset.mem_map.mpr ⟨j', hj', rfl⟩
      have heq : H' (σ (σ.symm j')) = H' j' := by simp
      rw [← heq]; exact le_iSup₂ (f := fun j _ ↦ H' (σ j)) (σ.symm j') hjJ
    · refine iSup₂_le fun j hj ↦ ?_
      rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
      simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
      exact le_iSup₂ (f := fun j' _ ↦ H' j') j' hj'
  rw [hHi', hHJ', disjoint_iff, ← Submodule.map_inf _ φ.injective,
    disjoint_iff.mp (hds i J hiJ hJ), Submodule.map_bot]

/-- Equivalent pseudo arcs share the same type `[n, r, m, t]`. -/
theorem IsPseudoArcEquivalent.isPseudoArc
    {H H' : Fin n → Submodule F (Fin m → F)} (h : IsPseudoArcEquivalent H H')
    (hH : IsPseudoArc H r t) :
    IsPseudoArc H' r t := by
  obtain ⟨hr1, ht1, htn, hdim, hds, hmax⟩ := hH
  obtain ⟨φ, σ, hφσ⟩ := h
  refine ⟨hr1, ht1, htn, fun i' ↦ ?_,
    (IsPseudoArcEquivalent.hasDirectSumSubspaces ⟨φ, σ, hφσ⟩ hds), fun t' ht'n hds' ↦ ?_⟩
  · have h1 := hφσ (σ.symm i'); rw [σ.apply_symm_apply] at h1
    rw [h1, LinearEquiv.finrank_map_eq, hdim]
  · exact hmax t' ht'n ((IsPseudoArcEquivalent.symm ⟨φ, σ, hφσ⟩).hasDirectSumSubspaces hds')

private def linearEquivToGL {d : ℕ} (e : (Fin d → F) ≃ₗ[F] (Fin d → F)) :
    Matrix.GeneralLinearGroup (Fin d) F where
  val := Matrix.of fun a b ↦ e (Pi.single b 1) a
  inv := Matrix.of fun a b ↦ e.symm (Pi.single b 1) a
  val_inv := by
    ext a b; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hlin : (∑ c : Fin d, e (Pi.single c 1) a * e.symm (Pi.single b 1) c) =
        e (∑ c : Fin d, e.symm (Pi.single b 1) c • Pi.single c 1) a := by
      rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hdecomp : (∑ c : Fin d, e.symm (Pi.single b 1) c • Pi.single c 1) =
        e.symm (Pi.single b 1) := by ext k; simp [Pi.single_apply]
    rw [hlin, hdecomp, LinearEquiv.apply_symm_apply, Pi.single_apply]
  inv_val := by
    ext a b; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hlin : (∑ c : Fin d, e.symm (Pi.single c 1) a * e (Pi.single b 1) c) =
        e.symm (∑ c : Fin d, e (Pi.single b 1) c • Pi.single c 1) a := by
      rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hdecomp : (∑ c : Fin d, e (Pi.single b 1) c • Pi.single c 1) = e (Pi.single b 1) := by
      ext k; simp [Pi.single_apply]
    rw [hlin, hdecomp, LinearEquiv.symm_apply_apply, Pi.single_apply]

private lemma linearEquivToGL_mulVec {d : ℕ} (e : (Fin d → F) ≃ₗ[F] (Fin d → F))
    (x : Fin d → F) :
    (linearEquivToGL e).1 *ᵥ x = e x := by
  ext a; simp only [Matrix.mulVec, dotProduct, linearEquivToGL, Matrix.of_apply]
  have hlin : (∑ b : Fin d, e (Pi.single b 1) a * x b) =
      e (∑ b : Fin d, x b • Pi.single b 1) a := by
    rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hdecomp : (∑ b : Fin d, x b • Pi.single b 1) = x := by ext k; simp [Pi.single_apply]
  rw [hlin, hdecomp]

private lemma isFoldedEquivalent_of_isFoldedParityCheckMatrix
    {H₁ H₂ : Matrix (Fin m) (Fin n × Fin r) F} {C₁ C₂ : LinearArrayCode F (Fin n) (Fin r)}
    (hH₁ : IsFoldedParityCheckMatrix H₁ C₁) (hH₂ : IsFoldedParityCheckMatrix H₂ C₂)
    (hdim : ∀ i : Fin n, Module.finrank F (pseudoArcOfParityMatrix H₁ i) = r)
    (heq : IsPseudoArcEquivalent (pseudoArcOfParityMatrix H₁) (pseudoArcOfParityMatrix H₂)) :
    IsFoldedEquivalent C₁ C₂ := by
  obtain ⟨φ, σ, hφσ⟩ := heq
  let col₁ : Fin n → Fin r → (Fin m → F) := fun i j row ↦ H₁ row (i, j)
  let col₂ : Fin n → Fin r → (Fin m → F) := fun i j row ↦ H₂ row (i, j)
  have hli₁ : ∀ i : Fin n, LinearIndependent F (col₁ i) :=
    fun i ↦ (finrank_pseudoArcOfParityMatrix_eq_iff H₁ i).mp (hdim i)
  have hdim₂ : ∀ i : Fin n, Module.finrank F (pseudoArcOfParityMatrix H₂ i) = r := by
    intro i; have h1 := hφσ (σ.symm i); rw [σ.apply_symm_apply] at h1
    rw [h1, LinearEquiv.finrank_map_eq, hdim]
  have hli₂ : ∀ i : Fin n, LinearIndependent F (col₂ i) :=
    fun i ↦ (finrank_pseudoArcOfParityMatrix_eq_iff H₂ i).mp (hdim₂ i)
  let B := linearEquivToGL φ
  have hA_ex : ∀ i : Fin n, ∃ A_i : Matrix.GeneralLinearGroup (Fin r) F,
      ∀ j : Fin r, φ (col₁ i j) = ∑ k : Fin r, A_i.1 k j • col₂ (σ i) k := by
    intro i
    let b₁ : Module.Basis (Fin r) F (pseudoArcOfParityMatrix H₁ i) := Module.Basis.span (hli₁ i)
    let b₂ : Module.Basis (Fin r) F (pseudoArcOfParityMatrix H₂ (σ i)) :=
      Module.Basis.span (hli₂ (σ i))
    let φ_sub : pseudoArcOfParityMatrix H₁ i ≃ₗ[F] pseudoArcOfParityMatrix H₂ (σ i) :=
      (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).trans
        (LinearEquiv.ofEq _ _ (hφσ i).symm)
    let e_i : (Fin r → F) ≃ₗ[F] (Fin r → F) :=
      (Finsupp.linearEquivFunOnFinite F F (Fin r)).symm.trans
        (b₁.repr.symm.trans
          (φ_sub.trans (b₂.repr.trans (Finsupp.linearEquivFunOnFinite F F (Fin r)))))
    refine ⟨linearEquivToGL e_i, fun j ↦ ?_⟩
    have hj_in : col₁ i j ∈ pseudoArcOfParityMatrix H₁ i := Submodule.subset_span ⟨j, rfl⟩
    have hb₁_j : (⟨col₁ i j, hj_in⟩ : pseudoArcOfParityMatrix H₁ i) = b₁ j :=
      (Module.Basis.span_apply (hli₁ i) j).symm
    have hφ_b₁ : (⟨φ (col₁ i j), (hφσ i).symm ▸ Submodule.mem_map_of_mem hj_in⟩ :
        pseudoArcOfParityMatrix H₂ (σ i)) = φ_sub (b₁ j) := by
      rw [← hb₁_j]; ext row; simp [φ_sub]
    have hval : φ (col₁ i j) = ↑(φ_sub (b₁ j)) := congrArg Subtype.val hφ_b₁
    rw [hval, ← b₂.sum_repr (φ_sub (b₁ j)), Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb₂_k : (b₂ k : Fin m → F) = col₂ (σ i) k :=
      congrArg Subtype.val (Module.Basis.span_apply (hli₂ (σ i)) k)
    rw [SetLike.val_smul, hb₂_k]; congr 1
    simp only [linearEquivToGL, Matrix.of_apply, e_i, LinearEquiv.trans_apply,
      Finsupp.linearEquivFunOnFinite_symm_single, Module.Basis.repr_symm_single,
      one_smul, Finsupp.linearEquivFunOnFinite_apply]
  choose A hA using hA_ex
  let A_tr : Fin n → Matrix.GeneralLinearGroup (Fin r) F := fun i' ↦
    { val := ((A (σ.symm i')).1)ᵀ
      inv := ((A (σ.symm i'))⁻¹.1)ᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.transpose_one] }
  let ψ := blockMulPermEquiv σ.symm A_tr
  refine ⟨ψ, isFoldedLinearIsometry_blockMulPermEquiv σ.symm A_tr, ?_⟩
  ext c; rw [Submodule.mem_map_equiv]
  have hflat_mem : ∀ (D : LinearArrayCode F (Fin n) (Fin r)) (x : Fin n → (Fin r → F)),
      arrayFlattenLinearEquiv F (Fin n) (Fin r) x ∈ flattenCode D ↔ x ∈ D := by
    intro D x; rw [mem_flattenCode, LinearEquiv.symm_apply_apply]
  have hmem₁ : ψ.symm c ∈ C₁ ↔ H₁ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) (ψ.symm c) = 0 := by
    rw [← hflat_mem C₁, ← hH₁.eq, Matrix.mem_checkedBy_iff]
  have hmem₂ : c ∈ C₂ ↔ H₂ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) c = 0 := by
    rw [← hflat_mem C₂, ← hH₂.eq, Matrix.mem_checkedBy_iff]
  rw [hmem₁, hmem₂]
  have hmat_eq : B.1 *ᵥ (H₁ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) (ψ.symm c)) =
      H₂ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) c := by
    rw [linearEquivToGL_mulVec]; ext row
    have hmul₁ : (H₁ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) (ψ.symm c)) =
        ∑ i : Fin n, ∑ j : Fin r, (ψ.symm c i j) • col₁ i j := by
      ext row'
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, col₁, arrayFlattenLinearEquiv_apply, mul_comm]
    rw [hmul₁, map_sum, Finset.sum_apply]
    simp only [map_sum, LinearEquiv.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hA]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin r,
          ψ.symm c i j * ∑ k : Fin r, (A i).1 k j * col₂ (σ i) k row) =
        ∑ i : Fin n, ∑ k : Fin r,
          (∑ j : Fin r, (A i).1 k j * ψ.symm c i j) * col₂ (σ i) k row := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    have hc_rel :
        ∀ i : Fin n, ∀ k : Fin r, (∑ j : Fin r, (A i).1 k j * ψ.symm c i j) = c (σ i) k := by
      intro i k
      have h1 : blockMulPermEquiv σ.symm A_tr (ψ.symm c) (σ i) k = c (σ i) k :=
        congrFun (congrFun (ψ.apply_symm_apply c) (σ i)) k
      rw [blockMulPermEquiv_apply] at h1
      simpa [A_tr, Matrix.vecMul, dotProduct, mul_comm] using h1
    simp_rw [hc_rel]
    rw [Equiv.sum_comp σ (fun i' ↦ ∑ k : Fin r, c i' k * col₂ i' k row)]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, col₂,
      arrayFlattenLinearEquiv_apply, mul_comm]
  constructor
  · intro h1; rw [← hmat_eq, h1, Matrix.mulVec_zero]
  · intro h2; rw [← hmat_eq] at h2
    calc H₁ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) (ψ.symm c)
        = (B⁻¹.1 * B.1) *ᵥ (H₁ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) (ψ.symm c)) := by
          simp
      _ = B⁻¹.1 *ᵥ (B.1 *ᵥ (H₁ *ᵥ arrayFlattenLinearEquiv F (Fin n) (Fin r) (ψ.symm c))) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h2, Matrix.mulVec_zero]

/-- **Theorem 11, Item 1 (`\label{th bijection pseudo arcs}`)**: if `H` and `H'` are equivalent
pseudo arcs with bases `h` and `h'`, then `codeOfPseudoArcBasis h` and `codeOfPseudoArcBasis h'`
are equivalent folded linear codes. -/
theorem IsPseudoArcEquivalent.isFoldedEquivalent_codeOfPseudoArcBasis
    {H H' : Fin n → Submodule F (Fin m → F)} {h h' : Fin n → Fin r → (Fin m → F)}
    (heq : IsPseudoArcEquivalent H H')
    (hh : IsPseudoArcBasis H r h) (hh' : IsPseudoArcBasis H' r h') :
    IsFoldedEquivalent (codeOfPseudoArcBasis h) (codeOfPseudoArcBasis h') := by
  have hdim : ∀ i : Fin n,
      Module.finrank F (pseudoArcOfParityMatrix (pseudoArcParityMatrix h) i) = r := by
    intro i; rw [finrank_pseudoArcOfParityMatrix_eq_iff]; exact (hh i).1
  have heq' : IsPseudoArcEquivalent (pseudoArcOfParityMatrix (pseudoArcParityMatrix h))
      (pseudoArcOfParityMatrix (pseudoArcParityMatrix h')) := by
    rwa [pseudoArcOfParityMatrix_pseudoArcParityMatrix hh,
      pseudoArcOfParityMatrix_pseudoArcParityMatrix hh']
  exact isFoldedEquivalent_of_isFoldedParityCheckMatrix
    (isFoldedParityCheckMatrix_pseudoArcParityMatrix h)
    (isFoldedParityCheckMatrix_pseudoArcParityMatrix h') hdim heq'

/-- **Theorem 11, Item 2 (`\label{th bijection pseudo arcs}`)**: if `C` and `C'` are equivalent
folded linear codes with full-rank `m × (rn)` parity-check matrices `H` and `H'`, then
`pseudoArcOfParityMatrix H` and `pseudoArcOfParityMatrix H'` are equivalent pseudo arcs. -/
theorem IsFoldedEquivalent.isPseudoArcEquivalent_pseudoArcOfParityMatrix
    {C C' : LinearArrayCode F (Fin n) (Fin r)} {H H' : Matrix (Fin m) (Fin n × Fin r) F}
    (hCC' : IsFoldedEquivalent C C')
    (hH : IsFoldedParityCheckMatrix H C) (hH' : IsFoldedParityCheckMatrix H' C')
    (hrkH : H.rank = m) :
    IsPseudoArcEquivalent (pseudoArcOfParityMatrix H) (pseudoArcOfParityMatrix H') := by
  obtain ⟨ψ, hψ_iso, hψ_map⟩ := isFoldedEquivalent_foldedDual_iff.mp hCC'
  obtain ⟨σ, A, rfl⟩ := (isFoldedLinearIsometry_iff_exists_perm_gl ψ).mp hψ_iso
  have hG : IsFoldedGeneratorMatrix H (foldedDual C) :=
    isFoldedParityCheckMatrix_iff_isFoldedGeneratorMatrix_foldedDual.mp hH
  have hG' : IsFoldedGeneratorMatrix H' (foldedDual C') :=
    isFoldedParityCheckMatrix_iff_isFoldedGeneratorMatrix_foldedDual.mp hH'
  have hex_b : ∀ a : Fin m, ∃ b : Fin m → F,
      b ᵥ* H' = arrayFlattenLinearEquiv F (Fin n) (Fin r)
        (blockMulPermEquiv σ A ((arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (H a))) := by
    intro a
    have ha_mem : (arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (H a) ∈ foldedDual C := by
      rw [← mem_flattenCode, ← hG.eq]; exact Matrix.row_mem_generatedBy H a
    have hmap_mem : blockMulPermEquiv σ A ((arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (H a)) ∈
        foldedDual C' := by
      rw [← hψ_map]; exact Submodule.mem_map_of_mem ha_mem
    have hflat_mem : arrayFlattenLinearEquiv F (Fin n) (Fin r)
        (blockMulPermEquiv σ A ((arrayFlattenLinearEquiv F (Fin n) (Fin r)).symm (H a))) ∈
        H'.generatedBy := by
      rw [hG'.eq, mem_flattenCode, LinearEquiv.symm_apply_apply]; exact hmap_mem
    exact Matrix.mem_generatedBy_iff.mp hflat_mem
  choose b hb using hex_b
  let B : Matrix (Fin m) (Fin m) F := Matrix.of fun a c ↦ b a c
  have hBH' : B * H' = Matrix.of fun a (p : Fin n × Fin r) ↦
      ∑ k : Fin r, H a (σ p.1, k) * (A p.1).1 k p.2 := by
    ext a p; have hrow := congrFun (hb a) p
    simpa [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, blockMulPermEquiv_apply,
      arrayFlattenLinearEquiv_apply] using hrow
  have hB_inj : Function.Injective B.vecMulLinear := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hvB : v ᵥ* B = 0 := hv
    have hvBH' : v ᵥ* (B * H') = 0 := by rw [← Matrix.vecMul_vecMul, hvB, Matrix.zero_vecMul]
    have hvH : v ᵥ* H = 0 := by
      ext ⟨i', k⟩
      let i := σ.symm i'
      have hgl : ((fun k' : Fin r ↦ (v ᵥ* H) (σ i, k')) ᵥ* (A i).1) = 0 := by
        ext j; have hj := congrFun hvBH' (i, j)
        simp only [hBH', Matrix.of_apply, Matrix.vecMul, dotProduct] at hj ⊢
        calc ∑ k' : Fin r, (∑ a : Fin m, v a * H a (σ i, k')) * (A i).1 k' j
            = ∑ a : Fin m, v a * ∑ k' : Fin r, H a (σ i, k') * (A i).1 k' j := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
          _ = 0 := hj
      have hrow0 : (fun k' : Fin r ↦ (v ᵥ* H) (σ i, k')) = 0 := by
        calc (fun k' : Fin r ↦ (v ᵥ* H) (σ i, k'))
            = ((fun k' : Fin r ↦ (v ᵥ* H) (σ i, k')) ᵥ* (A i).1) ᵥ* (A i)⁻¹.1 := by
              rw [Matrix.vecMul_vecMul]; simp
          _ = 0 := by rw [hgl, Matrix.zero_vecMul]
      simpa [i] using congrFun hrow0 k
    have hrk_ker : Module.finrank F (LinearMap.range H.vecMulLinear) +
        Module.finrank F (LinearMap.ker H.vecMulLinear) = m := by
      have h := H.vecMulLinear.finrank_range_add_finrank_ker
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, hrkH] at hrk_ker
    have hker0 : LinearMap.ker H.vecMulLinear = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hmem : v ∈ LinearMap.ker H.vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]; exact hvH
    rwa [hker0, Submodule.mem_bot] at hmem
  let φ_inv : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    LinearEquiv.ofBijective B.vecMulLinear ⟨hB_inj, (LinearMap.injective_iff_surjective).mp hB_inj⟩
  let M_gl := linearEquivToGL φ_inv
  have hM_gl : M_gl.1 = Bᵀ := by
    ext a c
    change ∑ x : Fin m, Pi.single (M := fun _ : Fin m ↦ F) c 1 x * B x a = B c a
    rw [Finset.sum_eq_single c (fun x _ hx ↦ by simp [hx])
      (fun h ↦ absurd (Finset.mem_univ c) h)]
    simp
  let B_inv : Matrix (Fin m) (Fin m) F := (M_gl⁻¹.1)ᵀ
  have hB_inv_mul : B_inv * B = 1 := by
    calc (M_gl⁻¹.1)ᵀ * B = (M_gl⁻¹.1)ᵀ * (Bᵀ)ᵀ := by rw [Matrix.transpose_transpose]
      _ = (M_gl⁻¹.1)ᵀ * (M_gl.1)ᵀ := by rw [hM_gl]
      _ = (M_gl.1 * M_gl⁻¹.1)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  have hB_mul_inv : B * B_inv = 1 := by
    calc B * (M_gl⁻¹.1)ᵀ = (Bᵀ)ᵀ * (M_gl⁻¹.1)ᵀ := by rw [Matrix.transpose_transpose]
      _ = (M_gl.1)ᵀ * (M_gl⁻¹.1)ᵀ := by rw [hM_gl]
      _ = (M_gl⁻¹.1 * M_gl.1)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]
  let φ : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    { toFun := fun x ↦ B_inv *ᵥ x
      invFun := fun x ↦ B *ᵥ x
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hB_mul_inv, Matrix.one_mulVec]
      right_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hB_inv_mul, Matrix.one_mulVec]
      map_add' := Matrix.mulVec_add _
      map_smul' := fun c x ↦ Matrix.mulVec_smul B_inv c x }
  refine ⟨φ, σ.symm, fun i' ↦ ?_⟩
  let i := σ.symm i'
  have hi_eq : σ i = i' := σ.apply_symm_apply i'
  have hH'_eq : H' = B_inv * (B * H') := by rw [← Matrix.mul_assoc, hB_inv_mul, Matrix.one_mul]
  apply le_antisymm
  · simp only [pseudoArcOfParityMatrix, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hcol : (fun row : Fin m ↦ H' row (i, j)) =
        φ (∑ k : Fin r, (A i).1 k j • (fun row : Fin m ↦ H row (i', k))) := by
      ext row; conv_lhs => rw [hH'_eq]
      simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, hBH', Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hi_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp only; rw [hcol]
    exact Submodule.mem_map_of_mem (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  · simp only [Submodule.map_le_iff_le_comap, pseudoArcOfParityMatrix, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only; rw [SetLike.mem_coe, Submodule.mem_comap]
    have hcol : φ (fun row : Fin m ↦ H row (i', k)) =
        ∑ j : Fin r, (A i)⁻¹.1 j k • (fun row : Fin m ↦ H' row (i, j)) := by
      apply φ.symm.injective; rw [φ.symm_apply_apply]; ext a
      simp only [φ, LinearEquiv.coe_symm_mk, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      have hrhs : (∑ j : Fin r, (A i)⁻¹.1 j k * (B *ᵥ fun row : Fin m ↦ H' row (i, j)) a) =
          ∑ j : Fin r, (A i)⁻¹.1 j k * ∑ k' : Fin r, H a (i', k') * (A i).1 k' j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : (B *ᵥ fun row : Fin m ↦ H' row (i, j)) a = (B * H') a (i, j) := rfl
        rw [h1, hBH', Matrix.of_apply, hi_eq]
      rw [hrhs]
      calc H a (i', k)
          = ∑ k' : Fin r, ((A i).1 * (A i)⁻¹.1) k' k * H a (i', k') := by simp [Matrix.one_apply]
        _ = ∑ j : Fin r, (A i)⁻¹.1 j k * ∑ k' : Fin r, H a (i', k') * (A i).1 k' j := by
            simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
    rw [LinearEquiv.coe_coe, hcol]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end PseudoArcEquivalenceProps

/-- Folded linear codes in `Fin n → (Fin r → F)` of type `[n, r, k, d]`. -/
abbrev FoldedCodeOfType (F : Type*) [Field F] (n r k d : ℕ) :=
  { C : LinearArrayCode F (Fin n) (Fin r) // Module.finrank F C = k ∧ foldedMinDist C = d }

/-- Setoid of folded code equivalence restricted to codes of type `[n, r, k, d]`. -/
def foldedCodeOfTypeSetoid (F : Type*) [Field F] (n r k d : ℕ) :
    Setoid (FoldedCodeOfType F n r k d) :=
  (foldedEquivSetoid F n r).comap Subtype.val

/-- Nondegenerate pseudo arcs in `Fin m → F` of type `[n, r, m, t]`. -/
abbrev NondegeneratePseudoArcOfType (F : Type*) [Field F] (n r m t : ℕ) :=
  { H : Fin n → Submodule F (Fin m → F) // IsPseudoArc H r t ∧ IsNondegeneratePseudoArc H }

/-- Setoid of pseudo-arc equivalence restricted to nondegenerate pseudo arcs of type
`[n, r, m, t]`. -/
def nondegeneratePseudoArcOfTypeSetoid (F : Type*) [Field F] (n r m t : ℕ) :
    Setoid (NondegeneratePseudoArcOfType F n r m t) :=
  (pseudoArcEquivSetoid F n m).comap Subtype.val

section PseudoArcBijection

variable {F : Type*} [Field F] {n r k d : ℕ}

/-- Existence of a full-rank `(r * n - k) × (rn)` parity-check matrix for a code of type
`[n, r, k, d]`. -/
theorem exists_parityMatrixOfType (C : FoldedCodeOfType F n r k d) :
    ∃ H : Matrix (Fin (r * n - k)) (Fin n × Fin r) F,
      IsFoldedParityCheckMatrix H C.1 ∧ H.rank = r * n - k := by
  obtain ⟨H₀, hH₀, _⟩ := exists_isFoldedParityCheckMatrix C.1
  let e : Fin (r * n - k) ≃ Fin (r * n - Module.finrank F C.1) := finCongr (by rw [C.2.1])
  let H : Matrix (Fin (r * n - k)) (Fin n × Fin r) F := H₀.submatrix e id
  have hH : IsFoldedParityCheckMatrix H C.1 := by
    rw [isFoldedParityCheckMatrix_def]; ext x; rw [Matrix.mem_checkedBy_iff]
    have h1 : x ∈ flattenCode C.1 ↔ H₀ *ᵥ x = 0 := by rw [← hH₀.eq, Matrix.mem_checkedBy_iff]
    rw [h1]; constructor
    · intro hx; ext i; simpa [H, Matrix.mulVec, dotProduct] using congrFun hx (e.symm i)
    · intro hx; ext i; simpa [H, Matrix.mulVec, dotProduct] using congrFun hx (e i)
  refine ⟨H, hH, ?_⟩
  have hchk := Matrix.finrank_checkedBy H
  rw [hH.eq, finrank_flattenCode, C.2.1, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm] at hchk
  have hrk_le : H.rank ≤ r * n - k := by simpa using Matrix.rank_le_card_height H
  omega

/-- **Corollary 53**: for `1 ≤ r`, `1 ≤ k`, `k < r * n`, and `2 ≤ d`, the correspondence of
Definition 50 induces an explicit equivalence between equivalence classes of folded linear codes of
type `[n, r, k, d]` and equivalence classes of nondegenerate pseudo arcs of type
`[n, r, r * n - k, d - 1]`. -/
noncomputable def foldedCodePseudoArcEquiv
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hk : k < r * n) (hd : 2 ≤ d) :
    Quotient (foldedCodeOfTypeSetoid F n r k d) ≃
      Quotient (nondegeneratePseudoArcOfTypeSetoid F n r (r * n - k) (d - 1)) where
  toFun := Quotient.lift
    (fun C ↦
      have hH := Classical.choose_spec (exists_parityMatrixOfType C)
      have hpa := isPseudoArc_pseudoArcOfParityMatrix C.2.1 hk (by rw [C.2.2]; exact hd) hr hH.1
      Quotient.mk (nondegeneratePseudoArcOfTypeSetoid F n r (r * n - k) (d - 1))
        ⟨pseudoArcOfParityMatrix (Classical.choose (exists_parityMatrixOfType C)),
          by rw [C.2.2] at hpa; exact hpa.2, hpa.1⟩)
    (fun C₁ C₂ hCC' ↦ by
      apply Quotient.sound
      have hH₁ := Classical.choose_spec (exists_parityMatrixOfType C₁)
      have hH₂ := Classical.choose_spec (exists_parityMatrixOfType C₂)
      exact hCC'.isPseudoArcEquivalent_pseudoArcOfParityMatrix hH₁.1 hH₂.1 hH₁.2)
  invFun := Quotient.lift
    (fun H ↦
      have hh := Classical.choose_spec (exists_isPseudoArcBasis H.2.1.2.2.2.1)
      have hm_lt : r * n - k < r * n := by
        have hn1 : 1 ≤ n := by have := H.2.1.2.1; have := H.2.1.2.2.1; omega
        have hrn : 1 ≤ r * n := Nat.mul_pos (by omega) hn1
        omega
      have hcode := isPseudoArc_codeOfPseudoArcBasis_params H.2.1 H.2.2 hm_lt hh
      Quotient.mk (foldedCodeOfTypeSetoid F n r k d)
        ⟨codeOfPseudoArcBasis (Classical.choose (exists_isPseudoArcBasis H.2.1.2.2.2.1)),
          by rw [hcode.2.1]; omega, by rw [hcode.2.2]; omega⟩)
    (fun H₁ H₂ hHH' ↦ by
      apply Quotient.sound
      have hh₁ := Classical.choose_spec (exists_isPseudoArcBasis H₁.2.1.2.2.2.1)
      have hh₂ := Classical.choose_spec (exists_isPseudoArcBasis H₂.2.1.2.2.2.1)
      exact hHH'.isFoldedEquivalent_codeOfPseudoArcBasis hh₁ hh₂)
  left_inv := Quotient.ind fun C ↦ by
    simp only [Quotient.lift_mk]
    apply Quotient.sound
    let H := Classical.choose (exists_parityMatrixOfType C)
    have hH := Classical.choose_spec (exists_parityMatrixOfType C)
    have hpa := isPseudoArc_pseudoArcOfParityMatrix C.2.1 hk (by rw [C.2.2]; exact hd) hr hH.1
    let Hsub : NondegeneratePseudoArcOfType F n r (r * n - k) (d - 1) :=
      ⟨pseudoArcOfParityMatrix H, by rw [C.2.2] at hpa; exact hpa.2, hpa.1⟩
    let h := Classical.choose (exists_isPseudoArcBasis Hsub.2.1.2.2.2.1)
    have hh := Classical.choose_spec (exists_isPseudoArcBasis Hsub.2.1.2.2.2.1)
    have hdim : ∀ i : Fin n,
        Module.finrank F (pseudoArcOfParityMatrix (pseudoArcParityMatrix h) i) = r := by
      intro i; rw [finrank_pseudoArcOfParityMatrix_eq_iff]; exact (hh i).1
    have heq_pa : IsPseudoArcEquivalent (pseudoArcOfParityMatrix (pseudoArcParityMatrix h))
        (pseudoArcOfParityMatrix H) := by
      rw [pseudoArcOfParityMatrix_pseudoArcParityMatrix hh]; exact IsPseudoArcEquivalent.refl _
    exact isFoldedEquivalent_of_isFoldedParityCheckMatrix
      (isFoldedParityCheckMatrix_pseudoArcParityMatrix h) hH.1 hdim heq_pa
  right_inv := Quotient.ind fun H ↦ by
    simp only [Quotient.lift_mk]
    apply Quotient.sound
    let h := Classical.choose (exists_isPseudoArcBasis H.2.1.2.2.2.1)
    have hh := Classical.choose_spec (exists_isPseudoArcBasis H.2.1.2.2.2.1)
    have hm_lt : r * n - k < r * n := by
      have hn1 : 1 ≤ n := by have := H.2.1.2.1; have := H.2.1.2.2.1; omega
      have hrn : 1 ≤ r * n := Nat.mul_pos (by omega) hn1
      omega
    have hcode := isPseudoArc_codeOfPseudoArcBasis_params H.2.1 H.2.2 hm_lt hh
    let Csub : FoldedCodeOfType F n r k d :=
      ⟨codeOfPseudoArcBasis h, by rw [hcode.2.1]; omega, by rw [hcode.2.2]; omega⟩
    let H' := Classical.choose (exists_parityMatrixOfType Csub)
    have hH' := Classical.choose_spec (exists_parityMatrixOfType Csub)
    have heq_pa := IsFoldedEquivalent.isPseudoArcEquivalent_pseudoArcOfParityMatrix
      (IsFoldedEquivalent.refl (codeOfPseudoArcBasis h)) hH'.1 hcode.1 hH'.2
    rwa [pseudoArcOfParityMatrix_pseudoArcParityMatrix hh] at heq_pa

end PseudoArcBijection

end Papers.arxiv_2406_13355
