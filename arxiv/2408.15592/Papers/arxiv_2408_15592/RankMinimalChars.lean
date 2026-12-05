module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.Evasive
public import Papers.arxiv_2408_15592.CuttingBlocking
public import Papers.arxiv_2408_15592.LatticeExamples
public import Papers.arxiv_2408_15592.RankSupport

import Papers.arxiv_2408_15592.LatticeMinimal

/-!
# Necessary and Sufficient Conditions for $r$-Minimal Rank-Metric Codes and Minimal Lengths

This module formalizes Section 4.3 and the opening of Section 5 of Yang Xu, Haibin Kan, and
Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*, completely under standard Lean
axioms:

1. **Generator-matrix and cutting blocking characterizations (Theorem 4.3 & Remark 4.3)**:
   * A subcode `B.map G.vecMulLinear ≤ C` is rank minimal in `C` if and only if
     `⟨B^⊥ ∩ U⟩_E = B^⊥`, where `U = ⟨col(G)⟩_F`
     (`isRankMinimalIn_map_vecMulLinear_iff`).
   * `C` is `r`-minimal with respect to rank metric if and only if `U` is a cutting `r`-blocking
     set of `Fin k → E` (`isRankMinimalCode_iff_isCuttingBlockingSet`).
   * Extension to sum-rank metric codes via `sumRankGeneratorMap`
     (`isSumRankMinimalIn_map_iff`, `isSumRankMinimalCode_iff_isCuttingBlockingSet`).
2. **Generalized rank weight characterizations (Theorem 4.4 & Corollary 4.3)**:
   * Column-span formula `genRankWeight F C (r + 1) = sInf {dim_F U - dim_F (M ∩ U)}`
     (`genRankWeight_eq_sInf_sub_finrank`).
   * Equivalence `IsRankMinimalCode F C r ↔ m * r + 1 ≤ genRankWeight F C (r + 1)` proved via
     both the direct subcode argument (`isRankMinimalCode_iff_genRankWeight_ge`) and the cutting
     blocking / evasive argument (`isRankMinimalCode_iff_genRankWeight_ge_via_cutting`).
   * Rank-weight and linearity-index bounds and criteria in Corollary 4.3(1)–(4).
3. **Wei-type rank-weight duality and dual characterization (Theorem 4.5)**:
   * Subspace characterization of `genRankWeight F C r ≤ s`
     (`genRankWeight_le_iff_exists_subspace`),
     coordinate-subspace duality (`euclideanDual_span_embedWord`), Wei-type rank-weight duality
     (`genRankWeight_dual_ge_iff`), and dual generalized rank weight characterization of
     `r`-minimal codes (`isRankMinimalCode_iff_dual_genRankWeight_ge`), all proved from first
     principles under standard Lean axioms.
4. **Constant rank-weight codes (Theorem 4.6)**:
   * Three-way equivalence (`constRankWeight_tfae`) among constant rank weight on `r`-dimensional
     subcodes, `⟨col(G)⟩_F = ⊤`, and `wt(C) = dim_F C`.
5. **Minimal lengths of $r$-minimal codes (Section 5 intro, Proposition 5.1, Corollary 5.1)**:
   * Definition and API for `minCuttingBlockingDim`, equality with the minimal length of
     `[n, k]` `r`-minimal codes (`minCuttingBlockingDim_eq_sInf_length`), and general lower/upper
     bounds and exact values in Corollary 5.1(1)–(3).

## Source correspondence

* `main.tex`:
  * Section 4.3 (lines 821–931): Theorem 4.3, Remark 4.3, Theorem 4.4, Corollary 4.3(1)–(4),
    Theorem 4.5, and Theorem 4.6.
  * Section 5 intro (lines 934–950, 981–994): equation (5.1) (`minCuttingBlockingDim`),
    Proposition 5.1, equation (5.2), and Corollary 5.1(1)–(3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_15592

open _root_.Papers.arxiv_2408_15592.RankMetric LatticeSupport

/-! ### Generator-matrix injectivity and column-span helpers -/

section Helpers

private lemma vecMulLinear_injective_of_isGeneratorMatrix {E : Type*} [Field E] {k n : ℕ}
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k)
    {G : Matrix (Fin k) (Fin n) E} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    Function.Injective G.vecMulLinear := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hrank : G.rank = k := by rw [← Matrix.finrank_generatedBy, hgen, hC]
  have hrow : LinearIndependent E G.row := by
    rw [Matrix.rank_eq_finrank_span_row, eq_comm] at hrank
    exact linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Set.finrank, ← hrank, Fintype.card_fin])
  intro a b hab
  have h0 : Matrix.vecMul (a - b) G = 0 := by
    change G.vecMulLinear (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hlin : ∑ i : Fin k, (a - b) i • G.row i = 0 := by
    ext j
    simpa only [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using congrFun h0 j
  have hcoeff := Fintype.linearIndependent_iff.mp hrow (a - b) hlin
  ext i
  exact sub_eq_zero.mp (hcoeff i)

private lemma span_cols_eq_top_of_isGeneratorMatrix {E : Type*} [Field E] {k n : ℕ}
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k)
    {G : Matrix (Fin k) (Fin n) E} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    Submodule.span E (Set.range G.col) = ⊤ := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hrank : G.rank = k := by rw [← Matrix.finrank_generatedBy, hgen, hC]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  exact Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])

private lemma span_F_span_cols_eq_top_of_isGeneratorMatrix {F E : Type*} [Field F] [Field E]
    [Algebra F E] {k n : ℕ} {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k)
    {G : Matrix (Fin k) (Fin n) E} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    Submodule.span E ((Submodule.span F (Set.range G.col) : Submodule F (Fin k → E)) :
      Set (Fin k → E)) = ⊤ := by
  refine top_unique ?_
  rw [← span_cols_eq_top_of_isGeneratorMatrix hC hG]
  exact Submodule.span_mono Submodule.subset_span

private lemma finrank_coe_restrictScalars_fin_fun {F E : Type*} [Field F] [Field E] [Algebra F E]
    (k : ℕ) :
    Module.finrank F (Fin k → E) = Module.finrank F E * k := by
  rw [← Module.finrank_mul_finrank F E (Fin k → E), Module.finrank_fin_fun]

end Helpers


/-! ### Theorem 4.3: Rank-minimal subcodes and cutting $r$-blocking sets -/

section Theorem4_3

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **Theorem 4.3 (subcode criterion)**: for an `[n, k]` rank-metric code `C ≤ E^n` with
generator matrix `G : Matrix (Fin k) (Fin n) E`, column `F`-span `U = ⟨col(G)⟩_F`, and
`B ≤ E^k`, the subcode `D = B.map G.vecMulLinear` is rank minimal in `C` if and only if
`⟨B^⊥ ∩ U⟩_E = B^⊥`. -/
theorem isRankMinimalIn_map_vecMulLinear_iff {k n : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (B : Submodule E (Fin k → E)) :
    RankMetric.IsRankMinimalIn F (B.map G.vecMulLinear) C ↔
      Submodule.span E
          ((B.euclideanDual.restrictScalars F ⊓
            Submodule.span F (Set.range G.col) : Submodule F (Fin k → E)) :
            Set (Fin k → E)) =
        B.euclideanDual := by
  let hY := hasLatticeLength_submodule_fin_fun F n
  let hσ := isSublinearSupport_rowSupport F E n
  let hμ := fun y : Submodule F (Fin n → F) ↦
    finrank_supportSubmodule_rowSupport (F := F) (E := E) y
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hinj : Function.Injective G.vecMulLinear :=
    vecMulLinear_injective_of_isGeneratorMatrix hC hG
  set U : Submodule F (Fin k → E) := Submodule.span F (Set.range G.col)
  have hU_span : Submodule.span E (U : Set (Fin k → E)) = ⊤ :=
    span_F_span_cols_eq_top_of_isGeneratorMatrix hC hG
  set D : Submodule E (Fin n → E) := B.map G.vecMulLinear
  have hDC : D ≤ C := by
    rw [← hgen, Matrix.generatedBy_def]
    exact LinearMap.map_le_range
  rw [← isSigmaMinimalSubcode_rowSupport_iff,
    isSigmaMinimalSubcode_iff_forall_eq_of_setSupport_le hY hσ hμ hDC]
  set K : Submodule E (Fin k → E) :=
    Submodule.span E ((B.euclideanDual.restrictScalars F ⊓ U : Submodule F (Fin k → E)) :
      Set (Fin k → E))
  have hKB : K ≤ B.euclideanDual :=
    Submodule.span_le.mpr fun _ hx ↦ hx.1
  constructor
  · intro hmin
    by_contra hne
    have hlt : K < B.euclideanDual := lt_of_le_of_ne hKB hne
    have hBne_top : B.euclideanDual ≠ ⊤ := by
      intro htop
      apply hne
      have heq : (B.euclideanDual.restrictScalars F ⊓ U : Submodule F (Fin k → E)) = U := by
        rw [htop, Submodule.restrictScalars_top, top_inf_eq]
      rw [show K = Submodule.span E ((B.euclideanDual.restrictScalars F ⊓ U :
        Submodule F (Fin k → E)) : Set (Fin k → E)) from rfl, heq, hU_span, htop]
    have hnot_top : ¬ (⊤ : Submodule E (Fin k → E)) ≤ B.euclideanDual :=
      fun hle ↦ hBne_top (top_unique hle)
    obtain ⟨v, _, hvB⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_top
    let I : Submodule E (Fin k → E) := Submodule.span E {v}
    have hv0 : v ≠ 0 := fun h0 ↦ hvB (h0 ▸ B.euclideanDual.zero_mem)
    have hIdim : Module.finrank E I = 1 := finrank_span_singleton hv0
    have hKlt : Module.finrank E K < Module.finrank E B.euclideanDual :=
      Submodule.finrank_strictMono hlt
    have hKI_le : Module.finrank E ↥(K ⊔ I) ≤ Module.finrank E B.euclideanDual := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K I
      rw [hIdim] at hgrass
      omega
    have hB_top : Module.finrank E B.euclideanDual ≤
        Module.finrank E (⊤ : Submodule E (Fin k → E)) := by
      rw [finrank_top]
      exact Submodule.finrank_le _
    obtain ⟨W, hKIW, _, hWdim⟩ :=
      exists_le_and_le_and_finrank_eq (le_top : K ⊔ I ≤ ⊤) hKI_le hB_top
    let P : Submodule E (Fin k → E) := W.euclideanDual
    have hPW : P.euclideanDual = W := Submodule.euclideanDual_euclideanDual W
    let Q : Submodule E (Fin n → E) := P.map G.vecMulLinear
    have hQC : Q ≤ C := by
      rw [← hgen, Matrix.generatedBy_def]
      exact LinearMap.map_le_range
    have hPdim : Module.finrank E P = Module.finrank E B := by
      have h1 := Submodule.finrank_add_finrank_euclideanDual B
      have h2 := Submodule.finrank_add_finrank_euclideanDual W
      dsimp only [P]
      omega
    have hQdim : Module.finrank E Q = Module.finrank E D := by
      rw [show Q = P.map G.vecMulLinear from rfl, show D = B.map G.vecMulLinear from rfl,
        (Submodule.equivMapOfInjective G.vecMulLinear hinj P).finrank_eq.symm,
        (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq.symm, hPdim]
    have hQsupp : setSupport hY (_root_.RankMetric.rowSupport F E) (Q : Set (Fin n → E)) ≤
        setSupport hY (_root_.RankMetric.rowSupport F E) (D : Set (Fin n → E)) := by
      rw [setSupport_rowSupport_eq_rankSupport, setSupport_rowSupport_eq_rankSupport,
        RankMetric.rankSupport_map_vecMulLinear_le_iff, hPW]
      intro x hx
      exact hKIW (Submodule.mem_sup_left (Submodule.subset_span hx))
    have hQD : Q = D := hmin Q hQC hQdim hQsupp
    have hPB : P = B := Submodule.map_injective_of_injective hinj hQD
    have hWB : W = B.euclideanDual := by rw [← hPW, hPB]
    exact hvB (hWB ▸ hKIW (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  · intro hKB_eq Q hQC hQdim hsupp
    let P : Submodule E (Fin k → E) := Q.comap G.vecMulLinear
    have hQP : P.map G.vecMulLinear = Q := by
      rw [Submodule.map_comap_eq, ← Matrix.generatedBy_def, hgen, inf_eq_right.mpr hQC]
    rw [setSupport_rowSupport_eq_rankSupport, setSupport_rowSupport_eq_rankSupport,
      ← hQP, RankMetric.rankSupport_map_vecMulLinear_le_iff] at hsupp
    have hBP : B.euclideanDual ≤ P.euclideanDual := by
      rw [← hKB_eq]
      exact Submodule.span_le.mpr fun x hx ↦ hsupp hx
    have hPB : P ≤ B := Submodule.euclideanDual_le_euclideanDual_iff.mp hBP
    have hQD : Q ≤ D := hQP ▸ Submodule.map_mono hPB
    exact Submodule.eq_of_le_of_finrank_eq hQD hQdim

/-- **Theorem 4.3 (code criterion)**: for `r ≤ k`, an `[n, k]` rank-metric code `C ≤ E^n` with
generator matrix `G : Matrix (Fin k) (Fin n) E`, and column `F`-span `U = ⟨col(G)⟩_F`, `C` is
`r`-minimal with respect to rank metric if and only if `U` is a cutting `r`-blocking set of
`Fin k → E`. -/
theorem isRankMinimalCode_iff_isCuttingBlockingSet {k n r : ℕ} (hr : r ≤ k)
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k)
    {G : Matrix (Fin k) (Fin n) E} (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) :
    RankMetric.IsRankMinimalCode F C r ↔
      IsCuttingBlockingSet E (Submodule.span F (Set.range G.col) : Set (Fin k → E)) r := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hinj : Function.Injective G.vecMulLinear :=
    vecMulLinear_injective_of_isGeneratorMatrix hC hG
  set U : Submodule F (Fin k → E) := Submodule.span F (Set.range G.col)
  have h1 : RankMetric.IsRankMinimalCode F C r ↔
      ∀ A : Submodule E (Fin k → E), Module.finrank E A = r →
        Submodule.span E ((A.euclideanDual.restrictScalars F ⊓ U : Submodule F (Fin k → E)) :
          Set (Fin k → E)) = A.euclideanDual := by
    rw [RankMetric.isRankMinimalCode_def]
    constructor
    · intro h A hA
      have hDC : A.map G.vecMulLinear ≤ C := by
        rw [← hgen, Matrix.generatedBy_def]
        exact LinearMap.map_le_range
      have hDdim : Module.finrank E (A.map G.vecMulLinear) = r := by
        rw [← hA]
        exact (Submodule.equivMapOfInjective G.vecMulLinear hinj A).finrank_eq.symm
      exact (isRankMinimalIn_map_vecMulLinear_iff hC hG A).mp (h hDC hDdim)
    · intro h D hDC hDr
      let A : Submodule E (Fin k → E) := D.comap G.vecMulLinear
      have hAD : A.map G.vecMulLinear = D := by
        rw [Submodule.map_comap_eq, ← Matrix.generatedBy_def, hgen, inf_eq_right.mpr hDC]
      have hAdim : Module.finrank E A = r := by
        rw [← hDr, ← hAD]
        exact (Submodule.equivMapOfInjective G.vecMulLinear hinj A).finrank_eq
      rw [← hAD, isRankMinimalIn_map_vecMulLinear_iff hC hG A]
      exact h A hAdim
  rw [h1, isCuttingBlockingSet_iff, Module.finrank_fin_fun E]
  have hcoe_inter : ∀ W : Submodule E (Fin k → E),
      ((W.restrictScalars F ⊓ U : Submodule F (Fin k → E)) : Set (Fin k → E)) =
        (U : Set (Fin k → E)) ∩ (W : Set (Fin k → E)) := fun W ↦ by
    ext x
    simp [Set.inter_comm]
  constructor
  · intro h W hW
    let A : Submodule E (Fin k → E) := W.euclideanDual
    have hAdim : Module.finrank E A = r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual W
      rw [Fintype.card_fin, hW] at hsum
      dsimp only [A]
      omega
    have heq := h A hAdim
    rw [Submodule.euclideanDual_euclideanDual, hcoe_inter] at heq
    exact heq
  · intro h A hA
    have hWdim : Module.finrank E A.euclideanDual = k - r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual A
      rw [Fintype.card_fin, hA] at hsum
      omega
    have heq := h A.euclideanDual hWdim
    rw [← hcoe_inter] at heq
    exact heq

end Theorem4_3


/-! ### Remark 4.3: Sum-rank metric extension -/

section Remark4_3

/-- Block generator evaluation `(γ ↦ (γ H₁, ..., γ Hₜ))` for a family of generator matrices
`H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E`. -/
def sumRankGeneratorMap {E : Type*} [CommSemiring E] {k t : ℕ} {w : Fin t → ℕ}
    (H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E) :
    (Fin k → E) →ₗ[E] (∀ s : Fin t, Fin (w s) → E) where
  toFun γ s := Matrix.vecMul γ (H s)
  map_add' γ₁ γ₂ := funext fun s ↦ by
    ext j
    simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c γ := funext fun s ↦ by
    ext j
    simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum]

/-- Definitional expansion of `sumRankGeneratorMap`. -/
theorem sumRankGeneratorMap_def {E : Type*} [CommSemiring E] {k t : ℕ} {w : Fin t → ℕ}
    (H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E) :
    ⇑(sumRankGeneratorMap H) = fun γ s ↦ Matrix.vecMul γ (H s) := by
  rfl

/-- Coordinate evaluation of `sumRankGeneratorMap`. -/
@[simp, grind =]
theorem sumRankGeneratorMap_apply {E : Type*} [CommSemiring E] {k t : ℕ} {w : Fin t → ℕ}
    (H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E) (γ : Fin k → E) (s : Fin t) :
    sumRankGeneratorMap H γ s = Matrix.vecMul γ (H s) := by
  rfl

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma sumRankGeneratorMap_injective {k t : ℕ} {w : Fin t → ℕ}
    {C : Submodule E (∀ s : Fin t, Fin (w s) → E)} (hC : Module.finrank E C = k)
    {H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E}
    (hH : LinearMap.range (sumRankGeneratorMap H) = C) :
    Function.Injective (sumRankGeneratorMap H) := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := E)]
  have hrn := (sumRankGeneratorMap H).finrank_range_add_finrank_ker
  rw [hH, hC, Module.finrank_fin_fun E] at hrn
  omega

private lemma span_iUnion_cols_eq_top {k t : ℕ} {w : Fin t → ℕ}
    {C : Submodule E (∀ s : Fin t, Fin (w s) → E)} (hC : Module.finrank E C = k)
    {H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E}
    (hH : LinearMap.range (sumRankGeneratorMap H) = C) :
    Submodule.span E
        (⋃ s : Fin t, (Submodule.span F (Set.range (H s).col) : Set (Fin k → E))) =
      ⊤ := by
  set S : Set (Fin k → E) :=
    ⋃ s : Fin t, (Submodule.span F (Set.range (H s).col) : Set (Fin k → E))
  have hinj := sumRankGeneratorMap_injective hC hH
  rw [← Submodule.euclideanDual_euclideanDual (Submodule.span E S),
    ← Submodule.euclideanDual_bot_eq_top]
  congr 1
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_euclideanDual_span] at hx
  have hx0 : sumRankGeneratorMap H x = sumRankGeneratorMap H 0 := by
    ext s j
    have hmem : (H s).col j ∈ S :=
      Set.mem_iUnion.mpr ⟨s, Submodule.subset_span ⟨j, rfl⟩⟩
    have hdot := hx hmem
    rw [dotProduct_comm] at hdot
    simpa [sumRankGeneratorMap_apply, Matrix.vecMul, dotProduct, Matrix.col_apply] using hdot
  exact (Submodule.mem_bot E).mpr (hinj hx0)

private lemma image_proj_map_sumRankGeneratorMap {k t : ℕ} {w : Fin t → ℕ}
    (H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E) (B : Submodule E (Fin k → E)) (s : Fin t) :
    (fun θ : ∀ i : Fin t, Fin (w i) → E ↦ θ s) ''
        ((B.map (sumRankGeneratorMap H) : Submodule E (∀ i : Fin t, Fin (w i) → E)) :
          Set (∀ i : Fin t, Fin (w i) → E)) =
      (fun γ : Fin k → E ↦ Matrix.vecMul γ (H s)) '' (B : Set (Fin k → E)) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, (sumRankGeneratorMap_apply H γ s).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨sumRankGeneratorMap H γ, ⟨γ, hγ, rfl⟩, sumRankGeneratorMap_apply H γ s⟩

variable [FiniteDimensional F E]

/-- **Remark 4.3 (subcode criterion)**: for a `k`-dimensional sum-rank code `C ≤ ∏_s E^{w_s}`
generated by `(H₁, ..., Hₜ)` via `sumRankGeneratorMap H` with `U = ⋃_s ⟨col(H_s)⟩_F`,
`D = B.map (sumRankGeneratorMap H)` is sum-rank minimal in `C` if and only if
`⟨B^⊥ ∩ U⟩_E = B^⊥`. -/
theorem isSumRankMinimalIn_map_iff {k t : ℕ} {w : Fin t → ℕ}
    {C : Submodule E (∀ s : Fin t, Fin (w s) → E)} (hC : Module.finrank E C = k)
    {H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E}
    (hH : LinearMap.range (sumRankGeneratorMap H) = C) (B : Submodule E (Fin k → E)) :
    IsSumRankMinimalIn F (B.map (sumRankGeneratorMap H)) C ↔
      Submodule.span E
          ((B.euclideanDual : Set (Fin k → E)) ∩
            ⋃ s : Fin t, (Submodule.span F (Set.range (H s).col) : Set (Fin k → E))) =
        B.euclideanDual := by
  let hY := hasLatticeLength_sumRank F w
  let hσ := isSublinearSupport_sumRankWordSupport F E w
  let hμ := fun y : ∀ i : Fin t, Submodule F (Fin (w i) → F) ↦
    finrank_supportSubmodule_sumRankWordSupport (F := F) (E := E) y
  let φ := sumRankGeneratorMap H
  have hinj : Function.Injective φ := sumRankGeneratorMap_injective hC hH
  set U : Set (Fin k → E) :=
    ⋃ s : Fin t, (Submodule.span F (Set.range (H s).col) : Set (Fin k → E))
  have hU_span : Submodule.span E U = ⊤ := span_iUnion_cols_eq_top hC hH
  set D : Submodule E (∀ s : Fin t, Fin (w s) → E) := B.map φ
  have hDC : D ≤ C := hH ▸ LinearMap.map_le_range
  rw [isSumRankMinimalIn_iff,
    isSigmaMinimalSubcode_iff_forall_eq_of_setSupport_le hY hσ hμ hDC]
  set K : Submodule E (Fin k → E) := Submodule.span E ((B.euclideanDual : Set (Fin k → E)) ∩ U)
  have hKB : K ≤ B.euclideanDual :=
    Submodule.span_le.mpr Set.inter_subset_left
  have hsupp_iff : ∀ P : Submodule E (Fin k → E),
      setSupport hY (sumRankWordSupport F)
          ((P.map φ : Submodule E (∀ s : Fin t, Fin (w s) → E)) :
            Set (∀ s : Fin t, Fin (w s) → E)) ≤
          setSupport hY (sumRankWordSupport F)
            (D : Set (∀ s : Fin t, Fin (w s) → E)) ↔
        (B.euclideanDual : Set (Fin k → E)) ∩ U ⊆ (P.euclideanDual : Set (Fin k → E)) := by
    intro P
    rw [Pi.le_def]
    dsimp only [D, φ]
    simp_rw [setSupport_sumRankWordSupport_apply, image_proj_map_sumRankGeneratorMap,
      RankMetric.rankSupport_image_vecMul_le_iff, euclideanDualSet_coe]
    constructor
    · intro hs x ⟨hxB, hxU⟩
      obtain ⟨s, hsU⟩ := Set.mem_iUnion.mp hxU
      exact hs s ⟨hxB, hsU⟩
    · intro hsub s x ⟨hxB, hxU⟩
      exact hsub ⟨hxB, Set.mem_iUnion.mpr ⟨s, hxU⟩⟩
  constructor
  · intro hmin
    by_contra hne
    have hlt : K < B.euclideanDual := lt_of_le_of_ne hKB hne
    have hBne_top : B.euclideanDual ≠ ⊤ := by
      intro htop
      apply hne
      have heq : (B.euclideanDual : Set (Fin k → E)) ∩ U = U := by
        rw [htop, Submodule.top_coe, Set.univ_inter]
      rw [show K = Submodule.span E ((B.euclideanDual : Set (Fin k → E)) ∩ U) from rfl,
        heq, hU_span, htop]
    have hnot_top : ¬ (⊤ : Submodule E (Fin k → E)) ≤ B.euclideanDual :=
      fun hle ↦ hBne_top (top_unique hle)
    obtain ⟨v, _, hvB⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_top
    let I : Submodule E (Fin k → E) := Submodule.span E {v}
    have hv0 : v ≠ 0 := fun h0 ↦ hvB (h0 ▸ B.euclideanDual.zero_mem)
    have hIdim : Module.finrank E I = 1 := finrank_span_singleton hv0
    have hKlt : Module.finrank E K < Module.finrank E B.euclideanDual :=
      Submodule.finrank_strictMono hlt
    have hKI_le : Module.finrank E ↥(K ⊔ I) ≤ Module.finrank E B.euclideanDual := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K I
      rw [hIdim] at hgrass
      omega
    have hB_top : Module.finrank E B.euclideanDual ≤
        Module.finrank E (⊤ : Submodule E (Fin k → E)) := by
      rw [finrank_top]
      exact Submodule.finrank_le _
    obtain ⟨W, hKIW, _, hWdim⟩ :=
      exists_le_and_le_and_finrank_eq (le_top : K ⊔ I ≤ ⊤) hKI_le hB_top
    let P : Submodule E (Fin k → E) := W.euclideanDual
    have hPW : P.euclideanDual = W := Submodule.euclideanDual_euclideanDual W
    let Q : Submodule E (∀ s : Fin t, Fin (w s) → E) := P.map φ
    have hQC : Q ≤ C := hH ▸ LinearMap.map_le_range
    have hPdim : Module.finrank E P = Module.finrank E B := by
      have h1 := Submodule.finrank_add_finrank_euclideanDual B
      have h2 := Submodule.finrank_add_finrank_euclideanDual W
      dsimp only [P]
      omega
    have hQdim : Module.finrank E Q = Module.finrank E D := by
      rw [show Q = P.map φ from rfl, show D = B.map φ from rfl,
        (Submodule.equivMapOfInjective φ hinj P).finrank_eq.symm,
        (Submodule.equivMapOfInjective φ hinj B).finrank_eq.symm, hPdim]
    have hQsupp : setSupport hY (sumRankWordSupport F)
          (Q : Set (∀ s : Fin t, Fin (w s) → E)) ≤
        setSupport hY (sumRankWordSupport F)
          (D : Set (∀ s : Fin t, Fin (w s) → E)) := by
      rw [show Q = P.map φ from rfl, hsupp_iff P, hPW]
      intro x hx
      exact hKIW (Submodule.mem_sup_left (Submodule.subset_span hx))
    have hQD : Q = D := hmin Q hQC hQdim hQsupp
    have hPB : P = B := Submodule.map_injective_of_injective hinj hQD
    have hWB : W = B.euclideanDual := by rw [← hPW, hPB]
    exact hvB (hWB ▸ hKIW (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  · intro hKB_eq Q hQC hQdim hsupp
    let P : Submodule E (Fin k → E) := Q.comap φ
    have hQP : P.map φ = Q := by
      rw [Submodule.map_comap_eq, hH, inf_eq_right.mpr hQC]
    rw [← hQP, hsupp_iff P] at hsupp
    have hBP : B.euclideanDual ≤ P.euclideanDual := by
      rw [← hKB_eq]
      exact Submodule.span_le.mpr hsupp
    have hPB : P ≤ B := Submodule.euclideanDual_le_euclideanDual_iff.mp hBP
    have hQD : Q ≤ D := hQP ▸ Submodule.map_mono hPB
    exact Submodule.eq_of_le_of_finrank_eq hQD hQdim

/-- **Remark 4.3 (code criterion)**: under the hypotheses of `isSumRankMinimalIn_map_iff`, for
`r ≤ k`, `C` is `r`-minimal with respect to the sum-rank metric if and only if
`U = ⋃_s ⟨col(H_s)⟩_F` is a cutting `r`-blocking set of `Fin k → E`. -/
theorem isSumRankMinimalCode_iff_isCuttingBlockingSet {k t : ℕ} {w : Fin t → ℕ}
    {r : ℕ} (hr : r ≤ k)
    {C : Submodule E (∀ s : Fin t, Fin (w s) → E)} (hC : Module.finrank E C = k)
    {H : ∀ s : Fin t, Matrix (Fin k) (Fin (w s)) E}
    (hH : LinearMap.range (sumRankGeneratorMap H) = C) :
    IsSumRankMinimalCode F C r ↔
      IsCuttingBlockingSet E
        (⋃ s : Fin t, (Submodule.span F (Set.range (H s).col) : Set (Fin k → E))) r := by
  let φ := sumRankGeneratorMap H
  have hinj : Function.Injective φ := sumRankGeneratorMap_injective hC hH
  have h1 : IsSumRankMinimalCode F C r ↔
      ∀ A : Submodule E (Fin k → E), Module.finrank E A = r →
        Submodule.span E ((A.euclideanDual : Set (Fin k → E)) ∩
          ⋃ s : Fin t, (Submodule.span F (Set.range (H s).col) : Set (Fin k → E))) =
          A.euclideanDual := by
    rw [isSumRankMinimalCode_iff, isSigmaMinimalCode_iff]
    constructor
    · intro h A hA
      have hDC : A.map φ ≤ C := hH ▸ LinearMap.map_le_range
      have hDdim : Module.finrank E (A.map φ) = r := by
        rw [← hA]
        exact (Submodule.equivMapOfInjective φ hinj A).finrank_eq.symm
      exact (isSumRankMinimalIn_map_iff hC hH A).mp
        (isSumRankMinimalIn_iff.mpr (h (A.map φ) hDC hDdim))
    · intro h D hDC hDr
      let A : Submodule E (Fin k → E) := D.comap φ
      have hAD : A.map φ = D := by
        rw [Submodule.map_comap_eq, hH, inf_eq_right.mpr hDC]
      have hAdim : Module.finrank E A = r := by
        rw [← hDr, ← hAD]
        exact (Submodule.equivMapOfInjective φ hinj A).finrank_eq
      rw [← isSumRankMinimalIn_iff, ← hAD, isSumRankMinimalIn_map_iff hC hH A]
      exact h A hAdim
  rw [h1, isCuttingBlockingSet_iff, Module.finrank_fin_fun E]
  constructor
  · intro h W hW
    let A : Submodule E (Fin k → E) := W.euclideanDual
    have hAdim : Module.finrank E A = r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual W
      rw [Fintype.card_fin, hW] at hsum
      dsimp only [A]
      omega
    have heq := h A hAdim
    rw [Submodule.euclideanDual_euclideanDual, Set.inter_comm] at heq
    exact heq
  · intro h A hA
    have hWdim : Module.finrank E A.euclideanDual = k - r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual A
      rw [Fintype.card_fin, hA] at hsum
      omega
    have heq := h A.euclideanDual hWdim
    rwa [Set.inter_comm] at heq

end Remark4_3


/-! ### Theorem 4.4 & Corollary 4.3: Generalized rank weights and $r$-minimality -/

section Theorem4_4_And_Corollary4_3

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
/-- Formula for `(r + 1)`-th generalized rank weight of an `[n, k]` code `C` with generator
matrix `G` and column `F`-span `U = ⟨col(G)⟩_F`:
`d_{r+1}(C) = min { dim_F U - dim_F(M ∩ U) | M ≤_E E^k, dim_E M = k - r - 1 }`. -/
theorem genRankWeight_eq_sInf_sub_finrank {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (hr : r < k) :
    RankMetric.genRankWeight F C (r + 1) =
      sInf {d : ℕ | ∃ M : Submodule E (Fin k → E), Module.finrank E M = k - r - 1 ∧
        d = Module.finrank F (Submodule.span F (Set.range G.col)) -
          Module.finrank F
            ↥(M.restrictScalars F ⊓ Submodule.span F (Set.range G.col))} := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hinj : Function.Injective G.vecMulLinear :=
    vecMulLinear_injective_of_isGeneratorMatrix hC hG
  rw [RankMetric.genRankWeight_def]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hDC, hDdim, hDw⟩
    let B : Submodule E (Fin k → E) := D.comap G.vecMulLinear
    have hBD : B.map G.vecMulLinear = D := by
      rw [Submodule.map_comap_eq, ← Matrix.generatedBy_def, hgen, inf_eq_right.mpr hDC]
    have hBdim : Module.finrank E B = r + 1 := by
      rw [← hDdim, ← hBD]
      exact (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq
    refine ⟨B.euclideanDual, ?_, ?_⟩
    · have hsum := Submodule.finrank_add_finrank_euclideanDual B
      rw [Fintype.card_fin, hBdim] at hsum
      omega
    · rw [← hDw, ← hBD, RankMetric.rankWeight_map_vecMulLinear]
  · rintro ⟨M, hMdim, hMw⟩
    let B : Submodule E (Fin k → E) := M.euclideanDual
    have hBM : B.euclideanDual = M := Submodule.euclideanDual_euclideanDual M
    let D : Submodule E (Fin n → E) := B.map G.vecMulLinear
    have hDC : D ≤ C := by
      rw [← hgen, Matrix.generatedBy_def]
      exact LinearMap.map_le_range
    have hDdim : Module.finrank E D = r + 1 := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual M
      rw [Fintype.card_fin, hMdim] at hsum
      have hBdim : Module.finrank E B = r + 1 := by dsimp only [B]; omega
      rw [← hBdim]
      exact (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq.symm
    refine ⟨D, hDC, hDdim, ?_⟩
    rw [hMw, show D = B.map G.vecMulLinear from rfl, RankMetric.rankWeight_map_vecMulLinear, hBM]

/-- **Theorem 4.4 (Second proof)**: an `[n, k]` code `C` (`r < k`) is `r`-minimal with respect to
rank metric if and only if `[E : F] * r + 1 ≤ genRankWeight F C (r + 1)`. -/
theorem isRankMinimalCode_iff_genRankWeight_ge {k n r : ℕ}
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k) (hr : r < k) :
    RankMetric.IsRankMinimalCode F C r ↔
      Module.finrank F E * r + 1 ≤ RankMetric.genRankWeight F C (r + 1) := by
  let hY := hasLatticeLength_submodule_fin_fun F n
  let hσ := isSublinearSupport_rowSupport F E n
  let hμ := fun y : Submodule F (Fin n → F) ↦
    finrank_supportSubmodule_rowSupport (F := F) (E := E) y
  rw [← isSigmaMinimalCode_rowSupport_iff,
    isSigmaMinimalCode_iff_forall_setSupport_ne hY hσ hμ]
  constructor
  · intro hmin
    rw [RankMetric.le_genRankWeight_iff (by rw [hC]; exact hr)]
    intro D hDC hDdim
    by_contra hlt
    have hle : RankMetric.rankWeight F (D : Set (Fin n → E)) ≤ Module.finrank F E * r := by omega
    obtain ⟨Q, hQD, hQdim, hQwt⟩ := exists_subcode_rankWeight_eq_min (F := F) hDdim (Nat.le_succ r)
    rw [Nat.min_eq_right hle] at hQwt
    have hsupp_le : RankMetric.rankSupport F (Q : Set (Fin n → E)) ≤
        RankMetric.rankSupport F (D : Set (Fin n → E)) :=
      RankMetric.rankSupport_mono hQD
    have hsupp_eq : RankMetric.rankSupport F (Q : Set (Fin n → E)) =
        RankMetric.rankSupport F (D : Set (Fin n → E)) :=
      Submodule.eq_of_le_of_finrank_eq hsupp_le hQwt
    rw [← setSupport_rowSupport_eq_rankSupport,
      ← setSupport_rowSupport_eq_rankSupport] at hsupp_eq
    exact hmin D Q hDC hQD hDdim hQdim hsupp_eq
  · intro hge D P hDC hPD hDdim hPdim heq
    have hwt_eq : RankMetric.rankWeight F (P : Set (Fin n → E)) =
        RankMetric.rankWeight F (D : Set (Fin n → E)) := by
      have hP_supp : RankMetric.rankSupport F (P : Set (Fin n → E)) =
          setSupport hY (_root_.RankMetric.rowSupport F E) (P : Set (Fin n → E)) :=
        (setSupport_rowSupport_eq_rankSupport (P : Set (Fin n → E))).symm
      have hD_supp : RankMetric.rankSupport F (D : Set (Fin n → E)) =
          setSupport hY (_root_.RankMetric.rowSupport F E) (D : Set (Fin n → E)) :=
        (setSupport_rowSupport_eq_rankSupport (D : Set (Fin n → E))).symm
      rw [RankMetric.rankWeight_def, RankMetric.rankWeight_def, hP_supp, hD_supp, heq]
    have hPle : RankMetric.rankWeight F (P : Set (Fin n → E)) ≤ Module.finrank F E * r := by
      have h1 := rankWeight_subcode_le_min (F := F) (le_refl P) hPdim
      exact h1.trans (min_le_left _ _)
    have hDge : Module.finrank F E * r + 1 ≤ RankMetric.rankWeight F (D : Set (Fin n → E)) :=
      hge.trans (RankMetric.genRankWeight_le hDC hDdim)
    omega

/-- **Theorem 4.4 (First proof via cutting `r`-blocking sets)**: independent derivation of
`IsRankMinimalCode F C r ↔ [E : F] * r + 1 ≤ genRankWeight F C (r + 1)` from
`genRankWeight_eq_sInf_sub_finrank`, `isCuttingBlockingSet_subspace_iff_isEvasive`, and
`isRankMinimalCode_iff_isCuttingBlockingSet`. -/
theorem isRankMinimalCode_iff_genRankWeight_ge_via_cutting {k n r : ℕ}
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k) (hr : r < k) :
    RankMetric.IsRankMinimalCode F C r ↔
      Module.finrank F E * r + 1 ≤ RankMetric.genRankWeight F C (r + 1) := by
  subst hC
  set k := Module.finrank E C
  obtain ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  set U : Submodule F (Fin k → E) := Submodule.span F (Set.range G.col)
  have hU_span : Submodule.span E (U : Set (Fin k → E)) = ⊤ :=
    span_F_span_cols_eq_top_of_isGeneratorMatrix rfl hG
  rw [isRankMinimalCode_iff_isCuttingBlockingSet hr.le rfl hG,
    isCuttingBlockingSet_subspace_iff_isEvasive (Module.finrank_fin_fun E) hr,
    genRankWeight_eq_sInf_sub_finrank rfl hG hr]
  set S : Set ℕ :=
    {d : ℕ | ∃ M : Submodule E (Fin k → E), Module.finrank E M = k - r - 1 ∧
      d = Module.finrank F U - Module.finrank F ↥(M.restrictScalars F ⊓ U)}
  have hS_ne : S.Nonempty := by
    obtain ⟨M, _, hM⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule E (Fin k → E))
      (h := k - r - 1) (by rw [finrank_top, Module.finrank_fin_fun E]; omega)
    exact ⟨_, M, hM, rfl⟩
  have hsInf_iff : Module.finrank F E * r + 1 ≤ sInf S ↔ ∀ d ∈ S, Module.finrank F E * r + 1 ≤ d :=
    ⟨fun h d hd ↦ h.trans (Nat.sInf_le hd), fun h ↦ by
      obtain ⟨M, hM, hmin⟩ := Nat.sInf_mem hS_ne
      exact hmin ▸ h _ ⟨M, hM, rfl⟩⟩
  rw [hsInf_iff, isEvasive_iff]
  refine ⟨fun hEv d ⟨M, hM, hd⟩ ↦ ?_, fun hS ↦ ⟨hU_span, fun M hM ↦ ?_⟩⟩
  · have hle : (Module.finrank F ↥(U ⊓ M.restrictScalars F) : ℤ) ≤
        (Module.finrank F U : ℤ) - (Module.finrank F E * r : ℤ) - 1 := hEv.2 M hM
    rw [inf_comm] at hle
    have hinf_le : Module.finrank F ↥(M.restrictScalars F ⊓ U) ≤ Module.finrank F U :=
      Submodule.finrank_mono inf_le_right
    omega
  · have hd := hS _ ⟨M, hM, rfl⟩
    have hU_eq : U = Submodule.span F (Set.range G.col) := rfl
    rw [← hU_eq]
    rw [inf_comm] at hd
    have hinf_le : Module.finrank F ↥(U ⊓ M.restrictScalars F) ≤ Module.finrank F U :=
      Submodule.finrank_mono inf_le_left
    omega

/-- **Corollary 4.3(1)**: if `wt(C) ≥ (k - 1) [E : F] + 1`, then `C` is `r`-minimal for every
`r < k`. -/
theorem isRankMinimalCode_of_rankWeight_ge {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) (hr : r < k)
    (hwt : (k - 1) * Module.finrank F E + 1 ≤ RankMetric.rankWeight F (C : Set (Fin n → E))) :
    RankMetric.IsRankMinimalCode F C r := by
  subst hC
  obtain ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hU_wt : RankMetric.rankWeight F (C : Set (Fin n → E)) =
      Module.finrank F (Submodule.span F (Set.range G.col)) := by
    have h := RankMetric.rankWeight_generatedBy (F := F) G
    rwa [hgen] at h
  have hk : 1 ≤ Module.finrank E C := by omega
  have hblk_sub : IsCuttingBlockingSet E
      (Submodule.span F (Set.range G.col) : Set (Fin (Module.finrank E C) → E))
      (Module.finrank E C - 1) :=
    (isCuttingBlockingSet_sub_one_iff_finrank (Module.finrank_fin_fun E) hk).mpr (hU_wt ▸ hwt)
  have hblk : IsCuttingBlockingSet E
      (Submodule.span F (Set.range G.col) : Set (Fin (Module.finrank E C) → E)) r :=
    (isCuttingBlockingSet_sub_one_iff_forall_lt (Module.finrank_fin_fun E) hk).mp hblk_sub r hr
  exact (isRankMinimalCode_iff_isCuttingBlockingSet hr.le rfl hG).mpr hblk

/-- **Corollary 4.3(2)**: when `wt(C) = (k - 1) [E : F]` and `r < k`, `C` is `r`-minimal if and
only if the linearity index of `U = ⟨col(G)⟩_F` satisfies `ℒ(U) ≤ k - r - 2`. -/
theorem isRankMinimalCode_iff_linearityIndex_le {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (hr : r < k)
    (hwt : RankMetric.rankWeight F (C : Set (Fin n → E)) = (k - 1) * Module.finrank F E) :
    RankMetric.IsRankMinimalCode F C r ↔
      (linearityIndex E (Submodule.span F (Set.range G.col)) : ℤ) ≤
        (k : ℤ) - (r : ℤ) - 2 := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hU_wt : Module.finrank F (Submodule.span F (Set.range G.col)) =
      (k - 1) * Module.finrank F E := by
    rw [← RankMetric.rankWeight_generatedBy, hgen, hwt]
  rw [isRankMinimalCode_iff_isCuttingBlockingSet hr.le hC hG]
  exact isCuttingBlockingSet_iff_linearityIndex_le_of_finrank_eq
    (Module.finrank_fin_fun E) hr hU_wt

/-- **Corollary 4.3(3)**: if `C` is an `[n, k]` `r`-minimal code (`r < k`) with generator matrix
`G` and `U = ⟨col(G)⟩_F`, then `([E : F] - 1)(r + min (k - r - 1) ℒ(U)) + k ≤ wt(C)`. -/
theorem mul_add_le_rankWeight_of_isRankMinimalCode {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (hr : r < k)
    (hmin : RankMetric.IsRankMinimalCode F C r) :
    (Module.finrank F E - 1) *
        (r + min (k - r - 1) (linearityIndex E (Submodule.span F (Set.range G.col)))) + k ≤
      RankMetric.rankWeight F (C : Set (Fin n → E)) := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hU_wt : RankMetric.rankWeight F (C : Set (Fin n → E)) =
      Module.finrank F (Submodule.span F (Set.range G.col)) := by
    rw [← hgen, RankMetric.rankWeight_generatedBy]
  have hblk := (isRankMinimalCode_iff_isCuttingBlockingSet hr.le hC hG).mp hmin
  rw [hU_wt]
  exact mul_add_le_finrank_of_isCuttingBlockingSet (Module.finrank_fin_fun E) hr hblk

/-- **Corollary 4.3(4)**: if `[E : F] - 1 ≤ r < k` and `C` is an `[n, k]` `r`-minimal code, then
`wt(C) ≥ (k - 1) [E : F] + 1`. -/
theorem mul_add_one_le_rankWeight_of_isRankMinimalCode {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) (hmr : Module.finrank F E - 1 ≤ r) (hr : r < k)
    (hmin : RankMetric.IsRankMinimalCode F C r) :
    (k - 1) * Module.finrank F E + 1 ≤ RankMetric.rankWeight F (C : Set (Fin n → E)) := by
  subst hC
  obtain ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hU_wt : RankMetric.rankWeight F (C : Set (Fin n → E)) =
      Module.finrank F (Submodule.span F (Set.range G.col)) := by
    have h := RankMetric.rankWeight_generatedBy (F := F) G
    rwa [hgen] at h
  have hmk : Module.finrank F E ≤ Module.finrank E C := by omega
  have hblk := (isRankMinimalCode_iff_isCuttingBlockingSet hr.le rfl hG).mp hmin
  rw [hU_wt]
  exact mul_add_one_le_finrank_of_isCuttingBlockingSet (Module.finrank_fin_fun E) hmk hmr hr hblk

end Theorem4_4_And_Corollary4_3


/-! ### Wei-type rank-weight duality and Theorem 4.5 -/

section WeiTypeDualityAndTheorem4_5

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

private lemma span_embedWord_finrank {n : ℕ} (W : Submodule F (Fin n → F)) :
    Module.finrank E
        (Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F)))) =
      Module.finrank F W := by
  rw [← supportSubmodule_rowSupport_eq_span (F := F) (E := E) W,
    finrank_supportSubmodule_rowSupport, latticeRk_submodule_fin_fun]

/-- Subspace characterization of generalized rank weights: for `r ≤ dim_E C` and `s ≤ n`,
`genRankWeight F C r ≤ s` if and only if there exists an `s`-dimensional `F`-subspace
`W ≤ Fin n → F` such that `r ≤ dim_E (C ⊓ span_E (embedWord '' W))`. -/
theorem genRankWeight_le_iff_exists_subspace {n r s : ℕ} (C : Submodule E (Fin n → E))
    (hr : r ≤ Module.finrank E C) (hs : s ≤ n) :
    RankMetric.genRankWeight F C r ≤ s ↔
      ∃ W : Submodule F (Fin n → F), Module.finrank F W = s ∧
        r ≤ Module.finrank E
          ↥(C ⊓ Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F)))) := by
  let hY := hasLatticeLength_submodule_fin_fun F n
  let hσ := isSublinearSupport_rowSupport F E n
  constructor
  · intro hle
    obtain ⟨D, hDC, hDdim, hDwt⟩ :=
      RankMetric.exists_subcode_rankWeight_eq_genRankWeight (F := F) hr
    set W₀ : Submodule F (Fin n → F) := RankMetric.rankSupport F (D : Set (Fin n → E))
    have hW₀_dim : Module.finrank F W₀ ≤ s := by
      change RankMetric.rankWeight F (D : Set (Fin n → E)) ≤ s
      omega
    have hs_top : s ≤ Module.finrank F (⊤ : Submodule F (Fin n → F)) := by
      rw [finrank_top, Module.finrank_fin_fun]
      exact hs
    obtain ⟨W, hW₀W, _, hWdim⟩ :=
      exists_le_and_le_and_finrank_eq (le_top : W₀ ≤ ⊤) hW₀_dim hs_top
    have hD_span : D ≤ Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F))) := by
      have h1 := le_supportSubmodule_setSupport hY hσ D
      rw [setSupport_rowSupport_eq_rankSupport,
        supportSubmodule_rowSupport_eq_span] at h1
      exact h1.trans (Submodule.span_mono (Set.image_mono hW₀W))
    exact ⟨W, hWdim, hDdim ▸ Submodule.finrank_mono (le_inf hDC hD_span)⟩
  · rintro ⟨W, hWdim, hle⟩
    obtain ⟨D, hD_inf, hDdim⟩ := Submodule.exists_le_and_finrank_eq _ hle
    have hDC : D ≤ C := hD_inf.trans inf_le_left
    have hD_span : D ≤ Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F))) :=
      hD_inf.trans inf_le_right
    have hW_dual_le : W.euclideanDual ≤
        (D.euclideanDual.restrictScalars F).comap (RankMetric.embedWord F E n) := by
      intro v hv
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem]
      apply Submodule.euclideanDual_antitone hD_span
      rw [Submodule.mem_euclideanDual_span]
      rintro _ ⟨w, hwW, rfl⟩
      rw [RankMetric.dotProduct_embedWord, Submodule.mem_euclideanDual.mp hv w hwW, map_zero]
    have hDwt : RankMetric.rankWeight F (D : Set (Fin n → E)) ≤ s := by
      rw [RankMetric.rankWeight_eq_sub_finrank_comap_euclideanDualSet, euclideanDualSet_coe]
      have hdim_le := Submodule.finrank_mono hW_dual_le
      have hsum := Submodule.finrank_add_finrank_euclideanDual W
      rw [Fintype.card_fin, hWdim] at hsum
      omega
    exact (RankMetric.genRankWeight_le hDC hDdim).trans hDwt

/-- Duality of embedded `F`-subspaces:
`(span_E (embedWord '' W))^⊥ = span_E (embedWord '' W^⊥)`. -/
theorem euclideanDual_span_embedWord {n : ℕ} (W : Submodule F (Fin n → F)) :
    (Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F)))).euclideanDual =
      Submodule.span E
        (RankMetric.embedWord F E n '' (W.euclideanDual : Set (Fin n → F))) := by
  let M : Submodule E (Fin n → E) :=
    Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F)))
  let N : Submodule E (Fin n → E) :=
    Submodule.span E (RankMetric.embedWord F E n '' (W.euclideanDual : Set (Fin n → F)))
  have hNM : N ≤ M.euclideanDual := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hvW, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
    rintro _ ⟨w, hwW, rfl⟩
    rw [RankMetric.dotProduct_embedWord, Submodule.mem_euclideanDual.mp hvW w hwW, map_zero]
  have hdimN : Module.finrank E N = Module.finrank F W.euclideanDual := span_embedWord_finrank _
  have hdimM : Module.finrank E M = Module.finrank F W := span_embedWord_finrank W
  have hdualM := Submodule.finrank_add_finrank_euclideanDual M
  have hdualW := Submodule.finrank_add_finrank_euclideanDual W
  rw [Fintype.card_fin] at hdualM hdualW
  exact (Submodule.eq_of_le_of_finrank_eq hNM (by omega)).symm

/-- **Wei-type rank-weight duality**: for an `[n, k]` code `C ≤ E^n` and `c, s : ℕ` with
`s - k ≤ c` and `c ≤ min (n - k) s`,
`s + 1 ≤ genRankWeight F C.euclideanDual c ↔ n - s + 1 ≤ genRankWeight F C (c + k - s)`. -/
theorem genRankWeight_dual_ge_iff {k n c s : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) (hsc : s - k ≤ c) (hcnk : c ≤ n - k) (hcs : c ≤ s) :
    s + 1 ≤ RankMetric.genRankWeight F C.euclideanDual c ↔
      n - s + 1 ≤ RankMetric.genRankWeight F C (c + k - s) := by
  have hkn : k ≤ n := (Submodule.finrank_le C).trans_eq (Module.finrank_fin_fun E) |>.trans' hC.ge
  have hsn : s ≤ n := by omega
  have hCdual_dim : Module.finrank E C.euclideanDual = n - k := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [Fintype.card_fin, hC] at hsum
    omega
  have hc_dual : c ≤ Module.finrank E C.euclideanDual := hCdual_dim ▸ hcnk
  have hcks_le : c + k - s ≤ Module.finrank E C := by rw [hC]; omega
  rw [← not_iff_not, not_le, not_le, Nat.lt_succ_iff, Nat.lt_succ_iff,
    genRankWeight_le_iff_exists_subspace C.euclideanDual hc_dual hsn,
    genRankWeight_le_iff_exists_subspace C hcks_le (Nat.sub_le n s)]
  constructor
  · rintro ⟨W, hWdim, hle⟩
    let V : Submodule F (Fin n → F) := W.euclideanDual
    have hVdim : Module.finrank F V = n - s := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual W
      rw [Fintype.card_fin, hWdim] at hsum
      dsimp only [V]
      omega
    set M : Submodule E (Fin n → E) :=
      Submodule.span E (RankMetric.embedWord F E n '' (V : Set (Fin n → F)))
    have hMdim : Module.finrank E M = n - s := (span_embedWord_finrank V).trans hVdim
    have hMdual : M.euclideanDual =
        Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F))) := by
      rw [show M = Submodule.span E (RankMetric.embedWord F E n '' (V : Set (Fin n → F))) from rfl,
        euclideanDual_span_embedWord, show V.euclideanDual = W from
          Submodule.euclideanDual_euclideanDual W]
    have hinf_dual : C.euclideanDual ⊓ M.euclideanDual = (C ⊔ M).euclideanDual :=
      (Submodule.euclideanDual_sup C M).symm
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C M
    have hdual_sup := Submodule.finrank_add_finrank_euclideanDual (C ⊔ M)
    have hsup_le : Module.finrank E ↥(C ⊔ M) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun E)
    rw [Fintype.card_fin] at hdual_sup
    rw [hC, hMdim] at hgrass
    rw [← hMdual, hinf_dual] at hle
    refine ⟨V, hVdim, ?_⟩
    change c + k - s ≤ Module.finrank E ↥(C ⊓ M)
    omega
  · rintro ⟨V, hVdim, hle⟩
    let W : Submodule F (Fin n → F) := V.euclideanDual
    have hWdim : Module.finrank F W = s := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual V
      rw [Fintype.card_fin, hVdim] at hsum
      dsimp only [W]
      omega
    set M : Submodule E (Fin n → E) :=
      Submodule.span E (RankMetric.embedWord F E n '' (V : Set (Fin n → F)))
    have hMdim : Module.finrank E M = n - s := (span_embedWord_finrank V).trans hVdim
    have hMdual : M.euclideanDual =
        Submodule.span E (RankMetric.embedWord F E n '' (W : Set (Fin n → F))) :=
      euclideanDual_span_embedWord V
    have hinf_dual : C.euclideanDual ⊓ M.euclideanDual = (C ⊔ M).euclideanDual :=
      (Submodule.euclideanDual_sup C M).symm
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C M
    have hdual_sup := Submodule.finrank_add_finrank_euclideanDual (C ⊔ M)
    have hsup_le : Module.finrank E ↥(C ⊔ M) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun E)
    rw [Fintype.card_fin] at hdual_sup
    rw [hC, hMdim] at hgrass
    change c + k - s ≤ Module.finrank E ↥(C ⊓ M) at hle
    refine ⟨W, hWdim, ?_⟩
    rw [← hMdual, hinf_dual]
    omega

/-- **Theorem 4.5**: suppose `2 ≤ [E : F]`, `C ≤ E^n` is an `[n, k]` code, `1 ≤ r ≤ k - 1`, and
`([E : F] - 1) * r + k ≤ n`. Then `C` is `r`-minimal with respect to rank metric if and only if
`n - [E : F] * r + 1 ≤ genRankWeight F C.euclideanDual (n - ([E : F] - 1) * r - k + 1)`. -/
theorem isRankMinimalCode_iff_dual_genRankWeight_ge {k n r : ℕ}
    (hm : 2 ≤ Module.finrank F E) {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) (hn : (Module.finrank F E - 1) * r + k ≤ n) :
    RankMetric.IsRankMinimalCode F C r ↔
      n - Module.finrank F E * r + 1 ≤
        RankMetric.genRankWeight F C.euclideanDual
          (n - (Module.finrank F E - 1) * r - k + 1) := by
  set m := Module.finrank F E
  have hk2 : 2 ≤ k := by omega
  have hrlt : r < k := by omega
  have hm_eq : (m - 1) * r + r = m * r := by
    have h1 : m - 1 + 1 = m := by omega
    calc (m - 1) * r + r = (m - 1 + 1) * r := by ring
      _ = m * r := by rw [h1]
  have hmr_pos : 1 ≤ (m - 1) * r := Nat.mul_pos (by omega) hr1
  have hmr_lt_n : m * r < n := by omega
  set c : ℕ := n - (m - 1) * r - k + 1
  set s : ℕ := n - m * r
  have hsc : s - k ≤ c := by omega
  have hcnk : c ≤ n - k := by omega
  have hcs : c ≤ s := by omega
  have hns : n - s + 1 = m * r + 1 := by omega
  have hcks : c + k - s = r + 1 := by omega
  have hdual := genRankWeight_dual_ge_iff (F := F) hC hsc hcnk hcs
  rw [hns, hcks] at hdual
  exact (isRankMinimalCode_iff_genRankWeight_ge hC hrlt).trans hdual.symm

end WeiTypeDualityAndTheorem4_5


/-! ### Theorem 4.6: Constant rank-weight subcodes -/

section Theorem4_6

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **Theorem 4.6**: for an `[n, k]` rank-metric code `C ≤ E^n` with generator matrix
`G : Matrix (Fin k) (Fin n) E`, column `F`-span `U = ⟨col(G)⟩_F`, and `1 ≤ r < k`, the
following three statements are equivalent:
1. All `r`-dimensional subcodes of `C` have the same rank support weight.
2. `U = ⊤` (`Fin k → E`).
3. `wt(C) = dim_F C`. -/
theorem constRankWeight_tfae {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (hr1 : 1 ≤ r) (hrk : r < k) :
    List.TFAE
      [ ∀ D L : Submodule E (Fin n → E), D ≤ C → L ≤ C →
          Module.finrank E D = r → Module.finrank E L = r →
          RankMetric.rankWeight F (D : Set (Fin n → E)) =
            RankMetric.rankWeight F (L : Set (Fin n → E)),
        Submodule.span F (Set.range G.col) = ⊤,
        RankMetric.rankWeight F (C : Set (Fin n → E)) = Module.finrank F C ] := by
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hk1 : 1 ≤ k := by omega
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hinj : Function.Injective G.vecMulLinear :=
    vecMulLinear_injective_of_isGeneratorMatrix hC hG
  set U : Submodule F (Fin k → E) := Submodule.span F (Set.range G.col)
  have hU_span : Submodule.span E (U : Set (Fin k → E)) = ⊤ :=
    span_F_span_cols_eq_top_of_isGeneratorMatrix hC hG
  tfae_have 2 ↔ 3 :=
    (RankMetric.rankWeight_eq_finrank_iff_span_cols_eq_top hC hG).symm
  tfae_have 3 → 1 := fun h3 D L hDC hLC hDr hLr ↦ by
    have hD := RankMetric.rankWeight_eq_finrank_subcode_of_rankWeight_eq_finrank hC hG h3 hDC
    have hL := RankMetric.rankWeight_eq_finrank_subcode_of_rankWeight_eq_finrank hC hG h3 hLC
    have hDF : Module.finrank F D = m * r :=
      (Module.finrank_mul_finrank F E D).symm.trans (by rw [hDr])
    have hLF : Module.finrank F L = m * r :=
      (Module.finrank_mul_finrank F E L).symm.trans (by rw [hLr])
    rw [hD, hL, hDF, hLF]
  tfae_have 1 → 2 := fun h1 ↦ by
    have heq_inter : ∀ V W : Submodule E (Fin k → E),
        Module.finrank E V = k - r → Module.finrank E W = k - r →
        Module.finrank F ↥(V.restrictScalars F ⊓ U) =
          Module.finrank F ↥(W.restrictScalars F ⊓ U) := fun V W hV hW ↦ by
      let B : Submodule E (Fin k → E) := V.euclideanDual
      let P : Submodule E (Fin k → E) := W.euclideanDual
      have hBV : B.euclideanDual = V := Submodule.euclideanDual_euclideanDual V
      have hPW : P.euclideanDual = W := Submodule.euclideanDual_euclideanDual W
      have hBdim : Module.finrank E B = r := by
        have hsum := Submodule.finrank_add_finrank_euclideanDual V
        rw [Fintype.card_fin, hV] at hsum
        dsimp only [B]
        omega
      have hPdim : Module.finrank E P = r := by
        have hsum := Submodule.finrank_add_finrank_euclideanDual W
        rw [Fintype.card_fin, hW] at hsum
        dsimp only [P]
        omega
      let D : Submodule E (Fin n → E) := B.map G.vecMulLinear
      let Q : Submodule E (Fin n → E) := P.map G.vecMulLinear
      have hDC : D ≤ C := by rw [← hgen, Matrix.generatedBy_def]; exact LinearMap.map_le_range
      have hQC : Q ≤ C := by rw [← hgen, Matrix.generatedBy_def]; exact LinearMap.map_le_range
      have hDdim : Module.finrank E D = r :=
        (Submodule.equivMapOfInjective G.vecMulLinear hinj B).finrank_eq.symm.trans hBdim
      have hQdim : Module.finrank E Q = r :=
        (Submodule.equivMapOfInjective G.vecMulLinear hinj P).finrank_eq.symm.trans hPdim
      have hwt := h1 D Q hDC hQC hDdim hQdim
      rw [show D = B.map G.vecMulLinear from rfl, show Q = P.map G.vecMulLinear from rfl,
        RankMetric.rankWeight_map_vecMulLinear, RankMetric.rankWeight_map_vecMulLinear,
        hBV, hPW] at hwt
      have hU_eq : U = Submodule.span F (Set.range G.col) := rfl
      rw [← hU_eq] at hwt
      have hleV : Module.finrank F ↥(V.restrictScalars F ⊓ U) ≤ Module.finrank F U :=
        Submodule.finrank_mono inf_le_right
      have hleW : Module.finrank F ↥(W.restrictScalars F ⊓ U) ≤ Module.finrank F U :=
        Submodule.finrank_mono inf_le_right
      omega
    have hU_ne_bot : U ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Submodule.bot_coe, Submodule.span_zero_singleton] at hU_span
      have hdim := congrArg (fun S : Submodule E (Fin k → E) ↦ Module.finrank E S) hU_span
      rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at hdim
      omega
    obtain ⟨u, huU, hu0⟩ := (Submodule.ne_bot_iff _).mp hU_ne_bot
    have hu_le : Module.finrank E (Submodule.span E {u}) ≤ k - r := by
      rw [finrank_span_singleton hu0]
      omega
    have hkr_top : k - r ≤ Module.finrank E (⊤ : Submodule E (Fin k → E)) := by
      rw [finrank_top, Module.finrank_fin_fun]
      exact Nat.sub_le k r
    obtain ⟨L₀, huL₀, _, hL₀dim⟩ :=
      exists_le_and_le_and_finrank_eq (le_top : Submodule.span E {u} ≤ ⊤) hu_le hkr_top
    have hL₀_pos : 1 ≤ Module.finrank F ↥(L₀.restrictScalars F ⊓ U) := by
      have hu_mem : u ∈ L₀.restrictScalars F ⊓ U := ⟨huL₀ (Submodule.subset_span rfl), huU⟩
      have hne : L₀.restrictScalars F ⊓ U ≠ ⊥ :=
        (Submodule.ne_bot_iff _).mpr ⟨u, hu_mem, hu0⟩
      exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ hne (Submodule.finrank_eq_zero.mp h))
    have hnot_disj : ∀ L : Submodule E (Fin k → E), Module.finrank E L = k - r →
        ¬ Disjoint U (L.restrictScalars F) := by
      intro L hL hdisj
      have hinf0 : Module.finrank F ↥(L.restrictScalars F ⊓ U) = 0 := by
        rw [inf_comm, hdisj.eq_bot, finrank_bot]
      have hL_eq := heq_inter L L₀ hL hL₀dim
      omega
    have hU_ge : m * r + 1 ≤ Module.finrank F U := by
      by_contra hlt
      obtain ⟨L, hLdim, hdisj⟩ := exists_disjoint_subspace_of_finrank_le_mul
        (Module.finrank_fin_fun E) hrk.le (show Module.finrank F U ≤ m * r by omega)
      exact hnot_disj L hLdim hdisj
    obtain ⟨V, hVdim, hUV_top⟩ := exists_sup_eq_top_subspace_of_mul_le_finrank
      (Module.finrank_fin_fun E) hrk.le (show m * r ≤ Module.finrank F U by omega)
    by_contra hU_ne_top
    have hU_lt : U < ⊤ := lt_of_le_of_ne le_top hU_ne_top
    have hU_le : Module.finrank F U ≤ k * m - 1 := by
      have hlt := Submodule.finrank_strictMono hU_lt
      dsimp only at hlt
      rw [finrank_top, finrank_coe_restrictScalars_fin_fun] at hlt
      change Module.finrank F U < m * k at hlt
      rw [mul_comm] at hlt
      omega
    have hkm1_top : k * m - 1 ≤ Module.finrank F (⊤ : Submodule F (Fin k → E)) := by
      rw [finrank_top, finrank_coe_restrictScalars_fin_fun, mul_comm]
      exact Nat.sub_le _ 1
    obtain ⟨M, hUM, _, hMdim⟩ := exists_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) hU_le hkm1_top
    have hM_ge : k * (m - 1) + (k - r) ≤ Module.finrank F M := by
      rw [hMdim]
      have h1 : k * (m - 1) + k = k * m := by
        have hm1 : m - 1 + 1 = m := by omega
        calc k * (m - 1) + k = k * (m - 1 + 1) := by ring
          _ = k * m := by rw [hm1]
      omega
    obtain ⟨W, hWM, hWdim⟩ :=
      exists_subspace_subset_of_finrank_ge (Module.finrank_fin_fun E) (Nat.sub_le k r) hM_ge
    have hW_le_M : W.restrictScalars F ≤ M := hWM
    have hUW_le_M : U ⊔ W.restrictScalars F ≤ M := sup_le hUM hW_le_M
    have hgrass_W := Submodule.finrank_sup_add_finrank_inf_eq U (W.restrictScalars F)
    have hgrass_V := Submodule.finrank_sup_add_finrank_inf_eq U (V.restrictScalars F)
    have hWF_dim : Module.finrank F ↥(W.restrictScalars F) = m * (k - r) :=
      (Module.finrank_mul_finrank F E W).symm.trans (by rw [hWdim])
    have hVF_dim : Module.finrank F ↥(V.restrictScalars F) = m * (k - r) :=
      (Module.finrank_mul_finrank F E V).symm.trans (by rw [hVdim])
    have hinf_eq : Module.finrank F ↥(U ⊓ W.restrictScalars F) =
        Module.finrank F ↥(U ⊓ V.restrictScalars F) := by
      have h1 := heq_inter W V hWdim hVdim
      rwa [inf_comm (W.restrictScalars F) U, inf_comm (V.restrictScalars F) U] at h1
    rw [hWF_dim] at hgrass_W
    rw [hUV_top, finrank_top, finrank_coe_restrictScalars_fin_fun, hVF_dim] at hgrass_V
    have hm_def : m = Module.finrank F E := rfl
    rw [← hm_def] at hgrass_V
    have hUW_dim : Module.finrank F ↥(U ⊔ W.restrictScalars F) = m * k := by omega
    have hle_M := Submodule.finrank_mono hUW_le_M
    rw [hUW_dim, hMdim, mul_comm m k] at hle_M
    have hkm_pos : 1 ≤ k * m := Nat.mul_pos hk1 hm_pos
    omega
  tfae_finish

/-- Equivalence between constant `r`-subcode rank weight and `⟨col(G)⟩_F = ⊤` (Theorem 4.6,
`(1) ↔ (2)`). -/
theorem constRankWeight_iff_span_cols_eq_top {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (hr1 : 1 ≤ r) (hrk : r < k) :
    (∀ D L : Submodule E (Fin n → E), D ≤ C → L ≤ C →
        Module.finrank E D = r → Module.finrank E L = r →
        RankMetric.rankWeight F (D : Set (Fin n → E)) =
          RankMetric.rankWeight F (L : Set (Fin n → E))) ↔
      Submodule.span F (Set.range G.col) = ⊤ :=
  (constRankWeight_tfae hC hG hr1 hrk).out 1 2

/-- Equivalence between constant `r`-subcode rank weight and `wt(C) = dim_F C` (Theorem 4.6,
`(1) ↔ (3)`). -/
theorem constRankWeight_iff_rankWeight_eq_finrank {k n r : ℕ} {C : Submodule E (Fin n → E)}
    (hC : Module.finrank E C = k) {G : Matrix (Fin k) (Fin n) E}
    (hG : TauCeti.LinearCode.IsGeneratorMatrix C G) (hr1 : 1 ≤ r) (hrk : r < k) :
    (∀ D L : Submodule E (Fin n → E), D ≤ C → L ≤ C →
        Module.finrank E D = r → Module.finrank E L = r →
        RankMetric.rankWeight F (D : Set (Fin n → E)) =
          RankMetric.rankWeight F (L : Set (Fin n → E))) ↔
      RankMetric.rankWeight F (C : Set (Fin n → E)) = Module.finrank F C :=
  (constRankWeight_tfae hC hG hr1 hrk).out 1 3

end Theorem4_6


/-! ### Section 5 intro: `minCuttingBlockingDim`, Proposition 5.1, and Corollary 5.1 -/

section MinCuttingBlockingDimDef

/-- Minimal `F`-dimension `ϖ_{E/F}(k, r)` of a linear cutting `r`-blocking set in `Fin k → E`
(equation (5.1)). -/
noncomputable def minCuttingBlockingDim (F E : Type*) [Field F] [Field E] [Algebra F E]
    (k r : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ U : Submodule F (Fin k → E),
    IsCuttingBlockingSet E (U : Set (Fin k → E)) r ∧ Module.finrank F U = d}

/-- Definitional expansion of `minCuttingBlockingDim`. -/
theorem minCuttingBlockingDim_def (F E : Type*) [Field F] [Field E] [Algebra F E] (k r : ℕ) :
    minCuttingBlockingDim F E k r =
      sInf {d : ℕ | ∃ U : Submodule F (Fin k → E),
        IsCuttingBlockingSet E (U : Set (Fin k → E)) r ∧ Module.finrank F U = d} := by
  rfl

end MinCuttingBlockingDimDef

section MinCuttingBlockingDimAPI

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma isCuttingBlockingSet_top (k r : ℕ) :
    IsCuttingBlockingSet E ((⊤ : Submodule F (Fin k → E)) : Set (Fin k → E)) r := by
  intro V _
  simp

/-- Any linear cutting `r`-blocking set `U ≤_F Fin k → E` satisfies
`minCuttingBlockingDim F E k r ≤ Module.finrank F U`. -/
theorem minCuttingBlockingDim_le {k r : ℕ} {U : Submodule F (Fin k → E)}
    (hU : IsCuttingBlockingSet E (U : Set (Fin k → E)) r) :
    minCuttingBlockingDim F E k r ≤ Module.finrank F U :=
  Nat.sInf_le ⟨U, hU, rfl⟩

/-- There exists a linear cutting `r`-blocking set `U ≤_F Fin k → E` attaining
`Module.finrank F U = minCuttingBlockingDim F E k r`. -/
theorem exists_isCuttingBlockingSet_finrank_eq_minCuttingBlockingDim (k r : ℕ) :
    ∃ U : Submodule F (Fin k → E),
      IsCuttingBlockingSet E (U : Set (Fin k → E)) r ∧
        Module.finrank F U = minCuttingBlockingDim F E k r := by
  have hne : {d : ℕ | ∃ U : Submodule F (Fin k → E),
      IsCuttingBlockingSet E (U : Set (Fin k → E)) r ∧ Module.finrank F U = d}.Nonempty :=
    ⟨Module.finrank F (⊤ : Submodule F (Fin k → E)), ⊤, isCuttingBlockingSet_top k r, rfl⟩
  exact Nat.sInf_mem hne

/-- Lower-bound characterization for `minCuttingBlockingDim F E k r`. -/
theorem le_minCuttingBlockingDim_iff (k r d : ℕ) :
    d ≤ minCuttingBlockingDim F E k r ↔
      ∀ U : Submodule F (Fin k → E),
        IsCuttingBlockingSet E (U : Set (Fin k → E)) r → d ≤ Module.finrank F U := by
  constructor
  · intro hd U hU
    exact hd.trans (minCuttingBlockingDim_le hU)
  · intro h
    obtain ⟨U, hU, hUdim⟩ := exists_isCuttingBlockingSet_finrank_eq_minCuttingBlockingDim (F := F)
      (E := E) k r
    exact hUdim ▸ h U hU

/-- `minCuttingBlockingDim F E k r ≤ k * Module.finrank F E`. -/
theorem minCuttingBlockingDim_le_mul (k r : ℕ) :
    minCuttingBlockingDim F E k r ≤ k * Module.finrank F E := by
  have hle := minCuttingBlockingDim_le (isCuttingBlockingSet_top (F := F) (E := E) k r)
  rwa [finrank_top, finrank_coe_restrictScalars_fin_fun, mul_comm] at hle

end MinCuttingBlockingDimAPI

section Proposition5_1_And_Corollary5_1

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **Proposition 5.1(1)**: any `[n, k]` `r`-minimal rank-metric code `C` with `r + 1 ≤ k`
satisfies `minCuttingBlockingDim F E k r ≤ wt(C)`. -/
theorem minCuttingBlockingDim_le_rankWeight_of_isRankMinimalCode {k n r : ℕ} (hrk : r + 1 ≤ k)
    {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k)
    (hmin : RankMetric.IsRankMinimalCode F C r) :
    minCuttingBlockingDim F E k r ≤ RankMetric.rankWeight F (C : Set (Fin n → E)) := by
  subst hC
  obtain ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hblk := (isRankMinimalCode_iff_isCuttingBlockingSet (by omega) rfl hG).mp hmin
  have hwt : RankMetric.rankWeight F (C : Set (Fin n → E)) =
      Module.finrank F (Submodule.span F (Set.range G.col)) := by
    have h := RankMetric.rankWeight_generatedBy (F := F) G
    rwa [hgen] at h
  exact hwt ▸ minCuttingBlockingDim_le hblk

/-- **Proposition 5.1(2)**: if `r + 1 ≤ k` and `minCuttingBlockingDim F E k r ≤ n`, then there
exists an `[n, k]` `r`-minimal rank-metric code `C ≤ E^n`. -/
theorem exists_isRankMinimalCode_of_minCuttingBlockingDim_le {k n r : ℕ} (hrk : r + 1 ≤ k)
    (hle : minCuttingBlockingDim F E k r ≤ n) :
    ∃ C : Submodule E (Fin n → E),
      Module.finrank E C = k ∧ RankMetric.IsRankMinimalCode F C r := by
  obtain ⟨U, hUblk, hUdim⟩ := exists_isCuttingBlockingSet_finrank_eq_minCuttingBlockingDim
    (F := F) (E := E) k r
  set d := minCuttingBlockingDim F E k r
  have hd_dim : Module.finrank F U = d := hUdim
  let bU : Module.Basis (Fin d) F U := Module.finBasisOfFinrankEq F U hd_dim
  let G : Matrix (Fin k) (Fin n) E :=
    Matrix.of fun i j ↦ if h : j.1 < d then (bU ⟨j.1, h⟩ : Fin k → E) i else 0
  have hcol : Submodule.span F (Set.range G.col) = U := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j.1 < d
      · have hcol_eq : G.col j = (bU ⟨j.1, hj⟩ : Fin k → E) := by
          ext i; simp [G, Matrix.col, hj]
        rw [hcol_eq]
        exact (bU ⟨j.1, hj⟩).2
      · have hcol_eq : G.col j = 0 := by ext i; simp [G, Matrix.col, hj]
        rw [hcol_eq]
        exact U.zero_mem
    · intro x hx
      have hrepr : x = ∑ t : Fin d, bU.repr ⟨x, hx⟩ t • (bU t : Fin k → E) := by
        have h := (congrArg Subtype.val (bU.sum_repr ⟨x, hx⟩)).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using h
      rw [hrepr]
      refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨⟨t.1, t.2.trans_le hle⟩, ?_⟩
      ext i
      simp [G, Matrix.col, t.2]
  have hU_span : Submodule.span E (U : Set (Fin k → E)) = ⊤ :=
    hUblk.span_eq_top (by rw [Module.finrank_fin_fun]; omega)
  have hcol_span : Submodule.span E (Set.range G.col) = ⊤ := by
    refine top_unique ?_
    rw [← hU_span, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, ← hcol] at hx
    exact Submodule.span_subset_span F E _ hx
  have hrank : G.rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols, hcol_span, finrank_top, Module.finrank_fin_fun]
  let C : Submodule E (Fin n → E) := G.generatedBy
  have hCdim : Module.finrank E C = k := by rw [Matrix.finrank_generatedBy, hrank]
  have hG : TauCeti.LinearCode.IsGeneratorMatrix C G := Matrix.isGeneratorMatrix_generatedBy G
  have hCmin : RankMetric.IsRankMinimalCode F C r :=
    (isRankMinimalCode_iff_isCuttingBlockingSet (by omega) hCdim hG).mpr
      (hcol ▸ hUblk)
  exact ⟨C, hCdim, hCmin⟩

/-- **Proposition 5.1(3) (equation (5.2))**: for `r + 1 ≤ k`, `minCuttingBlockingDim F E k r`
equals the minimum length `n ≥ 1` of an `[n, k]` `r`-minimal rank-metric code over `E / F`. -/
theorem minCuttingBlockingDim_eq_sInf_length {k r : ℕ} (hrk : r + 1 ≤ k) :
    minCuttingBlockingDim F E k r =
      sInf {n : ℕ | 1 ≤ n ∧ ∃ C : Submodule E (Fin n → E),
        Module.finrank E C = k ∧ RankMetric.IsRankMinimalCode F C r} := by
  set n₀ := minCuttingBlockingDim F E k r
  obtain ⟨C₀, hC₀dim, hC₀min⟩ := exists_isRankMinimalCode_of_minCuttingBlockingDim_le hrk
    (le_refl n₀)
  have hkn₀ : k ≤ n₀ := by
    have := (Submodule.finrank_le C₀).trans_eq (Module.finrank_fin_fun E)
    omega
  have hn₀_mem : n₀ ∈ {n : ℕ | 1 ≤ n ∧ ∃ C : Submodule E (Fin n → E),
      Module.finrank E C = k ∧ RankMetric.IsRankMinimalCode F C r} :=
    ⟨by omega, C₀, hC₀dim, hC₀min⟩
  refine le_antisymm (le_csInf ⟨n₀, hn₀_mem⟩ ?_) (Nat.sInf_le hn₀_mem)
  rintro n ⟨_, C, hCdim, hCmin⟩
  exact (minCuttingBlockingDim_le_rankWeight_of_isRankMinimalCode hrk hCdim hCmin).trans
    (RankMetric.rankWeight_le_length _)

/-- **Corollary 5.1(1a)**: for `r + 1 ≤ k`,
`([E : F] - 1) * r + k ≤ minCuttingBlockingDim F E k r`. -/
theorem mul_sub_add_le_minCuttingBlockingDim {k r : ℕ} (hrk : r + 1 ≤ k) :
    (Module.finrank F E - 1) * r + k ≤ minCuttingBlockingDim F E k r := by
  obtain ⟨U, hUblk, hUdim⟩ := exists_isCuttingBlockingSet_finrank_eq_minCuttingBlockingDim
    (F := F) (E := E) k r
  have hle := mul_add_le_finrank_of_isCuttingBlockingSet (Module.finrank_fin_fun E) hrk hUblk
  have h1 : (Module.finrank F E - 1) * r + k ≤
      (Module.finrank F E - 1) * (r + min (k - r - 1) (linearityIndex E U)) + k :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right r _)) k
  exact h1.trans (hle.trans_eq hUdim)

/-- **Corollary 5.1(1b)**: for `r + 1 ≤ k`,
`minCuttingBlockingDim F E k r ≤ (k - 1) * [E : F] + 1`. -/
theorem minCuttingBlockingDim_le_sub_mul_add_one {k r : ℕ} (hrk : r + 1 ≤ k) :
    minCuttingBlockingDim F E k r ≤ (k - 1) * Module.finrank F E + 1 := by
  set m := Module.finrank F E
  have hm_pos : 1 ≤ m := Module.finrank_pos
  have hk1 : 1 ≤ k := by omega
  have hle_top : (k - 1) * m + 1 ≤ Module.finrank F (⊤ : Submodule F (Fin k → E)) := by
    rw [finrank_top, finrank_coe_restrictScalars_fin_fun]
    have hmul : (k - 1) * m + m = m * k := by
      have hk_eq : k - 1 + 1 = k := by omega
      calc (k - 1) * m + m = (k - 1 + 1) * m := by ring
        _ = k * m := by rw [hk_eq]
        _ = m * k := by ring
    have hm_def : m = Module.finrank F E := rfl
    rw [← hm_def]
    omega
  obtain ⟨U, _, hUdim⟩ := Submodule.exists_le_and_finrank_eq
    (⊤ : Submodule F (Fin k → E)) hle_top
  have hblk_sub : IsCuttingBlockingSet E (U : Set (Fin k → E)) (k - 1) :=
    (isCuttingBlockingSet_sub_one_iff_finrank (Module.finrank_fin_fun E) hk1).mpr hUdim.ge
  have hblk : IsCuttingBlockingSet E (U : Set (Fin k → E)) r :=
    (isCuttingBlockingSet_sub_one_iff_forall_lt (Module.finrank_fin_fun E) hk1).mp hblk_sub r hrk
  exact (minCuttingBlockingDim_le hblk).trans_eq hUdim

/-- **Corollary 5.1(2)**: for `[E : F] ≤ r + 1 ≤ k`,
`minCuttingBlockingDim F E k r = (k - 1) * [E : F] + 1`. -/
theorem minCuttingBlockingDim_eq_of_le_add_one {k r : ℕ}
    (hmr : Module.finrank F E ≤ r + 1) (hrk : r + 1 ≤ k) :
    minCuttingBlockingDim F E k r = (k - 1) * Module.finrank F E + 1 := by
  refine le_antisymm (minCuttingBlockingDim_le_sub_mul_add_one hrk) ?_
  obtain ⟨U, hUblk, hUdim⟩ := exists_isCuttingBlockingSet_finrank_eq_minCuttingBlockingDim
    (F := F) (E := E) k r
  have hge := mul_add_one_le_finrank_of_isCuttingBlockingSet (Module.finrank_fin_fun E)
    (hmr.trans hrk) (by omega) hrk hUblk
  exact hge.trans_eq hUdim

/-- **Corollary 5.1(3a)**: for `1 ≤ k`,
`minCuttingBlockingDim F E k (k - 1) = (k - 1) * [E : F] + 1`. -/
theorem minCuttingBlockingDim_sub_one {k : ℕ} (hk : 1 ≤ k) :
    minCuttingBlockingDim F E k (k - 1) = (k - 1) * Module.finrank F E + 1 := by
  refine le_antisymm (minCuttingBlockingDim_le_sub_mul_add_one (by omega)) ?_
  obtain ⟨U, hUblk, hUdim⟩ := exists_isCuttingBlockingSet_finrank_eq_minCuttingBlockingDim
    (F := F) (E := E) k (k - 1)
  have hge := (isCuttingBlockingSet_sub_one_iff_finrank (Module.finrank_fin_fun E) hk).mp hUblk
  exact hge.trans_eq hUdim

/-- **Corollary 5.1(3b)**: for `1 ≤ k`, `minCuttingBlockingDim F E k 0 = k`. -/
theorem minCuttingBlockingDim_zero {k : ℕ} (hk : 1 ≤ k) :
    minCuttingBlockingDim F E k 0 = k := by
  refine le_antisymm ?_ ?_
  · have hblk : IsCuttingBlockingSet E
        (Projectivization.stdFieldSubspace F E k : Set (Fin k → E)) 0 := by
      intro V hV
      rw [Module.finrank_fin_fun, Nat.sub_zero] at hV
      have hVtop : V = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hV, Module.finrank_fin_fun])
      subst hVtop
      rw [Submodule.top_coe, Set.inter_univ, Projectivization.span_stdFieldSubspace]
    have hle := minCuttingBlockingDim_le hblk
    rwa [Projectivization.finrank_stdFieldSubspace] at hle
  · simpa using mul_sub_add_le_minCuttingBlockingDim (F := F) (E := E) (r := 0) hk

end Proposition5_1_And_Corollary5_1

end Papers.arxiv_2408_15592

end
