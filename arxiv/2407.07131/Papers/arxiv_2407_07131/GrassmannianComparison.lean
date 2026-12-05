module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyan Wan, "A matrix solution to any
   polygon equation", arXiv:2407.07131, https://arxiv.org/abs/2407.07131, DOI:
   https://doi.org/10.4310/ATMP.251120034604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07131.PachnerMatrices
public import Papers.arxiv_2407_07131.Vectors

import TauCeti.LinearAlgebra.Projectivization.Plucker

/-!
# Grassmannian Plücker Duality and Specialization of the DK21 Odd-Gon Matrix

Formalization of Section 3.2 of `arxiv-2407.07131` (`polygon.tex`, lines 496–561), connecting
complementary odd-dimensional Grassmannians $\mathrm{Gr}((n - 1) / 2, n)$ and
$\mathrm{Gr}((n + 1) / 2, n)$, multivector exterior-power Plücker expansions, open-torus
nonvanishing, signed complementary Plücker duality, and the specialization of the
Danilenko–Korepanov (`DK21`) odd-gon matrix to the Vandermonde Pachner move matrix:
- Odd-dimension complementary Grassmannians, row-span orthogonality criteria, multivector wedge
  expansions in $\bigwedge^{(n + 1) / 2} F^n$ and $\bigwedge F^n$, projective Plücker scaling, and
  open-torus invariance (`InOpenTorusPlucker` / `Grassmannian.InOpenTorus`), verified on
  `vandermondeGrassmannian` and `vandermondeOrthogonalGrassmannian`;
- Disproof of the naive intersection-cardinality sign formula in `\label{dual}` on the rational
  open-torus witness $(n = 5, \zeta = (0, 1, 2, 3, 4))$, paired with the exact characteristic-free
  unshuffle-sign repair `Set.powersetCard.sign l = (-1) ^ ∑_r (l_r - r)` for all odd $n$;
- Ordered maximal Plücker minors `orderedPluckerMinor`, the `DK21` odd-gon move matrix
  `dk21Matrix`, left-$\mathrm{GL}$ subspace invariance, primal-dual Grassmannian minor reduction,
  entrywise refutation of direct un-reversed equality `dk21Matrix = oddPachnerMatrixSquare` at
  $n = 5$ over $\mathbb{Q}$, and the exact index-reversal comparison theorem
  `dk21Matrix hodd m M_perp (finCongr _ i).rev j.rev = pachnerMatrix m ζ i j` for all odd $n$.

## Main declarations

- `Papers.arxiv_2407_07131.vandermondeOrthogonalGrassmannian`,
  `Papers.arxiv_2407_07131.rowSpan_eq_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero_odd`,
  `Papers.arxiv_2407_07131.rowSpan_eq_dotOrthogonal_vandermondeSubspace_iff`
- `Papers.arxiv_2407_07131.row_eq_sum_smul_single`,
  `Papers.arxiv_2407_07131.ιMulti_row_eq_sum_plucker_smul`,
  `Papers.arxiv_2407_07131.exteriorAlgebra_ιMulti_row_eq_sum_plucker_smul`,
  `plucker_mul_row`, `mk_plucker_row_eq_iff_rowSpan_eq`
- `Papers.arxiv_2407_07131.inOpenTorusPlucker_iff_of_mul_transpose_eq_zero_odd`,
  `Papers.arxiv_2407_07131.inOpenTorus_dotOrthogonal_odd_iff`,
  `Papers.arxiv_2407_07131.inOpenTorus_vandermondeOrthogonalGrassmannian`,
  `Papers.arxiv_2407_07131.inOpenTorusPlucker_of_rowSpan_eq_dotOrthogonal_vandermondeSubspace`
- `Papers.arxiv_2407_07131.not_exists_plucker_dual_intersection_sign_odd`,
  `Papers.arxiv_2407_07131.exists_plucker_dual_unshuffle_sign_odd`,
  `Papers.arxiv_2407_07131.cast_powersetCard_sign_eq_neg_one_pow_sum_sub`,
  `Papers.arxiv_2407_07131.exists_plucker_dual_neg_one_pow_sum_sub_odd`
- `Papers.arxiv_2407_07131.orderedPluckerMinor`,
  `Papers.arxiv_2407_07131.orderedPluckerMinor_eq_sign_mul_plucker`,
  `Papers.arxiv_2407_07131.dk21DenomCols`, `Papers.arxiv_2407_07131.dk21NumerCols`,
  `Papers.arxiv_2407_07131.dk21Matrix`, `Papers.arxiv_2407_07131.dk21Matrix_mul`,
  `Papers.arxiv_2407_07131.dk21Matrix_eq_of_rowSpan_eq`,
  `Papers.arxiv_2407_07131.dk21Matrix_eq_primal_orderedPluckerMinor_div`,
  `Papers.arxiv_2407_07131.dk21Matrix_rev_eq_pachnerMatrix`,
  `Papers.arxiv_2407_07131.dk21Matrix_submatrix_rev_eq_oddPachnerMatrixSquare`,
  `Papers.arxiv_2407_07131.dk21Matrix_ne_oddPachnerMatrixSquare_five_rat`

## Source correspondence

- Grassmannian matrices $\mathcal{M}, \mathcal{M}^\perp$, multivector Plücker expansion,
  `\label{a:p-nonzero}`, and projective Plücker embedding (`polygon.tex`, lines 496–541).
- `\label{dual}` complementary Plücker duality (`polygon.tex`, lines 543–552).
- `DK21` matrix formula (Section 3.2) and specialization to `\label{eq:P-odd}`
  (`polygon.tex`, lines 555–560).
-/

@[expose] public section

namespace Papers.arxiv_2407_07131

open scoped Matrix
open PaperLib

/-! ### 1. Odd-dimension Grassmannians, multivectors, and open-torus invariance -/

/-- For odd `n` and injective `ζ : Fin n → F`, the dot-product orthogonal complement `L^⊥` of the
Vandermonde subspace `L` as a point of `Grassmannian F ((n + 1) / 2) (Fin n → F)`. -/
def vandermondeOrthogonalGrassmannian {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) : Grassmannian F ((n + 1) / 2) (Fin n → F) :=
  (vandermondeGrassmannian hζ).dotOrthogonal (by rw [Fintype.card_fin]; omega)
/-- Definitional unfolding of `vandermondeOrthogonalGrassmannian`. -/
theorem vandermondeOrthogonalGrassmannian_def {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) : vandermondeOrthogonalGrassmannian hodd hζ =
      (vandermondeGrassmannian hζ).dotOrthogonal (by rw [Fintype.card_fin]; omega) := rfl
@[simp, grind =] theorem submodule_vandermondeOrthogonalGrassmannian {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    (vandermondeOrthogonalGrassmannian hodd hζ).submodule =
      Matrix.dotOrthogonal (vandermondeSubspace ζ) := rfl

/-- For odd `n`, linearly independent row matrices `M : Matrix (Fin ((n - 1) / 2)) (Fin n) F` and
`M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F` span orthogonal-complement subspaces if and only if
`M * M_perpᵀ = 0`. -/
theorem rowSpan_eq_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero_odd {n : ℕ} {F : Type*}
    [Field F] (hodd : n % 2 = 1) {M : Matrix (Fin ((n - 1) / 2)) (Fin n) F}
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F}
    (hM : LinearIndependent F M.row) (hM_perp : LinearIndependent F M_perp.row) :
    Submodule.span F (Set.range M_perp.row) =
      Matrix.dotOrthogonal (Submodule.span F (Set.range M.row)) ↔ M * M_perpᵀ = 0 :=
  Matrix.rowSpan_eq_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero
    (by rw [Fintype.card_fin]; omega) hM hM_perp

/-- For odd `n` and injective `ζ : Fin n → F`, a linearly independent matrix
`M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F` spans
`Matrix.dotOrthogonal (vandermondeSubspace ζ)` if and only if `vandermondeMatrix ζ * M_perpᵀ = 0`.
-/
theorem rowSpan_eq_dotOrthogonal_vandermondeSubspace_iff {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {ζ : Fin n → F} (hζ : Function.Injective ζ)
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F} (hM_perp : LinearIndependent F M_perp.row) :
    Submodule.span F (Set.range M_perp.row) = Matrix.dotOrthogonal (vandermondeSubspace ζ) ↔
      vandermondeMatrix ζ * M_perpᵀ = 0 := by
  rw [vandermondeSubspace_def]
  exact Matrix.rowSpan_eq_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero
    (by rw [Fintype.card_fin]; omega) (linearIndependent_rows_vandermondeMatrix hζ) hM_perp

/-- Standard-basis coordinate expansion `v_i = ∑_c A_{i, c} e_c` of the `i`-th row of a matrix. -/
theorem row_eq_sum_smul_single {d n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin d) (Fin n) R)
    (i : Fin d) : A.row i = ∑ c : Fin n, A i c • Pi.single c (1 : R) := by
  ext c; simp [Pi.single_apply]

/-- **Multivector Plücker coordinate expansion in `⋀[R]^d (Fin n → R)`**: the exterior product
`v_0 ∧ ⋯ ∧ v_{d-1}` of the rows of `A : Matrix (Fin d) (Fin n) R` expands in the standard wedge
basis `e_{k_0} ∧ ⋯ ∧ e_{k_{d-1}}` (`k_0 < ⋯ < k_{d-1}`) with coefficients `TauCeti.plucker A.row k`.
-/
theorem ιMulti_row_eq_sum_plucker_smul {d n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin d) (Fin n) R) :
    exteriorPower.ιMulti R d A.row = ∑ k : Set.powersetCard (Fin n) d, TauCeti.plucker A.row k •
      exteriorPower.ιMulti R d
        (fun r ↦ Pi.single (Set.powersetCard.ofFinEmbEquiv.symm k r) (1 : R)) := by
  set b := (Pi.basisFun R (Fin n)).exteriorPower d
  conv_lhs => rw [← b.sum_repr (exteriorPower.ιMulti R d A.row)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← TauCeti.plucker_eq_repr_ιMulti]; congr 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]; congr 1; ext r c
  simp [Pi.basisFun_apply]

/-- **Multivector Plücker coordinate expansion in `ExteriorAlgebra R (Fin n → R)`**: the exterior
product of the rows of `A : Matrix (Fin d) (Fin n) R` inside the full exterior algebra expands over
strictly increasing `d`-tuples with Plücker coordinate coefficients `TauCeti.plucker A.row k`. -/
theorem exteriorAlgebra_ιMulti_row_eq_sum_plucker_smul {d n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin d) (Fin n) R) :
    ExteriorAlgebra.ιMulti R d A.row = ∑ k : Set.powersetCard (Fin n) d, TauCeti.plucker A.row k •
      ExteriorAlgebra.ιMulti R d
        (fun r ↦ Pi.single (Set.powersetCard.ofFinEmbEquiv.symm k r) (1 : R)) := by
  have h := congrArg (Subtype.val : ⋀[R]^d (Fin n → R) → ExteriorAlgebra R (Fin n → R))
    (ιMulti_row_eq_sum_plucker_smul A)
  simpa [exteriorPower.ιMulti_apply_coe] using h

/-- Left multiplication of `A : Matrix (Fin d) (Fin n) R` by `G : Matrix (Fin d) (Fin d) R` scales
all Plücker coordinates by `G.det`. -/
theorem plucker_mul_row {d n : ℕ} {R : Type*} [CommRing R] (G : Matrix (Fin d) (Fin d) R)
    (A : Matrix (Fin d) (Fin n) R) (k : Set.powersetCard (Fin n) d) :
    TauCeti.plucker (G * A).row k = G.det * TauCeti.plucker A.row k := by
  rw [← Matrix.pluckerMinor_ofFinEmbEquiv_symm, ← Matrix.pluckerMinor_ofFinEmbEquiv_symm,
    Matrix.pluckerMinor_mul]

/-- **Projective Plücker embedding injectivity on full-row-rank matrices**: two linearly independent
row matrices `A, B : Matrix (Fin d) (Fin n) F` define the same projective Plücker point if and only
if their rows span the same subspace of `Fin n → F`. -/
theorem mk_plucker_row_eq_iff_rowSpan_eq {d n : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin d) (Fin n) F} (hA : LinearIndependent F A.row)
    (hB : LinearIndependent F B.row) :
    Projectivization.mk F (TauCeti.plucker A.row) ((TauCeti.plucker_ne_zero_iff _).mpr hA) =
      Projectivization.mk F (TauCeti.plucker B.row) ((TauCeti.plucker_ne_zero_iff _).mpr hB) ↔
      Submodule.span F (Set.range A.row) = Submodule.span F (Set.range B.row) :=
  TauCeti.mk_plucker_eq_mk_plucker_iff hA hB

/-- Odd-dimension matrix invariance of nonvanishing Plücker coordinates (`InOpenTorusPlucker`)
between orthogonal full-row-rank matrices `M` and `M_perp`. -/
theorem inOpenTorusPlucker_iff_of_mul_transpose_eq_zero_odd {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {M : Matrix (Fin ((n - 1) / 2)) (Fin n) F}
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F}
    (hM : LinearIndependent F M.row) (hM_perp : LinearIndependent F M_perp.row)
    (hMM : M * M_perpᵀ = 0) : M_perp.InOpenTorusPlucker ↔ M.InOpenTorusPlucker :=
  Matrix.inOpenTorusPlucker_iff_of_mul_transpose_eq_zero (by rw [Fintype.card_fin]; omega)
    hM hM_perp hMM

/-- Odd-dimension Grassmannian open-torus invariance between `L` in
`Grassmannian F ((n - 1) / 2) (Fin n → F)` and its orthogonal complement `L^⊥` in
`Grassmannian F ((n + 1) / 2) (Fin n → F)`. -/
theorem inOpenTorus_dotOrthogonal_odd_iff {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (L : Grassmannian F ((n - 1) / 2) (Fin n → F)) :
    (L.dotOrthogonal (by rw [Fintype.card_fin]; omega) :
      Grassmannian F ((n + 1) / 2) (Fin n → F)).InOpenTorus ↔ L.InOpenTorus :=
  Grassmannian.inOpenTorus_dotOrthogonal_iff (by rw [Fintype.card_fin]; omega) L

/-- For odd `n` and injective `ζ : Fin n → F`, the orthogonal Vandermonde Grassmannian point
`vandermondeOrthogonalGrassmannian hodd hζ` satisfies `Grassmannian.InOpenTorus`. -/
theorem inOpenTorus_vandermondeOrthogonalGrassmannian {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {ζ : Fin n → F} (hζ : Function.Injective ζ) :
    (vandermondeOrthogonalGrassmannian hodd hζ).InOpenTorus := by
  rw [vandermondeOrthogonalGrassmannian_def, Grassmannian.inOpenTorus_dotOrthogonal_iff]
  exact inOpenTorus_vandermondeGrassmannian hζ

/-- For odd `n` and injective `ζ : Fin n → F`, every full-row-rank matrix
`M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F` spanning
`Matrix.dotOrthogonal (vandermondeSubspace ζ)` satisfies `M_perp.InOpenTorusPlucker`. -/
theorem inOpenTorusPlucker_of_rowSpan_eq_dotOrthogonal_vandermondeSubspace {n : ℕ} {F : Type*}
    [Field F] (hodd : n % 2 = 1) {ζ : Fin n → F} (hζ : Function.Injective ζ)
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F} (hM_perp : LinearIndependent F M_perp.row)
    (hspan : Submodule.span F (Set.range M_perp.row) =
      Matrix.dotOrthogonal (vandermondeSubspace ζ)) : M_perp.InOpenTorusPlucker := by
  have hmul : vandermondeMatrix ζ * M_perpᵀ = 0 :=
    (rowSpan_eq_dotOrthogonal_vandermondeSubspace_iff hodd hζ hM_perp).mp hspan
  exact (Matrix.inOpenTorusPlucker_iff_of_mul_transpose_eq_zero (by rw [Fintype.card_fin]; omega)
    (linearIndependent_rows_vandermondeMatrix hζ) hM_perp hmul).mpr
    (inOpenTorusPlucker_vandermondeMatrix hζ)

/-! ### 2. Complementary Plücker duality: erratum disproof and unshuffle-sign repair -/

/-- On `Fin 5 → ℚ` at `ζ = ![0, 1, 2, 3, 4]`, `vandermondeMatrix ζ` coincides with
`Matrix.vandermondePowerMatrix ℚ 2 5`. -/
theorem vandermondeMatrix_five_rat_eq_vandermondePowerMatrix :
    vandermondeMatrix (![0, 1, 2, 3, 4] : Fin 5 → ℚ) = Matrix.vandermondePowerMatrix ℚ 2 5 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp
/-- Injectivity of the canonical rational node tuple `![0, 1, 2, 3, 4] : Fin 5 → ℚ`. -/
theorem injective_zetaFiveRat : Function.Injective (![0, 1, 2, 3, 4] : Fin 5 → ℚ) := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
/-- The rows of `Matrix.vandermondeDual25` span the orthogonal complement of
`vandermondeSubspace (![0, 1, 2, 3, 4] : Fin 5 → ℚ)` in `Fin 5 → ℚ`. -/
theorem rowSpan_vandermondeDual25_eq_dotOrthogonal_vandermondeSubspace :
    Submodule.span ℚ (Set.range Matrix.vandermondeDual25.row) =
      Matrix.dotOrthogonal (vandermondeSubspace (![0, 1, 2, 3, 4] : Fin 5 → ℚ)) := by
  rw [vandermondeSubspace_def, vandermondeMatrix_five_rat_eq_vandermondePowerMatrix]
  exact Grassmannian.rowSpan_vandermondeDual25_eq_dotOrthogonalSub_vandermonde25

/-- **Erratum disproof for naive intersection-cardinality Plücker duality**: on the open-torus
orthogonal pair `(vandermondeMatrix ![0, 1, 2, 3, 4], Matrix.vandermondeDual25)` at `n = 5` over
`ℚ`, there does not exist any scalar `c : ℚ` such that `p_k(L^⊥) = c * (-1) ^ #(l ∩ {0, 1, 2}) *
p_l(L)` holds for all `3`-element subsets `k` of `Fin 5` (`l = Finset.univ \ k`). -/
theorem not_exists_plucker_dual_intersection_sign_odd :
    ¬ ∃ c : ℚ, ∀ k : Set.powersetCard (Fin 5) 3,
      TauCeti.plucker Matrix.vandermondeDual25.row k =
        c * (-1 : ℚ) ^
          (((Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) k).val.filter
            (fun x : Fin 5 ↦ (x : ℕ) < 3)).card) *
          TauCeti.plucker (vandermondeMatrix (![0, 1, 2, 3, 4] : Fin 5 → ℚ)).row
            (Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) k) := by
  rintro ⟨c, hc⟩
  have hfilter : ∀ l : Set.powersetCard (Fin 5) 2,
      (l.val.filter (fun x : Fin 5 ↦ (x : ℕ) < 3)).card =
        ((l : Finset (Fin 5)) ∩ {0, 1, 2}).card := fun l ↦ by
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine and_congr_right' ?_; fin_cases x <;> decide
  have hc0 : c ≠ 0 := fun h0 ↦ by
    let k₀ := Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb (by decide : 3 ≤ 5))
    have hk₀ := hc k₀; rw [h0, zero_mul, zero_mul] at hk₀
    exact (Matrix.inOpenTorusPlucker_vandermondeDual25 k₀).ne_zero hk₀
  apply Matrix.not_exists_plucker_vandermondeDual25_eq_inter_sign_mul_plucker_compl
  refine ⟨c, hc0, fun k ↦ ?_⟩
  have hk := hc k; rwa [vandermondeMatrix_five_rat_eq_vandermondePowerMatrix, hfilter] at hk

/-- Nonzero-factor corollary of `not_exists_plucker_dual_intersection_sign_odd`, refuting the
literal common-nonzero-factor intersection-cardinality sign claim at `n = 5` over `ℚ`. -/
theorem not_exists_ne_zero_plucker_dual_intersection_sign_odd :
    ¬ ∃ c : ℚ, c ≠ 0 ∧ ∀ k : Set.powersetCard (Fin 5) 3,
      TauCeti.plucker Matrix.vandermondeDual25.row k =
        c * (-1 : ℚ) ^
          (((Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) k).val.filter
            (fun x : Fin 5 ↦ (x : ℕ) < 3)).card) *
          TauCeti.plucker (vandermondeMatrix (![0, 1, 2, 3, 4] : Fin 5 → ℚ)).row
            (Set.powersetCard.compl (by decide : 2 + 3 = Fintype.card (Fin 5)) k) :=
  fun ⟨c, _, hc⟩ ↦ not_exists_plucker_dual_intersection_sign_odd ⟨c, hc⟩

/-- **Repaired odd-dimension Plücker duality (row-span orthogonality form)**: for all odd `n` over
any field `F` and any linearly independent matrices `M : Matrix (Fin ((n - 1) / 2)) (Fin n) F` and
`M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F` with
`span M_perp.row = Matrix.dotOrthogonal (span M.row)`, there exists `c ≠ 0` in `F` such that
`p_k(M_perp) = c * sign(l) * p_l(M)` for every `k` and `l = compl k`. -/
theorem exists_plucker_dual_unshuffle_sign_odd {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {M : Matrix (Fin ((n - 1) / 2)) (Fin n) F}
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F}
    (hM : LinearIndependent F M.row) (hM_perp : LinearIndependent F M_perp.row)
    (hspan : Submodule.span F (Set.range M_perp.row) =
      Matrix.dotOrthogonal (Submodule.span F (Set.range M.row))) :
    ∃ c : F, c ≠ 0 ∧ ∀ k : Set.powersetCard (Fin n) ((n + 1) / 2),
      TauCeti.plucker M_perp.row k =
        c * ((Set.powersetCard.sign (Set.powersetCard.compl
          (by rw [Fintype.card_fin]; omega :
            (n - 1) / 2 + (n + 1) / 2 = Fintype.card (Fin n)) k) : ℤ) : F) *
          TauCeti.plucker M.row (Set.powersetCard.compl
            (by rw [Fintype.card_fin]; omega :
              (n - 1) / 2 + (n + 1) / 2 = Fintype.card (Fin n)) k) :=
  Matrix.exists_plucker_row_eq_mul_sign_compl_of_mul_transpose_eq_zero
    (by rw [Fintype.card_fin]; omega) hM hM_perp
    ((rowSpan_eq_dotOrthogonal_rowSpan_iff_mul_transpose_eq_zero_odd hodd hM hM_perp).mp hspan)

/-- Matrix-orthogonality (`M * M_perpᵀ = 0`) form of `exists_plucker_dual_unshuffle_sign_odd`. -/
theorem exists_plucker_dual_unshuffle_sign_odd_of_mul_transpose_eq_zero {n : ℕ} {F : Type*}
    [Field F] (hodd : n % 2 = 1) {M : Matrix (Fin ((n - 1) / 2)) (Fin n) F}
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F}
    (hM : LinearIndependent F M.row) (hM_perp : LinearIndependent F M_perp.row)
    (hMM : M * M_perpᵀ = 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ k : Set.powersetCard (Fin n) ((n + 1) / 2),
      TauCeti.plucker M_perp.row k =
        c * ((Set.powersetCard.sign (Set.powersetCard.compl (by rw [Fintype.card_fin]; omega :
          (n - 1) / 2 + (n + 1) / 2 = Fintype.card (Fin n)) k) : ℤ) : F) *
          TauCeti.plucker M.row (Set.powersetCard.compl (by rw [Fintype.card_fin]; omega :
            (n - 1) / 2 + (n + 1) / 2 = Fintype.card (Fin n)) k) :=
  Matrix.exists_plucker_row_eq_mul_sign_compl_of_mul_transpose_eq_zero
    (by rw [Fintype.card_fin]; omega) hM hM_perp hMM
/-- Ring-cast form of `Set.powersetCard.sign_eq_neg_one_pow_sum_sub`: in any ring `R`, the unshuffle
sign of `l : Set.powersetCard (Fin n) p` equals `(-1 : R) ^ ∑ r, (l_r - r)`. -/
theorem cast_powersetCard_sign_eq_neg_one_pow_sum_sub {n p : ℕ} {R : Type*} [Ring R]
    (l : Set.powersetCard (Fin n) p) : ((Set.powersetCard.sign l : ℤ) : R) =
      (-1 : R) ^ (∑ r : Fin p, ((Set.powersetCard.ofFinEmbEquiv.symm l r : ℕ) - (r : ℕ))) := by
  have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) (Set.powersetCard.sign_eq_neg_one_pow_sum_sub l)
  simpa [Units.val_pow_eq_pow_val] using h
/-- **Explicit inversion-difference sign form of odd-dimension Plücker duality**: for all odd `n`
over any field `F`, `p_k(M_perp) = c * (-1) ^ (∑ r, (l_r - r)) * p_l(M)` up to a common `c ≠ 0`. -/
theorem exists_plucker_dual_neg_one_pow_sum_sub_odd {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {M : Matrix (Fin ((n - 1) / 2)) (Fin n) F}
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F}
    (hM : LinearIndependent F M.row) (hM_perp : LinearIndependent F M_perp.row)
    (hspan : Submodule.span F (Set.range M_perp.row) =
      Matrix.dotOrthogonal (Submodule.span F (Set.range M.row))) :
    ∃ c : F, c ≠ 0 ∧ ∀ k : Set.powersetCard (Fin n) ((n + 1) / 2),
      let l := Set.powersetCard.compl
        (by rw [Fintype.card_fin]; omega : (n - 1) / 2 + (n + 1) / 2 = Fintype.card (Fin n)) k
      TauCeti.plucker M_perp.row k =
        c * (-1 : F) ^ (∑ r : Fin ((n - 1) / 2),
          ((Set.powersetCard.ofFinEmbEquiv.symm l r : ℕ) - (r : ℕ))) * TauCeti.plucker M.row l := by
  obtain ⟨c, hc, h⟩ := exists_plucker_dual_unshuffle_sign_odd hodd hM hM_perp hspan
  refine ⟨c, hc, fun k ↦ ?_⟩; dsimp only; rw [h k, cast_powersetCard_sign_eq_neg_one_pow_sum_sub]

/-! ### 3. Ordered Plücker minors and the DK21 odd-gon matrix -/

/-- Ordered maximal minor `(M_perp.submatrix id cols).det` of
`M_perp : Matrix (Fin q_dim) (Fin n) R` along an arbitrary (not necessarily increasing) column
tuple `cols : Fin q_dim → Fin n`. -/
def orderedPluckerMinor {q_dim n : ℕ} {R : Type*} [CommRing R]
    (M_perp : Matrix (Fin q_dim) (Fin n) R) (cols : Fin q_dim → Fin n) : R :=
  (M_perp.submatrix id cols).det
/-- Definitional unfolding of `orderedPluckerMinor`. -/
theorem orderedPluckerMinor_def {q_dim n : ℕ} {R : Type*} [CommRing R]
    (M_perp : Matrix (Fin q_dim) (Fin n) R) (cols : Fin q_dim → Fin n) :
    orderedPluckerMinor M_perp cols = (M_perp.submatrix id cols).det := rfl
/-- Bridge between `orderedPluckerMinor` and `Matrix.pluckerMinor`. -/
theorem orderedPluckerMinor_eq_pluckerMinor {q_dim n : ℕ} {R : Type*} [CommRing R]
    (M_perp : Matrix (Fin q_dim) (Fin n) R) (cols : Fin q_dim → Fin n) :
    orderedPluckerMinor M_perp cols = M_perp.pluckerMinor cols := rfl

/-- Left row multiplication by `G : Matrix (Fin q_dim) (Fin q_dim) R` scales `orderedPluckerMinor`
by `G.det`. -/
theorem orderedPluckerMinor_mul {q_dim n : ℕ} {R : Type*} [CommRing R]
    (G : Matrix (Fin q_dim) (Fin q_dim) R) (M_perp : Matrix (Fin q_dim) (Fin n) R)
    (cols : Fin q_dim → Fin n) :
    orderedPluckerMinor (G * M_perp) cols = G.det * orderedPluckerMinor M_perp cols :=
  Matrix.pluckerMinor_mul G M_perp cols
/-- Precomposing the column tuple `cols` with a permutation `e : Equiv.Perm (Fin q_dim)` multiplies
`orderedPluckerMinor` by `Equiv.Perm.sign e`. -/
theorem orderedPluckerMinor_comp_perm {q_dim n : ℕ} {R : Type*} [CommRing R]
    (M_perp : Matrix (Fin q_dim) (Fin n) R) (cols : Fin q_dim → Fin n)
    (e : Equiv.Perm (Fin q_dim)) : orderedPluckerMinor M_perp (cols ∘ e) =
      ((Equiv.Perm.sign e : ℤ) : R) * orderedPluckerMinor M_perp cols :=
  Matrix.pluckerMinor_comp_perm M_perp cols e
@[simp, grind =] theorem orderedPluckerMinor_ofFinEmbEquiv_symm {q_dim n : ℕ} {R : Type*}
    [CommRing R] (M_perp : Matrix (Fin q_dim) (Fin n) R) (s : Set.powersetCard (Fin n) q_dim) :
    orderedPluckerMinor M_perp (Set.powersetCard.ofFinEmbEquiv.symm s) =
      TauCeti.plucker M_perp.row s := Matrix.pluckerMinor_ofFinEmbEquiv_symm M_perp s
/-- **Sorting permutation law for `orderedPluckerMinor`**: if `cols` is obtained from the increasing
enumeration `Set.powersetCard.ofFinEmbEquiv.symm s` of `s : Set.powersetCard (Fin n) q_dim` via a
permutation `e : Equiv.Perm (Fin q_dim)`, then
`orderedPluckerMinor M_perp cols = (Equiv.Perm.sign e : R) * TauCeti.plucker M_perp.row s`. -/
theorem orderedPluckerMinor_eq_sign_mul_plucker {q_dim n : ℕ} {R : Type*} [CommRing R]
    (M_perp : Matrix (Fin q_dim) (Fin n) R) {cols : Fin q_dim → Fin n}
    {s : Set.powersetCard (Fin n) q_dim} {e : Equiv.Perm (Fin q_dim)}
    (hcols : cols = Set.powersetCard.ofFinEmbEquiv.symm s ∘ e) : orderedPluckerMinor M_perp cols =
      ((Equiv.Perm.sign e : ℤ) : R) * TauCeti.plucker M_perp.row s := by
  rw [hcols, orderedPluckerMinor_comp_perm, orderedPluckerMinor_ofFinEmbEquiv_symm]
/-- `orderedPluckerMinor` vanishes whenever `cols` repeats a column at two distinct slots. -/
theorem orderedPluckerMinor_eq_zero_of_column_eq {q_dim n : ℕ} {R : Type*} [CommRing R]
    (M_perp : Matrix (Fin q_dim) (Fin n) R) (cols : Fin q_dim → Fin n) {a b : Fin q_dim}
    (hab : a ≠ b) (hcols : cols a = cols b) : orderedPluckerMinor M_perp cols = 0 :=
  Matrix.pluckerMinor_eq_zero_of_column_eq M_perp cols hab hcols
/-- Over a field `F`, if `M_perp.InOpenTorusPlucker` holds, then `orderedPluckerMinor M_perp cols`
is nonzero for every injective column tuple `cols : Fin q_dim → Fin n`. -/
theorem orderedPluckerMinor_ne_zero_of_inOpenTorusPlucker {q_dim n : ℕ} {F : Type*} [Field F]
    {M_perp : Matrix (Fin q_dim) (Fin n) F} (hM_perp : M_perp.InOpenTorusPlucker)
    {cols : Fin q_dim → Fin n} (hcols : Function.Injective cols) :
    orderedPluckerMinor M_perp cols ≠ 0 := by
  let emb : Fin q_dim ↪ Fin n := ⟨cols, hcols⟩
  obtain ⟨σ, hσ⟩ := M_perp.exists_det_submatrix_eq_sign_mul_plucker emb
  rw [orderedPluckerMinor_def]; change (M_perp.submatrix id emb).det ≠ 0; rw [hσ]
  exact mul_ne_zero ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom F)).ne_zero
    (hM_perp (Set.powersetCard.ofFinEmb q_dim (Fin n) emb)).ne_zero

/-- Denominator column tuple `(c_0, c_1, …, c_{d - 1}, q)` of length `(n + 1) / 2` in the `DK21`
odd-gon matrix formula, appending `m.q` after `m.cEnum`. -/
noncomputable def dk21DenomCols {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n) :
    Fin ((n + 1) / 2) → Fin n :=
  Fin.snoc (fun t : Fin ((n - 1) / 2) ↦ m.cEnum (finCongr (by omega) t)) m.q ∘ finCongr (by omega)
/-- Definitional unfolding of `dk21DenomCols`. -/
theorem dk21DenomCols_def {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n) :
    dk21DenomCols hodd m =
      Fin.snoc (fun t : Fin ((n - 1) / 2) ↦ m.cEnum (finCongr (by omega) t)) m.q ∘
        finCongr (by omega) := rfl

/-- Numerator column tuple `(b_j, c_0, …, ĉ_i, …, c_{d - 1}, q)` of length `(n + 1) / 2` in the
`(i, j)`-entry of the `DK21` odd-gon matrix formula, placing `m.bEnum j` first, omitting slot `i`
from `m.cEnum`, and placing `m.q` last. -/
noncomputable def dk21NumerCols {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n)
    (i j : Fin ((n - 1) / 2)) : Fin ((n + 1) / 2) → Fin n :=
  Fin.cons (m.bEnum j)
    ((Fin.snoc (fun t : Fin ((n - 1) / 2) ↦ m.cEnum (finCongr (by omega) t)) m.q) ∘
      (i.castSucc).succAbove) ∘ finCongr (by omega)
/-- Definitional unfolding of `dk21NumerCols`. -/
theorem dk21NumerCols_def {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n)
    (i j : Fin ((n - 1) / 2)) : dk21NumerCols hodd m i j =
      Fin.cons (m.bEnum j)
        ((Fin.snoc (fun t : Fin ((n - 1) / 2) ↦ m.cEnum (finCongr (by omega) t)) m.q) ∘
          (i.castSucc).succAbove) ∘ finCongr (by omega) := rfl

@[simp, grind =] theorem dk21DenomCols_castSucc {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n)
    (t : Fin ((n - 1) / 2)) :
    dk21DenomCols hodd m (Fin.cast (by omega : (n - 1) / 2 + 1 = (n + 1) / 2) t.castSucc) =
      m.cEnum (finCongr (by omega) t) := by simp [dk21DenomCols]
@[simp, grind =] theorem dk21DenomCols_last {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n) :
    dk21DenomCols hodd m
      (Fin.cast (by omega : (n - 1) / 2 + 1 = (n + 1) / 2) (Fin.last ((n - 1) / 2))) = m.q := by
  simp [dk21DenomCols]
@[simp, grind =] theorem dk21NumerCols_zero {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n)
    (i j : Fin ((n - 1) / 2)) : dk21NumerCols hodd m i j ⟨0, by omega⟩ = m.bEnum j := by
  simp [dk21NumerCols, finCongr_apply]

/-- At the last slot, `dk21NumerCols hodd m i j` equals `m.q`. -/
@[simp, grind =] theorem dk21NumerCols_last {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n)
    (i j : Fin ((n - 1) / 2)) :
    dk21NumerCols hodd m i j
      (Fin.cast (by omega : (n - 1) / 2 + 1 = (n + 1) / 2) (Fin.last ((n - 1) / 2))) = m.q := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  have hlast :
      finCongr (by omega : (n + 1) / 2 = (n - 1) / 2 + 1)
        (Fin.cast (by omega : (n - 1) / 2 + 1 = (n + 1) / 2) (Fin.last ((n - 1) / 2))) =
        (⟨k, by omega⟩ : Fin ((n - 1) / 2)).succ := Fin.ext (by dsimp; omega)
  have hsa : (i.castSucc).succAbove ⟨k, by omega⟩ = Fin.last ((n - 1) / 2) := by
    rw [Fin.succAbove_of_le_castSucc]
    · exact Fin.ext (by dsimp; omega)
    · rw [Fin.le_def]; dsimp; have := i.isLt; omega
  rw [dk21NumerCols_def, Function.comp_apply, hlast, Fin.cons_succ, Function.comp_apply, hsa,
    Fin.snoc_last]

/-- `dk21DenomCols hodd m` is injective for every odd `n` and `m : PachnerMove n`. -/
theorem injective_dk21DenomCols {n : ℕ} (hodd : n % 2 = 1) (m : PachnerMove n) :
    Function.Injective (dk21DenomCols hodd m) := by
  rw [dk21DenomCols_def]; refine Function.Injective.comp ?_ (Equiv.injective _); intro a b hab
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast t =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (m.cEnum_ne_q _)
  | cast s =>
    cases b using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (m.cEnum_ne_q _)
    | cast t =>
      simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc ((finCongr _).injective (m.cEnum.injective hab))

/-- The `((n - 1) / 2) × ((n - 1) / 2)` odd-gon Pachner move matrix of Danilenko–Korepanov (`DK21`)
rewritten in ordered Plücker coordinates of `M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F`. -/
noncomputable def dk21Matrix {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) (M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F) :
    Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) F :=
  Matrix.of fun i j ↦
    (-1 : F) ^ ((i : ℕ) + 1) * orderedPluckerMinor M_perp (dk21NumerCols hodd m i j) /
      orderedPluckerMinor M_perp (dk21DenomCols hodd m)
/-- Definitional unfolding of `dk21Matrix`. -/
theorem dk21Matrix_def {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) (M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F) :
    dk21Matrix hodd m M_perp = Matrix.of fun (i j : Fin ((n - 1) / 2)) ↦
      (-1 : F) ^ ((i : ℕ) + 1) * orderedPluckerMinor M_perp (dk21NumerCols hodd m i j) /
        orderedPluckerMinor M_perp (dk21DenomCols hodd m) := rfl
@[simp, grind =] theorem dk21Matrix_apply {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) (M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F)
    (i j : Fin ((n - 1) / 2)) : dk21Matrix hodd m M_perp i j =
      (-1 : F) ^ ((i : ℕ) + 1) * orderedPluckerMinor M_perp (dk21NumerCols hodd m i j) /
        orderedPluckerMinor M_perp (dk21DenomCols hodd m) := rfl

/-- Left `GL` invariance of `dk21Matrix`: multiplying `M_perp` on the left by any invertible square
matrix `G` cancels `G.det` between numerator and denominator Plücker minors. -/
theorem dk21Matrix_mul {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) (G : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) F)
    (hG : IsUnit G.det) (M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F) :
    dk21Matrix hodd m (G * M_perp) = dk21Matrix hodd m M_perp := by
  ext i j
  rw [dk21Matrix_apply, dk21Matrix_apply, orderedPluckerMinor_mul, orderedPluckerMinor_mul,
    ← mul_assoc, mul_comm ((-1 : F) ^ ((i : ℕ) + 1)) G.det, mul_assoc,
    mul_div_mul_left _ _ hG.ne_zero]

/-- **Subspace invariance of `dk21Matrix`**: two linearly independent matrices `M₁, M₂` spanning the
same `((n + 1) / 2)`-dimensional subspace `L^⊥` define identical `dk21Matrix` matrices. -/
theorem dk21Matrix_eq_of_rowSpan_eq {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    (m : PachnerMove n) {M₁ M₂ : Matrix (Fin ((n + 1) / 2)) (Fin n) F}
    (hM₁ : LinearIndependent F M₁.row)
    (hspan : Submodule.span F (Set.range M₁.row) = Submodule.span F (Set.range M₂.row)) :
    dk21Matrix hodd m M₁ = dk21Matrix hodd m M₂ := by
  obtain ⟨g, rfl⟩ := Matrix.exists_generalLinearGroup_mul_eq_of_rowSpan_eq hM₁ hspan
  exact dk21Matrix_mul hodd m (g : Matrix _ _ F) (Matrix.GeneralLinearGroup.det g).isUnit M₂

/-! ### 4. Primal-dual Grassmannian reduction and index-reversal comparison with `pachnerMatrix` -/

section PrimalDualComparison

private lemma orderedPluckerMinor_comp_finCongr {d q_dim n : ℕ} {R : Type*} [CommRing R]
    (hd1 : d + 1 = q_dim) (M_perp : Matrix (Fin q_dim) (Fin n) R) (cols : Fin (d + 1) → Fin n) :
    orderedPluckerMinor M_perp (cols ∘ finCongr hd1.symm) =
      ((M_perp.submatrix (finCongr hd1) id).submatrix id cols).det := by
  rw [orderedPluckerMinor_def]
  have hsub : M_perp.submatrix id (cols ∘ finCongr hd1.symm) =
      ((M_perp.submatrix (finCongr hd1) id).submatrix id cols).submatrix
        (finCongr hd1.symm) (finCongr hd1.symm) := by ext a b; simp
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma sum_mul_orderedPluckerMinor_cons_eq_zero {d n : ℕ} {R : Type*} [CommRing R]
    (N : Matrix (Fin (d + 1)) (Fin n) R) (tail : Fin d → Fin n) {v : Fin n → R}
    (hv : ∀ a : Fin (d + 1), ∑ x : Fin n, v x * N a x = 0) :
    ∑ x : Fin n, v x * (N.submatrix id (Fin.cons x tail)).det = 0 := by
  let B₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
    Matrix.of fun k a ↦ Fin.cases 0 (fun t ↦ N a (tail t)) k
  let col : Fin n → Fin (d + 1) → R := fun x a ↦ N a x
  have hrow : ∀ x : Fin n, (N.submatrix id (Fin.cons x tail)).det =
      (B₀.updateRow 0 (col x)).det := fun x ↦ by
    rw [← Matrix.det_transpose]; congr 1; ext k a
    cases k using Fin.cases with
    | zero => simp [B₀, col]
    | succ t => simp [B₀]
  have hterm : ∀ x : Fin n, v x * (N.submatrix id (Fin.cons x tail)).det =
      (B₀.updateRow 0 (v x • col x)).det := fun x ↦ by rw [hrow x, Matrix.det_updateRow_smul]
  have hsum_det : ∀ (S : Finset (Fin n)) (g : Fin n → Fin (d + 1) → R),
      (B₀.updateRow 0 (∑ x ∈ S, g x)).det = ∑ x ∈ S, (B₀.updateRow 0 (g x)).det := by
    intro S g; classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero 0 fun _ ↦ by simp
    | insert x t hxt ih =>
      rw [Finset.sum_insert hxt, Matrix.det_updateRow_add, ih, Finset.sum_insert hxt]
  simp_rw [hterm]; rw [← hsum_det]
  have hz : (∑ x : Fin n, v x • col x) = 0 := by
    ext a; simpa [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hv a
  rw [hz]; exact Matrix.det_eq_zero_of_row_eq_zero 0 fun _ ↦ by simp

/-- **General open-torus primal-dual Grassmannian identity for `dk21Matrix`**: for any odd `n`, any
`m : PachnerMove n`, and any orthogonal full-row-rank pair
`M : Matrix (Fin ((n - 1) / 2)) (Fin n) F` and `M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F`
(`M * M_perpᵀ = 0`) with `M_perp.InOpenTorusPlucker`, the `(i, j)`-entry of
`dk21Matrix hodd m M_perp` equals the primal column-replacement minor ratio
`orderedPluckerMinor M (Function.update m.bEnum j (m.cEnum (finCongr _ i))) /
  orderedPluckerMinor M m.bEnum`. -/
theorem dk21Matrix_eq_primal_orderedPluckerMinor_div {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) (m : PachnerMove n) {M : Matrix (Fin ((n - 1) / 2)) (Fin n) F}
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F}
    (hM : LinearIndependent F M.row) (hM_perp : LinearIndependent F M_perp.row)
    (hMM : M * M_perpᵀ = 0) (hTorus : M_perp.InOpenTorusPlucker)
    (i j : Fin ((n - 1) / 2)) :
    dk21Matrix hodd m M_perp i j =
      orderedPluckerMinor M (Function.update m.bEnum j (m.cEnum (finCongr (by omega) i))) /
        orderedPluckerMinor M m.bEnum := by
  let d := (n - 1) / 2
  have hd : d = n / 2 := by omega
  have hd1 : d + 1 = (n + 1) / 2 := by omega
  have hMTorus : M.InOpenTorusPlucker :=
    (inOpenTorusPlucker_iff_of_mul_transpose_eq_zero_odd hodd hM hM_perp hMM).mp hTorus
  have hD_ne : orderedPluckerMinor M_perp (dk21DenomCols hodd m) ≠ 0 :=
    orderedPluckerMinor_ne_zero_of_inOpenTorusPlucker hTorus (injective_dk21DenomCols hodd m)
  have hB_ne : orderedPluckerMinor M m.bEnum ≠ 0 :=
    orderedPluckerMinor_ne_zero_of_inOpenTorusPlucker hMTorus m.bEnum.injective
  let denom0 : Fin (d + 1) → Fin n := Fin.snoc (fun t : Fin d ↦ m.cEnum (finCongr hd t)) m.q
  let tail : Fin d → Fin n := denom0 ∘ (i.castSucc).succAbove
  let N : Matrix (Fin (d + 1)) (Fin n) F := M_perp.submatrix (finCongr hd1) id
  let f : Fin n → F := fun x ↦ (-1 : F) ^ ((i : ℕ) + 1) * (N.submatrix id (Fin.cons x tail)).det
  have hf_numer : ∀ s : Fin d, f (m.bEnum s) = (-1 : F) ^ ((i : ℕ) + 1) *
      orderedPluckerMinor M_perp (dk21NumerCols hodd m i s) := fun s ↦ by
    rw [dk21NumerCols_def, orderedPluckerMinor_comp_finCongr hd1]
  have hf_ci : f (m.cEnum (finCongr hd i)) =
      -orderedPluckerMinor M_perp (dk21DenomCols hodd m) := by
    have hci : m.cEnum (finCongr hd i) = denom0 i.castSucc := by simp [denom0]
    have hcons : Fin.cons (denom0 i.castSucc) tail = denom0 ∘ (i.castSucc).cycleRange.symm := by
      simpa [tail] using prependOmit_eq_update_comp_cycleRange_symm (denom0 i.castSucc) denom0
        i.castSucc
    have hdet : (N.submatrix id (Fin.cons (denom0 i.castSucc) tail)).det =
        (-1 : F) ^ (i : ℕ) * orderedPluckerMinor M_perp (dk21DenomCols hodd m) := by
      rw [hcons, dk21DenomCols_def, orderedPluckerMinor_comp_finCongr hd1]
      have hsub : N.submatrix id (denom0 ∘ (i.castSucc).cycleRange.symm) =
          (N.submatrix id denom0).submatrix id (i.castSucc).cycleRange.symm := rfl
      rw [hsub, Matrix.det_permute', Equiv.Perm.sign_symm, Fin.sign_cycleRange]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        Int.cast_pow, Int.cast_neg, Int.cast_one]
      rfl
    dsimp only [f]
    rw [hci, hdet, ← mul_assoc, ← pow_add,
      show (i : ℕ) + 1 + (i : ℕ) = 2 * (i : ℕ) + 1 by omega, pow_add, pow_mul]
    simp
  have hf_zero : ∀ x : Fin n, x ∉ m.beforeVerts → x ≠ m.cEnum (finCongr hd i) → f x = 0 := by
    intro x hxb hxi; dsimp only [f]
    suffices h0 : (N.submatrix id (Fin.cons x tail)).det = 0 by rw [h0, mul_zero]
    by_cases hxq : x = m.q
    · subst hxq; obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
      let slast : Fin d := ⟨k, by omega⟩
      have hsa : (i.castSucc).succAbove slast = Fin.last d := by
        rw [Fin.succAbove_of_le_castSucc]
        · exact Fin.ext (by dsimp [slast]; omega)
        · rw [Fin.le_def]; dsimp [slast]; have := i.isLt; omega
      exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero slast).symm fun a ↦ by
        simp [tail, hsa, denom0]
    · have hxa : x ∈ m.afterVerts := m.mem_afterVerts_iff.mpr ⟨hxq, hxb⟩
      obtain ⟨t0, rfl⟩ :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem m.afterVerts x).mpr hxa
      let t : Fin d := finCongr hd.symm t0
      have ht_eq : m.cEnum (finCongr hd t) = m.cEnum t0 := congrArg m.cEnum (Fin.ext rfl)
      have hti : t.castSucc ≠ i.castSucc := fun h ↦
        hxi (m.cEnum_def ▸ ht_eq.symm.trans
          (congrArg (fun z ↦ m.cEnum (finCongr hd z)) (Fin.castSucc_inj.mp h)))
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hti
      exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero s).symm fun a ↦ by
        simp only [Matrix.submatrix_apply, id_eq, Fin.cons_succ, Function.comp_apply, tail, hs,
          denom0, Fin.snoc_castSucc, Fin.cons_zero, ← m.cEnum_def]
        exact congrArg (N a) ht_eq.symm
  have hlin : ∀ r : Fin d, ∑ s : Fin d, M r (m.bEnum s) * dk21Matrix hodd m M_perp i s =
      M r (m.cEnum (finCongr hd i)) := fun r ↦ by
    have horth : ∀ a : Fin (d + 1), ∑ x : Fin n, M r x * N a x = 0 := fun a ↦ by
      simpa [Matrix.mul_apply, N] using congrFun (congrFun hMM r) (finCongr hd1 a)
    have hsum0 : ∑ x : Fin n, M r x * f x = 0 := by
      dsimp only [f]
      simp_rw [← mul_assoc, mul_comm (M r _) ((-1 : F) ^ ((i : ℕ) + 1)), mul_assoc,
        ← Finset.mul_sum]
      rw [sum_mul_orderedPluckerMinor_cons_eq_zero N tail horth, mul_zero]
    let ci := m.cEnum (finCongr hd i)
    have hci_not_b : ci ∉ m.beforeVerts.val := fun h ↦ by
      obtain ⟨s, hs⟩ :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem m.beforeVerts ci).mpr h
      exact m.cEnum_ne_bEnum _ s hs.symm
    rw [← Finset.sum_subset (Finset.subset_univ (insert ci m.beforeVerts.val)) (fun x _ hx ↦ by
      rw [Finset.mem_insert, not_or] at hx; rw [hf_zero x hx.2 hx.1, mul_zero]),
      Finset.sum_insert hci_not_b,
      ← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm m.beforeVerts (fun x ↦ M r x * f x)] at hsum0
    change M r ci * f ci + ∑ s : Fin d, M r (m.bEnum s) * f (m.bEnum s) = 0 at hsum0
    rw [hf_ci] at hsum0
    have hsum_eq : ∑ s : Fin d, M r (m.bEnum s) * f (m.bEnum s) =
        M r ci * orderedPluckerMinor M_perp (dk21DenomCols hodd m) := by linear_combination hsum0
    calc
      ∑ s : Fin d, M r (m.bEnum s) * dk21Matrix hodd m M_perp i s
        = (∑ s : Fin d, M r (m.bEnum s) * f (m.bEnum s)) /
            orderedPluckerMinor M_perp (dk21DenomCols hodd m) := by
          simp_rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [dk21Matrix_apply, ← hf_numer s, ← div_eq_mul_inv]; ring
      _ = M r ci := by rw [hsum_eq, mul_div_cancel_right₀ _ hD_ne]
  let B_mat : Matrix (Fin d) (Fin d) F := M.submatrix id m.bEnum
  let w : Fin d → F := fun s ↦ dk21Matrix hodd m M_perp i s
  let v : Fin d → F := fun r ↦ M r (m.cEnum (finCongr hd i))
  have hBw : B_mat *ᵥ w = v := funext hlin
  have hcramer : B_mat.cramer v = B_mat.det • w := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hBw, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hcramer_j := congrFun hcramer j
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hcramer_j
  have hupd : B_mat.updateCol j v =
      M.submatrix id (Function.update m.bEnum j (m.cEnum (finCongr hd i))) := by
    ext r s; by_cases hs : s = j <;> simp [B_mat, v, hs]
  have hdet_eq : orderedPluckerMinor M (Function.update m.bEnum j (m.cEnum (finCongr hd i))) =
      orderedPluckerMinor M m.bEnum * dk21Matrix hodd m M_perp i j := by
    simpa [orderedPluckerMinor_def, B_mat, w, hupd] using hcramer_j
  rw [eq_div_iff hB_ne]; linear_combination -hdet_eq

/-- **Repaired comparison theorem between `dk21Matrix` and `pachnerMatrix`**: for all odd `n` over
any field `F`, injective `ζ : Fin n → F`, `m : PachnerMove n`, and any full-row-rank matrix
`M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F` spanning
`Matrix.dotOrthogonal (vandermondeSubspace ζ)`, reversing both row and column indices via `Fin.rev`
specializes `dk21Matrix` entrywise to `pachnerMatrix`:
`dk21Matrix hodd m M_perp (finCongr _ i).rev j.rev = pachnerMatrix m ζ i j`. -/
theorem dk21Matrix_rev_eq_pachnerMatrix {n : ℕ} {F : Type*} [Field F] (hodd : n % 2 = 1)
    {ζ : Fin n → F} (hζ : Function.Injective ζ) (m : PachnerMove n)
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F} (hM_perp : LinearIndependent F M_perp.row)
    (hspan : Submodule.span F (Set.range M_perp.row) =
      Matrix.dotOrthogonal (vandermondeSubspace ζ))
    (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    dk21Matrix hodd m M_perp (finCongr (by omega) i).rev j.rev = pachnerMatrix m ζ i j := by
  have hd : (n - 1) / 2 = n / 2 := by omega
  let M : Matrix (Fin ((n - 1) / 2)) (Fin n) F := (vandermondeMatrix ζ).submatrix (finCongr hd) id
  have hM : LinearIndependent F M.row :=
    (linearIndependent_rows_vandermondeMatrix hζ).comp _ (finCongr hd).injective
  have hmul0 : vandermondeMatrix ζ * M_perpᵀ = 0 :=
    (rowSpan_eq_dotOrthogonal_vandermondeSubspace_iff hodd hζ hM_perp).mp hspan
  have hMM : M * M_perpᵀ = 0 := by
    ext r c; simpa [M, Matrix.mul_apply] using congrFun (congrFun hmul0 (finCongr hd r)) c
  have hTorus : M_perp.InOpenTorusPlucker :=
    inOpenTorusPlucker_of_rowSpan_eq_dotOrthogonal_vandermondeSubspace hodd hζ hM_perp hspan
  rw [dk21Matrix_eq_primal_orderedPluckerMinor_div hodd m hM hM_perp hMM hTorus,
    pachnerMatrix_apply_eq_vandermondeDet_update]
  have hminor : ∀ idx : Fin ((n - 1) / 2) → Fin n,
      orderedPluckerMinor M idx = vandermondeDet ζ idx := fun _ ↦ rfl
  have hrev : finCongr hd (finCongr hd.symm i).rev = i.rev := by ext; simp [Fin.val_rev, hd]
  rw [hminor, hminor, hrev]

/-- Matrix-orthogonality (`vandermondeMatrix ζ * M_perpᵀ = 0`) form of
`dk21Matrix_rev_eq_pachnerMatrix`. -/
theorem dk21Matrix_rev_eq_pachnerMatrix_of_mul_transpose_eq_zero {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {ζ : Fin n → F} (hζ : Function.Injective ζ) (m : PachnerMove n)
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F} (hM_perp : LinearIndependent F M_perp.row)
    (hmul : vandermondeMatrix ζ * M_perpᵀ = 0)
    (i : Fin (n / 2)) (j : Fin ((n - 1) / 2)) :
    dk21Matrix hodd m M_perp (finCongr (by omega) i).rev j.rev = pachnerMatrix m ζ i j :=
  dk21Matrix_rev_eq_pachnerMatrix hodd hζ m hM_perp
    ((rowSpan_eq_dotOrthogonal_vandermondeSubspace_iff hodd hζ hM_perp).mpr hmul) i j

/-- **Square matrix conjugation identity**: for all odd `n`, reversing rows and columns of
`dk21Matrix hodd m M_perp` via `Fin.rev` yields `oddPachnerMatrixSquare hodd m ζ`. -/
theorem dk21Matrix_submatrix_rev_eq_oddPachnerMatrixSquare {n : ℕ} {F : Type*} [Field F]
    (hodd : n % 2 = 1) {ζ : Fin n → F} (hζ : Function.Injective ζ) (m : PachnerMove n)
    {M_perp : Matrix (Fin ((n + 1) / 2)) (Fin n) F} (hM_perp : LinearIndependent F M_perp.row)
    (hspan : Submodule.span F (Set.range M_perp.row) =
      Matrix.dotOrthogonal (vandermondeSubspace ζ)) :
    (dk21Matrix hodd m M_perp).submatrix Fin.rev Fin.rev = oddPachnerMatrixSquare hodd m ζ := by
  ext i j; rw [Matrix.submatrix_apply, oddPachnerMatrixSquare_apply]
  have h := dk21Matrix_rev_eq_pachnerMatrix hodd hζ m hM_perp hspan
    (finCongr (by omega : (n - 1) / 2 = n / 2) i) j
  have hidx : (finCongr (by omega : n / 2 = (n - 1) / 2)
      (finCongr (by omega : (n - 1) / 2 = n / 2) i)).rev = i.rev := by ext; simp [Fin.val_rev]
  rwa [hidx] at h

end PrimalDualComparison

/-! ### 5. Erratum disproof: un-reversed `dk21Matrix ≠ oddPachnerMatrixSquare` at `n = 5` -/

section FiveRatCounterexample
private lemma bEnum_pivotMove_four :
    (pivotMove (4 : Fin 5)).bEnum 0 = 1 ∧ (pivotMove (4 : Fin 5)).bEnum 1 = 3 := by
  have hb0 := (pivotMove (4 : Fin 5)).bEnum_mem_beforeVerts 0
  have hb1 := (pivotMove (4 : Fin 5)).bEnum_mem_beforeVerts 1
  have hlt : (pivotMove (4 : Fin 5)).bEnum 0 < (pivotMove (4 : Fin 5)).bEnum 1 :=
    (pivotMove (4 : Fin 5)).bEnum.strictMono (by decide)
  rw [mem_beforeVerts_pivotMove_iff (by decide)] at hb0 hb1
  generalize (pivotMove (4 : Fin 5)).bEnum 0 = x0 at hb0 hlt ⊢
  generalize (pivotMove (4 : Fin 5)).bEnum 1 = x1 at hb1 hlt ⊢
  fin_cases x0 <;> fin_cases x1 <;> revert hb0 hb1 hlt <;> decide
private lemma cEnum_pivotMove_four :
    (pivotMove (4 : Fin 5)).cEnum 0 = 0 ∧ (pivotMove (4 : Fin 5)).cEnum 1 = 2 := by
  have hc0 := (pivotMove (4 : Fin 5)).cEnum_mem_afterVerts 0
  have hc1 := (pivotMove (4 : Fin 5)).cEnum_mem_afterVerts 1
  have hlt : (pivotMove (4 : Fin 5)).cEnum 0 < (pivotMove (4 : Fin 5)).cEnum 1 :=
    (pivotMove (4 : Fin 5)).cEnum.strictMono (by decide)
  rw [PachnerMove.mem_afterVerts_iff, pivotMove_q, mem_beforeVerts_pivotMove_iff (by decide)]
    at hc0 hc1
  generalize (pivotMove (4 : Fin 5)).cEnum 0 = x0 at hc0 hlt ⊢
  generalize (pivotMove (4 : Fin 5)).cEnum 1 = x1 at hc1 hlt ⊢
  fin_cases x0 <;> fin_cases x1 <;> revert hc0 hc1 hlt <;> decide
/-- At `n = 5` over `ℚ` with `ζ = ![0, 1, 2, 3, 4]`, `M_perp = Matrix.vandermondeDual25`, and
`m = pivotMove (4 : Fin 5)`, the `(0, 0)`-entry of `dk21Matrix` equals `3 / 2`. -/
theorem dk21Matrix_five_rat_zero_zero :
    dk21Matrix (by decide : 5 % 2 = 1) (pivotMove (4 : Fin 5)) Matrix.vandermondeDual25 0 0 =
      3 / 2 := by
  have hrev := dk21Matrix_rev_eq_pachnerMatrix (by decide : 5 % 2 = 1) injective_zetaFiveRat
    (pivotMove (4 : Fin 5)) Matrix.linearIndependent_rows_vandermondeDual25
    rowSpan_vandermondeDual25_eq_dotOrthogonal_vandermondeSubspace 1 1
  change dk21Matrix (by decide : 5 % 2 = 1) (pivotMove (4 : Fin 5)) Matrix.vandermondeDual25
      0 0 = _ at hrev
  rw [hrev, pachnerMatrix_eq_lagrangeProd _ injective_zetaFiveRat 1 1,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton]
  change (![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).cEnum 0) -
      ![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).bEnum 1)) /
      (![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).bEnum 0) -
        ![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).bEnum 1)) = 3 / 2
  rw [bEnum_pivotMove_four.1, bEnum_pivotMove_four.2, cEnum_pivotMove_four.1]; norm_num
/-- At `n = 5` over `ℚ` with `ζ = ![0, 1, 2, 3, 4]` and `m = pivotMove (4 : Fin 5)`, the
`(0, 0)`-entry of `oddPachnerMatrixSquare` equals `1 / 2`. -/
theorem oddPachnerMatrixSquare_five_rat_zero_zero :
    oddPachnerMatrixSquare (by decide : 5 % 2 = 1) (pivotMove (4 : Fin 5))
      (![0, 1, 2, 3, 4] : Fin 5 → ℚ) 0 0 = 1 / 2 := by
  rw [oddPachnerMatrixSquare_apply]
  change pachnerMatrix (pivotMove (4 : Fin 5)) (![0, 1, 2, 3, 4] : Fin 5 → ℚ) 0 0 = 1 / 2
  rw [pachnerMatrix_eq_lagrangeProd _ injective_zetaFiveRat 0 0,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.prod_singleton]
  change (![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).cEnum 1) -
      ![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).bEnum 0)) /
      (![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).bEnum 1) -
        ![0, 1, 2, 3, 4] ((pivotMove (4 : Fin 5)).bEnum 0)) = 1 / 2
  rw [bEnum_pivotMove_four.1, bEnum_pivotMove_four.2, cEnum_pivotMove_four.2]; norm_num
/-- **Erratum disproof for un-reversed `DK21` matrix comparison**: at `n = 5` over `ℚ` with
`ζ = ![0, 1, 2, 3, 4]`, `M_perp = Matrix.vandermondeDual25`, and `m = pivotMove (4 : Fin 5)`,
the `(0, 0)`-entries of `dk21Matrix` (`3 / 2`) and `oddPachnerMatrixSquare` (`1 / 2`) disagree,
because `DK21` indexes omitted vertices in increasing order whereas `oddPachnerMatrixSquare`
indexes simplices lexicographically (`Fin.rev`). -/
theorem dk21Matrix_ne_oddPachnerMatrixSquare_five_rat :
    dk21Matrix (by decide : 5 % 2 = 1) (pivotMove (4 : Fin 5)) Matrix.vandermondeDual25 0 0 ≠
      oddPachnerMatrixSquare (by decide : 5 % 2 = 1) (pivotMove (4 : Fin 5))
        (![0, 1, 2, 3, 4] : Fin 5 → ℚ) 0 0 := by
  rw [dk21Matrix_five_rat_zero_zero, oddPachnerMatrixSquare_five_rat_zero_zero]; norm_num
/-- Matrix-level inequality `dk21Matrix ≠ oddPachnerMatrixSquare` at `n = 5` over `ℚ`. -/
theorem dk21Matrix_ne_oddPachnerMatrixSquare_matrix_five_rat :
    dk21Matrix (by decide : 5 % 2 = 1) (pivotMove (4 : Fin 5)) Matrix.vandermondeDual25 ≠
      oddPachnerMatrixSquare (by decide : 5 % 2 = 1) (pivotMove (4 : Fin 5))
        (![0, 1, 2, 3, 4] : Fin 5 → ℚ) :=
  fun h ↦ dk21Matrix_ne_oddPachnerMatrixSquare_five_rat (congrFun (congrFun h 0) 0)
end FiveRatCounterexample

end Papers.arxiv_2407_07131
