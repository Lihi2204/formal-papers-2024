module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. I. Kostyukova, "Properties of the
   complementarity set for the cone of copositive matrices", arXiv:2404.17375 (v1),
   https://arxiv.org/abs/2404.17375v1, DOI: https://doi.org/10.1080/02331934.2024.2448312.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompletelyPositive
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Copositive
public import Papers.arxiv_2404_17375.StandardSimplex
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import Mathlib.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Complementarity Sets, Copositive and Completely Positive Cones, and Strict Complementarity

This module formalizes the foundational conic and complementarity structures from Sections 1 and 2
of O. I. Kostyukova, *Properties of the complementarity set for the cone of copositive matrices*
(`arXiv:2404.17375v1`):

1. **General complementarity set and Moreau manifold structure**: for any proper cone `K` in a
   complete real inner product space `E`, `complementaritySet K` is closed, congruent to
   `complementaritySet (ProperCone.innerDual K)` under coordinate swap, and globally homeomorphic
   to `E` via `moreauComplementarityHomeomorph K`, endowing `↥(complementaritySet K)` with
   `ChartedSpace E` and topological `IsManifold` structures (`n`-dimensional on
   `EuclideanSpace ℝ (Fin n)`).
2. **Vector support, $\ell_1$ norm, standard simplex, and symmetric matrix dimension**: `vecSupp`,
   `l1Norm`, `Optimization.piStdSimplex P` ($\ell_1$ characterization, support nonemptiness,
   radial normalization), `symmFrobeniusEquiv`, and
   `Module.finrank ℝ (Matrix.SymmFrobenius P) = |P| (|P| + 1) / 2`.
3. **Copositive and completely positive cones**: `copositiveCone P`, its `Matrix.IsCopositive` and
   `Optimization.piStdSimplex P` characterizations, inclusions
   `ProperCone.psdCone P ≤ copositiveCone P` and entrywise nonnegative cone inclusion, rank-one
   outer products `rankOneSymm t`, closedness of the conic hull of `cpGeneratorSet P`, `cpCone P`
   with finite-sum, `Matrix.IsCompletelyPositiveMatrix` bridge, and sharp Carathéodory
   `|P| (|P| + 1) / 2` representations, mutual inner duality between `copositiveCone P` and
   `cpCone P`, regularity (`IsSalient`, `IsSolid`, `IsRegular`), and exact topological interior
   characterization of `copositiveCone P` on `Optimization.piStdSimplex P`.
4. **Copositive complementarity, KKT zero-quadratic-form relations, and strict complementarity**:
   `copositiveComplementaritySet P`, nonnegativity and support-orthogonality of `X *ᵥ t` at
   quadratic zeroes `t ⬝ᵥ (X *ᵥ t) = 0`, positive-kernel upgrade from copositivity to positive
   semidefiniteness, primal and dual strict complementarity (`IsPrimalStrictlyComplementary`,
   `IsDualStrictlyComplementary`), and non-self-dual strictly complementary `Fin 2` witnesses.

## Main declarations

- `Papers.arxiv_2404_17375.complementaritySet`,
  `Papers.arxiv_2404_17375.image_swap_complementaritySet`,
  `Papers.arxiv_2404_17375.moreauComplementarityHomeomorph`,
  `Papers.arxiv_2404_17375.instChartedSpaceComplementaritySet`,
  `Papers.arxiv_2404_17375.instIsManifoldComplementaritySet`,
  `Papers.arxiv_2404_17375.isManifold_complementaritySet_euclidean`,
  `Papers.arxiv_2404_17375.complementaritySet_manifold_of_isRegular`.
- `Papers.arxiv_2404_17375.vecSupp`, `Papers.arxiv_2404_17375.l1Norm`,
  `Papers.arxiv_2404_17375.mem_piStdSimplex_iff_l1Norm`,
  `Papers.arxiv_2404_17375.exists_pos_smul_mem_piStdSimplex`,
  `Papers.arxiv_2404_17375.symmFrobeniusEquiv`,
  `Papers.arxiv_2404_17375.finrank_symmFrobenius_fin`,
  `Papers.arxiv_2404_17375.finrank_symmFrobenius`.
- `Papers.arxiv_2404_17375.copositiveCone`,
  `Papers.arxiv_2404_17375.mem_copositiveCone_iff_isCopositive`,
  `Papers.arxiv_2404_17375.mem_copositiveCone_iff_piStdSimplex`,
  `Papers.arxiv_2404_17375.psdCone_le_copositiveCone`,
  `Papers.arxiv_2404_17375.nonneg_entries_le_copositiveCone`,
  `Papers.arxiv_2404_17375.rankOneSymm`, `Papers.arxiv_2404_17375.cpGeneratorSet`,
  `Papers.arxiv_2404_17375.cpCone`,
  `Papers.arxiv_2404_17375.mem_cpCone_iff_exists_sum`,
  `Papers.arxiv_2404_17375.mem_cpCone_iff_isCompletelyPositiveMatrix`,
  `Papers.arxiv_2404_17375.mem_cpCone_iff_exists_fin_sum_piStdSimplex`,
  `Papers.arxiv_2404_17375.innerDual_copositiveCone`,
  `Papers.arxiv_2404_17375.innerDual_cpCone`,
  `Papers.arxiv_2404_17375.isRegular_copositiveCone`,
  `Papers.arxiv_2404_17375.isRegular_cpCone`,
  `Papers.arxiv_2404_17375.mem_interior_copositiveCone_iff`.
- `Papers.arxiv_2404_17375.copositiveComplementaritySet`,
  `Papers.arxiv_2404_17375.mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero`,
  `Papers.arxiv_2404_17375.mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_pos`,
  `Papers.arxiv_2404_17375.mem_psdCone_of_mem_copositiveCone_of_pos_quadForm_eq_zero`,
  `Papers.arxiv_2404_17375.IsPrimalStrictlyComplementary`,
  `Papers.arxiv_2404_17375.IsDualStrictlyComplementary`,
  `Papers.arxiv_2404_17375.exists_nonPSD_strictlyComplementary_fin_two`.

## Source correspondence

`Complement.tex`:
- Section 1 (`\label{S-1}`, lines 115–135): equation `(\ref{C})` (`complementaritySet`),
  swap congruence (`image_swap_complementaritySet`), Theorem 1.1 (`moreauComplementarityHomeomorph`,
  `instChartedSpaceComplementaritySet`, `instIsManifoldComplementaritySet`,
  `isManifold_complementaritySet_euclidean`, `complementaritySet_manifold_of_isRegular`),
  regularity and dimension $p(p+1)/2$ of $\mathcal{COP}(p)$ and $\mathcal{CP}(p)$ (lines 170, 180).
- Section 2 (`\label{S-2}`, lines 208–254): vector support and $\ell_1$ norm (`vecSupp`, `l1Norm`),
  simplex $T$ (`Optimization.piStdSimplex`), copositive cone $\mathcal{COP}(p)$ and unit-simplex
  characterization (`copositiveCone`, `mem_copositiveCone_iff_piStdSimplex`), completely positive
  cone $\mathcal{CP}(p)$ and mutual duality (`cpCone`, `innerDual_copositiveCone`,
  `innerDual_cpCone`), Definition 2.1 `(\ref{X-strict})`–`(\ref{U-strict})`
  (`IsPrimalStrictlyComplementary`, `IsDualStrictlyComplementary`), and complementarity set
  $\mathbb{C}(\mathcal{COP}(p))$ (`copositiveComplementaritySet`,
  `mem_copositiveComplementaritySet_iff`).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix ContDiff Manifold

namespace Papers.arxiv_2404_17375

/-! ### 1. General complementarity set and Moreau manifold structure -/

section GeneralComplementarity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The complementarity set $\mathbb{C}(K) = \{(x, s) \in E \times E : x \in K,\, s \in K^*,\,
\langle x, s \rangle = 0\}$ of a proper cone `K` in a complete real inner product space `E`. -/
def complementaritySet (K : ProperCone ℝ E) : Set (E × E) :=
  { z | z.1 ∈ K ∧ z.2 ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ z.1 z.2 = 0 }
/-- Definitional equality for `complementaritySet`. -/
lemma complementaritySet_def (K : ProperCone ℝ E) :
    complementaritySet K =
      { z | z.1 ∈ K ∧ z.2 ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ z.1 z.2 = 0 } := rfl
/-- Membership characterization for `complementaritySet K`. -/
@[simp, grind =] lemma mem_complementaritySet_iff {K : ProperCone ℝ E} {z : E × E} :
    z ∈ complementaritySet K ↔
      z.1 ∈ K ∧ z.2 ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ z.1 z.2 = 0 := .rfl
/-- Pairwise membership characterization for `complementaritySet K`. -/
lemma mk_mem_complementaritySet_iff {K : ProperCone ℝ E} {x s : E} :
    (x, s) ∈ complementaritySet K ↔
      x ∈ K ∧ s ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ x s = 0 := .rfl

/-- The origin `(0, 0)` always belongs to `complementaritySet K`. -/
theorem zero_mem_complementaritySet (K : ProperCone ℝ E) :
    (0, 0) ∈ complementaritySet K :=
  mk_mem_complementaritySet_iff.mpr
    ⟨K.zero_mem, (ProperCone.innerDual (K : Set E)).zero_mem, inner_zero_left 0⟩
/-- Every complementarity set `complementaritySet K` is nonempty. -/
theorem complementaritySet_nonempty (K : ProperCone ℝ E) : (complementaritySet K).Nonempty :=
  ⟨(0, 0), zero_mem_complementaritySet K⟩
/-- Canonical `Nonempty` instance on `↥(complementaritySet K)` witnessed by `(0, 0)`. -/
instance instNonemptyComplementaritySet (K : ProperCone ℝ E) :
    Nonempty ↥(complementaritySet K) :=
  ⟨⟨(0, 0), zero_mem_complementaritySet K⟩⟩

/-- Independent nonnegative scaling of the primal and dual coordinates preserves
`complementaritySet K`. -/
theorem smul_mem_complementaritySet {K : ProperCone ℝ E} {x s : E}
    (h : (x, s) ∈ complementaritySet K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • x, b • s) ∈ complementaritySet K := by
  refine mk_mem_complementaritySet_iff.mpr
    ⟨K.smul_mem h.1 ha, (ProperCone.innerDual (K : Set E)).smul_mem h.2.1 hb, ?_⟩
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h.2.2, mul_zero, mul_zero]

/-- `complementaritySet K` is a closed subset of `E × E`. -/
theorem isClosed_complementaritySet (K : ProperCone ℝ E) : IsClosed (complementaritySet K) :=
  (K.isClosed.preimage continuous_fst).inter <|
    ((ProperCone.innerDual (K : Set E)).isClosed.preimage continuous_snd).inter <|
      isClosed_eq (continuous_fst.inner continuous_snd) continuous_const

/-- Coordinate-swap equivalence between `complementaritySet K` and
`complementaritySet (ProperCone.innerDual (K : Set E))`. -/
theorem swap_mem_complementaritySet_iff {K : ProperCone ℝ E} {z : E × E} :
    z.swap ∈ complementaritySet K ↔
      z ∈ complementaritySet (ProperCone.innerDual (K : Set E)) := by
  rw [mem_complementaritySet_iff, mem_complementaritySet_iff, K.innerDual_innerDual]
  simp only [Prod.fst_swap, Prod.snd_swap, real_inner_comm z.2 z.1]; tauto

/-- Exchanging the primal and dual factors maps `complementaritySet K` onto
`complementaritySet (ProperCone.innerDual (K : Set E))`. -/
theorem image_swap_complementaritySet (K : ProperCone ℝ E) :
    Prod.swap '' complementaritySet K =
      complementaritySet (ProperCone.innerDual (K : Set E)) := by
  ext z
  refine ⟨?_, fun hz ↦ ⟨z.swap, swap_mem_complementaritySet_iff.mpr hz, Prod.swap_swap z⟩⟩
  rintro ⟨w, hw, rfl⟩; exact swap_mem_complementaritySet_iff.mp hw

/-- If `x` lies in `interior K` and `(x, s) ∈ complementaritySet K`, then `s = 0`. -/
theorem eq_zero_right_of_mem_interior_of_mem_complementaritySet {K : ProperCone ℝ E} {x s : E}
    (hx : x ∈ interior (K : Set E)) (hxs : (x, s) ∈ complementaritySet K) : s = 0 := by
  by_contra hs0
  exact (ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hx hxs.2.1 hs0).ne' hxs.2.2

/-- If `s` lies in `interior (ProperCone.innerDual K)` and `(x, s) ∈ complementaritySet K`, then
`x = 0`. -/
theorem eq_zero_left_of_mem_interior_innerDual_of_mem_complementaritySet {K : ProperCone ℝ E}
    {x s : E} (hs : s ∈ interior (ProperCone.innerDual (K : Set E) : Set E))
    (hxs : (x, s) ∈ complementaritySet K) : x = 0 :=
  eq_zero_right_of_mem_interior_of_mem_complementaritySet hs
    (swap_mem_complementaritySet_iff.mp (by simpa only [Prod.swap_prod_mk] using hxs))

/-- **Moreau complementarity homeomorphism**: `↥(complementaritySet K)` is globally homeomorphic
to the ambient Hilbert space `E` via `(x, s) ↦ x - s`, with continuous inverse
`u ↦ (K.proj u, -K.polar.proj u)`. -/
noncomputable def moreauComplementarityHomeomorph (K : ProperCone ℝ E) :
    ↥(complementaritySet K) ≃ₜ E where
  toFun z := z.1.1 - z.1.2
  invFun u := ⟨(K.proj u, -K.polar.proj u), mk_mem_complementaritySet_iff.mpr
    ⟨K.proj_mem u, ProperCone.mem_polar_iff_neg_mem_innerDual.mp (K.polar.proj_mem u),
      by rw [inner_neg_right, K.inner_proj_polar_proj u, neg_zero]⟩⟩
  left_inv := by
    rintro ⟨⟨x, s⟩, hxs⟩
    obtain ⟨hx, hs, horth⟩ := mk_mem_complementaritySet_iff.mp hxs
    dsimp only
    have hproj : x = K.proj (x - s) ∧ -s = K.polar.proj (x - s) :=
      K.eq_proj_and_polar_proj_iff.mpr
        ⟨hx, K.neg_mem_polar_iff_mem_innerDual.mpr hs,
          by rw [inner_neg_right, horth, neg_zero], sub_eq_add_neg x s⟩
    apply Subtype.ext; apply Prod.ext
    · exact hproj.1.symm
    · change -K.polar.proj (x - s) = s; rw [← hproj.2, neg_neg]
  right_inv u := by
    change K.proj u - -K.polar.proj u = u
    rw [sub_neg_eq_add]; exact K.add_polar_proj_eq_self u
  continuous_toFun :=
    (continuous_fst.comp continuous_subtype_val).sub (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    Continuous.subtype_mk (K.continuous_proj.prodMk K.polar.continuous_proj.neg) _

/-- Evaluation formula for `moreauComplementarityHomeomorph K`. -/
@[simp, grind =] lemma moreauComplementarityHomeomorph_apply (K : ProperCone ℝ E)
    (z : ↥(complementaritySet K)) : moreauComplementarityHomeomorph K z = z.1.1 - z.1.2 := rfl
/-- Underlying pair formula for `(moreauComplementarityHomeomorph K).symm`. -/
@[simp, grind =] lemma moreauComplementarityHomeomorph_symm_apply_coe (K : ProperCone ℝ E) (u : E) :
    ((moreauComplementarityHomeomorph K).symm u : E × E) = (K.proj u, -K.polar.proj u) := rfl
/-- First coordinate of `(moreauComplementarityHomeomorph K).symm u` is `K.proj u`. -/
@[simp] lemma moreauComplementarityHomeomorph_symm_fst (K : ProperCone ℝ E) (u : E) :
    ((moreauComplementarityHomeomorph K).symm u : E × E).1 = K.proj u := rfl
/-- Second coordinate of `(moreauComplementarityHomeomorph K).symm u` is `-K.polar.proj u`. -/
@[simp] lemma moreauComplementarityHomeomorph_symm_snd (K : ProperCone ℝ E) (u : E) :
    ((moreauComplementarityHomeomorph K).symm u : E × E).2 = -K.polar.proj u := rfl

/-- Global single-chart `ChartedSpace E` structure on `↥(complementaritySet K)` induced by
`moreauComplementarityHomeomorph K`. -/
noncomputable instance instChartedSpaceComplementaritySet (K : ProperCone ℝ E) :
    ChartedSpace E ↥(complementaritySet K) where
  atlas := {(moreauComplementarityHomeomorph K).toOpenPartialHomeomorph}
  chartAt _ := (moreauComplementarityHomeomorph K).toOpenPartialHomeomorph
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_singleton _

/-- Topological manifold (`C^0`) instance on `↥(complementaritySet K)` modeled on `E` without
boundary (`modelWithCornersSelf ℝ E`). -/
instance instIsManifoldComplementaritySet (K : ProperCone ℝ E) :
    IsManifold (modelWithCornersSelf ℝ E) 0 ↥(complementaritySet K) where
  compatible {e e'} he he' := by
    rw [mem_singleton_iff.mp he, mem_singleton_iff.mp he']
    exact symm_trans_mem_contDiffGroupoid _

/-- For every closed convex cone `K` in `EuclideanSpace ℝ (Fin n)`, `↥(complementaritySet K)` is
an `n`-dimensional topological manifold globally homeomorphic to `EuclideanSpace ℝ (Fin n)`. -/
theorem isManifold_complementaritySet_euclidean (n : ℕ)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) :
    IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) 0 ↥(complementaritySet K) ∧
      Nonempty (↥(complementaritySet K) ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
  ⟨inferInstance, ⟨moreauComplementarityHomeomorph K⟩, finrank_euclideanSpace_fin⟩

/-- For any regular (salient and solid) proper cone `K` in `EuclideanSpace ℝ (Fin n)`,
`↥(complementaritySet K)` is an `n`-dimensional topological manifold globally homeomorphic to
`EuclideanSpace ℝ (Fin n)`, its dual cone is likewise regular, and `complementaritySet K` contains
nontrivial primal-interior `(x, 0)` and dual-interior `(0, s)` slices on which the complementary
variable vanishes uniquely. -/
theorem complementaritySet_manifold_of_isRegular {n : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) (hK : K.IsRegular) :
    IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) 0 ↥(complementaritySet K) ∧
      Nonempty (↥(complementaritySet K) ≃ₜ EuclideanSpace ℝ (Fin n)) ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n ∧
      (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin n)))).IsRegular ∧
      (∃ x ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))),
        (x, 0) ∈ complementaritySet K ∧ ∀ s, (x, s) ∈ complementaritySet K → s = 0) ∧
      (∃ s ∈ interior (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin n))) : Set _),
        (0, s) ∈ complementaritySet K ∧ ∀ x, (x, s) ∈ complementaritySet K → x = 0) := by
  obtain ⟨x, hx⟩ := hK.isSolid
  obtain ⟨s, hs⟩ := ProperCone.isSolid_innerDual_iff_isSalient.mpr hK.isSalient
  have hx0 : (x, (0 : EuclideanSpace ℝ (Fin n))) ∈ complementaritySet K :=
    (mk_mem_complementaritySet_iff (K := K)).mpr
      ⟨interior_subset hx, zero_mem _, inner_zero_right x⟩
  have hs0 : ((0 : EuclideanSpace ℝ (Fin n)), s) ∈ complementaritySet K :=
    (mk_mem_complementaritySet_iff (K := K)).mpr ⟨zero_mem K, interior_subset hs, inner_zero_left s⟩
  exact ⟨inferInstance, ⟨moreauComplementarityHomeomorph K⟩, finrank_euclideanSpace_fin,
    ProperCone.isRegular_innerDual_iff.mpr hK,
    ⟨x, hx, hx0, fun y hy ↦ eq_zero_right_of_mem_interior_of_mem_complementaritySet hx hy⟩,
    ⟨s, hs, hs0,
      fun y hy ↦ eq_zero_left_of_mem_interior_innerDual_of_mem_complementaritySet hs hy⟩⟩

end GeneralComplementarity

/-! ### 2. Vector support, $\ell_1$ norm, unit simplex $T$, and dimension of $\mathbb{S}(P)$ -/

section SimplexAndSupport

/-- Support $\mathrm{supp}(t) = \{k \in P : t_k \neq 0\}$ of a vector `t : P → ℝ` on a finite
index type `P`. -/
noncomputable def vecSupp {P : Type*} [Fintype P] (t : P → ℝ) : Finset P :=
  let _ := Classical.propDecidable; Finset.univ.filter (fun k ↦ t k ≠ 0)
/-- Definitional filter formula for `vecSupp`. -/
lemma vecSupp_def {P : Type*} [Fintype P] (t : P → ℝ) :
    vecSupp t = (let _ := Classical.propDecidable; Finset.univ.filter (fun k ↦ t k ≠ 0)) := rfl
/-- Membership characterization for `vecSupp`: `k ∈ vecSupp t ↔ t k ≠ 0`. -/
@[simp, grind =] lemma mem_vecSupp_iff {P : Type*} [Fintype P] {t : P → ℝ} {k : P} :
    k ∈ vecSupp t ↔ t k ≠ 0 := by classical simp [vecSupp]
/-- Non-membership characterization for `vecSupp`: `k ∉ vecSupp t ↔ t k = 0`. -/
lemma notMem_vecSupp_iff {P : Type*} [Fintype P] {t : P → ℝ} {k : P} :
    k ∉ vecSupp t ↔ t k = 0 := by rw [mem_vecSupp_iff, not_not]
/-- The support of the zero vector is empty. -/
@[simp] lemma vecSupp_zero {P : Type*} [Fintype P] : vecSupp (0 : P → ℝ) = ∅ := by ext k; simp
/-- `vecSupp t` is empty if and only if `t = 0`. -/
@[simp] lemma vecSupp_eq_empty_iff {P : Type*} [Fintype P] {t : P → ℝ} :
    vecSupp t = ∅ ↔ t = 0 :=
  ⟨fun h ↦ funext fun k ↦ notMem_vecSupp_iff.mp (by simp [h]), fun h ↦ by simp [h]⟩
/-- `vecSupp t` is nonempty if and only if `t ≠ 0`. -/
lemma vecSupp_nonempty_iff {P : Type*} [Fintype P] {t : P → ℝ} :
    (vecSupp t).Nonempty ↔ t ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, vecSupp_eq_empty_iff]
/-- Nonzero scalar multiplication preserves `vecSupp`. -/
lemma vecSupp_smul_of_ne_zero {P : Type*} [Fintype P] {c : ℝ} (hc : c ≠ 0) (t : P → ℝ) :
    vecSupp (c • t) = vecSupp t := by ext k; simp [Pi.smul_apply, mul_eq_zero, hc]
/-- For a nonnegative vector `t`, `k ∈ vecSupp t` holds if and only if `0 < t k`. -/
lemma mem_vecSupp_iff_pos_of_nonneg {P : Type*} [Fintype P] {t : P → ℝ}
    (ht : ∀ k, 0 ≤ t k) {k : P} : k ∈ vecSupp t ↔ 0 < t k :=
  mem_vecSupp_iff.trans ⟨fun hne ↦ lt_of_le_of_ne (ht k) hne.symm, ne_of_gt⟩

/-- For nonnegative vectors `s, t : P → ℝ`, `(vecSupp (s + t) : Set P)` equals
`(vecSupp s : Set P) ∪ (vecSupp t : Set P)`. -/
theorem coe_vecSupp_add_of_nonneg {P : Type*} [Fintype P] {s t : P → ℝ}
    (hs : ∀ k, 0 ≤ s k) (ht : ∀ k, 0 ≤ t k) :
    (vecSupp (s + t) : Set P) = (vecSupp s : Set P) ∪ (vecSupp t : Set P) := by
  ext k
  have hst : ∀ j, 0 ≤ (s + t) j := fun j ↦ add_nonneg (hs j) (ht j)
  simp only [Finset.mem_coe, Set.mem_union, mem_vecSupp_iff_pos_of_nonneg hst,
    mem_vecSupp_iff_pos_of_nonneg hs, mem_vecSupp_iff_pos_of_nonneg ht, Pi.add_apply]
  refine ⟨fun hpos ↦ ?_, fun h ↦ h.elim (fun hsk ↦ add_pos_of_pos_of_nonneg hsk (ht k))
    (fun htk ↦ add_pos_of_nonneg_of_pos (hs k) htk)⟩
  by_contra! hle; linarith [hle.1, hle.2]

/-- Finset union formula for `vecSupp (s + t)` of nonnegative vectors `s, t`. -/
theorem vecSupp_add_of_nonneg {P : Type*} [Fintype P] [DecidableEq P] {s t : P → ℝ}
    (hs : ∀ k, 0 ≤ s k) (ht : ∀ k, 0 ≤ t k) :
    vecSupp (s + t) = vecSupp s ∪ vecSupp t :=
  Finset.coe_injective (by rw [Finset.coe_union, coe_vecSupp_add_of_nonneg hs ht])

/-- The $\ell_1$ norm $\lVert t \rVert_1 = \sum_{k \in P} |t_k|$ on `P → ℝ`. -/
def l1Norm {P : Type*} [Fintype P] (t : P → ℝ) : ℝ := ∑ k : P, |t k|
/-- Definitional formula for `l1Norm`. -/
lemma l1Norm_def {P : Type*} [Fintype P] (t : P → ℝ) : l1Norm t = ∑ k : P, |t k| := rfl
/-- `l1Norm` of the zero vector is `0`. -/
@[simp] lemma l1Norm_zero {P : Type*} [Fintype P] : l1Norm (0 : P → ℝ) = 0 := by simp [l1Norm]
/-- `l1Norm t` is always nonnegative. -/
theorem l1Norm_nonneg {P : Type*} [Fintype P] (t : P → ℝ) : 0 ≤ l1Norm t :=
  Finset.sum_nonneg fun k _ ↦ abs_nonneg (t k)
/-- `l1Norm t` vanishes if and only if `t = 0`. -/
@[simp] theorem l1Norm_eq_zero_iff {P : Type*} [Fintype P] {t : P → ℝ} :
    l1Norm t = 0 ↔ t = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ abs_nonneg (t k))]
  exact ⟨fun h ↦ funext fun k ↦ abs_eq_zero.mp (h k (Finset.mem_univ k)),
    fun h k _ ↦ by simp [h]⟩
/-- `0 < l1Norm t` holds if and only if `t ≠ 0`. -/
theorem l1Norm_pos_iff {P : Type*} [Fintype P] {t : P → ℝ} : 0 < l1Norm t ↔ t ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h,
    fun hne ↦ lt_of_le_of_ne (l1Norm_nonneg t) (Ne.symm (l1Norm_eq_zero_iff.not.mpr hne))⟩
/-- Absolute homogeneity of `l1Norm`: `l1Norm (c • t) = |c| * l1Norm t`. -/
theorem l1Norm_smul {P : Type*} [Fintype P] (c : ℝ) (t : P → ℝ) :
    l1Norm (c • t) = |c| * l1Norm t := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {P : Type*} [Fintype P] (s t : P → ℝ) :
    l1Norm (s + t) ≤ l1Norm s + l1Norm t := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_add_le (s k) (t k)
/-- On nonnegative vectors `t`, `l1Norm t` equals `∑ k, t k`. -/
theorem l1Norm_eq_sum_of_nonneg {P : Type*} [Fintype P] {t : P → ℝ} (ht : ∀ k, 0 ≤ t k) :
    l1Norm t = ∑ k : P, t k :=
  Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (ht k)
/-- `l1Norm : (P → ℝ) → ℝ` is continuous. -/
theorem continuous_l1Norm {P : Type*} [Fintype P] : Continuous (l1Norm (P := P)) :=
  continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).abs
/-- Bridge between coordinatewise nonnegativity on `P → ℝ` and `ProperCone.nonnegOrthant P` on
`EuclideanSpace ℝ P`. -/
theorem toLp_mem_nonnegOrthant_iff {P : Type*} {t : P → ℝ} :
    WithLp.toLp 2 t ∈ ProperCone.nonnegOrthant P ↔ ∀ k, 0 ≤ t k := .rfl

/-- Coordinatewise nonnegativity and unit-sum characterization of
`Optimization.piStdSimplex P`. -/
lemma mem_piStdSimplex_iff_nonneg_sum {P : Type*} [Fintype P] {t : P → ℝ} :
    t ∈ Optimization.piStdSimplex P ↔ (∀ k, 0 ≤ t k) ∧ ∑ k : P, t k = 1 :=
  Optimization.mem_piStdSimplex_iff

/-- Equivalent $\ell_1$-norm membership characterization for `Optimization.piStdSimplex P`:
`t ∈ Optimization.piStdSimplex P ↔ (∀ k, 0 ≤ t k) ∧ l1Norm t = 1`. -/
theorem mem_piStdSimplex_iff_l1Norm {P : Type*} [Fintype P] {t : P → ℝ} :
    t ∈ Optimization.piStdSimplex P ↔ (∀ k, 0 ≤ t k) ∧ l1Norm t = 1 :=
  mem_piStdSimplex_iff_nonneg_sum.trans
    ⟨fun ⟨ht, hsum⟩ ↦ ⟨ht, (l1Norm_eq_sum_of_nonneg ht).trans hsum⟩,
      fun ⟨ht, hl1⟩ ↦ ⟨ht, (l1Norm_eq_sum_of_nonneg ht).symm.trans hl1⟩⟩

/-- Every vector `t ∈ Optimization.piStdSimplex P` has nonempty support. -/
theorem vecSupp_nonempty_of_mem_piStdSimplex {P : Type*} [Fintype P] {t : P → ℝ}
    (ht : t ∈ Optimization.piStdSimplex P) : (vecSupp t).Nonempty :=
  vecSupp_nonempty_iff.mpr (Optimization.ne_zero_of_mem_piStdSimplex ht)

/-- Positive radial normalization onto `Optimization.piStdSimplex P`: every nonzero nonnegative
vector `t` writes as `s • u` with `0 < s` (`s = l1Norm t`) and
`u ∈ Optimization.piStdSimplex P`. -/
theorem exists_pos_smul_mem_piStdSimplex {P : Type*} [Fintype P] {t : P → ℝ}
    (ht : ∀ k, 0 ≤ t k) (hne : t ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∃ u ∈ Optimization.piStdSimplex P, t = s • u := by
  let s : ℝ := l1Norm t
  have hs_pos : 0 < s := l1Norm_pos_iff.mpr hne
  let u : P → ℝ := s⁻¹ • t
  have hu : u ∈ Optimization.piStdSimplex P := by
    refine mem_piStdSimplex_iff_nonneg_sum.mpr
      ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (ht k), ?_⟩
    simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← l1Norm_eq_sum_of_nonneg ht, s]
    exact inv_mul_cancel₀ hs_pos.ne'
  refine ⟨s, hs_pos, u, hu, funext fun k ↦ ?_⟩
  simp only [u, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hs_pos.ne']

/-- Canonical isometric equivalence reindexing `Matrix.SymmFrobenius Q` along `e : Q ≃ R`. -/
def symmFrobeniusEquiv {Q R : Type*} [Fintype Q] [Fintype R] (e : Q ≃ R) :
    Matrix.SymmFrobenius Q ≃ₗᵢ[ℝ] Matrix.SymmFrobenius R where
  toLinearEquiv :=
    { toFun := fun X ↦ Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e.symm e.symm)
        (by ext i j; simp [X.toMatrix_apply_comm])
      invFun := fun Y ↦ Matrix.SymmFrobenius.ofIsSymm (Y.toMatrix.submatrix e e)
        (by ext i j; simp [Y.toMatrix_apply_comm])
      map_add' := fun _ _ ↦ by ext i j; rfl
      map_smul' := fun _ _ ↦ by ext i j; rfl
      left_inv := fun X ↦ by ext i j; simp
      right_inv := fun Y ↦ by ext i j; simp }
  norm_map' := fun X ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.submatrix_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (e.symm.sum_comp fun i ↦ ∑ j : Q, X.toMatrix i j ^ 2)
    exact e.symm.sum_comp fun j ↦ X.toMatrix (e.symm i) j ^ 2

/-- Entry formula for `symmFrobeniusEquiv e X`. -/
@[simp] lemma symmFrobeniusEquiv_toMatrix_apply {Q R : Type*} [Fintype Q] [Fintype R] (e : Q ≃ R)
    (X : Matrix.SymmFrobenius Q) (i j : R) :
    (symmFrobeniusEquiv e X).toMatrix i j = X.toMatrix (e.symm i) (e.symm j) := rfl

/-- Entry formula for `(symmFrobeniusEquiv e).symm Y`. -/
@[simp] lemma symmFrobeniusEquiv_symm_toMatrix_apply {Q R : Type*} [Fintype Q] [Fintype R]
    (e : Q ≃ R) (Y : Matrix.SymmFrobenius R) (i j : Q) :
    ((symmFrobeniusEquiv e).symm Y).toMatrix i j = Y.toMatrix (e i) (e j) := rfl

/-- Dimension of `Matrix.SymmFrobenius (Fin p)` over `ℝ` is `p * (p + 1) / 2`. -/
theorem finrank_symmFrobenius_fin (p : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin p)) = p * (p + 1) / 2 :=
  (Matrix.SymmFrobenius.svecLinearEquiv p).finrank_eq.trans <|
    (Module.finrank_pi (R := ℝ)).trans (Matrix.card_upperTriIdx p)
/-- Dimension of `Matrix.SymmFrobenius P` over `ℝ` for any `[Fintype P]` is
`Fintype.card P * (Fintype.card P + 1) / 2`. -/
theorem finrank_symmFrobenius (P : Type*) [Fintype P] :
    Module.finrank ℝ (Matrix.SymmFrobenius P) = Fintype.card P * (Fintype.card P + 1) / 2 :=
  (symmFrobeniusEquiv (Fintype.equivFin P)).toLinearEquiv.finrank_eq.trans
    (finrank_symmFrobenius_fin (Fintype.card P))

/-- A map into `Matrix.SymmFrobenius P` (`[Fintype P]`) is continuous if and only if each matrix
entry coordinate is continuous. -/
theorem continuous_iff_continuous_toMatrix_apply {α P : Type*} [TopologicalSpace α] [Fintype P]
    {f : α → Matrix.SymmFrobenius P} :
    Continuous f ↔ ∀ i j : P, Continuous fun a ↦ (f a).toMatrix i j := by
  refine ⟨fun hf i j ↦ (Matrix.SymmFrobenius.continuous_toMatrix_apply i j).comp hf, fun h ↦ ?_⟩
  let e := ((symmFrobeniusEquiv (Fintype.equivFin P)).toLinearEquiv.trans
    (Matrix.SymmFrobenius.svecLinearEquiv (Fintype.card P))).toContinuousLinearEquiv
  rw [← e.toHomeomorph.comp_continuous_iff, continuous_pi_iff]
  intro u
  change Continuous fun a ↦
    if u.1.1 = u.1.2 then
      (f a).toMatrix ((Fintype.equivFin P).symm u.1.1) ((Fintype.equivFin P).symm u.1.2)
    else √2 * (f a).toMatrix ((Fintype.equivFin P).symm u.1.1) ((Fintype.equivFin P).symm u.1.2)
  split_ifs
  · exact h _ _
  · exact continuous_const.mul (h _ _)

end SimplexAndSupport

/-! ### 3. Copositive cone $\mathcal{COP}(P)$ -/

section CopositiveCone

/-- The cone $\mathcal{COP}(P) = \{D \in \mathbb{S}(P) : \forall t \in \mathbb{R}_+^P,\,
t^\top D t \ge 0\}$ of copositive symmetric matrices on a finite index type `P`. -/
noncomputable def copositiveCone (P : Type*) [Fintype P] :
    ProperCone ℝ (Matrix.SymmFrobenius P) where
  carrier := { D | ∀ t : P → ℝ, (∀ k, 0 ≤ t k) → 0 ≤ t ⬝ᵥ (D.toMatrix *ᵥ t) }
  add_mem' {A B} hA hB t ht := by
    change 0 ≤ t ⬝ᵥ ((A + B).toMatrix *ᵥ t)
    rw [map_add, Matrix.add_mulVec, dotProduct_add]; exact add_nonneg (hA t ht) (hB t ht)
  zero_mem' _ _ := by simp
  smul_mem' c {A} hA t ht := by
    change 0 ≤ t ⬝ᵥ (((c : ℝ) • A).toMatrix *ᵥ t)
    rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg c.2 (hA t ht)
  isClosed' := by
    have h_eq : { D : Matrix.SymmFrobenius P |
        ∀ t : P → ℝ, (∀ k, 0 ≤ t k) → 0 ≤ t ⬝ᵥ (D.toMatrix *ᵥ t) } =
        ⋂ (t : P → ℝ) (_ : ∀ k, 0 ≤ t k),
          { D : Matrix.SymmFrobenius P |
            0 ≤ inner ℝ D (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)) } := by
      ext D; simp [Matrix.SymmFrobenius.inner_outerSelf_right]
    rw [h_eq]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.inner continuous_const)

/-- Definitional carrier equality for `copositiveCone`. -/
lemma copositiveCone_def (P : Type*) [Fintype P] :
    (copositiveCone P : Set (Matrix.SymmFrobenius P)) =
      { D | ∀ t : P → ℝ, (∀ k, 0 ≤ t k) → 0 ≤ t ⬝ᵥ (D.toMatrix *ᵥ t) } := rfl
/-- Membership characterization for `copositiveCone P`. -/
@[simp, grind =] lemma mem_copositiveCone_iff {P : Type*} [Fintype P]
    {D : Matrix.SymmFrobenius P} :
    D ∈ copositiveCone P ↔ ∀ t : P → ℝ, (∀ k, 0 ≤ t k) → 0 ≤ t ⬝ᵥ (D.toMatrix *ᵥ t) := .rfl

/-- Bridge between `copositiveCone P` and `Matrix.IsCopositive`. -/
theorem mem_copositiveCone_iff_isCopositive {P : Type*} [Fintype P]
    {D : Matrix.SymmFrobenius P} :
    D ∈ copositiveCone P ↔ D.toMatrix.IsCopositive := Iff.rfl

/-- Equivalent characterization of `copositiveCone P` on `Optimization.piStdSimplex P` (holding
for all `[Fintype P]`, including empty `P`). -/
theorem mem_copositiveCone_iff_piStdSimplex {P : Type*} [Fintype P]
    {D : Matrix.SymmFrobenius P} :
    D ∈ copositiveCone P ↔
      ∀ t ∈ Optimization.piStdSimplex P, 0 ≤ t ⬝ᵥ (D.toMatrix *ᵥ t) := by
  refine ⟨fun hD t ht ↦ hD t ht.1, fun hD t ht ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | hne
  · simp
  · obtain ⟨s, hs_pos, u, hu, rfl⟩ := exists_pos_smul_mem_piStdSimplex ht hne
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonneg hs_pos.le (mul_nonneg hs_pos.le (hD u hu))

/-- Carrier of `copositiveCone P` expressed over `Optimization.piStdSimplex P`. -/
theorem copositiveCone_coe_eq_piStdSimplex (P : Type*) [Fintype P] :
    (copositiveCone P : Set (Matrix.SymmFrobenius P)) =
      { D | ∀ t ∈ Optimization.piStdSimplex P, 0 ≤ t ⬝ᵥ (D.toMatrix *ᵥ t) } := by
  ext D; exact mem_copositiveCone_iff_piStdSimplex

/-- Every positive semidefinite matrix belongs to `copositiveCone P`:
`ProperCone.psdCone P ≤ copositiveCone P`. -/
theorem psdCone_le_copositiveCone (P : Type*) [Fintype P] :
    ProperCone.psdCone P ≤ copositiveCone P :=
  fun _ hD t _ ↦ by simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg t

/-- Every symmetric matrix with nonnegative entries belongs to `copositiveCone P`. -/
theorem mem_copositiveCone_of_nonneg_entries {P : Type*} [Fintype P]
    {D : Matrix.SymmFrobenius P} (hD : ∀ i j, 0 ≤ D.toMatrix i j) :
    D ∈ copositiveCone P := fun t ht ↦ by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (ht i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hD i j) (ht j))

/-- The set of entrywise nonnegative symmetric matrices is contained in `copositiveCone P`. -/
theorem nonneg_entries_le_copositiveCone (P : Type*) [Fintype P] :
    { D : Matrix.SymmFrobenius P | ∀ i j, 0 ≤ D.toMatrix i j } ⊆
      (copositiveCone P : Set (Matrix.SymmFrobenius P)) :=
  fun _ hD ↦ mem_copositiveCone_of_nonneg_entries hD

/-- Diagonal entries of every matrix in `copositiveCone P` are nonnegative. -/
theorem diag_nonneg_of_mem_copositiveCone {P : Type*} [Fintype P]
    {D : Matrix.SymmFrobenius P} (hD : D ∈ copositiveCone P) (k : P) :
    0 ≤ D.toMatrix k k := by
  classical
  have h := hD (Pi.single k 1) fun j ↦ by rcases eq_or_ne j k with rfl | hjk <;> simp [*]
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- `copositiveCone P` is salient (`D ∈ copositiveCone P` and `-D ∈ copositiveCone P` imply
`D = 0`). -/
theorem isSalient_copositiveCone (P : Type*) [Fintype P] : (copositiveCone P).IsSalient := by
  classical
  intro D hD hnD
  have hzero : ∀ t : P → ℝ, (∀ k, 0 ≤ t k) → t ⬝ᵥ (D.toMatrix *ᵥ t) = 0 := fun t ht ↦ by
    have h₁ := hD t ht
    have h₂ := hnD t ht
    rw [map_neg, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] at h₂; linarith
  have hdiag : ∀ i : P, D.toMatrix i i = 0 := fun i ↦ by
    have hi := hzero (Pi.single i (1 : ℝ)) fun k ↦ by
      rcases eq_or_ne k i with rfl | hki <;> simp [*]
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hi
  ext i j; rw [map_zero, Matrix.zero_apply]
  rcases eq_or_ne i j with rfl | hij
  · exact hdiag i
  · let t : P → ℝ := Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)
    have ht : ∀ k, 0 ≤ t k := fun k ↦ add_nonneg
      (by rcases eq_or_ne k i with rfl | hki <;> simp [*])
      (by rcases eq_or_ne k j with rfl | hkj <;> simp [*])
    have hij0 := hzero t ht
    have hexp : t ⬝ᵥ (D.toMatrix *ᵥ t) =
        D.toMatrix i i + 2 * D.toMatrix i j + D.toMatrix j j := by
      simp only [t, Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct,
        one_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
      rw [D.toMatrix_apply_comm j i]; ring
    rw [hexp, hdiag i, hdiag j] at hij0; linarith

/-- `copositiveCone P` is solid (has nonempty topological interior). -/
theorem isSolid_copositiveCone (P : Type*) [Fintype P] : (copositiveCone P).IsSolid :=
  (ProperCone.isSolid_psdCone P).mono (psdCone_le_copositiveCone P)
/-- `copositiveCone P` is regular (both salient and solid). -/
theorem isRegular_copositiveCone (P : Type*) [Fintype P] : (copositiveCone P).IsRegular :=
  ⟨isSalient_copositiveCone P, isSolid_copositiveCone P⟩

end CopositiveCone

/-! ### 4. Completely positive cone $\mathcal{CP}(P)$, duality, factorizations, and interior -/

section CompletelyPositiveCone

private lemma toMatrix_sum {ι P : Type*} (s : Finset ι) (f : ι → Matrix.SymmFrobenius P) :
    (∑ i ∈ s, f i).toMatrix = ∑ i ∈ s, (f i).toMatrix :=
  map_sum Matrix.SymmFrobenius.toMatrix f s

/-- Rank-one symmetric outer product $t t^\top \in \mathbb{S}(P)$ of `t : P → ℝ`. -/
def rankOneSymm {P : Type*} (t : P → ℝ) : Matrix.SymmFrobenius P :=
  Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t)
/-- Definitional equality for `rankOneSymm`. -/
lemma rankOneSymm_def {P : Type*} (t : P → ℝ) :
    rankOneSymm t = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t) := rfl
/-- Underlying matrix of `rankOneSymm t` is `Matrix.vecMulVec t t`. -/
theorem toMatrix_rankOneSymm {P : Type*} (t : P → ℝ) :
    (rankOneSymm t).toMatrix = Matrix.vecMulVec t t := rfl
/-- Entry `(i, j)` of `(rankOneSymm t).toMatrix` equals `t i * t j`. -/
@[simp, grind =] lemma toMatrix_rankOneSymm_apply {P : Type*} (t : P → ℝ) (i j : P) :
    (rankOneSymm t).toMatrix i j = t i * t j := rfl
/-- `rankOneSymm 0` is `0`. -/
@[simp] lemma rankOneSymm_zero {P : Type*} : rankOneSymm (0 : P → ℝ) = 0 :=
  Matrix.SymmFrobenius.outerSelf_zero
/-- `rankOneSymm (-t)` equals `rankOneSymm t`. -/
@[simp] lemma rankOneSymm_neg {P : Type*} (t : P → ℝ) : rankOneSymm (-t) = rankOneSymm t :=
  Matrix.SymmFrobenius.outerSelf_neg (WithLp.toLp 2 t)
/-- Scaling `t` by `r : ℝ` scales `rankOneSymm t` by `r ^ 2`. -/
theorem rankOneSymm_smul {P : Type*} (r : ℝ) (t : P → ℝ) :
    rankOneSymm (r • t) = (r ^ 2) • rankOneSymm t :=
  Matrix.SymmFrobenius.outerSelf_smul r (WithLp.toLp 2 t)
/-- `rankOneSymm t` vanishes if and only if `t = 0`. -/
@[simp] theorem rankOneSymm_eq_zero_iff {P : Type*} {t : P → ℝ} : rankOneSymm t = 0 ↔ t = 0 := by
  rw [rankOneSymm_def, Matrix.SymmFrobenius.outerSelf_eq_zero_iff]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩
/-- Left Frobenius inner product with `rankOneSymm t` evaluates `t ⬝ᵥ (X.toMatrix *ᵥ t)`. -/
@[simp] theorem inner_rankOneSymm_left {P : Type*} [Fintype P] (t : P → ℝ)
    (X : Matrix.SymmFrobenius P) : inner ℝ (rankOneSymm t) X = t ⬝ᵥ (X.toMatrix *ᵥ t) :=
  Matrix.SymmFrobenius.inner_outerSelf_left (WithLp.toLp 2 t) X
/-- Right Frobenius inner product with `rankOneSymm t` evaluates `t ⬝ᵥ (X.toMatrix *ᵥ t)`. -/
@[simp] theorem inner_rankOneSymm_right {P : Type*} [Fintype P] (X : Matrix.SymmFrobenius P)
    (t : P → ℝ) : inner ℝ X (rankOneSymm t) = t ⬝ᵥ (X.toMatrix *ᵥ t) :=
  Matrix.SymmFrobenius.inner_outerSelf_right X (WithLp.toLp 2 t)
/-- Trace of `(rankOneSymm t).toMatrix` equals `t ⬝ᵥ t`. -/
theorem trace_toMatrix_rankOneSymm {P : Type*} [Fintype P] (t : P → ℝ) :
    (rankOneSymm t).toMatrix.trace = t ⬝ᵥ t := by simp [Matrix.trace, dotProduct]
/-- Continuity of `rankOneSymm : (P → ℝ) → Matrix.SymmFrobenius P` for finite `P`. -/
theorem continuous_rankOneSymm {P : Type*} [Fintype P] : Continuous (rankOneSymm (P := P)) :=
  continuous_iff_continuous_toMatrix_apply.mpr fun i j ↦
    (continuous_apply i).mul (continuous_apply j)

/-- Generating set `{ t tᵀ | t ≥ 0 }` of nonnegative rank-one symmetric outer products in
`Matrix.SymmFrobenius P`. -/
def cpGeneratorSet (P : Type*) : Set (Matrix.SymmFrobenius P) :=
  { U | ∃ t : P → ℝ, (∀ k, 0 ≤ t k) ∧ U = rankOneSymm t }
/-- Definitional equality for `cpGeneratorSet`. -/
lemma cpGeneratorSet_def (P : Type*) :
    cpGeneratorSet P = { U | ∃ t : P → ℝ, (∀ k, 0 ≤ t k) ∧ U = rankOneSymm t } := rfl
/-- Membership characterization for `cpGeneratorSet P`. -/
@[simp, grind =] lemma mem_cpGeneratorSet_iff {P : Type*} {U : Matrix.SymmFrobenius P} :
    U ∈ cpGeneratorSet P ↔ ∃ t : P → ℝ, (∀ k, 0 ≤ t k) ∧ U = rankOneSymm t := .rfl

private lemma hull_cpGeneratorSet_eq_ray_convexHull_piStdSimplex (P : Type*) [Fintype P]
    [Nonempty P] :
    (PointedCone.hull ℝ (cpGeneratorSet P) : Set (Matrix.SymmFrobenius P)) =
      { Z | ∃ r : ℝ, 0 ≤ r ∧
        ∃ Y ∈ convexHull ℝ (rankOneSymm '' Optimization.piStdSimplex P), Z = r • Y } := by
  let B : Set (Matrix.SymmFrobenius P) := rankOneSymm '' Optimization.piStdSimplex P
  let C : Set (Matrix.SymmFrobenius P) := convexHull ℝ B
  let S : Set (Matrix.SymmFrobenius P) := { Z | ∃ r : ℝ, 0 ≤ r ∧ ∃ Y ∈ C, Z = r • Y }
  obtain ⟨u₀, hu₀⟩ := Optimization.nonempty_piStdSimplex (ι := P)
  have hY₀ : rankOneSymm u₀ ∈ C := subset_convexHull ℝ B ⟨u₀, hu₀, rfl⟩
  have h0S : (0 : Matrix.SymmFrobenius P) ∈ S := ⟨0, le_rfl, rankOneSymm u₀, hY₀, by simp⟩
  let Scone : PointedCone ℝ (Matrix.SymmFrobenius P) :=
    PointedCone.ofConeComb S ⟨0, h0S⟩ (by
      rintro _ ⟨r₁, hr₁, Y₁, hY₁, rfl⟩ _ ⟨r₂, hr₂, Y₂, hY₂, rfl⟩ a ha b hb
      rw [smul_smul, smul_smul]
      set c₁ : ℝ := a * r₁; set c₂ : ℝ := b * r₂
      have hc₁ : 0 ≤ c₁ := mul_nonneg ha hr₁
      have hc₂ : 0 ≤ c₂ := mul_nonneg hb hr₂
      rcases eq_or_lt_of_le (add_nonneg hc₁ hc₂) with hsum0 | hsum_pos
      · have hc₁0 : c₁ = 0 := by linarith
        have hc₂0 : c₂ = 0 := by linarith
        rw [hc₁0, hc₂0, zero_smul, zero_smul, add_zero]; exact h0S
      · refine ⟨c₁ + c₂, hsum_pos.le, (c₁ / (c₁ + c₂)) • Y₁ + (c₂ / (c₁ + c₂)) • Y₂, ?_, ?_⟩
        · exact (convex_convexHull ℝ B) hY₁ hY₂ (div_nonneg hc₁ hsum_pos.le)
            (div_nonneg hc₂ hsum_pos.le) (by rw [← add_div, div_self hsum_pos.ne'])
        · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
            mul_div_cancel₀ _ hsum_pos.ne'])
  refine Subset.antisymm (Submodule.span_le (p := Scone).mpr ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_ne t 0 with rfl | hne
    · rw [rankOneSymm_zero]; exact h0S
    · obtain ⟨s, _, u, hu, rfl⟩ := exists_pos_smul_mem_piStdSimplex ht hne
      exact ⟨s ^ 2, sq_nonneg s, rankOneSymm u, subset_convexHull ℝ B ⟨u, hu, rfl⟩,
        rankOneSymm_smul s u⟩
  · rintro _ ⟨r, hr, Y, hY, rfl⟩
    have hB_sub : B ⊆ (PointedCone.hull ℝ (cpGeneratorSet P) : Set _) := by
      rintro _ ⟨u, hu, rfl⟩; exact PointedCone.subset_hull ⟨u, hu.1, rfl⟩
    exact (PointedCone.hull ℝ (cpGeneratorSet P)).smul_mem hr
      (convexHull_min hB_sub (PointedCone.hull ℝ (cpGeneratorSet P)).convex hY)

/-- The pointed conic hull `PointedCone.hull ℝ (cpGeneratorSet P)` of nonnegative rank-one outer
products is closed in `Matrix.SymmFrobenius P`. -/
theorem isClosed_hull_cpGeneratorSet (P : Type*) [Fintype P] :
    IsClosed (PointedCone.hull ℝ (cpGeneratorSet P) : Set (Matrix.SymmFrobenius P)) := by
  classical
  by_cases hne : Nonempty P
  · rw [hull_cpGeneratorSet_eq_ray_convexHull_piStdSimplex P]
    let B : Set (Matrix.SymmFrobenius P) := rankOneSymm '' Optimization.piStdSimplex P
    let C : Set (Matrix.SymmFrobenius P) := convexHull ℝ B
    have hC_comp : IsCompact C :=
      ((Optimization.isCompact_piStdSimplex (ι := P)).image continuous_rankOneSymm).convexHull
    let oneSymm : Matrix.SymmFrobenius P := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
    have hpos : (0 : ℝ) < (Fintype.card P : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hC_lb : ∀ Y ∈ C, (Fintype.card P : ℝ)⁻¹ ≤ inner ℝ oneSymm Y := by
      have hB_lb : B ⊆ { Y : Matrix.SymmFrobenius P |
          (Fintype.card P : ℝ)⁻¹ ≤ inner ℝ oneSymm Y } := by
        rintro _ ⟨u, hu, rfl⟩
        change (Fintype.card P : ℝ)⁻¹ ≤ inner ℝ oneSymm (rankOneSymm u)
        rw [inner_rankOneSymm_right, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mulVec]
        exact Optimization.inv_card_le_dotProduct_self_of_mem_piStdSimplex hu
      have hconv_half : Convex ℝ { Y : Matrix.SymmFrobenius P |
          (Fintype.card P : ℝ)⁻¹ ≤ inner ℝ oneSymm Y } := by
        rintro X hX Y hY a b ha hb hab
        change (Fintype.card P : ℝ)⁻¹ ≤ inner ℝ oneSymm (a • X + b • Y)
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc (Fintype.card P : ℝ)⁻¹
          _ = a * (Fintype.card P : ℝ)⁻¹ + b * (Fintype.card P : ℝ)⁻¹ := by
              rw [← add_mul, hab, one_mul]
          _ ≤ a * inner ℝ oneSymm X + b * inner ℝ oneSymm Y :=
              add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)
      exact fun Y hY ↦ convexHull_min hB_lb hconv_half hY
    refine IsSeqClosed.isClosed fun seq X hseq hlim ↦ ?_
    choose r hr Y hYC hseq_eq using hseq
    obtain ⟨Y_star, hY_star, φ, hφ_mono, hY_lim⟩ := hC_comp.tendsto_subseq hYC
    have htr_pos : 0 < inner ℝ oneSymm Y_star := hpos.trans_le (hC_lb Y_star hY_star)
    have h_num : Tendsto (fun k ↦ inner ℝ oneSymm (seq (φ k))) atTop (𝓝 (inner ℝ oneSymm X)) :=
      ((continuous_const.inner continuous_id).tendsto X).comp (hlim.comp hφ_mono.tendsto_atTop)
    have h_den : Tendsto (fun k ↦ inner ℝ oneSymm (Y (φ k))) atTop
        (𝓝 (inner ℝ oneSymm Y_star)) :=
      ((continuous_const.inner continuous_id).tendsto Y_star).comp hY_lim
    have hr_eq : ∀ k, r (φ k) = inner ℝ oneSymm (seq (φ k)) / inner ℝ oneSymm (Y (φ k)) := by
      intro k
      have hyk_pos : 0 < inner ℝ oneSymm (Y (φ k)) := hpos.trans_le (hC_lb _ (hYC (φ k)))
      rw [hseq_eq (φ k), inner_smul_right, mul_div_cancel_right₀ _ hyk_pos.ne']
    set r_star : ℝ := inner ℝ oneSymm X / inner ℝ oneSymm Y_star
    have hr_lim : Tendsto (fun k ↦ r (φ k)) atTop (𝓝 r_star) := by
      simp_rw [hr_eq]; exact h_num.div h_den htr_pos.ne'
    have hr_nonneg : 0 ≤ r_star := ge_of_tendsto' hr_lim fun k ↦ hr (φ k)
    have hX_lim : Tendsto (fun k ↦ seq (φ k)) atTop (𝓝 (r_star • Y_star)) := by
      rw [show (fun k ↦ seq (φ k)) = fun k ↦ r (φ k) • Y (φ k) from funext fun k ↦ hseq_eq (φ k)]
      exact hr_lim.smul hY_lim
    exact ⟨r_star, hr_nonneg, Y_star, hY_star,
      tendsto_nhds_unique (hlim.comp hφ_mono.tendsto_atTop) hX_lim⟩
  · have _ : IsEmpty P := not_nonempty_iff.mp hne
    have h_univ : (PointedCone.hull ℝ (cpGeneratorSet P) : Set (Matrix.SymmFrobenius P)) =
        Set.univ :=
      Set.eq_univ_of_forall fun X ↦ by
        rw [Subsingleton.elim X 0]; exact (PointedCone.hull ℝ (cpGeneratorSet P)).zero_mem
    rw [h_univ]; exact isClosed_univ

/-- The cone $\mathcal{CP}(P) = \mathrm{cone}\{t t^\top : t \in \mathbb{R}_+^P\}$ of completely
positive symmetric matrices on a finite index type `P`, packaged directly as a `ProperCone`. -/
noncomputable def cpCone (P : Type*) [Fintype P] : ProperCone ℝ (Matrix.SymmFrobenius P) where
  toSubmodule := PointedCone.hull ℝ (cpGeneratorSet P)
  isClosed' := isClosed_hull_cpGeneratorSet P
/-- Definitional equality for `(cpCone P).toPointedCone`. -/
lemma cpCone_def (P : Type*) [Fintype P] :
    (cpCone P).toPointedCone = PointedCone.hull ℝ (cpGeneratorSet P) := rfl
/-- Carrier of `cpCone P` equals the carrier of `PointedCone.hull ℝ (cpGeneratorSet P)`. -/
theorem coe_cpCone_eq_hull (P : Type*) [Fintype P] :
    (cpCone P : Set (Matrix.SymmFrobenius P)) =
      (PointedCone.hull ℝ (cpGeneratorSet P) : Set (Matrix.SymmFrobenius P)) := rfl

/-- Every completely positive matrix is positive semidefinite:
`cpCone P ≤ ProperCone.psdCone P`. -/
theorem cpCone_le_psdCone (P : Type*) [Fintype P] : cpCone P ≤ ProperCone.psdCone P := by
  change (cpCone P).toPointedCone ≤ (ProperCone.psdCone P).toPointedCone
  rw [cpCone_def]
  exact Submodule.span_le.mpr fun _ ⟨t, _, h⟩ ↦
    h ▸ ProperCone.outerSelf_mem_psdCone (WithLp.toLp 2 t)

/-- Every completely positive matrix is copositive: `cpCone P ≤ copositiveCone P`. -/
theorem cpCone_le_copositiveCone (P : Type*) [Fintype P] : cpCone P ≤ copositiveCone P :=
  (cpCone_le_psdCone P).trans (psdCone_le_copositiveCone P)

section CpConeProperties
variable {P : Type*} [Fintype P]

/-- Every nonnegative rank-one outer product `rankOneSymm t` (`t ≥ 0`) belongs to `cpCone P`. -/
theorem rankOneSymm_mem_cpCone {t : P → ℝ} (ht : ∀ k, 0 ≤ t k) : rankOneSymm t ∈ cpCone P :=
  PointedCone.subset_hull ⟨t, ht, rfl⟩

/-- Every entry of a completely positive matrix `U ∈ cpCone P` is nonnegative. -/
theorem toMatrix_apply_nonneg_of_mem_cpCone {U : Matrix.SymmFrobenius P}
    (hU : U ∈ cpCone P) (i j : P) : 0 ≤ U.toMatrix i j := by
  let N : PointedCone ℝ (Matrix.SymmFrobenius P) :=
    PointedCone.ofConeComb { W | ∀ k l : P, 0 ≤ W.toMatrix k l } ⟨0, fun _ _ ↦ by simp⟩
      (fun X hX Y hY a ha b hb k l ↦ by
        simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hX k l)) (mul_nonneg hb (hY k l)))
  have hle : (cpCone P).toPointedCone ≤ N := by
    rw [cpCone_def]
    exact Submodule.span_le.mpr fun _ ⟨t, ht, h⟩ k l ↦ h ▸ mul_nonneg (ht k) (ht l)
  exact hle hU i j

/-- Finite rank-one sum characterization of `cpCone P`: `U ∈ cpCone P` iff `U` is a finite sum
`∑ j : Fin m, rankOneSymm (t j)` with `t j ≥ 0`. -/
theorem mem_cpCone_iff_exists_sum {U : Matrix.SymmFrobenius P} :
    U ∈ cpCone P ↔
      ∃ (m : ℕ) (t : Fin m → P → ℝ), (∀ j k, 0 ≤ t j k) ∧ U = ∑ j : Fin m, rankOneSymm (t j) := by
  refine ⟨fun hU ↦ ?_, fun ⟨m, t, ht, h⟩ ↦
    h ▸ Submodule.sum_mem (cpCone P).toPointedCone fun j _ ↦ rankOneSymm_mem_cpCone (ht j)⟩
  let S : PointedCone ℝ (Matrix.SymmFrobenius P) :=
    PointedCone.ofConeComb
      { W | ∃ (m : ℕ) (t : Fin m → P → ℝ),
          (∀ j k, 0 ≤ t j k) ∧ W = ∑ j : Fin m, rankOneSymm (t j) }
      ⟨0, 0, Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩
      (by
        rintro _ ⟨m₁, t₁, ht₁, rfl⟩ _ ⟨m₂, t₂, ht₂, rfl⟩ a ha b hb
        let t : Fin (m₁ + m₂) → P → ℝ :=
          Fin.addCases (fun j ↦ √a • t₁ j) (fun j ↦ √b • t₂ j)
        refine ⟨m₁ + m₂, t, ?_, ?_⟩
        · intro j k
          refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
          · simp only [t, Fin.addCases_left, Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (Real.sqrt_nonneg a) (ht₁ i k)
          · simp only [t, Fin.addCases_right, Pi.smul_apply, smul_eq_mul]
            exact mul_nonneg (Real.sqrt_nonneg b) (ht₂ i k)
        · rw [Fin.sum_univ_add]
          simp only [t, Fin.addCases_left, Fin.addCases_right, rankOneSymm_smul,
            Real.sq_sqrt ha, Real.sq_sqrt hb, ← Finset.smul_sum])
  have hle : (cpCone P).toPointedCone ≤ S := by
    rw [cpCone_def]
    exact Submodule.span_le.mpr fun _ ⟨t, ht, h⟩ ↦ ⟨1, fun _ ↦ t, fun _ k ↦ ht k, by simp [h]⟩
  exact hle hU

/-- Bridge between `cpCone P` and `Matrix.IsCompletelyPositiveMatrix`. -/
theorem mem_cpCone_iff_isCompletelyPositiveMatrix {U : Matrix.SymmFrobenius P} :
    U ∈ cpCone P ↔ U.toMatrix.IsCompletelyPositiveMatrix := by
  rw [mem_cpCone_iff_exists_sum, Matrix.isCompletelyPositiveMatrix_iff_sum_vecMulVec]
  exact ⟨fun ⟨m, t, ht, hU⟩ ↦ ⟨m, t, ht, by simp [hU, toMatrix_rankOneSymm]⟩,
    fun ⟨m, t, ht, hfac⟩ ↦ ⟨m, t, ht, Matrix.SymmFrobenius.toMatrix_injective (by
      simp [hfac, toMatrix_rankOneSymm])⟩⟩

/-- **Sharp conic Carathéodory theorem for `cpCone P`**: for `[Nonempty P]`, every `U ∈ cpCone P`
decomposes as `∑ j : Fin (Fintype.card P * (Fintype.card P + 1) / 2), α j • rankOneSymm (u j)`
with `0 ≤ α j` and `u j ∈ Optimization.piStdSimplex P`. -/
theorem mem_cpCone_iff_exists_fin_sum_piStdSimplex [Nonempty P] {U : Matrix.SymmFrobenius P} :
    U ∈ cpCone P ↔
      ∃ (α : Fin (Fintype.card P * (Fintype.card P + 1) / 2) → ℝ)
        (u : Fin (Fintype.card P * (Fintype.card P + 1) / 2) → P → ℝ),
        (∀ j, 0 ≤ α j) ∧ (∀ j, u j ∈ Optimization.piStdSimplex P) ∧
          U = ∑ j, α j • rankOneSymm (u j) := by
  let pStar : ℕ := Fintype.card P * (Fintype.card P + 1) / 2
  refine ⟨fun hU ↦ ?_, fun ⟨α, u, hα, hu, h⟩ ↦ h ▸
    Submodule.sum_mem (cpCone P).toPointedCone fun j _ ↦
      (cpCone P).smul_mem (rankOneSymm_mem_cpCone (hu j).1) (hα j)⟩
  change U ∈ (PointedCone.hull ℝ (cpGeneratorSet P) : Set _) at hU
  rw [hull_cpGeneratorSet_eq_ray_convexHull_piStdSimplex P] at hU
  obtain ⟨r, hr, Y, hY, rfl⟩ := hU
  obtain ⟨ι, _, z, w, hzs, hz_aff, hw_pos, hw_sum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hY
  have _ : Nonempty ι := by by_contra h; simp [not_nonempty_iff.mp h] at hw_sum
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let Jall : Matrix.SymmFrobenius P := rankOneSymm (1 : P → ℝ)
  let L : Matrix.SymmFrobenius P →ₗ[ℝ] ℝ := innerₗ (Matrix.SymmFrobenius P) Jall
  have hLz : ∀ i : ι, L (z i) = 1 := fun i ↦ by
    obtain ⟨v, hv, hzv⟩ := hzs (mem_range_self i)
    change inner ℝ (rankOneSymm 1) (z i) = 1
    rw [← hzv, inner_rankOneSymm_right]
    simp only [dotProduct, Matrix.mulVec, toMatrix_rankOneSymm_apply, Pi.one_apply, one_mul,
      hv.2, mul_one]
  have hvspan : vectorSpan ℝ (Set.range z) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change L (z i - z j) = 0; rw [map_sub, hLz i, hLz j, sub_self]
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have hJeq0 : Jall = 0 :=
      inner_self_eq_zero.mp (htop ▸ Submodule.mem_top : Jall ∈ LinearMap.ker L)
    obtain ⟨k₀⟩ := ‹Nonempty P›
    exact one_ne_zero (congrFun (rankOneSymm_eq_zero_iff.mp hJeq0) k₀)
  have hker_lt : Module.finrank ℝ (LinearMap.ker L) < pStar := by
    have hfr : Module.finrank ℝ (Matrix.SymmFrobenius P) = pStar := finrank_symmFrobenius P
    rw [← hfr]; exact Submodule.finrank_lt hker_ne_top
  have hcard : Fintype.card ι ≤ Fintype.card (Fin pStar) := by
    rw [Fintype.card_fin]
    exact hz_aff.card_le_finrank_succ.trans
      ((Nat.add_le_add_right (Submodule.finrank_mono hvspan) 1).trans hker_lt)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  choose v hv_mem hv_eq using fun i : ι ↦ hzs (mem_range_self i)
  classical
  refine ⟨fun j ↦ r * Function.extend g w (0 : Fin pStar → ℝ) j,
    Function.extend g v (fun _ ↦ v i₀), ?_, ?_, ?_⟩
  · intro j; dsimp only
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact mul_nonneg hr (hw_pos i).le
    · rw [Function.extend_apply' _ _ _ hj]; simp
  · intro j
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact hv_mem i
    · rw [Function.extend_apply' _ _ _ hj]; exact hv_mem i₀
  · rw [Finset.smul_sum]
    exact Fintype.sum_of_injective g g.injective
      (fun i ↦ r • (w i • z i))
      (fun j ↦ (r * Function.extend g w (0 : Fin pStar → ℝ) j) •
        rankOneSymm (Function.extend g v (fun _ ↦ v i₀) j))
      (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin pStar → ℝ) j hj])
      (fun i ↦ by simp [g.injective.extend_apply, hv_eq i, smul_smul])

/-- Specialization of the sharp Carathéodory decomposition of `cpCone (Fin p)` indexed by
`Matrix.UpperTriIdx p` (`p ≥ 1`). -/
theorem mem_cpCone_fin_iff_exists_upperTriIdx_sum_piStdSimplex {p : ℕ} [NeZero p]
    {U : Matrix.SymmFrobenius (Fin p)} :
    U ∈ cpCone (Fin p) ↔
      ∃ (α : Matrix.UpperTriIdx p → ℝ) (u : Matrix.UpperTriIdx p → Fin p → ℝ),
        (∀ j, 0 ≤ α j) ∧ (∀ j, u j ∈ Optimization.piStdSimplex (Fin p)) ∧
          U = ∑ j, α j • rankOneSymm (u j) := by
  rw [mem_cpCone_iff_exists_fin_sum_piStdSimplex]
  have hcard : Fintype.card (Matrix.UpperTriIdx p) =
      Fintype.card (Fin p) * (Fintype.card (Fin p) + 1) / 2 := by
    rw [Fintype.card_fin, Matrix.card_upperTriIdx]
  let e : Matrix.UpperTriIdx p ≃ Fin (Fintype.card (Fin p) * (Fintype.card (Fin p) + 1) / 2) :=
    (Fintype.equivFin (Matrix.UpperTriIdx p)).trans (finCongr hcard)
  exact ⟨fun ⟨α, u, hα, hu, hU⟩ ↦ ⟨α ∘ e, u ∘ e, fun j ↦ hα (e j), fun j ↦ hu (e j),
      hU.trans (Equiv.sum_comp e fun k ↦ α k • rankOneSymm (u k)).symm⟩,
    fun ⟨α, u, hα, hu, hU⟩ ↦ ⟨α ∘ e.symm, u ∘ e.symm, fun j ↦ hα (e.symm j),
      fun j ↦ hu (e.symm j),
      hU.trans (Equiv.sum_comp e.symm fun k ↦ α k • rankOneSymm (u k)).symm⟩⟩

end CpConeProperties

/-- **Inner dual of `cpCone P` is `copositiveCone P`**. -/
@[simp] theorem innerDual_cpCone (P : Type*) [Fintype P] :
    ProperCone.innerDual (cpCone P : Set (Matrix.SymmFrobenius P)) = copositiveCone P := by
  ext X
  rw [ProperCone.mem_innerDual, mem_copositiveCone_iff]
  refine ⟨fun h t ht ↦ by simpa only [inner_rankOneSymm_left] using h (rankOneSymm_mem_cpCone ht),
    fun hX U hU ↦ ?_⟩
  obtain ⟨m, t, ht, rfl⟩ := mem_cpCone_iff_exists_sum.mp hU
  rw [sum_inner]
  exact Finset.sum_nonneg fun j _ ↦ by rw [inner_rankOneSymm_left]; exact hX (t j) (ht j)

/-- **Inner dual of `copositiveCone P` is `cpCone P`**: $(\mathcal{COP}(P))^* = \mathcal{CP}(P)$. -/
@[simp] theorem innerDual_copositiveCone (P : Type*) [Fintype P] :
    ProperCone.innerDual (copositiveCone P : Set (Matrix.SymmFrobenius P)) = cpCone P := by
  rw [← innerDual_cpCone P, (cpCone P).innerDual_innerDual]

/-- `cpCone P` is regular (both salient and solid) for every `[Fintype P]`. -/
theorem isRegular_cpCone (P : Type*) [Fintype P] : (cpCone P).IsRegular := by
  rw [← innerDual_copositiveCone P, ProperCone.isRegular_innerDual_iff]
  exact isRegular_copositiveCone P
/-- `cpCone P` is salient (pointed). -/
theorem isSalient_cpCone (P : Type*) [Fintype P] : (cpCone P).IsSalient :=
  (isRegular_cpCone P).isSalient
/-- `cpCone P` is solid (has nonempty topological interior). -/
theorem isSolid_cpCone (P : Type*) [Fintype P] : (cpCone P).IsSolid :=
  (isRegular_cpCone P).isSolid

/-- **Topological interior characterization of `copositiveCone P`**: `X` lies in
`interior (copositiveCone P : Set _)` if and only if `0 < t ⬝ᵥ (X.toMatrix *ᵥ t)` for every
`t ∈ Optimization.piStdSimplex P` (holding for all `[Fintype P]`, including empty `P`). -/
theorem mem_interior_copositiveCone_iff {P : Type*} [Fintype P] {X : Matrix.SymmFrobenius P} :
    X ∈ interior (copositiveCone P : Set (Matrix.SymmFrobenius P)) ↔
      ∀ t ∈ Optimization.piStdSimplex P, 0 < t ⬝ᵥ (X.toMatrix *ᵥ t) := by
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, innerDual_copositiveCone]
  refine ⟨fun h t ht ↦ ?_, fun h U hU hU0 ↦ ?_⟩
  · have hne : rankOneSymm t ≠ 0 :=
      rankOneSymm_eq_zero_iff.not.mpr (Optimization.ne_zero_of_mem_piStdSimplex ht)
    simpa only [inner_rankOneSymm_right] using h (rankOneSymm t) (rankOneSymm_mem_cpCone ht.1) hne
  · obtain ⟨m, t, ht, rfl⟩ := mem_cpCone_iff_exists_sum.mp hU
    have hex : ∃ j : Fin m, t j ≠ 0 := by
      by_contra! hall; exact hU0 (Finset.sum_eq_zero fun j _ ↦ by simp [hall j])
    obtain ⟨j₀, hj₀⟩ := hex
    rw [inner_sum]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · rw [inner_rankOneSymm_right]
      rcases eq_or_ne (t j) 0 with h0 | hne
      · simp [h0]
      · obtain ⟨s, hs_pos, u, hu, htu⟩ := exists_pos_smul_mem_piStdSimplex (ht j) hne
        rw [htu, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        exact mul_nonneg hs_pos.le (mul_nonneg hs_pos.le (h u hu).le)
    · rw [inner_rankOneSymm_right]
      obtain ⟨s, hs_pos, u, hu, htu⟩ := exists_pos_smul_mem_piStdSimplex (ht j₀) hj₀
      rw [htu, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      exact mul_pos hs_pos (mul_pos hs_pos (h u hu))

/-- Strict positivity characterization of `interior (copositiveCone P)` over nonzero nonnegative
vectors. -/
theorem mem_interior_copositiveCone_iff_forall_nonneg_ne_zero {P : Type*} [Fintype P]
    {X : Matrix.SymmFrobenius P} :
    X ∈ interior (copositiveCone P : Set (Matrix.SymmFrobenius P)) ↔
      ∀ t : P → ℝ, (∀ k, 0 ≤ t k) → t ≠ 0 → 0 < t ⬝ᵥ (X.toMatrix *ᵥ t) := by
  rw [mem_interior_copositiveCone_iff]
  refine ⟨fun h t ht hne ↦ ?_,
    fun h t ht ↦ h t ht.1 (Optimization.ne_zero_of_mem_piStdSimplex ht)⟩
  obtain ⟨s, hs_pos, u, hu, rfl⟩ := exists_pos_smul_mem_piStdSimplex ht hne
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  exact mul_pos hs_pos (mul_pos hs_pos (h u hu))

end CompletelyPositiveCone

/-! ### 5. Copositive complementarity set, KKT optimality relations, and strict complementarity -/

section CopositiveComplementarity

/-- The complementarity set $\mathbb{C}(\mathcal{COP}(P))$ of the copositive cone. -/
noncomputable abbrev copositiveComplementaritySet (P : Type*) [Fintype P] :
    Set (Matrix.SymmFrobenius P × Matrix.SymmFrobenius P) :=
  complementaritySet (copositiveCone P)

section GeneralIndex
variable {P : Type*} [Fintype P]

private lemma dotProduct_toMatrix_mulVec_comm (X : Matrix.SymmFrobenius P) (u w : P → ℝ) :
    u ⬝ᵥ (X.toMatrix *ᵥ w) = w ⬝ᵥ (X.toMatrix *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [X.toMatrix_apply_comm j i]; ring

/-- Characterization of `(X, U) ∈ copositiveComplementaritySet P` via `copositiveCone P`,
`cpCone P`, and zero Frobenius inner product. -/
theorem mem_copositiveComplementaritySet_iff {X U : Matrix.SymmFrobenius P} :
    (X, U) ∈ copositiveComplementaritySet P ↔
      X ∈ copositiveCone P ∧ U ∈ cpCone P ∧ inner ℝ X U = 0 := by
  rw [copositiveComplementaritySet, mk_mem_complementaritySet_iff, innerDual_copositiveCone]

/-- Trace characterization of `(X, U) ∈ copositiveComplementaritySet P`:
`X ∈ copositiveCone P ∧ U ∈ cpCone P ∧ (X.toMatrix * U.toMatrix).trace = 0`. -/
theorem mem_copositiveComplementaritySet_iff_trace {X U : Matrix.SymmFrobenius P} :
    (X, U) ∈ copositiveComplementaritySet P ↔
      X ∈ copositiveCone P ∧ U ∈ cpCone P ∧ (X.toMatrix * U.toMatrix).trace = 0 := by
  rw [mem_copositiveComplementaritySet_iff, Matrix.SymmFrobenius.inner_eq_trace_mul]

/-- If `X ∈ interior (copositiveCone P)` and `(X, U) ∈ copositiveComplementaritySet P`, then
`U = 0`. -/
theorem eq_zero_of_mem_interior_copositiveCone_of_mem_copositiveComplementaritySet
    {X U : Matrix.SymmFrobenius P}
    (hX : X ∈ interior (copositiveCone P : Set (Matrix.SymmFrobenius P)))
    (hXU : (X, U) ∈ copositiveComplementaritySet P) : U = 0 :=
  eq_zero_right_of_mem_interior_of_mem_complementaritySet hX hXU

/-- **Copositive KKT gradient nonnegativity**: if `X ∈ copositiveCone P`, `t ≥ 0`, and
`t ⬝ᵥ (X.toMatrix *ᵥ t) = 0`, then `0 ≤ (X.toMatrix *ᵥ t) k` for every `k : P`. -/
theorem mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero
    {X : Matrix.SymmFrobenius P} (hX : X ∈ copositiveCone P) {t : P → ℝ}
    (ht : ∀ k, 0 ≤ t k) (ht0 : t ⬝ᵥ (X.toMatrix *ᵥ t) = 0) (k : P) :
    0 ≤ (X.toMatrix *ᵥ t) k := by
  classical
  set g : ℝ := (X.toMatrix *ᵥ t) k; set d : ℝ := X.toMatrix k k
  by_contra! hg_neg
  have hd : 0 ≤ d := diag_nonneg_of_mem_copositiveCone hX k
  let ε : ℝ := if 0 < d then -g / d else 1
  have hε : 0 < ε := by
    dsimp only [ε]; split_ifs with hd_pos
    · exact div_pos (neg_pos.mpr hg_neg) hd_pos
    · exact zero_lt_one
  let v : P → ℝ := t + ε • Pi.single k (1 : ℝ)
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j ↦ add_nonneg (ht j) <| mul_nonneg hε.le
    (by rcases eq_or_ne j k with rfl | hjk <;> simp [*])
  have hv_quad : 0 ≤ v ⬝ᵥ (X.toMatrix *ᵥ v) := hX v hv_nonneg
  have hexp : v ⬝ᵥ (X.toMatrix *ᵥ v) = ε * (2 * g + ε * d) := by
    have hXt : (Pi.single k (1 : ℝ)) ⬝ᵥ (X.toMatrix *ᵥ t) = g := by simp [g, single_dotProduct]
    have htX : t ⬝ᵥ (X.toMatrix *ᵥ Pi.single k (1 : ℝ)) = g := by
      rw [dotProduct_toMatrix_mulVec_comm, hXt]
    have hkX : (Pi.single k (1 : ℝ)) ⬝ᵥ (X.toMatrix *ᵥ Pi.single k (1 : ℝ)) = d := by
      simp [d, single_dotProduct]
    simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, ht0, hXt, htX, hkX]; ring
  rw [hexp] at hv_quad
  have hlin_neg : 2 * g + ε * d < 0 := by
    dsimp only [ε]; split_ifs with hd_pos
    · rw [div_mul_cancel₀ _ hd_pos.ne']; linarith
    · rw [le_antisymm (not_lt.mp hd_pos) hd, mul_zero, add_zero]; linarith
  linarith [mul_neg_of_pos_of_neg hε hlin_neg]

/-- **Copositive KKT complementary slackness on positive coordinates**: if `X ∈ copositiveCone P`,
`t ≥ 0`, `t ⬝ᵥ (X.toMatrix *ᵥ t) = 0`, and `0 < t k`, then `(X.toMatrix *ᵥ t) k = 0`. -/
theorem mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_pos
    {X : Matrix.SymmFrobenius P} (hX : X ∈ copositiveCone P) {t : P → ℝ}
    (ht : ∀ j, 0 ≤ t j) (ht0 : t ⬝ᵥ (X.toMatrix *ᵥ t) = 0) {k : P} (htk : 0 < t k) :
    (X.toMatrix *ᵥ t) k = 0 := by
  have hprod : t k * (X.toMatrix *ᵥ t) k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (ht j) (mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX ht ht0 j)).mp
        ht0 k (Finset.mem_univ k)
  exact (mul_eq_zero.mp hprod).resolve_left htk.ne'

/-- Support-indexed form of copositive complementary slackness: if `X ∈ copositiveCone P`,
`t ≥ 0`, `t ⬝ᵥ (X.toMatrix *ᵥ t) = 0`, and `k ∈ vecSupp t`, then `(X.toMatrix *ᵥ t) k = 0`. -/
theorem mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_mem_vecSupp
    {X : Matrix.SymmFrobenius P} (hX : X ∈ copositiveCone P) {t : P → ℝ}
    (ht : ∀ j, 0 ≤ t j) (ht0 : t ⬝ᵥ (X.toMatrix *ᵥ t) = 0) {k : P} (hk : k ∈ vecSupp t) :
    (X.toMatrix *ᵥ t) k = 0 :=
  mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_pos hX ht ht0
    ((mem_vecSupp_iff_pos_of_nonneg ht).mp hk)

/-- **Strictly positive zero vector upgrades copositivity to positive semidefiniteness**: if
`X ∈ copositiveCone P` admits `t : P → ℝ` with `∀ k, 0 < t k` and `t ⬝ᵥ (X.toMatrix *ᵥ t) = 0`,
then `X.toMatrix *ᵥ t = 0` and `X ∈ ProperCone.psdCone P`. -/
theorem mem_psdCone_of_mem_copositiveCone_of_pos_quadForm_eq_zero
    {X : Matrix.SymmFrobenius P} (hX : X ∈ copositiveCone P) {t : P → ℝ}
    (ht : ∀ k, 0 < t k) (ht0 : t ⬝ᵥ (X.toMatrix *ᵥ t) = 0) :
    X.toMatrix *ᵥ t = 0 ∧ X ∈ ProperCone.psdCone P := by
  have hker : X.toMatrix *ᵥ t = 0 := funext fun k ↦
    mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_pos hX (fun j ↦ (ht j).le) ht0
      (ht k)
  refine ⟨hker, ProperCone.mem_psdCone_iff.mpr <|
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.isHermitian_toMatrix fun v ↦ ?_⟩
  rw [star_trivial]
  let R : ℝ := ∑ j : P, |v j| / t j
  have hvt_nonneg : ∀ k : P, 0 ≤ (v + R • t) k := fun k ↦ by
    have hle : |v k| / t k ≤ R :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (abs_nonneg _) (ht j).le) (Finset.mem_univ k)
    have habs : |v k| ≤ R * t k := (div_le_iff₀ (ht k)).mp hle
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [neg_abs_le (v k)]
  have hcop := hX (v + R • t) hvt_nonneg
  have htXv : t ⬝ᵥ (X.toMatrix *ᵥ v) = 0 := by
    rw [dotProduct_toMatrix_mulVec_comm, hker, dotProduct_zero]
  simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, hker, htXv, smul_zero, dotProduct_zero, zero_dotProduct,
    mul_zero, add_zero] using hcop

/-- If `X ∈ copositiveCone P` and `U.toMatrix = M * Mᵀ` with `M ≥ 0`, then `inner ℝ X U = 0` holds
if and only if every column of `M` is a quadratic zero of `X`. -/
theorem inner_eq_zero_iff_forall_col_quadForm_eq_zero {m : ℕ}
    {X U : Matrix.SymmFrobenius P} (hX : X ∈ copositiveCone P)
    {M : Matrix P (Fin m) ℝ} (hM : ∀ k j, 0 ≤ M k j) (hfac : U.toMatrix = M * Mᵀ) :
    inner ℝ X U = 0 ↔ ∀ j : Fin m, (fun k ↦ M k j) ⬝ᵥ (X.toMatrix *ᵥ fun k ↦ M k j) = 0 := by
  have hsum_eq : U = ∑ j : Fin m, rankOneSymm (fun k ↦ M k j) := by
    ext k q; rw [hfac, toMatrix_sum, Matrix.sum_apply, Matrix.mul_apply]; simp
  rw [hsum_eq, inner_sum]
  simp_rw [inner_rankOneSymm_right]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hX (fun k ↦ M k j) (fun k ↦ hM k j))]; simp

/-- **Complementary normalized-zero decomposition**: for `[Nonempty P]` and
`(X, U) ∈ copositiveComplementaritySet P`, `U` decomposes into at most
`Fintype.card P * (Fintype.card P + 1) / 2` terms `∑ j, α j • rankOneSymm (u j)` with `α j ≥ 0`,
`u j ∈ Optimization.piStdSimplex P`, and `α j > 0 → u j ⬝ᵥ (X.toMatrix *ᵥ u j) = 0`. -/
theorem exists_fin_sum_piStdSimplex_of_mem_copositiveComplementaritySet [Nonempty P]
    {X U : Matrix.SymmFrobenius P} (hXU : (X, U) ∈ copositiveComplementaritySet P) :
    ∃ (α : Fin (Fintype.card P * (Fintype.card P + 1) / 2) → ℝ)
      (u : Fin (Fintype.card P * (Fintype.card P + 1) / 2) → P → ℝ),
      (∀ j, 0 ≤ α j) ∧ (∀ j, u j ∈ Optimization.piStdSimplex P) ∧
        U = ∑ j, α j • rankOneSymm (u j) ∧
        (∀ j, 0 < α j → u j ⬝ᵥ (X.toMatrix *ᵥ u j) = 0) := by
  obtain ⟨hX, hU, horth⟩ := mem_copositiveComplementaritySet_iff.mp hXU
  obtain ⟨α, u, hα, hu, rfl⟩ := mem_cpCone_iff_exists_fin_sum_piStdSimplex.mp hU
  refine ⟨α, u, hα, hu, rfl, fun j hj_pos ↦ ?_⟩
  rw [inner_sum] at horth
  have hterm : α j * inner ℝ X (rankOneSymm (u j)) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
      rw [inner_smul_right, inner_rankOneSymm_right]
      exact mul_nonneg (hα i) (hX (u i) (hu i).1)).mp horth j (Finset.mem_univ j)
    rwa [inner_smul_right] at hall
  rw [inner_rankOneSymm_right] at hterm
  exact (mul_eq_zero.mp hterm).resolve_left hj_pos.ne'

end GeneralIndex

/-- On `Fin p`, `↥(copositiveComplementaritySet (Fin p))` is a `p * (p + 1) / 2`-dimensional
topological manifold modeled on `Matrix.SymmFrobenius (Fin p)`. -/
theorem isManifold_copositiveComplementaritySet_fin (p : ℕ) :
    IsManifold (modelWithCornersSelf ℝ (Matrix.SymmFrobenius (Fin p))) 0
      ↥(copositiveComplementaritySet (Fin p)) ∧
      Nonempty (↥(copositiveComplementaritySet (Fin p)) ≃ₜ Matrix.SymmFrobenius (Fin p)) ∧
      Module.finrank ℝ (Matrix.SymmFrobenius (Fin p)) = p * (p + 1) / 2 :=
  ⟨inferInstance, ⟨moreauComplementarityHomeomorph (copositiveCone (Fin p))⟩,
    finrank_symmFrobenius_fin p⟩

private lemma coe_span_singleton_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    ((Submodule.span ℝ ({x} : Set E))ᗮ : Set E) = { y | inner ℝ x y = 0 } := by
  ext y
  simp only [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ by rwa [real_inner_comm], fun h ↦ by rwa [real_inner_comm]⟩

/-- Subspace-open characterization of `intrinsicInterior ℝ S` in a topological real vector space. -/
theorem mem_intrinsicInterior_iff_exists_isOpen {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} {x : E} :
    x ∈ intrinsicInterior ℝ S ↔
      x ∈ affineSpan ℝ S ∧
        ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ∩ (affineSpan ℝ S : Set E) ⊆ S := by
  rw [mem_intrinsicInterior]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy_int, rfl⟩
    obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_interior.mp hy_int
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW_open
    exact ⟨y.2, V, hV_open, hyW,
      fun z ⟨hzV, hzA⟩ ↦
        hW_sub (show (⟨z, hzA⟩ : affineSpan ℝ S) ∈ ((↑) : affineSpan ℝ S → E) ⁻¹' V from hzV)⟩
  · rintro ⟨hxA, V, hV_open, hxV, hsub⟩
    refine ⟨⟨x, hxA⟩, mem_interior.mpr ⟨((↑) : affineSpan ℝ S → E) ⁻¹' V,
      fun z hzV ↦ hsub ⟨hzV, z.2⟩, hV_open.preimage continuous_subtype_val, hxV⟩, rfl⟩

/-- **Primal strict complementarity**: for `X₀, U₀ : Matrix.SymmFrobenius P`, `X₀` is strictly
complementary to `U₀` if `X₀ ∈ copositiveCone P`, `U₀ ∈ cpCone P`, and
$X_0 \in \mathrm{ri}(\mathcal{COP}(P) \cap U_0^\perp)$. -/
def IsPrimalStrictlyComplementary {P : Type*} [Fintype P]
    (X₀ U₀ : Matrix.SymmFrobenius P) : Prop :=
  X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
    X₀ ∈ intrinsicInterior ℝ ((copositiveCone P : Set _) ∩ (Submodule.span ℝ ({U₀} : Set _))ᗮ)
/-- Definitional equality for `IsPrimalStrictlyComplementary`. -/
lemma isPrimalStrictlyComplementary_def {P : Type*} [Fintype P]
    (X₀ U₀ : Matrix.SymmFrobenius P) :
    IsPrimalStrictlyComplementary X₀ U₀ =
      (X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
        X₀ ∈ intrinsicInterior ℝ
          ((copositiveCone P : Set _) ∩ (Submodule.span ℝ ({U₀} : Set _))ᗮ)) := rfl
/-- Characterization of `IsPrimalStrictlyComplementary`. -/
@[simp, grind =] lemma isPrimalStrictlyComplementary_iff {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} :
    IsPrimalStrictlyComplementary X₀ U₀ ↔
      X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
        X₀ ∈ intrinsicInterior ℝ
          ((copositiveCone P : Set _) ∩ (Submodule.span ℝ ({U₀} : Set _))ᗮ) := .rfl
/-- Orthogonal-hyperplane form of `IsPrimalStrictlyComplementary`. -/
theorem isPrimalStrictlyComplementary_iff_inner_eq_zero {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} :
    IsPrimalStrictlyComplementary X₀ U₀ ↔
      X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
        X₀ ∈ intrinsicInterior ℝ ((copositiveCone P : Set _) ∩ { Y | inner ℝ U₀ Y = 0 }) := by
  rw [isPrimalStrictlyComplementary_iff, coe_span_singleton_orthogonal]
/-- Primal strict complementarity implies `(X₀, U₀) ∈ copositiveComplementaritySet P`. -/
theorem IsPrimalStrictlyComplementary.mem_copositiveComplementaritySet {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} (h : IsPrimalStrictlyComplementary X₀ U₀) :
    (X₀, U₀) ∈ copositiveComplementaritySet P := by
  rw [mem_copositiveComplementaritySet_iff]
  have hmem := intrinsicInterior_subset h.2.2; rw [coe_span_singleton_orthogonal] at hmem
  exact ⟨h.1, h.2.1, by rw [real_inner_comm]; exact hmem.2⟩

/-- **Dual strict complementarity**: for `X₀, U₀ : Matrix.SymmFrobenius P`, `U₀` is strictly
complementary to `X₀` if `X₀ ∈ copositiveCone P`, `U₀ ∈ cpCone P`, and
$U_0 \in \mathrm{ri}(\mathcal{CP}(P) \cap X_0^\perp)$. -/
def IsDualStrictlyComplementary {P : Type*} [Fintype P]
    (X₀ U₀ : Matrix.SymmFrobenius P) : Prop :=
  X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
    U₀ ∈ intrinsicInterior ℝ ((cpCone P : Set _) ∩ (Submodule.span ℝ ({X₀} : Set _))ᗮ)
/-- Definitional equality for `IsDualStrictlyComplementary`. -/
lemma isDualStrictlyComplementary_def {P : Type*} [Fintype P]
    (X₀ U₀ : Matrix.SymmFrobenius P) :
    IsDualStrictlyComplementary X₀ U₀ =
      (X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
        U₀ ∈ intrinsicInterior ℝ
          ((cpCone P : Set _) ∩ (Submodule.span ℝ ({X₀} : Set _))ᗮ)) := rfl
/-- Characterization of `IsDualStrictlyComplementary`. -/
@[simp, grind =] lemma isDualStrictlyComplementary_iff {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} :
    IsDualStrictlyComplementary X₀ U₀ ↔
      X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
        U₀ ∈ intrinsicInterior ℝ
          ((cpCone P : Set _) ∩ (Submodule.span ℝ ({X₀} : Set _))ᗮ) := .rfl
/-- Orthogonal-hyperplane form of `IsDualStrictlyComplementary`. -/
theorem isDualStrictlyComplementary_iff_inner_eq_zero {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} :
    IsDualStrictlyComplementary X₀ U₀ ↔
      X₀ ∈ copositiveCone P ∧ U₀ ∈ cpCone P ∧
        U₀ ∈ intrinsicInterior ℝ ((cpCone P : Set _) ∩ { Y | inner ℝ X₀ Y = 0 }) := by
  rw [isDualStrictlyComplementary_iff, coe_span_singleton_orthogonal]
/-- Dual strict complementarity implies `(X₀, U₀) ∈ copositiveComplementaritySet P`. -/
theorem IsDualStrictlyComplementary.mem_copositiveComplementaritySet {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} (h : IsDualStrictlyComplementary X₀ U₀) :
    (X₀, U₀) ∈ copositiveComplementaritySet P := by
  rw [mem_copositiveComplementaritySet_iff]
  have hmem := intrinsicInterior_subset h.2.2; rw [coe_span_singleton_orthogonal] at hmem
  exact ⟨h.1, h.2.1, hmem.2⟩

/-- On `Fin 2`, `copositiveCone (Fin 2)` is not self-dual:
`![![0, 1], ![1, 0]] ∈ copositiveCone (Fin 2) \ ProperCone.psdCone (Fin 2)`. -/
theorem not_isSelfDual_copositiveCone_fin_two : ¬ (copositiveCone (Fin 2)).IsSelfDual := by
  rw [ProperCone.isSelfDual_iff, innerDual_copositiveCone]
  intro heq
  let X : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 1
  have hX_cop : X ∈ copositiveCone (Fin 2) :=
    mem_copositiveCone_of_nonneg_entries fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [X, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hX_psd : X ∈ ProperCone.psdCone (Fin 2) := cpCone_le_psdCone (Fin 2) (heq ▸ hX_cop)
  have hneg := hX_psd.dotProduct_mulVec_nonneg ![1, -1]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, X,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hneg
  norm_num at hneg

/-- Non-degenerate boundary witness on `Fin 2`:
`X₀ = symmSingle 0 0 + symmSingle 0 1` (`![![1, 1], ![1, 0]]`) is a nonzero non-PSD copositive
matrix, `U₀ = symmSingle 1 1` (`![![0, 0], ![0, 1]]`) is a nonzero boundary completely positive
matrix, and `(X₀, U₀)` satisfies both `IsPrimalStrictlyComplementary X₀ U₀` and
`IsDualStrictlyComplementary X₀ U₀`. -/
theorem exists_nonPSD_strictlyComplementary_fin_two :
    ∃ X₀ U₀ : Matrix.SymmFrobenius (Fin 2),
      X₀ ≠ 0 ∧ U₀ ≠ 0 ∧ X₀ ∉ ProperCone.psdCone (Fin 2) ∧
        IsPrimalStrictlyComplementary X₀ U₀ ∧ IsDualStrictlyComplementary X₀ U₀ := by
  let E₀₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₀₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 1
  let E₁₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let X₀ : Matrix.SymmFrobenius (Fin 2) := E₀₀ + E₀₁
  let U₀ : Matrix.SymmFrobenius (Fin 2) := E₁₁
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ by
    have h1 : X₀.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
    simp [X₀, E₀₀, E₀₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h1
  have hU₀_ne : U₀ ≠ 0 := Matrix.SymmFrobenius.symmSingle_ne_zero 1 1
  have hX₀_not_psd : X₀ ∉ ProperCone.psdCone (Fin 2) := fun hpsd ↦ by
    have h := hpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, X₀, E₀₀, E₀₁,
      map_add, Matrix.add_apply, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h
    norm_num at h
  have hX₀_cop : X₀ ∈ copositiveCone (Fin 2) :=
    mem_copositiveCone_of_nonneg_entries fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [X₀, E₀₀, E₀₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hU₀_cp : U₀ ∈ cpCone (Fin 2) := by
    have h_eq : U₀ = rankOneSymm ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₀, E₁₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [h_eq]; exact rankOneSymm_mem_cpCone fun k ↦ by fin_cases k <;> norm_num
  refine ⟨X₀, U₀, hX₀_ne, hU₀_ne, hX₀_not_psd, ?_, ?_⟩
  · rw [isPrimalStrictlyComplementary_iff_inner_eq_zero]
    refine ⟨hX₀_cop, hU₀_cp, ?_⟩
    let FX : Set (Matrix.SymmFrobenius (Fin 2)) :=
      (copositiveCone (Fin 2) : Set _) ∩ { Y | inner ℝ U₀ Y = 0 }
    have hX₀_FX : X₀ ∈ FX := by
      refine ⟨hX₀_cop, ?_⟩; change inner ℝ E₁₁ X₀ = 0
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
      simp [X₀, E₀₀, E₀₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    rw [mem_intrinsicInterior_iff_exists_isOpen]
    refine ⟨subset_affineSpan ℝ FX hX₀_FX,
      { Y | 0 < Y.toMatrix 0 0 ∧ 0 < Y.toMatrix 0 1 },
      (isOpen_lt continuous_const (Matrix.SymmFrobenius.continuous_toMatrix_apply 0 0)).inter
        (isOpen_lt continuous_const (Matrix.SymmFrobenius.continuous_toMatrix_apply 0 1)),
      by simp [X₀, E₀₀, E₀₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply], ?_⟩
    rintro Y ⟨⟨hY00, hY01⟩, hY_aff⟩
    have h_aff_le : affineSpan ℝ FX ≤ (Submodule.span ℝ ({U₀} : Set _))ᗮ.toAffineSubspace := by
      rw [affineSpan_le]; intro Z hZ
      change Z ∈ ((Submodule.span ℝ ({U₀} : Set _))ᗮ : Set _)
      rw [coe_span_singleton_orthogonal]; exact hZ.2
    have hY_orth : inner ℝ U₀ Y = 0 := by
      have hmem : Y ∈ ((Submodule.span ℝ ({U₀} : Set _))ᗮ : Set _) := h_aff_le hY_aff
      rwa [coe_span_singleton_orthogonal] at hmem
    have hY11 : Y.toMatrix 1 1 = 0 := by
      simpa only [U₀, E₁₁, Matrix.SymmFrobenius.inner_symmSingle_self_left] using hY_orth
    refine ⟨mem_copositiveCone_of_nonneg_entries fun i j ↦ ?_, hY_orth⟩
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact hY00.le
    · exact hY01.le
    · rw [Y.toMatrix_apply_comm 1 0]; exact hY01.le
    · simp [hY11]
  · rw [isDualStrictlyComplementary_iff_inner_eq_zero]
    refine ⟨hX₀_cop, hU₀_cp, ?_⟩
    let FU : Set (Matrix.SymmFrobenius (Fin 2)) :=
      (cpCone (Fin 2) : Set _) ∩ { Y | inner ℝ X₀ Y = 0 }
    have hU₀_FU : U₀ ∈ FU := by
      refine ⟨hU₀_cp, ?_⟩; change inner ℝ (E₀₀ + E₀₁) E₁₁ = 0
      rw [inner_add_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide)]
      simp [E₁₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    have hFU_sub_span : FU ⊆ (Submodule.span ℝ ({U₀} : Set _) : Set _) := by
      rintro Y ⟨hY_cp, hY_orth⟩
      have h00_nonneg : 0 ≤ Y.toMatrix 0 0 := toMatrix_apply_nonneg_of_mem_cpCone hY_cp 0 0
      have h01_nonneg : 0 ≤ Y.toMatrix 0 1 := toMatrix_apply_nonneg_of_mem_cpCone hY_cp 0 1
      have hsum0 : Y.toMatrix 0 0 + 2 * Y.toMatrix 0 1 = 0 := by
        have h : inner ℝ (E₀₀ + E₀₁) Y = 0 := hY_orth
        rwa [inner_add_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
          Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide)] at h
      have hY00 : Y.toMatrix 0 0 = 0 := by linarith
      have hY01 : Y.toMatrix 0 1 = 0 := by linarith
      have hY_eq : Y = Y.toMatrix 1 1 • U₀ := by
        ext i j; fin_cases i <;> fin_cases j <;> dsimp only <;>
          simp [U₀, E₁₁, Matrix.SymmFrobenius.toMatrix_symmSingle_apply, hY00, hY01,
            Y.toMatrix_apply_comm 1 0]
      rw [hY_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton U₀))
    rw [mem_intrinsicInterior_iff_exists_isOpen]
    refine ⟨subset_affineSpan ℝ FU hU₀_FU, { Y | 0 < Y.toMatrix 1 1 },
      isOpen_lt continuous_const (Matrix.SymmFrobenius.continuous_toMatrix_apply 1 1),
      by simp [U₀, E₁₁], ?_⟩
    rintro Y ⟨hY11, hY_aff⟩
    have h_aff_le : affineSpan ℝ FU ≤ (Submodule.span ℝ ({U₀} : Set _)).toAffineSubspace :=
      affineSpan_le.mpr hFU_sub_span
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (h_aff_le hY_aff)
    have hc : 0 < c := by simpa [U₀, E₁₁] using hY11
    refine ⟨(cpCone (Fin 2)).smul_mem hU₀_cp hc.le, ?_⟩
    change inner ℝ X₀ (c • U₀) = 0; rw [inner_smul_right, hU₀_FU.2, mul_zero]

end CopositiveComplementarity

end Papers.arxiv_2404_17375
