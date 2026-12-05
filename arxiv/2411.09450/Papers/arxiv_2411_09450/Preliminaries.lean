module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Jiang Zhou, "Unified bounds for
   the independence number of graph powers", arXiv:2411.09450, https://arxiv.org/abs/2411.09450.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.ThetaHierarchy
public import PaperLib.Combinatorics.SpectralGraph.ShannonCapacity
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Preliminaries for Unified Bounds on the Independence Number of Graph Powers

This module formalizes Section 2 (`Preliminaries`) of Aida Abiad and Jiang Zhou, *"Unified bounds
for the independence number of graph powers"* (`arXiv:2411.09450`, 2024), in Lean with standard
axioms:

1. **Group inverse action on eigenvectors**: If a square matrix $M$ over a field $K$ is group
   invertible and $M x = \lambda x$ with $\lambda \neq 0$, then $M^\# x = \lambda^{-1} x$.
2. **Matrix-vector pairs $\mathcal{M}(G)$ and independence bounds**: For
   $(M, x) \in \mathcal{M}(G)$, every independent set $S$ satisfies
   $|S|^2 \leq (x^\top M^\# x) \sum_{u \in S} M_{uu} / x_u^2$, and
   $\alpha(G) \leq (x^\top M^\# x) \max_{u \in V(G)} M_{uu} / x_u^2$.
3. **Adjacency-support matrices $\mathcal{A}_{\mathbb{F}}(G)$ and Haemers's rank bound**: For any
   matrix $A \in \mathcal{A}_{\mathbb{F}}(G)$ with nowhere-vanishing diagonal,
   $\alpha(G) \leq \Theta(G) \leq \mathrm{rank}_{\mathbb{F}}(A)$.
4. **Lovász orthonormal representation value and Schrijver sandwich**: Equivalence between the
   orthonormal representation value $\vartheta(G)$ and the semidefinite formulation, together with
   $\alpha(G) \leq \vartheta'(G) \leq \vartheta(G)$.
5. **Concrete non-vacuity witnesses**: Explicit membership and separation witnesses on
   `SimpleGraph.completeGraph (Fin 2)`.

## Main declarations

* `Papers.arxiv_2411_09450.drazinInverse_mulVec_of_mulVec_eq_smul`: group inverse eigenvalue
  inversion formula.
* `Papers.arxiv_2411_09450.matrixVectorPairSet`,
  `Papers.arxiv_2411_09450.matrixVectorPairSet_def`,
  `Papers.arxiv_2411_09450.mem_matrixVectorPairSet_iff`: the matrix-vector pair family
  $\mathcal{M}(G)$.
* `Papers.arxiv_2411_09450.sum_sq_card_le_of_mem_matrixVectorPairSet`,
  `Papers.arxiv_2411_09450.indepNum_le_of_mem_matrixVectorPairSet`: Zhou's independent-set and
  independence-number bounds over $\mathcal{M}(G)$.
* `Papers.arxiv_2411_09450.adjSupportMatrixSet`,
  `Papers.arxiv_2411_09450.adjSupportMatrixSet_def`,
  `Papers.arxiv_2411_09450.mem_adjSupportMatrixSet_iff`,
  `Papers.arxiv_2411_09450.indepNum_le_shannonCapacity_and_le_rank_of_mem_adjSupportMatrixSet`:
  the adjacency-support matrix family $\mathcal{A}_{\mathbb{F}}(G)$ and Haemers's minimum-rank
  Shannon capacity bound.
* `Papers.arxiv_2411_09450.lovaszThetaOrtho`,
  `Papers.arxiv_2411_09450.lovaszThetaOrtho_def`,
  `Papers.arxiv_2411_09450.lovaszThetaOrtho_eq_lovaszTheta`,
  `Papers.arxiv_2411_09450.indepNum_le_schrijverTheta_and_le_lovaszTheta`: Lovász orthonormal
  representation equivalence and the Schrijver–Lovász sandwich.
* `Papers.arxiv_2411_09450.completeGraph_fin_two_witnesses`: concrete non-vacuity witnesses on
  `SimpleGraph.completeGraph (Fin 2)`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
* `\label{lema:1}`: `Papers.arxiv_2411_09450.drazinInverse_mulVec_of_mulVec_eq_smul`
* $\mathcal{M}(G)$ and `\label{lema:2}`: `Papers.arxiv_2411_09450.matrixVectorPairSet`,
  `Papers.arxiv_2411_09450.sum_sq_card_le_of_mem_matrixVectorPairSet`,
  `Papers.arxiv_2411_09450.indepNum_le_of_mem_matrixVectorPairSet`
* $\mathcal{A}_{\mathbb{F}}(G)$ and `\label{lema:minrankG}`:
  `Papers.arxiv_2411_09450.adjSupportMatrixSet`,
  `Papers.arxiv_2411_09450.indepNum_le_shannonCapacity_and_le_rank_of_mem_adjSupportMatrixSet`
* Orthonormal representation value and `\label{lema:4}`:
  `Papers.arxiv_2411_09450.lovaszThetaOrtho`,
  `Papers.arxiv_2411_09450.lovaszThetaOrtho_eq_lovaszTheta`
* Schrijver–Lovász sandwich:
  `Papers.arxiv_2411_09450.indepNum_le_schrijverTheta_and_le_lovaszTheta`

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix Kronecker

namespace Papers.arxiv_2411_09450

/-! ### 1. Group inverse action on nonzero eigenvectors -/

/-- If `M` is a group-invertible square matrix over a field `K` and `x` is an eigenvector of `M`
with nonzero eigenvalue `lam`, then `x` is an eigenvector of `drazinInverse M` with eigenvalue
`lam⁻¹`. -/
theorem drazinInverse_mulVec_of_mulVec_eq_smul {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
    {M : Matrix V V K} (hM : IsGroupInvertible M) {x : V → K} {lam : K} (hlam : lam ≠ 0)
    (hx : M *ᵥ x = lam • x) :
    drazinInverse M *ᵥ x = lam⁻¹ • x := by
  have hx_mul : M *ᵥ (lam⁻¹ • x) = x := by
    rw [Matrix.mulVec_smul, hx, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hx_range : x ∈ Set.range M.mulVec := ⟨lam⁻¹ • x, hx_mul⟩
  have hcomm : M * drazinInverse M = drazinInverse M * M :=
    (Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp
      (Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse hM)).2.2
  calc drazinInverse M *ᵥ x
    _ = drazinInverse M *ᵥ (M *ᵥ (lam⁻¹ • x)) := by rw [hx_mul]
    _ = lam⁻¹ • ((drazinInverse M * M) *ᵥ x) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    _ = lam⁻¹ • (M *ᵥ (drazinInverse M *ᵥ x)) := by rw [← hcomm, ← Matrix.mulVec_mulVec]
    _ = lam⁻¹ • x := by
      rw [Matrix.IsGroupInvertible.mulVec_drazinInverse_mulVec_of_mem_range hM hx_range]

/-! ### 2. Matrix-vector pairs and independence number bounds -/

/-- The set of matrix-vector pairs `(M, x)` associated with a finite simple graph `G`: `M` is real
positive semidefinite and vanishes on distinct nonadjacent vertices, while `x` lies in the column
space of `M` and has no zero entry. -/
def matrixVectorPairSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Set (Matrix V V ℝ × (V → ℝ)) :=
  {p | p.1.PosSemidef ∧ (∀ u v, u ≠ v → ¬ G.Adj u v → p.1 u v = 0) ∧
    p.2 ∈ Set.range p.1.mulVec ∧ ∀ u, p.2 u ≠ 0}

/-- Definitional unfolding of `matrixVectorPairSet`. -/
theorem matrixVectorPairSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    matrixVectorPairSet G =
      {p | p.1.PosSemidef ∧ (∀ u v, u ≠ v → ¬ G.Adj u v → p.1 u v = 0) ∧
        p.2 ∈ Set.range p.1.mulVec ∧ ∀ u, p.2 u ≠ 0} :=
  rfl

/-- Membership characterization for `matrixVectorPairSet`. -/
@[simp, grind =]
theorem mem_matrixVectorPairSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p : Matrix V V ℝ × (V → ℝ)} :
    p ∈ matrixVectorPairSet G ↔
      p.1.PosSemidef ∧ (∀ u v, u ≠ v → ¬ G.Adj u v → p.1 u v = 0) ∧
        p.2 ∈ Set.range p.1.mulVec ∧ ∀ u, p.2 u ≠ 0 :=
  Iff.rfl

/-- For any pair `(M, x) ∈ matrixVectorPairSet G` and any independent set `S` of `G`, the
squared cardinality `(S.card : ℝ) ^ 2` is at most
`(x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ S, M u u / (x u) ^ 2`. -/
theorem sum_sq_card_le_of_mem_matrixVectorPairSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Matrix V V ℝ} {x : V → ℝ}
    (hMx : (M, x) ∈ matrixVectorPairSet G) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    ((S.card : ℝ) ^ 2) ≤ (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ S, M u u / (x u) ^ 2 := by
  rcases mem_matrixVectorPairSet_iff.mp hMx with ⟨hM, hoff, hx_range, hx0⟩
  let D : Matrix V V ℝ := Matrix.diagonal (fun u ↦ (x u)⁻¹)
  let J : Matrix V V ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  let c : ℝ := x ⬝ᵥ (drazinInverse M *ᵥ x)
  have hP : (c • (D * M * D) - J).PosSemidef :=
    hM.smul_diagonal_inv_mul_sub_ones_of_mem_range hx_range hx0
  let w : V → ℝ := fun u ↦ if u ∈ S then 1 else 0
  have hquad : 0 ≤ star w ⬝ᵥ ((c • (D * M * D) - J) *ᵥ w) :=
    hP.dotProduct_mulVec_nonneg w
  have hw_sum : (∑ u : V, w u) = (S.card : ℝ) := by simp [w]
  have hJw : w ⬝ᵥ (J *ᵥ w) = (S.card : ℝ) ^ 2 := by
    have hJ_mul : J *ᵥ w = fun _ ↦ (S.card : ℝ) := by
      ext u
      simp [J, Matrix.mulVec, dotProduct, hw_sum]
    rw [hJ_mul]
    simp [dotProduct, ← Finset.sum_mul, hw_sum, sq]
  have hDMD : ∀ u v : V, (D * M * D) u v = (x u)⁻¹ * M u v * (x v)⁻¹ := fun u v ↦ by
    dsimp only [D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hDMDw : w ⬝ᵥ ((D * M * D) *ᵥ w) = ∑ u ∈ S, M u u / (x u) ^ 2 := by
    have hpt : ∀ u : V, w u * ((D * M * D) *ᵥ w) u =
        if u ∈ S then M u u / (x u) ^ 2 else 0 := fun u ↦ by
      by_cases hu : u ∈ S
      · simp only [hu, ↓reduceIte, w, one_mul, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single u]
        · simp only [hu, ↓reduceIte, mul_one, hDMD]
          ring
        · intro v _ hvu
          by_cases hv : v ∈ S
          · have hzero : M u v = 0 := hoff u v hvu.symm (hS hu hv hvu.symm)
            simp [hv, hDMD, hzero]
          · simp [hv]
        · simp
      · simp [w, hu]
    change (∑ u : V, w u * ((D * M * D) *ᵥ w) u) = ∑ u ∈ S, M u u / (x u) ^ 2
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hDMDw, hJw] at hquad
  linarith

/-- For any pair `(M, x) ∈ matrixVectorPairSet G` on a nonempty finite graph `G`, the independence
number `(G.indepNum : ℝ)` is at most
`(x ⬝ᵥ (drazinInverse M *ᵥ x)) * Finset.univ.sup' Finset.univ_nonempty (fun u ↦ M u u / (x u) ^ 2)`.
-/
theorem indepNum_le_of_mem_matrixVectorPairSet {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} {M : Matrix V V ℝ} {x : V → ℝ}
    (hMx : (M, x) ∈ matrixVectorPairSet G) :
    (G.indepNum : ℝ) ≤
      (x ⬝ᵥ (drazinInverse M *ᵥ x)) *
        Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / (x u) ^ 2) := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hS_pos : (0 : ℝ) < S.card := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsing : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp
    have h1 : 1 ≤ S.card := by simpa [hS.card_eq] using hsing.card_le_indepNum
    exact Nat.cast_pos.mpr h1
  have hsq := sum_sq_card_le_of_mem_matrixVectorPairSet hMx hS.isIndepSet
  have hc_nn : 0 ≤ x ⬝ᵥ (drazinInverse M *ᵥ x) :=
    (mem_matrixVectorPairSet_iff.mp hMx).1.dotProduct_drazinInverse_mulVec_nonneg x
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun u : V ↦ M u u / (x u) ^ 2)
  have hsum_le : (∑ u ∈ S, M u u / (x u) ^ 2) ≤ (S.card : ℝ) * m := by
    calc ∑ u ∈ S, M u u / (x u) ^ 2
      _ ≤ ∑ _u ∈ S, m :=
        Finset.sum_le_sum fun u _ ↦
          Finset.le_sup' (fun v : V ↦ M v v / (x v) ^ 2) (Finset.mem_univ u)
      _ = (S.card : ℝ) * m := by simp
  have hmul_le : (S.card : ℝ) * (S.card : ℝ) ≤
      (S.card : ℝ) * ((x ⬝ᵥ (drazinInverse M *ᵥ x)) * m) := by
    calc (S.card : ℝ) * (S.card : ℝ)
      _ = (S.card : ℝ) ^ 2 := (sq _).symm
      _ ≤ (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ∑ u ∈ S, M u u / (x u) ^ 2 := hsq
      _ ≤ (x ⬝ᵥ (drazinInverse M *ᵥ x)) * ((S.card : ℝ) * m) :=
        mul_le_mul_of_nonneg_left hsum_le hc_nn
      _ = (S.card : ℝ) * ((x ⬝ᵥ (drazinInverse M *ᵥ x)) * m) := by ring
  have hind_eq : (G.indepNum : ℝ) = (S.card : ℝ) := by exact_mod_cast hS.card_eq.symm
  rw [hind_eq]
  exact le_of_mul_le_mul_left hmul_le hS_pos

/-! ### 3. Adjacency-support matrices and Haemers's rank bound -/

/-- The set of `V × V` matrices over `F` whose off-diagonal entries vanish on nonadjacent pairs of
vertices of `G`. -/
def adjSupportMatrixSet {V : Type*} (F : Type*) [Zero F] (G : SimpleGraph V) :
    Set (Matrix V V F) :=
  {A | ∀ u v, u ≠ v → ¬ G.Adj u v → A u v = 0}

/-- Definitional unfolding of `adjSupportMatrixSet`. -/
theorem adjSupportMatrixSet_def {V : Type*} (F : Type*) [Zero F] (G : SimpleGraph V) :
    adjSupportMatrixSet F G = {A | ∀ u v, u ≠ v → ¬ G.Adj u v → A u v = 0} :=
  rfl

/-- Membership characterization for `adjSupportMatrixSet`. -/
@[simp, grind =]
theorem mem_adjSupportMatrixSet_iff {V : Type*} {F : Type*} [Zero F] {G : SimpleGraph V}
    {A : Matrix V V F} :
    A ∈ adjSupportMatrixSet F G ↔ ∀ u v, u ≠ v → ¬ G.Adj u v → A u v = 0 :=
  Iff.rfl

/-- Recursive `t`-fold Kronecker power of a square matrix `A` indexed by `Fin t → V`. -/
private noncomputable def kronPow {V F : Type*} [Mul F] [One F]
    (A : Matrix V V F) : (t : ℕ) → Matrix (Fin t → V) (Fin t → V) F
  | 0 => Matrix.of (fun _ _ ↦ 1)
  | t + 1 =>
    let e : V × (Fin t → V) ≃ (Fin (t + 1) → V) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun u ↦ (u 0, Fin.tail u)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun u ↦ Fin.cons_self_tail u }
    (A ⊗ₖ kronPow A t).reindex e e

private lemma kronPow_apply {V F : Type*} [CommMonoid F] (A : Matrix V V F) (t : ℕ)
    (u v : Fin t → V) :
    kronPow A t u v = ∏ i : Fin t, A (u i) (v i) := by
  induction t with
  | zero =>
    simp [kronPow]
  | succ t ih =>
    dsimp only [kronPow]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, ih]
    exact (Fin.prod_univ_succ fun i ↦ A (u i) (v i)).symm

private lemma kronPow_rank {V F : Type*} [Field F] [Fintype V]
    (A : Matrix V V F) (t : ℕ) :
    (kronPow A t).rank = A.rank ^ t := by
  classical
  induction t with
  | zero =>
    have h1 : kronPow A 0 = (1 : Matrix (Fin 0 → V) (Fin 0 → V) F) := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp [kronPow]
    rw [h1, Matrix.rank_one]
    simp
  | succ t ih =>
    dsimp only [kronPow]
    rw [Matrix.rank_reindex, Matrix.rank_kronecker, ih, pow_succ']

private lemma strongPow_indepNum_le_rank_pow {V F : Type*} [Field F] [Fintype V]
    {G : SimpleGraph V} {A : Matrix V V F} (hA : A ∈ adjSupportMatrixSet F G)
    (hdiag : ∀ u : V, A u u ≠ 0) (t : ℕ) :
    (G.strongPow t).indepNum ≤ A.rank ^ t := by
  classical
  obtain ⟨S, hS⟩ := (G.strongPow t).exists_isNIndepSet_indepNum
  rw [← hS.card_eq, ← kronPow_rank A t]
  let emb : S → (Fin t → V) := Subtype.val
  let B : Matrix S S F := (kronPow A t).submatrix emb emb
  have hB_diag : B = Matrix.diagonal (fun u : S ↦ kronPow A t u.1 u.1) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp [B, emb]
    · have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      have hna : ¬ (G.strongPow t).Adj u.1 v.1 := hS.isIndepSet u.2 v.2 hne
      rw [SimpleGraph.strongPow_adj] at hna
      push Not at hna
      obtain ⟨i, hi_ne, hi_na⟩ := hna hne
      have hzero : kronPow A t u.1 v.1 = 0 := by
        rw [kronPow_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          ((mem_adjSupportMatrixSet_iff.mp hA) (u.1 i) (v.1 i) hi_ne hi_na)
      simp [B, emb, huv, hzero]
  have hB_det : B.det ≠ 0 := by
    rw [hB_diag, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    refine fun u _ ↦ ?_
    rw [kronPow_apply, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ hdiag (u.1 i)
  have hB_rank : B.rank = S.card := by
    simpa [Fintype.card_coe] using Matrix.rank_of_det_ne_zero hB_det
  exact hB_rank ▸ Matrix.rank_submatrix_le (kronPow A t) emb emb

/-- **Haemers's minimum-rank bound**: for any field `F`, finite simple graph `G`, and matrix
`A ∈ adjSupportMatrixSet F G` with nowhere-vanishing diagonal, the independence number and Shannon
capacity satisfy `(G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ (A.rank : ℝ)`. -/
theorem indepNum_le_shannonCapacity_and_le_rank_of_mem_adjSupportMatrixSet
    {V F : Type*} [Field F] [Fintype V] {G : SimpleGraph V}
    {A : Matrix V V F} (hA : A ∈ adjSupportMatrixSet F G) (hdiag : ∀ u : V, A u u ≠ 0) :
    (G.indepNum : ℝ) ≤ G.shannonCapacity ∧ G.shannonCapacity ≤ (A.rank : ℝ) := by
  refine ⟨G.indepNum_le_shannonCapacity, ?_⟩
  rw [SimpleGraph.shannonCapacity_def]
  refine csSup_le ⟨_, ⟨1, by simp, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hbase : ((G.strongPow t).indepNum : ℝ) ≤ (A.rank : ℝ) ^ t := by
    exact_mod_cast strongPow_indepNum_le_rank_pow hA hdiag t
  calc ((G.strongPow t).indepNum : ℝ) ^ (1 / (t : ℝ))
    _ ≤ ((A.rank : ℝ) ^ t) ^ (1 / (t : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hbase (by positivity)
    _ = (A.rank : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel ht_pos.ne',
        Real.rpow_one]

/-! ### 4. Lovász orthonormal representation value and Schrijver sandwich -/

/-- The Lovász $\vartheta$-number defined via real orthonormal representations: the infimum over
all real orthonormal representations `u` of `G` and unit handles `c` (not orthogonal to any `u i`)
of `max_i 1 / (inner ℝ c (u i)) ^ 2`. -/
noncomputable def lovaszThetaOrtho {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) : ℝ :=
  sInf {v : ℝ | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)),
    G.IsOrthonormalRep u ∧ ‖c‖ = 1 ∧ (∀ i : V, inner ℝ c (u i) ≠ 0) ∧
    Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2) = v}

/-- Definitional unfolding of `lovaszThetaOrtho`. -/
theorem lovaszThetaOrtho_def {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    lovaszThetaOrtho G =
      sInf {v : ℝ | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)),
        G.IsOrthonormalRep u ∧ ‖c‖ = 1 ∧ (∀ i : V, inner ℝ c (u i) ≠ 0) ∧
        Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2) = v} :=
  rfl

/-- Equivalence between the orthonormal-representation definition `lovaszThetaOrtho G` and the
semidefinite formulation `G.lovaszTheta`. -/
theorem lovaszThetaOrtho_eq_lovaszTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    lovaszThetaOrtho G = G.lovaszTheta := by
  let S : Set ℝ :=
    {v : ℝ | ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)),
      G.IsOrthonormalRep u ∧ ‖c‖ = 1 ∧ (∀ i : V, inner ℝ c (u i) ≠ 0) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i : V ↦ 1 / (inner ℝ c (u i)) ^ 2) = v}
  have hmem : G.lovaszTheta ∈ S := G.exists_isOrthonormalRep_eq_lovaszTheta
  have hlb : ∀ v ∈ S, G.lovaszTheta ≤ v := by
    rintro v ⟨d, u, c, hu, hc, hcu, rfl⟩
    exact G.lovaszTheta_le_max_inv_sq_of_isOrthonormalRep hu hc hcu
  exact le_antisymm (csInf_le ⟨G.lovaszTheta, hlb⟩ hmem) (le_csInf ⟨G.lovaszTheta, hmem⟩ hlb)

/-- **Schrijver–Lovász sandwich**: on any nonempty finite simple graph `G`, the independence number,
Schrijver $\vartheta'$-number, and Lovász $\vartheta$-number satisfy
`(G.indepNum : ℝ) ≤ G.schrijverTheta ∧ G.schrijverTheta ≤ G.lovaszTheta`. -/
theorem indepNum_le_schrijverTheta_and_le_lovaszTheta {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.schrijverTheta ∧ G.schrijverTheta ≤ G.lovaszTheta :=
  ⟨G.indepNum_le_schrijverTheta, G.schrijverTheta_le_lovaszTheta⟩

/-! ### 5. Concrete non-vacuity witnesses on `SimpleGraph.completeGraph (Fin 2)` -/

/-- Concrete non-vacuity and separation witnesses on `SimpleGraph.completeGraph (Fin 2)`:
1. `((1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ 1)` belongs to
   `matrixVectorPairSet (SimpleGraph.completeGraph (Fin 2))`.
2. The all-ones matrix `J = Matrix.of ![![(1 : ℝ), 1], ![1, 1]]` belongs to
   `adjSupportMatrixSet ℝ (SimpleGraph.completeGraph (Fin 2))` but not to
   `adjSupportMatrixSet ℝ (SimpleGraph.emptyGraph (Fin 2))`.
3. `((0 : Matrix (Fin 2) (Fin 2) ℝ), fun _ ↦ 1)` does not belong to
   `matrixVectorPairSet (SimpleGraph.completeGraph (Fin 2))`. -/
theorem completeGraph_fin_two_witnesses :
    let G : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    ((1 : Matrix (Fin 2) (Fin 2) ℝ), fun _ : Fin 2 ↦ (1 : ℝ)) ∈ matrixVectorPairSet G ∧
      J ∈ adjSupportMatrixSet ℝ G ∧
      J ∉ adjSupportMatrixSet ℝ (SimpleGraph.emptyGraph (Fin 2)) ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ), fun _ : Fin 2 ↦ (1 : ℝ)) ∉ matrixVectorPairSet G := by
  intro G J
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨Matrix.PosSemidef.one, fun u v huv _ ↦ Matrix.one_apply_ne huv,
      ⟨_, Matrix.one_mulVec _⟩, fun _ ↦ one_ne_zero⟩
  · intro u v huv hna
    exact False.elim (hna ((SimpleGraph.top_adj u v).mpr huv))
  · intro hJ
    have h01 : J 0 1 = 0 := hJ 0 1 (by decide) (by simp)
    simp [J] at h01
  · intro h0
    rcases h0.2.2.1 with ⟨y, hy⟩
    have hy0 : (0 : ℝ) = 1 := by simpa using congrFun hy (0 : Fin 2)
    exact zero_ne_one hy0

end Papers.arxiv_2411_09450
