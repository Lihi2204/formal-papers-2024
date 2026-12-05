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

public import Papers.arxiv_2404_17375.Examples
public import Papers.arxiv_2404_17375.Jacobian

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Rank Deficiency of the Defining-System Jacobian Without Assumption jj)

This module formalizes the necessity of Assumption jj) (`IsFaceSpanIndependent`) in Proposition 5.1
stated in Section 6 (`\label{S-5}`, lines 924–925) of O. I. Kostyukova,
*Properties of the complementarity set for the cone of copositive matrices* (`arXiv:2404.17375v1`):

1. **General rank deficiency (`proposition_PP10_rank_lt_of_not_isFaceSpanIndependent`)**: under the
   remaining hypotheses of Proposition 5.1, if Assumption jj) fails (`¬ IsFaceSpanIndependent`),
   then the Jacobian matrix `jacobianOmegaMatrix z⁰` has strictly deficient row rank
   `(jacobianOmegaMatrix z⁰).rank < m` and `jacobianOmegaMap z⁰` is not surjective.
2. **Concrete $4 \times 4$ rank-deficiency check
   (`counterexample_jacobian_rank_lt_without_assumption_jj`)**: on the $4 \times 4$ example
   `(nonUniqueDecompX0, nonUniqueDecompU0)` with `nonUniqueDecompU1`, $m = 12$, condition iii)
   holds on every active-support block, yet `(jacobianOmegaMatrix z⁰).rank ≤ 10 < 12` and
   `jacobianOmegaMap z⁰` fails to be surjective.

## Main declarations

- `Papers.arxiv_2404_17375.proposition_PP10_rank_lt_of_not_isFaceSpanIndependent`
- `Papers.arxiv_2404_17375.counterexample_jacobian_rank_lt_without_assumption_jj`

## Source correspondence

`Complement.tex`, Section 6 (`\label{S-5}`, lines 924–925).

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Left-kernel construction when Assumption jj) fails -/

section SpectralLeftKernel

private lemma mul_vecMulVec {Q : Type*} [Fintype Q] (A : Matrix Q Q ℝ) (u v : Q → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

private lemma vecMulVec_mul_of_isSymm {Q : Type*} [Fintype Q] {A : Matrix Q Q ℝ} (hA : A.IsSymm)
    (u v : Q → ℝ) :
    Matrix.vecMulVec u v * A = Matrix.vecMulVec u (A *ᵥ v) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hA.apply q k]; ring

private lemma exists_anticomm_zero_and_anticomm_eq {Q : Type*} [Fintype Q]
    {Xs Ws Zs : Matrix.SymmFrobenius Q} (hXs_psd : Xs.toMatrix.PosSemidef)
    (hWs_psd : Ws.toMatrix.PosSemidef) (hWX0 : Ws.toMatrix * Xs.toMatrix = 0)
    (hadd : (Xs.toMatrix + Ws.toMatrix).PosDef) (hXZ0 : Xs.toMatrix * Zs.toMatrix = 0) :
    ∃ Ys : Matrix.SymmFrobenius Q, symmAnticomm Xs Ys = 0 ∧ symmAnticomm Ws Ys = Zs := by
  classical
  have hXW0 : Xs.toMatrix * Ws.toMatrix = 0 := (hWs_psd.mul_eq_zero_comm hXs_psd).mp hWX0
  have hWh : Ws.toMatrix.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr Ws.isSymm_toMatrix
  let b := hWh.eigenvectorBasis
  let μ : Q → ℝ := hWh.eigenvalues
  have hμ_nn : ∀ i : Q, 0 ≤ μ i := (hWh.posSemidef_iff_eigenvalues_nonneg).mp hWs_psd
  let bVec : Q → Q → ℝ := fun i ↦ ⇑(b i)
  have hb_eig : ∀ i : Q, Ws.toMatrix *ᵥ bVec i = μ i • bVec i :=
    fun i ↦ hWh.mulVec_eigenvectorBasis i
  have hinner_dot : ∀ (i : Q) (v : Q → ℝ), inner ℝ (b i) (WithLp.toLp 2 v) = bVec i ⬝ᵥ v := by
    intro i v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, bVec]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm (v k) (b i k)
  have hb_repr : ∀ v : Q → ℝ, ∑ i : Q, (bVec i ⬝ᵥ v) • bVec i = v := by
    intro v
    have hsum := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 v))
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, hinner_dot] using hsum
  have hWs_orth_of_eig_zero : ∀ j : Q, μ j = 0 → Zs.toMatrix *ᵥ bVec j = 0 := by
    intro j hj0
    let K : Submodule ℝ (EuclideanSpace ℝ Q) :=
      (kerSubspace Xs.toMatrix).map (WithLp.linearEquiv 2 ℝ (Q → ℝ)).symm.toLinearMap
    have hK_iff : ∀ u : EuclideanSpace ℝ Q, u ∈ K ↔ u.ofLp ∈ kerSubspace Xs.toMatrix := fun u ↦ by
      simp only [K, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨w, hw, hwu⟩ ↦ (congrArg WithLp.ofLp hwu) ▸ hw, fun hu ↦ ⟨u.ofLp, hu, rfl⟩⟩
    let pK : EuclideanSpace ℝ Q := K.starProjection (b j)
    let oK : EuclideanSpace ℝ Q := b j - pK
    have hpK_ker : Xs.toMatrix *ᵥ pK.ofLp = 0 := (hK_iff pK).mp (K.starProjection_apply_mem _)
    have hoK_mem : oK ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (b j)
    have hWoK_mem : WithLp.toLp 2 (Ws.toMatrix *ᵥ oK.ofLp) ∈ K := by
      rw [hK_iff, mem_kerSubspace_iff, Matrix.mulVec_mulVec, hXW0, Matrix.zero_mulVec]
    have hWoK_quad : oK.ofLp ⬝ᵥ (Ws.toMatrix *ᵥ oK.ofLp) = 0 := by
      have h0 : inner ℝ (WithLp.toLp 2 (Ws.toMatrix *ᵥ oK.ofLp)) oK = 0 :=
        hoK_mem _ hWoK_mem
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using h0
    have hWoK0 : Ws.toMatrix *ᵥ oK.ofLp = 0 :=
      (posSemidef_mulVec_eq_zero_iff_dotProduct_eq_zero hWs_psd).mpr hWoK_quad
    have hWbj0 : Ws.toMatrix *ᵥ bVec j = 0 := by rw [hb_eig j, hj0, zero_smul]
    have hWpK0 : Ws.toMatrix *ᵥ pK.ofLp = 0 := by
      have hsplit : pK.ofLp = bVec j - oK.ofLp := by ext k; simp [oK, bVec]
      rw [hsplit, Matrix.mulVec_sub, hWbj0, hWoK0, sub_zero]
    have hpK0 : pK.ofLp = 0 := by
      by_contra hne
      have hpos := hadd.dotProduct_mulVec_pos hne
      rw [star_trivial, Matrix.add_mulVec, hpK_ker, hWpK0, add_zero, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hbj_orth : b j ∈ Kᗮ := by
      have heq : b j = oK := by
        ext k
        have hk := congrFun hpK0 k
        simp only [Pi.zero_apply] at hk
        change (b j).ofLp k = (b j - pK).ofLp k
        rw [WithLp.ofLp_sub, Pi.sub_apply, hk, sub_zero]
      exact heq ▸ hoK_mem
    ext k
    have hZk_mem : WithLp.toLp 2 (Zs.toMatrix *ᵥ Pi.single k (1 : ℝ)) ∈ K := by
      rw [hK_iff, mem_kerSubspace_iff, Matrix.mulVec_mulVec, hXZ0, Matrix.zero_mulVec]
    have hinner0 : inner ℝ (WithLp.toLp 2 (Zs.toMatrix *ᵥ Pi.single k (1 : ℝ))) (b j) = 0 :=
      hbj_orth _ hZk_mem
    have hdot0 : bVec j ⬝ᵥ (Zs.toMatrix *ᵥ Pi.single k (1 : ℝ)) = 0 := by
      rw [dotProduct_comm]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, bVec,
        mul_comm] using hinner0
    rw [Zs.isSymm_toMatrix.dotProduct_mulVec_comm, single_dotProduct, one_mul] at hdot0
    exact hdot0
  let c : Q → Q → ℝ := fun i j ↦ bVec i ⬝ᵥ (Zs.toMatrix *ᵥ bVec j)
  have hc_symm : ∀ i j : Q, c i j = c j i := fun i j ↦ by
    dsimp only [c]
    rw [Zs.isSymm_toMatrix.dotProduct_mulVec_comm, dotProduct_comm]
  have hc_zero_of_eig : ∀ i j : Q, (μ i = 0 ∨ μ j = 0) → c i j = 0 := by
    rintro i j (hi | hj)
    · rw [hc_symm]; dsimp only [c]; rw [hWs_orth_of_eig_zero i hi, dotProduct_zero]
    · dsimp only [c]; rw [hWs_orth_of_eig_zero j hj, dotProduct_zero]
  let a : Q → Q → ℝ := fun i j ↦ if μ i = 0 ∨ μ j = 0 then 0 else c i j / (μ i + μ j)
  have ha_symm : ∀ i j : Q, a i j = a j i := fun i j ↦ by
    dsimp only [a]
    by_cases hij : μ i = 0 ∨ μ j = 0
    · have hji : μ j = 0 ∨ μ i = 0 := hij.symm
      simp [hij, hji]
    · have hji : ¬ (μ j = 0 ∨ μ i = 0) := fun h ↦ hij h.symm
      simp [hij, hji, hc_symm i j, add_comm]
  have ha_mul : ∀ i j : Q, a i j * (μ i + μ j) = c i j := fun i j ↦ by
    dsimp only [a]
    split_ifs with h
    · rw [zero_mul, hc_zero_of_eig i j h]
    · rw [not_or] at h
      have hpos_sum : μ i + μ j ≠ 0 := by
        have hi := lt_of_le_of_ne (hμ_nn i) (Ne.symm h.1)
        have hj := lt_of_le_of_ne (hμ_nn j) (Ne.symm h.2)
        linarith
      exact div_mul_cancel₀ _ hpos_sum
  let Ymat : Matrix Q Q ℝ :=
    ∑ i : Q, ∑ j : Q, a i j • Matrix.vecMulVec (bVec i) (bVec j)
  have hY_symm : Ymat.IsSymm := by
    rw [Matrix.IsSymm]
    simp only [Ymat, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_symm i j]
  let Ys : Matrix.SymmFrobenius Q := Matrix.SymmFrobenius.ofIsSymm Ymat hY_symm
  have hX_eig_nz : ∀ i : Q, μ i ≠ 0 → Xs.toMatrix *ᵥ bVec i = 0 := fun i hi ↦ by
    have hsm : μ i • (Xs.toMatrix *ᵥ bVec i) = 0 := by
      rw [← Matrix.mulVec_smul, ← hb_eig i, Matrix.mulVec_mulVec, hXW0, Matrix.zero_mulVec]
    exact (smul_eq_zero.mp hsm).resolve_left hi
  have hXY : Xs.toMatrix * Ymat = 0 := by
    simp only [Ymat, Matrix.mul_sum, Matrix.mul_smul, mul_vecMulVec]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : μ i = 0 ∨ μ j = 0
    · simp [a, hij]
    · rw [not_or] at hij
      ext p q; simp [hX_eig_nz i hij.1]
  have hYX : Ymat * Xs.toMatrix = 0 := by
    simp only [Ymat, Matrix.sum_mul, Matrix.smul_mul, vecMulVec_mul_of_isSymm Xs.isSymm_toMatrix]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : μ i = 0 ∨ μ j = 0
    · simp [a, hij]
    · rw [not_or] at hij
      ext p q; simp [hX_eig_nz j hij.2]
  have hWY_ZW : Ws.toMatrix * Ymat + Ymat * Ws.toMatrix = Zs.toMatrix := by
    have hleft : Ws.toMatrix * Ymat =
        ∑ i : Q, ∑ j : Q, (a i j * μ i) • Matrix.vecMulVec (bVec i) (bVec j) := by
      simp only [Ymat, Matrix.mul_sum, Matrix.mul_smul, mul_vecMulVec, hb_eig]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ext p q
      simp [Matrix.vecMulVec_apply]; ring
    have hright : Ymat * Ws.toMatrix =
        ∑ i : Q, ∑ j : Q, (a i j * μ j) • Matrix.vecMulVec (bVec i) (bVec j) := by
      simp only [Ymat, Matrix.sum_mul, Matrix.smul_mul,
        vecMulVec_mul_of_isSymm Ws.isSymm_toMatrix, hb_eig]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ext p q
      simp [Matrix.vecMulVec_apply]; ring
    have hsum_c : Ws.toMatrix * Ymat + Ymat * Ws.toMatrix =
        ∑ i : Q, ∑ j : Q, c i j • Matrix.vecMulVec (bVec i) (bVec j) := by
      rw [hleft, hright, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, ← mul_add, ha_mul i j]
    rw [hsum_c]
    ext p q
    let e_q : Q → ℝ := Pi.single q 1
    have hmul_eq : (∑ i : Q, ∑ j : Q, c i j • Matrix.vecMulVec (bVec i) (bVec j)) *ᵥ e_q =
        Zs.toMatrix *ᵥ e_q := by
      calc (∑ i : Q, ∑ j : Q, c i j • Matrix.vecMulVec (bVec i) (bVec j)) *ᵥ e_q
        _ = ∑ i : Q, ∑ j : Q, c i j • ((bVec j ⬝ᵥ e_q) • bVec i) := by
            simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            ext r
            simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
              smul_eq_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j : Q, (bVec j ⬝ᵥ e_q) • (∑ i : Q, c i j • bVec i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, smul_smul, mul_comm]
        _ = ∑ j : Q, (bVec j ⬝ᵥ e_q) • (Zs.toMatrix *ᵥ bVec j) := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (hb_repr (Zs.toMatrix *ᵥ bVec j))
        _ = Zs.toMatrix *ᵥ (∑ j : Q, (bVec j ⬝ᵥ e_q) • bVec j) := by
            rw [Matrix.mulVec_sum]
            refine Finset.sum_congr rfl fun j _ ↦ (Matrix.mulVec_smul _ _ _).symm
        _ = Zs.toMatrix *ᵥ e_q := by rw [hb_repr]
    have hp := congrFun hmul_eq p
    simpa only [Matrix.mulVec_single, e_q, MulOpposite.op_one, one_smul, Matrix.col_apply]
      using hp
  refine ⟨Ys,
    Matrix.SymmFrobenius.toMatrix_injective ?_, Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  · simpa only [toMatrix_symmAnticomm, map_zero] using
      hXY.symm ▸ hYX.symm ▸ (add_zero (0 : Matrix Q Q ℝ))
  · rw [toMatrix_symmAnticomm]
    exact hWY_ZW

end SpectralLeftKernel

/-! ### 2. General rank-deficiency theorem without Assumption jj) -/

section RankFailure

private lemma toMatrix_vanishes_of_mem_span_normZeroFace {P ι σ : Type*} [Fintype P]
    {τ : ι → P → ℝ} {J_part : σ → Finset ι} {s : σ} {Zext : Matrix.SymmFrobenius P}
    (hZ : Zext ∈ Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s)) :
    ∀ k ∉ activeSupport τ J_part s, ∀ q : P, Zext.toMatrix k q = 0 := by
  induction hZ using Submodule.span_induction with
  | mem A hA =>
      obtain ⟨t, ht, rfl⟩ := hA
      intro k hk q
      simp [apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport ht hk]
  | zero => intro _ _ _; simp
  | add A B _ _ hA hB => intro k hk q; simp [hA k hk q, hB k hk q]
  | smul r A _ hA => intro k hk q; simp [hA k hk q]

private lemma principalSubmatrix_mul_eq_zero_of_mem_span_normZeroFace {P ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) {s : σ} (hs : s ∈ S)
    {Zext : Matrix.SymmFrobenius P}
    (hZ : Zext ∈ Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s)) :
    (principalSubmatrix (activeSupport τ J_part s) X₀).toMatrix *
      (principalSubmatrix (activeSupport τ J_part s) Zext).toMatrix = 0 := by
  classical
  let P_s := activeSupport τ J_part s
  let Xs := principalSubmatrix P_s X₀
  have hker := kerSubspace_principalSubmatrix_activeSupport hX₀ hne hJ hmax hs
  have hXs_tau : ∀ t ∈ normZeroFace τ J_part s,
      Xs.toMatrix *ᵥ (fun k : ↥P_s ↦ t k.1) = 0 := fun t ht ↦ by
    rw [normZeroFace_def, ← Finset.coe_image, Finset.coe_image,
      mem_convexHull_image_finset_iff] at ht
    obtain ⟨w, -, -, hw_eq⟩ := ht
    have hmem_span : (fun k : ↥P_s ↦ t k.1) ∈
        Submodule.span ℝ (Set.range fun j : ↥(J_part s) ↦ fun k : ↥P_s ↦ τ j.1 k.1) := by
      have hvec : (fun k : ↥P_s ↦ t k.1) =
          ∑ j : ↥(J_part s), w j • (fun k : ↥P_s ↦ τ j.1 k.1) := by
        ext k
        have hk := congrFun hw_eq k.1
        rw [← Finset.sum_coe_sort (s := J_part s)] at hk
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk.symm
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hker] at hmem_span
    exact LinearMap.mem_ker.mp hmem_span
  induction hZ using Submodule.span_induction with
  | mem A hA =>
      obtain ⟨t, ht, rfl⟩ := hA
      ext i j
      have hmv := congrFun (hXs_tau t ht) i
      simp only [Matrix.mul_apply, Matrix.zero_apply, toMatrix_principalSubmatrix_apply,
        toMatrix_rankOneSymm_apply] at hmv ⊢
      calc ∑ q : ↥P_s, Xs.toMatrix i q * (t q.1 * t j.1)
        _ = (∑ q : ↥P_s, Xs.toMatrix i q * t q.1) * t j.1 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun q _ ↦ (mul_assoc _ _ _).symm
        _ = (Xs.toMatrix *ᵥ (fun q : ↥P_s ↦ t q.1)) i * t j.1 := rfl
        _ = 0 := by rw [hmv, Pi.zero_apply, zero_mul]
  | zero => simp
  | add A B _ _ hA hB => rw [map_add, map_add, Matrix.mul_add, hA, hB, add_zero]
  | smul r A _ hA => rw [map_smul, map_smul, Matrix.mul_smul, hA, smul_zero]

/-- **Necessity of Assumption jj) in Proposition 5.1 (`\label{S-5}`, lines 924–925)**: under the
remaining hypotheses of Proposition 5.1, if Assumption jj) fails
(`¬ IsFaceSpanIndependent τ S J_part`), then `jacobianOmegaMatrix z⁰` has strictly deficient row
rank `(jacobianOmegaMatrix z⁰).rank < m` (`m = Fintype.card (OmegaRowIdx P τ S J_part)`) and
`jacobianOmegaMap z⁰` is not surjective. -/
theorem proposition_PP10_rank_lt_of_not_isFaceSpanIndependent {P ι σ : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hXU : (X₀, U₀) ∈ copositiveComplementaritySet P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hnot_ind : ¬ IsFaceSpanIndependent τ S J_part)
    {U₀_part : σ → Matrix.SymmFrobenius P}
    (hU₀_face : ∀ s ∈ S, U₀_part s ∈ faceCpCone τ J_part s)
    (hU₀_sum : U₀ = ∑ s ∈ S, U₀_part s)
    (hiii : ∀ s ∈ S,
      principalSubmatrix (activeSupport τ J_part s) X₀ +
        principalSubmatrix (activeSupport τ J_part s) (U₀_part s) ∈
          interior (ProperCone.psdCone ↥(activeSupport τ J_part s) :
            Set (Matrix.SymmFrobenius ↥(activeSupport τ J_part s)))) :
    let z0 := zZeroParam X₀ U₀_part (τ := τ) (S := S) (J_part := J_part)
    (jacobianOmegaMatrix z0).rank < Fintype.card (OmegaRowIdx P τ S J_part) ∧
      ¬ Function.Surjective (jacobianOmegaMap z0) := by
  classical
  intro z0
  have hX₀ : X₀ ∈ copositiveCone P := hXU.1
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  have hU₀_cp : ∀ s ∈ S, U₀_part s ∈ cpCone P := fun s hs ↦
    faceCpCone_le_cpCone (fun j hj k ↦ (hτ j (hmax.1.part_subset hs hj)).1.1 k) (hU₀_face s hs)
  have hinner_part0 : ∀ s ∈ S, inner ℝ X₀ (U₀_part s) = 0 := by
    have hsum0 : ∑ s ∈ S, inner ℝ X₀ (U₀_part s) = 0 := by
      rw [← inner_sum, ← hU₀_sum, hXU.2.2]
    have hnn : ∀ s ∈ S, 0 ≤ inner ℝ X₀ (U₀_part s) := fun s hs ↦ by
      rw [real_inner_comm]; exact (innerDual_cpCone P ▸ hX₀) (hU₀_cp s hs)
    exact fun s hs ↦ (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 s hs
  have hdep := hnot_ind
  rw [isFaceSpanIndependent_def, iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hdep
  push Not at hdep
  obtain ⟨T, f, hf_mem, hf_sum, s₀, hs₀_mem, hs₀_ne⟩ := hdep
  let Zext : ↥S → Matrix.SymmFrobenius P := fun s ↦ if s ∈ T then f s else 0
  have hZext_mem : ∀ s : ↥S,
      Zext s ∈ Submodule.span ℝ (rankOneSymm '' normZeroFace τ J_part s.1) := fun s ↦ by
    dsimp only [Zext]; split_ifs with hs
    · exact hf_mem s hs
    · exact Submodule.zero_mem _
  have hZext_sum : ∑ s : ↥S, Zext s = 0 := by
    have hsub1 : ∑ s : ↥S, Zext s = ∑ s ∈ T, Zext s :=
      (Finset.sum_subset (Finset.subset_univ T) fun s _ hnot ↦ by simp [Zext, hnot]).symm
    have hsub2 : ∑ s ∈ T, Zext s = ∑ s ∈ T, f s :=
      Finset.sum_congr rfl fun s hs ↦ by simp [Zext, hs]
    exact hsub1.trans (hsub2.trans hf_sum)
  have hZext_ne : Zext s₀ ≠ 0 := by
    change (if s₀ ∈ T then f s₀ else 0) ≠ 0
    simpa only [hs₀_mem, ↓reduceIte] using hs₀_ne
  let Zs : ∀ s : ↥S, Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1) :=
    fun s ↦ principalSubmatrix (activeSupport τ J_part s.1) (Zext s)
  have hZs_ext : ∀ s : ↥S,
      zeroExtendSubmatrix (activeSupport τ J_part s.1) (Zs s) = Zext s := fun s ↦
    zeroExtendSubmatrix_principalSubmatrix_of_vanishes _
      (toMatrix_vanishes_of_mem_span_normZeroFace (hZext_mem s))
  have hZs_ne : Zs s₀ ≠ 0 := fun h0 ↦ by
    have he := hZs_ext s₀
    rw [h0, map_zero] at he
    exact hZext_ne he.symm
  have hY_ex : ∀ s : ↥S, ∃ Ys : Matrix.SymmFrobenius ↥(activeSupport τ J_part s.1),
      symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) X₀) Ys = 0 ∧
      symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1)) Ys = Zs s := by
    intro s
    let P_s := activeSupport τ J_part s.1
    let Xs := principalSubmatrix P_s X₀
    let Ws := principalSubmatrix P_s (U₀_part s.1)
    have hXs_psd : Xs.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp
      (principalSubmatrix_activeSupport_mem_psdCone hX₀ hτ hmax.1 hJne s.2)
    have hWs_psd : Ws.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp
      (cpCone_le_psdCone ↥P_s (principalSubmatrix_mem_cpCone P_s (hU₀_cp s.1 s.2)))
    have hinner_XW : inner ℝ Ws Xs = 0 := by
      rw [real_inner_comm, ← inner_zeroExtendSubmatrix_left,
        zeroExtendSubmatrix_principalSubmatrix_of_mem_faceCpCone (hU₀_face s.1 s.2)]
      exact hinner_part0 s.1 s.2
    have hWX0 : Ws.toMatrix * Xs.toMatrix = 0 :=
      (hWs_psd.trace_mul_eq_zero_iff hXs_psd).mp
        ((Matrix.SymmFrobenius.inner_eq_trace_mul Ws Xs).symm.trans hinner_XW)
    have hadd : (Xs.toMatrix + Ws.toMatrix).PosDef := by
      simpa only [map_add] using ProperCone.mem_interior_psdCone_iff.mp (hiii s.1 s.2)
    have hXZ0 : Xs.toMatrix * (Zs s).toMatrix = 0 :=
      principalSubmatrix_mul_eq_zero_of_mem_span_normZeroFace hX₀ hne hJ hmax s.2 (hZext_mem s)
    exact exists_anticomm_zero_and_anticomm_eq hXs_psd hWs_psd hWX0 hadd hXZ0
  choose Y hXY_zero hWY_eq using hY_ex
  have hY_ne : Y s₀ ≠ 0 := fun h0 ↦ by
    have h := hWY_eq s₀
    rw [h0, symmAnticomm_zero_right] at h
    exact hZs_ne h.symm
  let v : OmegaRowIdx P τ S J_part → ℝ := omegaCodomainToVec Y
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hY0 := (omegaCodomainLinearEquiv P τ S J_part).injective (h0.trans (map_zero _).symm)
    exact hY_ne (congrFun hY0 s₀)
  have horth_Y : ∀ dz : OmegaParam P τ S J_part,
      ∑ s : ↥S, inner ℝ (Y s) (jacobianOmegaMap z0 dz s) = 0 := fun dz ↦ by
    have hterm : ∀ s : ↥S, inner ℝ (Y s) (jacobianOmegaMap z0 dz s) =
        (1 / 2 : ℝ) * inner ℝ dz.1 (Zext s) := fun s ↦ by
      have hz1 : z0.1 = X₀ := rfl
      have hz2 : z0.2 s = principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1) := rfl
      have h1 : inner ℝ (Y s)
          (symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) X₀) (dz.2 s)) = 0 := by
        rw [inner_symmAnticomm_left, hXY_zero s, inner_zero_left]
      have h2 : inner ℝ (Y s)
          (symmAnticomm (principalSubmatrix (activeSupport τ J_part s.1) dz.1)
            (principalSubmatrix (activeSupport τ J_part s.1) (U₀_part s.1))) =
          inner ℝ dz.1 (Zext s) := by
        rw [symmAnticomm_comm (principalSubmatrix _ dz.1), inner_symmAnticomm_left, hWY_eq s,
          real_inner_comm, ← inner_zeroExtendSubmatrix_left, hZs_ext s]
      simp only [jacobianOmegaMap_apply, hz1, hz2,
        inner_smul_right, inner_add_right, h1, h2, zero_add]
    simp_rw [hterm, ← Finset.mul_sum, ← inner_sum, hZext_sum, inner_zero_right, mul_zero]
  have hT_ker : (jacobianOmegaMatrix z0)ᵀ *ᵥ v = 0 := by
    ext c
    have hdz := horth_Y (omegaVecToParam (Pi.single c 1))
    have hdot : v ⬝ᵥ (jacobianOmegaMatrix z0 *ᵥ omegaParamToVec
        (omegaVecToParam (Pi.single c 1))) =
        ∑ s : ↥S, inner ℝ (Y s) (jacobianOmegaMap z0 (omegaVecToParam (Pi.single c 1)) s) := by
      rw [← omegaCodomainToVec_jacobianOmegaMap]
      change ∑ sr : OmegaRowIdx P τ S J_part,
        v sr * omegaCodomainToVec (jacobianOmegaMap z0 (omegaVecToParam (Pi.single c 1))) sr = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hYs : blockSvec s.1 (Y s) = fun w ↦ v ⟨s, w⟩ := by
        ext w; simp [v, omegaCodomainToVec_apply]
      rw [← dotProduct_blockSvec_eq_inner s.1 (Y s)
        (jacobianOmegaMap z0 (omegaVecToParam (Pi.single c 1)) s), hYs]; rfl
    rw [hdz, omegaParamToVec_omegaVecToParam, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] at hdot
    simpa only [dotProduct_single, mul_one, Pi.zero_apply] using hdot
  have hrank_lt : (jacobianOmegaMatrix z0).rank < Fintype.card (OmegaRowIdx P τ S J_part) := by
    let T := Matrix.mulVecLin (jacobianOmegaMatrix z0)ᵀ
    have hdim := LinearMap.finrank_range_add_finrank_ker T
    have hspan_le : Submodule.span ℝ ({v} : Set (OmegaRowIdx P τ S J_part → ℝ)) ≤
        LinearMap.ker T :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hT_ker))
    have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker T) := by
      simpa only [finrank_span_singleton hv_ne] using Submodule.finrank_mono hspan_le
    have hrange_eq : Module.finrank ℝ (LinearMap.range T) = (jacobianOmegaMatrix z0).rank := by
      rw [← Matrix.rank_transpose]; rfl
    rw [Module.finrank_fintype_fun_eq_card, hrange_eq] at hdim
    linarith
  refine ⟨hrank_lt, fun hsurj ↦ ?_⟩
  obtain ⟨dz, hdz⟩ := hsurj Y
  have hsum0 := horth_Y dz
  rw [hdz] at hsum0
  have hnn : ∀ s : ↥S, 0 ≤ inner ℝ (Y s) (Y s) := fun s ↦ real_inner_self_nonneg
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hnn s).mp hsum0 s₀ (Finset.mem_univ s₀)
  exact hY_ne (inner_self_eq_zero.mp h0)

/-- **Concrete $4 \times 4$ rank-deficiency check without Assumption jj) (`\label{S-5}`,
lines 924–925)**: on the $4 \times 4$ pair `(nonUniqueDecompX0, nonUniqueDecompU0)` with
decomposition `nonUniqueDecompU1`, $m = 12$ and condition iii) of Proposition 3.3 holds on all
four cliques, yet `(jacobianOmegaMatrix z⁰).rank ≤ 10 < 12` and `jacobianOmegaMap z⁰` fails to be
surjective. -/
theorem counterexample_jacobian_rank_lt_without_assumption_jj :
    let S : Finset (Fin 4) := Finset.univ
    let z0 := zZeroParam nonUniqueDecompX0 nonUniqueDecompU1
      (τ := nonUniqueDecompTau) (S := S) (J_part := nonUniqueDecompPart)
    Fintype.card (OmegaRowIdx (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart) = 12 ∧
    Fintype.card (OmegaColIdx (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart) = 22 ∧
    (∀ s ∈ S,
      principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
          nonUniqueDecompX0 +
        principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
          (nonUniqueDecompU1 s) ∈
          interior (ProperCone.psdCone
            ↥(activeSupport nonUniqueDecompTau nonUniqueDecompPart s) :
            Set (Matrix.SymmFrobenius
              ↥(activeSupport nonUniqueDecompTau nonUniqueDecompPart s)))) ∧
    (jacobianOmegaMatrix z0).rank ≤ 10 ∧
    (jacobianOmegaMatrix z0).rank < 12 ∧
    ¬ Function.Surjective (jacobianOmegaMap z0) := by
  intro S z0
  obtain ⟨hcomp, hne, hJ, hmax, -, hnot_jj, ⟨hU1_mem, hU1_sum⟩, -⟩ :=
    counterexample_nonUniqueDecomp_without_assumption_jj
  have hact_eq : ∀ s : Fin 4,
      activeSupport nonUniqueDecompTau nonUniqueDecompPart s = nonUniqueDecompPart s := by
    intro s; ext k
    rw [mem_activeSupport_iff]
    refine ⟨fun ⟨j, hj, hk⟩ ↦ ?_, fun hk ↦ ⟨k, hk, ?_⟩⟩
    · have hk' := (mem_vecSupp_iff.mp hk)
      rw [nonUniqueDecompTau_def, Pi.single_apply] at hk'
      split_ifs at hk' with hjk
      · exact hjk ▸ hj
      · exact absurd rfl hk'
    · rw [mem_vecSupp_iff, nonUniqueDecompTau_def]
      simp
  have hcard_each : ∀ s : Fin 4,
      (activeSupport nonUniqueDecompTau nonUniqueDecompPart s).card = 2 := fun s ↦ by
    rw [hact_eq s]
    fin_cases s <;> simp [nonUniqueDecompPart_def]
  have hcard_row :
      Fintype.card (OmegaRowIdx (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart) = 12 := by
    rw [card_omegaRowIdx]
    simp_rw [hcard_each]
    decide
  have hcard_col :
      Fintype.card (OmegaColIdx (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart) = 22 := by
    rw [card_omegaColIdx]
    simp_rw [hcard_each]
    decide
  have hX_zero : ∀ s : Fin 4,
      principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
        nonUniqueDecompX0 = 0 := fun s ↦ by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i ∈ nonUniqueDecompPart s := (hact_eq s) ▸ hi
    have hj' : j ∈ nonUniqueDecompPart s := (hact_eq s) ▸ hj
    change nonUniqueDecompX0.toMatrix i j = 0
    rw [nonUniqueDecompPart_def] at hi' hj'
    rw [nonUniqueDecompX0_def, map_add, Matrix.add_apply]
    fin_cases s <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hi' hj' ⊢
  have hiii : ∀ s ∈ S,
      principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
          nonUniqueDecompX0 +
        principalSubmatrix (activeSupport nonUniqueDecompTau nonUniqueDecompPart s)
          (nonUniqueDecompU1 s) ∈
          interior (ProperCone.psdCone
            ↥(activeSupport nonUniqueDecompTau nonUniqueDecompPart s) :
            Set (Matrix.SymmFrobenius
              ↥(activeSupport nonUniqueDecompTau nonUniqueDecompPart s))) := by
    intro s _
    rw [hX_zero s, zero_add, ProperCone.mem_interior_psdCone_iff]
    let P_s := activeSupport nonUniqueDecompTau nonUniqueDecompPart s
    let Ws := principalSubmatrix P_s (nonUniqueDecompU1 s)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Ws.isHermitian_toMatrix fun v hv0 ↦ ?_
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv0
    have hk₀_part : k₀.1 ∈ nonUniqueDecompPart s := (hact_eq s) ▸ k₀.2
    have hdiag_mem : (k₀.1, k₀.1) ∈ upperPairs (nonUniqueDecompPart s) :=
      mem_upperPairs_iff.mpr ⟨hk₀_part, hk₀_part, le_rfl⟩
    have hquad_sum : v ⬝ᵥ (Ws.toMatrix *ᵥ v) =
        ∑ p ∈ upperPairs (nonUniqueDecompPart s),
          v ⬝ᵥ ((principalSubmatrix P_s
            (rankOneSymm (nonUniqueDecompTau p.1 + nonUniqueDecompTau p.2))).toMatrix *ᵥ v) := by
      dsimp only [Ws]
      rw [nonUniqueDecompU1_def, map_sum, map_sum, Matrix.sum_mulVec, dotProduct_sum]
    have hterm_eq : ∀ p : Fin 4 × Fin 4,
        v ⬝ᵥ ((principalSubmatrix P_s
          (rankOneSymm (nonUniqueDecompTau p.1 + nonUniqueDecompTau p.2))).toMatrix *ᵥ v) =
          (∑ q : ↥P_s, v q * (nonUniqueDecompTau p.1 q.1 + nonUniqueDecompTau p.2 q.1)) ^ 2 :=
      fun p ↦ by
        simp only [dotProduct, Matrix.mulVec, toMatrix_principalSubmatrix_apply,
          toMatrix_rankOneSymm_apply, Pi.add_apply, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [star_trivial, hquad_sum]
    refine Finset.sum_pos' (fun p _ ↦ by rw [hterm_eq p]; exact sq_nonneg _)
      ⟨(k₀.1, k₀.1), hdiag_mem, ?_⟩
    rw [hterm_eq]
    have hsum_k₀ :
        ∑ q : ↥P_s, v q * (nonUniqueDecompTau k₀.1 q.1 + nonUniqueDecompTau k₀.1 q.1) =
          2 * v k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp only [nonUniqueDecompTau_def, Pi.single_apply, ↓reduceIte]; ring
      · intro q _ hqk
        have hne : q.1 ≠ k₀.1 := fun h ↦ hqk (Subtype.ext h)
        simp [nonUniqueDecompTau_def, hne]
      · intro hnot
        exact absurd (Finset.mem_univ k₀) hnot
    rw [hsum_k₀]
    exact sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hk₀)
  obtain ⟨hrank_lt, hnot_surj⟩ := proposition_PP10_rank_lt_of_not_isFaceSpanIndependent
    hcomp hne hJ hmax hnot_jj hU1_mem hU1_sum hiii
  rw [hcard_row] at hrank_lt
  have hrank_le_10 : (jacobianOmegaMatrix z0).rank ≤ 10 := by
    let eCod := omegaCodomainLinearEquiv (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart
    let LX : Matrix.SymmFrobenius (Fin 4) →ₗ[ℝ]
        (OmegaRowIdx (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart → ℝ) :=
      { toFun := fun dX ↦ eCod (jacobianOmegaMap z0 ⟨dX, 0⟩)
        map_add' := fun A B ↦ by
          have hadd : (⟨A + B, 0⟩ :
              OmegaParam (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart) =
              ⟨A, 0⟩ + ⟨B, 0⟩ := by ext <;> simp
          rw [hadd, map_add, map_add]
        map_smul' := fun c A ↦ by
          have hsm : (⟨c • A, 0⟩ :
              OmegaParam (Fin 4) nonUniqueDecompTau S nonUniqueDecompPart) =
              c • ⟨A, 0⟩ := by ext <;> simp
          rw [hsm, map_smul, map_smul, RingHom.id_apply] }
    have hrange_le :
        LinearMap.range (Matrix.mulVecLin (jacobianOmegaMatrix z0)) ≤ LinearMap.range LX := by
      rintro _ ⟨w, rfl⟩
      refine ⟨(omegaVecToParam w).1, ?_⟩
      change eCod (jacobianOmegaMap z0 ⟨(omegaVecToParam w).1, 0⟩) = _
      have hvec := omegaCodomainToVec_jacobianOmegaMap z0 (omegaVecToParam w)
      rw [omegaParamToVec_omegaVecToParam] at hvec
      rw [Matrix.mulVecLin_apply, ← hvec]
      change eCod (jacobianOmegaMap z0 ⟨(omegaVecToParam w).1, 0⟩) =
        eCod (jacobianOmegaMap z0 (omegaVecToParam w))
      congr 1; funext s
      simp only [jacobianOmegaMap_apply, Pi.zero_apply,
        symmAnticomm_zero_right, zero_add]
      have hz1 : z0.1 = nonUniqueDecompX0 := rfl
      rw [hz1, hX_zero s.1, symmAnticomm_zero_left, zero_add]
    have hfin_symm : Module.finrank ℝ (Matrix.SymmFrobenius (Fin 4)) = 10 := by
      rw [(symmSvecLinearEquiv (Fin 4)).finrank_eq, Module.finrank_fintype_fun_eq_card,
        Matrix.card_upperTriIdx, Fintype.card_fin]
    exact (Submodule.finrank_mono hrange_le).trans
      ((LinearMap.finrank_range_le LX).trans hfin_symm.le)
  exact ⟨hcard_row, hcard_col, hiii, hrank_le_10, hrank_lt, hnot_surj⟩

end RankFailure

end Papers.arxiv_2404_17375
