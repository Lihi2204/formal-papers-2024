module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Sergazinov, Armeen Taeb, Irina
   Gaynanova, "A spectral method for multi-view subspace learning using the product of
   projections", arXiv:2410.19125 (v2), https://arxiv.org/abs/2410.19125. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19125.Defs
public import Papers.arxiv_2410_19125.Identifiability
public import Papers.arxiv_2410_19125.SpectrumPerturbation

import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Projection.SpectralPerturbation

/-!
# Multi-View Subspace Estimation Error for Product of Projections

Formalizes the multi-view (`K ≥ 1`) spectral decomposition and subspace estimation error analysis
(`Theorem thm:subspace_est_multiview`) for `arXiv:2410.19125v2`:

* `Papers.«arxiv-2410.19125».multiViewJointResidual`,
  `Papers.«arxiv-2410.19125».multiViewSymmProdProj_sub_eq_jointResidual`: exact algebraic
  perturbation expansion of `multiViewSymmProdProj P - multiViewSymmProdProj Phat` averaged over
  all permutations and proper view subsets with alternating sign `(-1) ^ (K - 1 - |S|)`.
* `Papers.«arxiv-2410.19125».isSymmetric_multiViewSymmProdProj`,
  `Papers.«arxiv-2410.19125».isSymmetric_toEuclideanLin_multiViewSymmProdProj`,
  `Papers.«arxiv-2410.19125».multiViewSymmProdProj_noiseless_decomp`,
  `Papers.«arxiv-2410.19125».multiViewSymmProdProj_population_spectrum`: symmetry, population
  orthogonality decomposition, strict contraction bound `μ < 1` on `Jᗮ`, and exact eigenvalue
  separation of `multiViewSymmProdProj`.
* `Papers.«arxiv-2410.19125».thm_subspace_est_multiview_joint`,
  `Papers.«arxiv-2410.19125».thm_subspace_est_multiview_indiv`,
  `Papers.«arxiv-2410.19125».thm_subspace_est_multiview`,
  `Papers.«arxiv-2410.19125».thm_subspace_est_multiview_canonical`: multi-view joint and
  individual subspace estimation error bounds (`Theorem thm:subspace_est_multiview`).

## Source correspondence

* `supplement1_technical_details_v0_arxiv_R1.tex` (Appendix A.5,
  lines 367–421): `thm:subspace_est_multiview`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19125

open scoped BigOperators InnerProductSpace Matrix

section PrivateHelpers

private theorem mul_toEuclideanLin_eq {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem inner_toEuclideanLin_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem isSymmetric_of_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) : A.toEuclideanLin.IsSymmetric := fun x y ↦ by
  rw [inner_toEuclideanLin_transpose, hA]

private theorem toEuclideanLin_orthProj_eq_self {n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    (orthProj S).toEuclideanLin x = x := by
  rw [toEuclideanLin_orthProj]; exact Submodule.starProjection_eq_self_iff.mpr hx

private theorem toEuclideanLin_orthProj_eq_zero_of_mem_orth {n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Sᗮ) :
    (orthProj S).toEuclideanLin x = 0 := by
  rw [toEuclideanLin_orthProj]; exact (S.starProjection_apply_eq_zero_iff).mpr hx

private theorem orthProj_mul_eq_zero {n : ℕ}
    {S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : S ⟂ T) :
    orthProj S * orthProj T = 0 :=
  (orthProj_mul_eq_zero_iff S T).mpr h

private theorem isSymmetric_mem_orthogonal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.toEuclideanLin.IsSymmetric) {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hV : ∀ v ∈ V, S.toEuclideanLin v ∈ V) :
    ∀ w ∈ Vᗮ, S.toEuclideanLin w ∈ Vᗮ := fun w hw v hv ↦ by
  rw [← hS v w]; exact hw _ (hV v hv)

private theorem norm_coe_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {S : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ S) (j : ι) : ‖(b j : E)‖ = 1 :=
  (Submodule.norm_coe (b j)).trans (b.orthonormal.norm_eq_one j)

private def combineOrthonormalBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r s : ℕ} (hE : Module.finrank ℝ E = n) (hrs : r + s = n)
    {S T : Submodule ℝ E} (hST : S ⟂ T) (b₁ : OrthonormalBasis (Fin r) ℝ S)
    (b₂ : OrthonormalBasis (Fin s) ℝ T) : OrthonormalBasis (Fin n) ℝ E :=
  let v : Fin n → E := fun k ↦
    if hk : (k : ℕ) < r then (b₁ ⟨k, hk⟩ : E) else (b₂ ⟨k - r, by omega⟩ : E)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [v, hi, hj, ↓reduceDIte]
    · rw [← Submodule.coe_inner]
      simpa [Fin.ext_iff] using (orthonormal_iff_ite.mp b₁.orthonormal) ⟨i, hi⟩ ⟨j, hj⟩
    · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
      simpa [hne] using hST.inner_eq (b₁ ⟨i, hi⟩).2 (b₂ ⟨j - r, by omega⟩).2
    · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simpa [hne] using hST.symm.inner_eq (b₂ ⟨i - r, by omega⟩).2 (b₁ ⟨j, hj⟩).2
    · rw [← Submodule.coe_inner]
      have hij : (⟨(i : ℕ) - r, by omega⟩ : Fin s) = ⟨(j : ℕ) - r, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simpa [hij] using (orthonormal_iff_ite.mp b₂.orthonormal) ⟨i - r, by omega⟩ ⟨j - r, by omega⟩
  OrthonormalBasis.mk hv <| le_of_eq (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hE]).symm

private theorem isTopLeftSingularBasis_symm_eq_topEigenspace {n rJ : ℕ}
    (hrJ_pos : 1 ≤ rJ) (hrJ_lt : rJ < n) {Shat : Matrix (Fin n) (Fin n) ℝ}
    (hShatT : Shatᵀ = Shat) (hShat : Shat.toEuclideanLin.IsSymmetric)
    {c : ℝ} (hc_pos : 0 < c)
    (hμ_bot : ∀ k : Fin n, rJ ≤ (k : ℕ) → |hShat.eigenvalues finrank_euclideanSpace_fin k| < c)
    (hShat_sv : c < Shat.singularValue (rJ - 1))
    {U : Matrix (Fin n) (Fin rJ) ℝ} (hU : Matrix.IsTopLeftSingularBasis Shat rJ U) :
    LinearMap.range U.toEuclideanLin =
      Submodule.span ℝ (Set.range fun j : Fin rJ ↦
        hShat.eigenvectorBasis finrank_euclideanSpace_fin ⟨j.1, by omega⟩) := by
  let Jhat := LinearMap.range U.toEuclideanLin
  let b := hShat.eigenvectorBasis finrank_euclideanSpace_fin
  let μ := hShat.eigenvalues finrank_euclideanSpace_fin
  let W_top := Submodule.span ℝ (Set.range fun j : Fin rJ ↦ b ⟨j.1, by omega⟩)
  have hJhat_dim : Module.finrank ℝ Jhat = rJ := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.1.rank_eq_card, Fintype.card_fin]
  have hW_dim : Module.finrank ℝ W_top = rJ := by
    have horth : Orthonormal ℝ (fun j : Fin rJ ↦ b ⟨j.1, by omega⟩) := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [Fin.ext_iff] using
        (orthonormal_iff_ite.mp b.orthonormal) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  let T_hat : Jhat →ₗ[ℝ] Jhat := (Shat * Shatᵀ).toEuclideanLin.restrict hU.2.1
  have hThat_symm : T_hat.IsSymmetric := fun x y ↦ by
    simp only [T_hat, LinearMap.restrict_apply, Submodule.coe_inner]
    rw [mul_toEuclideanLin_eq, mul_toEuclideanLin_eq, hShatT, ← hShat _ _, ← hShat _ _]
  let e := hThat_symm.eigenvectorBasis hJhat_dim
  have hJhat_le : Jhat ≤ W_top := by
    have hspan : Jhat ≤ Submodule.span ℝ (Set.range fun j : Fin rJ ↦
        (e j : EuclideanSpace ℝ (Fin n))) := fun x hx ↦ by
      have hval : x = ∑ j : Fin rJ, ⟪e j, ⟨x, hx⟩⟫_ℝ • (e j : EuclideanSpace ℝ (Fin n)) :=
        (congrArg Subtype.val (e.sum_repr' ⟨x, hx⟩)).symm.trans (by simp)
      rw [hval]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    let v : EuclideanSpace ℝ (Fin n) := (e j : EuclideanSpace ℝ (Fin n))
    have hv_norm : ‖v‖ = 1 := norm_coe_orthonormalBasis e j
    let α := hThat_symm.eigenvalues hJhat_dim j
    have hv_eig : (Shat * Shatᵀ).toEuclideanLin v = α • v :=
      congrArg Subtype.val (hThat_symm.apply_eigenvectorBasis hJhat_dim j)
    have hα_gt : c ^ 2 < α := by
      have hlow := hU.2.2.1 v (e j).2
      have hrJ0 : rJ ≠ 0 := by omega
      simp only [hrJ0, ↓reduceIte, hv_norm, mul_one, hShatT] at hlow
      have hsv_sq : c ^ 2 < ‖Shat.toEuclideanLin v‖ ^ 2 := by
        have hlt := lt_of_lt_of_le hShat_sv hlow; nlinarith
      have hinner_sq : ‖Shat.toEuclideanLin v‖ ^ 2 = α := by
        rw [← real_inner_self_eq_norm_sq, hShat v (Shat.toEuclideanLin v), real_inner_comm,
          show Shat.toEuclideanLin (Shat.toEuclideanLin v) = (Shat * Shatᵀ).toEuclideanLin v by
            rw [hShatT, mul_toEuclideanLin_eq],
          hv_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      linarith
    have hcoeff0 : ∀ k : Fin n, rJ ≤ (k : ℕ) → ⟪b k, v⟫_ℝ = 0 := fun k hk ↦ by
      have hbk : Shat.toEuclideanLin (b k) = μ k • b k :=
        hShat.apply_eigenvectorBasis finrank_euclideanSpace_fin k
      have hbk_sq : (Shat * Shatᵀ).toEuclideanLin (b k) = (μ k ^ 2) • b k := by
        rw [hShatT, mul_toEuclideanLin_eq, hbk, map_smul, hbk, smul_smul, ← sq]
      have heq_inner : α * ⟪b k, v⟫_ℝ = μ k ^ 2 * ⟪b k, v⟫_ℝ := by
        calc α * ⟪b k, v⟫_ℝ = ⟪b k, α • v⟫_ℝ := by rw [real_inner_smul_right]
          _ = ⟪b k, (Shat * Shatᵀ).toEuclideanLin v⟫_ℝ := by rw [hv_eig]
          _ = ⟪(Shat * Shatᵀ).toEuclideanLin (b k), v⟫_ℝ := by
              rw [mul_toEuclideanLin_eq, hShatT, ← hShat _ _, ← hShat _ _, ← mul_toEuclideanLin_eq]
          _ = μ k ^ 2 * ⟪b k, v⟫_ℝ := by rw [hbk_sq, real_inner_smul_left]
      have hlt : μ k ^ 2 < c ^ 2 := by
        have := hμ_bot k hk; rw [← sq_abs (μ k)]; nlinarith [abs_nonneg (μ k)]
      exact (mul_eq_zero.mp (by linarith : (α - μ k ^ 2) * ⟪b k, v⟫_ℝ = 0)).resolve_left
        (sub_ne_zero.mpr (by linarith))
    have hv_eq : v = ∑ i : Fin rJ, ⟪b ⟨i.1, by omega⟩, v⟫_ℝ • b ⟨i.1, by omega⟩ := by
      nth_rw 1 [← b.sum_repr' v]; symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin n ↦ (k : ℕ) < rJ)]
      have hzero_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) < rJ),
          ⟪b k, v⟫_ℝ • b k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        rw [hcoeff0 k hk, zero_smul]
      rw [hzero_sum, add_zero]
      exact Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
        (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    change v ∈ W_top; rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Submodule.eq_of_le_of_finrank_eq hJhat_le (hJhat_dim.trans hW_dim.symm)

private theorem list_prod_sub_eq_sum {n : ℕ} :
    ∀ (K : ℕ) (A B : Fin K → Matrix (Fin n) (Fin n) ℝ),
      (List.ofFn fun j : Fin K ↦ A j - B j).prod =
        ∑ S : Finset (Fin K), (-1 : ℝ) ^ (K - S.card) •
          (List.ofFn fun j : Fin K ↦ if j ∈ S then A j else B j).prod
  | 0, _, _ => by simp
  | K + 1, A, B => by
    have ih := list_prod_sub_eq_sum K (fun j ↦ A j.succ) (fun j ↦ B j.succ)
    rw [List.ofFn_succ, List.prod_cons, ih, sub_mul, Matrix.mul_sum, Matrix.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs =>
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun T : Finset (Fin (K + 1)) ↦ (0 : Fin (K + 1)) ∈ T)]
    congr 1
    · refine Finset.sum_bij (fun S _ ↦ insert 0 (S.map (Fin.succEmb K)))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
        (fun S₁ _ S₂ _ hEq ↦ by
          ext j; have hmem := congrArg (fun T : Finset (Fin (K + 1)) ↦ j.succ ∈ T) hEq
          simpa [Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero] using hmem)
        (fun T hT ↦ ⟨Finset.univ.filter (fun j : Fin K ↦ j.succ ∈ T), Finset.mem_univ _, by
          ext x; refine Fin.cases ?_ (fun j ↦ ?_) x
          · simp [(Finset.mem_filter.mp hT).2]
          · simp [Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero]⟩)
        fun S _ ↦ ?_
      have h0_not : (0 : Fin (K + 1)) ∉ S.map (Fin.succEmb K) := by
        simp [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero]
      have hcard : (insert (0 : Fin (K + 1)) (S.map (Fin.succEmb K))).card = S.card + 1 := by
        rw [Finset.card_insert_of_notMem h0_not, Finset.card_map]
      have hfun : (fun j : Fin K ↦ if j.succ ∈ insert (0 : Fin (K + 1))
            (S.map (Fin.succEmb K)) then A j.succ else B j.succ) =
          fun j : Fin K ↦ if j ∈ S then A j.succ else B j.succ := funext fun j ↦ by
        simp [Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero]
      rw [hcard, Nat.succ_sub_succ_eq_sub, List.ofFn_succ, List.prod_cons, hfun,
        Algebra.mul_smul_comm]
      simp only [Finset.mem_insert_self, ↓reduceIte]
    · refine Finset.sum_bij (fun S _ ↦ S.map (Fin.succEmb K))
        (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero]⟩)
        (fun _ _ _ _ hEq ↦ Finset.map_injective (Fin.succEmb K) hEq)
        (fun T hT ↦ ⟨Finset.univ.filter (fun j : Fin K ↦ j.succ ∈ T), Finset.mem_univ _, by
          ext x; refine Fin.cases ?_ (fun j ↦ ?_) x
          · simp [(Finset.mem_filter.mp hT).2]
          · simp [Finset.mem_map, Fin.coe_succEmb]⟩)
        fun S _ ↦ ?_
      have h0_not : (0 : Fin (K + 1)) ∉ S.map (Fin.succEmb K) := by
        simp [Finset.mem_map, Fin.coe_succEmb, Fin.succ_ne_zero]
      have hcard_le : S.card ≤ K := (Finset.card_le_univ S).trans_eq (Fintype.card_fin K)
      have hpow : (-1 : ℝ) ^ (K + 1 - (S.map (Fin.succEmb K)).card) =
          -((-1 : ℝ) ^ (K - S.card)) := by
        rw [Finset.card_map, show K + 1 - S.card = (K - S.card) + 1 by omega, pow_succ]; ring
      have hfun : (fun j : Fin K ↦ if j.succ ∈ S.map (Fin.succEmb K)
            then A j.succ else B j.succ) =
          fun j : Fin K ↦ if j ∈ S then A j.succ else B j.succ := funext fun j ↦ by
        simp [Finset.mem_map, Fin.coe_succEmb]
      rw [hpow, List.ofFn_succ, List.prod_cons, hfun, neg_smul, Algebra.mul_smul_comm]
      simp only [h0_not, ↓reduceIte]

private theorem list_prod_sub_sub_eq {n K : ℕ} (A B : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    (List.ofFn fun j : Fin K ↦ A j).prod - (List.ofFn fun j : Fin K ↦ A j - B j).prod =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin K))).filter (· ≠ Finset.univ),
        (-1 : ℝ) ^ (K - 1 - S.card) •
          (List.ofFn fun j : Fin K ↦ if j ∈ S then A j else B j).prod := by
  rw [list_prod_sub_eq_sum K A B,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Finset.univ : Finset (Fin K)))]
  have huniv_term : (-1 : ℝ) ^ (K - (Finset.univ : Finset (Fin K)).card) •
      (List.ofFn fun j : Fin K ↦ if j ∈ (Finset.univ : Finset (Fin K)) then A j else B j).prod =
      (List.ofFn fun j : Fin K ↦ A j).prod := by simp [Fintype.card_fin]
  have herase : (Finset.univ : Finset (Finset (Fin K))).erase Finset.univ =
      (Finset.univ : Finset (Finset (Fin K))).filter (· ≠ Finset.univ) := by
    ext S; simp [and_comm]
  rw [huniv_term, sub_add_cancel_left, ← Finset.sum_neg_distrib, herase]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hlt : S.card < K := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (Finset.mem_filter.mp hS).2)
  have hpow : -((-1 : ℝ) ^ (K - S.card)) = (-1 : ℝ) ^ (K - 1 - S.card) := by
    rw [show K - S.card = (K - 1 - S.card) + 1 by omega, pow_succ]; ring
  rw [← neg_smul, hpow]

private theorem list_reverse_ofFn {α : Type*} {K : ℕ} (f : Fin K → α) :
    (List.ofFn f).reverse = List.ofFn (fun j : Fin K ↦ f j.rev) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.length_reverse, List.length_ofFn] at h₁ h₂
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  simp only [List.length_ofFn, Fin.rev]
  exact congrArg f (Fin.ext (by dsimp; omega))

private theorem list_prod_orthProj_sup_add {n : ℕ}
    (J : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (L : List (Submodule ℝ (EuclideanSpace ℝ (Fin n))))
    (hL : L ≠ []) (hperp : ∀ S ∈ L, J ⟂ S) :
    (L.map fun S ↦ orthProj J + orthProj S).prod = orthProj J + (L.map orthProj).prod := by
  induction L with
  | nil => exact absurd rfl hL
  | cons S L ih =>
    cases L with
    | nil => simp
    | cons T L' =>
      have ih' := ih (List.cons_ne_nil T L') fun U hU ↦ hperp U (List.mem_cons_of_mem S hU)
      have hJS : J ⟂ S := hperp S List.mem_cons_self
      have hJT : J ⟂ T := hperp T (List.mem_cons_of_mem S List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, ih']
      simp only [List.map_cons, List.prod_cons, Matrix.add_mul, Matrix.mul_add,
        orthProj_mul_self J]
      rw [← Matrix.mul_assoc, orthProj_mul_eq_zero hJT, Matrix.zero_mul,
        orthProj_mul_eq_zero hJS.symm, add_zero, zero_add]

private theorem list_prod_orthProj_apply_mem_joint {n : ℕ}
    (J : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (L : List (Submodule ℝ (EuclideanSpace ℝ (Fin n))))
    (hL : L ≠ []) (hperp : ∀ S ∈ L, J ⟂ S)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ J) :
    (L.map orthProj).prod.toEuclideanLin v = 0 := by
  induction L with
  | nil => exact absurd rfl hL
  | cons S L ih =>
    cases L with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact toEuclideanLin_orthProj_eq_zero_of_mem_orth
        (fun w hw ↦ by rw [real_inner_comm]; exact (hperp S List.mem_cons_self).inner_eq hv hw)
    | cons T L' =>
      have ih' := ih (List.cons_ne_nil T L') fun U hU ↦ hperp U (List.mem_cons_of_mem S hU)
      rw [List.map_cons, List.prod_cons, mul_toEuclideanLin_eq, ih', map_zero]

private theorem list_prod_orthProj_norm_le {n : ℕ}
    (L : List (Submodule ℝ (EuclideanSpace ℝ (Fin n)))) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(L.map orthProj).prod.toEuclideanLin v‖ ≤ ‖v‖ := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.map_cons, List.prod_cons, mul_toEuclideanLin_eq, toEuclideanLin_orthProj,
      ContinuousLinearMap.coe_coe]
    exact (S.norm_starProjection_apply_le _).trans ih

private theorem list_prod_orthProj_norm_eq_imp {n : ℕ}
    (L : List (Submodule ℝ (EuclideanSpace ℝ (Fin n)))) (v : EuclideanSpace ℝ (Fin n))
    (h : ‖(L.map orthProj).prod.toEuclideanLin v‖ = ‖v‖) :
    (∀ S ∈ L, v ∈ S) ∧ (L.map orthProj).prod.toEuclideanLin v = v := by
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.map_cons, List.prod_cons, mul_toEuclideanLin_eq] at h ⊢
    set w := (L.map orthProj).prod.toEuclideanLin v
    have hw_le : ‖w‖ ≤ ‖v‖ := list_prod_orthProj_norm_le L v
    have hSw_le : ‖(orthProj S).toEuclideanLin w‖ ≤ ‖w‖ := by
      rw [toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe]
      exact S.norm_starProjection_apply_le w
    have hw_eq : ‖w‖ = ‖v‖ := le_antisymm hw_le (h ▸ hSw_le)
    obtain ⟨hmemL, hwv⟩ := ih hw_eq
    have hSv_norm : ‖(orthProj S).toEuclideanLin v‖ = ‖v‖ := by rwa [hwv] at h
    have hvS : v ∈ S := by
      rw [toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe] at hSv_norm
      have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection v S
      have hzero : ‖Sᗮ.starProjection v‖ = 0 :=
        sq_eq_zero_iff.mp (by rw [hSv_norm] at hpyth; linarith)
      have hdecomp := S.starProjection_add_starProjection_orthogonal v
      rw [norm_eq_zero.mp hzero, add_zero] at hdecomp
      rw [← hdecomp]; exact S.starProjection_apply_mem v
    have hSv : (orthProj S).toEuclideanLin v = v := toEuclideanLin_orthProj_eq_self hvS
    refine ⟨fun T hT ↦ ?_, by rw [hwv, hSv]⟩
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact hvS
    · exact hmemL T hT'

end PrivateHelpers

/-! ### 1. Multi-View Joint Residual and Algebraic Perturbation Identity -/

section AlgebraicPerturbation

/-- Repaired multi-view joint residual matrix
`((K! : ℝ)⁻¹) • ∑ π, ∑ S ≠ univ, (-1)^(K - 1 - |S|) • ∏ j, W_{π j}(S)`,
matching `multiViewSymmProdProj P - multiViewSymmProdProj Phat`. -/
def multiViewJointResidual {n K : ℕ} (P Phat : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Δ := fun k ↦ deltaMat (P k) (Phat k)
  ((Nat.factorial K : ℝ)⁻¹) •
    ∑ π : Equiv.Perm (Fin K),
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin K))).filter (· ≠ Finset.univ),
        (-1 : ℝ) ^ (K - 1 - S.card) •
          (List.ofFn fun j : Fin K ↦ multiViewFactor P Δ S (π j)).prod

/-- Definitional expansion of `multiViewJointResidual`. -/
theorem multiViewJointResidual_def {n K : ℕ}
    (P Phat : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    multiViewJointResidual P Phat =
      ((Nat.factorial K : ℝ)⁻¹) •
        ∑ π : Equiv.Perm (Fin K),
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin K))).filter (· ≠ Finset.univ),
            (-1 : ℝ) ^ (K - 1 - S.card) •
              (List.ofFn fun j : Fin K ↦
                multiViewFactor P (fun k ↦ deltaMat (P k) (Phat k)) S (π j)).prod := by
  rfl

/-- Exact multi-view perturbation identity:
`multiViewSymmProdProj P - multiViewSymmProdProj Phat = multiViewJointResidual P Phat`. -/
theorem multiViewSymmProdProj_sub_eq_jointResidual {n K : ℕ}
    (P Phat : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    multiViewSymmProdProj P - multiViewSymmProdProj Phat = multiViewJointResidual P Phat := by
  let Δ := fun k ↦ deltaMat (P k) (Phat k)
  rw [multiViewSymmProdProj_def, multiViewSymmProdProj_def, multiViewJointResidual_def,
    ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hPhat : (fun j : Fin K ↦ Phat (π j)) = fun j : Fin K ↦ P (π j) - Δ (π j) :=
    funext fun j ↦ by simp [Δ, deltaMat_def]
  rw [show (List.ofFn fun j : Fin K ↦ Phat (π j)).prod =
      (List.ofFn fun j : Fin K ↦ P (π j) - Δ (π j)).prod by rw [hPhat],
    list_prod_sub_sub_eq (fun j ↦ P (π j)) (fun j ↦ Δ (π j))]
  refine Finset.sum_bij (fun S' _ ↦ S'.map π.toEmbedding)
    (fun S' hS' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦ by
      have hlt : S'.card < K := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (Finset.mem_filter.mp hS').2)
      have hcard := congrArg Finset.card hEq
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard; omega⟩)
    (fun _ _ _ _ hEq ↦ Finset.map_injective π.toEmbedding hEq)
    (fun S hS ↦ ⟨S.map π.symm.toEmbedding,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦ by
        have hlt : S.card < K := by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (Finset.mem_filter.mp hS).2)
        have hcard := congrArg Finset.card hEq
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard; omega⟩,
      by ext x; simp⟩)
    fun S' _ ↦ ?_
  rw [Finset.card_map]
  have hfun : (fun j : Fin K ↦ if j ∈ S' then P (π j) else Δ (π j)) =
      fun j : Fin K ↦ multiViewFactor P Δ (S'.map π.toEmbedding) (π j) :=
    funext fun j ↦ by simp [multiViewFactor_def]
  rw [hfun]

/-- If every view matrix `P k` is symmetric (`(P k)ᵀ = P k`), then the permutation-averaged
product `multiViewSymmProdProj P` is symmetric (`(multiViewSymmProdProj P)ᵀ =
multiViewSymmProdProj P`). -/
theorem isSymmetric_multiViewSymmProdProj {n K : ℕ}
    {P : Fin K → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ k, (P k)ᵀ = P k) :
    (multiViewSymmProdProj P)ᵀ = multiViewSymmProdProj P := by
  rw [multiViewSymmProdProj_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1; refine Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun π ↦ ?_
  rw [Matrix.transpose_list_prod, List.map_ofFn]
  have hmap : (Matrix.transpose ∘ fun j : Fin K ↦ P (π j)) = fun j : Fin K ↦ P (π j) :=
    funext fun x ↦ hP (π x)
  have hfun : (fun j : Fin K ↦ P (π j.rev)) =
      fun j : Fin K ↦ P ((Equiv.mulRight Fin.revPerm π) j) :=
    funext fun j ↦ by simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  rw [hmap, list_reverse_ofFn, hfun]

/-- Operator-symmetry version of `isSymmetric_multiViewSymmProdProj`: if `∀ k, (P k)ᵀ = P k`,
then `(multiViewSymmProdProj P).toEuclideanLin.IsSymmetric`. -/
theorem isSymmetric_toEuclideanLin_multiViewSymmProdProj {n K : ℕ}
    {P : Fin K → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ k, (P k)ᵀ = P k) :
    (multiViewSymmProdProj P).toEuclideanLin.IsSymmetric :=
  isSymmetric_of_transpose_eq (isSymmetric_multiViewSymmProdProj hP)

end AlgebraicPerturbation

/-! ### 2. Population Decomposition and Spectrum of Multi-View Products -/

section PopulationSpectrum

/-- Under `IsMultiViewDecomp C J I` with `[NeZero K]`, the population symmetrized product of
projections splits orthogonally as `orthProj J + multiViewSymmProdProj (fun k ↦ orthProj (I k))`.
-/
theorem multiViewSymmProdProj_noiseless_decomp {n K : ℕ} [NeZero K]
    {C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {J : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsMultiViewDecomp C J I) :
    multiViewSymmProdProj (fun k ↦ orthProj (C k)) =
      orthProj J + multiViewSymmProdProj (fun k ↦ orthProj (I k)) := by
  obtain ⟨hC, hJI, -⟩ := (isMultiViewDecomp_def C J I).mp hdec
  have hP : ∀ k, orthProj (C k) = orthProj J + orthProj (I k) := fun k ↦ by
    rw [hC k, orthProj_sup_of_isOrtho (hJI k)]
  rw [multiViewSymmProdProj_def, multiViewSymmProdProj_def]
  have hterm : ∀ π : Equiv.Perm (Fin K),
      (List.ofFn fun j : Fin K ↦ orthProj (C (π j))).prod =
        orthProj J + (List.ofFn fun j : Fin K ↦ orthProj (I (π j))).prod := fun π ↦ by
    have hL : List.ofFn (fun j : Fin K ↦ I (π j)) ≠ [] := fun h ↦ by
      have hlen := congrArg List.length h
      rw [List.length_ofFn, List.length_nil] at hlen; exact NeZero.ne K hlen
    have h1 : (List.ofFn fun j : Fin K ↦ orthProj (C (π j))).prod =
        ((List.ofFn fun j : Fin K ↦ I (π j)).map fun S ↦ orthProj J + orthProj S).prod := by
      rw [List.map_ofFn]
      have hfun : (fun j : Fin K ↦ orthProj (C (π j))) =
          fun j : Fin K ↦ orthProj J + orthProj (I (π j)) := funext fun j ↦ hP (π j)
      rw [hfun]; rfl
    rw [h1, list_prod_orthProj_sup_add J _ hL fun S hS ↦ by
      rcases List.mem_ofFn.mp hS with ⟨j, rfl⟩; exact hJI (π j), List.map_ofFn]; rfl
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)), one_smul]

/-- Population spectrum of `S = multiViewSymmProdProj (fun k ↦ orthProj (C k))` under
`IsMultiViewDecomp C J I` (`[NeZero K]`): `S = orthProj J + multiViewSymmProdProj PI`, the
averaged individual alignment `μ` satisfies `0 ≤ μ < 1`, `S` acts as the identity on `J`,
preserves `Jᗮ` with operator norm at most `μ`, has top `rJ = finrank ℝ J` eigenvalues equal to `1`,
and has remaining eigenvalues in `[-μ, μ]`. -/
theorem multiViewSymmProdProj_population_spectrum {n K : ℕ} [NeZero K]
    {C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {J : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsMultiViewDecomp C J I) :
    let P := fun k ↦ orthProj (C k)
    let PI := fun k ↦ orthProj (I k)
    let S := multiViewSymmProdProj P
    let μ := ((Nat.factorial K : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin K),
        Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ PI (π j)).prod
    let rJ := Module.finrank ℝ J
    let hS : S.toEuclideanLin.IsSymmetric :=
      isSymmetric_toEuclideanLin_multiViewSymmProdProj fun k ↦ orthProj_transpose (C k)
    S = orthProj J + multiViewSymmProdProj PI ∧
    (0 ≤ μ ∧ μ < 1) ∧
    (∀ v ∈ J, S.toEuclideanLin v = v) ∧
    (∀ w ∈ Jᗮ, S.toEuclideanLin w ∈ Jᗮ ∧ ‖S.toEuclideanLin w‖ ≤ μ * ‖w‖) ∧
    (∀ k : Fin n, (k : ℕ) < rJ → hS.eigenvalues finrank_euclideanSpace_fin k = 1) ∧
    (∀ k : Fin n, rJ ≤ (k : ℕ) → |hS.eigenvalues finrank_euclideanSpace_fin k| ≤ μ) ∧
    (1 ≤ rJ → 1 ≤ S.singularValue (rJ - 1)) := by
  classical
  intro P PI S μ rJ hS
  have hS_eq : S = orthProj J + multiViewSymmProdProj PI :=
    multiViewSymmProdProj_noiseless_decomp hdec
  obtain ⟨_, hJI, hinf⟩ := (isMultiViewDecomp_def C J I).mp hdec
  have hM_le_one : ∀ π : Equiv.Perm (Fin K),
      Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ PI (π j)).prod ≤ 1 := fun π ↦ by
    rw [show (List.ofFn fun j : Fin K ↦ PI (π j)) =
        (List.ofFn fun j : Fin K ↦ I (π j)).map orthProj by rw [List.map_ofFn]; rfl]
    exact (Matrix.spectralNorm_le_iff zero_le_one).mpr fun v ↦
      (list_prod_orthProj_norm_le _ v).trans_eq (one_mul _).symm
  have hM_id_lt : Matrix.spectralNorm
      (List.ofFn fun j : Fin K ↦ PI ((1 : Equiv.Perm (Fin K)) j)).prod < 1 := by
    set M_id := (List.ofFn fun j : Fin K ↦ PI ((1 : Equiv.Perm (Fin K)) j)).prod
    refine lt_of_le_of_ne (hM_le_one 1) fun hEq ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0
      have hM0 : M_id = 0 := Subsingleton.elim _ _
      rw [hM0, Matrix.spectralNorm_zero] at hEq; norm_num at hEq
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
        Fin.cast finrank_euclideanSpace_fin.symm ⟨0, hn⟩
      let v := M_id.toEuclideanLin.rightSingularBasis i₀
      have hv_norm : ‖v‖ = 1 := M_id.toEuclideanLin.rightSingularBasis.norm_eq_one i₀
      have hMv_norm : ‖M_id.toEuclideanLin v‖ = ‖v‖ := by
        rw [LinearMap.norm_apply_rightSingularBasis, hv_norm]
        change M_id.toEuclideanLin.singularValues 0 = 1
        rw [← Matrix.singularValue_def, Matrix.singularValue_zero_eq_spectralNorm, hEq]
      have hM_map : M_id = ((List.ofFn I).map orthProj).prod := by
        dsimp only [M_id, PI]; rw [List.map_ofFn]; rfl
      rw [hM_map] at hMv_norm
      have hmem := (list_prod_orthProj_norm_eq_imp (List.ofFn I) v hMv_norm).1
      have hv_inf : v ∈ ⨅ k, I k := (Submodule.mem_iInf I).mpr fun k ↦
        hmem (I k) (List.mem_ofFn.mpr ⟨k, rfl⟩)
      rw [hinf, Submodule.mem_bot] at hv_inf
      rw [hv_inf, norm_zero] at hv_norm; norm_num at hv_norm
  have hμ_nn : 0 ≤ μ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Matrix.spectralNorm_nonneg _)
  have hμ_lt : μ < 1 := by
    have hsum_lt : (∑ π : Equiv.Perm (Fin K),
        Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ PI (π j)).prod) <
        ∑ _π : Equiv.Perm (Fin K), (1 : ℝ) :=
      Finset.sum_lt_sum (fun π _ ↦ hM_le_one π) ⟨1, Finset.mem_univ _, hM_id_lt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hsum_lt
    have hKpos : (0 : ℝ) < Nat.factorial K := Nat.cast_pos.mpr (Nat.factorial_pos K)
    calc μ = (Nat.factorial K : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin K),
            Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ PI (π j)).prod := rfl
      _ < (Nat.factorial K : ℝ)⁻¹ * (Nat.factorial K : ℝ) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hKpos)
      _ = 1 := inv_mul_cancel₀ hKpos.ne'
  have hSJ : ∀ v ∈ J, S.toEuclideanLin v = v := fun v hv ↦ by
    have hS_I_v : (multiViewSymmProdProj PI).toEuclideanLin v = 0 := by
      rw [multiViewSymmProdProj_def, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
      have hzero : ∀ π : Equiv.Perm (Fin K),
          (List.ofFn fun j : Fin K ↦ PI (π j)).prod.toEuclideanLin v = 0 := fun π ↦ by
        have hL : List.ofFn (fun j : Fin K ↦ I (π j)) ≠ [] := fun h ↦ by
          have hlen := congrArg List.length h
          rw [List.length_ofFn, List.length_nil] at hlen; exact NeZero.ne K hlen
        rw [show (List.ofFn fun j : Fin K ↦ PI (π j)) =
            (List.ofFn fun j : Fin K ↦ I (π j)).map orthProj by rw [List.map_ofFn]; rfl]
        exact list_prod_orthProj_apply_mem_joint J _ hL
          (fun T hT ↦ by rcases List.mem_ofFn.mp hT with ⟨j, rfl⟩; exact hJI (π j)) hv
      simp [hzero]
    rw [hS_eq, map_add, LinearMap.add_apply, toEuclideanLin_orthProj_eq_self hv, hS_I_v, add_zero]
  have hSJp_mem : ∀ w ∈ Jᗮ, S.toEuclideanLin w ∈ Jᗮ :=
    isSymmetric_mem_orthogonal hS fun v hv ↦ by rw [hSJ v hv]; exact hv
  have hSJp_norm : ∀ w ∈ Jᗮ, ‖S.toEuclideanLin w‖ ≤ μ * ‖w‖ := fun w hw ↦ by
    have hJw : (orthProj J).toEuclideanLin w = 0 := toEuclideanLin_orthProj_eq_zero_of_mem_orth hw
    rw [hS_eq, map_add, LinearMap.add_apply, hJw, zero_add, multiViewSymmProdProj_def,
      map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (Nat.factorial K : ℝ)⁻¹ *
          ‖∑ π : Equiv.Perm (Fin K),
            (List.ofFn fun j : Fin K ↦ PI (π j)).prod.toEuclideanLin w‖
        ≤ (Nat.factorial K : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin K),
            ‖(List.ofFn fun j : Fin K ↦ PI (π j)).prod.toEuclideanLin w‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ (Nat.factorial K : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin K),
            Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ PI (π j)).prod * ‖w‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun π _ ↦ Matrix.norm_toEuclideanLin_le_spectralNorm _ w)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = μ * ‖w‖ := by rw [← Finset.sum_mul, mul_assoc]
  let s := Module.finrank ℝ Jᗮ
  have hrs : rJ + s = n := by
    simpa [rJ, s, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal J
  let T_S : Jᗮ →ₗ[ℝ] Jᗮ := S.toEuclideanLin.restrict fun w hw ↦ hSJp_mem w hw
  have hTS : T_S.IsSymmetric := fun x y ↦ hS _ _
  have hdims : Module.finrank ℝ Jᗮ = s := rfl
  let bJp := hTS.eigenvectorBasis hdims; let ν := hTS.eigenvalues hdims
  have hν_abs : ∀ j : Fin s, |ν j| ≤ μ := fun j ↦ by
    have heig : S.toEuclideanLin (bJp j : EuclideanSpace ℝ (Fin n)) =
        ν j • (bJp j : EuclideanSpace ℝ (Fin n)) :=
      congrArg Subtype.val (hTS.apply_eigenvectorBasis hdims j)
    have hle := hSJp_norm (bJp j : EuclideanSpace ℝ (Fin n)) (bJp j).2
    simp only [heig, norm_smul, Real.norm_eq_abs, norm_coe_orthonormalBasis bJp j, mul_one] at hle
    exact hle
  let bJ : OrthonormalBasis (Fin rJ) ℝ J := (stdOrthonormalBasis ℝ J).reindex (finCongr rfl)
  let b := combineOrthonormalBasis finrank_euclideanSpace_fin hrs
    (Submodule.isOrtho_orthogonal_right J) bJ bJp
  let eig : Fin n → ℝ := fun k ↦ if hk : (k : ℕ) < rJ then 1 else ν ⟨k - rJ, by omega⟩
  have heig_eq : hS.eigenvalues finrank_euclideanSpace_fin = eig :=
    hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b
      (fun i j hij ↦ by
        dsimp only [eig]; by_cases hi : (i : ℕ) < rJ <;> by_cases hj : (j : ℕ) < rJ
        · simp only [hi, hj, ↓reduceDIte]; exact le_rfl
        · simp only [hi, hj, ↓reduceDIte]; exact (le_abs_self _).trans ((hν_abs _).trans hμ_lt.le)
        · omega
        · simp only [hi, hj, ↓reduceDIte]
          exact hTS.eigenvalues_antitone hdims (Fin.mk_le_mk.mpr (by omega)))
      (fun k ↦ by
        dsimp only [eig]; by_cases hk : (k : ℕ) < rJ
        · simp only [hk, ↓reduceDIte, RCLike.ofReal_one, one_smul, b, combineOrthonormalBasis,
            OrthonormalBasis.coe_mk]
          exact hSJ _ (bJ _).2
        · simp only [hk, ↓reduceDIte, b, combineOrthonormalBasis, OrthonormalBasis.coe_mk]
          exact congrArg Subtype.val (hTS.apply_eigenvectorBasis hdims ⟨k - rJ, by omega⟩))
  refine ⟨hS_eq, ⟨hμ_nn, hμ_lt⟩, hSJ, fun w hw ↦ ⟨hSJp_mem w hw, hSJp_norm w hw⟩,
    fun k hk ↦ by rw [heig_eq]; simp [eig, hk],
    fun k hk ↦ by
      rw [heig_eq]; simp only [eig, show ¬ (k : ℕ) < rJ by omega, ↓reduceDIte]; exact hν_abs _,
    fun hrJ ↦ ?_⟩
  let rsb := S.toEuclideanLin.rightSingularBasis
  have hrJn : rJ ≤ n := by simpa [rJ, finrank_euclideanSpace_fin] using Submodule.finrank_le J
  let f_proj : J →ₗ[ℝ] (Fin (rJ - 1) → ℝ) :=
    { toFun := fun v i ↦
        ⟪rsb (Fin.cast finrank_euclideanSpace_fin.symm ⟨i.1, by omega⟩),
          (v : EuclideanSpace ℝ (Fin n))⟫_ℝ
      map_add' := fun u v ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c u ↦ by ext i; simp [inner_smul_right] }
  have hker_ne : f_proj.ker ≠ ⊥ := fun hbot ↦ by
    have hrk := LinearMap.finrank_range_add_finrank_ker f_proj
    rw [hbot, finrank_bot, add_zero] at hrk
    have hle : Module.finrank ℝ f_proj.range ≤ rJ - 1 :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
    omega
  obtain ⟨v, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_span : (v.1 : EuclideanSpace ℝ (Fin n)) ∈ rsb.spanIndices {i | rJ - 1 ≤ (i : ℕ)} := by
    rw [rsb.mem_spanIndices_iff]; intro i hi
    have hilt : (i : ℕ) < rJ - 1 := by
      simpa only [Set.mem_ofPred_eq] using not_le.mp (by simpa using hi)
    rw [rsb.repr_apply_apply]
    simpa [f_proj] using congrFun (LinearMap.mem_ker.mp hv_ne.1) ⟨(i : ℕ), hilt⟩
  have hup := S.toEuclideanLin.norm_apply_le_singularValues_mul_norm hv_span
  rw [hSJ v.1 v.2, ← Matrix.singularValue_def] at hup
  have hv_pos : 0 < ‖(v.1 : EuclideanSpace ℝ (Fin n))‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv_ne.2 (Subtype.ext h0)
  nlinarith

end PopulationSpectrum

/-! ### 3. Multi-View Joint and Individual Subspace Estimation Error -/

section MultiViewSubspaceEstimation

/-- **Theorem `thm:subspace_est_multiview` (joint subspace estimation error, repaired)**:
under `IsMultiViewDecomp C J I` (`[NeZero K]`) and `IsJointSubspaceEst (multiViewSymmProdProj
(fun k ↦ orthProj (Chat k))) (finrank ℝ J) Jhat`, the projection error satisfies
`spectralNorm (orthProj J - orthProj Jhat) ≤ 2 * spectralNorm (multiViewJointResidual P Phat)
/ (1 - μ)`. -/
theorem thm_subspace_est_multiview_joint {n K : ℕ} [NeZero K]
    {C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {J : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsMultiViewDecomp C J I)
    (Chat : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Jhat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hJhat : IsJointSubspaceEst (multiViewSymmProdProj fun k ↦ orthProj (Chat k))
      (Module.finrank ℝ J) Jhat) :
    let μ := (Nat.factorial K : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin K),
      Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ orthProj (I (π j))).prod
    Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤
      2 * Matrix.spectralNorm
        (multiViewJointResidual (fun k ↦ orthProj (C k)) (fun k ↦ orthProj (Chat k))) /
        (1 - μ) := by
  classical
  intro μ
  let P := fun k ↦ orthProj (C k); let Phat := fun k ↦ orthProj (Chat k)
  obtain ⟨U, hU_basis, hU_range⟩ := (isJointSubspaceEst_def _ _ _).mp hJhat
  have hJhat_dim : Module.finrank ℝ Jhat = Module.finrank ℝ J := by
    rw [← hU_range, ← Matrix.rank_eq_finrank_range_toEuclideanLin, hU_basis.1.rank_eq_card,
      Fintype.card_fin]
  obtain ⟨_, ⟨hμ_nn, hμ_lt⟩, hSJ, _, hSeig_top, hSeig_bot, hS_sv⟩ :=
    multiViewSymmProdProj_population_spectrum hdec
  have hgap_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
  set rJ := Module.finrank ℝ J
  by_cases hrJ0 : rJ = 0
  · rw [Submodule.finrank_eq_zero.mp hrJ0,
      Submodule.finrank_eq_zero.mp (hJhat_dim.trans hrJ0), sub_self, Matrix.spectralNorm_zero]
    exact div_nonneg (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _)) hgap_pos.le
  · by_cases hrJn : rJ = n
    · have hJtop : J = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hrJn.trans finrank_euclideanSpace_fin.symm)
      have hJhattop : Jhat = ⊤ := Submodule.eq_top_of_finrank_eq
        (hJhat_dim.trans (hrJn.trans finrank_euclideanSpace_fin.symm))
      rw [hJtop, hJhattop, sub_self, Matrix.spectralNorm_zero]
      exact div_nonneg (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _)) hgap_pos.le
    · have hrJn_le : rJ ≤ n := by
        simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le J
      have hrJ_pos : 1 ≤ rJ := Nat.pos_of_ne_zero hrJ0
      have hrJ_lt : rJ < n := lt_of_le_of_ne hrJn_le hrJn
      let S := multiViewSymmProdProj P; let Shat := multiViewSymmProdProj Phat
      change Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤
        2 * Matrix.spectralNorm (multiViewJointResidual P Phat) / (1 - μ)
      rw [← multiViewSymmProdProj_sub_eq_jointResidual P Phat]
      by_cases hlarge : 1 - μ ≤ 2 * Matrix.spectralNorm (S - Shat)
      · rw [spectralNorm_orthProj_sub]
        exact (J.projectionGap_le_one Jhat).trans ((one_le_div hgap_pos).mpr hlarge)
      · have hsmall : 2 * Matrix.spectralNorm (S - Shat) < 1 - μ := lt_of_not_ge hlarge
        have hS := isSymmetric_toEuclideanLin_multiViewSymmProdProj fun k ↦ orthProj_transpose (C k)
        have hShatT : Shatᵀ = Shat :=
          isSymmetric_multiViewSymmProdProj fun k ↦ orthProj_transpose (Chat k)
        have hShat := isSymmetric_of_transpose_eq hShatT
        set δ := Matrix.spectralNorm (S - Shat); set c := (1 + μ) / 2
        have hc_pos : 0 < c := by positivity
        have hδ_lt : δ < (1 - μ) / 2 := by linarith
        let b := hShat.eigenvectorBasis finrank_euclideanSpace_fin
        let ν := hShat.eigenvalues finrank_euclideanSpace_fin
        have hν_bot : ∀ k : Fin n, rJ ≤ (k : ℕ) → |ν k| < c := fun k hk ↦ by
          have hw := hS.abs_eigenvalues_sub_le_opNorm hShat finrank_euclideanSpace_fin k
          rw [← map_sub, ← Matrix.spectralNorm_def] at hw
          have habs := abs_le.mp (hSeig_bot k hk)
          have h1 := (abs_sub_le_iff.mp hw).1; have h2 := (abs_sub_le_iff.mp hw).2
          dsimp only [ν, c]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hShat_sv : c < Shat.singularValue (rJ - 1) := by
          have hw := Matrix.abs_singularValue_sub_le S Shat (rJ - 1)
          have hsv := hS_sv hrJ_pos; have h1 := (abs_sub_le_iff.mp hw).1; dsimp only [c]; linarith
        have hJhat_eq_W : Jhat = Submodule.span ℝ (Set.range fun j : Fin rJ ↦
            b ⟨j.1, by omega⟩) :=
          hU_range.symm.trans (isTopLeftSingularBasis_symm_eq_topEigenspace hrJ_pos hrJ_lt hShatT
            hShat hc_pos hν_bot hShat_sv hU_basis)
        have hJ_inv : ∀ v ∈ J, S.toEuclideanLin v ∈ J := fun v hv ↦ by rw [hSJ v hv]; exact hv
        have hJhat_inv : ∀ v ∈ Jhat, Shat.toEuclideanLin v ∈ Jhat := by
          rw [hJhat_eq_W]; intro v hv
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb ↦ map_add Shat.toEuclideanLin _ _ ▸ add_mem ha hb)
            (fun d _ _ ha ↦ map_smul Shat.toEuclideanLin _ _ ▸ Submodule.smul_mem _ _ ha) hv
          rintro _ ⟨j, rfl⟩
          rw [hShat.apply_eigenvectorBasis finrank_euclideanSpace_fin _]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hJ_low : ∀ v ∈ J,
            hS.eigenvalues finrank_euclideanSpace_fin ⟨rJ - 1, by omega⟩ * ‖v‖ ^ 2 ≤
              ⟪v, S.toEuclideanLin v⟫_ℝ := fun v hv ↦ by
          rw [hSeig_top ⟨rJ - 1, by omega⟩ (by simp; omega), hSJ v hv, one_mul,
            real_inner_self_eq_norm_sq]
        have hJhat_up : ∀ w ∈ Jhatᗮ,
            ⟪w, Shat.toEuclideanLin w⟫_ℝ ≤
              hShat.eigenvalues finrank_euclideanSpace_fin ⟨rJ, hrJ_lt⟩ * ‖w‖ ^ 2 := by
          rw [hJhat_eq_W]; intro w hw
          have hw_span : w ∈ b.spanIndices {k : Fin n | rJ ≤ (k : ℕ)} := by
            rw [b.mem_spanIndices_iff]; intro k hk
            have hklt : (k : ℕ) < rJ := by
              simpa only [Set.mem_ofPred_eq] using not_le.mp (by simpa using hk)
            have hmem : b k ∈ Submodule.span ℝ (Set.range fun j : Fin rJ ↦ b ⟨j.1, by omega⟩) :=
              Submodule.subset_span ⟨⟨k.1, hklt⟩, rfl⟩
            rw [b.repr_apply_apply]; exact Submodule.inner_right_of_mem_orthogonal hmem hw
          simpa [RCLike.re_to_real, real_inner_comm] using
            hShat.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace_fin
              (fun k hk ↦ hShat.eigenvalues_antitone finrank_euclideanSpace_fin
                (Fin.mk_le_mk.mpr (by simpa only [Set.mem_ofPred_eq] using hk))) hw_span
        have hdenom : 1 - μ ≤
            hS.eigenvalues finrank_euclideanSpace_fin ⟨rJ - 1, by omega⟩ -
              hS.eigenvalues finrank_euclideanSpace_fin ⟨rJ, hrJ_lt⟩ := by
          rw [hSeig_top ⟨rJ - 1, by omega⟩ (by simp; omega)]
          linarith [(abs_le.mp (hSeig_bot ⟨rJ, hrJ_lt⟩ le_rfl)).2]
        rw [spectralNorm_orthProj_sub]
        exact (davis_kahan_top_eigenspace hrJ_lt rfl hJhat_dim hJ_inv hJhat_inv hS hShat
          hJ_low hJhat_up (lt_of_lt_of_le hgap_pos hdenom)).trans
          (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _))
            hgap_pos hdenom)

/-- **Theorem `thm:subspace_est_multiview` (individual subspace estimation error, repaired)**:
under `IsMultiViewDecomp C J I`, exact marginal rank `finrank ℝ (Chat k) = finrank ℝ (C k)`, and
`IsIndivSubspaceEst (orthProj (Chat k)) (orthProj Jhat) (finrank ℝ (Chat k)) (finrank ℝ J)
(Ihat k)`, the individual subspace projection error satisfies
`spectralNorm (orthProj (I k) - orthProj (Ihat k)) ≤ 2 * spectralNorm (indivResidual
(orthProj J) (orthProj (C k)) (orthProj Jhat) (orthProj (Chat k)))`. -/
theorem thm_subspace_est_multiview_indiv {n K : ℕ}
    {C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {J : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsMultiViewDecomp C J I)
    (Chat : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Jhat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Ihat : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (k : Fin K)
    (hr : Module.finrank ℝ (Chat k) = Module.finrank ℝ (C k))
    (hIhat : IsIndivSubspaceEst (orthProj (Chat k)) (orthProj Jhat)
      (Module.finrank ℝ (Chat k)) (Module.finrank ℝ J) (Ihat k)) :
    Matrix.spectralNorm (orthProj (I k) - orthProj (Ihat k)) ≤
      2 * Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj (C k)) (orthProj Jhat) (orthProj (Chat k))) := by
  obtain ⟨hC, hJI, -⟩ := (isMultiViewDecomp_def C J I).mp hdec
  exact indiv_subspace_est_error_general (hC k) (hJI k) hr hIhat

/-- **Combined Theorem `thm:subspace_est_multiview` (repaired)**:
under `IsMultiViewDecomp C J I` (`[NeZero K]`), `IsJointSubspaceEst` at rank `finrank ℝ J`,
exact marginal ranks `finrank ℝ (Chat k) = finrank ℝ (C k)`, and `IsIndivSubspaceEst` for every
view `k`, simultaneously bounds both the joint subspace error and every individual subspace error.
-/
theorem thm_subspace_est_multiview {n K : ℕ} [NeZero K]
    {C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {J : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsMultiViewDecomp C J I)
    (Chat : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Jhat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Ihat : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hJhat : IsJointSubspaceEst (multiViewSymmProdProj fun k ↦ orthProj (Chat k))
      (Module.finrank ℝ J) Jhat)
    (hr : ∀ k, Module.finrank ℝ (Chat k) = Module.finrank ℝ (C k))
    (hIhat : ∀ k, IsIndivSubspaceEst (orthProj (Chat k)) (orthProj Jhat)
      (Module.finrank ℝ (Chat k)) (Module.finrank ℝ J) (Ihat k)) :
    let μ := (Nat.factorial K : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin K),
      Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ orthProj (I (π j))).prod
    Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤
      2 * Matrix.spectralNorm
        (multiViewJointResidual (fun k ↦ orthProj (C k)) (fun k ↦ orthProj (Chat k))) / (1 - μ) ∧
    ∀ k, Matrix.spectralNorm (orthProj (I k) - orthProj (Ihat k)) ≤
      2 * Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj (C k)) (orthProj Jhat) (orthProj (Chat k))) :=
  ⟨thm_subspace_est_multiview_joint hdec Chat Jhat hJhat,
    fun k ↦ thm_subspace_est_multiview_indiv hdec Chat Jhat Ihat k (hr k) (hIhat k)⟩

/-- Canonical specialization of `thm_subspace_est_multiview` using the unique multi-view
decomposition `J = ⨅ k, C k` and `I k = C k ⊓ (⨅ j, C j)ᗮ` from
`multiview_identifiability_existence`. -/
theorem thm_subspace_est_multiview_canonical {n K : ℕ} [NeZero K]
    (C Chat : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Jhat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Ihat : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hJhat : IsJointSubspaceEst (multiViewSymmProdProj fun k ↦ orthProj (Chat k))
      (Module.finrank ℝ (⨅ k, C k : Submodule ℝ (EuclideanSpace ℝ (Fin n)))) Jhat)
    (hr : ∀ k, Module.finrank ℝ (Chat k) = Module.finrank ℝ (C k))
    (hIhat : ∀ k, IsIndivSubspaceEst (orthProj (Chat k)) (orthProj Jhat)
      (Module.finrank ℝ (Chat k))
      (Module.finrank ℝ (⨅ j, C j : Submodule ℝ (EuclideanSpace ℝ (Fin n)))) (Ihat k)) :
    let J : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨅ k, C k
    let μ := (Nat.factorial K : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin K),
      Matrix.spectralNorm (List.ofFn fun j : Fin K ↦ orthProj (C (π j) ⊓ Jᗮ)).prod
    Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤
      2 * Matrix.spectralNorm
        (multiViewJointResidual (fun k ↦ orthProj (C k)) (fun k ↦ orthProj (Chat k))) / (1 - μ) ∧
    ∀ k, Matrix.spectralNorm (orthProj (C k ⊓ Jᗮ) - orthProj (Ihat k)) ≤
      2 * Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj (C k)) (orthProj Jhat) (orthProj (Chat k))) :=
  thm_subspace_est_multiview (multiview_identifiability_existence C) Chat Jhat Ihat hJhat hr hIhat

end MultiViewSubspaceEstimation

end Papers.arxiv_2410_19125
