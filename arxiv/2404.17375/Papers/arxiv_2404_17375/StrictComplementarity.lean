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

public import Papers.arxiv_2404_17375.Auxiliary

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Primal Strict Complementarity, Proposition 3.3, Lemma 3.4, and Proposition 3.5

This module formalizes the Remark on primal strict complementarity, Proposition 3.3, Lemma 3.4,
and Proposition 3.5 from Section 3 of O. I. Kostyukova, *Properties of the complementarity set
for the cone of copositive matrices* (`arXiv:2404.17375v1`):

1. **Primal strict complementarity Remark and Proposition 3.3**:
   `isPrimalStrictlyComplementary_of_mem_interior_copositiveCone`,
   `isPrimalStrictlyComplementary_of_dual_and_exactZeroAnnihilator`, `proposition_P_A_ii_iii`,
   and `proposition_P_A` (parts i)–iii): unique decomposition, strictly positive CP factorization of
   $W^0(s)$, and $X^0(s), W^0(s) \succeq 0$ with $X^0(s) + W^0(s) \succ 0$).
2. **Lemma 3.4 and Proposition 3.5**: `matrix_mul_transpose_eq_iff_exists_orthogonal` and
   `proposition_P_F` (local persistence of strictly positive CP factorizations
   $W(s, \varepsilon) = \mathcal{M}(s, \varepsilon)\mathcal{M}(s, \varepsilon)^\top$ with
   $\mathcal{M} > 0$).

## Main declarations

- `Papers.arxiv_2404_17375.isPrimalStrictlyComplementary_of_mem_interior_copositiveCone`,
  `Papers.arxiv_2404_17375.isPrimalStrictlyComplementary_of_dual_and_exactZeroAnnihilator`,
  `Papers.arxiv_2404_17375.proposition_P_A_ii_iii`,
  `Papers.arxiv_2404_17375.proposition_P_A`,
  `Papers.arxiv_2404_17375.matrix_mul_transpose_eq_iff_exists_orthogonal`,
  `Papers.arxiv_2404_17375.proposition_P_F`.

## Source correspondence

`Complement.tex`, Section 3 (`\label{S-3}`, lines 331–464):
- Remark (line 331): `isPrimalStrictlyComplementary_of_dual_and_exactZeroAnnihilator`.
- Proposition 3.3 (`\label{P-A}`, lines 347–420): `proposition_P_A_ii_iii`, `proposition_P_A`.
- Lemma 3.4 (`\label{dur}`, lines 424–426) and Proposition 3.5 (`\label{P-F}`, lines 428–463):
  `matrix_mul_transpose_eq_iff_exists_orthogonal`, `proposition_P_F`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace Papers.arxiv_2404_17375

/-! ### 1. Primal strict complementarity Remark and Proposition 3.3 -/

section StrictComplementarityAndPropositionPA

/-- When `X₀ ∈ interior (copositiveCone P)` (`normZeroSet X₀ = ∅`) and
`(X₀, U₀) ∈ copositiveComplementaritySet P`, `U₀ = 0` and `X₀` is primal strictly complementary to
`U₀`. -/
theorem isPrimalStrictlyComplementary_of_mem_interior_copositiveCone {P : Type*} [Fintype P]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hXU : (X₀, U₀) ∈ copositiveComplementaritySet P)
    (hint : X₀ ∈ interior (copositiveCone P : Set (Matrix.SymmFrobenius P))) :
    IsPrimalStrictlyComplementary X₀ U₀ := by
  have hU0 : U₀ = 0 :=
    eq_zero_of_mem_interior_copositiveCone_of_mem_copositiveComplementaritySet hint hXU
  subst hU0
  refine ⟨hXU.1, (cpCone P).zero_mem, ?_⟩
  have hset : (copositiveCone P : Set (Matrix.SymmFrobenius P)) ∩
      ↑((ℝ ∙ (0 : Matrix.SymmFrobenius P))ᗮ) =
      (copositiveCone P : Set (Matrix.SymmFrobenius P)) := by
    ext X; simp
  rw [hset]
  exact interior_subset_intrinsicInterior hint

private lemma abs_toMatrix_apply_le_norm {P : Type*} [Fintype P] (X : Matrix.SymmFrobenius P)
    (i j : P) : |X.toMatrix i j| ≤ ‖X‖ := by
  have hsq : X.toMatrix i j ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.SymmFrobenius.inner_eq_trace_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hrow : X.toMatrix i j ^ 2 ≤ ∑ q : P, X.toMatrix i q * X.toMatrix q i := by
      have hq : X.toMatrix i j * X.toMatrix j i ≤ ∑ q : P, X.toMatrix i q * X.toMatrix q i :=
        Finset.single_le_sum (f := fun q : P ↦ X.toMatrix i q * X.toMatrix q i)
          (fun q _ ↦ by rw [X.toMatrix_apply_comm q i]; exact mul_self_nonneg _) (Finset.mem_univ j)
      simpa only [X.toMatrix_apply_comm j i, ← sq] using hq
    exact hrow.trans (Finset.single_le_sum
      (f := fun k : P ↦ ∑ q : P, X.toMatrix k q * X.toMatrix q k)
      (fun k _ ↦ Finset.sum_nonneg fun q _ ↦ by
        rw [X.toMatrix_apply_comm q k]; exact mul_self_nonneg _) (Finset.mem_univ i))
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (norm_nonneg X))

private lemma abs_dotProduct_mulVec_le_norm_mul_l1Norm {P : Type*} [Fintype P]
    (X : Matrix.SymmFrobenius P) (u v : P → ℝ) :
    |u ⬝ᵥ (X.toMatrix *ᵥ v)| ≤ ‖X‖ * l1Norm u * l1Norm v := by
  change |∑ i : P, u i * ∑ j : P, X.toMatrix i j * v j| ≤ ‖X‖ * l1Norm u * l1Norm v
  calc |∑ i : P, u i * ∑ j : P, X.toMatrix i j * v j|
    _ ≤ ∑ i : P, |u i * ∑ j : P, X.toMatrix i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : P, |u i| * ∑ j : P, |X.toMatrix i j * v j| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ ∑ i : P, |u i| * ∑ j : P, ‖X‖ * |v j| := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_toMatrix_apply_le_norm X i j) (abs_nonneg _)
    _ = ‖X‖ * l1Norm u * l1Norm v := by
        simp only [l1Norm_def, ← Finset.mul_sum, ← Finset.sum_mul]
        ring

private lemma exists_ball_subset_copositiveCone_of_ann {P ι σ : Type*} [Fintype P]
    {X₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) (hne : (normZeroSet X₀).Nonempty)
    {J : Finset ι} {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ)
    {S : Finset σ} {J_part : σ → Finset ι} (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part)
    (W₁ : Submodule ℝ (Matrix.SymmFrobenius P))
    (hW₁_ann : ∀ H ∈ W₁, ∀ s ∈ S, ∀ i ∈ J_part s, ∀ k ∈ activeSupport τ J_part s,
      (H.toMatrix *ᵥ τ i) k = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H ∈ W₁, ‖H‖ < ε → X₀ + H ∈ copositiveCone P := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  by_contra! hno
  choose H hH_mem hH_norm h_not_cop using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have ht_ex : ∀ n : ℕ, ∃ t ∈ Optimization.piStdSimplex P,
      t ⬝ᵥ ((X₀ + H n).toMatrix *ᵥ t) < 0 := fun n ↦ by
    by_contra! hpos
    exact h_not_cop n (mem_copositiveCone_iff_piStdSimplex.mpr hpos)
  choose t ht_simp ht_neg using ht_ex
  obtain ⟨t₀, ht₀_simp, φ, hφ_strict, ht_lim⟩ :=
    (Optimization.isCompact_piStdSimplex).tendsto_subseq ht_simp
  have hH_lim : Tendsto (fun n ↦ H (φ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hH_norm (φ n)).le) ?_
    have hφ_tend : Tendsto (fun n : ℕ ↦ (φ n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hφ_strict.tendsto_atTop).atTop_add tendsto_const_nhds
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hφ_tend
  have hX_add_lim : Tendsto (fun n ↦ X₀ + H (φ n)) atTop (𝓝 X₀) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := X₀)).add hH_lim
  have ht₀_zero : t₀ ∈ normZeroSet X₀ := by
    refine ⟨ht₀_simp, le_antisymm ?_ (hX₀ t₀ ht₀_simp.1)⟩
    have hquad_lim : Tendsto (fun n ↦ t (φ n) ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t (φ n)))
        atTop (𝓝 (t₀ ⬝ᵥ (X₀.toMatrix *ᵥ t₀))) := by
      have hmat_lim : Tendsto (fun n ↦ (X₀ + H (φ n)).toMatrix) atTop (𝓝 X₀.toMatrix) :=
        (Matrix.SymmFrobenius.continuous_toMatrix.tendsto X₀).comp hX_add_lim
      have hcont_q : Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦ p.2 ⬝ᵥ (p.1 *ᵥ p.2)) := by
        change Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦
          ∑ i : P, p.2 i * ∑ j : P, p.1 i j * p.2 j)
        fun_prop
      have hqt := hcont_q.tendsto (X₀.toMatrix, t₀)
      rw [nhds_prod_eq] at hqt
      exact hqt.comp (hmat_lim.prodMk ht_lim)
    exact le_of_tendsto hquad_lim (Eventually.of_forall fun n ↦ (ht_neg (φ n)).le)
  rw [normZeroSet_eq_biUnion_normZeroFace hX₀ hJ hmax, Set.mem_iUnion₂] at ht₀_zero
  obtain ⟨s, hs, ht₀_face⟩ := ht₀_zero
  let P_s := activeSupport τ J_part s
  let Xs := principalSubmatrix P_s X₀
  have hXs_psd : Xs.toMatrix.PosSemidef :=
    ProperCone.mem_psdCone_iff.mp
      (principalSubmatrix_activeSupport_mem_psdCone hX₀ hτ hmax.1 hJne hs)
  let K_s : Submodule ℝ (EuclideanSpace ℝ ↥P_s) :=
    (kerSubspace Xs.toMatrix).map (WithLp.linearEquiv 2 ℝ (↥P_s → ℝ)).symm.toLinearMap
  have hK_ker_eq : ∀ v : EuclideanSpace ℝ ↥P_s,
      v ∈ K_s ↔ v.ofLp ∈ kerSubspace Xs.toMatrix := fun v ↦ by
    simp only [K_s, Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ ?_, fun hv ↦ ⟨v.ofLp, hv, rfl⟩⟩
    have heq : u = v.ofLp := congrArg WithLp.ofLp huv
    exact heq ▸ hu
  have hK_orth_pos : ∃ c_s : ℝ, 0 < c_s ∧ ∀ v ∈ K_sᗮ,
      c_s * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Xs.toMatrix *ᵥ v.ofLp) := by
    by_cases hbot : K_sᗮ = ⊥
    · refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
      rw [hbot, Submodule.mem_bot] at hv
      simp [hv]
    · have hex_ne : ∃ v ∈ K_sᗮ, v ≠ 0 := by
        by_contra! h0
        apply hbot
        rw [Submodule.eq_bot_iff]
        exact h0
      let S_s : Set (EuclideanSpace ℝ ↥P_s) := (K_sᗮ : Set _) ∩ Metric.sphere 0 1
      have hS_ne : S_s.Nonempty := by
        obtain ⟨v, hvK, hv0⟩ := hex_ne
        have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        refine ⟨(‖v‖⁻¹) • v, K_sᗮ.smul_mem _ hvK, ?_⟩
        simp [norm_smul, inv_mul_cancel₀ hnv.ne']
      have hS_comp : IsCompact S_s :=
        (isCompact_sphere (0 : EuclideanSpace ℝ ↥P_s) 1).inter_left
          K_sᗮ.isClosed_of_finiteDimensional
      let qf : EuclideanSpace ℝ ↥P_s → ℝ := fun v ↦ v.ofLp ⬝ᵥ (Xs.toMatrix *ᵥ v.ofLp)
      have hqf_cont : Continuous qf := by
        change Continuous (fun v : EuclideanSpace ℝ ↥P_s ↦
          ∑ i : ↥P_s, v.ofLp i * ∑ j : ↥P_s, Xs.toMatrix i j * v.ofLp j)
        fun_prop
      obtain ⟨v_min, hv_mem, hv_min⟩ := hS_comp.exists_isMinOn hS_ne hqf_cont.continuousOn
      have hcs_pos : 0 < qf v_min := by
        have hnn : 0 ≤ qf v_min :=
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXs_psd).2 v_min.ofLp
        refine lt_of_le_of_ne hnn fun h0 ↦ ?_
        have hker_v : v_min.ofLp ∈ kerSubspace Xs.toMatrix :=
          (mem_kerSubspace_iff_dotProduct_eq_zero hXs_psd).mpr h0.symm
        have hvK : v_min ∈ K_s := (hK_ker_eq v_min).mpr hker_v
        have hv0 : v_min = 0 := inner_self_eq_zero.mp (hv_mem.1 v_min hvK)
        have hnorm1 : ‖v_min‖ = 1 := by simpa using hv_mem.2
        rw [hv0, norm_zero] at hnorm1
        norm_num at hnorm1
      refine ⟨qf v_min, hcs_pos, fun v hvK ↦ ?_⟩
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u : EuclideanSpace ℝ ↥P_s := (‖v‖⁻¹) • v
        have hu_S : u ∈ S_s :=
          ⟨K_sᗮ.smul_mem _ hvK, by simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']⟩
        have hle : qf v_min ≤ qf u := hv_min hu_S
        have hqf_u : qf u = (‖v‖ ^ 2)⁻¹ * qf v := by
          simp only [qf, u, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul]
          ring
        rw [hqf_u] at hle
        calc qf v_min * ‖v‖ ^ 2 ≤ ((‖v‖ ^ 2)⁻¹ * qf v) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = qf v := by
              rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hnv.ne'), one_mul]
  obtain ⟨c_s, hc_s_pos, hc_s_bound⟩ := hK_orth_pos
  have hH_ker : ∀ (m : ℕ) (v : EuclideanSpace ℝ ↥P_s), v ∈ K_s →
      (principalSubmatrix P_s (H m)).toMatrix *ᵥ v.ofLp = 0 := fun m v hvK ↦ by
    have hv_ker := (hK_ker_eq v).mp hvK
    rw [kerSubspace_principalSubmatrix_activeSupport hX₀ hne hJ hmax hs,
      Submodule.mem_span_range_iff_exists_fun] at hv_ker
    obtain ⟨c, hc⟩ := hv_ker
    rw [← hc, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mulVec_smul]
    have hj0 : (principalSubmatrix P_s (H m)).toMatrix *ᵥ (fun k : ↥P_s ↦ τ j.1 k.1) = 0 := by
      ext k
      have hHm0 := hW₁_ann (H m) (hH_mem m) s hs j.1 j.2 k.1 k.2
      change ∑ q : ↥P_s, (H m).toMatrix k.1 q.1 * τ j.1 q.1 = 0
      rw [← hHm0]
      have hsub_eq : (∑ q : ↥P_s, (H m).toMatrix k.1 q.1 * τ j.1 q.1) =
          ∑ q ∈ P_s, (H m).toMatrix k.1 q * τ j.1 q :=
        Finset.sum_coe_sort P_s (fun q ↦ (H m).toMatrix k.1 q * τ j.1 q)
      rw [hsub_eq]
      refine Finset.sum_subset (Finset.subset_univ P_s) fun q _ hq ↦ ?_
      have hq_not : q ∉ vecSupp (τ j.1) := fun h ↦ hq (vecSupp_subset_activeSupport τ J_part j.2 h)
      rw [notMem_vecSupp_iff.mp hq_not, mul_zero]
    rw [hj0, smul_zero]
  have h_outside_pos : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ k ∉ P_s, δ₀ ≤ (X₀.toMatrix *ᵥ t₀) k := by
    let P_out : Finset P := Finset.univ.filter fun k ↦ k ∉ P_s
    by_cases hP_out : P_out.Nonempty
    · obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := mem_convexHull_image_finset_iff.mp ht₀_face
      have hpos_out : ∀ k ∈ P_out, 0 < (X₀.toMatrix *ᵥ t₀) k := fun k hk ↦ by
        have hk_not : k ∉ P_s := (Finset.mem_filter.mp hk).2
        have hex_j : ∃ j ∈ J_part s, 0 < w₀ j := by
          by_contra! hle
          have h0 : ∑ j ∈ J_part s, w₀ j = 0 := Finset.sum_eq_zero fun j hj ↦
            le_antisymm (hle j hj) (hw₀_nn j hj)
          linarith
        obtain ⟨j₀, hj₀, hwj₀⟩ := hex_j
        have hnn : ∀ j ∈ J_part s, 0 ≤ (X₀.toMatrix *ᵥ τ j) k := fun j hj ↦
          mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hX₀
            (hτ j (hmax.1.part_subset hs hj)).1.1 (hτ j (hmax.1.part_subset hs hj)).2 k
        have hj₀_pos : 0 < (X₀.toMatrix *ᵥ τ j₀) k := by
          have hk_not_M : k ∉ zeroAnnihilator X₀ (τ j₀) := by rwa [hexact s hs j₀ hj₀]
          exact lt_of_le_of_ne (hnn j₀ hj₀)
            (notMem_zeroAnnihilator_iff.mp hk_not_M).symm
        rw [← hw₀_eq, Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨j₀, hj₀, ?_⟩
        · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (hw₀_nn j hj) (hnn j hj)
        · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact mul_pos hwj₀ hj₀_pos
      let δ₀ := P_out.inf' hP_out (fun k ↦ (X₀.toMatrix *ᵥ t₀) k)
      refine ⟨δ₀, (Finset.lt_inf'_iff hP_out).mpr hpos_out, fun k hk ↦ ?_⟩
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
      exfalso; exact hP_out ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := h_outside_pos
  let v_n : ℕ → EuclideanSpace ℝ ↥P_s := fun n ↦
    WithLp.toLp 2 (fun k : ↥P_s ↦ t (φ n) k.1)
  let v_0 : EuclideanSpace ℝ ↥P_s := WithLp.toLp 2 (fun k : ↥P_s ↦ t₀ k.1)
  have hv_0_K : v_0 ∈ K_s := by
    rw [hK_ker_eq, kerSubspace_principalSubmatrix_activeSupport hX₀ hne hJ hmax hs]
    obtain ⟨w₀, -, -, hw₀_eq⟩ := mem_convexHull_image_finset_iff.mp ht₀_face
    have hv0_eq : v_0.ofLp = ∑ j : ↥(J_part s), w₀ j.1 • (fun k : ↥P_s ↦ τ j.1 k.1) := by
      ext k
      have hk := congrFun hw₀_eq k.1
      rw [← Finset.sum_coe_sort (s := J_part s)] at hk
      simpa only [v_0, WithLp.ofLp_toLp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using hk.symm
    rw [hv0_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let pK := K_s.starProjection
  let v_K : ℕ → EuclideanSpace ℝ ↥P_s := fun n ↦ pK (v_n n)
  let v_orth : ℕ → EuclideanSpace ℝ ↥P_s := fun n ↦ v_n n - pK (v_n n)
  have hv_n_lim : Tendsto v_n atTop (𝓝 v_0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ∑ k : ↥P_s, (t (φ n) k.1 - t₀ k.1) ^ 2) atTop (𝓝 0) := by
      have hterm : ∀ k : ↥P_s,
          Tendsto (fun n ↦ (t (φ n) k.1 - t₀ k.1) ^ 2) atTop (𝓝 0) := fun k ↦ by
        have hk : Tendsto (fun n ↦ t (φ n) k.1 - t₀ k.1) atTop (𝓝 (t₀ k.1 - t₀ k.1)) :=
          ((continuous_apply k.1).tendsto t₀ |>.comp ht_lim).sub tendsto_const_nhds
        rw [sub_self] at hk
        simpa using hk.pow 2
      refine Finset.induction_on (Finset.univ : Finset ↥P_s) (by simp) fun a s ha ih ↦ ?_
      simpa [Finset.sum_insert ha] using (hterm a).add ih
    have hnorm : ∀ n, ‖v_n n - v_0‖ = √(∑ k : ↥P_s, (t (φ n) k.1 - t₀ k.1) ^ 2) := fun n ↦ by
      simp [v_n, v_0, EuclideanSpace.norm_eq, Real.norm_eq_abs]
    simp_rw [hnorm]
    simpa using hsq.sqrt
  have hv_orth_lim : Tendsto v_orth atTop (𝓝 0) := by
    have hpK_lim : Tendsto v_K atTop (𝓝 (pK v_0)) := (pK.continuous.tendsto v_0).comp hv_n_lim
    rw [Submodule.starProjection_eq_self_iff.mpr hv_0_K] at hpK_lim
    simpa only [v_orth, sub_self] using hv_n_lim.sub hpK_lim
  let t_star : ℕ → P → ℝ := fun n k ↦ if hk : k ∈ P_s then t (φ n) k else 0
  let t_out : ℕ → P → ℝ := fun n k ↦ if k ∈ P_s then 0 else t (φ n) k
  let t_ker : ℕ → P → ℝ := fun n k ↦ if hk : k ∈ P_s then (v_K n).ofLp ⟨k, hk⟩ else 0
  let t_orth : ℕ → P → ℝ := fun n k ↦ if hk : k ∈ P_s then (v_orth n).ofLp ⟨k, hk⟩ else 0
  have ht_split : ∀ n, t (φ n) = t_star n + t_out n := fun n ↦ by
    ext k; by_cases hk : k ∈ P_s <;> simp [t_star, t_out, hk]
  have ht_star_split : ∀ n, t_star n = t_ker n + t_orth n := fun n ↦ by
    ext k; by_cases hk : k ∈ P_s <;> simp [t_star, t_ker, t_orth, v_K, v_orth, v_n, hk]
  have ht_ker_lim : Tendsto t_ker atTop (𝓝 t₀) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases hk : k ∈ P_s
    · have hvk : Tendsto (fun n ↦ (v_K n).ofLp ⟨k, hk⟩) atTop (𝓝 (v_0.ofLp ⟨k, hk⟩)) := by
        have h1 : Tendsto (fun n ↦ (v_K n - v_0).ofLp ⟨k, hk⟩) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun n ↦ ‖v_K n - v_0‖) (fun n ↦ ?_) ?_
          · exact PiLp.norm_apply_le (v_K n - v_0) ⟨k, hk⟩
          · rw [← tendsto_zero_iff_norm_tendsto_zero,
              ← sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr hv_0_K)]
            exact ((pK.continuous.tendsto v_0).comp hv_n_lim).sub (tendsto_const_nhds (x := v_0))
        simpa using h1.add (tendsto_const_nhds (x := v_0.ofLp ⟨k, hk⟩))
      simpa only [t_ker, hk, ↓reduceDIte, v_0, WithLp.ofLp_toLp] using hvk
    · have ht0k : t₀ k = 0 :=
        apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport ht₀_face hk
      simp [t_ker, hk, ht0k]
  have ht_out_l1_lim : Tendsto (fun n ↦ l1Norm (t_out n)) atTop (𝓝 0) := by
    have ht_out_lim : Tendsto t_out atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro k
      by_cases hk : k ∈ P_s
      · simp [t_out, hk]
      · have ht0k : t₀ k = 0 :=
          apply_eq_zero_of_mem_normZeroFace_of_notMem_activeSupport ht₀_face hk
        have h1 : Tendsto (fun n ↦ t (φ n) k) atTop (𝓝 (t₀ k)) :=
          ((continuous_apply k).tendsto t₀).comp ht_lim
        simpa only [t_out, hk, ↓reduceIte, ht0k, Pi.zero_apply] using h1
    have hcomp : Tendsto (l1Norm ∘ t_out) atTop (𝓝 0) := by
      simpa only [l1Norm_zero] using (continuous_l1Norm (P := P)).tendsto 0 |>.comp ht_out_lim
    exact hcomp
  have ht_orth_l1_lim : Tendsto (fun n ↦ l1Norm (t_orth n)) atTop (𝓝 0) := by
    have ht_orth_lim : Tendsto t_orth atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro k
      by_cases hk : k ∈ P_s
      · have h1 : Tendsto (fun n ↦ (v_orth n).ofLp ⟨k, hk⟩) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun n ↦ PiLp.norm_apply_le (v_orth n) ⟨k, hk⟩) ?_
          exact tendsto_zero_iff_norm_tendsto_zero.mp hv_orth_lim
        simpa [t_orth, hk] using h1
      · simp [t_orth, hk]
    have hcomp : Tendsto (l1Norm ∘ t_orth) atTop (𝓝 0) := by
      simpa only [l1Norm_zero] using (continuous_l1Norm (P := P)).tendsto 0 |>.comp ht_orth_lim
    exact hcomp
  have hmul_ker_lim : Tendsto (fun n ↦ (X₀ + H (φ n)).toMatrix *ᵥ t_ker n) atTop
      (𝓝 (X₀.toMatrix *ᵥ t₀)) := by
    have hmat_lim : Tendsto (fun n ↦ (X₀ + H (φ n)).toMatrix) atTop (𝓝 X₀.toMatrix) :=
      (Matrix.SymmFrobenius.continuous_toMatrix.tendsto X₀).comp hX_add_lim
    have hcont_mv : Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦ p.1 *ᵥ p.2) := by
      refine continuous_pi fun k ↦ ?_
      change Continuous (fun p : Matrix P P ℝ × (P → ℝ) ↦ ∑ j : P, p.1 k j * p.2 j)
      fun_prop
    have hmvt := hcont_mv.tendsto (X₀.toMatrix, t₀)
    rw [nhds_prod_eq] at hmvt
    exact hmvt.comp (hmat_lim.prodMk ht_ker_lim)
  let thresh : ℝ := min 1 (c_s / (2 * ((Fintype.card P : ℝ) + 1)))
  have hthresh_pos : 0 < thresh := lt_min zero_lt_one (by positivity)
  have hev_Hnorm : ∀ᶠ n in atTop, ‖H (φ n)‖ ≤ thresh :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hH_lim).eventually (Iic_mem_nhds hthresh_pos)
  have hev_mul : ∀ᶠ n in atTop,
      ∀ k ∉ P_s, δ₀ / 2 ≤ ((X₀ + H (φ n)).toMatrix *ᵥ t_ker n) k := by
    have hall : ∀ k : P, ∀ᶠ n in atTop,
        k ∉ P_s → δ₀ / 2 ≤ ((X₀ + H (φ n)).toMatrix *ᵥ t_ker n) k := fun k ↦ by
      by_cases hk : k ∈ P_s
      · exact Eventually.of_forall fun _ hnot ↦ False.elim (hnot hk)
      · have hk_lim := (tendsto_pi_nhds.mp hmul_ker_lim k).eventually
          (Ici_mem_nhds (a := δ₀ / 2) (by linarith [hδ₀_le k hk, hδ₀_pos]))
        exact hk_lim.mono fun n hn _ ↦ hn
    exact eventually_all.mpr hall |>.mono fun n hn k hk ↦ hn k hk
  have hev_small : ∀ᶠ n in atTop,
      (‖X₀‖ + 1) * (2 * l1Norm (t_orth n) + l1Norm (t_out n)) ≤ δ₀ := by
    have hlim_zero : Tendsto
        (fun n ↦ (‖X₀‖ + 1) * (2 * l1Norm (t_orth n) + l1Norm (t_out n))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ‖X₀‖ + 1)).mul
        ((tendsto_const_nhds.mul ht_orth_l1_lim).add ht_out_l1_lim)
    exact hlim_zero.eventually (Iic_mem_nhds hδ₀_pos)
  obtain ⟨n, hn_H, hn_mul, hn_small⟩ := (hev_Hnorm.and (hev_mul.and hev_small)).exists
  have hH1 : ‖H (φ n)‖ ≤ 1 := hn_H.trans (min_le_left _ _)
  have hX_norm : ‖X₀ + H (φ n)‖ ≤ ‖X₀‖ + 1 := (norm_add_le X₀ (H (φ n))).trans (by linarith)
  have hstar_lb : 0 ≤ t_star n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_star n) := by
    have hveq : t_star n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_star n) =
        (v_n n).ofLp ⬝ᵥ ((principalSubmatrix P_s (X₀ + H (φ n))).toMatrix *ᵥ (v_n n).ofLp) := by
      simpa only [t_star, v_n, WithLp.ofLp_toLp] using
        (dotProduct_mulVec_principalSubmatrix P_s (X₀ + H (φ n)) (v_n n).ofLp).symm
    rw [hveq]
    have hv_split : (v_n n).ofLp = (v_K n).ofLp + (v_orth n).ofLp := by
      ext k; simp [v_K, v_orth]
    have hX0K : Xs.toMatrix *ᵥ (v_K n).ofLp = 0 :=
      (hK_ker_eq (v_K n)).mp (Submodule.starProjection_apply_mem K_s (v_n n))
    have hHK : (principalSubmatrix P_s (H (φ n))).toMatrix *ᵥ (v_K n).ofLp = 0 :=
      hH_ker (φ n) (v_K n) (Submodule.starProjection_apply_mem K_s (v_n n))
    have hXHK : (principalSubmatrix P_s (X₀ + H (φ n))).toMatrix *ᵥ (v_K n).ofLp = 0 := by
      rw [map_add, map_add, Matrix.add_mulVec, hX0K, hHK, add_zero]
    have hK_left : ∀ u : ↥P_s → ℝ,
        (v_K n).ofLp ⬝ᵥ ((principalSubmatrix P_s (X₀ + H (φ n))).toMatrix *ᵥ u) = 0 := fun u ↦ by
      rw [← (principalSubmatrix P_s (X₀ + H (φ n))).isSymm_toMatrix.dotProduct_mulVec_comm,
        hXHK, dotProduct_zero]
    rw [hv_split, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hXHK, dotProduct_zero, zero_add, hK_left, zero_add, map_add, map_add,
      Matrix.add_mulVec, dotProduct_add, dotProduct_zero, zero_add]
    have h1 : c_s * ‖v_orth n‖ ^ 2 ≤ (v_orth n).ofLp ⬝ᵥ (Xs.toMatrix *ᵥ (v_orth n).ofLp) :=
      hc_s_bound (v_orth n) (Submodule.sub_starProjection_mem_orthogonal (v_n n))
    have h2 : |(v_orth n).ofLp ⬝ᵥ ((principalSubmatrix P_s (H (φ n))).toMatrix *ᵥ
        (v_orth n).ofLp)| ≤ (c_s / 2) * ‖v_orth n‖ ^ 2 := by
      have hdot : (v_orth n).ofLp ⬝ᵥ ((principalSubmatrix P_s (H (φ n))).toMatrix *ᵥ
          (v_orth n).ofLp) = t_orth n ⬝ᵥ ((H (φ n)).toMatrix *ᵥ t_orth n) := by
        simpa only [t_orth] using
          dotProduct_mulVec_principalSubmatrix P_s (H (φ n)) (v_orth n).ofLp
      rw [hdot]
      have hl1_eq : l1Norm (t_orth n) = ∑ k : ↥P_s, |(v_orth n).ofLp k| := by
        have h1 : (∑ x : ↥P_s, |(v_orth n).ofLp x|) = ∑ k ∈ P_s, |t_orth n k| := by
          rw [← Finset.sum_coe_sort P_s (fun k ↦ |t_orth n k|)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [t_orth, x.2]
        rw [l1Norm_def, h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ P_s) fun k _ hk ↦ ?_
        simp [t_orth, hk]
      have hbd := abs_dotProduct_mulVec_le_norm_mul_l1Norm (H (φ n)) (t_orth n) (t_orth n)
      have hsq_bd : l1Norm (t_orth n) * l1Norm (t_orth n) ≤
          (Fintype.card P : ℝ) * ‖v_orth n‖ ^ 2 := by
        let u₁ : EuclideanSpace ℝ ↥P_s := WithLp.toLp 2 (fun _ : ↥P_s ↦ (1 : ℝ))
        let u₂ : EuclideanSpace ℝ ↥P_s := WithLp.toLp 2 (fun k : ↥P_s ↦ |(v_orth n).ofLp k|)
        have hinner : inner ℝ u₁ u₂ = l1Norm (t_orth n) := by
          rw [hl1_eq]
          simp [u₁, u₂, PiLp.inner_apply, mul_comm]
        have hu₁_sq : ‖u₁‖ ^ 2 = (P_s.card : ℝ) := by
          simp [u₁, EuclideanSpace.norm_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
        have hu₂_sq : ‖u₂‖ ^ 2 = ‖v_orth n‖ ^ 2 := by
          simp [u₂, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        have hcs := real_inner_le_norm u₁ u₂
        rw [hinner] at hcs
        have hcs_sq := mul_le_mul hcs hcs (l1Norm_nonneg _) (by positivity)
        have hcard_le : (P_s.card : ℝ) ≤ Fintype.card P := by
          exact_mod_cast Finset.card_le_univ P_s
        calc l1Norm (t_orth n) * l1Norm (t_orth n)
          _ ≤ (‖u₁‖ * ‖u₂‖) * (‖u₁‖ * ‖u₂‖) := hcs_sq
          _ = ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := by ring
          _ = (P_s.card : ℝ) * ‖v_orth n‖ ^ 2 := by rw [hu₁_sq, hu₂_sq]
          _ ≤ (Fintype.card P : ℝ) * ‖v_orth n‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      have hH_le_cs : ‖H (φ n)‖ * (Fintype.card P : ℝ) ≤ c_s / 2 := by
        have hH2 : ‖H (φ n)‖ ≤ c_s / (2 * ((Fintype.card P : ℝ) + 1)) :=
          hn_H.trans (min_le_right _ _)
        have hposP : (0 : ℝ) < (Fintype.card P : ℝ) + 1 := by positivity
        calc ‖H (φ n)‖ * (Fintype.card P : ℝ)
          _ ≤ (c_s / (2 * ((Fintype.card P : ℝ) + 1))) * ((Fintype.card P : ℝ) + 1) := by
              refine mul_le_mul hH2 (by linarith) (Nat.cast_nonneg _) (by positivity)
          _ = c_s / 2 := by field_simp [hposP.ne']
      calc |t_orth n ⬝ᵥ ((H (φ n)).toMatrix *ᵥ t_orth n)|
        _ ≤ ‖H (φ n)‖ * (l1Norm (t_orth n) * l1Norm (t_orth n)) := by
            simpa [mul_assoc] using hbd
        _ ≤ ‖H (φ n)‖ * ((Fintype.card P : ℝ) * ‖v_orth n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_bd (norm_nonneg _)
        _ = (‖H (φ n)‖ * (Fintype.card P : ℝ)) * ‖v_orth n‖ ^ 2 := by ring
        _ ≤ (c_s / 2) * ‖v_orth n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hH_le_cs (sq_nonneg _)
    have h3 := abs_le.mp h2
    have hcs_half : 0 ≤ (c_s / 2) * ‖v_orth n‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith [h3.1]
  have hcross_ker : (δ₀ / 2) * l1Norm (t_out n) ≤
      t_out n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_ker n) := by
    have hl1_out : l1Norm (t_out n) = ∑ k : P, t_out n k :=
      l1Norm_eq_sum_of_nonneg fun k ↦ by
        dsimp only [t_out]; split_ifs with hk
        · exact le_rfl
        · exact (ht_simp (φ n)).1 k
    rw [hl1_out, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k ∈ P_s
    · simp [t_out, hk]
    · simp only [t_out, hk, ↓reduceIte]
      rw [mul_comm (δ₀ / 2)]
      exact mul_le_mul_of_nonneg_left (hn_mul k hk) ((ht_simp (φ n)).1 k)
  have hcross_orth : |t_out n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_orth n)| ≤
      (‖X₀‖ + 1) * l1Norm (t_out n) * l1Norm (t_orth n) :=
    (abs_dotProduct_mulVec_le_norm_mul_l1Norm (X₀ + H (φ n)) (t_out n) (t_orth n)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hX_norm (l1Norm_nonneg _)) (l1Norm_nonneg _))
  have hout_quad : |t_out n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_out n)| ≤
      (‖X₀‖ + 1) * l1Norm (t_out n) * l1Norm (t_out n) :=
    (abs_dotProduct_mulVec_le_norm_mul_l1Norm (X₀ + H (φ n)) (t_out n) (t_out n)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hX_norm (l1Norm_nonneg _)) (l1Norm_nonneg _))
  have hsymm_cross : t_star n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_out n) =
      t_out n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_star n) :=
    (X₀ + H (φ n)).isSymm_toMatrix.dotProduct_mulVec_comm
  have hexpand : t (φ n) ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t (φ n)) =
      t_star n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_star n) +
      2 * (t_out n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_ker n)) +
      2 * (t_out n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_orth n)) +
      t_out n ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t_out n) := by
    rw [ht_split n, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsymm_cross]
    simp only [ht_star_split n, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have hnonneg_total : 0 ≤ t (φ n) ⬝ᵥ ((X₀ + H (φ n)).toMatrix *ᵥ t (φ n)) := by
    rw [hexpand]
    have ho := (abs_le.mp hcross_orth).1
    have hq := (abs_le.mp hout_quad).1
    have hl1_nn := l1Norm_nonneg (t_out n)
    have hrem : 0 ≤ l1Norm (t_out n) *
        (δ₀ - (‖X₀‖ + 1) * (2 * l1Norm (t_orth n) + l1Norm (t_out n))) :=
      mul_nonneg hl1_nn (by linarith)
    linarith
  exact (ht_neg (φ n)).not_ge hnonneg_total

/-- **Remark (Section 3)**: Assumptions j) (`IsDualStrictlyComplementary X₀ U₀`) and jjj)
(`IsExactZeroAnnihilator X₀ τ S J_part`) imply that `X₀` is primal strictly complementary to
`U₀`. -/
theorem isPrimalStrictlyComplementary_of_dual_and_exactZeroAnnihilator {P ι σ : Type*} [Fintype P]
    [LinearOrder ι] {X₀ U₀ : Matrix.SymmFrobenius P}
    (hX₀ : X₀ ∈ copositiveCone P) (hne : (normZeroSet X₀).Nonempty)
    {J : Finset ι} {τ : ι → P → ℝ} (hJ : IsZeroVertexIndexing X₀ J τ)
    {S : Finset σ} {J_part : σ → Finset ι} (hmax : IsMaximalZeroCover X₀ J τ S J_part)
    (hdual : IsDualStrictlyComplementary X₀ U₀)
    (hexact : IsExactZeroAnnihilator X₀ τ S J_part) :
    IsPrimalStrictlyComplementary X₀ U₀ := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  obtain ⟨U_part, hUp_face, hU₀_eq, hspec⟩ :=
    (isDualStrictlyComplementary_iff_exists_pos_upperPairs hX₀ hne hJ hmax).mp hdual
  let C₁ : Set (Matrix.SymmFrobenius P) :=
    { X : Matrix.SymmFrobenius P | X ∈ (copositiveCone P : Set _) ∧ inner ℝ X U₀ = 0 }
  have hX₀_C₁ : X₀ ∈ C₁ := ⟨hX₀, hdual.mem_copositiveComplementaritySet.2.2⟩
  have h0_C₁ : (0 : Matrix.SymmFrobenius P) ∈ C₁ :=
    ⟨(copositiveCone P).zero_mem, inner_zero_left U₀⟩
  let W₁ : Submodule ℝ (Matrix.SymmFrobenius P) := Submodule.span ℝ C₁
  have haff_C₁ : affineSpan ℝ C₁ = W₁.toAffineSubspace := by
    refine le_antisymm (affineSpan_le.mpr Submodule.subset_span) ?_
    intro x hx
    change x ∈ W₁ at hx
    have hdir : W₁ ≤ (affineSpan ℝ C₁).direction := by
      rw [Submodule.span_le]
      intro y hy
      change y ∈ (affineSpan ℝ C₁).direction
      rw [direction_affineSpan]
      simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ hy h0_C₁
    simpa only [vadd_eq_add, add_zero] using
      AffineSubspace.vadd_mem_of_mem_direction (hdir hx) (subset_affineSpan ℝ C₁ h0_C₁)
  have hC₁_ann : ∀ Y ∈ C₁, ∀ s ∈ S, ∀ i ∈ J_part s, ∀ k ∈ activeSupport τ J_part s,
      (Y.toMatrix *ᵥ τ i) k = 0 := by
    intro Y ⟨hY_cop, hY_orth⟩ s hs i hi k hk
    have hU_nonneg : ∀ r ∈ S, 0 ≤ inner ℝ Y (U_part r) := fun r hr ↦ by
      rw [real_inner_comm]
      exact (innerDual_cpCone P ▸ hY_cop) (faceCpCone_le_cpCone
        (fun j hj q ↦ (hτ j (hmax.1.part_subset hr hj)).1.1 q) (hUp_face r hr))
    have hsum_inner : ∑ r ∈ S, inner ℝ Y (U_part r) = 0 := by
      rw [← inner_sum, ← hU₀_eq, hY_orth]
    have hUs0 : inner ℝ Y (U_part s) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hU_nonneg).mp hsum_inner s hs
    obtain ⟨α, m, t, hα_pos, ht_hull, hUp_eq⟩ := hspec s hs
    have hadd_quad : ∀ a ∈ J_part s, ∀ b ∈ J_part s,
        (τ a + τ b) ⬝ᵥ (Y.toMatrix *ᵥ (τ a + τ b)) = 0 := fun a ha b hb ↦ by
      have hquad_pair : ∀ p ∈ upperPairs (J_part s),
          (τ p.1 + τ p.2) ⬝ᵥ (Y.toMatrix *ᵥ (τ p.1 + τ p.2)) = 0 := by
        have hsum_up :
            (∑ p ∈ upperPairs (J_part s),
              α p * ((τ p.1 + τ p.2) ⬝ᵥ (Y.toMatrix *ᵥ (τ p.1 + τ p.2)))) +
            ∑ l : Fin m, (t l ⬝ᵥ (Y.toMatrix *ᵥ t l)) = 0 := by
          simpa only [hUp_eq, inner_add_right, inner_sum, inner_smul_right,
            inner_rankOneSymm_right] using hUs0
        have hnn_up : ∀ p ∈ upperPairs (J_part s),
            0 ≤ α p * ((τ p.1 + τ p.2) ⬝ᵥ (Y.toMatrix *ᵥ (τ p.1 + τ p.2))) := fun p hp ↦ by
          obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp hp
          exact mul_nonneg (hα_pos p hp).le (hY_cop _ fun q ↦
            add_nonneg ((hτ p.1 (hmax.1.part_subset hs hp1)).1.1 q)
              ((hτ p.2 (hmax.1.part_subset hs hp2)).1.1 q))
        have hnn_t : ∀ l : Fin m, 0 ≤ t l ⬝ᵥ (Y.toMatrix *ᵥ t l) := fun l ↦
          hY_cop _ fun q ↦ by
            rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp (ht_hull l) with
              hl0 | ⟨c, hc, u, hu, htl⟩
            · simp [hl0]
            · rw [htl, Pi.smul_apply, smul_eq_mul]
              exact mul_nonneg hc.le
                ((normZeroFace_subset_normZeroSet hX₀ hτ hmax.1 hs hu).1.1 q)
        have hsum1 : ∑ p ∈ upperPairs (J_part s),
            α p * ((τ p.1 + τ p.2) ⬝ᵥ (Y.toMatrix *ᵥ (τ p.1 + τ p.2))) = 0 := by
          have h1 := Finset.sum_nonneg hnn_up
          have h2 : 0 ≤ ∑ l : Fin m, (t l ⬝ᵥ (Y.toMatrix *ᵥ t l)) :=
            Finset.sum_nonneg fun l _ ↦ hnn_t l
          linarith
        intro p hp
        have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_up).mp hsum1 p hp
        exact (mul_eq_zero.mp hp0).resolve_left (hα_pos p hp).ne'
      rcases le_total a b with hab | hba
      · exact hquad_pair (a, b) (mem_upperPairs_iff.mpr ⟨ha, hb, hab⟩)
      · rw [add_comm]; exact hquad_pair (b, a) (mem_upperPairs_iff.mpr ⟨hb, ha, hba⟩)
    have hquad_i : τ i ⬝ᵥ (Y.toMatrix *ᵥ τ i) = 0 := by
      have h2 := hadd_quad i hi i hi
      have h2eq : (τ i + τ i) ⬝ᵥ (Y.toMatrix *ᵥ (τ i + τ i)) =
          4 * (τ i ⬝ᵥ (Y.toMatrix *ᵥ τ i)) := by
        simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        ring
      linarith
    have hYi_nn : ∀ q, 0 ≤ (Y.toMatrix *ᵥ τ i) q :=
      mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hY_cop
        (hτ i (hmax.1.part_subset hs hi)).1.1 hquad_i
    obtain ⟨j, hj, hk_supp⟩ := mem_activeSupport_iff.mp hk
    have hXj_nn : ∀ q, 0 ≤ (Y.toMatrix *ᵥ τ j) q := by
      have hquad_j : τ j ⬝ᵥ (Y.toMatrix *ᵥ τ j) = 0 := by
        have h2 := hadd_quad j hj j hj
        have h2eq : (τ j + τ j) ⬝ᵥ (Y.toMatrix *ᵥ (τ j + τ j)) =
            4 * (τ j ⬝ᵥ (Y.toMatrix *ᵥ τ j)) := by
          simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
          ring
        linarith
      exact mulVec_nonneg_of_mem_copositiveCone_of_quadForm_eq_zero hY_cop
        (hτ j (hmax.1.part_subset hs hj)).1.1 hquad_j
    have hmid_simp : (1 / 2 : ℝ) • (τ i + τ j) ∈ Optimization.piStdSimplex P := by
      refine ⟨fun q ↦ mul_nonneg (by positivity)
        (add_nonneg ((hτ i (hmax.1.part_subset hs hi)).1.1 q)
          ((hτ j (hmax.1.part_subset hs hj)).1.1 q)), ?_⟩
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
        (hτ i (hmax.1.part_subset hs hi)).1.2, (hτ j (hmax.1.part_subset hs hj)).1.2]
      norm_num
    have hmid_quad : ((1 / 2 : ℝ) • (τ i + τ j)) ⬝ᵥ
        (Y.toMatrix *ᵥ ((1 / 2 : ℝ) • (τ i + τ j))) = 0 := by
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hadd_quad i hi j hj, mul_zero]
    have hk_mid : k ∈ vecSupp ((1 / 2 : ℝ) • (τ i + τ j)) := by
      rw [mem_vecSupp_iff_pos_of_nonneg (hmid_simp.1)]
      have hjk_pos : 0 < τ j k :=
        (mem_vecSupp_iff_pos_of_nonneg (hτ j (hmax.1.part_subset hs hj)).1.1).mp hk_supp
      have hik_nn : 0 ≤ τ i k := (hτ i (hmax.1.part_subset hs hi)).1.1 k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith
    have hmul_mid0 := mulVec_eq_zero_of_mem_copositiveCone_of_quadForm_eq_zero_of_mem_vecSupp hY_cop
      hmid_simp.1 hmid_quad hk_mid
    have hsum_k0 : (Y.toMatrix *ᵥ τ i) k + (Y.toMatrix *ᵥ τ j) k = 0 := by
      simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul] at hmul_mid0
      linarith
    linarith [hYi_nn k, hXj_nn k]
  have hW₁_ann : ∀ H ∈ W₁, ∀ s ∈ S, ∀ i ∈ J_part s, ∀ k ∈ activeSupport τ J_part s,
      (H.toMatrix *ᵥ τ i) k = 0 := by
    intro H hH s hs i hi k hk
    induction hH using Submodule.span_induction with
    | mem Y hY => exact hC₁_ann Y hY s hs i hi k hk
    | zero => simp
    | add A B _ _ hA hB => simp [Matrix.add_mulVec, hA, hB]
    | smul c A _ hA => simp [Matrix.smul_mulVec, hA]
  obtain ⟨ε, hε_pos, hε_mem⟩ :=
    exists_ball_subset_copositiveCone_of_ann hX₀ hne hJ hmax hexact W₁ hW₁_ann
  refine ⟨hX₀, hdual.2.1, ?_⟩
  have hC₁_eq : C₁ = (copositiveCone P : Set (Matrix.SymmFrobenius P)) ∩
      ((Submodule.span ℝ ({U₀} : Set (Matrix.SymmFrobenius P)))ᗮ : Set _) := by
    ext X
    simp only [C₁, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [← hC₁_eq, mem_intrinsicInterior_iff_exists_isOpen]
  refine ⟨subset_affineSpan ℝ C₁ hX₀_C₁, Metric.ball X₀ ε, Metric.isOpen_ball,
    Metric.mem_ball_self hε_pos, ?_⟩
  rintro X ⟨hX_ball, hX_aff⟩
  rw [haff_C₁] at hX_aff
  have hH_mem : X - X₀ ∈ W₁ := W₁.sub_mem hX_aff (Submodule.subset_span hX₀_C₁)
  have hH_norm : ‖X - X₀‖ < ε := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hX_ball
  have hX_cop : X ∈ copositiveCone P := by
    simpa only [add_sub_cancel] using hε_mem (X - X₀) hH_mem hH_norm
  have hX_orth : inner ℝ X U₀ = 0 := by
    have hW₁_orth : ∀ Z ∈ W₁, inner ℝ Z U₀ = 0 := fun Z hZ ↦ by
      induction hZ using Submodule.span_induction with
      | mem Y hY => exact hY.2
      | zero => exact inner_zero_left U₀
      | add A B _ _ hA hB => rw [inner_add_left, hA, hB, add_zero]
      | smul c A _ hA => rw [inner_smul_left, hA, mul_zero]
    have hdiff0 := hW₁_orth (X - X₀) hH_mem
    rw [inner_sub_left, hX₀_C₁.2, sub_zero] at hdiff0
    exact hdiff0
  exact ⟨hX_cop, hX_orth⟩

/-- **Proposition 3.3, parts ii)–iii)**: under Assumption j) (`IsDualStrictlyComplementary X₀ U₀`),
for any `U_part : σ → Matrix.SymmFrobenius P` decomposing `U₀` into `faceCpCone τ J_part s`,
for every `s ∈ S`, the principal submatrix `W₀ s := principalSubmatrix (activeSupport τ J_part s)
(U_part s)` admits a strictly positive CP factorization `W₀ s = M * Mᵀ` (`M > 0`), and both
`principalSubmatrix (activeSupport τ J_part s) X₀` and `W₀ s` belong to `ProperCone.psdCone`
with their sum lying in `interior (ProperCone.psdCone)`. -/
theorem proposition_P_A_ii_iii {P ι σ : Type*} [Fintype P] [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hdual : IsDualStrictlyComplementary X₀ U₀) :
    ∃ U_part : σ → Matrix.SymmFrobenius P,
      (∀ s ∈ S, U_part s ∈ faceCpCone τ J_part s) ∧
      U₀ = ∑ s ∈ S, U_part s ∧
      ∀ s ∈ S,
        let P_s := activeSupport τ J_part s
        let Xs := principalSubmatrix P_s X₀
        let Ws := principalSubmatrix P_s (U_part s)
        (∃ (n : ℕ) (M : Matrix ↥P_s (Fin n) ℝ),
          0 < n ∧ Ws.toMatrix = M * Mᵀ ∧ ∀ k j, 0 < M k j) ∧
        Xs ∈ ProperCone.psdCone ↥P_s ∧
        Ws ∈ ProperCone.psdCone ↥P_s ∧
        Xs + Ws ∈ interior (ProperCone.psdCone ↥P_s : Set (Matrix.SymmFrobenius ↥P_s)) := by
  classical
  have hJne : J.Nonempty := (hJ.nonempty_iff hX₀).mpr hne
  have hτ : ∀ j ∈ J, τ j ∈ normZeroSet X₀ := fun j hj ↦ hJ.mem_normZeroSet hj
  obtain ⟨U_part, hUp_face, hU₀_eq, hspec⟩ :=
    (isDualStrictlyComplementary_iff_exists_pos_upperPairs hX₀ hne hJ hmax).mp hdual
  refine ⟨U_part, hUp_face, hU₀_eq, fun s hs ↦ ?_⟩
  dsimp only
  let P_s := activeSupport τ J_part s
  let Xs := principalSubmatrix P_s X₀
  let Ws := principalSubmatrix P_s (U_part s)
  have hXs_psd : Xs ∈ ProperCone.psdCone ↥P_s :=
    principalSubmatrix_activeSupport_mem_psdCone hX₀ hτ hmax.1 hJne hs
  have hWs_cp : Ws ∈ cpCone ↥P_s :=
    principalSubmatrix_mem_cpCone P_s
      (faceCpCone_le_cpCone (fun j hj k ↦ (hτ j (hmax.1.part_subset hs hj)).1.1 k)
        (hUp_face s hs))
  have hWs_psd : Ws ∈ ProperCone.psdCone ↥P_s := cpCone_le_psdCone ↥P_s hWs_cp
  obtain ⟨α, m, t, hα_pos, ht_hull, hUp_eq⟩ := hspec s hs
  have hpart_ne : (J_part s).Nonempty := hmax.1.part_nonempty hJne hs
  -- Part ii): strictly positive CP factorization of `Ws`
  have hWs_pos_fact : ∃ (n : ℕ) (M : Matrix ↥P_s (Fin n) ℝ),
      0 < n ∧ Ws.toMatrix = M * Mᵀ ∧ ∀ k j, 0 < M k j := by
    let τ_s : ι → ↥P_s → ℝ := fun j k ↦ τ j k.1
    let b_s : ↥(upperPairs (J_part s)) → ↥P_s → ℝ := fun p ↦
      √(α p.1) • (τ_s p.1.1 + τ_s p.1.2)
    let t_s : Fin m → ↥P_s → ℝ := fun i k ↦ t i k.1
    have hWs_eq : Ws = (∑ p : ↥(upperPairs (J_part s)), rankOneSymm (b_s p)) +
        ∑ i : Fin m, rankOneSymm (t_s i) := by
      have hUp' : U_part s =
          (∑ p : ↥(upperPairs (J_part s)), rankOneSymm (√(α p.1) • (τ p.1.1 + τ p.1.2))) +
          ∑ i : Fin m, rankOneSymm (t i) := by
        rw [hUp_eq, ← Finset.sum_coe_sort (s := upperPairs (J_part s))]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [rankOneSymm_smul, Real.sq_sqrt (hα_pos p.1 p.2).le]
      rw [show Ws = principalSubmatrix P_s (U_part s) from rfl, hUp', map_add, map_sum, map_sum]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ principalSubmatrix_rankOneSymm P_s _)
        (Finset.sum_congr rfl fun _ _ ↦ principalSubmatrix_rankOneSymm P_s _)
    let tHat : ↥P_s → ℝ := (∑ p : ↥(upperPairs (J_part s)), b_s p) + ∑ i : Fin m, t_s i
    have htHat_pos : ∀ k : ↥P_s, 0 < tHat k := fun k ↦ by
      obtain ⟨j₀, hj₀, hk_supp⟩ := mem_activeSupport_iff.mp k.2
      have hb_nn : ∀ p : ↥(upperPairs (J_part s)), 0 ≤ b_s p k := fun p ↦ by
        obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp p.2
        exact mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg ((hτ p.1.1 (hmax.1.part_subset hs hp1)).1.1 k.1)
            ((hτ p.1.2 (hmax.1.part_subset hs hp2)).1.1 k.1))
      have ht_nn : ∀ i : Fin m, 0 ≤ t_s i k := fun i ↦ by
        rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp (ht_hull i) with
          hi0 | ⟨c, hc, u, hu, hti⟩
        · simp only [t_s, hi0, Pi.zero_apply, le_refl]
        · rw [show t_s i k = c * u k.1 by simp only [t_s, hti, Pi.smul_apply, smul_eq_mul]]
          exact mul_nonneg hc.le ((normZeroFace_subset_normZeroSet hX₀ hτ hmax.1 hs hu).1.1 k.1)
      have hj₀_pos : 0 < b_s ⟨(j₀, j₀), mem_upperPairs_iff.mpr ⟨hj₀, hj₀, le_rfl⟩⟩ k := by
        have hτj₀ : 0 < τ j₀ k.1 := (mem_vecSupp_iff_pos_of_nonneg
          (hτ j₀ (hmax.1.part_subset hs hj₀)).1.1).mp hk_supp
        have hαj₀ := Real.sqrt_pos.mpr
          (hα_pos (j₀, j₀) (mem_upperPairs_iff.mpr ⟨hj₀, hj₀, le_rfl⟩))
        change √(α (j₀, j₀)) * (τ j₀ k.1 + τ j₀ k.1) > 0
        positivity
      have hsum_b_pos : 0 < (∑ p : ↥(upperPairs (J_part s)), b_s p) k := by
        rw [Finset.sum_apply]
        exact Finset.sum_pos' (fun p _ ↦ hb_nn p) ⟨_, Finset.mem_univ _, hj₀_pos⟩
      have hsum_t_nn : 0 ≤ (∑ i : Fin m, t_s i) k := by
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun i _ ↦ ht_nn i
      exact add_pos_of_pos_of_nonneg hsum_b_pos hsum_t_nn
    obtain ⟨J_b, hJb_sub, hJb_li, hJb_span⟩ :=
      exists_linearIndependent_subset_span_eq (J_part s) τ_s
    have hJb_span' : Submodule.span ℝ (τ_s '' (J_b : Set ι)) =
        Submodule.span ℝ (τ_s '' (J_part s : Set ι)) := hJb_span
    let K := ↥(upperPairs J_b)
    let gK : K → Matrix.SymmFrobenius ↥P_s :=
      fun p ↦ rankOneSymm (τ_s p.1.1 + τ_s p.1.2)
    have hgK_li : LinearIndependent ℝ gK := linearIndependent_upperPairs_outerSelf_add hJb_li
    let S_s : Submodule ℝ (Matrix.SymmFrobenius ↥P_s) := Submodule.span ℝ (Set.range gK)
    let bS : Module.Basis K ℝ S_s := Module.Basis.span hgK_li
    have ht_hull_s : ∀ i : Fin m, t_s i ∈ Submodule.span ℝ (τ_s '' (J_b : Set ι)) := fun i ↦ by
      rw [hJb_span']
      rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp (ht_hull i) with
        hi0 | ⟨c, -, u, hu, hti⟩
      · have hzero : t_s i = 0 := by
          ext k
          simp only [t_s, hi0, Pi.zero_apply]
        rw [hzero]; exact Submodule.zero_mem _
      · obtain ⟨w, -, -, rfl⟩ := mem_convexHull_image_finset_iff.mp hu
        have hts_eq : t_s i = ∑ j ∈ J_part s, (c * w j) • τ_s j := by
          ext k
          simp only [t_s, hti, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hts_eq]
        exact Submodule.sum_mem _ fun j hj ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    have hb_span_s : ∀ p : ↥(upperPairs (J_part s)),
        b_s p ∈ Submodule.span ℝ (τ_s '' (J_b : Set ι)) := fun p ↦ by
      rw [hJb_span']
      obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp p.2
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨p.1.1, hp1, rfl⟩) (Submodule.subset_span ⟨p.1.2, hp2, rfl⟩))
    have htHat_span_s : tHat ∈ Submodule.span ℝ (τ_s '' (J_b : Set ι)) :=
      Submodule.add_mem _ (Submodule.sum_mem _ fun p _ ↦ hb_span_s p)
        (Submodule.sum_mem _ fun i _ ↦ ht_hull_s i)
    have hmem_Ss_of_span : ∀ {v : ↥P_s → ℝ},
        v ∈ Submodule.span ℝ (τ_s '' (J_b : Set ι)) → rankOneSymm v ∈ S_s := fun hv ↦ by
      have hdiag : ∀ i ∈ J_b, rankOneSymm (τ_s i) ∈ S_s := fun i hi ↦ by
        have hp : (i, i) ∈ upperPairs J_b := mem_upperPairs_iff.mpr ⟨hi, hi, le_rfl⟩
        have hmem : gK ⟨(i, i), hp⟩ ∈ S_s := Submodule.subset_span ⟨⟨(i, i), hp⟩, rfl⟩
        have h4 : (1 / 4 : ℝ) • gK ⟨(i, i), hp⟩ = rankOneSymm (τ_s i) := by
          ext r c
          simp only [gK, map_smul, Matrix.smul_apply, toMatrix_rankOneSymm_apply, Pi.add_apply,
            smul_eq_mul]
          ring
        exact h4 ▸ S_s.smul_mem (1 / 4 : ℝ) hmem
      have hsymm : ∀ i ∈ J_b, ∀ j ∈ J_b,
          Matrix.SymmFrobenius.ofIsSymm
            (Matrix.vecMulVec (τ_s i) (τ_s j) + Matrix.vecMulVec (τ_s j) (τ_s i))
            (by ext r c; dsimp [Matrix.vecMulVec_apply]; ring) ∈ S_s := fun i hi j hj ↦ by
        have hadd : rankOneSymm (τ_s i + τ_s j) ∈ S_s := by
          rcases le_total i j with hij | hji
          · exact Submodule.subset_span ⟨⟨(i, j), mem_upperPairs_iff.mpr ⟨hi, hj, hij⟩⟩, rfl⟩
          · have hcomm : τ_s j + τ_s i = τ_s i + τ_s j := add_comm _ _
            exact hcomm ▸
              Submodule.subset_span ⟨⟨(j, i), mem_upperPairs_iff.mpr ⟨hj, hi, hji⟩⟩, rfl⟩
        have hpol : Matrix.SymmFrobenius.ofIsSymm
            (Matrix.vecMulVec (τ_s i) (τ_s j) + Matrix.vecMulVec (τ_s j) (τ_s i))
            (by ext r c; dsimp [Matrix.vecMulVec_apply]; ring) =
            rankOneSymm (τ_s i + τ_s j) - rankOneSymm (τ_s i) - rankOneSymm (τ_s j) := by
          ext r c
          change τ_s i r * τ_s j c + τ_s j r * τ_s i c =
            (rankOneSymm (τ_s i + τ_s j) - rankOneSymm (τ_s i) - rankOneSymm (τ_s j)).toMatrix r c
          simp only [map_sub, Matrix.sub_apply, toMatrix_rankOneSymm_apply, Pi.add_apply]
          ring
        rw [hpol]
        exact S_s.sub_mem (S_s.sub_mem hadd (hdiag i hi)) (hdiag j hj)
      obtain ⟨αv, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hv
      have hexp : rankOneSymm (∑ i ∈ J_b, αv i • τ_s i) =
          (1 / 2 : ℝ) • ∑ i ∈ J_b, ∑ j ∈ J_b, (αv i * αv j) •
            Matrix.SymmFrobenius.ofIsSymm
              (Matrix.vecMulVec (τ_s i) (τ_s j) + Matrix.vecMulVec (τ_s j) (τ_s i))
              (by ext r c; dsimp [Matrix.vecMulVec_apply]; ring) := by
        ext r c
        simp only [toMatrix_rankOneSymm_apply, Finset.sum_apply, Pi.smul_apply, map_smul,
          map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        have h1 : (∑ i ∈ J_b, αv i * τ_s i r) * (∑ j ∈ J_b, αv j * τ_s j c) =
            ∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s i r * τ_s j c) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hswap : ∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s i r * τ_s j c) =
            ∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s j r * τ_s i c) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        calc (∑ i ∈ J_b, αv i * τ_s i r) * (∑ j ∈ J_b, αv j * τ_s j c)
          _ = ∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s i r * τ_s j c) := h1
          _ = (1 / 2 : ℝ) * ((∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s i r * τ_s j c)) +
                (∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s i r * τ_s j c))) := by ring
          _ = (1 / 2 : ℝ) * ((∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s i r * τ_s j c)) +
                (∑ i ∈ J_b, ∑ j ∈ J_b, αv i * αv j * (τ_s j r * τ_s i c))) := by congr 2
          _ = (1 / 2 : ℝ) * ∑ i ∈ J_b, ∑ j ∈ J_b,
                αv i * αv j * (τ_s i r * τ_s j c + τ_s j r * τ_s i c) := by
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      exact S_s.smul_mem (1 / 2 : ℝ) <| S_s.sum_mem fun i hi ↦ S_s.sum_mem fun j hj ↦
        S_s.smul_mem (αv i * αv j) (hsymm i hi j hj)
    have htHat_outer_Ss : rankOneSymm tHat ∈ S_s := hmem_Ss_of_span htHat_span_s
    have hpert_Ss : ∀ (θ : ℝ) (p : K),
        rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat) ∈ S_s := fun θ p ↦
      hmem_Ss_of_span (Submodule.add_mem _ (hb_span_s _) (Submodule.smul_mem _ θ htHat_span_s))
    let cK : K → ℝ := fun p ↦ α p.1
    have hcK_pos : ∀ p : K, 0 < cK p := fun p ↦ hα_pos p.1 (upperPairs_mono hJb_sub p.2)
    have hrank0 : ∀ p : K, rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩) = cK p • gK p :=
      fun p ↦ by
        rw [show b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ = √(cK p) • (τ_s p.1.1 + τ_s p.1.2)
          from rfl, rankOneSymm_smul, Real.sq_sqrt (hcK_pos p).le]
    let Tθ : ℝ → Matrix K K ℝ := fun θ q p ↦
      (cK q)⁻¹ * (bS.repr ⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat),
        hpert_Ss θ p⟩ q)
    have hTθ_cont : Continuous Tθ := by
      have hcoord : ∀ p q : K, Continuous fun θ : ℝ ↦ Tθ θ q p := fun p q ↦ by
        let A₀ : Matrix.SymmFrobenius ↥P_s :=
          rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩)
        let A₁ : Matrix.SymmFrobenius ↥P_s :=
          Matrix.SymmFrobenius.ofIsSymm
            (Matrix.vecMulVec (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩) tHat +
             Matrix.vecMulVec tHat (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩))
            (by ext r c; dsimp [Matrix.vecMulVec_apply]; ring)
        let A₂ : Matrix.SymmFrobenius ↥P_s := rankOneSymm tHat
        have hA₀ : A₀ ∈ S_s := by
          rw [show A₀ = rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + (0 : ℝ) • tHat)
            by simp only [A₀, zero_smul, add_zero]]
          exact hpert_Ss 0 p
        have hA₂ : A₂ ∈ S_s := htHat_outer_Ss
        have hA₁ : A₁ ∈ S_s := by
          have h1 : rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + (1 : ℝ) • tHat) ∈ S_s :=
            hpert_Ss 1 p
          have heq : A₁ = rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + (1 : ℝ) • tHat) -
              A₀ - A₂ := by
            ext r c
            simp only [A₁, A₀, A₂, map_sub, Matrix.sub_apply, one_smul]
            change b_s _ r * tHat c + tHat r * b_s _ c =
              (b_s _ r + tHat r) * (b_s _ c + tHat c) - b_s _ r * b_s _ c - tHat r * tHat c
            ring
          rw [heq]; exact S_s.sub_mem (S_s.sub_mem h1 hA₀) hA₂
        have hpoly : ∀ θ : ℝ,
            (⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat),
              hpert_Ss θ p⟩ : S_s) =
            (⟨A₀, hA₀⟩ : S_s) + θ • (⟨A₁, hA₁⟩ : S_s) + (θ ^ 2) • (⟨A₂, hA₂⟩ : S_s) := by
          intro θ
          ext r c
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, A₀, A₁, A₂]
          change (b_s _ r + θ * tHat r) * (b_s _ c + θ * tHat c) =
            b_s _ r * b_s _ c + θ * (b_s _ r * tHat c + tHat r * b_s _ c) +
              θ ^ 2 * (tHat r * tHat c)
          ring
        have hfun : (fun θ : ℝ ↦ Tθ θ q p) = fun θ ↦
            (cK q)⁻¹ * (bS.repr ⟨A₀, hA₀⟩ q + θ * bS.repr ⟨A₁, hA₁⟩ q +
              θ ^ 2 * bS.repr ⟨A₂, hA₂⟩ q) := by
          ext θ
          simp only [Tθ, hpoly θ, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfun]
        fun_prop
      exact continuous_pi fun q ↦ continuous_pi fun p ↦ hcoord p q
    have hT0 : Tθ 0 = 1 := by
      ext q p
      have h0 : (⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + (0 : ℝ) • tHat),
          hpert_Ss 0 p⟩ : S_s) = cK p • bS p := by
        ext r c
        have hbS : (bS p : Matrix.SymmFrobenius ↥P_s) = gK p :=
          congrArg Subtype.val (Module.Basis.span_apply hgK_li p)
        simp only [zero_smul, add_zero, Submodule.coe_smul_of_tower, hbS, ← hrank0 p]
      simp only [Tθ, h0, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, Matrix.one_apply_eq]
        rw [mul_one, inv_mul_cancel₀ (hcK_pos p).ne']
      · simp only [hpq, ↓reduceIte, mul_zero, Matrix.one_apply_ne (Ne.symm hpq)]
    let d₀ : K → ℝ := fun q ↦ (cK q)⁻¹ * bS.repr ⟨rankOneSymm tHat, htHat_outer_Ss⟩ q
    let γ : ℝ := ((upperPairs (J_part s)).card + m : ℕ)
    have hdet0 : (Tθ 0).det = 1 := by rw [hT0, Matrix.det_one]
    let βθ : ℝ → K → ℝ := fun θ ↦ (Tθ θ)⁻¹ *ᵥ d₀
    have hev_pos_det : ∀ᶠ θ in 𝓝 (0 : ℝ),
        (Tθ θ).det ≠ 0 ∧ ∀ q : K, (2 * θ + θ ^ 2 * γ) * |βθ θ q| < 1 := by
      have hcont_det : Continuous (fun θ : ℝ ↦ (Tθ θ).det) := by
        simp only [Matrix.det_apply]
        fun_prop
      have hev_det : ∀ᶠ θ in 𝓝 (0 : ℝ), (Tθ θ).det ≠ 0 :=
        hcont_det.continuousAt.eventually_ne (by rw [hdet0]; exact one_ne_zero)
      have hcont_inv_entry : ∀ q p : K, ContinuousAt (fun θ : ℝ ↦ (Tθ θ)⁻¹ q p) 0 := fun q p ↦ by
        have hinv_eq : (fun θ : ℝ ↦ (Tθ θ)⁻¹ q p) =
            fun θ : ℝ ↦ ((Tθ θ).det)⁻¹ * (Tθ θ).adjugate q p := by
          ext θ
          simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
        rw [hinv_eq]
        have hdet_inv : ContinuousAt (fun θ : ℝ ↦ ((Tθ θ).det)⁻¹) 0 :=
          hcont_det.continuousAt.inv₀ (by rw [hdet0]; exact one_ne_zero)
        have hadj : Continuous (fun θ : ℝ ↦ (Tθ θ).adjugate q p) := by
          simp only [Matrix.adjugate_apply, Matrix.det_apply]
          have hentry : ∀ r c : K,
              Continuous (fun θ : ℝ ↦ (Tθ θ).updateRow p (Pi.single q 1) r c) := fun r c ↦ by
            by_cases hrp : r = p
            · subst hrp
              simp only [Matrix.updateRow_self]
              exact continuous_const
            · simp only [Matrix.updateRow_apply, hrp, ↓reduceIte]
              exact ((continuous_apply c).comp (continuous_apply r)).comp hTθ_cont
          have hprod : ∀ σ : Equiv.Perm K,
              Continuous (fun θ : ℝ ↦ ∏ r : K, (Tθ θ).updateRow p (Pi.single q 1) (σ r) r) :=
            fun σ ↦ Finset.induction_on (Finset.univ : Finset K) continuous_const fun a s ha ih ↦ by
              simp only [Finset.prod_insert ha]
              exact (hentry (σ a) a).mul ih
          refine Finset.induction_on (Finset.univ : Finset (Equiv.Perm K)) continuous_const
            fun σ s hσ ih ↦ ?_
          simp only [Finset.sum_insert hσ]
          exact ((hprod σ).const_smul _).add ih
        exact hdet_inv.mul hadj.continuousAt
      have hcont_β : ContinuousAt βθ 0 := by
        rw [continuousAt_pi]
        intro q
        change ContinuousAt (fun θ : ℝ ↦ ∑ p : K, (Tθ θ)⁻¹ q p * d₀ p) 0
        refine Finset.induction_on (Finset.univ : Finset K) continuousAt_const fun a s ha ih ↦ ?_
        simp only [Finset.sum_insert ha]
        exact ((hcont_inv_entry q a).mul continuousAt_const).add ih
      have hall_q : ∀ q : K, ∀ᶠ θ in 𝓝 (0 : ℝ),
          (2 * θ + θ ^ 2 * γ) * |βθ θ q| < 1 := fun q ↦ by
        have hlim_q : Tendsto (fun θ : ℝ ↦ (2 * θ + θ ^ 2 * γ) * |βθ θ q|) (𝓝 0) (𝓝 0) := by
          have hc : Continuous (fun θ : ℝ ↦ 2 * θ + θ ^ 2 * γ) := by fun_prop
          have h1 : Tendsto (fun θ : ℝ ↦ 2 * θ + θ ^ 2 * γ) (𝓝 0) (𝓝 0) := by
            simpa using hc.tendsto 0
          have h2 : Tendsto (fun θ : ℝ ↦ |βθ θ q|) (𝓝 0) (𝓝 |βθ 0 q|) :=
            (((continuous_apply q).continuousAt).comp hcont_β).abs
          simpa using h1.mul h2
        exact hlim_q.eventually (Iio_mem_nhds zero_lt_one)
      exact hev_det.and (eventually_all.mpr hall_q)
    obtain ⟨θ, ⟨hθ_det, hθ_bd⟩, hθ_pos⟩ :=
      ((hev_pos_det.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace hθ_pos : 0 < θ := Set.mem_Ioi.mp hθ_pos
    have htHat_eq : rankOneSymm tHat = ∑ p : K, βθ θ p •
        rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat) := by
      have hmul_T : Tθ θ *ᵥ βθ θ = d₀ := by
        simp only [βθ, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hθ_det), Matrix.one_mulVec]
      have hS_eq : (⟨rankOneSymm tHat, htHat_outer_Ss⟩ : S_s) = ∑ p : K, βθ θ p •
          ⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat), hpert_Ss θ p⟩ := by
        apply bS.repr.injective
        ext q
        have hrow := congrFun hmul_T q
        simp only [Matrix.mulVec, dotProduct, Tθ, d₀] at hrow
        have hcK_ne : cK q ≠ 0 := (hcK_pos q).ne'
        have hscaled : ∑ p : K, βθ θ p *
            bS.repr ⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat),
              hpert_Ss θ p⟩ q = bS.repr ⟨rankOneSymm tHat, htHat_outer_Ss⟩ q := by
          have h1 : (cK q)⁻¹ * (∑ p : K, βθ θ p *
              bS.repr ⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat),
                hpert_Ss θ p⟩ q) = (cK q)⁻¹ * bS.repr ⟨rankOneSymm tHat, htHat_outer_Ss⟩ q := by
            rw [Finset.mul_sum, ← hrow]
            exact Finset.sum_congr rfl fun p _ ↦ by ring
          exact mul_left_cancel₀ (inv_ne_zero hcK_ne) h1
        have hrepr_rhs : (bS.repr (∑ p : K, βθ θ p •
            (⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat),
              hpert_Ss θ p⟩ : S_s))) q =
            ∑ p : K, βθ θ p *
              bS.repr ⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat),
                hpert_Ss θ p⟩ q := by
          change (bS.repr.toLinearMap (∑ p : K, βθ θ p •
            (⟨rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat),
              hpert_Ss θ p⟩ : S_s))) q = _
          simp only [map_sum, LinearMap.map_smul]
          simp
        exact hscaled.symm.trans hrepr_rhs.symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hS_eq
    have hpert_sum :
        (∑ p : ↥(upperPairs (J_part s)), rankOneSymm (b_s p + θ • tHat)) +
        ∑ i : Fin m, rankOneSymm (t_s i + θ • tHat) =
        Ws + (2 * θ + θ ^ 2 * γ) • rankOneSymm tHat := by
      ext r c
      have hterm : ∀ v : ↥P_s → ℝ,
          (rankOneSymm (v + θ • tHat)).toMatrix r c =
          (rankOneSymm v).toMatrix r c + θ * (v r * tHat c + tHat r * v c) +
            θ ^ 2 * (rankOneSymm tHat).toMatrix r c := fun v ↦ by
        simp only [toMatrix_rankOneSymm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, Matrix.sum_apply, hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_coe, Fintype.card_fin, hWs_eq]
      have hsum_tHat_r :
          (∑ p : ↥(upperPairs (J_part s)), b_s p r) + ∑ i : Fin m, t_s i r = tHat r := by
        simp only [tHat, Pi.add_apply, Finset.sum_apply]
      have hsum_tHat_c :
          (∑ p : ↥(upperPairs (J_part s)), b_s p c) + ∑ i : Fin m, t_s i c = tHat c := by
        simp only [tHat, Pi.add_apply, Finset.sum_apply]
      have hcross_eq :
          (∑ p : ↥(upperPairs (J_part s)), θ * (b_s p r * tHat c + tHat r * b_s p c)) +
          ∑ i : Fin m, θ * (t_s i r * tHat c + tHat r * t_s i c) =
          2 * θ * (tHat r * tHat c) := by
        simp_rw [← Finset.mul_sum, ← mul_add]
        have h1 : (∑ p : ↥(upperPairs (J_part s)), (b_s p r * tHat c + tHat r * b_s p c)) +
            ∑ i : Fin m, (t_s i r * tHat c + tHat r * t_s i c) =
            ((∑ p : ↥(upperPairs (J_part s)), b_s p r) + ∑ i : Fin m, t_s i r) * tHat c +
            tHat r * ((∑ p : ↥(upperPairs (J_part s)), b_s p c) + ∑ i : Fin m, t_s i c) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [h1, hsum_tHat_r, hsum_tHat_c]
        ring
      have hcard_eq : (↑(upperPairs (J_part s)).card : ℝ) * (θ ^ 2 * (tHat r * tHat c)) +
          (m : ℝ) * (θ ^ 2 * (tHat r * tHat c)) =
          θ ^ 2 * γ * (tHat r * tHat c) := by
        simp only [γ, Nat.cast_add]; ring
      calc (∑ p : ↥(upperPairs (J_part s)), (rankOneSymm (b_s p)).toMatrix r c +
              ∑ p : ↥(upperPairs (J_part s)), θ * (b_s p r * tHat c + tHat r * b_s p c) +
              (↑(upperPairs (J_part s)).card : ℝ) * (θ ^ 2 * (rankOneSymm tHat).toMatrix r c)) +
            (∑ i : Fin m, (rankOneSymm (t_s i)).toMatrix r c +
              ∑ i : Fin m, θ * (t_s i r * tHat c + tHat r * t_s i c) +
              (m : ℝ) * (θ ^ 2 * (rankOneSymm tHat).toMatrix r c))
        _ = (∑ p : ↥(upperPairs (J_part s)), (rankOneSymm (b_s p)).toMatrix r c +
              ∑ i : Fin m, (rankOneSymm (t_s i)).toMatrix r c) +
            ((∑ p : ↥(upperPairs (J_part s)), θ * (b_s p r * tHat c + tHat r * b_s p c)) +
              ∑ i : Fin m, θ * (t_s i r * tHat c + tHat r * t_s i c)) +
            ((↑(upperPairs (J_part s)).card : ℝ) * (θ ^ 2 * (tHat r * tHat c)) +
              (m : ℝ) * (θ ^ 2 * (tHat r * tHat c))) := by
              simp only [toMatrix_rankOneSymm_apply]; ring
        _ = (∑ p : ↥(upperPairs (J_part s)), (rankOneSymm (b_s p)).toMatrix r c +
              ∑ i : Fin m, (rankOneSymm (t_s i)).toMatrix r c) +
            (2 * θ + θ ^ 2 * γ) * (rankOneSymm tHat).toMatrix r c := by
            rw [hcross_eq, hcard_eq]
            simp only [toMatrix_rankOneSymm_apply]; ring
    let μ : ↥(upperPairs (J_part s)) → ℝ := fun p ↦
      if hp : p.1 ∈ upperPairs J_b then 1 - (2 * θ + θ ^ 2 * γ) * βθ θ ⟨p.1, hp⟩ else 1
    have hμ_pos : ∀ p, 0 < μ p := fun p ↦ by
      dsimp only [μ]; split_ifs with hp
      · have hle := le_abs_self (βθ θ ⟨p.1, hp⟩)
        have hpos_coef : 0 ≤ 2 * θ + θ ^ 2 * γ :=
          add_nonneg (mul_nonneg zero_le_two hθ_pos.le)
            (mul_nonneg (sq_nonneg θ) (Nat.cast_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hle hpos_coef
        linarith [hθ_bd ⟨p.1, hp⟩]
      · exact zero_lt_one
    have hWs_μ : Ws =
        (∑ p : ↥(upperPairs (J_part s)), rankOneSymm (√(μ p) • (b_s p + θ • tHat))) +
        ∑ i : Fin m, rankOneSymm (t_s i + θ • tHat) := by
      have hμ_sum : ∑ p : ↥(upperPairs (J_part s)), rankOneSymm (√(μ p) • (b_s p + θ • tHat)) =
          (∑ p : ↥(upperPairs (J_part s)), rankOneSymm (b_s p + θ • tHat)) -
          (2 * θ + θ ^ 2 * γ) • rankOneSymm tHat := by
        have hsplit_p : ∀ p : ↥(upperPairs (J_part s)),
            rankOneSymm (√(μ p) • (b_s p + θ • tHat)) =
            rankOneSymm (b_s p + θ • tHat) -
              (if hp : p.1 ∈ upperPairs J_b then (2 * θ + θ ^ 2 * γ) * βθ θ ⟨p.1, hp⟩ else 0) •
                rankOneSymm (b_s p + θ • tHat) := fun p ↦ by
          rw [rankOneSymm_smul, Real.sq_sqrt (hμ_pos p).le]
          dsimp only [μ]; split_ifs with hp
          · rw [sub_smul, one_smul]
          · rw [one_smul, zero_smul, sub_zero]
        simp_rw [hsplit_p, Finset.sum_sub_distrib]
        congr 1
        rw [htHat_eq, Finset.smul_sum]
        have hsub_K : ∑ p : ↥(upperPairs (J_part s)),
            (if hp : p.1 ∈ upperPairs J_b then (2 * θ + θ ^ 2 * γ) * βθ θ ⟨p.1, hp⟩ else 0) •
              rankOneSymm (b_s p + θ • tHat) =
            ∑ p : K, ((2 * θ + θ ^ 2 * γ) * βθ θ p) •
              rankOneSymm (b_s ⟨p.1, upperPairs_mono hJb_sub p.2⟩ + θ • tHat) := by
          refine Finset.sum_bij_ne_zero (fun p _ hp0 ↦ ⟨p.1, by
            by_contra hnot; simp [hnot] at hp0⟩) (fun _ _ _ ↦ Finset.mem_univ _)
            (fun p₁ _ _ p₂ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → ι × ι) h))
            (fun p _ hp0 ↦ ⟨⟨p.1, upperPairs_mono hJb_sub p.2⟩, Finset.mem_univ _,
              by simpa [p.2] using hp0, Subtype.ext rfl⟩)
            (fun p _ hp0 ↦ by
              have hp : p.1 ∈ upperPairs J_b := by by_contra hnot; simp [hnot] at hp0
              simp [hp])
        rw [hsub_K]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_smul]
      rw [hμ_sum, sub_add_eq_add_sub, hpert_sum, add_sub_cancel_right]
    let n := (upperPairs (J_part s)).card + m
    have hn_pos : 0 < n := by
      obtain ⟨j₀, hj₀⟩ := hpart_ne
      have hcard_pos : 0 < (upperPairs (J_part s)).card :=
        Finset.card_pos.mpr ⟨(j₀, j₀), mem_upperPairs_iff.mpr ⟨hj₀, hj₀, le_rfl⟩⟩
      exact Nat.add_pos_left hcard_pos m
    let e_up : ↥(upperPairs (J_part s)) ≃ Fin (upperPairs (J_part s)).card :=
      (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
    let cols : Fin n → ↥P_s → ℝ := Fin.addCases
      (fun i ↦ √(μ (e_up.symm i)) • (b_s (e_up.symm i) + θ • tHat))
      (fun i ↦ t_s i + θ • tHat)
    let M : Matrix ↥P_s (Fin n) ℝ := Matrix.of fun k j ↦ cols j k
    refine ⟨n, M, hn_pos, ?_, fun k j ↦ ?_⟩
    · ext r c
      have hMMT : (M * Mᵀ) r c = ∑ j : Fin n, cols j r * cols j c := by
        simp [M, Matrix.mul_apply]
      rw [hMMT, Fin.sum_univ_add]
      have h1 : ∑ i : Fin (upperPairs (J_part s)).card,
          cols (Fin.castAdd m i) r * cols (Fin.castAdd m i) c =
          (∑ p : ↥(upperPairs (J_part s)),
            rankOneSymm (√(μ p) • (b_s p + θ • tHat))).toMatrix r c := by
        simp only [cols, Fin.addCases_left, map_sum, Matrix.sum_apply, toMatrix_rankOneSymm_apply]
        exact Equiv.sum_comp e_up.symm (fun p : ↥(upperPairs (J_part s)) ↦
          (√(μ p) • (b_s p + θ • tHat)) r * (√(μ p) • (b_s p + θ • tHat)) c)
      have h2 : ∑ i : Fin m, cols (Fin.natAdd _ i) r * cols (Fin.natAdd _ i) c =
          (∑ i : Fin m, rankOneSymm (t_s i + θ • tHat)).toMatrix r c := by
        simp only [cols, Fin.addCases_right, map_sum, Matrix.sum_apply, toMatrix_rankOneSymm_apply]
      rw [h1, h2]
      have hWs_entry := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hWs_μ) r) c
      simpa only [map_add, Matrix.add_apply] using hWs_entry
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simp only [M, Matrix.of_apply, cols, Fin.addCases_left, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]
        have hb_nn : 0 ≤ b_s (e_up.symm i) k := by
          obtain ⟨hp1, hp2, -⟩ := mem_upperPairs_iff.mp (e_up.symm i).2
          exact mul_nonneg (Real.sqrt_nonneg _)
            (add_nonneg ((hτ _ (hmax.1.part_subset hs hp1)).1.1 k.1)
              ((hτ _ (hmax.1.part_subset hs hp2)).1.1 k.1))
        have hθt : 0 < θ * tHat k := mul_pos hθ_pos (htHat_pos k)
        exact mul_pos (Real.sqrt_pos.mpr (hμ_pos _)) (by linarith)
      · simp only [M, Matrix.of_apply, cols, Fin.addCases_right, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        have ht_nn : 0 ≤ t_s i k := by
          rcases (mem_hull_of_convex_iff (convex_normZeroFace τ J_part s)).mp (ht_hull i) with
            hi0 | ⟨c, hc, u, hu, hti⟩
          · simp [t_s, hi0]
          · rw [show t_s i k = c * u k.1 by simp [t_s, hti]]
            exact mul_nonneg hc.le ((normZeroFace_subset_normZeroSet hX₀ hτ hmax.1 hs hu).1.1 k.1)
        have hθt : 0 < θ * tHat k := mul_pos hθ_pos (htHat_pos k)
        linarith
  -- Part iii): `Xs + Ws ∈ interior (psdCone ↥P_s)`
  have hXs_Ws_int : Xs + Ws ∈
      interior (ProperCone.psdCone ↥P_s : Set (Matrix.SymmFrobenius ↥P_s)) := by
    rw [ProperCone.mem_interior_psdCone_iff]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Xs + Ws).isHermitian_toMatrix fun v hv0 ↦ ?_
    have hXs_nn : 0 ≤ v ⬝ᵥ (Xs.toMatrix *ᵥ v) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (ProperCone.mem_psdCone_iff.mp hXs_psd)).2 v
    have hWs_nn : 0 ≤ v ⬝ᵥ (Ws.toMatrix *ᵥ v) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (ProperCone.mem_psdCone_iff.mp hWs_psd)).2 v
    rw [map_add, Matrix.add_mulVec, dotProduct_add, star_trivial]
    refine lt_of_le_of_ne (add_nonneg hXs_nn hWs_nn) fun hsum0 ↦ hv0 ?_
    have hX0 : v ⬝ᵥ (Xs.toMatrix *ᵥ v) = 0 := by linarith
    have hW0 : v ⬝ᵥ (Ws.toMatrix *ᵥ v) = 0 := by linarith
    have hv_ker : v ∈ kerSubspace Xs.toMatrix :=
      (mem_kerSubspace_iff_dotProduct_eq_zero (ProperCone.mem_psdCone_iff.mp hXs_psd)).mpr hX0
    rw [kerSubspace_principalSubmatrix_activeSupport hX₀ hne hJ hmax hs,
      Submodule.mem_span_range_iff_exists_fun] at hv_ker
    obtain ⟨β, hβ⟩ := hv_ker
    have hquad_rankOne : ∀ u : ↥P_s → ℝ,
        v ⬝ᵥ ((rankOneSymm u).toMatrix *ᵥ v) = (v ⬝ᵥ u) ^ 2 := fun u ↦ by
      simp only [toMatrix_rankOneSymm, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hWs_eq_quad : v ⬝ᵥ (Ws.toMatrix *ᵥ v) =
        (∑ p ∈ upperPairs (J_part s),
          α p * (v ⬝ᵥ (fun k : ↥P_s ↦ τ p.1 k.1 + τ p.2 k.1)) ^ 2) +
        ∑ i : Fin m, (v ⬝ᵥ (fun k : ↥P_s ↦ t i k.1)) ^ 2 := by
      have hUp' : Ws = (∑ p ∈ upperPairs (J_part s),
          α p • rankOneSymm (fun k : ↥P_s ↦ τ p.1 k.1 + τ p.2 k.1)) +
          ∑ i : Fin m, rankOneSymm (fun k : ↥P_s ↦ t i k.1) := by
        rw [show Ws = principalSubmatrix P_s (U_part s) from rfl, hUp_eq, map_add, map_sum,
          map_sum]
        congr 1
      rw [hUp', map_add, Matrix.add_mulVec, dotProduct_add]
      congr 1
      · rw [map_sum, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_rankOne]
      · rw [map_sum, Matrix.sum_mulVec, dotProduct_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hquad_rankOne _
    have hnn_up : ∀ p ∈ upperPairs (J_part s),
        0 ≤ α p * (v ⬝ᵥ (fun k : ↥P_s ↦ τ p.1 k.1 + τ p.2 k.1)) ^ 2 := fun p hp ↦
      mul_nonneg (hα_pos p hp).le (sq_nonneg _)
    have hsum_up0 : ∑ p ∈ upperPairs (J_part s),
        α p * (v ⬝ᵥ (fun k : ↥P_s ↦ τ p.1 k.1 + τ p.2 k.1)) ^ 2 = 0 := by
      have h1 := Finset.sum_nonneg hnn_up
      have h2 : 0 ≤ ∑ i : Fin m, (v ⬝ᵥ (fun k : ↥P_s ↦ t i k.1)) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith [hWs_eq_quad, hW0]
    have hv_dot0 : ∀ j ∈ J_part s, v ⬝ᵥ (fun k : ↥P_s ↦ τ j k.1) = 0 := fun j hj ↦ by
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_up).mp hsum_up0 (j, j)
        (mem_upperPairs_iff.mpr ⟨hj, hj, le_rfl⟩)
      have hsq0 := (mul_eq_zero.mp hp0).resolve_left
        (hα_pos (j, j) (mem_upperPairs_iff.mpr ⟨hj, hj, le_rfl⟩)).ne'
      have h20 : v ⬝ᵥ (fun k : ↥P_s ↦ τ j k.1 + τ j k.1) = 0 := sq_eq_zero_iff.mp hsq0
      have h2eq : v ⬝ᵥ (fun k : ↥P_s ↦ τ j k.1 + τ j k.1) =
          2 * (v ⬝ᵥ (fun k : ↥P_s ↦ τ j k.1)) := by
        simp only [dotProduct, mul_add, Finset.sum_add_distrib]; ring
      linarith
    have hvv : v ⬝ᵥ v = 0 := by
      calc v ⬝ᵥ v = v ⬝ᵥ (∑ j : ↥(J_part s), β j • fun k : ↥P_s ↦ τ j.1 k.1) := by rw [← hβ]
        _ = ∑ j : ↥(J_part s), β j * (v ⬝ᵥ fun k : ↥P_s ↦ τ j.1 k.1) := by
            simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hv_dot0 j.1 j.2, mul_zero]
    ext k
    exact dotProduct_self_eq_zero.mp hvv |> fun h ↦ congrFun h k
  exact ⟨hWs_pos_fact, hXs_psd, hWs_psd, hXs_Ws_int⟩

/-- **Proposition 3.3**: under Assumptions j) (`IsDualStrictlyComplementary X₀ U₀`) and jj)
(`IsFaceSpanIndependent τ S J_part`):
i) there exists a unique family `U_part : σ → Matrix.SymmFrobenius P` on `S` with
`U_part s ∈ faceCpCone τ J_part s` and `∑ s ∈ S, U_part s = U₀`;
ii) for every `s ∈ S`, `W₀ s := principalSubmatrix (activeSupport τ J_part s) (U_part s)`
admits a strictly positive CP factorization `W₀ s = M * Mᵀ` (`M > 0`);
iii) for every `s ∈ S`, `principalSubmatrix (activeSupport τ J_part s) X₀ ∈ ProperCone.psdCone`,
`W₀ s ∈ ProperCone.psdCone`, and their sum lies in `interior (ProperCone.psdCone)`. -/
theorem proposition_P_A {P ι σ : Type*} [Fintype P] [LinearOrder ι]
    {X₀ U₀ : Matrix.SymmFrobenius P} (hX₀ : X₀ ∈ copositiveCone P)
    (hne : (normZeroSet X₀).Nonempty) {J : Finset ι} {τ : ι → P → ℝ}
    (hJ : IsZeroVertexIndexing X₀ J τ) {S : Finset σ} {J_part : σ → Finset ι}
    (hmax : IsMaximalZeroCover X₀ J τ S J_part) (hdual : IsDualStrictlyComplementary X₀ U₀)
    (hind : IsFaceSpanIndependent τ S J_part) :
    ∃ U_part : σ → Matrix.SymmFrobenius P,
      (∀ s ∈ S, U_part s ∈ faceCpCone τ J_part s) ∧
      U₀ = ∑ s ∈ S, U_part s ∧
      (∀ U_part' : σ → Matrix.SymmFrobenius P,
        (∀ s ∈ S, U_part' s ∈ faceCpCone τ J_part s) →
        U₀ = ∑ s ∈ S, U_part' s → ∀ s ∈ S, U_part' s = U_part s) ∧
      ∀ s ∈ S,
        let P_s := activeSupport τ J_part s
        let Xs := principalSubmatrix P_s X₀
        let Ws := principalSubmatrix P_s (U_part s)
        (∃ (n : ℕ) (M : Matrix ↥P_s (Fin n) ℝ),
          0 < n ∧ Ws.toMatrix = M * Mᵀ ∧ ∀ k j, 0 < M k j) ∧
        Xs ∈ ProperCone.psdCone ↥P_s ∧
        Ws ∈ ProperCone.psdCone ↥P_s ∧
        Xs + Ws ∈ interior (ProperCone.psdCone ↥P_s : Set (Matrix.SymmFrobenius ↥P_s)) := by
  obtain ⟨U_part, hUp_face, hU₀_eq, hrest⟩ :=
    proposition_P_A_ii_iii hX₀ hne hJ hmax hdual
  refine ⟨U_part, hUp_face, hU₀_eq, ?_, hrest⟩
  intro U_part' hUp' hU₀'
  exact hind.unique_sum_mem_faceCpCone hUp' hUp_face (hU₀'.symm.trans hU₀_eq)

end StrictComplementarityAndPropositionPA

/-! ### 2. Lemma 3.4 and Proposition 3.5: Orthogonal equivalence and positive Gram persistence -/

section OrthogonalAndPositiveFactorization

/-- **Lemma 3.4**: for real matrices `M, L : Matrix Q (Fin m) ℝ`, `L * Lᵀ = M * Mᵀ` holds iff
there exists an orthogonal matrix `Ω : Matrix (Fin m) (Fin m) ℝ` (`Ω ∈ Matrix.orthogonalGroup`)
such that `L * Ω = M` (and `L = M * Ωᵀ`). -/
theorem matrix_mul_transpose_eq_iff_exists_orthogonal {Q : Type*} {m : ℕ}
    (M L : Matrix Q (Fin m) ℝ) :
    L * Lᵀ = M * Mᵀ ↔
      ∃ Ω ∈ Matrix.orthogonalGroup (Fin m) ℝ, L * Ω = M ∧ L = M * Ωᵀ :=
  mul_transpose_self_eq_iff_exists_orthogonal (P := Q) (Q := Fin m) (L := L) (M := M)

/-- **Proposition 3.5**: suppose `W₀ : Matrix.SymmFrobenius Q` admits a strictly positive CP
factorization `W₀.toMatrix = M₀ * M₀ᵀ` (`M₀ : Matrix Q (Fin n₀) ℝ`, `0 < n₀`, `M₀ > 0`), and
`W : ℝ → Matrix.SymmFrobenius Q` satisfies `W ε ∈ ProperCone.psdCone Q` on `[0, ε₁]` (`0 < ε₁`)
with `W ε → W₀` as `ε → 0⁺`. Then there exist `ε₀ ∈ (0, ε₁]` and a right-continuous family
`M : ℝ → Matrix Q (Fin (max n₀ (Fintype.card Q))) ℝ` such that `W ε = M ε * (M ε)ᵀ` and `M ε > 0`
for all `ε ∈ [0, ε₀]`. -/
theorem proposition_P_F {Q : Type*} [Fintype Q] {n₀ : ℕ} (hn₀ : 0 < n₀)
    {W₀ : Matrix.SymmFrobenius Q} {M₀ : Matrix Q (Fin n₀) ℝ}
    (hW₀ : W₀.toMatrix = M₀ * M₀ᵀ) (hM₀ : ∀ k j, 0 < M₀ k j)
    {W : ℝ → Matrix.SymmFrobenius Q} (hW : Tendsto W (𝓝[≥] (0 : ℝ)) (𝓝 W₀))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hpsd : ∀ ε ∈ Set.Icc 0 ε₁, W ε ∈ ProperCone.psdCone Q) :
    ∃ ε₀ > 0, ε₀ ≤ ε₁ ∧ ∃ M : ℝ → Matrix Q (Fin (max n₀ (Fintype.card Q))) ℝ,
      Tendsto M (𝓝[≥] (0 : ℝ)) (𝓝 (M 0)) ∧
      ∀ ε ∈ Set.Icc 0 ε₀, (W ε).toMatrix = M ε * (M ε)ᵀ ∧ ∀ k j, 0 < M ε k j := by
  have hW_mat : Tendsto (fun ε ↦ (W ε).toMatrix) (𝓝[≥] (0 : ℝ)) (𝓝 W₀.toMatrix) :=
    (Matrix.SymmFrobenius.continuous_toMatrix.tendsto W₀).comp hW
  exact exists_pos_gram_perturbation hn₀ hW₀ hM₀ hW_mat hε₁ fun ε hε ↦
    ProperCone.mem_psdCone_iff.mp (hpsd ε hε)

end OrthogonalAndPositiveFactorization

end Papers.arxiv_2404_17375
