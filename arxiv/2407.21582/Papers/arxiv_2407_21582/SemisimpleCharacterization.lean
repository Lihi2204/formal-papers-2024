module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21582.BlockDiagonalEmbedding
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Graphological Characterization of Simple Finite-Dimensional Complex $C^*$-Algebras (Remark 4(C))

This module completes **Concluding Remark 4(C)** (`\label{remark:simple}`, `main.tex:458-460`) of
Bojan Kuzma and Sushil Singla, *Non-linear classification of finite-dimensional simple
$C^*$-algebras* (`arXiv:2407.21582`), proved under standard Lean axioms:

- `maximalOrthoChain_length_pi_matrix_complex`, `explicitBlockProjChain_isMaximalOrthoChain`:
  every ortho-chain in `Γ₀`, `Γ`, or `Γ̂₀` of `⊕_{j=1}^ℓ M_{n_j}(ℂ)` extends to a maximal
  ortho-chain, every maximal ortho-chain has cardinality `N = ∑ j, n j`, and the explicit rank-`k`
  projections `P_1, …, P_N` from `main.tex:460` form a maximal ortho-chain of length `N`.
- `remark_4C_simple_tfae`, `remark_4C_nonsimple_witness`: a nontrivial finite-dimensional complex
  $C^*$-algebra `A` is simple if and only if the orthogonality dimension of `Γ₀(A)`, `Γ(A)`, or
  `Γ̂₀(A)` equals the square of the length of every (equivalently, some) maximal ortho-chain, with
  `ℂ × ℂ` (`dim = 2 ≠ 2²`) as an explicit non-simple witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

section BlockDiagChains

open scoped Matrix.Norms.L2Operator

private theorem exists_gap_nat {m n : ℕ} (hm_pos : 0 < m) (hmn : m < n)
    {d : Fin m → ℕ} (hd0 : d ⟨0, hm_pos⟩ = 1)
    (hdlast : d ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ = n) :
    ∃ (k : ℕ) (hk : k + 1 < m),
      d ⟨k, Nat.lt_of_succ_lt hk⟩ + 1 < d ⟨k + 1, hk⟩ := by
  by_contra hnogap
  push Not at hnogap
  have hle : ∀ (k : ℕ) (hk : k < m), d ⟨k, hk⟩ ≤ k + 1 := by
    intro k
    induction k with
    | zero => intro hk; simp [hd0]
    | succ k ih =>
      intro hk
      have h1 := hnogap k hk
      have h2 := ih (Nat.lt_of_succ_lt hk)
      omega
  have hlast := hle (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
  rw [hdlast] at hlast
  omega

private theorem exists_strict_enlarger_pi_matrix {ℓ : ℕ} {n : Fin ℓ → ℕ}
    [∀ j, NeZero (n j)] (hℓ : 0 < ℓ) {m : ℕ} (hmn : m < ∑ j : Fin ℓ, n j)
    (g : Fin m → ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (hg : ∀ i, g i ≠ 0)
    (hmono : ∀ i₁ i₂ : Fin m, i₁ < i₂ →
      (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (g i₁) ⊂
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (g i₂)) :
    ∃ Z : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ, Z ≠ 0 ∧ ∀ i : Fin m,
      (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (g i) ⊂
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Z ∨
      (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Z ⊂
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (g i) := by
  let N : ℕ := ∑ j : Fin ℓ, n j
  have hN_pos : 0 < N :=
    Finset.sum_pos (fun j _ ↦ NeZero.pos (n j)) ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h1_ne : (1 : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) ≠ 0 := fun h0 ↦
      one_ne_zero (congrFun h0 ⟨0, hℓ⟩)
    exact ⟨1, h1_ne, fun i ↦ Fin.elim0 i⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let A : Fin m → ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ :=
      fun i ↦ (‖g i‖⁻¹ : ℂ) • g i
    have hA_norm : ∀ i, ‖A i‖ = 1 := fun i ↦ by
      have hp : 0 < ‖g i‖ := norm_pos_iff.mpr (hg i)
      simp [A, norm_smul, inv_mul_cancel₀ hp.ne']
    have hA_ne : ∀ i, A i ≠ 0 := fun i h0 ↦ by
      have := hA_norm i; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hA_out : ∀ i, (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A i) =
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (g i) := fun i ↦ by
      have hc : (‖g i‖⁻¹ : ℂ) ≠ 0 := by simp [(norm_pos_iff.mpr (hg i)).ne']
      exact spatialOrthoDigraph_outNeighborSet_smul hc (g i)
    have hA_bd_ne : ∀ i, blockDiagMatrix (A i) ≠ 0 := fun i h0 ↦ by
      have := congrArg norm h0; rw [norm_blockDiagMatrix, hA_norm i, norm_zero] at this
      exact one_ne_zero this
    have hss_bd_iff : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ}, X ≠ 0 → Y ≠ 0 →
        ((NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet X ⊂
            (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Y ↔
          normAttainingSubmodule X < normAttainingSubmodule Y ∧
            ∃ α : ℂ, α ≠ 0 ∧ ∀ u ∈ normAttainingSet X,
              Matrix.toEuclideanLin X u = α • Matrix.toEuclideanLin Y u) := by
      intro X Y hX hY
      rw [Set.ssubset_def, lemma_3_3_rclike_spatial hX hY,
        lemma_3_3_rclike_spatial hY hX]
      constructor
      · rintro ⟨⟨hsub, α, hα, hprop⟩, hnot⟩
        have hle : normAttainingSubmodule X ≤ normAttainingSubmodule Y := by
          rw [← SetLike.coe_subset_coe, coe_normAttainingSubmodule, coe_normAttainingSubmodule]
          exact hsub
        refine ⟨lt_of_le_of_ne hle fun hEq ↦ hnot ⟨?_, α⁻¹, inv_ne_zero hα, fun u hu ↦ ?_⟩,
          α, hα, hprop⟩
        · rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule, hEq]
        · have huX : u ∈ normAttainingSet X := by
            rwa [← coe_normAttainingSubmodule, hEq, coe_normAttainingSubmodule]
          rw [hprop u huX, inv_smul_smul₀ hα]
      · rintro ⟨hlt, α, hα, hprop⟩
        refine ⟨⟨?_, α, hα, hprop⟩, fun ⟨hsup, _⟩ ↦ hlt.not_ge ?_⟩
        · rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule]; exact hlt.le
        · rw [← SetLike.coe_subset_coe, coe_normAttainingSubmodule, coe_normAttainingSubmodule]
          exact hsup
    let d : Fin m → ℕ :=
      fun i ↦ Module.finrank ℂ ↥(normAttainingSubmodule (blockDiagMatrix (A i)))
    have hd_mono : StrictMono d := fun i₁ i₂ hlt ↦ by
      have hss : (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A i₁) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A i₂) := by
        rw [hA_out i₁, hA_out i₂]; exact hmono i₁ i₂ hlt
      have hss_bd := (outNeighborSet_blockDiag_ssubset_iff hℓ (hA_ne i₁) (hA_ne i₂)).mp hss
      exact Submodule.finrank_lt_finrank_of_lt
        ((hss_bd_iff (hA_bd_ne i₁) (hA_bd_ne i₂)).mp hss_bd).1
    have hd_pos : ∀ i, 1 ≤ d i := fun i ↦ by
      have hbd_norm : ‖blockDiagMatrix (A i)‖ = 1 := by
        rw [norm_blockDiagMatrix, hA_norm i]
      obtain ⟨v, hv_norm, hv_att⟩ := exists_unit_normAttaining_vec hbd_norm
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
      have hv_mem : v ∈ normAttainingSubmodule (blockDiagMatrix (A i)) := by
        rwa [← SetLike.mem_coe, coe_normAttainingSubmodule]
      have hsp := Submodule.finrank_mono
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      rwa [finrank_span_singleton hv_ne] at hsp
    have hd_le : ∀ i, d i ≤ N := fun i ↦ by
      have := Submodule.finrank_le (normAttainingSubmodule (blockDiagMatrix (A i)))
      rwa [finrank_euclideanSpace_fin] at this
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    -- Helper: projection-compressed block matrix `M_j * P_{W_j}` with `W_j ≤ unitIsoSubmodule M_j`
    have hproj_block : ∀ (M : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ),
        ‖M‖ = 1 →
        ∀ (W : ∀ j : Fin ℓ, Submodule ℂ (EuclideanSpace ℂ (Fin (n j)))),
        (∀ j, W j ≤ unitIsoSubmodule (M j)) →
        (∃ j₀ : Fin ℓ, ∃ v₀ ∈ W j₀, ‖v₀‖ = 1) →
        ∃ Z : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ,
          ‖Z‖ = 1 ∧ Z ≠ 0 ∧
          (∀ u : EuclideanSpace ℂ (Fin N),
            u ∈ normAttainingSubmodule (blockDiagMatrix Z) ↔
              ∀ j : Fin ℓ, blockSlice j u ∈ W j) ∧
          (∀ u : EuclideanSpace ℂ (Fin N),
            (∀ j : Fin ℓ, blockSlice j u ∈ W j) →
              Matrix.toEuclideanLin (blockDiagMatrix Z) u =
                Matrix.toEuclideanLin (blockDiagMatrix M) u) := by
      intro M hM W hW_le ⟨j₀, v₀, hv₀W, hv₀_norm⟩
      let Z : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ := fun j ↦
        M j * (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n j))).symm (W j).starProjection
      have hZ_act_j : ∀ (j : Fin ℓ) (v : EuclideanSpace ℂ (Fin (n j))),
          Matrix.toEuclideanLin (Z j) v =
            Matrix.toEuclideanLin (M j) ((W j).starProjection v) := fun j v ↦ by
        let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n j))
        change T (Z j) v = T (M j) ((W j).starProjection v)
        dsimp [Z]; rw [map_mul]; simp [T]
      have hZ_norm_j : ∀ (j : Fin ℓ) (v : EuclideanSpace ℂ (Fin (n j))),
          ‖Matrix.toEuclideanLin (Z j) v‖ = ‖(W j).starProjection v‖ := fun j v ↦ by
        rw [hZ_act_j]
        exact (mem_unitIsoSubmodule_iff (hM ▸ norm_le_pi_norm M j)).mp
          (hW_le j (Submodule.starProjection_apply_mem (W j) v))
      have hproj_le : ∀ (j : Fin ℓ) (v : EuclideanSpace ℂ (Fin (n j))),
          ‖(W j).starProjection v‖ ^ 2 + ‖v - (W j).starProjection v‖ ^ 2 = ‖v‖ ^ 2 :=
        fun j v ↦ by
          have horth : ⟪(W j).starProjection v, v - (W j).starProjection v⟫_ℂ = 0 :=
            Submodule.inner_right_of_mem_orthogonal
              (Submodule.starProjection_apply_mem (W j) v)
              (Submodule.sub_starProjection_mem_orthogonal v)
          symm
          conv_lhs => rw [show v = (W j).starProjection v + (v - (W j).starProjection v) by abel]
          rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
      have hZ_norm : ‖Z‖ = 1 := by
        refine le_antisymm ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro j
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
          change ‖Matrix.toEuclideanLin (Z j) v‖ ≤ 1 * ‖v‖
          rw [one_mul, hZ_norm_j]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
            (by linarith [hproj_le j v, sq_nonneg ‖v - (W j).starProjection v‖])
        · have h1 : ‖Matrix.toEuclideanLin (Z j₀) v₀‖ = 1 := by
            rw [hZ_norm_j, Submodule.starProjection_eq_self_iff.mpr hv₀W, hv₀_norm]
          have h2 : ‖Matrix.toEuclideanLin (Z j₀) v₀‖ ≤ ‖Z j₀‖ * ‖v₀‖ := by
            simpa [Matrix.l2_opNorm_def] using
              (Matrix.toEuclideanLin (Z j₀)).toContinuousLinearMap.le_opNorm v₀
          rw [h1, hv₀_norm, mul_one] at h2
          exact h2.trans (norm_le_pi_norm Z j₀)
      have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
      refine ⟨Z, hZ_norm, hZ_ne, fun u ↦ ?_, fun u hu ↦ ?_⟩
      · rw [mem_normAttainingSubmodule_blockDiag_iff hZ_norm]
        refine forall_congr' fun j ↦ ?_
        rw [mem_unitIsoSubmodule_iff (hZ_norm ▸ norm_le_pi_norm Z j), hZ_norm_j]
        constructor
        · intro hEq
          have hpy := hproj_le j (blockSlice j u)
          rw [hEq] at hpy
          have hsub0 : blockSlice j u - (W j).starProjection (blockSlice j u) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
          rw [sub_eq_zero.mp hsub0]
          exact Submodule.starProjection_apply_mem (W j) _
        · intro hm
          rw [Submodule.starProjection_eq_self_iff.mpr hm]
      · rw [eq_sum_blockEmbed_blockSlice (Matrix.toEuclideanLin (blockDiagMatrix Z) u),
          eq_sum_blockEmbed_blockSlice (Matrix.toEuclideanLin (blockDiagMatrix M) u)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockSlice_blockDiagMatrix, blockSlice_blockDiagMatrix, hZ_act_j,
          Submodule.starProjection_eq_self_iff.mpr (hu j)]
    -- Case 1: Top gap `d last < N`
    by_cases htop : d last < N
    · have hunit_block : ∀ j : Fin ℓ,
          ∃ Zj : Matrix (Fin (n j)) (Fin (n j)) ℂ,
            Zj ∈ unitary (Matrix (Fin (n j)) (Fin (n j)) ℂ) ∧
            ∀ v ∈ unitIsoSubmodule (A last j),
              Matrix.toEuclideanLin Zj v = Matrix.toEuclideanLin (A last j) v := by
        intro j
        by_cases hj : ‖A last j‖ = 1
        · obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (A last j)
          let Zj : Matrix (Fin (n j)) (Fin (n j)) ℂ := U.1 * V.1
          have hZj_unit : Zj ∈ unitary (Matrix (Fin (n j)) (Fin (n j)) ℂ) :=
            Submonoid.mul_mem _ U.2 V.2
          refine ⟨Zj, hZj_unit, fun v hv ↦ ?_⟩
          have hv_att : v ∈ normAttainingSet (A last j) := by
            rw [← coe_normAttainingSubmodule, SetLike.mem_coe,
              ← unitIsoSubmodule_eq_of_norm_eq_one hj]
            exact hv
          let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n j))
          have hT_unit : ∀ (Q : unitary (Matrix (Fin (n j)) (Fin (n j)) ℂ))
              (x : EuclideanSpace ℂ (Fin (n j))), ‖T Q.1 x‖ = ‖x‖ := fun Q x ↦ by
            have hQQ : Q.1ᴴ * Q.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact Q.2.1
            have hcomp : T Q.1ᴴ (T Q.1 x) = x := by
              ext r; change (Q.1ᴴ *ᵥ (Q.1 *ᵥ x.ofLp)) r = x.ofLp r
              rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
            have h1 : ⟪T Q.1 x, T Q.1 x⟫_ℂ = ⟪x, x⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right,
                ← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
                hcomp]
            have hre := congrArg RCLike.re h1
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
              ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at hre
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hre
          let s : Fin (n j) → ℝ :=
            fun r ↦ (Matrix.toEuclideanLin (A last j)).singularValues r
          have hs_nn : ∀ r, 0 ≤ s r :=
            fun r ↦ LinearMap.singularValues_nonneg (Matrix.toEuclideanLin (A last j)) r
          have hs_le : ∀ r : Fin (n j), s r ≤ 1 := fun r ↦ by
            let er : EuclideanSpace ℂ (Fin (n j)) :=
              T (star V).1 (EuclideanSpace.single r 1)
            have her_norm : ‖er‖ = 1 := by rw [hT_unit (star V)]; simp
            have hVer : T V.1 er = EuclideanSpace.single r 1 := by
              have hVV : V.1 * (star V).1 = 1 := V.2.2
              ext c; change (V.1 *ᵥ ((star V).1 *ᵥ (EuclideanSpace.single r 1).ofLp)) c = _
              rw [Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
            have hbd : ‖Matrix.toEuclideanLin (A last j) er‖ ≤ 1 := by
              have hle : ‖Matrix.toEuclideanLin (A last j) er‖ ≤ ‖A last j‖ * ‖er‖ := by
                simpa [Matrix.l2_opNorm_def] using
                  (Matrix.toEuclideanLin (A last j)).toContinuousLinearMap.le_opNorm er
              rwa [hj, her_norm, mul_one] at hle
            have hfac : T (A last j) er =
                T U.1 (T (Matrix.diagonal fun c ↦ (s c : ℂ)) (T V.1 er)) := by
              conv_lhs => rw [hUV]
              rw [map_mul, map_mul]; rfl
            have hdiag : T (Matrix.diagonal fun c ↦ (s c : ℂ)) (EuclideanSpace.single r 1) =
                (s r : ℂ) • EuclideanSpace.single r (1 : ℂ) := by
              ext c
              change (Matrix.diagonal (fun c ↦ (s c : ℂ)) *ᵥ
                  (EuclideanSpace.single r 1).ofLp) c =
                (s r : ℂ) * (EuclideanSpace.single r (1 : ℂ)).ofLp c
              rcases eq_or_ne c r with rfl | hcr
              · simp [Matrix.mulVec_diagonal]
              · simp [Matrix.mulVec_diagonal, hcr]
            have hval : ‖T (A last j) er‖ = s r := by
              rw [hfac, hVer, hT_unit U, hdiag, norm_smul, Complex.norm_real,
                Real.norm_of_nonneg (hs_nn r)]
              simp
            exact hval ▸ hbd
          let w := T V.1 v
          have hw_norm : ‖w‖ = ‖v‖ := hT_unit V v
          have hAv : T (A last j) v = T U.1 (T (Matrix.diagonal fun c ↦ (s c : ℂ)) w) := by
            conv_lhs => rw [hUV]
            rw [map_mul, map_mul]; rfl
          have hnorm_w : ‖T (Matrix.diagonal fun c ↦ (s c : ℂ)) w‖ = ‖w‖ := by
            have h1 := mem_normAttainingSet_iff.mp hv_att
            rw [hj, one_mul] at h1
            change ‖T (A last j) v‖ = ‖v‖ at h1
            rw [hAv, hT_unit U] at h1
            exact h1.trans hw_norm.symm
          have hdiag_w : T (Matrix.diagonal fun c ↦ (s c : ℂ)) w = w := by
            have hdiff : ∑ c : Fin (n j), (1 - s c ^ 2) * ‖w c‖ ^ 2 = 0 := by
              have hsq := congrArg (· ^ 2) hnorm_w
              rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
              have hcoord : ∀ c : Fin (n j),
                  ‖(T (Matrix.diagonal fun r ↦ (s r : ℂ)) w) c‖ ^ 2 = s c ^ 2 * ‖w c‖ ^ 2 := by
                intro c
                change ‖(Matrix.diagonal (fun r ↦ (s r : ℂ)) *ᵥ w.ofLp) c‖ ^ 2 = _
                rw [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hs_nn c), mul_pow]
              simp_rw [hcoord] at hsq
              have hsub : ∑ c : Fin (n j), (‖w.ofLp c‖ ^ 2 - s c ^ 2 * ‖w.ofLp c‖ ^ 2) = 0 := by
                rw [Finset.sum_sub_distrib]; linarith [hsq]
              simpa [sub_mul, one_mul] using hsub
            have hnn : ∀ c ∈ (Finset.univ : Finset (Fin (n j))),
                0 ≤ (1 - s c ^ 2) * ‖w c‖ ^ 2 :=
              fun c _ ↦ mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hs_nn c) (hs_le c)))
                (sq_nonneg _)
            ext c
            change (Matrix.diagonal (fun r ↦ (s r : ℂ)) *ᵥ w.ofLp) c = w.ofLp c
            rw [Matrix.mulVec_diagonal]
            by_cases hsc : s c = 1
            · simp [hsc]
            · have hpos : 0 < 1 - s c ^ 2 := by
                have : s c ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [hs_nn c])
                  (lt_of_le_of_ne (hs_le c) hsc)
                linarith
              have hc0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff c (Finset.mem_univ c)
              have hw0 : w.ofLp c = 0 :=
                norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hc0).resolve_left hpos.ne'))
              simp [hw0]
          change T Zj v = T (A last j) v
          rw [hAv, hdiag_w]; dsimp [Zj, w]; rw [map_mul]; rfl
        · refine ⟨1, Submonoid.one_mem _, fun v hv ↦ ?_⟩
          rw [unitIsoSubmodule_eq_bot_of_norm_ne_one hj, Submodule.mem_bot] at hv
          simp [hv]
      choose Z hZ_unit hZ_agree using hunit_block
      have hZ_vec_norm : ∀ (j : Fin ℓ) (v : EuclideanSpace ℂ (Fin (n j))),
          ‖Matrix.toEuclideanLin (Z j) v‖ = ‖v‖ := fun j v ↦ by
        let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (n j))
        change ‖T (Z j) v‖ = ‖v‖
        have hZZ : (Z j)ᴴ * Z j = 1 := by
          rw [← Matrix.star_eq_conjTranspose]; exact (hZ_unit j).1
        have hcomp : T (Z j)ᴴ (T (Z j) v) = v := by
          ext r; change ((Z j)ᴴ *ᵥ (Z j *ᵥ v.ofLp)) r = v.ofLp r
          rw [Matrix.mulVec_mulVec, hZZ, Matrix.one_mulVec]
        have h1 : ⟪T (Z j) v, T (Z j) v⟫_ℂ = ⟪v, v⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star, Matrix.star_eq_conjTranspose, hcomp]
        have hre := congrArg RCLike.re h1
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
          ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at hre
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hre
      have hZ_bd_vec : ∀ u : EuclideanSpace ℂ (Fin N),
          ‖Matrix.toEuclideanLin (blockDiagMatrix Z) u‖ = ‖u‖ := fun u ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [norm_sq_eq_sum_blockSlice, norm_sq_eq_sum_blockSlice]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockSlice_blockDiagMatrix, hZ_vec_norm j]
      have hZ_bd_norm : ‖blockDiagMatrix Z‖ = 1 := by
        refine le_antisymm ?_ ?_
        · rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
          change ‖Matrix.toEuclideanLin (blockDiagMatrix Z) u‖ ≤ 1 * ‖u‖
          rw [one_mul, hZ_bd_vec]
        · let e0 : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single 0 1
          have hle : ‖Matrix.toEuclideanLin (blockDiagMatrix Z) e0‖ ≤
              ‖blockDiagMatrix Z‖ * ‖e0‖ := by
            simpa [Matrix.l2_opNorm_def] using
              (Matrix.toEuclideanLin (blockDiagMatrix Z)).toContinuousLinearMap.le_opNorm e0
          rw [hZ_bd_vec, show ‖e0‖ = 1 by simp [e0], mul_one] at hle
          exact hle
      have hZ_norm : ‖Z‖ = 1 := by rw [← norm_blockDiagMatrix, hZ_bd_norm]
      have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
      have hZ_bd_ne : blockDiagMatrix Z ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero] at hZ_bd_norm; exact zero_ne_one hZ_bd_norm
      have hZ_M0 : normAttainingSubmodule (blockDiagMatrix Z) = ⊤ := by
        ext u; rw [mem_normAttainingSubmodule_iff, hZ_bd_norm, one_mul, hZ_bd_vec]; simp
      have hss_last : (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A last) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Z := by
        rw [outNeighborSet_blockDiag_ssubset_iff hℓ (hA_ne last) hZ_ne,
          hss_bd_iff (hA_bd_ne last) hZ_bd_ne]
        refine ⟨lt_of_le_of_ne (hZ_M0 ▸ le_top) fun hEq ↦ ?_, 1, one_ne_zero, fun u hu ↦ ?_⟩
        · have hfr := congrArg (fun S : Submodule ℂ _ ↦ Module.finrank ℂ S) hEq
          rw [hZ_M0, finrank_top, finrank_euclideanSpace_fin] at hfr
          exact htop.ne hfr
        · rw [one_smul]
          rw [← coe_normAttainingSubmodule, SetLike.mem_coe,
            mem_normAttainingSubmodule_blockDiag_iff (hA_norm last)] at hu
          rw [eq_sum_blockEmbed_blockSlice (Matrix.toEuclideanLin (blockDiagMatrix (A last)) u),
            eq_sum_blockEmbed_blockSlice (Matrix.toEuclideanLin (blockDiagMatrix Z) u)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [blockSlice_blockDiagMatrix, blockSlice_blockDiagMatrix,
            (hZ_agree j _ (hu j)).symm]
      refine ⟨Z, hZ_ne, fun i ↦ Or.inl ?_⟩
      rw [← hA_out i]
      rcases eq_or_lt_of_le (show i ≤ last from Nat.le_pred_of_lt i.2) with rfl | hlt
      · exact hss_last
      · exact ssubset_trans (by rw [hA_out i, hA_out last]; exact hmono i last hlt) hss_last
    · -- Case 2: Bottom gap `1 < d 0`
      by_cases hbot : 1 < d ⟨0, hm_pos⟩
      · let i0 : Fin m := ⟨0, hm_pos⟩
        have huniv_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
        obtain ⟨j₀, _, hj₀_sup⟩ := Finset.exists_mem_eq_sup' huniv_ne fun k ↦ ‖A i0 k‖
        have hj₀_norm : ‖A i0 j₀‖ = 1 := by
          have hsup : ‖A i0‖ = ‖A i0 j₀‖ :=
            le_antisymm
              (by
                rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
                intro k; rw [← hj₀_sup]
                exact Finset.le_sup' (fun l ↦ ‖A i0 l‖) (Finset.mem_univ k))
              (norm_le_pi_norm (A i0) j₀)
          exact hsup.symm.trans (hA_norm i0)
        obtain ⟨v₀, hv₀_norm, hv₀_att⟩ := exists_unit_normAttaining_vec hj₀_norm
        classical
        let W : ∀ j : Fin ℓ, Submodule ℂ (EuclideanSpace ℂ (Fin (n j))) :=
          fun j ↦ if h : j = j₀ then h ▸ Submodule.span ℂ {v₀} else ⊥
        have hW_le : ∀ j, W j ≤ unitIsoSubmodule (A i0 j) := fun j ↦ by
          dsimp [W]
          split_ifs with hj
          · subst hj
            have hv₀_mem : v₀ ∈ unitIsoSubmodule (A i0 j) := by
              rw [unitIsoSubmodule_eq_of_norm_eq_one hj₀_norm, ← SetLike.mem_coe,
                coe_normAttainingSubmodule]
              exact hv₀_att
            exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem)
          · exact bot_le
        have hv₀W : v₀ ∈ W j₀ := by simp [W]
        obtain ⟨Z, hZ_norm, hZ_ne, hZ_mem_iff, hZ_agree⟩ :=
          hproj_block (A i0) (hA_norm i0) W hW_le ⟨j₀, v₀, hv₀W, hv₀_norm⟩
        have hZ_bd_ne : blockDiagMatrix Z ≠ 0 := fun h0 ↦ by
          have := congrArg norm h0; rw [norm_blockDiagMatrix, hZ_norm, norm_zero] at this
          exact one_ne_zero this
        have hZ_span : normAttainingSubmodule (blockDiagMatrix Z) =
            Submodule.span ℂ {blockEmbed j₀ v₀} := by
          ext u
          rw [hZ_mem_iff]
          constructor
          · intro hall
            obtain ⟨c, hc⟩ : ∃ c : ℂ, blockSlice j₀ u = c • v₀ := by
              have hm : blockSlice j₀ u ∈ Submodule.span ℂ {v₀} := by
                simpa [W] using hall j₀
              obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
              exact ⟨c, hc.symm⟩
            have hu_eq : u = c • blockEmbed j₀ v₀ := by
              have hsum_single : ∑ j : Fin ℓ, blockEmbed j (blockSlice j u) =
                  blockEmbed j₀ (blockSlice j₀ u) :=
                Finset.sum_eq_single j₀
                  (fun k _ hkj ↦ by
                    have hk0 : blockSlice k u = 0 := by
                      have hm := hall k; dsimp [W] at hm; rw [dite_eq_right hkj] at hm
                      simpa using hm
                    rw [hk0, blockEmbed_zero])
                  (fun h ↦ absurd (Finset.mem_univ j₀) h)
              rw [eq_sum_blockEmbed_blockSlice u, hsum_single, hc, blockEmbed_smul]
            rw [hu_eq]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          · intro hu j
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
            have hsm : blockSlice j (c • blockEmbed j₀ v₀) =
                c • blockSlice j (blockEmbed j₀ v₀) := by ext r; rfl
            rw [hsm]
            dsimp [W]
            split_ifs with hj
            · subst hj
              rw [blockSlice_blockEmbed_eq]
              exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
            · rw [blockSlice_blockEmbed_ne (Ne.symm hj), smul_zero]; exact Submodule.zero_mem _
        have hemb_ne : blockEmbed j₀ v₀ ≠ 0 := fun h0 ↦ by
          have := norm_blockEmbed j₀ v₀; rw [h0, norm_zero, hv₀_norm] at this
          exact zero_ne_one this
        have hss_0 : (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Z ⊂
            (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A i0) := by
          rw [outNeighborSet_blockDiag_ssubset_iff hℓ hZ_ne (hA_ne i0),
            hss_bd_iff hZ_bd_ne (hA_bd_ne i0)]
          have hsub_M : normAttainingSubmodule (blockDiagMatrix Z) ≤
              normAttainingSubmodule (blockDiagMatrix (A i0)) := fun u hu ↦ by
            rw [mem_normAttainingSubmodule_blockDiag_iff (hA_norm i0)]
            exact fun j ↦ hW_le j ((hZ_mem_iff u).mp hu j)
          refine ⟨lt_of_le_of_ne hsub_M fun hEq ↦ ?_, 1, one_ne_zero, fun u hu ↦ ?_⟩
          · have hfr := congrArg (fun S : Submodule ℂ _ ↦ Module.finrank ℂ S) hEq
            rw [hZ_span, finrank_span_singleton hemb_ne] at hfr
            exact hbot.ne hfr
          · rw [one_smul]
            rw [← coe_normAttainingSubmodule, SetLike.mem_coe, hZ_mem_iff] at hu
            exact hZ_agree u hu
        have : NeZero m := ⟨hm_pos.ne'⟩
        refine ⟨Z, hZ_ne, fun i ↦ Or.inr ?_⟩
        rw [← hA_out i]
        rcases eq_or_lt_of_le (Fin.zero_le i) with hEq | hlt
        · have hi : i = i0 := Fin.ext (congrArg Fin.val hEq.symm); rwa [hi]
        · exact ssubset_trans hss_0 (by rw [hA_out i0, hA_out i]; exact hmono i0 i hlt)
      · -- Case 3: Interior gap `d k + 1 < d (k + 1)`
        have hd0_eq : d ⟨0, hm_pos⟩ = 1 := le_antisymm (not_lt.mp hbot) (hd_pos ⟨0, hm_pos⟩)
        have hdlast_eq : d last = N := le_antisymm (hd_le last) (not_lt.mp htop)
        obtain ⟨k, hk, hgap⟩ := exists_gap_nat hm_pos hmn hd0_eq hdlast_eq
        let j₁ : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
        let j₂ : Fin m := ⟨k + 1, hk⟩
        have hss12_bd :
            (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (blockDiagMatrix (A j₁)) ⊂
              (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (blockDiagMatrix (A j₂)) := by
          rw [← outNeighborSet_blockDiag_ssubset_iff hℓ (hA_ne j₁) (hA_ne j₂),
            hA_out j₁, hA_out j₂]
          exact hmono j₁ j₂ (Nat.lt_succ_self k)
        obtain ⟨hM_lt, α, hα, hprop⟩ :=
          (hss_bd_iff (hA_bd_ne j₁) (hA_bd_ne j₂)).mp hss12_bd
        obtain ⟨u, hu₂, hu₁⟩ :
            ∃ u ∈ normAttainingSubmodule (blockDiagMatrix (A j₂)),
              u ∉ normAttainingSubmodule (blockDiagMatrix (A j₁)) := by
          by_contra hall; push Not at hall; exact hM_lt.not_ge hall
        have ⟨j₀, hj₀_not⟩ : ∃ j₀ : Fin ℓ, blockSlice j₀ u ∉ unitIsoSubmodule (A j₁ j₀) := by
          by_contra hall; push Not at hall
          exact hu₁ ((mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₁)).mpr hall)
        let x₀ : EuclideanSpace ℂ (Fin (n j₀)) := blockSlice j₀ u
        have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hj₀_not <| by
          change x₀ ∈ unitIsoSubmodule (A j₁ j₀)
          rw [h0]
          exact (unitIsoSubmodule (A j₁ j₀)).zero_mem
        have hx₀_mem₂ : x₀ ∈ unitIsoSubmodule (A j₂ j₀) :=
          (mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₂)).mp hu₂ j₀
        classical
        let W : ∀ j : Fin ℓ, Submodule ℂ (EuclideanSpace ℂ (Fin (n j))) := fun j ↦
          if h : j = j₀ then
            unitIsoSubmodule (A j₁ j) ⊔ Submodule.span ℂ {h.symm ▸ x₀}
          else unitIsoSubmodule (A j₁ j)
        have hW_le₂ : ∀ j, W j ≤ unitIsoSubmodule (A j₂ j) := fun j ↦ by
          have hj₁_le_j₂ : unitIsoSubmodule (A j₁ j) ≤ unitIsoSubmodule (A j₂ j) := fun v hv ↦ by
            have hemb_mem₁ : blockEmbed j v ∈ normAttainingSubmodule (blockDiagMatrix (A j₁)) := by
              rw [mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₁)]
              intro l
              by_cases hlj : j = l
              · subst hlj; rwa [blockSlice_blockEmbed_eq]
              · rw [blockSlice_blockEmbed_ne hlj]; exact Submodule.zero_mem _
            have hemb_mem₂ := hM_lt.le hemb_mem₁
            have := (mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₂)).mp hemb_mem₂ j
            rwa [blockSlice_blockEmbed_eq] at this
          dsimp [W]
          split_ifs with hj
          · subst hj
            exact sup_le hj₁_le_j₂ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₀_mem₂))
          · exact hj₁_le_j₂
        have hx₀p : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
        let v₀ : EuclideanSpace ℂ (Fin (n j₀)) := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
        have hv₀_norm : ‖v₀‖ = 1 := by
          simp [v₀, norm_smul, inv_mul_cancel₀ hx₀p.ne']
        have hv₀W : v₀ ∈ W j₀ := by
          have hWj₀ : W j₀ = unitIsoSubmodule (A j₁ j₀) ⊔ Submodule.span ℂ {x₀} := by simp [W]
          rw [hWj₀]
          exact Submodule.smul_mem _ _
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀))
        obtain ⟨Z, hZ_norm, hZ_ne, hZ_mem_iff, hZ_agree⟩ :=
          hproj_block (A j₂) (hA_norm j₂) W hW_le₂ ⟨j₀, v₀, hv₀W, hv₀_norm⟩
        have hZ_bd_ne : blockDiagMatrix Z ≠ 0 := fun h0 ↦ by
          have := congrArg norm h0; rw [norm_blockDiagMatrix, hZ_norm, norm_zero] at this
          exact one_ne_zero this
        have hZ_sup : normAttainingSubmodule (blockDiagMatrix Z) =
            normAttainingSubmodule (blockDiagMatrix (A j₁)) ⊔
              Submodule.span ℂ {blockEmbed j₀ x₀} := by
          ext v
          rw [hZ_mem_iff]
          constructor
          · intro hvW
            have hm_sup : blockSlice j₀ v ∈
                unitIsoSubmodule (A j₁ j₀) ⊔ Submodule.span ℂ {x₀} := by
              simpa [W] using hvW j₀
            obtain ⟨y₁, hy₁, y₂, hy₂, hy_sum⟩ := Submodule.mem_sup.mp hm_sup
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
            let v_part₁ : EuclideanSpace ℂ (Fin N) :=
              v - c • blockEmbed j₀ x₀
            have hv₁_mem : v_part₁ ∈ normAttainingSubmodule (blockDiagMatrix (A j₁)) := by
              rw [mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₁)]
              intro l
              have hsl : blockSlice l v_part₁ =
                  blockSlice l v - c • blockSlice l (blockEmbed j₀ x₀) := by ext r; rfl
              rw [hsl]
              by_cases hlj : j₀ = l
              · subst hlj
                rw [blockSlice_blockEmbed_eq, ← hy_sum, add_sub_cancel_right]
                exact hy₁
              · rw [blockSlice_blockEmbed_ne hlj, smul_zero, sub_zero]
                have hm := hvW l; dsimp [W] at hm; rwa [dite_eq_right (Ne.symm hlj)] at hm
            have hv_eq : v = v_part₁ + c • blockEmbed j₀ x₀ := by simp [v_part₁]
            rw [hv_eq]
            exact Submodule.add_mem _ (Submodule.mem_sup_left hv₁_mem)
              (Submodule.mem_sup_right
                (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          · intro hv_sup l
            rcases Submodule.mem_sup.mp hv_sup with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
            have hw₁_l := (mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₁)).mp hw₁ l
            have hsl : blockSlice l (w₁ + c • blockEmbed j₀ x₀) =
                blockSlice l w₁ + c • blockSlice l (blockEmbed j₀ x₀) := by ext r; rfl
            rw [hsl]
            dsimp [W]
            split_ifs with hl
            · subst hl
              rw [blockSlice_blockEmbed_eq]
              exact Submodule.add_mem _ (Submodule.mem_sup_left hw₁_l)
                (Submodule.mem_sup_right
                  (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
            · rw [blockSlice_blockEmbed_ne (Ne.symm hl), smul_zero, add_zero]
              exact hw₁_l
        have hemb_x₀_ne : blockEmbed j₀ x₀ ≠ 0 := fun h0 ↦ by
          have := norm_blockEmbed j₀ x₀; rw [h0, norm_zero] at this
          exact hx₀_ne (norm_eq_zero.mp this.symm)
        have hemb_not_₁ : blockEmbed j₀ x₀ ∉ normAttainingSubmodule (blockDiagMatrix (A j₁)) :=
          fun hm ↦ hj₀_not (by
            have := (mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₁)).mp hm j₀
            rwa [blockSlice_blockEmbed_eq] at this)
        have h₁_lt_Z : normAttainingSubmodule (blockDiagMatrix (A j₁)) <
            normAttainingSubmodule (blockDiagMatrix Z) := by
          rw [hZ_sup]
          exact lt_of_le_of_ne le_sup_left fun hEq ↦
            hemb_not_₁ (hEq.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        have hZ_lt_₂ : normAttainingSubmodule (blockDiagMatrix Z) <
            normAttainingSubmodule (blockDiagMatrix (A j₂)) := by
          have hle : normAttainingSubmodule (blockDiagMatrix Z) ≤
              normAttainingSubmodule (blockDiagMatrix (A j₂)) := fun v hv ↦ by
            rw [mem_normAttainingSubmodule_blockDiag_iff (hA_norm j₂)]
            exact fun l ↦ hW_le₂ l ((hZ_mem_iff v).mp hv l)
          refine lt_of_le_of_ne hle fun hEq ↦ ?_
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq
            (normAttainingSubmodule (blockDiagMatrix (A j₁)))
            (Submodule.span ℂ {blockEmbed j₀ x₀})
          have h2 : Module.finrank ℂ (Submodule.span ℂ {blockEmbed j₀ x₀}) = 1 :=
            finrank_span_singleton hemb_x₀_ne
          have hEq' :
              Module.finrank ℂ
                ↥(normAttainingSubmodule (blockDiagMatrix (A j₁)) ⊔
                  Submodule.span ℂ {blockEmbed j₀ x₀}) =
              Module.finrank ℂ ↥(normAttainingSubmodule (blockDiagMatrix (A j₂))) := by
            rw [← hZ_sup]; exact congrArg (fun S : Submodule ℂ _ ↦ Module.finrank ℂ S) hEq
          have hgap' : Module.finrank ℂ ↥(normAttainingSubmodule (blockDiagMatrix (A j₁))) + 1 <
              Module.finrank ℂ ↥(normAttainingSubmodule (blockDiagMatrix (A j₂))) := hgap
          omega
        have hss_j₁_Z : (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A j₁) ⊂
            (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Z := by
          rw [outNeighborSet_blockDiag_ssubset_iff hℓ (hA_ne j₁) hZ_ne,
            hss_bd_iff (hA_bd_ne j₁) hZ_bd_ne]
          refine ⟨h₁_lt_Z, α, hα, fun v hv ↦ ?_⟩
          have hvZ : ∀ l, blockSlice l v ∈ W l := by
            rw [← hZ_mem_iff, ← SetLike.mem_coe, coe_normAttainingSubmodule]
            rw [← coe_normAttainingSubmodule] at hv ⊢
            exact h₁_lt_Z.le hv
          rw [hZ_agree v hvZ]
          exact hprop v hv
        have hss_Z_j₂ : (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Z ⊂
            (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (A j₂) := by
          rw [outNeighborSet_blockDiag_ssubset_iff hℓ hZ_ne (hA_ne j₂),
            hss_bd_iff hZ_bd_ne (hA_bd_ne j₂)]
          refine ⟨hZ_lt_₂, 1, one_ne_zero, fun v hv ↦ ?_⟩
          rw [one_smul]
          rw [← coe_normAttainingSubmodule, SetLike.mem_coe, hZ_mem_iff] at hv
          exact hZ_agree v hv
        refine ⟨Z, hZ_ne, fun i ↦ ?_⟩
        rw [← hA_out i]
        by_cases hi : i.1 ≤ k
        · left
          rcases eq_or_lt_of_le hi with hEq | hlt
          · have hij : i = j₁ := Fin.ext hEq; rwa [hij]
          · exact ssubset_trans
              (by rw [hA_out i, hA_out j₁]; exact hmono i j₁ (Fin.mk_lt_mk.mpr hlt)) hss_j₁_Z
        · right
          have hk1 : k + 1 ≤ i.1 := by omega
          rcases eq_or_lt_of_le hk1 with hEq | hlt
          · have hij : i = j₂ := Fin.ext hEq.symm; rwa [hij]
          · exact ssubset_trans hss_Z_j₂
              (by rw [hA_out j₂, hA_out i]; exact hmono j₂ i (Fin.mk_lt_mk.mpr hlt))

private theorem chain_bound_and_max_lift {V : Type*} {D : Digraph V} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ}
    (lift : ∀ {v : V}, ¬ D.Adj v v → E)
    (hlift_ne : ∀ {v : V} (hv : ¬ D.Adj v v), lift hv ≠ 0)
    (proj : ∀ x : E, x ≠ 0 → V)
    (hproj_loop : ∀ (x : E) (hx : x ≠ 0), ¬ D.Adj (proj x hx) (proj x hx))
    (hlift_ss : ∀ {u v : V} (hu : ¬ D.Adj u u) (hv : ¬ D.Adj v v),
      D.outNeighborSet u ⊂ D.outNeighborSet v ↔
        (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (lift hu) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (lift hv))
    (hproj_ss_l : ∀ {v : V} (hv : ¬ D.Adj v v) (z : E) (hz : z ≠ 0),
      (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (lift hv) ⊂
        (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet z →
        D.outNeighborSet v ⊂ D.outNeighborSet (proj z hz))
    (hproj_ss_r : ∀ {v : V} (hv : ¬ D.Adj v v) (z : E) (hz : z ≠ 0),
      (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet z ⊂
        (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (lift hv) →
        D.outNeighborSet (proj z hz) ⊂ D.outNeighborSet v)
    (hbnd_sp : ∀ (m : ℕ) (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (g j)) → m ≤ N)
    (henl_sp : ∀ (m : ℕ), m < N → ∀ (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (g j)) →
      ∃ Z : E, Z ≠ 0 ∧ ∀ i : Fin m,
        (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph ℂ E).outNeighborSet (g i)) :
    (∀ {C₀ : Set V}, D.IsOrthoChain C₀ → ∃ C : Set V, C₀ ⊆ C ∧ D.IsMaximalOrthoChain C) ∧
    (∀ {C : Set V}, D.IsMaximalOrthoChain C → C.Finite ∧ C.ncard = N) := by
  have hbnd_D : ∀ {C : Set V}, D.IsOrthoChain C → C.Finite ∧ C.ncard ≤ N := fun {C} hC ↦ by
    have hfin : C.Finite := by
      by_contra hinf
      obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
      have ht_c : D.IsOrthoChain (t : Set V) := hC.mono ht_sub
      have hnc : (t : Set V).ncard = N + 1 := by rw [Set.ncard_coe_finset, ht_card]
      obtain ⟨f, _, hf_range, hf_mono⟩ := ht_c.strictMono_fin t.finite_toSet
      have hfl : ∀ i, ¬ D.Adj (f i) (f i) :=
        fun i ↦ ht_c.not_adj_self (hf_range ▸ ⟨i, rfl⟩)
      have hle := hbnd_sp (t : Set V).ncard (fun i ↦ lift (hfl i))
        (fun i ↦ hlift_ne (hfl i))
        (fun i j hij ↦ (hlift_ss (hfl i) (hfl j)).mp (hf_mono i j hij))
      omega
    obtain ⟨f, _, hf_range, hf_mono⟩ := hC.strictMono_fin hfin
    have hfl : ∀ i, ¬ D.Adj (f i) (f i) :=
      fun i ↦ hC.not_adj_self (hf_range ▸ ⟨i, rfl⟩)
    exact ⟨hfin, hbnd_sp C.ncard (fun i ↦ lift (hfl i)) (fun i ↦ hlift_ne (hfl i))
      (fun i j hij ↦ (hlift_ss (hfl i) (hfl j)).mp (hf_mono i j hij))⟩
  have hext_D : ∀ {C₀ : Set V}, D.IsOrthoChain C₀ →
      ∃ C : Set V, C₀ ⊆ C ∧ D.IsMaximalOrthoChain C := fun {C₀} hC₀ ↦ by
    classical
    let P : ℕ → Prop := fun k ↦ ∃ C : Set V, C₀ ⊆ C ∧ D.IsOrthoChain C ∧ C.ncard = k
    have hex : ∀ r : ℕ, (∃ k, N - r ≤ k ∧ P k) → ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
      intro r
      induction r with
      | zero =>
        rintro ⟨k, hNk, C, hsub, hC, hcard⟩
        have hk_eq : k = N := le_antisymm (hcard ▸ (hbnd_D hC).2) hNk
        exact ⟨k, ⟨C, hsub, hC, hcard⟩, fun m ⟨C', _, hC', hc'⟩ ↦ hk_eq ▸ hc' ▸ (hbnd_D hC').2⟩
      | succ r ih =>
        intro hexr
        by_cases htop : ∃ k, N - r ≤ k ∧ P k
        · exact ih htop
        · push Not at htop
          obtain ⟨k, hNk, hkP⟩ := hexr
          refine ⟨k, hkP, fun m hmP ↦ ?_⟩
          have hm_lt : m < N - r := by by_contra hge; exact htop m (not_lt.mp hge) hmP
          omega
    obtain ⟨k, ⟨C, hsub, hC, hcard⟩, hk_max⟩ :=
      hex N ⟨C₀.ncard, by simp, C₀, Set.Subset.rfl, hC₀, rfl⟩
    refine ⟨C, hsub, Digraph.isMaximalOrthoChain_iff.mpr ⟨hC, fun C' hC' hCC' ↦ ?_⟩⟩
    exact (Set.eq_of_subset_of_ncard_le hCC'
      (hcard ▸ hk_max C'.ncard ⟨C', hsub.trans hCC', hC', rfl⟩) (hbnd_D hC').1).symm
  refine ⟨hext_D, fun {C} hmax ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := hbnd_D hmax.isOrthoChain
  refine ⟨hfin, le_antisymm hle ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨f, _, hf_range, hf_mono⟩ := hmax.isOrthoChain.strictMono_fin hfin
  have hfl : ∀ i, ¬ D.Adj (f i) (f i) :=
    fun i ↦ hmax.isOrthoChain.not_adj_self (hf_range ▸ ⟨i, rfl⟩)
  obtain ⟨Z, hZ, hZ_cmp⟩ := henl_sp C.ncard hlt (fun i ↦ lift (hfl i))
    (fun i ↦ hlift_ne (hfl i))
    (fun i j hij ↦ (hlift_ss (hfl i) (hfl j)).mp (hf_mono i j hij))
  let z : V := proj Z hZ
  have hz_cmp : ∀ v ∈ C, D.outNeighborSet v ⊂ D.outNeighborSet z ∨
      D.outNeighborSet z ⊂ D.outNeighborSet v := fun v hv ↦ by
    obtain ⟨i, rfl⟩ := hf_range ▸ hv
    exact (hZ_cmp i).elim (fun h1 ↦ Or.inl (hproj_ss_l (hfl i) Z hZ h1))
      (fun h2 ↦ Or.inr (hproj_ss_r (hfl i) Z hZ h2))
  have hz_not : z ∉ C := fun hzC ↦ by
    rcases hz_cmp z hzC with h | h <;> exact ssubset_irrefl _ h
  obtain ⟨x, hxC, hxnot⟩ :=
    (Digraph.isMaximalOrthoChain_iff_forall_not_mem hmax.isOrthoChain).mp hmax z hz_not
      (hproj_loop Z hZ)
  exact hxnot (hz_cmp x hxC)

/-- **Maximal ortho-chain extension and length in `⊕_{j=1}^ℓ M_{n_j}(ℂ)`** (`main.tex:460`):
for `0 < ℓ` and `n j ≥ 1`, every ortho-chain in `Γ₀`, `Γ`, or `Γ̂₀` of
`∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ` extends to a maximal ortho-chain, and every maximal
ortho-chain is finite of cardinality `∑ j : Fin ℓ, n j`. -/
theorem maximalOrthoChain_length_pi_matrix_complex {ℓ : ℕ} (hℓ : 0 < ℓ)
    (n : Fin ℓ → ℕ) [∀ j, NeZero (n j)] :
    let B := ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ
    let N := ∑ j : Fin ℓ, n j
    (∀ {C₀ : Set B}, (NormedSpace.spatialOrthoDigraph ℂ B).IsOrthoChain C₀ →
      ∃ C, C₀ ⊆ C ∧ (NormedSpace.spatialOrthoDigraph ℂ B).IsMaximalOrthoChain C) ∧
    (∀ {C : Set B}, (NormedSpace.spatialOrthoDigraph ℂ B).IsMaximalOrthoChain C →
      C.Finite ∧ C.ncard = N) ∧
    (∀ {C₀ : Set (ℙ ℂ B)}, (NormedSpace.projectiveOrthoDigraph ℂ B).IsOrthoChain C₀ →
      ∃ C, C₀ ⊆ C ∧ (NormedSpace.projectiveOrthoDigraph ℂ B).IsMaximalOrthoChain C) ∧
    (∀ {C : Set (ℙ ℂ B)}, (NormedSpace.projectiveOrthoDigraph ℂ B).IsMaximalOrthoChain C →
      C.Finite ∧ C.ncard = N) ∧
    (∀ {C₀ : Set (NormedSpace.spatialOrthoDigraph ℂ B).TwinClass},
      (NormedSpace.reducedOrthoDigraph ℂ B).IsOrthoChain C₀ →
      ∃ C, C₀ ⊆ C ∧ (NormedSpace.reducedOrthoDigraph ℂ B).IsMaximalOrthoChain C) ∧
    (∀ {C : Set (NormedSpace.spatialOrthoDigraph ℂ B).TwinClass},
      (NormedSpace.reducedOrthoDigraph ℂ B).IsMaximalOrthoChain C →
      C.Finite ∧ C.ncard = N) := by
  intro B N
  have hN_pos : 0 < N :=
    Finset.sum_pos (fun j _ ↦ NeZero.pos (n j)) ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hbnd : ∀ (m : ℕ) (g : Fin m → B), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (g j)) → m ≤ N := by
    intro m g hg hmono
    refine (lemma_3_5_rclike (𝕜 := ℂ) (n := N) (fun i ↦ blockDiagMatrix (g i))
      (fun i h0 ↦ hg i (norm_eq_zero.mp ?_)) (fun i j hij ↦ ?_)).1
    · rw [← norm_blockDiagMatrix, h0, norm_zero]
    · exact (outNeighborSet_blockDiag_ssubset_iff hℓ (hg i) (hg j)).mp (hmono i j hij)
  have henl : ∀ (m : ℕ), m < N → ∀ (g : Fin m → B), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (g j)) →
      ∃ Z : B, Z ≠ 0 ∧ ∀ i : Fin m,
        (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (g i) :=
    fun _ hmn g hg hmono ↦ exists_strict_enlarger_pi_matrix hℓ hmn g hg hmono
  have hsp := chain_bound_and_max_lift
    (D := NormedSpace.spatialOrthoDigraph ℂ B)
    (fun {v} _ ↦ v)
    (fun {v} hv ↦ (NormedSpace.spatialOrthoDigraph_adj_self_iff (𝕜 := ℂ) v).not.mp hv)
    (fun x _ ↦ x)
    (fun x hx ↦ (NormedSpace.spatialOrthoDigraph_adj_self_iff (𝕜 := ℂ) x).not.mpr hx)
    (fun _ _ ↦ Iff.rfl) (fun _ _ _ h ↦ h) (fun _ _ _ h ↦ h) hbnd henl
  have hpr := chain_bound_and_max_lift
    (D := NormedSpace.projectiveOrthoDigraph ℂ B)
    (fun {v} _ ↦ v.rep) (fun {v} _ ↦ v.rep_ne_zero)
    (fun x hx ↦ Projectivization.mk ℂ x hx)
    (fun _ _ ↦ NormedSpace.projectiveOrthoDigraph_adj_self _)
    (fun {u v} _ _ ↦ by
      conv_lhs => rw [← Projectivization.mk_rep u, ← Projectivization.mk_rep v]
      exact NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff
        u.rep_ne_zero v.rep_ne_zero)
    (fun {v} _ z hz h ↦ by
      rw [← Projectivization.mk_rep v]
      exact (NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff
        v.rep_ne_zero hz).mpr h)
    (fun {v} _ z hz h ↦ by
      rw [← Projectivization.mk_rep v]
      exact (NormedSpace.projectiveOrthoDigraph_outNeighborSet_mk_ssubset_iff
        hz v.rep_ne_zero).mpr h)
    hbnd henl
  have hrd := chain_bound_and_max_lift
    (D := NormedSpace.reducedOrthoDigraph ℂ B)
    (fun {v} _ ↦ v.out)
    (fun {v} hv ↦ by
      rw [← Quotient.out_eq v, NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hv; exact hv)
    (fun x _ ↦ ⟦x⟧)
    (fun x hx ↦ (NormedSpace.reducedOrthoDigraph_adj_self_mk_iff x).not.mpr hx)
    (fun {u v} _ _ ↦ by
      conv_lhs => rw [← Quotient.out_eq u, ← Quotient.out_eq v]
      exact NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff u.out v.out)
    (fun {v} _ z _ h ↦ by
      rw [← Quotient.out_eq v]
      exact (NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff v.out z).mpr h)
    (fun {v} _ z _ h ↦ by
      rw [← Quotient.out_eq v]
      exact (NormedSpace.reducedOrthoDigraph_outNeighborSet_mk_ssubset_iff z v.out).mpr h)
    hbnd henl
  exact ⟨hsp.1, hsp.2, hpr.1, hpr.2, hrd.1, hrd.2⟩

/-- Explicit standard rank-`k` block projection chain `P_1, …, P_N` from `main.tex:460`. -/
def explicitBlockProjChain {ℓ : ℕ} (n : Fin ℓ → ℕ) (k : Fin (∑ j : Fin ℓ, n j)) :
    ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ :=
  fun j ↦ Matrix.diagonal fun r ↦ if blockSigmaEquivFin n ⟨j, r⟩ ≤ k then (1 : ℂ) else 0

/-- As constructed in `main.tex:460`, `P_1, …, P_N` satisfy `(P_k)^⊥ ⊂ (P_{k'})^⊥` for `k < k'`
and form a maximal ortho-chain of cardinality `N = ∑ j, n j` in `Γ₀(⊕ M_{n_j}(ℂ))`. -/
theorem explicitBlockProjChain_isMaximalOrthoChain {ℓ : ℕ} (hℓ : 0 < ℓ)
    (n : Fin ℓ → ℕ) [∀ j, NeZero (n j)] :
    let B := ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ
    let N := ∑ j : Fin ℓ, n j
    (∀ k₁ k₂ : Fin N, k₁ < k₂ →
      (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (explicitBlockProjChain n k₁) ⊂
        (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (explicitBlockProjChain n k₂)) ∧
    (NormedSpace.spatialOrthoDigraph ℂ B).IsMaximalOrthoChain
      (Set.range (explicitBlockProjChain n)) ∧
    (Set.range (explicitBlockProjChain n)).ncard = N := by
  intro B N
  have hN_pos : 0 < N :=
    Finset.sum_pos (fun j _ ↦ NeZero.pos (n j)) ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hbd_eq : ∀ k : Fin N,
      blockDiagMatrix (explicitBlockProjChain n k) =
        Matrix.diagonal fun a : Fin N ↦ if a ≤ k then (1 : ℂ) else 0 := fun k ↦ by
    apply Matrix.toEuclideanLin.injective
    ext u a
    change (Matrix.toEuclideanLin (blockDiagMatrix (explicitBlockProjChain n k)) u).ofLp a =
      (Matrix.diagonal (fun b : Fin N ↦ if b ≤ k then (1 : ℂ) else 0) *ᵥ u.ofLp) a
    rw [toEuclideanLin_blockDiagMatrix, Matrix.mulVec_diagonal]
    let p := (blockSigmaEquivFin n).symm a
    have ha : blockSigmaEquivFin n p = a := (blockSigmaEquivFin n).apply_symm_apply a
    change (Matrix.diagonal (fun r ↦ if blockSigmaEquivFin n ⟨p.1, r⟩ ≤ k then (1 : ℂ) else 0) *ᵥ
        (blockSlice p.1 u).ofLp) p.2 = _
    rw [Matrix.mulVec_diagonal, blockSlice_ofLp, ha]
  have hP_ne : ∀ k : Fin N, explicitBlockProjChain n k ≠ 0 := fun k h0 ↦ by
    have hbd0 : blockDiagMatrix (0 : B) = 0 := by simpa using blockDiagMatrix_smul 0 (0 : B)
    have := congrArg (fun M ↦ blockDiagMatrix M k k) h0
    rw [hbd_eq k, hbd0] at this
    simp at this
  have hbd_norm : ∀ k : Fin N, ‖blockDiagMatrix (explicitBlockProjChain n k)‖ = 1 := fun k ↦ by
    rw [hbd_eq k]
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      change ‖(Matrix.diagonal (fun b : Fin N ↦ if b ≤ k then (1 : ℂ) else 0) *ᵥ u.ofLp) a‖ ^ 2 ≤ _
      rw [Matrix.mulVec_diagonal]
      by_cases ha : a ≤ k <;> simp [ha]
    · let ek : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single k 1
      have hle : ‖Matrix.toEuclideanLin
          (Matrix.diagonal fun b : Fin N ↦ if b ≤ k then (1 : ℂ) else 0) ek‖ ≤
          ‖Matrix.diagonal fun b : Fin N ↦ if b ≤ k then (1 : ℂ) else 0‖ * ‖ek‖ := by
        let Dk : Matrix (Fin N) (Fin N) ℂ :=
          Matrix.diagonal fun b : Fin N ↦ if b ≤ k then (1 : ℂ) else 0
        simpa [Dk, Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin Dk).toContinuousLinearMap.le_opNorm ek
      have hact : Matrix.toEuclideanLin
          (Matrix.diagonal fun b : Fin N ↦ if b ≤ k then (1 : ℂ) else 0) ek = ek := by
        ext a
        change (Matrix.diagonal _ *ᵥ ek.ofLp) a = ek.ofLp a
        rw [Matrix.mulVec_diagonal]
        rcases eq_or_ne a k with rfl | hak
        · simp [ek]
        · simp [ek, hak]
      simpa [hact, ek] using hle
  have hM0_char : ∀ (k : Fin N) (u : EuclideanSpace ℂ (Fin N)),
      u ∈ normAttainingSet (blockDiagMatrix (explicitBlockProjChain n k)) ↔
        ∀ a : Fin N, k < a → u.ofLp a = 0 := fun k u ↦ by
    rw [mem_normAttainingSet_iff, hbd_norm k, one_mul, hbd_eq k]
    constructor
    · intro hEq a hka
      have hsq := congrArg (· ^ 2) hEq
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
      have hdiff : ∑ b : Fin N,
          (‖u.ofLp b‖ ^ 2 -
            ‖(Matrix.diagonal (fun c : Fin N ↦ if c ≤ k then (1 : ℂ) else 0) *ᵥ
              u.ofLp) b‖ ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hsq.symm
      have hnn : ∀ b ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ ‖u.ofLp b‖ ^ 2 -
            ‖(Matrix.diagonal (fun c : Fin N ↦ if c ≤ k then (1 : ℂ) else 0) *ᵥ
              u.ofLp) b‖ ^ 2 := fun b _ ↦ by
        rw [Matrix.mulVec_diagonal]
        by_cases hb : b ≤ k <;> simp [hb]
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff a (Finset.mem_univ a)
      rw [Matrix.mulVec_diagonal, ite_eq_right (not_le.mpr hka), zero_mul, norm_zero,
        zero_pow two_ne_zero, sub_zero] at ha0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
    · intro hall
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      change ‖(Matrix.diagonal _ *ᵥ u.ofLp) b‖ ^ 2 = _
      rw [Matrix.mulVec_diagonal]
      by_cases hb : b ≤ k
      · simp [hb]
      · simp [hb, hall b (not_le.mp hb)]
  have hmono : ∀ k₁ k₂ : Fin N, k₁ < k₂ →
      (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (explicitBlockProjChain n k₁) ⊂
        (NormedSpace.spatialOrthoDigraph ℂ B).outNeighborSet (explicitBlockProjChain n k₂) := by
    intro k₁ k₂ hlt
    rw [outNeighborSet_blockDiag_ssubset_iff hℓ (hP_ne k₁) (hP_ne k₂),
      Set.ssubset_def]
    have hbd_ne : ∀ k, blockDiagMatrix (explicitBlockProjChain n k) ≠ 0 := fun k h0 ↦ by
      have := hbd_norm k; rw [h0, norm_zero] at this; exact zero_ne_one this
    rw [lemma_3_3_rclike_spatial (hbd_ne k₁) (hbd_ne k₂),
      lemma_3_3_rclike_spatial (hbd_ne k₂) (hbd_ne k₁)]
    refine ⟨⟨fun u hu ↦ ?_, 1, one_ne_zero, fun u hu ↦ ?_⟩, fun ⟨hsup, _⟩ ↦ ?_⟩
    · rw [hM0_char] at hu ⊢
      exact fun a hka ↦ hu a (lt_trans hlt hka)
    · rw [one_smul, hbd_eq k₁, hbd_eq k₂]
      have hu' := (hM0_char k₁ u).mp hu
      ext a
      change (Matrix.diagonal _ *ᵥ u.ofLp) a = (Matrix.diagonal _ *ᵥ u.ofLp) a
      rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      by_cases ha : a ≤ k₁
      · simp [ha, le_of_lt (lt_of_le_of_lt ha hlt)]
      · simp [ha, hu' a (not_le.mp ha)]
    · let ek₂ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single k₂ 1
      have hek₂ : ek₂ ∈ normAttainingSet (blockDiagMatrix (explicitBlockProjChain n k₂)) := by
        rw [hM0_char]
        intro a ha
        have hne : a ≠ k₂ := ne_of_gt ha
        simp [ek₂, hne]
      have hnot := (hM0_char k₁ ek₂).mp (hsup hek₂) k₂ hlt
      simp [ek₂] at hnot
  have hinj : Function.Injective (explicitBlockProjChain n) := fun k₁ k₂ hEq ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd (hEq ▸ hmono k₁ k₂ hlt) (ssubset_irrefl _)
    · rfl
    · exact absurd (hEq ▸ hmono k₂ k₁ hgt) (ssubset_irrefl _)
  have hchain : (NormedSpace.spatialOrthoDigraph ℂ B).IsOrthoChain
      (Set.range (explicitBlockProjChain n)) := by
    rw [Digraph.isOrthoChain_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact (NormedSpace.spatialOrthoDigraph_adj_self_iff (𝕜 := ℂ) _).not.mpr (hP_ne k)
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact Or.inl (hmono k₁ k₂ hlt)
      · exact absurd rfl hne
      · exact Or.inr (hmono k₂ k₁ hgt)
  have hncard : (Set.range (explicitBlockProjChain n)).ncard = N := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨hext, hmax_card, _⟩ := maximalOrthoChain_length_pi_matrix_complex hℓ n
  obtain ⟨C, hsub, hC_max⟩ := hext hchain
  obtain ⟨hC_fin, hC_nc⟩ := hmax_card hC_max
  have hEq : Set.range (explicitBlockProjChain n) = C :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) hC_fin
  exact ⟨hmono, hEq ▸ hC_max, hncard⟩

end BlockDiagChains

/-! ### Section 3: Concluding Remark 4(C) (`\label{remark:simple}`, `main.tex:458-460`) -/

section Remark4C

private theorem isSimpleRing_of_ringEquiv {R S : Type*} [Ring R] [Ring S] [IsSimpleRing R]
    (e : R ≃+* S) : IsSimpleRing S := by
  have : Nontrivial S := ⟨e 1, e 0, fun h ↦ one_ne_zero (e.injective h)⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨y, hyI, hy_ne : y ≠ 0⟩ :=
    IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  let T : Set R := {r : R | e r ∈ I}
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' T
    (by change e 0 ∈ I; rw [map_zero]; exact I.zero_mem)
    (fun {a b} ha hb ↦ by change e (a + b) ∈ I; rw [map_add]; exact I.add_mem ha hb)
    (fun {a} ha ↦ by change e (-a) ∈ I; rw [map_neg]; exact I.neg_mem ha)
    (fun {a b} hb ↦ by change e (a * b) ∈ I; rw [map_mul]; exact I.mul_mem_left _ _ hb)
    (fun {a b} ha ↦ by change e (a * b) ∈ I; rw [map_mul]; exact I.mul_mem_right _ _ ha)
  have hx_ne : e.symm y ≠ 0 := fun h0 ↦ hy_ne (by rw [← e.apply_symm_apply y, h0, map_zero])
  have hxJ : e.symm y ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    change e (e.symm y) ∈ I
    rwa [e.apply_symm_apply]
  have h1J : (1 : R) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hx_ne hxJ
  rw [TwoSidedIdeal.mem_mk'] at h1J
  change e 1 ∈ I at h1J
  rwa [map_one] at h1J

private theorem isSimpleRing_pi_matrix_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (n : Fin ℓ → ℕ)
    [∀ j, NeZero (n j)] :
    IsSimpleRing (∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) ↔ ℓ = 1 := by
  constructor
  · intro hS
    by_contra hne1
    have h2 : 2 ≤ ℓ := by omega
    let j₀ : Fin ℓ := ⟨0, by omega⟩
    let j₁ : Fin ℓ := ⟨1, h2⟩
    have hj01 : j₀ ≠ j₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    let ev₀ := Pi.evalRingHom (fun j : Fin ℓ ↦ Matrix (Fin (n j)) (Fin (n j)) ℂ) j₀
    have hinj := RingHom.injective ev₀
    classical
    let x : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ := Pi.single j₁ 1
    have hx0 : ev₀ x = ev₀ 0 := by
      simp [ev₀, x, hj01]
    have hx_eq := hinj hx0
    have h10 := congrFun hx_eq j₁
    simp [x] at h10
  · rintro rfl
    let e : Matrix (Fin (n 0)) (Fin (n 0)) ℂ ≃+*
        (∀ j : Fin 1, Matrix (Fin (n j)) (Fin (n j)) ℂ) :=
      { toFun := fun M j ↦ by
          have hj : j = 0 := Subsingleton.elim j 0
          exact hj ▸ M
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun j ↦ by fin_cases j; rfl
        map_mul' := fun _ _ ↦ funext fun j ↦ by fin_cases j; rfl
        map_add' := fun _ _ ↦ funext fun j ↦ by fin_cases j; rfl }
    exact isSimpleRing_of_ringEquiv e

private theorem sum_sq_eq_sq_sum_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (n : Fin ℓ → ℕ)
    (hn : ∀ j, 0 < n j) :
    ∑ j : Fin ℓ, n j ^ 2 = (∑ j : Fin ℓ, n j) ^ 2 ↔ ℓ = 1 := by
  constructor
  · intro hEq
    by_contra hne1
    have h2 : 2 ≤ ℓ := by omega
    let j₀ : Fin ℓ := ⟨0, by omega⟩
    let j₁ : Fin ℓ := ⟨1, h2⟩
    have hj01 : j₀ ≠ j₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    have hexpand : (∑ j : Fin ℓ, n j) ^ 2 =
        ∑ i : Fin ℓ, n i ^ 2 +
          ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.erase i, n i * n j := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ n i * n j) (Finset.mem_univ i), ← sq]
    have hoff_pos : 0 < ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.erase i, n i * n j := by
      have hj₁_mem : j₁ ∈ Finset.univ.erase j₀ :=
        Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j₁⟩
      have h1 : n j₀ * n j₁ ≤ ∑ j ∈ Finset.univ.erase j₀, n j₀ * n j :=
        Finset.single_le_sum (f := fun j ↦ n j₀ * n j) (fun _ _ ↦ Nat.zero_le _) hj₁_mem
      have h2 : ∑ j ∈ Finset.univ.erase j₀, n j₀ * n j ≤
          ∑ i : Fin ℓ, ∑ j ∈ Finset.univ.erase i, n i * n j :=
        Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.univ.erase i, n i * n j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      exact lt_of_lt_of_le (Nat.mul_pos (hn j₀) (hn j₁)) (h1.trans h2)
    omega
  · rintro rfl
    simp

/-- **Concluding Remark 4(C)** (`\label{remark:simple}`, `main.tex:458-460`): for a nontrivial
finite-dimensional complex $C^*$-algebra `A`, simplicity (`IsSimpleRing A`) is equivalent to the
orthogonality dimension of `Γ₀(A)`, `Γ(A)`, or `Γ̂₀(A)` being the square of the length of every
(equivalently, some) maximal ortho-chain. -/
theorem remark_4C_simple_tfae {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]
    [Nontrivial A] :
    List.TFAE
      [IsSimpleRing A,
       ∀ C, (NormedSpace.spatialOrthoDigraph ℂ A).IsMaximalOrthoChain C →
          (NormedSpace.spatialOrthoDigraph ℂ A).orthoDim = (C.ncard : ℕ∞) ^ 2,
       ∃ C, (NormedSpace.spatialOrthoDigraph ℂ A).IsMaximalOrthoChain C ∧
          (NormedSpace.spatialOrthoDigraph ℂ A).orthoDim = (C.ncard : ℕ∞) ^ 2,
       ∀ C, (NormedSpace.projectiveOrthoDigraph ℂ A).IsMaximalOrthoChain C →
          (NormedSpace.projectiveOrthoDigraph ℂ A).orthoDim = (C.ncard : ℕ∞) ^ 2,
       ∃ C, (NormedSpace.projectiveOrthoDigraph ℂ A).IsMaximalOrthoChain C ∧
          (NormedSpace.projectiveOrthoDigraph ℂ A).orthoDim = (C.ncard : ℕ∞) ^ 2,
       ∀ C, (NormedSpace.reducedOrthoDigraph ℂ A).IsMaximalOrthoChain C →
          (NormedSpace.reducedOrthoDigraph ℂ A).orthoDim = (C.ncard : ℕ∞) ^ 2,
       ∃ C, (NormedSpace.reducedOrthoDigraph ℂ A).IsMaximalOrthoChain C ∧
          (NormedSpace.reducedOrthoDigraph ℂ A).orthoDim = (C.ncard : ℕ∞) ^ 2] := by
  obtain ⟨ℓ, n, hn, hbody⟩ := exists_isometric_starAlgEquiv_pi_matrix_complex (A := A)
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨φ, _⟩ := hbody
  let B := ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ
  have hℓ : 0 < ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    have : Subsingleton B := ⟨fun f g ↦ funext fun j ↦ Fin.elim0 j⟩
    exact not_subsingleton A (φ.injective.subsingleton)
  let e : A ≃ₗᵢ[ℂ] B := complexStarAlgEquivToLinearIsometryEquiv φ
  let N := ∑ j : Fin ℓ, n j
  obtain ⟨hext_sp, hcard_sp, hext_pr, hcard_pr, hext_rd, hcard_rd⟩ :=
    maximalOrthoChain_length_pi_matrix_complex hℓ n
  have hchain_sp : (∃ C, (NormedSpace.spatialOrthoDigraph ℂ A).IsMaximalOrthoChain C) ∧
      ∀ {C}, (NormedSpace.spatialOrthoDigraph ℂ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = N := by
    obtain ⟨C_B, _, hCB⟩ := hext_sp (NormedSpace.spatialOrthoDigraph ℂ B).isOrthoChain_empty
    let ψ := e.toSpatialOrthoDigraphIso
    refine ⟨⟨ψ.symm '' C_B, (Digraph.Iso.isMaximalOrthoChain_image ψ.symm).mpr hCB⟩,
      fun {C} hC ↦ ?_⟩
    have hCB' := (Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC
    obtain ⟨hfin, hnc⟩ := hcard_sp hCB'
    exact ⟨(Set.finite_image_iff ψ.injective.injOn).mp hfin,
      (Set.ncard_image_of_injective C ψ.injective).symm.trans hnc⟩
  have hchain_pr : (∃ C, (NormedSpace.projectiveOrthoDigraph ℂ A).IsMaximalOrthoChain C) ∧
      ∀ {C}, (NormedSpace.projectiveOrthoDigraph ℂ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = N := by
    obtain ⟨C_B, _, hCB⟩ := hext_pr (NormedSpace.projectiveOrthoDigraph ℂ B).isOrthoChain_empty
    let ψ := e.toProjectiveOrthoDigraphIso
    refine ⟨⟨ψ.symm '' C_B, (Digraph.Iso.isMaximalOrthoChain_image ψ.symm).mpr hCB⟩,
      fun {C} hC ↦ ?_⟩
    have hCB' := (Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC
    obtain ⟨hfin, hnc⟩ := hcard_pr hCB'
    exact ⟨(Set.finite_image_iff ψ.injective.injOn).mp hfin,
      (Set.ncard_image_of_injective C ψ.injective).symm.trans hnc⟩
  have hchain_rd : (∃ C, (NormedSpace.reducedOrthoDigraph ℂ A).IsMaximalOrthoChain C) ∧
      ∀ {C}, (NormedSpace.reducedOrthoDigraph ℂ A).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = N := by
    obtain ⟨C_B, _, hCB⟩ := hext_rd (NormedSpace.reducedOrthoDigraph ℂ B).isOrthoChain_empty
    let ψ := e.toReducedOrthoDigraphIso
    refine ⟨⟨ψ.symm '' C_B, (Digraph.Iso.isMaximalOrthoChain_image ψ.symm).mpr hCB⟩,
      fun {C} hC ↦ ?_⟩
    have hCB' := (Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC
    obtain ⟨hfin, hnc⟩ := hcard_rd hCB'
    exact ⟨(Set.finite_image_iff ψ.injective.injOn).mp hfin,
      (Set.ncard_image_of_injective C ψ.injective).symm.trans hnc⟩
  have hfr_A : Module.finrank ℂ A = ∑ j : Fin ℓ, n j ^ 2 := by
    rw [LinearEquiv.finrank_eq φ.toAlgEquiv.toLinearEquiv, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq]
  have hdim_sp : (NormedSpace.spatialOrthoDigraph ℂ A).orthoDim =
      ((∑ j : Fin ℓ, n j ^ 2 : ℕ) : ℕ∞) := by
    rw [NormedSpace.finiteDimensional_orthoDim_spatial_eq_finrank, hfr_A]
  have hdim_pr : (NormedSpace.projectiveOrthoDigraph ℂ A).orthoDim =
      ((∑ j : Fin ℓ, n j ^ 2 : ℕ) : ℕ∞) := by
    rw [NormedSpace.finiteDimensional_orthoDim_projective_eq_finrank, hfr_A]
  have hdim_rd : (NormedSpace.reducedOrthoDigraph ℂ A).orthoDim =
      ((∑ j : Fin ℓ, n j ^ 2 : ℕ) : ℕ∞) := by
    rw [NormedSpace.finiteDimensional_orthoDim_reduced_eq_finrank, hfr_A]
  have hsimple_iff_sq : IsSimpleRing A ↔
      ((∑ j : Fin ℓ, n j ^ 2 : ℕ) : ℕ∞) = (N : ℕ∞) ^ 2 := by
    have hsim_AB : IsSimpleRing A ↔ IsSimpleRing B :=
      ⟨fun _ ↦ isSimpleRing_of_ringEquiv φ.toRingEquiv,
       fun _ ↦ isSimpleRing_of_ringEquiv φ.symm.toRingEquiv⟩
    have hcast_sq : (((∑ j : Fin ℓ, n j ^ 2 : ℕ) : ℕ∞) = (N : ℕ∞) ^ 2) ↔
        ∑ j : Fin ℓ, n j ^ 2 = N ^ 2 := by
      rw [← Nat.cast_pow]
      exact Nat.cast_inj
    rw [hsim_AB, isSimpleRing_pi_matrix_iff hℓ n, hcast_sq,
      sum_sq_eq_sq_sum_iff hℓ n (fun j ↦ NeZero.pos (n j))]
  tfae_have 1 → 2 := fun h1 C hC ↦ by
    rw [hdim_sp, (hchain_sp.2 hC).2]; exact hsimple_iff_sq.mp h1
  tfae_have 2 → 3 := fun h2 ↦ by
    obtain ⟨C, hC⟩ := hchain_sp.1; exact ⟨C, hC, h2 C hC⟩
  tfae_have 3 → 1 := fun ⟨C, hC, hEq⟩ ↦ by
    rw [hdim_sp, (hchain_sp.2 hC).2] at hEq; exact hsimple_iff_sq.mpr hEq
  tfae_have 1 → 4 := fun h1 C hC ↦ by
    rw [hdim_pr, (hchain_pr.2 hC).2]; exact hsimple_iff_sq.mp h1
  tfae_have 4 → 5 := fun h4 ↦ by
    obtain ⟨C, hC⟩ := hchain_pr.1; exact ⟨C, hC, h4 C hC⟩
  tfae_have 5 → 1 := fun ⟨C, hC, hEq⟩ ↦ by
    rw [hdim_pr, (hchain_pr.2 hC).2] at hEq; exact hsimple_iff_sq.mpr hEq
  tfae_have 1 → 6 := fun h1 C hC ↦ by
    rw [hdim_rd, (hchain_rd.2 hC).2]; exact hsimple_iff_sq.mp h1
  tfae_have 6 → 7 := fun h6 ↦ by
    obtain ⟨C, hC⟩ := hchain_rd.1; exact ⟨C, hC, h6 C hC⟩
  tfae_have 7 → 1 := fun ⟨C, hC, hEq⟩ ↦ by
    rw [hdim_rd, (hchain_rd.2 hC).2] at hEq; exact hsimple_iff_sq.mpr hEq
  tfae_finish

/-- Non-simple witness for Concluding Remark 4(C): `ℂ × ℂ` is a nontrivial finite-dimensional
complex $C^*$-algebra that is not simple, has orthogonality dimension `2`, and every maximal
ortho-chain in `Γ(ℂ × ℂ)` has length `2` (`2 ≠ 2²`). -/
theorem remark_4C_nonsimple_witness :
    ¬ IsSimpleRing (ℂ × ℂ) ∧
    (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).orthoDim = 2 ∧
    (∃ C, (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).IsMaximalOrthoChain C ∧ C.ncard = 2) ∧
    ∀ C, (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).IsMaximalOrthoChain C →
      (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).orthoDim ≠ (C.ncard : ℕ∞) ^ 2 := by
  have hns : ¬ IsSimpleRing (ℂ × ℂ) := fun hS ↦ by
    have hinj := RingHom.injective (RingHom.fst ℂ ℂ)
    have h0 : RingHom.fst ℂ ℂ (0, 1) = RingHom.fst ℂ ℂ (0, 0) := rfl
    have heq := hinj h0
    exact one_ne_zero (congrArg Prod.snd heq)
  have hdim : (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).orthoDim = 2 := by
    rw [NormedSpace.finiteDimensional_orthoDim_projective_eq_finrank, Module.finrank_prod,
      Module.finrank_self]
    rfl
  open scoped Matrix.Norms.L2Operator in
  let φ : (ℂ × ℂ) ≃⋆ₐ[ℂ] ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun p j ↦ if j = 0 then Matrix.diagonal (fun _ ↦ p.1)
        else Matrix.diagonal (fun _ ↦ p.2)
      invFun := fun f ↦ (f 0 0 0, f 1 0 0)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun f ↦ funext fun j ↦ Matrix.ext fun r c ↦ by
        fin_cases j <;> fin_cases r <;> fin_cases c <;> simp
      map_mul' := fun p q ↦ funext fun j ↦ Matrix.ext fun r c ↦ by
        fin_cases j <;> fin_cases r <;> fin_cases c <;> simp
      map_add' := fun p q ↦ funext fun j ↦ Matrix.ext fun r c ↦ by
        fin_cases j <;> fin_cases r <;> fin_cases c <;> simp
      map_smul' := fun z p ↦ funext fun j ↦ Matrix.ext fun r c ↦ by
        fin_cases j <;> fin_cases r <;> fin_cases c <;> simp
      map_star' := fun p ↦ funext fun j ↦ Matrix.ext fun r c ↦ by
        fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [Matrix.star_apply] }
  let e := complexStarAlgEquivToLinearIsometryEquiv φ
  let ψ := e.toProjectiveOrthoDigraphIso
  obtain ⟨_, _, hext_pr, hcard_pr, _, _⟩ :=
    maximalOrthoChain_length_pi_matrix_complex (by decide : 0 < 2) (fun _ : Fin 2 ↦ 1)
  obtain ⟨C_B, _, hCB⟩ := hext_pr (NormedSpace.projectiveOrthoDigraph ℂ _).isOrthoChain_empty
  have hN : (∑ _ : Fin 2, (1 : ℕ)) = 2 := by decide
  have hcard_all : ∀ C, (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).IsMaximalOrthoChain C →
      C.ncard = 2 := fun C hC ↦ by
    have hCB' := (Digraph.Iso.isMaximalOrthoChain_image ψ).mpr hC
    have hnc := (hcard_pr hCB').2
    rw [hN, Set.ncard_image_of_injective C ψ.injective] at hnc
    exact hnc
  let C₀ := ψ.symm '' C_B
  have hC₀_max : (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).IsMaximalOrthoChain C₀ :=
    (Digraph.Iso.isMaximalOrthoChain_image ψ.symm).mpr hCB
  refine ⟨hns, hdim, ⟨C₀, hC₀_max, hcard_all C₀ hC₀_max⟩, fun C hC hEq ↦ ?_⟩
  have h51 :
      (∃ C, (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).IsMaximalOrthoChain C ∧
        (NormedSpace.projectiveOrthoDigraph ℂ (ℂ × ℂ)).orthoDim = (C.ncard : ℕ∞) ^ 2) ↔
      IsSimpleRing (ℂ × ℂ) :=
    (remark_4C_simple_tfae (A := ℂ × ℂ)).out 5 1
  exact hns (h51.mp ⟨C, hC, hEq⟩)

end Remark4C

end Papers.arxiv_2407_21582
