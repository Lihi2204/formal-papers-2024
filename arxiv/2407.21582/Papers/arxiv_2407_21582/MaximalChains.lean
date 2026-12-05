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

public import Papers.arxiv_2407_21582.OutNeighbors
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Ortho-Chain Extension and Maximal Chain Length (Section 3: Corollary 3.6)

This module proves **Corollary 3.6** of Bojan Kuzma and Sushil Singla,
*Non-linear classification of finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`),
under standard Lean axioms:

- Every ortho-chain of loopless vertices in `Γ₀`, `Γ`, or `Γ̂₀` of `M_n(ℝ)` (over `ℝ`), `M_n(ℂ)`
  (over `ℂ`), `M_n(ℂ)` (over `ℝ`), or `M_n(ℍ)` (over `ℝ`) extends to a maximal ortho-chain
  (`exists_maximalOrthoChain_projective_and_reduced_rclike`,
  `exists_maximalOrthoChain_projective_and_reduced_complex_real`,
  `exists_maximalOrthoChain_projective_and_reduced_quat`).
- Every maximal ortho-chain of loopless vertices in `Γ₀`, `Γ`, or `Γ̂₀` is finite of cardinality
  `n` (`corollary_3_6_rclike`, `corollary_3_6_complex_real`, `corollary_3_6_quat`).

## Formalization Notes

None in Corollary 3.6.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open Quaternion
open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

section ChainsAndMaximalChains

section ChainExtensionAndMaximalLength

private theorem finite_and_ncard_le_of_chain_bound {V : Type*} {D : Digraph V} {n : ℕ}
    (hbnd : ∀ (m : ℕ) (f : Fin m → V), (∀ i, ¬ D.Adj (f i) (f i)) →
      (∀ i j : Fin m, i < j → D.outNeighborSet (f i) ⊂ D.outNeighborSet (f j)) → m ≤ n)
    {C : Set V} (hC : D.IsOrthoChain C) :
    C.Finite ∧ C.ncard ≤ n := by
  have hfin : C.Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have ht_chain : D.IsOrthoChain (t : Set V) := hC.mono ht_sub
    have hnc : (t : Set V).ncard = n + 1 := by rw [Set.ncard_coe_finset, ht_card]
    obtain ⟨f, _, hf_range, hf_mono⟩ := ht_chain.strictMono_fin t.finite_toSet
    have hle := hbnd (t : Set V).ncard f
      (fun i ↦ ht_chain.not_adj_self (hf_range ▸ ⟨i, rfl⟩)) hf_mono
    omega
  obtain ⟨f, _, hf_range, hf_mono⟩ := hC.strictMono_fin hfin
  exact ⟨hfin, hbnd C.ncard f (fun i ↦ hC.not_adj_self (hf_range ▸ ⟨i, rfl⟩)) hf_mono⟩

private theorem exists_maximalOrthoChain_superset_of_bound {V : Type*} {D : Digraph V} {n : ℕ}
    (hbnd : ∀ {C : Set V}, D.IsOrthoChain C → C.Finite ∧ C.ncard ≤ n)
    {C₀ : Set V} (hC₀ : D.IsOrthoChain C₀) :
    ∃ C : Set V, C₀ ⊆ C ∧ D.IsMaximalOrthoChain C := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ C : Set V, C₀ ⊆ C ∧ D.IsOrthoChain C ∧ C.ncard = k
  have hex : ∀ r : ℕ, (∃ k, n - r ≤ k ∧ P k) →
      ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
    intro r
    induction r with
    | zero =>
      rintro ⟨k, hnk, C, hsub, hC, hcard⟩
      have hk_le : k ≤ n := hcard ▸ (hbnd hC).2
      have hk_eq : k = n := le_antisymm hk_le hnk
      refine ⟨k, ⟨C, hsub, hC, hcard⟩, fun m ⟨C', _, hC', hcard'⟩ ↦ ?_⟩
      rw [hk_eq, ← hcard']
      exact (hbnd hC').2
    | succ r ih =>
      intro hexr
      by_cases htop : ∃ k, n - r ≤ k ∧ P k
      · exact ih htop
      · push Not at htop
        obtain ⟨k, hnk, hkP⟩ := hexr
        refine ⟨k, hkP, fun m hmP ↦ ?_⟩
        have hm_lt : m < n - r := by
          by_contra hge; exact htop m (not_lt.mp hge) hmP
        omega
  obtain ⟨k, ⟨C, hsub, hC, hcard⟩, hk_max⟩ :=
    hex n ⟨C₀.ncard, by simp, C₀, Set.Subset.rfl, hC₀, rfl⟩
  refine ⟨C, hsub, Digraph.isMaximalOrthoChain_iff.mpr ⟨hC, fun C' hC' hCC' ↦ ?_⟩⟩
  have hfin' := (hbnd hC').1
  refine (Set.eq_of_subset_of_ncard_le hCC' ?_ hfin').symm
  rw [hcard]
  exact hk_max C'.ncard ⟨C', hsub.trans hCC', hC', rfl⟩

section RCLikeEnlarger

open scoped Matrix.Norms.L2Operator

private theorem exists_strict_enlarger_rclike {𝕜 𝔽 : Type*} [RCLike 𝕜] [RCLike 𝔽]
    {n m : ℕ} [NeZero n]
    [NormedSpace 𝔽 (Matrix (Fin n) (Fin n) 𝕜)]
    [NormedSpace 𝔽 (EuclideanSpace 𝕜 (Fin n))]
    (hreal_smul : ∀ (r : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜),
      (r : ℝ) • M = (r : 𝔽) • M)
    (hout_iff : ∀ {X Y : Matrix (Fin n) (Fin n) 𝕜}, X ≠ 0 → Y ≠ 0 →
      ((NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet X ⊆
          (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Y ↔
        normAttainingSet X ⊆ normAttainingSet Y ∧
          ∃ α : 𝔽, α ≠ 0 ∧ ∀ u ∈ normAttainingSet X,
            Matrix.toEuclideanLin X u = α • Matrix.toEuclideanLin Y u))
    (hmn : m < n) (g : Fin m → Matrix (Fin n) (Fin n) 𝕜) (hg : ∀ i, g i ≠ 0)
    (hmono : ∀ i j : Fin m, i < j →
      (open scoped Matrix.Norms.L2Operator in
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g j))) :
    ∃ Z : Matrix (Fin n) (Fin n) 𝕜, Z ≠ 0 ∧ ∀ i : Fin m,
      (open scoped Matrix.Norms.L2Operator in
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g i)) := by
  open scoped Matrix.Norms.L2Operator in
  have hss_iff : ∀ {X Y : Matrix (Fin n) (Fin n) 𝕜} (hX : X ≠ 0) (hY : Y ≠ 0),
      (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet X ⊂
        (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Y ↔
      normAttainingSubmodule X < normAttainingSubmodule Y ∧
        ∃ α : 𝔽, α ≠ 0 ∧ ∀ u ∈ normAttainingSet X,
          Matrix.toEuclideanLin X u = α • Matrix.toEuclideanLin Y u := by
    intro X Y hX hY
    rw [Set.ssubset_iff_subset_ne, hout_iff hX hY]
    constructor
    · rintro ⟨⟨hsub, α, hα, hprop⟩, hne⟩
      have hle : normAttainingSubmodule X ≤ normAttainingSubmodule Y := by
        rwa [← SetLike.coe_subset_coe, coe_normAttainingSubmodule, coe_normAttainingSubmodule]
      refine ⟨lt_of_le_of_ne hle fun hEq ↦ hne (Set.Subset.antisymm ((hout_iff hX hY).mpr
        ⟨hsub, α, hα, hprop⟩) ((hout_iff hY hX).mpr ⟨by
          rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule, hEq],
          α⁻¹, inv_ne_zero hα, fun u hu ↦ by
            have huX : u ∈ normAttainingSet X := by
              rwa [← coe_normAttainingSubmodule, hEq, coe_normAttainingSubmodule]
            rw [hprop u huX, inv_smul_smul₀ hα]⟩)), α, hα, hprop⟩
    · rintro ⟨hlt, α, hα, hprop⟩
      have hsub : normAttainingSet X ⊆ normAttainingSet Y := by
        rw [← coe_normAttainingSubmodule, ← coe_normAttainingSubmodule]
        exact hlt.le
      refine ⟨⟨hsub, α, hα, hprop⟩, fun hEq ↦ hlt.ne (SetLike.coe_injective ?_)⟩
      rw [coe_normAttainingSubmodule, coe_normAttainingSubmodule]
      exact Set.Subset.antisymm ((hout_iff hX hY).mp hEq.subset).1
        ((hout_iff hY hX).mp hEq.symm.subset).1
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1, one_ne_zero, fun i ↦ i.elim0⟩
  · let A : Fin m → Matrix (Fin n) (Fin n) 𝕜 := fun i ↦ ((‖g i‖⁻¹ : ℝ) : 𝕜) • g i
    have hA_norm : ∀ i, ‖A i‖ = 1 := fun i ↦ by
      have hpos : 0 < ‖g i‖ := norm_pos_iff.mpr (hg i)
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hA_ne : ∀ i, A i ≠ 0 := fun i h0 ↦ by
      have := hA_norm i; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hA_out : ∀ i, (NormedSpace.spatialOrthoDigraph 𝔽
        (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i) =
      (NormedSpace.spatialOrthoDigraph 𝔽 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g i) := by
      intro i
      have hpos : 0 < ‖g i‖ := norm_pos_iff.mpr (hg i)
      ext B
      simp only [A, Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      rw [hreal_smul, NormedSpace.isBirkhoffOrthogonal_smul_left_iff (by simp [hpos.ne'])]
    let d : Fin m → ℕ := fun i ↦ Module.finrank 𝕜 (normAttainingSubmodule (A i))
    have hd_mono : StrictMono d := fun i j hij ↦ by
      have hss := hmono i j hij
      rw [← hA_out i, ← hA_out j, hss_iff (hA_ne i) (hA_ne j)] at hss
      exact Submodule.finrank_lt_finrank_of_lt hss.1
    have hd_pos : ∀ i, 1 ≤ d i := fun i ↦ finrank_normAttainingSubmodule_pos (hA_ne i)
    have hd_le : ∀ i, d i ≤ n := fun i ↦
      (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n))
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    by_cases htop : d last < n
    · obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (A last)
      let Z : Matrix (Fin n) (Fin n) 𝕜 := (U : Matrix (Fin n) (Fin n) 𝕜) * V
      have hZ_unit : Z ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) :=
        Submonoid.mul_mem _ U.2 V.2
      have hZ_norm : ‖Z‖ = 1 := CStarRing.norm_coe_unitary ⟨Z, hZ_unit⟩
      have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
      have hZ_M0 : normAttainingSubmodule Z = ⊤ :=
        (isNonzeroScalarUnitary_rclike_iff_normAttainingSubmodule_eq_top hZ_ne).mp
          (isNonzeroScalarUnitary_iff.mpr ⟨1, ⟨Z, hZ_unit⟩, one_ne_zero, (one_smul _ _).symm⟩)
      have hZ_eq_on : ∀ u ∈ normAttainingSet (A last),
          Matrix.toEuclideanLin (A last) u = Matrix.toEuclideanLin Z u := by
        intro u hu
        let s : Fin n → ℝ := fun k ↦ (Matrix.toEuclideanLin (A last)).singularValues k
        have hs_nonneg : ∀ k, 0 ≤ s k := fun k ↦
          LinearMap.singularValues_nonneg (Matrix.toEuclideanLin (A last)) k
        let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
        have hT_unit : ∀ (W : unitary (Matrix (Fin n) (Fin n) 𝕜))
            (v : EuclideanSpace 𝕜 (Fin n)),
            ‖T (W : Matrix (Fin n) (Fin n) 𝕜) v‖ = ‖v‖ := fun W v ↦ by
          have hWW : (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ * W = 1 := by
            rw [← Matrix.star_eq_conjTranspose]; exact W.2.1
          have hcomp : T (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ (T W v) = v := by
            ext r; change ((W : Matrix (Fin n) (Fin n) 𝕜)ᴴ *ᵥ (W *ᵥ v.ofLp)) r = v.ofLp r
            rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
          have h1 : ⟪T W v, T W v⟫_𝕜 = ⟪v, v⟫_𝕜 := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              ← map_star, Matrix.star_eq_conjTranspose, hcomp]
          have hre := congrArg RCLike.re h1
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
            ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at hre
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hre
        let w : EuclideanSpace 𝕜 (Fin n) := T (V : Matrix (Fin n) (Fin n) 𝕜) u
        have hw_norm : ‖w‖ = ‖u‖ := hT_unit V u
        have hAlast_u : T (A last) u =
            T U (T (Matrix.diagonal fun k ↦ (s k : 𝕜)) w) := by
          conv_lhs => rw [hUV]
          rw [map_mul, map_mul]; rfl
        have hnorm_eq : ‖T (Matrix.diagonal fun k ↦ (s k : 𝕜)) w‖ = ‖w‖ := by
          have h1 : ‖T (A last) u‖ = ‖u‖ := by
            have := mem_normAttainingSet_iff.mp hu
            rwa [hA_norm last, one_mul] at this
          rw [hAlast_u, hT_unit U] at h1
          exact h1.trans hw_norm.symm
        have hs_le : ∀ k : Fin n, s k ≤ 1 := fun k ↦ by
          let ek : EuclideanSpace 𝕜 (Fin n) :=
            T ((star V : unitary (Matrix (Fin n) (Fin n) 𝕜)) : Matrix (Fin n) (Fin n) 𝕜)
              (EuclideanSpace.single k (1 : 𝕜))
          have hek_norm : ‖ek‖ = 1 := by rw [hT_unit (star V)]; simp
          have hVek : T (V : Matrix (Fin n) (Fin n) 𝕜) ek = EuclideanSpace.single k (1 : 𝕜) := by
            ext r
            change ((V : Matrix (Fin n) (Fin n) 𝕜) *ᵥ
                (((star V : unitary (Matrix (Fin n) (Fin n) 𝕜)) :
                  Matrix (Fin n) (Fin n) 𝕜) *ᵥ
                  (EuclideanSpace.single k (1 : 𝕜)).ofLp)) r =
              (EuclideanSpace.single k (1 : 𝕜)).ofLp r
            have hVV : (V : Matrix (Fin n) (Fin n) 𝕜) *
                (star V : unitary (Matrix (Fin n) (Fin n) 𝕜)) = 1 := V.2.2
            rw [Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
          have hbd : ‖T (A last) ek‖ ≤ 1 := by
            change ‖Matrix.toEuclideanLin (A last) ek‖ ≤ 1
            have hle : ‖Matrix.toEuclideanLin (A last) ek‖ ≤ ‖A last‖ * ‖ek‖ := by
              simpa [Matrix.l2_opNorm_def] using
                (Matrix.toEuclideanLin (A last)).toContinuousLinearMap.le_opNorm ek
            rwa [hA_norm last, hek_norm, mul_one] at hle
          have hval : ‖T (A last) ek‖ = s k := by
            have : T (A last) ek = T U (T (Matrix.diagonal fun r ↦ (s r : 𝕜))
                (T (V : Matrix (Fin n) (Fin n) 𝕜) ek)) := by
              conv_lhs => rw [hUV]
              rw [map_mul, map_mul]; rfl
            rw [this, hVek, hT_unit U]
            have hdiag : T (Matrix.diagonal fun r ↦ (s r : 𝕜)) (EuclideanSpace.single k 1) =
                (s k : 𝕜) • EuclideanSpace.single k (1 : 𝕜) := by
              ext r
              change (Matrix.diagonal (fun r ↦ (s r : 𝕜)) *ᵥ (EuclideanSpace.single k 1).ofLp) r =
                (s k : 𝕜) * (EuclideanSpace.single k (1 : 𝕜)).ofLp r
              rcases eq_or_ne r k with rfl | hr
              · simp [Matrix.mulVec_diagonal]
              · simp [Matrix.mulVec_diagonal, hr]
            rw [hdiag, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hs_nonneg k)]
            simp
          rwa [← hval]
        have hdiag_w : T (Matrix.diagonal fun k ↦ (s k : 𝕜)) w = w := by
          have hdiff : ∑ k : Fin n, (1 - s k ^ 2) * ‖w k‖ ^ 2 = 0 := by
            have hsq := congrArg (· ^ 2) hnorm_eq
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
            have hcoord : ∀ k : Fin n,
                ‖(T (Matrix.diagonal fun r ↦ (s r : 𝕜)) w) k‖ ^ 2 = s k ^ 2 * ‖w k‖ ^ 2 := by
              intro k
              change ‖(Matrix.diagonal (fun r ↦ (s r : 𝕜)) *ᵥ w.ofLp) k‖ ^ 2 = _
              rw [Matrix.mulVec_diagonal, norm_mul, RCLike.norm_ofReal,
                abs_of_nonneg (hs_nonneg k), mul_pow]
            simp_rw [hcoord] at hsq
            have hsub : ∑ k : Fin n, (‖w.ofLp k‖ ^ 2 - s k ^ 2 * ‖w.ofLp k‖ ^ 2) = 0 := by
              rw [Finset.sum_sub_distrib]; linarith [hsq]
            simpa [sub_mul, one_mul] using hsub
          have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (1 - s k ^ 2) * ‖w k‖ ^ 2 :=
            fun k _ ↦ mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (hs_nonneg k) (hs_le k)))
              (sq_nonneg _)
          ext k
          change (Matrix.diagonal (fun r ↦ (s r : 𝕜)) *ᵥ w.ofLp) k = w.ofLp k
          rw [Matrix.mulVec_diagonal]
          by_cases hsk : s k = 1
          · simp [hsk]
          · have hlt : s k < 1 := lt_of_le_of_ne (hs_le k) hsk
            have hpos : 0 < 1 - s k ^ 2 := by
              have : s k ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [hs_nonneg k]) hlt
              linarith
            have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff k (Finset.mem_univ k)
            have hw0 : w.ofLp k = 0 :=
              norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left hpos.ne'))
            simp [hw0]
        change T (A last) u = T Z u
        rw [hAlast_u, hdiag_w]
        dsimp [Z, w]; rw [map_mul]; rfl
      have hss_last : (NormedSpace.spatialOrthoDigraph 𝔽
          (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A last) ⊂
        (NormedSpace.spatialOrthoDigraph 𝔽
          (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Z := by
        rw [hss_iff (hA_ne last) hZ_ne]
        refine ⟨lt_of_le_of_ne (hZ_M0 ▸ le_top) fun hEq ↦ ?_, 1, one_ne_zero, fun u hu ↦ ?_⟩
        · have hfr := congrArg (fun S : Submodule 𝕜 _ ↦ Module.finrank 𝕜 S) hEq
          rw [hZ_M0, finrank_top, finrank_euclideanSpace_fin] at hfr
          exact htop.ne hfr
        · rw [one_smul]; exact hZ_eq_on u hu
      refine ⟨Z, hZ_ne, fun i ↦ Or.inl ?_⟩
      rw [← hA_out i]
      rcases eq_or_lt_of_le (show i ≤ last from Nat.le_pred_of_lt i.2) with rfl | hlt
      · exact hss_last
      · exact ssubset_trans (by rw [hA_out i, hA_out last]; exact hmono i last hlt) hss_last
    · by_cases hbot : 1 < d ⟨0, hm_pos⟩
      · let i0 : Fin m := ⟨0, hm_pos⟩
        have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1) :=
          isCompact_sphere 0 1
        obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hsphere.exists_isMaxOn
          ⟨EuclideanSpace.single 0 (1 : 𝕜), by simp⟩
          (Matrix.toEuclideanLin (A i0)).toContinuousLinearMap.continuous.norm.continuousOn
        have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_mem
        have hu₀_att : ‖Matrix.toEuclideanLin (A i0) u₀‖ = 1 := by
          refine le_antisymm ?_ ?_
          · have hle : ‖Matrix.toEuclideanLin (A i0) u₀‖ ≤ ‖A i0‖ * ‖u₀‖ := by
              simpa [Matrix.l2_opNorm_def] using
                (Matrix.toEuclideanLin (A i0)).toContinuousLinearMap.le_opNorm u₀
            rwa [hA_norm i0, hu₀_norm, mul_one] at hle
          · rw [← hA_norm i0, Matrix.l2_opNorm_def]
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
            change ‖Matrix.toEuclideanLin (A i0) x‖ ≤ ‖Matrix.toEuclideanLin (A i0) u₀‖ * ‖x‖
            by_cases hx : x = 0
            · simp [hx]
            · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
              let y : EuclideanSpace 𝕜 (Fin n) := (‖x‖⁻¹ : ℝ) • x
              have hy : y ∈ Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1 := by
                simp [y, norm_smul, inv_mul_cancel₀ hxp.ne']
              have hle : ‖Matrix.toEuclideanLin (A i0) y‖ ≤
                  ‖Matrix.toEuclideanLin (A i0) u₀‖ := hu₀_max hy
              have hsc : ‖Matrix.toEuclideanLin (A i0) y‖ =
                  ‖x‖⁻¹ * ‖Matrix.toEuclideanLin (A i0) x‖ := by
                have : Matrix.toEuclideanLin (A i0) y =
                    ((‖x‖⁻¹ : ℝ) : 𝕜) • Matrix.toEuclideanLin (A i0) x := by
                  simp only [y, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul]
                rw [this, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxp)]
              rw [hsc] at hle
              have hmul := mul_le_mul_of_nonneg_left hle hxp.le
              rwa [← mul_assoc, mul_inv_cancel₀ hxp.ne', one_mul, mul_comm] at hmul
        let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := Submodule.span 𝕜 {u₀}
        let P : Matrix (Fin n) (Fin n) 𝕜 :=
          (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)).symm W.starProjection
        let Z : Matrix (Fin n) (Fin n) 𝕜 := A i0 * P
        have hW_le : W ≤ normAttainingSubmodule (A i0) :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr <| by
            rw [SetLike.mem_coe, mem_normAttainingSubmodule_iff, hA_norm i0, hu₀_norm, mul_one]
            exact hu₀_att)
        have hZ_act : ∀ x : EuclideanSpace 𝕜 (Fin n),
            Matrix.toEuclideanLin Z x = Matrix.toEuclideanLin (A i0) (W.starProjection x) := by
          intro x
          let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
          change T (A i0 * P) x = T (A i0) (W.starProjection x)
          dsimp [Z, P]; rw [map_mul]; simp [T]
        have hZ_vec_norm : ∀ x : EuclideanSpace 𝕜 (Fin n),
            ‖Matrix.toEuclideanLin Z x‖ = ‖W.starProjection x‖ := fun x ↦ by
          rw [hZ_act]
          have hmem : W.starProjection x ∈ normAttainingSubmodule (A i0) :=
            hW_le (Submodule.starProjection_apply_mem W x)
          rw [mem_normAttainingSubmodule_iff.mp hmem, hA_norm i0, one_mul]
        have hZ_norm : ‖Z‖ = 1 := by
          refine le_antisymm ?_ ?_
          · rw [Matrix.l2_opNorm_def]
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
            change ‖Matrix.toEuclideanLin Z x‖ ≤ 1 * ‖x‖
            rw [one_mul, hZ_vec_norm]
            have horth : ⟪W.starProjection x, x - W.starProjection x⟫_𝕜 = 0 :=
              Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem W x)
                (Submodule.sub_starProjection_mem_orthogonal x)
            have hpyth : ‖x‖ ^ 2 = ‖W.starProjection x‖ ^ 2 + ‖x - W.starProjection x‖ ^ 2 := by
              conv_lhs => rw [show x = W.starProjection x + (x - W.starProjection x) by abel]
              rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
              (by linarith [sq_nonneg ‖x - W.starProjection x‖])
          · have huW : u₀ ∈ W := Submodule.mem_span_singleton_self u₀
            have h1 : ‖Matrix.toEuclideanLin Z u₀‖ = 1 := by
              rw [hZ_vec_norm, Submodule.starProjection_eq_self_iff.mpr huW, hu₀_norm]
            have h2 : ‖Matrix.toEuclideanLin Z u₀‖ ≤ ‖Z‖ * ‖u₀‖ := by
              simpa [Matrix.l2_opNorm_def] using
                (Matrix.toEuclideanLin Z).toContinuousLinearMap.le_opNorm u₀
            rwa [h1, hu₀_norm, mul_one] at h2
        have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
        have hZ_M0 : normAttainingSubmodule Z = W := by
          ext x
          rw [mem_normAttainingSubmodule_iff, hZ_norm, one_mul, hZ_vec_norm]
          constructor
          · intro hEq
            have horth : ⟪W.starProjection x, x - W.starProjection x⟫_𝕜 = 0 :=
              Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem W x)
                (Submodule.sub_starProjection_mem_orthogonal x)
            have hpyth : ‖x‖ ^ 2 = ‖W.starProjection x‖ ^ 2 + ‖x - W.starProjection x‖ ^ 2 := by
              conv_lhs => rw [show x = W.starProjection x + (x - W.starProjection x) by abel]
              rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
            rw [hEq] at hpyth
            have hsub0 : x - W.starProjection x = 0 :=
              norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
            rw [sub_eq_zero.mp hsub0]
            exact Submodule.starProjection_apply_mem W x
          · intro hxW
            rw [Submodule.starProjection_eq_self_iff.mpr hxW]
        have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
        have hW_fr : Module.finrank 𝕜 W = 1 := finrank_span_singleton hu₀_ne
        have hss_0 : (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A i0) := by
          rw [hss_iff hZ_ne (hA_ne i0)]
          refine ⟨lt_of_le_of_ne (hZ_M0 ▸ hW_le) fun hEq ↦ ?_, 1, one_ne_zero, fun u hu ↦ ?_⟩
          · have hfr := congrArg (fun S : Submodule 𝕜 _ ↦ Module.finrank 𝕜 S) hEq
            rw [hZ_M0, hW_fr] at hfr
            exact hbot.ne hfr
          · have huW : u ∈ W := by rwa [← SetLike.mem_coe, ← hZ_M0, coe_normAttainingSubmodule]
            rw [one_smul, hZ_act, Submodule.starProjection_eq_self_iff.mpr huW]
        have : NeZero m := ⟨hm_pos.ne'⟩
        refine ⟨Z, hZ_ne, fun i ↦ Or.inr ?_⟩
        rw [← hA_out i]
        rcases eq_or_lt_of_le (Fin.zero_le i) with hEq | hlt
        · have hi : i = i0 := Fin.ext (congrArg Fin.val hEq.symm)
          rwa [hi]
        · exact ssubset_trans hss_0 (by rw [hA_out i0, hA_out i]; exact hmono i0 i hlt)
      · have hd0_eq : d ⟨0, hm_pos⟩ = 1 := le_antisymm (not_lt.mp hbot) (hd_pos ⟨0, hm_pos⟩)
        have hdlast_eq : d last = n := le_antisymm (hd_le last) (not_lt.mp htop)
        obtain ⟨k, hk, hgap⟩ := exists_gap_of_strictMono_lt hm_pos hmn hd_mono hd0_eq hdlast_eq
        let j₁ : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
        let j₂ : Fin m := ⟨k + 1, hk⟩
        have hss12 : (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j₁) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j₂) := by
          rw [hA_out j₁, hA_out j₂]
          exact hmono j₁ j₂ (Nat.lt_succ_self k)
        obtain ⟨hM_lt, α, hα, hprop⟩ := (hss_iff (hA_ne j₁) (hA_ne j₂)).mp hss12
        obtain ⟨x, hx₂, hx₁⟩ : ∃ x ∈ normAttainingSubmodule (A j₂),
            x ∉ normAttainingSubmodule (A j₁) := by
          by_contra hall
          push Not at hall
          exact hM_lt.not_ge hall
        let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
          normAttainingSubmodule (A j₁) ⊔ Submodule.span 𝕜 {x}
        have hW_le₂ : W ≤ normAttainingSubmodule (A j₂) :=
          sup_le hM_lt.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx₂))
        have h₁_lt_W : normAttainingSubmodule (A j₁) < W :=
          lt_of_le_of_ne le_sup_left fun hEq ↦
            hx₁ (hEq.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
        have hx_ne : x ≠ 0 := fun h0 ↦ hx₁ (h0 ▸ (normAttainingSubmodule (A j₁)).zero_mem)
        have hW_lt_₂ : W < normAttainingSubmodule (A j₂) := by
          refine lt_of_le_of_ne hW_le₂ fun hEq ↦ ?_
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq
            (normAttainingSubmodule (A j₁)) (Submodule.span 𝕜 {x})
          have h2 : Module.finrank 𝕜 (Submodule.span 𝕜 {x}) = 1 := finrank_span_singleton hx_ne
          have hEq' : Module.finrank 𝕜 ↥(normAttainingSubmodule (A j₁) ⊔ Submodule.span 𝕜 {x}) =
              Module.finrank 𝕜 ↥(normAttainingSubmodule (A j₂)) :=
            congrArg (fun S : Submodule 𝕜 _ ↦ Module.finrank 𝕜 S) hEq
          have hgap' : Module.finrank 𝕜 (normAttainingSubmodule (A j₁)) + 1 <
              Module.finrank 𝕜 (normAttainingSubmodule (A j₂)) := hgap
          omega
        let P : Matrix (Fin n) (Fin n) 𝕜 :=
          (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)).symm W.starProjection
        let Z : Matrix (Fin n) (Fin n) 𝕜 := A j₂ * P
        have hZ_act : ∀ u : EuclideanSpace 𝕜 (Fin n),
            Matrix.toEuclideanLin Z u = Matrix.toEuclideanLin (A j₂) (W.starProjection u) := by
          intro u
          let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := Fin n)
          change T (A j₂ * P) u = T (A j₂) (W.starProjection u)
          dsimp [Z, P]; rw [map_mul]; simp [T]
        have hZ_vec_norm : ∀ u : EuclideanSpace 𝕜 (Fin n),
            ‖Matrix.toEuclideanLin Z u‖ = ‖W.starProjection u‖ := fun u ↦ by
          rw [hZ_act]
          have hmem : W.starProjection u ∈ normAttainingSubmodule (A j₂) :=
            hW_le₂ (Submodule.starProjection_apply_mem W u)
          rw [mem_normAttainingSubmodule_iff.mp hmem, hA_norm j₂, one_mul]
        have hZ_norm : ‖Z‖ = 1 := by
          refine le_antisymm ?_ ?_
          · rw [Matrix.l2_opNorm_def]
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
            change ‖Matrix.toEuclideanLin Z u‖ ≤ 1 * ‖u‖
            rw [one_mul, hZ_vec_norm]
            have horth : ⟪W.starProjection u, u - W.starProjection u⟫_𝕜 = 0 :=
              Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem W u)
                (Submodule.sub_starProjection_mem_orthogonal u)
            have hpyth : ‖u‖ ^ 2 = ‖W.starProjection u‖ ^ 2 + ‖u - W.starProjection u‖ ^ 2 := by
              conv_lhs => rw [show u = W.starProjection u + (u - W.starProjection u) by abel]
              rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
              (by linarith [sq_nonneg ‖u - W.starProjection u‖])
          · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
            let u : EuclideanSpace 𝕜 (Fin n) := (‖x‖⁻¹ : ℝ) • x
            have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hxp.ne']
            have huW : u ∈ W := by
              have hu_eq : u = ((‖x‖⁻¹ : ℝ) : 𝕜) • x :=
                PiLp.ext fun r ↦ RCLike.real_smul_eq_coe_smul (K := 𝕜) ‖x‖⁻¹ (x.ofLp r)
              rw [hu_eq]
              exact Submodule.smul_mem W _
                (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
            have h1 : ‖Matrix.toEuclideanLin Z u‖ = 1 := by
              rw [hZ_vec_norm, Submodule.starProjection_eq_self_iff.mpr huW, hu_norm]
            have h2 : ‖Matrix.toEuclideanLin Z u‖ ≤ ‖Z‖ * ‖u‖ := by
              simpa [Matrix.l2_opNorm_def] using
                (Matrix.toEuclideanLin Z).toContinuousLinearMap.le_opNorm u
            rwa [h1, hu_norm, mul_one] at h2
        have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
        have hZ_M0 : normAttainingSubmodule Z = W := by
          ext u
          rw [mem_normAttainingSubmodule_iff, hZ_norm, one_mul, hZ_vec_norm]
          constructor
          · intro hEq
            have horth : ⟪W.starProjection u, u - W.starProjection u⟫_𝕜 = 0 :=
              Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem W u)
                (Submodule.sub_starProjection_mem_orthogonal u)
            have hpyth : ‖u‖ ^ 2 = ‖W.starProjection u‖ ^ 2 + ‖u - W.starProjection u‖ ^ 2 := by
              conv_lhs => rw [show u = W.starProjection u + (u - W.starProjection u) by abel]
              rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]
            rw [hEq] at hpyth
            have hsub0 : u - W.starProjection u = 0 :=
              norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
            rw [sub_eq_zero.mp hsub0]
            exact Submodule.starProjection_apply_mem W u
          · intro huW
            rw [Submodule.starProjection_eq_self_iff.mpr huW]
        have hss_j₁_Z : (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j₁) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Z := by
          rw [hss_iff (hA_ne j₁) hZ_ne]
          refine ⟨hZ_M0 ▸ h₁_lt_W, α, hα, fun u hu ↦ ?_⟩
          have huW : u ∈ W :=
            Submodule.mem_sup_left (by rwa [← SetLike.mem_coe, coe_normAttainingSubmodule])
          rw [hZ_act, Submodule.starProjection_eq_self_iff.mpr huW]
          exact hprop u hu
        have hss_Z_j₂ : (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (A j₂) := by
          rw [hss_iff hZ_ne (hA_ne j₂)]
          refine ⟨hZ_M0 ▸ hW_lt_₂, 1, one_ne_zero, fun u hu ↦ ?_⟩
          have huW : u ∈ W := by rwa [← SetLike.mem_coe, ← hZ_M0, coe_normAttainingSubmodule]
          rw [one_smul, hZ_act, Submodule.starProjection_eq_self_iff.mpr huW]
        refine ⟨Z, hZ_ne, fun i ↦ ?_⟩
        rw [← hA_out i]
        by_cases hi : i.1 ≤ k
        · left
          rcases eq_or_lt_of_le hi with hEq | hlt
          · have hij : i = j₁ := Fin.ext hEq
            rwa [hij]
          · exact ssubset_trans
              (by rw [hA_out i, hA_out j₁]; exact hmono i j₁ (Fin.mk_lt_mk.mpr hlt)) hss_j₁_Z
        · right
          have hk1 : k + 1 ≤ i.1 := by omega
          rcases eq_or_lt_of_le hk1 with hEq | hlt
          · have hij : i = j₂ := Fin.ext hEq.symm
            rwa [hij]
          · exact ssubset_trans hss_Z_j₂
              (by rw [hA_out j₂, hA_out i]; exact hmono j₂ i (Fin.mk_lt_mk.mpr hlt))

end RCLikeEnlarger

private theorem exists_strict_enlarger_quat {n m : ℕ} [NeZero n]
    (hmn : m < n) (g : Fin m → Matrix (Fin n) (Fin n) ℍ[ℝ]) (hg : ∀ i, g i ≠ 0)
    (hmono : ∀ i j : Fin m, i < j →
      (open scoped Matrix.Norms.QuatL2Operator in
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g j))) :
    ∃ Z : Matrix (Fin n) (Fin n) ℍ[ℝ], Z ≠ 0 ∧ ∀ i : Fin m,
      (open scoped Matrix.Norms.QuatL2Operator in
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g i)) := by
  open scoped Matrix.Norms.QuatL2Operator in
  have := finiteDimensional_quatPiLp_right n
  have hss_iff : ∀ {X Y : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hX : X ≠ 0) (hY : Y ≠ 0),
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet X ⊂
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Y ↔
      quatNormAttainingRightSubmodule X < quatNormAttainingRightSubmodule Y ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ u ∈ quatNormAttainingSet X,
          X *ᵥ u.ofLp = α • (Y *ᵥ u.ofLp) := by
    intro X Y hX hY
    constructor
    · intro hss
      obtain ⟨_, α, hα, hprop⟩ := (lemma_3_3_quat_spatial hX hY).mp hss.subset
      exact ⟨ssubset_quatNormAttainingRightSubmodule hX hY hss, α, hα, hprop⟩
    · rintro ⟨hlt, α, hα, hprop⟩
      have hsub : quatNormAttainingSet X ⊆ quatNormAttainingSet Y := by
        rw [← coe_quatNormAttainingRightSubmodule, ← coe_quatNormAttainingRightSubmodule]
        exact hlt.le
      refine Set.ssubset_iff_subset_ne.mpr ⟨(lemma_3_3_quat_spatial hX hY).mpr
        ⟨hsub, α, hα, hprop⟩, fun hEq ↦ hlt.ne (SetLike.coe_injective ?_)⟩
      rw [coe_quatNormAttainingRightSubmodule, coe_quatNormAttainingRightSubmodule]
      exact ((corollary_3_4_quat_spatial hX hY).mp hEq).1
  have hproj_svd : ∀ (M : Matrix (Fin n) (Fin n) ℍ[ℝ]), ‖M‖ = 1 →
      ∃ P : Matrix (Fin n) (Fin n) ℍ[ℝ], Pᴴ = P ∧ P * P = P ∧
        (∀ x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
          WithLp.toLp 2 (P *ᵥ x.ofLp) ∈ quatNormAttainingRightSubmodule M) ∧
        (∀ x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
          x ∈ quatNormAttainingRightSubmodule M ↔ P *ᵥ x.ofLp = x.ofLp) := by
    intro M hM_norm
    obtain ⟨U, V, s, _, hs, hM⟩ :=
      Matrix.exists_unitary_mul_diagonal_mul_conjTranspose_unitary_quaternion M
    let ind : Fin n → ℝ := fun r ↦ if s r = 1 then 1 else 0
    let D : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.diagonal fun r ↦ (ind r : ℍ[ℝ])
    let P : Matrix (Fin n) (Fin n) ℍ[ℝ] := V.1 * D * V.1ᴴ
    have hD_herm : Dᴴ = D := Matrix.ext fun r c ↦ by
      by_cases hrc : r = c <;> simp [D, hrc, eq_comm]
    have hD_idem : D * D = D := Matrix.ext fun r c ↦ by
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hrc
      · subst hrc; simp only [ind]; split_ifs <;> simp
      · rfl
    have hP_herm : Pᴴ = P := by
      simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
        Matrix.mul_assoc]
    have hVstarV : V.1ᴴ * V.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
    have hVVstar : V.1 * V.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.2
    have hP_idem : P * P = P := by
      calc P * P = V.1 * D * (V.1ᴴ * V.1) * D * V.1ᴴ := by simp only [P, Matrix.mul_assoc]
        _ = P := by rw [hVstarV, Matrix.mul_one, Matrix.mul_assoc V.1 D D, hD_idem]
    have hmem_iff : ∀ x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
        x ∈ quatNormAttainingRightSubmodule M ↔ P *ᵥ x.ofLp = x.ofLp := by
      intro x
      rw [← SetLike.mem_coe, coe_quatNormAttainingRightSubmodule,
        mem_quatNormAttainingSet_iff_svd hs hM x, hM_norm]
      have hcoord : ∀ r : Fin n, star (V.1.col r) ⬝ᵥ x.ofLp = (V.1ᴴ *ᵥ x.ofLp) r := fun r ↦ by
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]
      constructor
      · intro hzero
        have hDvec : D *ᵥ (V.1ᴴ *ᵥ x.ofLp) = V.1ᴴ *ᵥ x.ofLp := by
          funext r
          rw [Matrix.mulVec_diagonal]
          simp only [ind]
          split_ifs with hsr
          · simp
          · have hr0 : (V.1ᴴ *ᵥ x.ofLp) r = 0 := (hcoord r).symm.trans (hzero r hsr)
            simp [hr0]
        simp only [P, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hDvec]
        rw [Matrix.mulVec_mulVec, hVVstar, Matrix.one_mulVec]
      · intro hPx r hsr
        rw [hcoord r]
        have h1 : (V.1ᴴ *ᵥ (P *ᵥ x.ofLp)) r = (V.1ᴴ *ᵥ x.ofLp) r := by rw [hPx]
        have h2 : V.1ᴴ *ᵥ (P *ᵥ x.ofLp) = D *ᵥ (V.1ᴴ *ᵥ x.ofLp) := by
          simp only [P, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hVstarV, Matrix.one_mul]
        rw [h2, Matrix.mulVec_diagonal] at h1
        simp [ind, hsr] at h1
        exact h1.symm
    refine ⟨P, hP_herm, hP_idem, fun x ↦ (hmem_iff _).mpr ?_, hmem_iff⟩
    change P *ᵥ (P *ᵥ x.ofLp) = P *ᵥ x.ofLp
    rw [Matrix.mulVec_mulVec, hP_idem]
  have hpyth_proj : ∀ {P : Matrix (Fin n) (Fin n) ℍ[ℝ]} (hPh : Pᴴ = P) (hPi : P * P = P)
      (x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]),
      ‖x‖ ^ 2 = ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 +
        ‖x - WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 := by
    intro P hPh hPi x
    let px : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := WithLp.toLp 2 (P *ᵥ x.ofLp)
    have horth : ⟪px, x - px⟫_ℝ = 0 := by
      rw [← Matrix.re_star_dotProduct_eq_inner]
      have hdot : star px.ofLp ⬝ᵥ (x - px).ofLp = 0 := by
        change star (P *ᵥ x.ofLp) ⬝ᵥ (x.ofLp - P *ᵥ x.ofLp) = 0
        rw [dotProduct_sub, Matrix.star_mulVec, hPh, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hPi, sub_self]
      rw [hdot]; rfl
    conv_lhs => rw [show x = px + (x - px) by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hunit_dot : ∀ {u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]}, ‖u‖ = 1 →
      star u.ofLp ⬝ᵥ u.ofLp = 1 := fun {u} hu ↦ by
    have hsum_coe : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ),
        ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [ha, ih]
    have h1 : star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [PiLp.norm_sq_eq_of_L2, hsum_coe]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
    rw [h1, hu, one_pow, Quaternion.coe_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨1, one_ne_zero, fun i ↦ i.elim0⟩
  · let A : Fin m → Matrix (Fin n) (Fin n) ℍ[ℝ] := fun i ↦ (‖g i‖⁻¹ : ℝ) • g i
    have hA_norm : ∀ i, ‖A i‖ = 1 := fun i ↦ by
      have hpos : 0 < ‖g i‖ := norm_pos_iff.mpr (hg i)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hA_ne : ∀ i, A i ≠ 0 := fun i h0 ↦ by
      have := hA_norm i; rw [h0, norm_zero] at this; exact zero_ne_one this
    have hA_out : ∀ i, (NormedSpace.spatialOrthoDigraph ℝ
        (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A i) =
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g i) := by
      intro i
      have hpos : 0 < ‖g i‖ := norm_pos_iff.mpr (hg i)
      ext B
      simp only [A, Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
        NormedSpace.isBirkhoffOrthogonal_smul_left_iff (inv_ne_zero hpos.ne')]
    let d : Fin m → ℕ := fun i ↦ Module.finrank ℍ[ℝ]ᵐᵒᵖ (quatNormAttainingRightSubmodule (A i))
    have hd_mono : StrictMono d := fun i j hij ↦ by
      have hss := hmono i j hij
      rw [← hA_out i, ← hA_out j, hss_iff (hA_ne i) (hA_ne j)] at hss
      exact Submodule.finrank_lt_finrank_of_lt hss.1
    have hd_pos : ∀ i, 1 ≤ d i := fun _ ↦ finrank_quatNormAttainingRightSubmodule_pos
    have hd_le : ∀ i, d i ≤ n := fun i ↦
      (Submodule.finrank_le _).trans_eq (finrank_quatPiLp_right n)
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
    by_cases htop : d last < n
    · obtain ⟨U, V, s, _, hs, hSVD⟩ :=
        Matrix.exists_unitary_mul_diagonal_mul_conjTranspose_unitary_quaternion (A last)
      let Z : Matrix (Fin n) (Fin n) ℍ[ℝ] := U.1 * V.1ᴴ
      have hZ_unit : Z ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
        Submonoid.mul_mem _ U.2 (Unitary.star_mem V.2)
      have hZ_norm : ‖Z‖ = 1 := Matrix.quatL2OpNorm_unitary_eq_one ⟨Z, hZ_unit⟩
      have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
      have hZ_M0 : quatNormAttainingRightSubmodule Z = ⊤ :=
        (isNonzeroScalarUnitary_quat_iff_quatNormAttainingRightSubmodule_eq_top hZ_ne).mp
          (isNonzeroScalarUnitary_iff.mpr ⟨1, ⟨Z, hZ_unit⟩, one_ne_zero, (one_smul _ _).symm⟩)
      have hZ_eq_on : ∀ u ∈ quatNormAttainingSet (A last),
          A last *ᵥ u.ofLp = Z *ᵥ u.ofLp := by
        intro u hu
        have hzero := (mem_quatNormAttainingSet_iff_svd hs hSVD u).mp hu
        rw [hA_norm last] at hzero
        have hdiag : Matrix.diagonal (fun r ↦ (s r : ℍ[ℝ])) *ᵥ (V.1ᴴ *ᵥ u.ofLp) =
            V.1ᴴ *ᵥ u.ofLp := by
          funext r
          rw [Matrix.mulVec_diagonal]
          by_cases hsr : s r = 1
          · simp [hsr]
          · have hr0 : (V.1ᴴ *ᵥ u.ofLp) r = 0 := by
              simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply] using
                hzero r hsr
            simp [hr0]
        rw [hSVD, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
        simp [Z, Matrix.mulVec_mulVec]
      have hss_last : (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A last) ⊂
        (NormedSpace.spatialOrthoDigraph ℝ
          (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Z := by
        rw [hss_iff (hA_ne last) hZ_ne]
        refine ⟨lt_of_le_of_ne (hZ_M0 ▸ le_top) fun hEq ↦ ?_, 1, one_ne_zero, fun u hu ↦ ?_⟩
        · have hfr := congrArg (fun S : Submodule ℍ[ℝ]ᵐᵒᵖ _ ↦ Module.finrank ℍ[ℝ]ᵐᵒᵖ S) hEq
          rw [hZ_M0, finrank_top, finrank_quatPiLp_right] at hfr
          exact htop.ne hfr
        · rw [one_smul]; exact hZ_eq_on u hu
      refine ⟨Z, hZ_ne, fun i ↦ Or.inl ?_⟩
      rw [← hA_out i]
      rcases eq_or_lt_of_le (show i ≤ last from Nat.le_pred_of_lt i.2) with rfl | hlt
      · exact hss_last
      · exact ssubset_trans (by rw [hA_out i, hA_out last]; exact hmono i last hlt) hss_last
    · by_cases hbot : 1 < d ⟨0, hm_pos⟩
      · let i0 : Fin m := ⟨0, hm_pos⟩
        obtain ⟨u₀, hu₀_norm, hu₀_att⟩ := Matrix.exists_norm_mulVec_eq_quatL2OpNorm (A i0)
        rw [hA_norm i0] at hu₀_att
        let P : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.vecMulVec u₀.ofLp (star u₀.ofLp)
        let Z : Matrix (Fin n) (Fin n) ℍ[ℝ] := A i0 * P
        have hu₀u₀ : star u₀.ofLp ⬝ᵥ u₀.ofLp = 1 := hunit_dot hu₀_norm
        have hP_herm : Pᴴ = P := Matrix.ext fun r c ↦ by
          simp [P, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul]
        have hP_mulVec : ∀ x : Fin n → ℍ[ℝ],
            P *ᵥ x = fun r ↦ u₀.ofLp r * (star u₀.ofLp ⬝ᵥ x) := fun x ↦ by
          funext r
          simp only [P, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
            Finset.mul_sum, mul_assoc]
        have hP_idem : P * P = P := Matrix.ext fun r c ↦ by
          have h := congrFun (hP_mulVec (P *ᵥ Pi.single c 1)) r
          rw [Matrix.mulVec_mulVec] at h
          have hcol : ∀ M : Matrix (Fin n) (Fin n) ℍ[ℝ], (M *ᵥ Pi.single c 1) r = M r c :=
            fun M ↦ by simp [Matrix.mulVec_single]
          rw [hcol (P * P)] at h
          have hPc : P *ᵥ Pi.single c 1 = fun k ↦ u₀.ofLp k * star (u₀.ofLp c) := by
            rw [hP_mulVec]; funext k; simp [dotProduct, Pi.single_apply]
          rw [hPc] at h
          have hdot : (star u₀.ofLp ⬝ᵥ fun k ↦ u₀.ofLp k * star (u₀.ofLp c)) =
              star (u₀.ofLp c) := by
            have : (star u₀.ofLp ⬝ᵥ fun k ↦ u₀.ofLp k * star (u₀.ofLp c)) =
                (star u₀.ofLp ⬝ᵥ u₀.ofLp) * star (u₀.ofLp c) := by
              simp [dotProduct, Finset.sum_mul, mul_assoc]
            rw [this, hu₀u₀, one_mul]
          rw [h, hdot]; rfl
        let W : Submodule ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
          Submodule.span ℍ[ℝ]ᵐᵒᵖ {u₀}
        have hu₀_mem_M : u₀ ∈ quatNormAttainingRightSubmodule (A i0) := by
          rw [mem_quatNormAttainingRightSubmodule_iff, hA_norm i0, hu₀_norm, mul_one]
          exact hu₀_att
        have hW_le : W ≤ quatNormAttainingRightSubmodule (A i0) :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_mem_M)
        have hPx_mem_W : ∀ x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
            WithLp.toLp 2 (P *ᵥ x.ofLp) ∈ W := fun x ↦ by
          have : WithLp.toLp 2 (P *ᵥ x.ofLp) =
              MulOpposite.op (star u₀.ofLp ⬝ᵥ x.ofLp) • u₀ :=
            PiLp.ext fun r ↦ by change (P *ᵥ x.ofLp) r = u₀.ofLp r * _; rw [hP_mulVec]; rfl
          rw [this]
          exact Submodule.smul_mem W _ (Submodule.mem_span_singleton_self u₀)
        have hZ_vec_norm : ∀ x : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
            ‖WithLp.toLp 2 (Z *ᵥ x.ofLp)‖ = ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ := fun x ↦ by
          have hmem : WithLp.toLp 2 (P *ᵥ x.ofLp) ∈ quatNormAttainingRightSubmodule (A i0) :=
            hW_le (hPx_mem_W x)
          have h1 := (mem_quatNormAttainingRightSubmodule_iff (A := A i0)).mp hmem
          rw [hA_norm i0, one_mul] at h1
          simpa [Z, Matrix.mulVec_mulVec] using h1
        have hZ_norm : ‖Z‖ = 1 := by
          refine le_antisymm ?_ ?_
          · rw [Matrix.quatL2OpNorm_le_iff Z zero_le_one]
            intro x hx
            rw [hZ_vec_norm]
            have hpy := hpyth_proj hP_herm hP_idem x
            rw [hx, one_pow] at hpy
            exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
              (by linarith [sq_nonneg ‖x - WithLp.toLp 2 (P *ᵥ x.ofLp)‖])
          · have hPu₀ : P *ᵥ u₀.ofLp = u₀.ofLp := by rw [hP_mulVec, hu₀u₀]; simp
            have h1 : ‖WithLp.toLp 2 (Z *ᵥ u₀.ofLp)‖ = 1 := by
              rw [hZ_vec_norm]; simpa [hPu₀] using hu₀_norm
            have h2 := Matrix.quatL2OpNorm_mulVec Z u₀
            rwa [h1, hu₀_norm, mul_one] at h2
        have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
        have hZ_M0 : quatNormAttainingRightSubmodule Z = W := by
          ext x
          rw [mem_quatNormAttainingRightSubmodule_iff, hZ_norm, one_mul, hZ_vec_norm]
          constructor
          · intro hEq
            have hpy := hpyth_proj hP_herm hP_idem x
            rw [hEq] at hpy
            have h0 : x - WithLp.toLp 2 (P *ᵥ x.ofLp) = 0 :=
              norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
            rw [sub_eq_zero.mp h0]
            exact hPx_mem_W x
          · intro hxW
            obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hxW
            have hPsmul : P *ᵥ (MulOpposite.op (MulOpposite.unop q) • u₀).ofLp =
                (MulOpposite.op (MulOpposite.unop q) • u₀).ofLp := by
              rw [hP_mulVec]
              have hdot : (star u₀.ofLp ⬝ᵥ fun r ↦ u₀.ofLp r * MulOpposite.unop q) =
                  MulOpposite.unop q := by
                have : (star u₀.ofLp ⬝ᵥ fun r ↦ u₀.ofLp r * MulOpposite.unop q) =
                    (star u₀.ofLp ⬝ᵥ u₀.ofLp) * MulOpposite.unop q := by
                  simp [dotProduct, Finset.sum_mul, mul_assoc]
                rw [this, hu₀u₀, one_mul]
              funext r
              change u₀.ofLp r * (star u₀.ofLp ⬝ᵥ fun k ↦ u₀.ofLp k * MulOpposite.unop q) =
                u₀.ofLp r * MulOpposite.unop q
              rw [hdot]
            simp only [MulOpposite.op_unop] at hPsmul
            rw [hPsmul, WithLp.toLp_ofLp]
        have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hu₀_norm; exact zero_ne_one hu₀_norm
        have hW_fr : Module.finrank ℍ[ℝ]ᵐᵒᵖ W = 1 := finrank_span_singleton hu₀_ne
        have hss_0 : (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A i0) := by
          rw [hss_iff hZ_ne (hA_ne i0)]
          refine ⟨lt_of_le_of_ne (hZ_M0 ▸ hW_le) fun hEq ↦ ?_, 1, one_ne_zero, fun u hu ↦ ?_⟩
          · have hfr := congrArg (fun S : Submodule ℍ[ℝ]ᵐᵒᵖ _ ↦ Module.finrank ℍ[ℝ]ᵐᵒᵖ S) hEq
            rw [hZ_M0, hW_fr] at hfr
            exact hbot.ne hfr
          · have huW : u ∈ W := by
              rwa [← SetLike.mem_coe, ← hZ_M0, coe_quatNormAttainingRightSubmodule]
            have hPu : P *ᵥ u.ofLp = u.ofLp := by
              obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp huW
              rw [hP_mulVec]
              have hdot : (star u₀.ofLp ⬝ᵥ fun r ↦ u₀.ofLp r * MulOpposite.unop q) =
                  MulOpposite.unop q := by
                have : (star u₀.ofLp ⬝ᵥ fun r ↦ u₀.ofLp r * MulOpposite.unop q) =
                    (star u₀.ofLp ⬝ᵥ u₀.ofLp) * MulOpposite.unop q := by
                  simp [dotProduct, Finset.sum_mul, mul_assoc]
                rw [this, hu₀u₀, one_mul]
              funext r
              change u₀.ofLp r * (star u₀.ofLp ⬝ᵥ fun k ↦ u₀.ofLp k * MulOpposite.unop q) =
                u₀.ofLp r * MulOpposite.unop q
              rw [hdot]
            rw [one_smul]
            change (A i0 * P) *ᵥ u.ofLp = A i0 *ᵥ u.ofLp
            rw [← Matrix.mulVec_mulVec, hPu]
        have : NeZero m := ⟨hm_pos.ne'⟩
        refine ⟨Z, hZ_ne, fun i ↦ Or.inr ?_⟩
        rw [← hA_out i]
        rcases eq_or_lt_of_le (Fin.zero_le i) with hEq | hlt
        · have hi : i = i0 := Fin.ext (congrArg Fin.val hEq.symm)
          rwa [hi]
        · exact ssubset_trans hss_0 (by rw [hA_out i0, hA_out i]; exact hmono i0 i hlt)
      · have hd0_eq : d ⟨0, hm_pos⟩ = 1 := le_antisymm (not_lt.mp hbot) (hd_pos ⟨0, hm_pos⟩)
        have hdlast_eq : d last = n := le_antisymm (hd_le last) (not_lt.mp htop)
        obtain ⟨k, hk, hgap⟩ := exists_gap_of_strictMono_lt hm_pos hmn hd_mono hd0_eq hdlast_eq
        let j₁ : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩
        let j₂ : Fin m := ⟨k + 1, hk⟩
        have hss12 : (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A j₁) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A j₂) := by
          rw [hA_out j₁, hA_out j₂]; exact hmono j₁ j₂ (Nat.lt_succ_self k)
        obtain ⟨hM_lt, α, hα, hprop⟩ := (hss_iff (hA_ne j₁) (hA_ne j₂)).mp hss12
        obtain ⟨P₁, hP₁_herm, hP₁_idem, hP₁_mem, hP₁_iff⟩ := hproj_svd (A j₁) (hA_norm j₁)
        obtain ⟨x, hx₂, hx₁⟩ : ∃ x ∈ quatNormAttainingRightSubmodule (A j₂),
            x ∉ quatNormAttainingRightSubmodule (A j₁) := by
          by_contra hall; push Not at hall; exact hM_lt.not_ge hall
        let y : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := x - WithLp.toLp 2 (P₁ *ᵥ x.ofLp)
        have hy_ne : y ≠ 0 := fun h0 ↦
          hx₁ ((hP₁_iff x).mpr (by
            funext r
            exact (sub_eq_zero.mp (congrArg (fun v : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] ↦ v r) h0)).symm))
        have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
        let w : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] := (‖y‖⁻¹ : ℝ) • y
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyp), inv_mul_cancel₀ hyp.ne']
        have hP₁y : P₁ *ᵥ y.ofLp = 0 := by
          change P₁ *ᵥ (x.ofLp - P₁ *ᵥ x.ofLp) = 0
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP₁_idem, sub_self]
        have hP₁w : P₁ *ᵥ w.ofLp = 0 := by
          have : P₁ *ᵥ (‖y‖⁻¹ • y.ofLp) = ‖y‖⁻¹ • (P₁ *ᵥ y.ofLp) := by
            funext r; simp [Matrix.mulVec, dotProduct, Finset.smul_sum]
          change P₁ *ᵥ (‖y‖⁻¹ • y.ofLp) = 0
          rw [this, hP₁y, smul_zero]
        have hw_mem₂ : w ∈ quatNormAttainingRightSubmodule (A j₂) := by
          have hy_mem₂ : y ∈ quatNormAttainingRightSubmodule (A j₂) :=
            Submodule.sub_mem _ hx₂ (hM_lt.le (hP₁_mem x))
          have hw_eq : w = MulOpposite.op ((‖y‖⁻¹ : ℝ) : ℍ[ℝ]) • y :=
            PiLp.ext fun r ↦ by
              change (‖y‖⁻¹ : ℝ) • y.ofLp r = y.ofLp r * ((‖y‖⁻¹ : ℝ) : ℍ[ℝ])
              ext <;> simp [-Quaternion.coe_inv, mul_comm]
          rw [hw_eq]
          exact Submodule.smul_mem _ _ hy_mem₂
        have hww : star w.ofLp ⬝ᵥ w.ofLp = 1 := hunit_dot hw_norm
        let Q : Matrix (Fin n) (Fin n) ℍ[ℝ] := Matrix.vecMulVec w.ofLp (star w.ofLp)
        have hQ_herm : Qᴴ = Q := Matrix.ext fun r c ↦ by
          simp [Q, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul]
        have hQ_mulVec : ∀ v : Fin n → ℍ[ℝ], Q *ᵥ v = fun r ↦ w.ofLp r * (star w.ofLp ⬝ᵥ v) :=
          fun v ↦ by
            funext r
            simp only [Q, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
              Finset.mul_sum, mul_assoc]
        have hP₁Q : P₁ * Q = 0 := Matrix.ext fun r c ↦ by
          have hcol : ((P₁ * Q) *ᵥ Pi.single c 1) r = (P₁ * Q) r c := by simp [Matrix.mulVec_single]
          rw [← hcol, ← Matrix.mulVec_mulVec]
          have hQc : Q *ᵥ Pi.single c 1 = fun l ↦ w.ofLp l * star (w.ofLp c) := by
            rw [hQ_mulVec]; funext l; simp [dotProduct, Pi.single_apply]
          rw [hQc]
          have hrmul : (P₁ *ᵥ fun l ↦ w.ofLp l * star (w.ofLp c)) r =
              (P₁ *ᵥ w.ofLp) r * star (w.ofLp c) := by
            simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
          rw [hrmul, hP₁w, Pi.zero_apply, zero_mul, Matrix.zero_apply]
        have hQP₁ : Q * P₁ = 0 := by
          have := congrArg Matrix.conjTranspose hP₁Q
          simpa [Matrix.conjTranspose_mul, hP₁_herm, hQ_herm] using this
        have hQ_idem : Q * Q = Q := Matrix.ext fun r c ↦ by
          have hcol : ((Q * Q) *ᵥ Pi.single c 1) r = (Q * Q) r c := by simp [Matrix.mulVec_single]
          rw [← hcol, ← Matrix.mulVec_mulVec]
          have hQc : Q *ᵥ Pi.single c 1 = fun l ↦ w.ofLp l * star (w.ofLp c) := by
            rw [hQ_mulVec]; funext l; simp [dotProduct, Pi.single_apply]
          rw [hQc, hQ_mulVec]
          have hdot : (star w.ofLp ⬝ᵥ fun l ↦ w.ofLp l * star (w.ofLp c)) = star (w.ofLp c) := by
            have : (star w.ofLp ⬝ᵥ fun l ↦ w.ofLp l * star (w.ofLp c)) =
                (star w.ofLp ⬝ᵥ w.ofLp) * star (w.ofLp c) := by
              simp [dotProduct, Finset.sum_mul, mul_assoc]
            rw [this, hww, one_mul]
          rw [hdot]; rfl
        let P : Matrix (Fin n) (Fin n) ℍ[ℝ] := P₁ + Q
        have hP_herm : Pᴴ = P := by simp [P, Matrix.conjTranspose_add, hP₁_herm, hQ_herm]
        have hP_idem : P * P = P := by
          simp only [P, add_mul, mul_add, hP₁_idem, hP₁Q, hQP₁, hQ_idem, add_zero, zero_add]
        let W : Submodule ℍ[ℝ]ᵐᵒᵖ (PiLp 2 fun _ : Fin n ↦ ℍ[ℝ]) :=
          quatNormAttainingRightSubmodule (A j₁) ⊔ Submodule.span ℍ[ℝ]ᵐᵒᵖ {w}
        have hW_le₂ : W ≤ quatNormAttainingRightSubmodule (A j₂) :=
          sup_le hM_lt.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem₂))
        have hw_not_₁ : w ∉ quatNormAttainingRightSubmodule (A j₁) := fun hw₁ ↦ by
          have := (hP₁_iff w).mp hw₁
          rw [hP₁w] at this
          have hw0 : w = 0 := PiLp.ext fun r ↦ congrFun this.symm r
          rw [hw0, norm_zero] at hw_norm; exact zero_ne_one hw_norm
        have h₁_lt_W : quatNormAttainingRightSubmodule (A j₁) < W :=
          lt_of_le_of_ne le_sup_left fun hEq ↦
            hw_not_₁ (hEq.symm ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
        have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; exact zero_ne_one hw_norm
        have hW_lt_₂ : W < quatNormAttainingRightSubmodule (A j₂) := by
          refine lt_of_le_of_ne hW_le₂ fun hEq ↦ ?_
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq
            (quatNormAttainingRightSubmodule (A j₁)) (Submodule.span ℍ[ℝ]ᵐᵒᵖ {w})
          have h2 : Module.finrank ℍ[ℝ]ᵐᵒᵖ (Submodule.span ℍ[ℝ]ᵐᵒᵖ {w}) = 1 :=
            finrank_span_singleton hw_ne
          have hEq' :
              Module.finrank ℍ[ℝ]ᵐᵒᵖ
                ↥(quatNormAttainingRightSubmodule (A j₁) ⊔ Submodule.span ℍ[ℝ]ᵐᵒᵖ {w}) =
              Module.finrank ℍ[ℝ]ᵐᵒᵖ ↥(quatNormAttainingRightSubmodule (A j₂)) :=
            congrArg (fun S : Submodule ℍ[ℝ]ᵐᵒᵖ _ ↦ Module.finrank ℍ[ℝ]ᵐᵒᵖ S) hEq
          have hgap' : Module.finrank ℍ[ℝ]ᵐᵒᵖ (quatNormAttainingRightSubmodule (A j₁)) + 1 <
              Module.finrank ℍ[ℝ]ᵐᵒᵖ (quatNormAttainingRightSubmodule (A j₂)) := hgap
          omega
        have hP_iff_W : ∀ u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ], u ∈ W ↔ P *ᵥ u.ofLp = u.ofLp := by
          intro u
          constructor
          · intro huW
            rcases Submodule.mem_sup.mp huW with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
            obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
            have hP₁u₁ : P₁ *ᵥ u₁.ofLp = u₁.ofLp := (hP₁_iff u₁).mp hu₁
            have hQu₁ : Q *ᵥ u₁.ofLp = 0 := by
              rw [← hP₁u₁, Matrix.mulVec_mulVec, hQP₁, Matrix.zero_mulVec]
            have hP₁u₂ : P₁ *ᵥ (q • w).ofLp = 0 := by
              have : P₁ *ᵥ (fun r ↦ w.ofLp r * MulOpposite.unop q) =
                  fun r ↦ (P₁ *ᵥ w.ofLp) r * MulOpposite.unop q := by
                funext r; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
              change P₁ *ᵥ (fun r ↦ w.ofLp r * MulOpposite.unop q) = 0
              rw [this, hP₁w]; funext r; simp
            have hQu₂ : Q *ᵥ (q • w).ofLp = (q • w).ofLp := by
              rw [hQ_mulVec]
              have hdot : (star w.ofLp ⬝ᵥ fun r ↦ w.ofLp r * MulOpposite.unop q) =
                  MulOpposite.unop q := by
                have : (star w.ofLp ⬝ᵥ fun r ↦ w.ofLp r * MulOpposite.unop q) =
                    (star w.ofLp ⬝ᵥ w.ofLp) * MulOpposite.unop q := by
                  simp [dotProduct, Finset.sum_mul, mul_assoc]
                rw [this, hww, one_mul]
              funext r
              change w.ofLp r * (star w.ofLp ⬝ᵥ fun k ↦ w.ofLp k * MulOpposite.unop q) =
                w.ofLp r * MulOpposite.unop q
              rw [hdot]
            change (P₁ + Q) *ᵥ (u₁.ofLp + (q • w).ofLp) = u₁.ofLp + (q • w).ofLp
            rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, hP₁u₁, hQu₁,
              hP₁u₂, hQu₂, add_zero, zero_add]
          · intro hPu
            have h1 : WithLp.toLp 2 (P₁ *ᵥ u.ofLp) ∈ W := Submodule.mem_sup_left (hP₁_mem u)
            have h2 : WithLp.toLp 2 (Q *ᵥ u.ofLp) ∈ W := by
              have : WithLp.toLp 2 (Q *ᵥ u.ofLp) =
                  MulOpposite.op (star w.ofLp ⬝ᵥ u.ofLp) • w :=
                PiLp.ext fun r ↦ by change (Q *ᵥ u.ofLp) r = w.ofLp r * _; rw [hQ_mulVec]; rfl
              rw [this]
              exact Submodule.mem_sup_right
                (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
            have hsum : u = WithLp.toLp 2 (P₁ *ᵥ u.ofLp) + WithLp.toLp 2 (Q *ᵥ u.ofLp) :=
              PiLp.ext fun r ↦ by
                have hr := congrFun hPu r
                simpa [P, Matrix.add_mulVec] using hr.symm
            rw [hsum]
            exact W.add_mem h1 h2
        let Z : Matrix (Fin n) (Fin n) ℍ[ℝ] := A j₂ * P
        have hZ_vec_norm : ∀ u : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ],
            ‖WithLp.toLp 2 (Z *ᵥ u.ofLp)‖ = ‖WithLp.toLp 2 (P *ᵥ u.ofLp)‖ := fun u ↦ by
          have hmemW : WithLp.toLp 2 (P *ᵥ u.ofLp) ∈ W :=
            (hP_iff_W _).mpr (by
              change P *ᵥ (P *ᵥ u.ofLp) = P *ᵥ u.ofLp
              rw [Matrix.mulVec_mulVec, hP_idem])
          have hmem₂ := hW_le₂ hmemW
          have h1 := (mem_quatNormAttainingRightSubmodule_iff (A := A j₂)).mp hmem₂
          rw [hA_norm j₂, one_mul] at h1
          simpa [Z, Matrix.mulVec_mulVec] using h1
        have hZ_norm : ‖Z‖ = 1 := by
          refine le_antisymm ?_ ?_
          · rw [Matrix.quatL2OpNorm_le_iff Z zero_le_one]
            intro u hu
            rw [hZ_vec_norm]
            have hpy := hpyth_proj hP_herm hP_idem u
            rw [hu, one_pow] at hpy
            exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
              (by linarith [sq_nonneg ‖u - WithLp.toLp 2 (P *ᵥ u.ofLp)‖])
          · have hPw : P *ᵥ w.ofLp = w.ofLp :=
              (hP_iff_W w).mp (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
            have h1 : ‖WithLp.toLp 2 (Z *ᵥ w.ofLp)‖ = 1 := by
              rw [hZ_vec_norm]; simpa [hPw] using hw_norm
            have h2 := Matrix.quatL2OpNorm_mulVec Z w
            rwa [h1, hw_norm, mul_one] at h2
        have hZ_ne : Z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hZ_norm; exact zero_ne_one hZ_norm
        have hZ_M0 : quatNormAttainingRightSubmodule Z = W := by
          ext u
          rw [mem_quatNormAttainingRightSubmodule_iff, hZ_norm, one_mul, hZ_vec_norm]
          constructor
          · intro hEq
            have hpy := hpyth_proj hP_herm hP_idem u
            rw [hEq] at hpy
            have h0 : u - WithLp.toLp 2 (P *ᵥ u.ofLp) = 0 :=
              norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
            exact (hP_iff_W u).mpr (by
              funext r
              exact (sub_eq_zero.mp (congrArg (fun v : PiLp 2 fun _ : Fin n ↦ ℍ[ℝ] ↦ v r) h0)).symm)
          · intro huW
            rw [(hP_iff_W u).mp huW, WithLp.toLp_ofLp]
        have hss_j₁_Z : (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A j₁) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Z := by
          rw [hss_iff (hA_ne j₁) hZ_ne]
          refine ⟨hZ_M0 ▸ h₁_lt_W, α, hα, fun u hu ↦ ?_⟩
          have huW : u ∈ W :=
            Submodule.mem_sup_left (by rwa [← SetLike.mem_coe, coe_quatNormAttainingRightSubmodule])
          have hPu : P *ᵥ u.ofLp = u.ofLp := (hP_iff_W u).mp huW
          simp only [Z, ← Matrix.mulVec_mulVec, hPu]
          exact hprop u hu
        have hss_Z_j₂ : (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (A j₂) := by
          rw [hss_iff hZ_ne (hA_ne j₂)]
          refine ⟨hZ_M0 ▸ hW_lt_₂, 1, one_ne_zero, fun u hu ↦ ?_⟩
          have huW : u ∈ W := by
            rwa [← SetLike.mem_coe, ← hZ_M0, coe_quatNormAttainingRightSubmodule]
          have hPu : P *ᵥ u.ofLp = u.ofLp := (hP_iff_W u).mp huW
          rw [one_smul]
          change (A j₂ * P) *ᵥ u.ofLp = A j₂ *ᵥ u.ofLp
          rw [← Matrix.mulVec_mulVec, hPu]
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

private theorem maximal_ncard_eq_of_lift_enlarger {𝔽 E V : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E]
    {D : Digraph V} {n : ℕ}
    (lift : ∀ {v : V}, ¬ D.Adj v v → E)
    (hlift_ne : ∀ {v : V} (hv : ¬ D.Adj v v), lift hv ≠ 0)
    (proj : ∀ x : E, x ≠ 0 → V)
    (hproj_loop : ∀ (x : E) (hx : x ≠ 0), ¬ D.Adj (proj x hx) (proj x hx))
    (hlift_ss : ∀ {u v : V} (hu : ¬ D.Adj u u) (hv : ¬ D.Adj v v),
      D.outNeighborSet u ⊂ D.outNeighborSet v ↔
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (lift hu) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (lift hv))
    (hproj_ss_left : ∀ {v : V} (hv : ¬ D.Adj v v) (z : E) (hz : z ≠ 0),
      (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (lift hv) ⊂
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet z →
        D.outNeighborSet v ⊂ D.outNeighborSet (proj z hz))
    (hproj_ss_right : ∀ {v : V} (hv : ¬ D.Adj v v) (z : E) (hz : z ≠ 0),
      (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet z ⊂
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (lift hv) →
        D.outNeighborSet (proj z hz) ⊂ D.outNeighborSet v)
    (hbnd_sp : ∀ (m : ℕ) (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) → m ≤ n)
    (henl_sp : ∀ (m : ℕ), m < n → ∀ (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) →
      ∃ Z : E, Z ≠ 0 ∧ ∀ i : Fin m,
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i)) :
    (∀ {C₀ : Set V}, D.IsOrthoChain C₀ → C₀.Finite ∧ C₀.ncard ≤ n) ∧
    (∀ {C₀ : Set V}, D.IsOrthoChain C₀ → ∃ C : Set V, C₀ ⊆ C ∧ D.IsMaximalOrthoChain C) ∧
    (∀ {C : Set V}, D.IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n) := by
  have hbnd_D : ∀ {C : Set V}, D.IsOrthoChain C → C.Finite ∧ C.ncard ≤ n := fun {C} hC ↦
    finite_and_ncard_le_of_chain_bound
      (fun m f hfloop hfmono ↦ hbnd_sp m (fun i ↦ lift (hfloop i))
        (fun i ↦ hlift_ne (hfloop i))
        (fun i j hij ↦ (hlift_ss (hfloop i) (hfloop j)).mp (hfmono i j hij)))
      hC
  refine ⟨hbnd_D, fun hC₀ ↦ exists_maximalOrthoChain_superset_of_bound hbnd_D hC₀,
    fun {C} hmax ↦ ?_⟩
  obtain ⟨hfin, hle⟩ := hbnd_D hmax.isOrthoChain
  refine ⟨hfin, le_antisymm hle ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨f, _, hf_range, hf_mono⟩ := hmax.isOrthoChain.strictMono_fin hfin
  have hfloop : ∀ i : Fin C.ncard, ¬ D.Adj (f i) (f i) :=
    fun i ↦ hmax.isOrthoChain.not_adj_self (hf_range ▸ ⟨i, rfl⟩)
  obtain ⟨Z, hZ, hZ_cmp⟩ := henl_sp C.ncard hlt (fun i ↦ lift (hfloop i))
    (fun i ↦ hlift_ne (hfloop i))
    (fun i j hij ↦ (hlift_ss (hfloop i) (hfloop j)).mp (hf_mono i j hij))
  let z : V := proj Z hZ
  have hz_cmp : ∀ v ∈ C, D.outNeighborSet v ⊂ D.outNeighborSet z ∨
      D.outNeighborSet z ⊂ D.outNeighborSet v := by
    intro v hv
    obtain ⟨i, rfl⟩ := hf_range ▸ hv
    rcases hZ_cmp i with h1 | h2
    · exact Or.inl (hproj_ss_left (hfloop i) Z hZ h1)
    · exact Or.inr (hproj_ss_right (hfloop i) Z hZ h2)
  have hz_not_mem : z ∉ C := fun hzC ↦ by
    rcases hz_cmp z hzC with h | h <;> exact ssubset_irrefl _ h
  obtain ⟨x, hxC, hxnot⟩ :=
    (Digraph.isMaximalOrthoChain_iff_forall_not_mem hmax.isOrthoChain).mp hmax z hz_not_mem
      (hproj_loop Z hZ)
  exact hxnot (hz_cmp x hxC)

private theorem spatial_maximal_bundle {𝔽 E : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E] {n : ℕ}
    (hbnd : ∀ (m : ℕ) (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) → m ≤ n)
    (henl : ∀ (m : ℕ), m < n → ∀ (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) →
      ∃ Z : E, Z ≠ 0 ∧ ∀ i : Fin m,
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i)) :
    (∀ {C₀ : Set E}, (NormedSpace.spatialOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
      C₀.Finite ∧ C₀.ncard ≤ n) ∧
    (∀ {C₀ : Set E}, (NormedSpace.spatialOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
      ∃ C : Set E, C₀ ⊆ C ∧ (NormedSpace.spatialOrthoDigraph 𝔽 E).IsMaximalOrthoChain C) ∧
    (∀ {C : Set E}, (NormedSpace.spatialOrthoDigraph 𝔽 E).IsMaximalOrthoChain C →
      C.Finite ∧ C.ncard = n) :=
  maximal_ncard_eq_of_lift_enlarger
    (D := NormedSpace.spatialOrthoDigraph 𝔽 E)
    (fun {v} _ ↦ v)
    (fun {v} hv ↦ (NormedSpace.spatialOrthoDigraph_adj_self_iff (𝕜 := 𝔽) v).not.mp hv)
    (fun x _ ↦ x)
    (fun x hx ↦ (NormedSpace.spatialOrthoDigraph_adj_self_iff (𝕜 := 𝔽) x).not.mpr hx)
    (fun _ _ ↦ Iff.rfl)
    (fun _ _ _ h ↦ h)
    (fun _ _ _ h ↦ h)
    hbnd henl

private theorem projective_maximal_bundle {𝔽 E : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E] [NormSMulClass 𝔽 E] {n : ℕ}
    (hbnd : ∀ (m : ℕ) (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) → m ≤ n)
    (henl : ∀ (m : ℕ), m < n → ∀ (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) →
      ∃ Z : E, Z ≠ 0 ∧ ∀ i : Fin m,
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i)) :
    (∀ {C₀ : Set (ℙ 𝔽 E)}, (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
      C₀.Finite ∧ C₀.ncard ≤ n) ∧
    (∀ {C₀ : Set (ℙ 𝔽 E)}, (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
      ∃ C : Set (ℙ 𝔽 E), C₀ ⊆ C ∧
        (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsMaximalOrthoChain C) ∧
    (∀ {C : Set (ℙ 𝔽 E)}, (NormedSpace.projectiveOrthoDigraph 𝔽 E).IsMaximalOrthoChain C →
      C.Finite ∧ C.ncard = n) :=
  maximal_ncard_eq_of_lift_enlarger
    (D := NormedSpace.projectiveOrthoDigraph 𝔽 E)
    (fun {v} _ ↦ v.rep)
    (fun {v} _ ↦ v.rep_ne_zero)
    (fun x hx ↦ Projectivization.mk 𝔽 x hx)
    (fun x hx ↦ NormedSpace.projectiveOrthoDigraph_adj_self _)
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

private theorem reduced_maximal_bundle {𝔽 E : Type*}
    [NormedDivisionRing 𝔽] [NormedAddCommGroup E] [Module 𝔽 E] {n : ℕ}
    (hbnd : ∀ (m : ℕ) (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) → m ≤ n)
    (henl : ∀ (m : ℕ), m < n → ∀ (g : Fin m → E), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g j)) →
      ∃ Z : E, Z ≠ 0 ∧ ∀ i : Fin m,
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ∨
        (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet Z ⊂
          (NormedSpace.spatialOrthoDigraph 𝔽 E).outNeighborSet (g i)) :
    (∀ {C₀ : Set (NormedSpace.spatialOrthoDigraph 𝔽 E).TwinClass},
      (NormedSpace.reducedOrthoDigraph 𝔽 E).IsOrthoChain C₀ → C₀.Finite ∧ C₀.ncard ≤ n) ∧
    (∀ {C₀ : Set (NormedSpace.spatialOrthoDigraph 𝔽 E).TwinClass},
      (NormedSpace.reducedOrthoDigraph 𝔽 E).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧ (NormedSpace.reducedOrthoDigraph 𝔽 E).IsMaximalOrthoChain C) ∧
    (∀ {C : Set (NormedSpace.spatialOrthoDigraph 𝔽 E).TwinClass},
      (NormedSpace.reducedOrthoDigraph 𝔽 E).IsMaximalOrthoChain C → C.Finite ∧ C.ncard = n) :=
  maximal_ncard_eq_of_lift_enlarger
    (D := NormedSpace.reducedOrthoDigraph 𝔽 E)
    (fun {v} _ ↦ v.out)
    (fun {v} hv ↦ by
      rw [← Quotient.out_eq v, NormedSpace.reducedOrthoDigraph_adj_self_mk_iff] at hv
      exact hv)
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

section ExportedCorollary36

open scoped Matrix.Norms.L2Operator

/-- Every ortho-chain in `Γ₀`, `Γ`, or `Γ̂₀` of `M_n(𝕜)` over `[RCLike 𝕜]` extends to a maximal
ortho-chain, and **Corollary 3.6**: every maximal ortho-chain is finite of
cardinality `n`. -/
theorem corollary_3_6_rclike {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) [NeZero n] :
    (∀ {C₀ : Set (Matrix (Fin n) (Fin n) 𝕜)},
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C) ∧
    (∀ {C : Set (Matrix (Fin n) (Fin n) 𝕜)},
      (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
    (∀ {C : Set (ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜))},
      (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
    (∀ {C : Set (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass},
      (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) := by
  have hbnd : ∀ (m : ℕ) (g : Fin m → Matrix (Fin n) (Fin n) 𝕜), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g j)) → m ≤ n :=
    fun _ g hg hmono ↦ (lemma_3_5_rclike g hg hmono).1
  have henl := fun m (hmn : m < n) g hg hmono ↦
    exists_strict_enlarger_rclike (𝕜 := 𝕜) (𝔽 := 𝕜)
      (fun r M ↦ RCLike.real_smul_eq_coe_smul (K := 𝕜) r M)
      (fun hX hY ↦ lemma_3_3_rclike_spatial hX hY) hmn g hg hmono
  exact ⟨(spatial_maximal_bundle hbnd henl).2.1, (spatial_maximal_bundle hbnd henl).2.2,
    (projective_maximal_bundle hbnd henl).2.2, (reduced_maximal_bundle hbnd henl).2.2⟩

/-- Every ortho-chain in `Γ` or `Γ̂₀` of `M_n(𝕜)` over `[RCLike 𝕜]` extends to a maximal
ortho-chain. -/
theorem exists_maximalOrthoChain_projective_and_reduced_rclike {𝕜 : Type*} [RCLike 𝕜] (n : ℕ)
    [NeZero n] :
    (∀ {C₀ : Set (ℙ 𝕜 (Matrix (Fin n) (Fin n) 𝕜))},
      (NormedSpace.projectiveOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.projectiveOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C) ∧
    (∀ {C₀ : Set (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).TwinClass},
      (NormedSpace.reducedOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.reducedOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).IsMaximalOrthoChain C) := by
  have hbnd : ∀ (m : ℕ) (g : Fin m → Matrix (Fin n) (Fin n) 𝕜), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph 𝕜 (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph 𝕜
            (Matrix (Fin n) (Fin n) 𝕜)).outNeighborSet (g j)) → m ≤ n :=
    fun _ g hg hmono ↦ (lemma_3_5_rclike g hg hmono).1
  have henl := fun m (hmn : m < n) g hg hmono ↦
    exists_strict_enlarger_rclike (𝕜 := 𝕜) (𝔽 := 𝕜)
      (fun r M ↦ RCLike.real_smul_eq_coe_smul (K := 𝕜) r M)
      (fun hX hY ↦ lemma_3_3_rclike_spatial hX hY) hmn g hg hmono
  exact ⟨(projective_maximal_bundle hbnd henl).2.1, (reduced_maximal_bundle hbnd henl).2.1⟩

/-- **Corollary 3.6** for `M_n(ℂ)` viewed over `ℝ`: every ortho-chain extends to
a maximal ortho-chain, and every maximal ortho-chain in `Γ₀`, `Γ`, or `Γ̂₀` is finite of
cardinality `n`. -/
theorem corollary_3_6_complex_real (n : ℕ) [NeZero n] :
    (∀ {C₀ : Set (Matrix (Fin n) (Fin n) ℂ)},
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C) ∧
    (∀ {C : Set (Matrix (Fin n) (Fin n) ℂ)},
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
    (∀ {C : Set (ℙ ℝ (Matrix (Fin n) (Fin n) ℂ))},
      (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
    (∀ {C : Set (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).TwinClass},
      (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) := by
  have hbnd : ∀ (m : ℕ) (g : Fin m → Matrix (Fin n) (Fin n) ℂ), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (g j)) → m ≤ n :=
    fun _ g hg hmono ↦ (lemma_3_5_complex_real g hg hmono).1
  have henl := fun m (hmn : m < n) g hg hmono ↦
    exists_strict_enlarger_rclike (𝕜 := ℂ) (𝔽 := ℝ)
      (fun _ _ ↦ rfl)
      (fun hX hY ↦ lemma_3_3_complex_real_spatial hX hY) hmn g hg hmono
  exact ⟨(spatial_maximal_bundle hbnd henl).2.1, (spatial_maximal_bundle hbnd henl).2.2,
    (projective_maximal_bundle hbnd henl).2.2, (reduced_maximal_bundle hbnd henl).2.2⟩

/-- Every ortho-chain in `Γ` or `Γ̂₀` of `M_n(ℂ)` over `ℝ` extends to a maximal ortho-chain. -/
theorem exists_maximalOrthoChain_projective_and_reduced_complex_real (n : ℕ) [NeZero n] :
    (∀ {C₀ : Set (ℙ ℝ (Matrix (Fin n) (Fin n) ℂ))},
      (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.projectiveOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C) ∧
    (∀ {C₀ : Set (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).TwinClass},
      (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.reducedOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℂ)).IsMaximalOrthoChain C) := by
  have hbnd : ∀ (m : ℕ) (g : Fin m → Matrix (Fin n) (Fin n) ℂ), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℂ)).outNeighborSet (g j)) → m ≤ n :=
    fun _ g hg hmono ↦ (lemma_3_5_complex_real g hg hmono).1
  have henl := fun m (hmn : m < n) g hg hmono ↦
    exists_strict_enlarger_rclike (𝕜 := ℂ) (𝔽 := ℝ)
      (fun _ _ ↦ rfl)
      (fun hX hY ↦ lemma_3_3_complex_real_spatial hX hY) hmn g hg hmono
  exact ⟨(projective_maximal_bundle hbnd henl).2.1, (reduced_maximal_bundle hbnd henl).2.1⟩

end ExportedCorollary36

section ExportedCorollary36Quat

open scoped Matrix.Norms.QuatL2Operator

/-- **Corollary 3.6** for `M_n(ℍ)` over `ℝ`: every ortho-chain extends to a
maximal ortho-chain, and every maximal ortho-chain in `Γ₀`, `Γ`, or `Γ̂₀` is finite of
cardinality `n`. -/
theorem corollary_3_6_quat (n : ℕ) [NeZero n] :
    (∀ {C₀ : Set (Matrix (Fin n) (Fin n) ℍ[ℝ])},
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C) ∧
    (∀ {C : Set (Matrix (Fin n) (Fin n) ℍ[ℝ])},
      (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
    (∀ {C : Set (ℙ ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]))},
      (NormedSpace.projectiveOrthoDigraph ℝ
        (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) ∧
    (∀ {C : Set (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).TwinClass},
      (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C →
        C.Finite ∧ C.ncard = n) := by
  have hbnd : ∀ (m : ℕ) (g : Fin m → Matrix (Fin n) (Fin n) ℍ[ℝ]), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g j)) → m ≤ n :=
    fun _ g hg hmono ↦ (lemma_3_5_quat g hg hmono).1
  have henl := fun m (hmn : m < n) g hg hmono ↦ exists_strict_enlarger_quat hmn g hg hmono
  exact ⟨(spatial_maximal_bundle hbnd henl).2.1, (spatial_maximal_bundle hbnd henl).2.2,
    (projective_maximal_bundle hbnd henl).2.2, (reduced_maximal_bundle hbnd henl).2.2⟩

/-- Every ortho-chain in `Γ` or `Γ̂₀` of `M_n(ℍ)` over `ℝ` extends to a maximal ortho-chain. -/
theorem exists_maximalOrthoChain_projective_and_reduced_quat (n : ℕ) [NeZero n] :
    (∀ {C₀ : Set (ℙ ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]))},
      (NormedSpace.projectiveOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.projectiveOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C) ∧
    (∀ {C₀ : Set (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).TwinClass},
      (NormedSpace.reducedOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsOrthoChain C₀ →
        ∃ C, C₀ ⊆ C ∧
          (NormedSpace.reducedOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).IsMaximalOrthoChain C) := by
  have hbnd : ∀ (m : ℕ) (g : Fin m → Matrix (Fin n) (Fin n) ℍ[ℝ]), (∀ i, g i ≠ 0) →
      (∀ i j : Fin m, i < j →
        (NormedSpace.spatialOrthoDigraph ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g i) ⊂
          (NormedSpace.spatialOrthoDigraph ℝ
            (Matrix (Fin n) (Fin n) ℍ[ℝ])).outNeighborSet (g j)) → m ≤ n :=
    fun _ g hg hmono ↦ (lemma_3_5_quat g hg hmono).1
  have henl := fun m (hmn : m < n) g hg hmono ↦ exists_strict_enlarger_quat hmn g hg hmono
  exact ⟨(projective_maximal_bundle hbnd henl).2.1, (reduced_maximal_bundle hbnd henl).2.1⟩

end ExportedCorollary36Quat

end ChainExtensionAndMaximalLength

end ChainsAndMaximalChains

end Papers.arxiv_2407_21582
