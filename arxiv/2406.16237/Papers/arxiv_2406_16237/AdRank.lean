module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16237.Accessibility

import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.RegularValue.Section

/-!
# The Discrete-Time Ad-Rank Condition and Control Sets

Formalization of Section 3.1 (lines 615–661) of Cavalheiro, Santana, and Viscovini,
*An accessibility condition for discrete-time linear systems on Lie groups* (`arXiv:2406.16237v1`):
* the right-invariant differential formula for finite-horizon trajectories from the identity
  (`addHatDeriv_trajFin_zero`) and identification of its range at horizon `n = dim 𝔤` with the
  smallest `dψ_1`-invariant subspace containing `im(d̂ F_0)`
  (`range_addHatDeriv_trajFin_zero_eq_smallestInvariantSubspace`);
* equivalent coordinate, differential (`dF_0`), and Kalman-span characterizations of
  `SatisfiesAdRank` (`main.tex` lines 638–652);
* `Theorem \ref{adrank}` (lines 617–636): if `SatisfiesAdRank I F ψ`, then
  `1 ∈ int(R_n(1))`, `1 ∈ int(R(1))`, `1 ∈ int(C(1))`, both `R(1)` and `C(1)` are open, and the
  system is accessible;
* Control-set existence proposition (`main.tex` lines 656–661): direct elementary proof that under
  the ad-rank condition, `D = cl(R(1)) ∩ C(1)` is a control set with `1 ∈ int D` (nonempty
  interior).

## Main declarations

* `Papers.arxiv_2406_16237.addHatDeriv_trajFin_zero`:
  `d̂(G_k(1, ·))_0(v) = ∑ i, (bψ^(k - 1 - i)) (d̂ F_0 (v_i))`.
* `Papers.arxiv_2406_16237.range_addHatDeriv_trajFin_zero_eq_smallestInvariantSubspace`:
  identification of the `n`-step differential image with the Kalman invariant subspace.
* `Papers.arxiv_2406_16237.satisfiesAdRank_iff_range_mfderiv_eq_top`,
  `Papers.arxiv_2406_16237.satisfiesAdRank_fin_iff_span`:
  differential-at-zero and coordinate-Kalman characterizations of `SatisfiesAdRank`.
* `Papers.arxiv_2406_16237.isRegularPair_trajFin_zero_of_satisfiesAdRank`,
  `Papers.arxiv_2406_16237.one_mem_interior_reachableSetAt_of_satisfiesAdRank`,
  `Papers.arxiv_2406_16237.one_mem_interior_reachableSet_of_satisfiesAdRank`,
  `Papers.arxiv_2406_16237.one_mem_interior_controllableSet_of_satisfiesAdRank`,
  `Papers.arxiv_2406_16237.isAccessible_linearStep_of_satisfiesAdRank`:
  `Theorem \ref{adrank}`.
* `Papers.arxiv_2406_16237.hasControlSetProps_closure_reachableSet_inter_controllableSet`,
  `Papers.arxiv_2406_16237.isControlSet_closure_reachableSet_inter_controllableSet`,
  `Papers.arxiv_2406_16237.exists_controlSet_of_satisfiesAdRank`:
  existence and `cl(R(1)) ∩ C(1)` formula for the control set around `1`.

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 3.1, `\label{adrank}` (lines 617–636): `addHatDeriv_trajFin_zero`,
  `range_addHatDeriv_trajFin_zero_eq_smallestInvariantSubspace`,
  `isRegularPair_trajFin_zero_of_satisfiesAdRank`,
  `one_mem_interior_reachableSetAt_of_satisfiesAdRank`,
  `one_mem_interior_reachableSet_of_satisfiesAdRank`,
  `one_mem_interior_controllableSet_of_satisfiesAdRank`,
  `isAccessible_linearStep_of_satisfiesAdRank`.
* Section 3.1, lines 638–652 (Remark and Kalman column span):
  `satisfiesAdRank_iff_range_mfderiv_eq_top`, `satisfiesAdRank_fin_iff_span`.
* Section 3.1, Proposition at lines 656–661:
  `isControlSet_closure_reachableSet_inter_controllableSet`,
  `exists_controlSet_of_satisfiesAdRank`.
-/

public section

noncomputable section

open Filter Function Manifold Set TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2406_16237

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section AdRankCriterion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

omit [NormedSpace ℝ V] [TopologicalSpace G] in
private lemma trajFin_linearStep_zero (F : V → G) (ψ : G ≃* G) (hF0 : F 0 = 1) :
    ∀ k : ℕ, trajFin (linearStep F ψ) k 1 0 = 1
  | 0 => rfl
  | k + 1 => by
    have hzero : (fun _ : Fin k ↦ (0 : V)) = 0 := rfl
    rw [trajFin_succ, linearStep_apply]
    change F 0 * ψ (trajFin (linearStep F ψ) k 1 (fun _ ↦ 0)) = 1
    rw [hzero, trajFin_linearStep_zero F ψ hF0 k, hF0, map_one, mul_one]

private lemma mdifferentiableAt_trajFin_linearStep_zero (F : V → G) (ψ : G ≃* G)
    (hψ : Continuous ψ) (hF_diff : MDifferentiableAt 𝓘(ℝ, V) I F 0) (hF0 : F 0 = 1) :
    ∀ k : ℕ, MDifferentiableAt 𝓘(ℝ, Fin k → V) I (trajFin (linearStep F ψ) k 1) 0
  | 0 => mdifferentiableAt_const
  | k + 1 => by
    let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
    let p_last : (Fin (k + 1) → V) →L[ℝ] V :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ V) (Fin.last k)
    let p_cast : (Fin (k + 1) → V) →L[ℝ] (Fin k → V) :=
      ContinuousLinearMap.pi fun i : Fin k ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ V) i.castSucc
    have h1 : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → V) I (F ∘ p_last) 0 := by
      have hp : p_last (0 : Fin (k + 1) → V) = 0 := map_zero p_last
      exact (hp ▸ hF_diff).comp 0 p_last.differentiableAt.mdifferentiableAt
    have hψ_sm : ContMDiff I I ∞ ψ :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ
    have h2 : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → V) I
        (fun u ↦ ψ (trajFin (linearStep F ψ) k 1 (p_cast u))) 0 := by
      have hk := mdifferentiableAt_trajFin_linearStep_zero F ψ hψ hF_diff hF0 k
      have hp0 : p_cast (0 : Fin (k + 1) → V) = 0 := map_zero p_cast
      have hmid := (hp0 ▸ hk).comp 0 p_cast.differentiableAt.mdifferentiableAt
      exact ((hψ_sm.mdifferentiable (by simp)) _).comp 0 hmid
    have hmul := ((contMDiff_mul (I := I) (n := ∞)).mdifferentiable (by simp)
      ((F ∘ p_last) 0, ψ (trajFin (linearStep F ψ) k 1 (p_cast 0)))).comp 0 (h1.prodMk h2)
    change MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → V) I
      (fun u ↦ (F ∘ p_last) u * ψ (trajFin (linearStep F ψ) k 1 (p_cast u))) 0
    exact hmul

/-- **Finite-horizon trajectory derivative (`main.tex` line 634)**: for `k : ℕ`, the right-invariant
derivative at `0` of `u ↦ trajFin (linearStep F ψ) k 1 u` maps `v : Fin k → V` to
`∑ i : Fin k, (bψ ^ (k - 1 - i)) (d̂ F_0 (v i))`. -/
theorem addHatDeriv_trajFin_zero
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    (hF_diff : MDifferentiableAt 𝓘(ℝ, V) I F 0) (hF0 : F 0 = 1) :
    ∀ (k : ℕ) (v : Fin k → V),
      addHatDeriv I (trajFin (linearStep F ψ) k 1) 0 v =
        ∑ i : Fin k, ((infAutOfMulEquiv I ψ hψ hψ_inv).toLinearMap ^ (k - 1 - i.1))
          (addHatDeriv I F 0 (v i))
  | 0, v => by
    change addHatDeriv I (fun _ : Fin 0 → V ↦ (1 : G)) 0 v = _
    rw [addHatDeriv_const]
    simp
  | k + 1, v => by
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
    let bpsi := infAutOfMulEquiv I ψ hψ hψ_inv
    let p_last : (Fin (k + 1) → V) →L[ℝ] V :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ V) (Fin.last k)
    let p_cast : (Fin (k + 1) → V) →L[ℝ] (Fin k → V) :=
      ContinuousLinearMap.pi fun i : Fin k ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ V) i.castSucc
    let g₁ : (Fin (k + 1) → V) → G := F ∘ p_last
    let g₂ : (Fin (k + 1) → V) → G := fun u ↦ ψ (trajFin (linearStep F ψ) k 1 (p_cast u))
    have hfun : trajFin (linearStep F ψ) (k + 1) 1 = fun u ↦ g₁ u * g₂ u := by
      funext u
      rfl
    have hg₁_diff : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → V) I g₁ 0 := by
      have hp : p_last (0 : Fin (k + 1) → V) = 0 := map_zero p_last
      exact (hp ▸ hF_diff).comp 0 p_last.differentiableAt.mdifferentiableAt
    have hk_diff : MDifferentiableAt 𝓘(ℝ, Fin k → V) I (trajFin (linearStep F ψ) k 1) 0 :=
      mdifferentiableAt_trajFin_linearStep_zero I F ψ hψ hF_diff hF0 k
    have hpcast_diff : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → V) I
        (fun u ↦ trajFin (linearStep F ψ) k 1 (p_cast u)) 0 := by
      have hp : p_cast (0 : Fin (k + 1) → V) = 0 := map_zero p_cast
      exact (hp ▸ hk_diff).comp 0 p_cast.differentiableAt.mdifferentiableAt
    have hψ_sm : ContMDiff I I ∞ ψ :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ
    have hg₂_diff : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → V) I g₂ 0 :=
      ((hψ_sm.mdifferentiable (by simp)) _).comp 0 hpcast_diff
    have hmul := addHatDeriv_mul I hg₁_diff hg₂_diff v
    have hg1_zero : g₁ 0 = 1 := by simp [g₁, p_last, hF0]
    rw [hg1_zero, TauCeti.Lie.tangentAd_one] at hmul
    have hid1 : (LieEquiv.refl : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G)
        (addHatDeriv I g₂ 0 v) = addHatDeriv I g₂ 0 v := rfl
    rw [hid1] at hmul
    have h1 : addHatDeriv I g₁ 0 v = addHatDeriv I F 0 (v (Fin.last k)) := by
      change addHatDeriv I (F ∘ p_last) 0 v = _
      have hp0 : p_last (0 : Fin (k + 1) → V) = 0 := map_zero p_last
      rw [addHatDeriv_comp_fderiv I (by rw [hp0]; exact hF_diff) p_last.differentiableAt v,
        p_last.fderiv]
      simp [p_last]
    have h2 : addHatDeriv I g₂ 0 v =
        ∑ i : Fin k, (bpsi.toLinearMap ^ ((k + 1) - 1 - i.castSucc.1))
          (addHatDeriv I F 0 (v i.castSucc)) := by
      have hg2_hom : g₂ = ψ.toMonoidHom ∘ (fun u ↦ trajFin (linearStep F ψ) k 1 (p_cast u)) :=
        rfl
      rw [hg2_hom, addHatDeriv_monoidHom I I ψ.toMonoidHom hψ hpcast_diff,
        ContinuousLinearMap.comp_apply]
      have hcast_der : addHatDeriv I (trajFin (linearStep F ψ) k 1 ∘ p_cast) 0 v =
          addHatDeriv I (trajFin (linearStep F ψ) k 1) 0 (p_cast v) := by
        have hp0 : p_cast (0 : Fin (k + 1) → V) = 0 := map_zero p_cast
        rw [addHatDeriv_comp_fderiv I (by rw [hp0]; exact hk_diff) p_cast.differentiableAt v,
          p_cast.fderiv]
        rfl
      change (ψ.toMonoidHom.groupLieAlgebraMap I I)
        (addHatDeriv I (trajFin (linearStep F ψ) k 1 ∘ p_cast) 0 v) = _
      rw [hcast_der, addHatDeriv_trajFin_zero F ψ hψ hψ_inv hF_diff hF0 k (p_cast v), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : (ψ.toMonoidHom.groupLieAlgebraMap I I)
          ((bpsi.toLinearMap ^ (k - 1 - i.1)) (addHatDeriv I F 0 ((p_cast v) i))) =
          (bpsi.toLinearMap ^ (k - 1 - i.1 + 1)) (addHatDeriv I F 0 (v i.castSucc)) := by
        change bpsi.toLinearMap ((bpsi.toLinearMap ^ (k - 1 - i.1))
          (addHatDeriv I F 0 (v i.castSucc))) = _
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
      have hexp : k - 1 - i.1 + 1 = (k + 1) - 1 - i.castSucc.1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hpow, hexp]
    rw [hfun, hmul, h1, h2, Fin.sum_univ_castSucc]
    have hlast : (bpsi.toLinearMap ^ ((k + 1) - 1 - (Fin.last k).1))
        (addHatDeriv I F 0 (v (Fin.last k))) = addHatDeriv I F 0 (v (Fin.last k)) := by
      simp [Module.End.one_eq_id]
    rw [hlast, add_comm]

/-- At horizon `n = dim 𝔤`, the range of `addHatDeriv I (trajFin (linearStep F ψ) n 1) 0` is
precisely the smallest `dψ_1`-invariant subspace containing `im(d̂ F_0)` (`main.tex` line 635). -/
theorem range_addHatDeriv_trajFin_zero_eq_smallestInvariantSubspace
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    (hF_diff : MDifferentiableAt 𝓘(ℝ, V) I F 0) (hF0 : F 0 = 1) :
    LinearMap.range
        (addHatDeriv I (trajFin (linearStep F ψ) (Module.finrank ℝ E) 1) 0).toLinearMap =
      smallestInvariantSubspace (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
        (LinearMap.range (addHatDeriv I F 0).toLinearMap) := by
  let n : ℕ := Module.finrank ℝ E
  let bpsi := infAutOfMulEquiv I ψ hψ hψ_inv
  let T : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
  have hbT : bpsi.toLinearMap = T := rfl
  let S₀ : Submodule ℝ (GroupLieAlgebra I G) := LinearMap.range (addHatDeriv I F 0).toLinearMap
  have hfin_eq : Module.finrank ℝ (GroupLieAlgebra I G) = n := rfl
  rw [smallestInvariantSubspace_eq_iSup_fin T S₀, hfin_eq]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change addHatDeriv I (trajFin (linearStep F ψ) n 1) 0 v ∈ ⨆ j : Fin n, S₀.map (T ^ (j : ℕ))
    rw [addHatDeriv_trajFin_zero I F ψ hψ hψ_inv hF_diff hF0 n v, hbT]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let j : Fin n := ⟨n - 1 - i.1, by omega⟩
    have hj : (j : ℕ) = n - 1 - i.1 := rfl
    refine Submodule.mem_iSup_of_mem j ?_
    exact ⟨addHatDeriv I F 0 (v i), ⟨v i, rfl⟩, hj ▸ rfl⟩
  · refine iSup_le fun j ↦ ?_
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    let v : Fin n → V := Pi.single j.rev u
    refine ⟨v, ?_⟩
    change addHatDeriv I (trajFin (linearStep F ψ) n 1) 0 v = (T ^ (j : ℕ)) (addHatDeriv I F 0 u)
    rw [addHatDeriv_trajFin_zero I F ψ hψ hψ_inv hF_diff hF0 n v, hbT]
    rw [Finset.sum_eq_single j.rev]
    · have hjv : v j.rev = u := by
        dsimp only [v]
        rw [Pi.single_eq_same]
      have hexp : n - 1 - j.rev.1 = j.1 := by
        rw [Fin.val_rev]
        omega
      rw [hjv, hexp]
    · intro i _ hne
      have hiv : v i = 0 := by
        dsimp only [v]
        rw [Pi.single_eq_of_ne hne]
      simp [hiv]
    · intro hmem
      exact absurd (Finset.mem_univ j.rev) hmem

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- **Remark (`main.tex` lines 643–645)**: since `F 0 = 1`, `SatisfiesAdRank` holds if and only
if the smallest `dψ_1`-invariant subspace containing `im(dF_0)` equals `𝔤`. -/
theorem satisfiesAdRank_iff_range_mfderiv_eq_top (F : V → G) (ψ : G ≃* G) (hF0 : F 0 = 1) :
    SatisfiesAdRank I F ψ ↔
      smallestInvariantSubspace (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, V) I F 0).toLinearMap) = ⊤ := by
  change smallestInvariantSubspace (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
      (LinearMap.range (addHatDeriv I F 0).toLinearMap) = ⊤ ↔ _
  rw [addHatDeriv_zero_eq_mfderiv I hF0]
  exact Iff.rfl

omit [LieGroup I ∞ G] in
/-- **Coordinate/Kalman characterization (`main.tex` lines 638–652)**: for `F : (Fin m → ℝ) → G`,
`SatisfiesAdRank I F ψ` holds if and only if the vectors `(dψ_1)^k (d̂ F_0 e_i)` for
`i : Fin m` and `k < dim 𝔤` span `𝔤`. -/
theorem satisfiesAdRank_fin_iff_span {m : ℕ} (F : (Fin m → ℝ) → G) (ψ : G ≃* G) :
    SatisfiesAdRank I F ψ ↔
      Submodule.span ℝ { z : GroupLieAlgebra I G |
        ∃ (i : Fin m) (k : Fin (Module.finrank ℝ E)),
          (((ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap ^ (k : ℕ))
            (addHatDeriv I F 0 (Pi.single i (1 : ℝ)))) = z } = ⊤ := by
  let T : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
  let X : Fin m → GroupLieAlgebra I G := fun i ↦ addHatDeriv I F 0 (Pi.single i (1 : ℝ))
  have hrange : LinearMap.range (addHatDeriv I F 0).toLinearMap =
      Submodule.span ℝ (Set.range X) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hmem : addHatDeriv I F 0 (∑ i : Fin m, v i • Pi.single i (1 : ℝ)) ∈
          Submodule.span ℝ (Set.range X) := by
        rw [map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [← hv] at hmem
      exact hmem
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, rfl⟩
  have hfin : Module.finrank ℝ (GroupLieAlgebra I G) = Module.finrank ℝ E := rfl
  change smallestInvariantSubspace T (LinearMap.range (addHatDeriv I F 0).toLinearMap) = ⊤ ↔ _
  rw [hrange, smallestInvariantSubspace_eq_iSup_fin T, hfin]
  have heq : (⨆ k : Fin (Module.finrank ℝ E), (Submodule.span ℝ (Set.range X)).map (T ^ (k : ℕ))) =
      Submodule.span ℝ { z : GroupLieAlgebra I G |
        ∃ (i : Fin m) (k : Fin (Module.finrank ℝ E)), (T ^ (k : ℕ)) (X i) = z } := by
    apply le_antisymm
    · refine iSup_le fun k ↦ ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨i, k, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, k, rfl⟩
      exact Submodule.mem_iSup_of_mem k
        (Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩))
  rw [heq]

/-- When `1 ≤ dim 𝔤`, `SatisfiesAdRank` makes `(1, 0)` a regular pair at horizon `n = dim 𝔤`,
so `1 ∈ R̂_n(1)`. -/
theorem isRegularPair_trajFin_zero_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_diff : MDifferentiableAt 𝓘(ℝ, V) I F 0) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) (hn : 1 ≤ Module.finrank ℝ E) :
    IsRegularPair I (linearStep F ψ) U (Module.finrank ℝ E) 1 0 := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  refine ⟨hn, fun _ ↦ h0, ?_⟩
  have hrange := range_addHatDeriv_trajFin_zero_eq_smallestInvariantSubspace I F ψ hψ hψ_inv
    hF_diff hF0
  have had' : smallestInvariantSubspace (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
      (LinearMap.range (addHatDeriv I F 0).toLinearMap) = ⊤ := had
  rw [had'] at hrange
  have hsurj_hat : Function.Surjective
      (addHatDeriv I (trajFin (linearStep F ψ) (Module.finrank ℝ E) 1) 0) :=
    LinearMap.range_eq_top.mp hrange
  intro v
  let n := Module.finrank ℝ E
  obtain ⟨w, hw⟩ := hsurj_hat ((rightTranslateEquiv I
    (trajFin (linearStep F ψ) n 1 0)).symm v)
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → V)).symm w, ?_⟩
  apply (rightTranslateEquiv I (trajFin (linearStep F ψ) n 1 0)).symm.injective
  change addHatDeriv I (trajFin (linearStep F ψ) n 1) 0 w =
    (rightTranslateEquiv I (trajFin (linearStep F ψ) n 1 0)).symm v
  exact hw

/-- **Theorem (`\ref{adrank}`, line 617)**: if `0 ∈ int U`, `F` is `C¹` on `int U` with `F 0 = 1`,
`ψ, ψ⁻¹` are continuous, and the system satisfies the ad-rank condition, then `1 ∈ int R_n(1)` where
`n = dim 𝔤`. -/
theorem one_mem_interior_reachableSetAt_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    (1 : G) ∈ interior (reachableSetAt (linearStep F ψ) U (Module.finrank ℝ E) 1) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsManifold I 1 G := IsManifold.of_le (I := I) (n := ∞) (m := 1) (by simp)
  let n : ℕ := Module.finrank ℝ E
  have hF_diff : MDifferentiableAt 𝓘(ℝ, V) I F 0 :=
    (hF_c1.mdifferentiableOn one_ne_zero 0 h0).mdifferentiableAt (isOpen_interior.mem_nhds h0)
  have hrange := range_addHatDeriv_trajFin_zero_eq_smallestInvariantSubspace I F ψ hψ hψ_inv
    hF_diff hF0
  have had' : smallestInvariantSubspace (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
      (LinearMap.range (addHatDeriv I F 0).toLinearMap) = ⊤ := had
  rw [had'] at hrange
  have hsurj_hat : Function.Surjective (addHatDeriv I (trajFin (linearStep F ψ) n 1) 0) :=
    LinearMap.range_eq_top.mp hrange
  have hsurj_mf : Function.Surjective
      (mfderiv 𝓘(ℝ, Fin n → V) I (trajFin (linearStep F ψ) n 1) 0) := by
    intro v
    obtain ⟨w, hw⟩ := hsurj_hat
      ((rightTranslateEquiv I (trajFin (linearStep F ψ) n 1 0)).symm v)
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Fin n → V)).symm w, ?_⟩
    apply (rightTranslateEquiv I (trajFin (linearStep F ψ) n 1 0)).symm.injective
    change addHatDeriv I (trajFin (linearStep F ψ) n 1) 0 w =
      (rightTranslateEquiv I (trajFin (linearStep F ψ) n 1 0)).symm v
    exact hw
  have hreg : TauCeti.IsRegularPoint 𝓘(ℝ, Fin n → V) I (trajFin (linearStep F ψ) n 1) 0 :=
    (TauCeti.isRegularPoint_iff).mpr hsurj_mf
  let D : Set (Fin n → V) := Set.pi Set.univ fun _ ↦ interior U
  have hD_open : IsOpen D := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_interior
  have h0D : (0 : Fin n → V) ∈ D := fun _ _ ↦ h0
  have hψ_sm : ContMDiff I I ∞ ψ :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ
  have hfst : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, V) 1
      (Prod.fst : V × G → V) (interior U ×ˢ Set.univ) :=
    contMDiff_fst.contMDiffOn
  have hstep_sm : ContMDiffOn (𝓘(ℝ, V).prod I) I 1
      (fun p : V × G ↦ linearStep F ψ p.1 p.2) (interior U ×ˢ Set.univ) :=
    (hF_c1.comp hfst fun _ hp ↦ hp.1).mul
      ((hψ_sm.of_le (by simp)).comp contMDiff_snd).contMDiffOn
  have htraj_sm : ContMDiffOn 𝓘(ℝ, Fin n → V) I 1 (trajFin (linearStep F ψ) n 1) D :=
    contMDiffOn_trajFin I (linearStep F ψ) le_rfl hstep_sm n 1
  obtain ⟨t, ht_open, h0_t, s, hs0, hs_smooth, hsect⟩ :=
    hreg.exists_contMDiffOn_section htraj_sm hD_open h0D le_rfl
  let t' : Set G := t ∩ s ⁻¹' D
  have ht'_open : IsOpen t' := hs_smooth.continuousOn.isOpen_inter_preimage ht_open hD_open
  have h1_eq : trajFin (linearStep F ψ) n 1 0 = 1 := trajFin_linearStep_zero F ψ hF0 n
  have hs1 : s 1 = 0 := h1_eq ▸ hs0
  have h1_t' : (1 : G) ∈ t' := ⟨h1_eq ▸ h0_t, by simpa [hs1] using h0D⟩
  have ht'_sub : t' ⊆ reachableSetAt (linearStep F ψ) U n 1 := by
    intro y hy
    have hs_mem : s y ∈ D := hy.2
    let u : ℤ → V := fun i ↦ if h : 0 ≤ i ∧ i < n then s y ⟨i.toNat, by omega⟩ else 0
    refine ⟨u, fun i ↦ ?_, ?_⟩
    · dsimp [u]
      split_ifs
      · exact interior_subset (hs_mem _ (Set.mem_univ _))
      · exact interior_subset h0
    · rw [← trajFin_eq_forwardTrajectory (linearStep F ψ) 1 (s y) u]
      · exact hsect y hy.1
      · intro i
        dsimp [u]
        split_ifs with hi
        · simp
        · exact absurd ⟨Int.natCast_nonneg i, Int.ofNat_lt.mpr i.isLt⟩ hi
  exact interior_mono ht'_sub (by rwa [ht'_open.interior_eq])

/-- Under `SatisfiesAdRank I F ψ`, `1 ∈ int R(1)` (local reachability from the identity). -/
theorem one_mem_interior_reachableSet_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    (1 : G) ∈ interior (reachableSet (linearStep F ψ) U 1) := by
  have hRn := one_mem_interior_reachableSetAt_of_satisfiesAdRank I F ψ hψ hψ_inv h0 hF_c1 hF0 had
  let k : ℕ := max (Module.finrank ℝ E) 1
  have hsub1 : reachableSetAt (linearStep F ψ) U (Module.finrank ℝ E) 1 ⊆
      reachableSetAt (linearStep F ψ) U k 1 :=
    reachableSetAt_linearStep_mono F ψ (interior_subset h0) hF0 (le_max_left _ 1)
  have hsub2 : reachableSetAt (linearStep F ψ) U k 1 ⊆ reachableSet (linearStep F ψ) U 1 :=
    fun y hy ↦ (mem_reachableSet_iff _ _ _ _).mpr ⟨k, le_max_right _ 1, hy⟩
  exact interior_mono (hsub1.trans hsub2) hRn

/-- Under `SatisfiesAdRank I F ψ`, `1 ∈ int C(1)` (local controllability to the identity). -/
theorem one_mem_interior_controllableSet_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    (1 : G) ∈ interior (controllableSet (linearStep F ψ) U 1) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hRn := one_mem_interior_reachableSetAt_of_satisfiesAdRank I F ψ hψ hψ_inv h0 hF_c1 hF0 had
  let k : ℕ := max (Module.finrank ℝ E) 1
  have hRk : (1 : G) ∈ interior (reachableSetAt (linearStep F ψ) U k 1) :=
    interior_mono
      (reachableSetAt_linearStep_mono F ψ (interior_subset h0) hF0 (le_max_left _ 1)) hRn
  exact one_mem_interior_controllableSet_of_mem_interior_reachableSetAt F ψ hψ hψ_inv
    (le_max_right _ 1) hRk

/-- Under `SatisfiesAdRank I F ψ`, the reachable set `R(1)` is open in `G`. -/
theorem isOpen_reachableSet_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    IsOpen (reachableSet (linearStep F ψ) U 1) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (one_mem_interior_reachableSet_iff_isOpen F ψ hψ hψ_inv (interior_subset h0) hF0).mp
    (one_mem_interior_reachableSet_of_satisfiesAdRank I F ψ hψ hψ_inv h0 hF_c1 hF0 had)

/-- Under `SatisfiesAdRank I F ψ`, the controllable set `C(1)` is open in `G`. -/
theorem isOpen_controllableSet_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    IsOpen (controllableSet (linearStep F ψ) U 1) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (isOpen_controllableSet_iff_one_mem_interior F ψ hψ hψ_inv (interior_subset h0) hF0).mp
    (one_mem_interior_controllableSet_of_satisfiesAdRank I F ψ hψ hψ_inv h0 hF_c1 hF0 had)

/-- **Ad-rank implies accessibility (`main.tex` line 617)**: if `SatisfiesAdRank I F ψ` with
`0 ∈ int U` and `F` `C¹` on `int U`, then the system is forward and backward accessible from every
point `g ∈ G`. -/
theorem isAccessible_linearStep_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    IsAccessible (linearStep F ψ) U := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let k : ℕ := max (Module.finrank ℝ E) 1
  have hk : 1 ≤ k := le_max_right _ 1
  have hRn := one_mem_interior_reachableSetAt_of_satisfiesAdRank I F ψ hψ hψ_inv h0 hF_c1 hF0 had
  have hRk : (interior (reachableSetAt (linearStep F ψ) U k 1)).Nonempty :=
    ⟨1, interior_mono
      (reachableSetAt_linearStep_mono F ψ (interior_subset h0) hF0 (le_max_left _ 1)) hRn⟩
  have hCk := (nonempty_interior_reachableSetAt_iff_controllableSetAt F ψ hψ hψ_inv U k).mp hRk
  refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · let eR : G ≃ₜ G :=
      { toFun := (· * ψ^[k] g)
        invFun := (· * (ψ^[k] g)⁻¹)
        left_inv := fun y ↦ by simp
        right_inv := fun y ↦ by simp
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.mul continuous_const }
    have himg : reachableSetAt (linearStep F ψ) U k g =
        eR '' reachableSetAt (linearStep F ψ) U k 1 :=
      reachableSetAt_linearStep_eq_image F ψ U k g
    have hne_g : (interior (reachableSetAt (linearStep F ψ) U k g)).Nonempty := by
      rw [himg, ← eR.image_interior]
      rcases hRk with ⟨z, hz⟩
      exact ⟨eR z, z, hz, rfl⟩
    exact hne_g.mono (interior_mono fun y hy ↦ (mem_reachableSet_iff _ _ _ _).mpr ⟨k, hk, hy⟩)
  · let eC : G ≃ₜ G :=
      { toFun := (· * ψ.symm^[k] g⁻¹)
        invFun := (· * (ψ.symm^[k] g⁻¹)⁻¹)
        left_inv := fun y ↦ by simp
        right_inv := fun y ↦ by simp
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.mul continuous_const }
    have hpre : controllableSetAt (linearStep F ψ) U k g =
        eC ⁻¹' controllableSetAt (linearStep F ψ) U k 1 :=
      controllableSetAt_linearStep_eq_preimage F ψ U k g
    have hne_g : (interior (controllableSetAt (linearStep F ψ) U k g)).Nonempty := by
      rw [hpre, ← eC.preimage_interior]
      rcases hCk with ⟨z, hz⟩
      exact ⟨eC.symm z, by simpa using hz⟩
    exact hne_g.mono (interior_mono fun y hy ↦ (mem_controllableSet_iff _ _ _ _).mpr ⟨k, hk, hy⟩)

end AdRankCriterion

section ControlSetHelpers

variable {V : Type*} {G : Type*} [Group G]

private lemma continuous_forwardTrajectory_linearStep [TopologicalSpace G] [ContinuousMul G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (u : ℤ → V) :
    ∀ k : ℕ, Continuous (fun y : G ↦ forwardTrajectory (linearStep F ψ) k y u)
  | 0 => continuous_id
  | k + 1 =>
    continuous_const.mul
      (hψ.comp (continuous_forwardTrajectory_linearStep F ψ hψ u k))

private lemma reachableSet_subset_of_mem_controllableSet (F : V → G) (ψ : G ≃* G) (U : Set V)
    {x : G} (hxC : x ∈ controllableSet (linearStep F ψ) U 1) :
    reachableSet (linearStep F ψ) U 1 ⊆ reachableSet (linearStep F ψ) U x := by
  intro y hy
  rw [mem_controllableSet_iff] at hxC
  rw [mem_reachableSet_iff] at hy ⊢
  rcases hxC with ⟨m, hm1, v, hvU, hvm⟩
  rcases hy with ⟨a, ha1, u, huU, rfl⟩
  let w : ℤ → V := fun i ↦ if i < m then v i else u (i - m)
  refine ⟨a + m, by omega, w, fun i ↦ by dsimp [w]; split_ifs; exacts [hvU _, huU _], ?_⟩
  rw [forwardTrajectory_add]
  have h1 : forwardTrajectory (linearStep F ψ) m x w = 1 := by
    rw [← hvm]
    exact forwardTrajectory_congr _ x fun j hj ↦ by simp [w, Int.ofNat_lt.mpr hj]
  rw [h1]
  exact forwardTrajectory_congr _ 1 fun j _ ↦ by simp [w]

private lemma mem_controllableSet_of_mem_reachableSet_mem_controllableSet
    (F : V → G) (ψ : G ≃* G) (U : Set V) {z w : G}
    (hwR : w ∈ reachableSet (linearStep F ψ) U z)
    (hwC : w ∈ controllableSet (linearStep F ψ) U 1) :
    z ∈ controllableSet (linearStep F ψ) U 1 := by
  rw [mem_reachableSet_iff] at hwR
  rw [mem_controllableSet_iff] at hwC ⊢
  rcases hwR with ⟨m, hm1, v, hvU, rfl⟩
  rcases hwC with ⟨a, ha1, u, huU, hua⟩
  let σ : ℤ → V := fun i ↦ if i < m then v i else u (i - m)
  refine ⟨a + m, by omega, σ, fun i ↦ by dsimp [σ]; split_ifs; exacts [hvU _, huU _], ?_⟩
  rw [forwardTrajectory_add]
  have h1 : forwardTrajectory (linearStep F ψ) m z σ = forwardTrajectory (linearStep F ψ) m z v :=
    forwardTrajectory_congr _ z fun j hj ↦ by simp [σ, Int.ofNat_lt.mpr hj]
  have h2 : forwardTrajectory (linearStep F ψ) a (forwardTrajectory (linearStep F ψ) m z v)
      (shiftControl m σ) =
      forwardTrajectory (linearStep F ψ) a (forwardTrajectory (linearStep F ψ) m z v) u :=
    forwardTrajectory_congr _ _ fun j _ ↦ by simp [σ]
  rw [h1, h2, hua]

/-- For any linear system on a topological group with `0 ∈ U`, `F 0 = 1`, and continuous `ψ`,
`cl(R(1)) ∩ C(1)` satisfies properties (1) and (2) of a control set (`HasControlSetProps`). -/
theorem hasControlSetProps_closure_reachableSet_inter_controllableSet
    [Zero V] [TopologicalSpace G] [IsTopologicalGroup G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) {U : Set V} (h0 : (0 : V) ∈ U) (hF0 : F 0 = 1) :
    HasControlSetProps (linearStep F ψ) U
      (closure (reachableSet (linearStep F ψ) U 1) ∩ controllableSet (linearStep F ψ) U 1) := by
  let R := reachableSet (linearStep F ψ) U 1
  let C := controllableSet (linearStep F ψ) U 1
  have h1_R : (1 : G) ∈ closure R :=
    subset_closure (one_mem_reachableSet_linearStep F ψ h0 hF0)
  have h1_C : (1 : G) ∈ C :=
    (mem_controllableSet_iff _ _ _ _).mpr
      ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ h0, by simp [linearStep_apply, hF0]⟩
  refine ⟨?_, ?_⟩
  · rintro x ⟨hxR, hxC⟩
    rw [mem_controllableSet_iff] at hxC
    rcases hxC with ⟨m, hm1, v, hvU, hvm⟩
    let u : ℤ → V := fun i ↦ if i < m then v i else 0
    have huU : ∀ i, u i ∈ U := fun i ↦ by dsimp [u]; split_ifs; exacts [hvU i, h0]
    refine ⟨u, huU, fun k hk1 ↦ ?_⟩
    by_cases hlt : k < m
    · constructor
      · let Φ : G → G := fun y ↦ forwardTrajectory (linearStep F ψ) k y u
        have hΦ_cont : Continuous Φ := continuous_forwardTrajectory_linearStep F ψ hψ u k
        have hΦ_img : Φ '' closure R ⊆ closure R :=
          (image_closure_subset_closure_image hΦ_cont).trans
            (closure_mono (image_forwardTrajectory_linearStep_subset_reachableSet F ψ huU 1 k))
        exact hΦ_img ⟨x, hxR, rfl⟩
      · rw [mem_controllableSet_iff]
        refine ⟨m - k, by omega, shiftControl k v, fun i ↦ hvU _, ?_⟩
        have h1 : forwardTrajectory (linearStep F ψ) k x u =
            forwardTrajectory (linearStep F ψ) k x v :=
          forwardTrajectory_congr _ x fun j hj ↦ by simp [u, Int.ofNat_lt.mpr (hj.trans hlt)]
        rw [h1, ← forwardTrajectory_add (linearStep F ψ) (m - k) k x v, Nat.sub_add_cancel hlt.le,
          hvm]
    · have hle : m ≤ k := Nat.le_of_not_lt hlt
      have hk_eq : forwardTrajectory (linearStep F ψ) k x u = 1 := by
        rw [← Nat.sub_add_cancel hle, forwardTrajectory_add]
        have h1 : forwardTrajectory (linearStep F ψ) m x u = 1 := by
          rw [← hvm]
          exact forwardTrajectory_congr _ x fun j hj ↦ by simp [u, Int.ofNat_lt.mpr hj]
        have h2 : forwardTrajectory (linearStep F ψ) (k - m) 1 (shiftControl m u) = 1 := by
          have hcon : forwardTrajectory (linearStep F ψ) (k - m) 1 (shiftControl m u) =
              forwardTrajectory (linearStep F ψ) (k - m) 1 (fun _ ↦ 0) :=
            forwardTrajectory_congr _ 1 fun j _ ↦ by simp [u]
          rw [hcon]
          clear hcon
          induction (k - m) with
          | zero => rfl
          | succ r ih => simp [forwardTrajectory_succ, linearStep_apply, ih, hF0]
        rw [h1, h2]
      rw [hk_eq]
      exact ⟨h1_R, h1_C⟩
  · rintro x ⟨_, hxC⟩
    exact inter_subset_left.trans
      (closure_mono (reachableSet_subset_of_mem_controllableSet F ψ U hxC))

end ControlSetHelpers

section ControlSets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Control-set existence (`main.tex` lines 656–661)**: under the ad-rank condition,
`D = cl(R(1)) ∩ C(1)` is a control set containing `1` in its interior. -/
theorem isControlSet_closure_reachableSet_inter_controllableSet
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    let D := closure (reachableSet (linearStep F ψ) U 1) ∩ controllableSet (linearStep F ψ) U 1
    IsControlSet (linearStep F ψ) U D ∧ (1 : G) ∈ interior D := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let D := closure (reachableSet (linearStep F ψ) U 1) ∩ controllableSet (linearStep F ψ) U 1
  have hprops := hasControlSetProps_closure_reachableSet_inter_controllableSet F ψ hψ
    (interior_subset h0) hF0
  have h1_R : (1 : G) ∈ interior (reachableSet (linearStep F ψ) U 1) :=
    one_mem_interior_reachableSet_of_satisfiesAdRank I F ψ hψ hψ_inv h0 hF_c1 hF0 had
  have h1_C : (1 : G) ∈ interior (controllableSet (linearStep F ψ) U 1) :=
    one_mem_interior_controllableSet_of_satisfiesAdRank I F ψ hψ hψ_inv h0 hF_c1 hF0 had
  have h1_D_int : (1 : G) ∈ interior D := by
    rw [interior_inter]
    exact ⟨interior_mono subset_closure h1_R, h1_C⟩
  have h1_D : (1 : G) ∈ D := interior_subset h1_D_int
  refine ⟨⟨hprops, fun D' hD'_props hDD' ↦ ?_⟩, h1_D_int⟩
  refine subset_antisymm ?_ hDD'
  intro z hzD'
  refine ⟨hD'_props.2 1 (hDD' h1_D) hzD', ?_⟩
  have h1_cl : (1 : G) ∈ closure (reachableSet (linearStep F ψ) U z) :=
    hD'_props.2 z hzD' (hDD' h1_D)
  obtain ⟨w, hwC, hwR⟩ := mem_closure_iff.mp h1_cl (interior (controllableSet (linearStep F ψ) U 1))
    isOpen_interior h1_C
  exact mem_controllableSet_of_mem_reachableSet_mem_controllableSet F ψ U hwR (interior_subset hwC)

/-- **Proposition (`main.tex` line 656)**: a discrete-time linear system satisfying the ad-rank
condition admits a control set `D = cl(R(1)) ∩ C(1)` with nonempty interior. -/
theorem exists_controlSet_of_satisfiesAdRank
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    {U : Set V} (h0 : (0 : V) ∈ interior U)
    (hF_c1 : ContMDiffOn 𝓘(ℝ, V) I 1 F (interior U)) (hF0 : F 0 = 1)
    (had : SatisfiesAdRank I F ψ) :
    ∃ D : Set G,
      IsControlSet (linearStep F ψ) U D ∧
        (interior D).Nonempty ∧
        D = closure (reachableSet (linearStep F ψ) U 1) ∩ controllableSet (linearStep F ψ) U 1 := by
  obtain ⟨hcs, h1⟩ :=
    isControlSet_closure_reachableSet_inter_controllableSet
      I F ψ hψ hψ_inv h0 hF_c1 hF0 had
  exact ⟨_, hcs, ⟨1, h1⟩, rfl⟩

end ControlSets

end Papers.arxiv_2406_16237
