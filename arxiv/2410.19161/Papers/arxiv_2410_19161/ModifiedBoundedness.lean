module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19161.Defs
public import Papers.arxiv_2410_19161.GoodPaths
public import Papers.arxiv_2410_19161.Preorder

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Fintype.Pigeonhole
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin
import Papers.arxiv_2410_19161.Preliminaries
import Papers.arxiv_2410_19161.Duality
import Papers.arxiv_2410_19161.GeneralizedIndexZero

/-!
# Modified Inf-Boundedness Unions, Infinite-Union Witness, and Equivalence Criteria

This module formalizes the second half of Section 2.6, the opening inclusion and equivalence
proposition of Section 2.7, and Introduction Theorem 1.3 of Falkowski and Lidgren
(`arXiv:2410.19161v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.19161».frakSCup_eq_biUnion_frakSCMod`,
  `Papers.«arxiv-2410.19161».intro_modified_cup_characterization`: representation of
  `frakSCup φ Z'` as `⋃ C ∈ frakCInv Z', frakSCMod φ C Z'` (and characterization via exact
  kernel-image complements `range C = ker Z' ∧ ker C = range Z'`) on Hilbert spaces when `Z'` has
  generalized index zero and either `Z' = 0` or `dim_ℂ (ker Z') ≤ 1`.
* `Papers.«arxiv-2410.19161».frakSCupModDual_eq_biUnion_frakSCModDual`: dual union representation
  `frakSCupModDual φ Z = ⋃ C ∈ frakCInv Z, frakSCModDual φ C Z` under the same hypotheses.
* `Papers.«arxiv-2410.19161».frakSCup_offDiagOnes_eq_frakSIdCup_via_union`: alternative union-based
  derivation of `frakSCup (hadamardStdMod (offDiagOnesMatrix n)) Z = frakSIdCup Z` when `Z = 0` or
  `dim_ℂ (ker Z) ≤ 1`.
* `Papers.«arxiv-2410.19161».exampleZ`, `Papers.«arxiv-2410.19161».exampleH`,
  `Papers.«arxiv-2410.19161».example_infinite_union_necessary`,
  `Papers.«arxiv-2410.19161».example_no_finite_subset_represents`: explicit `3 × 3` Hadamard
  example with `frakSCup (hadamardStdMod exampleH) exampleZ = Set.univ` while no single residue—nor
  any finite subset of `frakCInv exampleZ`—suffices to represent `frakSCup`.
* `Papers.«arxiv-2410.19161».frakSC_subset_frakSCMod`,
  `Papers.«arxiv-2410.19161».forall_frakSCMod_eq_frakSC_of_frakSCup_eq`,
  `Papers.«arxiv-2410.19161».frakSCup_eq_frakSIdCup_iff_forall_frakSCMod_eq`,
  `Papers.«arxiv-2410.19161».exists_nondegenerate_corank_le_one_modified_witness`: inclusion of
  unmodified into modified annihilator sets, unconditional necessity of
  `∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z` for `frakSCup φ Z = frakSIdCup Z`, full
  equivalence when `Z = 0` or `dim_ℂ (ker Z) ≤ 1`, and a non-degenerate `ℂ²` witness.

## Source correspondence

* Intro Theorem 1.3 (`conjugating-by-singular-operators-v11.tex`, lines 170–173):
  `intro_modified_cup_characterization`.
* `thm:hilbert-hadamard-general` (lines 1328–1368): `frakSCup_eq_biUnion_frakSCMod`.
* `thm:hilbert-hadamard-general-dual` (lines 1370–1383):
  `frakSCupModDual_eq_biUnion_frakSCModDual`.
* Alternative proof of `thm:hadamard-local-infimum-J-theorem` (lines 1405–1411):
  `frakSCup_offDiagOnes_eq_frakSIdCup_via_union`.
* `example:infinite-union-necessary` and finite-subset Remark (lines 1417–1439): `exampleZ`,
  `exampleH`, `frakSCup_exampleZ_eq_univ`, `frakSCMod_exampleZ_ne_univ`,
  `example_infinite_union_necessary`, `exists_mem_frakSCMod_eq_univ_of_biUnion_eq_univ`,
  `example_no_finite_subset_represents`.
* `lemma:hadamard-S_C-inclusion` (lines 1445–1450): `frakSC_subset_frakSCMod`.
* `prop:S_V^phi=S_V-iff-S_C^phi=S_C` (lines 1451–1461):
  `forall_frakSCMod_eq_frakSC_of_frakSCup_eq`, `frakSCup_eq_frakSIdCup_iff_forall_frakSCMod_eq`.

## Formalization notes

* In `thm:hilbert-hadamard-general` (and its rephrasing in Introduction Theorem 1.3),
  `thm:hilbert-hadamard-general-dual`, and the reverse implication of
  `prop:S_V^phi=S_V-iff-S_C^phi=S_C`, when `dim_ℂ (ker Z') ≥ 2` and `Z' ≠ 0`, the inverse Schur
  complement `P_n⁻¹` along an approximating unit sequence `U'_n → Z'` can vary across distinct
  rays in `frakCInv Z'` without converging projectively to a single limit residue (or can have
  canceling singular directions across blocks), so `frakSCup φ Z'` and `frakSCupModDual φ Z'` may
  strictly contain `⋃ C ∈ frakCInv Z', frakSCMod φ C Z'` and
  `⋃ C ∈ frakCInv Z', frakSCModDual φ C Z'` (witnessed on `ℂ³` in `Refutations.lean`). When
  `Z' = 0` or `dim_ℂ (ker Z') ≤ 1`, `P_n` acts as a scalar on `ker Z` and `p_n • U'_n⁻¹` converges
  in operator norm to an element of `frakCInv Z'`, yielding the exact union formulas (even for
  general normed codomains `Y`). Note also that in `example:infinite-union-necessary` (`Z = diag(1,
  0, 0)` has `dim_ℂ (ker Z) = 2`), the union inclusion `biUnion_frakSCMod_subset_frakSCup` already
  forces `frakSCup (hadamardStdMod exampleH) exampleZ = Set.univ`, so both conclusions of the
  example and the finite-subset remark hold unconditionally.
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### Schur Rescaling Limit and Modified `frakSCup` Union Formulas -/

section SchurRescalingHelpers

private lemma tendsto_comp_zero_of_tendsto_of_tendsto_zero {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {S : ℕ → E₂ →L[ℂ] E₃} {T : ℕ → E₁ →L[ℂ] E₂} {S₀ : E₂ →L[ℂ] E₃}
    (hS : Filter.Tendsto S Filter.atTop (𝓝 S₀))
    (hT : Filter.Tendsto T Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ S n ∘L T n) Filter.atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ContinuousLinearMap.opNorm_comp_le (S n) (T n)) ?_
  simpa using hS.norm.mul (tendsto_zero_iff_norm_tendsto_zero.mp hT)

private lemma tendsto_comp_zero_of_tendsto_zero_of_tendsto {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {S : ℕ → E₂ →L[ℂ] E₃} {T : ℕ → E₁ →L[ℂ] E₂} {T₀ : E₁ →L[ℂ] E₂}
    (hS : Filter.Tendsto S Filter.atTop (𝓝 0))
    (hT : Filter.Tendsto T Filter.atTop (𝓝 T₀)) :
    Filter.Tendsto (fun n ↦ S n ∘L T n) Filter.atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ContinuousLinearMap.opNorm_comp_le (S n) (T n)) ?_
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hS).mul hT.norm

private lemma eventually_isUnit_of_tendsto_unit {B : Type*} [NormedRing B] [CompleteSpace B]
    (u : Bˣ) {q : ℕ → B} (hq : Filter.Tendsto q Filter.atTop (𝓝 (u : B))) :
    ∀ᶠ n in Filter.atTop, IsUnit (q n) := by
  have hlim : Filter.Tendsto (fun n ↦ (1 : B) - (↑u⁻¹ : B) * q n) Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun n ↦ (↑u⁻¹ : B) * q n) Filter.atTop (𝓝 1) := by
      simpa [Units.inv_mul] using hq.const_mul (↑u⁻¹ : B)
    rw [show (0 : B) = 1 - 1 from (sub_self 1).symm]
    exact tendsto_const_nhds.sub hmul
  filter_upwards [Metric.tendsto_nhds.mp hlim 1 zero_lt_one] with n hn
  rw [dist_zero_right] at hn
  have h1 : IsUnit ((↑u⁻¹ : B) * q n) := by
    have heq : (↑u⁻¹ : B) * q n = 1 - (1 - (↑u⁻¹ : B) * q n) := by abel
    rw [heq]
    exact (Units.oneSub (1 - (↑u⁻¹ : B) * q n) hn).isUnit
  have hq_eq : q n = (u : B) * ((↑u⁻¹ : B) * q n) := by simp [← mul_assoc]
  rw [hq_eq]
  exact u.isUnit.mul h1

private lemma eq_smul_one_of_finrank_eq_one {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (h1 : Module.finrank ℂ W = 1) :
    ∃ v₀ : W, v₀ ≠ 0 ∧ ∀ T : W →L[ℂ] W, ∃ c : ℂ, T = c • (1 : W →L[ℂ] W) ∧ ‖c‖ ≤ ‖T‖ := by
  obtain ⟨v₀, hv₀, hspan⟩ := finrank_eq_one_iff'.mp h1
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  refine ⟨v₀, hv₀, fun T ↦ ?_⟩
  obtain ⟨c, hc⟩ := hspan (T v₀)
  refine ⟨c, ?_, ?_⟩
  · ext w
    obtain ⟨a, rfl⟩ := hspan w
    calc
      T (a • v₀) = a • T v₀ := T.map_smul a v₀
      _ = a • (c • v₀) := by rw [← hc]
      _ = c • (a • v₀) := smul_comm a c v₀
      _ = (c • (1 : W →L[ℂ] W)) (a • v₀) := rfl
  · have hmul : ‖c‖ * ‖v₀‖ ≤ ‖T‖ * ‖v₀‖ := by
      calc
        ‖c‖ * ‖v₀‖ = ‖c • v₀‖ := (norm_smul c v₀).symm
        _ = ‖T v₀‖ := by rw [hc]
        _ ≤ ‖T‖ * ‖v₀‖ := T.le_opNorm v₀
    exact le_of_mul_le_mul_right hmul hv₀_pos

private lemma smul_inverse_smul_one {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {v₀ : W} (hv₀ : v₀ ≠ 0) {c : ℂ} {P : W →L[ℂ] W} (hP : P = c • (1 : W →L[ℂ] W))
    (hunit : IsUnit P) :
    c • Ring.inverse P = (1 : W →L[ℂ] W) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hP
    obtain ⟨u, hu⟩ := hunit
    have h0 : v₀ = 0 := by
      calc
        v₀ = ((↑u⁻¹ : W →L[ℂ] W) * (u : W →L[ℂ] W)) v₀ := by rw [Units.inv_mul]; rfl
        _ = (↑u⁻¹ : W →L[ℂ] W) (P v₀) := by rw [hu]; rfl
        _ = 0 := by rw [hP]; simp
    exact hv₀ h0
  let uP : (W →L[ℂ] W)ˣ :=
    { val := c • (1 : W →L[ℂ] W)
      inv := c⁻¹ • (1 : W →L[ℂ] W)
      val_inv := by ext x; simp [smul_smul, hc]
      inv_val := by ext x; simp [smul_smul, hc] }
  have hinv : Ring.inverse P = c⁻¹ • (1 : W →L[ℂ] W) := by
    rw [hP]
    exact Ring.inverse_unit uP
  rw [hinv, smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem exists_mem_frakCPrime_and_tendsto_smul_inv_of_isSelfAdjoint
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {Z : X →L[ℂ] X} (hZ_sa : IsSelfAdjoint Z) (hZ : IsGenIndexZero Z)
    (hfd : FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)))
    (hrank1 : Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) = 1)
    {U : ℕ → (X →L[ℂ] X)ˣ}
    (hU : Filter.Tendsto (fun n ↦ (U n : X →L[ℂ] X)) Filter.atTop (𝓝 Z)) :
    ∃ C₀ ∈ frakCPrime Z, ∃ p : ℕ → ℂ,
      Filter.Tendsto p Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n ↦ p n • (↑(U n)⁻¹ : X →L[ℂ] X)) Filter.atTop (𝓝 C₀) := by
  let R : Submodule ℂ X := LinearMap.range (Z : X →ₗ[ℂ] X)
  let K : Submodule ℂ X := LinearMap.ker (Z : X →ₗ[ℂ] X)
  have hR_closed : IsClosed (R : Set X) := hZ.isClosed_range
  have : CompleteSpace R := hR_closed.completeSpace_coe
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker Z).completeSpace_coe
  have hR_orth : Rᗮ = K := by
    change Z.rangeᗮ = K
    rw [Z.orthogonal_range, hZ_sa.adjoint_eq]
  have hK_orth : Kᗮ = R := by rw [← hR_orth, Submodule.orthogonal_orthogonal]
  have : FiniteDimensional ℂ Rᗮ := hR_orth.symm ▸ hfd
  have hrank1_orth : Module.finrank ℂ Rᗮ = 1 := by
    rw [hR_orth]
    exact hrank1
  let E := WithLp 2 (R × Rᗮ)
  let eX : X ≃L[ℂ] E := R.orthogonalDecomposition.toContinuousLinearEquiv
  let toB : (X →L[ℂ] X) →L[ℂ] (E →L[ℂ] E) := eX.arrowCongr eX
  let fromB : (E →L[ℂ] E) →L[ℂ] (X →L[ℂ] X) := eX.symm.arrowCongr eX.symm
  have htoB_apply (T : X →L[ℂ] X) :
      toB T = eX.toContinuousLinearMap ∘L T ∘L eX.symm.toContinuousLinearMap := rfl
  have hfromB_apply (M : E →L[ℂ] E) :
      fromB M = eX.symm.toContinuousLinearMap ∘L M ∘L eX.toContinuousLinearMap := rfl
  have hfromB_toB (T : X →L[ℂ] X) : fromB (toB T) = T := by
    ext x
    simp [htoB_apply, hfromB_apply]
  have htoB_mul (T₁ T₂ : X →L[ℂ] X) : toB (T₁ * T₂) = toB T₁ * toB T₂ := by
    ext p
    simp [htoB_apply]
  have htoB_one : toB 1 = 1 := by
    ext p
    simp [htoB_apply]
  let Z₁₁ : R ≃L[ℂ] R :=
    (LinearIsometryEquiv.ofEq R Kᗮ hK_orth.symm).toContinuousLinearEquiv.trans
      (ContinuousLinearMap.orthogonalKerEquivRange Z hR_closed)
  have hZ₁₁_apply (y : R) : (Z₁₁ y : X) = Z (y : X) :=
    ContinuousLinearMap.orthogonalKerEquivRange_apply Z hR_closed
      ((LinearIsometryEquiv.ofEq R Kᗮ hK_orth.symm) y)
  have hZ_block : toB Z = ContinuousLinearMap.blockOp (Z₁₁ : R →L[ℂ] R) 0 0 0 := by
    ext p
    have hp_symm : eX.symm p = (p.fst : X) + (p.snd : X) := by
      change R.orthogonalDecomposition.symm p = (p.fst : X) + (p.snd : X)
      rw [Submodule.orthogonalDecomposition_symm_apply]
    have hZ_snd : Z (p.snd : X) = 0 := by
      have hk : (p.snd : X) ∈ K := hR_orth ▸ p.snd.2
      exact hk
    have hZ_eq : Z (eX.symm p) = (Z₁₁ p.fst : X) := by
      rw [hp_symm, map_add, hZ_snd, add_zero, hZ₁₁_apply]
    have hproj1 : R.orthogonalProjectionOnto (Z₁₁ p.fst : X) = Z₁₁ p.fst :=
      R.orthogonalProjectionOnto_mem_subspace_eq_self (Z₁₁ p.fst)
    have hproj2 : Rᗮ.orthogonalProjectionOnto (Z₁₁ p.fst : X) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (R.le_orthogonal_orthogonal (Z₁₁ p.fst).2)
    change eX (Z (eX.symm p)) = ContinuousLinearMap.blockOp (Z₁₁ : R →L[ℂ] R) 0 0 0 p
    rw [hZ_eq]
    simp [eX, Submodule.orthogonalDecomposition_apply, ContinuousLinearMap.blockOp_apply,
      hproj1, hproj2]
  let C_E : E →L[ℂ] E := ContinuousLinearMap.blockOp (0 : R →L[ℂ] R) 0 0 (1 : Rᗮ →L[ℂ] Rᗮ)
  let C₀ : X →L[ℂ] X := fromB C_E
  have hC₀_apply (x : X) : C₀ x = (Rᗮ.orthogonalProjectionOnto x : X) := by
    change R.orthogonalDecomposition.symm (C_E (R.orthogonalDecomposition x)) =
      (Rᗮ.orthogonalProjectionOnto x : X)
    dsimp [C_E]
    rw [Submodule.orthogonalDecomposition_apply, ContinuousLinearMap.blockOp_apply,
      Submodule.orthogonalDecomposition_symm_apply]
    simp
  have hC₀_mem : C₀ ∈ frakCPrime Z := by
    rw [mem_frakCPrime_iff]
    refine ⟨?_, ?_⟩
    · ext y
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, hC₀_apply]
      refine ⟨?_, fun hy ↦ ⟨y, ?_⟩⟩
      · rintro ⟨x, rfl⟩
        change (Rᗮ.orthogonalProjectionOnto x : X) ∈ K
        rw [← hR_orth]
        exact (Rᗮ.orthogonalProjectionOnto x).2
      · have hy' : y ∈ Rᗮ := hR_orth.symm ▸ hy
        exact congrArg Subtype.val (Rᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy'⟩)
    · ext x
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hC₀_apply,
        ZeroMemClass.coe_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.orthogonal_orthogonal]
      rfl
  let B : ℕ → (E →L[ℂ] E) := fun n ↦ toB (U n : X →L[ℂ] X)
  have hB_lim : Filter.Tendsto B Filter.atTop (𝓝 (toB Z)) :=
    (toB.continuous.tendsto Z).comp hU
  let Q : ℕ → (R →L[ℂ] R) := fun n ↦ (B n).blockEntry11
  let Rn : ℕ → (Rᗮ →L[ℂ] R) := fun n ↦ (B n).blockEntry12
  let Sn : ℕ → (R →L[ℂ] Rᗮ) := fun n ↦ (B n).blockEntry21
  let Tn : ℕ → (Rᗮ →L[ℂ] Rᗮ) := fun n ↦ (B n).blockEntry22
  have hB_diff_lim : Filter.Tendsto (fun n ↦ ‖B n - toB Z‖) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hB_lim)
  have hQ_lim : Filter.Tendsto Q Filter.atTop (𝓝 (Z₁₁ : R →L[ℂ] R)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_diff_lim
    have heq : Q n - (Z₁₁ : R →L[ℂ] R) = (B n - toB Z).blockEntry11 := by
      dsimp [Q]
      rw [hZ_block]
      conv_rhs => rw [← (B n).blockOp_blockEntries]
      rw [← ContinuousLinearMap.blockOp_sub, ContinuousLinearMap.blockEntry11_blockOp]
    rw [heq]
    exact ContinuousLinearMap.opNorm_blockEntry11_le (B n - toB Z)
  have hRn_lim : Filter.Tendsto Rn Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_diff_lim
    have heq : Rn n = (B n - toB Z).blockEntry12 := by
      dsimp [Rn]
      conv_rhs => rw [← (B n).blockOp_blockEntries, hZ_block, ← ContinuousLinearMap.blockOp_sub,
        ContinuousLinearMap.blockEntry12_blockOp, sub_zero]
    rw [heq]
    exact ContinuousLinearMap.opNorm_blockEntry12_le (B n - toB Z)
  have hSn_lim : Filter.Tendsto Sn Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_diff_lim
    have heq : Sn n = (B n - toB Z).blockEntry21 := by
      dsimp [Sn]
      conv_rhs => rw [← (B n).blockOp_blockEntries, hZ_block, ← ContinuousLinearMap.blockOp_sub,
        ContinuousLinearMap.blockEntry21_blockOp, sub_zero]
    rw [heq]
    exact ContinuousLinearMap.opNorm_blockEntry21_le (B n - toB Z)
  have hTn_lim : Filter.Tendsto Tn Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB_diff_lim
    have heq : Tn n = (B n - toB Z).blockEntry22 := by
      dsimp [Tn]
      conv_rhs => rw [← (B n).blockOp_blockEntries, hZ_block, ← ContinuousLinearMap.blockOp_sub,
        ContinuousLinearMap.blockEntry22_blockOp, sub_zero]
    rw [heq]
    exact ContinuousLinearMap.opNorm_blockEntry22_le (B n - toB Z)
  let uZ₁₁ : (R →L[ℂ] R)ˣ :=
    { val := (Z₁₁ : R →L[ℂ] R)
      inv := (Z₁₁.symm : R →L[ℂ] R)
      val_inv := ContinuousLinearMap.ext fun y ↦ Z₁₁.apply_symm_apply y
      inv_val := ContinuousLinearMap.ext fun y ↦ Z₁₁.symm_apply_apply y }
  have hQ_unit : ∀ᶠ n in Filter.atTop, IsUnit (Q n) :=
    eventually_isUnit_of_tendsto_unit uZ₁₁ hQ_lim
  let Qinv : ℕ → (R →L[ℂ] R) := fun n ↦ Ring.inverse (Q n)
  have hQinv_lim : Filter.Tendsto Qinv Filter.atTop (𝓝 (Ring.inverse (uZ₁₁ : R →L[ℂ] R))) :=
    (NormedRing.inverse_continuousAt uZ₁₁).tendsto.comp hQ_lim
  have hQR_lim : Filter.Tendsto (fun n ↦ Qinv n ∘L Rn n) Filter.atTop (𝓝 0) :=
    tendsto_comp_zero_of_tendsto_of_tendsto_zero hQinv_lim hRn_lim
  have hSQ_lim : Filter.Tendsto (fun n ↦ Sn n ∘L Qinv n) Filter.atTop (𝓝 0) :=
    tendsto_comp_zero_of_tendsto_zero_of_tendsto hSn_lim hQinv_lim
  let P : ℕ → (Rᗮ →L[ℂ] Rᗮ) := fun n ↦ Tn n - Sn n ∘L Qinv n ∘L Rn n
  have hP_lim : Filter.Tendsto P Filter.atTop (𝓝 0) := by
    have hcomp2 : Filter.Tendsto (fun n ↦ Sn n ∘L (Qinv n ∘L Rn n)) Filter.atTop (𝓝 0) :=
      tendsto_comp_zero_of_tendsto_zero_of_tendsto hSn_lim hQR_lim
    simpa [P, ContinuousLinearMap.comp_assoc] using hTn_lim.sub hcomp2
  let uB (n : ℕ) : (E →L[ℂ] E)ˣ :=
    { val := toB (U n : X →L[ℂ] X)
      inv := toB (↑(U n)⁻¹ : X →L[ℂ] X)
      val_inv := by rw [← htoB_mul, Units.mul_inv, htoB_one]
      inv_val := by rw [← htoB_mul, Units.inv_mul, htoB_one] }
  obtain ⟨v₀, hv₀, hscalar⟩ := eq_smul_one_of_finrank_eq_one hrank1_orth
  choose p hp_eq hp_norm using fun n ↦ hscalar (P n)
  have hp_lim : Filter.Tendsto p Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun n ↦ norm_nonneg (p n)) hp_norm
        (tendsto_zero_iff_norm_tendsto_zero.mp hP_lim)
  let A₁₁ : ℕ → (R →L[ℂ] R) :=
    fun n ↦ p n • Qinv n + (Qinv n ∘L Rn n) ∘L (Sn n ∘L Qinv n)
  let A₁₂ : ℕ → (Rᗮ →L[ℂ] R) := fun n ↦ -(Qinv n ∘L Rn n)
  let A₂₁ : ℕ → (R →L[ℂ] Rᗮ) := fun n ↦ -(Sn n ∘L Qinv n)
  have hA₁₁_lim : Filter.Tendsto A₁₁ Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n ↦ p n • Qinv n) Filter.atTop (𝓝 0) := by
      simpa using hp_lim.smul hQinv_lim
    have h2 : Filter.Tendsto (fun n ↦ (Qinv n ∘L Rn n) ∘L (Sn n ∘L Qinv n))
        Filter.atTop (𝓝 0) :=
      tendsto_comp_zero_of_tendsto_zero_of_tendsto hQR_lim hSQ_lim
    simpa [A₁₁] using h1.add h2
  have hA₁₂_lim : Filter.Tendsto A₁₂ Filter.atTop (𝓝 0) := by
    simpa [A₁₂] using hQR_lim.neg
  have hA₂₁_lim : Filter.Tendsto A₂₁ Filter.atTop (𝓝 0) := by
    simpa [A₂₁] using hSQ_lim.neg
  have hblock_lim : Filter.Tendsto
      (fun n ↦ ContinuousLinearMap.blockOp (A₁₁ n) (A₁₂ n) (A₂₁ n) (1 : Rᗮ →L[ℂ] Rᗮ))
      Filter.atTop (𝓝 C_E) := by
    have hsum : Filter.Tendsto
        (fun n ↦ ‖A₁₁ n‖ + ‖A₁₂ n‖ + ‖A₂₁ n‖ + ‖(0 : Rᗮ →L[ℂ] Rᗮ)‖)
        Filter.atTop (𝓝 0) := by
      simpa only [norm_zero, add_zero] using
        (((tendsto_zero_iff_norm_tendsto_zero.mp hA₁₁_lim).add
          (tendsto_zero_iff_norm_tendsto_zero.mp hA₁₂_lim)).add
            (tendsto_zero_iff_norm_tendsto_zero.mp hA₂₁_lim)).add
              (tendsto_const_nhds (x := ‖(0 : Rᗮ →L[ℂ] Rᗮ)‖))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
    have hsub : ContinuousLinearMap.blockOp (A₁₁ n) (A₁₂ n) (A₂₁ n) (1 : Rᗮ →L[ℂ] Rᗮ) - C_E =
        ContinuousLinearMap.blockOp (A₁₁ n) (A₁₂ n) (A₂₁ n) 0 := by
      dsimp [C_E]
      rw [← ContinuousLinearMap.blockOp_sub]
      simp only [sub_zero, sub_self]
    rw [hsub]
    exact ContinuousLinearMap.opNorm_blockOp_le (A₁₁ n) (A₁₂ n) (A₂₁ n) 0
  have hev_eq : (fun n ↦ p n • toB (↑(U n)⁻¹ : X →L[ℂ] X)) =ᶠ[Filter.atTop]
      (fun n ↦ ContinuousLinearMap.blockOp (A₁₁ n) (A₁₂ n) (A₂₁ n) (1 : Rᗮ →L[ℂ] Rᗮ)) := by
    filter_upwards [hQ_unit] with n hQn
    have hB_eq : B n = ContinuousLinearMap.blockOp (Q n) (Rn n) (Sn n) (Tn n) :=
      ((B n).blockOp_blockEntries).symm
    have hBn_unit : IsUnit (ContinuousLinearMap.blockOp (Q n) (Rn n) (Sn n) (Tn n)) :=
      hB_eq ▸ (uB n).isUnit
    have hPn_unit : IsUnit (P n) := (isUnit_blockOp_iff (Rn n) (Sn n) (Tn n) hQn).mp hBn_unit
    have hpP : p n • Ring.inverse (P n) = (1 : Rᗮ →L[ℂ] Rᗮ) :=
      smul_inverse_smul_one hv₀ (hp_eq n) hPn_unit
    have hinv_B : toB (↑(U n)⁻¹ : X →L[ℂ] X) =
        Ring.inverse (ContinuousLinearMap.blockOp (Q n) (Rn n) (Sn n) (Tn n)) := by
      rw [← hB_eq]
      exact (Ring.inverse_unit (uB n)).symm
    rw [hinv_B, inverse_blockOp hQn hBn_unit, ← ContinuousLinearMap.blockOp_smul,
      ContinuousLinearMap.blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, hpP⟩
    · rw [smul_add]
      congr 1
      change p n • ((Qinv n) ∘L (Rn n ∘L Ring.inverse (P n) ∘L Sn n ∘L Qinv n)) =
        (Qinv n ∘L Rn n) ∘L (Sn n ∘L Qinv n)
      rw [← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_smul,
        ← ContinuousLinearMap.smul_comp, hpP, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc]
    · change p n • (-(Qinv n ∘L Rn n ∘L Ring.inverse (P n))) = -(Qinv n ∘L Rn n)
      rw [smul_neg, ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_smul, hpP,
        ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    · change p n • (-(Ring.inverse (P n) ∘L Sn n ∘L Qinv n)) = -(Sn n ∘L Qinv n)
      rw [smul_neg, ← ContinuousLinearMap.smul_comp, hpP, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp]
  have hlim_E : Filter.Tendsto (fun n ↦ p n • toB (↑(U n)⁻¹ : X →L[ℂ] X))
      Filter.atTop (𝓝 C_E) :=
    hblock_lim.congr' hev_eq.symm
  have hlim_X : Filter.Tendsto (fun n ↦ p n • (↑(U n)⁻¹ : X →L[ℂ] X))
      Filter.atTop (𝓝 C₀) := by
    have hcomp := (fromB.continuous.tendsto C_E).comp hlim_E
    refine hcomp.congr fun n ↦ ?_
    rw [Function.comp_apply, map_smul, hfromB_toB]
  exact ⟨C₀, hC₀_mem, p, hp_lim, hlim_X⟩

private theorem exists_mem_frakCInv_and_tendsto_smul_inv
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {Z' : X →L[ℂ] X} (hZ' : IsGenIndexZero Z')
    (hfd : FiniteDimensional ℂ (LinearMap.ker (Z' : X →ₗ[ℂ] X)))
    (hrank1 : Module.finrank ℂ (LinearMap.ker (Z' : X →ₗ[ℂ] X)) = 1)
    {U' : ℕ → (X →L[ℂ] X)ˣ}
    (hU' : Filter.Tendsto (fun n ↦ (U' n : X →L[ℂ] X)) Filter.atTop (𝓝 Z')) :
    ∃ C' ∈ frakCInv Z', ∃ p : ℕ → ℂ,
      Filter.Tendsto p Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun n ↦ p n • (↑(U' n)⁻¹ : X →L[ℂ] X)) Filter.atTop (𝓝 C') := by
  obtain ⟨M, _, _, hMZ⟩ := sharpened_polar_decomposition hZ'
  let Z : X →L[ℂ] X := Z'.modulus
  have hker_eq : LinearMap.ker (Z : X →ₗ[ℂ] X) = LinearMap.ker (Z' : X →ₗ[ℂ] X) :=
    Z'.ker_modulus
  have hfd_Z : FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) := hker_eq.symm ▸ hfd
  have hrank1_Z : Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) = 1 := by
    rw [hker_eq]
    exact hrank1
  let U : ℕ → (X →L[ℂ] X)ˣ := fun n ↦ M⁻¹ * U' n
  have hU_lim : Filter.Tendsto (fun n ↦ (U n : X →L[ℂ] X)) Filter.atTop (𝓝 Z) := by
    have hmul := hU'.const_mul (↑M⁻¹ : X →L[ℂ] X)
    have hZ_eq : (↑M⁻¹ : X →L[ℂ] X) * Z' = Z := by
      rw [hMZ, ← mul_assoc, Units.inv_mul, one_mul]
    simpa [U, Units.val_mul, hZ_eq] using hmul
  obtain ⟨C₀, hC₀, p, hp_lim, hp_inv⟩ :=
    exists_mem_frakCPrime_and_tendsto_smul_inv_of_isSelfAdjoint
      Z'.isSelfAdjoint_modulus hZ'.modulus hfd_Z hrank1_Z hU_lim
  let C' : X →L[ℂ] X := C₀ * (↑M⁻¹ : X →L[ℂ] X)
  have hC'_mem : C' ∈ frakCInv Z' := by
    rw [frakCInv_eq_frakCPrime hZ', hMZ, frakCPrime_unit_mul]
    exact ⟨C₀, hC₀, rfl⟩
  refine ⟨C', hC'_mem, p, hp_lim, ?_⟩
  have hmul_lim : Filter.Tendsto
      (fun n ↦ (p n • (↑(U n)⁻¹ : X →L[ℂ] X)) * (↑M⁻¹ : X →L[ℂ] X)) Filter.atTop (𝓝 C') :=
    hp_inv.mul_const (↑M⁻¹ : X →L[ℂ] X)
  refine hmul_lim.congr fun n ↦ ?_
  have hinv_eq : (↑(U' n)⁻¹ : X →L[ℂ] X) =
      (↑(U n)⁻¹ : X →L[ℂ] X) * (↑M⁻¹ : X →L[ℂ] X) := by
    have hu : U' n = M * U n := by simp [U]
    rw [hu, mul_inv_rev, Units.val_mul]
  rw [hinv_eq, smul_mul_assoc]

private lemma one_mem_frakCInv_zero
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] :
    (1 : X →L[ℂ] X) ∈ frakCInv (0 : X →L[ℂ] X) := by
  have h0 : IsGenIndexZero (0 : X →L[ℂ] X) := by
    rw [isGenIndexZero_iff]
    let R := LinearMap.range ((0 : X →L[ℂ] X) : X →ₗ[ℂ] X)
    let K := LinearMap.ker ((0 : X →L[ℂ] X) : X →ₗ[ℂ] X)
    have hK : K = ⊤ := LinearMap.ker_zero
    have hR : R = ⊥ := LinearMap.range_zero
    have hclosed : IsClosed (R : Set X) := by
      rw [hR]
      exact isClosed_singleton
    have : IsClosed (R : Set X) := hclosed
    let topLIE : (⊤ : Submodule ℂ X) ≃ₗᵢ[ℂ] X :=
      { toLinearEquiv := Submodule.topEquiv
        norm_map' := fun _ ↦ rfl }
    let eK : K ≃ₗᵢ[ℂ] X :=
      (LinearIsometryEquiv.ofEq K (⊤ : Submodule ℂ X) hK).trans topLIE
    let eQ : (X ⧸ R) ≃ₗᵢ[ℂ] X :=
      R.quotientEquivOrthogonal.trans
        ((LinearIsometryEquiv.ofEq Rᗮ (⊤ : Submodule ℂ X)
          (by rw [hR, Submodule.bot_orthogonal_eq_top])).trans topLIE)
    exact ⟨(eK.trans eQ.symm).toContinuousLinearEquiv⟩
  rw [frakCInv_eq_frakCPrime h0, mem_frakCPrime_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp
  · ext x
    simp

private lemma zero_mem_frakCInv_of_finrank_ker_eq_zero
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z)
    (hfd : FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)))
    (h0 : Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) = 0) :
    (0 : X →L[ℂ] X) ∈ frakCInv Z := by
  have : FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) := hfd
  have hK_bot : LinearMap.ker (Z : X →ₗ[ℂ] X) = ⊥ := Submodule.finrank_eq_zero.mp h0
  obtain ⟨θ⟩ := hZ
  have hR_top : LinearMap.range (Z : X →ₗ[ℂ] X) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let q := Submodule.Quotient.mk (p := LinearMap.range (Z : X →ₗ[ℂ] X)) x
    have hsymm : θ.symm q = 0 := by
      apply Subtype.ext
      exact (Submodule.mem_bot ℂ).mp (hK_bot ▸ (θ.symm q).2)
    have hq0 : q = 0 := by
      calc
        q = θ (θ.symm q) := (θ.apply_symm_apply q).symm
        _ = θ 0 := by rw [hsymm]
        _ = 0 := map_zero θ
    exact (Submodule.Quotient.mk_eq_zero _).mp hq0
  rw [frakCInv_eq_frakCPrime ⟨θ⟩, mem_frakCPrime_iff]
  rw [hK_bot, hR_top]
  exact ⟨LinearMap.range_zero, LinearMap.ker_zero⟩

end SchurRescalingHelpers

section MainUnionTheorems

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Union representation of the modified local inf-boundedness set `frakSCup φ Z'` on a complex
Hilbert space `X`: when `Z'` has generalized index zero and either `Z' = 0` or
`dim_ℂ (ker Z') ≤ 1`, `frakSCup φ Z' = ⋃ C ∈ frakCInv Z', frakSCMod φ C Z'`. -/
theorem frakSCup_eq_biUnion_frakSCMod (φ : (X →L[ℂ] X) →L[ℂ] Y) {Z' : X →L[ℂ] X}
    (hZ' : IsGenIndexZero Z')
    (hker : Z' = 0 ∨
      (FiniteDimensional ℂ (LinearMap.ker (Z' : X →ₗ[ℂ] X)) ∧
        Module.finrank ℂ (LinearMap.ker (Z' : X →ₗ[ℂ] X)) ≤ 1)) :
    frakSCup φ Z' = ⋃ C ∈ frakCInv Z', frakSCMod φ C Z' := by
  refine Set.Subset.antisymm (fun A hA ↦ ?_) (biUnion_frakSCMod_subset_frakSCup φ Z')
  simp only [Set.mem_iUnion]
  rcases hker with rfl | ⟨hfd, hle⟩
  · exact ⟨1, one_mem_frakCInv_zero, by simp [mem_frakSCMod_iff]⟩
  · have hcases : Module.finrank ℂ (LinearMap.ker (Z' : X →ₗ[ℂ] X)) = 0 ∨
        Module.finrank ℂ (LinearMap.ker (Z' : X →ₗ[ℂ] X)) = 1 := by omega
    rcases hcases with h0 | h1
    · exact ⟨0, zero_mem_frakCInv_of_finrank_ker_eq_zero hZ' hfd h0,
        by simp [mem_frakSCMod_iff]⟩
    · rw [frakSCup_eq_biUnion_frakSPw] at hA
      simp only [Set.mem_iUnion, mem_frakSPw_iff] at hA
      obtain ⟨U', hU'_lim, M, hM⟩ := hA
      obtain ⟨C', hC'_mem, p, hp_lim, hp_inv⟩ :=
        exists_mem_frakCInv_and_tendsto_smul_inv hZ' hfd h1 hU'_lim
      refine ⟨C', hC'_mem, ?_⟩
      rw [mem_frakSCMod_iff]
      have hlim1 : Filter.Tendsto
          (fun n ↦ p n • φ ((U' n : X →L[ℂ] X) * A * ↑(U' n)⁻¹))
          Filter.atTop (𝓝 (φ (Z' * A * C'))) := by
        have hmul : Filter.Tendsto
            (fun n ↦ (U' n : X →L[ℂ] X) * A * (p n • (↑(U' n)⁻¹ : X →L[ℂ] X)))
            Filter.atTop (𝓝 (Z' * A * C')) :=
          (hU'_lim.mul_const A).mul hp_inv
        have hcomp := (φ.continuous.tendsto (Z' * A * C')).comp hmul
        refine hcomp.congr fun n ↦ ?_
        rw [Function.comp_apply, mul_smul_comm, map_smul]
      have hlim0 : Filter.Tendsto
          (fun n ↦ p n • φ ((U' n : X →L[ℂ] X) * A * ↑(U' n)⁻¹))
          Filter.atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hpM : Filter.Tendsto (fun n ↦ ‖p n‖ * (M : ℝ)) Filter.atTop (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hp_lim).mul_const (M : ℝ)
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hM.mono fun n hn ↦ ?_) hpM
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (norm_nonneg (p n))
      exact tendsto_nhds_unique hlim1 hlim0

/-- Kernel-image complement characterization of `A ∈ frakSCup φ Z`: on a complex Hilbert space `X`,
when `Z` has generalized index zero and either `Z = 0` or `dim_ℂ (ker Z) ≤ 1`, `A ∈ frakSCup φ Z`
if and only if there exists `C : X →L[ℂ] X` with `range C = ker Z`, `ker C = range Z`, and
`φ (Z * A * C) = 0`. -/
theorem intro_modified_cup_characterization (φ : (X →L[ℂ] X) →L[ℂ] Y) {Z : X →L[ℂ] X}
    (hZ : IsGenIndexZero Z)
    (hker : Z = 0 ∨
      (FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) ∧
        Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) ≤ 1))
    (A : X →L[ℂ] X) :
    A ∈ frakSCup φ Z ↔
      ∃ C : X →L[ℂ] X,
        LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) ∧
        LinearMap.ker (C : X →ₗ[ℂ] X) = LinearMap.range (Z : X →ₗ[ℂ] X) ∧
        φ (Z * A * C) = 0 := by
  rw [frakSCup_eq_biUnion_frakSCMod φ hZ hker, frakCInv_eq_frakCPrime hZ]
  simp only [Set.mem_iUnion, mem_frakCPrime_iff, mem_frakSCMod_iff, exists_prop, and_assoc]

/-- Dual union representation of `frakSCupModDual φ Z` on a complex Hilbert space `X`: when `Z` has
generalized index zero and either `Z = 0` or `dim_ℂ (ker Z) ≤ 1`,
`frakSCupModDual φ Z = ⋃ C ∈ frakCInv Z, frakSCModDual φ C Z`. -/
theorem frakSCupModDual_eq_biUnion_frakSCModDual (φ : (X →L[ℂ] X) →L[ℂ] Y) {Z : X →L[ℂ] X}
    (hZ : IsGenIndexZero Z)
    (hker : Z = 0 ∨
      (FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) ∧
        Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) ≤ 1)) :
    frakSCupModDual φ Z = ⋃ C ∈ frakCInv Z, frakSCModDual φ C Z := by
  refine Set.Subset.antisymm (fun A hA ↦ ?_) (biUnion_frakSCModDual_subset_frakSCupModDual φ Z)
  simp only [Set.mem_iUnion]
  rcases hker with rfl | ⟨hfd, hle⟩
  · exact ⟨1, one_mem_frakCInv_zero, by simp [mem_frakSCModDual_iff]⟩
  · have hcases : Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) = 0 ∨
        Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) = 1 := by omega
    rcases hcases with h0 | h1
    · exact ⟨0, zero_mem_frakCInv_of_finrank_ker_eq_zero hZ hfd h0,
        by simp [mem_frakSCModDual_iff]⟩
    · rw [mem_frakSCupModDual_iff, frakNCupModDual_lt_top_iff] at hA
      obtain ⟨M, hM⟩ := hA
      have hex : ∀ k : ℕ, ∃ v : (X →L[ℂ] X)ˣ,
          ‖(v : X →L[ℂ] X) - Z‖ < 1 / ((k : ℝ) + 1) ∧
            ‖φ ((↑v⁻¹ : X →L[ℂ] X) * A * (v : X →L[ℂ] X))‖₊ ≤ M :=
        fun k ↦ hM (1 / ((k : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos k))
      choose U' hU'_dist hU'_le using hex
      have hU'_lim : Filter.Tendsto (fun k ↦ (U' k : X →L[ℂ] X)) Filter.atTop (𝓝 Z) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [dist_eq_norm]
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
        have hleN : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
        exact (hU'_dist k).trans_le ((one_div_le_one_div_of_le hpos hleN).trans hN.le)
      obtain ⟨C', hC'_mem, p, hp_lim, hp_inv⟩ :=
        exists_mem_frakCInv_and_tendsto_smul_inv hZ hfd h1 hU'_lim
      refine ⟨C', hC'_mem, ?_⟩
      rw [mem_frakSCModDual_iff]
      have hlim1 : Filter.Tendsto
          (fun n ↦ p n • φ ((↑(U' n)⁻¹ : X →L[ℂ] X) * A * (U' n : X →L[ℂ] X)))
          Filter.atTop (𝓝 (φ (C' * A * Z))) := by
        have hmul : Filter.Tendsto
            (fun n ↦ (p n • (↑(U' n)⁻¹ : X →L[ℂ] X)) * A * (U' n : X →L[ℂ] X))
            Filter.atTop (𝓝 (C' * A * Z)) :=
          (hp_inv.mul_const A).mul hU'_lim
        have hcomp := (φ.continuous.tendsto (C' * A * Z)).comp hmul
        refine hcomp.congr fun n ↦ ?_
        rw [Function.comp_apply, smul_mul_assoc, smul_mul_assoc, map_smul]
      have hlim0 : Filter.Tendsto
          (fun n ↦ p n • φ ((↑(U' n)⁻¹ : X →L[ℂ] X) * A * (U' n : X →L[ℂ] X)))
          Filter.atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hpM : Filter.Tendsto (fun n ↦ ‖p n‖ * (M : ℝ)) Filter.atTop (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hp_lim).mul_const (M : ℝ)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpM
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hU'_le n) (norm_nonneg (p n))
      exact tendsto_nhds_unique hlim1 hlim0

end MainUnionTheorems

/-! ### Inclusion `frakSC ⊆ frakSCMod` and `frakSCup = frakSIdCup ↔ frakSCMod = frakSC` -/

section EquivalenceCriteria

/-- For any bounded linear map `φ : V →L[ℂ] X` on a complex normed algebra `V` and elements
`c z : V`, the unmodified two-sided annihilator `frakSC c z` is contained in `frakSCMod φ c z`. -/
theorem frakSC_subset_frakSCMod {V X : Type*} [NormedRing V] [NormedAlgebra ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (φ : V →L[ℂ] X) (c z : V) :
    frakSC c z ⊆ frakSCMod φ c z := by
  intro a ha
  rw [mem_frakSC_iff] at ha
  rw [mem_frakSCMod_iff, ha, map_zero]

/-- Unconditional forward direction: on any complex normed space `X`, if
`frakSCup φ Z = frakSIdCup Z`, then `frakSCMod φ C Z = frakSC C Z` for every polar residue
`C ∈ frakCInv Z`. -/
theorem forall_frakSCMod_eq_frakSC_of_frakSCup_eq
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {φ : (X →L[ℂ] X) →L[ℂ] Y} {Z : X →L[ℂ] X}
    (h : frakSCup φ Z = frakSIdCup Z) :
    ∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z := by
  intro C hC
  refine Set.Subset.antisymm ?_ (frakSC_subset_frakSCMod φ C Z)
  calc
    frakSCMod φ C Z ⊆ frakSCup φ Z := frakSCMod_subset_frakSCup φ hC
    _ = frakSIdCup Z := h
    _ = frakSC C Z := frakSIdCup_eq_frakSC_of_mem_frakCInv hC

/-- Characterization of `frakSCup φ Z = frakSIdCup Z` via residue-wise equality
`∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z` on a complex Hilbert space `X`, when `Z` has
generalized index zero and either `Z = 0` or `dim_ℂ (ker Z) ≤ 1`. -/
theorem frakSCup_eq_frakSIdCup_iff_forall_frakSCMod_eq
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (φ : (X →L[ℂ] X) →L[ℂ] Y) {Z : X →L[ℂ] X}
    (hZ : IsGenIndexZero Z)
    (hker : Z = 0 ∨
      (FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) ∧
        Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) ≤ 1)) :
    frakSCup φ Z = frakSIdCup Z ↔ ∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z := by
  refine ⟨forall_frakSCMod_eq_frakSC_of_frakSCup_eq, fun hC_eq ↦ ?_⟩
  rw [frakSCup_eq_biUnion_frakSCMod φ hZ hker]
  have hcongr : (⋃ C ∈ frakCInv Z, frakSCMod φ C Z) = ⋃ _ ∈ frakCInv Z, frakSIdCup Z :=
    Set.iUnion₂_congr fun C hC ↦ (hC_eq C hC).trans (frakSIdCup_eq_frakSC_of_mem_frakCInv hC).symm
  rw [hcongr, Set.biUnion_const (frakCInv_nonempty_of_isGenIndexZero hZ)]

/-- Union-formula derivation of `frakSCup (hadamardStdMod (offDiagOnesMatrix n)) Z = frakSIdCup Z`
on `ℂ^n` when `Z = 0` or `dim_ℂ (ker Z) ≤ 1`, collapsing `⋃ C ∈ frakCInv Z, frakSCMod φ C Z` via
`frakSCMod_offDiagOnes_eq_frakSC`. -/
theorem frakSCup_offDiagOnes_eq_frakSIdCup_via_union {n : ℕ}
    {Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hker : Z = 0 ∨
      Module.finrank ℂ
        (LinearMap.ker (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) ≤ 1) :
    frakSCup (hadamardStdMod (offDiagOnesMatrix n)) Z = frakSIdCup Z := by
  have hZ : IsGenIndexZero Z := isGenIndexZero_of_finiteDimensional Z
  have hker' : Z = 0 ∨
      (FiniteDimensional ℂ
          (LinearMap.ker (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) ∧
        Module.finrank ℂ
          (LinearMap.ker (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) ≤ 1) :=
    hker.imp id fun hle ↦ ⟨inferInstance, hle⟩
  exact (frakSCup_eq_frakSIdCup_iff_forall_frakSCMod_eq
    (hadamardStdMod (offDiagOnesMatrix n)) hZ hker').mpr
    fun C hC ↦ frakSCMod_offDiagOnes_eq_frakSC (cInv_mul_of_mem_frakCInv hC)

/-- Non-degenerate standing-hypothesis witness on `EuclideanSpace ℂ (Fin 2)` for the corank-`1`
modified inf-boundedness union theorems: `diagProjOp 2 1` is nonzero, singular, has generalized
index zero and one-dimensional kernel, `hadamardStdMod (offDiagOnesMatrix 2)` is neither `0` nor
`1`, and both primal and dual modified union identities hold. -/
theorem exists_nondegenerate_corank_le_one_modified_witness :
    ∃ (Z : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →L[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      Z ≠ 0 ∧ ¬ IsUnit Z ∧ IsGenIndexZero Z ∧
      Module.finrank ℂ
        (LinearMap.ker (Z : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) = 1 ∧
      φ ≠ 0 ∧ φ ≠ 1 ∧
      frakSCup φ Z = ⋃ C ∈ frakCInv Z, frakSCMod φ C Z ∧
      frakSCupModDual φ Z = ⋃ C ∈ frakCInv Z, frakSCModDual φ C Z := by
  let E := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  let Z : E := diagProjOp 2 1
  let φ : E →L[ℂ] E := hadamardStdMod (offDiagOnesMatrix 2)
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have hv : (Z (EuclideanSpace.single 0 (1 : ℂ))) 0 = 0 := by rw [h0]; rfl
    rw [show Z = diagProjOp 2 1 from rfl, diagProjOp_apply_coordinate] at hv
    split_ifs at hv with hlt
    · simp at hv
    · exact absurd (by decide : ((0 : Fin 2) : ℕ) < 1) hlt
  have hZ_not_unit : ¬ IsUnit Z := by
    rintro ⟨u, hu⟩
    have hmul : (↑u⁻¹ : E) * Z = 1 := by
      rw [← hu]
      exact u.inv_val
    have h1 : (↑u⁻¹ : E) (Z (EuclideanSpace.single 1 (1 : ℂ))) =
        EuclideanSpace.single 1 (1 : ℂ) := by
      change ((↑u⁻¹ : E) * Z) (EuclideanSpace.single 1 (1 : ℂ)) = EuclideanSpace.single 1 (1 : ℂ)
      rw [hmul]; rfl
    have hZ1 : Z (EuclideanSpace.single 1 (1 : ℂ)) = 0 := by
      ext i
      rw [show Z = diagProjOp 2 1 from rfl, diagProjOp_apply_coordinate]
      split_ifs with hi
      · have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp [EuclideanSpace.single, h01]
      · rfl
    rw [hZ1, map_zero] at h1
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h1
    simp [EuclideanSpace.single] at hcoord
  have hZ_gen : IsGenIndexZero Z := isGenIndexZero_of_finiteDimensional Z
  have hker1 : Module.finrank ℂ
      (LinearMap.ker (Z : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) = 1 := by
    have hR := finrank_range_diagProjOp (n := 2) (m := 1) (by decide)
    have hKR := LinearMap.finrank_range_add_finrank_ker
      (diagProjOp 2 1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
    rw [hR, finrank_euclideanSpace_fin] at hKR
    change Module.finrank ℂ
      (LinearMap.ker
        (diagProjOp 2 1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) = 1
    omega
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have hφ_ne_zero : φ ≠ 0 := by
    intro h0
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r s : Fin 2 ↦ if r = 0 ∧ s = 1 then 1 else 0
    let A₀ : E := (Matrix.toLin b₂ b₂ M₀).toContinuousLinearMap
    have hmat : LinearMap.toMatrix b₂ b₂ (φ A₀).toLinearMap = 0 := by rw [h0]; simp
    rw [show φ = hadamardStdMod (offDiagOnesMatrix 2) from rfl, hadamardStdMod_def,
      toMatrix_hadamardModOfBasis] at hmat
    have hA₀ : LinearMap.toMatrix b₂ b₂ A₀.toLinearMap = M₀ := by simp [A₀]
    rw [hA₀] at hmat
    have h01 := congrFun (congrFun hmat 0) 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simp [Matrix.hadamard_apply, offDiagOnesMatrix_apply, M₀, hne] at h01
  have hφ_ne_one : φ ≠ 1 := by
    intro h1
    have hmat : LinearMap.toMatrix b₂ b₂ (φ (1 : E)).toLinearMap =
        LinearMap.toMatrix b₂ b₂ (1 : E).toLinearMap := by
      rw [h1]; rfl
    rw [show φ = hadamardStdMod (offDiagOnesMatrix 2) from rfl, hadamardStdMod_def,
      toMatrix_hadamardModOfBasis, ContinuousLinearMap.toLinearMap_one,
      LinearMap.toMatrix_one] at hmat
    have h00 := congrFun (congrFun hmat 0) 0
    simp [Matrix.hadamard_apply, offDiagOnesMatrix_apply] at h00
  exact ⟨Z, φ, hZ_ne, hZ_not_unit, hZ_gen, hker1, hφ_ne_zero, hφ_ne_one,
    frakSCup_eq_biUnion_frakSCMod φ hZ_gen (Or.inr ⟨inferInstance, hker1.le⟩),
    frakSCupModDual_eq_biUnion_frakSCModDual φ hZ_gen (Or.inr ⟨inferInstance, hker1.le⟩)⟩

end EquivalenceCriteria

/-! ### Necessity of Infinite Unions Over `frakCInv Z` -/

section InfiniteUnionExample

/-- Rank-1 diagonal projector `diag(1, 0, 0)` on `EuclideanSpace ℂ (Fin 3)` witnessing that no
single residue (nor any finite subset of `frakCInv`) suffices to represent `frakSCup`. -/
def exampleZ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  diagProjOp 3 1

theorem exampleZ_def : exampleZ = diagProjOp 3 1 := by rfl

/-- Single-entry `3 × 3` Hadamard mask `E_{1,3}` (`1` at entry `(0, 2)` and `0` elsewhere). -/
def exampleH : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single 0 2 1

theorem exampleH_def : exampleH = Matrix.single 0 2 1 := by rfl

private def frakSCModSubmodule {V Y : Type*} [NormedRing V] [NormedAlgebra ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (φ : V →L[ℂ] Y) (c z : V) : Submodule ℂ V where
  carrier := frakSCMod φ c z
  zero_mem' := by simp [mem_frakSCMod_iff]
  add_mem' {a b} ha hb := by
    rw [mem_frakSCMod_iff] at ha hb ⊢
    rw [mul_add, add_mul, map_add, ha, hb, add_zero]
  smul_mem' r {a} ha := by
    rw [mem_frakSCMod_iff] at ha ⊢
    rw [mul_smul_comm, smul_mul_assoc, map_smul, ha, smul_zero]

private lemma submodule_le_of_subset_biUnion {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (U : Submodule ℂ E) (S : ι → Submodule ℂ E) :
    ∀ (F : Finset ι), (U : Set E) ⊆ (⋃ i ∈ F, (S i : Set E)) → ∃ i ∈ F, U ≤ S i := by
  classical
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro hsub
    exact False.elim (by simpa using hsub U.zero_mem)
  | @insert a s ha ih =>
    intro hsub
    by_cases hUa : U ≤ S a
    · exact ⟨a, Finset.mem_insert_self a s, hUa⟩
    · by_cases hUs : (U : Set E) ⊆ ⋃ i ∈ s, (S i : Set E)
      · obtain ⟨i, hi, hle⟩ := ih hUs
        exact ⟨i, Finset.mem_insert_of_mem hi, hle⟩
      · exfalso
        have hx_ex : ∃ x ∈ U, x ∉ S a := by
          by_contra! h
          exact hUa h
        obtain ⟨x, hxU, hxSa⟩ := hx_ex
        obtain ⟨y, hyU, hy_not_s⟩ := Set.not_subset.mp hUs
        have hy_mem_insert : y ∈ ⋃ i ∈ insert a s, (S i : Set E) := hsub hyU
        rw [Finset.set_biUnion_insert] at hy_mem_insert
        have hySa : y ∈ S a := hy_mem_insert.resolve_right hy_not_s
        let line (m : Fin (s.card + 1)) : E := y + ((m.1 + 1 : ℕ) : ℂ) • x
        have hline_s : ∀ m : Fin (s.card + 1), ∃ i : s, line m ∈ S i.1 := by
          intro m
          have hmU : line m ∈ U := U.add_mem hyU (U.smul_mem _ hxU)
          have hmem := hsub hmU
          rw [Finset.set_biUnion_insert] at hmem
          have hnot_a : line m ∉ S a := by
            intro hma
            have hsmul : ((m.1 + 1 : ℕ) : ℂ) • x ∈ S a := by
              simpa [line, add_sub_cancel_left] using (S a).sub_mem hma hySa
            have hne : ((m.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m.1)
            have hsmul' := (S a).smul_mem ((m.1 + 1 : ℕ) : ℂ)⁻¹ hsmul
            have hx_in : x ∈ S a := by
              rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul'
            exact hxSa hx_in
          have hms : line m ∈ ⋃ i ∈ s, (S i : Set E) := hmem.resolve_left hnot_a
          simp only [Set.mem_iUnion] at hms
          obtain ⟨i, hi, hmi⟩ := hms
          exact ⟨⟨i, hi⟩, hmi⟩
        choose idx hidx using hline_s
        have hcard : Fintype.card s < Fintype.card (Fin (s.card + 1)) := by
          simp
        obtain ⟨m₁, m₂, hm_ne, hidx_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard
        let i₀ : s := idx m₁
        have hm₁ : line m₁ ∈ S i₀.1 := hidx m₁
        have hm₂ : line m₂ ∈ S i₀.1 := by
          dsimp [i₀]
          rw [hidx_eq]
          exact hidx m₂
        have hdiff : (((m₁.1 + 1 : ℕ) : ℂ) - ((m₂.1 + 1 : ℕ) : ℂ)) • x ∈ S i₀.1 := by
          have hsub' := (S i₀.1).sub_mem hm₁ hm₂
          have heq : line m₁ - line m₂ =
              (((m₁.1 + 1 : ℕ) : ℂ) - ((m₂.1 + 1 : ℕ) : ℂ)) • x := by
            dsimp [line]
            rw [sub_smul]
            abel
          rwa [heq] at hsub'
        have hc_ne : (((m₁.1 + 1 : ℕ) : ℂ) - ((m₂.1 + 1 : ℕ) : ℂ)) ≠ 0 := by
          intro h0
          have hnat : m₁.1 + 1 = m₂.1 + 1 := Nat.cast_injective (sub_eq_zero.mp h0)
          exact hm_ne (Fin.ext (Nat.succ.inj hnat))
        have hx_i₀ : x ∈ S i₀.1 := by
          have hsmul' := (S i₀.1).smul_mem (((m₁.1 + 1 : ℕ) : ℂ) - ((m₂.1 + 1 : ℕ) : ℂ))⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul'
        have hy_i₀ : y ∈ S i₀.1 := by
          simpa [line, add_sub_cancel_right] using
            (S i₀.1).sub_mem hm₁ ((S i₀.1).smul_mem ((m₁.1 + 1 : ℕ) : ℂ) hx_i₀)
        exact hy_not_s (Set.mem_biUnion i₀.2 hy_i₀)

/-- If a finite union `⋃ c ∈ F, frakSCMod φ c z` covers the entire complex normed algebra `V`, then
already a single `c ∈ F` satisfies `frakSCMod φ c z = Set.univ`. -/
theorem exists_mem_frakSCMod_eq_univ_of_biUnion_eq_univ
    {V Y : Type*} [NormedRing V] [NormedAlgebra ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (φ : V →L[ℂ] Y) (z : V) (F : Finset V)
    (huniv : (⋃ c ∈ F, frakSCMod φ c z) = Set.univ) :
    ∃ c ∈ F, frakSCMod φ c z = Set.univ := by
  have hsub : ((⊤ : Submodule ℂ V) : Set V) ⊆ ⋃ c ∈ F, (frakSCModSubmodule φ c z : Set V) := by
    change Set.univ ⊆ ⋃ c ∈ F, frakSCMod φ c z
    rw [huniv]
  obtain ⟨c, hcF, htop⟩ :=
    submodule_le_of_subset_biUnion ⊤ (fun c ↦ frakSCModSubmodule φ c z) F hsub
  refine ⟨c, hcF, Set.eq_univ_iff_forall.mpr fun a ↦ htop Submodule.mem_top⟩

private lemma mem_frakSCMod_exampleH_exampleZ_iff
    (C A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    A ∈ frakSCMod (hadamardStdMod exampleH) C exampleZ ↔
      (A (C (EuclideanSpace.single 2 1))) 0 = 0 := by
  let b₃ := (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis
  rw [mem_frakSCMod_iff, hadamardStdMod_def]
  have hinj : Function.Injective
      (LinearMap.toMatrix b₃ b₃ ∘ ContinuousLinearMap.toLinearMap) :=
    (LinearMap.toMatrix b₃ b₃).injective.comp ContinuousLinearMap.coe_injective
  rw [← hinj.eq_iff, Function.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toLinearMap_zero, map_zero, toMatrix_hadamardModOfBasis, exampleH_def]
  have hhad (M : Matrix (Fin 3) (Fin 3) ℂ) :
      Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ) ⊙ M = 0 ↔ M 0 2 = 0 := by
    constructor
    · intro h
      simpa [Matrix.hadamard_apply] using congrFun (congrFun h 0) 2
    · intro h02
      ext i j
      rw [Matrix.hadamard_apply, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, h02]
  rw [hhad, LinearMap.toMatrix_apply]
  have hb2 : b₃ 2 = EuclideanSpace.single 2 1 := by
    ext k
    simp [b₃, EuclideanSpace.basisFun_apply]
  have hrepr : ∀ v : EuclideanSpace ℂ (Fin 3), b₃.repr v 0 = v 0 := fun v ↦ by
    simp [b₃]
  rw [hb2, hrepr]
  change exampleZ (A (C (EuclideanSpace.single 2 1))) 0 = 0 ↔ _
  rw [exampleZ_def, diagProjOp_apply_coordinate]
  simp

private def exampleBlockOp (x y z w : ℂ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) <| Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 1, 1 => x
    | 1, 2 => y
    | 2, 1 => z
    | 2, 2 => w
    | _, _ => 0

private lemma exampleBlockOp_apply (x y z w : ℂ) (u : EuclideanSpace ℂ (Fin 3)) :
    exampleBlockOp x y z w u 0 = 0 ∧
      exampleBlockOp x y z w u 1 = x * u 1 + y * u 2 ∧
      exampleBlockOp x y z w u 2 = z * u 1 + w * u 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [exampleBlockOp, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma exampleBlockOp_mem_frakCInv {x y z w : ℂ} (hdet : x * w - y * z ≠ 0) :
    exampleBlockOp x y z w ∈ frakCInv exampleZ := by
  rw [frakCInv_eq_frakCPrime (isGenIndexZero_of_finiteDimensional exampleZ), mem_frakCPrime_iff]
  refine ⟨?_, ?_⟩
  · ext v
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, exampleZ_def,
      mem_ker_diagProjOp_iff]
    constructor
    · rintro ⟨u, rfl⟩ i hi
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      exact (exampleBlockOp_apply x y z w u).1
    · intro hv
      have hv0 : v 0 = 0 := hv 0 (by decide)
      let Δ := x * w - y * z
      let u : EuclideanSpace ℂ (Fin 3) :=
        WithLp.toLp 2 fun i : Fin 3 ↦
          match i with
          | 0 => 0
          | 1 => Δ⁻¹ * (w * v 1 - y * v 2)
          | 2 => Δ⁻¹ * (-z * v 1 + x * v 2)
      refine ⟨u, ?_⟩
      obtain ⟨hc0, hc1, hc2⟩ := exampleBlockOp_apply x y z w u
      ext i
      fin_cases i
      · exact hc0.trans hv0.symm
      · change exampleBlockOp x y z w u 1 = v 1
        rw [hc1]
        have hu1 : u 1 = Δ⁻¹ * (w * v 1 - y * v 2) := rfl
        have hu2 : u 2 = Δ⁻¹ * (-z * v 1 + x * v 2) := rfl
        rw [hu1, hu2]
        have halg : x * (Δ⁻¹ * (w * v 1 - y * v 2)) + y * (Δ⁻¹ * (-z * v 1 + x * v 2)) =
            (Δ * Δ⁻¹) * v 1 := by dsimp [Δ]; ring
        rw [halg, mul_inv_cancel₀ hdet, one_mul]
      · change exampleBlockOp x y z w u 2 = v 2
        rw [hc2]
        have hu1 : u 1 = Δ⁻¹ * (w * v 1 - y * v 2) := rfl
        have hu2 : u 2 = Δ⁻¹ * (-z * v 1 + x * v 2) := rfl
        rw [hu1, hu2]
        have halg : z * (Δ⁻¹ * (w * v 1 - y * v 2)) + w * (Δ⁻¹ * (-z * v 1 + x * v 2)) =
            (Δ * Δ⁻¹) * v 2 := by dsimp [Δ]; ring
        rw [halg, mul_inv_cancel₀ hdet, one_mul]
  · ext u
    simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    obtain ⟨hc0, hc1, hc2⟩ := exampleBlockOp_apply x y z w u
    constructor
    · intro hu
      have h1 : x * u 1 + y * u 2 = 0 := hc1.symm.trans (by rw [hu]; rfl)
      have h2 : z * u 1 + w * u 2 = 0 := hc2.symm.trans (by rw [hu]; rfl)
      have hu1_mul : (x * w - y * z) * u 1 =
          w * (x * u 1 + y * u 2) - y * (z * u 1 + w * u 2) := by ring
      have hu2_mul : (x * w - y * z) * u 2 =
          x * (z * u 1 + w * u 2) - z * (x * u 1 + y * u 2) := by ring
      have hu1 : u 1 = 0 := by
        rw [h1, h2, mul_zero, mul_zero, sub_zero] at hu1_mul
        exact (mul_eq_zero.mp hu1_mul).resolve_left hdet
      have hu2 : u 2 = 0 := by
        rw [h1, h2, mul_zero, mul_zero, sub_zero] at hu2_mul
        exact (mul_eq_zero.mp hu2_mul).resolve_left hdet
      refine ⟨u, ?_⟩
      ext i
      rw [exampleZ_def, diagProjOp_apply_coordinate]
      fin_cases i
      · simp
      · simpa using hu1.symm
      · simpa using hu2.symm
    · rintro ⟨w₀, rfl⟩
      have hw1 : (exampleZ w₀) 1 = 0 := by
        rw [exampleZ_def, diagProjOp_apply_coordinate]
        simp
      have hw2 : (exampleZ w₀) 2 = 0 := by
        rw [exampleZ_def, diagProjOp_apply_coordinate]
        simp
      ext i
      fin_cases i
      · exact hc0
      · change exampleBlockOp x y z w (exampleZ w₀) 1 = 0
        rw [hc1, hw1, hw2, mul_zero, mul_zero, add_zero]
      · change exampleBlockOp x y z w (exampleZ w₀) 2 = 0
        rw [hc2, hw1, hw2, mul_zero, mul_zero, add_zero]

/-- For `exampleZ = diag(1, 0, 0)` and `exampleH = E_{1,3}`, every operator on `ℂ³` belongs to
`frakSCup (hadamardStdMod exampleH) exampleZ`. -/
theorem frakSCup_exampleZ_eq_univ :
    frakSCup (hadamardStdMod exampleH) exampleZ = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun A ↦ biUnion_frakSCMod_subset_frakSCup _ _ ?_
  simp only [Set.mem_iUnion]
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let a₁ : ℂ := (A e₁) 0
  let a₂ : ℂ := (A e₂) 0
  by_cases ha₂ : a₂ = 0
  · refine ⟨exampleBlockOp 1 0 0 1, exampleBlockOp_mem_frakCInv (by norm_num), ?_⟩
    rw [mem_frakSCMod_exampleH_exampleZ_iff]
    have hce : exampleBlockOp 1 0 0 1 e₂ = e₂ := by
      obtain ⟨h0, h1, h2⟩ := exampleBlockOp_apply 1 0 0 1 e₂
      ext i
      fin_cases i
      · simpa [e₂] using h0
      · simpa [e₂] using h1
      · simpa [e₂] using h2
    rw [hce]
    exact ha₂
  · refine ⟨exampleBlockOp 0 a₂ 1 (-a₁),
      exampleBlockOp_mem_frakCInv (by simpa using ha₂), ?_⟩
    rw [mem_frakSCMod_exampleH_exampleZ_iff]
    have hce : exampleBlockOp 0 a₂ 1 (-a₁) e₂ = a₂ • e₁ + (-a₁) • e₂ := by
      obtain ⟨h0, h1, h2⟩ := exampleBlockOp_apply 0 a₂ 1 (-a₁) e₂
      ext i
      fin_cases i
      · simpa [e₁, e₂] using h0
      · simpa [e₁, e₂] using h1
      · simpa [e₁, e₂] using h2
    rw [hce, map_add, map_smul, map_smul]
    change a₂ * a₁ + (-a₁) * a₂ = 0
    ring

/-- For every polar residue `C ∈ frakCInv exampleZ`, the modified annihilator
`frakSCMod (hadamardStdMod exampleH) C exampleZ` is a proper subset of `End(ℂ³)`. -/
theorem frakSCMod_exampleZ_ne_univ
    {C : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)}
    (hC : C ∈ frakCInv exampleZ) :
    frakSCMod (hadamardStdMod exampleH) C exampleZ ≠ Set.univ := by
  rw [frakCInv_eq_frakCPrime (isGenIndexZero_of_finiteDimensional exampleZ),
    mem_frakCPrime_iff] at hC
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he₂_not_range :
      e₂ ∉ LinearMap.range
        (exampleZ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    rintro ⟨u, hu⟩
    have h2 : (exampleZ u) 2 = e₂ 2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) hu
    rw [exampleZ_def, diagProjOp_apply_coordinate] at h2
    simp [e₂] at h2
  have hw_ne : C e₂ ≠ 0 := by
    intro h0
    have hmem : e₂ ∈ LinearMap.ker
        (C : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := h0
    rw [hC.2] at hmem
    exact he₂_not_range hmem
  have hex_k : ∃ k : Fin 3, (C e₂) k ≠ 0 := by
    by_contra! hall
    exact hw_ne (by ext k; exact hall k)
  obtain ⟨k, hk⟩ := hex_k
  let A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) (Matrix.single 0 k 1)
  intro huniv
  have hA_mem : A ∈ frakSCMod (hadamardStdMod exampleH) C exampleZ :=
    huniv.symm ▸ Set.mem_univ A
  rw [mem_frakSCMod_exampleH_exampleZ_iff] at hA_mem
  have hA_val : (A (C e₂)) 0 = (C e₂) k := by
    rw [show A = (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) (Matrix.single 0 k 1) from rfl,
      Matrix.toEuclideanCLM_apply_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have h0 : Matrix.single (0 : Fin 3) k (1 : ℂ) 0 j = 0 := by
        simp [Matrix.single, hjk.symm]
      rw [h0, zero_mul]
    · intro hk_univ
      exact absurd (Finset.mem_univ k) hk_univ
  exact hk (hA_val ▸ hA_mem)

/-- Explicit `3 × 3` Hadamard example showing that `frakSCup (hadamardStdMod exampleH) exampleZ`
equals all of `End(ℂ³)`, whereas `frakSCMod (hadamardStdMod exampleH) C exampleZ` is strictly
smaller than `End(ℂ³)` for every single `C ∈ frakCInv exampleZ`. -/
theorem example_infinite_union_necessary :
    frakSCup (hadamardStdMod exampleH) exampleZ = Set.univ ∧
      ∀ C ∈ frakCInv exampleZ, frakSCMod (hadamardStdMod exampleH) C exampleZ ≠ Set.univ :=
  ⟨frakSCup_exampleZ_eq_univ, fun _ hC ↦ frakSCMod_exampleZ_ne_univ hC⟩

/-- No finite subset `F ⊆ frakCInv exampleZ` can represent
`frakSCup (hadamardStdMod exampleH) exampleZ` as `⋃ C ∈ F, frakSCMod (hadamardStdMod exampleH) C
exampleZ`. -/
theorem example_no_finite_subset_represents
    (F : Finset (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)))
    (hF : (↑F : Set (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) ⊆
      frakCInv exampleZ) :
    (⋃ C ∈ F, frakSCMod (hadamardStdMod exampleH) C exampleZ) ≠
      frakSCup (hadamardStdMod exampleH) exampleZ := by
  rw [frakSCup_exampleZ_eq_univ]
  intro huniv
  obtain ⟨C, hCF, hC_univ⟩ :=
    exists_mem_frakSCMod_eq_univ_of_biUnion_eq_univ (hadamardStdMod exampleH) exampleZ F huniv
  exact frakSCMod_exampleZ_ne_univ (hF hCF) hC_univ

end InfiniteUnionExample

end

end Papers.arxiv_2410_19161
