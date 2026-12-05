

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rubén Medina, Andrés Quilis, "Non-uniformly
   continuous nearest point maps", arXiv:2402.04747, https://arxiv.org/abs/2402.04747. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04747.Blueprint

import PaperLib.Analysis.NormedSpace.WeakStarAuerbach
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Locally Uniformly Convex Renormings with Non-Uniformly Continuous Nearest Point Maps

This module formalizes Section 3 (`Proof of main theorem`) of R. Medina and A. Quilis,
*Non-uniformly continuous nearest point maps*
(`Non_uniformly_continuous_NPM.tex`, lines 468–534):

- **Countable blueprint approximation family and final supremum renorming**:
  `finalRenormStep`, `finalRenormTol`, `finalRenormTerm`,
  and `finalRenorm` ($\vertiii{x}_\rho$), establishing two-sided equivalence bounds
  $(1 - \rho / 8)^{-1} \|x\| \le \vertiii{x}_\rho \le (1 - \rho / 8)^{-1} (1 - \rho)^{-1} \|x\|$,
  local uniform convexity via Lovaglia's criterion and weak-* null exhaustion on compact dual
  slices, and non-uniform continuity of every nearest point map onto a nontrivial compact convex
  subset.
- **Section 3 main theorem and bounded-ball modulus separation**:
  `Papers.arxiv_2402_04747.mainTheorem_finalRenorm`,
  `Papers.arxiv_2402_04747.exists_points_chebyshevProj_sep_of_compact_convex`,
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_closedBall_of_compact_convex`, and
  `not_uniformContinuousOn_unitBall_of_subset` (providing the sharp repairs of the
  post-main-theorem `Remark`, with `Theorem A` and literal errata disproofs in
  `Papers/arxiv_2402_04747/TheoremA.lean`).

## Main declarations

- `finalBaseVec`, `finalBaseDual`, `finalDirVec`,
  `finalRenormStep`, `finalRenormTol`, `finalRenormTerm`,
  `finalRenorm`: Auerbach slice system, partition parameters, LUR approximations
  $\|\cdot\|_n$, and final supremum seminorm $\vertiii{\cdot}_\rho$.
- `Papers.arxiv_2402_04747.finalRenormStep_def`, `Papers.arxiv_2402_04747.finalRenormTol_def`,
  `Papers.arxiv_2402_04747.finalRenormTerm_approx`, `Papers.arxiv_2402_04747.finalRenorm_def`,
  `finalRenorm_apply`, `finalRenorm_bounds`: defining formulas and
  approximation/equivalence estimates.
- `isDefinite_finalRenorm`, `isEquivalentToNorm_finalRenorm`,
  `completeSpace_finalRenorm`, `separableSpace_finalRenorm`,
  `not_finiteDimensional_finalRenorm`, `finalRenormEquiv`,
  `Papers.arxiv_2402_04747.norm_mul_norm_symm_finalRenormEquiv_le`,
  `Papers.arxiv_2402_04747.banachMazurDist_finalRenorm_le`: completeness, separability, infinite
  dimensionality, and $(1 - \rho)^{-1}$-isomorphism distortion bounds.
- `Papers.arxiv_2402_04747.isLocallyUniformlyConvex_finalRenorm`,
  `Papers.arxiv_2402_04747.exists_points_chebyshevProj_sep_of_compact_convex`,
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_closedBall_of_compact_convex`,
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_unitBall_of_subset`,
  `Papers.arxiv_2402_04747.chebyshevProj_finalRenorm_not_uniformContinuous`,
  `mainTheorem_finalRenorm`: LUR property, sharp bounded-ball non-uniform continuity
  estimates, and full Section 3 main theorem.

## Source correspondence

Source file: `Non_uniformly_continuous_NPM.tex`:
- `\label{main}` (`lines 468–501`) and `\label{eq:LUR_norms_app_alpha}`,
  `\label{eq:Definition_final_norm}`: `finalBaseVec`, `finalBaseDual`,
  `finalDirVec`, `finalRenormStep`, `finalRenormTol`,
  `finalRenormTerm`, `finalRenorm`, `finalRenorm_def`,
  `Papers.arxiv_2402_04747.finalRenorm_apply`, `Papers.arxiv_2402_04747.finalRenormTerm_approx`.
- `\label{eq:Final_norm_eq}` (`line 510`): `Papers.arxiv_2402_04747.finalRenorm_bounds`.
- `\label{Th:Main_Theorem}` (`lines 504–529`): `isLocallyUniformlyConvex_finalRenorm`,
  `Papers.arxiv_2402_04747.chebyshevProj_finalRenorm_not_uniformContinuous`,
  `Papers.arxiv_2402_04747.mainTheorem_finalRenorm`, `Papers.arxiv_2402_04747.finalRenormEquiv`,
  `Papers.arxiv_2402_04747.norm_mul_norm_symm_finalRenormEquiv_le`,
  `Papers.arxiv_2402_04747.banachMazurDist_finalRenorm_le`.
- `Remark` (`lines 531–534`): repaired sharply by
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_closedBall_of_compact_convex` and
  `Papers.arxiv_2402_04747.not_uniformContinuousOn_unitBall_of_subset` (literal refutations live in
  `Papers/arxiv_2402_04747/TheoremA.lean`).
-/

public section

open Bornology Filter Metric NormedSpace Set
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2402_04747

/-! ### Countable Blueprint Family and Final Supremum Renorming -/

section FinalRenormSetup

private lemma nontrivial_of_not_finiteDimensional {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) : Nontrivial X := by
  by_contra hnot
  have hsub : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnot
  have hfin : Finite X := Finite.of_subsingleton
  exact hinf inferInstance

private lemma nonempty_unitSphere_of_not_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) :
    Nonempty ↥(Metric.sphere (0 : X) 1) := by
  have : Nontrivial X := nontrivial_of_not_finiteDimensional hinf
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hu₀ : ‖x₀‖⁻¹ • x₀ ∈ Metric.sphere (0 : X) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  exact ⟨⟨‖x₀‖⁻¹ • x₀, hu₀⟩⟩

private noncomputable def denseSpherePair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) :
    { u : ℕ → ↥(Metric.sphere (0 : X) 1) // DenseRange u } := by
  have := nonempty_unitSphere_of_not_finiteDimensional hinf
  exact ⟨Classical.choose (TopologicalSpace.exists_dense_seq ↥(Metric.sphere (0 : X) 1)),
    Classical.choose_spec (TopologicalSpace.exists_dense_seq ↥(Metric.sphere (0 : X) 1))⟩

private noncomputable def denseSphereSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) :
    ℕ → ↥(Metric.sphere (0 : X) 1) :=
  (denseSpherePair hinf).1

private lemma denseSphereSeq_denseRange {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) :
    DenseRange (denseSphereSeq hinf) :=
  (denseSpherePair hinf).2

private lemma denseSphereSeq_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (k : ℕ) :
    ‖(denseSphereSeq hinf k).1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (denseSphereSeq hinf k).2

private noncomputable def dayAuerbachPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) :
    { p : (ℕ → X) × (ℕ → StrongDual ℝ X) //
      IsAuerbachSystem ℝ p.1 p.2 ∧ ∀ x : X, Tendsto (fun n ↦ p.2 n x) atTop (𝓝 0) } := by
  have hex := exists_isAuerbachSystem_and_tendsto_weakStar_zero ℝ hinf
  exact ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
    Classical.choose_spec (Classical.choose_spec hex)⟩

/-- Unit vectors $(e_n)_{n \in \mathbb{N}}$ of Day's weak-* null Auerbach system on `X`. -/
noncomputable def finalBaseVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) : X :=
  (dayAuerbachPair hinf).1.1 n

/-- Dual functionals $(e^*_n)_{n \in \mathbb{N}}$ of Day's weak-* null Auerbach system on `X`. -/
noncomputable def finalBaseDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    StrongDual ℝ X :=
  (dayAuerbachPair hinf).1.2 n

private lemma finalBase_isAuerbachSystem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) :
    IsAuerbachSystem ℝ (finalBaseVec hinf) (finalBaseDual hinf) :=
  (dayAuerbachPair hinf).2.1

private lemma finalBaseDual_tendsto_weakStar_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X)
    (x : X) :
    Tendsto (fun n ↦ finalBaseDual hinf n x) atTop (𝓝 0) :=
  (dayAuerbachPair hinf).2.2 x

/-- Unit direction vector $v_n \in S_X$ assigned to the $n$-th partition slice, repeating a
dense sequence on each fiber $A_i = \{n \mid n.\mathrm{unpair}.1 = i\}$. -/
noncomputable def finalDirVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) : X :=
  (denseSphereSeq hinf (Nat.unpair (Nat.unpair n).2).1).1

private lemma norm_finalDirVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    ‖finalDirVec hinf n‖ = 1 :=
  denseSphereSeq_norm hinf _

private noncomputable def finalDirDualPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    { f : StrongDual ℝ X // ‖f‖ = 1 ∧ f (finalDirVec hinf n) = 1 } := by
  have hne : ‖finalDirVec hinf n‖ ≠ 0 := by rw [norm_finalDirVec hinf n]; exact one_ne_zero
  have hs := Classical.choose_spec (exists_dual_vector ℝ (finalDirVec hinf n) hne)
  exact ⟨Classical.choose (exists_dual_vector ℝ (finalDirVec hinf n) hne), hs.1,
    by simpa [norm_finalDirVec hinf n] using hs.2⟩

private noncomputable def finalDirDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    StrongDual ℝ X :=
  (finalDirDualPair hinf n).1

private lemma finalDirDual_spec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    ‖finalDirDual hinf n‖ = 1 ∧ finalDirDual hinf n (finalDirVec hinf n) = 1 :=
  (finalDirDualPair hinf n).2

/-- Step parameter $t_n = 2^{-((n.\mathrm{unpair}.1) + 1)} (\rho / 16)$ along the $n$-th
partition slice of the countable blueprint family. -/
@[expose] noncomputable def finalRenormStep (ρ : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((Nat.unpair n).1 + 1) * (ρ / 16)

/-- Defining formula for `NormedSpace.finalRenormStep`. -/
theorem finalRenormStep_def (ρ : ℝ) (n : ℕ) :
    finalRenormStep ρ n = (1 / 2 : ℝ) ^ ((Nat.unpair n).1 + 1) * (ρ / 16) := rfl

private lemma finalRenormStep_pos {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) : 0 < finalRenormStep ρ n := by
  rw [finalRenormStep_def]; positivity

private lemma finalRenormStep_le {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) :
    finalRenormStep ρ n ≤ ρ / 32 := by
  rw [finalRenormStep_def]
  have hpow : (1 / 2 : ℝ) ^ ((Nat.unpair n).1 + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ (Nat.zero_le _))
  nlinarith

private lemma finalRenormStep_lt {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) :
    finalRenormStep ρ n < ρ / 16 :=
  (finalRenormStep_le hρ0 n).trans_lt (by linarith)

/-- Approximation tolerance $\eta_n = t_n (\rho / 25600)$ satisfying
$0 < \eta_n < \min \{ t_n \rho / 12800, (1 - \rho / 8)^{-1} - 1 \}$. -/
@[expose] noncomputable def finalRenormTol (ρ : ℝ) (n : ℕ) : ℝ :=
  finalRenormStep ρ n * (ρ / 25600)

/-- Defining formula for `NormedSpace.finalRenormTol`. -/
theorem finalRenormTol_def (ρ : ℝ) (n : ℕ) :
    finalRenormTol ρ n = finalRenormStep ρ n * (ρ / 25600) := rfl

private lemma finalRenormTol_pos {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) : 0 < finalRenormTol ρ n := by
  rw [finalRenormTol_def]
  exact mul_pos (finalRenormStep_pos hρ0 n) (by positivity)

private lemma finalRenormTol_lt {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) :
    finalRenormTol ρ n < finalRenormStep ρ n * ρ / 12800 := by
  rw [finalRenormTol_def]
  have ht := finalRenormStep_pos hρ0 n
  have hmul : 0 < finalRenormStep ρ n * ρ := mul_pos ht hρ0
  linarith

private lemma one_add_finalRenormTol_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n : ℕ) :
    1 + finalRenormTol ρ n ≤ 1 + ρ / 16 := by
  rw [finalRenormTol_def]
  have hst := finalRenormStep_lt hρ0 n
  nlinarith

private lemma one_add_rho_div_16_lt_inv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    1 + ρ / 16 < (1 - ρ / 8)⁻¹ := by
  have h1 : 0 < 1 - ρ / 8 := by linarith
  rw [← one_div, lt_div_iff₀ h1]
  nlinarith

private lemma finalRenormTerm_exists {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n : ℕ) :
    ∃ (N : Seminorm ℝ X) (hN : N.IsDefinite),
      N.IsEquivalentToNorm ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      ∀ x : X,
        gauge (blueprintBody ρ (finalRenormStep ρ n) (finalDirVec hinf n) (finalBaseVec hinf n)
          (finalBaseVec hinf (n + 1)) (finalBaseDual hinf n)) x ≤ N x ∧
        N x ≤ (1 + finalRenormTol ρ n) *
          gauge (blueprintBody ρ (finalRenormStep ρ n) (finalDirVec hinf n) (finalBaseVec hinf n)
            (finalBaseVec hinf (n + 1)) (finalBaseDual hinf n)) x := by
  have hA := finalBase_isAuerbachSystem hinf
  exact exists_isLocallyUniformlyConvex_approx_blueprintSeminorm
    hρ0 hρ (finalRenormStep_pos hρ0 n) (finalRenormStep_lt hρ0 n)
    (norm_finalDirVec hinf n) (hA.norm_vec n) (hA.norm_vec (n + 1)) (hA.norm_dual n)
    (finalRenormTol_pos hρ0 n)

/-- The $n$-th locally uniformly convex seminorm $\|\cdot\|_n$ approximating $\|\cdot\|_{\alpha_n}$
within factor $1 + \eta_n$. -/
noncomputable def finalRenormTerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n : ℕ) :
    Seminorm ℝ X := by
  classical
  exact Classical.choose (finalRenormTerm_exists hinf hρ0 hρ n)

private lemma finalRenormTerm_spec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n : ℕ) :
    let N := finalRenormTerm hinf hρ0 hρ n
    ∃ hN : N.IsDefinite,
      N.IsEquivalentToNorm ∧
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      ∀ x : X,
        gauge (blueprintBody ρ (finalRenormStep ρ n) (finalDirVec hinf n) (finalBaseVec hinf n)
          (finalBaseVec hinf (n + 1)) (finalBaseDual hinf n)) x ≤ N x ∧
        N x ≤ (1 + finalRenormTol ρ n) *
          gauge (blueprintBody ρ (finalRenormStep ρ n) (finalDirVec hinf n) (finalBaseVec hinf n)
            (finalBaseVec hinf (n + 1)) (finalBaseDual hinf n)) x := by
  classical
  exact Classical.choose_spec (finalRenormTerm_exists hinf hρ0 hρ n)

/-- Approximation and local uniform convexity property of `NormedSpace.finalRenormTerm`:
each $\|\cdot\|_n$ satisfies
$\mathrm{gauge}_{B_{\alpha_n}}(x) \le \|x\|_n \le (1 + \eta_n) \mathrm{gauge}_{B_{\alpha_n}}(x)$
and defines a locally uniformly convex norm on `X`. -/
theorem finalRenormTerm_approx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n : ℕ) :
    let N := finalRenormTerm hinf hρ0 hρ n
    ∃ hN : N.IsDefinite,
      IsLocallyUniformlyConvex (N.NormedSpace hN) ∧
      ∀ x : X,
        gauge (blueprintBody ρ (finalRenormStep ρ n) (finalDirVec hinf n) (finalBaseVec hinf n)
          (finalBaseVec hinf (n + 1)) (finalBaseDual hinf n)) x ≤ N x ∧
        N x ≤ (1 + finalRenormTol ρ n) *
          gauge (blueprintBody ρ (finalRenormStep ρ n) (finalDirVec hinf n) (finalBaseVec hinf n)
            (finalBaseVec hinf (n + 1)) (finalBaseDual hinf n)) x := by
  obtain ⟨hN, _, hlur, hbounds⟩ := finalRenormTerm_spec hinf hρ0 hρ n
  exact ⟨hN, hlur, hbounds⟩

private lemma finalRenormTerm_le_uniform {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n : ℕ) (x : X) :
    finalRenormTerm hinf hρ0 hρ n x ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖x‖ := by
  obtain ⟨_, _, _, hbounds⟩ := finalRenormTerm_spec hinf hρ0 hρ n
  have hA := finalBase_isAuerbachSystem hinf
  have hgauge := gauge_blueprintBody_le_inv_mul_norm (finalRenormStep ρ n) (finalDirVec hinf n)
    (finalBaseVec hinf n) (finalBaseVec hinf (n + 1)) hρ0 hρ (hA.norm_dual n) x
  have htol : 1 + finalRenormTol ρ n ≤ (1 - ρ / 8)⁻¹ :=
    ((one_add_finalRenormTol_le hρ0 hρ n).trans_lt (one_add_rho_div_16_lt_inv hρ0 hρ)).le
  have h1 : 0 ≤ (1 - ρ / 8)⁻¹ := inv_nonneg.mpr (by linarith)
  calc finalRenormTerm hinf hρ0 hρ n x
      ≤ (1 + finalRenormTol ρ n) *
          gauge (blueprintBody ρ (finalRenormStep ρ n) (finalDirVec hinf n) (finalBaseVec hinf n)
            (finalBaseVec hinf (n + 1)) (finalBaseDual hinf n)) x := (hbounds x).2
    _ ≤ (1 - ρ / 8)⁻¹ * ((1 - ρ)⁻¹ * ‖x‖) := mul_le_mul htol hgauge (gauge_nonneg _) h1
    _ = (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖x‖ := (mul_assoc _ _ _).symm

private lemma bddAbove_range_finalRenormTerm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (x : X) :
    BddAbove (Set.range fun n : ℕ ↦ finalRenormTerm hinf hρ0 hρ n x) :=
  ⟨(1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖x‖, by
    rintro _ ⟨n, rfl⟩; exact finalRenormTerm_le_uniform hinf hρ0 hρ n x⟩

private lemma real_mul_iSup_of_nonneg {f : ℕ → ℝ} (hf : BddAbove (Set.range f))
    {c : ℝ} (hc : 0 ≤ c) :
    (⨆ n : ℕ, c * f n) = c * ⨆ n : ℕ, f n := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ c * f n) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨c * M, by rintro _ ⟨n, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) hc⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · refine le_antisymm ?_ ?_
    · exact ciSup_le fun n ↦ mul_le_mul_of_nonneg_left (le_ciSup hf n) hc_pos.le
    · rw [mul_comm, ← le_div_iff₀ hc_pos]
      refine ciSup_le fun n ↦ (le_div_iff₀ hc_pos).mpr ?_
      rw [mul_comm]
      exact le_ciSup hbdd n

/-- **Final locally uniformly convex supremum renorming** $\vertiii{\cdot}_\rho$ on an
infinite-dimensional locally uniformly convex separable Banach space $(X, \|\cdot\|)$:
$\vertiii{x}_\rho = \sup_{n \in \mathbb{N}} \{ \|x\|_n, (1 - \rho / 8)^{-1} \|x\| \}$. -/
@[expose] noncomputable def finalRenorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    Seminorm ℝ X where
  toFun x := max ((1 - ρ / 8)⁻¹ * ‖x‖) (⨆ n : ℕ, finalRenormTerm hinf hρ0 hρ n x)
  map_zero' := by simp
  add_le' x y := by
    have hbdd_x := bddAbove_range_finalRenormTerm hinf hρ0 hρ x
    have hbdd_y := bddAbove_range_finalRenormTerm hinf hρ0 hρ y
    refine max_le ?_ ?_
    · have h0 : (1 - ρ / 8)⁻¹ * ‖x + y‖ ≤ (1 - ρ / 8)⁻¹ * ‖x‖ + (1 - ρ / 8)⁻¹ * ‖y‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le x y) (inv_nonneg.mpr (by linarith))
      exact h0.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · refine ciSup_le fun n ↦ ?_
      have hn : finalRenormTerm hinf hρ0 hρ n (x + y) ≤
          finalRenormTerm hinf hρ0 hρ n x + finalRenormTerm hinf hρ0 hρ n y :=
        map_add_le_add _ x y
      exact hn.trans (add_le_add ((le_ciSup hbdd_x n).trans (le_max_right _ _))
        ((le_ciSup hbdd_y n).trans (le_max_right _ _)))
  neg' x := by simp only [norm_neg, map_neg_eq_map]
  smul' r x := by
    have hbdd := bddAbove_range_finalRenormTerm hinf hρ0 hρ x
    change max ((1 - ρ / 8)⁻¹ * ‖r • x‖) (⨆ n : ℕ, finalRenormTerm hinf hρ0 hρ n (r • x)) =
      ‖r‖ * max ((1 - ρ / 8)⁻¹ * ‖x‖) (⨆ n : ℕ, finalRenormTerm hinf hρ0 hρ n x)
    rw [norm_smul]
    simp only [map_smul_eq_mul]
    rw [real_mul_iSup_of_nonneg hbdd (norm_nonneg r), mul_left_comm ((1 - ρ / 8)⁻¹) ‖r‖ ‖x‖,
      mul_max_of_nonneg _ _ (norm_nonneg r)]

/-- Defining formula for `NormedSpace.finalRenorm`. -/
theorem finalRenorm_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (x : X) :
    finalRenorm hinf hρ0 hρ x =
      max ((1 - ρ / 8)⁻¹ * ‖x‖) (⨆ n : ℕ, finalRenormTerm hinf hρ0 hρ n x) := rfl

/-- Evaluation formula for `NormedSpace.finalRenorm`. -/
@[simp, grind =]
theorem finalRenorm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (x : X) :
    finalRenorm hinf hρ0 hρ x =
      max ((1 - ρ / 8)⁻¹ * ‖x‖) (⨆ n : ℕ, finalRenormTerm hinf hρ0 hρ n x) := rfl

/-- Two-sided norm equivalence bounds for `NormedSpace.finalRenorm`:
$(1 - \rho / 8)^{-1} \|x\| \le \vertiii{x}_\rho \le (1 - \rho / 8)^{-1} (1 - \rho)^{-1} \|x\|$. -/
theorem finalRenorm_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (x : X) :
    (1 - ρ / 8)⁻¹ * ‖x‖ ≤ finalRenorm hinf hρ0 hρ x ∧
      finalRenorm hinf hρ0 hρ x ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖x‖ := by
  rw [finalRenorm_apply]
  refine ⟨le_max_left _ _, max_le ?_ (ciSup_le fun n ↦ finalRenormTerm_le_uniform hinf hρ0 hρ n x)⟩
  have h1ρ : 1 ≤ (1 - ρ)⁻¹ := by
    rw [one_le_inv₀ (by linarith : 0 < 1 - ρ)]
    linarith
  calc (1 - ρ / 8)⁻¹ * ‖x‖
      = (1 - ρ / 8)⁻¹ * 1 * ‖x‖ := by rw [mul_one]
    _ ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖x‖ := by
        gcongr
        exact inv_nonneg.mpr (by linarith : 0 ≤ 1 - ρ / 8)

private lemma finalRenorm_le_inv_sq_mul_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (x : X) :
    finalRenorm hinf hρ0 hρ x ≤ (1 - ρ)⁻¹ ^ 2 * ‖x‖ := by
  refine (finalRenorm_bounds hinf hρ0 hρ x).2.trans ?_
  have hinv_le : (1 - ρ / 8)⁻¹ ≤ (1 - ρ)⁻¹ :=
    inv_anti₀ (by linarith : 0 < 1 - ρ) (by linarith)
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr (by linarith))) (norm_nonneg x)

/-- `NormedSpace.finalRenorm` is equivalent to the ambient norm on `X`. -/
theorem isEquivalentToNorm_finalRenorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    (finalRenorm hinf hρ0 hρ).IsEquivalentToNorm :=
  ⟨(1 - ρ / 8)⁻¹, (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹, inv_pos.mpr (by linarith),
    mul_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)),
    finalRenorm_bounds hinf hρ0 hρ⟩

/-- `NormedSpace.finalRenorm` is definite on `X`. -/
theorem isDefinite_finalRenorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    (finalRenorm hinf hρ0 hρ).IsDefinite :=
  (isEquivalentToNorm_finalRenorm hinf hρ0 hρ).isDefinite

/-- Completeness transfers from `X` to `(finalRenorm hinf hρ0 hρ).NormedSpace`. -/
theorem completeSpace_finalRenorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    CompleteSpace
      ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ)) :=
  Seminorm.NormedSpace.completeSpace (isDefinite_finalRenorm hinf hρ0 hρ)
    (isEquivalentToNorm_finalRenorm hinf hρ0 hρ)

/-- Separability transfers from `X` to `(finalRenorm hinf hρ0 hρ).NormedSpace`. -/
theorem separableSpace_finalRenorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    TopologicalSpace.SeparableSpace
      ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ)) :=
  Seminorm.NormedSpace.separableSpace (isDefinite_finalRenorm hinf hρ0 hρ)
    (isEquivalentToNorm_finalRenorm hinf hρ0 hρ)

/-- Infinite dimensionality transfers from `X` to `(finalRenorm hinf hρ0 hρ).NormedSpace`. -/
theorem not_finiteDimensional_finalRenorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    ¬ FiniteDimensional ℝ
      ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ)) := by
  rwa [Seminorm.NormedSpace.finiteDimensional_iff]

/-- Continuous linear equivalence between `X` and `(finalRenorm hinf hρ0 hρ).NormedSpace` with
Banach–Mazur distortion at most $(1 - \rho)^{-1}$. -/
noncomputable def finalRenormEquiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    X ≃L[ℝ] (finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ) :=
  Seminorm.NormedSpace.continuousLinearEquivOfBounds (finalRenorm hinf hρ0 hρ)
    (isDefinite_finalRenorm hinf hρ0 hρ) (inv_pos.mpr (by linarith))
    (finalRenorm_bounds hinf hρ0 hρ)

/-- Operator-norm distortion bound `‖T‖ * ‖T⁻¹‖ ≤ (1 - ρ)⁻¹` for
`finalRenormEquiv`. -/
theorem norm_mul_norm_symm_finalRenormEquiv_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    ‖(finalRenormEquiv hinf hρ0 hρ :
        X →L[ℝ] (finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ))‖ *
      ‖((finalRenormEquiv hinf hρ0 hρ).symm :
          (finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ) →L[ℝ] X)‖ ≤
        (1 - ρ)⁻¹ := by
  have hc : 0 < (1 - ρ / 8)⁻¹ := inv_pos.mpr (by linarith)
  have hC : 0 ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ := mul_nonneg hc.le (inv_nonneg.mpr (by linarith))
  have hle := Seminorm.NormedSpace.norm_mul_norm_symm_continuousLinearEquivOfBounds_le
    (finalRenorm hinf hρ0 hρ) (isDefinite_finalRenorm hinf hρ0 hρ) hc hC
    (finalRenorm_bounds hinf hρ0 hρ)
  have hdiv : (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ / (1 - ρ / 8)⁻¹ = (1 - ρ)⁻¹ := by
    rw [mul_comm (1 - ρ / 8)⁻¹ (1 - ρ)⁻¹, mul_div_cancel_right₀ _ hc.ne']
  exact hle.trans_eq hdiv

/-- The Banach–Mazur distance between `X` and `(finalRenorm hinf hρ0 hρ).NormedSpace` is at most
$(1 - \rho)^{-1}$. -/
theorem banachMazurDist_finalRenorm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    TauCeti.banachMazurDist ℝ X
      ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ)) ≤
        (1 - ρ)⁻¹ :=
  (TauCeti.banachMazurDist_le (finalRenormEquiv hinf hρ0 hρ)).trans
    (norm_mul_norm_symm_finalRenormEquiv_le hinf hρ0 hρ)

end FinalRenormSetup

/-! ### Local Uniform Convexity of the Final Renorming -/

section FinalRenormLUR

private noncomputable def smulNormSeminorm (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (c : ℝ) : Seminorm ℝ X :=
  (normSeminorm ℝ X).comp (c • LinearMap.id)

private lemma smulNormSeminorm_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {c : ℝ} (hc : 0 ≤ c) (x : X) :
    smulNormSeminorm X c x = c * ‖x‖ := by
  change ‖c • x‖ = c * ‖x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private lemma isEquivalentToNorm_smulNormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {c : ℝ} (hc : 0 < c) :
    (smulNormSeminorm X c).IsEquivalentToNorm :=
  ⟨c, c, hc, hc, fun x ↦ by rw [smulNormSeminorm_apply hc.le]; exact ⟨le_rfl, le_rfl⟩⟩

private lemma isLocallyUniformlyConvex_smulNormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [IsLocallyUniformlyConvex X] {c : ℝ} (hc : 0 < c) :
    IsLocallyUniformlyConvex
      ((smulNormSeminorm X c).NormedSpace
        (isEquivalentToNorm_smulNormSeminorm hc).isDefinite) := by
  let N := smulNormSeminorm X c
  let hN : N.IsDefinite := (isEquivalentToNorm_smulNormSeminorm (X := X) hc).isDefinite
  let e : N.NormedSpace hN ≃ₗᵢ[ℝ] X :=
    { toFun := fun y ↦ c • y.ofSeminorm
      invFun := fun x ↦ Seminorm.NormedSpace.toSeminorm N hN (c⁻¹ • x)
      left_inv := fun y ↦ by ext; simp [smul_smul, inv_mul_cancel₀ hc.ne']
      right_inv := fun x ↦ by simp [smul_smul, mul_inv_cancel₀ hc.ne']
      map_add' := fun y₁ y₂ ↦ by simp [smul_add]
      map_smul' := fun r y ↦ by
        change c • (r • y.ofSeminorm) = r • (c • y.ofSeminorm)
        rw [smul_comm]
      norm_map' := fun y ↦ by
        change ‖c • y.ofSeminorm‖ = N y.ofSeminorm
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smulNormSeminorm_apply hc.le] }
  exact (e.isLocallyUniformlyConvex_iff).mpr inferInstance

private lemma lovaglia_le_of_le_of_apply_add_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N M : Seminorm ℝ E} (hle : N ≤ M) {x y : E} (hadd : M (x + y) = N (x + y)) :
    N.lovaglia x y ≤ M.lovaglia x y := by
  rw [Seminorm.lovaglia_def, Seminorm.lovaglia_def, hadd]
  have hx := pow_le_pow_left₀ (apply_nonneg N x) (hle x) 2
  have hy := pow_le_pow_left₀ (apply_nonneg N y) (hle y) 2
  linarith

/-- **Local uniform convexity of `NormedSpace.finalRenorm`**:
`(finalRenorm hinf hρ0 hρ).NormedSpace` is locally uniformly convex whenever `X` is
infinite-dimensional, separable, and locally uniformly convex and $0 < \rho < 1 / 4$. -/
theorem isLocallyUniformlyConvex_finalRenorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    IsLocallyUniformlyConvex
      ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ)) := by
  set F := finalRenorm hinf hρ0 hρ
  rw [Seminorm.isLocallyUniformlyConvex_normedSpace_iff _
    (isEquivalentToNorm_finalRenorm hinf hρ0 hρ)]
  intro x y hq
  obtain ⟨hyF, haddF⟩ := F.tendsto_apply_and_add_of_tendsto_lovaglia_zero hq
  rcases eq_or_ne x 0 with rfl | hx0
  · have hFy0 : Tendsto (fun k ↦ F (y k)) atTop (𝓝 0) := by simpa [F] using hyF
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hFy0
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have h1 : 1 ≤ (1 - ρ / 8)⁻¹ := by rw [one_le_inv₀ (by linarith : 0 < 1 - ρ / 8)]; linarith
    calc ‖0 - y k‖ = ‖y k‖ := by simp
      _ ≤ (1 - ρ / 8)⁻¹ * ‖y k‖ := le_mul_of_one_le_left (norm_nonneg _) h1
      _ ≤ F (y k) := (finalRenorm_bounds hinf hρ0 hρ (y k)).1
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hinv_diff : 0 < (1 - ρ / 8)⁻¹ - (1 + ρ / 16) :=
      sub_pos.mpr (one_add_rho_div_16_lt_inv hρ0 hρ)
    set γ : ℝ := ((1 - ρ / 8)⁻¹ - (1 + ρ / 16)) * ‖x‖
    have hγ : 0 < γ := mul_pos hinv_diff hxpos
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (finalBaseDual_tendsto_weakStar_zero hinf x)
      ((1 - ρ) * ‖x‖) (mul_pos (by linarith) hxpos)
    have hA := finalBase_isAuerbachSystem hinf
    have htail_x : ∀ m ≥ M₀, finalRenormTerm hinf hρ0 hρ m x ≤ F x - γ := by
      intro m hm
      have hdm : |finalBaseDual hinf m x| ≤ (1 - ρ) * ‖x‖ := by
        simpa [Real.dist_0_eq_abs] using (hM₀ m hm).le
      have hgauge := gauge_blueprintBody_eq_norm_of_abs_le_mul_norm hρ0 hρ
        (finalRenormStep_pos hρ0 m) (finalRenormStep_lt hρ0 m) (norm_finalDirVec hinf m)
        (hA.norm_vec m) (hA.norm_vec (m + 1)) (hA.norm_dual m) hdm
      have hterm := (finalRenormTerm_spec hinf hρ0 hρ m).choose_spec.2.2 x |>.2
      rw [hgauge] at hterm
      have htol := mul_le_mul_of_nonneg_right (one_add_finalRenormTol_le hρ0 hρ m) (norm_nonneg x)
      have hFx : (1 - ρ / 8)⁻¹ * ‖x‖ ≤ F x := (finalRenorm_bounds hinf hρ0 hρ x).1
      calc finalRenormTerm hinf hρ0 hρ m x
          ≤ (1 + ρ / 16) * ‖x‖ := hterm.trans htol
        _ = (1 - ρ / 8)⁻¹ * ‖x‖ - γ := by dsimp only [γ]; ring
        _ ≤ F x - γ := by linarith
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hyF (γ / 3) (by positivity)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp haddF (γ / 3) (by positivity)
    set K₀ : ℕ := max K₁ K₂
    let S : ℕ → Seminorm ℝ X
      | 0 => smulNormSeminorm X (1 - ρ / 8)⁻¹
      | m + 1 => finalRenormTerm hinf hρ0 hρ m
    have hS_le : ∀ j, S j ≤ F := by
      intro j z
      cases j with
      | zero =>
        rw [show S 0 = smulNormSeminorm X (1 - ρ / 8)⁻¹ from rfl,
          smulNormSeminorm_apply (inv_nonneg.mpr (by linarith))]
        exact (finalRenorm_bounds hinf hρ0 hρ z).1
      | succ m =>
        change finalRenormTerm hinf hρ0 hρ m z ≤ F z
        rw [show F = finalRenorm hinf hρ0 hρ from rfl, finalRenorm_apply]
        exact (le_ciSup (bddAbove_range_finalRenormTerm hinf hρ0 hρ z) m).trans (le_max_right _ _)
    have hS_eq : ∀ j, (S j).IsEquivalentToNorm := fun j ↦ by
      cases j with
      | zero => exact isEquivalentToNorm_smulNormSeminorm (inv_pos.mpr (by linarith))
      | succ m => exact (finalRenormTerm_spec hinf hρ0 hρ m).choose_spec.1
    have hS_lur : ∀ j, IsLocallyUniformlyConvex ((S j).NormedSpace (hS_eq j).isDefinite) := by
      intro j
      cases j with
      | zero => exact isLocallyUniformlyConvex_smulNormSeminorm (inv_pos.mpr (by linarith))
      | succ m => exact (finalRenormTerm_spec hinf hρ0 hρ m).choose_spec.2.1
    have hne_range : (Finset.range (M₀ + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M₀)⟩
    set Mfin : Seminorm ℝ X := (Finset.range (M₀ + 1)).sup' hne_range S
    have hMfin_le : Mfin ≤ F := Finset.sup'_le _ _ fun j _ ↦ hS_le j
    have hadd_eq : ∀ k ≥ K₀, F (x + y k) = Mfin (x + y k) := by
      intro k hk
      refine le_antisymm ?_ (hMfin_le (x + y k))
      have hdist₁ : dist (F (y k)) (F x) < γ / 3 := hK₁ k ((le_max_left K₁ K₂).trans hk)
      rw [Real.dist_eq] at hdist₁
      have hyk : F (y k) < F x + γ / 3 := by linarith [(abs_lt.mp hdist₁).2]
      have hdist₂ : dist (F (x + y k)) (2 * F x) < γ / 3 := hK₂ k ((le_max_right K₁ K₂).trans hk)
      rw [Real.dist_eq] at hdist₂
      have haddk : 2 * F x - γ / 3 < F (x + y k) := by linarith [(abs_lt.mp hdist₂).1]
      by_contra hlt
      push Not at hlt
      set B : ℝ := max (Mfin (x + y k)) (2 * F x - 2 * γ / 3)
      have hB_lt : B < F (x + y k) := max_lt hlt (by linarith)
      have hF_le : F (x + y k) ≤ B := by
        change finalRenorm hinf hρ0 hρ (x + y k) ≤ B
        rw [finalRenorm_apply]
        refine max_le ?_ (ciSup_le fun m ↦ ?_)
        · have h0 : (1 - ρ / 8)⁻¹ * ‖x + y k‖ = S 0 (x + y k) := by
            rw [show S 0 = smulNormSeminorm X (1 - ρ / 8)⁻¹ from rfl,
              smulNormSeminorm_apply (inv_nonneg.mpr (by linarith))]
          rw [h0]
          have hm : S 0 ≤ Mfin :=
            Finset.le_sup' S (Finset.mem_range.mpr (Nat.zero_lt_succ _))
          exact (hm (x + y k)).trans (le_max_left _ _)
        · rcases lt_or_ge m M₀ with hm | hm
          · have hm_le : S (m + 1) ≤ Mfin :=
              Finset.le_sup' S (Finset.mem_range.mpr (Nat.succ_lt_succ hm))
            exact (hm_le (x + y k)).trans (le_max_left _ _)
          · have htri : finalRenormTerm hinf hρ0 hρ m (x + y k) ≤
                finalRenormTerm hinf hρ0 hρ m x + finalRenormTerm hinf hρ0 hρ m (y k) :=
              map_add_le_add _ x (y k)
            have hx_b := htail_x m hm
            have hy_b : finalRenormTerm hinf hρ0 hρ m (y k) ≤ F (y k) := hS_le (m + 1) (y k)
            have hle : finalRenormTerm hinf hρ0 hρ m (x + y k) ≤ 2 * F x - 2 * γ / 3 := by
              linarith
            exact hle.trans (le_max_right _ _)
      exact (hF_le.trans_lt hB_lt).false
    have hq_shift : Tendsto (fun k ↦ Mfin.lovaglia x (y (k + K₀))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((tendsto_add_atTop_iff_nat K₀).mpr hq) (fun k ↦ Mfin.lovaglia_nonneg x (y (k + K₀)))
        fun k ↦ lovaglia_le_of_le_of_apply_add_eq hMfin_le (hadd_eq (k + K₀) (Nat.le_add_left K₀ k))
    have hsup := Seminorm.isLocallyUniformlyConvex_sup' hne_range
      (fun j _ ↦ hS_eq j) (fun j _ ↦ hS_lur j)
    have hconv := (Seminorm.isLocallyUniformlyConvex_normedSpace_iff _ hsup.1).mp hsup.2
      x (fun k ↦ y (k + K₀)) hq_shift
    exact (tendsto_add_atTop_iff_nat K₀).mp hconv

end FinalRenormLUR

/-! ### Section 3 Main Theorem and Bounded-Ball Non-Uniform Continuity -/

section MainTheoremAndModulus

private lemma finalRenormStep_pair (ρ : ℝ) (i k N : ℕ) :
    finalRenormStep ρ (Nat.pair i (Nat.pair k N)) = (1 / 2 : ℝ) ^ (i + 1) * (ρ / 16) := by
  rw [finalRenormStep_def, Nat.unpair_pair]

private lemma finalRenormTol_pair (ρ : ℝ) (i k N : ℕ) :
    finalRenormTol ρ (Nat.pair i (Nat.pair k N)) =
      (1 / 2 : ℝ) ^ (i + 1) * (ρ / 16) * (ρ / 25600) := by
  rw [finalRenormTol_def, finalRenormStep_pair]

private lemma finalDirVec_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional ℝ X) (i k N : ℕ) :
    finalDirVec hinf (Nat.pair i (Nat.pair k N)) = (denseSphereSeq hinf k).1 := by
  dsimp only [finalDirVec]
  rw [Nat.unpair_pair, Nat.unpair_pair]

private lemma le_pair_triple (i k N : ℕ) : N ≤ Nat.pair i (Nat.pair k N) :=
  (Nat.right_le_pair k N).trans (Nat.right_le_pair i _)

private lemma finalRenorm_corner_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n₀ : ℕ)
    {a b : ℝ} (ha : |a| ≤ ρ / 32) (hb : |b| ≤ ρ / 4) {x : X}
    (hx_eq : x = (1 - ρ / 2) • finalBaseVec hinf n₀ + a • finalBaseVec hinf (n₀ + 1) +
      b • finalDirVec hinf n₀)
    (hx_norm : ‖x‖ ≤ 1 - ρ / 8)
    (hx_gauge : gauge (blueprintBody ρ (finalRenormStep ρ n₀) (finalDirVec hinf n₀)
      (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1)) (finalBaseDual hinf n₀)) x ≤ 1) :
    finalRenorm hinf hρ0 hρ x ≤ 1 + finalRenormTol ρ n₀ := by
  have hη0 := (finalRenormTol_pos hρ0 n₀).le
  have h18_pos : 0 < 1 - ρ / 8 := by linarith
  have hA := finalBase_isAuerbachSystem hinf
  rw [finalRenorm_apply]
  refine max_le ?_ (ciSup_le fun m ↦ ?_)
  · calc (1 - ρ / 8)⁻¹ * ‖x‖
        ≤ (1 - ρ / 8)⁻¹ * (1 - ρ / 8) :=
          mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.mpr h18_pos.le)
      _ = 1 := inv_mul_cancel₀ h18_pos.ne'
      _ ≤ 1 + finalRenormTol ρ n₀ := by linarith
  · rcases eq_or_ne m n₀ with rfl | hmn
    · have hle := ((finalRenormTerm_spec hinf hρ0 hρ m).choose_spec.2.2 x).2
      calc finalRenormTerm hinf hρ0 hρ m x
          ≤ (1 + finalRenormTol ρ m) * gauge (blueprintBody ρ (finalRenormStep ρ m)
              (finalDirVec hinf m) (finalBaseVec hinf m) (finalBaseVec hinf (m + 1))
              (finalBaseDual hinf m)) x := hle
        _ ≤ (1 + finalRenormTol ρ m) * 1 :=
            mul_le_mul_of_nonneg_left hx_gauge (by linarith [finalRenormTol_pos hρ0 m])
        _ = 1 + finalRenormTol ρ m := mul_one _
    · have h0 : finalBaseDual hinf m (finalBaseVec hinf n₀) = 0 := hA.apply_ne hmn
      have h1 : |finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))| ≤ 1 := by
        calc |finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))|
            = ‖finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖finalBaseDual hinf m‖ * ‖finalBaseVec hinf (n₀ + 1)‖ :=
              (finalBaseDual hinf m).le_opNorm _
          _ = 1 := by rw [hA.norm_dual m, hA.norm_vec (n₀ + 1), mul_one]
      have h2 : |finalBaseDual hinf m (finalDirVec hinf n₀)| ≤ 1 := by
        calc |finalBaseDual hinf m (finalDirVec hinf n₀)|
            = ‖finalBaseDual hinf m (finalDirVec hinf n₀)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖finalBaseDual hinf m‖ * ‖finalDirVec hinf n₀‖ :=
              (finalBaseDual hinf m).le_opNorm _
          _ = 1 := by rw [hA.norm_dual m, norm_finalDirVec hinf n₀, mul_one]
      have he : |finalBaseDual hinf m x| ≤ (1 - ρ) * (1 - ρ / 8) := by
        rw [hx_eq, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, h0, mul_zero, zero_add]
        have htri : |a * finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1)) +
              b * finalBaseDual hinf m (finalDirVec hinf n₀)| ≤
            |a| * |finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))| +
              |b| * |finalBaseDual hinf m (finalDirVec hinf n₀)| := by
          calc |a * finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1)) +
                b * finalBaseDual hinf m (finalDirVec hinf n₀)|
              ≤ |a * finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))| +
                |b * finalBaseDual hinf m (finalDirVec hinf n₀)| := abs_add_le _ _
            _ = |a| * |finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))| +
                |b| * |finalBaseDual hinf m (finalDirVec hinf n₀)| := by simp only [abs_mul]
        have hmul1 : |a| * |finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))| ≤ ρ / 32 := by
          calc |a| * |finalBaseDual hinf m (finalBaseVec hinf (n₀ + 1))|
              ≤ |a| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
            _ ≤ ρ / 32 := by linarith
        have hmul2 : |b| * |finalBaseDual hinf m (finalDirVec hinf n₀)| ≤ ρ / 4 := by
          calc |b| * |finalBaseDual hinf m (finalDirVec hinf n₀)|
              ≤ |b| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg b)
            _ ≤ ρ / 4 := by linarith
        have hpoly : ρ / 32 + ρ / 4 ≤ (1 - ρ) * (1 - ρ / 8) := by nlinarith [sq_nonneg ρ]
        linarith
      have hgauge : gauge (blueprintBody ρ (finalRenormStep ρ m) (finalDirVec hinf m)
          (finalBaseVec hinf m) (finalBaseVec hinf (m + 1)) (finalBaseDual hinf m)) x ≤
          1 - ρ / 8 := gauge_blueprintBody_le_of_norm_le_of_abs_le h18_pos.le hx_norm he
      have htle := ((finalRenormTerm_spec hinf hρ0 hρ m).choose_spec.2.2 x).2
      have htol : 1 + finalRenormTol ρ m ≤ (1 - ρ / 8)⁻¹ :=
        ((one_add_finalRenormTol_le hρ0 hρ m).trans_lt (one_add_rho_div_16_lt_inv hρ0 hρ)).le
      calc finalRenormTerm hinf hρ0 hρ m x
          ≤ (1 + finalRenormTol ρ m) * gauge (blueprintBody ρ (finalRenormStep ρ m)
              (finalDirVec hinf m) (finalBaseVec hinf m) (finalBaseVec hinf (m + 1))
              (finalBaseDual hinf m)) x := htle
        _ ≤ (1 - ρ / 8)⁻¹ * (1 - ρ / 8) := mul_le_mul htol hgauge (gauge_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ h18_pos.ne'
        _ ≤ 1 + finalRenormTol ρ n₀ := by linarith

private lemma finalRenorm_cornerPos_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n₀ : ℕ) :
    finalRenorm hinf hρ0 hρ
      (blueprintCornerPos ρ (finalRenormStep ρ n₀) (finalDirVec hinf n₀)
        (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))) ≤ 1 + finalRenormTol ρ n₀ := by
  have hA := finalBase_isAuerbachSystem hinf
  have ht_pos := finalRenormStep_pos hρ0 n₀
  have hnorm := (norm_blueprintCornerPos_lt hρ ht_pos (finalRenormStep_lt hρ0 n₀)
    (norm_finalDirVec hinf n₀) (hA.norm_vec n₀) (hA.norm_vec (n₀ + 1))).le
  refine finalRenorm_corner_le hinf hρ0 hρ n₀ (a := finalRenormStep ρ n₀) (b := ρ / 4)
    ?_ ?_ ?_ hnorm (gauge_blueprintBody_cornerPos_le_one _ _ _ _ _ _)
  · rw [abs_of_pos ht_pos]; exact finalRenormStep_le hρ0 n₀
  · rw [abs_of_pos (by linarith)]
  · rw [blueprintCornerPos_def, blueprintPointPos_def]

private lemma finalRenorm_cornerNeg_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) (n₀ : ℕ) :
    finalRenorm hinf hρ0 hρ
      (blueprintCornerNeg ρ (finalRenormStep ρ n₀) (finalDirVec hinf n₀)
        (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))) ≤ 1 + finalRenormTol ρ n₀ := by
  have hA := finalBase_isAuerbachSystem hinf
  have ht_pos := finalRenormStep_pos hρ0 n₀
  have hnorm := (norm_blueprintCornerNeg_lt hρ ht_pos (finalRenormStep_lt hρ0 n₀)
    (norm_finalDirVec hinf n₀) (hA.norm_vec n₀) (hA.norm_vec (n₀ + 1))).le
  refine finalRenorm_corner_le hinf hρ0 hρ n₀ (a := -finalRenormStep ρ n₀) (b := -(ρ / 4))
    ?_ ?_ ?_ hnorm (gauge_blueprintBody_cornerNeg_le_one _ _ _ _ _ _)
  · rw [abs_neg, abs_of_pos ht_pos]; exact finalRenormStep_le hρ0 n₀
  · rw [abs_neg, abs_of_pos (by linarith)]
  · rw [blueprintCornerNeg_def, blueprintPointNeg_def]; module

private lemma inv_mul_inv_le_three_halves {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ ≤ 3 / 2 := by
  have h1 : 0 < 1 - ρ / 8 := by linarith
  have h2 : 0 < 1 - ρ := by linarith
  have hmul : 2 / 3 ≤ (1 - ρ / 8) * (1 - ρ) := by nlinarith [sq_nonneg ρ]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) hmul
  rw [mul_inv_rev, mul_comm (1 - ρ)⁻¹] at hinv
  have h23 : (2 / 3 : ℝ)⁻¹ = 3 / 2 := by norm_num
  simpa only [h23] using hinv

/-- **Quantitative bounded-neighborhood separation for `finalRenorm`**: for every nontrivial
compact convex Chebyshev subset $K$ of `((finalRenorm hinf hρ0 hρ).NormedSpace _)` there exists a
center $c \in K$ such that for every $\delta > 0$, one finds points $x_1, x_2$ within distance
$\frac{3}{2}\mathrm{diam}(K)$ of $c$ satisfying $d(x_1, x_2) < \delta$ and
$d(R_K(x_1), R_K(x_2)) \ge \frac{\rho}{16}\mathrm{diam}(K)$. -/
theorem exists_points_chebyshevProj_sep_of_compact_convex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4)
    {K : Set ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_nt : K.Nontrivial)
    (hcheb : IsChebyshev K) :
    ∃ c ∈ K, ∀ {δ : ℝ}, 0 < δ →
      ∃ x₁ x₂ : (finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ),
        ‖x₁ - c‖ ≤ (3 / 2) * Metric.diam K ∧
        ‖x₂ - c‖ ≤ (3 / 2) * Metric.diam K ∧
        dist x₁ x₂ < δ ∧
        (ρ / 16) * Metric.diam K ≤ dist (chebyshevProj hcheb x₁) (chebyshevProj hcheb x₂) := by
  let F := finalRenorm hinf hρ0 hρ
  let hF := isDefinite_finalRenorm hinf hρ0 hρ
  let Y := F.NormedSpace hF
  have hlur : IsLocallyUniformlyConvex Y := isLocallyUniformlyConvex_finalRenorm hinf hρ0 hρ
  have : StrictConvexSpace ℝ Y := hlur.toStrictConvexSpace
  have hD_pos : 0 < Metric.diam K := diam_pos_of_isCompact_of_nontrivial hK_comp hK_nt
  let r : ℝ := (Metric.diam K)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hD_pos
  obtain ⟨c, hc_mem, w, _, hK'_comp, hK'_conv, _, _, hK'_sub, hw_seg, hu₀_norm⟩ :=
    exists_affineImage_subset_closedBall_and_segment_subset hK_comp hK_conv hK_nt
  let K' : Set Y := (fun y : Y ↦ r • (y - c)) '' K
  have hcheb' : IsChebyshev K' := (isChebyshev_affineImage_iff hr_pos).mpr hcheb
  let u₀ : Y := r • w
  let uX : X := u₀.ofSeminorm
  have huX_lb : ρ / 4 < ‖uX‖ := by
    have hbu := (finalRenorm_bounds hinf hρ0 hρ uX).2
    have hnorm_u : F uX = 1 / 2 := by simpa [F, uX, u₀, r] using hu₀_norm
    rw [hnorm_u] at hbu
    have h1 : 0 < 1 - ρ / 8 := by linarith
    have h2 : 0 < 1 - ρ := by linarith
    have hprod : (1 - ρ / 8) * (1 - ρ) / 2 ≤ ‖uX‖ := by
      have hmul := mul_le_mul_of_nonneg_left hbu (mul_nonneg h1.le h2.le)
      have hsimp : (1 - ρ / 8) * (1 - ρ) * ((1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖uX‖) = ‖uX‖ := by
        calc (1 - ρ / 8) * (1 - ρ) * ((1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖uX‖)
            = ((1 - ρ / 8) * (1 - ρ / 8)⁻¹) * ((1 - ρ) * (1 - ρ)⁻¹) * ‖uX‖ := by ring
          _ = ‖uX‖ := by rw [mul_inv_cancel₀ h1.ne', mul_inv_cancel₀ h2.ne', one_mul, one_mul]
      linarith
    have hpoly : ρ / 4 < (1 - ρ / 8) * (1 - ρ) / 2 := by nlinarith [sq_nonneg ρ]
    linarith
  have huX_ne : ‖uX‖ ≠ 0 := (by linarith : 0 < ‖uX‖).ne'
  let vK : X := ‖uX‖⁻¹ • uX
  have hvK : ‖vK‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_cancel₀ huX_ne]
  have hvK_seg : segment ℝ (Seminorm.NormedSpace.toSeminorm F hF (-(ρ / 4) • vK))
      (Seminorm.NormedSpace.toSeminorm F hF ((ρ / 4) • vK)) ⊆ K' := by
    let s : ℝ := (ρ / 4) * ‖uX‖⁻¹
    have hs_pos : 0 < s := mul_pos (by linarith) (inv_pos.mpr (by linarith))
    have hs_lt : s < 1 := by
      rw [show s = (ρ / 4) / ‖uX‖ from (div_eq_mul_inv _ _).symm, div_lt_one (by linarith)]
      exact huX_lb
    have hpos_eq : Seminorm.NormedSpace.toSeminorm F hF ((ρ / 4) • vK) = s • u₀ := by
      apply Seminorm.NormedSpace.ext
      change (ρ / 4) • vK = s • uX
      simp [vK, s, smul_smul]
    have hneg_eq : Seminorm.NormedSpace.toSeminorm F hF (-(ρ / 4) • vK) = -(s • u₀) := by
      apply Seminorm.NormedSpace.ext
      change -(ρ / 4) • vK = -(s • uX)
      simp [vK, s, smul_smul]
    have hpos_mem : s • u₀ ∈ segment ℝ (-u₀) u₀ := by
      rw [segment_eq_image ℝ (-u₀) u₀]
      refine ⟨(1 + s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only; module
    have hneg_mem : -(s • u₀) ∈ segment ℝ (-u₀) u₀ := by
      rw [segment_eq_image ℝ (-u₀) u₀]
      refine ⟨(1 - s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp only; module
    have hw_seg' : segment ℝ (-u₀) u₀ ⊆ K' := by
      simpa only [u₀, K', r, neg_smul] using hw_seg
    rw [hpos_eq, hneg_eq]
    exact ((convex_segment (-u₀) u₀).segment_subset hneg_mem hpos_mem).trans hw_seg'
  have hT_cont : Continuous (fun y : Y ↦ y.ofSeminorm) :=
    (finalRenormEquiv hinf hρ0 hρ).symm.continuous
  have hK_X_comp : IsCompact (Seminorm.NormedSpace.ofSeminorm '' K') := hK'_comp.image hT_cont
  have hA := finalBase_isAuerbachSystem hinf
  refine ⟨c, hc_mem, fun {δ} hδ ↦ ?_⟩
  let C₀ : ℝ := Metric.diam K * ((1 - ρ)⁻¹ ^ 2 * (ρ / 8))
  have hC₀ : 0 < C₀ :=
    mul_pos hD_pos (mul_pos (pow_pos (inv_pos.mpr (by linarith)) 2) (by linarith))
  obtain ⟨i₀, hi₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ hC₀) (by norm_num : (1 / 2 : ℝ) < 1)
  let t₀ : ℝ := (1 / 2 : ℝ) ^ (i₀ + 1) * (ρ / 16)
  let η₀ : ℝ := t₀ * (ρ / 25600)
  have ht₀_pos : 0 < t₀ := by positivity
  have hη₀_pos : 0 < η₀ := mul_pos ht₀_pos (by positivity)
  let r_sph : ℝ := η₀ / ((ρ / 4) * ((1 - ρ)⁻¹ ^ 2) + 1)
  have hr_sph : 0 < r_sph :=
    div_pos hη₀_pos (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one)
  have hmem_clos := (denseSphereSeq_denseRange hinf) ⟨vK, mem_sphere_zero_iff_norm.mpr hvK⟩
  obtain ⟨_, ⟨k₀, rfl⟩, hk₀_dist⟩ := Metric.mem_closure_iff.mp hmem_clos r_sph hr_sph
  have hk₀_norm : ‖(denseSphereSeq hinf k₀).1 - vK‖ < r_sph := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hk₀_dist
    exact hk₀_dist
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_sSup_norm_apply_lt_of_isCompact_of_unit_weakStar_zero
      hA.norm_dual (finalBaseDual_tendsto_weakStar_zero hinf) hK_X_comp
      (mul_pos (mul_pos ht₀_pos hρ0) (by norm_num : (0 : ℝ) < 1 / 12800)))
  let n₀ : ℕ := Nat.pair i₀ (Nat.pair k₀ N₀)
  have ht_eq : finalRenormStep ρ n₀ = t₀ := finalRenormStep_pair ρ i₀ k₀ N₀
  have hη_eq : finalRenormTol ρ n₀ = η₀ := finalRenormTol_pair ρ i₀ k₀ N₀
  have hv_eq : finalDirVec hinf n₀ = (denseSphereSeq hinf k₀).1 := finalDirVec_pair hinf i₀ k₀ N₀
  have hN₀_le : N₀ ≤ n₀ := le_pair_triple i₀ k₀ N₀
  have hv_dist : (ρ / 4) * F (finalDirVec hinf n₀ - vK) < η₀ := by
    rw [hv_eq]
    have hF_le := finalRenorm_le_inv_sq_mul_norm hinf hρ0 hρ ((denseSphereSeq hinf k₀).1 - vK)
    have hcoeff_nn : 0 ≤ (ρ / 4) * (1 - ρ)⁻¹ ^ 2 := by positivity
    calc (ρ / 4) * F ((denseSphereSeq hinf k₀).1 - vK)
        ≤ (ρ / 4) * ((1 - ρ)⁻¹ ^ 2 * ‖(denseSphereSeq hinf k₀).1 - vK‖) :=
          mul_le_mul_of_nonneg_left hF_le (by linarith)
      _ = ((ρ / 4) * (1 - ρ)⁻¹ ^ 2) * ‖(denseSphereSeq hinf k₀).1 - vK‖ := (mul_assoc _ _ _).symm
      _ ≤ ((ρ / 4) * (1 - ρ)⁻¹ ^ 2) * r_sph := mul_le_mul_of_nonneg_left hk₀_norm.le hcoeff_nn
      _ < ((ρ / 4) * (1 - ρ)⁻¹ ^ 2 + 1) * r_sph := by
          nlinarith [hr_sph]
      _ = η₀ := mul_div_cancel₀ η₀ (by positivity)
  have hsup_dual : ∀ m ≥ N₀,
      sSup ((fun k : Y ↦ |finalBaseDual hinf m k.ofSeminorm|) '' K') < t₀ * ρ / 12800 := by
    intro m hm
    have himg : ((fun k : Y ↦ |finalBaseDual hinf m k.ofSeminorm|) '' K') =
        ((fun x : X ↦ ‖finalBaseDual hinf m x‖) '' (Seminorm.NormedSpace.ofSeminorm '' K')) := by
      ext y
      simp only [Set.mem_image, Real.norm_eq_abs, exists_exists_and_eq_and]
      exact Iff.rfl
    rw [himg]
    simpa only [Real.norm_eq_abs, div_eq_mul_inv, one_div, one_mul] using hN₀ m hm
  have hlow : ∀ x : X, gauge (blueprintBody ρ t₀ (finalDirVec hinf n₀)
      (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1)) (finalBaseDual hinf n₀)) x ≤ F x := by
    intro x
    rw [← ht_eq]
    have hb := ((finalRenormTerm_spec hinf hρ0 hρ n₀).choose_spec.2.2 x).1
    have hterm_le : finalRenormTerm hinf hρ0 hρ n₀ x ≤ F x := by
      change finalRenormTerm hinf hρ0 hρ n₀ x ≤ finalRenorm hinf hρ0 hρ x
      rw [finalRenorm_apply]
      exact (le_ciSup (bddAbove_range_finalRenormTerm hinf hρ0 hρ x) n₀).trans (le_max_right _ _)
    exact hb.trans hterm_le
  have hy_pos : F (blueprintCornerPos ρ t₀ (finalDirVec hinf n₀)
      (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))) ≤ 1 + η₀ := by
    rw [← ht_eq, ← hη_eq]; exact finalRenorm_cornerPos_le hinf hρ0 hρ n₀
  have hy_neg : F (blueprintCornerNeg ρ t₀ (finalDirVec hinf n₀)
      (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))) ≤ 1 + η₀ := by
    rw [← ht_eq, ← hη_eq]; exact finalRenorm_cornerNeg_le hinf hρ0 hρ n₀
  have hheh : |finalBaseDual hinf n₀ (finalBaseVec hinf (n₀ + 1))| < ρ / 800 := by
    rw [hA.apply_ne (Nat.ne_of_lt (Nat.lt_succ_self n₀)), abs_zero]; positivity
  have hsep := norm_chebyshevProj_pointPos_sub_pointNeg_ge hρ0 hρ ht₀_pos
    (by rw [← ht_eq]; exact finalRenormStep_lt hρ0 n₀)
    (norm_finalDirVec hinf n₀) (hA.norm_vec n₀) (hA.norm_vec (n₀ + 1))
    (finalDirDual_spec hinf n₀).1 (hA.norm_dual n₀) (hA.norm_dual (n₀ + 1))
    (finalDirDual_spec hinf n₀).2 (hA.apply_self n₀) (hA.apply_self (n₀ + 1))
    hheh hη₀_pos (by rw [← hη_eq, ← ht_eq]; exact finalRenormTol_lt hρ0 n₀) hF hlow
    hy_pos hy_neg hK'_conv hK'_comp hK'_sub ⟨vK, hv_dist, hvK_seg⟩
    (hsup_dual n₀ hN₀_le) (hsup_dual (n₀ + 1) (Nat.le_succ_of_le hN₀_le))
  let zPos : Y := Seminorm.NormedSpace.toSeminorm F hF
    (blueprintPointPos ρ t₀ (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1)))
  let zNeg : Y := Seminorm.NormedSpace.toSeminorm F hF
    (blueprintPointNeg ρ t₀ (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1)))
  let x₁ : Y := Metric.diam K • zPos + c
  let x₂ : Y := Metric.diam K • zNeg + c
  have hinv_le32 : (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ ≤ 3 / 2 := inv_mul_inv_le_three_halves hρ0 hρ
  have hzPos_norm : ‖zPos‖ ≤ 3 / 2 := by
    change F (blueprintPointPos ρ t₀ (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))) ≤ 3 / 2
    have hx_n :
        ‖blueprintPointPos ρ t₀ (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))‖ ≤ 1 := by
      rw [blueprintPointPos_def]
      calc ‖(1 - ρ / 2) • finalBaseVec hinf n₀ + t₀ • finalBaseVec hinf (n₀ + 1)‖
          ≤ ‖(1 - ρ / 2) • finalBaseVec hinf n₀‖ + ‖t₀ • finalBaseVec hinf (n₀ + 1)‖ :=
            norm_add_le _ _
        _ = (1 - ρ / 2) * 1 + t₀ * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by linarith), abs_of_pos ht₀_pos, hA.norm_vec n₀, hA.norm_vec (n₀ + 1)]
        _ ≤ 1 := by
            have ht_lt : t₀ < ρ / 16 := by rw [← ht_eq]; exact finalRenormStep_lt hρ0 n₀
            linarith
    calc F (blueprintPointPos ρ t₀ _ _)
        ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖blueprintPointPos ρ t₀ _ _‖ :=
          (finalRenorm_bounds hinf hρ0 hρ _).2
      _ ≤ (3 / 2) * 1 := mul_le_mul hinv_le32 hx_n (norm_nonneg _) (by positivity)
      _ = 3 / 2 := mul_one _
  have hzNeg_norm : ‖zNeg‖ ≤ 3 / 2 := by
    change F (blueprintPointNeg ρ t₀ (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))) ≤ 3 / 2
    have hx_n :
        ‖blueprintPointNeg ρ t₀ (finalBaseVec hinf n₀) (finalBaseVec hinf (n₀ + 1))‖ ≤ 1 := by
      rw [blueprintPointNeg_def]
      calc ‖(1 - ρ / 2) • finalBaseVec hinf n₀ - t₀ • finalBaseVec hinf (n₀ + 1)‖
          ≤ ‖(1 - ρ / 2) • finalBaseVec hinf n₀‖ + ‖t₀ • finalBaseVec hinf (n₀ + 1)‖ :=
            norm_sub_le _ _
        _ = (1 - ρ / 2) * 1 + t₀ * 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (by linarith), abs_of_pos ht₀_pos, hA.norm_vec n₀, hA.norm_vec (n₀ + 1)]
        _ ≤ 1 := by
            have ht_lt : t₀ < ρ / 16 := by rw [← ht_eq]; exact finalRenormStep_lt hρ0 n₀
            linarith
    calc F (blueprintPointNeg ρ t₀ _ _)
        ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖blueprintPointNeg ρ t₀ _ _‖ :=
          (finalRenorm_bounds hinf hρ0 hρ _).2
      _ ≤ (3 / 2) * 1 := mul_le_mul hinv_le32 hx_n (norm_nonneg _) (by positivity)
      _ = 3 / 2 := mul_one _
  refine ⟨x₁, x₂, ?_, ?_, ?_, ?_⟩
  · change ‖Metric.diam K • zPos + c - c‖ ≤ (3 / 2) * Metric.diam K
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hD_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hzPos_norm hD_pos.le
  · change ‖Metric.diam K • zNeg + c - c‖ ≤ (3 / 2) * Metric.diam K
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hD_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hzNeg_norm hD_pos.le
  · have hdiff : x₁ - x₂ = Metric.diam K • (zPos - zNeg) := by dsimp only [x₁, x₂]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hD_pos]
    have hzdiff : ‖zPos - zNeg‖ = F ((2 * t₀) • finalBaseVec hinf (n₀ + 1)) := by
      change F (zPos.ofSeminorm - zNeg.ofSeminorm) = _
      rw [Seminorm.NormedSpace.ofSeminorm_toSeminorm, Seminorm.NormedSpace.ofSeminorm_toSeminorm,
        blueprintPointPos_sub_blueprintPointNeg]
    rw [hzdiff]
    have hF_diff : F ((2 * t₀) • finalBaseVec hinf (n₀ + 1)) ≤ (1 - ρ)⁻¹ ^ 2 * (2 * t₀) := by
      refine (finalRenorm_le_inv_sq_mul_norm hinf hρ0 hρ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * t₀),
        hA.norm_vec (n₀ + 1), mul_one]
    have hpow_le : (1 / 2 : ℝ) ^ (i₀ + 1) ≤ (1 / 2 : ℝ) ^ i₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ i₀)
    have hlt_δ : Metric.diam K * ((1 - ρ)⁻¹ ^ 2 * (2 * t₀)) < δ := by
      calc Metric.diam K * ((1 - ρ)⁻¹ ^ 2 * (2 * t₀))
          = C₀ * (1 / 2 : ℝ) ^ (i₀ + 1) := by dsimp only [C₀, t₀]; ring
        _ ≤ C₀ * (1 / 2 : ℝ) ^ i₀ := mul_le_mul_of_nonneg_left hpow_le hC₀.le
        _ < C₀ * (δ / C₀) := mul_lt_mul_of_pos_left hi₀ hC₀
        _ = δ := mul_div_cancel₀ δ hC₀.ne'
    exact (mul_le_mul_of_nonneg_left hF_diff hD_pos.le).trans_lt hlt_δ
  · have haff₁ : chebyshevProj hcheb' zPos = r • (chebyshevProj hcheb x₁ - c) := by
      have hx : zPos = r • (x₁ - c) := by
        dsimp only [x₁, r]
        rw [add_sub_cancel_right, inv_smul_smul₀ hD_pos.ne']
      conv_lhs => rw [hx]
      exact chebyshevProj_affineImage_apply hr_pos hcheb hcheb' x₁
    have haff₂ : chebyshevProj hcheb' zNeg = r • (chebyshevProj hcheb x₂ - c) := by
      have hx : zNeg = r • (x₂ - c) := by
        dsimp only [x₂, r]
        rw [add_sub_cancel_right, inv_smul_smul₀ hD_pos.ne']
      conv_lhs => rw [hx]
      exact chebyshevProj_affineImage_apply hr_pos hcheb hcheb' x₂
    have hsep' : ρ / 16 ≤ r * dist (chebyshevProj hcheb x₁) (chebyshevProj hcheb x₂) := by
      rw [dist_eq_norm, ← abs_of_pos hr_pos, ← Real.norm_eq_abs, ← norm_smul]
      have hdiff' : r • (chebyshevProj hcheb x₁ - chebyshevProj hcheb x₂) =
          chebyshevProj hcheb' zPos - chebyshevProj hcheb' zNeg := by
        rw [haff₁, haff₂]; module
      rw [hdiff']
      exact hsep
    have hm := mul_le_mul_of_nonneg_left hsep' hD_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hD_pos.ne', one_mul, mul_comm (Metric.diam K) (ρ / 16)] at hm
    exact hm

/-- Every Chebyshev nearest point map onto a nontrivial compact convex subset `K` in `finalRenorm`
fails uniform continuity already on some bounded closed ball `Metric.closedBall 0 R`. -/
theorem not_uniformContinuousOn_closedBall_of_compact_convex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4)
    {K : Set ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_nt : K.Nontrivial)
    (hcheb : IsChebyshev K) :
    ∃ R : ℝ, 0 < R ∧ ¬ UniformContinuousOn (chebyshevProj hcheb) (Metric.closedBall 0 R) := by
  obtain ⟨c, _, hsep⟩ :=
    exists_points_chebyshevProj_sep_of_compact_convex hinf hρ0 hρ hK_comp hK_conv hK_nt hcheb
  have hD_pos : 0 < Metric.diam K := diam_pos_of_isCompact_of_nontrivial hK_comp hK_nt
  refine ⟨‖c‖ + (3 / 2) * Metric.diam K + 1, by positivity, fun huc ↦ ?_⟩
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδε⟩ := huc ((ρ / 16) * Metric.diam K) (mul_pos (by linarith) hD_pos)
  obtain ⟨x₁, x₂, hx₁, hx₂, hdist, hproj⟩ := hsep hδ
  have hx₁_mem : x₁ ∈ Metric.closedBall 0 (‖c‖ + (3 / 2) * Metric.diam K + 1) := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖x₁‖ ≤ ‖c‖ + ‖x₁ - c‖ := by simpa [add_comm] using norm_add_le (x₁ - c) c
    linarith
  have hx₂_mem : x₂ ∈ Metric.closedBall 0 (‖c‖ + (3 / 2) * Metric.diam K + 1) := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖x₂‖ ≤ ‖c‖ + ‖x₂ - c‖ := by simpa [add_comm] using norm_add_le (x₂ - c) c
    linarith
  exact (hδε x₁ hx₁_mem x₂ hx₂_mem hdist).not_ge hproj

/-- Repaired unit-ball non-uniform continuity statement (`Remark`, lines 531–534): when a nontrivial
compact convex subset `K` satisfies $K \subseteq \frac{1}{4} B_{(X, \vertiii{\cdot}_\rho)}$, the
Chebyshev metric projection onto `K` is not uniformly continuous on the unit ball
$B_{(X, \vertiii{\cdot}_\rho)}$. -/
theorem not_uniformContinuousOn_unitBall_of_subset
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4)
    {K : Set ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_nt : K.Nontrivial)
    (hK_sub : K ⊆ Metric.closedBall 0 (1 / 4)) (hcheb : IsChebyshev K) :
    ¬ UniformContinuousOn (chebyshevProj hcheb) (Metric.closedBall 0 1) := by
  obtain ⟨c, hc_mem, hsep⟩ :=
    exists_points_chebyshevProj_sep_of_compact_convex hinf hρ0 hρ hK_comp hK_conv hK_nt hcheb
  have hD_pos : 0 < Metric.diam K := diam_pos_of_isCompact_of_nontrivial hK_comp hK_nt
  have hc_norm : ‖c‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp (hK_sub hc_mem)
  have hD_le : Metric.diam K ≤ 1 / 2 :=
    (Metric.diam_mono hK_sub Metric.isBounded_closedBall).trans
      ((Metric.diam_closedBall (by positivity)).trans_eq (by norm_num))
  intro huc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδε⟩ := huc ((ρ / 16) * Metric.diam K) (mul_pos (by linarith) hD_pos)
  obtain ⟨x₁, x₂, hx₁, hx₂, hdist, hproj⟩ := hsep hδ
  have hx₁_mem : x₁ ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖x₁‖ ≤ ‖c‖ + ‖x₁ - c‖ := by simpa [add_comm] using norm_add_le (x₁ - c) c
    linarith
  have hx₂_mem : x₂ ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    have htri : ‖x₂‖ ≤ ‖c‖ + ‖x₂ - c‖ := by simpa [add_comm] using norm_add_le (x₂ - c) c
    linarith
  exact (hδε x₁ hx₁_mem x₂ hx₂_mem hdist).not_ge hproj

/-- Global continuity and failure of uniform continuity of `chebyshevProj` onto every nontrivial
compact convex subset of `(finalRenorm hinf hρ0 hρ).NormedSpace`. -/
theorem chebyshevProj_finalRenorm_not_uniformContinuous
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4)
    {K : Set ((finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_nt : K.Nontrivial) :
    ∃ hcheb : IsChebyshev K,
      Continuous (chebyshevProj hcheb) ∧ ¬ UniformContinuous (chebyshevProj hcheb) := by
  have hlur := isLocallyUniformlyConvex_finalRenorm hinf hρ0 hρ
  have : StrictConvexSpace ℝ _ := hlur.toStrictConvexSpace
  have hcheb : IsChebyshev K :=
    isChebyshev_of_isCompact_of_convex hK_comp hK_conv hK_nt.nonempty
  obtain ⟨R, _, hnot⟩ :=
    not_uniformContinuousOn_closedBall_of_compact_convex hinf hρ0 hρ hK_comp hK_conv hK_nt hcheb
  exact ⟨hcheb, hcheb.continuous_chebyshevProj_of_isCompact hK_comp,
    fun huc ↦ hnot huc.uniformContinuousOn⟩

/-- **Section 3 Main Theorem** (`\label{Th:Main_Theorem}`): for any infinite-dimensional locally
uniformly convex separable real Banach space `X` and $0 < \rho < 1 / 4$, the space
$Y = (X, \vertiii{\cdot}_\rho)$ is a complete, separable, locally uniformly convex Banach space
$(1 - \rho)^{-1}$-isomorphic to `X` such that the nearest point map onto every nontrivial compact
convex subset of $Y$ is continuous and fails to be uniformly continuous. -/
theorem mainTheorem_finalRenorm
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [IsLocallyUniformlyConvex X]
    (hinf : ¬ FiniteDimensional ℝ X) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 4) :
    let Y := (finalRenorm hinf hρ0 hρ).NormedSpace (isDefinite_finalRenorm hinf hρ0 hρ)
    CompleteSpace Y ∧
    TopologicalSpace.SeparableSpace Y ∧
    IsLocallyUniformlyConvex Y ∧
    ¬ FiniteDimensional ℝ Y ∧
    (∀ x : X, (1 - ρ / 8)⁻¹ * ‖x‖ ≤ finalRenorm hinf hρ0 hρ x ∧
      finalRenorm hinf hρ0 hρ x ≤ (1 - ρ / 8)⁻¹ * (1 - ρ)⁻¹ * ‖x‖) ∧
    ‖(finalRenormEquiv hinf hρ0 hρ : X →L[ℝ] Y)‖ *
      ‖((finalRenormEquiv hinf hρ0 hρ).symm : Y →L[ℝ] X)‖ ≤ (1 - ρ)⁻¹ ∧
    TauCeti.banachMazurDist ℝ X Y ≤ (1 - ρ)⁻¹ ∧
    ∀ K : Set Y, IsCompact K → Convex ℝ K → K.Nontrivial →
      ∃ hcheb : IsChebyshev K,
        Continuous (chebyshevProj hcheb) ∧ ¬ UniformContinuous (chebyshevProj hcheb) :=
  ⟨completeSpace_finalRenorm hinf hρ0 hρ,
   separableSpace_finalRenorm hinf hρ0 hρ,
   isLocallyUniformlyConvex_finalRenorm hinf hρ0 hρ,
   not_finiteDimensional_finalRenorm hinf hρ0 hρ,
   finalRenorm_bounds hinf hρ0 hρ,
   norm_mul_norm_symm_finalRenormEquiv_le hinf hρ0 hρ,
   banachMazurDist_finalRenorm_le hinf hρ0 hρ,
   fun _ hKc hKconv hKnt ↦
     chebyshevProj_finalRenorm_not_uniformContinuous hinf hρ0 hρ hKc hKconv hKnt⟩

end MainTheoremAndModulus

end Papers.arxiv_2402_04747
