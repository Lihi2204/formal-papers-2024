module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v1), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2404_18847.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_18847.WelchBound

/-!
# Approximate Complex Projective Designs and Linear State Tomography

This module formalizes Section 3.2 (Theorem 25, Corollary 27) and Appendix F.1 of Gonzalez
Avella, Czartowski, Goyeneche, and Życzkowski, *"Cyclic measurements and simplified quantum state
tomography"* (`arXiv:2404.18847v1`), under standard Lean axioms:

1. **Operator-norm bound for $\varepsilon$-approximate $t$-designs** (Theorem 25, Eq. (21)):
   `approxDesignDelta`, `approxDesign_opNorm_bound`, and the `ContinuousLinearMap` operator-norm
   bound `approxDesign_clm_opNorm_le`.
2. **Tomographic implementation time and linear state reconstruction** (Corollary 27 and
   Subsection F.1, Eqs. (25)–(27), (F11)–(F13)): `tomographyTotalTime`,
   `tomographyTotalTime_eq_sum`, `partialTraceLeft`, `linearTomographyReconstruct`,
   `linearTomographyReconstruct_opNorm_le_of_oneDesign`, `linearTomographyReconstruct_opNorm_le`,
   `cyclicMeasurementVectors_isComplexProjectiveDesign_one`,
   `cyclicLinearTomographyReconstruct_opNorm_le`, and
   `cyclicLinearTomographyReconstruct_clm_opNorm_le`.

## Main declarations

In `Papers.arxiv_2404_18847`: `approxDesignDelta`, `approxDesign_opNorm_bound`,
`approxDesign_clm_opNorm_le`, `tomographyTotalTime`, `tomographyTotalTime_eq_sum`,
`partialTraceLeft`, `linearTomographyReconstruct`,
`linearTomographyReconstruct_opNorm_le_of_oneDesign`,
`linearTomographyReconstruct_clm_opNorm_le_of_oneDesign`,
`linearTomographyReconstruct_opNorm_le`, `linearTomographyReconstruct_clm_opNorm_le`,
`cyclicMeasurementVectors_isComplexProjectiveDesign_one`,
`cyclicLinearTomographyReconstruct_opNorm_le`,
`cyclicLinearTomographyReconstruct_clm_opNorm_le`.

## Source correspondence

- `Paper.tex` (`arXiv:2404.18847v1`), Section 3.2 (`\label{res2}`,
  Theorem 25, Eq. (21); Corollary 27, Eqs. (25)–(27)) and Subsection F.1 (`\label{app:random_reco}`,
  Eqs. (F9)–(F14)).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder

namespace Papers.arxiv_2404_18847

/-! ### 1. Operator Norm Bound for Approximate Complex Projective Designs (Theorem 25) -/

section ApproxDesignOpNorm

/-- The operator-norm error bound
$\delta = \sqrt{\varepsilon}\sqrt{d_{\mathrm{sym}} - 1} / d_{\mathrm{sym}}$ with
$d_{\mathrm{sym}} = \binom{d + t - 1}{t}$ from Theorem 25 (Eq. (21) of `arXiv:2404.18847v1`). -/
noncomputable def approxDesignDelta (d t : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt ε * Real.sqrt ((Nat.choose (d + t - 1) t : ℝ) - 1) /
    (Nat.choose (d + t - 1) t : ℝ)

/-- Definitional unfolding of `approxDesignDelta`. -/
lemma approxDesignDelta_def (d t : ℕ) (ε : ℝ) :
    approxDesignDelta d t ε = Real.sqrt ε * Real.sqrt ((Nat.choose (d + t - 1) t : ℝ) - 1) /
      (Nat.choose (d + t - 1) t : ℝ) := by rfl

lemma approxDesignDelta_nonneg (d t : ℕ) (ε : ℝ) : 0 ≤ approxDesignDelta d t ε := by
  rw [approxDesignDelta_def]; positivity

private lemma mul_star_self_c (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma trace_emp_sq {d t : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) :
    let S := (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i)
    (S * S).trace = (framePotential t s ψ : ℂ) := by
  intro S; dsimp only [S]
  rw [Matrix.smul_mul, mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_congr rfl fun i _ ↦ ?_, framePotential_def]
  · push_cast; ring_nf
  · rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [trace_tensorPowerProj_mul, mul_comm 2 t]

private lemma approxDesign_diff_props {d t : ℕ} (hd : 1 ≤ d) {ε : ℝ} {ι : Type*}
    {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (hdes : IsApproxComplexProjectiveDesign d t ε s ψ) :
    let N := Nat.choose (d + t - 1) t
    let D := (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) -
      (1 / (N : ℂ)) • symSubspaceProj d t
    D.IsHermitian ∧ symSubspaceProj d t * D = D ∧ D.trace = 0 ∧
      (D * D).trace = ((ε / (N : ℝ) : ℝ) : ℂ) := by
  intro N D
  obtain ⟨hs, hψ, hfp⟩ := (isApproxComplexProjectiveDesign_iff d t ε s ψ).mp hdes
  let S := (1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i); let P := symSubspaceProj d t
  have hN_pos : 1 ≤ N := Nat.choose_pos (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_herm : S.IsHermitian := Matrix.IsHermitian.smul (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ tensorPowerProj_conjTranspose t (ψ i)) (by simp)
  have hPS : P * S = S := by
    dsimp only [P, S]; rw [mul_smul_comm, Matrix.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ symSubspaceProj_mul_tensorPowerProj t (ψ i))
  have hSP : S * P = S := by
    dsimp only [P, S]; rw [Matrix.smul_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ tensorPowerProj_mul_symSubspaceProj t (ψ i))
  have hS_tr : S.trace = 1 := by
    dsimp only [S]; rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Finset.sum_congr rfl fun i hi ↦ by
        rw [trace_tensorPowerProj, hψ i hi, Complex.ofReal_one, one_pow],
      Finset.sum_const, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero)
  refine ⟨hS_herm.sub (Matrix.IsHermitian.smul (symSubspaceProj_conjTranspose d t) (by simp)),
    by change P * (S - (1 / (N : ℂ)) • P) = S - (1 / (N : ℂ)) • P
       rw [Matrix.mul_sub, hPS, mul_smul_comm, symSubspaceProj_mul_self],
    by change (S - (1 / (N : ℂ)) • P).trace = 0
       rw [Matrix.trace_sub, hS_tr, Matrix.trace_smul, smul_eq_mul,
         show P.trace = (N : ℂ) from trace_symSubspaceProj d t, one_div_mul_cancel hN_ne, sub_self],
    ?_⟩
  have hexp : D * D = S * S - (1 / (N : ℂ)) • (S * P) - (1 / (N : ℂ)) • (P * S) +
      ((1 / (N : ℂ)) * (1 / (N : ℂ))) • (P * P) := by
    change (S - (1 / (N : ℂ)) • P) * (S - (1 / (N : ℂ)) • P) = _
    simp only [sub_mul, mul_sub, Matrix.smul_mul, mul_smul_comm]; module
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hSP, hPS,
    symSubspaceProj_mul_self, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_emp_sq s ψ, hfp, welchBound_def, show (1 / (s.card : ℂ)) •
      (∑ i ∈ s, tensorPowerProj t (ψ i)).trace = 1 by simpa [S, Matrix.trace_smul] using hS_tr,
    show P.trace = (N : ℂ) from trace_symSubspaceProj d t]
  dsimp only [N] at hN_ne ⊢; simp only [smul_eq_mul]; push_cast; field_simp [hN_ne]; ring

private lemma hermitian_eigenvalue_sq_le_of_proj_support {n : Type*} [Fintype n] [DecidableEq n]
    {D P : Matrix n n ℂ} {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 ≤ ε)
    (hD : D.IsHermitian) (hP_herm : P.IsHermitian) (hP2 : P * P = P)
    (hPtr : P.trace = (N : ℂ)) (hPD : P * D = D)
    (hDtr : D.trace = 0) (hD2tr : (D * D).trace = ((ε / (N : ℝ) : ℝ) : ℂ)) (i : n) :
    (hD.eigenvalues i) ^ 2 ≤ ε * ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
  let μ := hD.eigenvalues; let U : Matrix n n ℂ := (hD.eigenvectorUnitary : Matrix n n ℂ)
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hD_diag : D = U * Matrix.diagonal (RCLike.ofReal ∘ μ) * Uᴴ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hD.spectral_theorem
  have hsum_μ : ∑ j : n, μ j = 0 := by
    simpa [μ, hDtr] using (congrArg Complex.re hD.trace_eq_sum_eigenvalues).symm
  have hsum_μ2 : ∑ j : n, (μ j) ^ 2 = ε / (N : ℝ) := by
    have hD2 : D * D = U * Matrix.diagonal (fun j ↦ ((μ j : ℂ) ^ 2)) * Uᴴ := by
      calc D * D = U * (Matrix.diagonal (RCLike.ofReal ∘ μ) * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ μ)) * Uᴴ := by rw [hD_diag]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j ↦ ((μ j : ℂ) ^ 2)) * Uᴴ := by
            rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp [sq]
    have htr : (D * D).trace = ∑ j : n, ((μ j : ℂ) ^ 2) := by
      rw [hD2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hD2tr] at htr; simpa [Complex.ofReal_pow, sq] using congrArg Complex.re htr.symm
  let Q : Matrix n n ℂ := Uᴴ * P * U
  have hQ_herm : Qᴴ = Q := by
    change (Uᴴ * P * U)ᴴ = Uᴴ * P * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP_herm.eq, Matrix.mul_assoc]
  have hQ2 : Q * Q = Q := by
    calc Q * Q = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Q, Matrix.mul_assoc]
      _ = Q := by rw [hUU', Matrix.mul_one]; simp only [Q, Matrix.mul_assoc, hP2]
  have hQ_nonneg : ∀ j : n, 0 ≤ (Q j j).re := fun j ↦ by
    have hre := congrArg Complex.re (show Q j j = (Q * Q) j j by rw [hQ2])
    simp only [Matrix.mul_apply, Complex.re_sum] at hre
    rw [hre]; refine Finset.sum_nonneg fun k _ ↦ ?_
    have hkj : Q k j = star (Q j k) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrArg (fun M : Matrix n n ℂ ↦ M k j) hQ_herm).symm
    rw [hkj, mul_star_self_c, Complex.ofReal_re]; exact sq_nonneg _
  have hQD : Q * Matrix.diagonal (RCLike.ofReal ∘ μ) = Matrix.diagonal (RCLike.ofReal ∘ μ) := by
    have h1 := congrArg (fun M ↦ Uᴴ * M * U) hPD
    rwa [show Uᴴ * (P * D) * U = Q * Matrix.diagonal (RCLike.ofReal ∘ μ) by
        rw [hD_diag]; simp only [Q, Matrix.mul_assoc, hUU, Matrix.mul_one],
      show Uᴴ * D * U = Matrix.diagonal (RCLike.ofReal ∘ μ) by
        calc Uᴴ * D * U = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ μ) * (Uᴴ * U) := by
              rw [hD_diag]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (RCLike.ofReal ∘ μ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]]
      at h1
  let I₀ : Finset n := Finset.univ.filter (fun j ↦ μ j ≠ 0)
  have hI₀_card : I₀.card ≤ N := by
    have hQ_one : ∀ j ∈ I₀, (Q j j).re = 1 := fun j hj ↦ by
      have hjj := congrArg (fun M : Matrix n n ℂ ↦ M j j) hQD
      simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal] at hjj
      have hQjj : Q j j = 1 := mul_right_cancel₀
        (Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hj).2) (hjj.trans (one_mul _).symm)
      rw [hQjj, Complex.one_re]
    exact_mod_cast calc (I₀.card : ℝ)
        = ∑ j ∈ I₀, (Q j j).re := by rw [Finset.sum_congr rfl hQ_one]; simp
      _ ≤ ∑ j ∈ Finset.univ, (Q j j).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hQ_nonneg j
      _ = (N : ℝ) := by
          rw [show (∑ j : n, (Q j j).re) = (Q.trace).re by rw [Matrix.trace, Complex.re_sum]; rfl,
            show Q.trace = (N : ℂ) by
              change (Uᴴ * P * U).trace = _
              rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, hPtr]]
          simp
  by_cases hμi : μ i = 0
  · change (μ i) ^ 2 ≤ _; rw [hμi, zero_pow two_ne_zero]
    exact div_nonneg (mul_nonneg hε (sub_nonneg.mpr (by exact_mod_cast hN))) (sq_nonneg _)
  · have hi_mem : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hμi⟩
    have hsum_I₀ : ∑ j ∈ I₀, μ j = 0 := by
      rw [← hsum_μ]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simpa [I₀] using hj
    have hsum2_I₀ : ∑ j ∈ I₀, (μ j) ^ 2 = ε / (N : ℝ) := by
      rw [← hsum_μ2]; exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]
    rcases Nat.eq_or_lt_of_le hN with rfl | hN_gt
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by
        have := Finset.card_pos.mpr ⟨i, hi_mem⟩; omega : I₀.card = 1)
      rw [hj₀] at hi_mem hsum_I₀; rw [Finset.sum_singleton, ← Finset.mem_singleton.mp hi_mem]
        at hsum_I₀; exact absurd hsum_I₀ hμi
    · let I' := I₀.erase i
      have hcard : I'.card = I₀.card - 1 := Finset.card_erase_of_mem hi_mem
      have hI'_card : (I'.card : ℝ) ≤ (N : ℝ) - 1 := by
        rw [← show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by rw [Nat.cast_sub hN, Nat.cast_one]]
        exact_mod_cast (by omega : I'.card ≤ N - 1)
      have hμi_eq : μ i = - ∑ j ∈ I', μ j := by linarith [Finset.add_sum_erase I₀ μ hi_mem]
      have hsq_sum : (∑ j ∈ I', (μ j) ^ 2) = ε / (N : ℝ) - (μ i) ^ 2 := by
        linarith [Finset.add_sum_erase I₀ (fun j ↦ (μ j) ^ 2) hi_mem]
      have hcs : (μ i) ^ 2 ≤ ((N : ℝ) - 1) * (ε / (N : ℝ) - (μ i) ^ 2) := calc
        (μ i) ^ 2 = (∑ j ∈ I', μ j) ^ 2 := by rw [hμi_eq, neg_sq]
        _ ≤ (I'.card : ℝ) * ∑ j ∈ I', (μ j) ^ 2 := by
            have hnn : 0 ≤ ∑ j ∈ I', ∑ k ∈ I', (μ j - μ k) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have hex : ∑ j ∈ I', ∑ k ∈ I', (μ j - μ k) ^ 2 =
                2 * ((I'.card : ℝ) * ∑ j ∈ I', (μ j) ^ 2 - (∑ j ∈ I', μ j) ^ 2) := by
              simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
            linarith
        _ ≤ ((N : ℝ) - 1) * (ε / (N : ℝ) - (μ i) ^ 2) := by
            rw [hsq_sum]; refine mul_le_mul_of_nonneg_right hI'_card ?_
            rw [← hsq_sum]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hN_posR : (0 : ℝ) < (N : ℝ) := by positivity
      have h1 : (N : ℝ) * (μ i) ^ 2 ≤ ((N : ℝ) - 1) * (ε / (N : ℝ)) := by nlinarith
      change (μ i) ^ 2 ≤ _; rw [le_div_iff₀ (sq_pos_of_pos hN_posR)]
      calc (μ i) ^ 2 * (N : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) * (μ i) ^ 2) := by ring
        _ ≤ (N : ℝ) * (((N : ℝ) - 1) * (ε / (N : ℝ))) := mul_le_mul_of_nonneg_left h1 hN_posR.le
        _ = ε * ((N : ℝ) - 1) := by field_simp [hN_posR.ne']

private lemma hermitian_opNorm_le_of_eigenvalues_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℂ} (hD : D.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ)
    (heig : ∀ i : n, (hD.eigenvalues i) ^ 2 ≤ δ ^ 2) (v : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin D v‖ ≤ δ * ‖v‖ := by
  let b := hD.eigenvectorBasis
  have hDv : Matrix.toEuclideanLin D v =
      ∑ i : n, (b.repr v i * (hD.eigenvalues i : ℂ)) • b i := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : Matrix.toEuclideanLin D (b i) = (hD.eigenvalues i : ℂ) • b i := by
      ext j; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul]
        using congrFun (hD.mulVec_eigenvectorBasis i) j
    rw [map_smul, hmul, smul_smul]
  have hnorm_Dv_sq : ‖Matrix.toEuclideanLin D v‖ ^ 2 =
      ∑ i : n, ‖b.repr v i‖ ^ 2 * (hD.eigenvalues i) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : b.repr (Matrix.toEuclideanLin D v) i = b.repr v i * (hD.eigenvalues i : ℂ) := by
      rw [hDv, b.repr_apply_apply, inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
      · intro j _ hji; rw [inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ i) hmem
    rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq_le : ‖Matrix.toEuclideanLin D v‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
    rw [hnorm_Dv_sq]
    refine (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (heig i) (sq_nonneg _)).trans_eq ?_
    rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, b.repr.norm_map]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanLin D v), mul_nonneg hδ (norm_nonneg v)]

private lemma approxDesign_opNorm_mul_le {d t : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type*}
    {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (hdes : IsApproxComplexProjectiveDesign d t ε s ψ)
    (v : EuclideanSpace ℂ (Fin t → Fin d)) :
    ‖Matrix.toEuclideanLin
        ((1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) -
          (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t) v‖ ≤
      approxDesignDelta d t ε * ‖v‖ := by
  set N := Nat.choose (d + t - 1) t; have hN : 1 ≤ N := Nat.choose_pos (by omega)
  obtain ⟨hD, hPD, hDtr, hD2tr⟩ := approxDesign_diff_props hd hdes
  refine hermitian_opNorm_le_of_eigenvalues_sq_le hD (approxDesignDelta_nonneg d t ε) (fun i ↦ ?_) v
  have h1 := hermitian_eigenvalue_sq_le_of_proj_support hN hε hD (symSubspaceProj_conjTranspose d t)
    (symSubspaceProj_mul_self d t) (trace_symSubspaceProj d t) hPD hDtr hD2tr i
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
  rw [approxDesignDelta_def, div_pow, mul_pow, Real.sq_sqrt hε, Real.sq_sqrt hN_nn]; exact h1

/-- **Theorem 25** (Eq. (21) of `arXiv:2404.18847v1`): for any $\varepsilon$-approximate complex
projective $t$-design in dimension $d \ge 1$ ($\varepsilon \ge 0$), the empirical $t$-copy operator
differs from $\frac{1}{\binom{d+t-1}{t}}\Pi_{\mathrm{sym}}$ by at most
$\delta = \sqrt{\varepsilon}\sqrt{d_{\mathrm{sym}} - 1} / d_{\mathrm{sym}}$ on unit vectors. -/
theorem approxDesign_opNorm_bound {d t : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type*}
    {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (hdes : IsApproxComplexProjectiveDesign d t ε s ψ)
    (v : EuclideanSpace ℂ (Fin t → Fin d)) (hv : ‖v‖ ≤ 1) :
    ‖Matrix.toEuclideanLin
        ((1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) -
          (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t) v‖ ≤
      approxDesignDelta d t ε :=
  (approxDesign_opNorm_mul_le hd hε hdes v).trans
    (mul_le_of_le_one_right (approxDesignDelta_nonneg d t ε) hv)

/-- **Theorem 25 (`ContinuousLinearMap` operator norm)**: the operator norm of the discrepancy
$\frac{1}{|s|}\sum_{i\in s} |\psi_i\rangle\langle\psi_i|^{\otimes t} -
\frac{1}{d_{\mathrm{sym}}}\Pi_{\mathrm{sym}}$ as a bounded linear operator on
$(\mathbb{C}^d)^{\otimes t}$ is at most `approxDesignDelta d t ε`. -/
theorem approxDesign_clm_opNorm_le {d t : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type*}
    {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (hdes : IsApproxComplexProjectiveDesign d t ε s ψ) :
    ‖(Matrix.toEuclideanLin
        ((1 / (s.card : ℂ)) • ∑ i ∈ s, tensorPowerProj t (ψ i) -
          (1 / (Nat.choose (d + t - 1) t : ℂ)) • symSubspaceProj d t)).toContinuousLinearMap‖ ≤
      approxDesignDelta d t ε :=
  ContinuousLinearMap.opNorm_le_bound _ (approxDesignDelta_nonneg d t ε)
    (approxDesign_opNorm_mul_le hd hε hdes)

end ApproxDesignOpNorm

/-! ### 2. Tomographic Implementation Time and Reconstruction Error (Corollary 27 & App. F.1) -/

section TomographicReconstruction

/-- Total experimental time $T = N\bigl[\frac{k(k+1)}{2}\tau_{\mathrm{int}} +
(k+1)\tau_{\mathrm{prep}}\bigr]$ for $N$ samples per basis across $U^0, \dots, U^k$
(Corollary 27, Eq. (25) of `arXiv:2404.18847v1`). -/
noncomputable def tomographyTotalTime (N k : ℕ) (τ_int τ_prep : ℝ) : ℝ :=
  (N : ℝ) * (((k * (k + 1) : ℝ) / 2) * τ_int + ((k + 1 : ℝ)) * τ_prep)

/-- Definitional unfolding of `tomographyTotalTime`. -/
lemma tomographyTotalTime_def (N k : ℕ) (τ_int τ_prep : ℝ) :
    tomographyTotalTime N k τ_int τ_prep =
      (N : ℝ) * (((k * (k + 1) : ℝ) / 2) * τ_int + ((k + 1 : ℝ)) * τ_prep) := by rfl

/-- Additive expansion of `tomographyTotalTime` across the $k + 1$ bases $j = 0, \dots, k$, where
basis $U^j$ requires $j$ applications of the interaction time $\tau_{\mathrm{int}}$ plus one
state preparation $\tau_{\mathrm{prep}}$. -/
theorem tomographyTotalTime_eq_sum (N k : ℕ) (τ_int τ_prep : ℝ) :
    tomographyTotalTime N k τ_int τ_prep =
      (N : ℝ) * ∑ j : Fin (k + 1), ((j : ℝ) * τ_int + τ_prep) := by
  rw [tomographyTotalTime_def]; congr 1
  induction k with
  | zero => rw [Fin.sum_univ_one]; simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    push_cast at ih ⊢; linarith

/-- Partial trace $\mathrm{Tr}_A$ over the first tensor factor of an operator on
$\mathbb{C}^d \otimes \mathbb{C}^d$. -/
noncomputable def partialTraceLeft {d : ℕ} (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun β β' ↦ ∑ α : Fin d, M (α, β) (α, β')

/-- Definitional unfolding of `partialTraceLeft`. -/
lemma partialTraceLeft_def {d : ℕ} (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    partialTraceLeft M = Matrix.of fun β β' ↦ ∑ α : Fin d, M (α, β) (α, β') := by rfl

/-- Entry evaluation of `partialTraceLeft`. -/
@[simp, grind =] lemma partialTraceLeft_apply {d : ℕ}
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (β β' : Fin d) :
    partialTraceLeft M β β' = ∑ α : Fin d, M (α, β) (α, β') := by rfl

/-- Linear tomographic state reconstruction formula
$\tilde{\rho} = \frac{d}{|s|} \sum_{j \in s} ((d + 1)\langle \psi_j | \rho | \psi_j \rangle - 1)
|\psi_j\rangle\langle\psi_j|$ (Corollary 27, Eq. (26) and Eq. (F11) of `arXiv:2404.18847v1`). -/
noncomputable def linearTomographyReconstruct {d : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((d : ℂ) / (s.card : ℂ)) •
    ∑ j ∈ s, (((d : ℂ) + 1) * (⟪ψ j, Matrix.toEuclideanLin ρ (ψ j)⟫_ℂ) - 1) • stateProj (ψ j)

/-- Definitional unfolding of `linearTomographyReconstruct`. -/
lemma linearTomographyReconstruct_def {d : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    linearTomographyReconstruct s ψ ρ = ((d : ℂ) / (s.card : ℂ)) •
      ∑ j ∈ s, (((d : ℂ) + 1) * (⟪ψ j, Matrix.toEuclideanLin ρ (ψ j)⟫_ℂ) - 1) • stateProj (ψ j) :=
  by rfl

private noncomputable def relabel2 {d : ℕ} (M : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ M ![p.1, p.2] ![q.1, q.2]

private noncomputable def rhoTensorOne {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ ρ p.1 q.1 * if p.2 = q.2 then 1 else 0

private noncomputable def tensorVec {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin 2 → Fin d) :=
  WithLp.toLp 2 fun i ↦ x (i 0) * y (i 1)

private lemma norm_tensorVec {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    ‖tensorVec x y‖ = ‖x‖ * ‖y‖ := by
  have hsq : ‖tensorVec x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq (tensorVec x y), EuclideanSpace.norm_sq_eq x,
      EuclideanSpace.norm_sq_eq y, ← Fintype.sum_equiv (finTwoArrowEquiv (Fin d)).symm
      (fun p : Fin d × Fin d ↦ ‖x p.1‖ ^ 2 * ‖y p.2‖ ^ 2)
      (fun i : Fin 2 → Fin d ↦ ‖(tensorVec x y) i‖ ^ 2) fun p ↦ by
        change ‖x p.1‖ ^ 2 * ‖y p.2‖ ^ 2 =
          ‖x ((![p.1, p.2] : Fin 2 → Fin d) 0) * y ((![p.1, p.2] : Fin 2 → Fin d) 1)‖ ^ 2
        rw [norm_mul, mul_pow]; rfl, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦
      (Finset.mul_sum Finset.univ (fun b ↦ ‖y b‖ ^ 2) (‖x a‖ ^ 2)).symm
  nlinarith [norm_nonneg (tensorVec x y), norm_nonneg x, norm_nonneg y,
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]

private lemma partialTraceLeft_rhoTensorOne_mul {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (β β' : Fin d) :
    partialTraceLeft (rhoTensorOne ρ * M) β β' =
      ∑ α : Fin d, ∑ γ : Fin d, ρ α γ * M (γ, β) (α, β') := by
  simp only [partialTraceLeft_apply, Matrix.mul_apply, rhoTensorOne, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_eq_single β] <;> simp_all [eq_comm]

private lemma partialTraceLeft_rhoTensorOne_tensorPowerProj {d : ℕ}
    (ρ : Matrix (Fin d) (Fin d) ℂ) (φ : EuclideanSpace ℂ (Fin d)) :
    partialTraceLeft (rhoTensorOne ρ * relabel2 (tensorPowerProj 2 φ)) =
      ⟪φ, Matrix.toEuclideanLin ρ φ⟫_ℂ • stateProj φ := by
  ext β β'; rw [partialTraceLeft_rhoTensorOne_mul]
  simp only [relabel2, Matrix.of_apply, tensorPowerProj_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', Matrix.smul_apply, smul_eq_mul,
    stateProj_apply]
  have hinner : ⟪φ, Matrix.toEuclideanLin ρ φ⟫_ℂ =
      ∑ α : Fin d, ∑ γ : Fin d, star (φ α) * ρ α γ * φ γ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [RCLike.inner_apply, Complex.star_def, mul_comm]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hinner, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma symSubspaceProj_two_relabel2_apply {d : ℕ} (p q : Fin d × Fin d) :
    relabel2 (symSubspaceProj d 2) p q =
      (1 / 2 : ℂ) * ((if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) +
        (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0)) := by
  simp only [relabel2, Matrix.of_apply, symSubspaceProj_def, Matrix.smul_apply,
    Matrix.sum_apply, permMatrix_apply, Nat.factorial_two, Nat.cast_ofNat, smul_eq_mul]; congr 1
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
    Finset.sum_pair (by decide)]
  simp only [Fin.forall_fin_two, Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma choose_add_two_sub_one_two_complex (d : ℕ) :
    (Nat.choose (d + 2 - 1) 2 : ℂ) = (d : ℂ) * ((d : ℂ) + 1) / 2 := by
  have hnat : 2 * Nat.choose (d + 1) 2 = d * (d + 1) := by
    have h := (Nat.add_one_mul_choose_eq d 1).symm; rw [Nat.choose_one_right] at h; linarith
  have hc : (2 : ℂ) * (Nat.choose (d + 1) 2 : ℂ) = (d : ℂ) * ((d : ℂ) + 1) := by exact_mod_cast hnat
  rw [show d + 2 - 1 = d + 1 by omega]; linear_combination hc / 2

private noncomputable def designDiff2 {d : ℕ} {ι : Type*} (s : Finset ι)
    (ψ : ι → EuclideanSpace ℂ (Fin d)) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  (1 / (s.card : ℂ)) • ∑ j ∈ s, tensorPowerProj 2 (ψ j) -
    (1 / (Nat.choose (d + 1) 2 : ℂ)) • symSubspaceProj d 2

private lemma linearTomographyReconstruct_sub_eq {d : ℕ} (hd : 1 ≤ d) {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : ∀ j ∈ s, ‖ψ j‖ = 1)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (htr : ρ.trace = 1) :
    linearTomographyReconstruct s ψ ρ - ρ =
      ((d : ℂ) * ((d : ℂ) + 1)) •
          partialTraceLeft (rhoTensorOne ρ * relabel2 (designDiff2 s ψ)) -
        (d : ℂ) • partialTraceLeft (relabel2 (designDiff2 s ψ)) ∧
      partialTraceLeft (relabel2 (designDiff2 s ψ)) =
        (1 / (s.card : ℂ)) • ∑ j ∈ s, stateProj (ψ j) -
          (1 / (Nat.choose (d + 1) 2 : ℂ)) • ((((d : ℂ) + 1) / 2) • 1) := by
  have hsub : ∀ M N : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      partialTraceLeft (M - N) = partialTraceLeft M - partialTraceLeft N := fun M N ↦ by
    ext β β'; simp [partialTraceLeft_apply, Finset.sum_sub_distrib]
  have hsmul : ∀ (c : ℂ) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      partialTraceLeft (c • M) = c • partialTraceLeft M := fun c M ↦ by
    ext β β'; simp [partialTraceLeft_apply, Finset.mul_sum]
  have hpt_sym : partialTraceLeft (relabel2 (symSubspaceProj d 2)) =
      (((d : ℂ) + 1) / 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext β β'; simp only [partialTraceLeft_apply, symSubspaceProj_two_relabel2_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hβ : β = β'
    · subst hβ; simp only [and_true, ↓reduceIte, mul_one]
      have hdiag : (∑ x : Fin d, if x = β ∧ β = x then (1 : ℂ) else 0) = 1 := by
        simp_rw [show ∀ x : Fin d, (x = β ∧ β = x) ↔ x = β from
          fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩]; rw [Finset.sum_ite_eq' Finset.univ β]; simp
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hdiag]; ring
    · simp only [hβ, and_false, ↓reduceIte, zero_add, mul_zero]
      exact Finset.sum_eq_zero fun x _ ↦ by by_cases hx : x = β' <;> simp [hx, hβ]
  have hrel : relabel2 (designDiff2 s ψ) =
      (1 / (s.card : ℂ)) • ∑ j ∈ s, relabel2 (tensorPowerProj 2 (ψ j)) -
        (1 / (Nat.choose (d + 1) 2 : ℂ)) • relabel2 (symSubspaceProj d 2) := by
    ext p q; simp [designDiff2, relabel2, Matrix.sum_apply]
  have hpt2 : partialTraceLeft (relabel2 (designDiff2 s ψ)) =
      (1 / (s.card : ℂ)) • ∑ j ∈ s, stateProj (ψ j) -
        (1 / (Nat.choose (d + 1) 2 : ℂ)) • ((((d : ℂ) + 1) / 2) • 1) := by
    have hpt_tp : ∀ φ : EuclideanSpace ℂ (Fin d), ‖φ‖ = 1 →
        partialTraceLeft (relabel2 (tensorPowerProj 2 φ)) = stateProj φ := fun φ hφ ↦ by
      ext β β'; simp only [partialTraceLeft_apply, relabel2, Matrix.of_apply, tensorPowerProj_apply,
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul', stateProj_apply]
      have hnorm : (∑ α : Fin d, φ α * star (φ α)) = 1 := by
        have h1 : (∑ α : Fin d, φ α * star (φ α)) = (‖φ‖ ^ 2 : ℂ) := by
          rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun α _ ↦ mul_star_self_c (φ α)
        rw [h1, hφ]; simp
      calc (∑ α : Fin d, φ α * φ β * (star (φ α) * star (φ β')))
          = (∑ α : Fin d, φ α * star (φ α)) * (φ β * star (φ β')) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = φ β * star (φ β') := by rw [hnorm, one_mul]
    rw [hrel, hsub, hsmul, hsmul, hpt_sym]; congr 2; ext β β'
    simp only [partialTraceLeft_apply, Matrix.sum_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [← partialTraceLeft_apply, hpt_tp _ (hψ j hj)]
  refine ⟨?_, hpt2⟩
  have hpt_rho_sym : partialTraceLeft (rhoTensorOne ρ * relabel2 (symSubspaceProj d 2)) =
      (1 / 2 : ℂ) • (1 + ρ) := by
    ext β β'; rw [partialTraceLeft_rhoTensorOne_mul]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    have hsplit : ∀ α γ : Fin d, ρ α γ * relabel2 (symSubspaceProj d 2) (γ, β) (α, β') =
        (1 / 2 : ℂ) * ((if γ = α ∧ β = β' then ρ α γ else 0) +
          (if γ = β' ∧ β = α then ρ α γ else 0)) := fun α γ ↦ by
      rw [symSubspaceProj_two_relabel2_apply]; split_ifs <;> ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hs1 : (∑ α : Fin d, ∑ γ : Fin d, if γ = α ∧ β = β' then ρ α γ else 0) =
        if β = β' then 1 else 0 := by
      by_cases hβ : β = β'
      · subst hβ; simp only [and_true, ↓reduceIte]
        rw [Finset.sum_congr rfl fun α _ ↦ show (∑ γ : Fin d, if γ = α then ρ α γ else 0) =
          ρ α α by simp]; simpa [Matrix.trace] using htr
      · simp [hβ]
    have hs2 : (∑ α : Fin d, ∑ γ : Fin d, if γ = β' ∧ β = α then ρ α γ else 0) = ρ β β' := by
      rw [Finset.sum_eq_single β] <;> simp_all [eq_comm]
    rw [hs1, hs2]
  have hpt1 : partialTraceLeft (rhoTensorOne ρ * relabel2 (designDiff2 s ψ)) =
      (1 / (s.card : ℂ)) • ∑ j ∈ s, ⟪ψ j, Matrix.toEuclideanLin ρ (ψ j)⟫_ℂ • stateProj (ψ j) -
      (1 / (Nat.choose (d + 1) 2 : ℂ)) • ((1 / 2 : ℂ) • (1 + ρ)) := by
    rw [hrel, Matrix.mul_sub, hsub, mul_smul_comm, hsmul, Matrix.mul_sum,
      show partialTraceLeft (∑ j ∈ s, rhoTensorOne ρ * relabel2 (tensorPowerProj 2 (ψ j))) =
        ∑ j ∈ s, ⟪ψ j, Matrix.toEuclideanLin ρ (ψ j)⟫_ℂ • stateProj (ψ j) by
          ext β β'; simp only [partialTraceLeft_apply, Matrix.sum_apply]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← partialTraceLeft_apply, partialTraceLeft_rhoTensorOne_tensorPowerProj],
      mul_smul_comm, hsmul, hpt_rho_sym]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne'
  rw [linearTomographyReconstruct_def, hpt1, hpt2, show d + 1 = d + 2 - 1 by omega,
    choose_add_two_sub_one_two_complex]
  simp only [smul_sub, smul_smul, Finset.smul_sum]
  rw [show (∑ j ∈ s, (((d : ℂ) / (s.card : ℂ)) *
        (((d : ℂ) + 1) * ⟪ψ j, Matrix.toEuclideanLin ρ (ψ j)⟫_ℂ - 1)) • stateProj (ψ j)) =
      ∑ j ∈ s, (((d : ℂ) * ((d : ℂ) + 1) * (1 / (s.card : ℂ)) *
          ⟪ψ j, Matrix.toEuclideanLin ρ (ψ j)⟫_ℂ) • stateProj (ψ j) -
        ((d : ℂ) * (1 / (s.card : ℂ))) • stateProj (ψ j)) from
      Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_smul]; congr 1; ring,
    Finset.sum_sub_distrib,
    show (d : ℂ) * ((d : ℂ) + 1) * (1 / ((d : ℂ) * ((d : ℂ) + 1) / 2) * (1 / 2)) = 1 by
      field_simp [hd0, hd1],
    show (d : ℂ) * (1 / ((d : ℂ) * ((d : ℂ) + 1) / 2) * (((d : ℂ) + 1) / 2)) = 1 by
      field_simp [hd0, hd1],
    one_smul, one_smul]; simp only [mul_assoc]; abel

private lemma inner_tensorVec_toEuclideanLin_eq {d : ℕ}
    (D : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) (x u y w : EuclideanSpace ℂ (Fin d)) :
    ⟪tensorVec x u, Matrix.toEuclideanLin D (tensorVec y w)⟫_ℂ =
      ∑ β : Fin d, ∑ β' : Fin d, ∑ α : Fin d, ∑ γ : Fin d,
        star (u β) * (star (x γ) * y α * D ![γ, β] ![α, β'] * w β') := by
  have h1 := Fintype.sum_equiv (finTwoArrowEquiv (Fin d)).symm
    (fun p : Fin d × Fin d ↦
      ⟪(tensorVec x u) ![p.1, p.2], (Matrix.toEuclideanLin D (tensorVec y w)) ![p.1, p.2]⟫_ℂ)
    (fun i : Fin 2 → Fin d ↦ ⟪(tensorVec x u) i, (Matrix.toEuclideanLin D (tensorVec y w)) i⟫_ℂ)
    fun p ↦ by simp [finTwoArrowEquiv_symm_apply]
  have hterm : ∀ p : Fin d × Fin d,
      ⟪(tensorVec x u) ![p.1, p.2], (Matrix.toEuclideanLin D (tensorVec y w)) ![p.1, p.2]⟫_ℂ =
      ∑ β' : Fin d, ∑ α : Fin d,
        star (u p.2) * (star (x p.1) * y α * D ![p.1, p.2] ![α, β'] * w β') := fun p ↦ by
    rw [RCLike.inner_apply, Complex.star_def, mul_comm]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tensorVec]
    have h2 := Fintype.sum_equiv (finTwoArrowEquiv (Fin d)).symm
      (fun q : Fin d × Fin d ↦ D ![p.1, p.2] ![q.1, q.2] * (y q.1 * w q.2))
      (fun j : Fin 2 → Fin d ↦ D ![p.1, p.2] j * (y (j 0) * w (j 1)))
      fun q ↦ by simp [finTwoArrowEquiv_symm_apply]
    rw [← h2, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul]; ring
  rw [PiLp.inner_apply, ← h1]; simp_rw [hterm, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma inner_partialTraceLeft_mul_eq {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → EuclideanSpace ℂ (Fin d)) (c : Fin d → ℂ)
    (hM : ∀ α γ : Fin d, M α γ = ∑ r : Fin d, c r * b r α * star (b r γ))
    (D : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) (u w : EuclideanSpace ℂ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin (partialTraceLeft (rhoTensorOne M * relabel2 D)) w⟫_ℂ =
      ∑ r : Fin d, c r * ⟪tensorVec (b r) u, Matrix.toEuclideanLin D (tensorVec (b r) w)⟫_ℂ := by
  have hlhs : ⟪u, Matrix.toEuclideanLin
      (partialTraceLeft (rhoTensorOne M * relabel2 D)) w⟫_ℂ =
      ∑ β : Fin d, ∑ β' : Fin d, ∑ α : Fin d, ∑ γ : Fin d,
        star (u β) * (M α γ * D ![γ, β] ![α, β'] * w β') := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [RCLike.inner_apply, Complex.star_def, mul_comm]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      partialTraceLeft_rhoTensorOne_mul, relabel2, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  have hrhs : (∑ r : Fin d, c r *
      ⟪tensorVec (b r) u, Matrix.toEuclideanLin D (tensorVec (b r) w)⟫_ℂ) =
      ∑ β : Fin d, ∑ β' : Fin d, ∑ α : Fin d, ∑ γ : Fin d,
        star (u β) * ((∑ r : Fin d, c r * b r α * star (b r γ)) *
          D ![γ, β] ![α, β'] * w β') := by
    simp_rw [inner_tensorVec_toEuclideanLin_eq D _ u _ w, Finset.mul_sum]
    iterate 4 (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hlhs, hrhs]; iterate 4 (refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  exact congrArg (fun x : ℂ ↦ star (u _) * (x * D ![_, _] ![_, _] * w _)) (hM _ _)

private lemma inner_partialTraceLeft_rhoTensorOne_eq {d : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian)
    (D : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) (u w : EuclideanSpace ℂ (Fin d)) :
    ⟪u, Matrix.toEuclideanLin (partialTraceLeft (rhoTensorOne ρ * relabel2 D)) w⟫_ℂ =
      ∑ r : Fin d, (hρ.eigenvalues r : ℂ) *
        ⟪tensorVec (hρ.eigenvectorBasis r) u,
          Matrix.toEuclideanLin D (tensorVec (hρ.eigenvectorBasis r) w)⟫_ℂ ∧
      ⟪u, Matrix.toEuclideanLin (partialTraceLeft (relabel2 D)) w⟫_ℂ =
        ∑ r : Fin d, ⟪tensorVec (hρ.eigenvectorBasis r) u,
          Matrix.toEuclideanLin D (tensorVec (hρ.eigenvectorBasis r) w)⟫_ℂ := by
  let U : Matrix (Fin d) (Fin d) ℂ := (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hρ_diag : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hρ.spectral_theorem
  refine ⟨inner_partialTraceLeft_mul_eq ρ hρ.eigenvectorBasis (fun r ↦ (hρ.eigenvalues r : ℂ))
      (fun α γ ↦ ?_) D u w, ?_⟩
  · have h1 := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M α γ) hρ_diag
    simp only [Matrix.mul_apply, Matrix.diagonal, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.conjTranspose_apply, U,
      Matrix.IsHermitian.eigenvectorUnitary_apply] at h1
    rw [h1]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have h1 : rhoTensorOne (1 : Matrix (Fin d) (Fin d) ℂ) * relabel2 D = relabel2 D := by
      ext p q; simp only [Matrix.mul_apply, rhoTensorOne, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2] <;> simp_all [eq_comm]
      · exact fun γ _ hγ ↦ by simp [Ne.symm hγ]
      · exact fun hmem ↦ absurd (Finset.mem_univ p.1) hmem
    have hproj : ∀ α γ : Fin d, (1 : Matrix (Fin d) (Fin d) ℂ) α γ =
        ∑ r : Fin d, (1 : ℂ) * hρ.eigenvectorBasis r α * star (hρ.eigenvectorBasis r γ) :=
      fun α γ ↦ by simpa [Matrix.sum_apply, stateProj_apply, one_mul] using (congrArg
        (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M α γ)
        (orthonormal_sum_stateProj_eq_one hρ.eigenvectorBasis.orthonormal)).symm
    rw [← h1]; simpa only [one_mul] using inner_partialTraceLeft_mul_eq
      (1 : Matrix (Fin d) (Fin d) ℂ) hρ.eigenvectorBasis (fun _ ↦ 1) hproj D u w

private lemma designDiff_pair_norm_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type*}
    {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h2 : IsApproxComplexProjectiveDesign d 2 ε s ψ)
    {b u w : EuclideanSpace ℂ (Fin d)} (hb : ‖b‖ = 1) :
    ‖⟪tensorVec b u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec b w)⟫_ℂ‖ ≤
      approxDesignDelta d 2 ε * ‖u‖ * ‖w‖ := by
  have hlin : ‖Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec b w)‖ ≤
      approxDesignDelta d 2 ε * ‖w‖ := by
    have h := approxDesign_opNorm_mul_le hd hε h2 (tensorVec b w)
    rwa [norm_tensorVec, hb, one_mul, show d + 2 - 1 = d + 1 by omega] at h
  calc ‖⟪tensorVec b u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec b w)⟫_ℂ‖
      ≤ ‖tensorVec b u‖ * ‖Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec b w)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (approxDesignDelta d 2 ε * ‖w‖) := by
        rw [norm_tensorVec, hb, one_mul]; exact mul_le_mul_of_nonneg_left hlin (norm_nonneg _)
    _ = approxDesignDelta d 2 ε * ‖u‖ * ‖w‖ := by ring

private lemma norm_toEuclideanLin_mul_le_of_inner_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hinner : ∀ u w : EuclideanSpace ℂ (Fin d), ‖⟪u, Matrix.toEuclideanLin M w⟫_ℂ‖ ≤ B * ‖u‖ * ‖w‖)
    (w : EuclideanSpace ℂ (Fin d)) : ‖Matrix.toEuclideanLin M w‖ ≤ B * ‖w‖ := by
  set y := Matrix.toEuclideanLin M w
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg hB (norm_nonneg w)
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h := hinner (((‖y‖⁻¹ : ℝ) : ℂ) • y) w
    rwa [inner_smul_left, inner_self_eq_norm_sq_to_K, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne', mul_one,
      RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal,
      show (((‖y‖⁻¹ : ℝ) : ℂ) : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2 = ((‖y‖ : ℝ) : ℂ) by
        push_cast; field_simp [hy_pos.ne'],
      Complex.norm_real, Real.norm_of_nonneg hy_pos.le] at h

private lemma linearTomographyReconstruct_mul_le_of_oneDesign {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 ≤ ε) {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h1 : IsComplexProjectiveDesign d 1 s ψ)
    (h2 : IsApproxComplexProjectiveDesign d 2 ε s ψ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (w : EuclideanSpace ℂ (Fin d)) :
    ‖Matrix.toEuclideanLin (linearTomographyReconstruct s ψ ρ - ρ) w‖ ≤
      (d : ℝ) * ((d : ℝ) + 1) * approxDesignDelta d 2 ε * ‖w‖ := by
  have h1' := (isComplexProjectiveDesign_iff d 1 s ψ).mp h1
  have h2' := (isApproxComplexProjectiveDesign_iff d 2 ε s ψ).mp h2
  obtain ⟨hsub_eq, hpt_eq⟩ := linearTomographyReconstruct_sub_eq hd h2'.2.1 hρ.trace
  have hpt_zero : partialTraceLeft (relabel2 (designDiff2 s ψ)) = 0 := by
    ext β β'
    have h1_entry : (1 / (s.card : ℂ)) * (∑ j ∈ s, stateProj (ψ j)) β β' =
        ((1 / (Nat.choose (d + 1 - 1) 1 : ℂ)) • symSubspaceProj d 1)
          (fun _ ↦ β) (fun _ ↦ β') := by
      simpa [tensorPowerProj_apply, stateProj_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul] using congrArg
          (fun M : Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ ↦ M (fun _ ↦ β) (fun _ ↦ β')) h1'.2.2
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne'
    rw [hpt_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, Matrix.zero_apply, h1_entry,
      Matrix.smul_apply, smul_eq_mul,
      show symSubspaceProj d 1 (fun _ ↦ β) (fun _ ↦ β') = if β = β' then 1 else 0 by
        simp [symSubspaceProj_def, permMatrix_apply],
      show d + 1 - 1 = d by omega, Nat.choose_one_right, show d + 1 = d + 2 - 1 by omega,
      choose_add_two_sub_one_two_complex]
    split_ifs <;> field_simp [hd0, hd1] <;> ring
  have hdiff : linearTomographyReconstruct s ψ ρ - ρ =
      ((d : ℂ) * ((d : ℂ) + 1)) •
        partialTraceLeft (rhoTensorOne ρ * relabel2 (designDiff2 s ψ)) := by
    rw [hsub_eq, hpt_zero, smul_zero, sub_zero]
  refine norm_toEuclideanLin_mul_le_of_inner_le _
    (mul_nonneg (by positivity) (approxDesignDelta_nonneg d 2 ε)) (fun u w' ↦ ?_) w
  rw [hdiff, map_smul, LinearMap.smul_apply, inner_smul_right,
    (inner_partialTraceLeft_rhoTensorOne_eq hρ.isHermitian (designDiff2 s ψ) u w').1, norm_mul,
    show ‖(d : ℂ) * ((d : ℂ) + 1)‖ = (d : ℝ) * ((d : ℝ) + 1) by
      rw [norm_mul, Complex.norm_natCast, show (d : ℂ) + 1 = ((d + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]; push_cast; rfl]
  have hsum_eig : ∑ r : Fin d, hρ.isHermitian.eigenvalues r = 1 := Complex.ofReal_injective (by
    simpa [Complex.ofReal_sum, hρ.trace] using hρ.isHermitian.trace_eq_sum_eigenvalues.symm)
  let lam := hρ.isHermitian.eigenvalues; let b := hρ.isHermitian.eigenvectorBasis
  have hsum_norm : ‖∑ r : Fin d, (lam r : ℂ) *
        ⟪tensorVec (b r) u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec (b r) w')⟫_ℂ‖ ≤
      approxDesignDelta d 2 ε * ‖u‖ * ‖w'‖ := (norm_sum_le _ _).trans <| calc
    ∑ r : Fin d, ‖(lam r : ℂ) *
          ⟪tensorVec (b r) u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec (b r) w')⟫_ℂ‖
      ≤ ∑ r : Fin d, lam r * (approxDesignDelta d 2 ε * ‖u‖ * ‖w'‖) := Finset.sum_le_sum fun r _ ↦
        by have hnn := hρ.posSemidef.eigenvalues_nonneg r
           rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
           exact mul_le_mul_of_nonneg_left
             (designDiff_pair_norm_le hd hε h2 (b.orthonormal.1 r)) hnn
    _ = approxDesignDelta d 2 ε * ‖u‖ * ‖w'‖ := by rw [← Finset.sum_mul, hsum_eig, one_mul]
  exact (mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans_eq (by ring)

/-- **Corollary 27 / Subsection F.1** (Eqs. (27) and (F12)–(F13) of `arXiv:2404.18847v1`): when
an $\varepsilon$-approximate $2$-design is also a $1$-design (in particular, for every cyclic
ensemble of orthonormal bases), the linear tomographic reconstruction error for any density matrix
`ρ.IsDensityMatrix` satisfies $\|\tilde{\rho} - \rho\|_\infty \le d(d + 1)\delta$. -/
theorem linearTomographyReconstruct_opNorm_le_of_oneDesign {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 ≤ ε) {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h1 : IsComplexProjectiveDesign d 1 s ψ)
    (h2 : IsApproxComplexProjectiveDesign d 2 ε s ψ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (w : EuclideanSpace ℂ (Fin d)) (hw : ‖w‖ ≤ 1) :
    ‖Matrix.toEuclideanLin (linearTomographyReconstruct s ψ ρ - ρ) w‖ ≤
      (d : ℝ) * ((d : ℝ) + 1) * approxDesignDelta d 2 ε :=
  (linearTomographyReconstruct_mul_le_of_oneDesign hd hε h1 h2 hρ w).trans
    (mul_le_of_le_one_right (mul_nonneg (by positivity) (approxDesignDelta_nonneg d 2 ε)) hw)

/-- **`ContinuousLinearMap` operator-norm corollary** for linear tomography from a $1$-design and
$\varepsilon$-approximate $2$-design. -/
theorem linearTomographyReconstruct_clm_opNorm_le_of_oneDesign {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 ≤ ε) {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h1 : IsComplexProjectiveDesign d 1 s ψ)
    (h2 : IsApproxComplexProjectiveDesign d 2 ε s ψ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖(Matrix.toEuclideanLin (linearTomographyReconstruct s ψ ρ - ρ)).toContinuousLinearMap‖ ≤
      (d : ℝ) * ((d : ℝ) + 1) * approxDesignDelta d 2 ε :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (approxDesignDelta_nonneg d 2 ε))
    (linearTomographyReconstruct_mul_le_of_oneDesign hd hε h1 h2 hρ)

private lemma linearTomographyReconstruct_mul_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h2 : IsApproxComplexProjectiveDesign d 2 ε s ψ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (w : EuclideanSpace ℂ (Fin d)) :
    ‖Matrix.toEuclideanLin (linearTomographyReconstruct s ψ ρ - ρ) w‖ ≤
      (d : ℝ) * (2 * (d : ℝ) - 1) * approxDesignDelta d 2 ε * ‖w‖ := by
  have h2' := (isApproxComplexProjectiveDesign_iff d 2 ε s ψ).mp h2
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine norm_toEuclideanLin_mul_le_of_inner_le _
    (mul_nonneg (by nlinarith) (approxDesignDelta_nonneg d 2 ε)) (fun u w' ↦ ?_) w
  obtain ⟨hdiff, _⟩ := linearTomographyReconstruct_sub_eq hd h2'.2.1 hρ.trace
  obtain ⟨hpt_rho, hpt_rel⟩ := inner_partialTraceLeft_rhoTensorOne_eq hρ.isHermitian
    (designDiff2 s ψ) u w'
  rw [hdiff, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_sub_right, inner_smul_right, inner_smul_right, hpt_rho, hpt_rel]
  have hsum_eig : ∑ r : Fin d, hρ.isHermitian.eigenvalues r = 1 := Complex.ofReal_injective (by
    simpa [Complex.ofReal_sum, hρ.trace] using hρ.isHermitian.trace_eq_sum_eigenvalues.symm)
  let lam := hρ.isHermitian.eigenvalues; let b := hρ.isHermitian.eigenvectorBasis
  rw [show ((d : ℂ) * ((d : ℂ) + 1)) * (∑ r : Fin d, (lam r : ℂ) *
        ⟪tensorVec (b r) u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec (b r) w')⟫_ℂ) -
      (d : ℂ) * (∑ r : Fin d,
        ⟪tensorVec (b r) u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec (b r) w')⟫_ℂ) =
      ∑ r : Fin d, (((d : ℝ) * ((d : ℝ) + 1) * lam r - (d : ℝ) : ℝ) : ℂ) *
        ⟪tensorVec (b r) u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec (b r) w')⟫_ℂ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← mul_assoc, ← sub_mul]; congr 1
      simp [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add]]
  refine (norm_sum_le _ _).trans <| calc
    ∑ r : Fin d, ‖(((d : ℝ) * ((d : ℝ) + 1) * lam r - (d : ℝ) : ℝ) : ℂ) *
          ⟪tensorVec (b r) u, Matrix.toEuclideanLin (designDiff2 s ψ) (tensorVec (b r) w')⟫_ℂ‖
      ≤ ∑ r : Fin d, (((d : ℝ) ^ 2 - (d : ℝ)) * lam r + (d : ℝ)) *
            (approxDesignDelta d 2 ε * ‖u‖ * ‖w'‖) := Finset.sum_le_sum fun r _ ↦ by
        have hlam_nn := hρ.posSemidef.eigenvalues_nonneg r
        have hlam_le_one : lam r ≤ 1 := by
          linarith [Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j)
            (Finset.mem_univ r)]
        have habs : |(d : ℝ) * ((d : ℝ) + 1) * lam r - (d : ℝ)| ≤
            ((d : ℝ) ^ 2 - (d : ℝ)) * lam r + (d : ℝ) := by rw [abs_le]; constructor <;> nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul habs (designDiff_pair_norm_le hd hε h2 (b.orthonormal.1 r))
          (norm_nonneg _) (by nlinarith)
    _ = (d : ℝ) * (2 * (d : ℝ) - 1) * approxDesignDelta d 2 ε * ‖u‖ * ‖w'‖ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_eig,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- General operator-norm bound for linear tomographic reconstruction from any
$\varepsilon$-approximate $2$-design (without assuming the $1$-design condition):
$\|\tilde{\rho} - \rho\|_\infty \le d(2d - 1)\delta$. -/
theorem linearTomographyReconstruct_opNorm_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h2 : IsApproxComplexProjectiveDesign d 2 ε s ψ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (w : EuclideanSpace ℂ (Fin d)) (hw : ‖w‖ ≤ 1) :
    ‖Matrix.toEuclideanLin (linearTomographyReconstruct s ψ ρ - ρ) w‖ ≤
      (d : ℝ) * (2 * (d : ℝ) - 1) * approxDesignDelta d 2 ε :=
  (linearTomographyReconstruct_mul_le hd hε h2 hρ w).trans <| mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr <| by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)) (approxDesignDelta_nonneg d 2 ε)) hw

/-- **`ContinuousLinearMap` operator-norm bound** for linear tomographic reconstruction from any
$\varepsilon$-approximate $2$-design. -/
theorem linearTomographyReconstruct_clm_opNorm_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (h2 : IsApproxComplexProjectiveDesign d 2 ε s ψ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖(Matrix.toEuclideanLin (linearTomographyReconstruct s ψ ρ - ρ)).toContinuousLinearMap‖ ≤
      (d : ℝ) * (2 * (d : ℝ) - 1) * approxDesignDelta d 2 ε :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr <| by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)) (approxDesignDelta_nonneg d 2 ε))
    (linearTomographyReconstruct_mul_le hd hε h2 hρ)

/-- Every cyclic ensemble of orthonormal bases $\{U^j |\beta\rangle\}_{j=0,\beta=1}^{k,d}$ for
$U \in \mathcal{U}(d)$ ($d \ge 1$) is an exact complex projective $1$-design. -/
theorem cyclicMeasurementVectors_isComplexProjectiveDesign_one {d k : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsComplexProjectiveDesign d 1 Finset.univ (cyclicMeasurementVectors d k U) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have honb : ∀ j : Fin (k + 1), Orthonormal ℂ (matColState (U ^ (j : ℕ))) := fun j ↦
    unitary_pow_col_orthonormal hU (j : ℕ)
  have hinner_sq : ∀ (b : Fin d → EuclideanSpace ℂ (Fin d)) (hb : Orthonormal ℂ b)
      (v : EuclideanSpace ℂ (Fin d)), (∑ β : Fin d, ‖⟪v, b β⟫_ℂ‖ ^ 2) = ‖v‖ ^ 2 := fun b hb v ↦ by
    have hc : (∑ β : Fin d, ((‖⟪v, b β⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ β : Fin d, ((‖⟪v, b β⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : Fin d, ∑ y : Fin d, star (v x) * stateProj (b β) x y * v y := fun β ↦ by
        rw [← mul_star_self_c, PiLp.inner_apply]
        simp only [RCLike.inner_apply, Complex.star_def, star_sum, star_mul',
          stateProj_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
      rw [Finset.sum_congr rfl fun β _ ↦ hterm β, Finset.sum_comm]
      have hinner2 : ∀ x : Fin d,
          (∑ β : Fin d, ∑ y : Fin d, star (v x) * stateProj (b β) x y * v y) = star (v x) * v x :=
        fun x ↦ by
          rw [Finset.sum_comm]
          have hxy : ∀ y : Fin d, (∑ β : Fin d, star (v x) * stateProj (b β) x y * v y) =
              star (v x) * (1 : Matrix (Fin d) (Fin d) ℂ) x y * v y := fun y ↦ by
            have hM := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M x y)
              (orthonormal_sum_stateProj_eq_one hb)
            simp only [Matrix.sum_apply] at hM; rw [← Finset.sum_mul, ← Finset.mul_sum, hM]
          rw [Finset.sum_congr rfl fun y _ ↦ hxy y, Finset.sum_eq_single x] <;> simp_all [eq_comm]
      rw [Finset.sum_congr rfl fun x _ ↦ hinner2 x, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm, mul_star_self_c]
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using hc)
  rw [isComplexProjectiveDesign_iff_welchBound_eq hd Finset.univ_nonempty
    (fun p _ ↦ by rw [cyclicMeasurementVectors_def]; exact (honb p.1).1 p.2)]
  have hsum : (∑ p : Fin (k + 1) × Fin d, ∑ q : Fin (k + 1) × Fin d,
      ‖⟪cyclicMeasurementVectors d k U p, cyclicMeasurementVectors d k U q⟫_ℂ‖ ^ (2 * 1)) =
      ((k + 1 : ℝ) * (k + 1 : ℝ) * (d : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have houter : ∀ j₁ : Fin (k + 1),
        (∑ α : Fin d, ∑ q : Fin (k + 1) × Fin d,
          ‖⟪cyclicMeasurementVectors d k U (j₁, α),
            cyclicMeasurementVectors d k U q⟫_ℂ‖ ^ (2 * 1)) = (k + 1 : ℝ) * (d : ℝ) := fun j₁ ↦ by
      simp_rw [Fintype.sum_prod_type, cyclicMeasurementVectors_apply, mul_one]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j₂ _ ↦ by
          rw [Finset.sum_congr rfl fun α _ ↦ by rw [hinner_sq _ (honb j₂), (honb j₁).1 α, one_pow],
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [Finset.sum_congr rfl fun j₁ _ ↦ houter j₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [framePotential_def, hsum, welchBound_def, show d + 1 - 1 = d by omega, Nat.choose_one_right]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast at hk_ne ⊢; field_simp [show (d : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega), hk_ne]

/-- **Corollary 27** (Eq. (27) of `arXiv:2404.18847v1`): for a cyclic $\varepsilon$-approximate
$2$-design generated by $U \in \mathcal{U}(d)$ ($d \ge 1$), linear state tomography on any density
matrix `ρ.IsDensityMatrix` achieves operator-norm accuracy
$\|\tilde{\rho} - \rho\|_\infty \le d(d + 1)\delta$ on unit vectors. -/
theorem cyclicLinearTomographyReconstruct_opNorm_le {d k : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h2 : IsApproxComplexProjectiveDesign d 2 ε Finset.univ (cyclicMeasurementVectors d k U))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (w : EuclideanSpace ℂ (Fin d)) (hw : ‖w‖ ≤ 1) :
    ‖Matrix.toEuclideanLin
        (linearTomographyReconstruct Finset.univ (cyclicMeasurementVectors d k U) ρ - ρ) w‖ ≤
      (d : ℝ) * ((d : ℝ) + 1) * approxDesignDelta d 2 ε :=
  linearTomographyReconstruct_opNorm_le_of_oneDesign hd hε
    (cyclicMeasurementVectors_isComplexProjectiveDesign_one hd hU) h2 hρ w hw

/-- **Corollary 27 (`ContinuousLinearMap` operator norm)**: for a cyclic $\varepsilon$-approximate
$2$-design generated by $U \in \mathcal{U}(d)$ ($d \ge 1$) and any density matrix
`ρ.IsDensityMatrix`,
$\|\tilde{\rho} - \rho\|_{\mathrm{op}} \le d(d + 1)\delta$. -/
theorem cyclicLinearTomographyReconstruct_clm_opNorm_le {d k : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 ≤ ε) {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h2 : IsApproxComplexProjectiveDesign d 2 ε Finset.univ (cyclicMeasurementVectors d k U))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖(Matrix.toEuclideanLin (linearTomographyReconstruct Finset.univ
        (cyclicMeasurementVectors d k U) ρ - ρ)).toContinuousLinearMap‖ ≤
      (d : ℝ) * ((d : ℝ) + 1) * approxDesignDelta d 2 ε :=
  linearTomographyReconstruct_clm_opNorm_le_of_oneDesign hd hε
    (cyclicMeasurementVectors_isComplexProjectiveDesign_one hd hU) h2 hρ

end TomographicReconstruction
end Papers.arxiv_2404_18847
