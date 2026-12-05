module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import PaperLib.LinearAlgebra.Matrix.PerronSpectralBounds
public import PaperLib.Probability.BranchingProcess.MultitypeProgeny
public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LagrangeFormula
public import Papers.arxiv_2401_12844.LocalizationDuality

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2401_12844.GeneratingPDEConverse

/-!
# Counterexamples and Symmetric Special Cases for Multicomponent Coagulation

Concrete counterexamples on genuine finite-dimensional matrix and cluster-distribution carriers
satisfying the standing assumptions of `arXiv:2401.12844v1`, together with the symmetric special
cases in which the literal formulas hold without modification.

## Main declarations

* `Papers.«arxiv-2401.12844».l2OpNorm_inv_lt_criticalGelationTime_counterexample`,
  `Papers.«arxiv-2401.12844».extinctionProb_eq_one_of_l2OpNorm_gt_one_counterexample`:
  for $m = 2$, $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, and
  $p = (1/3, 2/3)$, the matrix $A \mathrm{diag}(p)$ has $\ell^2$ operator norm $2/3$ and Perron
  root $\sqrt{2}/3$, so $\|A \mathrm{diag}(p)\|_2^{-1} = 3/2 < 2 < T_c = 3/\sqrt{2}$, and at
  $t = 2$ the expected offspring matrix $M = 2 A \mathrm{diag}(p)$ satisfies $\|M\|_2 = 4/3 > 1$
  while the multitype branching process goes extinct almost surely from every starting type.
* `Papers.«arxiv-2401.12844».boundary_monodisperse_no_gelation_counterexample`:
  for $m = 2$, $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, and
  boundary monodisperse weights $p = (1, 0)$, `monodisperseInit p` satisfies all standing
  initial-data assumptions and yields a stationary global solution of both the reduced and full
  Smoluchowski equations with conserved mass and no gelation time on $\mathbb{R}$, even though
  $\|A \mathrm{diag}(p)\|_2 = 1$.
* `Papers.«arxiv-2401.12844».localizationRate_ne_rowFormula_counterexample`,
  `Papers.«arxiv-2401.12844».localizationRate_sup_without_time_ne_counterexample`,
  `Papers.«arxiv-2401.12844».localizationRate_boundary_singularity_counterexample`:
  discrepancy between $((A P)^T \boldsymbol{\rho})_l$ and $(A P \boldsymbol{\rho})_l$ for unequal
  weights, necessity of the time factor $t$ in the Legendre–Fenchel representation, and boundary
  logarithmic divergence to $+\infty$ / impossibility of a finite convex extension onto the closed
  simplex $\Delta_2$.
* `Papers.«arxiv-2401.12844».coagGFVec_pde_converse_zero_mode_counterexample`:
  for $m = 1$, $A = (1)$, and $w_0 \equiv 0$, $w_{\mathbf{n}}(t) = t \mathbf{1}_{\{\mathbf{n} =
  \mathbf{0}\}}$ satisfies `coagGFVec w = 0`, the Burgers PDE, and all local/boundary majorant
  hypotheses on $(0, 1) \times (0, \infty)$ while failing `IsReducedSmoluchowskiSolution`.
* `Papers.«arxiv-2401.12844».criticalGelationTime_eq_inv_l2OpNorm_of_isSymm`,
  `Papers.«arxiv-2401.12844».localizationRate_eq_rowFormula_of_isSymm`,
  `Papers.«arxiv-2401.12844».isSymm_mul_diagonal_const`,
  `Papers.«arxiv-2401.12844».criticalGelationTime_and_localizationRate_of_const_weights`,
  `Papers.«arxiv-2401.12844».isSymm_mul_diagonal_iff_const_of_isIrreducible`:
  exact agreement of the Perron-root and $\ell^2$-operator-norm critical times and of the column
  and row localization rate formulas whenever $A \mathrm{diag}(p)$ is symmetric, characterized for
  symmetric irreducible $A$ by constant weight vectors $p$.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (`\label{sec:mult_comp_smol}`,
`\label{thm:gf_transform}`, `\label{thm:multitype_branching_process}`,
`\label{cor:gelation_time}`, `\label{cor:localization}`) and Section 3
(`\label{sec:proof_thm_gf_transform}`, `\label{sec:proof_of_corollaries}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2401_12844

/-! ### 1. Monodisperse Standing Assumptions and Asymmetric `A * diagonal p` Counterexample -/

section AsymmetricSpectralCounterexample

private lemma support_monodisperseInit_subset {m : ℕ} (p : Fin m → ℝ) :
    Function.support (monodisperseInit p) ⊆
      ↑(Finset.univ.image fun i : Fin m ↦ Pi.single i (1 : ℕ)) := by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra hnot
  push Not at hnot
  exact hn (monodisperseInit_of_ne fun i hi ↦ hnot i (Finset.mem_univ i) hi.symm)

private lemma finite_support_monodisperseInit {m : ℕ} (p : Fin m → ℝ) :
    (Function.support (monodisperseInit p)).Finite :=
  (Finset.finite_toSet _).subset (support_monodisperseInit_subset p)

private lemma nonempty_support_monodisperseInit {m : ℕ} {p : Fin m → ℝ} {i : Fin m}
    (hpi : p i ≠ 0) :
    (Function.support (monodisperseInit p)).Nonempty :=
  ⟨Pi.single i 1, by simpa [Function.mem_support] using hpi⟩

private lemma tsum_clusterSize_mul_monodisperseInit {m : ℕ} (p : Fin m → ℝ) :
    (∑' n : Fin m → ℕ, (clusterSize n : ℝ) * monodisperseInit p n) = ∑ i : Fin m, p i := by
  let S : Finset (Fin m → ℕ) := Finset.univ.image fun i : Fin m ↦ Pi.single i (1 : ℕ)
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    · intro i _ j _ hij
      by_contra hne
      have hi := congr_fun hij i
      simp [Pi.single_eq_of_ne hne] at hi
  · intro n hn
    have hne : ∀ i : Fin m, n ≠ Pi.single i (1 : ℕ) := by
      intro i hi
      apply hn
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
    rw [monodisperseInit_of_ne hne, mul_zero]

private def swapMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1], ![1, 0]]

private lemma isSymm_swapMat : swapMat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [swapMat]

private lemma swapMat_nonneg (i j : Fin 2) : 0 ≤ swapMat i j := by
  fin_cases i <;> fin_cases j <;> norm_num [swapMat]

private lemma isIrreducible_swapMat : swapMat.IsIrreducible := by
  refine (Matrix.isIrreducible_iff_forall_transGen swapMat_nonneg).mpr fun i j ↦ ?_
  have h01 : 0 < swapMat 0 1 := by norm_num [swapMat]
  have h10 : 0 < swapMat 1 0 := by norm_num [swapMat]
  fin_cases i <;> fin_cases j
  · exact Relation.TransGen.tail (Relation.TransGen.single h01) h10
  · exact Relation.TransGen.single h01
  · exact Relation.TransGen.single h10
  · exact Relation.TransGen.tail (Relation.TransGen.single h10) h01

private lemma l2OpNorm_swapMat_mul_diagonal_third :
    (open scoped Matrix.Norms.L2Operator in
      ‖swapMat * Matrix.diagonal ![(1 / 3 : ℝ), 2 / 3]‖) = 2 / 3 := by
  open scoped Matrix.Norms.L2Operator in
  set B : Matrix (Fin 2) (Fin 2) ℝ := swapMat * Matrix.diagonal ![(1 / 3 : ℝ), 2 / 3]
  have hle : ‖B‖ ≤ 2 / 3 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (B *ᵥ w.ofLp) 0 = (2 / 3 : ℝ) * w.ofLp 1 := by
      simp [B, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (B *ᵥ w.ofLp) 1 = (1 / 3 : ℝ) * w.ofLp 0 := by
      simp [B, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    nlinarith [sq_nonneg (w.ofLp 0)]
  have hge : 2 / 3 ≤ ‖B‖ := by
    rw [Matrix.cstar_norm_def]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    have hv : ‖v‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [v]
    have hBv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B v‖ = 2 / 3 := by
      rw [EuclideanSpace.norm_eq, Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two]
      have h0 : (B *ᵥ v.ofLp) 0 = 2 / 3 := by
        simp [B, v, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (B *ᵥ v.ofLp) 1 = 0 := by
        simp [B, v, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact Real.sqrt_sq (by positivity)
    have hbound := (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm v
    rwa [hBv, hv, mul_one] at hbound
  exact le_antisymm hle hge

private lemma perronRoot_swapMat_mul_diagonal_third :
    Matrix.perronRoot (swapMat * Matrix.diagonal ![(1 / 3 : ℝ), 2 / 3]) = Real.sqrt 2 / 3 := by
  set p : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
  set B : Matrix (Fin 2) (Fin 2) ℝ := swapMat * Matrix.diagonal p
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hB_irr : B.IsIrreducible :=
    Matrix.isIrreducible_mul_diagonal_of_pos isIrreducible_swapMat hp_pos
  let u : Fin 2 → ℝ := ![Real.sqrt 2, 1]
  have hu_pos : ∀ i : Fin 2, 0 < u i := fun i ↦ by
    fin_cases i
    · exact Real.sqrt_pos.mpr (by norm_num)
    · norm_num [u]
  have hBu : B *ᵥ u = (Real.sqrt 2 / 3) • u := by
    ext i
    fin_cases i
    · norm_num [B, p, u, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    · norm_num [B, p, u, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hB_irr (by positivity) hu_pos hBu

/-- For the symmetric irreducible kernel $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$ and positive normalized monodisperse vector $p = (1/3, 2/3)$, the product
$A \mathrm{diag}(p)$ is asymmetric with $\ell^2$ operator norm $2/3$ and Perron–Frobenius root
$\sqrt{2}/3$, so the reciprocal $\ell^2$ operator norm equals $3/2$ while the critical gelation
time satisfies $2 < T_c = 3 / \sqrt{2}$. -/
theorem l2OpNorm_inv_lt_criticalGelationTime_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let p : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 2, 0 ≤ A i j) ∧
      (∀ i : Fin 2, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧
      (∀ n : Fin 2 → ℕ, 0 ≤ monodisperseInit p n) ∧
      (∑' n : Fin 2 → ℕ, (clusterSize n : ℝ) * monodisperseInit p n = 1) ∧
      (Function.support (monodisperseInit p)).Finite ∧
      (Function.support (monodisperseInit p)).Nonempty ∧
      ¬ (A * Matrix.diagonal p).IsSymm ∧
      (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖) = 2 / 3 ∧
      Matrix.perronRoot (A * Matrix.diagonal p) = Real.sqrt 2 / 3 ∧
      (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖)⁻¹ = 3 / 2 ∧
      2 < criticalGelationTime A p ∧
      (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖)⁻¹ <
        criticalGelationTime A p := by
  intro A p
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hnot_symm : ¬ (A * Matrix.diagonal p).IsSymm := fun h ↦ by
    have h01 := h.apply 0 1
    norm_num [A, p, Matrix.mul_diagonal] at h01
  have hnorm : (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖) = 2 / 3 :=
    l2OpNorm_swapMat_mul_diagonal_third
  have hperron : Matrix.perronRoot (A * Matrix.diagonal p) = Real.sqrt 2 / 3 :=
    perronRoot_swapMat_mul_diagonal_third
  have hinv_norm :
      (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖)⁻¹ = 3 / 2 := by
    rw [hnorm]
    norm_num
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    norm_num
  have hperron_pos : 0 < Matrix.perronRoot (A * Matrix.diagonal p) := by
    rw [hperron]
    positivity
  have hTc_gt : 2 < criticalGelationTime A p := by
    rw [criticalGelationTime_def, lt_inv_comm₀ (by positivity) hperron_pos, hperron]
    linarith
  exact ⟨isSymm_swapMat, isIrreducible_swapMat, swapMat_nonneg, hp_pos, hp_sum,
    fun n ↦ monodisperseInit_nonneg (fun i ↦ (hp_pos i).le) n,
    (tsum_clusterSize_mul_monodisperseInit p).trans hp_sum,
    finite_support_monodisperseInit p,
    nonempty_support_monodisperseInit (i := 0) (by norm_num [p]),
    hnot_symm, hnorm, hperron, hinv_norm, hTc_gt, by linarith⟩

/-- At $t = 2$ for $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ and
$p = (1/3, 2/3)$, the expected offspring matrix $M = 2 A \mathrm{diag}(p)$ has $\ell^2$ operator
norm $4/3 > 1$, yet its Perron–Frobenius root is $2\sqrt{2}/3 < 1$ and the multitype Poisson
branching process goes extinct almost surely from every starting type. -/
theorem extinctionProb_eq_one_of_l2OpNorm_gt_one_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let p : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (A * Matrix.diagonal p)
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i : Fin 2, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧
      (open scoped Matrix.Norms.L2Operator in ‖M‖) = 4 / 3 ∧
      1 < (open scoped Matrix.Norms.L2Operator in ‖M‖) ∧
      Matrix.perronRoot M < 1 ∧
      (∀ i : Fin 2,
        ProbabilityTheory.multitypeExtinctionProb (coagOffspringPMF A p 2) i = 1) := by
  intro A p M
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hnorm_base : (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖) = 2 / 3 :=
    l2OpNorm_swapMat_mul_diagonal_third
  have hperron_base : Matrix.perronRoot (A * Matrix.diagonal p) = Real.sqrt 2 / 3 :=
    perronRoot_swapMat_mul_diagonal_third
  have hnormM : (open scoped Matrix.Norms.L2Operator in ‖M‖) = 4 / 3 := by
    open scoped Matrix.Norms.L2Operator in
    have hsmul : ‖M‖ = ‖(2 : ℝ)‖ * ‖A * Matrix.diagonal p‖ := norm_smul (2 : ℝ) _
    rw [hsmul, hnorm_base]
    norm_num
  have hperronM : Matrix.perronRoot M < 1 := by
    rw [Matrix.perronRoot_smul_of_nonneg (by positivity : (0 : ℝ) ≤ 2), hperron_base]
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      norm_num
    linarith
  have hA_nn : ∀ i j : Fin 2, 0 ≤ A i j := swapMat_nonneg
  have hB_irr : (A * Matrix.diagonal p).IsIrreducible :=
    Matrix.isIrreducible_mul_diagonal_of_pos isIrreducible_swapMat hp_pos
  have hM_nn : ∀ i j : Fin 2, 0 ≤ M i j := fun i j ↦
    mul_nonneg (by positivity) (hB_irr.nonneg i j)
  have hM_irr : M.IsIrreducible := by
    refine (Matrix.isIrreducible_iff_forall_transGen hM_nn).mpr fun i j ↦ ?_
    exact ((Matrix.isIrreducible_iff_forall_transGen hB_irr.nonneg).mp hB_irr i j).lift id
      fun a b hab ↦ by simpa [M] using mul_pos (by norm_num : (0 : ℝ) < 2) hab
  have hoff_eq : coagOffspringPMF A p 2 =
      poissonOffspringPMF (fun a b : Fin 2 ↦ Real.toNNReal (M a b)) := by
    rw [coagOffspringPMF_def]
    congr 1
    funext a b
    congr 1
    rw [coagOffspringRate_eq_of_nonneg (by norm_num) hA_nn (fun i ↦ (hp_pos i).le)]
    simp [M, Matrix.mul_diagonal, mul_assoc]
  have hext : ∀ i : Fin 2,
      ProbabilityTheory.multitypeExtinctionProb (coagOffspringPMF A p 2) i = 1 := by
    rw [hoff_eq]
    exact (multitypeExtinctionProb_poissonOffspringPMF_eq_one_iff hM_irr).mpr hperronM.le
  exact ⟨isSymm_swapMat, isIrreducible_swapMat, hp_pos, hp_sum, hnormM,
    by rw [hnormM]; norm_num, hperronM, hext⟩

end AsymmetricSpectralCounterexample

/-! ### 2. Boundary Monodisperse Initial Data Without Gelation -/

section BoundaryMonodisperseCounterexample

private lemma coagKernel_swapMat_mul_boundary_eq_zero (k l : Fin 2 → ℕ) :
    coagKernel swapMat k l * monodisperseInit ![(1 : ℝ), 0] k *
      monodisperseInit ![(1 : ℝ), 0] l = 0 := by
  set p : Fin 2 → ℝ := ![(1 : ℝ), 0]
  by_cases hk : k = Pi.single 0 1
  · by_cases hl : l = Pi.single 0 1
    · subst hk hl
      have hker : coagKernel swapMat (Pi.single 0 1) (Pi.single 0 1) = 0 := by
        rw [coagKernel_single_left, Fin.sum_univ_two]
        norm_num [swapMat]
      rw [hker, zero_mul, zero_mul]
    · have hwl : monodisperseInit p l = 0 := by
        rw [monodisperseInit_def, Fin.sum_univ_two]
        simp [p, hl]
      rw [hwl, mul_zero]
  · have hwk : monodisperseInit p k = 0 := by
      rw [monodisperseInit_def, Fin.sum_univ_two]
      simp [p, hk]
    rw [hwk, mul_zero, zero_mul]

private lemma loss_swapMat_boundary_eq_zero (n : Fin 2 → ℕ) :
    dotProduct (fun i ↦ (n i : ℝ))
      (swapMat *ᵥ totalMassVec (monodisperseInit ![(1 : ℝ), 0])) *
      monodisperseInit ![(1 : ℝ), 0] n = 0 := by
  set p : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hmass : totalMassVec (monodisperseInit p) = p :=
    funext (totalMassVec_monodisperseInit p)
  rw [hmass]
  by_cases hn : n = Pi.single 0 1
  · subst hn
    simp [p, swapMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hwn : monodisperseInit p n = 0 := by
      rw [monodisperseInit_def, Fin.sum_univ_two]
      simp [p, hn]
    rw [hwn, mul_zero]

private lemma l2OpNorm_swapMat_mul_diagonal_boundary :
    (open scoped Matrix.Norms.L2Operator in
      ‖swapMat * Matrix.diagonal ![(1 : ℝ), 0]‖) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  set B : Matrix (Fin 2) (Fin 2) ℝ := swapMat * Matrix.diagonal ![(1 : ℝ), 0]
  have hle : ‖B‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : (B *ᵥ w.ofLp) 0 = 0 := by
      simp [B, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 : (B *ᵥ w.ofLp) 1 = w.ofLp 0 := by
      simp [B, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, one_pow, one_mul]
    nlinarith [sq_nonneg (w.ofLp 1)]
  have hge : 1 ≤ ‖B‖ := by
    rw [Matrix.cstar_norm_def]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    have hv : ‖v‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [v]
    have hBv : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B v‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two]
      have h0 : (B *ᵥ v.ofLp) 0 = 0 := by
        simp [B, v, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (B *ᵥ v.ofLp) 1 = 1 := by
        simp [B, v, swapMat, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [h0, h1]
    have hbound := (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm v
    rwa [hBv, hv, mul_one] at hbound
  exact le_antisymm hle hge

/-- For the symmetric irreducible kernel $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$ and boundary monodisperse weight vector $p = (1, 0)$, the initial
distribution `monodisperseInit p` is nonnegative, has unit total cluster mass and finite nonempty
support concentrated on standard basis vectors, yet
`reducedSmoluchowskiSol A (monodisperseInit p)` remains identically equal to `monodisperseInit p`
for all $t \ge 0$, solves the full Smoluchowski equation globally with constant total mass vector
$p$, and admits no gelation time despite $\|A \mathrm{diag}(p)\|_2 = 1$. -/
theorem boundary_monodisperse_no_gelation_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let p : Fin 2 → ℝ := ![(1 : ℝ), 0]
    let w₀ : (Fin 2 → ℕ) → ℝ := monodisperseInit p
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 2, 0 ≤ A i j) ∧
      (∀ n : Fin 2 → ℕ, 0 ≤ w₀ n) ∧
      (∑' n : Fin 2 → ℕ, (clusterSize n : ℝ) * w₀ n = 1) ∧
      (Function.support w₀).Finite ∧ (Function.support w₀).Nonempty ∧
      (∀ n : Fin 2 → ℕ, w₀ n ≠ 0 → ∃ i : Fin 2, n = Pi.single i 1) ∧
      (∀ t : ℝ, 0 ≤ t → reducedSmoluchowskiSol A w₀ t = w₀) ∧
      IsGlobalSmoluchowskiSolution A w₀ (reducedSmoluchowskiSol A w₀) ∧
      (∀ t : ℝ, 0 ≤ t → totalMassVec (reducedSmoluchowskiSol A w₀ t) = p) ∧
      (∀ T : ℝ, ¬ IsGelationTime (reducedSmoluchowskiSol A w₀) T) ∧
      (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖) = 1 ∧
      ¬ IsGelationTime (reducedSmoluchowskiSol A w₀)
        ((open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖)⁻¹) := by
  intro A p w₀
  have hp_nn : ∀ i : Fin 2, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hker0 : ∀ k l : Fin 2 → ℕ, coagKernel A k l * w₀ k * w₀ l = 0 :=
    coagKernel_swapMat_mul_boundary_eq_zero
  have hsupp_basis : ∀ n : Fin 2 → ℕ, w₀ n ≠ 0 → ∃ i : Fin 2, n = Pi.single i 1 := by
    intro n hn
    by_contra hnot
    push Not at hnot
    exact hn (monodisperseInit_of_ne hnot)
  have hconst_red : IsGlobalReducedSmoluchowskiSolution A w₀ (fun _ ↦ w₀) := by
    rw [isGlobalReducedSmoluchowskiSolution_def]
    refine ⟨fun _ ↦ rfl, fun n t _ ↦ ?_⟩
    have hgain : (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w₀ k * w₀ (n - k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hker0 k (n - k)
    have hloss : dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * w₀ n = 0 :=
      loss_swapMat_boundary_eq_zero n
    rw [hgain, hloss, mul_zero, sub_self]
    exact (hasDerivAt_const t (w₀ n)).hasDerivWithinAt
  have hsol_eq : ∀ t : ℝ, 0 ≤ t → reducedSmoluchowskiSol A w₀ t = w₀ := fun t ht ↦
    funext fun n ↦ (eq_reducedSmoluchowskiSol hconst_red ht n).symm
  have hfull : IsGlobalSmoluchowskiSolution A w₀ (reducedSmoluchowskiSol A w₀) := by
    rw [isGlobalSmoluchowskiSolution_def]
    refine ⟨reducedSmoluchowskiSol_zero_time A w₀, fun n t ht ↦ ?_, fun n t ht ↦ ?_⟩
    · rw [hsol_eq t ht]
      simp_rw [hker0]
      exact summable_zero
    · rw [hsol_eq t ht]
      have hgain : (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w₀ k * w₀ (n - k)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hker0 k (n - k)
      have hloss : (∑' k : Fin 2 → ℕ, coagKernel A n k * w₀ n * w₀ k) = 0 := by
        simp_rw [hker0, tsum_zero]
      rw [hgain, hloss, mul_zero, sub_self]
      exact (hasDerivAt_const t (w₀ n)).hasDerivWithinAt.congr
        (fun s hs ↦ congr_fun (hsol_eq s hs) n) (congr_fun (hsol_eq t ht) n)
  have hmass_t : ∀ t : ℝ, 0 ≤ t → totalMassVec (reducedSmoluchowskiSol A w₀ t) = p := by
    intro t ht
    rw [hsol_eq t ht]
    exact funext (totalMassVec_monodisperseInit p)
  have hno_gel : ∀ T : ℝ, ¬ IsGelationTime (reducedSmoluchowskiSol A w₀) T := by
    intro T hgel
    rw [isGelationTime_def] at hgel
    obtain ⟨hT_pos, _, hdrop⟩ := hgel
    obtain ⟨i, hi⟩ := hdrop (T + 1) (lt_add_one T)
    have ht1 : 0 ≤ T + 1 := by linarith
    rw [hmass_t (T + 1) ht1, hmass_t 0 le_rfl] at hi
    exact lt_irrefl (p i) hi
  exact ⟨isSymm_swapMat, isIrreducible_swapMat, swapMat_nonneg,
    monodisperseInit_nonneg hp_nn,
    (tsum_clusterSize_mul_monodisperseInit p).trans hp_sum,
    finite_support_monodisperseInit p,
    nonempty_support_monodisperseInit (i := 0) (by norm_num [p]),
    hsupp_basis, hsol_eq, hfull, hmass_t, hno_gel,
    l2OpNorm_swapMat_mul_diagonal_boundary, hno_gel _⟩

end BoundaryMonodisperseCounterexample

/-! ### 3. Localization Rate Discrepancies, Missing Time Factor, and Boundary Singularity -/

section LocalizationCounterexamples

/-- For the all-ones symmetric irreducible matrix $A = \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1
\end{smallmatrix}\bigr)$, positive monodisperse weights $p = (1/3, 2/3)$, subcritical time
$t = 1/2 \in (0, T_c)$, and rational positive stochastic vector $\boldsymbol{\rho} = (1/2, 1/2)$,
the column-rate function `localizationRate A p (1/2) ρ` equals
$\frac{1}{2}\log(9/2) - \frac{1}{2}$, strictly exceeding the row-rate expression
$\sum_l (\rho_l \log(\rho_l / (t (A \mathrm{diag}(p) \boldsymbol{\rho})_l)) +
t (A \mathrm{diag}(p) \boldsymbol{\rho})_l) - 1 = \log 2 - \frac{1}{2}$. -/
theorem localizationRate_ne_rowFormula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
    let p : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let ρ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 2, 0 < A i j) ∧
      (∀ i : Fin 2, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) ∧
      ρ ∈ posProbSimplex 2 ∧ (∃ q : Fin 2 → ℚ, ∀ l : Fin 2, ρ l = (q l : ℝ)) ∧
      localizationRate A p (1 / 2) ρ = (1 / 2 : ℝ) * Real.log (9 / 2) - 1 / 2 ∧
      (∑ l : Fin 2,
        (ρ l * Real.log (ρ l / ((1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l)) +
          (1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l) - 1) = Real.log 2 - 1 / 2 ∧
      localizationRate A p (1 / 2) ρ ≠
        ∑ l : Fin 2,
          (ρ l * Real.log (ρ l / ((1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l)) +
            (1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l) - 1 := by
  intro A p ρ
  have hAs : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_pos : ∀ i j : Fin 2, 0 < A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hA_nn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ (hA_pos i j).le
  have hAi : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess hA_nn).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hA_pos i j⟩
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hB_irr : (A * Matrix.diagonal p).IsIrreducible :=
    Matrix.isIrreducible_mul_diagonal_of_pos hAi hp_pos
  have hu_pos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hBu : (A * Matrix.diagonal p) *ᵥ ![(1 : ℝ), 1] = (1 : ℝ) • ![(1 : ℝ), 1] := by
    ext i
    fin_cases i <;> norm_num [A, p, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hperron : Matrix.perronRoot (A * Matrix.diagonal p) = 1 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hB_irr zero_le_one hu_pos hBu
  have ht_mem : (1 / 2 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) := by
    rw [criticalGelationTime_def, hperron, inv_one]
    norm_num
  have hρ_mem : ρ ∈ posProbSimplex 2 := by
    rw [mem_posProbSimplex_iff]
    refine ⟨fun l ↦ by fin_cases l <;> norm_num [ρ], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [ρ]
  have hρ_rat : ∃ q : Fin 2 → ℚ, ∀ l : Fin 2, ρ l = (q l : ℝ) :=
    ⟨![(1 / 2 : ℚ), 1 / 2], fun l ↦ by fin_cases l <;> norm_num [ρ]⟩
  have hcol0 : ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0 = 1 / 3 := by
    simp [A, p, ρ, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hcol1 : ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 1 = 2 / 3 := by
    simp [A, p, ρ, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hloc : localizationRate A p (1 / 2) ρ = (1 / 2 : ℝ) * Real.log (9 / 2) - 1 / 2 := by
    rw [localizationRate_def, Fin.sum_univ_two, hcol0, hcol1]
    simp only [ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 2 : ℝ) / (1 / 2 * (1 / 3)) = 3 by norm_num,
      show (1 / 2 : ℝ) / (1 / 2 * (2 / 3)) = 3 / 2 by norm_num]
    have hlog_add : Real.log 3 + Real.log (3 / 2) = Real.log (9 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hrow0 : ((A * Matrix.diagonal p) *ᵥ ρ) 0 = 1 / 2 := by
    simp [A, p, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hrow1 : ((A * Matrix.diagonal p) *ᵥ ρ) 1 = 1 / 2 := by
    simp [A, p, ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hrow_val : (∑ l : Fin 2,
      (ρ l * Real.log (ρ l / ((1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l)) +
        (1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l) - 1) = Real.log 2 - 1 / 2 := by
    rw [Fin.sum_univ_two, hrow0, hrow1]
    simp only [ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 2 : ℝ) / (1 / 2 * (1 / 2)) = 2 by norm_num]
    ring
  have hne : localizationRate A p (1 / 2) ρ ≠
      ∑ l : Fin 2,
        (ρ l * Real.log (ρ l / ((1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l)) +
          (1 / 2) * ((A * Matrix.diagonal p) *ᵥ ρ) l) - 1 := by
    rw [hloc, hrow_val]
    have hlog4 : 2 * Real.log 2 = Real.log 4 := by
      have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
      norm_num at h
      linarith
    have hlt : Real.log 4 < Real.log (9 / 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  exact ⟨hAs, hAi, hA_pos, hp_pos, hp_sum, ht_mem, hρ_mem, hρ_rat, hloc, hrow_val, hne⟩

/-- In dimension $m = 1$ with $A = (1)$, $p = (1)$, $t = 1/2 \in (0, T_c)$, and
$\boldsymbol{\rho} = (1)$, the Legendre–Fenchel supremum $\sup_{x \in \mathbb{R}} (x \rho_0 -
\sigma_0 (e^x - 1))$ omitting the time factor $t$ equals $0$, which differs from
`localizationRate A p (1/2) ρ = log 2 - 1/2`, whereas including the factor $t = 1/2$ recovers
`localizationRate A p (1/2) ρ` exactly. -/
theorem localizationRate_sup_without_time_ne_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let p : Fin 1 → ℝ := ![(1 : ℝ)]
    let ρ : Fin 1 → ℝ := ![(1 : ℝ)]
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 1, 0 < A i j) ∧
      (∀ i : Fin 1, 0 < p i) ∧ ∑ i : Fin 1, p i = 1 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) ∧
      ρ ∈ posProbSimplex 1 ∧
      (⨆ x : ℝ, (x * ρ 0 - (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1))) = 0 ∧
      localizationRate A p (1 / 2) ρ = Real.log 2 - 1 / 2 ∧
      (⨆ x : ℝ, (x * ρ 0 - (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1))) ≠
        localizationRate A p (1 / 2) ρ ∧
      (⨆ x : ℝ,
        (x * ρ 0 - (1 / 2) * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1))) =
        localizationRate A p (1 / 2) ρ := by
  intro A p ρ
  have hAs : A.IsSymm := by ext i j; fin_cases i; fin_cases j; norm_num [A]
  have hA_pos : ∀ i j : Fin 1, 0 < A i j := fun i j ↦ by
    fin_cases i; fin_cases j; norm_num [A]
  have hAi : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hA_pos i j).le).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hA_pos i j⟩
  have hp_pos : ∀ i : Fin 1, 0 < p i := fun i ↦ by fin_cases i; norm_num [p]
  have hp_sum : ∑ i : Fin 1, p i = 1 := by simp [p]
  have hB_irr : (A * Matrix.diagonal p).IsIrreducible :=
    Matrix.isIrreducible_mul_diagonal_of_pos hAi hp_pos
  have hBu : (A * Matrix.diagonal p) *ᵥ ![(1 : ℝ)] = (1 : ℝ) • ![(1 : ℝ)] := by
    ext i
    fin_cases i
    simp [A, p, Matrix.mulVec, dotProduct]
  have hperron : Matrix.perronRoot (A * Matrix.diagonal p) = 1 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hB_irr zero_le_one
      (fun i ↦ by fin_cases i; norm_num) hBu
  have ht_mem : (1 / 2 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) := by
    rw [criticalGelationTime_def, hperron, inv_one]
    norm_num
  have hρ_mem : ρ ∈ posProbSimplex 1 := by
    rw [mem_posProbSimplex_iff]
    exact ⟨fun l ↦ by fin_cases l; norm_num [ρ], by simp [ρ]⟩
  have hσ : ((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0 = 1 := by
    simp [A, p, ρ, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct]
  have hloc : localizationRate A p (1 / 2) ρ = Real.log 2 - 1 / 2 := by
    rw [localizationRate_def, Fin.sum_univ_one, hσ]
    simp only [ρ, Matrix.cons_val_zero]
    rw [show (1 : ℝ) / (1 / 2 * 1) = 2 by norm_num]
    ring
  have hsup_no_t :
      (⨆ x : ℝ, (x * ρ 0 - (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1))) = 0 := by
    have hle : ∀ x : ℝ, x * ρ 0 - (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1) ≤ 0 := by
      intro x
      rw [hσ]
      simp only [ρ, Matrix.cons_val_zero]
      linarith [Real.add_one_le_exp x]
    refine le_antisymm (ciSup_le hle) ?_
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        x * ρ 0 - (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1)) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact hle x⟩
    have h0 := le_ciSup (f := fun x : ℝ ↦
      x * ρ 0 - (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1)) hbdd 0
    have hlhs : (0 : ℝ) * ρ 0 - (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp 0 - 1) = 0 := by
      simp
    rwa [hlhs] at h0
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hne : -Real.log 2 ≠ 0 := neg_ne_zero.mpr (Real.log_pos one_lt_two).ne'
    have hexp := Real.add_one_lt_exp hne
    rw [Real.exp_neg, Real.exp_log two_pos] at hexp
    linarith
  have hsup_with_t :
      (⨆ x : ℝ,
        (x * ρ 0 - (1 / 2) * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1))) =
        localizationRate A p (1 / 2) ρ := by
    rw [hloc]
    have hle : ∀ x : ℝ,
        x * ρ 0 - (1 / 2) * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1) ≤
          Real.log 2 - 1 / 2 := by
      intro x
      rw [hσ]
      simp only [ρ, Matrix.cons_val_zero]
      have hexp := Real.add_one_le_exp (x - Real.log 2)
      rw [Real.exp_sub, Real.exp_log two_pos] at hexp
      linarith
    refine le_antisymm (ciSup_le hle) ?_
    have hbdd : BddAbove (Set.range fun x : ℝ ↦
        x * ρ 0 - (1 / 2) * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1)) :=
      ⟨Real.log 2 - 1 / 2, by rintro _ ⟨x, rfl⟩; exact hle x⟩
    have hval := le_ciSup (f := fun x : ℝ ↦
      x * ρ 0 - (1 / 2) * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) * (Real.exp x - 1))
      hbdd (Real.log 2)
    have hlhs : Real.log 2 * ρ 0 - (1 / 2) * (((A * Matrix.diagonal p)ᵀ *ᵥ ρ) 0) *
        (Real.exp (Real.log 2) - 1) = Real.log 2 - 1 / 2 := by
      rw [hσ, Real.exp_log two_pos]
      simp only [ρ, Matrix.cons_val_zero]
      ring
    rwa [hlhs] at hval
  exact ⟨hAs, hAi, hA_pos, hp_pos, hp_sum, ht_mem, hρ_mem, hsup_no_t, hloc,
    by rw [hsup_no_t, hloc]; linarith, hsup_with_t⟩

/-- For the symmetric irreducible kernel $A = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$, uniform positive weights $p = (1/2, 1/2)$, and subcritical time
$t = 1/4 \in (0, T_c)$, the boundary vertex $\boldsymbol{\rho}_0 = (1, 0) \in \Delta_2 \setminus
\Delta_2^\circ$ satisfies $\rho_{0,0} > 0$ and $((A \mathrm{diag}(p))^T \boldsymbol{\rho}_0)_0 = 0$.
Consequently `localizationExtRate A p (1/4) ρ₀ = ⊤`, the interior rate diverges to $+\infty$ along
$(1 - \varepsilon, \varepsilon)$ as $\varepsilon \to 0^+$, and no real-valued convex function on
$\Delta_2$ agrees with `localizationRate A p (1/4)` on the open simplex $\Delta_2^\circ$. -/
theorem localizationRate_boundary_singularity_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let p : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let ρ₀ : Fin 2 → ℝ := ![(1 : ℝ), 0]
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 2, 0 ≤ A i j) ∧
      (∀ i : Fin 2, 0 < p i) ∧ ∑ i : Fin 2, p i = 1 ∧
      (1 / 4 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) ∧
      ρ₀ ∈ probSimplex 2 ∧ ρ₀ ∉ posProbSimplex 2 ∧ 0 < ρ₀ 0 ∧
      ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₀) 0 = 0 ∧
      localizationExtRate A p (1 / 4) ρ₀ = ⊤ ∧
      Tendsto (fun ε : ℝ ↦ localizationRate A p (1 / 4) ![1 - ε, ε]) (𝓝[>] 0) atTop ∧
      ¬ ∃ f : (Fin 2 → ℝ) → ℝ,
        ConvexOn ℝ (probSimplex 2) f ∧
        Set.EqOn f (localizationRate A p (1 / 4)) (posProbSimplex 2) := by
  intro A p ρ₀
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by rw [Fin.sum_univ_two]; norm_num [p]
  have hB_irr : (A * Matrix.diagonal p).IsIrreducible :=
    Matrix.isIrreducible_mul_diagonal_of_pos isIrreducible_swapMat hp_pos
  have hu_pos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hBu : (A * Matrix.diagonal p) *ᵥ ![(1 : ℝ), 1] = (1 / 2 : ℝ) • ![(1 : ℝ), 1] := by
    ext i
    fin_cases i <;> norm_num [A, p, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hperron : Matrix.perronRoot (A * Matrix.diagonal p) = 1 / 2 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hB_irr (by positivity) hu_pos hBu
  have ht_mem : (1 / 4 : ℝ) ∈ Set.Ioo 0 (criticalGelationTime A p) := by
    rw [criticalGelationTime_def, hperron]
    norm_num
  have hρ₀_mem : ρ₀ ∈ probSimplex 2 := by
    rw [mem_probSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun l ↦ by fin_cases l <;> norm_num [ρ₀], by norm_num [ρ₀]⟩
  have hρ₀_not_pos : ρ₀ ∉ posProbSimplex 2 := by
    rw [mem_posProbSimplex_iff]
    intro h
    have h1 := h.1 1
    norm_num [ρ₀] at h1
  have hρ₀0 : 0 < ρ₀ 0 := by norm_num [ρ₀]
  have hσ₀ : ((A * Matrix.diagonal p)ᵀ *ᵥ ρ₀) 0 = 0 := by
    simp [A, p, ρ₀, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hext_top : localizationExtRate A p (1 / 4) ρ₀ = ⊤ := by
    rw [localizationExtRate_def, Fin.sum_univ_two,
      iSup_ofReal_component_eq_top A p hρ₀0 hσ₀, top_add]
  have htend :
      Tendsto (fun ε : ℝ ↦ localizationRate A p (1 / 4) ![1 - ε, ε]) (𝓝[>] 0) atTop := by
    have hlb : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (1 / 2 : ℝ) * Real.log (4 / ε) - 15 / 8 ≤
          localizationRate A p (1 / 4) ![1 - ε, ε] := by
      intro ε hε
      have hε0 : 0 < ε := hε.1
      have h1ε_ge : (1 / 2 : ℝ) ≤ 1 - ε := by linarith [hε.2]
      have h1ε_pos : 0 < 1 - ε := by linarith
      have h1ε_le : 1 - ε ≤ 1 := by linarith
      have hσ0 : ((A * Matrix.diagonal p)ᵀ *ᵥ ![1 - ε, ε]) 0 = ε / 2 := by
        simp [A, p, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hσ1 : ((A * Matrix.diagonal p)ᵀ *ᵥ ![1 - ε, ε]) 1 = (1 - ε) / 2 := by
        simp [A, p, Matrix.vecMul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      have hrate_eq : localizationRate A p (1 / 4) ![1 - ε, ε] =
          (1 - ε) * Real.log (8 * (1 - ε) / ε) + ε * Real.log (8 * ε / (1 - ε)) - 7 / 8 := by
        rw [localizationRate_def, Fin.sum_univ_two, hσ0, hσ1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hq0 : (1 - ε) / ((1 / 4 : ℝ) * (ε / 2)) = 8 * (1 - ε) / ε := by
          field_simp [hε0.ne']
          ring
        have hq1 : ε / ((1 / 4 : ℝ) * ((1 - ε) / 2)) = 8 * ε / (1 - ε) := by
          field_simp [h1ε_pos.ne']
          ring
        rw [hq0, hq1]
        ring
      have hterm1 : (1 / 2 : ℝ) * Real.log (4 / ε) ≤ (1 - ε) * Real.log (8 * (1 - ε) / ε) := by
        have hdiv : 4 / ε ≤ 8 * (1 - ε) / ε :=
          div_le_div_of_nonneg_right (by linarith) hε0.le
        have h4ε_ge1 : (1 : ℝ) ≤ 4 / ε := by
          rw [one_le_div hε0]
          linarith [hε.2]
        have hlog_ge : Real.log (4 / ε) ≤ Real.log (8 * (1 - ε) / ε) :=
          Real.log_le_log (div_pos (by norm_num) hε0) hdiv
        have hlog_nn : 0 ≤ Real.log (4 / ε) := Real.log_nonneg h4ε_ge1
        calc
          (1 / 2 : ℝ) * Real.log (4 / ε) ≤ (1 - ε) * Real.log (4 / ε) :=
            mul_le_mul_of_nonneg_right h1ε_ge hlog_nn
          _ ≤ (1 - ε) * Real.log (8 * (1 - ε) / ε) :=
            mul_le_mul_of_nonneg_left hlog_ge h1ε_pos.le
      have hterm2 : (-1 : ℝ) ≤ ε * Real.log (8 * ε / (1 - ε)) := by
        have h8_ge : 8 * ε ≤ 8 * ε / (1 - ε) :=
          (le_div_iff₀ h1ε_pos).mpr (mul_le_of_le_one_right (by positivity) h1ε_le)
        have hlog_le1 : Real.log (1 / ε) ≤ 1 / ε - 1 :=
          Real.log_le_sub_one_of_pos (div_pos one_pos hε0)
        have hneg_log : -Real.log ε ≤ 1 / ε - 1 := by
          rw [← Real.log_inv, ← one_div]
          exact hlog_le1
        have hmul_log : -(1 : ℝ) ≤ ε * Real.log ε := by
          have hm := mul_le_mul_of_nonneg_left hneg_log hε0.le
          have hrhs : ε * (1 / ε - 1) = 1 - ε := by
            field_simp [hε0.ne']
          rw [hrhs] at hm
          linarith
        have hlog8 : Real.log ε ≤ Real.log (8 * ε / (1 - ε)) := by
          refine Real.log_le_log hε0 ?_
          calc
            ε ≤ 8 * ε := by linarith
            _ ≤ 8 * ε / (1 - ε) := h8_ge
        calc
          (-1 : ℝ) ≤ ε * Real.log ε := hmul_log
          _ ≤ ε * Real.log (8 * ε / (1 - ε)) := mul_le_mul_of_nonneg_left hlog8 hε0.le
      rw [hrate_eq]
      linarith
    have hlog_lim : Tendsto (fun ε : ℝ ↦ Real.log (4 * ε⁻¹)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num))
    have hlow_lim : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * Real.log (4 / ε) - 15 / 8)
        (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * Real.log (4 * ε⁻¹) + (-15 / 8))
          (𝓝[>] 0) atTop :=
        (hlog_lim.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds
      refine hmul.congr fun ε ↦ ?_
      rw [div_eq_mul_inv (4 : ℝ) ε]
      ring
    refine tendsto_atTop_mono' _ ?_ hlow_lim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact hlb ε hε
  have hno_ext : ¬ ∃ f : (Fin 2 → ℝ) → ℝ,
      ConvexOn ℝ (probSimplex 2) f ∧
      Set.EqOn f (localizationRate A p (1 / 4)) (posProbSimplex 2) := by
    rintro ⟨f, hconv, heq⟩
    let ρm : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    have hρm_pos : ρm ∈ posProbSimplex 2 := by
      rw [mem_posProbSimplex_iff, Fin.sum_univ_two]
      exact ⟨fun l ↦ by fin_cases l <;> norm_num [ρm], by norm_num [ρm]⟩
    have hρm_mem : ρm ∈ probSimplex 2 := posProbSimplex_subset_probSimplex 2 hρm_pos
    let M : ℝ := max (f ρ₀) (f ρm)
    obtain ⟨ε, hgt, hε_ioo⟩ :=
      ((htend.eventually_gt_atTop M).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hε_pos : ![1 - ε, ε] ∈ posProbSimplex 2 := by
      rw [mem_posProbSimplex_iff, Fin.sum_univ_two]
      exact ⟨fun l ↦ by fin_cases l <;> simp <;> linarith [hε_ioo.1, hε_ioo.2], by simp⟩
    have hcomb : (1 - 2 * ε) • ρ₀ + (2 * ε) • ρm = ![1 - ε, ε] := by
      ext l
      fin_cases l <;> simp [ρ₀, ρm] <;> ring
    have hjensen := hconv.2 hρ₀_mem hρm_mem (by linarith [hε_ioo.2] : 0 ≤ 1 - 2 * ε)
      (by linarith [hε_ioo.1] : 0 ≤ 2 * ε) (by ring)
    rw [hcomb, heq hε_pos] at hjensen
    simp only [smul_eq_mul] at hjensen
    have hleM : (1 - 2 * ε) * f ρ₀ + (2 * ε) * f ρm ≤ M := by
      calc
        (1 - 2 * ε) * f ρ₀ + (2 * ε) * f ρm
          ≤ (1 - 2 * ε) * M + (2 * ε) * M :=
            add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [hε_ioo.2]))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [hε_ioo.1]))
        _ = M := by ring
    exact hgt.not_ge (hjensen.trans hleM)
  exact ⟨isSymm_swapMat, isIrreducible_swapMat, swapMat_nonneg, hp_pos, hp_sum,
    ht_mem, hρ₀_mem, hρ₀_not_pos, hρ₀0, hσ₀, hext_top, htend, hno_ext⟩

end LocalizationCounterexamples

/-! ### 4. Zero-Mode Counterexample for the Converse PDE Transform -/

section ZeroModeCounterexample

/-- In dimension $m = 1$ with symmetric positive irreducible kernel $A = (1)$, initial data
$w_0 \equiv 0$, and $w_{\mathbf{n}}(t) = t \mathbf{1}_{\{\mathbf{n} = \mathbf{0}\}}$, the vector
generating function $\mathbf{u} = \mathrm{coagGFVec}\, w$ vanishes identically and satisfies the
inviscid Burgers PDE and all local/boundary Weierstrass M-test majorant hypotheses of
`isReducedSmoluchowskiSolution_of_coagGFVec_solvesCoagulationPDE` on $(0, 1) \times (0, \infty)$,
yet $w(1/2, \mathbf{0}) = 1/2 \neq w_0(\mathbf{0})$ and $w$ fails `IsReducedSmoluchowskiSolution`
when the $\mathbf{n} = \mathbf{0}$ boundary hypothesis `hw_zero` is omitted. -/
theorem coagGFVec_pde_converse_zero_mode_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let w₀ : (Fin 1 → ℕ) → ℝ := fun _ ↦ 0
    let w : ℝ → (Fin 1 → ℕ) → ℝ := fun t n ↦ if n = 0 then t else 0
    let w' : ℝ → (Fin 1 → ℕ) → ℝ := fun _ n ↦ if n = 0 then 1 else 0
    A.IsSymm ∧ A.IsIrreducible ∧ (∀ i j : Fin 1, 0 < A i j) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ n : Fin 1 → ℕ, 0 ≤ w t n) ∧
      (∀ n : Fin 1 → ℕ, w 0 n = w₀ n) ∧
      (∀ n : Fin 1 → ℕ, ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ w s n) (w' t n) (Set.Ico 0 1) t) ∧
      coagGFVec w = 0 ∧
      SolvesCoagulationPDE A (fun _ ↦ totalMassVec w₀) (coagGFVec w)
        {p : ℝ × (Fin 1 → ℝ) | p.1 ∈ Set.Ioo 0 1 ∧ ∀ j : Fin 1, 0 < p.2 j} ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Fin 1 → ℝ, (∀ j : Fin 1, 0 < x j) →
        ∃ (I : Set ℝ) (U : Set (Fin 1 → ℝ)) (M : (Fin 1 → ℕ) → ℝ),
          IsOpen I ∧ IsOpen U ∧ t ∈ I ∧ x ∈ U ∧ I ⊆ Set.Ioo 0 1 ∧ Summable M ∧
          (∀ n, ∀ s ∈ I, ∀ y ∈ U,
            (clusterSize n : ℝ) * |w' s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n) ∧
          (∀ n, ∀ s ∈ I, ∀ y ∈ U,
            (clusterSize n : ℝ) ^ 2 * |w s n| *
              Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Summable (fun n : Fin 1 → ℕ ↦
          (clusterSize n : ℝ) *
            (|w' t n| +
              |(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w t k * w t (n - k)) -
                dotProduct (fun r ↦ (n r : ℝ)) (A *ᵥ totalMassVec w₀) * w t n|) *
            Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n j : ℝ)))) ∧
      w (1 / 2) 0 ≠ w₀ 0 ∧
      ¬ IsReducedSmoluchowskiSolution A w₀ w 1 := by
  intro A w₀ w w'
  have hAs : A.IsSymm := by ext i j; fin_cases i; fin_cases j; norm_num [A]
  have hA_pos : ∀ i j : Fin 1, 0 < A i j := fun i j ↦ by
    fin_cases i; fin_cases j; norm_num [A]
  have hAi : A.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hA_pos i j).le).mpr fun i j ↦
      ⟨1, le_rfl, by simpa using hA_pos i j⟩
  have hw_nn : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ n : Fin 1 → ℕ, 0 ≤ w t n := by
    intro t ht n
    dsimp only [w]
    split_ifs
    · exact ht.1
    · exact le_rfl
  have hw0 : ∀ n : Fin 1 → ℕ, w 0 n = w₀ n := fun n ↦ by
    dsimp only [w, w₀]
    split_ifs <;> rfl
  have hw_deriv : ∀ n : Fin 1 → ℕ, ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ w s n) (w' t n) (Set.Ico 0 1) t := by
    intro n t _
    dsimp only [w, w']
    split_ifs
    · exact (hasDerivAt_id t).hasDerivWithinAt
    · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  have hcoagGFVec0 : coagGFVec w = 0 := by
    ext t x i
    rw [coagGFVec_apply]
    have hterm0 : ∀ n : Fin 1 → ℕ,
        (n i : ℝ) * w t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) = 0 := by
      intro n
      dsimp only [w]
      split_ifs with hn0
      · subst hn0; simp
      · simp
    simp_rw [hterm0, tsum_zero]
    rfl
  have hmass0 : totalMassVec w₀ = 0 := by
    ext i
    simp [totalMassVec_apply, w₀]
  have hpde : SolvesCoagulationPDE A (fun _ ↦ totalMassVec w₀) (coagGFVec w)
      {p : ℝ × (Fin 1 → ℝ) | p.1 ∈ Set.Ioo 0 1 ∧ ∀ j : Fin 1, 0 < p.2 j} := by
    rw [solvesCoagulationPDE_iff]
    intro p _
    refine ⟨0, fun _ ↦ 0, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hcoagGFVec0]
      exact hasDerivAt_const p.1 (0 : ℝ)
    · rw [hcoagGFVec0]
      exact hasFDerivAt_const (0 : ℝ) p.2
    · rw [hcoagGFVec0, hmass0]
      simp
  have hmaj : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Fin 1 → ℝ, (∀ j : Fin 1, 0 < x j) →
      ∃ (I : Set ℝ) (U : Set (Fin 1 → ℝ)) (M : (Fin 1 → ℕ) → ℝ),
        IsOpen I ∧ IsOpen U ∧ t ∈ I ∧ x ∈ U ∧ I ⊆ Set.Ioo 0 1 ∧ Summable M ∧
        (∀ n, ∀ s ∈ I, ∀ y ∈ U,
          (clusterSize n : ℝ) * |w' s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n) ∧
        (∀ n, ∀ s ∈ I, ∀ y ∈ U,
          (clusterSize n : ℝ) ^ 2 * |w s n| *
            Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n) := by
    intro t ht x _
    refine ⟨Set.Ioo 0 1, Set.univ, fun _ ↦ 0, isOpen_Ioo, isOpen_univ, ht,
      Set.mem_univ x, Set.Subset.rfl, summable_zero, fun n s _ y _ ↦ ?_, fun n s _ y _ ↦ ?_⟩
    · by_cases hn0 : n = 0
      · subst hn0; simp [clusterSize_zero]
      · simp [w', hn0]
    · by_cases hn0 : n = 0
      · subst hn0; simp [clusterSize_zero]
      · simp [w, hn0]
  have hmaj_one : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Summable (fun n : Fin 1 → ℕ ↦
        (clusterSize n : ℝ) *
          (|w' t n| +
            |(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w t k * w t (n - k)) -
              dotProduct (fun r ↦ (n r : ℝ)) (A *ᵥ totalMassVec w₀) * w t n|) *
          Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n j : ℝ))) := by
    intro t _
    have hzero : ∀ n : Fin 1 → ℕ,
        (clusterSize n : ℝ) *
          (|w' t n| +
            |(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w t k * w t (n - k)) -
              dotProduct (fun r ↦ (n r : ℝ)) (A *ᵥ totalMassVec w₀) * w t n|) *
          Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n j : ℝ)) = 0 := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [clusterSize_zero]
      · have hgain0 : (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w t k * w t (n - k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hk0 : k = 0
          · subst hk0; simp
          · simp [w, hk0]
        rw [hgain0]
        simp [w, w', hn0]
    simp_rw [hzero]
    exact summable_zero
  have hne : w (1 / 2) 0 ≠ w₀ 0 := by norm_num [w, w₀]
  have hnot_red : ¬ IsReducedSmoluchowskiSolution A w₀ w 1 := by
    intro hred
    have hd_sol := (((isReducedSmoluchowskiSolution_iff A w₀ w 1).mp hred).2 0 (1 / 2)
      (by constructor <;> norm_num)).hasDerivAt (Ico_mem_nhds (by norm_num) (by norm_num))
    have hsum0 : (∑ k ∈ clusterBox (0 : Fin 1 → ℕ),
        coagKernel A k (0 - k) * w (1 / 2) k * w (1 / 2) (0 - k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (mem_clusterBox_iff.mp hk j)
      simp [hk0]
    simp only [w, ↓reduceIte, hsum0, mul_zero, hmass0, Matrix.mulVec_zero,
      dotProduct_zero, zero_mul, sub_self] at hd_sol
    exact one_ne_zero ((hasDerivAt_id (1 / 2 : ℝ)).unique hd_sol)
  exact ⟨hAs, hAi, hA_pos, hw_nn, hw0, hw_deriv, hcoagGFVec0, hpde, hmaj, hmaj_one,
    hne, hnot_red⟩

end ZeroModeCounterexample

/-! ### 5. Symmetric Special Cases -/

section SymmetricSpecialCases

/-- Whenever $A \mathrm{diag}(p)$ is symmetric, the critical gelation time
`criticalGelationTime A p` coincides with the reciprocal $\ell^2$ operator norm
$\|A \mathrm{diag}(p)\|_2^{-1}$. -/
theorem criticalGelationTime_eq_inv_l2OpNorm_of_isSymm {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hSymm : (A * Matrix.diagonal p).IsSymm) :
    criticalGelationTime A p =
      (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖)⁻¹ := by
  rw [criticalGelationTime_def, hSymm.perronRoot_eq_l2OpNorm]

/-- Whenever $A \mathrm{diag}(p)$ is symmetric, the localization rate `localizationRate A p t ρ`
coincides with the row-rate expression $\sum_{l=1}^m (\rho_l \log(\rho_l /
(t (A \mathrm{diag}(p) \boldsymbol{\rho})_l)) + t (A \mathrm{diag}(p) \boldsymbol{\rho})_l) - 1$.
-/
theorem localizationRate_eq_rowFormula_of_isSymm {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hSymm : (A * Matrix.diagonal p).IsSymm) (t : ℝ) (ρ : Fin m → ℝ) :
    localizationRate A p t ρ =
      ∑ l : Fin m,
        (ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p) *ᵥ ρ) l)) +
          t * ((A * Matrix.diagonal p) *ᵥ ρ) l) - 1 := by
  rw [localizationRate_def, hSymm.eq]

/-- Right multiplication of a symmetric matrix $A$ by a constant diagonal matrix
$\mathrm{diag}(c, \ldots, c)$ preserves symmetry. -/
theorem isSymm_mul_diagonal_const {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (c : ℝ) :
    (A * Matrix.diagonal (fun _ : Fin m ↦ c)).IsSymm := by
  ext i j
  simp [Matrix.mul_diagonal, hA.apply j i]

/-- When $A$ is symmetric and the monodisperse weight vector is constant ($p_i = c$ for all $i$),
`criticalGelationTime A p` equals $\|A \mathrm{diag}(p)\|_2^{-1}$ and `localizationRate A p t ρ`
equals $\sum_{l=1}^m (\rho_l \log(\rho_l / (t (A \mathrm{diag}(p) \boldsymbol{\rho})_l)) +
t (A \mathrm{diag}(p) \boldsymbol{\rho})_l) - 1$. -/
theorem criticalGelationTime_and_localizationRate_of_const_weights {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) (c t : ℝ) (ρ : Fin m → ℝ) :
    let p : Fin m → ℝ := fun _ ↦ c
    criticalGelationTime A p =
      (open scoped Matrix.Norms.L2Operator in ‖A * Matrix.diagonal p‖)⁻¹ ∧
    localizationRate A p t ρ =
      ∑ l : Fin m,
        (ρ l * Real.log (ρ l / (t * ((A * Matrix.diagonal p) *ᵥ ρ) l)) +
          t * ((A * Matrix.diagonal p) *ᵥ ρ) l) - 1 := by
  have hSymm := isSymm_mul_diagonal_const hA c
  exact ⟨criticalGelationTime_eq_inv_l2OpNorm_of_isSymm hSymm,
    localizationRate_eq_rowFormula_of_isSymm hSymm t ρ⟩

/-- For any symmetric irreducible matrix $A$, the scaled matrix $A \mathrm{diag}(p)$ is symmetric
if and only if all entries of $p$ are equal. -/
theorem isSymm_mul_diagonal_iff_const_of_isIrreducible {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hAs : A.IsSymm) (hAi : A.IsIrreducible)
    (p : Fin m → ℝ) :
    (A * Matrix.diagonal p).IsSymm ↔ ∀ i j : Fin m, p i = p j := by
  constructor
  · intro hSymm i j
    have hedge : ∀ a b : Fin m, 0 < A a b → p a = p b := by
      intro a b hab
      have heq := hSymm.apply b a
      simp only [Matrix.mul_diagonal] at heq
      rw [hAs.apply a b] at heq
      exact mul_left_cancel₀ (hAs.apply b a ▸ hab.ne') heq.symm
    have hpath := (Matrix.isIrreducible_iff_forall_transGen hAi.nonneg).mp hAi i j
    induction hpath with
    | single hab => exact hedge _ _ hab
    | tail _ hbc ih => exact ih.trans (hedge _ _ hbc)
  · intro hconst
    ext i j
    simp [Matrix.mul_diagonal, hAs.apply j i, hconst i j]

end SymmetricSpecialCases

end Papers.arxiv_2401_12844
