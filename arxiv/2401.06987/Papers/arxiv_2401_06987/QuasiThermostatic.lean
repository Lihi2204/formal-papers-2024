module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Yuki Sughiyama, Tetsuya
   J. Kobayashi, "Cramer-Rao bound and absolute sensitivity in chemical reaction networks",
   arXiv:2401.06987 (v2), https://arxiv.org/abs/2401.06987v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06987.AbsoluteSensitivity
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Quasi-Thermostatic CRNs, Birch's Theorem, and Differential Geometry of Sensitivity

This module formalizes Sections 4.1 and 4.2 (together with Figure 3) of Loutchko, Sughiyama, and
Kobayashi, *Cramer-Rao bound and absolute sensitivity in chemical reaction networks*
(`arXiv:2401.06987v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_06987.xss_mem_quasiThermostaticManifold`,
  `Papers.arxiv_2401_06987.quasiThermostaticManifold_eq_of_mem`: base-point membership and
  base-point independence of the quasi-thermostatic steady state manifold
  $\mathcal{V}^{ss} = \{x \in X \mid \log x - \log x^{ss} \in \mathrm{Ker}[S^T]\}$.
* `Papers.arxiv_2401_06987.range_expParam_eq_quasiThermostaticManifold`,
  `Papers.arxiv_2401_06987.expParam_injective`: surjectivity onto $\mathcal{V}^{ss}$ and
  injectivity of the exponential-family parametrization
  $\gamma(\lambda) = x^{ss} \circ \exp(U \lambda)$.
* `Papers.arxiv_2401_06987.eq_of_mem_quasiThermostaticManifold_of_conservedQuantities_eq`,
  `Papers.arxiv_2401_06987.existsUnique_expParam_conservedQuantities_eq`,
  `Papers.arxiv_2401_06987.birchSection`: Birch's theorem (existence and uniqueness of the
  intersection $\mathcal{V}^{ss} \cap P(\eta)$ for every $\eta \in H = U^T X$) and the canonical
  steady-state parametrization $\beta : H \to X$ with full diagram commutativity.
* `Papers.arxiv_2401_06987.jacobianMatrix_expParam`,
  `Papers.arxiv_2401_06987.fisherInverseMatrix_posDef`,
  `Papers.arxiv_2401_06987.gEta_posDef`,
  `Papers.arxiv_2401_06987.jacobianMatrix_coordChange_eq_gEta`,
  `Papers.arxiv_2401_06987.quasiThermostaticSensitivityMatrix`,
  `Papers.arxiv_2401_06987.quasiThermostaticAbsSensitivityMatrix`:
  differential geometry of quasi-thermostatic CRNs, positive definiteness of
  $U^T \mathrm{diag}(x) U$ and $g_\eta = [U^T \mathrm{diag}(x) U]^{-1}$, and explicit chain-rule
  evaluation of $\chi(x)$ and $A(x)$.

## Source correspondence

* Section 4.1, Quasi-thermostatic steady states (`\label{eq:quasiTS_Vss}`, Figure 3
  `\label{fig:parametrizations}`, lines 477–507):
  `xss_mem_quasiThermostaticManifold`, `quasiThermostaticManifold_eq_of_mem`,
  `expParam_zero`, `expParam_mem_concentrationSpace`, `vecLog_expParam_sub_vecLog`,
  `expParam_mem_quasiThermostaticManifold`, `range_expParam_eq_quasiThermostaticManifold`,
  `expParam_injective`, `eq_of_mem_quasiThermostaticManifold_of_conservedQuantities_eq`,
  `existsUnique_expParam_conservedQuantities_eq`,
  `existsUnique_mem_quasiThermostaticManifold_inter_posStoichiometricPolytope`, `birchSection`,
  `birchSection_mem_quasiThermostaticManifold`, `conservedQuantities_birchSection`,
  `birchSection_conservedQuantities`, `birchSection_conservedQuantities_expParam`.
* Section 4.2, Differential geometry of quasi-thermostatic CRN and sensitivity
  (`\label{sec:diff_geom}`, lines 508–539):
  `hasFDerivAt_expParam`, `differentiableAt_expParam`, `jacobianMatrix_expParam`,
  `jacobianMatrix_conservedQuantities_comp_expParam`, `fisherInverseMatrix_posSemidef`,
  `fisherInverseMatrix_posDef`, `isUnit_det_fisherInverseMatrix`, `fisherInverseMatrix_mul_gEta`,
  `gEta_mul_fisherInverseMatrix`, `gEta_transpose`, `gEta_posDef`, `gEta_posSemidef`,
  `jacobianMatrix_coordChange_eq_gEta`,
  `sensitivityMatrix_comp_expParam_eq_quasiThermostaticSensitivityMatrix`,
  `absSensitivityMatrixAt_comp_expParam_eq_quasiThermostaticAbsSensitivityMatrix`,
  `transpose_mul_quasiThermostaticSensitivityMatrix`,
  `quasiThermostaticAbsSensitivityMatrix_mul_self`,
  `trace_quasiThermostaticAbsSensitivityMatrix`, `sum_quasiThermostaticAbsSensitivity`,
  `quasiThermostaticAbsSensitivityMatrix_basis_independent`.
-/

@[expose] public section

namespace Papers.arxiv_2401_06987

open Matrix BigOperators

/-! ### Section 4.1: Quasi-Thermostatic Steady States and Birch's Theorem -/

/-- The reference steady state $x^{ss} \in X$ lies in the quasi-thermostatic steady state manifold
$\mathcal{V}^{ss}(x^{ss})$. -/
theorem xss_mem_quasiThermostaticManifold {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    {xss : Fin n → ℝ} (hxss : xss ∈ concentrationSpace n) :
    xss ∈ quasiThermostaticManifold S xss :=
  ⟨hxss, by rw [sub_self]; exact Submodule.zero_mem (kerST S)⟩

/-- The quasi-thermostatic steady state manifold $\mathcal{V}^{ss}$ is independent of the choice of
the base point $y^{ss} \in \mathcal{V}^{ss}(x^{ss})$. -/
theorem quasiThermostaticManifold_eq_of_mem {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    {xss yss : Fin n → ℝ} (_hxss : xss ∈ concentrationSpace n)
    (hyss : yss ∈ quasiThermostaticManifold S xss) :
    quasiThermostaticManifold S yss = quasiThermostaticManifold S xss := by
  ext x; simp only [mem_quasiThermostaticManifold_iff]
  refine and_congr_right (fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · have hsum := Submodule.add_mem (kerST S) h hyss.2
    rwa [sub_add_sub_cancel] at hsum
  · have hsub := Submodule.sub_mem (kerST S) h hyss.2
    rwa [sub_sub_sub_cancel_right] at hsub

/-- At $\lambda = 0$, the exponential-family parametrization $\gamma(\lambda) = x^{ss} \circ
\exp(U \lambda)$ evaluates to the reference steady state $x^{ss}$. -/
@[simp] theorem expParam_zero {n q : ℕ} (xss : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) :
    expParam xss U 0 = xss := by ext i; simp [expParam_apply]

/-- If $x^{ss} \in X$, then every coordinate of $\gamma(\lambda) = x^{ss} \circ \exp(U \lambda)$ is
strictly positive. -/
theorem expParam_pos {n q : ℕ} {xss : Fin n → ℝ} (hxss : xss ∈ concentrationSpace n)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) (i : Fin n) :
    0 < expParam xss U lam i := mul_pos (hxss i) (Real.exp_pos _)

/-- For $x^{ss} \in X$, the exponential-family parametrization $\gamma(\lambda)$ takes values in
the positive concentration space $X = \mathbb{R}^n_{>0}$. -/
theorem expParam_mem_concentrationSpace {n q : ℕ} {xss : Fin n → ℝ}
    (hxss : xss ∈ concentrationSpace n) (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    expParam xss U lam ∈ concentrationSpace n :=
  fun i ↦ expParam_pos hxss U lam i

/-- For $x^{ss} \in X$, $\log \gamma(\lambda) = \log x^{ss} + U \lambda$. -/
theorem vecLog_expParam {n q : ℕ} {xss : Fin n → ℝ} (hxss : xss ∈ concentrationSpace n)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    vecLog (expParam xss U lam) = vecLog xss + U.mulVec lam := by
  rw [expParam_def, vecLog_hadamard hxss (vecExp_pos _), vecLog_vecExp]

/-- For $x^{ss} \in X$, $\log \gamma(\lambda) - \log x^{ss} = U \lambda$. -/
theorem vecLog_expParam_sub_vecLog {n q : ℕ} {xss : Fin n → ℝ}
    (hxss : xss ∈ concentrationSpace n) (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    vecLog (expParam xss U lam) - vecLog xss = U.mulVec lam := by
  rw [vecLog_expParam hxss, add_sub_cancel_left]

/-- For $x^{ss} \in X$ and a basis matrix $U$ of $\mathrm{Ker}[S^T]$, $\gamma(\lambda)$ lies in the
quasi-thermostatic steady state manifold $\mathcal{V}^{ss}(x^{ss})$ for every
$\lambda \in \mathbb{R}^q$. -/
theorem expParam_mem_quasiThermostaticManifold {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hxss : xss ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (lam : Fin q → ℝ) :
    expParam xss U lam ∈ quasiThermostaticManifold S xss := by
  refine ⟨expParam_mem_concentrationSpace hxss U lam, ?_⟩
  rw [vecLog_expParam_sub_vecLog hxss, ← hU.2]; exact ⟨lam, rfl⟩

/-- When $x^{ss} \in X$ and the columns of $U$ span $\mathrm{Ker}[S^T]$, the image of the
exponential-family map $\gamma : \mathbb{R}^q \to X$ equals the quasi-thermostatic steady state
manifold $\mathcal{V}^{ss}(x^{ss})$. -/
theorem range_expParam_eq_quasiThermostaticManifold {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hxss : xss ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) :
    Set.range (expParam xss U) = quasiThermostaticManifold S xss := by
  ext x; constructor
  · rintro ⟨lam, rfl⟩; exact expParam_mem_quasiThermostaticManifold hxss hU lam
  · rintro ⟨hx, hlog⟩
    rw [← hU.2] at hlog; rcases hlog with ⟨lam, hlam⟩
    refine ⟨lam, ?_⟩; ext i
    have hlam_i : (U.mulVec lam) i = Real.log (x i) - Real.log (xss i) := congr_fun hlam i
    rw [expParam_apply, hlam_i, Real.exp_sub, Real.exp_log (hx i), Real.exp_log (hxss i),
      mul_div_cancel₀ _ (hxss i).ne']

/-- When $x^{ss} \in X$ and $\mathrm{Ker}[U] = \{0\}$, the exponential-family parametrization
$\gamma : \mathbb{R}^q \to X$ is injective. -/
theorem expParam_injective {n q : ℕ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hxss : xss ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    Function.Injective (expParam xss U) := by
  intro lam₁ lam₂ h
  apply LinearMap.ker_eq_bot.mp hker
  change U.mulVec lam₁ = U.mulVec lam₂
  rw [← vecLog_expParam_sub_vecLog hxss U lam₁, ← vecLog_expParam_sub_vecLog hxss U lam₂, h]

private theorem mul_sub_log_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (Real.log a - Real.log b) * (a - b) := by
  rcases le_total b a with hba | hab
  · exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba)) (sub_nonneg.mpr hba)
  · rw [← neg_mul_neg, neg_sub, neg_sub]
    exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)) (sub_nonneg.mpr hab)

private theorem mul_sub_log_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a - Real.log b) * (a - b) = 0 ↔ a = b := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, Real.log_injOn_pos.eq_iff ha hb, or_self]

/-- Uniqueness part of Birch's theorem: any two points $x, y \in \mathcal{V}^{ss}(x^{ss})$ with the
same conserved quantities $U^T x = U^T y$ are equal. -/
theorem eq_of_mem_quasiThermostaticManifold_of_conservedQuantities_eq {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {xss x y : Fin n → ℝ}
    (hU : IsConservationBasisMatrix S U)
    (hx : x ∈ quasiThermostaticManifold S xss) (hy : y ∈ quasiThermostaticManifold S xss)
    (hη : conservedQuantities U x = conservedQuantities U y) :
    x = y := by
  have hlog : vecLog x - vecLog y ∈ kerST S := by
    have hsub := Submodule.sub_mem (kerST S) hx.2 hy.2
    rwa [sub_sub_sub_cancel_right] at hsub
  have hdiff : x - y ∈ imS S := by
    rw [← ker_transpose_eq_imS hU, LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero]
    exact hη
  have hinner : stdInner (vecLog x - vecLog y) (x - y) = 0 :=
    (mem_kerST_iff_forall_imS_stdInner_eq_zero S _).mp hlog (x - y) hdiff
  rw [stdInner_eq_sum] at hinner
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ (vecLog x - vecLog y) i * (x - y) i :=
    fun i _ ↦ mul_sub_log_nonneg (hx.1 i) (hy.1 i)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hinner
  ext i
  exact (mul_sub_log_eq_zero_iff (hx.1 i) (hy.1 i)).mp (hterm i (Finset.mem_univ i))

private noncomputable def birchPotential {n q : ℕ} (xss x₀ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) : ℝ :=
  ∑ i : Fin n, (xss i * Real.exp ((U.mulVec lam) i) - x₀ i * (U.mulVec lam) i)

private theorem hasFDerivAt_birchPotential {n q : ℕ} (xss x₀ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    HasFDerivAt (birchPotential xss x₀ U)
      (∑ i : Fin n,
        (expParam xss U lam i - x₀ i) •
          ((ContinuousLinearMap.proj i).comp U.mulVecLin.toContinuousLinearMap))
      lam := by
  unfold birchPotential
  refine HasFDerivAt.fun_sum (fun i _ ↦ ?_)
  let Li : (Fin q → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp U.mulVecLin.toContinuousLinearMap
  have hLi : HasFDerivAt (fun μ : Fin q → ℝ ↦ (U.mulVec μ) i) Li lam := Li.hasFDerivAt
  have hexp : HasFDerivAt (fun μ : Fin q → ℝ ↦ Real.exp ((U.mulVec μ) i))
      (Real.exp ((U.mulVec lam) i) • Li) lam :=
    hLi.exp
  have h1 : HasFDerivAt (fun μ : Fin q → ℝ ↦ xss i * Real.exp ((U.mulVec μ) i))
      ((xss i * Real.exp ((U.mulVec lam) i)) • Li) lam := by
    simpa [smul_smul] using hexp.const_mul (xss i)
  have h2 : HasFDerivAt (fun μ : Fin q → ℝ ↦ x₀ i * (U.mulVec μ) i) (x₀ i • Li) lam :=
    hLi.const_mul (x₀ i)
  simpa [expParam_apply, sub_smul] using h1.fun_sub h2

private theorem continuous_birchPotential {n q : ℕ} (xss x₀ : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    Continuous (birchPotential xss x₀ U) :=
  Differentiable.continuous (fun lam ↦ (hasFDerivAt_birchPotential xss x₀ U lam).differentiableAt)

private theorem exp_term_lower_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (b / 2) * |t| - 9 * b ^ 2 / (4 * a) ≤ a * Real.exp t - b * t := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have h2 : (1 + t / 2) ^ 2 ≤ Real.exp t := by
      have hsq : (1 + t / 2) * (1 + t / 2) ≤ Real.exp (t / 2) * Real.exp (t / 2) :=
        mul_self_le_mul_self (by linarith) h1
      calc
        (1 + t / 2) ^ 2 = (1 + t / 2) * (1 + t / 2) := sq (1 + t / 2)
        _ ≤ Real.exp (t / 2) * Real.exp (t / 2) := hsq
        _ = Real.exp t := by rw [← Real.exp_add, add_halves]
    have h3 : t ^ 2 / 4 ≤ Real.exp t := le_trans (by linarith) h2
    have h4 : a * (t ^ 2 / 4) ≤ a * Real.exp t := mul_le_mul_of_nonneg_left h3 ha.le
    have hdiff :
        a * (t ^ 2 / 4) - b * t - ((b / 2) * t - 9 * b ^ 2 / (4 * a)) =
          (a * t - 3 * b) ^ 2 / (4 * a) := by
      field_simp [ha.ne']; ring
    have hnonneg : 0 ≤ (a * t - 3 * b) ^ 2 / (4 * a) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  · rw [abs_of_neg ht]
    have hexp : 0 < a * Real.exp t := mul_pos ha (Real.exp_pos t)
    have hbt : 0 ≤ (b / 2) * (-t) := mul_nonneg (by linarith) (by linarith)
    have hconst : 0 < 9 * b ^ 2 / (4 * a) :=
      div_pos (mul_pos (by norm_num) (sq_pos_of_pos hb)) (by linarith)
    linarith

private theorem birchPotential_coercive_bound {n q : ℕ}
    {xss x₀ : Fin n → ℝ} (hxss : xss ∈ concentrationSpace n) (hx₀ : x₀ ∈ concentrationSpace n)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    (∑ i : Fin n, (x₀ i / 2) * |(U.mulVec lam) i|) -
        (∑ i : Fin n, 9 * (x₀ i) ^ 2 / (4 * xss i)) ≤
      birchPotential xss x₀ U lam := by
  unfold birchPotential
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ exp_term_lower_bound (hxss i) (hx₀ i) ((U.mulVec lam) i))

/-- Existence part of Birch's theorem: for any reference steady state $x^{ss} \in X$, matrix $U$
with $\mathrm{Ker}[U] = \{0\}$, and conserved parameter $\eta \in H = U^T X$, there exists
$\lambda \in \mathbb{R}^q$ such that $U^T \gamma(\lambda) = \eta$. -/
theorem exists_expParam_conservedQuantities_eq {n q : ℕ}
    {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ} {η : Fin q → ℝ}
    (hxss : xss ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (hη : η ∈ conservedParameterSpace U) :
    ∃ lam : Fin q → ℝ, conservedQuantities U (expParam xss U lam) = η := by
  rcases hη with ⟨x₀, hx₀, rfl⟩
  let f := birchPotential xss x₀ U
  let C : ℝ := ∑ i : Fin n, 9 * (x₀ i) ^ 2 / (4 * xss i)
  have hf0C_nonneg : 0 ≤ f 0 + C := by
    have h0 := birchPotential_coercive_bound hxss hx₀ U 0
    have hsum0 : (∑ i : Fin n, (x₀ i / 2) * |(U.mulVec (0 : Fin q → ℝ)) i|) = 0 := by simp
    rw [hsum0] at h0; linarith
  let B : ℝ := ∑ i : Fin n, 2 * (f 0 + C) / x₀ i
  have hB_nonneg : 0 ≤ B :=
    Finset.sum_nonneg (fun i _ ↦ div_nonneg (by linarith) (hx₀ i).le)
  let e : (Fin q → ℝ) ≃ₗ[ℝ] LinearMap.range U.mulVecLin :=
    LinearEquiv.ofInjective U.mulVecLin (LinearMap.ker_eq_bot.mp hker)
  let eInv : LinearMap.range U.mulVecLin →L[ℝ] (Fin q → ℝ) :=
    e.symm.toLinearMap.toContinuousLinearMap
  let R : ℝ := ‖eInv‖ * B
  have hR_nonneg : 0 ≤ R := mul_nonneg (norm_nonneg eInv) hB_nonneg
  have hbound : ∀ lam : Fin q → ℝ, f lam ≤ f 0 → ‖lam‖ ≤ R := by
    intro lam hflam
    have hUlam : ‖U.mulVec lam‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg hB_nonneg).mpr (fun j ↦ ?_)
      have hcoer := birchPotential_coercive_bound hxss hx₀ U lam
      have hsingle :
          (x₀ j / 2) * |(U.mulVec lam) j| ≤
            ∑ i : Fin n, (x₀ i / 2) * |(U.mulVec lam) i| := by
        refine Finset.single_le_sum (f := fun i ↦ (x₀ i / 2) * |(U.mulVec lam) i|)
          (fun i _ ↦ ?_) (Finset.mem_univ j)
        have hxi : 0 ≤ x₀ i / 2 := div_nonneg (hx₀ i).le (by norm_num)
        exact mul_nonneg hxi (abs_nonneg _)
      have hj : (x₀ j / 2) * |(U.mulVec lam) j| ≤ f 0 + C := by linarith
      have hj2 : |(U.mulVec lam) j| ≤ 2 * (f 0 + C) / x₀ j := by
        rw [le_div_iff₀ (hx₀ j)]; linarith
      have hjB : 2 * (f 0 + C) / x₀ j ≤ B :=
        Finset.single_le_sum (f := fun i ↦ 2 * (f 0 + C) / x₀ i)
          (fun i _ ↦ div_nonneg (by linarith) (hx₀ i).le) (Finset.mem_univ j)
      simpa only [Real.norm_eq_abs] using le_trans hj2 hjB
    let y : LinearMap.range U.mulVecLin := ⟨U.mulVec lam, ⟨lam, rfl⟩⟩
    have hy : eInv y = lam := e.symm_apply_apply lam
    calc
      ‖lam‖ = ‖eInv y‖ := by rw [hy]
      _ ≤ ‖eInv‖ * ‖y‖ := eInv.le_opNorm y
      _ = ‖eInv‖ * ‖U.mulVec lam‖ := rfl
      _ ≤ ‖eInv‖ * B := mul_le_mul_of_nonneg_left hUlam (norm_nonneg eInv)
  have hcomp : IsCompact (Metric.closedBall (0 : Fin q → ℝ) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : Fin q → ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  have hf_cont : Continuous f := continuous_birchPotential xss x₀ U
  rcases hcomp.exists_isMinOn hne hf_cont.continuousOn with ⟨lam, _hlam_ball, hlam_min⟩
  have hflam_le_f0 : f lam ≤ f 0 := hlam_min (Metric.mem_closedBall_self hR_nonneg)
  have hglobal : IsLocalMin f lam := by
    refine Filter.Eventually.of_forall (fun μ ↦ ?_)
    rcases le_or_gt (f μ) (f 0) with hμ | hμ
    · apply hlam_min
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbound μ hμ
    · linarith
  have hderiv := hasFDerivAt_birchPotential xss x₀ U lam
  have hfderiv0 : fderiv ℝ f lam = 0 := hglobal.fderiv_eq_zero
  have hL0 :
      (∑ i : Fin n,
        (expParam xss U lam i - x₀ i) •
          ((ContinuousLinearMap.proj i).comp U.mulVecLin.toContinuousLinearMap)) = 0 := by
    rw [← hderiv.fderiv, hfderiv0]
  refine ⟨lam, ?_⟩
  ext k
  have hk := ContinuousLinearMap.ext_iff.mp hL0 (Pi.single k 1)
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
    smul_eq_mul, zero_apply] at hk
  have hsingle : ∀ i : Fin n, (U.mulVec (Pi.single k 1)) i = U i k := by
    intro i; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [hsingle, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hk
  simpa only [conservedQuantities_apply, mul_comm] using hk

/-- Birch's theorem in exponential coordinates: for any $x^{ss} \in X$, conservation basis matrix
$U$ of $\mathrm{Ker}[S^T]$, and conserved parameter $\eta \in H = U^T X$, there exists a unique
$\lambda \in \mathbb{R}^q$ such that $U^T \gamma(\lambda) = \eta$. -/
theorem existsUnique_expParam_conservedQuantities_eq {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hη : η ∈ conservedParameterSpace U) :
    ∃! lam : Fin q → ℝ, conservedQuantities U (expParam xss U lam) = η := by
  rcases exists_expParam_conservedQuantities_eq hxss hU.1 hη with ⟨lam, hlam⟩
  refine ⟨lam, hlam, fun μ hμ ↦ ?_⟩
  apply expParam_injective hxss hU.1
  exact eq_of_mem_quasiThermostaticManifold_of_conservedQuantities_eq hU
    (expParam_mem_quasiThermostaticManifold hxss hU μ)
    (expParam_mem_quasiThermostaticManifold hxss hU lam)
    (hμ.trans hlam.symm)

/-- Birch's theorem in concentration space: for any $x^{ss} \in X$, conservation basis matrix $U$
of $\mathrm{Ker}[S^T]$, and conserved parameter $\eta \in H = U^T X$, the intersection of the
quasi-thermostatic steady state manifold $\mathcal{V}^{ss}(x^{ss})$ with the positive
stoichiometric polytope $P(\eta) \cap X$ consists of a unique point. -/
theorem existsUnique_mem_quasiThermostaticManifold_inter_posStoichiometricPolytope {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hη : η ∈ conservedParameterSpace U) :
    ∃! x : Fin n → ℝ, x ∈ quasiThermostaticManifold S xss ∩ posStoichiometricPolytope U η := by
  rcases exists_expParam_conservedQuantities_eq hxss hU.1 hη with ⟨lam, hlam⟩
  refine ⟨expParam xss U lam,
    ⟨expParam_mem_quasiThermostaticManifold hxss hU lam,
      ⟨expParam_mem_concentrationSpace hxss U lam, hlam⟩⟩,
    fun y ⟨hy_man, ⟨_, hy_eta⟩⟩ ↦ ?_⟩
  exact eq_of_mem_quasiThermostaticManifold_of_conservedQuantities_eq hU hy_man
    (expParam_mem_quasiThermostaticManifold hxss hU lam)
    (hy_eta.trans hlam.symm)

/-- The canonical Birch parametrization $\beta : \mathbb{R}^q \to \mathbb{R}^n$ sending each
$\eta \in H = U^T X$ to the unique intersection point of $\mathcal{V}^{ss}(x^{ss})$ and
$P(\eta) \cap X$ (and defaulting to $x^{ss}$ outside $H$). -/
noncomputable def birchSection {n r q : ℕ} (S : Matrix (Fin n) (Fin r) ℝ)
    (xss : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) (η : Fin q → ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ x, x ∈ quasiThermostaticManifold S xss ∩ posStoichiometricPolytope U η then
    Classical.choose h
  else
    xss

/-- For $\eta \in H$, $\beta(\eta)$ belongs to $\mathcal{V}^{ss}(x^{ss}) \cap (P(\eta) \cap X)$. -/
theorem birchSection_mem_inter {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hη : η ∈ conservedParameterSpace U) :
    birchSection S xss U η ∈
      quasiThermostaticManifold S xss ∩ posStoichiometricPolytope U η := by
  classical
  have hex : ∃ x, x ∈ quasiThermostaticManifold S xss ∩ posStoichiometricPolytope U η :=
    (existsUnique_mem_quasiThermostaticManifold_inter_posStoichiometricPolytope
      hxss hU hη).exists
  simp only [birchSection, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- For $\eta \in H$, $\beta(\eta) \in \mathcal{V}^{ss}(x^{ss})$. -/
theorem birchSection_mem_quasiThermostaticManifold {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hη : η ∈ conservedParameterSpace U) :
    birchSection S xss U η ∈ quasiThermostaticManifold S xss :=
  (birchSection_mem_inter hxss hU hη).1

/-- For $\eta \in H$, $\beta(\eta) \in P(\eta) \cap X$. -/
theorem birchSection_mem_posStoichiometricPolytope {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hη : η ∈ conservedParameterSpace U) :
    birchSection S xss U η ∈ posStoichiometricPolytope U η :=
  (birchSection_mem_inter hxss hU hη).2

/-- For $\eta \in H$, $\beta(\eta) \in X$. -/
theorem birchSection_mem_concentrationSpace {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hη : η ∈ conservedParameterSpace U) :
    birchSection S xss U η ∈ concentrationSpace n :=
  (birchSection_mem_posStoichiometricPolytope hxss hU hη).1

/-- The Birch map $\beta$ is a right inverse (section) of $U^T$ on $H$:
$U^T \beta(\eta) = \eta$ for all $\eta \in H$. -/
theorem conservedQuantities_birchSection {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {η : Fin q → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hη : η ∈ conservedParameterSpace U) :
    conservedQuantities U (birchSection S xss U η) = η :=
  (birchSection_mem_posStoichiometricPolytope hxss hU hη).2

/-- The Birch map $\beta$ is a left inverse to $U^T$ on $\mathcal{V}^{ss}(x^{ss})$:
$\beta(U^T x) = x$ for all $x \in \mathcal{V}^{ss}(x^{ss})$. -/
theorem birchSection_conservedQuantities {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {x : Fin n → ℝ} (hxss : xss ∈ concentrationSpace n)
    (hU : IsConservationBasisMatrix S U) (hx : x ∈ quasiThermostaticManifold S xss) :
    birchSection S xss U (conservedQuantities U x) = x := by
  have hη : conservedQuantities U x ∈ conservedParameterSpace U := ⟨x, hx.1, rfl⟩
  exact eq_of_mem_quasiThermostaticManifold_of_conservedQuantities_eq hU
    (birchSection_mem_quasiThermostaticManifold hxss hU hη) hx
    (conservedQuantities_birchSection hxss hU hη)

/-- Commutativity of the exponential-family and conserved-quantity parametrizations:
$\beta(U^T \gamma(\lambda)) = \gamma(\lambda)$ for all $\lambda \in \mathbb{R}^q$. -/
theorem birchSection_conservedQuantities_expParam {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hxss : xss ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U)
    (lam : Fin q → ℝ) :
    birchSection S xss U (conservedQuantities U (expParam xss U lam)) = expParam xss U lam :=
  birchSection_conservedQuantities hxss hU (expParam_mem_quasiThermostaticManifold hxss hU lam)

/-! ### Section 4.2: Differential Geometry of Quasi-Thermostatic CRN and Sensitivity -/

/-- The Fréchet derivative of the exponential-family map $\gamma(\lambda) = x^{ss} \circ
\exp(U \lambda)$ at $\lambda \in \mathbb{R}^q$ is the linear map represented by
$\mathrm{diag}(\gamma(\lambda)) U$. -/
theorem hasFDerivAt_expParam {n q : ℕ} (xss : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    HasFDerivAt (expParam xss U)
      (diagX (expParam xss U lam) * U).mulVecLin.toContinuousLinearMap lam := by
  have hpi : HasFDerivAt (expParam xss U)
      (ContinuousLinearMap.pi fun i ↦
        (xss i * Real.exp ((U.mulVec lam) i)) •
          ((ContinuousLinearMap.proj i).comp U.mulVecLin.toContinuousLinearMap)) lam := by
    rw [hasFDerivAt_pi]
    intro i
    let Li : (Fin q → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp U.mulVecLin.toContinuousLinearMap
    have hLi : HasFDerivAt (fun μ : Fin q → ℝ ↦ (U.mulVec μ) i) Li lam := Li.hasFDerivAt
    have hexp : HasFDerivAt (fun μ : Fin q → ℝ ↦ Real.exp ((U.mulVec μ) i))
        (Real.exp ((U.mulVec lam) i) • Li) lam :=
      hLi.exp
    simpa [smul_smul] using hexp.const_mul (xss i)
  convert hpi using 1
  ext v i
  simp [expParam_apply]

/-- The exponential-family parametrization $\gamma(\lambda)$ is differentiable at every
$\lambda \in \mathbb{R}^q$. -/
theorem differentiableAt_expParam {n q : ℕ} (xss : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    DifferentiableAt ℝ (expParam xss U) lam :=
  (hasFDerivAt_expParam xss U lam).differentiableAt

/-- The exponential-family parametrization $\gamma : \mathbb{R}^q \to \mathbb{R}^n$ is
differentiable on $\mathbb{R}^q$. -/
theorem differentiable_expParam {n q : ℕ} (xss : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) :
    Differentiable ℝ (expParam xss U) :=
  fun lam ↦ differentiableAt_expParam xss U lam

/-- The Jacobian matrix of $\gamma(\lambda) = x^{ss} \circ \exp(U \lambda)$ at $\lambda$ is
$D_\lambda \gamma = \mathrm{diag}(\gamma(\lambda)) U$. -/
theorem jacobianMatrix_expParam {n q : ℕ} (xss : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    jacobianMatrix (expParam xss U) lam = diagX (expParam xss U lam) * U := by
  have hf := (hasFDerivAt_expParam xss U lam).fderiv
  ext i j
  simp [jacobianMatrix_apply, hf, diagX_def, Matrix.mulVec_diagonal, expParam_apply]

/-- The Jacobian matrix of the composite map $U^T \circ \gamma : \mathbb{R}^q \to \mathbb{R}^q$ at
$\lambda$ is $D_\lambda(U^T \circ \gamma) = U^T \mathrm{diag}(\gamma(\lambda)) U$. -/
theorem jacobianMatrix_conservedQuantities_comp_expParam {n q : ℕ} (xss : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (lam : Fin q → ℝ) :
    jacobianMatrix (conservedQuantities U ∘ expParam xss U) lam =
      fisherInverseMatrix (expParam xss U lam) U := by
  have hcomp :
      jacobianMatrix (Uᵀ.mulVec ∘ expParam xss U) lam =
        jacobianMatrix Uᵀ.mulVec (expParam xss U lam) * jacobianMatrix (expParam xss U) lam :=
    jacobianMatrix_comp (differentiableAt_expParam xss U lam)
      Uᵀ.mulVecLin.toContinuousLinearMap.differentiableAt
  change jacobianMatrix (Uᵀ.mulVec ∘ expParam xss U) lam =
    fisherInverseMatrix (expParam xss U lam) U
  rw [hcomp, jacobianMatrix_linear, jacobianMatrix_expParam, fisherInverseMatrix_def,
    Matrix.mul_assoc]

/-- For $x \in X$, the diagonal matrix $\mathrm{diag}(x)$ is positive definite. -/
theorem diagX_posDef {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n) :
    (diagX x).PosDef :=
  Matrix.PosDef.diagonal hx

/-- For $x \in X$, the diagonal matrix $\mathrm{diag}(x)$ is positive semidefinite. -/
theorem diagX_posSemidef {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n) :
    (diagX x).PosSemidef :=
  (diagX_posDef hx).posSemidef

/-- For $x \in X$, the inverse diagonal matrix $\mathrm{diag}(1/x)$ is positive definite. -/
theorem diagInvX_posDef {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n) :
    (diagInvX x).PosDef :=
  Matrix.PosDef.diagonal (fun i ↦ inv_pos.mpr (hx i))

/-- For $x \in X$, the inverse diagonal matrix $\mathrm{diag}(1/x)$ is positive semidefinite. -/
theorem diagInvX_posSemidef {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ concentrationSpace n) :
    (diagInvX x).PosSemidef :=
  (diagInvX_posDef hx).posSemidef

/-- For $x \in X$, the matrix $U^T \mathrm{diag}(x) U$ is positive semidefinite. -/
theorem fisherInverseMatrix_posSemidef {n q : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ concentrationSpace n) (U : Matrix (Fin n) (Fin q) ℝ) :
    (fisherInverseMatrix x U).PosSemidef := by
  simpa [fisherInverseMatrix_def] using (diagX_posSemidef hx).conjTranspose_mul_mul_same U

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, the matrix $U^T \mathrm{diag}(x) U$ is positive
definite. -/
theorem fisherInverseMatrix_posDef {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    (fisherInverseMatrix x U).PosDef := by
  simpa [fisherInverseMatrix_def] using
    (diagX_posDef hx).conjTranspose_mul_mul_same (LinearMap.ker_eq_bot.mp hker)

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, $\det(U^T \mathrm{diag}(x) U) > 0$. -/
theorem det_fisherInverseMatrix_pos {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    0 < (fisherInverseMatrix x U).det :=
  (fisherInverseMatrix_posDef hx hker).det_pos

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, $U^T \mathrm{diag}(x) U$ has invertible
determinant. -/
theorem isUnit_det_fisherInverseMatrix {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    IsUnit (fisherInverseMatrix x U).det :=
  isUnit_iff_ne_zero.mpr (det_fisherInverseMatrix_pos hx hker).ne'

/-- Right-inverse identity $[U^T \mathrm{diag}(x) U] g_\eta = I_q$ for $x \in X$ and
$\mathrm{Ker}[U] = \{0\}$. -/
theorem fisherInverseMatrix_mul_gEta {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    fisherInverseMatrix x U * gEta x U = 1 :=
  mul_nonsing_inv _ (isUnit_det_fisherInverseMatrix hx hker)

/-- Left-inverse identity $g_\eta [U^T \mathrm{diag}(x) U] = I_q$ for $x \in X$ and
$\mathrm{Ker}[U] = \{0\}$. -/
theorem gEta_mul_fisherInverseMatrix {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    gEta x U * fisherInverseMatrix x U = 1 :=
  nonsing_inv_mul _ (isUnit_det_fisherInverseMatrix hx hker)

/-- The matrix $g_\eta = [U^T \mathrm{diag}(x) U]^{-1}$ is symmetric. -/
@[simp] theorem gEta_transpose {n q : ℕ} (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ) :
    (gEta x U)ᵀ = gEta x U := by
  rw [gEta_def, transpose_nonsing_inv, fisherInverseMatrix_transpose]

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, the Fisher metric matrix
$g_\eta = [U^T \mathrm{diag}(x) U]^{-1}$ is positive definite. -/
theorem gEta_posDef {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    (gEta x U).PosDef :=
  (fisherInverseMatrix_posDef hx hker).inv

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, the Fisher metric matrix
$g_\eta = [U^T \mathrm{diag}(x) U]^{-1}$ is positive semidefinite. -/
theorem gEta_posSemidef {n q : ℕ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    (gEta x U).PosSemidef :=
  (gEta_posDef hx hker).posSemidef

/-- Chain-rule evaluation of the coordinate-change Jacobian
$D_\eta(\gamma^{-1} \circ \beta) = [U^T \mathrm{diag}(x) U]^{-1} = g_\eta$: if
$\tilde{\beta} : \mathbb{R}^q \to \mathbb{R}^q$ is differentiable at
$\eta = U^T \gamma(\lambda)$ with $\tilde{\beta}(\eta) = \lambda$ and
$\beta = \gamma \circ \tilde{\beta}$ is a local section of $U^T$ near $\eta$, then
$D_\eta \tilde{\beta} = g_\eta(\gamma(\lambda), U)$. -/
theorem jacobianMatrix_coordChange_eq_gEta {n q : ℕ}
    {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {βtilde : (Fin q → ℝ) → (Fin q → ℝ)} {lam η : Fin q → ℝ}
    (hxss : xss ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (hβtilde : DifferentiableAt ℝ βtilde η) (hlam : βtilde η = lam)
    (hsec : ∀ᶠ η' in nhds η, conservedQuantities U ((expParam xss U ∘ βtilde) η') = η') :
    jacobianMatrix βtilde η = gEta (expParam xss U lam) U := by
  have hβ_diff : DifferentiableAt ℝ (expParam xss U ∘ βtilde) η :=
    (differentiableAt_expParam xss U (βtilde η)).comp η hβtilde
  have hUβ : Uᵀ * sensitivityMatrix (expParam xss U ∘ βtilde) η = 1 :=
    transpose_mul_sensitivityMatrix_eq_one U hβ_diff hsec
  have hcomp : sensitivityMatrix (expParam xss U ∘ βtilde) η =
      diagX (expParam xss U lam) * U * jacobianMatrix βtilde η := by
    rw [sensitivityMatrix_def,
      jacobianMatrix_comp hβtilde (differentiableAt_expParam xss U (βtilde η)),
      hlam, jacobianMatrix_expParam]
  have hfisher :
      fisherInverseMatrix (expParam xss U lam) U * jacobianMatrix βtilde η = 1 := by
    calc
      fisherInverseMatrix (expParam xss U lam) U * jacobianMatrix βtilde η =
          Uᵀ * (diagX (expParam xss U lam) * U * jacobianMatrix βtilde η) := by
        simp only [fisherInverseMatrix_def, Matrix.mul_assoc]
      _ = Uᵀ * sensitivityMatrix (expParam xss U ∘ βtilde) η := by rw [hcomp]
      _ = 1 := hUβ
  have hx : expParam xss U lam ∈ concentrationSpace n :=
    expParam_mem_concentrationSpace hxss U lam
  calc
    jacobianMatrix βtilde η =
        (gEta (expParam xss U lam) U * fisherInverseMatrix (expParam xss U lam) U) *
          jacobianMatrix βtilde η := by
      rw [gEta_mul_fisherInverseMatrix hx hker, Matrix.one_mul]
    _ = gEta (expParam xss U lam) U *
          (fisherInverseMatrix (expParam xss U lam) U * jacobianMatrix βtilde η) := by
      rw [Matrix.mul_assoc]
    _ = gEta (expParam xss U lam) U := by rw [hfisher, Matrix.mul_one]

/-- Chain-rule evaluation of the classical sensitivity matrix for a quasi-thermostatic CRN:
$D_\eta \beta = \mathrm{diag}(x) U [U^T \mathrm{diag}(x) U]^{-1}$ at $x = \gamma(\lambda)$. -/
theorem sensitivityMatrix_comp_expParam_eq_quasiThermostaticSensitivityMatrix {n q : ℕ}
    {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {βtilde : (Fin q → ℝ) → (Fin q → ℝ)} {lam η : Fin q → ℝ}
    (hxss : xss ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (hβtilde : DifferentiableAt ℝ βtilde η) (hlam : βtilde η = lam)
    (hsec : ∀ᶠ η' in nhds η, conservedQuantities U ((expParam xss U ∘ βtilde) η') = η') :
    sensitivityMatrix (expParam xss U ∘ βtilde) η =
      quasiThermostaticSensitivityMatrix (expParam xss U lam) U := by
  rw [sensitivityMatrix_def,
    jacobianMatrix_comp hβtilde (differentiableAt_expParam xss U (βtilde η)),
    hlam, jacobianMatrix_expParam,
    jacobianMatrix_coordChange_eq_gEta hxss hker hβtilde hlam hsec,
    quasiThermostaticSensitivityMatrix_def]

/-- Chain-rule evaluation of the matrix of absolute sensitivities for a quasi-thermostatic CRN:
$A = (D_\eta \beta) U^T = \mathrm{diag}(x) U [U^T \mathrm{diag}(x) U]^{-1} U^T$ at
$x = \gamma(\lambda)$. -/
theorem absSensitivityMatrixAt_comp_expParam_eq_quasiThermostaticAbsSensitivityMatrix {n q : ℕ}
    {xss : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    {βtilde : (Fin q → ℝ) → (Fin q → ℝ)} {lam η : Fin q → ℝ}
    (hxss : xss ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥)
    (hβtilde : DifferentiableAt ℝ βtilde η) (hlam : βtilde η = lam)
    (hsec : ∀ᶠ η' in nhds η, conservedQuantities U ((expParam xss U ∘ βtilde) η') = η') :
    absSensitivityMatrixAt U (expParam xss U ∘ βtilde) η =
      quasiThermostaticAbsSensitivityMatrix (expParam xss U lam) U := by
  rw [absSensitivityMatrixAt_def,
    sensitivityMatrix_comp_expParam_eq_quasiThermostaticSensitivityMatrix
      hxss hker hβtilde hlam hsec,
    ← quasiThermostaticAbsSensitivityMatrix_eq]

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, the explicit quasi-thermostatic sensitivity matrix
$\chi(x) = \mathrm{diag}(x) U g_\eta$ satisfies $U^T \chi(x) = I_q$. -/
theorem transpose_mul_quasiThermostaticSensitivityMatrix {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    Uᵀ * quasiThermostaticSensitivityMatrix x U = 1 := by
  calc
    Uᵀ * quasiThermostaticSensitivityMatrix x U =
        fisherInverseMatrix x U * gEta x U := by
      simp only [quasiThermostaticSensitivityMatrix_def, fisherInverseMatrix_def, Matrix.mul_assoc]
    _ = 1 := fisherInverseMatrix_mul_gEta hx hker

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, the explicit quasi-thermostatic absolute
sensitivity matrix $A(x) = \mathrm{diag}(x) U [U^T \mathrm{diag}(x) U]^{-1} U^T$ is idempotent:
$A(x)^2 = A(x)$. -/
theorem quasiThermostaticAbsSensitivityMatrix_mul_self {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    quasiThermostaticAbsSensitivityMatrix x U * quasiThermostaticAbsSensitivityMatrix x U =
      quasiThermostaticAbsSensitivityMatrix x U := by
  rw [quasiThermostaticAbsSensitivityMatrix_eq]
  exact absSensitivityMatrix_mul_self (transpose_mul_quasiThermostaticSensitivityMatrix hx hker)

/-- For $x \in X$ and $\mathrm{Ker}[U] = \{0\}$, $\mathrm{Tr}[A(x)] = q$. -/
theorem trace_quasiThermostaticAbsSensitivityMatrix {n q : ℕ}
    {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hker : LinearMap.ker U.mulVecLin = ⊥) :
    (quasiThermostaticAbsSensitivityMatrix x U).trace = (q : ℝ) := by
  rw [quasiThermostaticAbsSensitivityMatrix_eq]
  exact trace_absSensitivityMatrix_eq_dim U (quasiThermostaticSensitivityMatrix x U)
    (transpose_mul_quasiThermostaticSensitivityMatrix hx hker)

/-- For $x \in X$ and a conservation basis matrix $U$ of $\mathrm{Ker}[S^T]$,
$\sum_{i=1}^n \alpha_i(x) = \dim \mathrm{Ker}[S^T]$. -/
theorem sum_quasiThermostaticAbsSensitivity {n r q : ℕ}
    {S : Matrix (Fin n) (Fin r) ℝ} {x : Fin n → ℝ} {U : Matrix (Fin n) (Fin q) ℝ}
    (hx : x ∈ concentrationSpace n) (hU : IsConservationBasisMatrix S U) :
    (∑ i : Fin n, quasiThermostaticAbsSensitivity x U i) =
      (Module.finrank ℝ (kerST S) : ℝ) := by
  have hsum : (∑ i : Fin n, quasiThermostaticAbsSensitivity x U i) =
      (quasiThermostaticAbsSensitivityMatrix x U).trace := by rfl
  rw [hsum, trace_quasiThermostaticAbsSensitivityMatrix hx hU.1, hU.finrank_kerST]

/-- Basis independence of the explicit quasi-thermostatic absolute sensitivity matrix $A(x)$
under $U' = U B$ with $B \in \mathrm{GL}_q(\mathbb{R})$. -/
theorem quasiThermostaticAbsSensitivityMatrix_basis_independent {n q : ℕ}
    (x : Fin n → ℝ) (U : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) (hB : IsUnit B.det) :
    quasiThermostaticAbsSensitivityMatrix x (U * B) =
      quasiThermostaticAbsSensitivityMatrix x U := by
  have hBt : IsUnit Bᵀ.det := by simpa [det_transpose] using hB
  have hfisher : fisherInverseMatrix x (U * B) = Bᵀ * (fisherInverseMatrix x U * B) := by
    simp only [fisherInverseMatrix_def, transpose_mul, Matrix.mul_assoc]
  have hgEta : gEta x (U * B) = B⁻¹ * gEta x U * (Bᵀ)⁻¹ := by
    rw [gEta_def, hfisher, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← gEta_def, Matrix.mul_assoc]
  calc
    quasiThermostaticAbsSensitivityMatrix x (U * B) =
        diagX x * (U * B) * (B⁻¹ * gEta x U * (Bᵀ)⁻¹) * (Bᵀ * Uᵀ) := by
      rw [quasiThermostaticAbsSensitivityMatrix_def, hgEta, transpose_mul]
    _ = diagX x * U * (B * B⁻¹) * gEta x U * ((Bᵀ)⁻¹ * Bᵀ) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    _ = quasiThermostaticAbsSensitivityMatrix x U := by
      rw [mul_nonsing_inv B hB, nonsing_inv_mul Bᵀ hBt, Matrix.mul_one, Matrix.mul_one,
        quasiThermostaticAbsSensitivityMatrix_def]

end Papers.arxiv_2401_06987
