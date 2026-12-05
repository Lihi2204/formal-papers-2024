module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.Topology.Homotopy.Equiv
public import Papers.arxiv_2405_06190.SphereGraphBalancing
public import TauCeti.Topology.Homotopy.DeformationRetract

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convergence of Unit-Sphere Graph Balancing Flow and Non-Nilpotent Spherical Deformation Retracts

This module completes §4.2 of Needham and Shonkwiler, *Geometric Approaches to Matrix Normalization
and Graph Balancing* (`arXiv:2405.06190`, `main.tex:808-878`), and establishes the sharp spherical
strong deformation retractions and nilpotent-balanced counterexamples underlying §4.3
(`main.tex:884-890`), under standard Lean axioms.

## Main declarations

* Riemannian gradient inner product, critical points, and spherical $\theta = 3/4$ Łojasiewicz:
  `inner_neg_riemGradBenergy_riemGradEigNormSqSum`, `isNilpotent_of_riemGradBenergy_eq_zero`,
  `isMinOn_restrictedUnbalancedEnergy_iff`, `isNilpotent_of_not_isMinOn_restrictedUnbalancedEnergy`,
  `lojasiewicz_restrictedUnbalancedEnergy`.
* Non-nilpotency preservation, quantitative decay, and asymptotic convergence:
  `eigNormSqSum_le_eigNormSqSum_sphereBenergyFlow`, `not_isNilpotent_sphereBenergyFlow`,
  `unbalancedEnergy_sphereBenergyFlow_le_log_div`, `sphereBenergyFlowLimit`,
  `tendsto_sphereBenergyFlow`, `sphereFlowLojasiewiczTime`,
  `dist_sphereBenergyFlow_sphereBenergyFlowLimit_le_of_unbalancedEnergy_le`,
  `dist_sphereBenergyFlow_sphereBenergyFlowLimit_le`,
  `not_isNilpotent_sphereBenergyFlowLimit`, `sphereBenergyFlowLimit_mem_unitBalancedMatrices`,
  `sphereBenergyFlowLimit_eq_zero_of_eq_zero`, `isRealMatrix_sphereBenergyFlowLimit`,
  `isNonnegMatrix_sphereBenergyFlowLimit`, `exists_tendsto_sphereBenergyFlow`.
* Nilpotent unit-norm balanced counterexamples ($d \ge 2$) and spherical strong deformation
  retracts:
  `exists_nilpotent_mem_realUnitBalancedMatrices`, `exists_nilpotent_mem_unitBalancedMatrices`,
  `continuousOn_sphereBenergyFlow_uncurry`, `continuous_sphereBenergyFlow_left`,
  `compactifiedSphereBenergyFlow`, `continuous_compactifiedSphereBenergyFlow`,
  `nonNilpotentUnitBalanced_strongDeformationRetract_unitSphereNonNilpotent`,
  `nonNilpotentUnitBalancedHomotopyEquivUnitSphereNonNilpotent`,
  `realNonNilpotentUnitBalanced_strongDeformationRetract_realUnitSphereNonNilpotent`,
  `realNonNilpotentUnitBalancedHomotopyEquivRealUnitSphereNonNilpotent`.

## Source correspondence

* §4.2 (`lem:torus gradient dot product`, `prop:torus non-nilpotency`,
  `prop:torus critical points`, `thm:torus constrained gradient flow`, `main.tex:808-870`):
  `inner_neg_riemGradBenergy_riemGradEigNormSqSum`, `not_isNilpotent_sphereBenergyFlow`,
  `not_isNilpotent_sphereBenergyFlowLimit`, `isNilpotent_of_riemGradBenergy_eq_zero`,
  `tendsto_sphereBenergyFlow`, `exists_tendsto_sphereBenergyFlow`.
* §4.3 (`thm:topology_balanced_graphs` proof, `main.tex:884-890`):
  `exists_nilpotent_mem_realUnitBalancedMatrices`, `exists_nilpotent_mem_unitBalancedMatrices`,
  `nonNilpotentUnitBalanced_strongDeformationRetract_unitSphereNonNilpotent`,
  `realNonNilpotentUnitBalanced_strongDeformationRetract_realUnitSphereNonNilpotent`.

## Formalization Notes

1. In `lem:torus gradient dot product` (`main.tex:842-847`), $s(A) = \sum_{i=1}^d |\lambda_i|^2$ is
   treated as everywhere differentiable on $\mathcal{U}_d$;
   `inner_neg_riemGradBenergy_riemGradEigNormSqSum` adds the sharp hypothesis
   `DifferentiableAt ℝ eigNormSqSum A`, while non-nilpotency preservation uses the unconditional
   scaling formula `eigNormSqSum_sphereBenergyFlow`.
2. In the proof of `thm:topology_balanced_graphs` (`main.tex:888-890`), $\mathcal{U}\mathcal{B}_d$
   is stated to be a deformation retract of $\mathcal{U}_d \cap \mathcal{M}_d$; for $d \ge 2$,
   $\mathcal{U}\mathcal{B}_d^\mathbb{R}$ and $\mathcal{U}\mathcal{B}_d$ contain nilpotent matrices
   (`exists_nilpotent_mem_realUnitBalancedMatrices`, `exists_nilpotent_mem_unitBalancedMatrices`),
   and `thm:torus constrained gradient flow` instead yields strong deformation retractions onto
   $\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d$ and
   $\mathcal{U}\mathcal{B}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ContinuousMap InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology unitInterval

/-! ### Gradient Inner Product, Critical-Point Nilpotency, and Spherical Łojasiewicz Bound -/

section GradientAndCriticalPoints

private lemma inner_gradBenergy_gradEigNormSqSum_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hs : DifferentiableAt ℝ (eigNormSqSum (d := d)) A) :
    ⟪gradBenergy A, gradEigNormSqSum A⟫_ℝ = 0 := by
  let r : Fin d → ℝ := fun i ↦ (∑ k : Fin d, ‖A i k‖ ^ 2) - ∑ k : Fin d, ‖A k i‖ ^ 2
  let α : ℝ → Matrix (Fin d) (Fin d) ℂ := fun ε ↦
    ∑ i : Fin d, ∑ j : Fin d, Real.exp (4 * ε * (r i - r j)) • Matrix.single i j (A i j)
  have hα_apply : ∀ (ε : ℝ) (i j : Fin d),
      α ε i j = ((Real.exp (4 * ε * (r i - r j)) : ℝ) : ℂ) * A i j := fun ε i j ↦ by
    simp only [α, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hα0 : α 0 = A := by ext i j; simp [hα_apply]
  have hα_deriv : HasDerivAt α (gradBenergy A) 0 := by
    have hsum : HasDerivAt α
        (∑ i : Fin d, ∑ j : Fin d, (4 * (r i - r j)) • Matrix.single i j (A i j)) 0 :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
        have hlin : HasDerivAt (fun ε : ℝ ↦ 4 * ε * (r i - r j)) (4 * (r i - r j)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).mul_const (r i - r j)
        have hexp : HasDerivAt (fun ε : ℝ ↦ Real.exp (4 * ε * (r i - r j)))
            (4 * (r i - r j)) 0 := by
          simpa using hlin.exp
        exact hexp.smul_const (Matrix.single i j (A i j))
    refine hsum.congr_deriv ?_
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Matrix.single_apply_same, gradBenergy_apply]
        dsimp only [r]; push_cast; ring
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs_fderiv :
      HasFDerivAt (eigNormSqSum (d := d)) (frobInnerSL (gradEigNormSqSum A)) (α 0) := by
    rw [hα0]; exact hasFDerivAt_eigNormSqSum_of_differentiableAt hs
  have hcomp : HasDerivAt (fun ε ↦ eigNormSqSum (α ε)) ⟪gradEigNormSqSum A, gradBenergy A⟫_ℝ 0 :=
    hs_fderiv.comp_hasDerivAt 0 hα_deriv
  have hconst_fn : (fun ε : ℝ ↦ eigNormSqSum (α ε)) = fun _ ↦ eigNormSqSum A := by
    funext ε
    let P : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun i ↦ ((Real.exp (4 * ε * r i) : ℝ) : ℂ)
    let Q : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun i ↦ ((Real.exp (-(4 * ε * r i)) : ℝ) : ℂ)
    have hPQ : P * Q = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have hunit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q, hPQ⟩
    have hconj : α ε = P * A * P⁻¹ := by
      rw [Matrix.inv_eq_right_inv hPQ]; ext i j
      rw [hα_apply]
      dsimp only [P, Q]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
        mul_right_comm _ (A i j), ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
    rw [hconj, eigNormSqSum_conj_isUnit hunit]
  rw [hconst_fn] at hcomp
  rw [real_inner_comm]
  exact hcomp.unique (hasDerivAt_const 0 (eigNormSqSum A))

/-- **Riemannian gradient inner product (`lem:torus gradient dot product`, `main.tex:842-851`)**:
for any $A \in \mathcal{U}_d$ at which `eigNormSqSum` is differentiable,
$\langle -\mathrm{grad}\,\overline{B}(A), \mathrm{grad}\,s(A) \rangle_{\mathbb{R}} =
8 s(A) B(A)$. -/
theorem inner_neg_riemGradBenergy_riemGradEigNormSqSum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) (hs : DifferentiableAt ℝ (eigNormSqSum (d := d)) A) :
    ⟪-riemGradBenergy A, riemGradEigNormSqSum A⟫_ℝ =
      8 * eigNormSqSum A * unbalancedEnergy A := by
  have hperp : ⟪A, riemGradEigNormSqSum A⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_riemGradEigNormSqSum_self_of_mem_unitSphere hA]
  have horth : ⟪gradBenergy A, gradEigNormSqSum A⟫_ℝ = 0 :=
    inner_gradBenergy_gradEigNormSqSum_eq_zero hs
  rw [riemGradBenergy_def, neg_sub, sub_eq_add_neg, inner_add_left,
    Matrix.frobenius_inner_smul_left, conj_trivial, hperp, mul_zero, zero_add, inner_neg_left,
    riemGradEigNormSqSum_def, inner_sub_right, horth, zero_sub, neg_neg,
    real_inner_comm (_ • A) (gradBenergy A), Matrix.frobenius_inner_smul_left, conj_trivial,
    real_inner_comm (gradBenergy A) A, inner_gradEigNormSqSum_self hs, inner_gradBenergy_self]
  ring

/-- **Nilpotency of non-balanced critical points of $\overline{B}$ (`prop:torus critical points`,
`main.tex:865-867`)**: if `riemGradBenergy A = 0` and $A \notin \mathcal{B}_d$, then $A$ is
nilpotent. -/
theorem isNilpotent_of_riemGradBenergy_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hcrit : riemGradBenergy A = 0) (hnbal : A ∉ balancedMatrices d) :
    IsNilpotent A := by
  have hB_ne : unbalancedEnergy A ≠ 0 := by rwa [mem_balancedMatrices_iff] at hnbal
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag
  have hzero : A * D - D * A + unbalancedEnergy A • A = 0 := by
    rw [riemGradBenergy_eq] at hcrit
    exact (smul_eq_zero.mp hcrit).resolve_left (by norm_num : (-4 : ℝ) ≠ 0)
  let M : Matrix (Fin d) (Fin d) ℂ := (-(unbalancedEnergy A)⁻¹ : ℝ) • D
  have hA_eq : A = A * M - M * A := by
    have h1 : unbalancedEnergy A • A = -(A * D - D * A) := eq_neg_of_add_eq_zero_right hzero
    have h2 : A = (unbalancedEnergy A)⁻¹ • (-(A * D - D * A)) := by
      calc A = ((unbalancedEnergy A)⁻¹ * unbalancedEnergy A) • A := by
            rw [inv_mul_cancel₀ hB_ne, one_smul]
        _ = (unbalancedEnergy A)⁻¹ • (unbalancedEnergy A • A) := (smul_smul _ _ A).symm
        _ = (unbalancedEnergy A)⁻¹ • (-(A * D - D * A)) := by rw [h1]
    ext i j
    have hij := congr_fun (congr_fun h2 i) j
    simp only [M, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Matrix.neg_apply, Complex.real_smul, Complex.ofReal_neg] at hij ⊢
    linear_combination hij
  have hcomm : Commute A (A * M - M * A) := by rw [← hA_eq]
  simpa only [← hA_eq] using jacobson_nilpotent_of_commute hcomm

/-- On $\mathcal{U}_d$, the global minima of `restrictedUnbalancedEnergy` are precisely the
balanced matrices. -/
theorem isMinOn_restrictedUnbalancedEnergy_iff {d : ℕ} (p : unitSphereMatrices d) :
    IsMinOn (restrictedUnbalancedEnergy (d := d)) univ p ↔ p.1 ∈ balancedMatrices d := by
  rw [isMinOn_iff, mem_balancedMatrices_iff]
  constructor
  · intro hmin
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0; subst hd_eq
      have hnorm := mem_unitSphereMatrices_iff.mp p.2
      rw [Subsingleton.elim p.1 0, norm_zero] at hnorm; exact zero_ne_one hnorm
    let i₀ : Fin d := ⟨0, hd_pos⟩
    let E₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ if i = i₀ ∧ j = i₀ then 1 else 0
    have hE₀_unit : E₀ ∈ unitSphereMatrices d := by
      rw [mem_unitSphereMatrices_iff]
      have hsq : ‖E₀‖ ^ 2 = 1 ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single i₀]
          · simp [E₀]
          · intro j _ hj; simp [E₀, hj]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [E₀, hi]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hE₀_bal : unbalancedEnergy E₀ = 0 := by
      rw [← mem_balancedMatrices_iff, mem_balancedMatrices_iff_forall]; intro i
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [E₀]; by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj]
    have hle := hmin ⟨E₀, hE₀_unit⟩ (mem_univ _)
    simp only [restrictedUnbalancedEnergy_apply, hE₀_bal] at hle
    exact le_antisymm hle (unbalancedEnergy_nonneg p.1)
  · intro h0 q _
    simp only [restrictedUnbalancedEnergy_apply, h0]
    exact unbalancedEnergy_nonneg q.1

/-- Non-minimizing critical points of `restrictedUnbalancedEnergy` on $\mathcal{U}_d$ are nilpotent
(`prop:torus critical points`, `main.tex:865-867`). -/
theorem isNilpotent_of_not_isMinOn_restrictedUnbalancedEnergy {d : ℕ} (p : unitSphereMatrices d)
    (hcrit : riemGradBenergy p.1 = 0)
    (hnmin : ¬ IsMinOn (restrictedUnbalancedEnergy (d := d)) univ p) :
    IsNilpotent p.1 :=
  isNilpotent_of_riemGradBenergy_eq_zero hcrit fun hbal ↦
    hnmin ((isMinOn_restrictedUnbalancedEnergy_iff p).mpr hbal)

/-- **Explicit spherical $\theta = 3/4$ Łojasiewicz inequality for $\overline{B}$**: for any
$A \in \mathcal{U}_d$ with $B(A) \le (\mathrm{benergyLojasiewiczConst}\;d)^4 / 1024$,
$\|\mathrm{grad}\,\overline{B}(A)\|_{\mathrm{F}} \ge
(\mathrm{benergyLojasiewiczConst}\;d / \sqrt{2})\,B(A)^{3/4}$. -/
theorem lojasiewicz_restrictedUnbalancedEnergy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d)
    (hB : unbalancedEnergy A ≤ benergyLojasiewiczConst d ^ 4 / 1024) :
    (benergyLojasiewiczConst d / Real.sqrt 2) * unbalancedEnergy A ^ (3 / 4 : ℝ) ≤
      ‖riemGradBenergy A‖ := by
  set c := benergyLojasiewiczConst d
  set B := unbalancedEnergy A
  have hc_pos : 0 < c := benergyLojasiewiczConst_pos d
  have hB_nn : 0 ≤ B := unbalancedEnergy_nonneg A
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · rw [← hB0, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), mul_zero]; exact norm_nonneg _
  · have hloj_sq : (c * B ^ (3 / 4 : ℝ)) ^ 2 ≤ ‖gradBenergy A‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc_pos.le (Real.rpow_nonneg hB_nn _))
        (lojasiewicz_unbalancedEnergy A) 2
    have hrpow_sq : (B ^ (3 / 4 : ℝ)) ^ 2 = B ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (B ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hB_nn]; norm_num
    have hsqrt_le : B ^ (1 / 2 : ℝ) ≤ c ^ 2 / 32 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      exact ⟨by positivity, by linarith [show (c ^ 2 / 32) ^ 2 = c ^ 4 / 1024 by ring]⟩
    have hB2_eq : B ^ 2 = B ^ (1 / 2 : ℝ) * B ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hB_pos, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have h16B2 : 16 * B ^ 2 ≤ (c ^ 2 / 2) * B ^ (3 / 2 : ℝ) := by
      rw [hB2_eq]
      calc 16 * (B ^ (1 / 2 : ℝ) * B ^ (3 / 2 : ℝ))
          ≤ 16 * ((c ^ 2 / 32) * B ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hB_nn _)) (by norm_num)
        _ = (c ^ 2 / 2) * B ^ (3 / 2 : ℝ) := by ring
    have horth := norm_gradBenergy_sq_eq_of_mem_unitSphere hA
    have hriem_sq : ((c / Real.sqrt 2) * B ^ (3 / 4 : ℝ)) ^ 2 ≤ ‖riemGradBenergy A‖ ^ 2 := by
      have hlhs : ((c / Real.sqrt 2) * B ^ (3 / 4 : ℝ)) ^ 2 = (c ^ 2 / 2) * B ^ (3 / 2 : ℝ) := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hrpow_sq]
      have hgrad_lhs : (c * B ^ (3 / 4 : ℝ)) ^ 2 = c ^ 2 * B ^ (3 / 2 : ℝ) := by
        rw [mul_pow, hrpow_sq]
      linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hriem_sq

end GradientAndCriticalPoints

/-! ### Non-Nilpotency Preservation, Quantitative Decay, and Convergence -/

section FlowConvergence

/-- `eigNormSqSum` is non-decreasing along `sphereBenergyFlow` (`s(A₀) ≤ s(A_t)` for $t \ge 0$). -/
theorem eigNormSqSum_le_eigNormSqSum_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    eigNormSqSum A₀ ≤ eigNormSqSum (sphereBenergyFlow d A₀ t) := by
  have hcont_B : ContinuousOn
      (fun τ ↦ unbalancedEnergy (sphereBenergyFlow d A₀ τ)) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact ((contDiff_unbalancedEnergy d).continuous.continuousOn.comp
      (continuousOn_sphereBenergyFlow A₀) (mapsTo_univ _ _)).mono Icc_subset_Ici_self
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, unbalancedEnergy (sphereBenergyFlow d A₀ τ) := by
    have h0 := intervalIntegral.integral_mono_on (μ := volume) ht intervalIntegrable_const
      hcont_B.intervalIntegrable fun τ _ ↦ unbalancedEnergy_nonneg _
    simpa using h0
  rw [eigNormSqSum_sphereBenergyFlow hA₀ ht]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (Real.one_le_exp (by linarith)) (eigNormSqSum_nonneg A₀)

/-- `sphereBenergyFlow` preserves non-nilpotency for all $t \ge 0$ (`prop:torus non-nilpotency`,
`main.tex:855-857`). -/
theorem not_isNilpotent_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) {t : ℝ} (ht : 0 ≤ t) :
    ¬ IsNilpotent (sphereBenergyFlow d A₀ t) := by
  rw [← eigNormSqSum_pos_iff_not_isNilpotent] at hnnil ⊢
  exact hnnil.trans_le (eigNormSqSum_le_eigNormSqSum_sphereBenergyFlow hA₀ ht)

/-- Quantitative $O(1 / t)$ energy decay along `sphereBenergyFlow` for non-nilpotent
$A_0 \in \mathcal{U}_d$: $B(A_t) \le \frac{\log(1 / s(A_0))}{8 t}$ for all $t > 0$. -/
theorem unbalancedEnergy_sphereBenergyFlow_le_log_div {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) {t : ℝ} (ht : 0 < t) :
    unbalancedEnergy (sphereBenergyFlow d A₀ t) ≤
      Real.log (1 / eigNormSqSum A₀) / (8 * t) := by
  have hs0_pos : 0 < eigNormSqSum A₀ := (eigNormSqSum_pos_iff_not_isNilpotent A₀).mpr hnnil
  have hst_le : eigNormSqSum (sphereBenergyFlow d A₀ t) ≤ 1 := by
    have h1 := eigNormSqSum_le_norm_sq (sphereBenergyFlow d A₀ t)
    rwa [mem_unitSphereMatrices_iff.mp (sphereBenergyFlow_mem_unitSphereMatrices hA₀ ht.le),
      one_pow] at h1
  have hcont_B : ContinuousOn
      (fun τ ↦ unbalancedEnergy (sphereBenergyFlow d A₀ τ)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.le]
    exact ((contDiff_unbalancedEnergy d).continuous.continuousOn.comp
      (continuousOn_sphereBenergyFlow A₀) (mapsTo_univ _ _)).mono Icc_subset_Ici_self
  have hint_ge : t * unbalancedEnergy (sphereBenergyFlow d A₀ t) ≤
      ∫ τ in (0 : ℝ)..t, unbalancedEnergy (sphereBenergyFlow d A₀ τ) := by
    simpa [smul_eq_mul] using intervalIntegral.integral_mono_on (μ := volume) ht.le
      intervalIntegrable_const hcont_B.intervalIntegrable fun τ hτ ↦
        unbalancedEnergy_sphereBenergyFlow_le hA₀ hτ.1 hτ.2
  have hexp_le : Real.exp (8 * (t * unbalancedEnergy (sphereBenergyFlow d A₀ t))) ≤
      1 / eigNormSqSum A₀ := by
    refine (le_div_iff₀ hs0_pos).mpr ?_
    calc Real.exp (8 * (t * unbalancedEnergy (sphereBenergyFlow d A₀ t))) * eigNormSqSum A₀
        ≤ Real.exp (8 * ∫ τ in (0 : ℝ)..t, unbalancedEnergy (sphereBenergyFlow d A₀ τ)) *
            eigNormSqSum A₀ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hs0_pos.le
      _ = eigNormSqSum (sphereBenergyFlow d A₀ t) :=
          (eigNormSqSum_sphereBenergyFlow hA₀ ht.le).symm
      _ ≤ 1 := hst_le
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  exact (le_div_iff₀ (by positivity : 0 < 8 * t)).mpr (by linarith)

private lemma dist_sphereBenergyFlow_le_of_pos_energy {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hBt : unbalancedEnergy (sphereBenergyFlow d A₀ t) ≤ benergyLojasiewiczConst d ^ 4 / 1024)
    (hBs_pos : 0 < unbalancedEnergy (sphereBenergyFlow d A₀ s)) :
    dist (sphereBenergyFlow d A₀ s) (sphereBenergyFlow d A₀ t) ≤
      (4 * Real.sqrt 2 / benergyLojasiewiczConst d) *
        unbalancedEnergy (sphereBenergyFlow d A₀ t) ^ (1 / 4 : ℝ) -
      (4 * Real.sqrt 2 / benergyLojasiewiczConst d) *
        unbalancedEnergy (sphereBenergyFlow d A₀ s) ^ (1 / 4 : ℝ) := by
  set γ := sphereBenergyFlow d A₀
  set c := benergyLojasiewiczConst d
  set cs := c / Real.sqrt 2
  have hc_pos : 0 < c := benergyLojasiewiczConst_pos d
  have hcs_pos : 0 < cs := div_pos hc_pos (Real.sqrt_pos.mpr (by norm_num))
  have hcoef : 4 * Real.sqrt 2 / c = 4 / cs := by dsimp [cs]; rw [div_div_eq_mul_div, mul_comm 4]
  let Ψ : ℝ → ℝ := fun τ ↦ (4 / cs) * unbalancedEnergy (γ τ) ^ (1 / 4 : ℝ)
  let Ψ' : ℝ → ℝ :=
    fun τ ↦ -(1 / cs) * unbalancedEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖riemGradBenergy (γ τ)‖ ^ 2
  have hB_pos_on : ∀ τ ∈ Icc t s, 0 < unbalancedEnergy (γ τ) := fun τ hτ ↦
    hBs_pos.trans_le (unbalancedEnergy_sphereBenergyFlow_le hA₀ (ht.trans hτ.1) hτ.2)
  have hΨ_deriv : ∀ τ ∈ uIcc t s, HasDerivAt Ψ (Ψ' τ) τ := fun τ hτ ↦ by
    rw [uIcc_of_le hts] at hτ
    have hf_pos := hB_pos_on τ hτ
    refine (((hasDerivAt_unbalancedEnergy_sphereBenergyFlow hA₀ (ht.trans hτ.1)).rpow_const
      (Or.inl hf_pos.ne')).const_mul (4 / cs)).congr_deriv ?_
    dsimp only [Ψ']; rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]; ring
  have hsub_Ici : uIcc t s ⊆ Ici 0 := fun τ hτ ↦ ht.trans ((uIcc_of_le hts).symm ▸ hτ).1
  have hcont_flow : ContinuousOn γ (Ici 0) := continuousOn_sphereBenergyFlow A₀
  have hcont_grad : Continuous (riemGradBenergy (d := d)) := (contDiff_riemGradBenergy d).continuous
  have hΨ'_cont : ContinuousOn (fun τ ↦ -Ψ' τ) (uIcc t s) := by
    have hB_cont : ContinuousOn (fun τ ↦ unbalancedEnergy (γ τ)) (uIcc t s) :=
      (contDiff_unbalancedEnergy d).continuous.continuousOn.comp (hcont_flow.mono hsub_Ici)
        (mapsTo_univ _ _)
    have hrpow_cont : ContinuousOn (fun τ ↦ unbalancedEnergy (γ τ) ^ (-3 / 4 : ℝ)) (uIcc t s) :=
      hB_cont.rpow_const fun τ hτ ↦ Or.inl (hB_pos_on τ ((uIcc_of_le hts).symm ▸ hτ)).ne'
    exact ((continuousOn_const.mul hrpow_cont).mul
      ((hcont_grad.norm.pow 2).continuousOn.comp (hcont_flow.mono hsub_Ici)
        (mapsTo_univ _ _))).neg
  have hgrad_le : ∀ τ ∈ Icc t s, ‖riemGradBenergy (γ τ)‖ ≤ -Ψ' τ := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := ht.trans hτ.1
    have hf_pos := hB_pos_on τ hτ
    have hloj := lojasiewicz_restrictedUnbalancedEnergy
      (sphereBenergyFlow_mem_unitSphereMatrices hA₀ hτ0)
      ((unbalancedEnergy_sphereBenergyFlow_le hA₀ ht hτ.1).trans hBt)
    have hmul1 := mul_le_mul_of_nonneg_left hloj
      (mul_nonneg (one_div_nonneg.mpr hcs_pos.le) (Real.rpow_nonneg hf_pos.le (-3 / 4 : ℝ)))
    have hcancel : (1 / cs) * unbalancedEnergy (γ τ) ^ (-3 / 4 : ℝ) *
        (cs * unbalancedEnergy (γ τ) ^ (3 / 4 : ℝ)) = 1 := by
      calc (1 / cs) * unbalancedEnergy (γ τ) ^ (-3 / 4 : ℝ) *
            (cs * unbalancedEnergy (γ τ) ^ (3 / 4 : ℝ))
          = ((1 / cs) * cs) *
              (unbalancedEnergy (γ τ) ^ (-3 / 4 : ℝ) * unbalancedEnergy (γ τ) ^ (3 / 4 : ℝ)) := by
            ring
        _ = 1 * 1 := by rw [one_div_mul_cancel hcs_pos.ne', ← Real.rpow_add hf_pos]; norm_num
        _ = 1 := one_mul 1
    rw [hcancel] at hmul1
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (riemGradBenergy (γ τ)))
    dsimp only [Ψ']
    linarith [show 1 * ‖riemGradBenergy (γ τ)‖ = ‖riemGradBenergy (γ τ)‖ from one_mul _,
      show (1 / cs) * unbalancedEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖riemGradBenergy (γ τ)‖ *
        ‖riemGradBenergy (γ τ)‖ =
        -(-(1 / cs) * unbalancedEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖riemGradBenergy (γ τ)‖ ^ 2) by ring]
  have hcont_v : ContinuousOn (fun τ ↦ -riemGradBenergy (γ τ)) (uIcc t s) :=
    hcont_grad.neg.continuousOn.comp (hcont_flow.mono hsub_Ici) (mapsTo_univ _ _)
  have hFTC_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_sphereBenergyFlow hA₀ (hsub_Ici hτ)) hcont_v.intervalIntegrable
  have hcont_n : ContinuousOn (fun τ ↦ ‖riemGradBenergy (γ τ)‖) (uIcc t s) :=
    hcont_grad.norm.continuousOn.comp (hcont_flow.mono hsub_Ici) (mapsTo_univ _ _)
  have hFTC_Ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ (hΨ_deriv τ hτ).neg) hΨ'_cont.intervalIntegrable
  rw [dist_eq_norm, hcoef]
  calc ‖γ s - γ t‖
      = ‖∫ τ in t..s, (-riemGradBenergy (γ τ))‖ := by rw [hFTC_γ]
    _ ≤ ∫ τ in t..s, ‖riemGradBenergy (γ τ)‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hts
          (Eventually.of_forall fun τ _ ↦ by rw [norm_neg]) hcont_n.intervalIntegrable
    _ ≤ ∫ τ in t..s, (-Ψ' τ) :=
        intervalIntegral.integral_mono_on hts hcont_n.intervalIntegrable
          hΨ'_cont.intervalIntegrable fun τ hτ ↦ hgrad_le τ hτ
    _ = -Ψ s - -Ψ t := hFTC_Ψ
    _ = Ψ t - Ψ s := by ring

private lemma dist_sphereBenergyFlow_le_of_unbalancedEnergy_le {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitSphereMatrices d) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s)
    (hBt : unbalancedEnergy (sphereBenergyFlow d A₀ t) ≤ benergyLojasiewiczConst d ^ 4 / 1024) :
    dist (sphereBenergyFlow d A₀ s) (sphereBenergyFlow d A₀ t) ≤
      (4 * Real.sqrt 2 / benergyLojasiewiczConst d) *
        unbalancedEnergy (sphereBenergyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  set γ := sphereBenergyFlow d A₀
  set C := 4 * Real.sqrt 2 / benergyLojasiewiczConst d
  have hC_pos : 0 < C := div_pos (by positivity) (benergyLojasiewiczConst_pos d)
  rcases eq_or_lt_of_le (unbalancedEnergy_nonneg (γ s)) with hBs0 | hBs_pos
  · let Z : Set ℝ := {τ ∈ Icc t s | unbalancedEnergy (γ τ) = 0}
    have hZ_ne : Z.Nonempty := ⟨s, ⟨hts, le_rfl⟩, hBs0.symm⟩
    have hZ_bdd : BddBelow Z := ⟨t, fun _ hτ ↦ hτ.1.1⟩
    set τstar := sInf Z
    have ht_le_τ : t ≤ τstar := le_csInf hZ_ne fun _ hτ ↦ hτ.1.1
    have hτ_le_s : τstar ≤ s := csInf_le hZ_bdd ⟨⟨hts, le_rfl⟩, hBs0.symm⟩
    have hτ0 : 0 ≤ τstar := ht.trans ht_le_τ
    have hB_τstar : unbalancedEnergy (γ τstar) = 0 := by
      rcases eq_or_lt_of_le hτ_le_s with h_eq | hτ_lt_s
      · rw [h_eq]; exact hBs0.symm
      · have hB_Ioo : ∀ r ∈ Ioo τstar s, unbalancedEnergy (γ r) = 0 := fun r hr ↦ by
          obtain ⟨z, hzZ, hzr⟩ := exists_lt_of_csInf_lt hZ_ne hr.1
          have hle := unbalancedEnergy_sphereBenergyFlow_le hA₀ (ht.trans hzZ.1.1) hzr.le
          rw [hzZ.2] at hle
          exact le_antisymm hle (unbalancedEnergy_nonneg _)
        have hcont_B : ContinuousWithinAt (fun r ↦ unbalancedEnergy (γ r)) (Ici 0) τstar :=
          (contDiff_unbalancedEnergy d).continuous.continuousWithinAt.comp
            (continuousOn_sphereBenergyFlow A₀ τstar hτ0) (mapsTo_univ _ _)
        have hlim1 : Tendsto (fun r ↦ unbalancedEnergy (γ r)) (𝓝[>] τstar)
            (𝓝 (unbalancedEnergy (γ τstar))) :=
          hcont_B.mono_left (nhdsWithin_mono τstar fun r (hr : τstar < r) ↦ hτ0.trans hr.le)
        have hlim0 : Tendsto (fun r ↦ unbalancedEnergy (γ r)) (𝓝[>] τstar) (𝓝 0) :=
          tendsto_const_nhds.congr'
            (Eventually.mono (Ioo_mem_nhdsGT hτ_lt_s) fun r hr ↦ (hB_Ioo r hr).symm)
        exact tendsto_nhds_unique hlim1 hlim0
    have hbal : γ τstar ∈ unitBalancedMatrices d :=
      ⟨sphereBenergyFlow_mem_unitSphereMatrices hA₀ hτ0, hB_τstar⟩
    have hγs_eq : γ s = γ τstar := by
      have hs_eq : s = τstar + (s - τstar) := by ring
      dsimp only [γ]
      rw [hs_eq, sphereBenergyFlow_add hA₀ hτ0 (sub_nonneg.mpr hτ_le_s),
        sphereBenergyFlow_eq_self_of_mem_unitBalancedMatrices hbal (sub_nonneg.mpr hτ_le_s)]
    rw [hγs_eq]
    rcases eq_or_lt_of_le ht_le_τ with ht_eq | ht_lt_τ
    · rw [← ht_eq, dist_self]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (unbalancedEnergy_nonneg _) _)
    · have hbd_Ioo : ∀ r ∈ Ioo t τstar,
          dist (frobEuclideanCLE d (γ r)) (frobEuclideanCLE d (γ t)) ≤
            C * unbalancedEnergy (γ t) ^ (1 / 4 : ℝ) := fun r hr ↦ by
        have hr_nZ : r ∉ Z := fun hrZ ↦ not_le_of_gt hr.2 (csInf_le hZ_bdd hrZ)
        have hBr_ne : unbalancedEnergy (γ r) ≠ 0 := fun h0 ↦
          hr_nZ ⟨⟨hr.1.le, hr.2.le.trans hτ_le_s⟩, h0⟩
        have hBr_pos : 0 < unbalancedEnergy (γ r) :=
          lt_of_le_of_ne (unbalancedEnergy_nonneg _) (Ne.symm hBr_ne)
        rw [dist_frobEuclideanCLE]
        have h1 := dist_sphereBenergyFlow_le_of_pos_energy hA₀ ht hr.1.le hBt hBr_pos
        linarith [mul_nonneg hC_pos.le (Real.rpow_nonneg hBr_pos.le (1 / 4 : ℝ))]
      have hcont_E : ContinuousWithinAt (fun r ↦ frobEuclideanCLE d (γ r)) (Ici 0) τstar :=
        (frobEuclideanCLE d).continuous.continuousWithinAt.comp
          (continuousOn_sphereBenergyFlow A₀ τstar hτ0) (mapsTo_univ _ _)
      have hlim_lt : Tendsto (fun r ↦ frobEuclideanCLE d (γ r)) (𝓝[<] τstar)
          (𝓝 (frobEuclideanCLE d (γ τstar))) :=
        hcont_E.mono_left (nhdsWithin_le_of_mem
          (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_lt_τ) fun r hr ↦ ht.trans hr.1.le))
      rw [← dist_frobEuclideanCLE]
      exact le_of_tendsto (hlim_lt.dist tendsto_const_nhds)
        (Eventually.mono (Ioo_mem_nhdsLT ht_lt_τ) hbd_Ioo)
  · have h1 := dist_sphereBenergyFlow_le_of_pos_energy hA₀ ht hts hBt hBs_pos
    linarith [mul_nonneg hC_pos.le (Real.rpow_nonneg hBs_pos.le (1 / 4 : ℝ))]

/-- Asymptotic limit $A_\infty = \lim_{t \to \infty} \overline{\Phi}_{\mathrm{B}}(A_0, t)$ of the
unit-sphere negative gradient flow (defaulting to $A_0$ if the limit does not exist). -/
def sphereBenergyFlowLimit (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if h : ∃ A_inf, Tendsto (sphereBenergyFlow d A₀) atTop (𝓝 A_inf) then
    Classical.choose h
  else A₀

private lemma tendsto_sphereBenergyFlow_of_unbalancedEnergy_le {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitSphereMatrices d) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hBt₀ : unbalancedEnergy (sphereBenergyFlow d A₀ t₀) ≤ benergyLojasiewiczConst d ^ 4 / 1024) :
    Tendsto (sphereBenergyFlow d A₀) atTop (𝓝 (sphereBenergyFlowLimit d A₀)) := by
  classical
  suffices hex : ∃ A_inf, Tendsto (sphereBenergyFlow d A₀) atTop (𝓝 A_inf) by
    dsimp only [sphereBenergyFlowLimit]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  set γ := sphereBenergyFlow d A₀
  by_cases hex0 : ∃ t₁ : ℝ, t₀ ≤ t₁ ∧ unbalancedEnergy (γ t₁) = 0
  · obtain ⟨t₁, ht₁, hB0⟩ := hex0
    have ht₁0 : 0 ≤ t₁ := ht₀.trans ht₁
    have hbal : γ t₁ ∈ unitBalancedMatrices d :=
      ⟨sphereBenergyFlow_mem_unitSphereMatrices hA₀ ht₁0, hB0⟩
    refine ⟨γ t₁, tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨t₁, fun t ht ↦ ?_⟩)⟩
    have ht_eq : t = t₁ + (t - t₁) := by ring
    dsimp only [γ]
    rw [ht_eq, sphereBenergyFlow_add hA₀ ht₁0 (sub_nonneg.mpr ht),
      sphereBenergyFlow_eq_self_of_mem_unitBalancedMatrices hbal (sub_nonneg.mpr ht)]
  · have hpos : ∀ t : ℝ, t₀ ≤ t → 0 < unbalancedEnergy (γ t) := fun t ht ↦
      lt_of_le_of_ne (unbalancedEnergy_nonneg _) fun h0 ↦ hex0 ⟨t, ht, h0.symm⟩
    set C := 4 * Real.sqrt 2 / benergyLojasiewiczConst d
    have hC_pos : 0 < C := div_pos (by positivity) (benergyLojasiewiczConst_pos d)
    let Ψ : ℝ → ℝ := fun t ↦ C * unbalancedEnergy (γ t) ^ (1 / 4 : ℝ)
    have hbdd : BddBelow (Ψ '' Ici t₀) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (unbalancedEnergy_nonneg _) _)
    have hne_set : (Ψ '' Ici t₀).Nonempty := ⟨Ψ t₀, t₀, le_rfl, rfl⟩
    set L := sInf (Ψ '' Ici t₀)
    let γE : ℝ → EuclideanSpace ℂ (Fin d × Fin d) := fun t ↦ frobEuclideanCLE d (γ t)
    have hca : Cauchy (Filter.map γE atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε ↦ ?_⟩
      have hexT : ∃ T : ℝ, t₀ ≤ T ∧ Ψ T < L + ε / 2 := by
        by_contra hall; push Not at hall
        have hleL : L + ε / 2 ≤ L := le_csInf hne_set (by rintro _ ⟨t, ht, rfl⟩; exact hall t ht)
        linarith
      obtain ⟨T, hT0, hΨT⟩ := hexT
      refine ⟨γE '' Ici T, image_mem_map (mem_atTop T), ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      have hBT : unbalancedEnergy (γ T) ≤ benergyLojasiewiczConst d ^ 4 / 1024 :=
        (unbalancedEnergy_sphereBenergyFlow_le hA₀ ht₀ hT0).trans hBt₀
      have hbound : ∀ t : ℝ, T ≤ t → dist (γE t) (γE T) < ε / 2 := fun t ht ↦ by
        have hL_le : L ≤ Ψ t := csInf_le hbdd ⟨t, hT0.trans ht, rfl⟩
        rw [dist_frobEuclideanCLE]
        have hd := dist_sphereBenergyFlow_le_of_pos_energy hA₀ (ht₀.trans hT0) ht hBT
          (hpos t (hT0.trans ht))
        linarith
      calc dist (γE t₁) (γE t₂)
          ≤ dist (γE t₁) (γE T) + dist (γE t₂) (γE T) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hbound t₁ ht₁) (hbound t₂ ht₂)
        _ = ε := add_halves ε
    obtain ⟨v_inf, hv_inf⟩ := cauchy_map_iff_exists_tendsto.mp hca
    refine ⟨(frobEuclideanCLE d).symm v_inf, ?_⟩
    have hsymm := ((frobEuclideanCLE d).symm.continuous.tendsto v_inf).comp hv_inf
    simpa [γE, Function.comp_def] using hsymm

/-- Tail distance bound from any time $t \ge 0$ in the spherical Łojasiewicz regime
$B(A_t) \le c_d^4 / 1024$. -/
theorem dist_sphereBenergyFlow_sphereBenergyFlowLimit_le_of_unbalancedEnergy_le {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t)
    (hBt : unbalancedEnergy (sphereBenergyFlow d A₀ t) ≤ benergyLojasiewiczConst d ^ 4 / 1024) :
    dist (sphereBenergyFlow d A₀ t) (sphereBenergyFlowLimit d A₀) ≤
      (4 * Real.sqrt 2 / benergyLojasiewiczConst d) *
        unbalancedEnergy (sphereBenergyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  have hlim := tendsto_sphereBenergyFlow_of_unbalancedEnergy_le hA₀ ht hBt
  have hlimE : Tendsto (fun s ↦ frobEuclideanCLE d (sphereBenergyFlow d A₀ s)) atTop
      (𝓝 (frobEuclideanCLE d (sphereBenergyFlowLimit d A₀))) :=
    ((frobEuclideanCLE d).continuous.tendsto _).comp hlim
  rw [← dist_frobEuclideanCLE]
  refine le_of_tendsto (tendsto_const_nhds.dist hlimE)
    (Eventually.mono (mem_atTop t) fun s hts ↦ ?_)
  rw [dist_comm, dist_frobEuclideanCLE]
  exact dist_sphereBenergyFlow_le_of_unbalancedEnergy_le hA₀ ht hts hBt

/-- Explicit threshold time $T_0(A_0) = \max\bigl(1, \frac{128 \log(1 / s(A_0))}{c_d^4}\bigr)$
beyond which a non-nilpotent unit-norm trajectory enters $\{B \le c_d^4 / 1024\}$. -/
def sphereFlowLojasiewiczTime (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  max 1 (128 * Real.log (1 / eigNormSqSum A₀) / benergyLojasiewiczConst d ^ 4)

private lemma unbalancedEnergy_le_threshold_of_ge_lojasiewiczTime {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitSphereMatrices d)
    (hnnil : ¬ IsNilpotent A₀) {t : ℝ} (ht : sphereFlowLojasiewiczTime d A₀ ≤ t) :
    unbalancedEnergy (sphereBenergyFlow d A₀ t) ≤ benergyLojasiewiczConst d ^ 4 / 1024 := by
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hc4_pos : 0 < benergyLojasiewiczConst d ^ 4 := pow_pos (benergyLojasiewiczConst_pos d) 4
  have hdiv : 128 * Real.log (1 / eigNormSqSum A₀) / benergyLojasiewiczConst d ^ 4 ≤ t :=
    (le_max_right _ _).trans ht
  have hmul : 128 * Real.log (1 / eigNormSqSum A₀) ≤ t * benergyLojasiewiczConst d ^ 4 :=
    (div_le_iff₀ hc4_pos).mp hdiv
  have hbound : Real.log (1 / eigNormSqSum A₀) / (8 * t) ≤
      benergyLojasiewiczConst d ^ 4 / 1024 := by
    rw [div_le_div_iff₀ (by positivity : 0 < 8 * t) (by norm_num : (0 : ℝ) < 1024)]
    linarith
  exact (unbalancedEnergy_sphereBenergyFlow_le_log_div hA₀ hnnil ht_pos).trans hbound

/-- For any non-nilpotent $A_0 \in \mathcal{U}_d$, `sphereBenergyFlow d A₀ t` converges to
`sphereBenergyFlowLimit d A₀` as $t \to \infty$ (`thm:torus constrained gradient flow`). -/
theorem tendsto_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) :
    Tendsto (sphereBenergyFlow d A₀) atTop (𝓝 (sphereBenergyFlowLimit d A₀)) := by
  let T₀ := sphereFlowLojasiewiczTime d A₀
  have hT₀_nn : 0 ≤ T₀ := zero_le_one.trans (le_max_left _ _)
  exact tendsto_sphereBenergyFlow_of_unbalancedEnergy_le hA₀ hT₀_nn
    (unbalancedEnergy_le_threshold_of_ge_lojasiewiczTime hA₀ hnnil le_rfl)

/-- Explicit tail distance bound for non-nilpotent $A_0 \in \mathcal{U}_d$ at all
$t \ge \mathrm{sphereFlowLojasiewiczTime}\;d\;A_0$. -/
theorem dist_sphereBenergyFlow_sphereBenergyFlowLimit_le {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) {t : ℝ}
    (ht : sphereFlowLojasiewiczTime d A₀ ≤ t) :
    dist (sphereBenergyFlow d A₀ t) (sphereBenergyFlowLimit d A₀) ≤
      (4 * Real.sqrt 2 / benergyLojasiewiczConst d) *
        unbalancedEnergy (sphereBenergyFlow d A₀ t) ^ (1 / 4 : ℝ) :=
  dist_sphereBenergyFlow_sphereBenergyFlowLimit_le_of_unbalancedEnergy_le hA₀
    ((zero_le_one.trans (le_max_left _ _)).trans ht)
    (unbalancedEnergy_le_threshold_of_ge_lojasiewiczTime hA₀ hnnil ht)

/-- Every unit-norm balanced matrix is fixed by `sphereBenergyFlowLimit`. -/
theorem sphereBenergyFlowLimit_eq_self_of_mem_unitBalancedMatrices {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitBalancedMatrices d) :
    sphereBenergyFlowLimit d A₀ = A₀ := by
  have hB0 :
      unbalancedEnergy (sphereBenergyFlow d A₀ 0) ≤ benergyLojasiewiczConst d ^ 4 / 1024 := by
    rw [sphereBenergyFlow_zero, hA₀.2]; positivity
  have hlim := tendsto_sphereBenergyFlow_of_unbalancedEnergy_le hA₀.1 le_rfl hB0
  have hconst : Tendsto (sphereBenergyFlow d A₀) atTop (𝓝 A₀) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨0, fun t ht ↦ (sphereBenergyFlow_eq_self_of_mem_unitBalancedMatrices hA₀ ht).symm⟩)
  exact tendsto_nhds_unique hlim hconst

/-- Non-nilpotency of the asymptotic limit $A_\infty$ for non-nilpotent $A_0 \in \mathcal{U}_d$
(`prop:torus non-nilpotency`, `main.tex:855-857`). -/
theorem not_isNilpotent_sphereBenergyFlowLimit {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) :
    ¬ IsNilpotent (sphereBenergyFlowLimit d A₀) := by
  have hs0_pos : 0 < eigNormSqSum A₀ := (eigNormSqSum_pos_iff_not_isNilpotent A₀).mpr hnnil
  have hs_lim : Tendsto (fun t ↦ eigNormSqSum (sphereBenergyFlow d A₀ t)) atTop
      (𝓝 (eigNormSqSum (sphereBenergyFlowLimit d A₀))) :=
    ((continuous_eigNormSqSum d).tendsto _).comp (tendsto_sphereBenergyFlow hA₀ hnnil)
  have hge : eigNormSqSum A₀ ≤ eigNormSqSum (sphereBenergyFlowLimit d A₀) :=
    ge_of_tendsto hs_lim
      (eventually_atTop.mpr ⟨0, fun _ ht ↦ eigNormSqSum_le_eigNormSqSum_sphereBenergyFlow hA₀ ht⟩)
  exact (eigNormSqSum_pos_iff_not_isNilpotent _).mp (hs0_pos.trans_le hge)

/-- The limit $A_\infty$ for non-nilpotent $A_0 \in \mathcal{U}_d$ lies in
$\mathcal{U}\mathcal{B}_d$ (`thm:torus constrained gradient flow`). -/
theorem sphereBenergyFlowLimit_mem_unitBalancedMatrices {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) :
    sphereBenergyFlowLimit d A₀ ∈ unitBalancedMatrices d := by
  set A_inf := sphereBenergyFlowLimit d A₀
  have hlim := tendsto_sphereBenergyFlow hA₀ hnnil
  have hunit : A_inf ∈ unitSphereMatrices d :=
    (isClosed_unitSphereMatrices d).mem_of_tendsto hlim
      (eventually_atTop.mpr ⟨0, fun _ ht ↦ sphereBenergyFlow_mem_unitSphereMatrices hA₀ ht⟩)
  have hcrit : riemGradBenergy A_inf = 0 := by
    by_contra hne
    set ε := ‖riemGradBenergy A_inf‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr hne)
    have hcont_g : Continuous (riemGradBenergy (d := d)) := (contDiff_riemGradBenergy d).continuous
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (((hcont_g.norm.tendsto A_inf).comp hlim).eventually
        (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hne))))
    set T := max T₀ 0
    let N : ℝ := (unbalancedEnergy (sphereBenergyFlow d A₀ T) + 1) / ε ^ 2
    have hN_pos : 0 < N := div_pos
      (add_pos_of_nonneg_of_pos (unbalancedEnergy_nonneg _) zero_lt_one) (sq_pos_of_pos hε)
    have hsub : uIcc T (T + N) ⊆ Ici 0 := fun τ hτ ↦ by
      rw [uIcc_of_le (by linarith : T ≤ T + N)] at hτ
      exact (le_max_right T₀ 0).trans hτ.1
    have hcont_int : ContinuousOn
        (fun τ ↦ -‖riemGradBenergy (sphereBenergyFlow d A₀ τ)‖ ^ 2) (uIcc T (T + N)) :=
      (hcont_g.norm.pow 2).neg.continuousOn.comp
        ((continuousOn_sphereBenergyFlow A₀).mono hsub) (mapsTo_univ _ _)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hasDerivAt_unbalancedEnergy_sphereBenergyFlow hA₀ (hsub hτ))
      hcont_int.intervalIntegrable
    have hbound : ∫ τ in T..(T + N), (-‖riemGradBenergy (sphereBenergyFlow d A₀ τ)‖ ^ 2) ≤
        ∫ _τ in T..(T + N), (-ε ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) hcont_int.intervalIntegrable
        intervalIntegrable_const fun τ hτ ↦ by
          have hgeε : ε ≤ ‖riemGradBenergy (sphereBenergyFlow d A₀ τ)‖ :=
            (hT₀ τ ((le_max_left _ _).trans hτ.1)).le
          linarith [sq_le_sq' (by linarith) hgeε]
    rw [intervalIntegral.integral_const, smul_eq_mul, show T + N - T = N by ring, hFTC] at hbound
    have hN_mul : N * (-ε ^ 2) = -(unbalancedEnergy (sphereBenergyFlow d A₀ T) + 1) := by
      dsimp [N]; field_simp [hε.ne']
    linarith [unbalancedEnergy_nonneg (sphereBenergyFlow d A₀ (T + N))]
  refine ⟨hunit, ?_⟩
  by_contra hnbal
  exact not_isNilpotent_sphereBenergyFlowLimit hA₀ hnnil
    (isNilpotent_of_riemGradBenergy_eq_zero hcrit hnbal)

/-- Zero entries of $A_0$ remain zero in `sphereBenergyFlowLimit d A₀`. -/
theorem sphereBenergyFlowLimit_eq_zero_of_eq_zero {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) {i j : Fin d}
    (h0 : A₀ i j = 0) :
    sphereBenergyFlowLimit d A₀ i j = 0 := by
  have hentry : Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i j :=
    (continuous_apply j).comp (continuous_apply i)
  have hlim := (hentry.tendsto _).comp (tendsto_sphereBenergyFlow hA₀ hnnil)
  have hconst : Tendsto (fun t ↦ sphereBenergyFlow d A₀ t i j) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨0, fun t ht ↦ ((sphereBenergyFlow_eq_zero_iff hA₀ ht i j).mpr h0).symm⟩)
  exact tendsto_nhds_unique hlim hconst

/-- Realness is preserved in the limit `sphereBenergyFlowLimit d A₀`. -/
theorem isRealMatrix_sphereBenergyFlowLimit {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) (hreal : IsRealMatrix A₀) :
    IsRealMatrix (sphereBenergyFlowLimit d A₀) := fun i j ↦ by
  have him : Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i j).im :=
    Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))
  have hlim := (him.tendsto _).comp (tendsto_sphereBenergyFlow hA₀ hnnil)
  have hconst : Tendsto (fun t ↦ (sphereBenergyFlow d A₀ t i j).im) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨0, fun t ht ↦ (isRealMatrix_sphereBenergyFlow hA₀ hreal ht i j).symm⟩)
  exact tendsto_nhds_unique hlim hconst

/-- Entrywise nonnegativity is preserved in the limit `sphereBenergyFlowLimit d A₀`. -/
theorem isNonnegMatrix_sphereBenergyFlowLimit {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) (hnn : IsNonnegMatrix A₀) :
    IsNonnegMatrix (sphereBenergyFlowLimit d A₀) := fun i j ↦ by
  refine ⟨isRealMatrix_sphereBenergyFlowLimit hA₀ hnnil hnn.isRealMatrix i j, ?_⟩
  have hre : Continuous fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i j).re :=
    Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))
  exact ge_of_tendsto ((hre.tendsto _).comp (tendsto_sphereBenergyFlow hA₀ hnnil))
    (eventually_atTop.mpr ⟨0, fun t ht ↦ (isNonnegMatrix_sphereBenergyFlow hA₀ hnn ht i j).2⟩)

/-- **Unit-sphere constrained graph-balancing flow (`thm:torus constrained gradient flow`,
`main.tex:808-810`)**: for any non-nilpotent $A_0 \in \mathcal{U}_d$,
$A_\infty = \lim_{t \to \infty} \overline{\Phi}_{\mathrm{B}}(A_0, t)$ exists, lies in
$\mathcal{U}\mathcal{B}_d$, is non-nilpotent, preserves zero entries, and preserves realness and
entrywise nonnegativity. -/
theorem exists_tendsto_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnnil : ¬ IsNilpotent A₀) :
    ∃ A_inf : Matrix (Fin d) (Fin d) ℂ,
      Tendsto (sphereBenergyFlow d A₀) atTop (𝓝 A_inf) ∧
      A_inf ∈ unitBalancedMatrices d ∧
      ¬ IsNilpotent A_inf ∧
      (∀ i j : Fin d, A₀ i j = 0 → A_inf i j = 0) ∧
      (IsRealMatrix A₀ → IsRealMatrix A_inf) ∧
      (IsNonnegMatrix A₀ → IsNonnegMatrix A_inf) :=
  ⟨sphereBenergyFlowLimit d A₀, tendsto_sphereBenergyFlow hA₀ hnnil,
    sphereBenergyFlowLimit_mem_unitBalancedMatrices hA₀ hnnil,
    not_isNilpotent_sphereBenergyFlowLimit hA₀ hnnil,
    fun _ _ h0 ↦ sphereBenergyFlowLimit_eq_zero_of_eq_zero hA₀ hnnil h0,
    isRealMatrix_sphereBenergyFlowLimit hA₀ hnnil,
    isNonnegMatrix_sphereBenergyFlowLimit hA₀ hnnil⟩

end FlowConvergence

/-! ### Nilpotent Balanced Counterexamples and Spherical Strong Deformation Retracts -/

section CounterexamplesAndDeformationRetracts

/-- For $d \ge 2$, $\mathcal{U}\mathcal{B}_d^\mathbb{R}$ contains nilpotent matrices (witnessed by
the $2 \times 2$ block $\frac{1}{2}\begin{bsmallmatrix}1 & 1\\ -1 & -1\end{bsmallmatrix}$). -/
theorem exists_nilpotent_mem_realUnitBalancedMatrices {d : ℕ} (hd : 2 ≤ d) :
    ∃ A ∈ realUnitBalancedMatrices d, IsNilpotent A := by
  let u : Fin d → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 / 2 else if (i : ℕ) = 1 then -1 / 2 else 0
  let v : Fin d → ℝ := fun j ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = 1 then 1 else 0
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ u i * v j
  let f0 : Fin d := ⟨0, by omega⟩
  let f1 : Fin d := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have hsum2 : ∀ g : Fin d → ℝ,
      (∀ k : Fin d, (k : ℕ) ≠ 0 → (k : ℕ) ≠ 1 → g k = 0) → ∑ k : Fin d, g k = g f0 + g f1 := by
    intro g hg
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ f0),
      ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hf01.symm, Finset.mem_univ f1⟩)]
    have h0 : ∑ k ∈ (Finset.univ.erase f0).erase f1, g k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hg k
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h))
        (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h))
    rw [h0, add_zero]
  have hu_sum : ∑ i : Fin d, u i ^ 2 = 1 / 2 := by
    rw [hsum2 _ fun k hk0 hk1 ↦ by simp [u, hk0, hk1]]; simp [u, f0, f1]; norm_num
  have hv_sum : ∑ j : Fin d, v j ^ 2 = 2 := by
    rw [hsum2 _ fun k hk0 hk1 ↦ by simp [v, hk0, hk1]]; simp [v, f0, f1]; norm_num
  have hvu_sum : ∑ k : Fin d, v k * u k = 0 := by
    rw [hsum2 _ fun k hk0 hk1 ↦ by simp [u, v, hk0, hk1]]; simp [u, v, f0, f1]; norm_num
  have hbal : unbalancedEnergy (realToComplexMatrix d R) = 0 := by
    rw [← mem_balancedMatrices_iff, mem_balancedMatrices_iff_forall]
    intro i
    have hrow : ∑ j : Fin d, ‖realToComplexMatrix d R i j‖ ^ 2 = 2 * u i ^ 2 := by
      have h1 :
          ∑ j : Fin d, ‖realToComplexMatrix d R i j‖ ^ 2 = u i ^ 2 * ∑ j : Fin d, v j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [R, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [h1, hv_sum]; ring
    have hcol : ∑ j : Fin d, ‖realToComplexMatrix d R j i‖ ^ 2 = (1 / 2) * v i ^ 2 := by
      have h1 :
          ∑ j : Fin d, ‖realToComplexMatrix d R j i‖ ^ 2 = v i ^ 2 * ∑ j : Fin d, u j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [R, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
      rw [h1, hu_sum]; ring
    rw [hrow, hcol]
    by_cases hi0 : (i : ℕ) = 0 <;> by_cases hi1 : (i : ℕ) = 1 <;>
      simp [u, v, hi0, hi1] <;> norm_num
  have hnorm : ‖R‖ = 1 := by
    rw [← (realToComplexMatrix d).norm_map R]
    have hsq : ‖realToComplexMatrix d R‖ ^ 2 = 1 ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      have h1 : (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (realToComplexMatrix d R i j)) =
          (∑ i : Fin d, u i ^ 2) * ∑ j : Fin d, v j ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [R, Complex.normSq_ofReal, sq]
      rw [h1, hu_sum, hv_sum]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnil : IsNilpotent R := by
    refine ⟨2, ?_⟩
    ext i j
    rw [sq, Matrix.mul_apply, Matrix.zero_apply]
    have h1 : ∑ k : Fin d, R i k * R k j = u i * v j * ∑ k : Fin d, v k * u k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [R]; ring
    rw [h1, hvu_sum, mul_zero]
  exact ⟨R, ⟨hnorm, hbal⟩, hnil⟩

/-- For $d \ge 2$, $\mathcal{U}\mathcal{B}_d$ contains nilpotent matrices. -/
theorem exists_nilpotent_mem_unitBalancedMatrices {d : ℕ} (hd : 2 ≤ d) :
    ∃ A ∈ unitBalancedMatrices d, IsNilpotent A := by
  obtain ⟨R, ⟨hnorm, hbal⟩, hnil⟩ := exists_nilpotent_mem_realUnitBalancedMatrices hd
  exact ⟨realToComplexMatrix d R,
    ⟨by rw [mem_unitSphereMatrices_iff, (realToComplexMatrix d).norm_map]; exact hnorm, hbal⟩,
    (isNilpotent_realToComplexMatrix_iff R).mpr hnil⟩

private lemma exists_gronwall_lip_unitSphere (d : ℕ) :
    ∃ K : NNReal, ∀ ⦃A₁ A₂ : Matrix (Fin d) (Fin d) ℂ⦄,
      A₁ ∈ unitSphereMatrices d → A₂ ∈ unitSphereMatrices d → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        dist (sphereBenergyFlow d A₁ t) (sphereBenergyFlow d A₂ t) ≤
          dist A₁ A₂ * Real.exp ((K : ℝ) * t) := by
  let B : Set (Matrix (Fin d) (Fin d) ℂ) := closedBall 0 1
  have hcd : ContDiffOn ℝ 1 (fun A : Matrix (Fin d) (Fin d) ℂ ↦ -riemGradBenergy A) B :=
    ((contDiff_riemGradBenergy d).neg.of_le (by simp)).contDiffOn
  obtain ⟨K, hK⟩ :=
    hcd.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  refine ⟨K, fun A₁ A₂ hA₁ hA₂ t ht ↦ ?_⟩
  have hmem₁ : ∀ τ ∈ Ico 0 t, sphereBenergyFlow d A₁ τ ∈ B := fun τ hτ ↦ by
    rw [mem_closedBall, dist_zero_right,
      mem_unitSphereMatrices_iff.mp (sphereBenergyFlow_mem_unitSphereMatrices hA₁ hτ.1)]
  have hmem₂ : ∀ τ ∈ Ico 0 t, sphereBenergyFlow d A₂ τ ∈ B := fun τ hτ ↦ by
    rw [mem_closedBall, dist_zero_right,
      mem_unitSphereMatrices_iff.mp (sphereBenergyFlow_mem_unitSphereMatrices hA₂ hτ.1)]
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ A ↦ -riemGradBenergy A) (s := fun _ ↦ B) (K := K) (a := 0) (b := t)
    (δ := dist A₁ A₂) (fun _ _ ↦ hK)
    ((continuousOn_sphereBenergyFlow A₁).mono Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivAt_sphereBenergyFlow hA₁ hτ.1).hasDerivWithinAt) hmem₁
    ((continuousOn_sphereBenergyFlow A₂).mono Icc_subset_Ici_self)
    (fun τ hτ ↦ (hasDerivAt_sphereBenergyFlow hA₂ hτ.1).hasDerivWithinAt) hmem₂
    (by simp only [sphereBenergyFlow_zero]; exact le_rfl) t ⟨ht, le_rfl⟩
  simpa only [sub_zero] using hgron

/-- Joint continuity of `(t, A) ↦ sphereBenergyFlow d A t` on $[0, \infty) \times \mathcal{U}_d$. -/
theorem continuousOn_sphereBenergyFlow_uncurry (d : ℕ) :
    ContinuousOn (fun p : ℝ × Matrix (Fin d) (Fin d) ℂ ↦ sphereBenergyFlow d p.2 p.1)
      (Ici 0 ×ˢ unitSphereMatrices d) := by
  let E := EuclideanSpace ℂ (Fin d × Fin d)
  let SE : Set E := {v | ‖v‖ = 1}
  let FE : ℝ × E → E := fun q ↦
    frobEuclideanCLE d (sphereBenergyFlow d ((frobEuclideanCLE d).symm q.2) q.1)
  suffices hFE : ContinuousOn FE (Ici 0 ×ˢ SE) by
    have hmap : MapsTo (Prod.map (@id ℝ) (frobEuclideanCLE d))
        (Ici 0 ×ˢ unitSphereMatrices d) (Ici 0 ×ˢ SE) := fun ⟨t, A⟩ ⟨ht, hA⟩ ↦
      ⟨ht, by change ‖frobEuclideanCLE d A‖ = 1; rw [norm_frobEuclideanCLE]; exact hA⟩
    have hprod_cont : Continuous (Prod.map (@id ℝ) (frobEuclideanCLE d)) :=
      continuous_id.prodMap (frobEuclideanCLE d).continuous
    have hcomp :
        ContinuousOn ((frobEuclideanCLE d).symm ∘ FE ∘ Prod.map (@id ℝ) (frobEuclideanCLE d))
          (Ici 0 ×ˢ unitSphereMatrices d) :=
      (frobEuclideanCLE d).symm.continuous.comp_continuousOn (hFE.comp hprod_cont.continuousOn hmap)
    exact hcomp.congr fun ⟨t, A⟩ _ ↦ by simp [FE]
  obtain ⟨K, hK⟩ := exists_gronwall_lip_unitSphere d
  rintro ⟨t₀, v₀⟩ ⟨ht₀, hv₀⟩
  have h0_le_t₀ : (0 : ℝ) ≤ t₀ := ht₀
  let A₀ : Matrix (Fin d) (Fin d) ℂ := (frobEuclideanCLE d).symm v₀
  have hA₀ : A₀ ∈ unitSphereMatrices d := by
    rw [mem_unitSphereMatrices_iff, norm_frobEuclideanCLE_symm]; exact hv₀
  have hcont_t : ContinuousWithinAt (fun t ↦ FE (t, v₀)) (Ici 0) t₀ :=
    (frobEuclideanCLE d).continuous.continuousWithinAt.comp
      (continuousOn_sphereBenergyFlow A₀ t₀ h0_le_t₀) (mapsTo_univ _ _)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcont_t (ε / 2) (half_pos hε)
  let M : ℝ := Real.exp ((K : ℝ) * (t₀ + 1))
  have hM_pos : 0 < M := Real.exp_pos _
  refine ⟨min (min δ₁ 1) ((ε / 2) / M),
    lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos (half_pos hε) hM_pos), ?_⟩
  rintro ⟨t, v⟩ ⟨ht, hv⟩ hdist
  have ht_nn : 0 ≤ t := ht
  let A : Matrix (Fin d) (Fin d) ℂ := (frobEuclideanCLE d).symm v
  have hA : A ∈ unitSphereMatrices d := by
    rw [mem_unitSphereMatrices_iff, norm_frobEuclideanCLE_symm]; exact hv
  have hdt_δ₁ : dist t t₀ < δ₁ :=
    (le_max_left _ _).trans_lt ((hdist.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
  have hdt_1 : dist t t₀ < 1 :=
    (le_max_left _ _).trans_lt ((hdist.trans_le (min_le_left _ _)).trans_le (min_le_right _ _))
  have hdv_M : dist A A₀ < (ε / 2) / M := by
    have hdv : dist v v₀ < (ε / 2) / M :=
      (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    rw [← dist_frobEuclideanCLE A A₀]
    simpa only [A, A₀, (frobEuclideanCLE d).apply_symm_apply] using hdv
  have ht_le : t ≤ t₀ + 1 := by rw [Real.dist_eq] at hdt_1; linarith [le_abs_self (t - t₀)]
  have hexp_le : Real.exp ((K : ℝ) * t) ≤ M :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le K.2)
  have h1 : dist (FE (t, v)) (FE (t, v₀)) < ε / 2 := by
    dsimp only [FE]; rw [dist_frobEuclideanCLE]
    calc dist (sphereBenergyFlow d A t) (sphereBenergyFlow d A₀ t)
        ≤ dist A A₀ * Real.exp ((K : ℝ) * t) := hK hA hA₀ ht_nn
      _ ≤ dist A A₀ * M := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
      _ < ((ε / 2) / M) * M := mul_lt_mul_of_pos_right hdv_M hM_pos
      _ = ε / 2 := div_mul_cancel₀ _ hM_pos.ne'
  have h2 : dist (FE (t, v₀)) (FE (t₀, v₀)) < ε / 2 := hδ₁ ht hdt_δ₁
  calc dist (FE (t, v)) (FE (t₀, v₀))
      ≤ dist (FE (t, v)) (FE (t, v₀)) + dist (FE (t, v₀)) (FE (t₀, v₀)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Continuity of `A ↦ sphereBenergyFlow d A t` on `unitSphereMatrices d` for $t \ge 0$. -/
theorem continuous_sphereBenergyFlow_left (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun A : Matrix (Fin d) (Fin d) ℂ ↦ sphereBenergyFlow d A t)
      (unitSphereMatrices d) := fun A hA ↦ by
  have hg : Continuous (fun B : Matrix (Fin d) (Fin d) ℂ ↦ (t, B)) :=
    continuous_const.prodMk continuous_id
  have h1 := (continuousOn_sphereBenergyFlow_uncurry d (t, A) ⟨ht, hA⟩).comp
    hg.continuousWithinAt (fun _ hB ↦ ⟨ht, hB⟩)
  exact h1.congr (fun _ _ ↦ rfl) rfl

/-- Inclusion $\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d \subseteq \mathcal{U}_d \cap
\mathcal{M}_d$. -/
theorem nonNilpotentUnitBalanced_subset_unitSphereNonNilpotent {d : ℕ} :
    unitBalancedMatrices d ∩ nonNilpotentMatrices d ⊆
      unitSphereMatrices d ∩ nonNilpotentMatrices d :=
  fun _ hx ↦ ⟨hx.1.1, hx.2⟩

/-- Compactified spherical balancing flow on $[0, 1] \times (\mathcal{U}_d \cap \mathcal{M}_d)$. -/
def compactifiedSphereBenergyFlow (d : ℕ)
    (p : unitInterval × ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  if (p.1 : ℝ) < 1 then sphereBenergyFlow d p.2.1 ((p.1 : ℝ) / (1 - (p.1 : ℝ)))
  else sphereBenergyFlowLimit d p.2.1

private lemma compactifiedSphereBenergyFlow_def (d : ℕ)
    (p : unitInterval × ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d)) :
    compactifiedSphereBenergyFlow d p =
      if (p.1 : ℝ) < 1 then sphereBenergyFlow d p.2.1 ((p.1 : ℝ) / (1 - (p.1 : ℝ)))
      else sphereBenergyFlowLimit d p.2.1 := by
  rfl

private lemma compactifiedSphereBenergyFlow_zero (d : ℕ)
    (x : ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d)) :
    compactifiedSphereBenergyFlow d (0, x) = x.1 := by
  simp [compactifiedSphereBenergyFlow]

private lemma compactifiedSphereBenergyFlow_one (d : ℕ)
    (x : ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d)) :
    compactifiedSphereBenergyFlow d (1, x) = sphereBenergyFlowLimit d x.1 := by
  simp [compactifiedSphereBenergyFlow]

private lemma compactifiedSphereBenergyFlow_mem (d : ℕ)
    (p : unitInterval × ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d)) :
    compactifiedSphereBenergyFlow d p ∈ unitSphereMatrices d ∩ nonNilpotentMatrices d := by
  rw [compactifiedSphereBenergyFlow_def]
  split_ifs with hs
  · have ht : 0 ≤ (p.1 : ℝ) / (1 - (p.1 : ℝ)) := div_nonneg p.1.2.1 (sub_pos.mpr hs).le
    exact ⟨sphereBenergyFlow_mem_unitSphereMatrices p.2.2.1 ht,
      not_isNilpotent_sphereBenergyFlow p.2.2.1 p.2.2.2 ht⟩
  · exact ⟨(sphereBenergyFlowLimit_mem_unitBalancedMatrices p.2.2.1 p.2.2.2).1,
      not_isNilpotent_sphereBenergyFlowLimit p.2.2.1 p.2.2.2⟩

private lemma compactifiedSphereBenergyFlow_eq_self (d : ℕ) (s : unitInterval)
    {x : ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d)}
    (hx : x.1 ∈ unitBalancedMatrices d) :
    compactifiedSphereBenergyFlow d (s, x) = x.1 := by
  rw [compactifiedSphereBenergyFlow_def]
  split_ifs with hs
  · exact sphereBenergyFlow_eq_self_of_mem_unitBalancedMatrices hx
      (div_nonneg s.2.1 (sub_pos.mpr hs).le)
  · exact sphereBenergyFlowLimit_eq_self_of_mem_unitBalancedMatrices hx

/-- **Joint continuity of `compactifiedSphereBenergyFlow`** on
$[0, 1] \times (\mathcal{U}_d \cap \mathcal{M}_d)$. -/
theorem continuous_compactifiedSphereBenergyFlow (d : ℕ) :
    Continuous (compactifiedSphereBenergyFlow d) := by
  let E := EuclideanSpace ℂ (Fin d × Fin d)
  let SE : Set E := {v | (frobEuclideanCLE d).symm v ∈
    unitSphereMatrices d ∩ nonNilpotentMatrices d}
  let toSE : ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d) → ↥SE :=
    fun x ↦ ⟨frobEuclideanCLE d x.1, by
      change (frobEuclideanCLE d).symm (frobEuclideanCLE d x.1) ∈
        unitSphereMatrices d ∩ nonNilpotentMatrices d
      rw [(frobEuclideanCLE d).symm_apply_apply]; exact x.2⟩
  have htoSE : Continuous toSE :=
    ((frobEuclideanCLE d).continuous.comp continuous_subtype_val).subtype_mk _
  let GE : unitInterval × ↥SE → E := fun q ↦
    frobEuclideanCLE d (compactifiedSphereBenergyFlow d
      (q.1, ⟨(frobEuclideanCLE d).symm q.2.1, q.2.2⟩))
  suffices hGE : Continuous GE by
    have heq : compactifiedSphereBenergyFlow d =
        fun p ↦ (frobEuclideanCLE d).symm (GE (p.1, toSE p.2)) := by
      funext ⟨s, x⟩
      have hx : (⟨(frobEuclideanCLE d).symm (toSE x).1, (toSE x).2⟩ :
          ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d)) = x :=
        Subtype.ext ((frobEuclideanCLE d).symm_apply_apply x.1)
      simp only [GE, hx, ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]
    exact (frobEuclideanCLE d).symm.continuous.comp
      (hGE.comp (continuous_fst.prodMk (htoSE.comp continuous_snd)))
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, v₀⟩
  rcases lt_or_eq_of_le s₀.2.2 with hs₀ | hs₀
  · let U : Set (unitInterval × ↥SE) := {q | (q.1 : ℝ) < 1}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    let g : unitInterval × ↥SE → ℝ × Matrix (Fin d) (Fin d) ℂ :=
      fun q ↦ ((q.1 : ℝ) / (1 - (q.1 : ℝ)), (frobEuclideanCLE d).symm q.2.1)
    have hg_cont : ContinuousOn g U :=
      ((continuous_subtype_val.comp continuous_fst).continuousOn.div
        (continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn)
        fun _ hq ↦ sub_ne_zero.mpr (ne_of_gt hq)).prodMk
        ((frobEuclideanCLE d).symm.continuous.comp
          (continuous_subtype_val.comp continuous_snd)).continuousOn
    have hg_maps : MapsTo g U (Ici 0 ×ˢ unitSphereMatrices d) := fun q hq ↦
      ⟨div_nonneg q.1.2.1 (sub_pos.mpr hq).le, q.2.2.1⟩
    have hcont_U : ContinuousOn GE U :=
      ((frobEuclideanCLE d).continuous.comp_continuousOn
        ((continuousOn_sphereBenergyFlow_uncurry d).comp hg_cont hg_maps)).congr fun q hq ↦ by
          have hq1 : (q.1 : ℝ) < 1 := hq
          dsimp only [GE, g, Function.comp_apply, compactifiedSphereBenergyFlow]
          split_ifs
          rfl
    exact hcont_U.continuousAt (hU_open.mem_nhds hs₀)
  · have hs₀_eq : s₀ = 1 := Subtype.ext hs₀
    subst hs₀_eq
    let A₀ : Matrix (Fin d) (Fin d) ℂ := (frobEuclideanCLE d).symm v₀.1
    have hA₀ : A₀ ∈ unitSphereMatrices d := v₀.2.1
    have hnnil₀ : ¬ IsNilpotent A₀ := v₀.2.2
    rw [Metric.continuousAt_iff]
    intro ε hε
    set c := benergyLojasiewiczConst d
    have hc_pos : 0 < c := benergyLojasiewiczConst_pos d
    set η : ℝ := c ^ 4 / 1024
    have hη_pos : 0 < η := by positivity
    set C : ℝ := 4 * Real.sqrt 2 / c
    have hC_pos : 0 < C := div_pos (by positivity) hc_pos
    let φ : Matrix (Fin d) (Fin d) ℂ → ℝ := fun M ↦ C * unbalancedEnergy M ^ (1 / 4 : ℝ)
    have hB_cont : Continuous (unbalancedEnergy (d := d)) :=
      (contDiff_unbalancedEnergy d).continuous
    have hφ_cont : Continuous φ :=
      continuous_const.mul (hB_cont.rpow_const fun _ ↦ Or.inr (by norm_num))
    have hlim₀ := tendsto_sphereBenergyFlow hA₀ hnnil₀
    have hB_lim₀ : unbalancedEnergy (sphereBenergyFlowLimit d A₀) = 0 :=
      (sphereBenergyFlowLimit_mem_unitBalancedMatrices hA₀ hnnil₀).2
    have hφ_lim₀ : φ (sphereBenergyFlowLimit d A₀) = 0 := by simp [φ, hB_lim₀]
    have hlim_dist : ∀ᶠ t in atTop,
        dist (sphereBenergyFlow d A₀ t) (sphereBenergyFlowLimit d A₀) < ε / 4 :=
      (tendsto_matrix_iff_dist_tendsto_zero.mp hlim₀).eventually (Iio_mem_nhds (by positivity))
    have hlim_B : ∀ᶠ t in atTop, unbalancedEnergy (sphereBenergyFlow d A₀ t) < η := by
      have ht := (hB_cont.tendsto _).comp hlim₀
      rw [hB_lim₀] at ht
      exact ht.eventually (Iio_mem_nhds hη_pos)
    have hlim_φ : ∀ᶠ t in atTop, φ (sphereBenergyFlow d A₀ t) < ε / 4 := by
      have ht := (hφ_cont.tendsto _).comp hlim₀
      rw [hφ_lim₀] at ht
      exact ht.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨T, ⟨⟨hT, hdist_T⟩, hB_T⟩, hφ_T⟩ :=
      ((((eventually_ge_atTop (0 : ℝ)).and hlim_dist).and hlim_B).and hlim_φ).exists
    let flowTE : ↥SE → E := fun v ↦
      frobEuclideanCLE d (sphereBenergyFlow d ((frobEuclideanCLE d).symm v.1) T)
    have hflowT_mat : Continuous fun v : ↥SE ↦
        sphereBenergyFlow d ((frobEuclideanCLE d).symm v.1) T :=
      (continuous_sphereBenergyFlow_left d hT).comp_continuous
        ((frobEuclideanCLE d).symm.continuous.comp continuous_subtype_val) fun v ↦ v.2.1
    have hflowTE_cont : Continuous flowTE := (frobEuclideanCLE d).continuous.comp hflowT_mat
    have hnhds1 : ∀ᶠ v : ↥SE in 𝓝 v₀, dist (flowTE v) (flowTE v₀) < ε / 4 :=
      Metric.tendsto_nhds.mp (hflowTE_cont.tendsto v₀) (ε / 4) (by positivity)
    have hnhds2 : ∀ᶠ v : ↥SE in 𝓝 v₀,
        unbalancedEnergy (sphereBenergyFlow d ((frobEuclideanCLE d).symm v.1) T) < η :=
      ((hB_cont.comp hflowT_mat).tendsto v₀).eventually (Iio_mem_nhds hB_T)
    have hnhds3 : ∀ᶠ v : ↥SE in 𝓝 v₀,
        φ (sphereBenergyFlow d ((frobEuclideanCLE d).symm v.1) T) < ε / 4 :=
      ((hφ_cont.comp hflowT_mat).tendsto v₀).eventually (Iio_mem_nhds hφ_T)
    obtain ⟨δv, hδv_pos, hδv⟩ := Metric.eventually_nhds_iff.mp ((hnhds1.and hnhds2).and hnhds3)
    have hT1_pos : 0 < T + 1 := by linarith
    refine ⟨min (1 / (T + 1)) δv, lt_min (one_div_pos.mpr hT1_pos) hδv_pos, ?_⟩
    rintro ⟨s, v⟩ hdist_q
    have hds : dist s (1 : unitInterval) < 1 / (T + 1) :=
      (le_max_left _ _).trans_lt (hdist_q.trans_le (min_le_left _ _))
    have hdv : dist v v₀ < δv :=
      (le_max_right _ _).trans_lt (hdist_q.trans_le (min_le_right _ _))
    obtain ⟨⟨hAT_A₀T_E, hB_AT⟩, hφ_AT⟩ := hδv hdv
    let A : Matrix (Fin d) (Fin d) ℂ := (frobEuclideanCLE d).symm v.1
    have hA : A ∈ unitSphereMatrices d := v.2.1
    have hAT_A₀T : dist (sphereBenergyFlow d A T) (sphereBenergyFlow d A₀ T) < ε / 4 := by
      rwa [← dist_frobEuclideanCLE]
    have htail_T : dist (sphereBenergyFlowLimit d A) (sphereBenergyFlow d A T) < ε / 4 := by
      rw [dist_comm]
      exact (dist_sphereBenergyFlow_sphereBenergyFlowLimit_le_of_unbalancedEnergy_le hA hT
        hB_AT.le).trans_lt hφ_AT
    dsimp only [GE]
    rw [compactifiedSphereBenergyFlow_one, dist_frobEuclideanCLE,
      compactifiedSphereBenergyFlow_def]
    split_ifs with hs_lt
    · set t : ℝ := (s : ℝ) / (1 - (s : ℝ))
      have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.mpr hs_lt
      have h1s_lt : 1 - (s : ℝ) < 1 / (T + 1) := by
        have hd_real : |(s : ℝ) - 1| < 1 / (T + 1) := by
          change dist (s : ℝ) (1 : ℝ) < 1 / (T + 1) at hds
          rwa [Real.dist_eq] at hds
        rwa [abs_sub_comm, abs_of_pos h1s_pos] at hd_real
      have hT_le_t : T ≤ t := by
        refine (le_div_iff₀ h1s_pos).mpr ?_
        have hmul : (1 - (s : ℝ)) * (T + 1) < 1 := by
          calc (1 - (s : ℝ)) * (T + 1)
              < (1 / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_right h1s_lt hT1_pos
            _ = 1 := one_div_mul_cancel hT1_pos.ne'
        linarith
      have ht_nn : 0 ≤ t := hT.trans hT_le_t
      have hB_At_le : unbalancedEnergy (sphereBenergyFlow d A t) ≤
          unbalancedEnergy (sphereBenergyFlow d A T) :=
        unbalancedEnergy_sphereBenergyFlow_le hA hT hT_le_t
      have htail_t : dist (sphereBenergyFlow d A t) (sphereBenergyFlowLimit d A) < ε / 4 := by
        have hrpow_le : unbalancedEnergy (sphereBenergyFlow d A t) ^ (1 / 4 : ℝ) ≤
            unbalancedEnergy (sphereBenergyFlow d A T) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (unbalancedEnergy_nonneg _) hB_At_le (by norm_num)
        exact (dist_sphereBenergyFlow_sphereBenergyFlowLimit_le_of_unbalancedEnergy_le hA ht_nn
          (hB_At_le.trans hB_AT.le)).trans_lt
          ((mul_le_mul_of_nonneg_left hrpow_le hC_pos.le).trans_lt hφ_AT)
      linarith [dist_triangle (sphereBenergyFlow d A t) (sphereBenergyFlowLimit d A)
          (sphereBenergyFlowLimit d A₀),
        dist_triangle (sphereBenergyFlowLimit d A) (sphereBenergyFlow d A T)
          (sphereBenergyFlowLimit d A₀),
        dist_triangle (sphereBenergyFlow d A T) (sphereBenergyFlow d A₀ T)
          (sphereBenergyFlowLimit d A₀)]
    · linarith [dist_triangle (sphereBenergyFlowLimit d A) (sphereBenergyFlow d A T)
          (sphereBenergyFlowLimit d A₀),
        dist_triangle (sphereBenergyFlow d A T) (sphereBenergyFlow d A₀ T)
          (sphereBenergyFlowLimit d A₀)]

private lemma continuous_sphereBenergyFlowLimit_on_nonNilpotentSphere (d : ℕ) :
    Continuous (fun x : ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d) ↦
      sphereBenergyFlowLimit d x.1) := by
  have heq : (fun x : ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d) ↦
      sphereBenergyFlowLimit d x.1) =
      fun x ↦ compactifiedSphereBenergyFlow d (1, x) :=
    funext fun x ↦ (compactifiedSphereBenergyFlow_one d x).symm
  rw [heq]
  exact (continuous_compactifiedSphereBenergyFlow d).comp (continuous_const.prodMk continuous_id)

/-- **Strong deformation retraction of $\mathcal{U}_d \cap \mathcal{M}_d$ onto
$\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d$** induced by `sphereBenergyFlow`. -/
theorem nonNilpotentUnitBalanced_strongDeformationRetract_unitSphereNonNilpotent (d : ℕ) :
    ∃ r : C(↥(unitSphereMatrices d ∩ nonNilpotentMatrices d),
        ↥(unitBalancedMatrices d ∩ nonNilpotentMatrices d)),
      (∀ x, r (ContinuousMap.inclusion
        nonNilpotentUnitBalanced_subset_unitSphereNonNilpotent x) = x) ∧
      Nonempty (((ContinuousMap.inclusion
        nonNilpotentUnitBalanced_subset_unitSphereNonNilpotent).comp r).HomotopyRel (.id _)
        {x | x.1 ∈ unitBalancedMatrices d ∩ nonNilpotentMatrices d}) := by
  let r : C(↥(unitSphereMatrices d ∩ nonNilpotentMatrices d),
      ↥(unitBalancedMatrices d ∩ nonNilpotentMatrices d)) :=
    ⟨fun x ↦ ⟨sphereBenergyFlowLimit d x.1,
      ⟨sphereBenergyFlowLimit_mem_unitBalancedMatrices x.2.1 x.2.2,
       not_isNilpotent_sphereBenergyFlowLimit x.2.1 x.2.2⟩⟩,
     (continuous_sphereBenergyFlowLimit_on_nonNilpotentSphere d).subtype_mk _⟩
  refine ⟨r, fun x ↦ Subtype.ext
    (sphereBenergyFlowLimit_eq_self_of_mem_unitBalancedMatrices x.2.1), ⟨?_⟩⟩
  refine ContinuousMap.HomotopyRel.symm
    { toFun := fun p ↦ ⟨compactifiedSphereBenergyFlow d p, compactifiedSphereBenergyFlow_mem d p⟩
      continuous_toFun := (continuous_compactifiedSphereBenergyFlow d).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext (compactifiedSphereBenergyFlow_zero d x)
      map_one_left := fun x ↦ Subtype.ext (compactifiedSphereBenergyFlow_one d x)
      prop' := fun s x hx ↦ Subtype.ext (compactifiedSphereBenergyFlow_eq_self d s hx.1) }

/-- **Homotopy equivalence $(\mathcal{U}\mathcal{B}_d \cap \mathcal{M}_d) \simeq_{\mathrm{h}}
(\mathcal{U}_d \cap \mathcal{M}_d)$**. -/
def nonNilpotentUnitBalancedHomotopyEquivUnitSphereNonNilpotent (d : ℕ) :
    ↥(unitBalancedMatrices d ∩ nonNilpotentMatrices d) ≃ₕ
      ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d) :=
  let h := nonNilpotentUnitBalanced_strongDeformationRetract_unitSphereNonNilpotent d
  ContinuousMap.HomotopyEquiv.ofRetraction
    nonNilpotentUnitBalanced_subset_unitSphereNonNilpotent
    (Classical.choose h) (Classical.choose_spec h).1
    (Classical.choice (Classical.choose_spec h).2).toHomotopy

/-- Inclusion $\mathcal{U}\mathcal{B}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R} \subseteq
\mathcal{U}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R}$. -/
theorem realNonNilpotentUnitBalanced_subset_realUnitSphereNonNilpotent {d : ℕ} :
    realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d ⊆
      realUnitSphereMatrices d ∩ realNonNilpotentMatrices d :=
  fun _ hx ↦ ⟨hx.1.1, hx.2⟩

private lemma continuous_realToComplexMatrix_pi (d : ℕ) : Continuous (realToComplexMatrix d) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_map_re_pi (d : ℕ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.map Complex.re) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))

private lemma realToComplex_map_re {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : IsRealMatrix M) :
    realToComplexMatrix d (M.map Complex.re) = M := by
  ext i j
  apply Complex.ext
  · simp
  · simpa using (hM i j).symm

private def realToComplexNonNilpotentSphere (d : ℕ)
    (x : ↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d)) :
    ↥(unitSphereMatrices d ∩ nonNilpotentMatrices d) :=
  ⟨realToComplexMatrix d x.1,
    ⟨by rw [mem_unitSphereMatrices_iff, (realToComplexMatrix d).norm_map]; exact x.2.1,
     fun hnil ↦ x.2.2 ((isNilpotent_realToComplexMatrix_iff x.1).mp hnil)⟩⟩

private lemma continuous_realToComplexNonNilpotentSphere (d : ℕ) :
    Continuous (realToComplexNonNilpotentSphere d) :=
  ((continuous_realToComplexMatrix_pi d).comp continuous_subtype_val).subtype_mk _

private def realCompactifiedSphereBenergyFlow (d : ℕ)
    (p : unitInterval × ↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (compactifiedSphereBenergyFlow d (p.1, realToComplexNonNilpotentSphere d p.2)).map Complex.re

private lemma continuous_realCompactifiedSphereBenergyFlow (d : ℕ) :
    Continuous (realCompactifiedSphereBenergyFlow d) :=
  (continuous_map_re_pi d).comp
    ((continuous_compactifiedSphereBenergyFlow d).comp
      (continuous_fst.prodMk
        ((continuous_realToComplexNonNilpotentSphere d).comp continuous_snd)))

private lemma realToComplex_realCompactifiedSphereBenergyFlow (d : ℕ)
    (p : unitInterval × ↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d)) :
    realToComplexMatrix d (realCompactifiedSphereBenergyFlow d p) =
      compactifiedSphereBenergyFlow d (p.1, realToComplexNonNilpotentSphere d p.2) := by
  refine realToComplex_map_re ?_
  rw [compactifiedSphereBenergyFlow_def]
  split_ifs with hs
  · exact isRealMatrix_sphereBenergyFlow (realToComplexNonNilpotentSphere d p.2).2.1
      (isRealMatrix_realToComplexMatrix p.2.1) (div_nonneg p.1.2.1 (sub_pos.mpr hs).le)
  · exact isRealMatrix_sphereBenergyFlowLimit (realToComplexNonNilpotentSphere d p.2).2.1
      (realToComplexNonNilpotentSphere d p.2).2.2 (isRealMatrix_realToComplexMatrix p.2.1)

/-- **Strong deformation retraction of $\mathcal{U}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R}$
onto $\mathcal{U}\mathcal{B}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R}$**. -/
theorem realNonNilpotentUnitBalanced_strongDeformationRetract_realUnitSphereNonNilpotent (d : ℕ) :
    ∃ r : C(↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d),
        ↥(realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d)),
      (∀ x, r (ContinuousMap.inclusion
        realNonNilpotentUnitBalanced_subset_realUnitSphereNonNilpotent x) = x) ∧
      Nonempty (((ContinuousMap.inclusion
        realNonNilpotentUnitBalanced_subset_realUnitSphereNonNilpotent).comp r).HomotopyRel
        (.id _) {x | x.1 ∈ realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d}) := by
  have hF_mem : ∀ p, realCompactifiedSphereBenergyFlow d p ∈
      realUnitSphereMatrices d ∩ realNonNilpotentMatrices d := fun p ↦ by
    have hmem := compactifiedSphereBenergyFlow_mem d (p.1, realToComplexNonNilpotentSphere d p.2)
    rw [← realToComplex_realCompactifiedSphereBenergyFlow d p] at hmem
    refine ⟨?_, fun hnil ↦ hmem.2 ((isNilpotent_realToComplexMatrix_iff _).mpr hnil)⟩
    rw [mem_realUnitSphereMatrices_iff, ← (realToComplexMatrix d).norm_map]
    exact hmem.1
  have hF1_mem : ∀ x, realCompactifiedSphereBenergyFlow d (1, x) ∈
      realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d := fun x ↦ by
    have hbal := sphereBenergyFlowLimit_mem_unitBalancedMatrices
      (realToComplexNonNilpotentSphere d x).2.1 (realToComplexNonNilpotentSphere d x).2.2
    have h1 := realToComplex_realCompactifiedSphereBenergyFlow d (1, x)
    rw [compactifiedSphereBenergyFlow_one] at h1
    refine ⟨⟨(hF_mem (1, x)).1, ?_⟩, (hF_mem (1, x)).2⟩
    rw [mem_realBalancedMatrices_iff, h1]
    exact hbal.2
  have hF_fix : ∀ (s : unitInterval)
      (x : ↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d)),
      x.1 ∈ realUnitBalancedMatrices d →
        realCompactifiedSphereBenergyFlow d (s, x) = x.1 := fun s x hx ↦ by
    apply (realToComplexMatrix d).injective
    rw [realToComplex_realCompactifiedSphereBenergyFlow d (s, x)]
    exact compactifiedSphereBenergyFlow_eq_self d s
      ⟨(realToComplexNonNilpotentSphere d x).2.1, hx.2⟩
  let r : C(↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d),
      ↥(realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d)) :=
    ⟨fun x ↦ ⟨realCompactifiedSphereBenergyFlow d (1, x), hF1_mem x⟩,
     ((continuous_realCompactifiedSphereBenergyFlow d).comp
       (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, fun x ↦ Subtype.ext (hF_fix 1 _ x.2.1), ⟨?_⟩⟩
  refine ContinuousMap.HomotopyRel.symm
    { toFun := fun p ↦ ⟨realCompactifiedSphereBenergyFlow d p, hF_mem p⟩
      continuous_toFun := (continuous_realCompactifiedSphereBenergyFlow d).subtype_mk _
      map_zero_left := fun x ↦ Subtype.ext ((realToComplexMatrix d).injective (by
        rw [realToComplex_realCompactifiedSphereBenergyFlow d (0, x),
          compactifiedSphereBenergyFlow_zero]; rfl))
      map_one_left := fun _ ↦ rfl
      prop' := fun s x hx ↦ Subtype.ext (hF_fix s x hx.1) }

/-- **Homotopy equivalence $(\mathcal{U}\mathcal{B}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R})
\simeq_{\mathrm{h}} (\mathcal{U}_d^\mathbb{R} \cap \mathcal{M}_d^\mathbb{R})$**. -/
def realNonNilpotentUnitBalancedHomotopyEquivRealUnitSphereNonNilpotent (d : ℕ) :
    ↥(realUnitBalancedMatrices d ∩ realNonNilpotentMatrices d) ≃ₕ
      ↥(realUnitSphereMatrices d ∩ realNonNilpotentMatrices d) :=
  let h := realNonNilpotentUnitBalanced_strongDeformationRetract_realUnitSphereNonNilpotent d
  ContinuousMap.HomotopyEquiv.ofRetraction
    realNonNilpotentUnitBalanced_subset_realUnitSphereNonNilpotent
    (Classical.choose h) (Classical.choose_spec h).1
    (Classical.choice (Classical.choose_spec h).2).toHomotopy

end CounterexamplesAndDeformationRetracts

end Papers.arxiv_2405_06190

end
