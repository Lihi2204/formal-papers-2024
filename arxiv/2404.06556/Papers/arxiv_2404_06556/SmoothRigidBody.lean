module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2404_06556.ClassicalRigidBody
public import Papers.arxiv_2404_06556.Defs
public import Papers.arxiv_2404_06556.LocalEquivalence
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Euler–Poincaré Equations and Smooth Rigid Body Optimal Control (§3.1–3.2)

Formalization of the Euler–Poincaré equivalence for the left-invariant rigid-body Lagrangian
(`RBLag_group.eqn`, `OptDeep_2024m2.tex`, lines 808–820) and
Proposition `srb1` (`\label{rboptcontprob}`, lines 845–895) of Anthony M. Bloch,
Peter E. Crouch, and Tudor S. Ratiu, *Symmetric Discrete Optimal Control and Deep Learning*
(`arXiv:2404.06556`), together with the shared `SO(n)` variational calculus, du Bois–Reymond
orthogonality machinery, and a concrete `SO(2)` joint-hypothesis witness.

## Main declarations

- **Frobenius gradient and matrix exponential derivatives**:
  `frobenius_real_inner_smul_left`, `hasDerivAt_comp_frobenius_gradient`,
  `fderiv_eq_frobenius_inner_gradient`, `hasDerivAt_exp_smul_const_mat`, `hasDerivAt_exp_eps_smul`.
- **Right-multiplicative `SO(n)` variations and `O(ε²)` cost variation**:
  `variedControl`, `variedControl_def`, `variedControl_apply`, `hasDerivAt_varied_state`,
  `hasDerivAt_smoothRigidBodyCost_variation`, `integral_soInner_ibp`,
  `eq_zero_of_orth_smooth_bumps`, `isSkewMatrix_deriv_of_skew`.
- **Euler–Poincaré equivalence on `SO(n)` (eq. `RBLag_group.eqn`, L808–L820)**:
  `rigidBodyGroupLagrangian_mul`, `euler_poincare_rigid_body_iff`.
- **Smooth rigid body optimal control (Proposition `srb1`, L848–L895) and witness**:
  `smooth_rigid_body_optimal_control`, `smooth_rigid_body_optimal_control_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2404_06556

/-! ### 1. Frobenius Gradient, Matrix Exponential, and Variation Helpers -/

section SharedVariationalCalculus

open scoped Matrix.Norms.Frobenius

private lemma frobenius_toModule_eq {n : ℕ} :
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin n) (n := Fin n) (E := ℝ)).toModule =
      Matrix.module := by
  apply Module.ext; funext r A; apply ext_inner_right ℝ; intro B
  exact (@inner_smul_left ℝ (Matrix (Fin n) (Fin n) ℝ) _ _
    Matrix.frobeniusInnerProductSpace A B r).trans
    (Matrix.frobenius_inner_smul_left (𝕜 := ℝ) r A B).symm

/-- Scalar multiplication on the left in the real Frobenius inner product. -/
lemma frobenius_real_inner_smul_left {n : ℕ} (r : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left (𝕜 := ℝ) r A B

/-- Chain rule for `f ∘ g` against the Frobenius `gradient f x`. -/
lemma hasDerivAt_comp_frobenius_gradient {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} {g : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {g' x : Matrix (Fin n) (Fin n) ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g g' 0) (hg0 : g 0 = x) :
    HasDerivAt (fun t ↦ f (g t)) ⟪gradient f x, g'⟫_ℝ 0 := by
  have hcomp : HasDerivAt (f ∘ g) (fderiv ℝ f x g') 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hg0.symm
  refine hcomp.congr_deriv ?_
  have h := congrArg (fun L ↦ L g') (toDual_gradient (𝕜 := ℝ) (f := f) (x := x))
  simp only [InnerProductSpace.toDual_apply_apply] at h
  rw [h]
  have hmod := frobenius_toModule_eq (n := n)
  generalize
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin n) (n := Fin n) (E := ℝ)).toModule = M
    at hmod ⊢
  cases hmod; rfl

/-- Evaluation of `fderiv ℝ f x H` as `⟪gradient f x, H⟫_ℝ` under Frobenius inner product. -/
lemma fderiv_eq_frobenius_inner_gradient {n : ℕ}
    {f : Matrix (Fin n) (Fin n) ℝ → ℝ} {x : Matrix (Fin n) (Fin n) ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ f x H = ⟪gradient f x, H⟫_ℝ := by
  have h := congrArg (fun L ↦ L H) (toDual_gradient (𝕜 := ℝ) (f := f) (x := x))
  simp only [InnerProductSpace.toDual_apply_apply] at h
  rw [h]
  have hmod := frobenius_toModule_eq (n := n)
  generalize
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (m := Fin n) (n := Fin n) (E := ℝ)).toModule = M
    at hmod ⊢
  cases hmod; rfl

/-- Derivative of `τ ↦ exp (τ • A)` at `t`. -/
lemma hasDerivAt_exp_smul_const_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) (NormedSpace.exp (t • A) * A) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) A t

/-- Derivative of `ε ↦ exp (ε • A)` at `0`. -/
lemma hasDerivAt_exp_eps_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp (ε • A)) A 0 := by
  have h := hasDerivAt_exp_smul_const_mat A 0
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using h

/-- Right-multiplicatively varied body control `(Qε)ᵀ Q̇ε` under `Qε(t) = Q(t) exp(ε Ξ(t))`. -/
def variedControl {n : ℕ} (U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (-(ε • Ξ t)) * U t * NormedSpace.exp (ε • Ξ t) +
    NormedSpace.exp (-(ε • Ξ t)) * TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t)

/-- Definitional unfolding of `variedControl`. -/
lemma variedControl_def {n : ℕ} (U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    variedControl U Ξ Ξ' = fun ε t ↦
      NormedSpace.exp (-(ε • Ξ t)) * U t * NormedSpace.exp (ε • Ξ t) +
        NormedSpace.exp (-(ε • Ξ t)) * TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t) := by rfl

/-- Pointwise evaluation of `variedControl`. -/
@[simp]
lemma variedControl_apply {n : ℕ} (U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε t : ℝ) :
    variedControl U Ξ Ξ' ε t =
      NormedSpace.exp (-(ε • Ξ t)) * U t * NormedSpace.exp (ε • Ξ t) +
        NormedSpace.exp (-(ε • Ξ t)) * TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t) := by rfl

/-- Derivative and left-trivialized velocity of the right-multiplicative variation
`Qε(t) = Q(t) exp(ε Ξ(t))`. -/
lemma hasDerivAt_varied_state {n : ℕ}
    {Q U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hQ_SO : Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hQd : HasDerivAt Q (Q t * U t) t)
    (hΞ_skew : IsSkewMatrix (Ξ t))
    (hΞd : HasDerivAt Ξ (Ξ' t) t) (ε : ℝ) :
    let Qε : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)
    HasDerivAt Qε (Qε t * variedControl U Ξ Ξ' ε t) t ∧
      (Qε t)ᵀ * (Qε t * variedControl U Ξ Ξ' ε t) = variedControl U Ξ Ξ' ε t := by
  intro Qε
  have hexp_d : HasDerivAt (fun τ ↦ NormedSpace.exp (ε • Ξ τ))
      (TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t)) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (ε • Ξ t)).comp_hasDerivAt t
      (hasDerivAt_const_smul_matrix ε hΞd)
  have hQε_alg :
      Qε t * variedControl U Ξ Ξ' ε t =
        (Q t * U t) * NormedSpace.exp (ε • Ξ t) +
          Q t * TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t) := by
    simp only [Qε, variedControl_apply, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.exp_mul_exp_neg_mul]
  have hQε_SO : Qε t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    mul_mem hQ_SO (exp_mem_SO_of_skew (isSkewMatrix_smul ε hΞ_skew))
  have hQtQ : (Qε t)ᵀ * Qε t = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQε_SO.1
  refine ⟨(hQd.fun_mul hexp_d).congr_deriv hQε_alg.symm, ?_⟩
  rw [← Matrix.mul_assoc, hQtQ, Matrix.one_mul]

private lemma norm_exp_le_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖NormedSpace.exp A‖ ≤ max 1 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp ‖A‖ := by
  refine TauCeti.norm_exp_le_mul_exp_of_norm_pow_le fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    have hmul : ∀ m : ℕ, ‖A ^ (m + 1)‖ ≤ ‖A‖ ^ (m + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    exact (hmul k).trans (le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _) (le_max_left _ _))

private lemma exists_norm_le_Icc {E : Type*} [SeminormedAddCommGroup E] {T : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM t ht).trans (le_max_left _ _)⟩

private lemma norm_exp_sub_one_le_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖NormedSpace.exp A - 1‖ ≤
      max 1 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp ‖A‖ * ‖A‖ := by
  set C1 : ℝ := max 1 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hftc : NormedSpace.exp A - 1 = ∫ u in (0 : ℝ)..1, NormedSpace.exp (u • A) * A := by
    simpa [one_smul, zero_smul, NormedSpace.exp_zero] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ NormedSpace.exp (u • A))
        (f' := fun u : ℝ ↦ NormedSpace.exp (u • A) * A)
        (fun u _ ↦ hasDerivAt_exp_smul_const_mat A u)
        (((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
          continuous_const).intervalIntegrable 0 1)).symm
  rw [hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C1 * Real.exp ‖A‖ * ‖A‖)
    (fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have huA : ‖u • A‖ ≤ ‖A‖ := by
        rw [norm_smul, Real.norm_of_nonneg hu.1.le]
        exact mul_le_of_le_one_left (norm_nonneg A) hu.2
      exact (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right
          ((norm_exp_le_frob (u • A)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huA) hC1_pos.le))
          (norm_nonneg A)))
  simpa using hle

private lemma norm_exp_sub_one_sub_le_frob {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖NormedSpace.exp A - 1 - A‖ ≤
      max 1 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp ‖A‖ * ‖A‖ ^ 2 := by
  set C1 : ℝ := max 1 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hftc : NormedSpace.exp A - 1 - A =
      ∫ u in (0 : ℝ)..1, (NormedSpace.exp (u • A) - 1) * A := by
    have h1 : NormedSpace.exp A - 1 = ∫ u in (0 : ℝ)..1, NormedSpace.exp (u • A) * A := by
      simpa [one_smul, zero_smul, NormedSpace.exp_zero] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun u : ℝ ↦ NormedSpace.exp (u • A))
          (f' := fun u : ℝ ↦ NormedSpace.exp (u • A) * A)
          (fun u _ ↦ hasDerivAt_exp_smul_const_mat A u)
          (((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
            continuous_const).intervalIntegrable 0 1)).symm
    have hc : Continuous (fun u : ℝ ↦ NormedSpace.exp (u • A) * A) :=
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const
    have hsub := intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (c := (1 : Matrix (Fin n) (Fin n) ℝ) * A))
    rw [intervalIntegral.integral_const, sub_zero, one_smul, Matrix.one_mul, ← h1] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Matrix.sub_mul, Matrix.one_mul]
  rw [hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := C1 * Real.exp ‖A‖ * ‖A‖ ^ 2)
    (fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have huA : ‖u • A‖ ≤ ‖A‖ := by
        rw [norm_smul, Real.norm_of_nonneg hu.1.le]
        exact mul_le_of_le_one_left (norm_nonneg A) hu.2
      have hbd1 : ‖NormedSpace.exp (u • A) - 1‖ ≤ C1 * Real.exp ‖A‖ * ‖A‖ :=
        (norm_exp_sub_one_le_frob (u • A)).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr huA) hC1_pos.le) huA (norm_nonneg _) (by positivity))
      exact (Matrix.frobenius_norm_mul _ _).trans
        ((mul_le_mul_of_nonneg_right hbd1 (norm_nonneg A)).trans_eq (by ring)))
  simpa using hle

private lemma expFDeriv_apply_eq_integral_frob {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.expFDeriv ℝ A B =
      ∫ u in (0 : ℝ)..1, NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • A) := by
  have htop : (instTopologicalSpaceMatrix : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)) =
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    refine le_antisymm ?_ ?_
    · rw [← continuous_id_iff_le]
      change @Continuous (Fin n → Fin n → ℝ) (Matrix (Fin n) (Fin n) ℝ) Pi.topologicalSpace _ id
      refine continuous_iff_continuousAt.mpr fun X ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      set δ : ℝ := ε / (n + 1)
      have hδ : 0 < δ := by positivity
      have hev : ∀ᶠ Y in @nhds (Fin n → Fin n → ℝ) Pi.topologicalSpace X,
          ∀ i j : Fin n, |Y i j - X i j| < δ :=
        Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
          have hc : Continuous (fun Y : Fin n → Fin n → ℝ ↦ Y i j) :=
            (continuous_apply j).comp (continuous_apply i)
          simpa [Real.dist_eq] using
            (hc.continuousAt (x := X)).tendsto.eventually (Metric.ball_mem_nhds (X i j) hδ)
      filter_upwards [hev] with Y hY
      let Y' : Matrix (Fin n) (Fin n) ℝ := Y
      let X' : Matrix (Fin n) (Fin n) ℝ := X
      change dist Y' X' < ε
      rw [dist_eq_norm, Matrix.frobenius_norm_def]
      have hsum :
          ∑ i : Fin n, ∑ j : Fin n, ‖(Y' - X') i j‖ ^ (2 : ℝ) ≤ ((n : ℝ) * δ) ^ 2 := by
        refine (Finset.sum_le_card_nsmul Finset.univ _ (Finset.univ.card • (δ ^ 2)) fun i _ ↦
          Finset.sum_le_card_nsmul Finset.univ _ (δ ^ 2) fun j _ ↦ ?_).trans ?_
        · have hij : |Y i j - X i j| ≤ δ := (hY i j).le
          simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hij 2
        · simp; ring_nf; rfl
      have hlt : (∑ i : Fin n, ∑ j : Fin n, ‖(Y' - X') i j‖ ^ (2 : ℝ)) < ε ^ 2 :=
        hsum.trans_lt (by
          have hn : (n : ℝ) * δ < ε := by
            dsimp only [δ]; rw [div_eq_mul_inv, mul_comm (n : ℝ), mul_assoc]
            exact mul_lt_of_lt_one_right hε (by
              rw [mul_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]; linarith)
          exact pow_lt_pow_left₀ hn (by positivity) two_ne_zero)
      have h1 :
          ((∑ i, ∑ j, ‖(Y' - X') i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) < ε ^ (2 : ℝ) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          positivity)]
        norm_num; simpa [Real.norm_eq_abs] using hlt
      simpa using (Real.rpow_lt_rpow_iff (by positivity) hε.le (by norm_num)).mp h1
    · rw [← continuous_id_iff_le]
      change @Continuous (Matrix (Fin n) (Fin n) ℝ) (Fin n → Fin n → ℝ) _ Pi.topologicalSpace id
      exact continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun X ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {Y} hY ↦
          lt_of_le_of_lt (by
            simpa [dist_eq_norm] using Matrix.norm_apply_le_frobenius_norm (Y - X) i j) hY⟩
  convert TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) A B

private lemma norm_expFDeriv_sub_le_frob {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    let C1 : ℝ := max 1 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
    ‖TauCeti.expFDeriv ℝ A B - B‖ ≤
      (C1 * Real.exp ‖A‖) * (C1 * Real.exp ‖A‖ + 1) * ‖A‖ * ‖B‖ := by
  intro C1
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : TauCeti.expFDeriv ℝ A B - B =
      ∫ u in (0 : ℝ)..1, (NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • A) - B) := by
    have hc : Continuous
        (fun u : ℝ ↦ NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • A)) :=
      (((NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul
        continuous_const)).mul continuous_const).mul
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)))
    have hsub := intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume) 0 1)
      (intervalIntegrable_const (μ := volume) (c := B))
    rw [intervalIntegral.integral_const, sub_zero, one_smul,
      ← expFDeriv_apply_eq_integral_frob A B] at hsub
    exact hsub.symm
  rw [h1]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (C1 * Real.exp ‖A‖) * (C1 * Real.exp ‖A‖ + 1) * ‖A‖ * ‖B‖)
    (f := fun u : ℝ ↦ NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • A) - B) fun u hu ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hu1 : ‖(1 - u) • A‖ ≤ ‖A‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
        exact mul_le_of_le_one_left (norm_nonneg A) (by linarith [hu.1])
      have hu2 : ‖u • A‖ ≤ ‖A‖ := by
        rw [norm_smul, Real.norm_of_nonneg hu.1.le]
        exact mul_le_of_le_one_left (norm_nonneg A) hu.2
      have hdecomp : NormedSpace.exp ((1 - u) • A) * B * NormedSpace.exp (u • A) - B =
          NormedSpace.exp ((1 - u) • A) * B * (NormedSpace.exp (u • A) - 1) +
            (NormedSpace.exp ((1 - u) • A) - 1) * B := by noncomm_ring
      rw [hdecomp]
      have he1 : ‖NormedSpace.exp ((1 - u) • A)‖ ≤ C1 * Real.exp ‖A‖ :=
        (norm_exp_le_frob _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu1) hC1_pos.le)
      have hd1 : ‖NormedSpace.exp (u • A) - 1‖ ≤ C1 * Real.exp ‖A‖ * ‖A‖ :=
        (norm_exp_sub_one_le_frob _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hu2) hC1_pos.le) hu2 (norm_nonneg _) (by positivity))
      have hd2 : ‖NormedSpace.exp ((1 - u) • A) - 1‖ ≤ C1 * Real.exp ‖A‖ * ‖A‖ :=
        (norm_exp_sub_one_le_frob _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr hu1) hC1_pos.le) hu1 (norm_nonneg _) (by positivity))
      have ht1 : ‖NormedSpace.exp ((1 - u) • A) * B * (NormedSpace.exp (u • A) - 1)‖ ≤
          (C1 * Real.exp ‖A‖) * ‖B‖ * (C1 * Real.exp ‖A‖ * ‖A‖) :=
        (Matrix.frobenius_norm_mul _ _).trans <|
          mul_le_mul ((Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_right he1 (norm_nonneg B))) hd1 (norm_nonneg _) (by positivity)
      have ht2 : ‖(NormedSpace.exp ((1 - u) • A) - 1) * B‖ ≤
          (C1 * Real.exp ‖A‖ * ‖A‖) * ‖B‖ :=
        (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right hd2 (norm_nonneg B))
      exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  simpa using hle

private lemma norm_inertiaOp_le_frob {n : ℕ} (lam : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖inertiaOp lam B‖ ≤ 2 * ‖Matrix.diagonal lam‖ * ‖B‖ := by
  rw [inertiaOp_apply]
  have h1 := Matrix.frobenius_norm_mul (Matrix.diagonal lam) B
  have h2 := Matrix.frobenius_norm_mul B (Matrix.diagonal lam)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abs_soInner_inertiaOp_le {n : ℕ} (lam : Fin n → ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    |soInner A (inertiaOp lam B)| ≤ ‖Matrix.diagonal lam‖ * ‖A‖ * ‖B‖ := by
  have h1 : soInner A (inertiaOp lam B) = -(1 / 2 : ℝ) * ⟪Aᵀ, inertiaOp lam B⟫_ℝ := by
    rw [soInner_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [h1, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htr : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.frobenius_norm_conjTranspose]
  have hcs := abs_real_inner_le_norm Aᵀ (inertiaOp lam B)
  rw [htr] at hcs
  exact (mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left (norm_inertiaOp_le_frob lam B) (norm_nonneg A)))
    (by norm_num)).trans_eq (by ring)

private lemma exists_variedControl_bounds {n : ℕ} {T : ℝ} {U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU_cont : ContinuousOn U (Icc 0 T)) (hΞ_cont : ContinuousOn Ξ (Icc 0 T))
    (hΞ'_cont : ContinuousOn Ξ' (Icc 0 T)) :
    ∃ (Mu K1 K2 : ℝ), 0 ≤ Mu ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧
      (∀ t ∈ Icc 0 T, ‖U t‖ ≤ Mu) ∧
      ∀ ε : ℝ, |ε| ≤ 1 → ∀ t ∈ Icc 0 T,
        ‖variedControl U Ξ Ξ' ε t - U t‖ ≤ |ε| * K1 ∧
        ‖variedControl U Ξ Ξ' ε t - U t - ε • (U t * Ξ t - Ξ t * U t + Ξ' t)‖ ≤ ε ^ 2 * K2 := by
  set C1 : ℝ := max 1 ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Mu, hMu0, hMu⟩ := exists_norm_le_Icc hU_cont
  obtain ⟨Mx, hMx0, hMx⟩ := exists_norm_le_Icc hΞ_cont
  obtain ⟨Md, hMd0, hMd⟩ := exists_norm_le_Icc hΞ'_cont
  let E0 : ℝ := C1 * Real.exp Mx
  have hE0_pos : 0 < E0 := by positivity
  let K1 : ℝ := (E0 ^ 2 + E0) * Mu * Mx + E0 * (E0 * (E0 + 1) * Mx + 1) * Md
  let K2 : ℝ := E0 * ((E0 + 2) * Mu * Mx ^ 2 + (E0 * (E0 + 1) + 1) * Mx * Md)
  refine ⟨Mu, K1, K2, hMu0, by positivity, by positivity, hMu, fun ε hε1 t ht ↦ ?_⟩
  set X := Ξ t; set X' := Ξ' t; set Ut := U t
  have hεXn : ‖ε • X‖ ≤ |ε| * Mx := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hMx t ht) (abs_nonneg ε)
  have hεXn_le : ‖ε • X‖ ≤ Mx := hεXn.trans (mul_le_of_le_one_left hMx0 hε1)
  have hεX'n : ‖ε • X'‖ ≤ |ε| * Md := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hMd t ht) (abs_nonneg ε)
  have hneg_n : ‖-(ε • X)‖ = ‖ε • X‖ := norm_neg _
  have hEpos : ‖NormedSpace.exp (ε • X)‖ ≤ E0 :=
    (norm_exp_le_frob _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hεXn_le) hC1_pos.le)
  have hEneg : ‖NormedSpace.exp (-(ε • X))‖ ≤ E0 :=
    (norm_exp_le_frob _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hneg_n.symm ▸ hεXn_le)) hC1_pos.le)
  have hEpos1 : ‖NormedSpace.exp (ε • X) - 1‖ ≤ |ε| * (E0 * Mx) :=
    (norm_exp_sub_one_le_frob _).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hεXn_le) hC1_pos.le) hεXn (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hEneg1 : ‖NormedSpace.exp (-(ε • X)) - 1‖ ≤ |ε| * (E0 * Mx) :=
    (norm_exp_sub_one_le_frob _).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hneg_n.symm ▸ hεXn_le)) hC1_pos.le) (hneg_n.symm ▸ hεXn)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hEpos2 : ‖NormedSpace.exp (ε • X) - 1 - ε • X‖ ≤ ε ^ 2 * (E0 * Mx ^ 2) :=
    (norm_exp_sub_one_sub_le_frob _).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hεXn_le) hC1_pos.le) (pow_le_pow_left₀ (norm_nonneg _) hεXn 2)
      (sq_nonneg _) (by positivity)).trans_eq (by rw [mul_pow, sq_abs]; ring)
  have hEneg2 : ‖NormedSpace.exp (-(ε • X)) - 1 - (-(ε • X))‖ ≤ ε ^ 2 * (E0 * Mx ^ 2) :=
    (norm_exp_sub_one_sub_le_frob _).trans <| (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hneg_n.symm ▸ hεXn_le)) hC1_pos.le)
      (pow_le_pow_left₀ (norm_nonneg _) (hneg_n.symm ▸ hεXn) 2) (sq_nonneg _)
      (by positivity)).trans_eq (by rw [mul_pow, sq_abs]; ring)
  have hFD1 : ‖TauCeti.expFDeriv ℝ (ε • X) (ε • X') - ε • X'‖ ≤
      ε ^ 2 * (E0 * (E0 + 1) * Mx * Md) := by
    have hE_le : C1 * Real.exp ‖ε • X‖ ≤ E0 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hεXn_le) hC1_pos.le
    have h2 : (C1 * Real.exp ‖ε • X‖) * (C1 * Real.exp ‖ε • X‖ + 1) * ‖ε • X‖ * ‖ε • X'‖ ≤
        E0 * (E0 + 1) * (|ε| * Mx) * (|ε| * Md) := by gcongr
    exact (norm_expFDeriv_sub_le_frob (ε • X) (ε • X')).trans
      (h2.trans_eq (by rw [← sq_abs ε]; ring))
  have hFD0 : ‖TauCeti.expFDeriv ℝ (ε • X) (ε • X')‖ ≤
      |ε| * ((E0 * (E0 + 1) * Mx + 1) * Md) := by
    have hεsq : ε ^ 2 ≤ |ε| := by
      rw [← sq_abs ε, sq]; exact mul_le_of_le_one_left (abs_nonneg ε) hε1
    calc ‖TauCeti.expFDeriv ℝ (ε • X) (ε • X')‖
        = ‖(TauCeti.expFDeriv ℝ (ε • X) (ε • X') - ε • X') + ε • X'‖ := by abel_nf
      _ ≤ ‖TauCeti.expFDeriv ℝ (ε • X) (ε • X') - ε • X'‖ + ‖ε • X'‖ := norm_add_le _ _
      _ ≤ |ε| * (E0 * (E0 + 1) * Mx * Md) + |ε| * Md :=
          add_le_add (hFD1.trans (mul_le_mul_of_nonneg_right hεsq (by positivity))) hεX'n
      _ = |ε| * ((E0 * (E0 + 1) * Mx + 1) * Md) := by ring
  constructor
  · have hdec : variedControl U Ξ Ξ' ε t - Ut =
        (NormedSpace.exp (-(ε • X)) - 1) * Ut * NormedSpace.exp (ε • X) +
          Ut * (NormedSpace.exp (ε • X) - 1) +
          NormedSpace.exp (-(ε • X)) * TauCeti.expFDeriv ℝ (ε • X) (ε • X') := by
      dsimp only [variedControl, X, X', Ut]; noncomm_ring
    rw [hdec]
    have ha : ‖(NormedSpace.exp (-(ε • X)) - 1) * Ut * NormedSpace.exp (ε • X)‖ ≤
        (|ε| * (E0 * Mx)) * Mu * E0 :=
      (Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul
        ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hEneg1 (hMu t ht) (norm_nonneg _)
          (by positivity))) hEpos (norm_nonneg _) (by positivity)
    have hb : ‖Ut * (NormedSpace.exp (ε • X) - 1)‖ ≤ Mu * (|ε| * (E0 * Mx)) :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (hMu t ht) hEpos1 (norm_nonneg _) hMu0)
    have hc : ‖NormedSpace.exp (-(ε • X)) * TauCeti.expFDeriv ℝ (ε • X) (ε • X')‖ ≤
        E0 * (|ε| * ((E0 * (E0 + 1) * Mx + 1) * Md)) :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hEneg hFD0 (norm_nonneg _) hE0_pos.le)
    exact (norm_add_le _ _).trans <| (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb))
      hc).trans_eq (by dsimp only [K1]; ring)
  · have hdec : variedControl U Ξ Ξ' ε t - Ut - ε • (Ut * X - X * Ut + X') =
        (NormedSpace.exp (-(ε • X)) - 1 - (-(ε • X))) * Ut * NormedSpace.exp (ε • X) +
          (-(ε • X)) * Ut * (NormedSpace.exp (ε • X) - 1) +
          Ut * (NormedSpace.exp (ε • X) - 1 - ε • X) +
          NormedSpace.exp (-(ε • X)) * (TauCeti.expFDeriv ℝ (ε • X) (ε • X') - ε • X') +
          (NormedSpace.exp (-(ε • X)) - 1) * (ε • X') := by
      have hsm : ε • (Ut * X - X * Ut + X') = Ut * (ε • X) - (ε • X) * Ut + ε • X' := by
        simp only [smul_add, smul_sub, Matrix.mul_smul, Matrix.smul_mul]
      rw [hsm]; dsimp only [variedControl, X, X', Ut]
      set Eneg := NormedSpace.exp (-(ε • Ξ t))
      set Epos := NormedSpace.exp (ε • Ξ t)
      set FD := TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t)
      set εX := ε • Ξ t
      set εX' := ε • Ξ' t
      noncomm_ring
    rw [hdec]
    have h1 : ‖(NormedSpace.exp (-(ε • X)) - 1 - (-(ε • X))) * Ut * NormedSpace.exp (ε • X)‖ ≤
        (ε ^ 2 * (E0 * Mx ^ 2)) * Mu * E0 :=
      (Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul
        ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hEneg2 (hMu t ht) (norm_nonneg _)
          (by positivity))) hEpos (norm_nonneg _) (by positivity)
    have h2 : ‖(-(ε • X)) * Ut * (NormedSpace.exp (ε • X) - 1)‖ ≤
        (|ε| * Mx) * Mu * (|ε| * (E0 * Mx)) :=
      (Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul
        ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (hneg_n.symm ▸ hεXn) (hMu t ht)
          (norm_nonneg _) (by positivity))) hEpos1 (norm_nonneg _) (by positivity)
    have h3 : ‖Ut * (NormedSpace.exp (ε • X) - 1 - ε • X)‖ ≤ Mu * (ε ^ 2 * (E0 * Mx ^ 2)) :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul (hMu t ht) hEpos2 (norm_nonneg _) hMu0)
    have h4 : ‖NormedSpace.exp (-(ε • X)) * (TauCeti.expFDeriv ℝ (ε • X) (ε • X') - ε • X')‖ ≤
        E0 * (ε ^ 2 * (E0 * (E0 + 1) * Mx * Md)) :=
      (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hEneg hFD1 (norm_nonneg _) hE0_pos.le)
    have h5 : ‖(NormedSpace.exp (-(ε • X)) - 1) * (ε • X')‖ ≤ (|ε| * (E0 * Mx)) * (|ε| * Md) :=
      (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul hEneg1 hεX'n (norm_nonneg _) (by positivity))
    have hsum := (norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <|
      add_le_add ((norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 h2)) h3) h4) h5
    refine hsum.trans_eq ?_
    have habs2 : |ε| * |ε| = ε ^ 2 := by rw [← sq, sq_abs]
    dsimp only [K2]; linear_combination (E0 * Mu * Mx ^ 2 + E0 * Mx * Md) * habs2

private lemma continuousOn_variedControl {n : ℕ} {T : ℝ} {U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU_cont : ContinuousOn U (Icc 0 T)) (hΞ_cont : ContinuousOn Ξ (Icc 0 T))
    (hΞ'_cont : ContinuousOn Ξ' (Icc 0 T)) (ε : ℝ) :
    ContinuousOn (fun t ↦ variedControl U Ξ Ξ' ε t) (Icc 0 T) := by
  have hDuh : ContinuousOn (fun t ↦ TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t)) (Icc 0 T) := by
    have hD : (fun t ↦ TauCeti.expFDeriv ℝ (ε • Ξ t) (ε • Ξ' t)) =
        fun t ↦ ∫ u in (0 : ℝ)..1,
          NormedSpace.exp ((1 - u) • (ε • Ξ t)) * (ε • Ξ' t) *
            NormedSpace.exp (u • (ε • Ξ t)) :=
      funext fun t ↦ TauCeti.expFDeriv_apply_eq_integral _ _
    rw [hD]
    have hΞr : Continuous (fun x : Icc 0 T ↦ Ξ x.1) := hΞ_cont.domRestrict
    have hΞ'r : Continuous (fun x : Icc 0 T ↦ Ξ' x.1) := hΞ'_cont.domRestrict
    have h1 : Continuous (fun p : (Icc 0 T) × ℝ ↦ (1 - p.2) • (ε • Ξ p.1.1)) :=
      (continuous_const.sub continuous_snd).smul
        (Continuous.const_smul (hΞr.comp continuous_fst) ε)
    have h2 : Continuous (fun p : (Icc 0 T) × ℝ ↦ p.2 • (ε • Ξ p.1.1)) :=
      continuous_snd.smul (Continuous.const_smul (hΞr.comp continuous_fst) ε)
    have h3 : Continuous (fun p : (Icc 0 T) × ℝ ↦ ε • Ξ' p.1.1) :=
      Continuous.const_smul (hΞ'r.comp continuous_fst) ε
    have hcont_int : Continuous (fun p : (Icc 0 T) × ℝ ↦
        NormedSpace.exp ((1 - p.2) • (ε • Ξ p.1.1)) * (ε • Ξ' p.1.1) *
          NormedSpace.exp (p.2 • (ε • Ξ p.1.1))) :=
      ((NormedSpace.exp_continuous.comp h1).mul h3).mul (NormedSpace.exp_continuous.comp h2)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_int 0 1)
  exact (((NormedSpace.exp_continuous.comp_continuousOn
    (hΞ_cont.const_smul ε).neg).mul hU_cont).mul
    (NormedSpace.exp_continuous.comp_continuousOn (hΞ_cont.const_smul ε))).add
    ((NormedSpace.exp_continuous.comp_continuousOn (hΞ_cont.const_smul ε).neg).mul hDuh)

/-- Direct uniform `O(ε²)` Taylor estimate for `variedControl U Ξ Ξ' ε t` on `[0, T]`, giving
`HasDerivAt` of `smoothRigidBodyCost`. -/
lemma hasDerivAt_smoothRigidBodyCost_variation {n : ℕ} (lam : Fin n → ℝ) {T : ℝ}
    (hT : 0 < T) {U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU_cont : ContinuousOn U (Icc 0 T))
    (hΞ_cont : ContinuousOn Ξ (Icc 0 T))
    (hΞ'_cont : ContinuousOn Ξ' (Icc 0 T)) :
    HasDerivAt (fun ε : ℝ ↦ smoothRigidBodyCost lam T (variedControl U Ξ Ξ' ε))
      ((1 / 2 : ℝ) *
        ∫ t in (0 : ℝ)..T, soInner (inertiaOp lam (U t)) (U t * Ξ t - Ξ t * U t + Ξ' t)) 0 := by
  obtain ⟨Mu, K1, K2, hMu0, hK1_nn, hK2_nn, hMu, hbound_U⟩ :=
    exists_variedControl_bounds hU_cont hΞ_cont hΞ'_cont
  let δU : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ U t * Ξ t - Ξ t * U t + Ξ' t
  let L : ℝ := ‖Matrix.diagonal lam‖
  have hL_nn : 0 ≤ L := norm_nonneg _
  let Ctot : ℝ := (1 / 4 : ℝ) * L * (K1 ^ 2 + 2 * Mu * K2)
  have hCtot_nn : 0 ≤ Ctot := by positivity
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_nhdsWithin_of_forall fun ε (hε : ε ≠ 0) ↦ hε,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
      (lt_min zero_lt_one (show 0 < η / ((Ctot + 1) * T) by positivity)))] with ε hε_ne hε_b
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_b
  have hε1 : |ε| ≤ 1 := (lt_of_lt_of_le hε_b (min_le_left _ _)).le
  have hcont_ε := continuousOn_variedControl hU_cont hΞ_cont hΞ'_cont ε
  have hδU_cont : ContinuousOn δU (Icc 0 T) :=
    ((hU_cont.mul hΞ_cont).sub (hΞ_cont.mul hU_cont)).add hΞ'_cont
  have hJ_cont : ∀ {f : ℝ → Matrix (Fin n) (Fin n) ℝ}, ContinuousOn f (Icc 0 T) →
      ContinuousOn (fun t ↦ inertiaOp lam (f t)) (Icc 0 T) := fun {f} hf ↦ by
    simpa only [Function.comp_def, inertiaOpCLM_apply] using
      (inertiaOpCLM lam).continuous.comp_continuousOn hf
  have hi_ε : IntervalIntegrable
      (fun t ↦ soInner (variedControl U Ξ Ξ' ε t) (inertiaOp lam (variedControl U Ξ Ξ' ε t)))
      volume 0 T :=
    (continuousOn_soInner hcont_ε (hJ_cont hcont_ε)).intervalIntegrable_of_Icc hT.le
  have hi_0 : IntervalIntegrable (fun t ↦ soInner (U t) (inertiaOp lam (U t))) volume 0 T :=
    (continuousOn_soInner hU_cont (hJ_cont hU_cont)).intervalIntegrable_of_Icc hT.le
  have hi_d : IntervalIntegrable (fun t ↦ soInner (inertiaOp lam (U t)) (δU t)) volume 0 T :=
    (continuousOn_soInner (hJ_cont hU_cont) hδU_cont).intervalIntegrable_of_Icc hT.le
  have hU0 : variedControl U Ξ Ξ' 0 = U := funext fun t ↦ by simp [variedControl_apply]
  have hdiff_int :
      ε⁻¹ • (smoothRigidBodyCost lam T (variedControl U Ξ Ξ' (0 + ε)) -
          smoothRigidBodyCost lam T (variedControl U Ξ Ξ' 0)) -
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, soInner (inertiaOp lam (U t)) (δU t) =
      ∫ t in (0 : ℝ)..T,
        (ε⁻¹ * ((1 / 4 : ℝ) * (soInner (variedControl U Ξ Ξ' ε t)
            (inertiaOp lam (variedControl U Ξ Ξ' ε t)) - soInner (U t) (inertiaOp lam (U t)))) -
          (1 / 2 : ℝ) * soInner (inertiaOp lam (U t)) (δU t)) := by
    rw [zero_add, hU0, smoothRigidBodyCost_apply, smoothRigidBodyCost_apply, smul_eq_mul,
      ← mul_sub, ← intervalIntegral.integral_sub hi_ε hi_0,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (((hi_ε.sub hi_0).const_mul _).const_mul _)
        (hi_d.const_mul _)]
  rw [Real.dist_eq, hdiff_int]
  have hpt : ∀ t ∈ uIoc 0 T,
      ‖ε⁻¹ * ((1 / 4 : ℝ) * (soInner (variedControl U Ξ Ξ' ε t)
            (inertiaOp lam (variedControl U Ξ Ξ' ε t)) - soInner (U t) (inertiaOp lam (U t)))) -
          (1 / 2 : ℝ) * soInner (inertiaOp lam (U t)) (δU t)‖ ≤ |ε| * Ctot := by
    intro t ht; rw [uIoc_of_le hT.le] at ht; have htI := Ioc_subset_Icc_self ht
    obtain ⟨hb1, hb2⟩ := hbound_U ε hε1 t htI
    set Δ := variedControl U Ξ Ξ' ε t - U t
    have hquad : soInner (variedControl U Ξ Ξ' ε t) (inertiaOp lam (variedControl U Ξ Ξ' ε t)) -
        soInner (U t) (inertiaOp lam (U t)) =
        soInner Δ (inertiaOp lam Δ) + 2 * soInner (U t) (inertiaOp lam Δ) := by
      have hUeq : variedControl U Ξ Ξ' ε t = U t + Δ := by dsimp only [Δ]; abel
      rw [hUeq]
      have hJadd : inertiaOp lam (U t + Δ) = inertiaOp lam (U t) + inertiaOp lam Δ := by
        simp only [inertiaOp_apply, Matrix.mul_add, Matrix.add_mul]; abel
      rw [hJadd]
      have hsym : soInner Δ (inertiaOp lam (U t)) = soInner (U t) (inertiaOp lam Δ) := by
        rw [soInner_symm Δ, inertiaOp_symm_soInner, soInner_symm]
      simp only [soInner_apply, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add] at hsym ⊢
      linarith
    have hlin : soInner (U t) (inertiaOp lam Δ) - ε * soInner (inertiaOp lam (U t)) (δU t) =
        soInner (U t) (inertiaOp lam (Δ - ε • δU t)) := by
      have hsm : soInner (U t) (inertiaOp lam (ε • δU t)) =
          ε * soInner (inertiaOp lam (U t)) (δU t) := by
        rw [← inertiaOp_symm_soInner, soInner_apply, soInner_apply, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul]; ring
      rw [inertiaOp_sub lam Δ (ε • δU t), soInner_sub_right (U t), hsm]
    have hrew : ε⁻¹ * ((1 / 4 : ℝ) * (soInner (variedControl U Ξ Ξ' ε t)
            (inertiaOp lam (variedControl U Ξ Ξ' ε t)) - soInner (U t) (inertiaOp lam (U t)))) -
          (1 / 2 : ℝ) * soInner (inertiaOp lam (U t)) (δU t) =
        ε⁻¹ * ((1 / 4 : ℝ) * soInner Δ (inertiaOp lam Δ) +
          (1 / 2 : ℝ) * soInner (U t) (inertiaOp lam (Δ - ε • δU t))) := by
      rw [hquad, ← hlin]; field_simp [hε_ne]; ring
    rw [Real.norm_eq_abs, hrew, abs_mul, abs_inv]
    have h1 : |soInner Δ (inertiaOp lam Δ)| ≤ L * (|ε| * K1) * (|ε| * K1) :=
      (abs_soInner_inertiaOp_le lam Δ Δ).trans <|
        mul_le_mul (mul_le_mul_of_nonneg_left hb1 hL_nn) hb1 (norm_nonneg _) (by positivity)
    have h2 : |soInner (U t) (inertiaOp lam (Δ - ε • δU t))| ≤ L * Mu * (ε ^ 2 * K2) :=
      (abs_soInner_inertiaOp_le lam (U t) (Δ - ε • δU t)).trans <|
        mul_le_mul (mul_le_mul_of_nonneg_left (hMu t htI) hL_nn) hb2 (norm_nonneg _)
          (by positivity)
    have h3 : |(1 / 4 : ℝ) * soInner Δ (inertiaOp lam Δ) +
        (1 / 2 : ℝ) * soInner (U t) (inertiaOp lam (Δ - ε • δU t))| ≤ ε ^ 2 * Ctot := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hsq : |ε| * |ε| = ε ^ 2 := by rw [← sq, sq_abs]
      refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_eq ?_
      dsimp only [Ctot]; linear_combination ((1 / 4 : ℝ) * L * K1 ^ 2) * hsq
    exact (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (abs_nonneg ε))).trans_eq (by
      rw [← sq_abs ε]; field_simp [abs_ne_zero.mpr hε_ne])
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT.le), sub_zero] at hnorm_le
  have hlt : |ε| * ((Ctot + 1) * T) < η :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hε_b (min_le_right _ _))
  nlinarith [abs_nonneg ε]

/-- Integration by parts for `soInner (M t) (U t * Ξ t - Ξ t * U t + Ξ' t)` on `[0, T]`. -/
lemma integral_soInner_ibp {n : ℕ} {T : ℝ} (hT : 0 < T)
    {M M' U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM_d : ∀ t ∈ Icc 0 T, HasDerivAt M (M' t) t)
    (hM'_cont : ContinuousOn M' (Icc 0 T))
    (hU_cont : ContinuousOn U (Icc 0 T))
    (hΞ_d : ∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t)
    (hΞ'_cont : ContinuousOn Ξ' (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, soInner (M t) (U t * Ξ t - Ξ t * U t + Ξ' t) =
      soInner (M T) (Ξ T) - soInner (M 0) (Ξ 0) -
        ∫ t in (0 : ℝ)..T, soInner (M' t - (M t * U t - U t * M t)) (Ξ t) := by
  have hM_cont : ContinuousOn M (Icc 0 T) := fun t ht ↦ (hM_d t ht).continuousAt.continuousWithinAt
  have hΞ_cont : ContinuousOn Ξ (Icc 0 T) := fun t ht ↦ (hΞ_d t ht).continuousAt.continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..T, (soInner (M' t) (Ξ t) + soInner (M t) (Ξ' t)) =
      soInner (M T) (Ξ T) - soInner (M 0) (Ξ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; exact hasDerivAt_soInner (hM_d t ht) (hΞ_d t ht))
      (((continuousOn_soInner hM'_cont hΞ_cont).add
        (continuousOn_soInner hM_cont hΞ'_cont)).intervalIntegrable_of_Icc hT.le)
  have hint1 : IntervalIntegrable (fun t ↦ soInner (M' t) (Ξ t)) volume 0 T :=
    (continuousOn_soInner hM'_cont hΞ_cont).intervalIntegrable_of_Icc hT.le
  have hint2 : IntervalIntegrable (fun t ↦ soInner (M t) (Ξ' t)) volume 0 T :=
    (continuousOn_soInner hM_cont hΞ'_cont).intervalIntegrable_of_Icc hT.le
  have hint3 : IntervalIntegrable (fun t ↦ soInner (M t * U t - U t * M t) (Ξ t)) volume 0 T :=
    (continuousOn_soInner ((hM_cont.mul hU_cont).sub (hU_cont.mul hM_cont))
      hΞ_cont).intervalIntegrable_of_Icc hT.le
  have hsplit : (∫ t in (0 : ℝ)..T, soInner (M t) (U t * Ξ t - Ξ t * U t + Ξ' t)) =
      (∫ t in (0 : ℝ)..T, soInner (M t * U t - U t * M t) (Ξ t)) +
        ∫ t in (0 : ℝ)..T, soInner (M t) (Ξ' t) := by
    have hpt : ∀ t, soInner (M t) (U t * Ξ t - Ξ t * U t + Ξ' t) =
        soInner (M t * U t - U t * M t) (Ξ t) + soInner (M t) (Ξ' t) := fun t ↦ by
      have h1 : soInner (M t) (U t * Ξ t - Ξ t * U t) = soInner (M t * U t - U t * M t) (Ξ t) :=
        (soInner_ad_invariant (M t) (U t) (Ξ t)).symm
      simp only [soInner_apply, Matrix.mul_add, Matrix.trace_add] at h1 ⊢; linarith
    simp_rw [hpt]; exact intervalIntegral.integral_add hint3 hint2
  have hsub : ∫ t in (0 : ℝ)..T, soInner (M' t - (M t * U t - U t * M t)) (Ξ t) =
      (∫ t in (0 : ℝ)..T, soInner (M' t) (Ξ t)) -
        ∫ t in (0 : ℝ)..T, soInner (M t * U t - U t * M t) (Ξ t) := by
    have hpt : ∀ t, soInner (M' t - (M t * U t - U t * M t)) (Ξ t) =
        soInner (M' t) (Ξ t) - soInner (M t * U t - U t * M t) (Ξ t) :=
      fun t ↦ soInner_sub_left (M' t) (M t * U t - U t * M t) (Ξ t)
    simp_rw [hpt]; exact intervalIntegral.integral_sub hint1 hint3
  rw [intervalIntegral.integral_add hint1 hint2] at hftc; linarith

private lemma quadBump_hasDerivAt {a b : ℝ} (hab : a < b) :
    let ψ : ℝ → ℝ := fun t ↦ if a ≤ t ∧ t ≤ b then ((t - a) * (b - t)) ^ 2 else 0
    let ψ' : ℝ → ℝ := fun t ↦
      if a ≤ t ∧ t ≤ b then 2 * ((t - a) * (b - t)) * (a + b - 2 * t) else 0
    (∀ t : ℝ, HasDerivAt ψ (ψ' t) t) ∧ Continuous ψ' := by
  intro ψ ψ'
  have hpc : Continuous (fun t : ℝ ↦ 2 * ((t - a) * (b - t)) * (a + b - 2 * t)) := by fun_prop
  have hp_d : ∀ x : ℝ, HasDerivAt (fun s ↦ ((s - a) * (b - s)) ^ 2)
      (2 * ((x - a) * (b - x)) * (a + b - 2 * x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun s ↦ s - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun s ↦ b - s) (-1) x := by
      simpa using (hasDerivAt_const x b).fun_sub (hasDerivAt_id x)
    refine ((h1.fun_mul h2).pow 2).congr_deriv ?_; ring
  have hbd_end : ∀ e : ℝ, e = a ∨ e = b →
      ∀ x : ℝ, |ψ x - ψ e| ≤ (b - a + |x - e|) ^ 2 * |x - e| ^ 2 := by
    intro e he x
    have hψe : ψ e = 0 := by rcases he with h | h <;> simp [ψ, h, hab.le]
    rw [hψe, sub_zero]; dsimp only [ψ]; split_ifs with hx
    · rw [abs_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (x - a), ← sq_abs (b - x)]
      rcases he with h | h
      · rw [h]
        have hbx : |b - x| ≤ b - a + |x - a| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1, abs_nonneg (x - a)]
        rw [mul_comm (|x - a| ^ 2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbx 2) (sq_nonneg _)
      · rw [h, show |b - x| = |x - b| from abs_sub_comm b x]
        have hxa : |x - a| ≤ b - a + |x - b| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2, abs_nonneg (x - b)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxa 2) (sq_nonneg _)
    · simp only [abs_zero]; positivity
  have hend_d : ∀ e : ℝ, e = a ∨ e = b → HasDerivAt ψ 0 e := fun e he ↦ by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc; have hM : 0 < (b - a + 1) ^ 2 := by positivity
    filter_upwards [Metric.ball_mem_nhds e (lt_min zero_lt_one (div_pos hc hM))] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx1 : |x - e| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x - e| < c / (b - a + 1) ^ 2 := lt_of_lt_of_le hx (min_le_right _ _)
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    calc |ψ x - ψ e| ≤ (b - a + |x - e|) ^ 2 * |x - e| ^ 2 := hbd_end e he x
      _ ≤ (b - a + 1) ^ 2 * |x - e| ^ 2 := by
            have hle1 : b - a + |x - e| ≤ b - a + 1 := by linarith
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by linarith [abs_nonneg (x - e), hab]) hle1 2) (sq_nonneg _)
      _ = ((b - a + 1) ^ 2 * |x - e|) * |x - e| := by ring
      _ ≤ c * |x - e| := by
            have hlt_c : (b - a + 1) ^ 2 * |x - e| < c := by
              linarith [(lt_div_iff₀ hM).mp hx2]
            exact mul_le_mul_of_nonneg_right hlt_c.le (abs_nonneg _)
  refine ⟨fun t ↦ ?_, continuous_iff_continuousAt.mpr fun t ↦ ?_⟩
  · by_cases hlt : t < a
    · rw [show ψ' t = 0 by simp [ψ', not_le.mpr hlt]]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with s hs; simp [ψ, not_le.mpr hs])
    · by_cases hgt : b < t
      · rw [show ψ' t = 0 by simp [ψ', not_le.mpr hgt]]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [ψ, not_le.mpr hs])
      · by_cases he : t = a ∨ t = b
        · have h0 : ψ' t = 0 := by rcases he with h | h <;> simp [ψ', h, hab.le]
          rw [h0]; exact hend_d t he
        · push Not at he
          have ht_ioo : t ∈ Ioo a b :=
            ⟨lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm he.1), lt_of_le_of_ne (not_lt.mp hgt) he.2⟩
          rw [show ψ' t = 2 * ((t - a) * (b - t)) * (a + b - 2 * t) by
            simp [ψ', ht_ioo.1.le, ht_ioo.2.le]]
          exact (hp_d t).congr_of_eventuallyEq (by
            filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; simp [ψ, hs.1.le, hs.2.le])
  · by_cases hlt : t < a
    · exact (continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [Iio_mem_nhds hlt] with s hs; simp [ψ', not_le.mpr hs])
    · by_cases hgt : b < t
      · exact (continuousAt_const (y := (0 : ℝ))).congr (by
          filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [ψ', not_le.mpr hs])
      · by_cases ht_ioo : t ∈ Ioo a b
        · exact hpc.continuousAt.congr (by
            filter_upwards [Ioo_mem_nhds ht_ioo.1 ht_ioo.2] with s hs; simp [ψ', hs.1.le, hs.2.le])
        · have hcases : t = a ∨ t = b := by
            simp only [mem_Ioo, not_and_or, not_lt] at ht_ioo
            rcases ht_ioo with h1 | h2
            · left; linarith
            · right; linarith
          have h0p : 2 * ((t - a) * (b - t)) * (a + b - 2 * t) = 0 := by
            rcases hcases with h | h <;> rw [h] <;> ring
          have hzero : ψ' t = 0 := by rcases hcases with h | h <;> simp [ψ', h, hab.le]
          rw [ContinuousAt, hzero, Metric.tendsto_nhds]; intro ε hε
          have htend := Metric.tendsto_nhds.mp (hpc.continuousAt (x := t)).tendsto ε hε
          rw [h0p] at htend
          filter_upwards [htend] with s hs
          dsimp only [ψ']; split_ifs
          · exact hs
          · simpa using hε

/-- Fundamental lemma of the calculus of variations on `so(n)` with `C¹` compactly supported
`quadBump` test curves. -/
lemma eq_zero_of_orth_smooth_bumps {n : ℕ} {T : ℝ} (hT : 0 < T)
    {R : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hR_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (R t))
    (hR_cont : ContinuousOn R (Icc 0 T))
    (horth : ∀ Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 → Ξ T = 0 →
      ∫ t in (0 : ℝ)..T, soInner (R t) (Ξ t) = 0) :
    ∀ t ∈ Icc 0 T, R t = 0 := by
  have hIoo : ∀ t₀ ∈ Ioo 0 T, R t₀ = 0 := by
    intro t₀ ht₀; by_contra hne
    have hc_pos : 0 < soInner (R t₀) (R t₀) :=
      soInner_self_pos_of_ne_zero (hR_skew t₀ (Ioo_subset_Icc_self ht₀)) hne
    have hcont_g : ContinuousOn (fun t ↦ soInner (R t) (R t₀)) (Icc 0 T) :=
      continuousOn_soInner hR_cont continuousOn_const
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont_g t₀ (Ioo_subset_Icc_self ht₀)
      (soInner (R t₀) (R t₀) / 2) (half_pos hc_pos)
    let r : ℝ := min (min t₀ (T - t₀)) (δ / 2)
    have hr_pos : 0 < r := lt_min (lt_min ht₀.1 (sub_pos.mpr ht₀.2)) (half_pos hδ)
    have hr_le_t₀ : r ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hr_le_T : r ≤ T - t₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hr_le_δ : r ≤ δ / 2 := min_le_right _ _
    let a : ℝ := t₀ - r; let b : ℝ := t₀ + r
    have ha0 : 0 ≤ a := by linarith
    have hbT : b ≤ T := by linarith
    have hab : a < b := by linarith
    let ψ : ℝ → ℝ := fun t ↦ if a ≤ t ∧ t ≤ b then ((t - a) * (b - t)) ^ 2 else 0
    let ψ' : ℝ → ℝ := fun t ↦
      if a ≤ t ∧ t ≤ b then 2 * ((t - a) * (b - t)) * (a + b - 2 * t) else 0
    obtain ⟨hψ_deriv, hψ'_cont⟩ := quadBump_hasDerivAt hab
    let Ξ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ ψ t • R t₀
    let Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ ψ' t • R t₀
    have hΞ0 : Ξ 0 = 0 := by
      have hψ0 : ψ 0 = 0 := by
        dsimp only [ψ]; split_ifs with h
        · have ha : a = 0 := by linarith
          rw [ha]; simp
        · rfl
      simp [Ξ, hψ0]
    have hΞT : Ξ T = 0 := by
      have hψT : ψ T = 0 := by
        dsimp only [ψ]; split_ifs with h
        · have hb : b = T := by linarith
          rw [hb]; simp
        · rfl
      simp [Ξ, hψT]
    have horth_bump := horth Ξ Ξ'
      (fun t ↦ isSkewMatrix_smul (ψ t) (hR_skew t₀ (Ioo_subset_Icc_self ht₀)))
      (fun t _ ↦ (hψ_deriv t).smul_const (R t₀))
      (hψ'_cont.smul continuous_const).continuousOn hΞ0 hΞT
    have hpt : ∀ t ∈ Icc 0 T, soInner (R t) (Ξ t) = ψ t * soInner (R t) (R t₀) := fun t _ ↦ by
      simp only [Ξ, soInner_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
    have hf_cont : ContinuousOn (fun t ↦ ψ t * soInner (R t) (R t₀)) (Icc 0 T) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hψ_deriv t).continuousAt).continuousOn.mul hcont_g
    have hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ ψ t * soInner (R t) (R t₀) := fun t ht ↦ by
      dsimp only [ψ]; split_ifs with h
      · have hbd := hball t ht (by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [h.1, hr_le_δ], by linarith [h.2, hr_le_δ]⟩)
        rw [Real.dist_eq, abs_lt] at hbd; exact mul_nonneg (sq_nonneg _) (by linarith)
      · simp
    have hψ_t0 : 0 < ψ t₀ := by
      simp only [ψ, show a ≤ t₀ by linarith, show t₀ ≤ b by linarith, and_self, ↓reduceIte]
      exact sq_pos_of_pos (mul_pos (by linarith) (by linarith))
    have hpos_int : 0 < ∫ t in (0 : ℝ)..T, ψ t * soInner (R t) (R t₀) :=
      intervalIntegral.integral_pos hT hf_cont (fun t ht ↦ hf_nn t (Ioc_subset_Icc_self ht))
        ⟨t₀, Ioo_subset_Icc_self ht₀, mul_pos hψ_t0 hc_pos⟩
    have hcongr : (∫ t in (0 : ℝ)..T, soInner (R t) (Ξ t)) =
        ∫ t in (0 : ℝ)..T, ψ t * soInner (R t) (R t₀) :=
      intervalIntegral.integral_congr fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; exact hpt t ht
    linarith
  intro t ht; by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hR_cont t ht (‖R t‖ / 2)
    (half_pos (norm_pos_iff.mpr hne))
  have ⟨s, hsIoo, hs_dist⟩ : ∃ s ∈ Ioo 0 T, dist s t < δ := by
    by_cases hmid : t < T / 2
    · refine ⟨t + min (T / 2) (δ / 2), ⟨by linarith [ht.1, lt_min (half_pos hT) (half_pos hδ)],
        by linarith [min_le_left (T / 2) (δ / 2)]⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (by linarith [lt_min (half_pos hT) (half_pos hδ)])]
      linarith [min_le_right (T / 2) (δ / 2)]
    · refine ⟨t - min (T / 3) (δ / 2), ⟨by linarith [min_le_left (T / 3) (δ / 2)],
        by linarith [ht.2, lt_min (show 0 < T / 3 by positivity) (half_pos hδ)]⟩, ?_⟩
      rw [Real.dist_eq, show t - min (T / 3) (δ / 2) - t = -min (T / 3) (δ / 2) by ring, abs_neg,
        abs_of_pos (lt_min (show 0 < T / 3 by positivity) (half_pos hδ))]
      linarith [min_le_right (T / 3) (δ / 2)]
  have hbd := hball s (Ioo_subset_Icc_self hsIoo) hs_dist
  rw [hIoo s hsIoo, dist_zero_left] at hbd
  linarith [norm_pos_iff.mpr hne]

/-- The derivative of a skew-symmetric matrix curve on `[0, T]` is skew-symmetric. -/
lemma isSkewMatrix_deriv_of_skew {n : ℕ} {T : ℝ} (hT : 0 < T)
    {U U' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (U t))
    (hUd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t) :
    ∀ t ∈ Icc 0 T, IsSkewMatrix (U' t) := fun t ht ↦ by
  have heq : Set.EqOn (fun τ ↦ -U τ) (fun τ ↦ (U τ)ᵀ) (Icc 0 T) :=
    fun τ hτ ↦ ((isSkewMatrix_iff _).mp (hU_skew τ hτ)).symm
  have h1 : HasDerivWithinAt (fun τ ↦ -U τ) (U' t)ᵀ (Icc 0 T) t :=
    (hasDerivAt_matrix_transpose (hUd t ht)).hasDerivWithinAt.congr heq (heq ht)
  have h2 : HasDerivWithinAt (fun τ ↦ -U τ) (-U' t) (Icc 0 T) t :=
    (hUd t ht).neg.hasDerivWithinAt
  exact (isSkewMatrix_iff _).mpr (uniqueDiffOn_Icc hT t ht |>.eq_deriv _ h1 h2)

end SharedVariationalCalculus

/-! ### 2. Euler–Poincaré Equivalence on `SO(n)` (eq. `RBLag_group.eqn`, L808–L820) -/

section EulerPoincareEquivalence

open scoped Matrix.Norms.Frobenius

/-- Left-invariance of `rigidBodyGroupLagrangian` on `SO(n)`: `L(Q, Q Ω) = l(Ω)`. -/
lemma rigidBodyGroupLagrangian_mul {n : ℕ} (lam : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) :
    rigidBodyGroupLagrangian lam Q (Q * Ω) = rigidBodyReducedLagrangian lam Ω := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ.1
  rw [rigidBodyGroupLagrangian_apply, Matrix.inv_eq_left_inv hQtQ, ← Matrix.mul_assoc, hQtQ,
    Matrix.one_mul]

private lemma smoothRigidBodyCost_varied_state_eq {n : ℕ} (lam : Fin n → ℝ) {T : ℝ}
    (hT : 0 < T) {Q U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ_SO : ∀ t ∈ Icc 0 T, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hQd : ∀ t ∈ Icc 0 T, HasDerivAt Q (Q t * U t) t)
    (hΞ_skew : ∀ t, IsSkewMatrix (Ξ t))
    (hΞd : ∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) (ε : ℝ) :
    smoothRigidBodyCost lam T (fun t ↦
      (Q t * NormedSpace.exp (ε • Ξ t))ᵀ *
        deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t) =
      smoothRigidBodyCost lam T (variedControl U Ξ Ξ' ε) := by
  simp only [smoothRigidBodyCost_apply]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hT.le] at ht
  obtain ⟨hd, halg⟩ := hasDerivAt_varied_state (hQ_SO t ht) (hQd t ht) (hΞ_skew t)
    (hΞd t ht) ε
  have hd_eq : deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t =
      (Q t * NormedSpace.exp (ε • Ξ t)) * variedControl U Ξ Ξ' ε t := hd.deriv
  rw [hd_eq]; dsimp only at halg; rw [halg]

private lemma hasDerivAt_rigidBodyGroupAction_variation {n : ℕ} (lam : Fin n → ℝ) {T : ℝ}
    (hT : 0 < T) {Q U Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ_SO : ∀ t ∈ Icc 0 T, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hQd : ∀ t ∈ Icc 0 T, HasDerivAt Q (Q t * U t) t)
    (hU_cont : ContinuousOn U (Icc 0 T))
    (hΞ_skew : ∀ t, IsSkewMatrix (Ξ t))
    (hΞd : ∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t)
    (hΞ'_cont : ContinuousOn Ξ' (Icc 0 T)) :
    HasDerivAt (fun ε : ℝ ↦
      ∫ t in (0 : ℝ)..T,
        rigidBodyGroupLagrangian lam (Q t * NormedSpace.exp (ε • Ξ t))
          (deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t))
      (∫ t in (0 : ℝ)..T,
        soInner (inertiaOp lam (U t)) (U t * Ξ t - Ξ t * U t + Ξ' t)) 0 := by
  have hΞ_cont : ContinuousOn Ξ (Icc 0 T) :=
    fun t ht ↦ (hΞd t ht).continuousAt.continuousWithinAt
  have hact_eq : (fun ε : ℝ ↦
      ∫ t in (0 : ℝ)..T,
        rigidBodyGroupLagrangian lam (Q t * NormedSpace.exp (ε • Ξ t))
          (deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) =
      fun ε : ℝ ↦ 2 * smoothRigidBodyCost lam T (variedControl U Ξ Ξ' ε) := by
    funext ε
    rw [smoothRigidBodyCost_apply, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT.le] at ht
    have hQε_SO : Q t * NormedSpace.exp (ε • Ξ t) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
      mul_mem (hQ_SO t ht) (exp_mem_SO_of_skew (isSkewMatrix_smul ε (hΞ_skew t)))
    obtain ⟨hd, _⟩ :=
      hasDerivAt_varied_state (hQ_SO t ht) (hQd t ht) (hΞ_skew t) (hΞd t ht) ε
    have hd_eq : deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t =
        (Q t * NormedSpace.exp (ε • Ξ t)) * variedControl U Ξ Ξ' ε t := hd.deriv
    rw [hd_eq, rigidBodyGroupLagrangian_mul lam hQε_SO, rigidBodyReducedLagrangian_apply]
    ring
  rw [hact_eq]
  have hvar := hasDerivAt_smoothRigidBodyCost_variation lam hT hU_cont hΞ_cont hΞ'_cont
  refine (hvar.const_mul (2 : ℝ)).congr_deriv ?_
  ring

/-- **Euler–Poincaré equivalence on `SO(n)` (eq. `RBLag_group.eqn`, L808–L820)**:
Let `T > 0` and let `(Q, U)` be a `C¹` trajectory in `SO(n) × so(n)` satisfying `Q̇ = Q U` on
`[0, T]`. Then `(Q, U)` is stationary for the left-invariant rigid-body action
`∫ t in 0..T, rigidBodyGroupLagrangian lam (Q(t)) (Q̇(t))` under all fixed-endpoint `C¹`
right-multiplicative variations `Q_ε(t) = Q(t) exp(ε Ξ(t))` (`Ξ(0) = Ξ(T) = 0`, `Ξ(t) ∈ so(n)`)
if and only if `(Q, J(U), U)` solves the classical Euler–Poincaré / rigid-body equations
`IsClassicalRigidBodySol lam (Icc 0 T) Q (fun t ↦ inertiaOp lam (U t)) U` (in particular under
`IsValidInertiaDiag lam` as in L801–L820). -/
theorem euler_poincare_rigid_body_iff {n : ℕ} {lam : Fin n → ℝ} {T : ℝ} (hT : 0 < T)
    {Q U U' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ_SO : ∀ t ∈ Icc 0 T, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hU_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (U t))
    (hQd : ∀ t ∈ Icc 0 T, HasDerivAt Q (Q t * U t) t)
    (hUd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t)
    (hU'_cont : ContinuousOn U' (Icc 0 T)) :
    (∀ (Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 → Ξ T = 0 →
      deriv (fun ε : ℝ ↦
        ∫ t in (0 : ℝ)..T,
          rigidBodyGroupLagrangian lam (Q t * NormedSpace.exp (ε • Ξ t))
            (deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 = 0) ↔
    IsClassicalRigidBodySol lam (Icc 0 T) Q (fun t ↦ inertiaOp lam (U t)) U := by
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ inertiaOp lam (U t)
  let M' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ inertiaOp lam (U' t)
  have hU_cont : ContinuousOn U (Icc 0 T) := fun t ht ↦ (hUd t ht).continuousAt.continuousWithinAt
  have hMd : ∀ t ∈ Icc 0 T, HasDerivAt M (M' t) t := fun t ht ↦ hasDerivAt_inertiaOp lam (hUd t ht)
  have hM'_cont : ContinuousOn M' (Icc 0 T) := by
    simpa only [Function.comp_def, inertiaOpCLM_apply] using
      (inertiaOpCLM lam).continuous.comp_continuousOn hU'_cont
  have hM_cont : ContinuousOn M (Icc 0 T) := by
    simpa only [Function.comp_def, inertiaOpCLM_apply] using
      (inertiaOpCLM lam).continuous.comp_continuousOn hU_cont
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ M' t - (M t * U t - U t * M t)
  have hvar_eq : ∀ (Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 → Ξ T = 0 →
      deriv (fun ε : ℝ ↦
        ∫ t in (0 : ℝ)..T,
          rigidBodyGroupLagrangian lam (Q t * NormedSpace.exp (ε • Ξ t))
            (deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 =
        -∫ t in (0 : ℝ)..T, soInner (R t) (Ξ t) := by
    intro Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT
    have hvar := hasDerivAt_rigidBodyGroupAction_variation lam hT hQ_SO hQd hU_cont
      hΞ_skew hΞd hΞ'_cont
    have hibp := integral_soInner_ibp hT hMd hM'_cont hU_cont hΞd hΞ'_cont
    have hT0 : soInner (M T) (Ξ T) = 0 := by
      rw [hΞT, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    have h00 : soInner (M 0) (Ξ 0) = 0 := by
      rw [hΞ0, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    rw [hT0, h00, sub_zero] at hibp
    dsimp only [R]; rw [hvar.deriv, hibp, zero_sub]
  constructor
  · intro hstat
    have hR_cont : ContinuousOn R (Icc 0 T) :=
      hM'_cont.sub ((hM_cont.mul hU_cont).sub (hU_cont.mul hM_cont))
    have hR_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (R t) := fun t ht ↦
      isSkewMatrix_sub (isSkewMatrix_inertiaOp lam (isSkewMatrix_deriv_of_skew hT hU_skew hUd t ht))
        (isSkewMatrix_comm (isSkewMatrix_inertiaOp lam (hU_skew t ht)) (hU_skew t ht))
    have horth : ∀ Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ,
        (∀ t, IsSkewMatrix (Ξ t)) →
        (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
        ContinuousOn Ξ' (Icc 0 T) →
        Ξ 0 = 0 → Ξ T = 0 →
        ∫ t in (0 : ℝ)..T, soInner (R t) (Ξ t) = 0 := by
      intro Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT
      have h1 := hvar_eq Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT
      rw [hstat Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT] at h1
      linarith
    have hR0 : ∀ t ∈ Icc 0 T, R t = 0 := eq_zero_of_orth_smooth_bumps hT hR_skew hR_cont horth
    rw [isClassicalRigidBodySol_iff]; intro t ht
    exact ⟨hU_skew t ht, rfl, hQd t ht, (sub_eq_zero.mp (hR0 t ht)) ▸ hMd t ht⟩
  · intro hcl Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT
    rw [hvar_eq Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT]
    have hR0 : ∀ t ∈ Icc 0 T, R t = 0 := fun t ht ↦ by
      obtain ⟨_, _, _, hMd_cl⟩ := (isClassicalRigidBodySol_iff lam (Icc 0 T) Q M U).mp hcl t ht
      have hMeq : M' t = M t * U t - U t * M t :=
        (uniqueDiffOn_Icc hT t ht).eq_deriv _ (hMd t ht).hasDerivWithinAt hMd_cl.hasDerivWithinAt
      exact sub_eq_zero.mpr hMeq
    have hint0 : (∫ t in (0 : ℝ)..T, soInner (R t) (Ξ t)) = 0 := by
      have hcon : (∫ t in (0 : ℝ)..T, soInner (R t) (Ξ t)) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hT.le] at ht
          rw [hR0 t ht, soInner_apply, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
      rw [hcon, intervalIntegral.integral_zero]
    rw [hint0, neg_zero]

end EulerPoincareEquivalence

/-! ### 3. Smooth Rigid Body Optimal Control (Proposition `srb1`, L848–L895) -/

section SmoothRigidBodyOptimalControl

open scoped Matrix.Norms.Frobenius

/-- **Proposition (`srb1`, L868–L882)**: Smooth rigid body optimal control on `SO(n)`.
Let `T > 0`, `IsValidInertiaDiag lam`, and let `(Q, U)` be a `C¹` trajectory in `SO(n) × so(n)`
satisfying `Q̇ = Q U` on `[0, T]`. Suppose `(Q, U)` is stationary for `smoothRigidBodyCost lam T`
under all fixed-endpoint `C¹` right-multiplicative `SO(n)` variations
`Q_ε(t) = Q(t) exp(ε Ξ(t))` (`Ξ(0) = Ξ(T) = 0`, `Ξ(t) ∈ so(n)`). Then:
1. `M(t) := J(U(t))` satisfies the classical rigid body equation `Ṁ = [M, U]` on `[0, T]`, so
   `(Q, M, U)` solves `IsClassicalRigidBodySol lam (Icc 0 T) Q M U`.
2. There exists a costate curve `P : ℝ → gl(n)` (explicitly `P(t) = (1 / 2) Q(0) M(0) Q(0)ᵀ Q(t)`)
   satisfying `IsSymRigidBodySol lam (Icc 0 T) Q P` and `U(t) = J⁻¹(Q(t)ᵀ P(t) - P(t)ᵀ Q(t))`.
3. If in addition `‖J(U(0))‖_op < 2`, then there exists a costate curve `P : ℝ → SO(n)` satisfying
   `IsSymRigidBodySol lam (Icc 0 T) Q P` and `U(t) = J⁻¹(Q(t)ᵀ P(t) - P(t)ᵀ Q(t))`. -/
theorem smooth_rigid_body_optimal_control {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsValidInertiaDiag lam) {T : ℝ} (hT : 0 < T)
    {Q U U' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ_SO : ∀ t ∈ Icc 0 T, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hU_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (U t))
    (hQd : ∀ t ∈ Icc 0 T, HasDerivAt Q (Q t * U t) t)
    (hUd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t)
    (hU'_cont : ContinuousOn U' (Icc 0 T))
    (hstat : ∀ (Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 → Ξ T = 0 →
      deriv (fun ε : ℝ ↦
        smoothRigidBodyCost lam T (fun t ↦
          (Q t * NormedSpace.exp (ε • Ξ t))ᵀ *
            deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 = 0) :
    let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ inertiaOp lam (U t)
    IsClassicalRigidBodySol lam (Icc 0 T) Q M U ∧
    (∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
      IsSymRigidBodySol lam (Icc 0 T) Q P ∧
      ∀ t ∈ Icc 0 T, U t = inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)) ∧
    (matOpNorm (M 0) < 2 →
      ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ,
        (∀ t ∈ Icc 0 T, P t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
        IsSymRigidBodySol lam (Icc 0 T) Q P ∧
        ∀ t ∈ Icc 0 T, U t = inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)) := by
  intro M
  let M' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ inertiaOp lam (U' t)
  have hU_cont : ContinuousOn U (Icc 0 T) := fun t ht ↦ (hUd t ht).continuousAt.continuousWithinAt
  have hMd : ∀ t ∈ Icc 0 T, HasDerivAt M (M' t) t := fun t ht ↦ hasDerivAt_inertiaOp lam (hUd t ht)
  have hM'_cont : ContinuousOn M' (Icc 0 T) := by
    simpa only [Function.comp_def, inertiaOpCLM_apply] using
      (inertiaOpCLM lam).continuous.comp_continuousOn hU'_cont
  have hM_cont : ContinuousOn M (Icc 0 T) := by
    simpa only [Function.comp_def, inertiaOpCLM_apply] using
      (inertiaOpCLM lam).continuous.comp_continuousOn hU_cont
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ M' t - (M t * U t - U t * M t)
  have hR_cont : ContinuousOn R (Icc 0 T) :=
    hM'_cont.sub ((hM_cont.mul hU_cont).sub (hU_cont.mul hM_cont))
  have hR_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (R t) := fun t ht ↦
    isSkewMatrix_sub (isSkewMatrix_inertiaOp lam (isSkewMatrix_deriv_of_skew hT hU_skew hUd t ht))
      (isSkewMatrix_comm (isSkewMatrix_inertiaOp lam (hU_skew t ht)) (hU_skew t ht))
  have horth : ∀ Ξ Ξ' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 → Ξ T = 0 →
      ∫ t in (0 : ℝ)..T, soInner (R t) (Ξ t) = 0 := by
    intro Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT
    have hΞ_cont : ContinuousOn Ξ (Icc 0 T) :=
      fun t ht ↦ (hΞd t ht).continuousAt.continuousWithinAt
    have hvar := hasDerivAt_smoothRigidBodyCost_variation lam hT hU_cont hΞ_cont hΞ'_cont
    have hd0 : deriv (fun ε ↦ smoothRigidBodyCost lam T (variedControl U Ξ Ξ' ε)) 0 = 0 := by
      have hcost_eq : (fun ε : ℝ ↦
          smoothRigidBodyCost lam T (fun t ↦
            (Q t * NormedSpace.exp (ε • Ξ t))ᵀ *
              deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) =
          fun ε : ℝ ↦ smoothRigidBodyCost lam T (variedControl U Ξ Ξ' ε) :=
        funext fun ε ↦ smoothRigidBodyCost_varied_state_eq lam hT hQ_SO hQd hΞ_skew hΞd ε
      simpa only [hcost_eq] using hstat Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT
    have hint0 : ∫ t in (0 : ℝ)..T, soInner (M t) (U t * Ξ t - Ξ t * U t + Ξ' t) = 0 := by
      have h1 := hvar.deriv; rw [hd0] at h1; linarith
    have hibp := integral_soInner_ibp hT hMd hM'_cont hU_cont hΞd hΞ'_cont
    have hT0 : soInner (M T) (Ξ T) = 0 := by
      rw [hΞT, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    have h00 : soInner (M 0) (Ξ 0) = 0 := by
      rw [hΞ0, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    rw [hT0, h00, sub_zero, hint0] at hibp
    change ∫ t in (0 : ℝ)..T, soInner (M' t - (M t * U t - U t * M t)) (Ξ t) = 0
    linarith
  have hR0 : ∀ t ∈ Icc 0 T, R t = 0 := eq_zero_of_orth_smooth_bumps hT hR_skew hR_cont horth
  have hcl : IsClassicalRigidBodySol lam (Icc 0 T) Q M U := by
    rw [isClassicalRigidBodySol_iff]; intro t ht
    exact ⟨hU_skew t ht, rfl, hQd t ht, (sub_eq_zero.mp (hR0 t ht)) ▸ hMd t ht⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hQMQT_deriv : ∀ t ∈ Icc 0 T, HasDerivAt (fun τ ↦ Q τ * M τ * (Q τ)ᵀ) 0 t := fun t ht ↦ by
    obtain ⟨hU, _, hQd_t, hMd_t⟩ := (isClassicalRigidBodySol_iff lam _ Q M U).mp hcl t ht
    refine ((hQd_t.fun_mul hMd_t).fun_mul (hasDerivAt_matrix_transpose hQd_t)).congr_deriv ?_
    rw [Matrix.transpose_mul, (isSkewMatrix_iff _).mp hU, Matrix.neg_mul, Matrix.mul_neg]
    noncomm_ring
  have hQMQT_const : ∀ t ∈ Icc 0 T, Q t * M t * (Q t)ᵀ = Q 0 * M 0 * (Q 0)ᵀ := fun t ht ↦
    eq_of_hasDerivAt_zero_on (convex_Icc 0 T).isPreconnected hQMQT_deriv h0_mem ht
  let C : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (Q 0 * M 0 * (Q 0)ᵀ)
  have hC_skew : Cᵀ = -C := by
    have hM0_skew : (M 0)ᵀ = -M 0 :=
      (isSkewMatrix_iff _).mp (isSkewMatrix_inertiaOp lam (hU_skew 0 h0_mem))
    simp only [C, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hM0_skew, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ C * Q t
  have hQP_eq : ∀ t ∈ Icc 0 T, (Q t)ᵀ * P t - (P t)ᵀ * Q t = M t := fun t ht ↦ by
    have hQtQ : (Q t)ᵀ * Q t = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (hQ_SO t ht).1
    have h1 : (Q t)ᵀ * P t - (P t)ᵀ * Q t = (2 : ℝ) • ((Q t)ᵀ * C * Q t) := by
      simp only [P, Matrix.transpose_mul, hC_skew, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add,
        two_smul, Matrix.mul_assoc]
    rw [h1]
    have h2 : (2 : ℝ) • ((Q t)ᵀ * C * Q t) = (Q t)ᵀ * (Q 0 * M 0 * (Q 0)ᵀ) * Q t := by
      simp only [C, Matrix.mul_smul, Matrix.smul_mul, smul_smul]; norm_num
    rw [h2, ← hQMQT_const t ht]
    calc (Q t)ᵀ * (Q t * M t * (Q t)ᵀ) * Q t
        = ((Q t)ᵀ * Q t) * M t * ((Q t)ᵀ * Q t) := by simp [Matrix.mul_assoc]
      _ = M t := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
  have hU_eq : ∀ t ∈ Icc 0 T, U t = inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t) := fun t ht ↦ by
    rw [hQP_eq t ht]; exact (inertiaOpInv_inertiaOp hlam (hU_skew t ht)).symm
  have hsym : IsSymRigidBodySol lam (Icc 0 T) Q P := by
    rw [isSymRigidBodySol_iff]; intro t ht; rw [← hU_eq t ht]
    exact ⟨hQd t ht, by simpa [P, Matrix.mul_assoc] using hasDerivAt_const_mul_matrix C (hQd t ht)⟩
  refine ⟨hcl, ⟨P, hsym, hU_eq⟩, fun hM0_lt ↦ ?_⟩
  obtain ⟨hlift, hsymSO⟩ := sym_rigid_body_of_classical_rigid_body_on_SM hlam
    (convex_Icc 0 T).isPreconnected h0_mem hcl (hQ_SO 0 h0_mem) hM0_lt
  refine ⟨fun t ↦ Q t * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M t)),
    fun t ht ↦ (hlift t ht).1, hsymSO, fun t ht ↦ ?_⟩
  rw [← (hlift t ht).2.2]; exact (inertiaOpInv_inertiaOp hlam (hU_skew t ht)).symm

/-- Concrete non-degenerate joint-hypothesis witness on `SO(2)` for
`smooth_rigid_body_optimal_control`: with `lam = ![1, 2]`, `T = 1`, constant nonzero angular
velocity `U₀ = !![0, -1/3; 1/3, 0] ∈ so(2)`, and uniform rotation `Q(t) = exp (t • U₀) ∈ SO(2)`,
all hypotheses of `smooth_rigid_body_optimal_control` hold along with `‖J(U(0))‖_op = 1 < 2`,
yielding both `gl(2)` and `SO(2)` costate curves. -/
theorem smooth_rigid_body_optimal_control_witness :
    let lam : Fin 2 → ℝ := ![1, 2]
    let T : ℝ := 1
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -(1 / 3); 1 / 3, 0]
    let U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ U₀
    let U' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • U₀)
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ inertiaOp lam (U t)
    IsValidInertiaDiag lam ∧ 0 < T ∧ U₀ ≠ 0 ∧
      (∀ t ∈ Icc 0 T, Q t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      (∀ t ∈ Icc 0 T, IsSkewMatrix (U t)) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt Q (Q t * U t) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t) ∧
      ContinuousOn U' (Icc 0 T) ∧
      (∀ (Ξ Ξ' : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ t, IsSkewMatrix (Ξ t)) →
        (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
        ContinuousOn Ξ' (Icc 0 T) →
        Ξ 0 = 0 → Ξ T = 0 →
        deriv (fun ε : ℝ ↦
          smoothRigidBodyCost lam T (fun t ↦
            (Q t * NormedSpace.exp (ε • Ξ t))ᵀ *
              deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 = 0) ∧
      matOpNorm (M 0) < 2 ∧
      IsClassicalRigidBodySol lam (Icc 0 T) Q M U ∧
      (∃ Pgl : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        IsSymRigidBodySol lam (Icc 0 T) Q Pgl ∧
        ∀ t ∈ Icc 0 T, U t = inertiaOpInv lam ((Q t)ᵀ * Pgl t - (Pgl t)ᵀ * Q t)) ∧
      (∃ PSO : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ t ∈ Icc 0 T, PSO t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
        IsSymRigidBodySol lam (Icc 0 T) Q PSO ∧
        ∀ t ∈ Icc 0 T, U t = inertiaOpInv lam ((Q t)ᵀ * PSO t - (PSO t)ᵀ * Q t)) := by
  intro lam T U₀ U U' Q M
  have hlam : IsValidInertiaDiag lam := by
    rw [isValidInertiaDiag_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢ <;> norm_num
  have hT : 0 < T := zero_lt_one
  have hU₀_ne : U₀ ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun h0 1) 0; simp [U₀] at h1
  have hU₀_skew : IsSkewMatrix U₀ := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [U₀]
  have hQ_SO : ∀ t ∈ Icc 0 T, Q t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    fun t _ ↦ exp_mem_SO_of_skew (isSkewMatrix_smul t hU₀_skew)
  have hU_skew : ∀ t ∈ Icc 0 T, IsSkewMatrix (U t) := fun _ _ ↦ hU₀_skew
  have hQd : ∀ t ∈ Icc 0 T, HasDerivAt Q (Q t * U t) t :=
    fun t _ ↦ hasDerivAt_exp_smul_const_mat U₀ t
  have hUd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t := fun t _ ↦ hasDerivAt_const t U₀
  have hU'_cont : ContinuousOn U' (Icc 0 T) := continuousOn_const
  have hM₀ : inertiaOp lam U₀ = !![(0 : ℝ), -1; 1, 0] := by
    ext i j; rw [inertiaOp_entry]; fin_cases i <;> fin_cases j <;> simp [U₀, lam] <;> ring
  have hstat : ∀ (Ξ Ξ' : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ t, IsSkewMatrix (Ξ t)) →
      (∀ t ∈ Icc 0 T, HasDerivAt Ξ (Ξ' t) t) →
      ContinuousOn Ξ' (Icc 0 T) →
      Ξ 0 = 0 → Ξ T = 0 →
      deriv (fun ε : ℝ ↦
        smoothRigidBodyCost lam T (fun t ↦
          (Q t * NormedSpace.exp (ε • Ξ t))ᵀ *
            deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) 0 = 0 := by
    intro Ξ Ξ' hΞ_skew hΞd hΞ'_cont hΞ0 hΞT
    have hΞ_cont : ContinuousOn Ξ (Icc 0 T) :=
      fun t ht ↦ (hΞd t ht).continuousAt.continuousWithinAt
    have hcost_eq : (fun ε : ℝ ↦
        smoothRigidBodyCost lam T (fun t ↦
          (Q t * NormedSpace.exp (ε • Ξ t))ᵀ *
            deriv (fun τ ↦ Q τ * NormedSpace.exp (ε • Ξ τ)) t)) =
        fun ε : ℝ ↦ smoothRigidBodyCost lam T (variedControl U Ξ Ξ' ε) :=
      funext fun ε ↦ smoothRigidBodyCost_varied_state_eq lam hT hQ_SO hQd hΞ_skew hΞd ε
    rw [hcost_eq]
    have hvar := hasDerivAt_smoothRigidBodyCost_variation lam hT (U := U) continuousOn_const
      hΞ_cont hΞ'_cont
    have hMd : ∀ t ∈ Icc 0 T, HasDerivAt M ((fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) t) t :=
      fun t _ ↦ hasDerivAt_const t (inertiaOp lam U₀)
    have hibp := integral_soInner_ibp hT (U := U) hMd continuousOn_const continuousOn_const
      hΞd hΞ'_cont
    have hT0 : soInner (M T) (Ξ T) = 0 := by
      rw [hΞT, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    have h00 : soInner (M 0) (Ξ 0) = 0 := by
      rw [hΞ0, soInner_apply, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    have hcomm : ∀ t, (0 : Matrix (Fin 2) (Fin 2) ℝ) - (M t * U t - U t * M t) = 0 := by
      intro t; change 0 - (inertiaOp lam U₀ * U₀ - U₀ * inertiaOp lam U₀) = 0
      rw [hM₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [U₀]
    have hint_zero : (∫ t in (0 : ℝ)..T,
        soInner ((0 : Matrix (Fin 2) (Fin 2) ℝ) - (M t * U t - U t * M t)) (Ξ t)) = 0 := by
      have hcon : (∫ t in (0 : ℝ)..T,
          soInner ((0 : Matrix (Fin 2) (Fin 2) ℝ) - (M t * U t - U t * M t)) (Ξ t)) =
          ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t _ ↦ by
          rw [hcomm t, soInner_apply, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
      rw [hcon, intervalIntegral.integral_zero]
    rw [hT0, h00, hint_zero, sub_zero, sub_zero] at hibp
    rw [hvar.deriv, hibp, mul_zero]
  have hM₀_norm : matOpNorm (M 0) < 2 := by
    change matOpNorm (inertiaOp lam U₀) < 2
    rw [hM₀]
    have hSO : !![(0 : ℝ), -1; 1, 0] ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]; norm_num
    linarith [matOpNorm_le_one_of_mem_SO hSO]
  obtain ⟨hcl, ⟨Pgl, hsym_gl, hU_gl⟩, hSO_ex⟩ :=
    smooth_rigid_body_optimal_control hlam hT hQ_SO hU_skew hQd hUd hU'_cont hstat
  obtain ⟨PSO, hPSO_SO, hsym_SO, hU_SO⟩ := hSO_ex hM₀_norm
  exact ⟨hlam, hT, hU₀_ne, hQ_SO, hU_skew, hQd, hUd, hU'_cont, hstat, hM₀_norm, hcl,
    ⟨Pgl, hsym_gl, hU_gl⟩, ⟨PSO, hPSO_SO, hsym_SO, hU_SO⟩⟩

end SmoothRigidBodyOptimalControl

end Papers.arxiv_2404_06556
