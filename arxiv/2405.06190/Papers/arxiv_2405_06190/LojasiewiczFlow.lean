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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2405_06190.MomentumCritical
public import Papers.arxiv_2405_06190.UnbalancedCritical
public import TauCeti.Analysis.Normed.Algebra.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Unconstrained Non-Normal Energy Gradient Flow and Łojasiewicz Distance Bounds

This module formalizes §2.3 and §2.4 of Needham and Shonkwiler, *Geometric Approaches to Matrix
Normalization and Graph Balancing* (`arXiv:2405.06190`, `main.tex:320-405`), under standard Lean
axioms.

## Main declarations

* Global $\theta = 3/4$ Łojasiewicz inequality for non-normal energy:
  `lojasiewicz_nonNormalEnergy`, `fisher_lojasiewicz_nonNormalEnergy`.
* Smoothness, Euler homogeneity, and global negative gradient flow:
  `contDiff_gradEnergy`, `hasFDerivAt_nonNormalEnergy`, `hasDerivAt_nonNormalEnergy_comp`,
  `inner_gradEnergy_self`, `inner_self_gradEnergy`, `existsUnique_energyFlow`, `energyFlow`,
  `energyFlow_zero`, `hasDerivAt_energyFlow`, `norm_energyFlow_le`,
  `energyFlow_eqOn_of_hasDerivWithinAt`, `continuousOn_energyFlow`, `energyFlow_add`,
  `energyFlow_eq_self_of_mem_normalMatrices`, `hasDerivAt_nonNormalEnergy_energyFlow`,
  `antitoneOn_nonNormalEnergy_energyFlow`, `nonNormalEnergy_energyFlow_le`.
* $\mathrm{SL}_d(\mathbb{C})$ conjugation orbit structure and flow invariants:
  `hasDerivAt_conj_exp_selfCommutator`, `hasDerivAt_four_smul_conj_exp_selfCommutator`,
  `energyFlow_eq_conj_sl`, `energyFlow_charpoly`, `energyFlow_roots_charpoly`,
  `energyFlow_eigNormSqSum`, `energyFlow_map_star`, `energyFlow_isRealMatrix`.
* Asymptotic limit, nilpotent/non-nilpotent dichotomy, Henrici scale change, and Łojasiewicz
  distance bounds:
  `tendsto_energyFlow`, `energyFlowLimit`, `tendsto_energyFlowLimit`,
  `energyFlowLimit_mem_normalMatrices`, `nonNormalEnergy_energyFlowLimit`,
  `energyFlowLimit_eq_self_of_mem_normalMatrices`, `energyFlowLimit_charpoly`,
  `energyFlowLimit_roots_charpoly`, `energyFlowLimit_eigNormSqSum`,
  `norm_sq_energyFlowLimit_eq_eigNormSqSum`, `energyFlowLimit_isRealMatrix`,
  `energyFlow_not_isNilpotent`, `energyFlow_bounded_away_from_zero_of_not_isNilpotent`,
  `energyFlowLimit_not_isNilpotent`, `energyFlowLimit_ne_zero_of_not_isNilpotent`,
  `energyFlowLimit_eq_zero_of_isNilpotent`, `energyFlowLimit_eq_zero_iff_isNilpotent`,
  `norm_sq_sub_energyFlowLimit_eq_normalityDepartureSq`, `norm_energyFlow_sub_le`,
  `norm_energyFlow_sub_limit_le`, `norm_sub_energyFlowLimit_le`,
  `exists_energyFlowLimit_dist_bound`.

## Source correspondence

* §2.3 (`eqn:gradient_flow`, `main.tex:322-326`): `existsUnique_energyFlow`, `energyFlow`,
  `energyFlow_zero`, `hasDerivAt_energyFlow`, `energyFlow_add`.
* §2.3 (`eq:gradient in orbit`, `main.tex:329-333`): `hasDerivAt_conj_exp_selfCommutator`,
  `hasDerivAt_four_smul_conj_exp_selfCommutator`, `energyFlow_eq_conj_sl`, `energyFlow_charpoly`,
  `energyFlow_eigNormSqSum`, `energyFlow_isRealMatrix`.
* §2.3 (`thm:unconstrained gradient flow`, `main.tex:334-342`): `tendsto_energyFlow`,
  `energyFlowLimit`, `tendsto_energyFlowLimit`, `energyFlowLimit_mem_normalMatrices`,
  `energyFlowLimit_charpoly`, `energyFlowLimit_roots_charpoly`, `energyFlowLimit_isRealMatrix`,
  `norm_sq_energyFlowLimit_eq_eigNormSqSum`.
* §2.3 (`cor:nilpotent_flow_to_zero`, `main.tex:345-347`):
  `energyFlow_bounded_away_from_zero_of_not_isNilpotent`, `energyFlowLimit_eq_zero_of_isNilpotent`,
  `energyFlowLimit_eq_zero_iff_isNilpotent`.
* §2.3 (`cor:henrici`, `main.tex:354-359`):
  `norm_sq_sub_energyFlowLimit_eq_normalityDepartureSq`.
* §2.4 (`prop:Lojasiewicz inequality`, `main.tex:367-372`): `lojasiewicz_nonNormalEnergy`,
  `fisher_lojasiewicz_nonNormalEnergy`.
* §2.4 (`eq:flow length bound`, `prop:distance bound`, `main.tex:374-398`):
  `norm_energyFlow_sub_le`, `norm_energyFlow_sub_limit_le`, `norm_sub_energyFlowLimit_le`,
  `exists_energyFlowLimit_dist_bound`.
* §3.1 (`eq:riemannian gradient`, `main.tex:466`): `inner_gradEnergy_self`,
  `inner_self_gradEnergy`.

## Formalization Notes

None in §2.3–2.4.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

/-! ### Global $\theta = 3/4$ Łojasiewicz Inequality for Non-Normal Energy -/

section LojasiewiczInequality

private lemma real_smul_conjTranspose {d : ℕ} (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    (r • M)ᴴ = r • Mᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

/-- **Global $\theta = 3/4$ Łojasiewicz inequality for non-normal energy**: for every
$A \in M_d(\mathbb{C})$, $c_d \, E(A)^{3/4} \le \|\nabla E(A)\|_{\mathrm{F}}$, proved by unitarily
diagonalizing the Hermitian commutator $A A^{\mathrm{H}} - A^{\mathrm{H}} A$ to reduce directly to
`lojasiewicz_unbalancedEnergy`. -/
theorem lojasiewicz_nonNormalEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    benergyLojasiewiczConst d * nonNormalEnergy A ^ (3 / 4 : ℝ) ≤ ‖gradEnergy A‖ := by
  set H : Matrix (Fin d) (Fin d) ℂ := A * Aᴴ - Aᴴ * A
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let u := hH.eigenvectorUnitary
  let U : Matrix (Fin d) (Fin d) ℂ := (u : Matrix (Fin d) (Fin d) ℂ)
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := u.2
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hU_right : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : H = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using
      hH.spectral_theorem
  have hUHU : Uᴴ * H * U = D := by
    calc Uᴴ * H * U
        = Uᴴ * (U * D * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * A * U
  have hB_ct : Bᴴ = Uᴴ * Aᴴ * U := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hB_comm : B * Bᴴ - Bᴴ * B = D := by
    have h1 : B * Bᴴ = Uᴴ * (A * Aᴴ) * U := by
      rw [hB_ct]
      calc (Uᴴ * A * U) * (Uᴴ * Aᴴ * U)
          = Uᴴ * A * (U * Uᴴ) * Aᴴ * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (A * Aᴴ) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : Bᴴ * B = Uᴴ * (Aᴴ * A) * U := by
      rw [hB_ct]
      calc (Uᴴ * Aᴴ * U) * (Uᴴ * A * U)
          = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Aᴴ * A) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc B * Bᴴ - Bᴴ * B
        = Uᴴ * (A * Aᴴ) * U - Uᴴ * (Aᴴ * A) * U := by rw [h1, h2]
      _ = Uᴴ * H * U := by simp only [H, Matrix.mul_sub, Matrix.sub_mul]
      _ = D := hUHU
  have hD_diag : Matrix.diagonal (B * Bᴴ - Bᴴ * B).diag = B * Bᴴ - Bᴴ * B := by
    rw [hB_comm]
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  have hBE : unbalancedEnergy B = nonNormalEnergy A := by
    rw [unbalancedEnergy_def, hD_diag, ← nonNormalEnergy_def]
    simpa only [B, star_eq_conjTranspose] using nonNormalEnergy_conj_unitary hU A
  have hgradB : gradBenergy B = Uᴴ * gradEnergy A * U := by
    rw [gradBenergy_def, hD_diag, gradEnergy_def]
    have hm1 : B * (B * Bᴴ - Bᴴ * B) = Uᴴ * (A * H) * U := by
      rw [hB_comm, ← hUHU]
      calc (Uᴴ * A * U) * (Uᴴ * H * U)
          = Uᴴ * A * (U * Uᴴ) * H * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (A * H) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hm2 : (B * Bᴴ - Bᴴ * B) * B = Uᴴ * (H * A) * U := by
      rw [hB_comm, ← hUHU]
      calc (Uᴴ * H * U) * (Uᴴ * A * U)
          = Uᴴ * H * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (H * A) * U := by rw [hU_right, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hm1, hm2]
    simp only [H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  have hnorm_grad : ‖gradBenergy B‖ = ‖gradEnergy A‖ := by
    rw [hgradB]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (Matrix.frobenius_norm_sq_conj_unitary U (gradEnergy A) hU)
  simpa only [hBE, hnorm_grad] using lojasiewicz_unbalancedEnergy B

local instance instCompleteSpaceComplexMatrixFrob (d : ℕ) :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℂ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℂ))

/-- **Fisher's Łojasiewicz inequality for non-normal energy**: there exist constants
$\varepsilon > 0$ and $c > 0$ such that for all $A \in M_d(\mathbb{C})$ with $E(A) < \varepsilon$,
$c \, E(A)^{3/4} \le \|\nabla E(A)\|_{\mathrm{F}}$. -/
theorem fisher_lojasiewicz_nonNormalEnergy (d : ℕ) :
    ∃ ε > 0, ∃ c > 0, ∀ A : Matrix (Fin d) (Fin d) ℂ,
      nonNormalEnergy A < ε → c * nonNormalEnergy A ^ (3 / 4 : ℝ) ≤ ‖gradient nonNormalEnergy A‖ :=
  ⟨1, zero_lt_one, benergyLojasiewiczConst d, benergyLojasiewiczConst_pos d, fun A _ ↦ by
    rw [gradient_nonNormalEnergy]
    exact lojasiewicz_nonNormalEnergy A⟩

end LojasiewiczInequality

/-! ### Global Negative Gradient Flow of Non-Normal Energy -/

section EnergyFlow

/-- The Euclidean gradient vector field `gradEnergy` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_gradEnergy (d : ℕ) : ContDiff ℝ ⊤ (gradEnergy (d := d)) := by
  let ctCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r M ↦ real_smul_conjTranspose r M }
  let mulCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ →L[ℝ]
      Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ A * B
            map_add' := Matrix.mul_add A
            map_smul' := fun r B ↦ by simp }
        map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
        map_smul' := fun r A ↦ by ext B i j; simp }
  have heq : (gradEnergy (d := d)) = fun A ↦
      (-4 : ℝ) •
        (mulCLM A (mulCLM A (ctCLM A) - mulCLM (ctCLM A) A) -
         mulCLM (mulCLM A (ctCLM A) - mulCLM (ctCLM A) A) A) :=
    funext gradEnergy_def
  rw [heq]
  have hH : ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦
      mulCLM A (ctCLM A) - mulCLM (ctCLM A) A) :=
    ((mulCLM.contDiff.comp contDiff_id).clm_apply ctCLM.contDiff).sub
      ((mulCLM.contDiff.comp ctCLM.contDiff).clm_apply contDiff_id)
  exact (((mulCLM.contDiff.comp contDiff_id).clm_apply hH).sub
    ((mulCLM.contDiff.comp hH).clm_apply contDiff_id)).const_smul (-4 : ℝ)

/-- Fréchet derivative of `nonNormalEnergy` at `A` under the Frobenius norm. -/
theorem hasFDerivAt_nonNormalEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasFDerivAt nonNormalEnergy (frobInnerSL (gradEnergy A)) A := by
  have heq : nonNormalEnergy (d := d) = fun X ↦ ‖X * Xᴴ - Xᴴ * X‖ ^ 2 :=
    funext nonNormalEnergy_def
  rw [heq]
  have hcomp := (hasFDerivAt_frobenius_norm_sq (A * Aᴴ - Aᴴ * A)).comp A
    (hasFDerivAt_selfCommutator A)
  refine hcomp.congr_fderiv ?_
  ext B
  change 2 * ⟪A * Aᴴ - Aᴴ * A, selfCommutatorFDeriv A B⟫_ℝ = ⟪gradEnergy A, B⟫_ℝ
  have h2smul : 2 * ⟪A * Aᴴ - Aᴴ * A, selfCommutatorFDeriv A B⟫_ℝ =
      ⟪(2 : ℝ) • (A * Aᴴ - Aᴴ * A), selfCommutatorFDeriv A B⟫_ℝ := by
    rw [Matrix.frobenius_inner_smul_left, conj_trivial]
  rw [h2smul, hasFDerivAt_selfCommutator_adjoint]
  have hherm : (A * Aᴴ - Aᴴ * A)ᴴ = A * Aᴴ - Aᴴ * A := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hsmul_ct : ((2 : ℝ) • (A * Aᴴ - Aᴴ * A))ᴴ = (2 : ℝ) • (A * Aᴴ - Aᴴ * A) := by
    rw [real_smul_conjTranspose, hherm]
  have hgrad :
      ((2 : ℝ) • (A * Aᴴ - Aᴴ * A) + ((2 : ℝ) • (A * Aᴴ - Aᴴ * A))ᴴ) * A -
          A * ((2 : ℝ) • (A * Aᴴ - Aᴴ * A) + ((2 : ℝ) • (A * Aᴴ - Aᴴ * A))ᴴ) =
        gradEnergy A := by
    rw [hsmul_ct, ← two_smul ℝ ((2 : ℝ) • (A * Aᴴ - Aᴴ * A)), smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      ← neg_sub (A * (A * Aᴴ - Aᴴ * A)) ((A * Aᴴ - Aᴴ * A) * A), smul_neg, ← neg_smul,
      gradEnergy_def]
    norm_num
  rw [hgrad]

/-- Chain rule for `nonNormalEnergy` along a differentiable curve
$\gamma : \mathbb{R} \to M_d(\mathbb{C})$. -/
theorem hasDerivAt_nonNormalEnergy_comp {d : ℕ} {γ : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {γ' : Matrix (Fin d) (Fin d) ℂ} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ nonNormalEnergy (γ s)) ⟪gradEnergy (γ t), γ'⟫_ℝ t :=
  (hasFDerivAt_nonNormalEnergy (γ t)).comp_hasDerivAt t hγ

/-- Euler homogeneity identity $\langle \nabla E(A), A \rangle_{\mathbb{R}} = 4 E(A)$ for the
quartic homogeneous functional `nonNormalEnergy`. -/
theorem inner_gradEnergy_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ⟪gradEnergy A, A⟫_ℝ = 4 * nonNormalEnergy A := by
  set H : Matrix (Fin d) (Fin d) ℂ := A * Aᴴ - Aᴴ * A
  have hH_ct : Hᴴ = H := by
    simp only [H, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hgrad_ct : (gradEnergy A)ᴴ = (-4 : ℝ) • (H * Aᴴ - Aᴴ * H) := by
    rw [gradEnergy_def, real_smul_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH_ct]
  rw [real_inner_comm, frobInner_eq_re_trace_conjTranspose_mul, hgrad_ct, Matrix.smul_mul,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have htr : (Aᴴ * H * A).trace = (H * (A * Aᴴ)).trace := by
    rw [Matrix.mul_assoc Aᴴ H A, Matrix.trace_mul_comm Aᴴ (H * A), Matrix.mul_assoc]
  have htr1 : (H * Aᴴ * A).trace = (H * (Aᴴ * A)).trace := by
    rw [Matrix.mul_assoc]
  have hdiff : (H * Aᴴ * A).trace.re - (Aᴴ * H * A).trace.re = -(Hᴴ * H).trace.re := by
    rw [htr1, htr, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, hH_ct]
    have hsub : Aᴴ * A - A * Aᴴ = -H := by simp only [H, neg_sub]
    rw [hsub, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  rw [hdiff, ← frobInner_eq_re_trace_conjTranspose_mul H H, real_inner_self_eq_norm_sq,
    nonNormalEnergy_def]
  ring

/-- Symmetric Euler identity $\langle A, \nabla E(A) \rangle_{\mathbb{R}} = 4 E(A)$. -/
theorem inner_self_gradEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ⟪A, gradEnergy A⟫_ℝ = 4 * nonNormalEnergy A := by
  rw [real_inner_comm, inner_gradEnergy_self]

/-- Global forward existence and uniqueness for the negative gradient flow of
`nonNormalEnergy`. -/
theorem existsUnique_energyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ γ : ℝ → Matrix (Fin d) (Fin d) ℂ,
      γ 0 = A₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ Set.univ ∧ γ t ∈ Metric.closedBall 0 ‖A₀‖ ∧
        HasDerivAt γ (-gradEnergy (γ t)) t) ∧
      ∀ δ : ℝ → Matrix (Fin d) (Fin d) ℂ, δ 0 = A₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          δ t ∈ Set.univ ∧ HasDerivWithinAt δ (-gradEnergy (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0) := by
  have hcd : ContDiffOn ℝ 1 (fun A : Matrix (Fin d) (Fin d) ℂ ↦ -gradEnergy A) Set.univ :=
    ((contDiff_gradEnergy d).neg.of_le (by simp)).contDiffOn
  let φ0 : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ := 0
  have hres := ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
    (E := Matrix (Fin d) (Fin d) ℂ) (U := Set.univ) isOpen_univ
    (v := fun A ↦ -gradEnergy A) hcd
    (W := fun A ↦ ‖A‖ ^ 2) (W' := fun A ↦ (2 : ℝ) • frobInnerSL A)
    (fun A _ ↦ hasFDerivAt_frobenius_norm_sq A)
    (fun A _ ↦ by
      change 2 * ⟪A, -gradEnergy A⟫_ℝ ≤ 0
      rw [inner_neg_right, inner_self_gradEnergy]
      linarith [nonNormalEnergy_nonneg A])
    φ0 (fun _ _ ↦ rfl) (Set.mem_univ A₀)
    (by
      convert isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℂ) ‖A₀‖ using 1
      ext x
      change (x ∈ Set.univ ∧ (0 : ℝ) = 0 ∧ ‖x‖ ^ 2 ≤ ‖A₀‖ ^ 2) ↔ x ∈ Metric.closedBall 0 ‖A₀‖
      simp [Metric.mem_closedBall, dist_zero_right, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)])
  rcases hres with ⟨γ, hγ0, hγsol, huniq⟩
  refine ⟨γ, hγ0, fun t ht ↦ ?_, huniq⟩
  have h1 := hγsol t ht
  exact ⟨h1.1, Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.2.2.1), h1.2.2.2⟩

/-- The global negative gradient flow $\Phi(A_0, t)$ of `nonNormalEnergy`. -/
def energyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Classical.choose (existsUnique_energyFlow d A₀) t

/-- Initial condition `energyFlow d A₀ 0 = A₀`. -/
@[simp]
theorem energyFlow_zero (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    energyFlow d A₀ 0 = A₀ :=
  (Classical.choose_spec (existsUnique_energyFlow d A₀)).1

/-- Differential equation `HasDerivAt (energyFlow d A₀) (-gradEnergy (energyFlow d A₀ t)) t` for
$t \ge 0$. -/
theorem hasDerivAt_energyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (energyFlow d A₀) (-gradEnergy (energyFlow d A₀ t)) t :=
  ((Classical.choose_spec (existsUnique_energyFlow d A₀)).2.1 t ht).2.2

/-- Forward Frobenius-norm bound `‖energyFlow d A₀ t‖ ≤ ‖A₀‖` for $t \ge 0$. -/
theorem norm_energyFlow_le (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖energyFlow d A₀ t‖ ≤ ‖A₀‖ := by
  simpa [energyFlow, Metric.mem_closedBall, dist_zero_right] using
    ((Classical.choose_spec (existsUnique_energyFlow d A₀)).2.1 t ht).2.1

/-- Forward uniqueness on $[0, \infty)$ for `energyFlow`. -/
theorem energyFlow_eqOn_of_hasDerivWithinAt {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    {δ : ℝ → Matrix (Fin d) (Fin d) ℂ} (hδ0 : δ 0 = A₀)
    (hδ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt δ (-gradEnergy (δ t)) (Set.Ici 0) t) :
    Set.EqOn δ (energyFlow d A₀) (Set.Ici 0) :=
  (Classical.choose_spec (existsUnique_energyFlow d A₀)).2.2 δ hδ0 fun t ht ↦
    ⟨Set.mem_univ _, hδ t ht⟩

/-- Continuity of `energyFlow d A₀` on $[0, \infty)$. -/
theorem continuousOn_energyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousOn (energyFlow d A₀) (Set.Ici 0) := fun _ ht ↦
  (hasDerivAt_energyFlow d A₀ ht).continuousAt.continuousWithinAt

/-- Semigroup property of `energyFlow` on $[0, \infty)$:
$\Phi(A_0, t + s) = \Phi(\Phi(A_0, t), s)$ for $t, s \ge 0$. -/
theorem energyFlow_add {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) :
    energyFlow d A₀ (t + s) = energyFlow d (energyFlow d A₀ t) s := by
  let δ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u ↦ energyFlow d A₀ (t + u)
  have hδ0 : δ 0 = energyFlow d A₀ t := by simp [δ]
  have hδ : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivWithinAt δ (-gradEnergy (δ u)) (Set.Ici 0) u :=
    fun u hu ↦ by
      have htu : 0 ≤ t + u := add_nonneg ht hu
      exact ((hasDerivAt_energyFlow d A₀ htu).comp_const_add t u).hasDerivWithinAt
  exact energyFlow_eqOn_of_hasDerivWithinAt hδ0 hδ hs

/-- Every normal matrix is a stationary point of `energyFlow` on $[0, \infty)$. -/
theorem energyFlow_eq_self_of_mem_normalMatrices {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ normalMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    energyFlow d A₀ t = A₀ := by
  have hg0 : -gradEnergy A₀ = 0 := by rw [neg_eq_zero, gradEnergy_eq_zero_iff]; exact hA₀
  have heq := energyFlow_eqOn_of_hasDerivWithinAt (δ := fun _ ↦ A₀) rfl fun u _ ↦ by
    rw [hg0]
    exact (hasDerivAt_const u A₀).hasDerivWithinAt
  exact (heq ht).symm

/-- Time derivative of `nonNormalEnergy` along `energyFlow`:
$\frac{d}{dt} E(\Phi(A_0, t)) = -\|\nabla E(\Phi(A_0, t))\|_{\mathrm{F}}^2$ for $t \ge 0$. -/
theorem hasDerivAt_nonNormalEnergy_energyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ nonNormalEnergy (energyFlow d A₀ s))
      (-‖gradEnergy (energyFlow d A₀ t)‖ ^ 2) t := by
  refine (hasDerivAt_nonNormalEnergy_comp (hasDerivAt_energyFlow d A₀ ht)).congr_deriv ?_
  rw [inner_neg_right, real_inner_self_eq_norm_sq]

/-- `nonNormalEnergy` is non-increasing along `energyFlow` on $[0, \infty)$. -/
theorem antitoneOn_nonNormalEnergy_energyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    AntitoneOn (fun t ↦ nonNormalEnergy (energyFlow d A₀ t)) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦ -‖gradEnergy (energyFlow d A₀ t)‖ ^ 2)
    ((contDiff_nonNormalEnergy d).continuous.continuousOn.comp (continuousOn_energyFlow A₀)
      (Set.mapsTo_univ _ _))
    (fun t ht ↦ ?_) (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _))
  rw [interior_Ici] at ht
  exact (hasDerivAt_nonNormalEnergy_energyFlow A₀ (le_of_lt ht)).hasDerivWithinAt

/-- Monotonicity inequality $E(\Phi(A_0, t)) \le E(\Phi(A_0, s))$ for $0 \le s \le t$. -/
theorem nonNormalEnergy_energyFlow_le {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    nonNormalEnergy (energyFlow d A₀ t) ≤ nonNormalEnergy (energyFlow d A₀ s) :=
  antitoneOn_nonNormalEnergy_energyFlow A₀ hs (hs.trans hst) hst

end EnergyFlow

/-! ### $\mathrm{SL}_d(\mathbb{C})$ Conjugation Orbit and Flow Invariants -/

section OrbitConjugation

/-- Local rational normed-algebra structure on $M_d(\mathbb{C})$ under the Frobenius norm. -/
local instance instFrobNormedAlgebraRat (d : ℕ) :
    NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- Infinitesimal $\mathrm{SL}_d(\mathbb{C})$ conjugation derivative:
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0}
e^{\varepsilon (A A^{\mathrm{H}} - A^{\mathrm{H}} A)} A
e^{-\varepsilon (A A^{\mathrm{H}} - A^{\mathrm{H}} A)} = \frac{1}{4}\,\nabla E(A)$. -/
theorem hasDerivAt_conj_exp_selfCommutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt
      (fun ε : ℝ ↦
        NormedSpace.exp (ε • (A * Aᴴ - Aᴴ * A)) * A *
          NormedSpace.exp ((-ε) • (A * Aᴴ - Aᴴ * A)))
      ((1 / 4 : ℝ) • gradEnergy A) 0 := by
  set H := A * Aᴴ - Aᴴ * A
  have hfun :
      (fun ε : ℝ ↦ NormedSpace.exp (ε • H) * A * NormedSpace.exp ((-ε) • H)) =
        fun ε : ℝ ↦ NormedSpace.exp (ε • H) * A * NormedSpace.exp (ε • (-H)) := by
    ext ε
    rw [neg_smul, smul_neg]
  rw [hfun]
  refine (TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg H A).congr_deriv ?_
  rw [gradEnergy_def, smul_smul]
  ext i j
  simp only [H, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
  push_cast
  ring

/-- Scaled infinitesimal conjugation identity matching
$\nabla E(A) = 4 \left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0}
e^{\varepsilon (A A^{\mathrm{H}} - A^{\mathrm{H}} A)} A
e^{-\varepsilon (A A^{\mathrm{H}} - A^{\mathrm{H}} A)}$. -/
theorem hasDerivAt_four_smul_conj_exp_selfCommutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt
      (fun ε : ℝ ↦ (4 : ℝ) •
        (NormedSpace.exp (ε • (A * Aᴴ - Aᴴ * A)) * A *
          NormedSpace.exp ((-ε) • (A * Aᴴ - Aᴴ * A))))
      (gradEnergy A) 0 := by
  refine ((hasDerivAt_conj_exp_selfCommutator A).const_smul (4 : ℝ)).congr_deriv ?_
  rw [smul_smul]
  norm_num

private def entryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma hasDerivAt_energyFlow_entry {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (ht : 0 ≤ t) (i j : Fin d) :
    HasDerivAt (fun s ↦ energyFlow d A₀ s i j) (-gradEnergy (energyFlow d A₀ t) i j) t :=
  (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_energyFlow d A₀ ht)

private lemma continuousOn_energyFlow_entry {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ContinuousOn (fun s ↦ energyFlow d A₀ s i j) (Set.Ici 0) :=
  (entryCLM i j).continuous.continuousOn.comp (continuousOn_energyFlow A₀) (Set.mapsTo_univ _ _)

end OrbitConjugation

section SLConjugationOperatorAux

open scoped Matrix.Norms.Operator

private lemma energyFlow_eq_conj_sl_aux {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ g : Matrix.SpecialLinearGroup (Fin d) ℂ,
      energyFlow d A₀ t =
        (g : Matrix (Fin d) (Fin d) ℂ) * A₀ * (g : Matrix (Fin d) (Fin d) ℂ)⁻¹ := by
  let ofCLM : (Fin d → Fin d → ℂ) →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hflow_cont_Ici : ContinuousOn (energyFlow d A₀) (Set.Ici 0) := by
    have hpi : ContinuousOn (fun s : ℝ ↦ fun i j : Fin d ↦ energyFlow d A₀ s i j) (Set.Ici 0) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ continuousOn_energyFlow_entry A₀ i j
    exact ofCLM.continuous.comp_continuousOn hpi
  have hflow_deriv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivAt (energyFlow d A₀) (-gradEnergy (energyFlow d A₀ τ)) τ := fun τ hτ ↦ by
    have hpi : HasDerivAt (fun s : ℝ ↦ fun i j : Fin d ↦ energyFlow d A₀ s i j)
        (fun i j : Fin d ↦ -gradEnergy (energyFlow d A₀ τ) i j) τ :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_energyFlow_entry A₀ hτ i j
    exact ofCLM.hasFDerivAt.comp_hasDerivAt τ hpi
  let Aext : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ energyFlow d A₀ (max τ 0)
  have hAext_cont : Continuous Aext :=
    hflow_cont_Ici.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
  let ctCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r M ↦ real_smul_conjTranspose r M }
  let p : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun τ ↦ (-4 : ℝ) • (Aext τ * (Aext τ)ᴴ - (Aext τ)ᴴ * Aext τ)
  have hp_cont : Continuous p := by
    change Continuous (fun τ ↦ (-4 : ℝ) • (Aext τ * ctCLM (Aext τ) - ctCLM (Aext τ) * Aext τ))
    exact ((hAext_cont.mul (ctCLM.continuous.comp hAext_cont)).sub
      ((ctCLM.continuous.comp hAext_cont).mul hAext_cont)).const_smul (-4 : ℝ)
  have hp_trace : ∀ τ : ℝ, (p τ).trace = 0 := fun τ ↦ by
    simp only [p, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm (Aext τ), sub_self,
      smul_zero]
  let G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ TauCeti.linearPropagator p τ 0
  let K : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ TauCeti.linearPropagator p 0 τ
  have hG0 : G 0 = 1 := TauCeti.linearPropagator_self hp_cont 0
  have hK0 : K 0 = 1 := TauCeti.linearPropagator_self hp_cont 0
  have hGK : ∀ τ : ℝ, G τ * K τ = 1 := fun τ ↦ TauCeti.linearPropagator_mul_swap hp_cont τ 0
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G (p τ * G τ) τ := fun τ ↦
    TauCeti.hasDerivAt_linearPropagator_left hp_cont τ 0
  have hK_deriv : ∀ τ : ℝ, HasDerivAt K (-(K τ * p τ)) τ := fun τ ↦
    TauCeti.hasDerivAt_linearPropagator_right hp_cont 0 τ
  have hdet_deriv : ∀ τ : ℝ, HasDerivAt (fun s ↦ (G s).det) 0 τ := fun τ ↦ by
    have hd := Matrix.hasDerivAt_det_of_mul_left (ι := ℝ) (𝕜 := ℂ) (hG_deriv τ)
    rwa [hp_trace τ, zero_mul] at hd
  have hdet_const : ∀ τ : ℝ, (G τ).det = 1 := fun τ ↦ by
    have heq := is_const_of_deriv_eq_zero (fun s ↦ (hdet_deriv s).differentiableAt)
      (fun s ↦ (hdet_deriv s).deriv) τ 0
    rwa [hG0, Matrix.det_one] at heq
  let Ψ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ K τ * energyFlow d A₀ τ * G τ
  have hG_cont : Continuous G :=
    (TauCeti.continuous_linearPropagator hp_cont).comp (continuous_id.prodMk continuous_const)
  have hK_cont : Continuous K :=
    (TauCeti.continuous_linearPropagator hp_cont).comp (continuous_const.prodMk continuous_id)
  have hΨ_cont : ContinuousOn Ψ (Set.Ici 0) :=
    (hK_cont.continuousOn.mul hflow_cont_Ici).mul hG_cont.continuousOn
  have hΨ_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt Ψ 0 τ := fun τ hτ ↦ by
    set Aτ := energyFlow d A₀ τ
    set M := Aτ * Aτᴴ - Aτᴴ * Aτ
    have hpτ : p τ = (-4 : ℝ) • M := by
      simp only [p, Aext, max_eq_left hτ.le, Aτ, M]
    have hgrad_eq : -gradEnergy Aτ = p τ * Aτ - Aτ * p τ := by
      rw [hpτ, gradEnergy_def]
      change -((-4 : ℝ) • (Aτ * M - M * Aτ)) = ((-4 : ℝ) • M) * Aτ - Aτ * ((-4 : ℝ) • M)
      rw [Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
      push_cast
      ring
    have hKA := (hK_deriv τ).mul (hflow_deriv τ hτ.le)
    refine (hKA.mul (hG_deriv τ)).congr_deriv ?_
    change (-(K τ * p τ) * Aτ + K τ * (-gradEnergy Aτ)) * G τ +
      (K τ * Aτ) * (p τ * G τ) = 0
    rw [hgrad_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hΨ_eq : Ψ t = A₀ := by
    have hΨ0 : Ψ 0 = A₀ := by simp [Ψ, hK0, hG0]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hΨ0
    · have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), Ψ x = Ψ y :=
        fun x hx y hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun z hz ↦ (hΨ_deriv z hz).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ (hΨ_deriv z hz).deriv) hx hy
      have hlim := (hΨ_cont 0 le_rfl).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      have hconst_ev : Filter.Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ t)) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ h1 t ht_pos y hy)
      exact (tendsto_nhds_unique hlim hconst_ev).symm.trans hΨ0
  have hG_inv : (G t)⁻¹ = K t := Matrix.inv_eq_right_inv (hGK t)
  refine ⟨⟨G t, hdet_const t⟩, ?_⟩
  change energyFlow d A₀ t = G t * A₀ * (G t)⁻¹
  calc energyFlow d A₀ t
      = 1 * energyFlow d A₀ t * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (G t * K t) * energyFlow d A₀ t * (G t * K t) := by rw [hGK t]
    _ = G t * Ψ t * K t := by simp only [Ψ, Matrix.mul_assoc]
    _ = G t * A₀ * (G t)⁻¹ := by rw [hΨ_eq, hG_inv]

end SLConjugationOperatorAux

section FlowInvariants

/-- **$\mathrm{SL}_d(\mathbb{C})$ conjugation along `energyFlow`**: for every $t \ge 0$,
$\Phi(A_0, t) = g A_0 g^{-1}$ for some $g \in \mathrm{SL}_d(\mathbb{C})$. -/
theorem energyFlow_eq_conj_sl {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ g : Matrix.SpecialLinearGroup (Fin d) ℂ,
      energyFlow d A₀ t =
        (g : Matrix (Fin d) (Fin d) ℂ) * A₀ * (g : Matrix (Fin d) (Fin d) ℂ)⁻¹ :=
  energyFlow_eq_conj_sl_aux A₀ ht

/-- Characteristic polynomial invariance along `energyFlow` for $t \ge 0$. -/
theorem energyFlow_charpoly {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (energyFlow d A₀ t).charpoly = A₀.charpoly := by
  obtain ⟨g, hg⟩ := energyFlow_eq_conj_sl A₀ ht
  have hgg : (g : Matrix (Fin d) (Fin d) ℂ)⁻¹ * (g : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.nonsing_inv_mul (g : Matrix (Fin d) (Fin d) ℂ) (by rw [g.2]; exact isUnit_one)
  rw [hg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hgg, Matrix.one_mul]

/-- Eigenvalue multiset invariance along `energyFlow` for $t \ge 0$. -/
theorem energyFlow_roots_charpoly {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (energyFlow d A₀ t).charpoly.roots = A₀.charpoly.roots := by
  rw [energyFlow_charpoly A₀ ht]

/-- Invariance of $s(A) = \sum_i |\lambda_i|^2$ along `energyFlow` for $t \ge 0$. -/
theorem energyFlow_eigNormSqSum {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    eigNormSqSum (energyFlow d A₀ t) = eigNormSqSum A₀ := by
  rw [eigNormSqSum_def, eigNormSqSum_def, energyFlow_charpoly A₀ ht]

private lemma gradEnergy_map_star {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (gradEnergy A).map star = gradEnergy (A.map star) := by
  have hmul : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, (X * Y).map star = X.map star * Y.map star :=
    fun X Y ↦ Matrix.map_mul (f := (starRingEnd ℂ : ℂ →+* ℂ))
  have hct : ∀ X : Matrix (Fin d) (Fin d) ℂ, (Xᴴ).map star = (X.map star)ᴴ := fun X ↦ by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hsub : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, (X - Y).map star = X.map star - Y.map star :=
    fun X Y ↦ by ext i j; simp
  have hsmul : ∀ (r : ℝ) (X : Matrix (Fin d) (Fin d) ℂ), (r • X).map star = r • X.map star :=
    fun r X ↦ by ext i j; simp [Complex.real_smul]
  rw [gradEnergy_def, gradEnergy_def, hsmul, hsub, hmul, hmul, hsub, hmul, hmul, hct]

/-- Entrywise complex conjugation commutes with `energyFlow` for $t \ge 0$. -/
theorem energyFlow_map_star {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (energyFlow d A₀ t).map star = energyFlow d (A₀.map star) t := by
  let mapStarCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.map star
        map_add' := fun M N ↦ by ext i j; simp
        map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] }
  let δ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ mapStarCLM (energyFlow d A₀ τ)
  have hδ0 : δ 0 = A₀.map star := by simp [δ, mapStarCLM]
  have hδ : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivWithinAt δ (-gradEnergy (δ τ)) (Set.Ici 0) τ :=
    fun τ hτ ↦ by
      have hd := mapStarCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_energyFlow d A₀ hτ)
      have heq : mapStarCLM (-gradEnergy (energyFlow d A₀ τ)) = -gradEnergy (δ τ) := by
        rw [map_neg]
        exact congrArg Neg.neg (gradEnergy_map_star (energyFlow d A₀ τ))
      exact (hd.congr_deriv heq).hasDerivWithinAt
  exact energyFlow_eqOn_of_hasDerivWithinAt hδ0 hδ ht

/-- Real matrices are invariant under `energyFlow` for $t \ge 0$. -/
theorem energyFlow_isRealMatrix {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : IsRealMatrix A₀) {t : ℝ} (ht : 0 ≤ t) :
    IsRealMatrix (energyFlow d A₀ t) := by
  have hA₀_star : A₀.map star = A₀ := by
    ext i j
    simpa [Matrix.map_apply, RCLike.star_def, Complex.conj_eq_iff_im] using hA₀ i j
  have hflow_star : (energyFlow d A₀ t).map star = energyFlow d A₀ t := by
    rw [energyFlow_map_star A₀ ht, hA₀_star]
  intro i j
  have hij := congrFun (congrFun hflow_star i) j
  simpa [Matrix.map_apply, RCLike.star_def, Complex.conj_eq_iff_im] using hij

end FlowInvariants

/-! ### Convergence, Limit API, Nilpotent/Henrici Corollaries, and Distance Bounds -/

section ConvergenceAndBounds

private lemma norm_energyFlow_sub_le_of_pos {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t)
    (hpos : ∀ τ ∈ Set.Icc s t, 0 < nonNormalEnergy (energyFlow d A₀ τ)) :
    ‖energyFlow d A₀ t - energyFlow d A₀ s‖ ≤
      (4 / benergyLojasiewiczConst d) * nonNormalEnergy (energyFlow d A₀ s) ^ (1 / 4 : ℝ) -
        (4 / benergyLojasiewiczConst d) * nonNormalEnergy (energyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  set γ := energyFlow d A₀
  set c := benergyLojasiewiczConst d
  have hc : 0 < c := benergyLojasiewiczConst_pos d
  have hcont_grad : Continuous (gradEnergy (d := d)) := (contDiff_gradEnergy d).continuous
  have hcont_flow : ContinuousOn γ (Set.Ici 0) := continuousOn_energyFlow A₀
  have hsub_Ici : Set.uIcc s t ⊆ Set.Ici 0 := fun τ hτ ↦
    hs.trans ((Set.uIcc_of_le hst).symm ▸ hτ).1
  have huIcc : Set.uIcc s t = Set.Icc s t := Set.uIcc_of_le hst
  let Ψ : ℝ → ℝ := fun τ ↦ (4 / c) * nonNormalEnergy (γ τ) ^ (1 / 4 : ℝ)
  let Ψ' : ℝ → ℝ :=
    fun τ ↦ -(1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖gradEnergy (γ τ)‖ ^ 2
  have hΨ_deriv : ∀ τ ∈ Set.uIcc s t, HasDerivAt Ψ (Ψ' τ) τ := fun τ hτ ↦ by
    have hf_pos := hpos τ (huIcc ▸ hτ)
    have hf_d := hasDerivAt_nonNormalEnergy_energyFlow A₀ (hsub_Ici hτ)
    refine ((hf_d.rpow_const (Or.inl hf_pos.ne')).const_mul (4 / c)).congr_deriv ?_
    dsimp only [Ψ']
    rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]
    ring
  have hΨ'_cont : ContinuousOn Ψ' (Set.uIcc s t) := by
    have hE_cont : ContinuousOn (fun τ ↦ nonNormalEnergy (γ τ)) (Set.uIcc s t) :=
      (contDiff_nonNormalEnergy d).continuous.continuousOn.comp (hcont_flow.mono hsub_Ici)
        (Set.mapsTo_univ _ _)
    have hrpow_cont : ContinuousOn (fun τ ↦ nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ))
        (Set.uIcc s t) :=
      hE_cont.rpow_const fun τ hτ ↦ Or.inl (hpos τ (huIcc ▸ hτ)).ne'
    exact (continuousOn_const.mul hrpow_cont).mul
      ((hcont_grad.norm.pow 2).continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _))
  have hgrad_le : ∀ τ ∈ Set.Icc s t, ‖gradEnergy (γ τ)‖ ≤ -Ψ' τ := fun τ hτ ↦ by
    have hf_pos := hpos τ hτ
    have hloj := lojasiewicz_nonNormalEnergy (γ τ)
    have hmul1 : (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) *
        (c * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ)) ≤
        (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖gradEnergy (γ τ)‖ :=
      mul_le_mul_of_nonneg_left hloj
        (mul_nonneg (one_div_nonneg.mpr hc.le) (Real.rpow_nonneg hf_pos.le _))
    have hcancel : (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) *
        (c * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ)) = 1 := by
      calc (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) *
            (c * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ))
          = ((1 / c) * c) *
              (nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * nonNormalEnergy (γ τ) ^ (3 / 4 : ℝ)) := by
            ring
        _ = 1 * 1 := by
            rw [one_div_mul_cancel hc.ne', ← Real.rpow_add hf_pos]
            norm_num
        _ = 1 := one_mul 1
    rw [hcancel] at hmul1
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (gradEnergy (γ τ)))
    dsimp only [Ψ']
    linarith [show 1 * ‖gradEnergy (γ τ)‖ = ‖gradEnergy (γ τ)‖ from one_mul _,
      show (1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖gradEnergy (γ τ)‖ *
        ‖gradEnergy (γ τ)‖ =
        -(-(1 / c) * nonNormalEnergy (γ τ) ^ (-3 / 4 : ℝ) * ‖gradEnergy (γ τ)‖ ^ 2) by ring]
  have hcont_v : ContinuousOn (fun τ ↦ -gradEnergy (γ τ)) (Set.uIcc s t) :=
    hcont_grad.neg.continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _)
  have hFTC_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_energyFlow d A₀ (hsub_Ici hτ)) hcont_v.intervalIntegrable
  have hcont_n : ContinuousOn (fun τ ↦ ‖gradEnergy (γ τ)‖) (Set.uIcc s t) :=
    hcont_grad.norm.continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _)
  have hFTC_Ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ (hΨ_deriv τ hτ).neg) hΨ'_cont.neg.intervalIntegrable
  calc ‖γ t - γ s‖
      = ‖∫ τ in s..t, (-gradEnergy (γ τ))‖ := by rw [hFTC_γ]
    _ ≤ ∫ τ in s..t, ‖gradEnergy (γ τ)‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hst
          (Filter.Eventually.of_forall fun _ _ ↦ by rw [norm_neg])
          hcont_n.intervalIntegrable
    _ ≤ ∫ τ in s..t, (-Ψ' τ) :=
        intervalIntegral.integral_mono_on hst hcont_n.intervalIntegrable
          hΨ'_cont.neg.intervalIntegrable fun τ hτ ↦ hgrad_le τ ⟨hτ.1, hτ.2⟩
    _ = -Ψ t - -Ψ s := hFTC_Ψ
    _ = Ψ s - Ψ t := by ring

/-- **Finite-horizon Łojasiewicz displacement bound**: for all $0 \le s \le t$,
$\|\Phi(A_0, t) - \Phi(A_0, s)\|_{\mathrm{F}} \le
\frac{4}{c_d}\big(E(\Phi(A_0, s))^{1/4} - E(\Phi(A_0, t))^{1/4}\big)$. -/
theorem norm_energyFlow_sub_le {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖energyFlow d A₀ t - energyFlow d A₀ s‖ ≤
      (4 / benergyLojasiewiczConst d) * nonNormalEnergy (energyFlow d A₀ s) ^ (1 / 4 : ℝ) -
        (4 / benergyLojasiewiczConst d) * nonNormalEnergy (energyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  set γ := energyFlow d A₀
  set c := benergyLojasiewiczConst d
  have hc : 0 < c := benergyLojasiewiczConst_pos d
  by_cases hex0 : ∃ τ ∈ Set.Icc s t, nonNormalEnergy (γ τ) = 0
  · obtain ⟨τ₀, hτ₀, hE0⟩ := hex0
    let S₀ : Set ℝ := {τ ∈ Set.Icc s t | nonNormalEnergy (γ τ) = 0}
    have hE_cont : ContinuousOn (fun τ ↦ nonNormalEnergy (γ τ)) (Set.Icc s t) :=
      (contDiff_nonNormalEnergy d).continuous.continuousOn.comp
        ((continuousOn_energyFlow A₀).mono fun τ hτ ↦ hs.trans hτ.1) (Set.mapsTo_univ _ _)
    have hS₀_closed : IsClosed S₀ :=
      hE_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let tstar : ℝ := sInf S₀
    have htstar_mem : tstar ∈ S₀ :=
      hS₀_closed.csInf_mem ⟨τ₀, hτ₀, hE0⟩ ⟨s, fun _ h ↦ h.1.1⟩
    have htstar_norm : γ tstar ∈ normalMatrices d := by
      rw [mem_normalMatrices_iff, ← nonNormalEnergy_eq_zero_iff]
      exact htstar_mem.2
    have hγt_eq : γ t = γ tstar := by
      have hts_nn : 0 ≤ tstar := hs.trans htstar_mem.1.1
      have hdiff_nn : 0 ≤ t - tstar := sub_nonneg.mpr htstar_mem.1.2
      calc γ t
          = energyFlow d A₀ (tstar + (t - tstar)) := by rw [add_sub_cancel]
        _ = energyFlow d (γ tstar) (t - tstar) := energyFlow_add A₀ hts_nn hdiff_nn
        _ = γ tstar := energyFlow_eq_self_of_mem_normalMatrices htstar_norm hdiff_nn
    have hEt0 : nonNormalEnergy (γ t) = 0 := by rw [hγt_eq, htstar_mem.2]
    rw [hEt0, Real.zero_rpow (by norm_num), mul_zero, sub_zero, hγt_eq]
    rcases eq_or_lt_of_le htstar_mem.1.1 with h_eq | h_lt
    · rw [← h_eq, sub_self, norm_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hc.le)
        (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
    · have hbefore : ∀ u ∈ Set.Ioo s tstar,
          ‖γ u - γ s‖ ≤ (4 / c) * nonNormalEnergy (γ s) ^ (1 / 4 : ℝ) := fun u hu ↦ by
        have hpos_u : ∀ τ ∈ Set.Icc s u, 0 < nonNormalEnergy (γ τ) := fun τ hτ ↦
          lt_of_le_of_ne (nonNormalEnergy_nonneg _) fun h0 ↦
            (not_le_of_gt (hτ.2.trans_lt hu.2))
              (csInf_le ⟨s, fun _ h ↦ h.1.1⟩
                ⟨⟨hτ.1, (hτ.2.trans hu.2.le).trans htstar_mem.1.2⟩, h0.symm⟩)
        have h1 := norm_energyFlow_sub_le_of_pos A₀ hs hu.1.le hpos_u
        have hnn : 0 ≤ (4 / c) * nonNormalEnergy (γ u) ^ (1 / 4 : ℝ) :=
          mul_nonneg (div_nonneg (by norm_num) hc.le)
            (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
        linarith
      have hcont_tstar : Filter.Tendsto (fun u ↦ ‖γ u - γ s‖) (𝓝[<] tstar)
          (𝓝 ‖γ tstar - γ s‖) := by
        have hγ_lim : Filter.Tendsto γ (𝓝[<] tstar) (𝓝 (γ tstar)) :=
          ((continuousOn_energyFlow A₀ tstar (hs.trans h_lt.le)).mono_left
            (nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT h_lt)
              fun u hu ↦ hs.trans hu.1.le)))
        exact (hγ_lim.sub tendsto_const_nhds).norm
      exact le_of_tendsto hcont_tstar
        (Filter.mem_of_superset (Ioo_mem_nhdsLT h_lt) hbefore)
  · exact norm_energyFlow_sub_le_of_pos A₀ hs hst fun τ hτ ↦
      lt_of_le_of_ne (nonNormalEnergy_nonneg _) fun h0 ↦ hex0 ⟨τ, hτ, h0.symm⟩

private lemma exists_tendsto_energyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ A_inf : Matrix (Fin d) (Fin d) ℂ,
      Filter.Tendsto (energyFlow d A₀) Filter.atTop (𝓝 A_inf) := by
  set γ := energyFlow d A₀
  set c := benergyLojasiewiczConst d
  have hc : 0 < c := benergyLojasiewiczConst_pos d
  let Ψ : ℝ → ℝ := fun t ↦ (4 / c) * nonNormalEnergy (γ t) ^ (1 / 4 : ℝ)
  have hΨ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Ψ t := fun t _ ↦
    mul_nonneg (div_nonneg (by norm_num) hc.le) (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
  have hbdd : BddBelow (Ψ '' Set.Ici 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hΨ_nn t ht
  have hne_set : (Ψ '' Set.Ici 0).Nonempty := ⟨Ψ 0, 0, le_rfl, rfl⟩
  set L := sInf (Ψ '' Set.Ici 0)
  have hca : Cauchy (Filter.map γ Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    have hexT : ∃ T : ℝ, 0 ≤ T ∧ Ψ T < L + ε / 2 := by
      by_contra hall
      push Not at hall
      have hleL : L + ε / 2 ≤ L := le_csInf hne_set (by
        rintro _ ⟨t, ht, rfl⟩
        exact hall t ht)
      linarith
    obtain ⟨T, hT0, hΨT⟩ := hexT
    refine ⟨γ '' Set.Ici T, Filter.image_mem_map (Filter.mem_atTop T), ?_⟩
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have hbound : ∀ t : ℝ, T ≤ t → dist (γ t) (γ T) < ε / 2 := fun t ht ↦ by
      have hL_le : L ≤ Ψ t := csInf_le hbdd ⟨t, hT0.trans ht, rfl⟩
      rw [dist_eq_norm]
      linarith [norm_energyFlow_sub_le A₀ hT0 ht]
    calc dist (γ t₁) (γ t₂)
        ≤ dist (γ t₁) (γ T) + dist (γ t₂) (γ T) := dist_triangle_right (γ t₁) (γ t₂) (γ T)
      _ < ε / 2 + ε / 2 := add_lt_add (hbound t₁ ht₁) (hbound t₂ ht₂)
      _ = ε := add_halves ε
  exact cauchy_map_iff_exists_tendsto.mp hca

/-- The asymptotic limit $A_\infty = \lim_{t \to \infty} \Phi(A_0, t)$ of `energyFlow`. -/
def energyFlowLimit (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Classical.choose (exists_tendsto_energyFlow A₀)

/-- `energyFlow d A₀ t` converges to `energyFlowLimit d A₀` as $t \to \infty$. -/
theorem tendsto_energyFlowLimit (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    Filter.Tendsto (energyFlow d A₀) Filter.atTop (𝓝 (energyFlowLimit d A₀)) :=
  Classical.choose_spec (exists_tendsto_energyFlow A₀)

private lemma lim_const_of_continuous {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    {α : Type*} [TopologicalSpace α] [T2Space α] (F : Matrix (Fin d) (Fin d) ℂ → α)
    (hcont : Continuous F) (hinv : ∀ t ≥ (0 : ℝ), F (energyFlow d A₀ t) = F A₀) :
    F (energyFlowLimit d A₀) = F A₀ :=
  tendsto_nhds_unique ((hcont.tendsto (energyFlowLimit d A₀)).comp (tendsto_energyFlowLimit d A₀))
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hinv t ht).symm⟩))

/-- The limit `energyFlowLimit d A₀` of `energyFlow` is a normal matrix. -/
theorem energyFlowLimit_mem_normalMatrices (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    energyFlowLimit d A₀ ∈ normalMatrices d := by
  set A_inf := energyFlowLimit d A₀
  have hlim := tendsto_energyFlowLimit d A₀
  have hcont_grad : Continuous (gradEnergy (d := d)) := (contDiff_gradEnergy d).continuous
  have hcont_flow : ContinuousOn (energyFlow d A₀) (Set.Ici 0) := continuousOn_energyFlow A₀
  rw [← gradEnergy_eq_zero_iff]
  by_contra hgrad_ne
  set ε := ‖gradEnergy A_inf‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hgrad_ne)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (((hcont_grad.norm.tendsto A_inf).comp hlim).eventually
      (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hgrad_ne))))
  set T := max T₀ 0
  let N : ℝ := (nonNormalEnergy (energyFlow d A₀ T) + 1) / ε ^ 2
  have hN_pos : 0 < N := div_pos
    (add_pos_of_nonneg_of_pos (nonNormalEnergy_nonneg _) zero_lt_one) (sq_pos_of_pos hε)
  have hderiv_E : ∀ τ ∈ Set.uIcc T (T + N),
      HasDerivAt (fun s ↦ nonNormalEnergy (energyFlow d A₀ s))
        (-‖gradEnergy (energyFlow d A₀ τ)‖ ^ 2) τ := fun τ hτ ↦ by
    rw [Set.uIcc_of_le (by linarith : T ≤ T + N)] at hτ
    exact hasDerivAt_nonNormalEnergy_energyFlow A₀ ((le_max_right T₀ 0).trans hτ.1)
  have hcont_int : ContinuousOn (fun τ ↦ -‖gradEnergy (energyFlow d A₀ τ)‖ ^ 2)
      (Set.uIcc T (T + N)) :=
    (hcont_grad.norm.pow 2).neg.continuousOn.comp
      (hcont_flow.mono fun τ hτ ↦ by
        rw [Set.uIcc_of_le (by linarith : T ≤ T + N)] at hτ
        exact (le_max_right T₀ 0).trans hτ.1)
      (Set.mapsTo_univ _ _)
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_E hcont_int.intervalIntegrable
  have hbound : ∫ τ in T..(T + N), (-‖gradEnergy (energyFlow d A₀ τ)‖ ^ 2) ≤
      ∫ _τ in T..(T + N), (-ε ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) hcont_int.intervalIntegrable
      intervalIntegrable_const fun τ hτ ↦ ?_
    have hgeε : ε ≤ ‖gradEnergy (energyFlow d A₀ τ)‖ :=
      (hT₀ τ ((le_max_left _ _).trans hτ.1)).le
    linarith [sq_le_sq' (by linarith) hgeε]
  rw [intervalIntegral.integral_const, smul_eq_mul, show T + N - T = N by ring, hFTC] at hbound
  have hN_mul : N * (-ε ^ 2) = -(nonNormalEnergy (energyFlow d A₀ T) + 1) := by
    dsimp [N]
    field_simp [hε.ne']
  linarith [nonNormalEnergy_nonneg (energyFlow d A₀ (T + N))]

/-- `nonNormalEnergy` vanishes at `energyFlowLimit d A₀`. -/
@[simp]
theorem nonNormalEnergy_energyFlowLimit (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    nonNormalEnergy (energyFlowLimit d A₀) = 0 :=
  (nonNormalEnergy_eq_zero_iff _).mpr (energyFlowLimit_mem_normalMatrices d A₀)

/-- If $A_0 \in \mathcal{N}_d$ is already normal, then `energyFlowLimit d A₀ = A₀`. -/
theorem energyFlowLimit_eq_self_of_mem_normalMatrices {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ normalMatrices d) :
    energyFlowLimit d A₀ = A₀ :=
  tendsto_nhds_unique (tendsto_energyFlowLimit d A₀)
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
      ⟨0, fun _ ht ↦ (energyFlow_eq_self_of_mem_normalMatrices hA₀ ht).symm⟩))

/-- `energyFlowLimit d A₀` has the same characteristic polynomial as `A₀`. -/
theorem energyFlowLimit_charpoly {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    (energyFlowLimit d A₀).charpoly = A₀.charpoly := by
  refine Polynomial.funext fun z ↦ lim_const_of_continuous
    (fun A ↦ A.charpoly.eval z) ?_ (fun t ht ↦ by rw [energyFlow_charpoly A₀ ht])
  simp_rw [Matrix.eval_charpoly]
  exact Continuous.matrix_det (continuous_const.sub
    (continuous_matrix fun i j ↦ (entryCLM i j).continuous))

/-- `energyFlowLimit d A₀` has the same eigenvalue multiset (counted with multiplicity) as `A₀`. -/
theorem energyFlowLimit_roots_charpoly {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    (energyFlowLimit d A₀).charpoly.roots = A₀.charpoly.roots := by
  rw [energyFlowLimit_charpoly A₀]

/-- Invariance of $s(A) = \sum_i |\lambda_i|^2$ at `energyFlowLimit d A₀`. -/
theorem energyFlowLimit_eigNormSqSum {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    eigNormSqSum (energyFlowLimit d A₀) = eigNormSqSum A₀ := by
  rw [eigNormSqSum_def, eigNormSqSum_def, energyFlowLimit_charpoly A₀]

/-- Since $A_\infty = \text{energyFlowLimit } d\, A_0$ is normal and shares the eigenvalues of
$A_0$, $\|A_\infty\|_{\mathrm{F}}^2 = \sum_i |\lambda_i|^2$. -/
theorem norm_sq_energyFlowLimit_eq_eigNormSqSum {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ‖energyFlowLimit d A₀‖ ^ 2 = eigNormSqSum A₀ := by
  rw [← energyFlowLimit_eigNormSqSum A₀,
    eigNormSqSum_eq_norm_sq_of_isStarNormal (energyFlowLimit_mem_normalMatrices d A₀)]

/-- If $A_0$ is a real matrix, then `energyFlowLimit d A₀` is also a real matrix. -/
theorem energyFlowLimit_isRealMatrix {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : IsRealMatrix A₀) :
    IsRealMatrix (energyFlowLimit d A₀) := fun i j ↦
  (lim_const_of_continuous (fun A ↦ (A i j).im)
    (Complex.continuous_im.comp (entryCLM i j).continuous)
    (fun _ ht ↦ (energyFlow_isRealMatrix hA₀ ht i j).trans (hA₀ i j).symm)).trans (hA₀ i j)

/-- **Unconstrained negative gradient flow convergence**: for every $A_0 \in M_d(\mathbb{C})$, the
limit $A_\infty = \lim_{t \to \infty} \Phi(A_0, t)$ exists, is normal, has the same characteristic
polynomial and eigenvalues as $A_0$, and is real whenever $A_0$ is real. -/
theorem tendsto_energyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ A_inf : Matrix (Fin d) (Fin d) ℂ,
      Filter.Tendsto (energyFlow d A₀) Filter.atTop (𝓝 A_inf) ∧
      A_inf ∈ normalMatrices d ∧
      A_inf.charpoly = A₀.charpoly ∧
      A_inf.charpoly.roots = A₀.charpoly.roots ∧
      (IsRealMatrix A₀ → IsRealMatrix A_inf) :=
  ⟨energyFlowLimit d A₀, tendsto_energyFlowLimit d A₀, energyFlowLimit_mem_normalMatrices d A₀,
    energyFlowLimit_charpoly A₀, energyFlowLimit_roots_charpoly A₀, energyFlowLimit_isRealMatrix⟩

/-- Non-nilpotency is preserved along `energyFlow` for all $t \ge 0$. -/
theorem energyFlow_not_isNilpotent {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : ¬IsNilpotent A₀) {t : ℝ} (ht : 0 ≤ t) :
    ¬IsNilpotent (energyFlow d A₀ t) := by
  rw [← eigNormSqSum_pos_iff_not_isNilpotent, energyFlow_eigNormSqSum A₀ ht,
    eigNormSqSum_pos_iff_not_isNilpotent]
  exact hA₀

/-- **Non-nilpotent trajectories stay bounded away from zero**: if $A_0$ is non-nilpotent, then
there exists $\delta > 0$ such that $\delta \le \|\Phi(A_0, t)\|_{\mathrm{F}}$ for all $t \ge 0$. -/
theorem energyFlow_bounded_away_from_zero_of_not_isNilpotent {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : ¬IsNilpotent A₀) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → δ ≤ ‖energyFlow d A₀ t‖ := by
  have hs_pos : 0 < eigNormSqSum A₀ := (eigNormSqSum_pos_iff_not_isNilpotent A₀).mpr hA₀
  refine ⟨Real.sqrt (eigNormSqSum A₀), Real.sqrt_pos.mpr hs_pos, fun t ht ↦ ?_⟩
  have hle : eigNormSqSum A₀ ≤ ‖energyFlow d A₀ t‖ ^ 2 := by
    rw [← energyFlow_eigNormSqSum A₀ ht]
    exact eigNormSqSum_le_norm_sq _
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- If $A_0$ is non-nilpotent, then `energyFlowLimit d A₀` is non-nilpotent. -/
theorem energyFlowLimit_not_isNilpotent {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : ¬IsNilpotent A₀) :
    ¬IsNilpotent (energyFlowLimit d A₀) := by
  rw [← eigNormSqSum_pos_iff_not_isNilpotent, energyFlowLimit_eigNormSqSum A₀,
    eigNormSqSum_pos_iff_not_isNilpotent]
  exact hA₀

/-- If $A_0$ is non-nilpotent, then `energyFlowLimit d A₀ ≠ 0`. -/
theorem energyFlowLimit_ne_zero_of_not_isNilpotent {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : ¬IsNilpotent A₀) :
    energyFlowLimit d A₀ ≠ 0 := by
  intro h0
  exact energyFlowLimit_not_isNilpotent hA₀ (h0 ▸ IsNilpotent.zero)

/-- **Nilpotent trajectories converge to zero**: if $A_0$ is nilpotent, then
`energyFlowLimit d A₀ = 0` and $\lim_{t \to \infty} \Phi(A_0, t) = 0$. -/
theorem energyFlowLimit_eq_zero_of_isNilpotent {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : IsNilpotent A₀) :
    energyFlowLimit d A₀ = 0 ∧ Filter.Tendsto (energyFlow d A₀) Filter.atTop (𝓝 0) := by
  have hnorm0 : ‖energyFlowLimit d A₀‖ ^ 2 = 0 := by
    rw [norm_sq_energyFlowLimit_eq_eigNormSqSum, (eigNormSqSum_eq_zero_iff_isNilpotent A₀).mpr hA₀]
  have hlim0 : energyFlowLimit d A₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact ⟨hlim0, hlim0 ▸ tendsto_energyFlowLimit d A₀⟩

/-- `energyFlowLimit d A₀ = 0` if and only if $A_0$ is nilpotent. -/
@[simp]
theorem energyFlowLimit_eq_zero_iff_isNilpotent {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    energyFlowLimit d A₀ = 0 ↔ IsNilpotent A₀ :=
  ⟨fun h0 ↦ by
    by_contra hnn
    exact energyFlowLimit_ne_zero_of_not_isNilpotent hnn h0,
   fun hnil ↦ (energyFlowLimit_eq_zero_of_isNilpotent hnil).1⟩

/-- **Henrici departure-from-normality formula along gradient flow**:
$\|A_0\|_{\mathrm{F}}^2 - \|A_\infty\|_{\mathrm{F}}^2 = \mathrm{Hen}(A_0)$. -/
theorem norm_sq_sub_energyFlowLimit_eq_normalityDepartureSq {d : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ‖A₀‖ ^ 2 - ‖energyFlowLimit d A₀‖ ^ 2 = A₀.normalityDepartureSq := by
  rw [norm_sq_energyFlowLimit_eq_eigNormSqSum,
    eigNormSqSum_eq_frobenius_norm_sq_sub_normalityDepartureSq]
  ring

/-- **Global Łojasiewicz tail bound along `energyFlow`**: for every $t \ge 0$,
$\|\Phi(A_0, t) - A_\infty\|_{\mathrm{F}} \le \frac{4}{c_d}\, E(\Phi(A_0, t))^{1/4}$. -/
theorem norm_energyFlow_sub_limit_le {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖energyFlow d A₀ t - energyFlowLimit d A₀‖ ≤
      (4 / benergyLojasiewiczConst d) * nonNormalEnergy (energyFlow d A₀ t) ^ (1 / 4 : ℝ) := by
  set c := benergyLojasiewiczConst d
  have hc : 0 < c := benergyLojasiewiczConst_pos d
  have hlim_norm : Filter.Tendsto (fun u ↦ ‖energyFlow d A₀ t - energyFlow d A₀ u‖)
      Filter.atTop (𝓝 ‖energyFlow d A₀ t - energyFlowLimit d A₀‖) :=
    (tendsto_const_nhds.sub (tendsto_energyFlowLimit d A₀)).norm
  refine le_of_tendsto hlim_norm (Filter.eventually_atTop.mpr ⟨t, fun u hu ↦ ?_⟩)
  have h1 := norm_energyFlow_sub_le A₀ ht hu
  have hnn : 0 ≤ (4 / c) * nonNormalEnergy (energyFlow d A₀ u) ^ (1 / 4 : ℝ) :=
    mul_nonneg (div_nonneg (by norm_num) hc.le)
      (Real.rpow_nonneg (nonNormalEnergy_nonneg _) _)
  rw [norm_sub_rev]
  linarith

/-- **Global distance bound from initialization to `energyFlowLimit`**:
$\|A_0 - A_\infty\|_{\mathrm{F}} \le \frac{4}{c_d}\, E(A_0)^{1/4}$. -/
theorem norm_sub_energyFlowLimit_le {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ‖A₀ - energyFlowLimit d A₀‖ ≤
      (4 / benergyLojasiewiczConst d) * nonNormalEnergy A₀ ^ (1 / 4 : ℝ) := by
  simpa only [energyFlow_zero] using norm_energyFlow_sub_limit_le A₀ le_rfl

/-- **Distance bound to the gradient-flow limit**: there exist constants $\varepsilon > 0$ and
$c > 0$ such that whenever $E(A_0) < \varepsilon$,
$\|A_0 - A_\infty\|_{\mathrm{F}} \le \frac{4}{c}\, E(A_0)^{1/4}$. -/
theorem exists_energyFlowLimit_dist_bound (d : ℕ) :
    ∃ ε > 0, ∃ c > 0, ∀ A₀ : Matrix (Fin d) (Fin d) ℂ,
      nonNormalEnergy A₀ < ε →
        ‖A₀ - energyFlowLimit d A₀‖ ≤ (4 / c) * nonNormalEnergy A₀ ^ (1 / 4 : ℝ) :=
  ⟨1, zero_lt_one, benergyLojasiewiczConst d, benergyLojasiewiczConst_pos d, fun A₀ _ ↦
    norm_sub_energyFlowLimit_le A₀⟩

end ConvergenceAndBounds

end Papers.arxiv_2405_06190

end
