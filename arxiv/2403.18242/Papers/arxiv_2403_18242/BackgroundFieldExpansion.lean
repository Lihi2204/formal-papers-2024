module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2403_18242.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Background Field Expansion and Feynman Rules for the Modified Scalar Theory

Formalization of the non-chiral background field expansion around an arbitrary classical
solution, the quadratic fluctuation Lagrangian, integration by parts, and trivalent
background-quantum Feynman rules for the Modified Scalar theory in `arXiv:2403.18242v3`.
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.18242».nonChiralRepack`,
  `Papers.«arxiv-2403.18242».modifiedScalarLagrangian_nonChiral_onShell`:
  equivalence of the non-chiral Modified Scalar Lagrangian with the chiral-antichiral
  formulation when $N = \overbar{N}$.
- `Papers.«arxiv-2403.18242».minkInner`, `Papers.«arxiv-2403.18242».gradMatrix`,
  `Papers.«arxiv-2403.18242».nonChiralS_split`, `Papers.«arxiv-2403.18242».nonChiralS_sq_split`,
  `Papers.«arxiv-2403.18242».nonChiralP2_split`,
  `Papers.«arxiv-2403.18242».two_mul_P2_sub_S_sq_split`:
  exact finite algebraic background-quantum splittings of $S$, $S^2$, $P^2$, and $2P^2 - S^2$.
- `Papers.«arxiv-2403.18242».quadFormQ1`, `Papers.«arxiv-2403.18242».quadFormQ2Corr`,
  `Papers.«arxiv-2403.18242».bgTensorPCorr`, `Papers.«arxiv-2403.18242».bgTensorPCorr_symm`,
  `Papers.«arxiv-2403.18242».hasDerivAt_modifiedScalarLagrangian_second`:
  repaired quadratic fluctuation form $\mathcal{Q}_2^{\mathrm{corr}}$, symmetric background
  interaction tensor $P_{\mu\nu}^{ij,\mathrm{corr}}$, and second-order Taylor derivative theorem.
- `Papers.«arxiv-2403.18242».ibp_quantum_lagrangian`, `Papers.«arxiv-2403.18242».sfPropagator`,
  `Papers.«arxiv-2403.18242».vertexG`, `Papers.«arxiv-2403.18242».uncontractedVertexGtilde`,
  `Papers.«arxiv-2403.18242».sum_mul_uncontractedVertexGtilde`:
  integration-by-parts differential identity and momentum-space Feynman rules.
-/

public section

open Matrix

namespace Papers.arxiv_2403_18242

/-! ### Non-Chiral Repackaging of $N$ Chiral and $N$ Anti-Chiral Bosons -/

/-- Repackaging $\varphi^i = \frac{1}{\sqrt{2}}(\phi^i + \overbar{\phi}^i)$. -/
noncomputable def nonChiralRepack {N : ℕ}
    (φL φR : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (Real.sqrt 2)⁻¹ • (φL + φR)

theorem nonChiralRepack_def {N : ℕ} (φL φR : EuclideanSpace ℝ (Fin N)) :
    nonChiralRepack φL φR = (Real.sqrt 2)⁻¹ • (φL + φR) := by unfold nonChiralRepack; rfl

/-- Time derivative $\dot{\varphi} = \frac{1}{\sqrt{2}}(\phi' - \overbar{\phi}')$ on the
chiral/anti-chiral mass shell $\dot{\phi} = \phi'$, $\dot{\overbar{\phi}} = -\overbar{\phi}'$. -/
noncomputable def nonChiralOnShellDot {N : ℕ}
    (φ'L φ'R : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (Real.sqrt 2)⁻¹ • (φ'L - φ'R)

theorem nonChiralOnShellDot_def {N : ℕ} (φ'L φ'R : EuclideanSpace ℝ (Fin N)) :
    nonChiralOnShellDot φ'L φ'R = (Real.sqrt 2)⁻¹ • (φ'L - φ'R) := by
  unfold nonChiralOnShellDot; rfl

lemma nonChiralS_onShell {N : ℕ} (φ'L φ'R : EuclideanSpace ℝ (Fin N)) :
    nonChiralS (nonChiralOnShellDot φ'L φ'R) (nonChiralRepack φ'L φ'R) =
      2 * @inner ℝ _ _ φ'L φ'R := by
  rw [nonChiralS_def, nonChiralOnShellDot_def, nonChiralRepack_def, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_sub_sq_real, norm_add_sq_real]; ring

lemma two_mul_nonChiralP2_sub_sq_onShell {N : ℕ} (φ'L φ'R : EuclideanSpace ℝ (Fin N)) :
    2 * nonChiralP2 (nonChiralOnShellDot φ'L φ'R) (nonChiralRepack φ'L φ'R) -
      nonChiralS (nonChiralOnShellDot φ'L φ'R) (nonChiralRepack φ'L φ'R) ^ 2 =
      (2 * ‖φ'L‖ * ‖φ'R‖) ^ 2 := by
  rw [two_mul_nonChiralP2_sub_sq, nonChiralOnShellDot_def, nonChiralRepack_def]
  have hsub : (Real.sqrt 2)⁻¹ • (φ'L - φ'R) - (Real.sqrt 2)⁻¹ • (φ'L + φ'R) =
      (-(2 * (Real.sqrt 2)⁻¹)) • φ'R := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hadd : (Real.sqrt 2)⁻¹ • (φ'L - φ'R) + (Real.sqrt 2)⁻¹ • (φ'L + φ'R) =
      (2 * (Real.sqrt 2)⁻¹) • φ'L := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  rw [hsub, hadd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity),
    show (2 * (Real.sqrt 2)⁻¹ * ‖φ'R‖) ^ 2 * (2 * (Real.sqrt 2)⁻¹ * ‖φ'L‖) ^ 2 =
      16 * ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 * ‖φ'R‖ ^ 2 * ‖φ'L‖ ^ 2 by ring,
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Equivalence of the non-chiral Modified Scalar Lagrangian with the chiral-antichiral
combination $\frac{1}{2}(\cosh(\gamma)\, 2\langle \phi', \overbar{\phi}'\rangle +
\sinh(\gamma)\, 2\|\phi'\|\|\overbar{\phi}'\|)$. -/
theorem modifiedScalarLagrangian_nonChiral_onShell {N : ℕ}
    (γ : ℝ) (φ'L φ'R : EuclideanSpace ℝ (Fin N)) :
    modifiedScalarLagrangian γ (nonChiralOnShellDot φ'L φ'R) (nonChiralRepack φ'L φ'R) =
      (Real.cosh γ * (2 * @inner ℝ _ _ φ'L φ'R) +
        Real.sinh γ * (2 * ‖φ'L‖ * ‖φ'R‖)) / 2 := by
  rw [modifiedScalarLagrangian_def, two_mul_nonChiralP2_sub_sq_onShell,
    nonChiralS_onShell, Real.sqrt_sq (by positivity)]

theorem modifiedScalarLagrangian_nonChiral_eq_chiralInv {N : ℕ}
    (γ : ℝ) (φ'L φ'R : EuclideanSpace ℝ (Fin N)) :
    modifiedScalarLagrangian γ (nonChiralOnShellDot φ'L φ'R) (nonChiralRepack φ'L φ'R) =
      Real.cosh γ * @inner ℝ _ _ φ'L φ'R +
        Real.sinh γ * Real.sqrt (chiralInvS φ'L φ'R ^ 2 - chiralInvP φ'L φ'R ^ 2) := by
  rw [modifiedScalarLagrangian_nonChiral_onShell, chiralInvS_sq_sub_chiralInvP_sq,
    ← mul_pow, Real.sqrt_sq (by positivity)]; ring

/-! ### 2D Lorentzian Gradient Algebra and Exact Background-Quantum Splittings -/

/-- Raising a 2D Minkowski spacetime index: $A^{\mu i} = g^{\mu\nu} A_\nu^i$. -/
def raiseIdx {N : ℕ} (A : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ : Fin 2) (i : Fin N) : ℝ :=
  minkowskiMetric2D μ μ * A μ i

theorem raiseIdx_def {N : ℕ} (A : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ : Fin 2) (i : Fin N) :
    raiseIdx A μ i = minkowskiMetric2D μ μ * A μ i := by unfold raiseIdx; rfl

@[simp] lemma raiseIdx_zero {N : ℕ} (A : Fin 2 → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    raiseIdx A 0 i = -A 0 i := by simp [raiseIdx_def]
@[simp] lemma raiseIdx_one {N : ℕ} (A : Fin 2 → EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    raiseIdx A 1 i = A 1 i := by simp [raiseIdx_def]
lemma raiseIdx_eq_sum {N : ℕ} (A : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ : Fin 2) (i : Fin N) :
    raiseIdx A μ i = ∑ ν : Fin 2, minkowskiMetric2D μ ν * A ν i := by fin_cases μ <;> simp

/-- 2D Minkowski inner product $A_\mu^i B^{\mu i} = -\langle A_0, B_0 \rangle +
\langle A_1, B_1 \rangle$. -/
noncomputable def minkInner {N : ℕ} (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ μ : Fin 2, ∑ i : Fin N, A μ i * raiseIdx B μ i

theorem minkInner_def {N : ℕ} (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    minkInner A B = ∑ μ : Fin 2, ∑ i : Fin N, A μ i * raiseIdx B μ i := by unfold minkInner; rfl

lemma minkInner_eq_inner {N : ℕ} (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    minkInner A B = -(@inner ℝ _ _ (A 0) (B 0)) + @inner ℝ _ _ (A 1) (B 1) := by
  rw [minkInner_def, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [raiseIdx_zero, raiseIdx_one, RCLike.inner_apply, conj_trivial]; ring

lemma minkInner_comm {N : ℕ} (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    minkInner A B = minkInner B A := by
  rw [minkInner_eq_inner, minkInner_eq_inner, real_inner_comm (A 0), real_inner_comm (A 1)]

lemma minkInner_self_eq_nonChiralS {N : ℕ} (A : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    minkInner A A = nonChiralS (A 0) (A 1) := by
  rw [minkInner_eq_inner, nonChiralS_def, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma minkInner_add_left {N : ℕ} (A B C : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    minkInner (A + B) C = minkInner A C + minkInner B C := by
  simp only [minkInner_def, Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

private lemma minkInner_smul_left {N : ℕ} (c : ℝ) (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    minkInner (c • A) B = c * minkInner A B := by
  simp only [minkInner_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Spacetime gradient contraction matrix $(M(A, B))_\mu{}^\nu = A_\mu^i B^{\nu i}$. -/
noncomputable def gradMatrix {N : ℕ}
    (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun μ ν ↦ ∑ i : Fin N, A μ i * raiseIdx B ν i

theorem gradMatrix_def {N : ℕ} (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    gradMatrix A B = Matrix.of fun μ ν ↦ ∑ i : Fin N, A μ i * raiseIdx B ν i := by
  unfold gradMatrix; rfl

@[simp] lemma gradMatrix_apply {N : ℕ} (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ ν : Fin 2) :
    gradMatrix A B μ ν = ∑ i : Fin N, A μ i * raiseIdx B ν i := by simp [gradMatrix_def]
lemma gradMatrix_trace {N : ℕ} (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    (gradMatrix A B).trace = minkInner A B := by
  simp [Matrix.trace, Matrix.diag_apply, minkInner_def]
private lemma gradMatrix_add_left {N : ℕ} (A B C : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    gradMatrix (A + B) C = gradMatrix A C + gradMatrix B C := by
  ext μ ν; simp only [gradMatrix_apply, Matrix.add_apply, Pi.add_apply, PiLp.add_apply,
    add_mul, Finset.sum_add_distrib]
private lemma gradMatrix_add_right {N : ℕ} (A B C : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    gradMatrix A (B + C) = gradMatrix A B + gradMatrix A C := by
  ext μ ν; simp only [gradMatrix_apply, Matrix.add_apply, raiseIdx_def, Pi.add_apply,
    PiLp.add_apply, mul_add, Finset.sum_add_distrib]
private lemma gradMatrix_smul_left {N : ℕ} (c : ℝ) (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    gradMatrix (c • A) B = c • gradMatrix A B := by
  ext μ ν; simp only [gradMatrix_apply, Matrix.smul_apply, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, mul_assoc, Finset.mul_sum]
private lemma gradMatrix_smul_right {N : ℕ} (c : ℝ) (A B : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    gradMatrix A (c • B) = c • gradMatrix A B := by
  ext μ ν; simp only [gradMatrix_apply, Matrix.smul_apply, raiseIdx_def, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma trace_gradMatrix_sq_eq_nonChiralP2 {N : ℕ} (A : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    (gradMatrix A A * gradMatrix A A).trace = nonChiralP2 (A 0) (A 1) := by
  have h00 : gradMatrix A A 0 0 = -‖A 0‖ ^ 2 := by
    rw [gradMatrix_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [raiseIdx_zero, mul_neg, Finset.sum_neg_distrib, RCLike.inner_apply, conj_trivial]
  have h11 : gradMatrix A A 1 1 = ‖A 1‖ ^ 2 := by
    rw [gradMatrix_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [raiseIdx_one, RCLike.inner_apply, conj_trivial]
  have h01 : gradMatrix A A 0 1 = @inner ℝ _ _ (A 0) (A 1) := by
    rw [gradMatrix_apply, PiLp.inner_apply]
    simp only [raiseIdx_one, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h10 : gradMatrix A A 1 0 = -@inner ℝ _ _ (A 0) (A 1) := by
    rw [gradMatrix_apply, PiLp.inner_apply]
    simp only [raiseIdx_zero, mul_neg, Finset.sum_neg_distrib, RCLike.inner_apply, conj_trivial]
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h00, h11, h01, h10, nonChiralP2_def]; ring

private lemma minkowskiMetric2D_diag_sq (μ : Fin 2) :
    minkowskiMetric2D μ μ * minkowskiMetric2D μ μ = 1 := by fin_cases μ <;> simp
private lemma gradMatrix_mul_trace_swap {N : ℕ} (A B C D : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    (gradMatrix A B * gradMatrix C D).trace = (gradMatrix B A * gradMatrix D C).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gradMatrix_apply, raiseIdx_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact splitting of $S(C + Q) = S_C + 2 C_\mu^i Q^{\mu i} + S_Q$. -/
theorem nonChiralS_split {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    nonChiralS ((C + Q) 0) ((C + Q) 1) =
      nonChiralS (C 0) (C 1) + 2 * minkInner C Q + nonChiralS (Q 0) (Q 1) := by
  rw [← minkInner_self_eq_nonChiralS, ← minkInner_self_eq_nonChiralS C,
    ← minkInner_self_eq_nonChiralS Q, minkInner_add_left, minkInner_comm C (C + Q),
    minkInner_comm Q (C + Q), minkInner_add_left, minkInner_add_left, minkInner_comm Q C]; ring

/-- Exact finite expansion of $S(C + Q)^2$ into orders $0, 1, 2, 3, 4$ in $Q$. -/
theorem nonChiralS_sq_split {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    nonChiralS ((C + Q) 0) ((C + Q) 1) ^ 2 =
      nonChiralS (C 0) (C 1) ^ 2 + 4 * nonChiralS (C 0) (C 1) * minkInner C Q +
      (2 * nonChiralS (C 0) (C 1) * nonChiralS (Q 0) (Q 1) + 4 * minkInner C Q ^ 2) +
      4 * nonChiralS (Q 0) (Q 1) * minkInner C Q + nonChiralS (Q 0) (Q 1) ^ 2 := by
  rw [nonChiralS_split]; ring

/-- Cubic background-fluctuation contraction $\mathrm{tr}(M(C, C) M(C, Q))$. -/
noncomputable def bgCubicContract {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (gradMatrix C C * gradMatrix C Q).trace

theorem bgCubicContract_def {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    bgCubicContract C Q = (gradMatrix C C * gradMatrix C Q).trace := by
  unfold bgCubicContract; rfl

/-- Component vector $v_\mu^i(C) = C_\rho^k C^{\rho i} C_\mu^k$. -/
noncomputable def bgCubicVec {N : ℕ}
    (C : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ : Fin 2) (i : Fin N) : ℝ :=
  ∑ ρ : Fin 2, ∑ k : Fin N, C ρ k * raiseIdx C ρ i * C μ k

theorem bgCubicVec_def {N : ℕ}
    (C : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ : Fin 2) (i : Fin N) :
    bgCubicVec C μ i = ∑ ρ : Fin 2, ∑ k : Fin N, C ρ k * raiseIdx C ρ i * C μ k := by
  unfold bgCubicVec; rfl

lemma bgCubicContract_eq_sum {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    bgCubicContract C Q = ∑ μ : Fin 2, ∑ i : Fin N, bgCubicVec C μ i * raiseIdx Q μ i := by
  rw [bgCubicContract_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gradMatrix_apply,
    bgCubicVec_def, raiseIdx_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact finite expansion of $P^2(C + Q)$ into orders $0, 1, 2, 3, 4$ in $Q$. -/
theorem nonChiralP2_split {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    nonChiralP2 ((C + Q) 0) ((C + Q) 1) =
      nonChiralP2 (C 0) (C 1) + 4 * bgCubicContract C Q +
      (2 * (gradMatrix C C * gradMatrix Q Q).trace +
        2 * (gradMatrix Q C * gradMatrix Q C).trace +
        2 * (gradMatrix Q C * gradMatrix C Q).trace) +
      4 * (gradMatrix C Q * gradMatrix Q Q).trace + nonChiralP2 (Q 0) (Q 1) := by
  rw [← trace_gradMatrix_sq_eq_nonChiralP2 (C + Q), ← trace_gradMatrix_sq_eq_nonChiralP2 C,
    ← trace_gradMatrix_sq_eq_nonChiralP2 Q, bgCubicContract_def]
  set A := gradMatrix C C; set B₁ := gradMatrix C Q
  set B₂ := gradMatrix Q C; set D := gradMatrix Q Q
  have hM : gradMatrix (C + Q) (C + Q) = A + B₁ + B₂ + D := by
    rw [gradMatrix_add_left, gradMatrix_add_right, gradMatrix_add_right]; abel
  have hAB : (A * B₂).trace = (A * B₁).trace := gradMatrix_mul_trace_swap C C Q C
  have hB1A : (B₁ * A).trace = (A * B₁).trace := Matrix.trace_mul_comm B₁ A
  have hB2A : (B₂ * A).trace = (A * B₁).trace := by rw [Matrix.trace_mul_comm B₂ A, hAB]
  have hDA : (D * A).trace = (A * D).trace := Matrix.trace_mul_comm D A
  have hB1B1 : (B₁ * B₁).trace = (B₂ * B₂).trace := gradMatrix_mul_trace_swap C Q C Q
  have hB1B2 : (B₁ * B₂).trace = (B₂ * B₁).trace := Matrix.trace_mul_comm B₁ B₂
  have hB2D : (B₂ * D).trace = (B₁ * D).trace := gradMatrix_mul_trace_swap Q C Q Q
  have hDB1 : (D * B₁).trace = (B₁ * D).trace := Matrix.trace_mul_comm D B₁
  have hDB2 : (D * B₂).trace = (B₁ * D).trace := by rw [Matrix.trace_mul_comm D B₂, hB2D]
  rw [hM, show (A + B₁ + B₂ + D) * (A + B₁ + B₂ + D) =
      A * A + A * B₁ + A * B₂ + A * D + B₁ * A + B₁ * B₁ + B₁ * B₂ + B₁ * D +
      B₂ * A + B₂ * B₁ + B₂ * B₂ + B₂ * D + D * A + D * B₁ + D * B₂ + D * D by noncomm_ring]
  simp only [Matrix.trace_add, hAB, hB1A, hB2A, hDA, hB1B1, hB1B2, hB2D, hDB1, hDB2]; ring

/-- Linear term $F_1(C, Q) = -4 S_C \langle C, Q \rangle + 8 C_\mu^i C^{\nu i} C_\nu^j Q^{\mu j}$
in the expansion of $2 P^2(C + Q) - S(C + Q)^2$. -/
noncomputable def linTerm2P2SubS2 {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) : ℝ :=
  -4 * nonChiralS (C 0) (C 1) * minkInner C Q + 8 * bgCubicContract C Q

theorem linTerm2P2SubS2_def {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    linTerm2P2SubS2 C Q =
      -4 * nonChiralS (C 0) (C 1) * minkInner C Q + 8 * bgCubicContract C Q := by
  unfold linTerm2P2SubS2; rfl

/-- Quadratic fluctuation form $\mathcal{Q}_1(C, Q)$ in $2P^2 - S^2$. -/
noncomputable def quadFormQ1 {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) : ℝ :=
  -nonChiralS (C 0) (C 1) * nonChiralS (Q 0) (Q 1) - 2 * minkInner C Q ^ 2 +
    2 * (gradMatrix C C * gradMatrix Q Q).trace +
    2 * (gradMatrix Q C * gradMatrix Q C).trace +
    2 * (gradMatrix Q C * gradMatrix C Q).trace

theorem quadFormQ1_def {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    quadFormQ1 C Q =
      -nonChiralS (C 0) (C 1) * nonChiralS (Q 0) (Q 1) - 2 * minkInner C Q ^ 2 +
        2 * (gradMatrix C C * gradMatrix Q Q).trace +
        2 * (gradMatrix Q C * gradMatrix Q C).trace +
        2 * (gradMatrix Q C * gradMatrix C Q).trace := by
  unfold quadFormQ1; rfl

/-- Exact finite expansion of $2 P^2(C + Q) - S(C + Q)^2$ into orders $0, 1, 2, 3, 4$ in $Q$. -/
theorem two_mul_P2_sub_S_sq_split {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    2 * nonChiralP2 ((C + Q) 0) ((C + Q) 1) - nonChiralS ((C + Q) 0) ((C + Q) 1) ^ 2 =
      (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) +
      linTerm2P2SubS2 C Q + 2 * quadFormQ1 C Q +
      (8 * (gradMatrix C Q * gradMatrix Q Q).trace -
        4 * nonChiralS (Q 0) (Q 1) * minkInner C Q) +
      (2 * nonChiralP2 (Q 0) (Q 1) - nonChiralS (Q 0) (Q 1) ^ 2) := by
  rw [nonChiralP2_split, nonChiralS_sq_split, linTerm2P2SubS2_def, quadFormQ1_def]; ring

/-! ### Repaired $\mathcal{Q}_2^{\mathrm{corr}}$, Symmetric Tensor $P_{\mu\nu}^{ij,\mathrm{corr}}$,
and Second-Order Taylor Expansion -/

/-- Repaired quadratic form $\mathcal{Q}_2^{\mathrm{corr}} = F_1(C, Q)^2 / 4$, correcting the
missing factor of $2$ on the cross term in the printed formula (`v3.tex:2213`). -/
noncomputable def quadFormQ2Corr {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) : ℝ :=
  linTerm2P2SubS2 C Q ^ 2 / 4

theorem quadFormQ2Corr_def {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    quadFormQ2Corr C Q = linTerm2P2SubS2 C Q ^ 2 / 4 := by unfold quadFormQ2Corr; rfl

theorem quadFormQ2Corr_expand {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    quadFormQ2Corr C Q =
      4 * nonChiralS (C 0) (C 1) ^ 2 * minkInner C Q ^ 2 -
      16 * nonChiralS (C 0) (C 1) * minkInner C Q * bgCubicContract C Q +
      16 * bgCubicContract C Q ^ 2 := by
  rw [quadFormQ2Corr_def, linTerm2P2SubS2_def]; ring

private noncomputable def bgTensorNum1 {N : ℕ}
    (C : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ ν : Fin 2) (i j : Fin N) : ℝ :=
  (-nonChiralS (C 0) (C 1)) * minkowskiMetric2D μ ν * (if i = j then 1 else 0) -
    2 * C μ i * C ν j +
    2 * (∑ k : Fin N, C μ k * C ν k) * (if i = j then 1 else 0) +
    2 * C μ j * C ν i +
    2 * (∑ ρ : Fin 2, C ρ i * raiseIdx C ρ j) * minkowskiMetric2D μ ν

private noncomputable def bgTensorNum2 {N : ℕ}
    (C : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ ν : Fin 2) (i j : Fin N) : ℝ :=
  4 * nonChiralS (C 0) (C 1) ^ 2 * C μ i * C ν j -
    8 * nonChiralS (C 0) (C 1) * (C μ i * bgCubicVec C ν j + bgCubicVec C μ i * C ν j) +
    16 * bgCubicVec C μ i * bgCubicVec C ν j

/-- Repaired symmetric background interaction tensor $P_{\mu\nu}^{ij,\mathrm{corr}}$ without
the spurious overall minus sign and with $(\mu, i) \leftrightarrow (\nu, j)$-symmetric
$\mathcal{Q}_2^{\mathrm{corr}}$ coefficients. -/
noncomputable def bgTensorPCorr {N : ℕ}
    (C : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ ν : Fin 2) (i j : Fin N) : ℝ :=
  let r0 := 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2
  bgTensorNum1 C μ ν i j / (2 * Real.sqrt r0) -
    bgTensorNum2 C μ ν i j / (4 * r0 * Real.sqrt r0)

theorem bgTensorPCorr_def {N : ℕ}
    (C : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ ν : Fin 2) (i j : Fin N) :
    bgTensorPCorr C μ ν i j =
      let sC := nonChiralS (C 0) (C 1)
      let r0 := 2 * nonChiralP2 (C 0) (C 1) - sC ^ 2
      let dIJ : ℝ := if i = j then 1 else 0
      ((-sC) * minkowskiMetric2D μ ν * dIJ - 2 * C μ i * C ν j +
          2 * (∑ k : Fin N, C μ k * C ν k) * dIJ + 2 * C μ j * C ν i +
          2 * (∑ ρ : Fin 2, C ρ i * raiseIdx C ρ j) * minkowskiMetric2D μ ν) /
        (2 * Real.sqrt r0) -
      (4 * sC ^ 2 * C μ i * C ν j -
          8 * sC * (C μ i * bgCubicVec C ν j + bgCubicVec C μ i * C ν j) +
          16 * bgCubicVec C μ i * bgCubicVec C ν j) /
        (4 * r0 * Real.sqrt r0) := by
  unfold bgTensorPCorr bgTensorNum1 bgTensorNum2; rfl

/-- Symmetry $P_{\mu\nu}^{ij,\mathrm{corr}} = P_{\nu\mu}^{ji,\mathrm{corr}}$. -/
theorem bgTensorPCorr_symm {N : ℕ}
    (C : Fin 2 → EuclideanSpace ℝ (Fin N)) (μ ν : Fin 2) (i j : Fin N) :
    bgTensorPCorr C μ ν i j = bgTensorPCorr C ν μ j i := by
  simp only [bgTensorPCorr_def]
  have hg : minkowskiMetric2D μ ν = minkowskiMetric2D ν μ := by
    fin_cases μ <;> fin_cases ν <;> simp
  have hd : (if i = j then (1 : ℝ) else 0) = (if j = i then 1 else 0) := by
    by_cases h : i = j <;> simp [h, eq_comm]
  have hk : ∑ k : Fin N, C μ k * C ν k = ∑ k : Fin N, C ν k * C μ k :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hr : ∑ ρ : Fin 2, C ρ i * raiseIdx C ρ j = ∑ ρ : Fin 2, C ρ j * raiseIdx C ρ i :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [raiseIdx_def]; ring
  rw [hg, hd, hk, hr]; congr 1 <;> congr 1 <;> ring

private lemma sum4_rank1 {N : ℕ} (u v w : Fin 2 → Fin N → ℝ) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N, w μ i * (u μ i * v ν j) * w ν j =
      (∑ μ : Fin 2, ∑ i : Fin N, u μ i * w μ i) *
        (∑ ν : Fin 2, ∑ j : Fin N, v ν j * w ν j) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contract_gMN_delta {N : ℕ} (Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * (minkowskiMetric2D μ ν * (if i = j then (1 : ℝ) else 0)) *
        raiseIdx Q ν j = nonChiralS (Q 0) (Q 1) := by
  rw [← minkInner_self_eq_nonChiralS, minkInner_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by
      simp [minkowskiMetric2D_apply, hν.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, mul_one, raiseIdx_def]
  rw [show minkowskiMetric2D μ μ * Q μ i * minkowskiMetric2D μ μ * (minkowskiMetric2D μ μ * Q μ i) =
      (minkowskiMetric2D μ μ * minkowskiMetric2D μ μ) * (Q μ i * (minkowskiMetric2D μ μ * Q μ i))
      by ring, minkowskiMetric2D_diag_sq μ, one_mul]

private lemma contract_grad_AD {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * ((∑ k : Fin N, C μ k * C ν k) * (if i = j then (1 : ℝ) else 0)) *
        raiseIdx Q ν j = (gradMatrix C C * gradMatrix Q Q).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gradMatrix_apply, raiseIdx_def]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  have h1 : ∀ i : Fin N, ∑ j : Fin N, minkowskiMetric2D μ μ * Q μ i *
      ((∑ k : Fin N, C μ k * C ν k) * (if i = j then (1 : ℝ) else 0)) *
      (minkowskiMetric2D ν ν * Q ν j) =
      (∑ k : Fin N, C μ k * C ν k) *
        (minkowskiMetric2D μ μ * Q μ i * (minkowskiMetric2D ν ν * Q ν i)) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, mul_one]; ring
  simp_rw [h1]; simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contract_grad_B2sq {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * (C μ j * C ν i) * raiseIdx Q ν j =
      (gradMatrix Q C * gradMatrix Q C).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gradMatrix_apply, raiseIdx_def]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contract_grad_B2B1 {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * ((∑ ρ : Fin 2, C ρ i * raiseIdx C ρ j) * minkowskiMetric2D μ ν) *
        raiseIdx Q ν j = (gradMatrix Q C * gradMatrix C Q).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gradMatrix_apply, raiseIdx_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by
      simp [minkowskiMetric2D_apply, hν.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [show ∑ i : Fin N, ∑ j : Fin N, ∑ ρ : Fin 2,
        minkowskiMetric2D μ μ * Q μ i *
          (C ρ i * (minkowskiMetric2D ρ ρ * C ρ j) * minkowskiMetric2D μ μ) *
          (minkowskiMetric2D μ μ * Q μ j) =
      ∑ ρ : Fin 2, ∑ j : Fin N, ∑ i : Fin N,
        minkowskiMetric2D μ μ * Q μ i *
          (C ρ i * (minkowskiMetric2D ρ ρ * C ρ j) * minkowskiMetric2D μ μ) *
          (minkowskiMetric2D μ μ * Q μ j) by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show minkowskiMetric2D μ μ * Q μ i *
        (C ρ i * (minkowskiMetric2D ρ ρ * C ρ j) * minkowskiMetric2D μ μ) *
        (minkowskiMetric2D μ μ * Q μ j) =
      (minkowskiMetric2D μ μ * minkowskiMetric2D μ μ) *
        (Q μ i * (minkowskiMetric2D ρ ρ * C ρ i) * (C ρ j * (minkowskiMetric2D μ μ * Q μ j)))
      by ring, minkowskiMetric2D_diag_sq μ, one_mul]

/-- Contraction $Q^{\mu i} P_{\mu\nu}^{ij,\mathrm{corr}} Q^{\nu j}$ reproduces
$\frac{\mathcal{Q}_1}{2\sqrt{2P_C^2 - S_C^2}} -
\frac{\mathcal{Q}_2^{\mathrm{corr}}}{4 (2P_C^2 - S_C^2)^{3/2}}$. -/
theorem contract_bgTensorPCorr {N : ℕ} (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * bgTensorPCorr C μ ν i j * raiseIdx Q ν j =
      quadFormQ1 C Q / (2 * Real.sqrt (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2)) -
      quadFormQ2Corr C Q /
        (4 * (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) *
          Real.sqrt (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2)) := by
  have hA : ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * (C μ i * C ν j) * raiseIdx Q ν j = minkInner C Q ^ 2 := by
    rw [sum4_rank1 (fun μ i ↦ C μ i) (fun ν j ↦ C ν j) (raiseIdx Q), ← minkInner_def, sq]
  have hCV : ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * (C μ i * bgCubicVec C ν j) * raiseIdx Q ν j =
      minkInner C Q * bgCubicContract C Q := by
    rw [sum4_rank1 (fun μ i ↦ C μ i) (bgCubicVec C) (raiseIdx Q),
      ← minkInner_def, ← bgCubicContract_eq_sum]
  have hVC : ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * (bgCubicVec C μ i * C ν j) * raiseIdx Q ν j =
      minkInner C Q * bgCubicContract C Q := by
    rw [sum4_rank1 (bgCubicVec C) (fun ν j ↦ C ν j) (raiseIdx Q),
      ← minkInner_def, ← bgCubicContract_eq_sum, mul_comm]
  have hVV : ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * (bgCubicVec C μ i * bgCubicVec C ν j) * raiseIdx Q ν j =
      bgCubicContract C Q ^ 2 := by
    rw [sum4_rank1 (bgCubicVec C) (bgCubicVec C) (raiseIdx Q), ← bgCubicContract_eq_sum, sq]
  have hnum1 : ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * bgTensorNum1 C μ ν i j * raiseIdx Q ν j = quadFormQ1 C Q := by
    simp only [show ∀ μ ν i j, raiseIdx Q μ i * bgTensorNum1 C μ ν i j * raiseIdx Q ν j =
        (-nonChiralS (C 0) (C 1)) * (raiseIdx Q μ i *
            (minkowskiMetric2D μ ν * (if i = j then (1 : ℝ) else 0)) * raiseIdx Q ν j) +
        (-2) * (raiseIdx Q μ i * (C μ i * C ν j) * raiseIdx Q ν j) +
        2 * (raiseIdx Q μ i *
            ((∑ k : Fin N, C μ k * C ν k) * (if i = j then (1 : ℝ) else 0)) * raiseIdx Q ν j) +
        2 * (raiseIdx Q μ i * (C μ j * C ν i) * raiseIdx Q ν j) +
        2 * (raiseIdx Q μ i *
            ((∑ ρ : Fin 2, C ρ i * raiseIdx C ρ j) * minkowskiMetric2D μ ν) * raiseIdx Q ν j)
      from fun _ _ _ _ ↦ by unfold bgTensorNum1; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
      contract_gMN_delta, hA, contract_grad_AD, contract_grad_B2sq, contract_grad_B2B1,
      quadFormQ1_def]; ring
  have hnum2 : ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      raiseIdx Q μ i * bgTensorNum2 C μ ν i j * raiseIdx Q ν j = quadFormQ2Corr C Q := by
    simp only [show ∀ μ ν i j, raiseIdx Q μ i * bgTensorNum2 C μ ν i j * raiseIdx Q ν j =
        (4 * nonChiralS (C 0) (C 1) ^ 2) * (raiseIdx Q μ i * (C μ i * C ν j) * raiseIdx Q ν j) +
        (-8 * nonChiralS (C 0) (C 1)) *
          (raiseIdx Q μ i * (C μ i * bgCubicVec C ν j) * raiseIdx Q ν j) +
        (-8 * nonChiralS (C 0) (C 1)) *
          (raiseIdx Q μ i * (bgCubicVec C μ i * C ν j) * raiseIdx Q ν j) +
        16 * (raiseIdx Q μ i * (bgCubicVec C μ i * bgCubicVec C ν j) * raiseIdx Q ν j)
      from fun _ _ _ _ ↦ by unfold bgTensorNum2; ring, Finset.sum_add_distrib, ← Finset.mul_sum,
      hA, hCV, hVC, hVV, quadFormQ2Corr_expand]; ring
  simp only [show ∀ μ ν i j, raiseIdx Q μ i * bgTensorPCorr C μ ν i j * raiseIdx Q ν j =
      (raiseIdx Q μ i * bgTensorNum1 C μ ν i j * raiseIdx Q ν j) /
        (2 * Real.sqrt (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2)) -
      (raiseIdx Q μ i * bgTensorNum2 C μ ν i j * raiseIdx Q ν j) /
        (4 * (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) *
          Real.sqrt (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2))
    from fun _ _ _ _ ↦ by unfold bgTensorPCorr; ring,
    Finset.sum_sub_distrib, ← Finset.sum_div, hnum1, hnum2]

/-- Quadratic quantum Lagrangian $\mathcal{L}_Q = Q^{\mu i} (\frac{\cosh\gamma}{2}
g_{\mu\nu} \delta^{ij} + \sinh\gamma\, P_{\mu\nu}^{ij,\mathrm{corr}}) Q^{\nu j}$. -/
noncomputable def quantumLagrangian {N : ℕ}
    (γ : ℝ) (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
    raiseIdx Q μ i *
      (Real.cosh γ / 2 * minkowskiMetric2D μ ν * (if i = j then (1 : ℝ) else 0) +
        Real.sinh γ * bgTensorPCorr C μ ν i j) * raiseIdx Q ν j

theorem quantumLagrangian_def {N : ℕ} (γ : ℝ) (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    quantumLagrangian γ C Q =
      ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
        raiseIdx Q μ i *
          (Real.cosh γ / 2 * minkowskiMetric2D μ ν * (if i = j then (1 : ℝ) else 0) +
            Real.sinh γ * bgTensorPCorr C μ ν i j) * raiseIdx Q ν j := by
  unfold quantumLagrangian; rfl

theorem quantumLagrangian_eq_forms {N : ℕ} (γ : ℝ) (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) :
    quantumLagrangian γ C Q =
      Real.cosh γ / 2 * nonChiralS (Q 0) (Q 1) +
      Real.sinh γ *
        (quadFormQ1 C Q /
            (2 * Real.sqrt (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2)) -
          quadFormQ2Corr C Q /
            (4 * (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) *
              Real.sqrt (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2))) := by
  rw [quantumLagrangian_def]
  simp only [show ∀ μ ν i j, raiseIdx Q μ i *
        (Real.cosh γ / 2 * minkowskiMetric2D μ ν * (if i = j then (1 : ℝ) else 0) +
          Real.sinh γ * bgTensorPCorr C μ ν i j) * raiseIdx Q ν j =
      (Real.cosh γ / 2) * (raiseIdx Q μ i *
          (minkowskiMetric2D μ ν * (if i = j then (1 : ℝ) else 0)) * raiseIdx Q ν j) +
      Real.sinh γ * (raiseIdx Q μ i * bgTensorPCorr C μ ν i j * raiseIdx Q ν j)
    from fun _ _ _ _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, contract_gMN_delta, contract_bgTensorPCorr]

private lemma two_mul_P2_sub_S_sq_poly {N : ℕ}
    (C Q : Fin 2 → EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    2 * nonChiralP2 ((C + ε • Q) 0) ((C + ε • Q) 1) -
      nonChiralS ((C + ε • Q) 0) ((C + ε • Q) 1) ^ 2 =
      (2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) +
      linTerm2P2SubS2 C Q * ε + (2 * quadFormQ1 C Q) * ε ^ 2 +
      (8 * (gradMatrix C Q * gradMatrix Q Q).trace -
        4 * nonChiralS (Q 0) (Q 1) * minkInner C Q) * ε ^ 3 +
      (2 * nonChiralP2 (Q 0) (Q 1) - nonChiralS (Q 0) (Q 1) ^ 2) * ε ^ 4 := by
  have hmi : minkInner C (ε • Q) = ε * minkInner C Q := by
    rw [minkInner_comm, minkInner_smul_left, minkInner_comm]
  have hS : nonChiralS ((ε • Q) 0) ((ε • Q) 1) = ε ^ 2 * nonChiralS (Q 0) (Q 1) := by
    rw [← minkInner_self_eq_nonChiralS, ← minkInner_self_eq_nonChiralS Q,
      minkInner_smul_left, minkInner_comm Q (ε • Q), minkInner_smul_left]; ring
  have hP2 : nonChiralP2 ((ε • Q) 0) ((ε • Q) 1) = ε ^ 4 * nonChiralP2 (Q 0) (Q 1) := by
    rw [← trace_gradMatrix_sq_eq_nonChiralP2, ← trace_gradMatrix_sq_eq_nonChiralP2 Q]
    simp only [gradMatrix_smul_left, gradMatrix_smul_right, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]; ring
  have hbc : bgCubicContract C (ε • Q) = ε * bgCubicContract C Q := by
    rw [bgCubicContract_def, bgCubicContract_def, gradMatrix_smul_right, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
  have hlin : linTerm2P2SubS2 C (ε • Q) = ε * linTerm2P2SubS2 C Q := by
    rw [linTerm2P2SubS2_def, linTerm2P2SubS2_def, hmi, hbc]; ring
  have hQ1 : quadFormQ1 C (ε • Q) = ε ^ 2 * quadFormQ1 C Q := by
    rw [quadFormQ1_def, quadFormQ1_def, hS, hmi]
    simp only [gradMatrix_smul_left, gradMatrix_smul_right, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]; ring
  have hcub : (gradMatrix C (ε • Q) * gradMatrix (ε • Q) (ε • Q)).trace =
      ε ^ 3 * (gradMatrix C Q * gradMatrix Q Q).trace := by
    simp only [gradMatrix_smul_left, gradMatrix_smul_right, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]; ring
  rw [two_mul_P2_sub_S_sq_split C (ε • Q), hlin, hQ1, hcub, hS, hP2, hmi]; ring

private lemma second_deriv_lagrangian_poly
    (c s s0 s1 s2 a0 a1 a2 a3 a4 : ℝ) (hpos : 0 < a0) :
    deriv (deriv (fun ε : ℝ ↦
      (c * (s0 + s1 * ε + s2 * ε ^ 2) +
        s * Real.sqrt (a0 + a1 * ε + a2 * ε ^ 2 + a3 * ε ^ 3 + a4 * ε ^ 4)) / 2)) 0 / 2 =
      c / 2 * s2 + s * (a2 / (4 * Real.sqrt a0) - a1 ^ 2 / (16 * a0 * Real.sqrt a0)) := by
  let f : ℝ → ℝ := fun ε ↦ a0 + a1 * ε + a2 * ε ^ 2 + a3 * ε ^ 3 + a4 * ε ^ 4
  let f' : ℝ → ℝ := fun ε ↦ a1 + 2 * a2 * ε + 3 * a3 * ε ^ 2 + 4 * a4 * ε ^ 3
  let f'' : ℝ → ℝ := fun ε ↦ 2 * a2 + 6 * a3 * ε + 12 * a4 * ε ^ 2
  have hf_d : ∀ ε, HasDerivAt f (f' ε) ε := fun ε ↦
    (((((hasDerivAt_const ε a0).fun_add ((hasDerivAt_id' ε).const_mul a1)).fun_add
      ((hasDerivAt_pow 2 ε).const_mul a2)).fun_add ((hasDerivAt_pow 3 ε).const_mul a3)).fun_add
      ((hasDerivAt_pow 4 ε).const_mul a4)).congr_deriv (by simp only [f', Nat.cast_ofNat]; ring)
  have hf'_d : ∀ ε, HasDerivAt f' (f'' ε) ε := fun ε ↦
    ((((hasDerivAt_const ε a1).fun_add ((hasDerivAt_id' ε).const_mul (2 * a2))).fun_add
      ((hasDerivAt_pow 2 ε).const_mul (3 * a3))).fun_add
      ((hasDerivAt_pow 3 ε).const_mul (4 * a4))).congr_deriv
      (by simp only [f'', Nat.cast_ofNat]; ring)
  have hf0 : f 0 = a0 := by simp [f]
  have hf_nhds : ∀ᶠ ε in nhds (0 : ℝ), f ε ≠ 0 :=
    (show Continuous f by fun_prop).continuousAt.eventually_ne (by rw [hf0]; exact ne_of_gt hpos)
  let g1 : ℝ → ℝ := fun ε ↦ (c * (s1 + 2 * s2 * ε) + s * (f' ε / (2 * Real.sqrt (f ε)))) / 2
  have hev : ∀ᶠ ε in nhds (0 : ℝ),
      deriv (fun t ↦ (c * (s0 + s1 * t + s2 * t ^ 2) + s * Real.sqrt (f t)) / 2) ε = g1 ε := by
    filter_upwards [hf_nhds] with ε hne
    have hS : HasDerivAt (fun t ↦ s0 + s1 * t + s2 * t ^ 2) (s1 + 2 * s2 * ε) ε :=
      (((hasDerivAt_const ε s0).fun_add ((hasDerivAt_id' ε).const_mul s1)).fun_add
        ((hasDerivAt_pow 2 ε).const_mul s2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hsq : HasDerivAt (fun t ↦ Real.sqrt (f t)) (f' ε / (2 * Real.sqrt (f ε))) ε :=
      ((Real.hasDerivAt_sqrt hne).comp ε (hf_d ε)).congr_deriv (by ring)
    exact (((hS.const_mul c).fun_add (hsq.const_mul s)).div_const 2).deriv
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hsq_d0 : HasDerivAt (fun t ↦ 2 * Real.sqrt (f t)) (2 * (f' 0 / (2 * Real.sqrt (f 0)))) 0 :=
    (((Real.hasDerivAt_sqrt (by rw [hf0]; exact ne_of_gt hpos)).comp 0 (hf_d 0)).const_mul
      2).congr_deriv (by ring)
  have hq0 := (hf'_d 0).fun_div hsq_d0
    (by rw [hf0]; exact mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hpos)))
  have hl0 : HasDerivAt (fun t ↦ s1 + 2 * s2 * t) (2 * s2) 0 :=
    ((hasDerivAt_const (0 : ℝ) s1).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * s2))).congr_deriv (by ring)
  rw [(((hl0.const_mul c).fun_add (hq0.const_mul s)).div_const 2).deriv,
    hf0, show f' 0 = a1 by simp [f'], show f'' 0 = 2 * a2 by simp [f'']]
  have hsq : Real.sqrt a0 ^ 2 = a0 := Real.sq_sqrt (le_of_lt hpos)
  have hsq3 : Real.sqrt a0 ^ 3 = a0 * Real.sqrt a0 := by rw [pow_succ, hsq]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos), ne_of_gt hpos]
  rw [hsq3, hsq]; ring

/-- Second-order Taylor derivative theorem: for $2 P_C^2 - S_C^2 > 0$,
$\frac{1}{2} \left.\frac{\mathrm{d}^2}{\mathrm{d}\varepsilon^2}\right|_{\varepsilon=0}
\mathcal{L}(C + \varepsilon Q) = \mathcal{L}_Q$. -/
theorem hasDerivAt_modifiedScalarLagrangian_second {N : ℕ}
    (γ : ℝ) (C Q : Fin 2 → EuclideanSpace ℝ (Fin N))
    (hpos : 0 < 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) :
    deriv (deriv (fun ε : ℝ ↦
      modifiedScalarLagrangian γ ((C + ε • Q) 0) ((C + ε • Q) 1))) 0 / 2 =
      quantumLagrangian γ C Q := by
  have hS_eq : ∀ ε : ℝ, nonChiralS ((C + ε • Q) 0) ((C + ε • Q) 1) =
      nonChiralS (C 0) (C 1) + 2 * minkInner C Q * ε + nonChiralS (Q 0) (Q 1) * ε ^ 2 := fun ε ↦ by
    have hmi : minkInner C (ε • Q) = ε * minkInner C Q := by
      rw [minkInner_comm, minkInner_smul_left, minkInner_comm]
    have hq : nonChiralS ((ε • Q) 0) ((ε • Q) 1) = ε ^ 2 * nonChiralS (Q 0) (Q 1) := by
      rw [← minkInner_self_eq_nonChiralS, ← minkInner_self_eq_nonChiralS Q,
        minkInner_smul_left, minkInner_comm Q (ε • Q), minkInner_smul_left]; ring
    rw [nonChiralS_split C (ε • Q), hmi, hq]; ring
  rw [show (fun ε : ℝ ↦ modifiedScalarLagrangian γ ((C + ε • Q) 0) ((C + ε • Q) 1)) =
      fun ε ↦ (Real.cosh γ * (nonChiralS (C 0) (C 1) + 2 * minkInner C Q * ε +
        nonChiralS (Q 0) (Q 1) * ε ^ 2) +
        Real.sinh γ * Real.sqrt ((2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2) +
          linTerm2P2SubS2 C Q * ε + (2 * quadFormQ1 C Q) * ε ^ 2 +
          (8 * (gradMatrix C Q * gradMatrix Q Q).trace -
            4 * nonChiralS (Q 0) (Q 1) * minkInner C Q) * ε ^ 3 +
          (2 * nonChiralP2 (Q 0) (Q 1) - nonChiralS (Q 0) (Q 1) ^ 2) * ε ^ 4)) / 2 from
      funext fun ε ↦ by rw [modifiedScalarLagrangian_def, two_mul_P2_sub_S_sq_poly, hS_eq],
    second_deriv_lagrangian_poly _ _ _ _ _ _ _ _ _ _ hpos,
    quantumLagrangian_eq_forms, quadFormQ2Corr_def]
  field_simp [ne_of_gt hpos, ne_of_gt (Real.sqrt_pos.mpr hpos)]; ring

/-- Non-degenerate $N = 2$ witness separating $\mathcal{Q}_2^{\mathrm{corr}} = 2500$ from the
printed $(4, -8, 16)$ expression ($3724$) with $2P_C^2 - S_C^2 = 25 > 0$. -/
theorem quadFormQ2_paper_counterexample :
    ∃ C Q : Fin 2 → EuclideanSpace ℝ (Fin 2),
      0 < 2 * nonChiralP2 (C 0) (C 1) - nonChiralS (C 0) (C 1) ^ 2 ∧
      quadFormQ2Corr C Q = 2500 ∧
      4 * nonChiralS (C 0) (C 1) ^ 2 * minkInner C Q ^ 2 -
        8 * nonChiralS (C 0) (C 1) * minkInner C Q * bgCubicContract C Q +
        16 * bgCubicContract C Q ^ 2 = 3724 := by
  let C : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]]
  have h0 : ‖C 0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [C, Fin.sum_univ_two]
  have h1 : ‖C 1‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq]; simp [C, Fin.sum_univ_two]; norm_num
  have hi : @inner ℝ _ _ (C 0) (C 1) = 0 := by simp [C, PiLp.inner_apply, Fin.sum_univ_two]
  have hS : nonChiralS (C 0) (C 1) = 3 := by rw [nonChiralS_def, h0, h1]; norm_num
  have hP2 : nonChiralP2 (C 0) (C 1) = 17 := by
    rw [nonChiralP2_def, show ‖C 0‖ ^ 4 = (‖C 0‖ ^ 2) ^ 2 by ring,
      show ‖C 1‖ ^ 4 = (‖C 1‖ ^ 2) ^ 2 by ring, h0, h1, hi]; norm_num
  refine ⟨C, C, by rw [hS, hP2]; norm_num, ?_, ?_⟩
  · rw [quadFormQ2Corr_expand, minkInner_self_eq_nonChiralS, bgCubicContract_def,
      trace_gradMatrix_sq_eq_nonChiralP2, hS, hP2]; norm_num
  · rw [minkInner_self_eq_nonChiralS, bgCubicContract_def,
      trace_gradMatrix_sq_eq_nonChiralP2, hS, hP2]; norm_num

/-! ### Integration-by-Parts Identity for the Quantum Lagrangian -/

/-- Coordinate partial derivative $\partial_\mu f(x)$ on $\mathbb{R}^2$. -/
noncomputable def partialCoord2D (μ : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update x μ t)) (x μ)

theorem partialCoord2D_def (μ : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    partialCoord2D μ f x = deriv (fun t : ℝ ↦ f (Function.update x μ t)) (x μ) := by
  unfold partialCoord2D; rfl

/-- Integration-by-parts differential identity moving the derivative off $\partial^\mu Q^i$. -/
theorem ibp_quantum_lagrangian {N : ℕ}
    (Q : (Fin 2 → ℝ) → Fin N → ℝ)
    (P : (Fin 2 → ℝ) → Fin 2 → Fin 2 → Fin N → Fin N → ℝ)
    (x : Fin 2 → ℝ)
    (hQ : ∀ μ i, DifferentiableAt ℝ (fun t ↦ Q (Function.update x μ t) i) (x μ))
    (hP : ∀ μ ν i j, DifferentiableAt ℝ (fun t ↦ P (Function.update x μ t) μ ν i j) (x μ))
    (hdQ : ∀ μ ν j, DifferentiableAt ℝ
      (fun t ↦ partialCoord2D ν (fun y ↦ Q y j) (Function.update x μ t)) (x μ)) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
      minkowskiMetric2D μ μ * minkowskiMetric2D ν ν *
        (partialCoord2D μ (fun y ↦
            Q y i * P y μ ν i j * partialCoord2D ν (fun z ↦ Q z j) y) x -
          Q x i * (partialCoord2D μ (fun y ↦ P y μ ν i j) x *
              partialCoord2D ν (fun z ↦ Q z j) x +
            P x μ ν i j *
              partialCoord2D μ (fun y ↦ partialCoord2D ν (fun z ↦ Q z j) y) x)) =
      ∑ μ : Fin 2, ∑ ν : Fin 2, ∑ i : Fin N, ∑ j : Fin N,
        minkowskiMetric2D μ μ * minkowskiMetric2D ν ν *
          (partialCoord2D μ (fun y ↦ Q y i) x * P x μ ν i j *
            partialCoord2D ν (fun z ↦ Q z j) x) := by
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : partialCoord2D μ
      (fun y ↦ Q y i * P y μ ν i j * partialCoord2D ν (fun z ↦ Q z j) y) x =
      (partialCoord2D μ (fun y ↦ Q y i) x * P x μ ν i j +
        Q x i * partialCoord2D μ (fun y ↦ P y μ ν i j) x) *
        partialCoord2D ν (fun z ↦ Q z j) x +
      Q x i * P x μ ν i j *
        partialCoord2D μ (fun y ↦ partialCoord2D ν (fun z ↦ Q z j) y) x := by
    simpa only [partialCoord2D_def, Function.update_eq_self] using
      (((hQ μ i).hasDerivAt.fun_mul (hP μ ν i j).hasDerivAt).fun_mul (hdQ μ ν j).hasDerivAt).deriv
  rw [hd]; ring

/-! ### Momentum-Space Propagator and Trivalent Background-Quantum Vertices -/

/-- Momentum-space quantum propagator
$D^{ij}(k) = -\frac{i}{\cosh\gamma}\frac{\delta^{ij}}{k^2}$. -/
noncomputable def sfPropagator {N : ℕ} (γ : ℝ) (kSq : ℂ) (i j : Fin N) : ℂ :=
  if i = j then -(Complex.I / (Real.cosh γ : ℂ)) / kSq else 0

theorem sfPropagator_def {N : ℕ} (γ : ℝ) (kSq : ℂ) (i j : Fin N) :
    sfPropagator γ kSq i j =
      if i = j then -(Complex.I / (Real.cosh γ : ℂ)) / kSq else 0 := by unfold sfPropagator; rfl

@[simp] lemma sfPropagator_diag {N : ℕ} (γ : ℝ) (kSq : ℂ) (i : Fin N) :
    sfPropagator γ kSq i i = -(Complex.I / (Real.cosh γ : ℂ)) / kSq := by simp [sfPropagator_def]

@[simp] lemma sfPropagator_offDiag {N : ℕ} (γ : ℝ) (kSq : ℂ) {i j : Fin N} (h : i ≠ j) :
    sfPropagator γ kSq i j = 0 := by simp [sfPropagator_def, h]

/-- Raw four-term momentum-space trivalent vertex with incoming quantum momentum $p$,
outgoing quantum momentum $q$, and background momentum $r$. -/
noncomputable def vertexGRaw {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ)
    (p q r : Fin D → ℂ) (i j : Fin N) : ℂ :=
  Complex.I * (Real.sinh γ : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D,
    (P μ ν j i * r μ * q ν + P μ ν i j * r μ * p ν +
      P μ ν j i * q μ * q ν + P μ ν i j * p μ * p ν)

theorem vertexGRaw_def {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ)
    (p q r : Fin D → ℂ) (i j : Fin N) :
    vertexGRaw γ P p q r i j = Complex.I * (Real.sinh γ : ℂ) * ∑ μ : Fin D, ∑ ν : Fin D,
      (P μ ν j i * r μ * q ν + P μ ν i j * r μ * p ν +
        P μ ν j i * q μ * q ν + P μ ν i j * p μ * p ν) := by unfold vertexGRaw; rfl

/-- Trivalent vertex
$g_{ij}(p, q) = -i \sinh(\gamma)(P_{\mu\nu}^{ji} p^\mu q^\nu + P_{\mu\nu}^{ij} q^\mu p^\nu)$. -/
noncomputable def vertexG {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ)
    (p q : Fin D → ℂ) (i j : Fin N) : ℂ :=
  -Complex.I * (Real.sinh γ : ℂ) *
    ∑ μ : Fin D, ∑ ν : Fin D, (P μ ν j i * p μ * q ν + P μ ν i j * q μ * p ν)

theorem vertexG_def {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ)
    (p q : Fin D → ℂ) (i j : Fin N) :
    vertexG γ P p q i j = -Complex.I * (Real.sinh γ : ℂ) *
      ∑ μ : Fin D, ∑ ν : Fin D, (P μ ν j i * p μ * q ν + P μ ν i j * q μ * p ν) := by
  unfold vertexG; rfl

/-- Momentum conservation $r = -p - q$ reduces the four-term vertex to $g_{ij}(p, q)$. -/
theorem vertexGRaw_of_momentum_conservation {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ) (p q r : Fin D → ℂ) (i j : Fin N)
    (hr : ∀ μ, r μ = -p μ - q μ) :
    vertexGRaw γ P p q r i j = vertexG γ P p q i j := by
  rw [vertexGRaw_def, vertexG_def,
    show ∑ μ : Fin D, ∑ ν : Fin D,
        (P μ ν j i * r μ * q ν + P μ ν i j * r μ * p ν +
          P μ ν j i * q μ * q ν + P μ ν i j * p μ * p ν) =
      -(∑ μ : Fin D, ∑ ν : Fin D, (P μ ν j i * p μ * q ν + P μ ν i j * q μ * p ν)) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hr μ]; ring]
  ring

/-- Reindexing $(\mu, \nu) \leftrightarrow (\nu, \mu)$ in the second term expresses
$g_{ij}(p, q) = -i\sinh(\gamma) \sum_{\mu,\nu} (P_{\mu\nu}^{ji} + P_{\nu\mu}^{ij}) p^\mu q^\nu$. -/
theorem vertexG_eq_transpose_sum {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ)
    (p q : Fin D → ℂ) (i j : Fin N) :
    vertexG γ P p q i j =
      -Complex.I * (Real.sinh γ : ℂ) *
        ∑ μ : Fin D, ∑ ν : Fin D, (P μ ν j i + P ν μ i j) * p μ * q ν := by
  rw [vertexG_def]
  congr 1
  simp_rw [Finset.sum_add_distrib]
  have hswap : ∑ μ : Fin D, ∑ ν : Fin D, P μ ν i j * q μ * p ν =
      ∑ μ : Fin D, ∑ ν : Fin D, P ν μ i j * p μ * q ν := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a background tensor satisfying $P_{\mu\nu}^{ab} = P_{\nu\mu}^{ba}$ (such as
`bgTensorPCorr`), both terms of $g_{ij}(p, q)$ coincide. -/
theorem vertexG_eq_two_mul_of_symm {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ)
    (hP : ∀ μ ν a b, P μ ν a b = P ν μ b a)
    (p q : Fin D → ℂ) (i j : Fin N) :
    vertexG γ P p q i j =
      -2 * Complex.I * (Real.sinh γ : ℂ) *
        ∑ μ : Fin D, ∑ ν : Fin D, P μ ν j i * p μ * q ν ∧
    vertexG γ P p q i j =
      -2 * Complex.I * (Real.sinh γ : ℂ) *
        ∑ μ : Fin D, ∑ ν : Fin D, P μ ν i j * q μ * p ν := by
  have h1 : vertexG γ P p q i j =
      -2 * Complex.I * (Real.sinh γ : ℂ) *
        ∑ μ : Fin D, ∑ ν : Fin D, P μ ν j i * p μ * q ν := by
    rw [vertexG_eq_transpose_sum]
    have hs : ∑ μ : Fin D, ∑ ν : Fin D, (P μ ν j i + P ν μ i j) * p μ * q ν =
        2 * ∑ μ : Fin D, ∑ ν : Fin D, P μ ν j i * p μ * q ν := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [hP ν μ i j]; ring
    rw [hs]; ring
  refine ⟨h1, ?_⟩
  rw [h1]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by rw [hP ν μ j i]; ring

/-- Uncontracted trivalent vertex $(\tilde{g}_{ij}^{mn})^{\mu\nu}$ preserving the Lorentz
transpose between the two flavor-exchange Kronecker terms. -/
noncomputable def uncontractedVertexGtilde {N D : ℕ}
    (γ : ℝ) (p q : Fin D → ℂ) (m n i j : Fin N) (μ ν : Fin D) : ℂ :=
  -Complex.I * (Real.sinh γ : ℂ) *
    ((if m = j ∧ n = i then (1 : ℂ) else 0) * p μ * q ν +
     (if m = i ∧ n = j then (1 : ℂ) else 0) * q μ * p ν)

theorem uncontractedVertexGtilde_def {N D : ℕ}
    (γ : ℝ) (p q : Fin D → ℂ) (m n i j : Fin N) (μ ν : Fin D) :
    uncontractedVertexGtilde γ p q m n i j μ ν =
      -Complex.I * (Real.sinh γ : ℂ) *
        ((if m = j ∧ n = i then (1 : ℂ) else 0) * p μ * q ν +
         (if m = i ∧ n = j then (1 : ℂ) else 0) * q μ * p ν) := by
  unfold uncontractedVertexGtilde; rfl

/-- Contracting $P_{\mu\nu}^{mn}$ with $\tilde{g}_{ij}^{mn}$ recovers $g_{ij}$ for arbitrary $P$. -/
theorem sum_mul_uncontractedVertexGtilde {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ) (p q : Fin D → ℂ) (i j : Fin N) :
    ∑ m : Fin N, ∑ n : Fin N, ∑ μ : Fin D, ∑ ν : Fin D,
      P μ ν m n * uncontractedVertexGtilde γ p q m n i j μ ν = vertexG γ P p q i j := by
  rw [vertexG_def]; simp only [uncontractedVertexGtilde_def]
  have h1 : ∀ m n : Fin N, ∑ μ : Fin D, ∑ ν : Fin D,
      P μ ν m n * (-Complex.I * (Real.sinh γ : ℂ) *
        ((if m = j ∧ n = i then (1 : ℂ) else 0) * p μ * q ν +
         (if m = i ∧ n = j then (1 : ℂ) else 0) * q μ * p ν)) =
      (if m = j ∧ n = i then (1 : ℂ) else 0) * (-Complex.I * (Real.sinh γ : ℂ) *
          ∑ μ : Fin D, ∑ ν : Fin D, P μ ν m n * p μ * q ν) +
      (if m = i ∧ n = j then (1 : ℂ) else 0) * (-Complex.I * (Real.sinh γ : ℂ) *
          ∑ μ : Fin D, ∑ ν : Fin D, P μ ν m n * q μ * p ν) := fun m n ↦ by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpair : ∀ (a b : Fin N) (F : Fin N → Fin N → ℂ),
      ∑ m : Fin N, ∑ n : Fin N, (if m = a ∧ n = b then (1 : ℂ) else 0) * F m n = F a b := by
    intro a b F
    rw [Finset.sum_eq_single a (fun _ _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single b (fun _ _ hn ↦ by simp [hn]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  simp_rw [h1, Finset.sum_add_distrib, hpair j i, hpair i j, ← mul_add]

/-- For a background tensor satisfying $P_{\mu\nu}^{ab} = P_{\nu\mu}^{ba}$, contracting
$P_{\mu\nu}^{mn}$ with either single-delta factor recovers $g_{ij}(p, q)$. -/
theorem sum_mul_uncontractedVertexGtilde_single_of_symm {N D : ℕ}
    (γ : ℝ) (P : Fin D → Fin D → Fin N → Fin N → ℂ)
    (hP : ∀ μ ν a b, P μ ν a b = P ν μ b a)
    (p q : Fin D → ℂ) (i j : Fin N) :
    (∑ m : Fin N, ∑ n : Fin N, ∑ μ : Fin D, ∑ ν : Fin D,
      P μ ν m n * (-2 * Complex.I * (Real.sinh γ : ℂ) *
        (if m = j ∧ n = i then (1 : ℂ) else 0) * p μ * q ν) = vertexG γ P p q i j) ∧
    (∑ m : Fin N, ∑ n : Fin N, ∑ μ : Fin D, ∑ ν : Fin D,
      P μ ν m n * (-2 * Complex.I * (Real.sinh γ : ℂ) *
        (if m = i ∧ n = j then (1 : ℂ) else 0) * q μ * p ν) = vertexG γ P p q i j) := by
  have hpair : ∀ (a b : Fin N) (F : Fin N → Fin N → ℂ),
      ∑ m : Fin N, ∑ n : Fin N, (if m = a ∧ n = b then (1 : ℂ) else 0) * F m n = F a b := by
    intro a b F
    rw [Finset.sum_eq_single a (fun _ _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single b (fun _ _ hn ↦ by simp [hn]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rcases vertexG_eq_two_mul_of_symm γ P hP p q i j with ⟨h1, h2⟩
  constructor
  · rw [h1]
    have hpull : ∀ m n : Fin N, ∑ μ : Fin D, ∑ ν : Fin D,
        P μ ν m n * (-2 * Complex.I * (Real.sinh γ : ℂ) *
          (if m = j ∧ n = i then (1 : ℂ) else 0) * p μ * q ν) =
        (if m = j ∧ n = i then (1 : ℂ) else 0) *
          (-2 * Complex.I * (Real.sinh γ : ℂ) *
            ∑ μ : Fin D, ∑ ν : Fin D, P μ ν m n * p μ * q ν) := fun m n ↦ by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpull, hpair j i]
  · rw [h2]
    have hpull : ∀ m n : Fin N, ∑ μ : Fin D, ∑ ν : Fin D,
        P μ ν m n * (-2 * Complex.I * (Real.sinh γ : ℂ) *
          (if m = i ∧ n = j then (1 : ℂ) else 0) * q μ * p ν) =
        (if m = i ∧ n = j then (1 : ℂ) else 0) *
          (-2 * Complex.I * (Real.sinh γ : ℂ) *
            ∑ μ : Fin D, ∑ ν : Fin D, P μ ν m n * q μ * p ν) := fun m n ↦ by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpull, hpair i j]

end Papers.arxiv_2403_18242
