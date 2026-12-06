module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2412_03109.Gates
public import Papers.arxiv_2412_03109.Measurement
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct

/-!
# Pauli Searching Oracle, Appendix B Construction, and $X$-Basis Measurement (Section 3.3)

This module formalizes the oracle, controlled-channel output state, $X$-basis measurement,
stabilizer-code interpretation, and Appendix B construction (`main.tex:242-280, 495-537`) of
Zhong-Xia Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"*
(`arXiv:2412.03109`). The $\mathbb{F}_2$ Gaussian elimination solver and **Theorem 3** are
completed in `Papers.arxiv_2412_03109.PauliSearchSolver`.

## Main definitions

* `groverOracle`, `IsPauliSearchOracle`, `probeState`: Grover's unitary oracle
  $U_{\mathrm{search}} = -I_n + 2|x\rangle\langle x|$, the PQC searching oracle condition
  (Eq. `\label{pso}`), and the $O(1)$-verification probe state.
* `searchChannelI`, `searchChannelX`, `pauliSearchOracle`: explicit Appendix B channels
  $\mathcal{C}_I$, $\mathcal{C}_x$, and $\mathcal{C}_{\mathrm{search}} =
  \frac{2}{3}\mathcal{C}_x + \frac{1}{3}\mathcal{C}_I$ achieving $\eta = 1/3$.
* `controlledChannelApply`, `searchRhoIn`, `searchRhoI`, `searchRhoX`, `searchRhoOut`:
  controlled channel $c\text{-}\mathcal{C}_{\mathrm{search}}$, initial state $\rho_{\mathrm{in}}$
  (Eq. `\label{rhoin}`), and output state $\rho_{\mathrm{out}}$ (Eq. `\label{oott}`).
* `xBasisUnitary`, `xBasisPOVM`, `searchOutcomeProb`: $X$-basis POVM via `Cslib.Quantum.POVM`
  and exact measurement probabilities on $\rho_{\mathrm{out}}$.
* `logicalKetOne`, `logicalX`: stabilizer-code logical state $|v_{1x}\rangle$ and logical
  $\bar{X}(r) = Z \otimes Z^{r_1} \otimes \dots \otimes Z^{r_n}$ (`main.tex:270, 280`).

## Main results

* `isPQCOp_pauliSearchOracle`, `isPauliSearchOracle_pauliSearchOracle`: existence of a physical
  $\eta = 1/3$ Pauli searching oracle (Appendix B, `main.tex:495-531`).
* `trace_pauliX_pauliXPow_mul_apply_probeState`: $O(1)$-query target verification (`main.tex:253`).
* `partialTraceLeft_controlled_pauliSearchOracle`: exact derivation of Eq. `\label{oott}`
  (`main.tex:261, 534-535`).
* `trace_pauliX_pauliXPow_mul_searchRhoOut` and formalization-note counterexample
  `searchRhoOut_off_target_ne_neg_half` (`main.tex:263`).
* `searchOutcomeProb_eq`, `sum_searchOutcomeProb_orth_eq`: exact $X$-basis measurement law
  (Eq. `\label{ste}`, `main.tex:265-268`) and the $3/4$ orthogonality bound for every $w \neq 0$.
* `search_independence_prob_gt_quarter`: $p_n = \prod_{k=0}^{n-1} (1 - 2^k / 2^n) > 1/4$
  (`main.tex:274`).
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

private theorem trace_pauliX : pauliX.trace = 0 := by
  simp [Matrix.trace]

private theorem hadamardMatrix_apply (a b : Bool) :
    Gate.hadamardMatrix a b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if a && b then -1 else 1) := by
  have h := Gate.hadamardMatrix_mulVec (Pi.single b (1 : ℂ)) a
  have hlhs : (Gate.hadamardMatrix *ᵥ Pi.single b (1 : ℂ)) a = Gate.hadamardMatrix a b := by
    cases b <;> simp [mulVec, dotProduct]
  rw [hlhs] at h
  rw [h]
  cases a <;> cases b <;> simp

/-! ### Grover oracle and Pauli searching oracle (`\label{pso}`, `main.tex:245-253`) -/

/-- Grover's unitary searching oracle $U_{\mathrm{search}} = -I_n + 2|x\rangle\langle x|$
(`main.tex:245`). -/
noncomputable def groverOracle {n : ℕ} (x : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  -(1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + (2 : ℂ) • pureState (ket x)

theorem groverOracle_apply {n : ℕ} (x y z : Fin n → Bool) :
    groverOracle x y z =
      -(if y = z then (1 : ℂ) else 0) + (2 : ℂ) * (if y = x ∧ z = x then 1 else 0) := by
  simp only [groverOracle, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
    Matrix.smul_apply, pureState_apply, ket_apply, smul_eq_mul]
  by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz]

theorem groverOracle_mulVec_target {n : ℕ} (x : Fin n → Bool) :
    groverOracle x *ᵥ (ket x).ofLp = (ket x).ofLp := by
  funext y
  simp only [mulVec, dotProduct, groverOracle_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hy : y = x
  · simp [hy]; ring
  · simp [hy]

theorem groverOracle_mulVec_of_ne {n : ℕ} {x α : Fin n → Bool} (hα : α ≠ x) :
    groverOracle x *ᵥ (ket α).ofLp = -(ket α).ofLp := by
  funext y
  simp [mulVec, dotProduct, groverOracle_apply, ket_apply, hα]

/-- **Pauli searching oracle** (Eq. `\label{pso}`, `main.tex:251`): a block-diagonal channel
$\mathcal{C}_{\mathrm{search}}$ with $\eta > 0$ satisfying
$\mathcal{C}_{\mathrm{search}}[X \otimes Q_x] = \eta X \otimes Q_x$ and
$\mathcal{C}_{\mathrm{search}}[X \otimes Q_\alpha] = -\eta X \otimes Q_\alpha$ for $\alpha \neq x$.
-/
structure IsPauliSearchOracle {n : ℕ} (C : BlockDiagChannel (Fin n → Bool))
    (x : Fin n → Bool) (η : ℝ) : Prop where
  /-- Strictly positive scaling factor $\eta > 0$. -/
  eta_pos : 0 < η
  /-- Eigen-action on the target Pauli operator $X \otimes Q_x$. -/
  apply_target :
    C.apply (pauliX ⊗ₖ pauliXPow x) = (η : ℂ) • (pauliX ⊗ₖ pauliXPow x)
  /-- Negated eigen-action on all off-target Pauli operators $X \otimes Q_\alpha$
  ($\alpha \neq x$). -/
  apply_ne : ∀ α : Fin n → Bool, α ≠ x →
    C.apply (pauliX ⊗ₖ pauliXPow α) = (-(η : ℂ)) • (pauliX ⊗ₖ pauliXPow α)

private theorem blockDiagChannel_apply_pauliX_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : BlockDiagChannel ι) {O : Matrix ι ι ℂ} (hO : O.IsHermitian) {c : ℝ}
    (hsum : ∑ i, C.K i * O * (C.L i)ᴴ = (c : ℂ) • O) :
    C.apply (pauliX ⊗ₖ O) = (c : ℂ) • (pauliX ⊗ₖ O) := by
  have hsumL : ∑ i, C.L i * O * (C.K i)ᴴ = (c : ℂ) • O := by
    have h := congrArg conjTranspose hsum
    rw [conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hO.eq] at h
    have hterm (i : Fin C.numKraus) :
        (C.K i * O * (C.L i)ᴴ)ᴴ = C.L i * O * (C.K i)ᴴ := by
      simp [conjTranspose_mul, hO.eq, Matrix.mul_assoc]
    simpa only [hterm] using h
  ext ⟨a, y⟩ ⟨b, z⟩
  rw [C.apply_eq_sum]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    C.kraus_eq_blockDiag, blockDiag_apply, conjTranspose_apply, kroneckerMap_apply, pauliX_apply,
    Matrix.smul_apply, smul_eq_mul]
  cases a <;> cases b
  · simp
  · have h := congrFun (congrFun hsum y) z
    simpa [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul] using h
  · have h := congrFun (congrFun hsumL y) z
    simpa [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul] using h
  · simp

/-- Any PQC channel implementing `groverOracle x` with factor $\eta$ is a Pauli searching oracle
(Eq. `\label{pso}`). -/
theorem isPauliSearchOracle_of_isPQCOp_groverOracle {n : ℕ}
    {C : BlockDiagChannel (Fin n → Bool)} {x : Fin n → Bool} {η : ℝ}
    (hC : IsPQCOp C (groverOracle x) η) :
    IsPauliSearchOracle C x η := by
  have hsqrt_ne : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
  have hact (α : Fin n → Bool) :
      ∑ i, C.K i * pauliXPow α * (C.L i)ᴴ =
        (if α = x then (η : ℂ) else -(η : ℂ)) • pauliXPow α := by
    have h1 := hC.sum_kraus_pauliEncode (ket α)
    rw [pauliEncode_ket] at h1
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum] at h1
    by_cases hα : α = x
    · subst hα
      rw [groverOracle_mulVec_target, WithLp.toLp_ofLp, pauliEncode_ket] at h1
      have h1' : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • (∑ i, C.K i * pauliXPow α * (C.L i)ᴴ) =
          (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • ((η : ℂ) • pauliXPow α) := by
        rw [h1, smul_comm]
      simpa only [↓reduceIte] using smul_right_injective _ hsqrt_ne h1'
    · rw [groverOracle_mulVec_of_ne hα,
        show WithLp.toLp 2 (-(ket α).ofLp) = (-1 : ℂ) • ket α by ext y; simp,
        pauliEncode_smul, pauliEncode_ket] at h1
      have h1' : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • (∑ i, C.K i * pauliXPow α * (C.L i)ᴴ) =
          (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • ((-(η : ℂ)) • pauliXPow α) := by
        rw [h1, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      simpa only [hα, ↓reduceIte] using smul_right_injective _ hsqrt_ne h1'
  refine ⟨hC.eta_pos, ?_, fun α hα => ?_⟩
  · refine blockDiagChannel_apply_pauliX_kronecker C (pauliXPow_isHermitian x) ?_
    simpa only [↓reduceIte] using hact x
  · have h := blockDiagChannel_apply_pauliX_kronecker C (pauliXPow_isHermitian α) (c := -η) (by
      have hactα := hact α
      simp only [hα, ↓reduceIte] at hactα
      simpa only [Complex.ofReal_neg] using hactα)
    simpa only [Complex.ofReal_neg] using h

/-- Verification probe state $\rho_\alpha = 2^{-(n+1)}(I \otimes I_n + X \otimes Q_\alpha)$
(`main.tex:253`). -/
noncomputable def probeState {n : ℕ} (α : Fin n → Bool) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  ((2 : ℂ) ^ (n + 1))⁻¹ • (1 + pauliX ⊗ₖ pauliXPow α)

theorem isDensityMatrix_probeState {n : ℕ} (α : Fin n → Bool) :
    IsDensityMatrix (probeState α) := by
  let A : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ := pauliX ⊗ₖ pauliXPow α
  have hAH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, pauliX_isHermitian.eq, (pauliXPow_isHermitian α).eq]
  have hA2 : A * A = 1 := by
    rw [← mul_kronecker_mul, pauliX_mul_self, pauliXPow_mul_self, one_kronecker_one]
  have hpsd1 : (1 + A).PosSemidef := by
    have hsq : (1 + A) = (2⁻¹ : ℝ) • ((1 + A)ᴴ * (1 + A)) := by
      rw [conjTranspose_add, conjTranspose_one, hAH.eq, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_add, hA2]
      simp only [Matrix.one_mul, Matrix.mul_one]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    rw [hsq]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)
  refine ⟨?_, ?_⟩
  · have hreal : probeState α = (((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) • (1 + A) := by
      ext p q
      simp only [probeState, A, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; rfl
    rw [hreal]
    exact hpsd1.smul (by positivity)
  · simp only [probeState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      Matrix.trace_kronecker, trace_pauliX, zero_mul, add_zero, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
    push_cast
    rw [pow_succ']
    exact inv_mul_cancel₀ (by positivity : (2 : ℂ) * (2 : ℂ) ^ n ≠ 0)

/-- **$O(1)$-query verification** (`main.tex:253`): feeding $\rho_\alpha = 2^{-(n+1)}(I \otimes I_n
+ X \otimes Q_\alpha)$ into any $\eta$-Pauli searching oracle produces expectation value
$\mathrm{Tr}((X \otimes Q_\alpha)\,\mathcal{C}_{\mathrm{search}}[\rho_\alpha]) = \eta$ if
$\alpha = x$ and $-\eta$ if $\alpha \neq x$. -/
theorem trace_pauliX_pauliXPow_mul_apply_probeState {n : ℕ}
    {C : BlockDiagChannel (Fin n → Bool)} {x : Fin n → Bool} {η : ℝ}
    (hC : IsPauliSearchOracle C x η) (α : Fin n → Bool) :
    ((pauliX ⊗ₖ pauliXPow α) * C.apply (probeState α)).trace =
      if α = x then (η : ℂ) else -(η : ℂ) := by
  have happly_lin : C.apply (probeState α) =
      ((2 : ℂ) ^ (n + 1))⁻¹ • (C.apply 1 + C.apply (pauliX ⊗ₖ pauliXPow α)) := by
    simp only [probeState, C.apply_eq_sum, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have htr_one : ((pauliX ⊗ₖ pauliXPow α) * C.apply 1).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, kroneckerMap_apply, pauliX_apply, C.apply_eq_sum, Matrix.sum_apply,
      C.kraus_eq_blockDiag, blockDiag_apply, conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      false_and, true_and, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      star_zero]
  have htr_self :
      ((pauliX ⊗ₖ pauliXPow α) * (pauliX ⊗ₖ pauliXPow α)).trace = (2 : ℂ) ^ (n + 1) := by
    rw [← mul_kronecker_mul, pauliX_mul_self, pauliXPow_mul_self, one_kronecker_one,
      Matrix.trace_one, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; ring
  rw [happly_lin, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, htr_one,
    zero_add, smul_eq_mul]
  have hne : ((2 : ℂ) ^ (n + 1)) ≠ 0 := by positivity
  by_cases hα : α = x
  · subst hα
    rw [hC.apply_target, Matrix.mul_smul, Matrix.trace_smul, htr_self, smul_eq_mul]
    simp only [↓reduceIte]
    rw [mul_comm (η : ℂ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · rw [hC.apply_ne α hα, Matrix.mul_smul, Matrix.trace_smul, htr_self, smul_eq_mul]
    simp only [hα, ↓reduceIte]
    rw [mul_comm (-(η : ℂ)), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-! ### Appendix B: Explicit $\eta = 1/3$ Pauli searching oracle (`main.tex:495-536`) -/

/-- Auxiliary channel $\mathcal{C}_I$ with $2^n$ Kraus operators $2^{-n/2}\mathrm{diag}(Q_\alpha,
-Q_\alpha)$ implementing $-I_n$ (Eq. `\label{in}`, `main.tex:502-512`). -/
noncomputable def searchChannelI (n : ℕ) : BlockDiagChannel (Fin n → Bool) where
  numKraus := Fintype.card (Fin n → Bool)
  K := fun i =>
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm i)
  L := fun i =>
    -((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm i))
  sum_K_mul := by
    rw [Fintype.sum_equiv (Fintype.equivFin (Fin n → Bool)).symm _
      (fun α : Fin n → Bool =>
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)ᴴ *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α))
      (fun _ => rfl)]
    simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (pauliXPow_isHermitian _).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliXPow_mul_self, inv_sqrt_two_pow_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ext y z
    simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : ((2 : ℂ) ^ n) ≠ 0), one_mul]
  sum_L_mul := by
    rw [Fintype.sum_equiv (Fintype.equivFin (Fin n → Bool)).symm _
      (fun α : Fin n → Bool =>
        (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α))ᴴ *
          (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)))
      (fun _ => rfl)]
    simp only [conjTranspose_neg, neg_mul_neg, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, (pauliXPow_isHermitian _).eq, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pauliXPow_mul_self, inv_sqrt_two_pow_mul_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    ext y z
    simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : ((2 : ℂ) ^ n) ≠ 0), one_mul]

/-- Eq. `\label{in}` (`main.tex:502`): `searchChannelI n` realizes $-I_n$ with $\eta = 1$ and
$F_0 = |0\rangle\langle 0|^{\otimes n}$. -/
theorem searchChannelI_kroneckerOp (n : ℕ) :
    (searchChannelI n).kroneckerOp =
      pqcTargetOp (pureState (ket (0 : Fin n → Bool))) (-1) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, pqcTargetOp_proj0_apply]
  change (∑ i : Fin (Fintype.card (Fin n → Bool)),
    ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm i)) ⊗ₖ
      entryConj (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
        pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm i)))) (a, b) (c, d) = _
  rw [Fintype.sum_equiv (Fintype.equivFin (Fin n → Bool)).symm _
    (fun α : Fin n → Bool =>
      ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α) ⊗ₖ
        entryConj (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)))
    (fun _ => rfl)]
  simp only [Matrix.sum_apply, kroneckerMap_apply, entryConj_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, pauliXPow_apply, map_neg, map_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply]
  have h1 (α : Fin n → Bool) :
      ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * if c = a + α then 1 else 0) *
        -((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (if d = b + α then 1 else 0)) =
      if α = a + c then
        if b + a = d + c then -(((2 : ℝ) ^ n)⁻¹ : ℂ) else 0
      else 0 := by
    have hca : (c = a + α) ↔ (α = a + c) := by
      constructor
      · intro h; rw [h, ← add_assoc, Cslib.BitString.add_self, zero_add]
      · intro h; rw [h, ← add_assoc, Cslib.BitString.add_self, zero_add]
    by_cases hα : α = a + c
    · subst hα
      have hc : (c = a + (a + c)) ↔ True :=
        iff_true_intro (by rw [← add_assoc, Cslib.BitString.add_self, zero_add])
      have hdb : (d = b + (a + c)) ↔ (b + a = d + c) := by
        constructor
        · intro h
          calc
            b + a = b + (a + (c + c)) := by rw [Cslib.BitString.add_self, add_zero]
            _ = (b + (a + c)) + c := by rw [← add_assoc a c c, ← add_assoc b (a + c) c]
            _ = d + c := by rw [h]
        · intro h
          calc
            d = d + c + c := by rw [add_assoc, Cslib.BitString.add_self, add_zero]
            _ = b + a + c := by rw [h]
            _ = b + (a + c) := by rw [add_assoc]
      simp only [hc, hdb, ↓reduceIte, mul_one]
      split_ifs
      · rw [map_one, mul_one, mul_neg, inv_sqrt_two_pow_mul_self]; push_cast; rfl
      · simp
    · have hc : c ≠ a + α := fun h => hα (hca.mp h)
      simp [hα, hc]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

/-- Auxiliary channel $\mathcal{C}_x$ with $2^{2n}$ Kraus operators $2^{-n/2}\mathrm{diag}(
|i\rangle\langle j|, |i \oplus x\rangle\langle j \oplus x|)$ implementing $|x\rangle\langle x|$
(Eq. `\label{xx}`, `main.tex:516-526`). -/
noncomputable def searchChannelX {n : ℕ} (x : Fin n → Bool) :
    BlockDiagChannel (Fin n → Bool) where
  numKraus := Fintype.card ((Fin n → Bool) × (Fin n → Bool))
  K := fun idx =>
    let ij := (Fintype.equivFin ((Fin n → Bool) × (Fin n → Bool))).symm idx
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single ij.1 ij.2 (1 : ℂ)
  L := fun idx =>
    let ij := (Fintype.equivFin ((Fin n → Bool) × (Fin n → Bool))).symm idx
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single (ij.1 + x) (ij.2 + x) (1 : ℂ)
  sum_K_mul := by
    rw [Fintype.sum_equiv (Fintype.equivFin ((Fin n → Bool) × (Fin n → Bool))).symm _
      (fun p : (Fin n → Bool) × (Fin n → Bool) =>
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ))ᴴ *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ)))
      (fun _ => rfl)]
    ext y z
    rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, map_mul, Complex.star_def, Complex.conj_ofReal]
    have hinner (i j : Fin n → Bool) :
        ∑ w : Fin n → Bool,
            (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (if i = w ∧ j = y then 1 else 0) *
              ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * if i = w ∧ j = z then 1 else 0) =
          if j = y ∧ j = z then (((2 : ℝ) ^ n)⁻¹ : ℂ) else 0 := by
      rw [Finset.sum_eq_single i (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
      simp only [true_and]
      by_cases hjy : j = y
      · by_cases hjz : j = z
        · have hyz : y = z := hjy.symm.trans hjz
          simp only [hjy, hyz, and_self, ↓reduceIte, map_one, mul_one]
          rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
        · have hyz : y ≠ z := fun h => hjz (hjy.trans h)
          simp [hjy, hyz]
      · simp [hjy]
    simp_rw [hinner]
    have hsumj :
        ∑ j : Fin n → Bool, (if j = y ∧ j = z then (((2 : ℝ) ^ n)⁻¹ : ℂ) else 0) =
          if y = z then (((2 : ℝ) ^ n)⁻¹ : ℂ) else 0 := by
      rw [Finset.sum_eq_single y (fun j _ hj => by simp [hj]) (by simp)]
      simp
    simp_rw [hsumj, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    split_ifs
    · push_cast
      exact mul_inv_cancel₀ (by positivity : ((2 : ℂ) ^ n) ≠ 0)
    · simp
  sum_L_mul := by
    rw [Fintype.sum_equiv (Fintype.equivFin ((Fin n → Bool) × (Fin n → Bool))).symm _
      (fun p : (Fin n → Bool) × (Fin n → Bool) =>
        ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single (p.1 + x) (p.2 + x) (1 : ℂ))ᴴ *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single (p.1 + x) (p.2 + x) (1 : ℂ)))
      (fun _ => rfl)]
    ext y z
    rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, map_mul, Complex.star_def, Complex.conj_ofReal]
    have hinner (i j : Fin n → Bool) :
        ∑ w : Fin n → Bool,
            (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
                (starRingEnd ℂ) (if i + x = w ∧ j + x = y then 1 else 0) *
              ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * if i + x = w ∧ j + x = z then 1 else 0) =
          if j + x = y ∧ j + x = z then (((2 : ℝ) ^ n)⁻¹ : ℂ) else 0 := by
      rw [Finset.sum_eq_single (i + x) (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
      simp only [true_and]
      by_cases hjy : j + x = y
      · by_cases hjz : j + x = z
        · have hyz : y = z := hjy.symm.trans hjz
          simp only [hjy, hyz, and_self, ↓reduceIte, map_one, mul_one]
          rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
        · have hyz : y ≠ z := fun h => hjz (hjy.trans h)
          simp [hjy, hyz]
      · simp [hjy]
    simp_rw [hinner]
    have hsumj :
        ∑ j : Fin n → Bool, (if j + x = y ∧ j + x = z then (((2 : ℝ) ^ n)⁻¹ : ℂ) else 0) =
          if y = z then (((2 : ℝ) ^ n)⁻¹ : ℂ) else 0 := by
      rw [Finset.sum_eq_single (y + x) (fun j _ hj => by
        have hne : j + x ≠ y := fun h => hj (by
          rw [← h, add_assoc, Cslib.BitString.add_self, add_zero])
        simp [hne]) (by simp)]
      rw [add_assoc, Cslib.BitString.add_self, add_zero]
      simp
    simp_rw [hsumj, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    split_ifs
    · push_cast
      exact mul_inv_cancel₀ (by positivity : ((2 : ℂ) ^ n) ≠ 0)
    · simp

/-- Eq. `\label{xx}` (`main.tex:516`): `searchChannelX x` realizes $|x\rangle\langle x|$ with
$\eta = 1$ and $F_0 = |0\rangle\langle 0|^{\otimes n}$. -/
theorem searchChannelX_kroneckerOp {n : ℕ} (x : Fin n → Bool) :
    (searchChannelX x).kroneckerOp =
      pqcTargetOp (pureState (ket (0 : Fin n → Bool))) (pureState (ket x)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, pqcTargetOp_proj0_apply]
  change (∑ idx : Fin (Fintype.card ((Fin n → Bool) × (Fin n → Bool))),
    ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
      Matrix.single ((Fintype.equivFin _).symm idx).1 ((Fintype.equivFin _).symm idx).2 1) ⊗ₖ
    entryConj ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
      Matrix.single (((Fintype.equivFin _).symm idx).1 + x)
        (((Fintype.equivFin _).symm idx).2 + x) 1)) (a, b) (c, d) = _
  rw [Fintype.sum_equiv (Fintype.equivFin ((Fin n → Bool) × (Fin n → Bool))).symm _
    (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single p.1 p.2 1) ⊗ₖ
        entryConj ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
          Matrix.single (p.1 + x) (p.2 + x) 1))
    (fun _ => rfl)]
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, entryConj_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, map_mul, Complex.star_def, Complex.conj_ofReal, pureState_apply, ket_apply]
  rw [Finset.sum_eq_single a (fun i _ hi => by
    rw [Finset.sum_eq_zero fun j _ => by simp [hi]]) (by simp)]
  rw [Finset.sum_eq_single c (fun j _ hj => by simp [hj]) (by simp)]
  have h1 : (a + x = b) ↔ (b + a = x) := by
    constructor
    · intro h; rw [← h, add_comm a x, add_assoc, Cslib.BitString.add_self, add_zero]
    · intro h; rw [← h, add_comm b a, ← add_assoc, Cslib.BitString.add_self, zero_add]
  have h2 : (c + x = d) ↔ (d + c = x) := by
    constructor
    · intro h; rw [← h, add_comm c x, add_assoc, Cslib.BitString.add_self, add_zero]
    · intro h; rw [← h, add_comm d c, ← add_assoc, Cslib.BitString.add_self, zero_add]
  simp only [true_and, ↓reduceIte, mul_one, h1, h2]
  by_cases hb : b + a = x <;> by_cases hd : d + c = x
  · simp only [hb, hd, and_self, ↓reduceIte, map_one, mul_one]
    rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
  · simp [hb, hd]
  · simp [hb, hd]
  · simp [hb, hd]

/-- Appendix B Pauli searching oracle $\mathcal{C}_{\mathrm{search}} = \frac{2}{3}\mathcal{C}_x +
\frac{1}{3}\mathcal{C}_I$ (`main.tex:530`). -/
noncomputable def pauliSearchOracle {n : ℕ} (x : Fin n → Bool) :
    BlockDiagChannel (Fin n → Bool) :=
  BlockDiagChannel.mix (2 / 3 : ℝ) (by norm_num) (by norm_num)
    (searchChannelX x) (searchChannelI n)

/-- **Existence of an $\eta = 1/3$ Pauli searching oracle** (Appendix B, `main.tex:253, 530-531`):
`pauliSearchOracle x` implements `groverOracle x` in PQC with $\eta = 1/3$. -/
theorem isPQCOp_pauliSearchOracle {n : ℕ} (x : Fin n → Bool) :
    IsPQCOp (pauliSearchOracle x) (groverOracle x) (1 / 3 : ℝ) := by
  refine isPQCOp_iff.mpr ⟨pureState (ket 0), pureState_ket_zero_fixes_zero n, by norm_num, ?_⟩
  rw [pauliSearchOracle, BlockDiagChannel.kroneckerOp_mix, searchChannelX_kroneckerOp,
    searchChannelI_kroneckerOp]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, pqcTargetOp_proj0_apply, groverOracle,
    Matrix.neg_apply, smul_eq_mul]
  push_cast
  ring

theorem isPauliSearchOracle_pauliSearchOracle {n : ℕ} (x : Fin n → Bool) :
    IsPauliSearchOracle (pauliSearchOracle x) x (1 / 3 : ℝ) :=
  isPauliSearchOracle_of_isPQCOp_groverOracle (isPQCOp_pauliSearchOracle x)

/-! ### Controlled channel $c\text{-}\mathcal{C}_{\mathrm{search}}$, $\rho_{\mathrm{in}}$,
and $\rho_{\mathrm{out}}$ (`\label{rhoin}`, `main.tex:255-268, 532-536`) -/

/-- Controlled version $c\text{-}\mathcal{C}$ of a block-diagonal channel $\mathcal{C}$ acting on
an ancilla control qubit (`Bool`) tensored with the PQC register (`Bool × ι`): applies the
identity when the control qubit is $|0\rangle$ and applies $\mathcal{C}$ when the control qubit is
$|1\rangle$ (`main.tex:255`). -/
noncomputable def controlledChannelApply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : BlockDiagChannel ι)
    (ρ : Matrix (Bool × (Bool × ι)) (Bool × (Bool × ι)) ℂ) :
    Matrix (Bool × (Bool × ι)) (Bool × (Bool × ι)) ℂ :=
  let P0 : Matrix Bool Bool ℂ := Matrix.single false false 1
  let P1 : Matrix Bool Bool ℂ := Matrix.single true true 1
  (P0 ⊗ₖ (1 : Matrix (Bool × ι) _ ℂ)) * ρ * (P0 ⊗ₖ (1 : Matrix (Bool × ι) _ ℂ))ᴴ +
    ∑ i : Fin C.numKraus, (P1 ⊗ₖ C.kraus i) * ρ * (P1 ⊗ₖ C.kraus i)ᴴ

/-- Initial state $\rho_{\mathrm{in}} = \left(\frac{\eta}{1+\eta}|0\rangle\langle 0| +
\frac{1}{1+\eta}|1\rangle\langle 1|\right) \otimes |+\rangle\langle +|^{\otimes (n+1)}$
(Eq. `\label{rhoin}`, `main.tex:257`). -/
noncomputable def searchRhoIn (η : ℝ) (n : ℕ) :
    Matrix (Bool × (Bool × (Fin n → Bool))) (Bool × (Bool × (Fin n → Bool))) ℂ :=
  (Matrix.diagonal fun b : Bool =>
      if b then ((1 / (1 + η) : ℝ) : ℂ) else ((η / (1 + η) : ℝ) : ℂ)) ⊗ₖ
    pureState (plusStateAnc n)

theorem partialTraceLeft_controlledChannelApply_searchRhoIn {n : ℕ}
    (C : BlockDiagChannel (Fin n → Bool)) (η : ℝ) :
    partialTraceLeft (controlledChannelApply C (searchRhoIn η n)) =
      ((η / (1 + η) : ℝ) : ℂ) • pureState (plusStateAnc n) +
        ((1 / (1 + η) : ℝ) : ℂ) • C.apply (pureState (plusStateAnc n)) := by
  let P0 : Matrix Bool Bool ℂ := Matrix.single false false 1
  let P1 : Matrix Bool Bool ℂ := Matrix.single true true 1
  let D : Matrix Bool Bool ℂ := Matrix.diagonal fun b : Bool =>
    if b then ((1 / (1 + η) : ℝ) : ℂ) else ((η / (1 + η) : ℝ) : ℂ)
  have hP0 : P0 * D * P0ᴴ = ((η / (1 + η) : ℝ) : ℂ) • P0 := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fintype.sum_bool]
    cases a <;> cases b <;> simp [P0, D, conjTranspose_apply]
  have hP1 : P1 * D * P1ᴴ = ((1 / (1 + η) : ℝ) : ℂ) • P1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Fintype.sum_bool]
    cases a <;> cases b <;> simp [P1, D, conjTranspose_apply]
  have hksum :
      ∑ i : Fin C.numKraus,
          (((1 / (1 + η) : ℝ) : ℂ) • P1) ⊗ₖ
            (C.kraus i * pureState (plusStateAnc n) * (C.kraus i)ᴴ) =
        (((1 / (1 + η) : ℝ) : ℂ) • P1) ⊗ₖ C.apply (pureState (plusStateAnc n)) := by
    ext ⟨a, u⟩ ⟨b, v⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, C.apply_eq_sum, Finset.mul_sum]
  have hctrl : controlledChannelApply C (searchRhoIn η n) =
      (((η / (1 + η) : ℝ) : ℂ) • P0) ⊗ₖ pureState (plusStateAnc n) +
        (((1 / (1 + η) : ℝ) : ℂ) • P1) ⊗ₖ C.apply (pureState (plusStateAnc n)) := by
    change (P0 ⊗ₖ (1 : Matrix (Bool × (Fin n → Bool)) _ ℂ)) * (D ⊗ₖ pureState (plusStateAnc n)) *
        (P0 ⊗ₖ (1 : Matrix (Bool × (Fin n → Bool)) _ ℂ))ᴴ +
      ∑ i : Fin C.numKraus, (P1 ⊗ₖ C.kraus i) * (D ⊗ₖ pureState (plusStateAnc n)) *
        (P1 ⊗ₖ C.kraus i)ᴴ = _
    simp_rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hP0, hP1]
    rw [hksum]
  rw [hctrl]
  ext x y
  rw [partialTraceLeft_apply, Fintype.sum_bool]
  simp only [Matrix.add_apply, kroneckerMap_apply, Matrix.smul_apply, P0, P1,
    Matrix.single_apply, Bool.false_eq_true, Bool.true_eq_false, and_self,
    ↓reduceIte, mul_zero, mul_one, smul_eq_mul]
  ring

/-- First mixture component $\rho_I = \frac{I}{2} \otimes |+\rangle\langle +|^{\otimes n}$
(`main.tex:265`). -/
noncomputable def searchRhoI (n : ℕ) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  ((2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ pureState (plusState n)

/-- Second mixture component $\rho_x = 2^{-(n+1)}(I \otimes I_n + X \otimes Q_x)$
(`main.tex:265`). -/
noncomputable def searchRhoX {n : ℕ} (x : Fin n → Bool) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  probeState x

/-- Target output state $\rho_{\mathrm{out}} = \frac{1}{2}(\rho_I + \rho_x)$
(Eq. `\label{oott}`, `main.tex:261, 265`). -/
noncomputable def searchRhoOut {n : ℕ} (x : Fin n → Bool) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  (2⁻¹ : ℂ) • (searchRhoI n + searchRhoX x)

theorem isDensityMatrix_searchRhoI (n : ℕ) : IsDensityMatrix (searchRhoI n) := by
  have h1 : IsDensityMatrix ((2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) := by
    refine ⟨?_, ?_⟩
    · have h : ((2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) =
          ((2⁻¹ : ℝ) • (1 : Matrix Bool Bool ℂ)) := by
        ext a b; simp [Complex.real_smul]
      rw [h]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_bool, smul_eq_mul]
      norm_num
  have h2 : IsDensityMatrix (pureState (plusState n)) :=
    isDensityMatrix_pureState (norm_plusState n)
  refine ⟨h1.posSemidef.kronecker h2.posSemidef, ?_⟩
  rw [searchRhoI, Matrix.trace_kronecker, h1.trace_eq_one, h2.trace_eq_one, mul_one]

theorem isDensityMatrix_searchRhoOut {n : ℕ} (x : Fin n → Bool) :
    IsDensityMatrix (searchRhoOut x) := by
  have hI := isDensityMatrix_searchRhoI n
  have hX := isDensityMatrix_probeState x
  refine ⟨?_, ?_⟩
  · have h : searchRhoOut x = ((2⁻¹ : ℝ) • (searchRhoI n + searchRhoX x)) := by
      ext p q
      simp only [searchRhoOut, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; rfl
    rw [h]
    exact (hI.posSemidef.add hX.posSemidef).smul (by norm_num)
  · rw [searchRhoOut, searchRhoX, Matrix.trace_smul, Matrix.trace_add, hI.trace_eq_one,
      hX.trace_eq_one, smul_eq_mul]
    norm_num

private theorem pureState_plusState_apply {n : ℕ} (y z : Fin n → Bool) :
    pureState (plusState n) y z = (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
  simp only [pureState_apply, plusState_apply, Complex.star_def, Complex.conj_ofReal]
  rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl

private theorem pureState_plusStateAnc_apply {n : ℕ} (a b : Bool) (y z : Fin n → Bool) :
    pureState (plusStateAnc n) (a, y) (b, z) = (2⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
  simp only [pureState_apply, plusStateAnc_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ))
      = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)) := by ring
    _ = (2⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
        rw [h2, inv_sqrt_two_pow_mul_self]; push_cast; rfl

private theorem searchChannelI_apply_plusStateAnc (n : ℕ) (a b : Bool) (y z : Fin n → Bool) :
    (searchChannelI n).apply (pureState (plusStateAnc n)) (a, y) (b, z) =
      (if a = b then (1 : ℂ) else -1) * ((2⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ)) := by
  rw [(searchChannelI n).apply_eq_sum, Matrix.sum_apply]
  simp_rw [BlockDiagChannel.kraus_eq_blockDiag]
  change ∑ idx : Fin (Fintype.card (Fin n → Bool)),
      (blockDiag
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
            pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm idx))
          (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
            pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm idx))) *
        pureState (plusStateAnc n) *
        (blockDiag
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
            pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm idx))
          (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) •
            pauliXPow ((Fintype.equivFin (Fin n → Bool)).symm idx))))ᴴ) (a, y) (b, z) = _
  rw [Fintype.sum_equiv (Fintype.equivFin (Fin n → Bool)).symm _
    (fun α : Fin n → Bool =>
      (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)
          (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)) *
        pureState (plusStateAnc n) *
        (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)
          (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)))ᴴ) (a, y) (b, z))
    (fun _ => rfl)]
  have hterm (α : Fin n → Bool) :
      (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)
          (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)) *
        pureState (plusStateAnc n) *
        (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)
          (-((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • pauliXPow α)))ᴴ) (a, y) (b, z) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) * ((if a = b then (1 : ℂ) else -1) *
          ((2⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ))) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, blockDiag_apply,
      conjTranspose_apply, pureState_plusStateAnc_apply]
    cases a <;> cases b <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        star_zero, Finset.sum_const_zero, add_zero, zero_add, Matrix.neg_apply, Matrix.smul_apply,
        pauliXPow_apply, smul_eq_mul, map_neg, map_mul, Complex.star_def, Complex.conj_ofReal]
    · rw [Finset.sum_eq_single (z + α) (fun v _ hv => by simp [hv]) (by simp)]
      rw [Finset.sum_eq_single (y + α) (fun u _ hu => by simp [hu]) (by simp)]
      simp only [↓reduceIte, map_one, mul_one]
      have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
          (((2 : ℝ) ^ n)⁻¹ : ℂ) := by rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
      rw [← hsq]; ring
    · rw [Finset.sum_eq_single (z + α) (fun v _ hv => by simp [hv]) (by simp)]
      rw [Finset.sum_eq_single (y + α) (fun u _ hu => by simp [hu]) (by simp)]
      simp only [↓reduceIte, map_one, mul_one]
      have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
          (((2 : ℝ) ^ n)⁻¹ : ℂ) := by rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
      rw [← hsq]; ring
    · rw [Finset.sum_eq_single (z + α) (fun v _ hv => by simp [hv]) (by simp)]
      rw [Finset.sum_eq_single (y + α) (fun u _ hu => by simp [hu]) (by simp)]
      simp only [↓reduceIte, map_one, mul_one]
      have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
          (((2 : ℝ) ^ n)⁻¹ : ℂ) := by rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
      rw [← hsq]; ring
    · rw [Finset.sum_eq_single (z + α) (fun v _ hv => by simp [hv]) (by simp)]
      rw [Finset.sum_eq_single (y + α) (fun u _ hu => by simp [hu]) (by simp)]
      simp only [↓reduceIte, map_one, mul_one]
      have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
          (((2 : ℝ) ^ n)⁻¹ : ℂ) := by rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
      rw [← hsq]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : ((2 : ℂ) ^ n) ≠ 0), one_mul]

private theorem searchChannelX_apply_plusStateAnc {n : ℕ} (x : Fin n → Bool)
    (a b : Bool) (y z : Fin n → Bool) :
    (searchChannelX x).apply (pureState (plusStateAnc n)) (a, y) (b, z) =
      (2⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        if a = b then (if y = z then 1 else 0) else pauliXPow x y z := by
  rw [(searchChannelX x).apply_eq_sum, Matrix.sum_apply]
  simp_rw [BlockDiagChannel.kraus_eq_blockDiag]
  refine (Fintype.sum_equiv (Fintype.equivFin ((Fin n → Bool) × (Fin n → Bool))).symm _
    (fun p : (Fin n → Bool) × (Fin n → Bool) =>
      (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ))
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single (p.1 + x) (p.2 + x) (1 : ℂ)) *
        pureState (plusStateAnc n) *
        (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single p.1 p.2 (1 : ℂ))
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single (p.1 + x) (p.2 + x) (1 : ℂ)))ᴴ)
        (a, y) (b, z))
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) := by rw [inv_sqrt_two_pow_mul_self]; push_cast; rfl
  have hterm (i j : Fin n → Bool) :
      (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single i j (1 : ℂ))
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single (i + x) (j + x) (1 : ℂ)) *
        pureState (plusStateAnc n) *
        (blockDiag ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single i j (1 : ℂ))
          ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) • Matrix.single (i + x) (j + x) (1 : ℂ)))ᴴ)
        (a, y) (b, z) =
      if (if a then i + x else i) = y ∧ (if b then i + x else i) = z then
        (((2 : ℝ) ^ n)⁻¹ : ℂ) * ((2⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ))
      else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, blockDiag_apply,
      conjTranspose_apply, pureState_plusStateAnc_apply]
    cases a <;> cases b <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero,
        star_zero, Finset.sum_const_zero, add_zero, zero_add, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, map_mul, Complex.star_def, Complex.conj_ofReal]
    · rw [Finset.sum_eq_single j (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
      rw [Finset.sum_eq_single j (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
      by_cases hi : i = y
      · subst hi
        by_cases hz : i = z
        · subst hz
          simp only [and_self, ↓reduceIte, map_one, mul_one]; rw [← hsq]; ring
        · simp [hz]
      · simp [hi]
    · rw [Finset.sum_eq_single (j + x) (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
      rw [Finset.sum_eq_single j (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
      by_cases hi : i = y
      · subst hi
        by_cases hz : i + x = z
        · subst hz
          simp only [and_self, ↓reduceIte, map_one, mul_one]; rw [← hsq]; ring
        · simp [hz]
      · simp [hi]
    · rw [Finset.sum_eq_single j (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
      rw [Finset.sum_eq_single (j + x) (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
      by_cases hz : i = z
      · subst hz
        by_cases hi : i + x = y
        · subst hi
          simp only [and_self, ↓reduceIte, map_one, mul_one]; rw [← hsq]; ring
        · simp [hi]
      · simp [hz]
    · rw [Finset.sum_eq_single (j + x) (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
      rw [Finset.sum_eq_single (j + x) (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
      by_cases hi : i + x = y
      · subst hi
        by_cases hz : i + x = z
        · subst hz
          simp only [and_self, ↓reduceIte, map_one, mul_one]; rw [← hsq]; ring
        · simp [hz]
      · simp [hi]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  have h2ne : ((2 : ℂ) ^ n) ≠ 0 := by positivity
  cases a <;> cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    pauliXPow_apply]
  · rw [Finset.sum_eq_single y (fun i _ hi => by simp [hi]) (by simp)]
    simp only [true_and]
    split_ifs
    · push_cast; field_simp [h2ne]
    · ring
  · rw [Finset.sum_eq_single y (fun i _ hi => by simp [hi]) (by simp)]
    simp only [true_and, eq_comm (a := y + x)]
    split_ifs
    · push_cast; field_simp [h2ne]
    · ring
  · rw [Finset.sum_eq_single z (fun i _ hi => by simp [hi]) (by simp)]
    simp only [and_true]
    have hiff : (z + x = y) ↔ (z = y + x) := by
      constructor
      · intro h; rw [← h, add_assoc, Cslib.BitString.add_self, add_zero]
      · intro h; rw [h, add_assoc, Cslib.BitString.add_self, add_zero]
    simp only [hiff]
    split_ifs
    · push_cast; field_simp [h2ne]
    · ring
  · rw [Finset.sum_eq_single (y + x) (fun i _ hi => by
      have hne : i + x ≠ y := fun h =>
        hi (by rw [← h, add_assoc, Cslib.BitString.add_self, add_zero])
      simp [hne]) (by simp)]
    rw [add_assoc, Cslib.BitString.add_self, add_zero]
    simp only [true_and]
    split_ifs
    · push_cast; field_simp [h2ne]
    · ring

/-- **Exact derivation of Eq. `\label{oott}`** (`main.tex:261, 534-535`):
tracing out the control ancilla after applying $c\text{-}\mathcal{C}_{\mathrm{search}}$ to
$\rho_{\mathrm{in}}$ with $\eta = 1/3$ yields $\rho_{\mathrm{out}} = \frac{1}{2}(\rho_I + \rho_x)$.
-/
theorem partialTraceLeft_controlled_pauliSearchOracle {n : ℕ} (x : Fin n → Bool) :
    partialTraceLeft (controlledChannelApply (pauliSearchOracle x) (searchRhoIn (1 / 3 : ℝ) n)) =
      searchRhoOut x := by
  rw [partialTraceLeft_controlledChannelApply_searchRhoIn, pauliSearchOracle,
    BlockDiagChannel.mix_apply]
  ext ⟨a, y⟩ ⟨b, z⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pureState_plusStateAnc_apply,
    searchChannelX_apply_plusStateAnc, searchChannelI_apply_plusStateAnc, searchRhoOut,
    searchRhoI, searchRhoX, probeState, kroneckerMap_apply, pureState_plusState_apply,
    Matrix.one_apply, Prod.mk.injEq, pauliX_apply]
  cases a <;> cases b <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      true_and, false_and, ↓reduceIte, zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add]
  · split_ifs <;> (push_cast; rw [pow_succ']; ring)
  · push_cast; rw [pow_succ']; ring
  · push_cast; rw [pow_succ']; ring
  · split_ifs <;> (push_cast; rw [pow_succ']; ring)

/-- The target-independent diagonal block
$\frac{1}{4}|+\rangle\langle +|^{\otimes n} + 2^{-(n+2)} I_n$ shared by both diagonal blocks of
$\rho_{\mathrm{out}}$ in Eq. `\label{oott}` (`main.tex:261`). -/
noncomputable def searchRhoOutDiag (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (4⁻¹ : ℂ) • pureState (plusState n) + ((((2 : ℝ) ^ (n + 2))⁻¹ : ℝ) : ℂ) • 1

theorem upperLeftBlock_searchRhoOut {n : ℕ} (x : Fin n → Bool) :
    upperLeftBlock (searchRhoOut x) = searchRhoOutDiag n := by
  ext y z
  simp only [upperLeftBlock_apply, searchRhoOut, searchRhoI, searchRhoX, probeState,
    searchRhoOutDiag, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    pureState_plusState_apply, Matrix.one_apply, Prod.mk.injEq, pauliX_apply, Bool.not_false,
    Bool.false_eq_true, true_and, ↓reduceIte, zero_mul, add_zero, smul_eq_mul]
  split_ifs <;> (push_cast; rw [pow_succ', pow_succ']; ring)

theorem lowerRightBlock_searchRhoOut {n : ℕ} (x : Fin n → Bool) :
    lowerRightBlock (searchRhoOut x) = searchRhoOutDiag n := by
  ext y z
  simp only [lowerRightBlock_apply, searchRhoOut, searchRhoI, searchRhoX, probeState,
    searchRhoOutDiag, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
    pureState_plusState_apply, Matrix.one_apply, Prod.mk.injEq, pauliX_apply, Bool.not_true,
    Bool.true_eq_false, true_and, ↓reduceIte, zero_mul, add_zero, smul_eq_mul]
  split_ifs <;> (push_cast; rw [pow_succ', pow_succ']; ring)

private theorem blockDiagChannel_apply_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (C : BlockDiagChannel ι) (s : Finset α)
    (f : α → Matrix (Bool × ι) (Bool × ι) ℂ) :
    C.apply (∑ a ∈ s, f a) = ∑ a ∈ s, C.apply (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [BlockDiagChannel.apply_eq_sum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, C.apply_add, ih]

private theorem pureState_plusStateAnc_eq_searchRhoI_add_sum (n : ℕ) :
    pureState (plusStateAnc n) =
      searchRhoI n +
        ((2⁻¹ : ℂ) * (((2 : ℝ) ^ n)⁻¹ : ℂ)) •
          ∑ α : Fin n → Bool, (pauliX ⊗ₖ pauliXPow α) := by
  ext ⟨a, y⟩ ⟨b, z⟩
  simp only [pureState_plusStateAnc_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    searchRhoI, kroneckerMap_apply, pureState_plusState_apply, Matrix.one_apply, pauliX_apply,
    pauliXPow_apply, smul_eq_mul]
  cases a <;> cases b <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
      ↓reduceIte, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add,
      Finset.sum_const_zero]
  · rw [Finset.sum_eq_single (y + z) (fun α _ hα => by
        have hne : z ≠ y + α := fun he =>
          hα (by rw [he, ← add_assoc, Cslib.BitString.add_self, zero_add])
        simp [hne]) (by simp)]
    rw [← add_assoc, Cslib.BitString.add_self, zero_add]
    simp only [↓reduceIte, mul_one]
  · rw [Finset.sum_eq_single (y + z) (fun α _ hα => by
        have hne : z ≠ y + α := fun he =>
          hα (by rw [he, ← add_assoc, Cslib.BitString.add_self, zero_add])
        simp [hne]) (by simp)]
    rw [← add_assoc, Cslib.BitString.add_self, zero_add]
    simp only [↓reduceIte, mul_one]

/-- Any Pauli searching oracle `C` with $\eta = 1/3$ satisfying `IsPauliSearchOracle C x (1/3)`
automatically produces the exact target off-diagonal blocks $2^{-(n+2)} Q_x$ of Eq. `\label{oott}`;
combining with the target-independent diagonal-block form `searchRhoOutDiag n` yields
$\rho_{\mathrm{out}} = \mathrm{searchRhoOut}\,x$. -/
theorem partialTraceLeft_controlled_eq_searchRhoOut_of_oracle {n : ℕ} {x : Fin n → Bool}
    {C : BlockDiagChannel (Fin n → Bool)}
    (hOracle : IsPauliSearchOracle C x (1 / 3 : ℝ))
    (hDiag0 : upperLeftBlock
      (partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))) =
      searchRhoOutDiag n)
    (hDiag1 : lowerRightBlock
      (partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n))) =
      searchRhoOutDiag n) :
    partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) n)) =
      searchRhoOut x := by
  have hUR_I : upperRightBlock (C.apply (searchRhoI n)) = 0 := by
    rw [C.upperRightBlock_apply]
    have h0 : upperRightBlock (searchRhoI n) = 0 := by
      ext y z; simp [upperRightBlock_apply, searchRhoI, kroneckerMap_apply]
    simp [h0]
  have hLL_I : lowerLeftBlock (C.apply (searchRhoI n)) = 0 := by
    have hH := (C.isDensityMatrix_apply (isDensityMatrix_searchRhoI n)).posSemidef.isHermitian
    ext y z
    have h := congrFun (congrFun hH.eq (true, y)) (false, z)
    rw [lowerLeftBlock_apply, ← h, conjTranspose_apply]
    have h0 := congrFun (congrFun hUR_I z) y
    rw [upperRightBlock_apply, Matrix.zero_apply] at h0
    simp [h0]
  have hC_sum :
      C.apply (∑ α : Fin n → Bool, (pauliX ⊗ₖ pauliXPow α)) =
        (2 / 3 : ℂ) • (pauliX ⊗ₖ pauliXPow x) +
          (-(1 / 3 : ℂ)) • ∑ α : Fin n → Bool, (pauliX ⊗ₖ pauliXPow α) := by
    rw [blockDiagChannel_apply_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      hOracle.apply_target]
    have herase :
        ∑ α ∈ Finset.univ.erase x, C.apply (pauliX ⊗ₖ pauliXPow α) =
          ∑ α ∈ Finset.univ.erase x, (-(1 / 3 : ℂ)) • (pauliX ⊗ₖ pauliXPow α) := by
      refine Finset.sum_congr rfl fun α hα => ?_
      have h := hOracle.apply_ne α (Finset.ne_of_mem_erase hα)
      simpa using h
    rw [herase, ← Finset.smul_sum]
    have hsplit :
        ∑ α : Fin n → Bool, (pauliX ⊗ₖ pauliXPow α) =
          (pauliX ⊗ₖ pauliXPow x) + ∑ α ∈ Finset.univ.erase x, (pauliX ⊗ₖ pauliXPow α) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm
    rw [hsplit, smul_add]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  ext ⟨a, y⟩ ⟨b, z⟩
  cases a <;> cases b
  · have h := congrFun (congrFun (hDiag0.trans (upperLeftBlock_searchRhoOut x).symm) y) z
    simpa only [upperLeftBlock_apply] using h
  · rw [partialTraceLeft_controlledChannelApply_searchRhoIn,
      pureState_plusStateAnc_eq_searchRhoI_add_sum, C.apply_add, C.apply_smul, hC_sum]
    have hI0 : C.apply (searchRhoI n) (false, y) (true, z) = 0 := by
      have h := congrFun (congrFun hUR_I y) z
      simpa [upperRightBlock_apply] using h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hI0]
    simp only [searchRhoOut, searchRhoI, searchRhoX, probeState, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
      pauliX_apply, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero, zero_mul, zero_add]
    push_cast
    rw [pow_succ']
    ring
  · rw [partialTraceLeft_controlledChannelApply_searchRhoIn,
      pureState_plusStateAnc_eq_searchRhoI_add_sum, C.apply_add, C.apply_smul, hC_sum]
    have hI0 : C.apply (searchRhoI n) (true, y) (false, z) = 0 := by
      have h := congrFun (congrFun hLL_I y) z
      simpa [lowerLeftBlock_apply] using h
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hI0]
    simp only [searchRhoOut, searchRhoI, searchRhoX, probeState, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq,
      pauliX_apply, Bool.true_eq_false, false_and, ↓reduceIte, mul_zero, zero_mul, zero_add]
    push_cast
    rw [pow_succ']
    ring
  · have h := congrFun (congrFun (hDiag1.trans (lowerRightBlock_searchRhoOut x).symm) y) z
    simpa only [lowerRightBlock_apply] using h

/-- Exact Pauli expectations on $\rho_{\mathrm{out}}$:
$\mathrm{Tr}((X \otimes Q_\alpha)\rho_{\mathrm{out}}) = 1/2$ if $\alpha = x$ and $0$ if
$\alpha \neq x$. -/
theorem trace_pauliX_pauliXPow_mul_searchRhoOut {n : ℕ} (x α : Fin n → Bool) :
    ((pauliX ⊗ₖ pauliXPow α) * searchRhoOut x).trace =
      if α = x then (2⁻¹ : ℂ) else 0 := by
  have hI : ((pauliX ⊗ₖ pauliXPow α) * searchRhoI n).trace = 0 := by
    rw [searchRhoI, ← mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, trace_pauliX, smul_zero, zero_mul]
  have hX : ((pauliX ⊗ₖ pauliXPow α) * searchRhoX x).trace = if α = x then 1 else 0 := by
    rw [searchRhoX, probeState, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_kronecker, trace_pauliX, zero_mul, zero_add,
      ← mul_kronecker_mul, pauliX_mul_self, Matrix.trace_kronecker, Matrix.trace_one,
      Fintype.card_bool, trace_pauliXPow_mul, smul_eq_mul]
    split_ifs
    · push_cast; rw [pow_succ']; exact inv_mul_cancel₀ (by positivity : (2 : ℂ) * (2 : ℂ) ^ n ≠ 0)
    · simp
  rw [searchRhoOut, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    hI, hX, zero_add, smul_eq_mul]
  split_ifs <;> ring

/-- **Formalization note (`main.tex:263`)**: for $\alpha \neq x$,
$\mathrm{Tr}((X \otimes Q_\alpha)\rho_{\mathrm{out}}) = 0$ (not $-1/2$ as written in passing at
`main.tex:263`). -/
theorem searchRhoOut_off_target_ne_neg_half {n : ℕ} {x α : Fin n → Bool} (hα : α ≠ x) :
    ((pauliX ⊗ₖ pauliXPow α) * searchRhoOut x).trace = 0 ∧
      ((pauliX ⊗ₖ pauliXPow α) * searchRhoOut x).trace ≠ -(2⁻¹ : ℂ) := by
  simp [trace_pauliX_pauliXPow_mul_searchRhoOut, hα]

/-! ### $X$-basis POVM measurement (`\label{ste}`, `main.tex:265-280`) -/

/-- The $(n+1)$-qubit Hadamard unitary $H \otimes H^{\otimes n}$ mapping the $X$-basis to the
computational basis. -/
noncomputable def xBasisUnitary (n : ℕ) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  Gate.hadamardMatrix ⊗ₖ hadamardN n

theorem xBasisUnitary_isHermitian (n : ℕ) : (xBasisUnitary n).IsHermitian := by
  rw [IsHermitian, xBasisUnitary, conjTranspose_kronecker, ← Matrix.star_eq_conjTranspose,
    Gate.star_hadamardMatrix, (hadamardN_isHermitian n).eq]

theorem xBasisUnitary_mul_self (n : ℕ) : xBasisUnitary n * xBasisUnitary n = 1 := by
  rw [xBasisUnitary, ← mul_kronecker_mul, hadamardN_mul_self]
  have hH : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
    rwa [Gate.star_hadamardMatrix] at h
  rw [hH, one_kronecker_one]

theorem xBasisUnitary_mem_unitaryGroup (n : ℕ) :
    xBasisUnitary n ∈ unitaryGroup (Bool × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (xBasisUnitary_isHermitian n).eq,
    xBasisUnitary_mul_self]

/-- The $(n+1)$-qubit $X$-basis projective POVM on `Bool × (Fin n → Bool)` via
`Cslib.Quantum.POVM.basis.comap`. -/
noncomputable def xBasisPOVM (n : ℕ) :
    POVM (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) :=
  POVM.basis.comap (xBasisUnitary n) (xBasisUnitary_mem_unitaryGroup n)

/-- Probability of obtaining outcome `β = (β₀, βbar)` when measuring `searchRhoOut x` in the
$X$-basis (`main.tex:265-268`). -/
noncomputable def searchOutcomeProb {n : ℕ} (x : Fin n → Bool) (β : Bool × (Fin n → Bool)) : ℝ :=
  (xBasisPOVM n).densityProb (searchRhoOut x) β

theorem searchOutcomeProb_eq_densityProb {n : ℕ} (x : Fin n → Bool) (β : Bool × (Fin n → Bool)) :
    searchOutcomeProb x β = (xBasisPOVM n).densityProb (searchRhoOut x) β := by
  rfl

theorem searchOutcomeProb_nonneg {n : ℕ} (x : Fin n → Bool) (β : Bool × (Fin n → Bool)) :
    0 ≤ searchOutcomeProb x β :=
  POVM.densityProb_nonneg _ (isDensityMatrix_searchRhoOut x).posSemidef β

theorem sum_searchOutcomeProb_eq_one {n : ℕ} (x : Fin n → Bool) :
    ∑ β : Bool × (Fin n → Bool), searchOutcomeProb x β = 1 := by
  simp_rw [searchOutcomeProb]
  rw [POVM.sum_densityProb, (isDensityMatrix_searchRhoOut x).trace_eq_one, Complex.one_re]

private theorem hadamardMatrix_mul_pauliX_mul_hadamardMatrix :
    Gate.hadamardMatrix * pauliX * Gate.hadamardMatrix = pauliZ := by
  ext a b
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Fintype.sum_bool]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  cases a <;> cases b
  · simp only [hadamardMatrix_apply, pauliX_apply, pauliZ_apply, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one]
    linear_combination 2 * h2
  · simp only [hadamardMatrix_apply, pauliX_apply, pauliZ_apply, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one]
    ring
  · simp only [hadamardMatrix_apply, pauliX_apply, pauliZ_apply, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one]
    ring
  · simp only [hadamardMatrix_apply, pauliX_apply, pauliZ_apply, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, add_zero, zero_add, mul_one]
    linear_combination -2 * h2

/-- **Exact $X$-basis measurement probability law** (Eq. `\label{ste}`, `main.tex:265-268`):
$$\Pr[\beta = (\beta_0, \bar{\beta})] = \frac{1}{4}\mathbf{1}_{\bar{\beta}=0} +
2^{-(n+1)}\mathbf{1}_{\beta_0 \oplus (x \cdot \bar{\beta}) = 0}.$$
-/
theorem searchOutcomeProb_eq {n : ℕ} (x : Fin n → Bool) (β : Bool × (Fin n → Bool)) :
    searchOutcomeProb x β =
      (if β.2 = 0 then (4⁻¹ : ℝ) else 0) +
        (if (β.1 ^^ (x ⬝ᵥ β.2)) = false then ((2 : ℝ) ^ (n + 1))⁻¹ else 0) := by
  rw [searchOutcomeProb, xBasisPOVM, POVM.densityProb_comap, POVM.densityProb_basis,
    densityConj_apply, (xBasisUnitary_isHermitian n).eq]
  have hconjI :
      xBasisUnitary n * searchRhoI n * xBasisUnitary n =
        ((2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ pureState (ket (0 : Fin n → Bool)) := by
    rw [xBasisUnitary, searchRhoI, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    have hH1 : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
      rwa [Gate.star_hadamardMatrix] at h
    have hHp : hadamardN n * pureState (plusState n) * hadamardN n =
        pureState (ket (0 : Fin n → Bool)) := by
      ext y z
      have hv := congrFun (hadamardN_mulVec_plusState n) y
      have hw := congrFun (hadamardN_mulVec_plusState n) z
      simp only [Matrix.mul_apply, pureState_apply]
      calc
        ∑ k : Fin n → Bool, (∑ j : Fin n → Bool, hadamardN n y j * ((plusState n).ofLp j *
              star ((plusState n).ofLp k))) * hadamardN n k z
          = (∑ j : Fin n → Bool, hadamardN n y j * (plusState n).ofLp j) *
              star (∑ k : Fin n → Bool, hadamardN n z k * (plusState n).ofLp k) := by
            rw [star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hHzk : star (hadamardN n z k) = hadamardN n k z := by
              have := congrFun (congrFun (hadamardN_isHermitian n).eq k) z
              simpa [conjTranspose_apply] using this
            rw [star_mul', hHzk]; ring
        _ = (ket (0 : Fin n → Bool)).ofLp y * star ((ket (0 : Fin n → Bool)).ofLp z) := by
            change (hadamardN n *ᵥ (plusState n).ofLp) y *
              star ((hadamardN n *ᵥ (plusState n).ofLp) z) = _
            rw [hv, hw]
    rw [hH1, hHp]
  have hconjX :
      xBasisUnitary n * searchRhoX x * xBasisUnitary n =
        ((2 : ℂ) ^ (n + 1))⁻¹ • (1 + pauliZ ⊗ₖ pauliZPow x) := by
    rw [searchRhoX, probeState, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, xBasisUnitary_mul_self, xBasisUnitary, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hadamardMatrix_mul_pauliX_mul_hadamardMatrix,
      hadamardN_mul_pauliXPow_mul_hadamardN]
  rw [searchRhoOut, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    hconjI, hconjX]
  simp only [Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply,
    pureState_apply, ket_apply, pauliZ_apply, pauliZPow_apply, smul_eq_mul, ↓reduceIte,
    mul_one]
  have hre_part :
      ((2⁻¹ : ℂ) * ((2⁻¹ : ℂ) * ((if β.2 = 0 then (1 : ℂ) else 0) *
            star (if β.2 = 0 then (1 : ℂ) else 0)) +
          ((2 : ℂ) ^ (n + 1))⁻¹ * (1 + (if β.1 then (-1 : ℂ) else 1) *
            (signVal (x ⬝ᵥ β.2) : ℂ)))).re =
        (if β.2 = 0 then (4⁻¹ : ℝ) else 0) +
          (if (β.1 ^^ (x ⬝ᵥ β.2)) = false then ((2 : ℝ) ^ (n + 1))⁻¹ else 0) := by
    have hsign : (if β.1 then (-1 : ℂ) else 1) * (signVal (x ⬝ᵥ β.2) : ℂ) =
        (signVal (β.1 ^^ (x ⬝ᵥ β.2)) : ℂ) := by
      cases β.1 <;> cases (x ⬝ᵥ β.2) <;> simp [signVal]
    rw [hsign]
    have hsplit : (2⁻¹ : ℂ) * (((2 : ℂ) ^ (n + 1))⁻¹ * (1 + (signVal (β.1 ^^ (x ⬝ᵥ β.2)) : ℂ))) =
        if (β.1 ^^ (x ⬝ᵥ β.2)) = false then (((2 : ℝ) ^ (n + 1))⁻¹ : ℂ) else 0 := by
      cases (β.1 ^^ (x ⬝ᵥ β.2))
      · simp only [↓reduceIte, signVal_false, Complex.ofReal_one]
        push_cast; ring
      · simp only [Bool.true_eq_false, ↓reduceIte, signVal_true, Complex.ofReal_neg,
          Complex.ofReal_one, add_neg_cancel, mul_zero]
    rw [mul_add, hsplit]
    by_cases h0 : β.2 = 0
    · simp only [h0, ↓reduceIte, mul_one, star_one]
      cases (β.1 ^^ (x ⬝ᵥ (0 : Fin n → Bool)))
      · simp only [↓reduceIte, Complex.add_re]
        rw [show (2⁻¹ : ℂ) * (2⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.ofReal_re,
          show (((2 : ℝ) ^ (n + 1))⁻¹ : ℂ) = ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
        rw [show (2⁻¹ : ℂ) * (2⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
    · simp only [h0, ↓reduceIte, mul_zero, zero_mul, zero_add]
      cases (β.1 ^^ (x ⬝ᵥ β.2))
      · simp only [↓reduceIte]
        rw [show (((2 : ℝ) ^ (n + 1))⁻¹ : ℂ) = ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      · simp
  exact hre_part

/-- Every non-discarded outcome ($\bar{\beta} \neq 0$) satisfies Eq. `\label{ste}`:
$\Pr[\beta = (\beta_0, \bar{\beta})] = 0$ whenever $\bar{\beta} \neq 0$ and
$\beta_0 \oplus (x \cdot \bar{\beta}) = \mathrm{true}$. -/
theorem searchOutcomeProb_eq_zero_of_parity_true {n : ℕ} (x : Fin n → Bool)
    {β : Bool × (Fin n → Bool)} (hβ : β.2 ≠ 0) (hpar : (β.1 ^^ (x ⬝ᵥ β.2)) = true) :
    searchOutcomeProb x β = 0 := by
  simp [searchOutcomeProb_eq, hβ, hpar]

/-- Exact single-sample orthogonality probability: for every nonzero vector $w \in \mathbb{F}_2^n$,
$\Pr_{\beta \sim \rho_{\mathrm{out}}}[\bar{\beta} \cdot w = 0] = 3 / 4$. -/
theorem sum_searchOutcomeProb_orth_eq {n : ℕ} (x : Fin n → Bool) {w : Fin n → Bool}
    (hw : w ≠ 0) :
    ∑ β ∈ Finset.univ.filter (fun β : Bool × (Fin n → Bool) => β.2 ⬝ᵥ w = false),
        searchOutcomeProb x β = 3 / 4 := by
  simp_rw [searchOutcomeProb_eq, Finset.sum_add_distrib]
  have hS1 :
      ∑ β ∈ Finset.univ.filter (fun β : Bool × (Fin n → Bool) => β.2 ⬝ᵥ w = false),
          (if β.2 = 0 then (4⁻¹ : ℝ) else 0) = 1 / 2 := by
    have hrew :
        ∑ β ∈ Finset.univ.filter (fun β : Bool × (Fin n → Bool) => β.2 ⬝ᵥ w = false),
            (if β.2 = 0 then (4⁻¹ : ℝ) else 0) =
          ∑ β : Bool × (Fin n → Bool),
            if β.2 ⬝ᵥ w = false then (if β.2 = 0 then (4⁻¹ : ℝ) else 0) else 0 :=
      Finset.sum_filter _ _
    rw [hrew, Fintype.sum_prod_type, Fintype.sum_bool]
    have h0 :
        ∑ b : Fin n → Bool,
            (if b ⬝ᵥ w = false then (if b = 0 then (4⁻¹ : ℝ) else 0) else 0) = 4⁻¹ := by
      rw [Finset.sum_eq_single (0 : Fin n → Bool) (fun b _ hb => by simp [hb]) (by simp)]
      simp [zero_dotProduct]
    rw [h0]; norm_num
  have hS2 :
      ∑ β ∈ Finset.univ.filter (fun β : Bool × (Fin n → Bool) => β.2 ⬝ᵥ w = false),
          (if (β.1 ^^ (x ⬝ᵥ β.2)) = false then ((2 : ℝ) ^ (n + 1))⁻¹ else 0) = 1 / 4 := by
    have hrew :
        ∑ β ∈ Finset.univ.filter (fun β : Bool × (Fin n → Bool) => β.2 ⬝ᵥ w = false),
            (if (β.1 ^^ (x ⬝ᵥ β.2)) = false then ((2 : ℝ) ^ (n + 1))⁻¹ else 0) =
          ∑ β : Bool × (Fin n → Bool),
            if β.2 ⬝ᵥ w = false then
              (if (β.1 ^^ (x ⬝ᵥ β.2)) = false then ((2 : ℝ) ^ (n + 1))⁻¹ else 0)
            else 0 :=
      Finset.sum_filter _ _
    rw [hrew, Fintype.sum_prod_type_right]
    have hinner (b : Fin n → Bool) :
        ∑ b0 : Bool, (if b ⬝ᵥ w = false then
            (if (b0 ^^ (x ⬝ᵥ b)) = false then ((2 : ℝ) ^ (n + 1))⁻¹ else 0)
          else 0) = if b ⬝ᵥ w = false then ((2 : ℝ) ^ (n + 1))⁻¹ else 0 := by
      rw [Fintype.sum_bool]
      by_cases hbw : b ⬝ᵥ w = false
      · simp only [hbw, ↓reduceIte]
        cases (x ⬝ᵥ b) <;> simp
      · simp [hbw]
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      apply hw
      funext i; exact Fin.elim0 i
    have hcard : (Finset.univ.filter (fun b : Fin n → Bool => b ⬝ᵥ w = false)).card =
        2 ^ (n - 1) :=
      card_dotProduct_eq_false hw
    rw [hcard]
    have hpow : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
      have : n + 1 = (n - 1) + 2 := by omega
      rw [this, pow_add]; ring
    push_cast
    rw [hpow]
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hne]
  rw [hS1, hS2]
  norm_num

/-! ### Stabilizer-code interpretation and logical $\bar{X}$ (`main.tex:270-280`) -/

/-- Logical $|1\rangle$ codeword $|v_{1x}\rangle = H^{\otimes (n+1)} (|1\rangle \otimes |x\rangle)$
(`main.tex:270`). -/
noncomputable def logicalKetOne {n : ℕ} (x : Fin n → Bool) :
    EuclideanSpace ℂ (Bool × (Fin n → Bool)) :=
  WithLp.toLp 2 (xBasisUnitary n *ᵥ (ket (true, x)).ofLp)

/-- Logical $\bar{X}$ operator $Z \otimes Z^{r_1} \otimes \dots \otimes Z^{r_n}$ parameterized by
`r : Fin n → Bool` (`main.tex:280`). -/
noncomputable def logicalX {n : ℕ} (r : Fin n → Bool) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  pauliZ ⊗ₖ pauliZPow r

theorem logicalX_eq {n : ℕ} (r : Fin n → Bool) : logicalX r = pauliZ ⊗ₖ pauliZPow r := by
  rfl

/-- Stabilizer property (`main.tex:270`): whenever $\beta = (\beta_0, \bar{\beta})$ satisfies Eq.
`\label{ste}`, $X^{\beta_0} \otimes Q_{\bar{\beta}}$ stabilizes both $|+\rangle^{\otimes (n+1)}$
and $|v_{1x}\rangle$. -/
theorem pauli_stabilizes_logical_codewords {n : ℕ} (x : Fin n → Bool)
    {β : Bool × (Fin n → Bool)} (hste : (β.1 ^^ (x ⬝ᵥ β.2)) = false) :
    let Qβ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
      (if β.1 then pauliX else 1) ⊗ₖ pauliXPow β.2
    Qβ *ᵥ (plusStateAnc n).ofLp = (plusStateAnc n).ofLp ∧
      Qβ *ᵥ (logicalKetOne x).ofLp = (logicalKetOne x).ofLp := by
  intro Qβ
  have hQ_conj :
      xBasisUnitary n * Qβ * xBasisUnitary n =
        (if β.1 then pauliZ else 1) ⊗ₖ pauliZPow β.2 := by
    rw [xBasisUnitary, ← mul_kronecker_mul, ← mul_kronecker_mul,
      hadamardN_mul_pauliXPow_mul_hadamardN]
    congr 1
    cases hβ1 : β.1
    · have hH1 : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
        have h := Matrix.mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
        rwa [Gate.star_hadamardMatrix] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, hH1]
    · simp only [↓reduceIte, hadamardMatrix_mul_pauliX_mul_hadamardMatrix]
  have hQ_eq : Qβ = xBasisUnitary n * ((if β.1 then pauliZ else 1) ⊗ₖ pauliZPow β.2) *
      xBasisUnitary n := by
    rw [← hQ_conj, Matrix.mul_assoc, Matrix.mul_assoc, xBasisUnitary_mul_self, Matrix.mul_one,
      ← Matrix.mul_assoc, xBasisUnitary_mul_self, Matrix.one_mul]
  have hsz : signVal (0 : Bool) = 1 := signVal_false
  have hket0 : xBasisUnitary n *ᵥ (ket (false, (0 : Fin n → Bool))).ofLp =
      (plusStateAnc n).ofLp := by
    funext ⟨a, y⟩
    rw [mulVec, dotProduct]
    simp only [xBasisUnitary, kroneckerMap_apply, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, plusStateAnc_apply, hadamardN_apply,
      hadamardMatrix_apply, Bool.and_false, Bool.false_eq_true, zero_dotProduct, hsz,
      Complex.ofReal_one]
  have hinv (v : Bool × (Fin n → Bool) → ℂ) :
      xBasisUnitary n *ᵥ (xBasisUnitary n *ᵥ v) = v := by
    rw [mulVec_mulVec, xBasisUnitary_mul_self, one_mulVec]
  constructor
  · rw [← hket0, hQ_eq, ← mulVec_mulVec, ← mulVec_mulVec, hinv]
    congr 1
    funext ⟨a, y⟩
    rw [mulVec, dotProduct]
    simp only [kroneckerMap_apply, pauliZPow_apply, ket_apply, Prod.mk.injEq, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases β.1 <;> cases a <;> by_cases hy : y = 0 <;>
      simp [hy, dotProduct_zero, hsz]
  · dsimp only [logicalKetOne]
    rw [hQ_eq, ← mulVec_mulVec, ← mulVec_mulVec, hinv]
    congr 1
    funext ⟨a, y⟩
    rw [mulVec, dotProduct]
    simp only [kroneckerMap_apply, pauliZPow_apply, ket_apply, Prod.mk.injEq, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdot : β.2 ⬝ᵥ x = x ⬝ᵥ β.2 := dotProduct_comm β.2 x
    cases h1 : β.1 <;> cases a <;> by_cases hy : y = x <;>
      simp only [hy, hdot, Bool.false_eq_true, ↓reduceIte, pauliZ_apply,
        Matrix.one_apply, zero_mul, one_mul, true_and, false_and]
    · rw [h1, Bool.false_xor] at hste; simp [hste, signVal_false]
    · rw [h1, Bool.true_xor] at hste
      have hx : x ⬝ᵥ β.2 = true := by cases hxb : x ⬝ᵥ β.2 <;> simp [hxb] at hste ⊢
      simp [hx, signVal_true]

/-- Logical $\bar{X}$ decoding identity (`main.tex:270, 280`):
$H^{\otimes (n+1)} \bar{X}(r) |+\rangle^{\otimes (n+1)} = |1\rangle \otimes |r\rangle$. -/
theorem xBasisUnitary_mulVec_logicalX_plusStateAnc {n : ℕ} (r : Fin n → Bool) :
    xBasisUnitary n *ᵥ (logicalX r *ᵥ (plusStateAnc n).ofLp) = (ket (true, r)).ofLp := by
  have h1 : xBasisUnitary n * logicalX r * xBasisUnitary n = pauliX ⊗ₖ pauliXPow r := by
    rw [xBasisUnitary, logicalX, ← mul_kronecker_mul, ← mul_kronecker_mul]
    have hHZH : Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrix = pauliX := by
      have h := congrArg (fun M => Gate.hadamardMatrix * M * Gate.hadamardMatrix)
        hadamardMatrix_mul_pauliX_mul_hadamardMatrix
      have hH1 : Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
        have hu := Matrix.mem_unitaryGroup_iff.mp Gate.hadamardMatrix_mem_unitaryGroup
        rwa [Gate.star_hadamardMatrix] at hu
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Gate.hadamardMatrix Gate.hadamardMatrix,
        hH1, Matrix.one_mul, Matrix.mul_one] using h.symm
    have hHDH : hadamardN n * pauliZPow r * hadamardN n = pauliXPow r := by
      have h := congrArg (fun M => hadamardN n * M * hadamardN n)
        (hadamardN_mul_pauliXPow_mul_hadamardN r)
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (hadamardN n) (hadamardN n),
        hadamardN_mul_self, Matrix.one_mul, Matrix.mul_one] using h.symm
    rw [hHZH, hHDH]
  have hket0 :
      xBasisUnitary n *ᵥ (plusStateAnc n).ofLp = (ket (false, (0 : Fin n → Bool))).ofLp := by
    funext ⟨a, y⟩
    have hv := congrFun (hadamardN_mulVec_plusState n) y
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, xBasisUnitary,
      kroneckerMap_apply, plusStateAnc_apply, ket_apply, Prod.mk.injEq]
    have hfact :
        (∑ x : Fin n → Bool, Gate.hadamardMatrix a true * hadamardN n y x *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ))) +
        (∑ x : Fin n → Bool, Gate.hadamardMatrix a false * hadamardN n y x *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ))) =
          ((Gate.hadamardMatrix a true + Gate.hadamardMatrix a false) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
            (hadamardN n *ᵥ (plusState n).ofLp) y := by
      simp only [mulVec, dotProduct, plusState_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfact, hv, ket_apply]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    cases a
    · simp only [hadamardMatrix_apply, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one,
        true_and]
      have : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [add_mul, h2]; norm_num
      rw [this, one_mul]
    · simp only [hadamardMatrix_apply, Bool.true_and, Bool.and_false, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, false_and, mul_neg, mul_one]
      ring
  calc
    xBasisUnitary n *ᵥ (logicalX r *ᵥ (plusStateAnc n).ofLp)
      = (xBasisUnitary n * logicalX r * xBasisUnitary n) *ᵥ
          (xBasisUnitary n *ᵥ (plusStateAnc n).ofLp) := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
          xBasisUnitary_mul_self, Matrix.mul_one]
    _ = (pauliX ⊗ₖ pauliXPow r) *ᵥ (ket (false, (0 : Fin n → Bool))).ofLp := by
        rw [h1, hket0]
    _ = (ket (true, r)).ofLp := by
        funext ⟨a, y⟩
        rw [mulVec, dotProduct]
        simp only [kroneckerMap_apply, pauliX_apply, pauliXPow_apply, ket_apply, Prod.mk.injEq,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hyr : ((0 : Fin n → Bool) = y + r) ↔ (y = r) := by
          constructor
          · intro h
            calc
              y = (y + r) + r := by rw [add_assoc, Cslib.BitString.add_self, add_zero]
              _ = 0 + r := by rw [← h]
              _ = r := zero_add r
          · intro h; rw [h, Cslib.BitString.add_self]
        cases a
        · simp
        · simp [hyr]

/-! ### Independence probability bound (`main.tex:274`) -/

/-- **Independence probability bound** (`main.tex:274`):
$$p_n = \prod_{k=0}^{n-1} \left(1 - \frac{2^k}{2^n}\right) > \frac{1}{4}.$$
-/
theorem search_independence_prob_gt_quarter (n : ℕ) :
    (4⁻¹ : ℝ) < ∏ k ∈ Finset.range n, (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ n) := by
  have hrev :
      ∏ k ∈ Finset.range n, (1 - (2 : ℝ) ^ k / (2 : ℝ) ^ n) =
        ∏ j ∈ Finset.range n, (1 - ((2 : ℝ) ^ (j + 1))⁻¹) := by
    refine Finset.prod_bij (fun k _ => n - 1 - k)
      (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        omega)
      (fun j hj => ⟨n - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by
        have := Finset.mem_range.mp hj; omega⟩)
      (fun k hk => ?_)
    have hklt : k < n := Finset.mem_range.mp hk
    congr 1
    have hexp : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - 1 - k + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]
  rw [hrev]
  have htail : ∀ m : ℕ, 2 ≤ m →
      (3 / 4 : ℝ) + ((2 : ℝ) ^ m)⁻¹ ≤
        ∏ j ∈ Finset.Ico 2 m, (1 - ((2 : ℝ) ^ (j + 1))⁻¹) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.prod_empty]
      norm_num
    | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm]
      have hfac_pos : 0 ≤ 1 - ((2 : ℝ) ^ (m + 1))⁻¹ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        have : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      have hmul := mul_le_mul_of_nonneg_right ih hfac_pos
      have hpow : ((2 : ℝ) ^ (m + 1))⁻¹ = ((2 : ℝ) ^ m)⁻¹ / 2 := by
        rw [pow_succ]; field_simp
      have h2m_ge : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      have hinv_le : ((2 : ℝ) ^ m)⁻¹ ≤ 4⁻¹ :=
        (inv_le_inv₀ (by positivity) (by norm_num)).mpr h2m_ge
      have hinv_nn : 0 ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
      have halg :
          ((3 / 4 : ℝ) + ((2 : ℝ) ^ m)⁻¹) * (1 - ((2 : ℝ) ^ (m + 1))⁻¹) -
            ((3 / 4 : ℝ) + ((2 : ℝ) ^ (m + 1))⁻¹) =
          ((2 : ℝ) ^ m)⁻¹ * (1 / 8 - ((2 : ℝ) ^ m)⁻¹ / 2) := by
        rw [hpow]; ring
      have hdiff_nn : 0 ≤ ((2 : ℝ) ^ m)⁻¹ * (1 / 8 - ((2 : ℝ) ^ m)⁻¹ / 2) :=
        mul_nonneg hinv_nn (by linarith)
      linarith
  match n with
  | 0 => norm_num
  | 1 => norm_num [Finset.prod_range_one]
  | n + 2 =>
    have hsplit :
        ∏ j ∈ Finset.range (n + 2), (1 - ((2 : ℝ) ^ (j + 1))⁻¹) =
          (∏ j ∈ Finset.range 2, (1 - ((2 : ℝ) ^ (j + 1))⁻¹)) *
            ∏ j ∈ Finset.Ico 2 (n + 2), (1 - ((2 : ℝ) ^ (j + 1))⁻¹) := by
      have h1 := Finset.prod_range_mul_prod_Ico (fun j => 1 - ((2 : ℝ) ^ (j + 1))⁻¹)
        (by omega : 2 ≤ n + 2)
      exact h1.symm
    rw [hsplit, Finset.prod_range_succ, Finset.prod_range_one]
    have ht := htail (n + 2) (by omega)
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (n + 2))⁻¹ := by positivity
    norm_num at ht ⊢
    nlinarith

end Papers.arxiv_2412_03109
