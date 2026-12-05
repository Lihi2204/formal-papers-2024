module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.Defs
public import Papers.arxiv_2404_18160.Stinespring
public import Papers.arxiv_2404_18160.KrausChoi
public import Papers.arxiv_2404_18160.Nilpotent
public import Papers.arxiv_2404_18160.Channels
public import Papers.arxiv_2404_18160.ExamplesTwoDim
public import Papers.arxiv_2404_18160.ExamplesThreeDim
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Explicit Counterexample Witnesses for Source Discrepancies (`arXiv:2404.18160v1`)

This module constructs self-contained, `sorry`-free Lean 4 counterexample witnesses for every
mathematical discrepancy documented in `README.md#formalization-notes`:

1. **Definition 1.6 (line 195)**: `erratum1_isU1U2Hermitian` and
   `erratum1_not_isU1U2HermitianLit` exhibit a completely $(1, U_2)$-positive map
   $\psi(X) = U_2 R^* X R$ on $B(\mathbb{C}^2)$ with $U_2 = \mathrm{diag}(1, i)$ that satisfies
   the canonical identity `IsU1U2Hermitian 1 U₂ ψ` ($\psi(U_1 V^* U_1) = U_2 \psi(V)^* U_2$)
   while violating the literal identity `IsU1U2HermitianLit 1 U₂ ψ`
   ($\psi(U_1 V^* U_1^*) = U_2 \psi(V^*) U_2^*$).
2. **Proposition 4.1(3) (line 409)**: `erratum2_krausUOp_rankOneU_eq_zero` and
   `erratum2_not_mem_ker_star_mul_star` exhibit a swap unitary $U$ and rank-one projection $R$ on
   $\mathbb{C}^2$ with $\psi(|U e_1\rangle\langle e_1|) = 0$ ($e_1 \in \ker(R^*)$) yet
   $e_1 \notin \ker(R^* U^*)$.
3. **Definition 5.1(2) & Proposition 5.4 (lines 466–468, 495–505)**:
   `erratum3_exists_isQuantumUChannel` and `erratum3_quantumUChannelLit_fails_prop5_4` show that
   every literal trace-preserving $(U_1, I)$-CP map (`IsQuantumUChannelLit unitaryU1 1 ψ`) maps
   the quantum $U_1$-state $\rho = i E_{11}$ to an operator with trace $i \notin \mathbb{R}$,
   violating Proposition 5.4, whereas `IsQuantumUChannel unitaryU1 1` holds for `uTwist`.
4. **Section 7 Item 1 ($U_1$, lines 679, 683–694)**: `erratum4_u1_counterexample_neg_im` and
   `erratum4_u1_counterexample_t_one` show that omitting $0 \le \Im(a)$ admits non-$U_1$-positive
   matrices such as $a = -i, b = c = 0$, that $\rho_1 = \mathrm{u1HermitianMat}(1/2, 1, -1)$ is not
   $U_1$-self-adjoint, and that the $\frac{1}{16}$ prefactor in lines 688–693 fails trace $1$.
5. **Section 7 Item 2 ($U_2$, lines 791, 815–827)**: `erratum5_u2_positivity_counterexample`
   and `erratum5_u2CPMap_not_isCompletelyUPositive` refute the two-inequality criterion on
   $(a, b, d) = (-2, 2, 2)$ and show that `u2CPMap 1 0 1 (-1)` is not $U_2$-CP.
6. **Section 7 Item 3 ($U_3$, lines 921–923)**: `erratum6_u3_positivity_counterexample` shows that
   leading principal minors alone fail on `u3HermitianMat 0 (-1) 0 0 0 0`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder InnerProductSpace

namespace Papers.arxiv_2404_18160

section OperatorErrata

/-- Two-dimensional complex Hilbert space $\mathbb{C}^2$ used in operator-level witnesses. -/
abbrev H2 := EuclideanSpace ℂ (Fin 2)

/-- First standard basis vector $e_0 = (1, 0) \in \mathbb{C}^2$. -/
def e0 : H2 := WithLp.toLp 2 ![1, 0]

/-- Second standard basis vector $e_1 = (0, 1) \in \mathbb{C}^2$. -/
def e1 : H2 := WithLp.toLp 2 ![0, 1]

@[simp]
theorem e0_apply (j : Fin 2) : e0.ofLp j = if j = 0 then 1 else 0 := by
  fin_cases j <;> rfl

@[simp]
theorem e1_apply (j : Fin 2) : e1.ofLp j = if j = 0 then 0 else 1 := by
  fin_cases j <;> rfl

theorem inner_e0_e0 : ⟪e0, e0⟫_ℂ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e0_apply]

theorem inner_e1_e1 : ⟪e1, e1⟫_ℂ = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e1_apply]

@[simp]
theorem inner_e0_e1 : ⟪e0, e1⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e0_apply, e1_apply]

@[simp]
theorem inner_e1_e0 : ⟪e1, e0⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e0_apply, e1_apply]

private def diagScaleLinear (z : ℂ) : H2 →ₗ[ℂ] H2 where
  toFun x := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then x.ofLp 0 else z * x.ofLp 1
  map_add' x y := by
    ext j; fin_cases j <;> simp [mul_add]
  map_smul' c x := by
    ext j; fin_cases j <;> simp [mul_left_comm]

private def diagScaleOP (z : ℂ) : H2 →L[ℂ] H2 :=
  (diagScaleLinear z).toContinuousLinearMap

private theorem diagScaleOP_apply (z : ℂ) (x : H2) (j : Fin 2) :
    (diagScaleOP z x).ofLp j = if j = 0 then x.ofLp 0 else z * x.ofLp 1 :=
  rfl

private theorem diagScaleOP_adjoint (z : ℂ) :
    (diagScaleOP z).adjoint = diagScaleOP (star z) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [diagScaleOP_apply, ↓reduceIte, one_ne_zero, RCLike.inner_apply,
    Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Diagonal unitary $\mathrm{diag}(1, i)$ on $\mathbb{C}^2$. -/
def diagIUnitary : unitary (H2 →L[ℂ] H2) :=
  ⟨diagScaleOP Complex.I, by
    rw [Unitary.mem_iff]
    have hadj : star (diagScaleOP Complex.I) = diagScaleOP (-Complex.I) := by
      rw [ContinuousLinearMap.star_eq_adjoint, diagScaleOP_adjoint]
      simp
    constructor
    · ext x j
      rw [mul_apply_eq_comp, one_apply_eq_self, hadj]
      fin_cases j <;> simp [diagScaleOP_apply, ← mul_assoc]
    · ext x j
      rw [mul_apply_eq_comp, one_apply_eq_self, hadj]
      fin_cases j <;> simp [diagScaleOP_apply, ← mul_assoc]⟩

private theorem diagIUnitary_e0 : (diagIUnitary : H2 →L[ℂ] H2) e0 = e0 := by
  ext j; fin_cases j <;> simp [diagIUnitary, diagScaleOP_apply]

private theorem diagIUnitary_e1 : (diagIUnitary : H2 →L[ℂ] H2) e1 = Complex.I • e1 := by
  ext j; fin_cases j <;> simp [diagIUnitary, diagScaleOP_apply]

private theorem diagIUnitary_adjoint_e0 : (diagIUnitary : H2 →L[ℂ] H2).adjoint e0 = e0 := by
  ext j; fin_cases j <;> simp [diagIUnitary, diagScaleOP_adjoint, diagScaleOP_apply]

/-- Rank-one operator $R = |e_0\rangle\langle e_0 + e_1|$ on $\mathbb{C}^2$. -/
def witnessRankOne : H2 →L[ℂ] H2 :=
  InnerProductSpace.rankOne ℂ e0 (e0 + e1)

/-- Linear map $\psi(X) = U_2 R^* X R$ on $B(\mathbb{C}^2)$ with $U_1 = I$ and
$U_2 = \mathrm{diag}(1, i)$. -/
def witnessHermitianMap : (H2 →L[ℂ] H2) →ₗ[ℂ] (H2 →L[ℂ] H2) where
  toFun X := (diagIUnitary : H2 →L[ℂ] H2) * (star witnessRankOne * X * witnessRankOne)
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

/-- **Erratum 1 (positive half)**: `witnessHermitianMap` satisfies the canonical
$(1, U_2)$-Hermitian identity $\psi(U_1 V^* U_1) = U_2 \psi(V)^* U_2$. -/
theorem erratum1_isU1U2Hermitian :
    IsU1U2Hermitian (1 : unitary (H2 →L[ℂ] H2)) diagIUnitary witnessHermitianMap := by
  rw [isU1U2Hermitian_iff]
  intro V
  simp only [witnessHermitianMap, LinearMap.coe_mk, AddHom.coe_mk, OneMemClass.coe_one,
    one_mul, mul_one, star_mul, star_star]
  simp only [mul_assoc, Unitary.coe_star_mul_self, mul_one]

/-- **Erratum 1 (counterexample)**: `witnessHermitianMap` violates the literal identity
`IsU1U2HermitianLit 1 diagIUnitary witnessHermitianMap` at $V = I$ (line 195). -/
theorem erratum1_not_isU1U2HermitianLit :
    ¬ IsU1U2HermitianLit (1 : unitary (H2 →L[ℂ] H2)) diagIUnitary witnessHermitianMap := by
  rw [isU1U2HermitianLit_iff]
  intro hlit
  have h1 := congrArg (fun T : H2 →L[ℂ] H2 ↦ (T e0).ofLp 1) (hlit 1)
  have hR_e0 : (star witnessRankOne * witnessRankOne) e0 = e0 + e1 := by
    rw [mul_apply_eq_comp]
    simp only [witnessRankOne, ContinuousLinearMap.star_eq_adjoint,
      InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply, inner_add_left,
      inner_e0_e0, inner_e1_e0, add_zero, one_smul]
  have hstar0 : (star (diagIUnitary : H2 →L[ℂ] H2)) e0 = e0 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact diagIUnitary_adjoint_e0
  simp only [witnessHermitianMap, LinearMap.coe_mk, AddHom.coe_mk, OneMemClass.coe_one,
    star_one, mul_one] at h1
  rw [mul_apply_eq_comp, hR_e0, map_add, diagIUnitary_e0, diagIUnitary_e1] at h1
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hstar0, mul_apply_eq_comp, hR_e0, map_add,
    diagIUnitary_e0, diagIUnitary_e1, map_add, diagIUnitary_e0, map_smul, diagIUnitary_e1,
    smul_smul, Complex.I_mul_I] at h1
  have hre := congrArg Complex.re h1
  simp [e0_apply, e1_apply] at hre

private def swapLinear : H2 →ₗ[ℂ] H2 where
  toFun x := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then x.ofLp 1 else x.ofLp 0
  map_add' x y := by ext j; fin_cases j <;> rfl
  map_smul' c x := by ext j; fin_cases j <;> rfl

private def swapOP : H2 →L[ℂ] H2 :=
  swapLinear.toContinuousLinearMap

private theorem swapOP_apply (x : H2) (j : Fin 2) :
    (swapOP x).ofLp j = if j = 0 then x.ofLp 1 else x.ofLp 0 :=
  rfl

private theorem swapOP_adjoint : swapOP.adjoint = swapOP := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [swapOP_apply, ↓reduceIte, one_ne_zero, RCLike.inner_apply]
  ring

/-- Swap unitary $U(x_0, x_1) = (x_1, x_0)$ on $\mathbb{C}^2$. -/
def swapUnitary : unitary (H2 →L[ℂ] H2) :=
  ⟨swapOP, by
    rw [Unitary.mem_iff]
    have hadj : star swapOP = swapOP := by
      rw [ContinuousLinearMap.star_eq_adjoint, swapOP_adjoint]
    constructor <;>
      (ext x j;
       rw [mul_apply_eq_comp, one_apply_eq_self, hadj];
       fin_cases j <;> simp [swapOP_apply])⟩

private theorem swapUnitary_e1 : (swapUnitary : H2 →L[ℂ] H2) e1 = e0 := by
  ext j; fin_cases j <;> rfl

/-- Coordinate-$0$ orthogonal projection $R = |e_0\rangle\langle e_0|$ on $\mathbb{C}^2$. -/
def proj0OP : H2 →L[ℂ] H2 :=
  InnerProductSpace.rankOne ℂ e0 e0

/-- **Erratum 2 (part 1)**: For the swap unitary $U$ and $R = |e_0\rangle\langle e_0|$,
$\psi(|U e_1\rangle\langle e_1|) = 0$ because $e_1 \in \ker(R^*)$. -/
theorem erratum2_krausUOp_rankOneU_eq_zero :
    krausUOp swapUnitary (fun _ : Fin 1 ↦ proj0OP) (rankOneU swapUnitary e1) = 0 := by
  have hmem : e1 ∈ ({h : H2 |
      krausUOp swapUnitary (fun _ : Fin 1 ↦ proj0OP) (rankOneU swapUnitary h) = 0}) := by
    rw [setOf_krausUOp_rankOneU_eq_zero]
    simp [proj0OP, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.rankOne_apply]
  exact hmem

/-- **Erratum 2 (part 2)**: Yet $e_1 \notin \ker(R^* U^*)$, refuting the literal kernel formula
$\{h \mid \psi(|U h\rangle\langle h|) = 0\} = \bigcap_i \ker(R_i^* U^*)$ in Proposition 4.1(3)
(line 409). -/
theorem erratum2_not_mem_ker_star_mul_star :
    e1 ∉ LinearMap.ker (star proj0OP * star (swapUnitary : H2 →L[ℂ] H2)).toLinearMap := by
  intro hmem
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mul_apply_eq_comp] at hmem
  have hadj : star (swapUnitary : H2 →L[ℂ] H2) = (swapUnitary : H2 →L[ℂ] H2) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    simpa [swapUnitary] using swapOP_adjoint
  rw [hadj, swapUnitary_e1, ContinuousLinearMap.star_eq_adjoint] at hmem
  have h0 := congrArg (fun v : H2 ↦ v.ofLp 0) hmem
  simp only [proj0OP, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
    inner_e0_e0, one_smul, e0_apply, ↓reduceIte, PiLp.zero_apply, one_ne_zero] at h0

end OperatorErrata

namespace Mat

section MatrixErrata

/-- **Erratum 3 (positive half)**: `uTwist unitaryU1 1 LinearMap.id` is a valid quantum
$(U_1, I)$-channel under the repaired $U$-trace-preserving definition `IsQuantumUChannel`. -/
theorem erratum3_exists_isQuantumUChannel :
    ∃ ψ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsQuantumUChannel unitaryU1 (1 : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) ψ := by
  refine ⟨uTwist unitaryU1 (1 : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) LinearMap.id, ?_⟩
  rw [isQuantumUChannel_iff_isQuantumChannel_uUntwist, uUntwist_uTwist, isQuantumChannel_iff,
    isTracePreserving_iff]
  refine ⟨?_, fun V ↦ rfl⟩
  rw [isCompletelyPositive_iff]
  intro k M hM
  have hid : M.map (LinearMap.id : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
      CStarMatrix (Fin 2) (Fin 2) ℂ) = M := by
    ext i j p q; rfl
  rwa [hid]

/-- **Erratum 3 (counterexample)**: Every literal trace-preserving $(U_1, I)$-CP map
(`IsQuantumUChannelLit unitaryU1 1 ψ`) fails to map the quantum $U_1$-state
$\rho = i E_{11}$ to a quantum $I$-state, refuting Proposition 5.4 under literal trace
preservation (lines 466–468, 495–505). -/
theorem erratum3_quantumUChannelLit_fails_prop5_4
    (ψ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)
    (hψ : IsQuantumUChannelLit unitaryU1 (1 : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) ψ) :
    ¬ ∀ ρ : CStarMatrix (Fin 2) (Fin 2) ℂ,
      IsQuantumUState unitaryU1 ρ →
        IsQuantumUState (1 : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) (ψ ρ) := by
  intro hprop
  let ρ : CStarMatrix (Fin 2) (Fin 2) ℂ := Complex.I • CStarMatrix.stdBasis 1 1
  have hmul : star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) * ρ =
      CStarMatrix.stdBasis 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, unitaryU1_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.stdBasis_apply]
  have hρ : IsQuantumUState unitaryU1 ρ := by
    rw [isQuantumUState_iff, isQuantumState_iff, hmul]
    refine ⟨CStarMatrix.stdBasis_diag_nonneg 1, ?_⟩
    simp [cstarTrace_def, CStarMatrix.stdBasis_apply]
  have hψρ := hprop ρ hρ
  rw [isQuantumUState_iff, isQuantumState_iff, OneMemClass.coe_one, star_one, one_mul] at hψρ
  have him : 0 = (cstarTrace (ψ ρ)).im :=
    (Complex.nonneg_iff.mp (cstarTrace_nonneg hψρ.1)).2
  have htp : cstarTrace (ψ ρ) = cstarTrace ρ :=
    (isTracePreserving_iff ψ).mp ((isQuantumUChannelLit_iff _ _ _).mp hψ).2 ρ
  rw [htp] at him
  simp [ρ, cstarTrace_def, CStarMatrix.stdBasis_apply] at him

/-- **Erratum 4 (part 1)**: For $a = -i$ and $b = c = 0$, the inequalities $0 \le \Re(a)$ and
$(b + \overline{c})(\overline{b} + c) \le 4 \Re(a)\Im(a)$ hold, yet `u1HermitianMat (-i) 0 0` is
not $U_1$-positive because $\Im(a) = -1 < 0$ (line 679). -/
theorem erratum4_u1_counterexample_neg_im :
    0 ≤ (-Complex.I).re ∧
      ((0 + star (0 : ℂ)) * (star (0 : ℂ) + 0)).re ≤
        4 * (-Complex.I).re * (-Complex.I).im ∧
      ¬ IsUPositive unitaryU1 (u1HermitianMat (-Complex.I) 0 0) := by
  refine ⟨by simp, by simp, ?_⟩
  rw [isUPositive_u1_iff (by simp) (by simp)]
  simp

/-- **Erratum 4 (part 2)**: At $t = 1 > 0$, $\rho_1 = \begin{pmatrix} 1 & 0 \\ 2 & 0 \end{pmatrix}
= \mathrm{u1HermitianMat}(1/2, 1, -1)$ is not $U_1$-self-adjoint because
$-i \cdot 1 = -i \neq 1 = \overline{1}$ (line 683), and with the $\frac{1}{16}$ prefactor at
lines 688–693, $\frac{1}{16} (\rho_0 \otimes \rho_0)$ is not a quantum $(U_1 \otimes U_1)$-state. -/
theorem erratum4_u1_counterexample_t_one :
    ¬ IsSelfAdjoint (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        u1HermitianMat (1 / 2) 1 (-1)) ∧
      ¬ IsQuantumUState (unitaryKron unitaryU1 unitaryU1)
        (((16 : ℝ)⁻¹ : ℂ) • kronCStar (u1HermitianMat (1 / 2) 0 0)
          (u1HermitianMat (1 / 2) 0 0)) := by
  refine ⟨?_, ?_⟩
  · intro hsa
    have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hsa.star_eq
    simp [CStarMatrix.star_apply, CStarMatrix.mul_apply, unitaryU1_apply, u1HermitianMat_apply,
      Fin.sum_univ_two] at h01
  · intro hst
    rw [isQuantumUState_iff, isQuantumState_iff, mul_smul_comm, coe_unitaryKron, star_kronCStar,
      kronCStar_mul, cstarTrace_smul, cstarTrace_kronCStar] at hst
    have htr : cstarTrace (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        u1HermitianMat (1 / 2) 0 0) = 1 :=
      ((isQuantumState_iff _).mp
        ((isQuantumUState_iff _ _).mp isQuantumUState_u1_diag_one_zero)).2
    rw [htr] at hst
    norm_num at hst

/-- **Erratum 5 (part 1)**: At $(a, b, d) = (-2, 2, 2)$, the two inequalities
$-(b + d) = -4 \le -4 = 2\Re(a)$ and $b^2 + d^2 = 8 \le 8 = 2(\Re(a)^2 - \Im(a)^2)$ hold, yet
`u2HermitianMat (-2) 2 2` is not $U_2$-positive because $\Re(a) = -2 < 0$ (line 791). -/
theorem erratum5_u2_positivity_counterexample :
    -((2 : ℝ) + 2) ≤ 2 * (-2 : ℂ).re ∧
      (2 : ℝ) ^ 2 + (2 : ℝ) ^ 2 ≤ 2 * ((-2 : ℂ).re ^ 2 - (-2 : ℂ).im ^ 2) ∧
      ¬ IsUPositive unitaryU2 (u2HermitianMat (-2) 2 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [isUPositive_u2_iff (-2 : ℂ) 2 2]
  norm_num

/-- **Erratum 5 (part 2)**: For $\alpha = 1, \beta = 0, \gamma = 1, \delta = -1$, the displayed
linear map `u2CPMap 1 0 1 (-1)` is not $U_2$-completely positive (lines 815–827). -/
theorem erratum5_u2CPMap_not_isCompletelyUPositive :
    ¬ IsCompletelyUPositive unitaryU2 unitaryU2 (u2CPMap 1 0 1 (-1)) := by
  intro hcp
  have hA : IsUPositive unitaryU2 (u2HermitianMat 1 0 (-1)) := by
    rw [isUPositive_u2_iff (1 : ℂ) 0 (-1)]
    norm_num
  have hmap : IsUPositive unitaryU2 (u2CPMap 1 0 1 (-1) (u2HermitianMat 1 0 (-1))) := by
    let Φ := CompletelyPositiveMap.ofChoiNonneg
      (uUntwist unitaryU2 unitaryU2 (u2CPMap 1 0 1 (-1)))
      ((CStarMatrix.forall_map_cstarMatrix_nonneg_iff_choiMatrix_nonneg _).mp
        ((isCompletelyPositive_iff _).mp
          ((isCompletelyUPositive_iff_isCompletelyPositive_uUntwist unitaryU2 unitaryU2
            (u2CPMap 1 0 1 (-1))).mp hcp)))
    have hres : 0 ≤ Φ (star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        u2HermitianMat 1 0 (-1)) :=
      map_nonneg Φ ((isUPositive_iff _ _).mp hA)
    change 0 ≤ uUntwist unitaryU2 unitaryU2 (u2CPMap 1 0 1 (-1))
      (star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) * u2HermitianMat 1 0 (-1)) at hres
    rw [uUntwist_apply, ← mul_assoc, (Unitary.mem_iff.mp unitaryU2.2).2, one_mul] at hres
    exact (isUPositive_iff _ _).mpr hres
  have h00 := ((cstarMatrix_fin2_nonneg_iff _).mp ((isUPositive_iff _ _).mp hmap)).2.2.2.1
  have hs_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  have hval :
      (star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        u2CPMap 1 0 1 (-1) (u2HermitianMat 1 0 (-1))) 0 0 =
        -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply,
      unitaryU2_apply, u2CPMap_apply, u2HermitianMat_apply, Fin.sum_univ_two, hs_star]
    ring
  rw [hval] at h00
  simp only [Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re, Left.nonneg_neg_iff] at h00
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  linarith

/-- **Erratum 6**: For $(a_1, a_5, a_9, a_2, a_3, a_6) = (0, -1, 0, 0, 0, 0)$, the three leading
principal minor inequalities $a_1 \ge 0$, $a_1 a_5 - |a_2|^2 \ge 0$, and $\det(A') \ge 0$ hold
($0 \ge 0$), yet `u3HermitianMat 0 (-1) 0 0 0 0` is not $U_3$-positive (lines 921–923). -/
theorem erratum6_u3_positivity_counterexample :
    (0 : ℝ) ≥ 0 ∧
      (0 : ℝ) * (-1) - Complex.normSq 0 ≥ 0 ∧
      (0 : ℝ) * (-1) * 0 - 0 * Complex.normSq 0 - Complex.normSq 0 * 0 -
        Complex.normSq 0 * (-1) + 2 * ((0 : ℂ) * star 0 * 0).re ≥ 0 ∧
      ¬ IsUPositive unitaryU3 (u3HermitianMat 0 (-1) 0 0 0 0) := by
  refine ⟨by norm_num, by norm_num, by simp, ?_⟩
  rw [isUPositive_u3_iff 0 (-1) 0 0 0 0]
  norm_num

end MatrixErrata

end Mat

end Papers.arxiv_2404_18160
