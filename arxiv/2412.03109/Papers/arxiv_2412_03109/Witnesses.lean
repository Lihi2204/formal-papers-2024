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

public import Papers.arxiv_2412_03109.AmplitudeEstimation
public import Papers.arxiv_2412_03109.PauliSearchSolver
public import Papers.arxiv_2412_03109.StabilizerCoherence

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for `arXiv:2412.03109`

This module provides unconditional, non-degenerate ($n = 2$) joint-hypothesis witnesses for every
headline theorem of Zhong-Xia Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as
$|1\rangle$"* (`arXiv:2412.03109`):

* `witness_theorem1_gamma_bound`: Theorem 1 (`theorem_gamma_upper_bound`) at $n = 2$ on
  $|00\rangle$ ($\gamma_S = 1/4$) and $|++\rangle$ ($\gamma_S = 1/2$).
* `witness_section31_stabilizer_lindblad` and `witness_section31_frustrated_lindblad`: Section 3.1
  frustration-free ($2$-qubit stabilizer $Z \otimes I$, $2^{2-1} = 2$-dimensional ground subspace,
  Hermitian steady coherence) and frustrated ($H_p = Z \otimes I - Z \otimes I = 0$) Lindblad
  evolutions.
* `witness_theorem2_amplitude_estimation`: Theorem 2 (`theorem_amplitude_estimation`) on an
  explicit $2$-qubit circuit using all four universal gates $\{H, S_g, T, \mathrm{CNOT}\}$ with
  $k = 1$ Hadamard gate, together with local Stinespring unitary dilations.
* `witness_theorem3_pauli_search`: Theorem 3 (`theorem_pauli_search` and
  `theorem_pauli_search_high_prob`) at $n = 2$ for the nonzero target $x = (1, 0)$, plus direct
  evaluation of the computable $\mathbb{F}_2$ solver `solveLinearSystemF2`.
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Filter Cslib.Quantum Cslib.BitString
open scoped Kronecker Topology ComplexOrder

/-- Non-degenerate ($n = 2$) joint witness for **Theorem 1** (`theorem_gamma_upper_bound`):
both extremal bounds $\gamma_S(|00\rangle) = 1/4$ and $\gamma_S(|++\rangle) = 1/2$ are attained
by explicit $3$-qubit NDME density matrices, and any NDME of `pauliEncode` obeys the bound. -/
theorem witness_theorem1_gamma_bound :
    gammaBound (ket (0 : Fin 2 → Bool)) = 1 / 4 ∧
      gammaBound (plusState 2) = 1 / 2 ∧
      IsNDME (optimalNDME (ket (0 : Fin 2 → Bool)))
        (pauliEncode (ket (0 : Fin 2 → Bool))) (1 / 4) ∧
      IsNDME (pureState (plusStateAnc 2)) (pauliEncode (plusState 2)) (1 / 2) ∧
      ∀ ρ γ, IsNDME ρ (pauliEncode (ket (0 : Fin 2 → Bool))) γ → γ ≤ 1 / 4 := by
  have hket_ne : ket (0 : Fin 2 → Bool) ≠ 0 := by
    intro h
    have := norm_ket (0 : Fin 2 → Bool)
    simp [h] at this
  have hgb0 : gammaBound (ket (0 : Fin 2 → Bool)) = 1 / 4 := by
    rw [gammaBound_ket_zero 2]
    have hsqrt : Real.sqrt (2 ^ 2) = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [hsqrt]; norm_num
  have hgbp : gammaBound (plusState 2) = 1 / 2 := gammaBound_plusState 2
  refine ⟨hgb0, hgbp, ?_, isNDME_pureState_plusState 2, fun ρ γ hρ => ?_⟩
  · simpa only [hgb0] using isNDME_optimalNDME hket_ne
  · have hle := theorem_gamma_upper_bound hket_ne hρ
    rwa [hgb0] at hle

/-- Non-degenerate ($n = 2$, $m = 1$) joint witness for **Section 3.1** (frustration-free
stabilizer Lindblad evolution, $2^{n-m} = 2$-dimensional ground subspace, and steady $X \otimes O$
coherence) using the $2$-qubit stabilizer $P_0 = Z \otimes I$ and ground state $|10\rangle$. -/
theorem witness_section31_stabilizer_lindblad :
    let P : Fin 1 → SignedPauli 2 :=
      fun _ => ⟨false, fun i => if i = 0 then SinglePauli.Z else SinglePauli.I⟩
    let lam : Fin 1 → ℝ := fun _ => 1
    let ψO : Qubits 2 := ket (fun i : Fin 2 => i == 0)
    let ρ₀ : Matrix (Bool × (Fin 2 → Bool)) (Bool × (Fin 2 → Bool)) ℂ :=
      pureState (plusStateAnc 2)
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (stabilizerProjector P))) = 2 ^ (2 - 1) ∧
      Tendsto (fun t : ℝ => pqcMap (upperRightBlock (pqcLindbladEvolve lam P t ρ₀)))
        atTop (nhds (WithLp.toLp 2 (stabilizerProjector P *ᵥ
          (pqcMap (upperRightBlock ρ₀)).ofLp))) ∧
      ∀ t : ℝ, HasDerivAt
        (fun u : ℝ => (pqcLindbladEvolve lam P u ρ₀ * (pauliX ⊗ₖ pauliEncode ψO)).trace) 0 t := by
  intro P lam ψO ρ₀
  have hcomm : ∀ i j : Fin 1, Commute (P i).matrix (P j).matrix := by
    intro i j
    fin_cases i; fin_cases j
    exact Commute.refl _
  have hindep : ∀ c : Fin 1 → Bool, c ≠ 0 → (stabilizerGroupElem P c).trace = 0 := by
    intro c hc
    have hc0 : c 0 = true := by
      cases h : c 0
      · exfalso; apply hc; funext i; fin_cases i; exact h
      · rfl
    have heq : stabilizerGroupElem P c = -(P 0).matrix := by
      rw [stabilizerGroupElem_single, hc0]
      simp
    rw [heq, Matrix.trace_neg, neg_eq_zero]
    rw [Matrix.trace]
    have hsum :
        ∑ x : Fin 2 → Bool, (P 0).matrix.diag x =
          ∑ p : Bool × Bool, (P 0).matrix (finTwoArrowEquiv Bool |>.symm p)
            (finTwoArrowEquiv Bool |>.symm p) :=
      Fintype.sum_equiv (finTwoArrowEquiv Bool) _ _ (fun x => by
        rw [Matrix.diag_apply, (finTwoArrowEquiv Bool).symm_apply_apply x])
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, P, SignedPauli.matrix_apply, Fin.prod_univ_two,
      finTwoArrowEquiv_symm_apply, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      SinglePauli.mat_Z, SinglePauli.mat_I, pauliZ_apply, Matrix.one_apply]
    norm_num
  have hground : ∀ k : Fin 1, (-(P k).matrix) *ᵥ ψO.ofLp = ψO.ofLp := by
    intro k
    fin_cases k
    funext y
    rw [neg_mulVec, Pi.neg_apply, mulVec, dotProduct]
    simp only [ψO, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, P, SignedPauli.matrix_apply, Fin.prod_univ_two, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, SinglePauli.mat_Z, SinglePauli.mat_I, pauliZ_apply, Matrix.one_apply]
    by_cases hy : y = (fun i : Fin 2 => i == 0)
    · subst hy; simp
    · simp only [hy, ↓reduceIte]
      have hne : y 0 ≠ true ∨ y 1 ≠ false := by
        by_contra h
        push Not at h
        apply hy
        funext i; fin_cases i
        · exact h.1
        · exact h.2
      rcases hne with h0 | h1
      · simp [h0]
      · simp [h1]
  have hHerm : (pauliEncode ψO).IsHermitian := by
    rw [pauliEncode_ket]
    rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (pauliXPow_isHermitian _).eq]
  refine ⟨finrank_stabilizerGroundSubspace (by omega) P hcomm hindep,
    tendsto_pqcMap_frustrationFree lam (fun _ => by norm_num) P hcomm ρ₀,
    fun t => hasDerivAt_trace_pauliX_coherence_eq_zero lam P hground hHerm
      (fun p q => hasDerivAt_pqcLindbladEvolve_apply lam P ρ₀ t p q)⟩

/-- Non-degenerate ($n = 2$, $m = 2$) joint witness for **Section 3.1** frustrated decoherence
(`tendsto_pqcMap_frustrated`): with $P_0 = Z \otimes I$, $P_1 = -Z \otimes I$, and
$\lambda_0 = \lambda_1 = 1$, we have $H_p = 0 \ge 0 \cdot I$ with $E_0 = 0 > -\sum_k \lambda_k
= -2$, so $\mathcal{PQC}[(\rho_{S,t})_{01}] \to 0$ as $t \to +\infty$. -/
theorem witness_section31_frustrated_lindblad :
    let P : Fin 2 → SignedPauli 2 := fun k =>
      ⟨k == 1, fun i => if i = 0 then SinglePauli.Z else SinglePauli.I⟩
    let lam : Fin 2 → ℝ := fun _ => 1
    let ρ₀ : Matrix (Bool × (Fin 2 → Bool)) (Bool × (Fin 2 → Bool)) ℂ :=
      pureState (plusStateAnc 2)
    Tendsto (fun t : ℝ => pqcMap (upperRightBlock (pqcLindbladEvolve lam P t ρ₀)))
      atTop (nhds 0) := by
  intro P lam ρ₀
  have hH0 : pqcPauliHamiltonian lam P = 0 := by
    rw [pqcPauliHamiltonian_eq_sum, Fin.sum_univ_two]
    ext y x
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, lam, P,
      SignedPauli.matrix_apply, Fin.prod_univ_two, beq_iff_eq, Fin.zero_ne_one, ↓reduceIte,
      smul_eq_mul, one_mul, Complex.ofReal_one]
    ring
  have hE₀ : (pqcPauliHamiltonian lam P - (0 : ℂ) •
      (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)).PosSemidef := by
    rw [hH0, zero_smul, sub_zero]
    exact Matrix.PosSemidef.zero
  have hfrust : -(∑ k : Fin 2, lam k) < (0 : ℝ) := by
    simp only [lam, Fin.sum_univ_two]; norm_num
  exact tendsto_pqcMap_frustrated lam P hE₀ hfrust ρ₀

/-- Non-degenerate ($n = 2$) joint witness for **Theorem 2** (`theorem_amplitude_estimation`):
an explicit $2$-qubit circuit `U` containing all four universal gates $\{H, S_g, T, \mathrm{CNOT}\}$
with $k = 1$ Hadamard gate satisfies `U.IsOver pqcUniversalGateSet`, compiles to $4$ local channels
each admitting a Stinespring unitary dilation, and satisfies Theorem 2 at $\epsilon = 1 / 10$. -/
theorem witness_theorem2_amplitude_estimation :
    let w0 : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩
    let w1 : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun i j _ => Subsingleton.elim i j⟩
    let w01 : Fin 2 ↪ Fin 2 := ⟨id, Function.injective_id⟩
    let U : Circuit 2 :=
      [⟨1, gateH, w0⟩, ⟨1, gateS, w1⟩, ⟨1, gateT, w0⟩, ⟨2, gateCNOT, w01⟩]
    let C := compilePQCChannel U
    let P_S := stinespringPurification C (plusStateAnc 2)
    let M := pqcAmpQueryCount 2 1 (1 / 10 : ℝ)
    let c : ℂ := star (plusState 2).ofLp ⬝ᵥ
      ((U.matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *ᵥ (ket (0 : Fin 2 → Bool)).ofLp)
    U.IsOver pqcUniversalGateSet ∧
      U.length = 4 ∧
      hadamardGateCount U = 1 ∧
      (M : ℝ) ≤ 2 * Real.pi * (2 : ℝ) ^ (-(((2 : ℝ) - (1 : ℝ)) / 2)) * (1 / 10 : ℝ)⁻¹ + 1 ∧
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : ZMod M => |pqcAmpEstimate 2 1 M y - c.re| ≤ 1 / 10),
          qaeProb M P_S (pqcProjX (Fin C.numKraus) 2 0) y ∧
      8 / Real.pi ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : ZMod M => |pqcAmpEstimate 2 1 M y - c.im| ≤ 1 / 10),
          qaeProb M P_S (pqcProjNegY (Fin C.numKraus) 2 0) y := by
  intro w0 w1 w01 U C P_S M c
  have hU : U.IsOver pqcUniversalGateSet := by
    intro g hg
    simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      simp [mem_pqcUniversalGateSet_iff]
  have hk : hadamardGateCount U = 1 := by
    have hHS : (⟨1, gateS⟩ : Σ k, Gate k) ≠ ⟨1, gateH⟩ := by
      intro h
      have h' : gateS = gateH := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have h01 := congrFun (congrFun (congrArg Subtype.val h') (fun _ => false)) (fun _ => true)
      rw [gateS_apply, Gate.hadamard_apply] at h01
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ => true) := fun he => by
        have := congrFun he 0; simp at this
      simp only [hne, Bool.false_eq_true, Bool.false_and, ↓reduceIte, one_mul] at h01
      have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      have h0 : ((Real.sqrt 2)⁻¹ : ℝ) = 0 := Complex.ofReal_eq_zero.mp h01.symm
      linarith
    have hHT : (⟨1, gateT⟩ : Σ k, Gate k) ≠ ⟨1, gateH⟩ := by
      intro h
      have h' : gateT = gateH := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have h01 := congrFun (congrFun (congrArg Subtype.val h') (fun _ => false)) (fun _ => true)
      rw [Gate.phaseT_apply, Gate.hadamard_apply] at h01
      simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, one_mul] at h01
      have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      have h0 : ((Real.sqrt 2)⁻¹ : ℝ) = 0 := Complex.ofReal_eq_zero.mp h01.symm
      linarith
    have hHCNOT : (⟨2, gateCNOT⟩ : Σ k, Gate k) ≠ ⟨1, gateH⟩ := by
      intro h
      have := (Sigma.mk.inj_iff.mp h).1
      omega
    dsimp only [U]
    rw [hadamardGateCount_cons, hadamardGateCount_cons, hadamardGateCount_cons,
      hadamardGateCount_cons, hadamardGateCount_nil]
    simp [hHS, hHT, hHCNOT]
  have hthm := theorem_amplitude_estimation hU (ε := 1 / 10) (by norm_num)
  rw [hk] at hthm
  refine ⟨hU, rfl, hk, ?_, hthm.2.2.2.2.1, hthm.2.2.2.2.2⟩
  simpa only [M, Nat.cast_ofNat, Nat.cast_one] using hthm.2.2.1

/-- Non-degenerate ($n = 2$) joint witness for **Theorem 3** (`theorem_pauli_search`,
`theorem_pauli_search_high_prob`, and computable `solveLinearSystemF2`) on the nonzero target
$x = (1, 0) \in \{0, 1\}^2$. -/
theorem witness_theorem3_pauli_search :
    let x : Fin 2 → Bool := fun i => i == 0
    let C := pauliSearchOracle x
    let T := pauliSearchQueryCount 2
    let ρout := partialTraceLeft (controlledChannelApply C (searchRhoIn (1 / 3 : ℝ) 2))
    x ≠ 0 ∧
      IsPauliSearchOracle C x (1 / 3 : ℝ) ∧
      ρout = searchRhoOut x ∧
      T = 10 ∧
      (2 / 3 : ℝ) <
        ∑ s ∈ Finset.univ.filter (fun s : Fin T → Bool × (Fin 2 → Bool) =>
              pauliSearchPostProcess s = some x),
            ∏ t : Fin T, (xBasisPOVM 2).densityProb ρout (s t) ∧
      (∀ s : Fin T → Bool × (Fin 2 → Bool), pauliSearchBitOps s ≤ 124) ∧
      solveLinearSystemF2 [(true, fun i : Fin 2 => i == 0), (false, fun i : Fin 2 => i == 1)] =
        some x := by
  intro x C T ρout
  have hx : x ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [x] at this
  have hO := isPauliSearchOracle_pauliSearchOracle x
  have hOut := partialTraceLeft_controlled_pauliSearchOracle x
  have hthm := theorem_pauli_search x C hO
    (by rw [hOut, upperLeftBlock_searchRhoOut])
    (by rw [hOut, lowerRightBlock_searchRhoOut])
  have hsolve :
      solveLinearSystemF2 [(true, fun i : Fin 2 => i == 0), (false, fun i : Fin 2 => i == 1)] =
        some x := by
    refine solveLinearSystemF2_eq_some_of_trivial_kernel ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    · intro w hw
      have h0 : (fun i : Fin 2 => i == 0) ⬝ᵥ w = false := hw (true, fun i => i == 0) (by simp)
      have h1 : (fun i : Fin 2 => i == 1) ⬝ᵥ w = false := hw (false, fun i => i == 1) (by simp)
      funext i
      simp only [dotProduct, Fin.sum_univ_two] at h0 h1
      fin_cases i
      · change w 0 = false
        cases hw0 : w 0
        · rfl
        · cases hw1 : w 1 <;> rw [hw0, hw1] at h0 <;> exact Bool.noConfusion h0
      · change w 1 = false
        cases hw1 : w 1
        · rfl
        · cases hw0 : w 0 <;> rw [hw0, hw1] at h1 <;> exact Bool.noConfusion h1
  refine ⟨hx, hO, hOut, pauliSearchQueryCount_eq 2, hthm.1, fun s => ?_, hsolve⟩
  have hle := hthm.2 s
  simpa only [T, pauliSearchQueryCount_eq] using hle

end Papers.arxiv_2412_03109
