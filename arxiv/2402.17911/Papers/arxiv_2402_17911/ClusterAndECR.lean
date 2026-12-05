module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2402_17911.LocallyScrambledShadows
public import Papers.arxiv_2402_17911.TransferMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Native ECR Gate Equivalence and 1D Cluster State Purity & Rényi Entropy

This module formalizes two applications from Hu et al., *Demonstration of Robust and Efficient
Quantum Property Learning with Shallow Shadows* (`arXiv:2402.17911v2`) under standard Lean axioms:

1. **Appendix E (`\label{app:experiment}`, `main.tex:949`)**: the two-qubit Echoed
   Cross-Resonance (ECR) native gate `ecrMat = (√2)⁻¹ (IX - XY)`, its Hermiticity, involution,
   unitarity, exact local single-qubit Clifford equivalence to `cnotMat` up to a unit-modulus global
   phase, and exact equality of two-replica single-qubit Clifford twirling of `ecrMat` and
   `cnotMat`.
2. **Section 4 (`main.tex:310-322`, Fig. 3)**: the open-boundary $N$-qubit 1D cluster state
   `clusterState N` constructed from $\mathrm{CZ}_{i,i+1}$ gates on $|+\rangle^{\otimes N}$, its
   open-boundary SPT stabilizer Hamiltonian `clusterHamiltonian N`, ground-state variational
   optimality, exact stabilizer-group Pauli expansion, subsystem reduced density matrix
   `reducedDensity`, trace-purity Pauli sum formula, and the exact contiguous-interval purity and
   2-Rényi entropy law ($1$, $1/2$, $1/4$ for $0$, $1$, $2$ cuts) with its 18-qubit specialization.

## Main declarations

- `ecrMat`, `ecrMat_def`, `ecrMat_properties`, `ecrMat_locally_clifford_equiv_cnotMat`
- `czBondGate`, `plusKetProj`, `clusterUnitary`, `clusterState`, `clusterState_apply`,
  `isDensityMatrix_clusterState`, `clusterState_mul_self`
- `clusterStabString`, `clusterHamiltonian`, `clusterStabString_commute`,
  `pauliStringOp_clusterStabString_mul_clusterState`, `clusterHamiltonian_mul_clusterState`,
  `clusterHamiltonian_variational_lower_bound`, `clusterState_eq_stabilizer_sum`
- `reducedDensity`, `trace_reducedDensity_mul_self`, `subsystemPurity`, `renyiTwoEntropy`,
  `clusterState_contiguous_purity`, `clusterState_eighteenQubit_purities`

## Source correspondence

- Appendix E (`main.tex:949`): `ecrMat`, `ecrMat_properties`,
  `ecrMat_locally_clifford_equiv_cnotMat`.
- Section 4 (`main.tex:310-322`, Fig. 3): `clusterState`, `clusterHamiltonian`,
  `clusterHamiltonian_mul_clusterState`, `clusterHamiltonian_variational_lower_bound`,
  `clusterState_eq_stabilizer_sum`, `clusterState_contiguous_purity`,
  `clusterState_eighteenQubit_purities`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix

private lemma inv_sqrt_two_mul_self' : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private lemma inv_sqrt_two_star : star (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]

/-! ### 1. Echoed Cross-Resonance (ECR) Gate and Local Clifford Equivalence to CNOT -/

/-- Two-qubit Echoed Cross-Resonance (ECR) native gate
$\mathrm{ECR} = \frac{1}{\sqrt{2}} (I \otimes X - X \otimes Y)$. -/
noncomputable def ecrMat : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • (pauliStringOp ![.I, .X] - pauliStringOp ![.X, .Y])

/-- Definitional expansion of `ecrMat`. -/
theorem ecrMat_def :
    ecrMat = (Real.sqrt 2 : ℂ)⁻¹ • (pauliStringOp ![.I, .X] - pauliStringOp ![.X, .Y]) := by
  rfl

/-- `ecrMat` is Hermitian, involutory, and unitary. -/
theorem ecrMat_properties :
    ecrMatᴴ = ecrMat ∧ ecrMat * ecrMat = 1 ∧ ecrMat ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
  have hct : ecrMatᴴ = ecrMat := by
    rw [ecrMat_def, Matrix.conjTranspose_smul, inv_sqrt_two_star, Matrix.conjTranspose_sub,
      pauliStringOp_conjTranspose, pauliStringOp_conjTranspose]
  have hnc : ¬Commute (pauliStringOp (![.I, .X] : PauliString 2)) (pauliStringOp ![.X, .Y]) := by
    decide
  have hanti := (pauliStringOp_comm_or_anticomm
    (![.I, .X] : PauliString 2) ![.X, .Y]).resolve_left hnc
  have hsq : ecrMat * ecrMat = 1 := by
    rw [ecrMat_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self',
      sub_mul, mul_sub, mul_sub, pauliStringOp_mul_self, pauliStringOp_mul_self, hanti]
    have hcalc : (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) -
        (-(pauliStringOp ![.X, .Y] * pauliStringOp ![.I, .X])) -
        (pauliStringOp ![.X, .Y] * pauliStringOp ![.I, .X] - 1) = (2 : ℂ) • 1 := by
      rw [two_smul]
      abel
    rw [hcalc, smul_smul]
    norm_num
  have hu : ecrMat ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hct, hsq]
  exact ⟨hct, hsq, hu⟩

private lemma hadamardMat_eq_smul :
    hadamardMat = (Real.sqrt 2 : ℂ)⁻¹ •
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1 := by
  ext i j
  simp

private lemma hadamardMat_site0_I :
    hadamardMat * pauliMat .I * (hadamardMat * phaseMat) =
      Matrix.of ![![1, 0], ![0, Complex.I]] := by
  rw [hadamardMat_eq_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_sqrt_two_mul_self']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma hadamardMat_site0_X :
    hadamardMat * pauliMat .X * (hadamardMat * phaseMat) =
      Matrix.of ![![1, 0], ![0, -Complex.I]] := by
  rw [hadamardMat_eq_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_sqrt_two_mul_self']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma hadamardMat_site1_X :
    hadamardMat * pauliMat .X * (phaseMat * hadamardMat * pauliMat .Y) =
      (2 : ℂ)⁻¹ • Matrix.of
        ![![1 + Complex.I, 1 - Complex.I], ![1 - Complex.I, 1 + Complex.I]] := by
  rw [hadamardMat_eq_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma hadamardMat_site1_Y :
    hadamardMat * pauliMat .Y * (phaseMat * hadamardMat * pauliMat .Y) =
      (2 : ℂ)⁻¹ •
        Matrix.of ![![-(1 + Complex.I), 1 - Complex.I], ![1 - Complex.I, -(1 + Complex.I)]] := by
  rw [hadamardMat_eq_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma unitary_eq_smul_of_conj_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {U W : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (hW : W ∈ Matrix.unitaryGroup m ℂ)
    (hconj : ∀ A : Matrix m m ℂ, U * A * Uᴴ = W * A * Wᴴ) :
    ∃ ζ : ℂ, ζ * star ζ = 1 ∧ W = ζ • U := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hWW' : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  let D := Uᴴ * W
  have hcomm (A : Matrix m m ℂ) : D * A = A * D := by
    calc D * A = Uᴴ * (W * (A * (Wᴴ * W))) := by
          rw [hWW', Matrix.mul_one]; simp only [D, Matrix.mul_assoc]
      _ = Uᴴ * ((W * A * Wᴴ) * W) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * ((U * A * Uᴴ) * W) := by rw [hconj A]
      _ = (Uᴴ * U) * A * D := by simp only [D, Matrix.mul_assoc]
      _ = A * D := by rw [hUU', Matrix.one_mul]
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hD : D = D i₀ i₀ • (1 : Matrix m m ℂ) := by
    ext i j
    have hmul_single (a b : m) (r c : m) :
        (D * Matrix.single a b (1 : ℂ)) r c = if b = c then D r a else 0 := by
      simp only [Matrix.mul_apply, Matrix.single_apply]
      split_ifs with hbc
      · rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
        simp [hbc]
      · exact Finset.sum_eq_zero fun k _ ↦ by simp [hbc]
    have hsingle_mul (a b : m) (r c : m) :
        (Matrix.single a b (1 : ℂ) * D) r c = if a = r then D b c else 0 := by
      simp only [Matrix.mul_apply, Matrix.single_apply]
      split_ifs with har
      · rw [Finset.sum_eq_single b (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
        simp [har]
      · exact Finset.sum_eq_zero fun k _ ↦ by simp [har]
    by_cases hij : i = j
    · subst hij
      have hc := congr_fun₂ (hcomm (Matrix.single i i₀ 1)) i i₀
      rw [hmul_single, hsingle_mul] at hc
      simpa using hc
    · have hc := congr_fun₂ (hcomm (Matrix.single j i₀ 1)) i i₀
      rw [hmul_single, hsingle_mul] at hc
      simpa [hij, Ne.symm hij] using hc
  refine ⟨D i₀ i₀, ?_, ?_⟩
  · have hD_unit : Dᴴ * D = 1 := by
      calc Dᴴ * D = (Wᴴ * U) * (Uᴴ * W) := by
            simp [D, Matrix.conjTranspose_mul]
        _ = Wᴴ * ((U * Uᴴ) * W) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.one_mul, hWW']
    have h00 := congr_fun₂ hD_unit i₀ i₀
    conv_lhs at h00 => rw [hD]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul] at h00
    simpa [mul_comm] using h00
  · calc W = (U * Uᴴ) * W := by rw [hUU, Matrix.one_mul]
      _ = U * D := by simp only [D, Matrix.mul_assoc]
      _ = D i₀ i₀ • U := by
        conv_lhs => rw [hD]
        rw [Matrix.mul_smul, Matrix.mul_one]

/-- **Local single-qubit Clifford equivalence of `ecrMat` to `cnotMat`** (Appendix E,
`main.tex:949`), including exact matrix equivalence up to a unit-modulus global phase, adjoint
operator conjugation equality, and two-replica single-qubit Clifford twirling equivalence. -/
theorem ecrMat_locally_clifford_equiv_cnotMat :
    let uLeft : Fin 2 → Clifford1 := ![(.had, .I), (.had, .I)]
    let uRight : Fin 2 → Clifford1 := ![(.hadPhase, .I), (.phaseHad, .Y)]
    let ω : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I)
    ‖ω‖ = 1 ∧
      cliffordStringOp uLeft * ecrMat * cliffordStringOp uRight = ω • cnotMat ∧
      (∀ A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
        (cliffordStringOp uLeft * ecrMat * cliffordStringOp uRight) * A *
            (cliffordStringOp uLeft * ecrMat * cliffordStringOp uRight)ᴴ =
          cnotMat * A * cnotMat) ∧
      (∀ B : Matrix ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))
            ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) ℂ,
        ∑ c₁ : Fin 2 → Clifford1, ∑ c₂ : Fin 2 → Clifford1,
          ((cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂) ⊗ₖ
              (cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂)) * B *
            ((cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂) ⊗ₖ
              (cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂))ᴴ =
          ∑ c₁ : Fin 2 → Clifford1, ∑ c₂ : Fin 2 → Clifford1,
            ((cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂) ⊗ₖ
                (cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂)) * B *
              ((cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂) ⊗ₖ
                (cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂))ᴴ) := by
  intro uLeft uRight ω
  have hω_norm : ‖ω‖ = 1 := by
    have hnorm1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
    have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    rw [show ω = (Real.sqrt 2 : ℂ)⁻¹ * (1 + Complex.I) from rfl, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos, hnorm1I, inv_mul_cancel₀]
    exact hsqrt_pos.ne'
  have hω_star : ω * star ω = 1 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ) ^ 2) hω_norm
    simpa [Complex.mul_conj, Complex.normSq_eq_norm_sq] using h
  have heq : cliffordStringOp uLeft * ecrMat * cliffordStringOp uRight = ω • cnotMat := by
    have hconjP (P : PauliString 2) :
        cliffordStringOp uLeft * pauliStringOp P * cliffordStringOp uRight =
          Matrix.piKronecker fun j : Fin 2 ↦
            clifford1Mat (uLeft j) * pauliMat (P j) * clifford1Mat (uRight j) := by
      rw [cliffordStringOp_def, cliffordStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul,
        Matrix.piKronecker_mul]
    rw [ecrMat_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      hconjP ![.I, .X], hconjP ![.X, .Y]]
    have hL0 : clifford1Mat (uLeft 0) * pauliMat .I * clifford1Mat (uRight 0) =
        Matrix.of ![![1, 0], ![0, Complex.I]] := by
      rw [clifford1Mat_def, clifford1Mat_def]
      simpa [uLeft, uRight, Matrix.mul_assoc] using hadamardMat_site0_I
    have hL1 : clifford1Mat (uLeft 1) * pauliMat .X * clifford1Mat (uRight 1) =
        (2 : ℂ)⁻¹ • Matrix.of ![![1 + Complex.I, 1 - Complex.I],
          ![1 - Complex.I, 1 + Complex.I]] := by
      rw [clifford1Mat_def, clifford1Mat_def]
      simpa [uLeft, uRight, Matrix.mul_assoc] using hadamardMat_site1_X
    have hR0 : clifford1Mat (uLeft 0) * pauliMat .X * clifford1Mat (uRight 0) =
        Matrix.of ![![1, 0], ![0, -Complex.I]] := by
      rw [clifford1Mat_def, clifford1Mat_def]
      simpa [uLeft, uRight, Matrix.mul_assoc] using hadamardMat_site0_X
    have hR1 : clifford1Mat (uLeft 1) * pauliMat .Y * clifford1Mat (uRight 1) =
        (2 : ℂ)⁻¹ • Matrix.of ![![-(1 + Complex.I), 1 - Complex.I],
          ![1 - Complex.I, -(1 + Complex.I)]] := by
      rw [clifford1Mat_def, clifford1Mat_def]
      simpa [uLeft, uRight, Matrix.mul_assoc] using hadamardMat_site1_Y
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hL0, hL1, hR0, hR1, smul_eq_mul, cnotMat_apply, ω]
    have hx0 : x 0 = 0 ∨ x 0 = 1 := by omega
    have hx1 : x 1 = 0 ∨ x 1 = 1 := by omega
    have hy0 : y 0 = 0 ∨ y 0 = 1 := by omega
    have hy1 : y 1 = 0 ∨ y 1 = 1 := by omega
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1 <;>
      rcases hy0 with k0 | k0 <;> rcases hy1 with k1 | k1 <;>
      simp [h0, h1, k0, k1, funext_iff, Fin.forall_fin_two, Complex.ext_iff] <;>
      norm_num
  have hconjA (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) :
      (cliffordStringOp uLeft * ecrMat * cliffordStringOp uRight) * A *
          (cliffordStringOp uLeft * ecrMat * cliffordStringOp uRight)ᴴ =
        cnotMat * A * cnotMat := by
    rw [heq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, cnotMat_properties.2.1, show star ω * ω = 1 by rw [mul_comm]; exact hω_star,
      one_smul]
  have htwirl (B : Matrix ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))
        ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) ℂ) :
      ∑ c₁ : Fin 2 → Clifford1, ∑ c₂ : Fin 2 → Clifford1,
        ((cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂) ⊗ₖ
            (cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂)) * B *
          ((cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂) ⊗ₖ
            (cliffordStringOp c₁ * ecrMat * cliffordStringOp c₂))ᴴ =
        ∑ c₁ : Fin 2 → Clifford1, ∑ c₂ : Fin 2 → Clifford1,
          ((cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂) ⊗ₖ
              (cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂)) * B *
            ((cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂) ⊗ₖ
              (cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂))ᴴ := by
    choose e₁ he₁ using fun j : Fin 2 ↦ clifford1_conj_right_perm (uLeft j)
    choose e₂ he₂ using fun j : Fin 2 ↦ clifford1_conj_left_perm (uRight j)
    let ep₁ : Equiv.Perm (Fin 2 → Clifford1) := Equiv.piCongrRight e₁
    let ep₂ : Equiv.Perm (Fin 2 → Clifford1) := Equiv.piCongrRight e₂
    have hep₁ (c₁ : Fin 2 → Clifford1) :
        ∃ ζ₁ : ℂ, ζ₁ * star ζ₁ = 1 ∧
          cliffordStringOp (ep₁ c₁) = ζ₁ • (cliffordStringOp c₁ * cliffordStringOp uLeft) := by
      have hsite (j : Fin 2) : ∃ η : ℂ, η * star η = 1 ∧
          clifford1Mat (e₁ j (c₁ j)) = η • (clifford1Mat (c₁ j) * clifford1Mat (uLeft j)) := by
        refine unitary_eq_smul_of_conj_eq
          (Submonoid.mul_mem _ (clifford1Mat_mem_unitaryGroup (c₁ j))
            (clifford1Mat_mem_unitaryGroup (uLeft j)))
          (clifford1Mat_mem_unitaryGroup (e₁ j (c₁ j))) fun M ↦ ?_
        rw [Matrix.conjTranspose_mul]
        simpa only [Matrix.mul_assoc] using (he₁ j (c₁ j) M).symm
      choose η hηn hηeq using hsite
      refine ⟨η 0 * η 1, ?_, ?_⟩
      · calc (η 0 * η 1) * star (η 0 * η 1) = (η 0 * star (η 0)) * (η 1 * star (η 1)) := by
              rw [star_mul]; ring
          _ = 1 := by rw [hηn 0, hηn 1, mul_one]
      · rw [cliffordStringOp_def, cliffordStringOp_def, cliffordStringOp_def,
          Matrix.piKronecker_mul]
        ext x y
        simp only [ep₁, Equiv.piCongrRight_apply, Pi.map_apply, Matrix.piKronecker_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_two, hηeq 0, hηeq 1]
        ring
    have hep₂ (c₂ : Fin 2 → Clifford1) :
        ∃ ζ₂ : ℂ, ζ₂ * star ζ₂ = 1 ∧
          cliffordStringOp (ep₂ c₂) = ζ₂ • (cliffordStringOp uRight * cliffordStringOp c₂) := by
      have hsite (j : Fin 2) : ∃ η : ℂ, η * star η = 1 ∧
          clifford1Mat (e₂ j (c₂ j)) = η • (clifford1Mat (uRight j) * clifford1Mat (c₂ j)) := by
        refine unitary_eq_smul_of_conj_eq
          (Submonoid.mul_mem _ (clifford1Mat_mem_unitaryGroup (uRight j))
            (clifford1Mat_mem_unitaryGroup (c₂ j)))
          (clifford1Mat_mem_unitaryGroup (e₂ j (c₂ j))) fun M ↦ ?_
        rw [Matrix.conjTranspose_mul]
        simpa only [Matrix.mul_assoc] using (he₂ j (c₂ j) M).symm
      choose η hηn hηeq using hsite
      refine ⟨η 0 * η 1, ?_, ?_⟩
      · calc (η 0 * η 1) * star (η 0 * η 1) = (η 0 * star (η 0)) * (η 1 * star (η 1)) := by
              rw [star_mul]; ring
          _ = 1 := by rw [hηn 0, hηn 1, mul_one]
      · rw [cliffordStringOp_def, cliffordStringOp_def, cliffordStringOp_def,
          Matrix.piKronecker_mul]
        ext x y
        simp only [ep₂, Equiv.piCongrRight_apply, Pi.map_apply, Matrix.piKronecker_apply,
          Matrix.smul_apply, smul_eq_mul, Fin.prod_univ_two, hηeq 0, hηeq 1]
        ring
    conv_lhs =>
      rw [← Equiv.sum_comp ep₁]
      arg 2; ext c₁; rw [← Equiv.sum_comp ep₂]
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
    obtain ⟨ζ₁, hζ₁, hc₁⟩ := hep₁ c₁
    obtain ⟨ζ₂, hζ₂, hc₂⟩ := hep₂ c₂
    have hprod : cliffordStringOp (ep₁ c₁) * ecrMat * cliffordStringOp (ep₂ c₂) =
        (ζ₁ * ζ₂ * ω) • (cliffordStringOp c₁ * cnotMat * cliffordStringOp c₂) := by
      rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hassoc : cliffordStringOp c₁ * cliffordStringOp uLeft * ecrMat *
            (cliffordStringOp uRight * cliffordStringOp c₂) =
          cliffordStringOp c₁ * (cliffordStringOp uLeft * ecrMat * cliffordStringOp uRight) *
            cliffordStringOp c₂ := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, heq, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      ring
    set α : ℂ := ζ₁ * ζ₂ * ω
    have hα : α * star α = 1 := by
      have hsm : star α = star ζ₁ * star ζ₂ * star ω := by simp only [α, star_mul]; ring
      rw [hsm]
      calc (ζ₁ * ζ₂ * ω) * (star ζ₁ * star ζ₂ * star ω) =
            (ζ₁ * star ζ₁) * (ζ₂ * star ζ₂) * (ω * star ω) := by ring
        _ = 1 := by rw [hζ₁, hζ₂, hω_star, mul_one, mul_one]
    rw [hprod, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hα2 : star (α * α) * (α * α) = 1 := by
      calc star (α * α) * (α * α) = (α * star α) * (α * star α) := by rw [star_mul]; ring
        _ = 1 := by rw [hα, mul_one]
    rw [hα2, one_smul]
  exact ⟨hω_norm, heq, hconjA, htwirl⟩

/-! ### 2. 1D Cluster State, SPT Hamiltonian, and Subsystem Purity / 2-Rényi Entropy -/

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

/-- Two-qubit controlled-$Z$ bond gate $\mathrm{CZ}_{i,i+1}$ acting on qubits `i` and `i + 1`. -/
def czBondGate {N : ℕ} (i : Fin N) (hi : i.1 + 1 < N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.diagonal fun x ↦ if x i = 1 ∧ x ⟨i.1 + 1, hi⟩ = 1 then -1 else 1

@[simp]
theorem czBondGate_apply {N : ℕ} (i : Fin N) (hi : i.1 + 1 < N) (x y : Fin N → Fin 2) :
    czBondGate i hi x y =
      if x = y then (if x i = 1 ∧ x ⟨i.1 + 1, hi⟩ = 1 then -1 else 1) else 0 := by
  by_cases hxy : x = y <;> simp [czBondGate, hxy]

/-- Projector $|+\rangle\langle +|^{\otimes N}$ onto the $N$-qubit product $|+\rangle$ state. -/
noncomputable def plusKetProj (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.of fun _ _ ↦ ((2 : ℂ) ^ N)⁻¹

@[simp]
theorem plusKetProj_apply {N : ℕ} (x y : Fin N → Fin 2) :
    plusKetProj N x y = ((2 : ℂ) ^ N)⁻¹ := by
  rfl

/-- Entangling circuit unitary $U_{\mathrm{CZ}} = \prod_{i=0}^{N-2} \mathrm{CZ}_{i,i+1}$ preparing
the open-boundary 1D cluster state from $|+\rangle^{\otimes N}$. -/
def clusterUnitary (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ((List.finRange N).map fun i ↦ if hi : i.1 + 1 < N then czBondGate i hi else 1).prod

private lemma clusterUnitary_apply {N : ℕ} (x y : Fin N → Fin 2) :
    clusterUnitary N x y =
      if x = y then ∏ i : Fin N,
        (if hi : i.1 + 1 < N then
          if x i = 1 ∧ x ⟨i.1 + 1, hi⟩ = 1 then (-1 : ℂ) else 1 else 1) else 0 := by
  rw [clusterUnitary]
  have hdiag : ∃ d : (Fin N → Fin 2) → ℂ,
      ((List.finRange N).map fun i ↦ if hi : i.1 + 1 < N then czBondGate i hi else 1).prod =
        Matrix.diagonal d ∧
      ∀ z, d z = ∏ i : Fin N, (if hi : i.1 + 1 < N then
        if z i = 1 ∧ z ⟨i.1 + 1, hi⟩ = 1 then (-1 : ℂ) else 1 else 1) := by
    have hgen (L : List (Fin N)) (hnd : L.Nodup) :
        ((L.map fun i ↦ if hi : i.1 + 1 < N then czBondGate i hi else 1).prod) =
          Matrix.diagonal fun z ↦ ∏ i ∈ L.toFinset, (if hi : i.1 + 1 < N then
            if z i = 1 ∧ z ⟨i.1 + 1, hi⟩ = 1 then (-1 : ℂ) else 1 else 1) := by
      induction L with
      | nil => simp [Matrix.diagonal_one]
      | cons a l ih =>
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, ih hnd.2, List.toFinset_cons]
        by_cases ha : a.1 + 1 < N
        · simp only [ha, ↓reduceDIte]
          rw [czBondGate, Matrix.diagonal_mul_diagonal]
          congr 1; funext z
          rw [Finset.prod_insert (List.mem_toFinset.not.mpr hnd.1)]
          simp only [ha, ↓reduceDIte]
        · simp only [ha, ↓reduceDIte]
          rw [Matrix.one_mul]
          congr 1; funext z
          rw [Finset.prod_insert (List.mem_toFinset.not.mpr hnd.1)]
          simp only [ha, ↓reduceDIte, one_mul]
    refine ⟨_, hgen (List.finRange N) (List.nodup_finRange N), fun z ↦ ?_⟩
    congr 1; ext i; simp
  obtain ⟨d, hd, hdz⟩ := hdiag
  rw [hd, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp [hdz]
  · simp [hxy]

private noncomputable def clusterPhase {N : ℕ} (x : Fin N → Fin 2) : ℂ :=
  ∏ i : Fin N, if hi : i.1 + 1 < N then
    if x i = 1 ∧ x ⟨i.1 + 1, hi⟩ = 1 then (-1 : ℂ) else 1 else 1

private lemma clusterPhase_sq {N : ℕ} (x : Fin N → Fin 2) :
    clusterPhase x * clusterPhase x = 1 := by
  rw [clusterPhase, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  split_ifs <;> norm_num

private lemma star_clusterPhase {N : ℕ} (x : Fin N → Fin 2) :
    star (clusterPhase x) = clusterPhase x := by
  rw [clusterPhase, star_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private lemma clusterUnitary_eq_diagonal (N : ℕ) :
    clusterUnitary N = Matrix.diagonal (clusterPhase (N := N)) := by
  ext x y
  by_cases hxy : x = y <;> simp [clusterUnitary_apply, clusterPhase, hxy]

private lemma clusterUnitary_conjTranspose (N : ℕ) :
    (clusterUnitary N)ᴴ = clusterUnitary N := by
  rw [clusterUnitary_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; funext x; exact star_clusterPhase x

private lemma clusterUnitary_mul_self (N : ℕ) :
    clusterUnitary N * clusterUnitary N = 1 := by
  rw [clusterUnitary_eq_diagonal, Matrix.diagonal_mul_diagonal]
  simp_rw [clusterPhase_sq]
  exact Matrix.diagonal_one

/-- Open-boundary $N$-qubit 1D cluster state density matrix $|\phi_N\rangle\langle\phi_N| =
U_{\mathrm{CZ}} |+\rangle\langle +|^{\otimes N} U_{\mathrm{CZ}}^\dagger$ (Section 4,
`main.tex:310`). -/
noncomputable def clusterState (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  clusterUnitary N * plusKetProj N * (clusterUnitary N)ᴴ

/-- Explicit computational-basis matrix entry of the 1D cluster state
$|\phi_N\rangle\langle\phi_N|$. -/
theorem clusterState_apply {N : ℕ} (x y : Fin N → Fin 2) :
    clusterState N x y =
      ((2 : ℂ) ^ N)⁻¹ *
        (∏ i : Fin N, if hi : i.1 + 1 < N then
          if x i = 1 ∧ x ⟨i.1 + 1, hi⟩ = 1 then (-1 : ℂ) else 1 else 1) *
        (∏ i : Fin N, if hi : i.1 + 1 < N then
          if y i = 1 ∧ y ⟨i.1 + 1, hi⟩ = 1 then (-1 : ℂ) else 1 else 1) := by
  rw [clusterState, clusterUnitary_conjTranspose, clusterUnitary_eq_diagonal, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [plusKetProj_apply, clusterPhase]
  ring

/-- The 1D cluster state `clusterState N` is a genuine density matrix (`PosSemidef` and unit trace).
-/
theorem isDensityMatrix_clusterState (N : ℕ) : Matrix.IsDensityMatrix (clusterState N) := by
  have hplus : Matrix.IsDensityMatrix (plusKetProj N) := by
    let v : Matrix (Fin 1) (Fin N → Fin 2) ℂ := Matrix.of fun _ _ ↦ (Real.sqrt 2 : ℂ)⁻¹ ^ N
    have hmul : plusKetProj N = vᴴ * v := by
      ext x y
      simp only [plusKetProj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Finset.univ_unique, Finset.sum_singleton, v]
      rw [star_pow, inv_sqrt_two_star, ← mul_pow, inv_sqrt_two_mul_self', ← inv_pow]
    have htr : (plusKetProj N).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, plusKetProj_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      exact mul_inv_cancel₀ (pow_ne_zero N (by norm_num))
    exact Matrix.isDensityMatrix_iff.mpr ⟨hmul ▸ Matrix.posSemidef_conjTranspose_mul_self v, htr⟩
  have hU : (clusterUnitary N)ᴴ * clusterUnitary N = 1 := by
    rw [clusterUnitary_conjTranspose, clusterUnitary_mul_self]
  exact hplus.conj_of_conjTranspose_mul_self hU

/-- The 1D cluster state `clusterState N` is a pure projector (`ρ^2 = ρ`). -/
theorem clusterState_mul_self (N : ℕ) : clusterState N * clusterState N = clusterState N := by
  have hplus_sq : plusKetProj N * plusKetProj N = plusKetProj N := by
    ext x y
    simp only [Matrix.mul_apply, plusKetProj_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N (by norm_num)), one_mul]
  rw [clusterState, clusterUnitary_conjTranspose]
  calc (clusterUnitary N * plusKetProj N * clusterUnitary N) *
        (clusterUnitary N * plusKetProj N * clusterUnitary N)
      = clusterUnitary N * (plusKetProj N * (clusterUnitary N * clusterUnitary N) *
          plusKetProj N) * clusterUnitary N := by simp only [Matrix.mul_assoc]
    _ = clusterUnitary N * plusKetProj N * clusterUnitary N := by
          rw [clusterUnitary_mul_self, Matrix.mul_one, hplus_sq]

/-- Open-boundary cluster stabilizer Pauli string $K_i = Z_{i-1} X_i Z_{i+1}$ (truncated at open
boundaries $i = 0$ and $i = N - 1$). -/
def clusterStabString (N : ℕ) (i : Fin N) : PauliString N :=
  fun j ↦ if j.1 = i.1 then .X else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then .Z else .I

/-- Open-boundary 1D SPT cluster Hamiltonian $H = -\sum_{i=0}^{N-1} K_i$ (Section 4,
`main.tex:310`). -/
noncomputable def clusterHamiltonian (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  -∑ i : Fin N, pauliStringOp (clusterStabString N i)

/-- Any two cluster stabilizer generators $K_i$ and $K_j$ commute. -/
theorem clusterStabString_commute (N : ℕ) (i j : Fin N) :
    Commute (pauliStringOp (clusterStabString N i)) (pauliStringOp (clusterStabString N j)) := by
  rw [pauliStringOp_commute_iff_even]
  by_cases hij : i = j
  · subst hij
    have h0 : (Finset.univ.filter fun k : Fin N ↦
        clusterStabString N i k ≠ .I ∧ clusterStabString N i k ≠ .I ∧
        clusterStabString N i k ≠ clusterStabString N i k) = ∅ := by
      ext k; simp
    rw [h0, Finset.card_empty]
    exact Even.zero
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have hanti : (Finset.univ.filter fun k : Fin N ↦
        clusterStabString N i k ≠ .I ∧ clusterStabString N j k ≠ .I ∧
        clusterStabString N i k ≠ clusterStabString N j k) =
        if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then {i, j} else ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · simp only [h1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, clusterStabString]
        constructor
        · rintro ⟨hi, hj, hij_k⟩
          by_cases hki : k.1 = i.1
          · left; exact Fin.ext hki
          · by_cases hkj : k.1 = j.1
            · right; exact Fin.ext hkj
            · simp only [hki, ↓reduceIte] at hi hij_k
              simp only [hkj, ↓reduceIte] at hj hij_k
              split_ifs at hi hj hij_k <;> simp_all
        · rintro (rfl | rfl)
          · rcases h1 with h1 | h1 <;> simp [h1, hne]
          · rcases h1 with h1 | h1 <;> simp [h1, hne.symm]
      · simp only [h1, ↓reduceIte, Finset.notMem_empty, iff_false, clusterStabString]
        rintro ⟨hi, hj, hij_k⟩
        by_cases hki : k.1 = i.1
        · simp [hki, hne] at hj
          exact h1 (by omega)
        · by_cases hkj : k.1 = j.1
          · simp [hkj, Ne.symm hne] at hi
            exact h1 (by omega)
          · simp only [hki, ↓reduceIte] at hi hij_k
            simp only [hkj, ↓reduceIte] at hj hij_k
            split_ifs at hi hj hij_k <;> simp_all
    rw [hanti]
    split_ifs
    · rw [Finset.card_pair hij]
      exact even_two
    · rw [Finset.card_empty]
      exact Even.zero

private def singleX {N : ℕ} (i : Fin N) : PauliString N :=
  fun j ↦ if j = i then .X else .I

private lemma pauliStringOp_singleX_apply {N : ℕ} (i : Fin N) (x y : Fin N → Fin 2) :
    pauliStringOp (singleX i) x y = if y = Function.update x i (x i + 1) then 1 else 0 := by
  rw [pauliStringOp_apply]
  by_cases hy : y = Function.update x i (x i + 1)
  · subst hy
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [singleX, ↓reduceIte, Function.update_self, pauliMat_X_apply]
      have hx : x j = 0 ∨ x j = 1 := by omega
      rcases hx with h0 | h0 <;> simp [h0]
    · simp [singleX, hji]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ j : Fin N, y j ≠ Function.update x i (x i + 1) j := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji
      simp only [singleX, ↓reduceIte, Function.update_self, pauliMat_X_apply] at hj ⊢
      have hx : x j = 0 ∨ x j = 1 := by omega
      have hyj : y j = 0 ∨ y j = 1 := by omega
      rcases hx with h0 | h0 <;> rcases hyj with k0 | k0 <;> simp [h0, k0] at hj ⊢
    · rw [Function.update_of_ne hji] at hj
      simp [singleX, hji, Ne.symm hj]

private lemma prod_ite_eq_single {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (f : Fin N → ℂ) (k₀ : Fin N) (huniq : ∀ k, p k ↔ k = k₀) :
    (∏ k : Fin N, if p k then f k else 1) = f k₀ := by
  rw [Finset.prod_eq_single k₀
    (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk ((huniq k).mp h)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [(huniq k₀).mpr rfl]

private lemma clusterUnitary_conj_singleX {N : ℕ} (i : Fin N) :
    clusterUnitary N * pauliStringOp (singleX i) * (clusterUnitary N)ᴴ =
      pauliStringOp (clusterStabString N i) := by
  rw [clusterUnitary_conjTranspose, clusterUnitary_eq_diagonal, Matrix.mul_assoc]
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, pauliStringOp_singleX_apply, pauliStringOp_apply]
  by_cases hy : y = Function.update x i (x i + 1)
  · subst hy
    simp only [↓reduceIte, one_mul]
    set y : Fin N → Fin 2 := Function.update x i (x i + 1)
    have hy_ne (j : Fin N) (hj : j ≠ i) : y j = x j := Function.update_of_ne hj _ x
    have hphase : clusterPhase x * clusterPhase y =
        (if hR : i.1 + 1 < N then if x ⟨i.1 + 1, hR⟩ = 1 then (-1 : ℂ) else 1 else 1) *
        (if hL : 0 < i.1 then if x ⟨i.1 - 1, by omega⟩ = 1 then (-1 : ℂ) else 1 else 1) := by
      rw [clusterPhase, clusterPhase, ← Finset.prod_mul_distrib]
      have hterm (k : Fin N) :
          (if hk : k.1 + 1 < N then
            if x k = 1 ∧ x ⟨k.1 + 1, hk⟩ = 1 then (-1 : ℂ) else 1 else 1) *
          (if hk : k.1 + 1 < N then
            if y k = 1 ∧ y ⟨k.1 + 1, hk⟩ = 1 then (-1 : ℂ) else 1 else 1) =
          (if k = i then
            (if hR : i.1 + 1 < N then if x ⟨i.1 + 1, hR⟩ = 1 then (-1 : ℂ) else 1 else 1)
          else 1) *
          (if k.1 + 1 = i.1 then if x k = 1 then (-1 : ℂ) else 1 else 1) := by
        by_cases hk : k.1 + 1 < N
        · simp only [hk, ↓reduceDIte]
          by_cases hki : k = i
          · subst hki
            have hnext : y ⟨k.1 + 1, hk⟩ = x ⟨k.1 + 1, hk⟩ := hy_ne _ (fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega)
            have hne : k.1 + 1 ≠ k.1 := by omega
            simp only [↓reduceIte, hk, ↓reduceDIte, hne, mul_one, hnext, y, Function.update_self]
            have hxk : x k = 0 ∨ x k = 1 := by omega
            by_cases hx1 : x ⟨k.1 + 1, hk⟩ = 1 <;> rcases hxk with h0 | h0 <;> simp [hx1, h0]
          · by_cases hk1 : k.1 + 1 = i.1
            · have hnext : (⟨k.1 + 1, hk⟩ : Fin N) = i := Fin.ext hk1
              rw [hnext]
              simp only [hki, hk1, ↓reduceIte, one_mul, hy_ne k hki, y, Function.update_self]
              have hxi : x i = 0 ∨ x i = 1 := by omega
              by_cases hxk : x k = 1 <;> rcases hxi with h0 | h0 <;> simp [hxk, h0]
            · have hnext : y ⟨k.1 + 1, hk⟩ = x ⟨k.1 + 1, hk⟩ :=
                hy_ne _ (fun h ↦ hk1 (congrArg Fin.val h))
              simp only [hki, hk1, ↓reduceIte, one_mul, hy_ne k hki, hnext]
              split_ifs <;> norm_num
        · simp only [hk, ↓reduceDIte, one_mul]
          by_cases hki : k = i
          · subst hki; simp [hk]
          · simp [hki, show k.1 + 1 ≠ i.1 by omega]
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      · exact prod_ite_eq_single (· = i) _ i fun _ ↦ Iff.rfl
      · by_cases hL : 0 < i.1
        · simp only [hL, ↓reduceDIte]
          exact prod_ite_eq_single (fun k : Fin N ↦ k.1 + 1 = i.1) _ ⟨i.1 - 1, by omega⟩
            fun k ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩
        · simp only [hL, ↓reduceDIte]
          exact Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    have hrhs : (∏ j : Fin N, pauliMat (clusterStabString N i j) (x j) (y j)) =
        (if hR : i.1 + 1 < N then if x ⟨i.1 + 1, hR⟩ = 1 then (-1 : ℂ) else 1 else 1) *
        (if hL : 0 < i.1 then if x ⟨i.1 - 1, by omega⟩ = 1 then (-1 : ℂ) else 1 else 1) := by
      have hterm (j : Fin N) :
          pauliMat (clusterStabString N i j) (x j) (y j) =
          (if i.1 + 1 = j.1 then if x j = 1 then (-1 : ℂ) else 1 else 1) *
          (if j.1 + 1 = i.1 then if x j = 1 then (-1 : ℂ) else 1 else 1) := by
        by_cases hji : j = i
        · subst hji
          have hx : x j = 0 ∨ x j = 1 := by omega
          rcases hx with h0 | h0 <;>
            simp [clusterStabString, y, h0]
        · have hjv : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
          simp only [clusterStabString, hjv, ↓reduceIte, hy_ne j hji]
          by_cases hR : i.1 + 1 = j.1 <;> by_cases hL : j.1 + 1 = i.1
          · omega
          · have hx : x j = 0 ∨ x j = 1 := by omega
            rcases hx with h0 | h0 <;> simp [hR, hL, h0]
          · have hx : x j = 0 ∨ x j = 1 := by omega
            rcases hx with h0 | h0 <;> simp [hR, hL, h0]
          · simp [hR, hL]
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      · by_cases hR : i.1 + 1 < N
        · simp only [hR, ↓reduceDIte]
          exact prod_ite_eq_single (fun j : Fin N ↦ i.1 + 1 = j.1) _ ⟨i.1 + 1, hR⟩
            fun j ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
        · simp only [hR, ↓reduceDIte]
          exact Finset.prod_eq_one fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      · by_cases hL : 0 < i.1
        · simp only [hL, ↓reduceDIte]
          exact prod_ite_eq_single (fun j : Fin N ↦ j.1 + 1 = i.1) _ ⟨i.1 - 1, by omega⟩
            fun j ↦ ⟨fun h ↦ Fin.ext (by dsimp; omega), fun h ↦ by rw [h]; dsimp; omega⟩
        · simp only [hL, ↓reduceDIte]
          exact Finset.prod_eq_one fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hphase, hrhs]
  · simp only [hy, ↓reduceIte, zero_mul, mul_zero]
    have hex : ∃ j : Fin N, y j ≠ Function.update x i (x i + 1) j := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    by_cases hji : j = i
    · subst hji
      simp only [clusterStabString, ↓reduceIte, pauliMat_X_apply, Function.update_self] at hj ⊢
      have hx : x j = 0 ∨ x j = 1 := by omega
      have hyj : y j = 0 ∨ y j = 1 := by omega
      rcases hx with h0 | h0 <;> rcases hyj with k0 | k0 <;> simp [h0, k0] at hj ⊢
    · have hjv : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
      simp only [clusterStabString, hjv, ↓reduceIte, Function.update_of_ne hji] at hj ⊢
      split_ifs
      · have hx : x j = 0 ∨ x j = 1 := by omega
        have hyj : y j = 0 ∨ y j = 1 := by omega
        rcases hx with h0 | h0 <;> rcases hyj with k0 | k0 <;> simp [h0, k0] at hj ⊢
      · simp [Ne.symm hj]

private lemma singleX_mul_plusKetProj {N : ℕ} (i : Fin N) :
    pauliStringOp (singleX i) * plusKetProj N = plusKetProj N := by
  ext x y
  rw [Matrix.mul_apply, plusKetProj_apply,
    Finset.sum_eq_single (Function.update x i (x i + 1))]
  · rw [pauliStringOp_singleX_apply]; simp
  · intro k _ hk; rw [pauliStringOp_singleX_apply]; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every cluster stabilizer generator $K_i$ fixes `clusterState N`: $K_i \rho = \rho$. -/
theorem pauliStringOp_clusterStabString_mul_clusterState (N : ℕ) (i : Fin N) :
    pauliStringOp (clusterStabString N i) * clusterState N = clusterState N := by
  rw [← clusterUnitary_conj_singleX i, clusterState]
  have hUU : (clusterUnitary N)ᴴ * clusterUnitary N = 1 := by
    rw [clusterUnitary_conjTranspose, clusterUnitary_mul_self]
  calc (clusterUnitary N * pauliStringOp (singleX i) * (clusterUnitary N)ᴴ) *
        (clusterUnitary N * plusKetProj N * (clusterUnitary N)ᴴ)
      = clusterUnitary N * (pauliStringOp (singleX i) * ((clusterUnitary N)ᴴ *
          clusterUnitary N) * plusKetProj N) * (clusterUnitary N)ᴴ := by
            simp only [Matrix.mul_assoc]
    _ = clusterUnitary N * (pauliStringOp (singleX i) * plusKetProj N) *
          (clusterUnitary N)ᴴ := by rw [hUU, Matrix.mul_one]
    _ = clusterUnitary N * plusKetProj N * (clusterUnitary N)ᴴ := by
          rw [singleX_mul_plusKetProj]

/-- Ground-state eigenvalue equation for the SPT Hamiltonian: $H \rho = -N \rho$. -/
theorem clusterHamiltonian_mul_clusterState (N : ℕ) :
    clusterHamiltonian N * clusterState N = -(N : ℂ) • clusterState N := by
  rw [clusterHamiltonian, neg_mul, Finset.sum_mul]
  simp_rw [pauliStringOp_clusterStabString_mul_clusterState]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, neg_smul]

/-- **Variational ground-state optimality**: for every $N$-qubit density matrix $\rho$,
$\mathrm{Re}\,\mathrm{Tr}(H \rho) \ge -N$. -/
theorem clusterHamiltonian_variational_lower_bound {N : ℕ}
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : Matrix.IsDensityMatrix ρ) :
    -(N : ℝ) ≤ (clusterHamiltonian N * ρ).trace.re := by
  have hterm (i : Fin N) :
      0 ≤ (((1 : QMat N) - pauliStringOp (clusterStabString N i)) * ρ).trace.re := by
    set A : QMat N := (1 : QMat N) - pauliStringOp (clusterStabString N i)
    have hsq : (2 : ℂ)⁻¹ • (Aᴴ * A) = A := by
      have hA : Aᴴ = A := by
        simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          pauliStringOp_conjTranspose]
      rw [hA]
      have hmul : A * A = (2 : ℂ) • A := by
        simp only [A, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, pauliStringOp_mul_self,
          two_smul]
        abel
      rw [hmul, smul_smul]
      norm_num
    rw [← hsq, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc,
      Matrix.trace_mul_comm Aᴴ (A * ρ)]
    have hpsd : (A * ρ * Aᴴ).PosSemidef := hρ.posSemidef.mul_mul_conjTranspose_same A
    have htr_nonneg : 0 ≤ (A * ρ * Aᴴ).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_nonneg fun x _ ↦ (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := x))).1
    rw [show (2 : ℂ)⁻¹ • (A * ρ * Aᴴ).trace = ((2⁻¹ : ℝ) : ℂ) * (A * ρ * Aᴴ).trace by
        simp,
      Complex.re_ofReal_mul]
    exact mul_nonneg (by norm_num) htr_nonneg
  have hsum :
      0 ≤ ((clusterHamiltonian N + (N : ℂ) • (1 : QMat N)) * ρ).trace.re := by
    have heq : clusterHamiltonian N + (N : ℂ) • (1 : QMat N) =
        ∑ i : Fin N, ((1 : QMat N) - pauliStringOp (clusterStabString N i)) := by
      rw [clusterHamiltonian, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      abel
    rw [heq, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ hterm i
  rw [add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, hρ.trace,
    smul_eq_mul, mul_one, Complex.add_re, Complex.natCast_re] at hsum
  linarith

private lemma singleX_commute (N : ℕ) (i j : Fin N) :
    Commute (pauliStringOp (singleX i)) (pauliStringOp (singleX j)) := by
  rw [pauliStringOp_commute_iff_even]
  have h0 : (Finset.univ.filter fun k : Fin N ↦
      singleX i k ≠ .I ∧ singleX j k ≠ .I ∧ singleX i k ≠ singleX j k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro k _ ⟨hi, hj, hne⟩
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [singleX]
  rw [h0, Finset.card_empty]
  exact Even.zero

private lemma singleX_noncommProd_eq {N : ℕ} (S : Finset (Fin N))
    (hcomm : (S : Set (Fin N)).Pairwise
        (Function.onFun Commute fun i ↦ pauliStringOp (singleX i)) :=
      fun i _ j _ _ ↦ singleX_commute N i j) :
    S.noncommProd (fun i ↦ pauliStringOp (singleX i)) hcomm =
      pauliStringOp (fun j ↦ if j ∈ S then .X else .I) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pauliStringOp_id]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ hcomm ha, ih, pauliStringOp_def,
      pauliStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul]
    congr 1; funext j
    by_cases hja : j = a
    · subst hja; simp [singleX, ha]
    · simp [singleX, hja]

private lemma sum_singleX_eq_plusKetProj (N : ℕ) :
    ∑ S : Finset (Fin N), S.noncommProd (fun i ↦ pauliStringOp (singleX i))
      (fun i _ j _ _ ↦ singleX_commute N i j) = ((2 : ℂ) ^ N) • plusKetProj N := by
  refine (Finset.sum_congr rfl fun S _ ↦ singleX_noncommProd_eq S _).trans ?_
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, plusKetProj_apply, smul_eq_mul,
    mul_inv_cancel₀ (pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0)), pauliStringOp_apply]
  let S₀ : Finset (Fin N) := Finset.univ.filter fun j ↦ x j ≠ y j
  rw [Finset.sum_eq_single S₀]
  · refine Finset.prod_eq_one fun j _ ↦ ?_
    by_cases hxy : x j = y j <;> simp [S₀, hxy]
  · intro S _ hSS₀
    have ⟨j, hj⟩ : ∃ j : Fin N, ¬(j ∈ S ↔ x j ≠ y j) := by
      by_contra hall; push Not at hall
      exact hSS₀ (Finset.ext fun j ↦ by simpa [S₀] using hall j)
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjS : j ∈ S <;> simp [hjS] at hj ⊢ <;> simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma clusterUnitary_conj_noncommProd {N : ℕ} (S : Finset (Fin N))
    (hcX : (S : Set (Fin N)).Pairwise
        (Function.onFun Commute fun i ↦ pauliStringOp (singleX i)) :=
      fun i _ j _ _ ↦ singleX_commute N i j)
    (hcK : (S : Set (Fin N)).Pairwise
        (Function.onFun Commute fun i ↦ pauliStringOp (clusterStabString N i)) :=
      fun i _ j _ _ ↦ clusterStabString_commute N i j) :
    clusterUnitary N * S.noncommProd (fun i ↦ pauliStringOp (singleX i)) hcX *
        (clusterUnitary N)ᴴ =
      S.noncommProd (fun i ↦ pauliStringOp (clusterStabString N i)) hcK := by
  classical
  have hUU : (clusterUnitary N)ᴴ * clusterUnitary N = 1 := by
    rw [clusterUnitary_conjTranspose, clusterUnitary_mul_self]
  have hUU' : clusterUnitary N * (clusterUnitary N)ᴴ = 1 := by
    rw [clusterUnitary_conjTranspose, clusterUnitary_mul_self]
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.noncommProd_empty, Matrix.mul_one, hUU']
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ hcX ha,
      Finset.noncommProd_insert_of_notMem s a _ hcK ha]
    set P : QMat N := s.noncommProd (fun i ↦ pauliStringOp (singleX i))
      (hcX.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
    have hsplit : clusterUnitary N * (pauliStringOp (singleX a) * P) * (clusterUnitary N)ᴴ =
        (clusterUnitary N * pauliStringOp (singleX a) * (clusterUnitary N)ᴴ) *
          (clusterUnitary N * P * (clusterUnitary N)ᴴ) := by
      calc clusterUnitary N * (pauliStringOp (singleX a) * P) * (clusterUnitary N)ᴴ
          = clusterUnitary N * pauliStringOp (singleX a) *
              ((clusterUnitary N)ᴴ * clusterUnitary N) * P * (clusterUnitary N)ᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hsplit, clusterUnitary_conj_singleX a, ih]

/-- Exact stabilizer-group Pauli expansion of the 1D cluster state:
$\rho = 2^{-N} \sum_{S \subseteq \{0,\dots,N-1\}} \prod_{i \in S} K_i$. -/
theorem clusterState_eq_stabilizer_sum (N : ℕ) :
    clusterState N = ((2 : ℂ) ^ N)⁻¹ • ∑ S : Finset (Fin N),
      S.noncommProd (fun i ↦ pauliStringOp (clusterStabString N i))
        (fun i _ j _ _ ↦ clusterStabString_commute N i j) := by
  have hconj_sum :
      clusterUnitary N * (((2 : ℂ) ^ N) • plusKetProj N) * (clusterUnitary N)ᴴ =
        ∑ S : Finset (Fin N),
          S.noncommProd (fun i ↦ pauliStringOp (clusterStabString N i))
            (fun i _ j _ _ ↦ clusterStabString_commute N i j) := by
    rw [← sum_singleX_eq_plusKetProj N, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ clusterUnitary_conj_noncommProd S
  rw [Matrix.mul_smul, Matrix.smul_mul] at hconj_sum
  rw [← hconj_sum, clusterState, smul_smul, inv_mul_cancel₀ (pow_ne_zero N (by norm_num)),
    one_smul]

/-- Reduced density matrix $\rho_A = \mathrm{Tr}_{A^c}(\rho)$ on a qubit subset
`A : Finset (Fin N)`. -/
def reducedDensity {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix ({j : Fin N // j ∈ A} → Fin 2) ({j : Fin N // j ∈ A} → Fin 2) ℂ :=
  Matrix.of fun x y ↦ ∑ z : {j : Fin N // j ∉ A} → Fin 2,
    ρ (fun j ↦ if h : j ∈ A then x ⟨j, h⟩ else z ⟨j, h⟩)
      (fun j ↦ if h : j ∈ A then y ⟨j, h⟩ else z ⟨j, h⟩)

private lemma reducedDensity_smul {N : ℕ} (A : Finset (Fin N)) (c : ℂ) (M : QMat N) :
    reducedDensity A (c • M) = c • reducedDensity A M := by
  ext x y; simp [reducedDensity, Finset.mul_sum]

private lemma reducedDensity_sum {N : ℕ} {ι : Type*} (s : Finset ι) (A : Finset (Fin N))
    (f : ι → QMat N) :
    reducedDensity A (∑ i ∈ s, f i) = ∑ i ∈ s, reducedDensity A (f i) := by
  ext x y; simp only [reducedDensity, Matrix.of_apply, Matrix.sum_apply]; rw [Finset.sum_comm]

private lemma reducedDensity_pauliStringOp {N : ℕ} (A : Finset (Fin N)) (P : PauliString N) :
    reducedDensity A (pauliStringOp P) =
      if pauliSupport P ⊆ A then
        ((2 : ℂ) ^ (N - A.card)) •
          Matrix.piKronecker fun j : {j : Fin N // j ∈ A} ↦ pauliMat (P j.1)
      else 0 := by
  ext x y
  simp only [reducedDensity, Matrix.of_apply, pauliStringOp_apply]
  have hsplit (z : {j : Fin N // j ∉ A} → Fin 2) :
      (∏ j : Fin N, pauliMat (P j) (if h : j ∈ A then x ⟨j, h⟩ else z ⟨j, h⟩)
        (if h : j ∈ A then y ⟨j, h⟩ else z ⟨j, h⟩)) =
      (∏ j : {j : Fin N // j ∈ A}, pauliMat (P j.1) (x j) (y j)) *
        (∏ j : {j : Fin N // j ∉ A}, pauliMat (P j.1) (z j) (z j)) := by
    rw [← Fintype.prod_equiv (Equiv.sumCompl fun j : Fin N ↦ j ∈ A)
      (Sum.elim (fun j : {j : Fin N // j ∈ A} ↦ pauliMat (P j.1) (x j) (y j))
        (fun j : {j : Fin N // j ∉ A} ↦ pauliMat (P j.1) (z j) (z j))) _
      (fun s ↦ by rcases s with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [hj])]
    exact Fintype.prod_sum_type _
  simp_rw [hsplit, ← Finset.mul_sum]
  have htr : (∑ z : {j : Fin N // j ∉ A} → Fin 2,
      ∏ j : {j : Fin N // j ∉ A}, pauliMat (P j.1) (z j) (z j)) =
      ∏ j : {j : Fin N // j ∉ A}, (pauliMat (P j.1)).trace := by
    rw [← Fintype.prod_sum (fun (j : {j : Fin N // j ∉ A}) (b : Fin 2) ↦ pauliMat (P j.1) b b)]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Matrix.trace]
  rw [htr]
  by_cases hsub : pauliSupport P ⊆ A
  · simp only [hsub, ↓reduceIte]
    have hcard : Fintype.card {j : Fin N // j ∉ A} = N - A.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hprod2 : (∏ j : {j : Fin N // j ∉ A}, (pauliMat (P j.1)).trace) =
        (2 : ℂ) ^ (N - A.card) := by
      rw [← hcard, ← Finset.card_univ, ← Finset.prod_const (2 : ℂ)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : P j.1 = .I := by by_contra hne; exact j.2 (hsub (mem_pauliSupport.mpr hne))
      simp [hj]
    rw [hprod2, Matrix.smul_apply, Matrix.piKronecker_apply, smul_eq_mul, mul_comm]
  · simp only [hsub, ↓reduceIte]
    obtain ⟨j₀, hj₀S, hj₀A⟩ := Finset.not_subset.mp hsub
    have h0 : (∏ j : {j : Fin N // j ∉ A}, (pauliMat (P j.1)).trace) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀A⟩) (by simp [mem_pauliSupport.mp hj₀S])
    rw [h0, mul_zero, Matrix.zero_apply]

/-- **Reduced density matrix purity Pauli-expansion formula**:
$\mathrm{Tr}(\rho_A^2) = 2^{-|A|} \sum_{\mathrm{supp}(P) \subseteq A} \mathrm{Tr}(\rho P)^2$. -/
theorem trace_reducedDensity_mul_self {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    ((reducedDensity A ρ) * (reducedDensity A ρ)).trace =
      ((2 : ℂ) ^ A.card)⁻¹ * ∑ P ∈ Finset.univ.filter (fun P : PauliString N ↦ pauliSupport P ⊆ A),
        (ρ * pauliStringOp P).trace ^ 2 := by
  have hle : A.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ A
  have hexp : reducedDensity A ρ =
      ((2 : ℂ) ^ A.card)⁻¹ • ∑ P ∈ Finset.univ.filter (fun P : PauliString N ↦ pauliSupport P ⊆ A),
        (ρ * pauliStringOp P).trace •
          Matrix.piKronecker fun j : {j : Fin N // j ∈ A} ↦ pauliMat (P j.1) := by
    conv_lhs => rw [pauli_basis_expansion ρ]
    rw [reducedDensity_smul, reducedDensity_sum]
    simp_rw [reducedDensity_smul, reducedDensity_pauliStringOp, smul_ite, smul_zero]
    rw [← Finset.sum_filter (s := Finset.univ)
      (p := fun P : PauliString N ↦ pauliSupport P ⊆ A)]
    have hcoeff : ((2 : ℂ) ^ N)⁻¹ * (2 : ℂ) ^ (N - A.card) = ((2 : ℂ) ^ A.card)⁻¹ := by
      have h2N : (2 : ℂ) ^ N = (2 : ℂ) ^ A.card * (2 : ℂ) ^ (N - A.card) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [h2N, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
    rw [← hcoeff, ← smul_smul]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by rw [smul_comm]
  rw [hexp, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
  have hterm (P : PauliString N) (hP : P ∈ Finset.univ.filter fun P : PauliString N ↦
      pauliSupport P ⊆ A) :
      (((ρ * pauliStringOp P).trace •
        Matrix.piKronecker fun j : {j : Fin N // j ∈ A} ↦ pauliMat (P j.1)) *
        ∑ Q ∈ Finset.univ.filter (fun Q : PauliString N ↦ pauliSupport Q ⊆ A),
          (ρ * pauliStringOp Q).trace •
            Matrix.piKronecker fun j : {j : Fin N // j ∈ A} ↦ pauliMat (Q j.1)).trace =
        (2 : ℂ) ^ A.card * (ρ * pauliStringOp P).trace ^ 2 := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single P]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.piKronecker_mul, Matrix.trace_piKronecker]
      have htrP : (∏ j : {j : Fin N // j ∈ A}, (pauliMat (P j.1) * pauliMat (P j.1)).trace) =
          (2 : ℂ) ^ A.card := by simp
      rw [htrP, smul_eq_mul, smul_eq_mul]; ring
    · intro Q hQ hQP
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.piKronecker_mul, Matrix.trace_piKronecker]
      have ⟨j, hj⟩ : ∃ j : {j : Fin N // j ∈ A}, P j.1 ≠ Q j.1 := by
        by_contra hall; push Not at hall; apply hQP; ext j
        by_cases hj : j ∈ A
        · exact (hall ⟨j, hj⟩).symm
        · have hPj : P j = .I := by
            by_contra h; exact hj ((Finset.mem_filter.mp hP).2 (mem_pauliSupport.mpr h))
          have hQj : Q j = .I := by
            by_contra h; exact hj ((Finset.mem_filter.mp hQ).2 (mem_pauliSupport.mpr h))
          rw [hPj, hQj]
      have h0 : (∏ i : {i : Fin N // i ∈ A}, (pauliMat (P i.1) * pauliMat (Q i.1)).trace) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [trace_pauliMat_mul, hj])
      rw [h0, smul_zero, smul_zero]
    · intro h; exact (h hP).elim
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero A.card (by norm_num)), one_mul]

/-- Subsystem purity $\mathrm{Tr}(\rho_A^2)$ of a state $\rho$ on subsystem `A`. -/
noncomputable def subsystemPurity {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) : ℝ :=
  ((reducedDensity A ρ * reducedDensity A ρ).trace).re

/-- Entanglement 2-Rényi entropy $S_2(\rho_A) = -\log_2 \mathrm{Tr}(\rho_A^2)$ (Section 4,
`main.tex:321`). -/
noncomputable def renyiTwoEntropy {N : ℕ} (A : Finset (Fin N))
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) : ℝ :=
  -Real.logb 2 (subsystemPurity A ρ)

private def pauliMul : PauliOp → PauliOp → PauliOp
  | .I, q => q | p, .I => p | .X, .X => .I | .Y, .Y => .I | .Z, .Z => .I
  | .X, .Y => .Z | .Y, .X => .Z | .Y, .Z => .X | .Z, .Y => .X | .Z, .X => .Y | .X, .Z => .Y

private def pauliMulPhase : PauliOp → PauliOp → ℂ
  | .I, _ => 1 | _, .I => 1 | .X, .X => 1 | .Y, .Y => 1 | .Z, .Z => 1
  | .X, .Y => Complex.I | .Y, .X => -Complex.I | .Y, .Z => Complex.I
  | .Z, .Y => -Complex.I | .Z, .X => Complex.I | .X, .Z => -Complex.I

private lemma pauliMat_mul_eq (p q : PauliOp) :
    pauliMat p * pauliMat q = pauliMulPhase p q • pauliMat (pauliMul p q) := by
  cases p <;> cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliMul, pauliMulPhase, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliStringOp_mul_eq {N : ℕ} (P Q : PauliString N) :
    pauliStringOp P * pauliStringOp Q =
      (∏ j : Fin N, pauliMulPhase (P j) (Q j)) • pauliStringOp (fun j ↦ pauliMul (P j) (Q j)) := by
  rw [pauliStringOp_def, pauliStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul]
  ext x y
  simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [pauliMat_mul_eq, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private def hasLeftNbr {N : ℕ} (S : Finset (Fin N)) (j : Fin N) : Bool :=
  if h : 0 < j.1 then decide (⟨j.1 - 1, by omega⟩ ∈ S) else false

private def hasRightNbr {N : ℕ} (S : Finset (Fin N)) (j : Fin N) : Bool :=
  if h : j.1 + 1 < N then decide (⟨j.1 + 1, h⟩ ∈ S) else false

private def oddNbr {N : ℕ} (S : Finset (Fin N)) (j : Fin N) : Bool :=
  xor (hasLeftNbr S j) (hasRightNbr S j)

private def clusterProdString (N : ℕ) (S : Finset (Fin N)) : PauliString N :=
  fun j ↦ match decide (j ∈ S), oddNbr S j with
    | false, false => .I | false, true => .Z | true, false => .X | true, true => .Y

private lemma oddNbr_insert {N : ℕ} (a : Fin N) (s : Finset (Fin N)) (ha : a ∉ s) (j : Fin N) :
    oddNbr (insert a s) j = xor (decide (j.1 + 1 = a.1 ∨ a.1 + 1 = j.1)) (oddNbr s j) := by
  have hL : hasLeftNbr (insert a s) j = xor (decide (a.1 + 1 = j.1)) (hasLeftNbr s j) := by
    unfold hasLeftNbr
    by_cases h0 : 0 < j.1
    · simp only [h0, ↓reduceDIte]
      by_cases heq : a.1 + 1 = j.1
      · have hfin : (⟨j.1 - 1, by omega⟩ : Fin N) = a := Fin.ext (by dsimp; omega)
        simp [heq, hfin, ha]
      · have hne : (⟨j.1 - 1, by omega⟩ : Fin N) ≠ a := fun h ↦ by
          simp only [Fin.ext_iff] at h; omega
        simp [heq, hne]
    · simp [h0, show a.1 + 1 ≠ j.1 by omega]
  have hR : hasRightNbr (insert a s) j = xor (decide (j.1 + 1 = a.1)) (hasRightNbr s j) := by
    unfold hasRightNbr
    by_cases hlt : j.1 + 1 < N
    · simp only [hlt, ↓reduceDIte]
      by_cases heq : j.1 + 1 = a.1
      · simp [heq, ha]
      · have hne : (⟨j.1 + 1, hlt⟩ : Fin N) ≠ a := fun h ↦ heq (congrArg Fin.val h)
        simp [heq, hne]
    · simp [hlt, show j.1 + 1 ≠ a.1 by omega]
  simp only [oddNbr, hL, hR]
  by_cases h1 : a.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = a.1
  · omega
  · cases hasLeftNbr s j <;> cases hasRightNbr s j <;> simp [h1, h2]
  · cases hasLeftNbr s j <;> cases hasRightNbr s j <;> simp [h1, h2]
  · cases hasLeftNbr s j <;> cases hasRightNbr s j <;> simp [h1, h2]

private lemma pauliMul_clusterStabString_clusterProdString {N : ℕ} (a : Fin N) (s : Finset (Fin N))
    (ha : a ∉ s) (j : Fin N) :
    pauliMul (clusterStabString N a j) (clusterProdString N s j) =
      clusterProdString N (insert a s) j := by
  simp only [clusterStabString, clusterProdString, oddNbr_insert a s ha j]
  by_cases hja : j.1 = a.1
  · have hjeq : j = a := Fin.ext hja; subst hjeq
    cases oddNbr s j <;> simp [ha, pauliMul]
  · have hjne : j ≠ a := fun h ↦ hja (congrArg Fin.val h)
    by_cases hnbr : j.1 + 1 = a.1 ∨ a.1 + 1 = j.1 <;>
      by_cases hjs : j ∈ s <;> cases oddNbr s j <;> simp [hja, hjne, hnbr, hjs, pauliMul]

private lemma clusterStab_noncommProd_eq_smul {N : ℕ} (S : Finset (Fin N))
    (hcK : (S : Set (Fin N)).Pairwise
        (Function.onFun Commute fun i ↦ pauliStringOp (clusterStabString N i)) :=
      fun i _ j _ _ ↦ clusterStabString_commute N i j) :
    ∃ c : ℂ, c ^ 2 = 1 ∧
      S.noncommProd (fun i ↦ pauliStringOp (clusterStabString N i)) hcK =
        c • pauliStringOp (clusterProdString N S) := by
  have hex : ∃ c : ℂ,
      S.noncommProd (fun i ↦ pauliStringOp (clusterStabString N i)) hcK =
        c • pauliStringOp (clusterProdString N S) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_⟩
      rw [Finset.noncommProd_empty, one_smul]
      have hid : clusterProdString N ∅ = fun _ ↦ .I := by
        funext j; simp [clusterProdString, oddNbr, hasLeftNbr, hasRightNbr]
      rw [hid, pauliStringOp_id]
    | @insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih (hcK.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
      rw [Finset.noncommProd_insert_of_notMem s a _ hcK ha, hc, Matrix.mul_smul,
        pauliStringOp_mul_eq, smul_smul]
      refine ⟨c * ∏ j : Fin N, pauliMulPhase (clusterStabString N a j) (clusterProdString N s j),
        ?_⟩
      congr 2; funext j; exact pauliMul_clusterStabString_clusterProdString a s ha j
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, ?_, hc⟩
  set G : QMat N := S.noncommProd (fun i ↦ pauliStringOp (clusterStabString N i)) hcK
  have hGsq : G * G = 1 := by
    have hGconj : G = clusterUnitary N * pauliStringOp (fun j ↦ if j ∈ S then .X else .I) *
        (clusterUnitary N)ᴴ := by
      rw [← singleX_noncommProd_eq S, clusterUnitary_conj_noncommProd S]
    have hUU : (clusterUnitary N)ᴴ * clusterUnitary N = 1 := by
      rw [clusterUnitary_conjTranspose, clusterUnitary_mul_self]
    have hUU' : clusterUnitary N * (clusterUnitary N)ᴴ = 1 := by
      rw [clusterUnitary_conjTranspose, clusterUnitary_mul_self]
    rw [hGconj]
    calc _ = clusterUnitary N * (pauliStringOp (fun j ↦ if j ∈ S then .X else .I) *
            ((clusterUnitary N)ᴴ * clusterUnitary N) *
            pauliStringOp (fun j ↦ if j ∈ S then .X else .I)) * (clusterUnitary N)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, pauliStringOp_mul_self, Matrix.mul_one, hUU']
  have hc1 : (c ^ 2) • (1 : QMat N) = 1 := by
    calc (c ^ 2) • (1 : QMat N)
        = (c * c) • (pauliStringOp (clusterProdString N S) *
            pauliStringOp (clusterProdString N S)) := by rw [sq, pauliStringOp_mul_self]
      _ = G * G := by rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := hGsq
  simpa using congr_fun₂ hc1 (fun _ ↦ 0) (fun _ ↦ 0)

private lemma clusterProdString_injective (N : ℕ) : Function.Injective (clusterProdString N) := by
  have hmem (S : Finset (Fin N)) (j : Fin N) :
      j ∈ S ↔ clusterProdString N S j = .X ∨ clusterProdString N S j = .Y := by
    simp only [clusterProdString]; by_cases hj : j ∈ S <;> cases oddNbr S j <;> simp [hj]
  intro S₁ S₂ h; ext j; rw [hmem, hmem, h]

private lemma trace_clusterState_mul_pauliStringOp_sq {N : ℕ} (P : PauliString N) :
    (clusterState N * pauliStringOp P).trace ^ 2 =
      if ∃ S : Finset (Fin N), clusterProdString N S = P then 1 else 0 := by
  choose c hc_sq hc_eq using fun S : Finset (Fin N) ↦ clusterStab_noncommProd_eq_smul S
  have htr : (clusterState N * pauliStringOp P).trace =
      ((2 : ℂ) ^ N)⁻¹ * ∑ S : Finset (Fin N),
        c S * (if clusterProdString N S = P then (2 : ℂ) ^ N else 0) := by
    rw [clusterState_eq_stabilizer_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Finset.sum_mul, Matrix.trace_sum]
    congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hc_eq S, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliStringOp_mul]
  rw [htr]
  by_cases hex : ∃ S : Finset (Fin N), clusterProdString N S = P
  · obtain ⟨S₀, hS₀⟩ := hex
    simp only [show ∃ S, clusterProdString N S = P from ⟨S₀, hS₀⟩, ↓reduceIte]
    rw [Finset.sum_eq_single S₀]
    · simp only [hS₀, ↓reduceIte]
      rw [mul_comm (c S₀), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N (by norm_num)), one_mul]
      exact hc_sq S₀
    · intro S _ hSS₀
      simp [show clusterProdString N S ≠ P from fun h ↦
        hSS₀ (clusterProdString_injective N (h.trans hS₀.symm))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hex, ↓reduceIte]
    have hzero : (∑ S : Finset (Fin N),
        c S * (if clusterProdString N S = P then (2 : ℂ) ^ N else 0)) = 0 :=
      Finset.sum_eq_zero fun S _ ↦ by simp [show clusterProdString N S ≠ P from fun h ↦ hex ⟨S, h⟩]
    rw [hzero, mul_zero, zero_pow two_ne_zero]

private lemma subsystemPurity_clusterState {N : ℕ} (A : Finset (Fin N)) :
    subsystemPurity A (clusterState N) =
      ((2 : ℝ) ^ A.card)⁻¹ *
        ((Finset.univ.filter fun S : Finset (Fin N) ↦
          pauliSupport (clusterProdString N S) ⊆ A).card : ℝ) := by
  classical
  rw [subsystemPurity, trace_reducedDensity_mul_self]
  simp_rw [trace_clusterState_mul_pauliStringOp_sq]
  set k : ℕ := (Finset.univ.filter fun S : Finset (Fin N) ↦
    pauliSupport (clusterProdString N S) ⊆ A).card
  have hsum :
      (∑ P ∈ Finset.univ.filter (fun P : PauliString N ↦ pauliSupport P ⊆ A),
        (if ∃ S : Finset (Fin N), clusterProdString N S = P then (1 : ℂ) else 0)) = (k : ℂ) := by
    rw [Finset.sum_boole]
    have himg : (Finset.univ.filter fun P : PauliString N ↦ pauliSupport P ⊆ A).filter
        (fun P ↦ ∃ S : Finset (Fin N), clusterProdString N S = P) =
        (Finset.univ.filter fun S : Finset (Fin N) ↦
          pauliSupport (clusterProdString N S) ⊆ A).image (clusterProdString N) := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨h, S, hS⟩ ↦ ⟨S, hS ▸ h, hS⟩, fun ⟨S, h, hS⟩ ↦ ⟨hS ▸ h, S, hS⟩⟩
    rw [himg, Finset.card_image_of_injective _ (clusterProdString_injective N)]
  rw [hsum, show ((2 : ℂ) ^ A.card)⁻¹ * (k : ℂ) = ((((2 : ℝ) ^ A.card)⁻¹ * (k : ℝ) : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re]

private lemma pauliSupport_clusterProdString_subset_interval {N a b : ℕ} (hab : a ≤ b) (hb : b < N)
    (S : Finset (Fin N)) :
    pauliSupport (clusterProdString N S) ⊆ Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b) ↔
      S ⊆ Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b) ∧
        (0 < a → ⟨a, by omega⟩ ∉ S) ∧ (b + 1 < N → ⟨b, hb⟩ ∉ S) := by
  set A : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b)
  have hmem_I (j : Fin N) : clusterProdString N S j = .I ↔ j ∉ S ∧ oddNbr S j = false := by
    simp only [clusterProdString]; by_cases hj : j ∈ S <;> cases oddNbr S j <;> simp [hj]
  have hsub_iff : pauliSupport (clusterProdString N S) ⊆ A ↔
      ∀ j : Fin N, j ∉ A → j ∉ S ∧ oddNbr S j = false :=
    ⟨fun h j hjA ↦ (hmem_I j).mp (not_not.mp fun hne ↦ hjA (h (mem_pauliSupport.mpr hne))),
      fun h j hjP ↦ by_contra fun hjA ↦ (mem_pauliSupport.mp hjP) ((hmem_I j).mpr (h j hjA))⟩
  rw [hsub_iff]
  constructor
  · intro h
    refine ⟨fun j hjS ↦ by_contra fun hjA ↦ (h j hjA).1 hjS, ?_, ?_⟩
    · intro ha0 hmem
      let j : Fin N := ⟨a - 1, by omega⟩
      have hodd := (h j (by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, j]; omega)).2
      have hL : hasLeftNbr S j = false := by
        unfold hasLeftNbr; split_ifs with h0
        · rw [decide_eq_false_iff_not]
          exact fun hS ↦ (h _ (by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, j]; omega)).1 hS
        · rfl
      have hR : hasRightNbr S j = true := by
        have hlt : j.1 + 1 < N := by dsimp [j]; omega
        have heq : (⟨j.1 + 1, hlt⟩ : Fin N) = ⟨a, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        simp [hasRightNbr, hlt, heq, hmem]
      simp [oddNbr, hL, hR] at hodd
    · intro hb1 hmem
      let j : Fin N := ⟨b + 1, hb1⟩
      have hodd := (h j (by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, j]; omega)).2
      have hR : hasRightNbr S j = false := by
        unfold hasRightNbr; split_ifs with hlt
        · rw [decide_eq_false_iff_not]
          exact fun hS ↦ (h _ (by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, j]; omega)).1 hS
        · rfl
      have hL : hasLeftNbr S j = true := by
        have h0 : 0 < j.1 := by dsimp [j]; omega
        have heq : (⟨j.1 - 1, by omega⟩ : Fin N) = ⟨b, hb⟩ := Fin.ext (by dsimp [j])
        simp [hasLeftNbr, h0, heq, hmem]
      simp [oddNbr, hL, hR] at hodd
  · rintro ⟨hSA, hnoA, hnoB⟩ j hjA
    refine ⟨fun hjS ↦ hjA (hSA hjS), ?_⟩
    have hj_out : j.1 < a ∨ b < j.1 := by
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] using hjA
    have hL : hasLeftNbr S j = false := by
      unfold hasLeftNbr; split_ifs with h0
      · rw [decide_eq_false_iff_not]; intro hmem
        have hmemA := hSA hmem; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmemA
        rcases hj_out with hlt | hgt
        · omega
        · by_cases hjb : j.1 = b + 1
          · have heq : (⟨j.1 - 1, by omega⟩ : Fin N) = ⟨b, hb⟩ := Fin.ext (by dsimp; omega)
            exact hnoB (by omega) (heq ▸ hmem)
          · omega
      · rfl
    have hR : hasRightNbr S j = false := by
      unfold hasRightNbr; split_ifs with hlt
      · rw [decide_eq_false_iff_not]; intro hmem
        have hmemA := hSA hmem; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmemA
        rcases hj_out with hlt' | hgt
        · by_cases hja : j.1 + 1 = a
          · have heq : (⟨j.1 + 1, hlt⟩ : Fin N) = ⟨a, by omega⟩ := Fin.ext (by dsimp; omega)
            exact hnoA (by omega) (heq ▸ hmem)
          · omega
        · omega
      · rfl
    simp [oddNbr, hL, hR]

private lemma purity_and_entropy_of_subset_eq {N : ℕ} (A B : Finset (Fin N)) (k : ℕ)
    (hcard : B.card + k = A.card)
    (heq : ∀ S : Finset (Fin N), pauliSupport (clusterProdString N S) ⊆ A ↔ S ⊆ B) :
    subsystemPurity A (clusterState N) = ((2 : ℝ) ^ k)⁻¹ ∧
      renyiTwoEntropy A (clusterState N) = (k : ℝ) := by
  have hfilt : (Finset.univ.filter fun S : Finset (Fin N) ↦
      pauliSupport (clusterProdString N S) ⊆ A) = B.powerset := by ext S; simp [heq S]
  have hp : subsystemPurity A (clusterState N) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [subsystemPurity_clusterState, hfilt, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
      ← hcard, pow_add, mul_inv, mul_comm (((2 : ℝ) ^ B.card)⁻¹), mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero B.card (by norm_num)), mul_one]
  refine ⟨hp, ?_⟩
  rw [renyiTwoEntropy, hp, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one, neg_neg]

/-- **Exact Contiguous Subsystem Purity & 2-Rényi Entropy Theorem** (Section 4, `main.tex:321`,
Fig. 3): for any chain length $N$ and contiguous interval $A = [a, b]$ ($a \le b < N$),
$0$ cuts give purity $1$ ($S_2 = 0$), $1$ boundary cut gives purity $1/2$ ($S_2 = 1$), a single
bulk qubit ($0 < a = b < N - 1$) gives purity $1/2$ ($S_2 = 1$), and $2$ bulk cuts with
$|A| \ge 2$ give purity $1/4$ ($S_2 = 2$). -/
theorem clusterState_contiguous_purity (N a b : ℕ) (hab : a ≤ b) (hb : b < N) :
    let A : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b)
    (a = 0 ∧ b + 1 = N →
      subsystemPurity A (clusterState N) = 1 ∧ renyiTwoEntropy A (clusterState N) = 0) ∧
    ((a = 0 ∧ b + 1 < N) ∨ (0 < a ∧ b + 1 = N) →
      subsystemPurity A (clusterState N) = 1 / 2 ∧ renyiTwoEntropy A (clusterState N) = 1) ∧
    (0 < a ∧ a = b ∧ b + 1 < N →
      subsystemPurity A (clusterState N) = 1 / 2 ∧ renyiTwoEntropy A (clusterState N) = 1) ∧
    (0 < a ∧ a < b ∧ b + 1 < N →
      subsystemPurity A (clusterState N) = 1 / 4 ∧ renyiTwoEntropy A (clusterState N) = 2) := by
  intro A
  have haA : (⟨a, by omega⟩ : Fin N) ∈ A := by simp [A, hab]
  have hbA : (⟨b, hb⟩ : Fin N) ∈ A := by simp [A, hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨ha0, hbN⟩
    have h := purity_and_entropy_of_subset_eq A A 0 (add_zero _) fun S ↦ by
      rw [pauliSupport_clusterProdString_subset_interval hab hb S]; simp [A, ha0, hbN]
    simpa using h
  · rintro (⟨ha0, hb1⟩ | ⟨ha0, hbN⟩)
    · have h := purity_and_entropy_of_subset_eq A (A.erase ⟨b, hb⟩) 1
        (Finset.card_erase_add_one hbA) fun S ↦ by
        rw [pauliSupport_clusterProdString_subset_interval hab hb S, Finset.subset_erase]
        simp [A, ha0, hb1]
      simpa [one_div] using h
    · have h := purity_and_entropy_of_subset_eq A (A.erase ⟨a, by omega⟩) 1
        (Finset.card_erase_add_one haA) fun S ↦ by
        rw [pauliSupport_clusterProdString_subset_interval hab hb S, Finset.subset_erase]
        simp [A, ha0, hbN]
      simpa [one_div] using h
  · rintro ⟨ha0, habEq, hb1⟩
    have hA_eq : A = {⟨a, by omega⟩} := by
      ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hcard : (∅ : Finset (Fin N)).card + 1 = A.card := by simp [hA_eq]
    have h := purity_and_entropy_of_subset_eq A ∅ 1 hcard fun S ↦ by
      rw [pauliSupport_clusterProdString_subset_interval hab hb S]
      simp only [Finset.subset_empty, ha0, hb1, forall_true_left]
      constructor
      · rintro ⟨hsub, haS, _⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hjA : j ∈ A := hsub hj
        rw [hA_eq, Finset.mem_singleton] at hjA
        exact haS (hjA ▸ hj)
      · rintro rfl; simp
    simpa [one_div] using h
  · rintro ⟨ha0, hab', hb1⟩
    have hne : (⟨b, hb⟩ : Fin N) ≠ ⟨a, by omega⟩ := fun h ↦ by
      simp only [Fin.ext_iff] at h; omega
    have hcard : ((A.erase ⟨a, by omega⟩).erase ⟨b, hb⟩).card + 2 = A.card := by
      have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, hbA⟩)
      have h2 := Finset.card_erase_add_one haA
      omega
    have h := purity_and_entropy_of_subset_eq A ((A.erase ⟨a, by omega⟩).erase ⟨b, hb⟩) 2
      hcard fun S ↦ by
      rw [pauliSupport_clusterProdString_subset_interval hab hb S, Finset.subset_erase,
        Finset.subset_erase]
      simp [A, ha0, hb1, and_assoc]
    simpa [show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num] using h

/-- Concrete 18-qubit experimental corollary (Section 4, `main.tex:310, 321`, Fig. 3):
boundary intervals `{0, 1}` and `{0, 1, 2, 3}` have purity $1/2$ ($S_2 = 1$), while the bulk
interval `{7, 8, 9, 10}` has purity $1/4$ ($S_2 = 2$). -/
theorem clusterState_eighteenQubit_purities :
    let ρ := clusterState 18
    let A₁ : Finset (Fin 18) := {0, 1}
    let A₂ : Finset (Fin 18) := {0, 1, 2, 3}
    let A₃ : Finset (Fin 18) := {7, 8, 9, 10}
    subsystemPurity A₁ ρ = 1 / 2 ∧ renyiTwoEntropy A₁ ρ = 1 ∧
    subsystemPurity A₂ ρ = 1 / 2 ∧ renyiTwoEntropy A₂ ρ = 1 ∧
    subsystemPurity A₃ ρ = 1 / 4 ∧ renyiTwoEntropy A₃ ρ = 2 := by
  intro ρ A₁ A₂ A₃
  have hA₁ : A₁ = Finset.univ.filter (fun j : Fin 18 ↦ 0 ≤ j.1 ∧ j.1 ≤ 1) := by decide
  have hA₂ : A₂ = Finset.univ.filter (fun j : Fin 18 ↦ 0 ≤ j.1 ∧ j.1 ≤ 3) := by decide
  have hA₃ : A₃ = Finset.univ.filter (fun j : Fin 18 ↦ 7 ≤ j.1 ∧ j.1 ≤ 10) := by decide
  have h1 := (clusterState_contiguous_purity 18 0 1 (by omega) (by omega)).2.1
    (Or.inl ⟨rfl, by omega⟩)
  have h2 := (clusterState_contiguous_purity 18 0 3 (by omega) (by omega)).2.1
    (Or.inl ⟨rfl, by omega⟩)
  have h3 := (clusterState_contiguous_purity 18 7 10 (by omega) (by omega)).2.2.2
    ⟨by omega, by omega, by omega⟩
  rw [hA₁, hA₂, hA₃]
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

end Papers.arxiv_2402_17911
