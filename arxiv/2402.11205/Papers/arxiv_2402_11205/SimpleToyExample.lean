module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v1), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11205.SparseAndSelectCircuit

/-!
# Section 5.1: Four-Term Simple Pairing Toy Example (`arXiv:2402.11205v1`)

This module formalizes Section 5.1 (`examples.tex:5-166`) of D. Liu, W. Du, L. Lin, J. P. Vary,
and C. Yang, *"An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian"*
(`arXiv:2402.11205v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_11205.simpleToyTerms`, `Papers.arxiv_2402_11205.simpleToyWeights`,
  `Papers.arxiv_2402_11205.simpleToyHamiltonian`: four-term quasiparticle pairing Hamiltonian
  $\mathcal{H} = a_0^\dagger a_0 + a_0^\dagger a_1 + a_1^\dagger a_0 + a_1^\dagger a_1$ on two
  pair-occupation qubits, its Hermitian symmetry, and its explicit $4 \times 4$ matrix structure
  (vacuum zero row and column, $2 \times 2$ all-ones single-pair block, and doubly occupied
  eigenstate with eigenvalue $2$).
- `Papers.arxiv_2402_11205.simpleToyFermionHamiltonian`,
  `Papers.arxiv_2402_11205.simpleToyFermionHamiltonian_mulVec_single_eq_zero_iff`,
  `Papers.arxiv_2402_11205.simpleToyFermionHamiltonian_pairEmbed_entry`: four-spin-orbital
  fermionic pairing Hamiltonian, vanishing iff no nucleon pair is doubly occupied, and exact
  restriction to `simpleToyHamiltonian` on `pairEmbed`.
- `Papers.arxiv_2402_11205.simpleToyU0`, `Papers.arxiv_2402_11205.simpleToyU1`,
  `Papers.arxiv_2402_11205.simpleToyU2`, `Papers.arxiv_2402_11205.simpleToyU3`,
  `Papers.arxiv_2402_11205.ocGateCircuit_simpleToyTerms`: explicit gate-level blocks $U_0, U_1,
  U_2, U_3$ and sequential factorization of $O_C$.
- `Papers.arxiv_2402_11205.simpleToyU1_slice1_mulVec`–`simpleToyU1_slice4_mulVec`,
  `Papers.arxiv_2402_11205.simpleToyU1_mulVec_udetail`,
  `Papers.arxiv_2402_11205.simpleToyLiteralOC_corrupts_udetail`: slice-by-slice trace of $U_1$
  on $|1\rangle_v |0\rangle_a |1, 0\rangle_\ell |0, 1\rangle_j$ and contrast between literal
  Slice-4 ancilla corruption and the selection-controlled $O_C$ circuit.
- `Papers.arxiv_2402_11205.simpleToyCircuit4`,
  `Papers.arxiv_2402_11205.simpleToyCircuit4_isExactQubitBlockEncoding`,
  `Papers.arxiv_2402_11205.simpleToyCircuit5`,
  `Papers.arxiv_2402_11205.simpleToyCircuit5_isExactQubitBlockEncoding`: exact $(4, 4)$- and
  seven-wire $(4, 5)$-qubit block encodings of `simpleToyHamiltonian`.

## Source correspondence

- `examples.tex:6-15`, `\label{eq:hsimple}` (Eq. (25)): `simpleToyHamiltonian`,
  `simpleToyHamiltonian_eq_sum_hop`, `bitsToNat_fin_two`,
  `natToBits_two_zero`–`natToBits_two_three`,
  `simpleToyFermionHamiltonian_mulVec_single_eq_zero_iff`,
  `simpleToyFermionHamiltonian_pairEmbed_entry`.
- `examples.tex:45-126`, `\label{fig:u01new}`, `\label{fig:u23new}` (Figures 11–12):
  `simpleToyU0`–`simpleToyU3`, `ocGateCircuit_simpleToyTerms`.
- `examples.tex:129-165`, `\label{fig:udetailnew}` (Figure 13):
  `simpleToyU1_slice1_mulVec`–`simpleToyU1_slice4_mulVec`, `simpleToyU1_mulVec_udetail`.

## Formalization notes

In Figures 11–13 (`\label{fig:u01new}`, `\label{fig:u23new}`, `\label{fig:udetailnew}`), the final
open-control CNOT uncomputing the controlling ancilla $a$ in the off-diagonal blocks $U_1$ and
$U_2$ is drawn without selection-register controls on $|l_0, l_1\rangle$. As proved in
`simpleToyLiteralOC_corrupts_udetail`, omitting selection control causes $U_2$'s final CNOT to
re-flip $a$ from $|0\rangle$ to $|1\rangle$ on the valid $l = 1$ branch of input $|0, 1\rangle_j$,
zeroing out the $(|1, 0\rangle, |0, 1\rangle)$ post-selected matrix element; `simpleToyU1` and
`simpleToyU2` include selection control via `uOffGate4`.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Four-Term Simple Pairing Toy Hamiltonian and Fermionic Bridge (`examples.tex:6-15`) -/

/-- Ordered pair-hopping indices `[(0, 0), (0, 1), (1, 0), (1, 1)]` for the four terms
$\mathcal{H}_0 = a_0^\dagger a_0$, $\mathcal{H}_1 = a_0^\dagger a_1$,
$\mathcal{H}_2 = a_1^\dagger a_0$, and $\mathcal{H}_3 = a_1^\dagger a_1$. -/
def simpleToyTerms : Fin 4 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1)]

lemma simpleToyTerms_def : simpleToyTerms = ![(0, 0), (0, 1), (1, 0), (1, 1)] := by rfl

@[simp]
lemma simpleToyTerms_zero : simpleToyTerms 0 = (0, 0) := by rfl

@[simp]
lemma simpleToyTerms_one : simpleToyTerms 1 = (0, 1) := by rfl

@[simp]
lemma simpleToyTerms_two : simpleToyTerms 2 = (1, 0) := by rfl

@[simp]
lemma simpleToyTerms_three : simpleToyTerms 3 = (1, 1) := by rfl

/-- Unit coupling coefficients $v_k = 1$ for all four terms of the simple toy Hamiltonian. -/
def simpleToyWeights : Fin 4 → ℝ :=
  fun _ ↦ 1

lemma simpleToyWeights_def : simpleToyWeights = fun _ ↦ 1 := by rfl

@[simp]
lemma simpleToyWeights_apply (k : Fin 4) : simpleToyWeights k = 1 := by rfl

/-- Binary expansion $l = l_0 + 2 l_1$ on two selection qubits `ℓ : Fin 2 → Bool`. -/
theorem bitsToNat_fin_two (ℓ : Fin 2 → Bool) :
    bitsToNat ℓ = (if ℓ 0 then 1 else 0) + 2 * (if ℓ 1 then 1 else 0) := by
  rw [bitsToNat_def, Fin.sum_univ_two]
  cases ℓ 0 <;> cases ℓ 1 <;> simp

/-- Selection bitstring `[false, false]` (`|0, 0⟩`) encoding term index `l = 0`. -/
theorem natToBits_two_zero : natToBits 2 0 = ![false, false] := by
  ext i; fin_cases i <;> (rw [natToBits_apply]; decide)

/-- Selection bitstring `[true, false]` (`|1, 0⟩`) encoding term index `l = 1`. -/
theorem natToBits_two_one : natToBits 2 1 = ![true, false] := by
  ext i; fin_cases i <;> (rw [natToBits_apply]; decide)

/-- Selection bitstring `[false, true]` (`|0, 1⟩`) encoding term index `l = 2`. -/
theorem natToBits_two_two : natToBits 2 2 = ![false, true] := by
  ext i; fin_cases i <;> (rw [natToBits_apply]; decide)

/-- Selection bitstring `[true, true]` (`|1, 1⟩`) encoding term index `l = 3`. -/
theorem natToBits_two_three : natToBits 2 3 = ![true, true] := by
  ext i; fin_cases i <;> (rw [natToBits_apply]; decide)

private lemma fin_two_zero_eq : (fun _ : Fin 2 ↦ false) = ![false, false] := by
  ext i; fin_cases i <;> rfl

private lemma fin_two_bool_cases (j : Fin 2 → Bool) :
    j = ![false, false] ∨ j = ![true, false] ∨ j = ![false, true] ∨ j = ![true, true] := by
  have hj : j = ![j 0, j 1] := by ext i; fin_cases i <;> rfl
  rw [hj]
  cases j 0 <;> cases j 1 <;> simp

private lemma swap_one_zero_true_false :
    (![true, false] : Fin 2 → Bool) ∘ Equiv.swap (1 : Fin 2) 0 = ![false, true] := by
  ext i; fin_cases i <;> rfl

/-- Four-term quasiparticle pairing toy Hamiltonian
$\mathcal{H} = a_0^\dagger a_0 + a_0^\dagger a_1 + a_1^\dagger a_0 + a_1^\dagger a_1$
on the two-pair seniority-zero occupation space `Fin 2 → Bool`. -/
def simpleToyHamiltonian : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  quasiPairingHamiltonian simpleToyTerms simpleToyWeights

lemma simpleToyHamiltonian_def :
    simpleToyHamiltonian = quasiPairingHamiltonian simpleToyTerms simpleToyWeights := by rfl

/-- Decomposition of `simpleToyHamiltonian` into its four quasiparticle hopping terms
$\mathcal{H}_0 + \mathcal{H}_1 + \mathcal{H}_2 + \mathcal{H}_3$. -/
theorem simpleToyHamiltonian_eq_sum_hop :
    simpleToyHamiltonian =
      quasiHopOp 2 0 0 + quasiHopOp 2 0 1 + quasiHopOp 2 1 0 + quasiHopOp 2 1 1 := by
  rw [simpleToyHamiltonian_def, quasiPairingHamiltonian_def, Fin.sum_univ_four]
  simp [add_assoc]

/-- `simpleToyHamiltonian` is Hermitian on `Fin 2 → Bool`. -/
theorem simpleToyHamiltonian_isHermitian : simpleToyHamiltonian.IsHermitian := by
  rw [Matrix.IsHermitian, simpleToyHamiltonian_eq_sum_hop]
  simp only [Matrix.conjTranspose_add, quasiHopOp_conjTranspose]
  abel

/-- Explicit matrix entries of `simpleToyHamiltonian` across all 16 pairs of two-qubit Fock basis
states `i, j : Fin 2 → Bool`: zero on the vacuum `![false, false]`, the $2 \times 2$ all-ones
block on `{![true, false], ![false, true]}`, and diagonal entry $2$ on `![true, true]`. -/
theorem simpleToyHamiltonian_apply_explicit (i j : Fin 2 → Bool) :
    simpleToyHamiltonian i j =
      if (i = ![true, false] ∨ i = ![false, true]) ∧
          (j = ![true, false] ∨ j = ![false, true]) then 1
      else if i = ![true, true] ∧ j = ![true, true] then 2
      else 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [simpleToyHamiltonian_eq_sum_hop]
  simp only [Matrix.add_apply, quasiHopOp_apply, pqCond_self, pqCond_of_ne h01,
    pqCond_of_ne h01.symm, Equiv.swap_self]
  rcases fin_two_bool_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_two_bool_cases j with rfl | rfl | rfl | rfl <;>
    simp [swap_one_zero_true_false]
  norm_num

/-- Vacuum basis state `![false, false]` is annihilated by `simpleToyHamiltonian` and has
identically zero row and column. -/
theorem simpleToyHamiltonian_vacuum :
    simpleToyHamiltonian *ᵥ Pi.single ![false, false] 1 = 0 ∧
      (∀ i : Fin 2 → Bool,
        simpleToyHamiltonian ![false, false] i = 0 ∧
          simpleToyHamiltonian i ![false, false] = 0) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, simpleToyHamiltonian_apply_explicit,
      Pi.zero_apply]
    rcases fin_two_bool_cases i with rfl | rfl | rfl | rfl <;> simp
  · rw [simpleToyHamiltonian_apply_explicit, simpleToyHamiltonian_apply_explicit]
    rcases fin_two_bool_cases i with rfl | rfl | rfl | rfl <;> simp

/-- On the single-pair subspace `{![true, false], ![false, true]}`, `simpleToyHamiltonian` has
the $2 \times 2$ all-ones matrix block `[[1, 1], [1, 1]]` and maps each single-pair ket to the
equal superposition `|1, 0⟩ + |0, 1⟩`. -/
theorem simpleToyHamiltonian_singlePair_block :
    simpleToyHamiltonian ![true, false] ![true, false] = 1 ∧
      simpleToyHamiltonian ![true, false] ![false, true] = 1 ∧
      simpleToyHamiltonian ![false, true] ![true, false] = 1 ∧
      simpleToyHamiltonian ![false, true] ![false, true] = 1 ∧
      simpleToyHamiltonian *ᵥ Pi.single ![true, false] 1 =
        Pi.single ![true, false] 1 + Pi.single ![false, true] 1 ∧
      simpleToyHamiltonian *ᵥ Pi.single ![false, true] 1 =
        Pi.single ![true, false] 1 + Pi.single ![false, true] 1 := by
  refine ⟨by rw [simpleToyHamiltonian_apply_explicit]; simp,
    by rw [simpleToyHamiltonian_apply_explicit]; simp,
    by rw [simpleToyHamiltonian_apply_explicit]; simp,
    by rw [simpleToyHamiltonian_apply_explicit]; simp, ?_, ?_⟩
  · ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, simpleToyHamiltonian_apply_explicit,
      Pi.add_apply]
    rcases fin_two_bool_cases i with rfl | rfl | rfl | rfl <;> simp
  · ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, simpleToyHamiltonian_apply_explicit,
      Pi.add_apply]
    rcases fin_two_bool_cases i with rfl | rfl | rfl | rfl <;> simp

/-- Doubly occupied basis state `![true, true]` is an eigenstate of `simpleToyHamiltonian` with
eigenvalue $2$ and vanishing off-diagonal entries. -/
theorem simpleToyHamiltonian_doublyOccupied_eigenstate :
    simpleToyHamiltonian *ᵥ Pi.single ![true, true] 1 = (2 : ℂ) • Pi.single ![true, true] 1 ∧
      simpleToyHamiltonian ![true, true] ![true, true] = 2 ∧
      ∀ i : Fin 2 → Bool, i ≠ ![true, true] →
        simpleToyHamiltonian i ![true, true] = 0 ∧ simpleToyHamiltonian ![true, true] i = 0 := by
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, simpleToyHamiltonian_apply_explicit,
      Pi.smul_apply, smul_eq_mul]
    rcases fin_two_bool_cases i with rfl | rfl | rfl | rfl <;> simp
  · rw [simpleToyHamiltonian_apply_explicit]; simp
  · rw [simpleToyHamiltonian_apply_explicit, simpleToyHamiltonian_apply_explicit]
    rcases fin_two_bool_cases i with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact absurd rfl hi

private lemma pairModeEven_two_zero : pairModeEven (0 : Fin 2) = (0 : Fin 4) :=
  Fin.ext (by simp)

private lemma pairModeOdd_two_zero : pairModeOdd (0 : Fin 2) = (1 : Fin 4) :=
  Fin.ext (by simp)

private lemma pairModeEven_two_one : pairModeEven (1 : Fin 2) = (2 : Fin 4) :=
  Fin.ext (by simp)

private lemma pairModeOdd_two_one : pairModeOdd (1 : Fin 2) = (3 : Fin 4) :=
  Fin.ext (by simp)

/-- Four-spin-orbital fermionic pairing Hamiltonian
$\mathcal{H}_{\mathrm{ferm}} = \sum_{p,q \in \{0,1\}} c_{2p}^\dagger c_{2p+1}^\dagger c_{2q+1}
c_{2q}$ on `Fin 4 → Bool`. -/
noncomputable def simpleToyFermionHamiltonian : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
  fermionPairingHamiltonian simpleToyTerms simpleToyWeights

lemma simpleToyFermionHamiltonian_def :
    simpleToyFermionHamiltonian = fermionPairingHamiltonian simpleToyTerms simpleToyWeights := by
  rfl

/-- Expansion of `simpleToyFermionHamiltonian` in terms of paired nucleon creation and annihilation
operators on four spin-orbitals. -/
theorem simpleToyFermionHamiltonian_eq_sum_pair :
    simpleToyFermionHamiltonian =
      pairCreate 2 0 * pairAnnihilate 2 0 + pairCreate 2 0 * pairAnnihilate 2 1 +
        pairCreate 2 1 * pairAnnihilate 2 0 + pairCreate 2 1 * pairAnnihilate 2 1 := by
  rw [simpleToyFermionHamiltonian_def, fermionPairingHamiltonian_def, Fin.sum_univ_four]
  simp [add_assoc]

/-- `simpleToyFermionHamiltonian` is Hermitian on the four-spin-orbital Fock space. -/
theorem simpleToyFermionHamiltonian_isHermitian : simpleToyFermionHamiltonian.IsHermitian := by
  rw [Matrix.IsHermitian, simpleToyFermionHamiltonian_eq_sum_pair,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    pairCreate_conjTranspose, pairCreate_conjTranspose,
    pairAnnihilate_conjTranspose, pairAnnihilate_conjTranspose]
  abel

/-- On the four-spin-orbital Fock space `Fin 4 → Bool`, a computational basis ket `|J⟩` is
annihilated by `simpleToyFermionHamiltonian` if and only if neither nucleon pair `(0, 1)` nor
`(2, 3)` is doubly occupied. -/
theorem simpleToyFermionHamiltonian_mulVec_single_eq_zero_iff (J : Fin 4 → Bool) :
    simpleToyFermionHamiltonian *ᵥ Pi.single J 1 = 0 ↔
      ¬(J 0 = true ∧ J 1 = true) ∧ ¬(J 2 = true ∧ J 3 = true) := by
  constructor
  · intro hzero
    have hdiag : simpleToyFermionHamiltonian J J = 0 := by
      have hJ := congrFun hzero J
      rwa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hJ
    rw [simpleToyFermionHamiltonian_def, fermionPairingHamiltonian_apply,
      Fin.sum_univ_four] at hdiag
    simp only [simpleToyWeights_apply, Complex.ofReal_one, one_mul,
      simpleToyTerms_zero, simpleToyTerms_one, simpleToyTerms_two, simpleToyTerms_three,
      pairModeEven_two_zero, pairModeOdd_two_zero, pairModeEven_two_one, pairModeOdd_two_one,
      Equiv.swap_self, true_or] at hdiag
    have hoff01 : ¬((J 2 = true ∧ J 3 = true) ∧
        ((0 : Fin 2) = 1 ∨ (J 0 = false ∧ J 1 = false)) ∧
        J = (J ∘ Equiv.swap (1 : Fin 4) 3 ∘ Equiv.swap (0 : Fin 4) 2)) := by
      rintro ⟨⟨hj2, _⟩, h1 | ⟨hj0, _⟩, heq⟩
      · exact absurd h1 (by decide)
      · have h0 := congrFun heq 0
        simp only [Function.comp_apply,
          show Equiv.swap (0 : Fin 4) 2 0 = 2 from rfl,
          show Equiv.swap (1 : Fin 4) 3 2 = 2 from rfl, hj0, hj2] at h0
        cases h0
    have hoff10 : ¬((J 0 = true ∧ J 1 = true) ∧
        ((1 : Fin 2) = 0 ∨ (J 2 = false ∧ J 3 = false)) ∧
        J = (J ∘ Equiv.swap (3 : Fin 4) 1 ∘ Equiv.swap (2 : Fin 4) 0)) := by
      rintro ⟨⟨hj0, _⟩, h1 | ⟨hj2, _⟩, heq⟩
      · exact absurd h1 (by decide)
      · have h2 := congrFun heq 2
        simp only [Function.comp_apply,
          show Equiv.swap (2 : Fin 4) 0 2 = 0 from rfl,
          show Equiv.swap (3 : Fin 4) 1 0 = 0 from rfl, hj0, hj2] at h2
        cases h2
    simp only [hoff01, hoff10, ↓reduceIte, add_zero] at hdiag
    by_cases hp0 : J 0 = true ∧ J 1 = true <;> by_cases hp1 : J 2 = true ∧ J 3 = true <;>
      simp_all
  · rintro ⟨hp0, hp1⟩
    rw [simpleToyFermionHamiltonian_eq_sum_pair, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, pairCreate_mul_pairAnnihilate_mulVec_single,
      pairCreate_mul_pairAnnihilate_mulVec_single, pairCreate_mul_pairAnnihilate_mulVec_single,
      pairCreate_mul_pairAnnihilate_mulVec_single]
    simp [pairModeEven_two_zero, pairModeOdd_two_zero, pairModeEven_two_one, pairModeOdd_two_one,
      hp0, hp1]

/-- Any four-spin-orbital basis ket `|J⟩` with no doubly occupied nucleon pair (including all
single-nucleon states and all four broken-pair two-nucleon states `|1010⟩, |1001⟩, |0110⟩, |0101⟩`)
vanishes under `simpleToyFermionHamiltonian`. -/
theorem simpleToyFermionHamiltonian_mulVec_eq_zero_of_no_pair (J : Fin 4 → Bool)
    (h0 : ¬(J 0 = true ∧ J 1 = true)) (h1 : ¬(J 2 = true ∧ J 3 = true)) :
    simpleToyFermionHamiltonian *ᵥ Pi.single J 1 = 0 :=
  (simpleToyFermionHamiltonian_mulVec_single_eq_zero_iff J).mpr ⟨h0, h1⟩

/-- Explicit vanishing of `simpleToyFermionHamiltonian` on all four broken-pair two-nucleon Fock
states `|1010⟩, |1001⟩, |0110⟩, |0101⟩`. -/
theorem simpleToyFermionHamiltonian_brokenPair_twoNucleon :
    simpleToyFermionHamiltonian *ᵥ Pi.single ![true, false, true, false] 1 = 0 ∧
      simpleToyFermionHamiltonian *ᵥ Pi.single ![true, false, false, true] 1 = 0 ∧
      simpleToyFermionHamiltonian *ᵥ Pi.single ![false, true, true, false] 1 = 0 ∧
      simpleToyFermionHamiltonian *ᵥ Pi.single ![false, true, false, true] 1 = 0 :=
  ⟨simpleToyFermionHamiltonian_mulVec_eq_zero_of_no_pair _ (by decide) (by decide),
    simpleToyFermionHamiltonian_mulVec_eq_zero_of_no_pair _ (by decide) (by decide),
    simpleToyFermionHamiltonian_mulVec_eq_zero_of_no_pair _ (by decide) (by decide),
    simpleToyFermionHamiltonian_mulVec_eq_zero_of_no_pair _ (by decide) (by decide)⟩

/-- Exact agreement of `simpleToyFermionHamiltonian` on embedded seniority-zero pair basis states
`pairEmbed i, pairEmbed j` with `simpleToyHamiltonian`. -/
theorem simpleToyFermionHamiltonian_pairEmbed_entry (i j : Fin 2 → Bool) :
    simpleToyFermionHamiltonian (pairEmbed i) (pairEmbed j) = simpleToyHamiltonian i j :=
  fermionPairingHamiltonian_pairEmbed_entry simpleToyTerms simpleToyWeights i j

/-- Seniority-zero subspace invariance: `simpleToyFermionHamiltonian` maps every embedded pair
basis ket `|pairEmbed j⟩` into the span of `pairEmbed` with coefficients given by
`simpleToyHamiltonian`. -/
theorem simpleToyFermionHamiltonian_mulVec_pairEmbed (j : Fin 2 → Bool) :
    simpleToyFermionHamiltonian *ᵥ Pi.single (pairEmbed j) 1 =
      ∑ i : Fin 2 → Bool, simpleToyHamiltonian i j • Pi.single (pairEmbed i) 1 := by
  rw [simpleToyFermionHamiltonian_def, fermionPairingHamiltonian_def, Matrix.sum_mulVec,
    simpleToyHamiltonian_def, quasiPairingHamiltonian_def]
  simp_rw [Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, pairCreate_mul_pairAnnihilate_pairEmbed]
  simp only [simpleToyWeights_apply, Complex.ofReal_one, one_smul, quasiHopOp_apply]
  by_cases hpq : pqCond (simpleToyTerms k).1 (simpleToyTerms k).2 j
  · simp only [hpq, ↓reduceIte, true_and]
    rw [Finset.sum_eq_single (j ∘ Equiv.swap (simpleToyTerms k).1 (simpleToyTerms k).2)
      (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp
  · simp [hpq]

/-! ### 2. Explicit $U_0, U_1, U_2, U_3$ Circuit Blocks (`examples.tex:45-126`, Figures 11–12) -/

/-- Gate-level block $U_0$ for $\mathcal{H}_0 = a_0^\dagger a_0$ at selection label
`ℓ₀ = ![false, false]` (`l = 0`, Figure 11 left). -/
def simpleToyU0 : Matrix (OCReg 2 2) (OCReg 2 2) ℂ :=
  uBlock 2 2 ![false, false] 0 0

/-- Gate-level block $U_1$ for $\mathcal{H}_1 = a_0^\dagger a_1$ at selection label
`ℓ₀ = ![true, false]` (`l = 1`, Figure 11 right with selection control on Slice 4). -/
def simpleToyU1 : Matrix (OCReg 2 2) (OCReg 2 2) ℂ :=
  uBlock 2 2 ![true, false] 0 1

/-- Gate-level block $U_2$ for $\mathcal{H}_2 = a_1^\dagger a_0$ at selection label
`ℓ₀ = ![false, true]` (`l = 2`, Figure 12 right with selection control on Slice 4). -/
def simpleToyU2 : Matrix (OCReg 2 2) (OCReg 2 2) ℂ :=
  uBlock 2 2 ![false, true] 1 0

/-- Gate-level block $U_3$ for $\mathcal{H}_3 = a_1^\dagger a_1$ at selection label
`ℓ₀ = ![true, true]` (`l = 3`, Figure 12 left). -/
def simpleToyU3 : Matrix (OCReg 2 2) (OCReg 2 2) ℂ :=
  uBlock 2 2 ![true, true] 1 1

lemma simpleToyU0_def : simpleToyU0 = uBlock 2 2 ![false, false] 0 0 := by rfl
lemma simpleToyU1_def : simpleToyU1 = uBlock 2 2 ![true, false] 0 1 := by rfl
lemma simpleToyU2_def : simpleToyU2 = uBlock 2 2 ![false, true] 1 0 := by rfl
lemma simpleToyU3_def : simpleToyU3 = uBlock 2 2 ![true, true] 1 1 := by rfl

/-- Diagonal / off-diagonal gate-template identifications of `simpleToyU0`–`simpleToyU3`. -/
theorem simpleToyU_gate_templates :
    simpleToyU0 = uBlockDiag 2 2 ![false, false] 0 ∧
      simpleToyU1 = uBlockOffDiag 2 2 ![true, false] 0 1 ∧
      simpleToyU2 = uBlockOffDiag 2 2 ![false, true] 1 0 ∧
      simpleToyU3 = uBlockDiag 2 2 ![true, true] 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  exact ⟨by rw [simpleToyU0_def, uBlock_def]; simp,
    by rw [simpleToyU1_def, uBlock_def]; simp [h01],
    by rw [simpleToyU2_def, uBlock_def]; simp [h01.symm],
    by rw [simpleToyU3_def, uBlock_def]; simp⟩

/-- Unitarity of each of the four building blocks `simpleToyU0`–`simpleToyU3`. -/
theorem simpleToyU_mem_unitaryGroup :
    simpleToyU0 ∈ Matrix.unitaryGroup (OCReg 2 2) ℂ ∧
      simpleToyU1 ∈ Matrix.unitaryGroup (OCReg 2 2) ℂ ∧
      simpleToyU2 ∈ Matrix.unitaryGroup (OCReg 2 2) ℂ ∧
      simpleToyU3 ∈ Matrix.unitaryGroup (OCReg 2 2) ℂ :=
  ⟨uBlock_mem_unitaryGroup 2 2 _ _ _, uBlock_mem_unitaryGroup 2 2 _ _ _,
    uBlock_mem_unitaryGroup 2 2 _ _ _, uBlock_mem_unitaryGroup 2 2 _ _ _⟩

/-- Sequential gate-level decomposition of `ocGateCircuit 2 2 simpleToyTerms` into
$U_3 U_2 U_1 U_0 (X_v \otimes I)$. -/
theorem ocGateCircuit_simpleToyTerms :
    ocGateCircuit 2 2 simpleToyTerms =
      simpleToyU3 * simpleToyU2 * simpleToyU1 * simpleToyU0 * pauliXVal 2 2 := by
  rw [ocGateCircuit_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    natToBits_two_zero, natToBits_two_one, natToBits_two_two, natToBits_two_three,
    simpleToyTerms_zero, simpleToyTerms_one, simpleToyTerms_two, simpleToyTerms_three,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
    List.prod_nil, mul_one, mul_assoc, simpleToyU0_def, simpleToyU1_def, simpleToyU2_def,
    simpleToyU3_def]

/-! ### 3. Slice-by-Slice Trace of $U_1$ (`examples.tex:129-165`, Figure 13) -/

/-- Fermionic pair-creation verification for the Figure 13 input ket $|j\rangle = a_1^\dagger
|\mathrm{vac}\rangle$, corresponding to pair-occupation bitstring `![false, true]`. -/
theorem pairCreate_one_mulVec_vac :
    pairCreate 2 1 *ᵥ Pi.single (fun _ : Fin 4 ↦ false) 1 =
      Pi.single (pairEmbed ![false, true]) 1 := by
  have h := pairCreate_list_prod_mulVec_vac (n := 2) [1] ![false, true] (by simp)
    (fun p ↦ by fin_cases p <;> simp)
  simpa using h

/-- **Slice 1 of Figure 13**: `uOffGate1 2 2 ![true, false] 0 1` flips controlling ancilla `a`
from `false` (`|0⟩`) to `true` (`|1⟩`) on `(true, false, ![true, false], ![false, true])`. -/
theorem simpleToyU1_slice1_mulVec :
    uOffGate1 2 2 ![true, false] 0 1 *ᵥ
        Pi.single (true, false, ![true, false], ![false, true]) 1 =
      Pi.single (true, true, ![true, false], ![false, true]) 1 := by
  rw [uOffGate1_mulVec_single]
  simp

/-- When any of the multi-control conditions of Slice 1 fails, `uOffGate1 2 2 ![true, false] 0 1`
acts as the identity on `|(v, a, ℓ, j)⟩`. -/
theorem simpleToyU1_slice1_inactive (v a : Bool) (ℓ j : Fin 2 → Bool)
    (h : ¬(v = true ∧ ℓ = ![true, false] ∧ j 0 = false ∧ j 1 = true)) :
    uOffGate1 2 2 ![true, false] 0 1 *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (v, a, ℓ, j) 1 := by
  rw [uOffGate1_mulVec_single]
  simp [h]

/-- **Slice 2 of Figure 13**: controlled-SWAP `uOffGate2 2 2 0 1` exchanges Fock qubits `0` and
`1`, mapping `![false, true]` (`|0, 1⟩`) to `![true, false]` (`|1, 0⟩`). -/
theorem simpleToyU1_slice2_mulVec :
    uOffGate2 2 2 0 1 *ᵥ Pi.single (true, true, ![true, false], ![false, true]) 1 =
      Pi.single (true, true, ![true, false], ![true, false]) 1 := by
  rw [uOffGate2_mulVec_single]
  simp

/-- **Slice 3 of Figure 13**: CNOT `uOffGate3 2 2` flips validation qubit `v` from `true` (`|1⟩`)
to `false` (`|0⟩`) to record a valid transition. -/
theorem simpleToyU1_slice3_mulVec :
    uOffGate3 2 2 *ᵥ Pi.single (true, true, ![true, false], ![true, false]) 1 =
      Pi.single (false, true, ![true, false], ![true, false]) 1 := by
  rw [uOffGate3_mulVec_single]
  simp

/-- **Slice 4 of Figure 13**: selection-controlled open-control CNOT
`uOffGate4 2 2 ![true, false]` uncomputes controlling ancilla `a` from `true` (`|1⟩`) back to
`false` (`|0⟩`). -/
theorem simpleToyU1_slice4_mulVec :
    uOffGate4 2 2 ![true, false] *ᵥ
        Pi.single (false, true, ![true, false], ![true, false]) 1 =
      Pi.single (false, false, ![true, false], ![true, false]) 1 := by
  rw [uOffGate4_mulVec_single]
  simp

/-- **Composite Figure 13 action**: `simpleToyU1` maps
`|1⟩_v |0⟩_a |1, 0⟩_ℓ |0, 1⟩_j` to `|0⟩_v |0⟩_a |1, 0⟩_ℓ |1, 0⟩_j`. -/
theorem simpleToyU1_mulVec_udetail :
    simpleToyU1 *ᵥ Pi.single (true, false, ![true, false], ![false, true]) 1 =
      Pi.single (false, false, ![true, false], ![true, false]) 1 := by
  rw [simpleToyU_gate_templates.2.1, uBlockOffDiag_def, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, simpleToyU1_slice1_mulVec,
    simpleToyU1_slice2_mulVec, simpleToyU1_slice3_mulVec, simpleToyU1_slice4_mulVec]

/-- Literal Figures 11–12 $O_C$ circuit assembled with `uBlockLiteral` (omitting selection control
$C_\ell$ on Slice 4 of $U_1$ and $U_2$). -/
def simpleToyLiteralOC : Matrix (OCReg 2 2) (OCReg 2 2) ℂ :=
  uBlockLiteral 2 2 ![true, true] 1 1 *
    uBlockLiteral 2 2 ![false, true] 1 0 *
    uBlockLiteral 2 2 ![true, false] 0 1 *
    uBlockLiteral 2 2 ![false, false] 0 0 *
    pauliXVal 2 2

lemma simpleToyLiteralOC_def :
    simpleToyLiteralOC =
      uBlockLiteral 2 2 ![true, true] 1 1 *
        uBlockLiteral 2 2 ![false, true] 1 0 *
        uBlockLiteral 2 2 ![true, false] 0 1 *
        uBlockLiteral 2 2 ![false, false] 0 0 *
        pauliXVal 2 2 := by rfl

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ ℓ : Fin 2 → Bool, f ℓ) =
      f ![false, false] + f ![true, false] + f ![false, true] + f ![true, true] := by
  rw [← (bitsFinEquiv 2).symm.sum_comp]
  change (∑ i : Fin 4, f ((bitsFinEquiv 2).symm i)) = _
  rw [Fin.sum_univ_four]
  simp only [bitsFinEquiv_symm_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl,
    natToBits_two_zero, natToBits_two_one, natToBits_two_two, natToBits_two_three]

private lemma simpleToyLiteralOC_mulVec_pair1 (ℓ : Fin 2 → Bool) :
    simpleToyLiteralOC *ᵥ Pi.single (false, false, ℓ, ![false, true]) 1 =
      if ℓ = ![true, false] then Pi.single (false, true, ![true, false], ![true, false]) 1
      else if ℓ = ![true, true] then Pi.single (false, false, ![true, true], ![false, true]) 1
      else Pi.single (true, false, ℓ, ![false, true]) 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [simpleToyLiteralOC_def]
  simp only [uBlockLiteral_def, h01, h01.symm, ↓reduceIte, uBlockOffDiagLiteral_def,
    ← Matrix.mulVec_mulVec, pauliXVal_mulVec_single, uBlockDiag_mulVec_single,
    uOffGate1_mulVec_single, uOffGate2_mulVec_single, uOffGate3_mulVec_single,
    uOffGate4Literal_mulVec_single]
  rcases fin_two_bool_cases ℓ with rfl | rfl | rfl | rfl <;> simp

/-- Genuine-carrier counterexample to literal Slice 4 in Figures 11–12: on input `|0, 1⟩_j` at
selection branch `ℓ = ![true, false]` (`l = 1`), `uBlockLiteral` for $U_1$ outputs
`(false, false, ![true, false], ![true, false])`, after which $U_2$'s `uOffGate4Literal` corrupts
controlling ancilla `a` back to `true`, causing the post-selected `(![true, false], ![false, true])`
amplitude of `simpleToyLiteralOC` to vanish (`0 ≠ 1`). -/
theorem simpleToyLiteralOC_corrupts_udetail :
    uBlockLiteral 2 2 ![true, false] 0 1 *ᵥ
        Pi.single (true, false, ![true, false], ![false, true]) 1 =
      Pi.single (false, false, ![true, false], ![true, false]) 1 ∧
    uBlockLiteral 2 2 ![false, true] 1 0 *ᵥ
        (uBlockLiteral 2 2 ![true, false] 0 1 *ᵥ
          Pi.single (true, false, ![true, false], ![false, true]) 1) =
      Pi.single (false, true, ![true, false], ![true, false]) 1 ∧
    simpleToyLiteralOC *ᵥ Pi.single (false, false, ![true, false], ![false, true]) 1 =
      Pi.single (false, true, ![true, false], ![true, false]) 1 ∧
    (4 : ℂ) * (diffusionSel 2 2 * simpleToyLiteralOC * diffusionSel 2 2)
        (false, false, ![false, false], ![true, false])
        (false, false, ![false, false], ![false, true]) = 0 ∧
    simpleToyHamiltonian ![true, false] ![false, true] = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hu1 : uBlockLiteral 2 2 ![true, false] 0 1 *ᵥ
      Pi.single (true, false, ![true, false], ![false, true]) 1 =
      Pi.single (false, false, ![true, false], ![true, false]) 1 := by
    rw [uBlockLiteral_def]; simp only [h01, ↓reduceIte]
    rw [uBlockOffDiagLiteral_mulVec_true_false 2 2 _ h01]
    simp [pqCond_of_ne h01]
  have hu2 : uBlockLiteral 2 2 ![false, true] 1 0 *ᵥ
      Pi.single (false, false, ![true, false], ![true, false]) 1 =
      Pi.single (false, true, ![true, false], ![true, false]) 1 := by
    rw [uBlockLiteral_def]; simp only [h01.symm, ↓reduceIte]
    rw [uBlockOffDiagLiteral_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, uOffGate1_mulVec_single, uOffGate2_mulVec_single,
      uOffGate3_mulVec_single, uOffGate4Literal_mulVec_single]
    simp
  refine ⟨hu1, by rw [hu1, hu2], by rw [simpleToyLiteralOC_mulVec_pair1]; simp, ?_,
    simpleToyHamiltonian_singlePair_block.2.1⟩
  have hbra : star (diffusionSel 2 2 *ᵥ Pi.single (false, false, ![false, false], ![true, false]) 1)
      = diffusionSel 2 2 (false, false, ![false, false], ![true, false]) := by
    ext s
    rw [Pi.star_apply, Matrix.mulVec_single_one, Matrix.col_apply, ← Matrix.conjTranspose_apply,
      (diffusionSel_isHermitian 2 2).eq]
  have hentry : (diffusionSel 2 2 * simpleToyLiteralOC * diffusionSel 2 2)
      (false, false, ![false, false], ![true, false])
      (false, false, ![false, false], ![false, true]) =
      star (diffusionSel 2 2 *ᵥ Pi.single (false, false, ![false, false], ![true, false]) 1) ⬝ᵥ
        (simpleToyLiteralOC *ᵥ
          (diffusionSel 2 2 *ᵥ Pi.single (false, false, ![false, false], ![false, true]) 1)) := by
    rw [hbra, Matrix.mul_assoc,
      ← Matrix.col_apply (diffusionSel 2 2 * (simpleToyLiteralOC * diffusionSel 2 2)),
      ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  rw [hentry, ← fin_two_zero_eq, diffusionSel_mulVec_zero, diffusionSel_mulVec_zero,
    Matrix.mulVec_smul, sum_fin_two_bool, sum_fin_two_bool,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
  simp only [simpleToyLiteralOC_mulVec_pair1]
  have hne_ket : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h; have h0 := congrFun h 0; simp at h0
  have hne_13 : (![true, false] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; have h1 := congrFun h 1; simp at h1
  have hne_01 : (![false, false] : Fin 2 → Bool) ≠ ![true, false] := by
    intro h; have h0 := congrFun h 0; simp at h0
  have hne_03 : (![false, false] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; have h0 := congrFun h 0; simp at h0
  have hne_23 : (![false, true] : Fin 2 → Bool) ≠ ![true, true] := by
    intro h; have h0 := congrFun h 0; simp at h0
  simp only [hne_01, hne_03, hne_ket.symm, hne_23, hne_13.symm, ↓reduceIte,
    dotProduct_smul, dotProduct_add, dotProduct_single_one, Pi.star_apply,
    Pi.smul_apply, Pi.add_apply, Pi.single_apply]
  simp [Prod.ext_iff, hne_ket]

/-- Repaired sequential action: `simpleToyU2` leaves the valid `ℓ = ![true, false]` output of
`simpleToyU1` completely intact, and `ocGateCircuit 2 2 simpleToyTerms` implements the exact
quasiparticle validity and bit-swap specification across all four selection labels `ℓ` and all
four Fock basis states `j : Fin 2 → Bool`. -/
theorem ocGateCircuit_simpleToyTerms_mulVec_all_basis :
    simpleToyU2 *ᵥ
        (simpleToyU1 *ᵥ Pi.single (true, false, ![true, false], ![false, true]) 1) =
      Pi.single (false, false, ![true, false], ![true, false]) 1 ∧
    ∀ (ℓ j : Fin 2 → Bool),
      ocGateCircuit 2 2 simpleToyTerms *ᵥ Pi.single (false, false, ℓ, j) 1 =
        let t := simpleToyTerms (bitsFinEquiv 2 ℓ)
        if pqCond t.1 t.2 j then
          Pi.single (false, false, ℓ, j ∘ Equiv.swap t.1 t.2) 1
        else
          Pi.single (true, false, ℓ, j) 1 := by
  have hne : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h; have h0 := congrFun h 0; simp at h0
  refine ⟨by rw [simpleToyU1_mulVec_udetail, simpleToyU2_def, uBlock_mulVec_ne_false 2 2 hne],
    fun ℓ j ↦ ?_⟩
  rw [ocGateCircuit_mulVec_zero 2 2 (by norm_num) simpleToyTerms ℓ j]
  have hlt : bitsToNat ℓ < 4 := bitsToNat_lt ℓ
  simp only [hlt, ↓reduceDIte]
  have hfin : (⟨bitsToNat ℓ, hlt⟩ : Fin 4) = bitsFinEquiv 2 ℓ :=
    Fin.ext (bitsFinEquiv_apply 2 ℓ).symm
  rw [hfin]

/-! ### 4. Exact Block-Encoding Theorems for `simpleToyHamiltonian` -/

/-- Register equivalence flattening `OCReg m n` (`Bool × Bool × (Fin m → Bool) × (Fin n → Bool)`)
into `((Fin (m + 2) → Bool) × (Fin n → Bool))` by prepending `v` and `a` to `ℓ`. -/
def ocRegAncillaEquiv (m n : ℕ) :
    OCReg m n ≃ ((Fin (m + 2) → Bool) × (Fin n → Bool)) :=
  (Equiv.prodCongr (Equiv.refl Bool) (sparseAncillaEquiv m n)).trans
    (sparseAncillaEquiv (m + 1) n)

@[simp]
lemma ocRegAncillaEquiv_apply (m n : ℕ) (v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    ocRegAncillaEquiv m n (v, a, ℓ, j) = (Fin.cons v (Fin.cons a ℓ), j) := by
  simp [ocRegAncillaEquiv]

@[simp]
lemma ocRegAncillaEquiv_symm_zero (m n : ℕ) (j : Fin n → Bool) :
    (ocRegAncillaEquiv m n).symm (fun _ : Fin (m + 2) ↦ false, j) =
      (false, false, fun _ : Fin m ↦ false, j) := by
  simp [ocRegAncillaEquiv]

/-- Explicit correspondence `(false, false, ![false, false], j) ↔ (fun _ ↦ false, j)` under
`ocRegAncillaEquiv 2 2`. -/
theorem ocRegAncillaEquiv_two_zero (j : Fin 2 → Bool) :
    ocRegAncillaEquiv 2 2 (false, false, ![false, false], j) = (fun _ : Fin 4 ↦ false, j) ∧
      (ocRegAncillaEquiv 2 2).symm (fun _ : Fin 4 ↦ false, j) =
        (false, false, ![false, false], j) := by
  refine ⟨?_, by rw [ocRegAncillaEquiv_symm_zero, fin_two_zero_eq]⟩
  rw [ocRegAncillaEquiv_apply, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  ext i; fin_cases i <;> rfl

/-- Six-qubit (`4` ancilla + `2` system) block-encoding unitary
$(D_s \otimes I) O_C (D_s \otimes I)$ for `simpleToyHamiltonian`, reindexed along
`ocRegAncillaEquiv 2 2`. -/
noncomputable def simpleToyCircuit4 :
    Matrix ((Fin 4 → Bool) × (Fin 2 → Bool)) ((Fin 4 → Bool) × (Fin 2 → Bool)) ℂ :=
  (diffusionSel 2 2 * ocGateCircuit 2 2 simpleToyTerms * diffusionSel 2 2).reindex
    (ocRegAncillaEquiv 2 2) (ocRegAncillaEquiv 2 2)

lemma simpleToyCircuit4_def :
    simpleToyCircuit4 =
      (diffusionSel 2 2 * ocGateCircuit 2 2 simpleToyTerms * diffusionSel 2 2).reindex
        (ocRegAncillaEquiv 2 2) (ocRegAncillaEquiv 2 2) := by rfl

/-- `simpleToyCircuit4` is a six-qubit unitary matrix. -/
theorem simpleToyCircuit4_mem_unitaryGroup :
    simpleToyCircuit4 ∈ Matrix.unitaryGroup ((Fin 4 → Bool) × (Fin 2 → Bool)) ℂ := by
  rw [simpleToyCircuit4_def, reindex_mem_unitaryGroup_iff]
  exact mul_mem (mul_mem (diffusionSel_mem_unitaryGroup 2 2)
    (ocGateCircuit_mem_unitaryGroup 2 2 simpleToyTerms)) (diffusionSel_mem_unitaryGroup 2 2)

/-- Post-selected `|0^4⟩`-ancilla block entries of `simpleToyCircuit4` equal
$\frac{1}{4} \mathcal{H}_{i, j}$. -/
theorem simpleToyCircuit4_zero_entry (i j : Fin 2 → Bool) :
    simpleToyCircuit4 (fun _ : Fin 4 ↦ false, i) (fun _ : Fin 4 ↦ false, j) =
      (4 : ℂ)⁻¹ * simpleToyHamiltonian i j := by
  rw [simpleToyCircuit4_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    ocRegAncillaEquiv_symm_zero, ocRegAncillaEquiv_symm_zero,
    diffusionSel_mul_ocGateCircuit_mul_diffusionSel_entry 2 2 (by norm_num) simpleToyTerms i j,
    simpleToyHamiltonian_def, quasiPairingHamiltonian_apply]
  norm_num [simpleToyWeights_apply]

/-- **Exact `(4, 4)`-qubit block-encoding theorem for `simpleToyHamiltonian`**:
`simpleToyCircuit4` is an exact `(4, 4)`-qubit block encoding (`α = 4`, `m_anc = 4`, `n = 2`)
of the four-term pairing Hamiltonian `simpleToyHamiltonian`. -/
theorem simpleToyCircuit4_isExactQubitBlockEncoding :
    IsExactQubitBlockEncoding 4 2 4 simpleToyCircuit4 simpleToyHamiltonian := by
  rw [isExactQubitBlockEncoding_iff]
  refine ⟨by norm_num, simpleToyCircuit4_mem_unitaryGroup, ?_⟩
  ext i j
  rw [Matrix.smul_apply, topLeftBlock_apply, simpleToyCircuit4_zero_entry, smul_eq_mul]
  norm_num
  ring

/-- Scale-1 corollary: `simpleToyCircuit4` is an exact `(1, 4)`-qubit block encoding of
$\frac{1}{4} \mathcal{H}$. -/
theorem simpleToyCircuit4_isExactQubitBlockEncoding_scaled :
    IsExactQubitBlockEncoding 4 2 1 simpleToyCircuit4
      (((4 : ℝ)⁻¹ : ℂ) • simpleToyHamiltonian) := by
  rw [isExactQubitBlockEncoding_iff]
  refine ⟨by norm_num, simpleToyCircuit4_mem_unitaryGroup, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, topLeftBlock_apply, simpleToyCircuit4_zero_entry,
    smul_eq_mul, smul_eq_mul]
  norm_num

/-- Permutation inserting the idle rotation wire `r : Bool` at wire 3 of `(v, a, r, ℓ, j)` and
flattening to `((Fin (m + 3) → Bool) × (Fin n → Bool))`. -/
def idleRotAncillaEquiv (m n : ℕ) :
    (Bool × OCReg m n) ≃ ((Fin (m + 3) → Bool) × (Fin n → Bool)) :=
  { toFun := fun ⟨r, v, a, ℓ, j⟩ ↦ (Fin.cons v (Fin.cons a (Fin.cons r ℓ)), j)
    invFun := fun ⟨b, j⟩ ↦ (b 2, b 0, b 1, fun k ↦ b k.succ.succ.succ, j)
    left_inv := fun ⟨r, v, a, ℓ, j⟩ ↦ by rfl
    right_inv := fun ⟨b, j⟩ ↦ by
      ext i
      · refine Fin.cases rfl (fun i₁ ↦ ?_) i
        refine Fin.cases rfl (fun i₂ ↦ ?_) i₁
        exact Fin.cases rfl (fun _ ↦ rfl) i₂
      · rfl }

@[simp]
lemma idleRotAncillaEquiv_apply (m n : ℕ) (r v a : Bool) (ℓ : Fin m → Bool) (j : Fin n → Bool) :
    idleRotAncillaEquiv m n (r, v, a, ℓ, j) = (Fin.cons v (Fin.cons a (Fin.cons r ℓ)), j) := by
  rfl

@[simp]
lemma idleRotAncillaEquiv_symm_zero (m n : ℕ) (j : Fin n → Bool) :
    (idleRotAncillaEquiv m n).symm (fun _ : Fin (m + 3) ↦ false, j) =
      (false, false, false, fun _ : Fin m ↦ false, j) := by rfl

/-- Seven-qubit (`5` ancilla + `2` system) block-encoding circuit tensoring the idle rotation wire
`1 : Matrix Bool Bool ℂ` at wire 3 (`r : Bool`). -/
noncomputable def simpleToyCircuit5 :
    Matrix ((Fin 5 → Bool) × (Fin 2 → Bool)) ((Fin 5 → Bool) × (Fin 2 → Bool)) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ
      (diffusionSel 2 2 * ocGateCircuit 2 2 simpleToyTerms * diffusionSel 2 2)).reindex
    (idleRotAncillaEquiv 2 2) (idleRotAncillaEquiv 2 2)

lemma simpleToyCircuit5_def :
    simpleToyCircuit5 =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (diffusionSel 2 2 * ocGateCircuit 2 2 simpleToyTerms * diffusionSel 2 2)).reindex
        (idleRotAncillaEquiv 2 2) (idleRotAncillaEquiv 2 2) := by rfl

/-- `simpleToyCircuit5` is a seven-qubit unitary matrix. -/
theorem simpleToyCircuit5_mem_unitaryGroup :
    simpleToyCircuit5 ∈ Matrix.unitaryGroup ((Fin 5 → Bool) × (Fin 2 → Bool)) ℂ := by
  rw [simpleToyCircuit5_def, reindex_mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, mul_one]
  have hcore : diffusionSel 2 2 * ocGateCircuit 2 2 simpleToyTerms * diffusionSel 2 2 ∈
      Matrix.unitaryGroup (OCReg 2 2) ℂ :=
    mul_mem (mul_mem (diffusionSel_mem_unitaryGroup 2 2)
      (ocGateCircuit_mem_unitaryGroup 2 2 simpleToyTerms)) (diffusionSel_mem_unitaryGroup 2 2)
  have hmul : (diffusionSel 2 2 * ocGateCircuit 2 2 simpleToyTerms * diffusionSel 2 2) *
      (diffusionSel 2 2 * ocGateCircuit 2 2 simpleToyTerms * diffusionSel 2 2)ᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hcore
  rw [hmul, Matrix.one_kronecker_one]

/-- **Exact seven-wire `(4, 5)`-qubit block-encoding theorem for `simpleToyHamiltonian`**:
including the idle rotation wire yields an exact `(4, 5)`-qubit block encoding (`α = 4`,
`m_anc = 5`, `n = 2`) of `simpleToyHamiltonian`. -/
theorem simpleToyCircuit5_isExactQubitBlockEncoding :
    IsExactQubitBlockEncoding 5 2 4 simpleToyCircuit5 simpleToyHamiltonian := by
  rw [isExactQubitBlockEncoding_iff]
  refine ⟨by norm_num, simpleToyCircuit5_mem_unitaryGroup, ?_⟩
  ext i j
  rw [Matrix.smul_apply, topLeftBlock_apply, simpleToyCircuit5_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, idleRotAncillaEquiv_symm_zero, idleRotAncillaEquiv_symm_zero,
    Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul,
    diffusionSel_mul_ocGateCircuit_mul_diffusionSel_entry 2 2 (by norm_num) simpleToyTerms i j,
    simpleToyHamiltonian_def, quasiPairingHamiltonian_apply, smul_eq_mul]
  norm_num [simpleToyWeights_apply]
  ring

end Papers.arxiv_2402_11205
