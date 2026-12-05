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
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multi-Qubit Pauli Operators, Pauli Basis Expansion, and Sparse Pauli-Lindblad Noise

This module formalizes the $N$-qubit Pauli operator calculus and the sparse Pauli-Lindbladian
noise channel under standard Lean axioms, corresponding to Section 2 (`main.tex:191-194`),
Section 3.2, and Appendix C.2 of Hu et al.,
*Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows*
(`arXiv:2402.17911v2`).

## Main declarations

- `Papers.arxiv_2402_17911.PauliOp`, `Papers.arxiv_2402_17911.PauliString`,
  `Papers.arxiv_2402_17911.pauliMat`, `Papers.arxiv_2402_17911.pauliStringOp`: single-qubit
  and $N$-qubit Pauli operators on `Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ`, built from
  `TauCeti.pauli` and `Matrix.piKronecker`.
- `Papers.arxiv_2402_17911.pauliStringOp_mul_self`,
  `Papers.arxiv_2402_17911.pauliStringOp_conjTranspose`,
  `Papers.arxiv_2402_17911.pauliStringOp_mem_unitaryGroup`,
  `Papers.arxiv_2402_17911.trace_pauliStringOp`,
  `Papers.arxiv_2402_17911.trace_pauliStringOp_mul`,
  `Papers.arxiv_2402_17911.pauliStringOp_comm_or_anticomm`,
  `Papers.arxiv_2402_17911.pauli_basis_expansion`: involution, Hermiticity, unitarity,
  Hilbert-Schmidt orthogonality, commutation/anticommutation dichotomy, and completeness in the
  $N$-qubit matrix algebra.
- `Papers.arxiv_2402_17911.pauliLindblad`,
  `Papers.arxiv_2402_17911.pauliLindblad_apply_pauliStringOp`,
  `Papers.arxiv_2402_17911.exp_pauliLindblad_apply_pauliStringOp`,
  `Papers.arxiv_2402_17911.exp_pauliLindblad_selfAdjoint`,
  `Papers.arxiv_2402_17911.exp_pauliLindblad_one`,
  `Papers.arxiv_2402_17911.trace_exp_pauliLindblad`,
  `Papers.arxiv_2402_17911.exp_singleQubitPauliLindblad_apply`: exact eigen-action,
  Hilbert-Schmidt self-adjointness, unitality, and trace preservation of a sparse Pauli-Lindbladian
  $\mathcal{L}(\rho) = \sum_k \lambda_k (P_k \rho P_k - \rho)$ and its exponential channel
  $e^{\mathcal{L}}[P] = \exp(-2 \sum_{[P_k, P] \neq 0} \lambda_k) P$.
- `Papers.arxiv_2402_17911.eq6_missing_factor_two_counterexample`: concrete $N = 1$ witness
  confirming the factor of $2$ in the exponent of $e^{\mathcal{L}}[P]$ (`main.tex:270, 718`).

## Source correspondence

- Section 2 (`main.tex:191-194`): `pauliStringOp`, `trace_pauliStringOp_mul`,
  `pauli_basis_expansion`.
- Section 3.2 (`\label{sec:noise}`, `main.tex:268-272`): `pauliLindblad`,
  `pauliLindblad_apply_pauliStringOp`, `exp_pauliLindblad_apply_pauliStringOp`.
- Appendix C.2 (`\label{app:tensor-network}`, `main.tex:716-719`):
  `exp_singleQubitPauliLindblad_apply`.

## Formalization notes

- Section 3.2 (`\label{sec:noise}`, `main.tex:270`) writes
  $e^{\mathcal{L}}[P] = \exp(-\sum_{k; [P_k, P] \neq 0} \lambda_k) P$, omitting the factor of $2$
  present in Appendix C.2 (`main.tex:718`); when $[P_k, P] \neq 0$, $P_k P P_k = -P$ so
  $P_k P P_k - P = -2 P$, confirmed by `eq6_missing_factor_two_counterexample`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped Kronecker Matrix Matrix.Norms.L2Operator

/-- Single-qubit Pauli labels $\{I, X, Y, Z\}$. -/
inductive PauliOp : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Inhabited, Repr

/-- Enumeration of the four single-qubit Pauli labels. -/
instance instFintypePauliOp : Fintype PauliOp where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

@[simp]
lemma card_pauliOp : Fintype.card PauliOp = 4 := by rfl

/-- An $N$-qubit Pauli string $P \in \{I, X, Y, Z\}^N$. -/
abbrev PauliString (N : ℕ) : Type :=
  Fin N → PauliOp

/-- Single-qubit $2 \times 2$ complex Pauli matrix associated with `PauliOp`, defined via
`TauCeti.pauli`. -/
noncomputable def pauliMat : PauliOp → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => TauCeti.pauli ![1, 0, 0]
  | .Y => TauCeti.pauli ![0, 1, 0]
  | .Z => TauCeti.pauli ![0, 0, 1]

@[simp]
lemma pauliMat_I : pauliMat .I = 1 := by rfl

lemma pauliMat_X_def : pauliMat .X = TauCeti.pauli ![1, 0, 0] := by rfl

lemma pauliMat_Y_def : pauliMat .Y = TauCeti.pauli ![0, 1, 0] := by rfl

lemma pauliMat_Z_def : pauliMat .Z = TauCeti.pauli ![0, 0, 1] := by rfl

@[simp]
lemma pauliMat_X_apply (i j : Fin 2) :
    pauliMat .X i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliMat_X_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Y_apply_zero_zero : pauliMat .Y 0 0 = 0 := by
  simp [pauliMat_Y_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Y_apply_zero_one : pauliMat .Y 0 1 = -Complex.I := by
  simp [pauliMat_Y_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Y_apply_one_zero : pauliMat .Y 1 0 = Complex.I := by
  simp [pauliMat_Y_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Y_apply_one_one : pauliMat .Y 1 1 = 0 := by
  simp [pauliMat_Y_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Z_apply_zero_zero : pauliMat .Z 0 0 = 1 := by
  simp [pauliMat_Z_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Z_apply_zero_one : pauliMat .Z 0 1 = 0 := by
  simp [pauliMat_Z_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Z_apply_one_zero : pauliMat .Z 1 0 = 0 := by
  simp [pauliMat_Z_def, TauCeti.pauli_apply]

@[simp]
lemma pauliMat_Z_apply_one_one : pauliMat .Z 1 1 = -1 := by
  simp [pauliMat_Z_def, TauCeti.pauli_apply]

/-- Every single-qubit Pauli matrix squares to the $2 \times 2$ identity matrix. -/
@[simp]
theorem pauliMat_mul_self (p : PauliOp) : pauliMat p * pauliMat p = 1 := by
  cases p
  · simp
  · simp [pauliMat_X_def, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
  · simp [pauliMat_Y_def, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]
  · simp [pauliMat_Z_def, TauCeti.pauli_mul_self, dotProduct, Fin.sum_univ_three]

/-- Every single-qubit Pauli matrix is Hermitian. -/
@[simp]
theorem pauliMat_conjTranspose (p : PauliOp) : (pauliMat p)ᴴ = pauliMat p := by
  cases p
  · simp
  · exact (TauCeti.isHermitian_pauli _).eq
  · exact (TauCeti.isHermitian_pauli _).eq
  · exact (TauCeti.isHermitian_pauli _).eq

/-- Trace of a single-qubit Pauli matrix: $2$ for $I$ and $0$ for $X, Y, Z$. -/
@[simp]
theorem trace_pauliMat (p : PauliOp) :
    (pauliMat p).trace = if p = .I then 2 else 0 := by
  cases p <;> simp [pauliMat_X_def, pauliMat_Y_def, pauliMat_Z_def, TauCeti.trace_pauli]

/-- Hilbert-Schmidt trace orthogonality of single-qubit Pauli matrices:
$\mathrm{Tr}(P_a P_b) = 2\,\delta_{a,b}$. -/
theorem trace_pauliMat_mul (p q : PauliOp) :
    (pauliMat p * pauliMat q).trace = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [pauliMat_X_def, pauliMat_Y_def, pauliMat_Z_def, TauCeti.trace_pauli,
      TauCeti.trace_pauli_mul_pauli, dotProduct, Fin.sum_univ_three]

/-- Characterization of commuting single-qubit Pauli matrices. -/
theorem pauliMat_commute_iff (p q : PauliOp) :
    Commute (pauliMat p) (pauliMat q) ↔ p = .I ∨ q = .I ∨ p = q := by
  constructor
  · intro hc
    cases p <;> cases q <;> try (simp; done)
    all_goals
      simp only [reduceCtorEq, or_self]
      have hsub : pauliMat _ * pauliMat _ - pauliMat _ * pauliMat _ = 0 :=
        sub_eq_zero.mpr hc.eq
      simp only [pauliMat_X_def, pauliMat_Y_def, pauliMat_Z_def,
        TauCeti.pauli_mul_sub_mul_pauli] at hsub
      have h0 : TauCeti.pauli (_ ⨯₃ _) = 0 :=
        (smul_eq_zero.mp hsub).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      have hcoord := congrArg TauCeti.pauliCoord h0
      rw [TauCeti.pauliCoord_pauli, map_zero] at hcoord
      have h0' := congr_fun hcoord 0
      have h1' := congr_fun hcoord 1
      have h2' := congr_fun hcoord 2
      simp [crossProduct] at h0' h1' h2'
  · rintro (rfl | rfl | rfl)
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.refl _

/-- Two single-qubit Pauli matrices either commute or anticommute. -/
theorem pauliMat_comm_or_anticomm (p q : PauliOp) :
    Commute (pauliMat p) (pauliMat q) ∨ pauliMat p * pauliMat q = -(pauliMat q * pauliMat p) := by
  classical
  by_cases hc : Commute (pauliMat p) (pauliMat q)
  · exact Or.inl hc
  · right
    rw [pauliMat_commute_iff] at hc
    push Not at hc
    rcases hc with ⟨hpI, hqI, hpq⟩
    cases p <;> cases q
    all_goals try contradiction
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The $N$-qubit Pauli operator $\bigotimes_{j=0}^{N-1} P_j$ acting on the computational basis
`Fin N → Fin 2`. -/
noncomputable def pauliStringOp {N : ℕ} (P : PauliString N) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.piKronecker fun j ↦ pauliMat (P j)

/-- Definitional expansion of `pauliStringOp`. -/
theorem pauliStringOp_def {N : ℕ} (P : PauliString N) :
    pauliStringOp P = Matrix.piKronecker fun j ↦ pauliMat (P j) := by rfl

@[simp, grind =]
theorem pauliStringOp_apply {N : ℕ} (P : PauliString N) (x y : Fin N → Fin 2) :
    pauliStringOp P x y = ∏ j : Fin N, pauliMat (P j) (x j) (y j) := by
  rw [pauliStringOp_def, Matrix.piKronecker_apply]

/-- Support $\{j \in \{0, \dots, N-1\} \mid P_j \neq I\}$ of an $N$-qubit Pauli string. -/
def pauliSupport {N : ℕ} (P : PauliString N) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ P j ≠ .I

theorem pauliSupport_def {N : ℕ} (P : PauliString N) :
    pauliSupport P = Finset.univ.filter fun j ↦ P j ≠ .I := by rfl

@[simp]
lemma mem_pauliSupport {N : ℕ} {P : PauliString N} {j : Fin N} :
    j ∈ pauliSupport P ↔ P j ≠ .I := by
  simp [pauliSupport]

/-- Pauli weight $|\mathrm{supp}(P)|$ of an $N$-qubit Pauli string. -/
def pauliWeightCount {N : ℕ} (P : PauliString N) : ℕ :=
  (pauliSupport P).card

theorem pauliWeightCount_def {N : ℕ} (P : PauliString N) :
    pauliWeightCount P = (pauliSupport P).card := by rfl

/-- The all-identity Pauli string acts as the identity matrix `1`. -/
@[simp]
theorem pauliStringOp_id (N : ℕ) :
    pauliStringOp (fun _ : Fin N ↦ PauliOp.I) = 1 := by
  rw [pauliStringOp_def]
  simp

/-- Every $N$-qubit Pauli operator is involutory: $P^2 = I$. -/
@[simp]
theorem pauliStringOp_mul_self {N : ℕ} (P : PauliString N) :
    pauliStringOp P * pauliStringOp P = 1 := by
  rw [pauliStringOp_def, Matrix.piKronecker_mul]
  simp only [pauliMat_mul_self]
  exact Matrix.piKronecker_one

/-- Every $N$-qubit Pauli operator is Hermitian: $P^\dagger = P$. -/
@[simp]
theorem pauliStringOp_conjTranspose {N : ℕ} (P : PauliString N) :
    (pauliStringOp P)ᴴ = pauliStringOp P := by
  rw [pauliStringOp_def, Matrix.piKronecker_conjTranspose]
  simp only [pauliMat_conjTranspose]

/-- Every $N$-qubit Pauli operator is unitary. -/
theorem pauliStringOp_mem_unitaryGroup {N : ℕ} (P : PauliString N) :
    pauliStringOp P ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliStringOp_conjTranspose,
    pauliStringOp_mul_self]

/-- Trace of an $N$-qubit Pauli operator: $2^N$ when $P = I^{\otimes N}$ and $0$ otherwise. -/
theorem trace_pauliStringOp {N : ℕ} (P : PauliString N) :
    (pauliStringOp P).trace = if P = fun _ ↦ .I then (2 : ℂ) ^ N else 0 := by
  rw [pauliStringOp_def, Matrix.trace_piKronecker]
  simp_rw [trace_pauliMat]
  split_ifs with hP
  · subst hP; simp
  · have hex : ∃ j : Fin N, P j ≠ .I := by
      by_contra hall
      push Not at hall
      exact hP (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Hilbert-Schmidt trace orthogonality of $N$-qubit Pauli operators:
$\mathrm{Tr}(P Q) = 2^N\,\delta_{P,Q}$. -/
theorem trace_pauliStringOp_mul {N : ℕ} (P Q : PauliString N) :
    (pauliStringOp P * pauliStringOp Q).trace = if P = Q then (2 : ℂ) ^ N else 0 := by
  rw [pauliStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  simp_rw [trace_pauliMat_mul]
  split_ifs with hPQ
  · subst hPQ; simp
  · have hex : ∃ j : Fin N, P j ≠ Q j := by
      by_contra hall
      push Not at hall
      exact hPQ (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Any two $N$-qubit Pauli operators either commute ($PQ = QP$) or anticommute ($PQ = -QP$). -/
theorem pauliStringOp_comm_or_anticomm {N : ℕ} (P Q : PauliString N) :
    Commute (pauliStringOp P) (pauliStringOp Q) ∨
      pauliStringOp P * pauliStringOp Q = -(pauliStringOp Q * pauliStringOp P) := by
  classical
  let anti : Finset (Fin N) :=
    Finset.univ.filter fun j ↦ ¬Commute (pauliMat (P j)) (pauliMat (Q j))
  have hprod : pauliStringOp P * pauliStringOp Q =
      ((-1 : ℂ) ^ anti.card) • (pauliStringOp Q * pauliStringOp P) := by
    rw [pauliStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    ext x y
    simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
    have hsite : ∀ j : Fin N, (pauliMat (P j) * pauliMat (Q j)) (x j) (y j) =
        (if j ∈ anti then (-1 : ℂ) else 1) * (pauliMat (Q j) * pauliMat (P j)) (x j) (y j) := by
      intro j
      split_ifs with hj
      · rw [neg_one_mul]
        have hnc : ¬Commute (pauliMat (P j)) (pauliMat (Q j)) := by
          simpa [anti] using hj
        have hac := (pauliMat_comm_or_anticomm (P j) (Q j)).resolve_left hnc
        rw [hac, Matrix.neg_apply]
      · rw [one_mul]
        have hc : Commute (pauliMat (P j)) (pauliMat (Q j)) := by
          simpa [anti] using hj
        rw [hc.eq]
    simp_rw [hsite]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  rcases Nat.even_or_odd anti.card with hev | hodd
  · left
    rw [Commute, SemiconjBy, hprod, hev.neg_one_pow, one_smul]
  · right
    rw [hprod, hodd.neg_one_pow, neg_one_smul]

/-- Two $N$-qubit Pauli operators commute if and only if they anticommute on an even number of
sites. -/
theorem pauliStringOp_commute_iff_even {N : ℕ} (P Q : PauliString N) :
    Commute (pauliStringOp P) (pauliStringOp Q) ↔
      Even (Finset.univ.filter fun j : Fin N ↦ P j ≠ .I ∧ Q j ≠ .I ∧ P j ≠ Q j).card := by
  let anti : Finset (Fin N) :=
    Finset.univ.filter fun j : Fin N ↦ P j ≠ .I ∧ Q j ≠ .I ∧ P j ≠ Q j
  have hprod : pauliStringOp P * pauliStringOp Q =
      ((-1 : ℂ) ^ anti.card) • (pauliStringOp Q * pauliStringOp P) := by
    rw [pauliStringOp_def, pauliStringOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    ext x y
    simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
    have hsite : ∀ j : Fin N, (pauliMat (P j) * pauliMat (Q j)) (x j) (y j) =
        (if j ∈ anti then (-1 : ℂ) else 1) * (pauliMat (Q j) * pauliMat (P j)) (x j) (y j) := by
      intro j
      split_ifs with hj
      · rw [neg_one_mul]
        have hnc : ¬Commute (pauliMat (P j)) (pauliMat (Q j)) := by
          rw [pauliMat_commute_iff]
          have hmem : P j ≠ .I ∧ Q j ≠ .I ∧ P j ≠ Q j := (Finset.mem_filter.mp hj).2
          tauto
        have hac := (pauliMat_comm_or_anticomm (P j) (Q j)).resolve_left hnc
        rw [hac, Matrix.neg_apply]
      · rw [one_mul]
        have hc : Commute (pauliMat (P j)) (pauliMat (Q j)) := by
          rw [pauliMat_commute_iff]
          by_contra hnot
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by tauto⟩)
        rw [hc.eq]
    simp_rw [hsite]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  constructor
  · intro hc
    rcases Nat.even_or_odd anti.card with hev | hodd
    · exact hev
    · exfalso
      have hanti : pauliStringOp P * pauliStringOp Q = -(pauliStringOp Q * pauliStringOp P) := by
        rw [hprod, hodd.neg_one_pow, neg_one_smul]
      have hzero : (2 : ℂ) • (pauliStringOp Q * pauliStringOp P) = 0 := by
        have h1 := hc.eq
        rw [hanti] at h1
        have h2 : pauliStringOp Q * pauliStringOp P + pauliStringOp Q * pauliStringOp P = 0 := by
          rw [← eq_neg_iff_add_eq_zero]
          exact h1.symm
        simpa [two_smul] using h2
      have hne : pauliStringOp Q * pauliStringOp P ≠ 0 := by
        intro h0
        have h1 : (pauliStringOp Q * pauliStringOp P) *
            (pauliStringOp P * pauliStringOp Q) = 1 := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (pauliStringOp Q), pauliStringOp_mul_self,
            Matrix.mul_one, pauliStringOp_mul_self]
        rw [h0, Matrix.zero_mul] at h1
        exact zero_ne_one h1
      exact hne ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
  · intro hev
    rw [Commute, SemiconjBy, hprod, hev.neg_one_pow, one_smul]

/-- Constructive decidability of commutation between $N$-qubit Pauli operators. -/
instance instDecidableCommutePauliStringOp {N : ℕ} (P Q : PauliString N) :
    Decidable (Commute (pauliStringOp P) (pauliStringOp Q)) :=
  decidable_of_iff _ (pauliStringOp_commute_iff_even P Q).symm

/-- Injectivity of `pauliStringOp`. -/
theorem pauliStringOp_injective {N : ℕ} :
    Function.Injective (pauliStringOp (N := N)) := by
  intro P Q h
  have htr := trace_pauliStringOp_mul P Q
  rw [← h, pauliStringOp_mul_self, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at htr
  split_ifs at htr with hPQ
  · exact hPQ
  · simp at htr

/-- Linear independence of the $4^N$ Pauli operators `pauliStringOp P`. -/
theorem linearIndependent_pauliStringOp (N : ℕ) :
    LinearIndependent ℂ (pauliStringOp (N := N)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc P
  have htr : ((∑ Q : PauliString N, c Q • pauliStringOp Q) * pauliStringOp P).trace = 0 := by
    rw [hc, Matrix.zero_mul, Matrix.trace_zero]
  rw [Finset.sum_mul, Matrix.trace_sum] at htr
  simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauliStringOp_mul, smul_eq_mul] at htr
  rw [Finset.sum_eq_single P] at htr
  · simp only [↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero N (by norm_num))
  · intro Q _ hQP
    simp [hQP]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ P))

/-- Completeness of the $N$-qubit Pauli basis: every $N$-qubit operator $A$ decomposes as
$A = 2^{-N} \sum_{P \in \mathbb{P}_N} \mathrm{Tr}(A P)\, P$. -/
theorem pauli_basis_expansion {N : ℕ} (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    A = ((2 : ℂ) ^ N)⁻¹ • ∑ P : PauliString N, (A * pauliStringOp P).trace • pauliStringOp P := by
  let B : Module.Basis (PauliString N) ℂ (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliStringOp N) <| by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun, card_pauliOp,
        Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]
      rfl
  have hB : ∀ P : PauliString N, B P = pauliStringOp P := fun P ↦ by
    simp [B]
  have hrepr : ∀ P : PauliString N,
      B.repr A P = ((2 : ℂ) ^ N)⁻¹ * (A * pauliStringOp P).trace := by
    intro P
    have hexp := B.sum_repr A
    have htr : (A * pauliStringOp P).trace =
        ((∑ Q : PauliString N, B.repr A Q • B Q) * pauliStringOp P).trace := by
      rw [hexp]
    rw [Finset.sum_mul, Matrix.trace_sum] at htr
    simp_rw [hB, Matrix.smul_mul, Matrix.trace_smul, trace_pauliStringOp_mul, smul_eq_mul] at htr
    rw [Finset.sum_eq_single P] at htr
    · simp only [↓reduceIte] at htr
      have h2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      rw [htr, mul_comm (B.repr A P), inv_mul_cancel_left₀ h2]
    · intro Q _ hQP; simp [hQP]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ P))
  conv_lhs => rw [← B.sum_repr A]
  simp_rw [hB, hrepr, ← smul_smul, ← Finset.smul_sum]

/-- Sparse Pauli-Lindbladian superoperator
$\mathcal{L}(\rho) = \sum_{k \in \mathcal{K}} \lambda_k (P_k \rho P_k - \rho)$, bundled as a
continuous linear map on the finite-dimensional $N$-qubit matrix algebra. -/
noncomputable def pauliLindblad {N : ℕ} (terms : List (ℝ × PauliString N)) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →L[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun ρ := ∑ i : Fin terms.length,
        ((terms[i].1 : ℂ)) • (pauliStringOp terms[i].2 * ρ * pauliStringOp terms[i].2 - ρ)
      map_add' ρ σ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_add]
        congr 1
        noncomm_ring
      map_smul' c ρ := by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_comm]
        congr 1
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub] }

/-- Evaluation of `pauliLindblad`. -/
@[simp]
theorem pauliLindblad_apply {N : ℕ} (terms : List (ℝ × PauliString N))
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    pauliLindblad terms ρ = ∑ i : Fin terms.length,
      ((terms[i].1 : ℂ)) • (pauliStringOp terms[i].2 * ρ * pauliStringOp terms[i].2 - ρ) := by
  rfl

/-- Eigen-action of a sparse Pauli-Lindbladian on Pauli operators: every Pauli string $P$ is an
eigenvector of $\mathcal{L}$ with eigenvalue $-2 \sum_{k;\, [P_k, P] \neq 0} \lambda_k$. -/
theorem pauliLindblad_apply_pauliStringOp {N : ℕ} (terms : List (ℝ × PauliString N))
    (P : PauliString N) :
    pauliLindblad terms (pauliStringOp P) =
      ((-2 * ∑ i : Fin terms.length,
        if ¬Commute (pauliStringOp terms[i].2) (pauliStringOp P) then terms[i].1 else 0 : ℝ) : ℂ) •
        pauliStringOp P := by
  rw [pauliLindblad_apply]
  have hterm : ∀ i : Fin terms.length,
      ((terms[i].1 : ℂ)) •
        (pauliStringOp terms[i].2 * pauliStringOp P * pauliStringOp terms[i].2 - pauliStringOp P) =
      ((-2 * (if ¬Commute (pauliStringOp terms[i].2) (pauliStringOp P)
          then terms[i].1 else 0) : ℝ) : ℂ) •
        pauliStringOp P := by
    intro i
    rcases pauliStringOp_comm_or_anticomm terms[i].2 P with hcomm | hanti
    · have hconj : pauliStringOp terms[i].2 * pauliStringOp P * pauliStringOp terms[i].2 =
          pauliStringOp P := by
        rw [hcomm.eq, Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one]
      rw [hconj, sub_self, smul_zero, ite_eq_right_iff.mpr fun hnc ↦ False.elim (hnc hcomm)]
      simp
    · have hnc : ¬Commute (pauliStringOp terms[i].2) (pauliStringOp P) := by
        intro hc
        have hzero : (2 : ℂ) • (pauliStringOp P * pauliStringOp terms[i].2) = 0 := by
          have h1 := hc.eq
          rw [hanti] at h1
          have h2 : pauliStringOp P * pauliStringOp terms[i].2 +
              pauliStringOp P * pauliStringOp terms[i].2 = 0 := by
            rw [← eq_neg_iff_add_eq_zero]
            exact h1.symm
          simpa [two_smul] using h2
        have hne : pauliStringOp P * pauliStringOp terms[i].2 ≠ 0 := by
          intro h0
          have h1 : (pauliStringOp P * pauliStringOp terms[i].2) *
              (pauliStringOp terms[i].2 * pauliStringOp P) = 1 := by
            rw [← Matrix.mul_assoc, Matrix.mul_assoc (pauliStringOp P), pauliStringOp_mul_self,
              Matrix.mul_one, pauliStringOp_mul_self]
          rw [h0, Matrix.zero_mul] at h1
          exact zero_ne_one h1
        exact hne ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
      have hconj : pauliStringOp terms[i].2 * pauliStringOp P * pauliStringOp terms[i].2 =
          -pauliStringOp P := by
        rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, pauliStringOp_mul_self, Matrix.mul_one]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hnc), hconj]
      push_cast
      rw [show -pauliStringOp P - pauliStringOp P = (-2 : ℂ) • pauliStringOp P by
        rw [← neg_add', ← two_smul ℂ, neg_smul]]
      rw [smul_smul]
      congr 1
      ring
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  push_cast
  rw [Finset.mul_sum]

private lemma clm_pow_apply_of_apply_eq_smul {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [TopologicalSpace V] [Module R V] (f : V →L[R] V) {v : V} {c : R}
    (hv : f v = c • v) (m : ℕ) :
    (f ^ m) v = (c ^ m) • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change f ((f ^ m) v) = _
    rw [ih, map_smul, hv, smul_smul, mul_comm, ← pow_succ']

/-- Action of the sparse Pauli-Lindblad exponential noise channel on Pauli operators:
$e^{\mathcal{L}}[P] = \exp(-2 \sum_{k;\, [P_k, P] \neq 0} \lambda_k) P$. -/
theorem exp_pauliLindblad_apply_pauliStringOp {N : ℕ} (terms : List (ℝ × PauliString N))
    (P : PauliString N) :
    NormedSpace.exp (pauliLindblad terms) (pauliStringOp P) =
      (Real.exp (-2 * ∑ i : Fin terms.length,
        if ¬Commute (pauliStringOp terms[i].2) (pauliStringOp P) then terms[i].1 else 0) : ℂ) •
        pauliStringOp P := by
  set r : ℝ := -2 * ∑ i : Fin terms.length,
    if ¬Commute (pauliStringOp terms[i].2) (pauliStringOp P) then terms[i].1 else 0
  have heig : pauliLindblad terms (pauliStringOp P) = (r : ℂ) • pauliStringOp P :=
    pauliLindblad_apply_pauliStringOp terms P
  let evalCLM : (Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →L[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) →L[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
    ContinuousLinearMap.apply ℂ _ (pauliStringOp P)
  have hexp : NormedSpace.exp (pauliLindblad terms) (pauliStringOp P) =
      ∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹ • ((pauliLindblad terms) ^ m)) (pauliStringOp P) := by
    rw [congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (pauliLindblad terms)]
    have hs := NormedSpace.expSeries_summable (𝕂 := ℂ) (pauliLindblad terms)
    rw [NormedSpace.expSeries_apply_eq'] at hs
    exact evalCLM.map_tsum hs
  rw [hexp]
  have hterm : ∀ m : ℕ,
      ((Nat.factorial m : ℂ)⁻¹ • ((pauliLindblad terms) ^ m)) (pauliStringOp P) =
      ((Nat.factorial m : ℂ)⁻¹ • (r : ℂ) ^ m) • pauliStringOp P := by
    intro m
    change (Nat.factorial m : ℂ)⁻¹ • (((pauliLindblad terms) ^ m) (pauliStringOp P)) = _
    rw [clm_pow_apply_of_apply_eq_smul _ heig m, smul_smul]
    rfl
  simp_rw [hterm]
  let smulCLM : ℂ →L[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (pauliStringOp P)
  have hsum : Summable fun m : ℕ ↦ (Nat.factorial m : ℂ)⁻¹ • (r : ℂ) ^ m := by
    have hs := NormedSpace.expSeries_summable (𝕂 := ℂ) (r : ℂ)
    rwa [NormedSpace.expSeries_apply_eq'] at hs
  have hmap := smulCLM.map_tsum hsum
  simp only [smulCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hmap
  rw [← hmap, ← congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℂ)) (r : ℂ), ← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_exp]

/-- Every sparse Pauli-Lindblad exponential channel is unital: $e^{\mathcal{L}}[I] = I$. -/
@[simp]
theorem exp_pauliLindblad_one {N : ℕ} (terms : List (ℝ × PauliString N)) :
    NormedSpace.exp (pauliLindblad terms) 1 = 1 := by
  rw [← pauliStringOp_id N, exp_pauliLindblad_apply_pauliStringOp]
  simp

/-- Hilbert-Schmidt self-adjointness of the sparse Pauli-Lindblad exponential channel:
$\mathrm{Tr}(A\, e^{\mathcal{L}}[B]) = \mathrm{Tr}(e^{\mathcal{L}}[A]\, B)$. -/
theorem exp_pauliLindblad_selfAdjoint {N : ℕ} (terms : List (ℝ × PauliString N))
    (A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (A * NormedSpace.exp (pauliLindblad terms) B).trace =
      (NormedSpace.exp (pauliLindblad terms) A * B).trace := by
  conv_lhs => rw [pauli_basis_expansion A, pauli_basis_expansion B]
  conv_rhs => rw [pauli_basis_expansion A, pauli_basis_expansion B]
  simp only [map_smul, map_sum, exp_pauliLindblad_apply_pauliStringOp, smul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, trace_pauliStringOp_mul, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine congrArg _ (Finset.sum_congr rfl fun P _ ↦ ?_)
  ring

/-- Every sparse Pauli-Lindblad exponential channel is trace-preserving:
$\mathrm{Tr}(e^{\mathcal{L}}[\rho]) = \mathrm{Tr}(\rho)$. -/
@[simp]
theorem trace_exp_pauliLindblad {N : ℕ} (terms : List (ℝ × PauliString N))
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (NormedSpace.exp (pauliLindblad terms) ρ).trace = ρ.trace := by
  have h := exp_pauliLindblad_selfAdjoint terms 1 ρ
  simpa using h

/-- Single-qubit Pauli-Lindblad diagonal damping factors: for
$\mathcal{L}(\rho) = \sum_{a \in \{X,Y,Z\}} \lambda_a (P_a \rho P_a - \rho)$, the eigenvalues of
$e^{\mathcal{L}}$ on $(I, X, Y, Z)$ are
$(1, e^{-2(\lambda_Y + \lambda_Z)}, e^{-2(\lambda_X + \lambda_Z)},
e^{-2(\lambda_X + \lambda_Y)})$. -/
theorem exp_singleQubitPauliLindblad_apply (lamX lamY lamZ : ℝ) (p : PauliOp) :
    NormedSpace.exp
      (pauliLindblad [(lamX, fun _ : Fin 1 ↦ .X), (lamY, fun _ ↦ .Y), (lamZ, fun _ ↦ .Z)])
      (pauliStringOp (fun _ : Fin 1 ↦ p)) =
      (match p with
        | .I => (1 : ℝ)
        | .X => Real.exp (-2 * (lamY + lamZ))
        | .Y => Real.exp (-2 * (lamX + lamZ))
        | .Z => Real.exp (-2 * (lamX + lamY)) : ℂ) •
        pauliStringOp (fun _ : Fin 1 ↦ p) := by
  have hcomm_iff : ∀ a b : PauliOp,
      Commute (pauliStringOp (fun _ : Fin 1 ↦ a)) (pauliStringOp (fun _ : Fin 1 ↦ b)) ↔
        a = .I ∨ b = .I ∨ a = b := by
    intro a b
    rw [← pauliMat_commute_iff]
    constructor
    · intro hc
      rw [Commute, SemiconjBy]
      ext i j
      have hij := congr_fun₂ hc.eq (fun _ ↦ i) (fun _ ↦ j)
      simpa [pauliStringOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_apply] using hij
    · intro hc
      rw [Commute, SemiconjBy]
      ext x y
      simp [pauliStringOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_apply, hc.eq]
  rw [exp_pauliLindblad_apply_pauliStringOp]
  cases p
  · simp
  · congr 1; congr 1; congr 1; simp [Fin.sum_univ_three, hcomm_iff]
  · congr 1; congr 1; congr 1; simp [Fin.sum_univ_three, hcomm_iff]
  · congr 1; congr 1; congr 1; simp [Fin.sum_univ_three, hcomm_iff]

/-- Single-qubit witness showing that at $\mathcal{L}(\rho) = \lambda_Z (Z \rho Z - \rho)$ with
$\lambda_Z = 1$, $e^{\mathcal{L}}[X] = e^{-2} X \neq e^{-1} X$ (refuting `main.tex:270`). -/
theorem eq6_missing_factor_two_counterexample :
    NormedSpace.exp (pauliLindblad [(1, fun _ : Fin 1 ↦ PauliOp.Z)])
      (pauliStringOp (fun _ : Fin 1 ↦ PauliOp.X)) ≠
      (Real.exp (-1) : ℂ) • pauliStringOp (fun _ : Fin 1 ↦ PauliOp.X) := by
  let terms : List (ℝ × PauliString 1) := [(1, fun _ ↦ PauliOp.Z)]
  change NormedSpace.exp (pauliLindblad terms) (pauliStringOp (fun _ : Fin 1 ↦ PauliOp.X)) ≠ _
  rw [exp_pauliLindblad_apply_pauliStringOp]
  have hnc : ¬Commute (pauliStringOp (fun _ : Fin 1 ↦ PauliOp.Z))
      (pauliStringOp (fun _ : Fin 1 ↦ PauliOp.X)) := by
    intro hc
    have hcomm : Commute (pauliMat .Z) (pauliMat .X) := by
      rw [Commute, SemiconjBy]
      ext i j
      have hij := congr_fun₂ hc.eq (fun _ ↦ i) (fun _ ↦ j)
      simpa [pauliStringOp_def, Matrix.piKronecker_mul, Matrix.piKronecker_apply] using hij
    rw [pauliMat_commute_iff] at hcomm
    exact absurd hcomm (by decide)
  have hsum : (∑ i : Fin terms.length,
      if ¬Commute (pauliStringOp terms[i].2) (pauliStringOp (fun _ : Fin 1 ↦ PauliOp.X))
      then terms[i].1 else 0) = 1 := by
    dsimp [terms]
    rw [Fin.sum_univ_one]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hnc)
  rw [hsum, mul_one]
  intro heq
  have h01 := congr_fun₂ heq (fun _ ↦ 0) (fun _ ↦ 1)
  simp only [Matrix.smul_apply, pauliStringOp_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, pauliMat_X_apply, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, ↓reduceIte,
    smul_eq_mul, mul_one] at h01
  have hreal : Real.exp (-2) = Real.exp (-1) := Complex.ofReal_injective h01
  have hinj := Real.exp_injective hreal
  linarith

end Papers.arxiv_2402_17911
