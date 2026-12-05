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

public import Papers.arxiv_2402_17911.PauliChannel
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Computational Basis Projectors and Single-Qubit Clifford Group (`Clifford1`)

Formalizes computational-basis projectors `basisProj`, bit-flip Pauli operators
`bitFlipPauli`, and the 24-element projective single-qubit Clifford group `Clifford1`
with $N$-qubit `cliffordStringOp` conjugation closure under standard Lean axioms
for `arXiv:2402.17911v2`.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

private abbrev QMat (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
private lemma trace_mul_conj {m : Type*} [Fintype m] (A U B V : Matrix m m ℂ) :
    (A * (U * B * V)).trace = ((V * A * U) * B).trace := by
  rw [← Matrix.mul_assoc A (U * B) V, Matrix.trace_mul_comm (A * (U * B)) V]
  simp only [Matrix.mul_assoc]
private lemma unitary_conj_inv {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    U * (Uᴴ * X * U) * Uᴴ = X ∧ Uᴴ * (U * X * Uᴴ) * U = X := by
  have h1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have e1 : U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
  have e2 : Uᴴ * (U * X * Uᴴ) * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
  exact ⟨by rw [e1, h1, Matrix.one_mul, Matrix.mul_one],
    by rw [e2, h2, Matrix.one_mul, Matrix.mul_one]⟩

/-! ### 1. Computational Basis Projectors and Bit-Flip Pauli Preparation -/

/-- Computational basis projector $|b\rangle\langle b|$ on $N$ qubits. -/
def basisProj {N : ℕ} (b : Fin N → Fin 2) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.single b b 1

@[simp, grind =]
theorem basisProj_apply {N : ℕ} (b x y : Fin N → Fin 2) :
    basisProj b x y = if b = x ∧ b = y then 1 else 0 := by simp [basisProj, Matrix.single_apply]

/-- Every computational basis projector $|b\rangle\langle b|$ has unit trace. -/
@[simp]
theorem trace_basisProj {N : ℕ} (b : Fin N → Fin 2) : (basisProj b).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single b]; · simp
  · intro x _ hxb; simp [hxb.symm]
  · intro h; exact False.elim (h (Finset.mem_univ b))

private lemma basisProj_eq_piKronecker {N : ℕ} (b : Fin N → Fin 2) :
    basisProj b = Matrix.piKronecker fun j ↦ Matrix.single (b j) (b j) (1 : ℂ) := by
  ext x y; simp only [basisProj_apply, Matrix.piKronecker_apply, Matrix.single_apply]
  by_cases h : b = x ∧ b = y
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [eq_false h, ↓reduceIte]
    have ⟨j, hj⟩ : ∃ j : Fin N, ¬(b j = x j ∧ b j = y j) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [eq_false hj])).symm

/-- Every computational basis projector $|b\rangle\langle b|$ is Hermitian. -/
theorem basisProj_isHermitian {N : ℕ} (b : Fin N → Fin 2) : (basisProj b).IsHermitian := by
  rw [Matrix.IsHermitian, basisProj, Matrix.conjTranspose_single, star_one]

/-- Every computational basis projector $|b\rangle\langle b|$ is a density matrix. -/
theorem isDensityMatrix_basisProj {N : ℕ} (b : Fin N → Fin 2) :
    Matrix.IsDensityMatrix (basisProj b) := by
  have hmul : (basisProj b)ᴴ * basisProj b = basisProj b := by
    rw [(basisProj_isHermitian b).eq, basisProj, Matrix.single_mul_single_same, mul_one]
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hmul ▸ Matrix.posSemidef_conjTranspose_mul_self (basisProj b), trace_basisProj b⟩

/-- Hilbert-Schmidt trace formula $\mathrm{Tr}(|b\rangle\langle b|\, A) = A_{b,b}$. -/
@[simp]
theorem trace_basisProj_mul {N : ℕ} (b : Fin N → Fin 2)
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) : (basisProj b * A).trace = A b b := by
  rw [Matrix.trace, Finset.sum_eq_single b]; · simp [Matrix.mul_apply]
  · intro x _ hxb; simp [Matrix.mul_apply, hxb.symm]
  · intro h; exact False.elim (h (Finset.mem_univ b))

/-- Completeness of computational basis projectors: $\sum_b |b\rangle\langle b| = 1$. -/
theorem sum_basisProj (N : ℕ) : ∑ b : Fin N → Fin 2, basisProj b = 1 := by
  ext x y; simp only [Matrix.sum_apply, basisProj_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]; rw [Finset.sum_eq_single x]; · simp
    · intro b _ hbx; simp [hbx]
    · intro h; exact False.elim (h (Finset.mem_univ x))
  · simp only [hxy, ↓reduceIte]
    exact Finset.sum_eq_zero fun b _ ↦ by by_cases hbx : b = x <;> simp [hbx, hxy]

/-- Bit-flip Pauli string $X^b = \bigotimes_j X^{b_j}$ preparing $|b\rangle$ from $|0\rangle$. -/
def bitFlipPauli {N : ℕ} (b : Fin N → Fin 2) : PauliString N := fun j ↦ if b j = 0 then .I else .X

@[simp]
lemma bitFlipPauli_apply {N : ℕ} (b : Fin N → Fin 2) (j : Fin N) :
    bitFlipPauli b j = if b j = 0 then .I else .X := by rfl

/-- Conjugating $|0\rangle\langle 0|^{\otimes N}$ by $X^b$ prepares $|b\rangle\langle b|$. -/
theorem bitFlipPauli_conj_zero_ket {N : ℕ} (b : Fin N → Fin 2) :
    pauliStringOp (bitFlipPauli b) * basisProj (fun _ ↦ 0) * pauliStringOp (bitFlipPauli b) =
      basisProj b := by
  rw [basisProj_eq_piKronecker (fun _ ↦ 0), basisProj_eq_piKronecker b, pauliStringOp_def,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]; congr 1; funext j; dsimp [bitFlipPauli]
  generalize b j = bj; fin_cases bj <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

/-- The $N$-qubit maximally mixed state $2^{-N} I_{2^N}$ is a density matrix. -/
theorem isDensityMatrix_maxMixed (N : ℕ) :
    Matrix.IsDensityMatrix
      (((2 : ℂ) ^ N)⁻¹ • (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)) := by
  have h := Matrix.isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := Fin N → Fin 2)
  have hs : ((Fintype.card (Fin N → Fin 2) : ℝ)⁻¹) • (1 : QMat N) = ((2 : ℂ) ^ N)⁻¹ • 1 := by
    rw [← Complex.coe_smul]; congr 1; simp
  rwa [hs] at h

/-! ### 2. Projective Single-Qubit Clifford Group (`Clifford1`) -/

/-- Six coset representatives $\{I, H, S, HS, SH, HSH\}$ of $\mathrm{Cl}(1)$ modulo Paulis. -/
inductive CliffordCoset : Type
  | id | had | phase | hadPhase | phaseHad | hadPhaseHad
  deriving DecidableEq, Inhabited, Repr

/-- Finite enumeration of the six single-qubit Clifford coset labels. -/
instance instFintypeCliffordCoset : Fintype CliffordCoset where
  elems := {.id, .had, .phase, .hadPhase, .phaseHad, .hadPhaseHad}
  complete g := by cases g <;> simp

private def hadIntMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1

/-- Single-qubit Hadamard gate $H = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1
\end{pmatrix}$. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ := (Real.sqrt 2 : ℂ)⁻¹ • hadIntMat

@[simp]
lemma hadamardMat_apply (i j : Fin 2) :
    hadamardMat i j = (Real.sqrt 2 : ℂ)⁻¹ * if i = 1 ∧ j = 1 then (-1 : ℂ) else 1 := by
  rfl

/-- Single-qubit phase gate $S = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}$. -/
def phaseMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0

lemma phaseMat_def : phaseMat = Matrix.of
    fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0 := by rfl

@[simp]
lemma phaseMat_apply (i j : Fin 2) :
    phaseMat i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0 := by rfl

/-- Unitary $2 \times 2$ representative of each single-qubit Clifford coset. -/
noncomputable def cosetMat : CliffordCoset → Matrix (Fin 2) (Fin 2) ℂ
  | .id => 1 | .had => hadamardMat | .phase => phaseMat
  | .hadPhase => hadamardMat * phaseMat | .phaseHad => phaseMat * hadamardMat
  | .hadPhaseHad => hadamardMat * phaseMat * hadamardMat

@[simp] lemma cosetMat_id : cosetMat .id = 1 := by rfl
@[simp] lemma cosetMat_had : cosetMat .had = hadamardMat := by rfl
@[simp] lemma cosetMat_phase : cosetMat .phase = phaseMat := by rfl
@[simp] lemma cosetMat_hadPhase : cosetMat .hadPhase = hadamardMat * phaseMat := by rfl
@[simp] lemma cosetMat_phaseHad : cosetMat .phaseHad = phaseMat * hadamardMat := by rfl
@[simp] lemma cosetMat_hadPhaseHad :
    cosetMat .hadPhaseHad = hadamardMat * phaseMat * hadamardMat := by rfl

/-- The 24-element projective single-qubit Clifford group $\mathrm{Cl}(1) / U(1)$. -/
abbrev Clifford1 : Type := CliffordCoset × PauliOp

/-- `Clifford1` has 24 elements. -/
theorem card_clifford1 : Fintype.card Clifford1 = 24 := by decide

/-- Unitary $2 \times 2$ matrix representative of an element of `Clifford1`. -/
noncomputable def clifford1Mat (c : Clifford1) : Matrix (Fin 2) (Fin 2) ℂ :=
  cosetMat c.1 * pauliMat c.2

lemma clifford1Mat_def (c : Clifford1) : clifford1Mat c = cosetMat c.1 * pauliMat c.2 := by rfl

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
private lemma hadamardMat_conjTranspose : (hadamardMat)ᴴ = hadamardMat := by
  unfold hadamardMat; rw [Matrix.conjTranspose_smul, RCLike.star_def, inv_eq_one_div, map_div₀,
    map_one, Complex.conj_ofReal, ← inv_eq_one_div]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hadIntMat]

/-- Every `Clifford1` representative is a $2 \times 2$ unitary matrix. -/
theorem clifford1Mat_mem_unitaryGroup (c : Clifford1) :
    clifford1Mat c ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hH : hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have hsq : hadIntMat * hadIntMat = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hadIntMat, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardMat_conjTranspose]
    unfold hadamardMat
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, hsq, smul_smul]
    norm_num
  have hS : phaseMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [phaseMat, Matrix.mul_apply]
  have hp : pauliMat c.2 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliMat_conjTranspose,
      pauliMat_mul_self]
  refine Submonoid.mul_mem _ ?_ hp; cases c.1 <;> simp only [cosetMat]
  exacts [Submonoid.one_mem _, hH, hS, Submonoid.mul_mem _ hH hS, Submonoid.mul_mem _ hS hH,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hH hS) hH]

private def hadAct : PauliOp → PauliOp | .I => .I | .X => .Z | .Y => .Y | .Z => .X
private def hadSign : PauliOp → ℤ | .Y => -1 | _ => 1
private def phaseAct : PauliOp → PauliOp | .I => .I | .X => .Y | .Y => .X | .Z => .Z
private def phaseSign : PauliOp → ℤ | .Y => -1 | _ => 1
/-- Single-qubit Pauli conjugation sign `1` or `-1`. -/
def pauliConjSign (q p : PauliOp) : ℤ := if q = .I ∨ p = .I ∨ q = p then 1 else -1
private def cosetAct : CliffordCoset → PauliOp → PauliOp
  | .id, p => p | .had, p => hadAct p | .phase, p => phaseAct p
  | .hadPhase, p => hadAct (phaseAct p) | .phaseHad, p => phaseAct (hadAct p)
  | .hadPhaseHad, p => hadAct (phaseAct (hadAct p))
private def cosetSign : CliffordCoset → PauliOp → ℤ
  | .id, _ => 1 | .had, p => hadSign p | .phase, p => phaseSign p
  | .hadPhase, p => phaseSign p * hadSign (phaseAct p)
  | .phaseHad, p => hadSign p * phaseSign (hadAct p)
  | .hadPhaseHad, p => hadSign p * (phaseSign (hadAct p) * hadSign (phaseAct (hadAct p)))

/-- Unsigned conjugation permutation of `Clifford1` on single-qubit Pauli labels. -/
def clifford1Act (c : Clifford1) (p : PauliOp) : PauliOp := cosetAct c.1 p

/-- Sign `±1` of conjugating a Pauli by a `Clifford1` element. -/
def clifford1Sign (c : Clifford1) (p : PauliOp) : ℤ := pauliConjSign c.2 p * cosetSign c.1 p

/-- Every single-qubit Clifford fixes `.I`. -/
@[simp]
theorem clifford1Act_I (c : Clifford1) : clifford1Act c .I = .I := by
  rcases c with ⟨g, _⟩; cases g <;> rfl

/-- Single-qubit Cliffords act transitively on $\{X, Y, Z\}$. -/
theorem exists_clifford1Act_eq {p q : PauliOp} (hp : p ≠ .I) (hq : q ≠ .I) :
    ∃ c : Clifford1, clifford1Act c p = q := by
  cases p <;> cases q <;> try contradiction
  exacts [⟨(.id, .I), rfl⟩, ⟨(.phase, .I), rfl⟩, ⟨(.had, .I), rfl⟩, ⟨(.phase, .I), rfl⟩,
    ⟨(.id, .I), rfl⟩, ⟨(.hadPhase, .I), rfl⟩, ⟨(.had, .I), rfl⟩, ⟨(.phaseHad, .I), rfl⟩,
    ⟨(.id, .I), rfl⟩]

private lemma mul_conj_pauliMat {U V : Matrix (Fin 2) (Fin 2) ℂ} {fU fV : PauliOp → PauliOp}
    {sU sV : PauliOp → ℤ} (hU : ∀ r, U * pauliMat r * Uᴴ = (sU r : ℂ) • pauliMat (fU r))
    (hV : ∀ r, V * pauliMat r * Vᴴ = (sV r : ℂ) • pauliMat (fV r)) (p : PauliOp) :
    (U * V) * pauliMat p * (U * V)ᴴ = (((sV p * sU (fV p) : ℤ)) : ℂ) • pauliMat (fU (fV p)) := by
  have h1 : (U * V) * pauliMat p * (U * V)ᴴ = U * (V * pauliMat p * Vᴴ) * Uᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, hV, Matrix.mul_smul, Matrix.smul_mul, hU, smul_smul, ← Int.cast_mul]
theorem pauliConjSign_def (q p : PauliOp) :
    pauliConjSign q p = if q = .I ∨ p = .I ∨ q = p then 1 else -1 := by rfl

/-- Single-qubit Cliffords preserve non-identity Pauli labels. -/
theorem clifford1Act_ne_I (c : Clifford1) {p : PauliOp} (hp : p ≠ .I) :
    clifford1Act c p ≠ .I := by
  rcases c with ⟨g, _⟩
  cases g <;> cases p <;> simp_all [clifford1Act, cosetAct, hadAct, phaseAct]

/-- Exactly 8 elements of `Clifford1` map any non-identity Pauli label to `Z`. -/
theorem sum_clifford1Act_eq_Z {p : PauliOp} (hp : p ≠ .I) :
    (∑ c : Clifford1, if clifford1Act c p = .Z then (1 : ℕ) else 0) = 8 := by
  rw [Fintype.sum_prod_type]
  have hinner (g : CliffordCoset) :
      (∑ q : PauliOp, if clifford1Act (g, q) p = .Z then (1 : ℕ) else 0) =
        if cosetAct g p = .Z then 4 else 0 := by
    have hq (q : PauliOp) :
        (if clifford1Act (g, q) p = .Z then (1 : ℕ) else 0) =
          if cosetAct g p = .Z then 1 else 0 := rfl
    simp_rw [hq]; split_ifs <;> simp [card_pauliOp]
  simp_rw [hinner]
  have hu : (Finset.univ : Finset CliffordCoset) =
      {.id, .had, .phase, .hadPhase, .phaseHad, .hadPhaseHad} := by
    ext g; cases g <;> simp
  rw [hu]
  cases p
  · exact absurd rfl hp
  all_goals simp [cosetAct, hadAct, phaseAct]

lemma pauliMat_conj_pauliMat (q p : PauliOp) :
    pauliMat q * pauliMat p * (pauliMat q)ᴴ = (pauliConjSign q p : ℂ) • pauliMat p := by
  rw [pauliMat_conjTranspose]; by_cases hc : q = .I ∨ p = .I ∨ q = p
  · simp only [pauliConjSign, eq_true hc, ↓reduceIte, Int.cast_one, one_smul]
    rw [((pauliMat_commute_iff q p).mpr hc).eq, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]
  · have hanti := (pauliMat_comm_or_anticomm q p).resolve_left (mt (pauliMat_commute_iff q p).mp hc)
    simp only [pauliConjSign, eq_false hc, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_smul]
    rw [hanti, Matrix.neg_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one]
private lemma clifford1Mat_conj_pauliMat_exact (c : Clifford1) (p : PauliOp) :
    clifford1Mat c * pauliMat p * (clifford1Mat c)ᴴ =
      (clifford1Sign c p : ℂ) • pauliMat (clifford1Act c p) := by
  have hH (r : PauliOp) :
      hadamardMat * pauliMat r * (hadamardMat)ᴴ = (hadSign r : ℂ) • pauliMat (hadAct r) := by
    have hI : hadIntMat * pauliMat r * hadIntMat = (2 * (hadSign r : ℂ)) • pauliMat (hadAct r) := by
      cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [hadIntMat, hadAct, hadSign, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hadamardMat_conjTranspose]; unfold hadamardMat
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_mul_self, hI,
      smul_smul]; congr 1; ring
  have hS (r : PauliOp) :
      phaseMat * pauliMat r * (phaseMat)ᴴ = (phaseSign r : ℂ) • pauliMat (phaseAct r) := by
    cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [phaseMat, phaseAct, phaseSign, Matrix.mul_apply, Fin.sum_univ_two]
  have hcoset (g : CliffordCoset) (r : PauliOp) :
      cosetMat g * pauliMat r * (cosetMat g)ᴴ = (cosetSign g r : ℂ) • pauliMat (cosetAct g r) := by
    cases g with
    | id => simp [cosetMat, cosetSign, cosetAct]
    | had => exact hH r | phase => exact hS r
    | hadPhase => exact mul_conj_pauliMat hH hS r | phaseHad => exact mul_conj_pauliMat hS hH r
    | hadPhaseHad => exact mul_conj_pauliMat (mul_conj_pauliMat hH hS) hH r
  exact mul_conj_pauliMat (hcoset c.1) (pauliMat_conj_pauliMat c.2) p
lemma clifford1Sign_eq_one_or_neg_one (c : Clifford1) (p : PauliOp) :
    clifford1Sign c p = 1 ∨ clifford1Sign c p = -1 := by
  rcases c with ⟨g, q⟩; cases g <;> cases q <;> cases p <;> decide

/-- Conjugation by any `Clifford1` matrix maps every single-qubit Pauli matrix to a signed Pauli. -/
theorem clifford1Mat_conj_pauliMat (c : Clifford1) (p : PauliOp) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      clifford1Mat c * pauliMat p * (clifford1Mat c)ᴴ = (ε : ℂ) • pauliMat (clifford1Act c p) :=
  ⟨clifford1Sign c p, clifford1Sign_eq_one_or_neg_one c p, clifford1Mat_conj_pauliMat_exact c p⟩

private lemma conj_eq_of_pauliMat_eq {U W : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ p : PauliOp, U * pauliMat p * Uᴴ = W * pauliMat p * Wᴴ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : U * A * Uᴴ = W * A * Wᴴ := by
  let e2 : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  have hexp : A = (2 : ℂ)⁻¹ • ∑ P : PauliString 1,
      (A.submatrix e2 e2 * pauliStringOp P).trace • pauliMat (P 0) := by
    ext i j; simpa [e2, Matrix.sum_apply, pauliStringOp_apply] using
      congr_fun₂ (pauli_basis_expansion (A.submatrix e2 e2)) (e2.symm i) (e2.symm j)
  conv_lhs => rw [hexp]
  conv_rhs => rw [hexp]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, h]
private def pauliMulLabel : PauliOp → PauliOp → PauliOp
  | .I, q => q
  | p, .I => p
  | .X, .X | .Y, .Y | .Z, .Z => .I
  | .X, .Y | .Y, .X => .Z
  | .Y, .Z | .Z, .Y => .X
  | .Z, .X | .X, .Z => .Y
private lemma pauliMulLabel_conj_pauliMat (p q r : PauliOp) :
    (pauliMat p * pauliMat q) * pauliMat r * (pauliMat p * pauliMat q)ᴴ =
      pauliMat (pauliMulLabel p q) * pauliMat r * (pauliMat (pauliMulLabel p q))ᴴ := by
  have h1 := mul_conj_pauliMat (pauliMat_conj_pauliMat p) (pauliMat_conj_pauliMat q) r
  rw [h1, pauliMat_conj_pauliMat]
  cases p <;> cases q <;> cases r <;>
    simp [pauliMulLabel, pauliConjSign]
private lemma clifford1_conj_injective {a b : Clifford1}
    (h : ∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      clifford1Mat a * B * (clifford1Mat a)ᴴ = clifford1Mat b * B * (clifford1Mat b)ᴴ) :
    a = b := by
  have hact (p : PauliOp) :
      clifford1Act a p = clifford1Act b p ∧ clifford1Sign a p = clifford1Sign b p := by
    have htr := congrArg (fun M ↦ (M * pauliMat (clifford1Act b p)).trace) (by
      simpa only [clifford1Mat_conj_pauliMat_exact] using h (pauliMat p))
    simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauliMat_mul, smul_eq_mul] at htr
    by_cases ha : clifford1Act a p = clifford1Act b p
    · simp only [ha, ↓reduceIte] at htr
      exact ⟨ha, Int.cast_injective (mul_left_injective₀ (by norm_num : (2 : ℂ) ≠ 0) htr)⟩
    · exfalso; simp only [ha, ↓reduceIte, mul_zero] at htr
      rcases clifford1Sign_eq_one_or_neg_one b p with hs | hs <;> simp [hs] at htr
  rcases a with ⟨g₁, q₁⟩; rcases b with ⟨g₂, q₂⟩
  have hg : g₁ = g₂ := by
    have hX := (hact .X).1
    have hZ := (hact .Z).1
    cases g₁ <;> cases g₂ <;>
      simp [clifford1Act, cosetAct, hadAct, phaseAct] at hX hZ <;> rfl
  subst hg
  have hsgn (p : PauliOp) : pauliConjSign q₁ p = pauliConjSign q₂ p := by
    have hp := (hact p).2
    dsimp [clifford1Sign] at hp
    have hcs : cosetSign g₁ p = 1 ∨ cosetSign g₁ p = -1 := by
      cases g₁ <;> cases p <;> decide
    rcases hcs with hc | hc <;> simp only [hc, mul_one, mul_neg, neg_inj] at hp <;> exact hp
  have hX := hsgn .X; have hZ := hsgn .Z
  cases q₁ <;> cases q₂ <;> simp [pauliConjSign] at hX hZ <;> rfl
private lemma hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have hsq : hadIntMat * hadIntMat = (2 : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadIntMat, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
  unfold hadamardMat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self, hsq, smul_smul]
  norm_num
private lemma phaseMat_mul_self : phaseMat * phaseMat = pauliMat .Z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phaseMat, Matrix.mul_apply]
private lemma hadamardMat_conj_eq_right (p : PauliOp) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliMat p * hadamardMat) * A * (pauliMat p * hadamardMat)ᴴ =
      (hadamardMat * pauliMat (hadAct p)) * A * (hadamardMat * pauliMat (hadAct p))ᴴ := by
  refine conj_eq_of_pauliMat_eq (fun r ↦ ?_) A
  have hH (s : PauliOp) :
      hadamardMat * pauliMat s * (hadamardMat)ᴴ = (hadSign s : ℂ) • pauliMat (hadAct s) := by
    have hI : hadIntMat * pauliMat s * hadIntMat = (2 * (hadSign s : ℂ)) • pauliMat (hadAct s) := by
      cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [hadIntMat, hadAct, hadSign, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hadamardMat_conjTranspose]; unfold hadamardMat
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_mul_self, hI,
      smul_smul]; congr 1; ring
  have h1 := mul_conj_pauliMat (pauliMat_conj_pauliMat p) hH r
  have h2 := mul_conj_pauliMat hH (pauliMat_conj_pauliMat (hadAct p)) r
  rw [h1, h2]
  cases p <;> cases r <;> simp [pauliConjSign, hadAct, hadSign]
private lemma phaseMat_conj_eq_right (p : PauliOp) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliMat p * phaseMat) * A * (pauliMat p * phaseMat)ᴴ =
      (phaseMat * pauliMat (phaseAct p)) * A * (phaseMat * pauliMat (phaseAct p))ᴴ := by
  refine conj_eq_of_pauliMat_eq (fun r ↦ ?_) A
  have hS (s : PauliOp) :
      phaseMat * pauliMat s * (phaseMat)ᴴ = (phaseSign s : ℂ) • pauliMat (phaseAct s) := by
    cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [phaseMat, phaseAct, phaseSign, Matrix.mul_apply]
  have h1 := mul_conj_pauliMat (pauliMat_conj_pauliMat p) hS r
  have h2 := mul_conj_pauliMat hS (pauliMat_conj_pauliMat (phaseAct p)) r
  rw [h1, h2]
  cases p <;> cases r <;> simp [pauliConjSign, phaseAct, phaseSign]
private lemma exists_clifford1_mul_had (c : Clifford1) :
    ∃ c' : Clifford1, ∀ A : Matrix (Fin 2) (Fin 2) ℂ, clifford1Mat c' * A * (clifford1Mat c')ᴴ =
      clifford1Mat c * (hadamardMat * A * hadamardMatᴴ) * (clifford1Mat c)ᴴ := by
  rcases c with ⟨g, q⟩
  let g' : CliffordCoset := match g with
    | .id => .had | .had => .id | .phase => .phaseHad
    | .hadPhase => .hadPhaseHad | .phaseHad => .phase | .hadPhaseHad => .hadPhase
  refine ⟨(g', hadAct q), fun A ↦ ?_⟩
  have hq := hadamardMat_conj_eq_right q A
  have hc : cosetMat g * hadamardMat = cosetMat g' := by
    cases g <;> simp [g', cosetMat, Matrix.mul_assoc, hadamardMat_mul_self]
  have hL : clifford1Mat (g', hadAct q) * A * (clifford1Mat (g', hadAct q))ᴴ =
      cosetMat g * ((hadamardMat * pauliMat (hadAct q)) * A *
        (hadamardMat * pauliMat (hadAct q))ᴴ) * (cosetMat g)ᴴ := by
    simp only [clifford1Mat_def, ← hc, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hL, ← hq]
  simp only [clifford1Mat_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
private lemma exists_clifford1_mul_phase (c : Clifford1) :
    ∃ c' : Clifford1, ∀ A : Matrix (Fin 2) (Fin 2) ℂ, clifford1Mat c' * A * (clifford1Mat c')ᴴ =
      clifford1Mat c * (phaseMat * A * phaseMatᴴ) * (clifford1Mat c)ᴴ := by
  rcases c with ⟨g, q⟩
  have hSHS (A : Matrix (Fin 2) (Fin 2) ℂ) :
      (phaseMat * hadamardMat * phaseMat) * A * (phaseMat * hadamardMat * phaseMat)ᴴ =
        clifford1Mat (.hadPhaseHad, .X) * A * (clifford1Mat (.hadPhaseHad, .X))ᴴ := by
    refine conj_eq_of_pauliMat_eq (fun r ↦ ?_) A
    have hH (s : PauliOp) :
        hadamardMat * pauliMat s * (hadamardMat)ᴴ = (hadSign s : ℂ) • pauliMat (hadAct s) := by
      have hI : hadIntMat * pauliMat s * hadIntMat =
        (2 * (hadSign s : ℂ)) • pauliMat (hadAct s) := by
        cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp [hadIntMat, hadAct, hadSign, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hadamardMat_conjTranspose]; unfold hadamardMat
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_sqrt_two_mul_self, hI,
        smul_smul]; congr 1; ring
    have hS (s : PauliOp) :
        phaseMat * pauliMat s * (phaseMat)ᴴ = (phaseSign s : ℂ) • pauliMat (phaseAct s) := by
      cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [phaseMat, phaseAct, phaseSign, Matrix.mul_apply]
    have hL := mul_conj_pauliMat (mul_conj_pauliMat hS hH) hS r
    rw [hL, clifford1Mat_conj_pauliMat_exact]
    cases r <;> simp [clifford1Act, cosetAct, clifford1Sign, cosetSign, pauliConjSign,
      hadAct, hadSign, phaseAct, phaseSign]
  have hcos : ∃ c₁ : Clifford1, ∀ A,
      (cosetMat g * phaseMat) * A * (cosetMat g * phaseMat)ᴴ =
        clifford1Mat c₁ * A * (clifford1Mat c₁)ᴴ := by
    cases g
    · exact ⟨(.phase, .I), fun A ↦ by simp [clifford1Mat_def]⟩
    · exact ⟨(.hadPhase, .I), fun A ↦ by simp [clifford1Mat_def]⟩
    · exact ⟨(.id, .Z), fun A ↦ by
        rw [cosetMat_phase, phaseMat_mul_self]; simp [clifford1Mat_def]⟩
    · refine ⟨(.had, .Z), fun A ↦ ?_⟩
      have h1 : cosetMat .hadPhase * phaseMat = hadamardMat * pauliMat .Z := by
        rw [cosetMat_hadPhase, Matrix.mul_assoc, phaseMat_mul_self]
      rw [h1]; simp [clifford1Mat_def]
    · exact ⟨(.hadPhaseHad, .X), fun A ↦ by simpa [cosetMat_phaseHad] using hSHS A⟩
    · refine ⟨(.phaseHad, .X), fun A ↦ ?_⟩
      have h1 : cosetMat .hadPhaseHad * phaseMat =
          hadamardMat * (phaseMat * hadamardMat * phaseMat) := by
        simp [cosetMat_hadPhaseHad, Matrix.mul_assoc]
      rw [h1]
      have h2 : (hadamardMat * (phaseMat * hadamardMat * phaseMat)) * A *
          (hadamardMat * (phaseMat * hadamardMat * phaseMat))ᴴ =
          hadamardMat * ((phaseMat * hadamardMat * phaseMat) * A *
            (phaseMat * hadamardMat * phaseMat)ᴴ) * hadamardMatᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h2, hSHS]
      have h3 : hadamardMat * (clifford1Mat (.hadPhaseHad, .X) * A *
            (clifford1Mat (.hadPhaseHad, .X))ᴴ) * hadamardMatᴴ =
          (hadamardMat * clifford1Mat (.hadPhaseHad, .X)) * A *
            (hadamardMat * clifford1Mat (.hadPhaseHad, .X))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have h4 : hadamardMat * clifford1Mat (.hadPhaseHad, .X) = clifford1Mat (.phaseHad, .X) := by
        simp [clifford1Mat_def, cosetMat_hadPhaseHad, cosetMat_phaseHad, ← Matrix.mul_assoc,
          hadamardMat_mul_self]
      rw [h3, h4]
  rcases hcos with ⟨c₁, hc₁⟩
  refine ⟨(c₁.1, pauliMulLabel c₁.2 (phaseAct q)), fun A ↦ ?_⟩
  have h1 : clifford1Mat (c₁.1, pauliMulLabel c₁.2 (phaseAct q)) * A *
      (clifford1Mat (c₁.1, pauliMulLabel c₁.2 (phaseAct q)))ᴴ =
      cosetMat c₁.1 * ((pauliMat c₁.2 * pauliMat (phaseAct q)) * A *
        (pauliMat c₁.2 * pauliMat (phaseAct q))ᴴ) * (cosetMat c₁.1)ᴴ := by
    have hconj := conj_eq_of_pauliMat_eq (pauliMulLabel_conj_pauliMat c₁.2 (phaseAct q)) A
    calc clifford1Mat (c₁.1, pauliMulLabel c₁.2 (phaseAct q)) * A *
          (clifford1Mat (c₁.1, pauliMulLabel c₁.2 (phaseAct q)))ᴴ
        = cosetMat c₁.1 * (pauliMat (pauliMulLabel c₁.2 (phaseAct q)) * A *
            (pauliMat (pauliMulLabel c₁.2 (phaseAct q)))ᴴ) * (cosetMat c₁.1)ᴴ := by
          simp only [clifford1Mat_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = cosetMat c₁.1 * ((pauliMat c₁.2 * pauliMat (phaseAct q)) * A *
            (pauliMat c₁.2 * pauliMat (phaseAct q))ᴴ) * (cosetMat c₁.1)ᴴ := by rw [hconj]
  have h2 : cosetMat c₁.1 * ((pauliMat c₁.2 * pauliMat (phaseAct q)) * A *
        (pauliMat c₁.2 * pauliMat (phaseAct q))ᴴ) * (cosetMat c₁.1)ᴴ =
      clifford1Mat c₁ * (pauliMat (phaseAct q) * A * (pauliMat (phaseAct q))ᴴ) *
        (clifford1Mat c₁)ᴴ := by
    simp only [clifford1Mat_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, h2, ← hc₁]
  have h3 : (cosetMat g * phaseMat) * (pauliMat (phaseAct q) * A * (pauliMat (phaseAct q))ᴴ) *
        (cosetMat g * phaseMat)ᴴ =
      cosetMat g * ((phaseMat * pauliMat (phaseAct q)) * A *
        (phaseMat * pauliMat (phaseAct q))ᴴ) * (cosetMat g)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h3, ← phaseMat_conj_eq_right q A]
  simp only [clifford1Mat_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
private lemma exists_clifford1_mul_pauli (c : Clifford1) (q : PauliOp) :
    ∃ c' : Clifford1, ∀ A : Matrix (Fin 2) (Fin 2) ℂ, clifford1Mat c' * A * (clifford1Mat c')ᴴ =
      clifford1Mat c * (pauliMat q * A * (pauliMat q)ᴴ) * (clifford1Mat c)ᴴ := by
  refine ⟨(c.1, pauliMulLabel c.2 q), fun A ↦ ?_⟩
  have hconj := conj_eq_of_pauliMat_eq (pauliMulLabel_conj_pauliMat c.2 q) A
  calc clifford1Mat (c.1, pauliMulLabel c.2 q) * A * (clifford1Mat (c.1, pauliMulLabel c.2 q))ᴴ
      = cosetMat c.1 * (pauliMat (pauliMulLabel c.2 q) * A *
          (pauliMat (pauliMulLabel c.2 q))ᴴ) * (cosetMat c.1)ᴴ := by
        simp only [clifford1Mat_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = cosetMat c.1 * ((pauliMat c.2 * pauliMat q) * A *
          (pauliMat c.2 * pauliMat q)ᴴ) * (cosetMat c.1)ᴴ := by rw [hconj]
    _ = clifford1Mat c * (pauliMat q * A * (pauliMat q)ᴴ) * (clifford1Mat c)ᴴ := by
        simp only [clifford1Mat_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
private lemma exists_clifford1_mul (c c₀ : Clifford1) :
    ∃ c' : Clifford1, ∀ A : Matrix (Fin 2) (Fin 2) ℂ, clifford1Mat c' * A * (clifford1Mat c')ᴴ =
      clifford1Mat c * (clifford1Mat c₀ * A * (clifford1Mat c₀)ᴴ) * (clifford1Mat c)ᴴ := by
  have hcos : ∃ c₁ : Clifford1, ∀ A,
      clifford1Mat c₁ * A * (clifford1Mat c₁)ᴴ =
        clifford1Mat c * (cosetMat c₀.1 * A * (cosetMat c₀.1)ᴴ) * (clifford1Mat c)ᴴ := by
    cases c₀.1
    · exact ⟨c, fun A ↦ by simp⟩
    · exact exists_clifford1_mul_had c
    · exact exists_clifford1_mul_phase c
    · obtain ⟨c₁, h₁⟩ := exists_clifford1_mul_had c
      obtain ⟨c₂, h₂⟩ := exists_clifford1_mul_phase c₁
      exact ⟨c₂, fun A ↦ by
        rw [h₂, h₁, cosetMat_hadPhase]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
    · obtain ⟨c₁, h₁⟩ := exists_clifford1_mul_phase c
      obtain ⟨c₂, h₂⟩ := exists_clifford1_mul_had c₁
      exact ⟨c₂, fun A ↦ by
        rw [h₂, h₁, cosetMat_phaseHad]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
    · obtain ⟨c₁, h₁⟩ := exists_clifford1_mul_had c
      obtain ⟨c₂, h₂⟩ := exists_clifford1_mul_phase c₁
      obtain ⟨c₃, h₃⟩ := exists_clifford1_mul_had c₂
      exact ⟨c₃, fun A ↦ by
        rw [h₃, h₂, h₁, cosetMat_hadPhaseHad]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
  rcases hcos with ⟨c₁, hc₁⟩
  obtain ⟨c₂, hc₂⟩ := exists_clifford1_mul_pauli c₁ c₀.2
  refine ⟨c₂, fun A ↦ ?_⟩
  rw [hc₂, hc₁]
  simp only [clifford1Mat_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Projective right-multiplication closure of `Clifford1` on $2 \times 2$ conjugation. -/
theorem clifford1_conj_right_perm (c₀ : Clifford1) :
    ∃ e : Equiv.Perm Clifford1, ∀ (c : Clifford1) (A : Matrix (Fin 2) (Fin 2) ℂ),
      clifford1Mat (e c) * A * (clifford1Mat (e c))ᴴ =
        clifford1Mat c * (clifford1Mat c₀ * A * (clifford1Mat c₀)ᴴ) * (clifford1Mat c)ᴴ := by
  classical choose f hf using fun c ↦ exists_clifford1_mul c c₀
  have hinj : Function.Injective f := fun c₁ c₂ hfc ↦ clifford1_conj_injective fun B ↦ by
    have h := (hfc ▸ hf c₁ ((clifford1Mat c₀)ᴴ * B * clifford1Mat c₀)).symm.trans
      (hf c₂ ((clifford1Mat c₀)ᴴ * B * clifford1Mat c₀))
    rwa [(unitary_conj_inv (clifford1Mat_mem_unitaryGroup c₀) B).1] at h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-- Projective left-multiplication closure of `Clifford1` on $2 \times 2$ conjugation. -/
theorem clifford1_conj_left_perm (c₀ : Clifford1) :
    ∃ e : Equiv.Perm Clifford1, ∀ (c : Clifford1) (A : Matrix (Fin 2) (Fin 2) ℂ),
      clifford1Mat (e c) * A * (clifford1Mat (e c))ᴴ =
        clifford1Mat c₀ * (clifford1Mat c * A * (clifford1Mat c)ᴴ) * (clifford1Mat c₀)ᴴ := by
  classical choose f hf using fun c ↦ exists_clifford1_mul c₀ c
  have hinj : Function.Injective f := fun c₁ c₂ hfc ↦ clifford1_conj_injective fun B ↦ by
    have h := congrArg (fun M ↦ (clifford1Mat c₀)ᴴ * M * clifford1Mat c₀)
      ((hfc ▸ hf c₁ B).symm.trans (hf c₂ B))
    simpa only [(unitary_conj_inv (clifford1Mat_mem_unitaryGroup c₀) _).2] using h
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-- Tensor-product $N$-qubit local Clifford unitary $\bigotimes_{j=0}^{N-1} U_{c_j}$. -/
noncomputable def cliffordStringOp {N : ℕ} (c : Fin N → Clifford1) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := Matrix.piKronecker fun j ↦ clifford1Mat (c j)

lemma cliffordStringOp_def {N : ℕ} (c : Fin N → Clifford1) :
    cliffordStringOp c = Matrix.piKronecker fun j ↦ clifford1Mat (c j) := by rfl

/-- Every $N$-qubit local Clifford operator `cliffordStringOp c` is unitary. -/
theorem cliffordStringOp_mem_unitaryGroup {N : ℕ} (c : Fin N → Clifford1) :
    cliffordStringOp c ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; unfold cliffordStringOp
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, show
    (fun j : Fin N ↦ clifford1Mat (c j) * (clifford1Mat (c j))ᴴ) = fun _ ↦ 1 from funext fun j ↦ by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (clifford1Mat_mem_unitaryGroup (c j)),
    Matrix.piKronecker_one]

lemma cliffordStringOp_conj_pauliStringOp {N : ℕ} (c : Fin N → Clifford1)
    (P : PauliString N) :
    (∏ j : Fin N, (clifford1Sign (c j) (P j) : ℂ)) *
        (∏ j : Fin N, (clifford1Sign (c j) (P j) : ℂ)) = 1 ∧
      cliffordStringOp c * pauliStringOp P * (cliffordStringOp c)ᴴ =
        (∏ j : Fin N, (clifford1Sign (c j) (P j) : ℂ)) •
          pauliStringOp (fun j ↦ clifford1Act (c j) (P j)) := by
  refine ⟨by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ by
      rcases clifford1Sign_eq_one_or_neg_one (c j) (P j) with h1 | h1 <;> simp [h1], ?_⟩
  unfold cliffordStringOp; rw [pauliStringOp_def, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul]; simp_rw [clifford1Mat_conj_pauliMat_exact]
  ext x y; simp [pauliStringOp_apply, Finset.prod_mul_distrib]

/-- Conjugating an $N$-qubit Pauli string by `cliffordStringOp c` yields a signed Pauli string
with sign `ε ∈ {1, -1}`. -/
theorem cliffordStringOp_conj_pauliStringOp_exists {N : ℕ} (c : Fin N → Clifford1)
    (P : PauliString N) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      cliffordStringOp c * pauliStringOp P * (cliffordStringOp c)ᴴ =
        (ε : ℂ) • pauliStringOp (fun j ↦ clifford1Act (c j) (P j)) := by
  refine ⟨∏ j : Fin N, clifford1Sign (c j) (P j), ?_, ?_⟩
  · have hprod : ∀ S : Finset (Fin N), (∏ j ∈ S, clifford1Sign (c j) (P j)) = 1 ∨
        (∏ j ∈ S, clifford1Sign (c j) (P j)) = -1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => left; simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        rcases clifford1Sign_eq_one_or_neg_one (c a) (P a) with h1 | h1 <;>
          rcases ih with h2 | h2 <;> simp [h1, h2]
    exact hprod Finset.univ
  · simpa using (cliffordStringOp_conj_pauliStringOp c P).2


end Papers.arxiv_2402_17911
