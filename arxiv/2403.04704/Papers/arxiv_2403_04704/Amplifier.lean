module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei
   Zhang, Xin Wang, "Quantum Algorithm for Reversing Unknown Unitary Evolutions",
   arXiv:2403.04704, https://arxiv.org/abs/2403.04704. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04704.DualRelations
public import Papers.arxiv_2403_04704.QubitGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duality-Based Amplitude Amplifiers and Theorem S7

This module formalizes the general duality-based amplitude amplifier $\mathcal{A}(U)$ and the
tunable fixed-point amplifier $\mathcal{A}_{\alpha,\theta}(U)$ of `arXiv:2403.04704`, proving
Lemma S4 (`\label{lem:oracle_d}`, `main.tex:945-977`), Corollary S5 (`\label{cor:C^m}`,
`main.tex:1035-1040`), Lemma S6 (`\label{lem:mod}`, `main.tex:1094-1115`), Remark 3
(`main.tex:1158-1160`), and Theorem S7 (`\label{thm:conclusion}`, `main.tex:1165-1171`).

## Main definitions

* `Papers.arxiv_2403_04704.gateG`, `gateGPrime`, `gateGDoublePrime`: controlled gates $G$,
  $G_\alpha'$, and $G_\alpha''$.
* `Papers.arxiv_2403_04704.amp`, `ampMod`: general and tunable amplitude amplifiers.
* `Papers.arxiv_2403_04704.quraSteps`, `quraAlpha`: step count
  $m = \lceil \pi / (2\Delta_d) \rceil - 1$ and final parameter
  $\alpha = \cos\Delta_d / \sin(m\Delta_d)$.

## Main results

* `Papers.arxiv_2403_04704.lem_oracle_d_psiZero`, `lem_oracle_d_psiPerp`,
  `lem_oracle_d_rotation`: Lemma S4.
* `Papers.arxiv_2403_04704.cor_amp_pow`: Corollary S5.
* `Papers.arxiv_2403_04704.lem_mod`, `lem_mod_paper_arctan`: Lemma S6.
* `Papers.arxiv_2403_04704.rem_mod_alpha_one`: Remark 3 ($\alpha = 1$ degeneration).
* `Papers.arxiv_2403_04704.thm_conclusion`: Theorem S7.
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix Finset
open scoped Kronecker

/-! ### Controlled gates `G`, `G'_α`, `G''_α`, and `liftLeft` to `Bool × ((G × G) × G)` -/

section LiftLeftBasic

variable {G : Type*} [DecidableEq G]

/-- Ancilla-controlled gate `|1⟩⟨1| ⊗ F + |0⟩⟨0| ⊗ 𝟙` on `Bool × (G × G)`. -/
def ctrlGateOnOne (F : Matrix (G × G) (G × G) ℂ) :
    Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ :=
  projBool true ⊗ₖ F + projBool false ⊗ₖ (1 : Matrix (G × G) (G × G) ℂ)

/-- Reassociating lift of an operator `A` on `Bool × (G × G)` to `A ⊗ 𝟙_G` on
`Bool × ((G × G) × G)`. -/
def liftLeft (A : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ) :
    Matrix (Bool × ((G × G) × G)) (Bool × ((G × G) × G)) ℂ :=
  (A ⊗ₖ (1 : Matrix G G ℂ)).submatrix
    (Equiv.prodAssoc Bool (G × G) G).symm (Equiv.prodAssoc Bool (G × G) G).symm

@[simp]
theorem liftLeft_apply (A : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ)
    (b c : Bool) (p q : G × G) (i j : G) :
    liftLeft A (b, (p, i)) (c, (q, j)) = A (b, p) (c, q) * (if i = j then 1 else 0) := by
  simp [liftLeft, Matrix.one_apply]

theorem liftLeft_kronecker (Q : Matrix Bool Bool ℂ) (F : Matrix (G × G) (G × G) ℂ) :
    liftLeft (Q ⊗ₖ F) = Q ⊗ₖ (F ⊗ₖ (1 : Matrix G G ℂ)) := by
  ext ⟨b, ⟨p, i⟩⟩ ⟨c, ⟨q, j⟩⟩
  simp [liftLeft_apply, Matrix.one_apply]

theorem liftLeft_add (A B : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ) :
    liftLeft (A + B) = liftLeft A + liftLeft B := by
  ext ⟨b, ⟨p, i⟩⟩ ⟨c, ⟨q, j⟩⟩
  by_cases h : i = j <;> simp [liftLeft_apply, h]

theorem liftLeft_one : liftLeft (1 : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ) = 1 := by
  ext ⟨b, ⟨p, i⟩⟩ ⟨c, ⟨q, j⟩⟩
  by_cases hb : b = c <;> by_cases hp : p = q <;> by_cases hi : i = j <;>
    simp [liftLeft_apply, Matrix.one_apply, hb, hp, hi]

theorem liftLeft_conjTranspose (A : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ) :
    liftLeft Aᴴ = (liftLeft A)ᴴ := by
  ext ⟨b, ⟨p, i⟩⟩ ⟨c, ⟨q, j⟩⟩
  simp only [liftLeft_apply, Matrix.conjTranspose_apply, star_mul']
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h; simp [h, h']

theorem ctrlGateOnOne_conjTranspose (F : Matrix (G × G) (G × G) ℂ) :
    (ctrlGateOnOne F)ᴴ = ctrlGateOnOne Fᴴ := by
  unfold ctrlGateOnOne
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, projBool_conjTranspose,
    Matrix.conjTranspose_one]

end LiftLeftBasic

section AmpGates

/-- Qubit-controlled gate `((Q - 𝟙) ⊗ |0⟩⟨0|_{d^2} + 𝟙)` on `Bool × (G × G)`. -/
def ctrlQubitOnZero (G : Type*) [Zero G] [DecidableEq G]
    (Q : Matrix Bool Bool ℂ) : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ :=
  (Q - (1 : Matrix Bool Bool ℂ)) ⊗ₖ ketBra (zeroVec (G × G)) (zeroVec (G × G)) + 1

variable {G : Type*} [Fintype G] [Zero G] [DecidableEq G]

/-- Gate `G` of Lemma S4 (`main.tex:952`):
`G = (|1⟩⟨1| ⊗ F + |0⟩⟨0| ⊗ 𝟙) · ((X - 𝟙) ⊗ |0⟩⟨0|_{d^2} + 𝟙)`. -/
noncomputable def gateG (F : Matrix (G × G) (G × G) ℂ) :
    Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ :=
  ctrlGateOnOne F * ctrlQubitOnZero G Cslib.Quantum.pauliX

/-- Gate `G'_α` of Lemma S6 (`main.tex:1101`):
`G'_α = (|1⟩⟨1| ⊗ F_α + |0⟩⟨0| ⊗ 𝟙) · ((X - 𝟙) ⊗ |0⟩⟨0|_{d^2} + 𝟙)`. -/
noncomputable def gateGPrime (Fα : Matrix (G × G) (G × G) ℂ) :
    Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ :=
  ctrlGateOnOne Fα * ctrlQubitOnZero G Cslib.Quantum.pauliX

/-- Repaired gate `G''_α` of Lemma S6 (`main.tex:1102`):
`G''_α = ((Z · R_y(t) - 𝟙) ⊗ |0⟩⟨0|_{d^2} + 𝟙) · (|1⟩⟨1| ⊗ F† + |0⟩⟨0| ⊗ 𝟙)`. -/
noncomputable def gateGDoublePrime (F : Matrix (G × G) (G × G) ℂ) (t : ℝ) :
    Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ :=
  ctrlQubitOnZero G (Cslib.Quantum.pauliZ * ryGate t) * ctrlGateOnOne Fᴴ

omit [Fintype G] in
theorem ctrlQubitOnZero_eq_sub_add_one (Q : Matrix Bool Bool ℂ) :
    ctrlQubitOnZero G Q =
      (Q - (1 : Matrix Bool Bool ℂ)) ⊗ₖ ketBra (zeroVec (G × G)) (zeroVec (G × G)) + 1 := by
  rfl

theorem gateG_eq_mul (F : Matrix (G × G) (G × G) ℂ) :
    gateG F = ctrlGateOnOne F * ctrlQubitOnZero G Cslib.Quantum.pauliX := by
  rfl

theorem gateGPrime_eq_mul (Fα : Matrix (G × G) (G × G) ℂ) :
    gateGPrime Fα = ctrlGateOnOne Fα * ctrlQubitOnZero G Cslib.Quantum.pauliX := by
  rfl

theorem gateGDoublePrime_eq_mul (F : Matrix (G × G) (G × G) ℂ) (t : ℝ) :
    gateGDoublePrime F t =
      ctrlQubitOnZero G (Cslib.Quantum.pauliZ * ryGate t) * ctrlGateOnOne Fᴴ := by
  rfl

omit [Zero G] in
theorem liftLeft_mul (A B : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ) :
    liftLeft (A * B) = liftLeft A * liftLeft B := by
  unfold liftLeft
  have h : (A * B) ⊗ₖ (1 : Matrix G G ℂ) =
      (A ⊗ₖ (1 : Matrix G G ℂ)) * (B ⊗ₖ (1 : Matrix G G ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [h, Matrix.submatrix_mul_equiv]

omit [Zero G] in
theorem liftLeft_mem_unitaryGroup {A : Matrix (Bool × (G × G)) (Bool × (G × G)) ℂ}
    (hA : A ∈ unitaryGroup (Bool × (G × G)) ℂ) :
    liftLeft A ∈ unitaryGroup (Bool × ((G × G) × G)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← liftLeft_conjTranspose,
    ← liftLeft_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hA,
    liftLeft_one]

omit [Fintype G] in
theorem ctrlQubitOnZero_eq_proj_decomp (Q : Matrix Bool Bool ℂ) :
    ctrlQubitOnZero G Q =
      Q ⊗ₖ ketBra (zeroVec (G × G)) (zeroVec (G × G)) +
      (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - ketBra (zeroVec (G × G)) (zeroVec (G × G))) := by
  ext ⟨b, p⟩ ⟨c, q⟩
  simp only [ctrlQubitOnZero, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply,
    Matrix.one_apply, ketBra_apply, zeroVec_apply]
  by_cases hbc : b = c <;> by_cases hpq : p = q <;> by_cases hp0 : p = 0 <;>
    by_cases hq0 : q = 0 <;> simp [hbc, hpq, hp0, hq0]

omit [Fintype G] in
theorem ctrlQubitOnZero_conjTranspose (Q : Matrix Bool Bool ℂ) :
    (ctrlQubitOnZero G Q)ᴴ = ctrlQubitOnZero G Qᴴ := by
  unfold ctrlQubitOnZero
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, ketBra_conjTranspose]

theorem ctrlQubitOnZero_mem_unitaryGroup {Q : Matrix Bool Bool ℂ}
    (hQ : Q ∈ unitaryGroup Bool ℂ) :
    ctrlQubitOnZero G Q ∈ unitaryGroup (Bool × (G × G)) ℂ := by
  have hP2 : ketBra (zeroVec (G × G)) (zeroVec (G × G)) *
      ketBra (zeroVec (G × G)) (zeroVec (G × G)) =
      ketBra (zeroVec (G × G)) (zeroVec (G × G)) := by
    simp [ketBra_mul_ketBra, star_zeroVec_dot_zeroVec]
  have hQstar : Q * Qᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ctrlQubitOnZero_conjTranspose,
    ctrlQubitOnZero_eq_proj_decomp, ctrlQubitOnZero_eq_proj_decomp]
  set P := ketBra (zeroVec (G × G)) (zeroVec (G × G))
  have hP1 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP2, sub_self]
  have h1P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP2, sub_self]
  have h1P2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, hP2]
    abel
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, hQstar, hP2, hP1, h1P, h1P2,
    one_mul, mul_one, Matrix.kronecker_zero, add_zero, zero_add, ← Matrix.kronecker_add,
    add_sub_cancel, Matrix.one_kronecker_one]

omit [Zero G] in
theorem ctrlGateOnOne_mem_unitaryGroup {F : Matrix (G × G) (G × G) ℂ}
    (hF : F ∈ unitaryGroup (G × G) ℂ) :
    ctrlGateOnOne F ∈ unitaryGroup (Bool × (G × G)) ℂ := by
  have hFstar : F * Fᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hF
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ctrlGateOnOne_conjTranspose]
  unfold ctrlGateOnOne
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, projBool_mul_self,
    show projBool true * projBool false = 0 from projBool_mul_not true,
    show projBool false * projBool true = 0 from projBool_mul_not false,
    hFstar, Matrix.zero_kronecker, Matrix.mul_one, add_zero, zero_add, ← Matrix.add_kronecker]
  rw [add_comm (projBool true) (projBool false), projBool_add_not, Matrix.one_kronecker_one]

theorem gateG_mem_unitaryGroup {F : Matrix (G × G) (G × G) ℂ}
    (hF : F ∈ unitaryGroup (G × G) ℂ) :
    gateG F ∈ unitaryGroup (Bool × (G × G)) ℂ :=
  mul_mem (ctrlGateOnOne_mem_unitaryGroup hF)
    (ctrlQubitOnZero_mem_unitaryGroup Cslib.Quantum.pauliX_mem_unitaryGroup)

theorem gateGPrime_mem_unitaryGroup {Fα : Matrix (G × G) (G × G) ℂ}
    (hFα : Fα ∈ unitaryGroup (G × G) ℂ) :
    gateGPrime Fα ∈ unitaryGroup (Bool × (G × G)) ℂ :=
  mul_mem (ctrlGateOnOne_mem_unitaryGroup hFα)
    (ctrlQubitOnZero_mem_unitaryGroup Cslib.Quantum.pauliX_mem_unitaryGroup)

theorem gateGDoublePrime_mem_unitaryGroup {F : Matrix (G × G) (G × G) ℂ}
    (hF : F ∈ unitaryGroup (G × G) ℂ) (t : ℝ) :
    gateGDoublePrime F t ∈ unitaryGroup (Bool × (G × G)) ℂ := by
  have hFstar : Fᴴ ∈ unitaryGroup (G × G) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hF
  exact mul_mem
    (ctrlQubitOnZero_mem_unitaryGroup
      (mul_mem Cslib.Quantum.pauliZ_mem_unitaryGroup (ryGate_mem_unitaryGroup t)))
    (ctrlGateOnOne_mem_unitaryGroup hFstar)

/-- At `t = -π`, `gateGDoublePrime F (-π) = (gateG F)ᴴ` (Remark 3, `main.tex:1158-1160`). -/
theorem gateGDoublePrime_neg_pi (F : Matrix (G × G) (G × G) ℂ) :
    gateGDoublePrime F (-Real.pi) = (gateG F)ᴴ := by
  unfold gateGDoublePrime gateG
  rw [pauliZ_mul_ryGate_neg_pi, Matrix.conjTranspose_mul, ctrlGateOnOne_conjTranspose,
    ctrlQubitOnZero_conjTranspose, Cslib.Quantum.pauliX_isHermitian.eq]

/-! ### Action of `liftLeft` controlled gates on `|b⟩ ⊗ M` -/

theorem liftLeft_ctrlQubitOnZero_mul_ket0 (Q : Matrix Bool Bool ℂ) (v : Bool → ℂ)
    (A : Matrix G G ℂ) :
    liftLeft (ctrlQubitOnZero G Q) *
      (ketTensorId (ι := (G × G) × G) v * (ketTensorId (ι := G) (zeroVec (G × G)) * A)) =
      ketTensorId (ι := (G × G) × G) (Q *ᵥ v) *
        (ketTensorId (ι := G) (zeroVec (G × G)) * A) := by
  rw [ctrlQubitOnZero, liftLeft_add, liftLeft_kronecker, liftLeft_one, Matrix.add_mul,
    Matrix.one_mul, ← Matrix.mul_assoc, kronecker_mul_ketTensorId, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ketBra _ _ ⊗ₖ _), ketBra_mul_ketTensorId, star_zeroVec_dot_zeroVec,
    one_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hsub : Q *ᵥ v - v = Q *ᵥ v + (-1 : ℂ) • v := by ext b; simp [sub_eq_add_neg]
  rw [hsub, ketTensorId_add, ketTensorId_smul, Matrix.add_mul, Matrix.smul_mul]
  simp only [neg_smul, one_smul]
  abel

theorem liftLeft_ctrlQubitOnZero_mul_orth (Q : Matrix Bool Bool ℂ) (v : Bool → ℂ)
    (M : Matrix ((G × G) × G) G ℂ) (hM : ∀ i j : G, M (0, i) j = 0) :
    liftLeft (ctrlQubitOnZero G Q) * (ketTensorId (ι := (G × G) × G) v * M) =
      ketTensorId (ι := (G × G) × G) v * M := by
  have hzero : (ketBra (zeroVec (G × G)) (zeroVec (G × G)) ⊗ₖ (1 : Matrix G G ℂ)) * M = 0 := by
    ext ⟨p, i⟩ j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hq : q = 0
    · subst hq; simp [hM k j]
    · simp [hq]
  rw [ctrlQubitOnZero, liftLeft_add, liftLeft_kronecker, liftLeft_one, Matrix.add_mul,
    Matrix.one_mul, ← Matrix.mul_assoc, kronecker_mul_ketTensorId, Matrix.mul_assoc, hzero,
    Matrix.mul_zero, zero_add]

omit [Zero G] in
theorem liftLeft_ctrlGateOnOne_mul_false (F : Matrix (G × G) (G × G) ℂ)
    (M : Matrix ((G × G) × G) G ℂ) :
    liftLeft (ctrlGateOnOne F) * (ketTensorId (ι := (G × G) × G) (ketBool false) * M) =
      ketTensorId (ι := (G × G) × G) (ketBool false) * M := by
  rw [ctrlGateOnOne, liftLeft_add, liftLeft_kronecker, liftLeft_kronecker, Matrix.add_mul,
    ← Matrix.mul_assoc, kronecker_mul_ketTensorId, projBool_mulVec_true_false,
    ← Matrix.mul_assoc, kronecker_mul_ketTensorId, projBool_mulVec_self false,
    Matrix.one_kronecker_one, Matrix.mul_one]
  have h0 : ketTensorId (ι := (G × G) × G) (0 : Bool → ℂ) = 0 := by
    ext ⟨b, p⟩ q; simp
  rw [h0, Matrix.zero_mul, Matrix.zero_mul, zero_add]

omit [Zero G] in
theorem liftLeft_ctrlGateOnOne_mul_true (F : Matrix (G × G) (G × G) ℂ)
    (M : Matrix ((G × G) × G) G ℂ) :
    liftLeft (ctrlGateOnOne F) * (ketTensorId (ι := (G × G) × G) (ketBool true) * M) =
      ketTensorId (ι := (G × G) × G) (ketBool true) *
        ((F ⊗ₖ (1 : Matrix G G ℂ)) * M) := by
  rw [ctrlGateOnOne, liftLeft_add, liftLeft_kronecker, liftLeft_kronecker, Matrix.add_mul,
    ← Matrix.mul_assoc, kronecker_mul_ketTensorId, projBool_mulVec_self true,
    ← Matrix.mul_assoc, kronecker_mul_ketTensorId, projBool_mulVec_false_true]
  have h0 : ketTensorId (ι := (G × G) × G) (0 : Bool → ℂ) = 0 := by
    ext ⟨b, p⟩ q; simp
  rw [h0, Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.mul_assoc]

theorem kronecker_mul_ketTensorId_mul {α β ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (A : Matrix β α ℂ) (B : Matrix ι ι ℂ) (v : α → ℂ) (M : Matrix ι κ ℂ) :
    (A ⊗ₖ B) * (ketTensorId (ι := ι) v * M) = ketTensorId (ι := ι) (A *ᵥ v) * (B * M) := by
  rw [← Matrix.mul_assoc, kronecker_mul_ketTensorId, Matrix.mul_assoc]

/-! ### Generalized Duality-Based Amplitude Amplification Engine (with optional global phase `c`) -/

/-- General duality-based amplifier operator
$\mathcal{A}(E, D) = (\mathbbm{1} \otimes E)(G^\dagger \otimes \mathbbm{1})
(X \otimes D)(G \otimes \mathbbm{1})$ (`main.tex:953`). -/
noncomputable def ampGeneralOp (F : Matrix (G × G) (G × G) ℂ)
    (E D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    Matrix (Bool × ((G × G) × G)) (Bool × ((G × G) × G)) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) * liftLeft (gateG F)ᴴ *
    (Cslib.Quantum.pauliX ⊗ₖ D) * liftLeft (gateG F)

/-- Tunable fixed-point duality-based amplifier operator
$\mathcal{A}_{\alpha,\theta}(E, D) = (\mathbbm{1} \otimes E)(G_\alpha'' \otimes \mathbbm{1})
(X \otimes D)(G_\alpha' \otimes \mathbbm{1})$ (`main.tex:1103`). -/
noncomputable def ampModOp (F Fα : Matrix (G × G) (G × G) ℂ) (t : ℝ)
    (E D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    Matrix (Bool × ((G × G) × G)) (Bool × ((G × G) × G)) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) * liftLeft (gateGDoublePrime F t) *
    (Cslib.Quantum.pauliX ⊗ₖ D) * liftLeft (gateGPrime Fα)

/-- Target state operator
$\ket{\Psi_0} = \ket{0} \otimes D^\dagger(\ket{0}_{d^2} \otimes \mathbbm{1})$
(`main.tex:954`). -/
def psiZeroOp (D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    Matrix (Bool × ((G × G) × G)) G ℂ :=
  ketTensorId (ι := (G × G) × G) (ketBool false) *
    (Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)))

/-- Orthogonal state operator
$\ket{\Psi_\perp} = \ket{0} \otimes D^\dagger(\ket{0^\perp}_{d^2} \otimes \mathbbm{1})$
(`main.tex:955`). -/
noncomputable def psiPerpOp (D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    Matrix (Bool × ((G × G) × G)) G ℂ :=
  ketTensorId (ι := (G × G) × G) (ketBool false) *
    (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G))

theorem ampGeneralOp_eq_mul (F : Matrix (G × G) (G × G) ℂ)
    (E D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    ampGeneralOp F E D =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) * liftLeft (gateG F)ᴴ *
        (Cslib.Quantum.pauliX ⊗ₖ D) * liftLeft (gateG F) := by
  rfl

theorem ampModOp_eq_mul (F Fα : Matrix (G × G) (G × G) ℂ) (t : ℝ)
    (E D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    ampModOp F Fα t E D =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) * liftLeft (gateGDoublePrime F t) *
        (Cslib.Quantum.pauliX ⊗ₖ D) * liftLeft (gateGPrime Fα) := by
  rfl

theorem psiZeroOp_eq_mul (D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    psiZeroOp D =
      ketTensorId (ι := (G × G) × G) (ketBool false) *
        (Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))) := by
  rfl

theorem psiPerpOp_eq_mul (D : Matrix ((G × G) × G) ((G × G) × G) ℂ) :
    psiPerpOp D =
      ketTensorId (ι := (G × G) × G) (ketBool false) *
        (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G)) := by
  rfl

theorem ampGeneralOp_mem_unitaryGroup {F : Matrix (G × G) (G × G) ℂ}
    {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    (hF : F ∈ unitaryGroup (G × G) ℂ)
    (hE : E ∈ unitaryGroup ((G × G) × G) ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ) :
    ampGeneralOp F E D ∈ unitaryGroup (Bool × ((G × G) × G)) ℂ := by
  have hGstar : (gateG F)ᴴ ∈ unitaryGroup (Bool × (G × G)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (gateG_mem_unitaryGroup hF)
  exact mul_mem (mul_mem (mul_mem
    (kronecker_mem_unitaryGroup (one_mem _) hE)
    (liftLeft_mem_unitaryGroup hGstar))
    (kronecker_mem_unitaryGroup Cslib.Quantum.pauliX_mem_unitaryGroup hD))
    (liftLeft_mem_unitaryGroup (gateG_mem_unitaryGroup hF))

theorem ampModOp_mem_unitaryGroup {F Fα : Matrix (G × G) (G × G) ℂ} (t : ℝ)
    {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    (hF : F ∈ unitaryGroup (G × G) ℂ)
    (hFα : Fα ∈ unitaryGroup (G × G) ℂ)
    (hE : E ∈ unitaryGroup ((G × G) × G) ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ) :
    ampModOp F Fα t E D ∈ unitaryGroup (Bool × ((G × G) × G)) ℂ :=
  mul_mem (mul_mem (mul_mem
    (kronecker_mem_unitaryGroup (one_mem _) hE)
    (liftLeft_mem_unitaryGroup (gateGDoublePrime_mem_unitaryGroup hF t)))
    (kronecker_mem_unitaryGroup Cslib.Quantum.pauliX_mem_unitaryGroup hD))
    (liftLeft_mem_unitaryGroup (gateGPrime_mem_unitaryGroup hFα))

/-- Applying `(|0⟩ ⊗ 𝟙)†` on the left extracts the `0`-block of a matrix on `(G × G) × G`. -/
theorem ketTensorId_zero_conjTranspose_mul_apply (M : Matrix ((G × G) × G) G ℂ) (i j : G) :
    ((ketTensorId (ι := G) (zeroVec (G × G)))ᴴ * M) i j = M (0, i) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : G × G)]
  · rw [Finset.sum_eq_single i]
    · simp [Matrix.conjTranspose_apply]
    · intro k _ hk; simp [Matrix.conjTranspose_apply, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Matrix.conjTranspose_apply, hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- From `D†(|0⟩ ⊗ 𝟙) = |0⟩ ⊗ U†` and unitarity of `U, D`, deduce `D(|0⟩ ⊗ 𝟙) = |0⟩ ⊗ U`. -/
theorem decoder_mul_ketTensorId_zero
    {U : Matrix G G ℂ} {D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    (hU : U ∈ unitaryGroup G ℂ) (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) :
    D * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * U := by
  have hDD : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    D * ketTensorId (ι := G) (zeroVec (G × G))
        = D * (ketTensorId (ι := G) (zeroVec (G × G)) * (Uᴴ * U)) := by rw [hUU, Matrix.mul_one]
    _ = D * ((ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) * U) := by rw [Matrix.mul_assoc]
    _ = D * ((Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))) * U) := by rw [hD0]
    _ = (D * Dᴴ) * (ketTensorId (ι := G) (zeroVec (G × G)) * U) := by
        simp only [Matrix.mul_assoc]
    _ = ketTensorId (ι := G) (zeroVec (G × G)) * U := by rw [hDD, Matrix.one_mul]

/-- The `0`-block of `D · (|0^⊥⟩ ⊗ A)` vanishes whenever `D†(|0⟩ ⊗ 𝟙) = |0⟩ ⊗ U†`. -/
theorem decoder_mul_zeroPerp_zero_row
    {U : Matrix G G ℂ} {D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    (hG : 1 ≤ Fintype.card G)
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)
    (A : Matrix G G ℂ) (i j : G) :
    (D * (ketTensorId (ι := G) (zeroPerpVec G) * A)) (0, i) j = 0 := by
  have hrow : (ketTensorId (ι := G) (zeroVec (G × G)))ᴴ * D =
      U * (ketTensorId (ι := G) (zeroVec (G × G)))ᴴ := by
    have h := congr_arg Matrix.conjTranspose hD0
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hprod : (ketTensorId (ι := G) (zeroVec (G × G)))ᴴ *
      (D * (ketTensorId (ι := G) (zeroPerpVec G) * A)) = 0 := by
    rw [← Matrix.mul_assoc, hrow, Matrix.mul_assoc, ← Matrix.mul_assoc (ketTensorId _)ᴴ,
      ketTensorId_conjTranspose_mul, star_zeroVec_dot_zeroPerpVec hG, zero_smul,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [← ketTensorId_zero_conjTranspose_mul_apply
      (D * (ketTensorId (ι := G) (zeroPerpVec G) * A)) i j,
    hprod, Matrix.zero_apply]

/-- The `0`-block of `D† · (|0^⊥⟩ ⊗ 𝟙)` vanishes for unitary `U, D`. -/
theorem decoder_conjTranspose_mul_zeroPerp_zero_row
    {U : Matrix G G ℂ} {D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    (hG : 1 ≤ Fintype.card G)
    (hU : U ∈ unitaryGroup G ℂ) (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)
    (i j : G) :
    (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G)) (0, i) j = 0 := by
  have hD0' := decoder_mul_ketTensorId_zero hU hD hD0
  have hrow : (ketTensorId (ι := G) (zeroVec (G × G)))ᴴ * Dᴴ =
      Uᴴ * (ketTensorId (ι := G) (zeroVec (G × G)))ᴴ := by
    have h := congr_arg Matrix.conjTranspose hD0'
    simpa only [Matrix.conjTranspose_mul] using h
  have hprod : (ketTensorId (ι := G) (zeroVec (G × G)))ᴴ *
      (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G)) = 0 := by
    rw [← Matrix.mul_assoc, hrow, Matrix.mul_assoc, ketTensorId_conjTranspose_mul,
      star_zeroVec_dot_zeroPerpVec hG, zero_smul, Matrix.mul_zero]
  rw [← ketTensorId_zero_conjTranspose_mul_apply (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G)) i j,
    hprod, Matrix.zero_apply]

private theorem encoder_mul_decoder_zeroPerp_phase
    {U : Matrix G G ℂ} {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ} {c : ℂ}
    (hG : 2 ≤ Fintype.card G) (hU : U ∈ unitaryGroup G ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hED : E * ketTensorId (ι := G) (zeroVec (G × G)) =
      c • (Dᴴ * ketTensorId (ι := G) (plusVec (G × G))))
    (hDE : E * D * ketTensorId (ι := G) (plusVec (G × G)) =
      c • ketTensorId (ι := G) (zeroVec (G × G)))
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) :
    E * (D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ)) =
      c • ((Real.cos (deltaAngle (Fintype.card G)) : ℂ) •
          (Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))) -
        (Real.sin (deltaAngle (Fintype.card G)) : ℂ) •
          (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G))) := by
  set s : ℂ := (Real.sin (deltaAngle (Fintype.card G)) : ℂ)
  set cs : ℂ := (Real.cos (deltaAngle (Fintype.card G)) : ℂ)
  have hcos_ne : cs ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (cos_deltaAngle_pos hG))
  have hsin_sq : s ^ 2 + cs ^ 2 = 1 := by
    simp only [s, cs]
    exact_mod_cast Real.sin_sq_add_cos_sq (deltaAngle (Fintype.card G))
  have hD0' := decoder_mul_ketTensorId_zero hU hD hD0
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hplus := plusVec_eq_sin_zero_add_cos_zeroPerp hG
  have hzp : zeroPerpVec G = cs⁻¹ • plusVec (G × G) + (-(s * cs⁻¹)) • zeroVec (G × G) := by
    ext p
    have hp : plusVec (G × G) p = s * zeroVec (G × G) p + cs * zeroPerpVec G p := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hplus p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hcos_ne]
    linear_combination -hp
  have hED_exp : E * ketTensorId (ι := G) (zeroVec (G × G)) =
      c • (s • (Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))) +
        cs • (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G))) := by
    rw [hED, hplus, ketTensorId_add, ketTensorId_smul, ketTensorId_smul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul]
  have ht1 : E * (D * (ketTensorId (ι := G) (plusVec (G × G)) * Uᴴ)) =
      c • (Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))) := by
    calc
      E * (D * (ketTensorId (ι := G) (plusVec (G × G)) * Uᴴ))
          = (E * D * ketTensorId (ι := G) (plusVec (G × G))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (c • ketTensorId (ι := G) (zeroVec (G × G))) * Uᴴ := by rw [hDE]
      _ = c • (ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) := Matrix.smul_mul _ _ _
      _ = c • (Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))) := by rw [← hD0]
  have ht2 : E * (D * (ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)) =
      E * ketTensorId (ι := G) (zeroVec (G × G)) := by
    calc
      E * (D * (ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ))
          = E * ((D * ketTensorId (ι := G) (zeroVec (G × G))) * Uᴴ) := by rw [Matrix.mul_assoc]
      _ = E * ((ketTensorId (ι := G) (zeroVec (G × G)) * U) * Uᴴ) := by rw [hD0']
      _ = E * (ketTensorId (ι := G) (zeroVec (G × G)) * (U * Uᴴ)) := by rw [Matrix.mul_assoc]
      _ = E * ketTensorId (ι := G) (zeroVec (G × G)) := by rw [hUU', Matrix.mul_one]
  set A0 := Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))
  set Ap := Dᴴ * ketTensorId (ι := G) (zeroPerpVec G)
  have h1 : E * (D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ)) =
      cs⁻¹ • (c • A0) + (-(s * cs⁻¹)) • (c • (s • A0 + cs • Ap)) := by
    conv_lhs => rw [hzp]
    rw [ketTensorId_add, ketTensorId_smul, ketTensorId_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, ht1, ht2, hED_exp]
  rw [h1]
  have hcoeff1 : cs⁻¹ - s * cs⁻¹ * s = cs := by
    field_simp [hcos_ne]
    linear_combination -hsin_sq
  have hcoeff2 : s * cs⁻¹ * cs = s := by
    field_simp [hcos_ne]
  ext p j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
  linear_combination (c * A0 p j) * hcoeff1 - (c * Ap p j) * hcoeff2

/-- Generalized Lemma S4 on `|Ψ_0⟩` (with optional phase `c` on `E`). -/
theorem ampGeneralOp_psiZero_phase
    {U : Matrix G G ℂ} {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    {F : Matrix (G × G) (G × G) ℂ} {c : ℂ}
    (hG : 2 ≤ Fintype.card G) (hU : U ∈ unitaryGroup G ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hF0 : F *ᵥ zeroVec (G × G) = zeroPerpVec G)
    (hED : E * ketTensorId (ι := G) (zeroVec (G × G)) =
      c • (Dᴴ * ketTensorId (ι := G) (plusVec (G × G))))
    (hDE : E * D * ketTensorId (ι := G) (plusVec (G × G)) =
      c • ketTensorId (ι := G) (zeroVec (G × G)))
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) :
    ampGeneralOp F E D * psiZeroOp D =
      c • ((Real.cos (deltaAngle (Fintype.card G)) : ℂ) • psiZeroOp D -
        (Real.sin (deltaAngle (Fintype.card G)) : ℂ) • psiPerpOp D) := by
  have hG1 : 1 ≤ Fintype.card G := by omega
  have hstep1 :
      liftLeft (gateG F) * psiZeroOp D =
      ketTensorId (ι := (G × G) × G) (ketBool true) *
        (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ) := by
    unfold psiZeroOp
    rw [hD0, gateG, liftLeft_mul, Matrix.mul_assoc, liftLeft_ctrlQubitOnZero_mul_ket0,
      pauliX_mulVec_ketBool_false, liftLeft_ctrlGateOnOne_mul_true, ← Matrix.mul_assoc (F ⊗ₖ _),
      kronecker_one_mul_ketTensorId, hF0]
  have hstep2 :
      (Cslib.Quantum.pauliX ⊗ₖ D) *
        (ketTensorId (ι := (G × G) × G) (ketBool true) *
          (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ)) =
      ketTensorId (ι := (G × G) × G) (ketBool false) *
        (D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ)) := by
    rw [← Matrix.mul_assoc, kronecker_mul_ketTensorId, pauliX_mulVec_ketBool_true,
      Matrix.mul_assoc]
  have hstep3 :
      liftLeft (gateG F)ᴴ *
        (ketTensorId (ι := (G × G) × G) (ketBool false) *
          (D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ))) =
      ketTensorId (ι := (G × G) × G) (ketBool false) *
        (D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ)) := by
    rw [gateG, Matrix.conjTranspose_mul, ctrlQubitOnZero_conjTranspose,
      ctrlGateOnOne_conjTranspose, Cslib.Quantum.pauliX_isHermitian.eq, liftLeft_mul,
      Matrix.mul_assoc, liftLeft_ctrlGateOnOne_mul_false,
      liftLeft_ctrlQubitOnZero_mul_orth _ _ _ (decoder_mul_zeroPerp_zero_row hG1 hD0 Uᴴ)]
  calc
    ampGeneralOp F E D * psiZeroOp D
        = ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
            (liftLeft (gateG F)ᴴ *
              ((Cslib.Quantum.pauliX ⊗ₖ D) * (liftLeft (gateG F) * psiZeroOp D))) := by
          unfold ampGeneralOp
          simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
          (ketTensorId (ι := (G × G) × G) (ketBool false) *
            (D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ))) := by
          rw [hstep1, hstep2, hstep3]
    _ = ketTensorId (ι := (G × G) × G) (ketBool false) *
          (E * (D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ))) := by
          rw [← Matrix.mul_assoc, kronecker_mul_ketTensorId, Matrix.one_mulVec, Matrix.mul_assoc]
    _ = c • ((Real.cos (deltaAngle (Fintype.card G)) : ℂ) • psiZeroOp D -
          (Real.sin (deltaAngle (Fintype.card G)) : ℂ) • psiPerpOp D) := by
          rw [encoder_mul_decoder_zeroPerp_phase hG hU hD hED hDE hD0,
            Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]
          rfl

/-- Generalized Lemma S4 on `|Ψ_⊥⟩` (with optional phase `c` on `E`). -/
theorem ampGeneralOp_psiPerp_phase
    {U : Matrix G G ℂ} {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    {F : Matrix (G × G) (G × G) ℂ} {c : ℂ}
    (hG : 2 ≤ Fintype.card G) (hU : U ∈ unitaryGroup G ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hF : F ∈ unitaryGroup (G × G) ℂ)
    (hF0 : F *ᵥ zeroVec (G × G) = zeroPerpVec G)
    (hED : E * ketTensorId (ι := G) (zeroVec (G × G)) =
      c • (Dᴴ * ketTensorId (ι := G) (plusVec (G × G))))
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) :
    ampGeneralOp F E D * psiPerpOp D =
      c • ((Real.sin (deltaAngle (Fintype.card G)) : ℂ) • psiZeroOp D +
        (Real.cos (deltaAngle (Fintype.card G)) : ℂ) • psiPerpOp D) := by
  have hG1 : 1 ≤ Fintype.card G := by omega
  have hFstar0 : Fᴴ *ᵥ zeroPerpVec G = zeroVec (G × G) := by
    rw [← hF0, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hF, Matrix.one_mulVec]
  have hstep1 : liftLeft (gateG F) * psiPerpOp D = psiPerpOp D := by
    unfold psiPerpOp
    rw [gateG, liftLeft_mul, Matrix.mul_assoc,
      liftLeft_ctrlQubitOnZero_mul_orth _ _ _
        (decoder_conjTranspose_mul_zeroPerp_zero_row hG1 hU hD hD0),
      liftLeft_ctrlGateOnOne_mul_false]
  have hstep2 :
      (Cslib.Quantum.pauliX ⊗ₖ D) * psiPerpOp D =
      ketTensorId (ι := (G × G) × G) (ketBool true) *
        ketTensorId (ι := G) (zeroPerpVec G) := by
    unfold psiPerpOp
    rw [← Matrix.mul_assoc, kronecker_mul_ketTensorId, pauliX_mulVec_ketBool_false,
      Matrix.mul_assoc, ← Matrix.mul_assoc D, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp hD, Matrix.one_mul]
  have hstep3 :
      liftLeft (gateG F)ᴴ *
        (ketTensorId (ι := (G × G) × G) (ketBool true) *
          ketTensorId (ι := G) (zeroPerpVec G)) =
      ketTensorId (ι := (G × G) × G) (ketBool false) *
        ketTensorId (ι := G) (zeroVec (G × G)) := by
    rw [gateG, Matrix.conjTranspose_mul, ctrlQubitOnZero_conjTranspose,
      ctrlGateOnOne_conjTranspose, Cslib.Quantum.pauliX_isHermitian.eq, liftLeft_mul,
      Matrix.mul_assoc, liftLeft_ctrlGateOnOne_mul_true, kronecker_one_mul_ketTensorId, hFstar0]
    have h1 : ketTensorId (ι := G) (zeroVec (G × G)) =
        ketTensorId (ι := G) (zeroVec (G × G)) * (1 : Matrix G G ℂ) := (Matrix.mul_one _).symm
    rw [h1, liftLeft_ctrlQubitOnZero_mul_ket0, pauliX_mulVec_ketBool_true, Matrix.mul_one]
  calc
    ampGeneralOp F E D * psiPerpOp D
        = ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
            (liftLeft (gateG F)ᴴ *
              ((Cslib.Quantum.pauliX ⊗ₖ D) * (liftLeft (gateG F) * psiPerpOp D))) := by
          unfold ampGeneralOp
          simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
          (ketTensorId (ι := (G × G) × G) (ketBool false) *
            ketTensorId (ι := G) (zeroVec (G × G))) := by
          rw [hstep1, hstep2, hstep3]
    _ = ketTensorId (ι := (G × G) × G) (ketBool false) *
          (E * ketTensorId (ι := G) (zeroVec (G × G))) := by
          rw [← Matrix.mul_assoc, kronecker_mul_ketTensorId, Matrix.one_mulVec, Matrix.mul_assoc]
    _ = c • ((Real.sin (deltaAngle (Fintype.card G)) : ℂ) • psiZeroOp D +
          (Real.cos (deltaAngle (Fintype.card G)) : ℂ) • psiPerpOp D) := by
          rw [hED, plusVec_eq_sin_zero_add_cos_zeroPerp hG, ketTensorId_add, ketTensorId_smul,
            ketTensorId_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
          rfl

/-- Generalized Corollary S5 (with optional phase `c` on `E`):
for every `m ≥ 1`,
`A^{m-1} (I ⊗ E) (|0⟩ ⊗ |0⟩ ⊗ I) = c^m (sin(m Δ_d) |Ψ_0⟩ + cos(m Δ_d) |Ψ_⊥⟩)`. -/
theorem ampGeneralOp_pow_init_phase
    {U : Matrix G G ℂ} {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    {F : Matrix (G × G) (G × G) ℂ} {c : ℂ}
    (hG : 2 ≤ Fintype.card G) (hU : U ∈ unitaryGroup G ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hF : F ∈ unitaryGroup (G × G) ℂ)
    (hF0 : F *ᵥ zeroVec (G × G) = zeroPerpVec G)
    (hED : E * ketTensorId (ι := G) (zeroVec (G × G)) =
      c • (Dᴴ * ketTensorId (ι := G) (plusVec (G × G))))
    (hDE : E * D * ketTensorId (ι := G) (plusVec (G × G)) =
      c • ketTensorId (ι := G) (zeroVec (G × G)))
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)
    {m : ℕ} (hm : 1 ≤ m) :
    (ampGeneralOp F E D) ^ (m - 1) *
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
        (ketTensorId (ι := (G × G) × G) (ketBool false) *
          ketTensorId (ι := G) (zeroVec (G × G)))) =
      (c ^ m) •
        ((Real.sin ((m : ℝ) * deltaAngle (Fintype.card G)) : ℂ) • psiZeroOp D +
          (Real.cos ((m : ℝ) * deltaAngle (Fintype.card G)) : ℂ) • psiPerpOp D) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simp only [zero_add, Nat.sub_self, pow_zero, Matrix.one_mul, pow_one, Nat.cast_one, one_mul]
    rw [← Matrix.mul_assoc, kronecker_mul_ketTensorId, Matrix.one_mulVec, Matrix.mul_assoc,
      hED, plusVec_eq_sin_zero_add_cos_zeroPerp hG, ketTensorId_add, ketTensorId_smul,
      ketTensorId_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    rfl
  | succ k ih =>
    have hstep : k + 1 + 1 - 1 = (k + 1 - 1) + 1 := by omega
    rw [hstep, pow_succ', Matrix.mul_assoc, ih (by omega), Matrix.mul_smul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul,
      ampGeneralOp_psiZero_phase hG hU hD hF0 hED hDE hD0,
      ampGeneralOp_psiPerp_phase hG hU hD hF hF0 hED hD0]
    set Δ := deltaAngle (Fintype.card G)
    have hsin : Real.sin (((k + 1 + 1 : ℕ) : ℝ) * Δ) =
        Real.sin (((k + 1 : ℕ) : ℝ) * Δ) * Real.cos Δ +
        Real.cos (((k + 1 : ℕ) : ℝ) * Δ) * Real.sin Δ := by
      have harg : ((k + 1 + 1 : ℕ) : ℝ) * Δ = ((k + 1 : ℕ) : ℝ) * Δ + Δ := by
        push_cast; ring
      rw [harg, Real.sin_add]
    have hcos : Real.cos (((k + 1 + 1 : ℕ) : ℝ) * Δ) =
        Real.cos (((k + 1 : ℕ) : ℝ) * Δ) * Real.cos Δ -
        Real.sin (((k + 1 : ℕ) : ℝ) * Δ) * Real.sin Δ := by
      have harg : ((k + 1 + 1 : ℕ) : ℝ) * Δ = ((k + 1 : ℕ) : ℝ) * Δ + Δ := by
        push_cast; ring
      rw [harg, Real.cos_add]
    ext p j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, hsin, hcos,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, pow_succ]
    ring

/-- Generalized Lemma S6 (with optional phase `c` on `E` and repaired `gateGDoublePrime` /
`modAngle`): valid for ALL `θ : ℝ` and ALL `α ∈ [0, 1]`. -/
theorem ampModOp_apply_phase
    {U : Matrix G G ℂ} {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    {F Fα : Matrix (G × G) (G × G) ℂ} {c : ℂ}
    (hG : 2 ≤ Fintype.card G) (hU : U ∈ unitaryGroup G ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hF : F ∈ unitaryGroup (G × G) ℂ)
    (hF0 : F *ᵥ zeroVec (G × G) = zeroPerpVec G)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hFα0 : Fα *ᵥ zeroVec (G × G) =
      (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (G × G) + (α : ℂ) • zeroPerpVec G)
    (hED : E * ketTensorId (ι := G) (zeroVec (G × G)) =
      c • (Dᴴ * ketTensorId (ι := G) (plusVec (G × G))))
    (hDE : E * D * ketTensorId (ι := G) (plusVec (G × G)) =
      c • ketTensorId (ι := G) (zeroVec (G × G)))
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)
    (θ : ℝ) :
    ampModOp F Fα (modAngle α θ) E D *
      ((Real.sin θ : ℂ) • psiZeroOp D + (Real.cos θ : ℂ) • psiPerpOp D) =
      c •
        ((Real.sin (Real.arcsin (α * Real.sin θ) + deltaAngle (Fintype.card G)) : ℂ) •
            psiZeroOp D +
          (Real.cos (Real.arcsin (α * Real.sin θ) + deltaAngle (Fintype.card G)) : ℂ) •
            psiPerpOp D) := by
  have hG1 : 1 ≤ Fintype.card G := by omega
  have hFstar0 : Fᴴ *ᵥ zeroPerpVec G = zeroVec (G × G) := by
    rw [← hF0, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hF, Matrix.one_mulVec]
  have hD0' := decoder_mul_ketTensorId_zero hU hD hD0
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hDD : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD
  set s0 : ℂ := (Real.sin θ : ℂ)
  set c0 : ℂ := (Real.cos θ : ℂ)
  set rα : ℂ := (Real.sqrt (1 - α ^ 2) : ℂ)
  set αc : ℂ := (α : ℂ)
  set B : Matrix ((G × G) × G) G ℂ := D * (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ)
  have hstep1 :
      liftLeft (gateGPrime Fα) * (s0 • psiZeroOp D + c0 • psiPerpOp D) =
      (s0 * rα) • (ketTensorId (ι := (G × G) × G) (ketBool true) *
          (ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)) +
      (s0 * αc) • (ketTensorId (ι := (G × G) × G) (ketBool true) *
          (ketTensorId (ι := G) (zeroPerpVec G) * Uᴴ)) +
      c0 • (ketTensorId (ι := (G × G) × G) (ketBool false) *
          (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G))) := by
    unfold gateGPrime psiZeroOp psiPerpOp
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, liftLeft_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hD0, liftLeft_ctrlQubitOnZero_mul_ket0, pauliX_mulVec_ketBool_false,
      liftLeft_ctrlGateOnOne_mul_true, ← Matrix.mul_assoc (Fα ⊗ₖ _), kronecker_one_mul_ketTensorId,
      hFα0, ketTensorId_add, ketTensorId_smul, ketTensorId_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_smul,
      smul_smul, liftLeft_ctrlQubitOnZero_mul_orth _ _ _
        (decoder_conjTranspose_mul_zeroPerp_zero_row hG1 hU hD hD0),
      liftLeft_ctrlGateOnOne_mul_false]
  have hstep2 :
      (Cslib.Quantum.pauliX ⊗ₖ D) *
        (liftLeft (gateGPrime Fα) * (s0 • psiZeroOp D + c0 • psiPerpOp D)) =
      (s0 * αc) • (ketTensorId (ι := (G × G) × G) (ketBool false) * B) +
      (s0 * rα) • (ketTensorId (ι := (G × G) × G) (ketBool false) *
          ketTensorId (ι := G) (zeroVec (G × G))) +
      c0 • (ketTensorId (ι := (G × G) × G) (ketBool true) *
          ketTensorId (ι := G) (zeroPerpVec G)) := by
    rw [hstep1, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      kronecker_mul_ketTensorId_mul, kronecker_mul_ketTensorId_mul, kronecker_mul_ketTensorId_mul,
      pauliX_mulVec_ketBool_true, pauliX_mulVec_ketBool_false]
    have ht1 : D * (ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) =
        ketTensorId (ι := G) (zeroVec (G × G)) := by
      rw [← Matrix.mul_assoc, hD0', Matrix.mul_assoc, hUU', Matrix.mul_one]
    have ht3 : D * (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G)) =
        ketTensorId (ι := G) (zeroPerpVec G) := by
      rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
    simp only [ht1, ht3, B]
    abel
  have hstep3 :
      liftLeft (gateGDoublePrime F (modAngle α θ)) *
        ((Cslib.Quantum.pauliX ⊗ₖ D) *
          (liftLeft (gateGPrime Fα) * (s0 • psiZeroOp D + c0 • psiPerpOp D))) =
      (s0 * αc) • (ketTensorId (ι := (G × G) × G) (ketBool false) * B) +
      (Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) : ℂ) •
        (ketTensorId (ι := (G × G) × G) (ketBool false) *
          ketTensorId (ι := G) (zeroVec (G × G))) := by
    rw [hstep2, gateGDoublePrime, liftLeft_mul, Matrix.mul_assoc]
    have h3a :
        liftLeft (ctrlGateOnOne Fᴴ) *
          ((s0 * αc) • (ketTensorId (ι := (G × G) × G) (ketBool false) * B) +
            (s0 * rα) • (ketTensorId (ι := (G × G) × G) (ketBool false) *
              ketTensorId (ι := G) (zeroVec (G × G))) +
            c0 • (ketTensorId (ι := (G × G) × G) (ketBool true) *
              ketTensorId (ι := G) (zeroPerpVec G))) =
        (s0 * αc) • (ketTensorId (ι := (G × G) × G) (ketBool false) * B) +
        ketTensorId (ι := (G × G) × G)
          ((Real.sqrt (1 - α ^ 2) * Real.sin θ : ℂ) • ketBool false +
            (Real.cos θ : ℂ) • ketBool true) *
          (ketTensorId (ι := G) (zeroVec (G × G)) * (1 : Matrix G G ℂ)) := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        liftLeft_ctrlGateOnOne_mul_false, liftLeft_ctrlGateOnOne_mul_false,
        liftLeft_ctrlGateOnOne_mul_true, kronecker_one_mul_ketTensorId, hFstar0,
        ketTensorId_add, ketTensorId_smul, ketTensorId_smul, Matrix.mul_one, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, add_assoc]
      congr 1
      have hcomm : s0 * rα = (Real.sqrt (1 - α ^ 2) * Real.sin θ : ℂ) := by
        simp [s0, rα, mul_comm]
      rw [hcomm]
    rw [h3a, Matrix.mul_add, Matrix.mul_smul,
      liftLeft_ctrlQubitOnZero_mul_orth _ _ _ (decoder_mul_zeroPerp_zero_row hG1 hD0 Uᴴ),
      liftLeft_ctrlQubitOnZero_mul_ket0, pauliZ_mul_ryGate_modAngle θ hα0 hα1,
      ketTensorId_smul, Matrix.smul_mul, Matrix.mul_one]
  have hstep4 :
      ampModOp F Fα (modAngle α θ) E D * (s0 • psiZeroOp D + c0 • psiPerpOp D) =
      (s0 * αc) • (ketTensorId (ι := (G × G) × G) (ketBool false) * (E * B)) +
      (Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) : ℂ) •
        (ketTensorId (ι := (G × G) × G) (ketBool false) *
          (E * ketTensorId (ι := G) (zeroVec (G × G)))) := by
    calc
      ampModOp F Fα (modAngle α θ) E D * (s0 • psiZeroOp D + c0 • psiPerpOp D)
          = ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
              (liftLeft (gateGDoublePrime F (modAngle α θ)) *
                ((Cslib.Quantum.pauliX ⊗ₖ D) *
                  (liftLeft (gateGPrime Fα) * (s0 • psiZeroOp D + c0 • psiPerpOp D)))) := by
            unfold ampModOp
            simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
            ((s0 * αc) • (ketTensorId (ι := (G × G) × G) (ketBool false) * B) +
              (Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) : ℂ) •
                (ketTensorId (ι := (G × G) × G) (ketBool false) *
                  ketTensorId (ι := G) (zeroVec (G × G)))) := by rw [hstep3]
      _ = _ := by
            rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
              kronecker_mul_ketTensorId_mul, kronecker_mul_ketTensorId_mul, Matrix.one_mulVec]
  rw [hstep4, show E * B = c • ((Real.cos (deltaAngle (Fintype.card G)) : ℂ) •
      (Dᴴ * ketTensorId (ι := G) (zeroVec (G × G))) -
    (Real.sin (deltaAngle (Fintype.card G)) : ℂ) •
      (Dᴴ * ketTensorId (ι := G) (zeroPerpVec G))) from
    encoder_mul_decoder_zeroPerp_phase hG hU hD hED hDE hD0,
    hED, plusVec_eq_sin_zero_add_cos_zeroPerp hG, ketTensorId_add, ketTensorId_smul,
    ketTensorId_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hbound : |α * Real.sin θ| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hα0]
    have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    nlinarith
  have hsin_arc : Real.sin (Real.arcsin (α * Real.sin θ)) = α * Real.sin θ :=
    Real.sin_arcsin (neg_le_of_abs_le hbound) (le_of_abs_le hbound)
  have hcos_arc : Real.cos (Real.arcsin (α * Real.sin θ)) =
      Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) := by
    rw [Real.cos_arcsin, mul_pow]
  set Δ := deltaAngle (Fintype.card G)
  have hsin_add : Real.sin (Real.arcsin (α * Real.sin θ) + Δ) =
      (α * Real.sin θ) * Real.cos Δ + Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) * Real.sin Δ := by
    rw [Real.sin_add, hsin_arc, hcos_arc]
  have hcos_add : Real.cos (Real.arcsin (α * Real.sin θ) + Δ) =
      Real.sqrt (1 - α ^ 2 * Real.sin θ ^ 2) * Real.cos Δ - (α * Real.sin θ) * Real.sin Δ := by
    rw [Real.cos_add, hsin_arc, hcos_arc]
  unfold psiZeroOp psiPerpOp
  simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add]
  ext p j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsin_add,
    hcos_add, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, s0, αc]
  ring

/-! ### QURA step count `m` and final parameter `α` bounds -/

/-- Number of decoder calls in Theorem S7: $m = \lceil \pi / (2 \Delta_d) \rceil - 1$. -/
noncomputable def quraSteps (d : ℕ) : ℕ :=
  Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1

/-- Tunable final-step parameter $\alpha = \cos\Delta_d / \sin(m \Delta_d)$ of Theorem S7. -/
noncomputable def quraAlpha (d : ℕ) : ℝ :=
  Real.cos (deltaAngle d) / Real.sin ((quraSteps d : ℝ) * deltaAngle d)

theorem quraSteps_eq (d : ℕ) :
    quraSteps d = Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 := by
  rfl

theorem quraAlpha_eq (d : ℕ) :
    quraAlpha d = Real.cos (deltaAngle d) / Real.sin ((quraSteps d : ℝ) * deltaAngle d) := by
  rfl

theorem three_le_ceil_pi_div_two_delta {d : ℕ} (hd : 2 ≤ d) :
    3 ≤ Nat.ceil (Real.pi / (2 * deltaAngle d)) := by
  have hΔpos : 0 < deltaAngle d := deltaAngle_pos (by omega)
  have hΔle : deltaAngle d ≤ Real.pi / 6 := deltaAngle_le_pi_div_six hd
  have hge : (3 : ℝ) ≤ Real.pi / (2 * deltaAngle d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact_mod_cast le_trans hge (Nat.le_ceil _)

theorem two_le_quraSteps {d : ℕ} (hd : 2 ≤ d) : 2 ≤ quraSteps d := by
  unfold quraSteps
  have := three_le_ceil_pi_div_two_delta hd
  omega

theorem quraSteps_two : quraSteps 2 = 2 := by
  unfold quraSteps
  have hval : Real.pi / (2 * deltaAngle 2) = 3 := by
    rw [deltaAngle_two]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  rw [hval]
  norm_num

theorem quraSteps_one : quraSteps 1 = 0 := by
  unfold quraSteps
  have hval : Real.pi / (2 * deltaAngle 1) = 1 := by
    rw [deltaAngle_one]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
  rw [hval]
  norm_num

theorem quraSteps_mul_deltaAngle_bounds {d : ℕ} (hd : 2 ≤ d) :
    Real.pi / 2 - deltaAngle d ≤ (quraSteps d : ℝ) * deltaAngle d ∧
      (quraSteps d : ℝ) * deltaAngle d < Real.pi / 2 := by
  have hΔpos : 0 < deltaAngle d := deltaAngle_pos (by omega)
  have hc3 : 3 ≤ Nat.ceil (Real.pi / (2 * deltaAngle d)) := three_le_ceil_pi_div_two_delta hd
  have hc1 : 1 ≤ Nat.ceil (Real.pi / (2 * deltaAngle d)) := by omega
  have hcast : (quraSteps d : ℝ) = (Nat.ceil (Real.pi / (2 * deltaAngle d)) : ℝ) - 1 := by
    unfold quraSteps
    rw [Nat.cast_sub hc1, Nat.cast_one]
  have hle : Real.pi / (2 * deltaAngle d) ≤ (Nat.ceil (Real.pi / (2 * deltaAngle d)) : ℝ) :=
    Nat.le_ceil _
  have hlt : (Nat.ceil (Real.pi / (2 * deltaAngle d)) : ℝ) <
      Real.pi / (2 * deltaAngle d) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmul_div : Real.pi / (2 * deltaAngle d) * deltaAngle d = Real.pi / 2 := by
    have hne : deltaAngle d ≠ 0 := ne_of_gt hΔpos
    field_simp
  constructor
  · rw [hcast, sub_mul, one_mul]
    have h1 := mul_le_mul_of_nonneg_right hle hΔpos.le
    rw [hmul_div] at h1
    linarith
  · rw [hcast, sub_mul, one_mul]
    have h2 := mul_lt_mul_of_pos_right hlt hΔpos
    rw [add_mul, one_mul, hmul_div] at h2
    linarith

theorem sin_quraSteps_mul_deltaAngle_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < Real.sin ((quraSteps d : ℝ) * deltaAngle d) := by
  have ⟨hlo, hhi⟩ := quraSteps_mul_deltaAngle_bounds hd
  have hΔle : deltaAngle d ≤ Real.pi / 6 := deltaAngle_le_pi_div_six hd
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem quraAlpha_bounds {d : ℕ} (hd : 2 ≤ d) :
    0 < quraAlpha d ∧ quraAlpha d ≤ 1 := by
  have ⟨hlo, hhi⟩ := quraSteps_mul_deltaAngle_bounds hd
  have hΔle : deltaAngle d ≤ Real.pi / 6 := deltaAngle_le_pi_div_six hd
  have hcos_pos : 0 < Real.cos (deltaAngle d) := cos_deltaAngle_pos hd
  have hsin_pos : 0 < Real.sin ((quraSteps d : ℝ) * deltaAngle d) :=
    sin_quraSteps_mul_deltaAngle_pos hd
  have hcos_le_sin : Real.cos (deltaAngle d) ≤ Real.sin ((quraSteps d : ℝ) * deltaAngle d) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (le_of_lt hhi) hlo
  unfold quraAlpha
  exact ⟨div_pos hcos_pos hsin_pos, (div_le_one hsin_pos).mpr hcos_le_sin⟩

/-- Generalized Theorem S7 (with optional phase `c` on `E`):
$$\mathcal{A}_{\alpha, m\Delta_d} \cdot \mathcal{A}^{m-1} \cdot (\mathbbm{1} \otimes E) \cdot
(\ket{0} \otimes \ket{0}_{d^2} \otimes \mathbbm{1}) =
c^{m+1} (\ket{0} \otimes \ket{0}_{d^2} \otimes U^\dagger).$$ -/
theorem thm_conclusion_phase
    {U : Matrix G G ℂ} {E D : Matrix ((G × G) × G) ((G × G) × G) ℂ}
    {F Fα : Matrix (G × G) (G × G) ℂ} {c : ℂ}
    (hG : 2 ≤ Fintype.card G) (hU : U ∈ unitaryGroup G ℂ)
    (hD : D ∈ unitaryGroup ((G × G) × G) ℂ)
    (hF : F ∈ unitaryGroup (G × G) ℂ)
    (hF0 : F *ᵥ zeroVec (G × G) = zeroPerpVec G)
    (hFα0 : Fα *ᵥ zeroVec (G × G) =
      (Real.sqrt (1 - quraAlpha (Fintype.card G) ^ 2) : ℂ) • zeroVec (G × G) +
        (quraAlpha (Fintype.card G) : ℂ) • zeroPerpVec G)
    (hED : E * ketTensorId (ι := G) (zeroVec (G × G)) =
      c • (Dᴴ * ketTensorId (ι := G) (plusVec (G × G))))
    (hDE : E * D * ketTensorId (ι := G) (plusVec (G × G)) =
      c • ketTensorId (ι := G) (zeroVec (G × G)))
    (hD0 : Dᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ) :
    ampModOp F Fα
        (modAngle (quraAlpha (Fintype.card G))
          ((quraSteps (Fintype.card G) : ℝ) * deltaAngle (Fintype.card G))) E D *
      (ampGeneralOp F E D) ^ (quraSteps (Fintype.card G) - 1) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
      (ketTensorId (ι := (G × G) × G) (ketBool false) *
        ketTensorId (ι := G) (zeroVec (G × G))) =
      (c ^ (quraSteps (Fintype.card G) + 1)) •
        (ketTensorId (ι := (G × G) × G) (ketBool false) *
          (ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)) := by
  set d := Fintype.card G
  set m := quraSteps d
  set α := quraAlpha d
  have hm1 : 1 ≤ m := le_trans (by norm_num) (two_le_quraSteps hG)
  have ⟨hα0, hα1⟩ := quraAlpha_bounds hG
  have hsin_ne : Real.sin ((m : ℝ) * deltaAngle d) ≠ 0 :=
    ne_of_gt (sin_quraSteps_mul_deltaAngle_pos hG)
  have hprod : α * Real.sin ((m : ℝ) * deltaAngle d) = Real.cos (deltaAngle d) :=
    div_mul_cancel₀ _ hsin_ne
  have harc : Real.arcsin (Real.cos (deltaAngle d)) = Real.pi / 2 - deltaAngle d := by
    rw [← Real.sin_pi_div_two_sub]
    have hΔpos : 0 < deltaAngle d := deltaAngle_pos (by omega)
    have hΔle : deltaAngle d ≤ Real.pi / 6 := deltaAngle_le_pi_div_six hG
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)
  calc
    ampModOp F Fα (modAngle α ((m : ℝ) * deltaAngle d)) E D *
        (ampGeneralOp F E D) ^ (m - 1) * ((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
        (ketTensorId (ι := (G × G) × G) (ketBool false) *
          ketTensorId (ι := G) (zeroVec (G × G)))
        = ampModOp F Fα (modAngle α ((m : ℝ) * deltaAngle d)) E D *
            ((ampGeneralOp F E D) ^ (m - 1) *
              (((1 : Matrix Bool Bool ℂ) ⊗ₖ E) *
                (ketTensorId (ι := (G × G) × G) (ketBool false) *
                  ketTensorId (ι := G) (zeroVec (G × G))))) := by
          simp only [Matrix.mul_assoc]
    _ = ampModOp F Fα (modAngle α ((m : ℝ) * deltaAngle d)) E D *
          ((c ^ m) •
            ((Real.sin ((m : ℝ) * deltaAngle d) : ℂ) • psiZeroOp D +
              (Real.cos ((m : ℝ) * deltaAngle d) : ℂ) • psiPerpOp D)) := by
          rw [ampGeneralOp_pow_init_phase hG hU hD hF hF0 hED hDE hD0 hm1]
    _ = (c ^ m) • (c •
          ((Real.sin (Real.arcsin (α * Real.sin ((m : ℝ) * deltaAngle d)) +
              deltaAngle d) : ℂ) • psiZeroOp D +
            (Real.cos (Real.arcsin (α * Real.sin ((m : ℝ) * deltaAngle d)) +
              deltaAngle d) : ℂ) • psiPerpOp D)) := by
          rw [Matrix.mul_smul,
            ampModOp_apply_phase hG hU hD hF hF0 hα0.le hα1 hFα0 hED hDE hD0
              ((m : ℝ) * deltaAngle d)]
    _ = (c ^ (m + 1)) •
          (ketTensorId (ι := (G × G) × G) (ketBool false) *
            (ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ)) := by
          rw [hprod, harc, sub_add_cancel, Real.sin_pi_div_two, Real.cos_pi_div_two]
          simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero,
            smul_smul, pow_succ, psiZeroOp, hD0]

end AmpGates

/-! ### Single-qudit statements of Lemma S4, Corollary S5, Lemma S6, Remark 3, Theorem S7 -/

section SingleQuditAmplifier

variable {d : ℕ} [NeZero d]

/-- General duality-based amplitude amplifier $\mathcal{A}(U)$ (`main.tex:953`). -/
noncomputable def amp (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (Bool × ((ZMod d × ZMod d) × ZMod d)) (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ :=
  ampGeneralOp F (encoder U) (selectDecoder U)

/-- Tunable fixed-point amplifier $\mathcal{A}_{\alpha,\theta}(U)$ (`main.tex:1103`). -/
noncomputable def ampMod (F Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
    (α θ : ℝ) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (Bool × ((ZMod d × ZMod d) × ZMod d)) (Bool × ((ZMod d × ZMod d) × ZMod d)) ℂ :=
  ampModOp F Fα (modAngle α θ) (encoder U) (selectDecoder U)

/-- Target state operator $\ket{\Psi_0} = \ket{0} \otimes \ket{0}_{d^2} \otimes U^\dagger$
(`main.tex:954`). -/
noncomputable def psiZero (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (Bool × ((ZMod d × ZMod d) × ZMod d)) (ZMod d) ℂ :=
  psiZeroOp (selectDecoder U)

/-- Orthogonal state operator
$\ket{\Psi_\perp} = \ket{0} \otimes D(U)^\dagger(\ket{0^\perp}_{d^2} \otimes \mathbbm{1})$
(`main.tex:955`). -/
noncomputable def psiPerp (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (Bool × ((ZMod d × ZMod d) × ZMod d)) (ZMod d) ℂ :=
  psiPerpOp (selectDecoder U)

theorem psiZero_eq (U : Matrix (ZMod d) (ZMod d) ℂ) :
    psiZero U = ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
      (ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) * Uᴴ) := by
  unfold psiZero psiZeroOp
  rw [selectDecoder_conjTranspose_zero]

theorem psiPerp_eq (U : Matrix (ZMod d) (ZMod d) ℂ) :
    psiPerp U = ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
      ((selectDecoder U)ᴴ * ketTensorId (ι := ZMod d) (zeroPerpVec (ZMod d))) := by
  rfl

theorem amp_eq_ampGeneralOp (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    amp F U = ampGeneralOp F (encoder U) (selectDecoder U) := by
  rfl

theorem ampMod_eq_ampModOp (F Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
    (α θ : ℝ) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    ampMod F Fα α θ U = ampModOp F Fα (modAngle α θ) (encoder U) (selectDecoder U) := by
  rfl

/-- **Lemma S4 (first identity, `main.tex:945-961`)**:
$$\mathcal{A}(U) \ket{\Psi_0} = \frac{\sqrt{d^2 - 1}}{d} \ket{\Psi_0} -
\frac{1}{d} \ket{\Psi_\perp}.$$ -/
theorem lem_oracle_d_psiZero (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    {F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d)) :
    amp F U * psiZero U =
      (((Real.sqrt ((d : ℝ) ^ 2 - 1) / d : ℝ) : ℂ) • psiZero U) -
        (((d : ℝ)⁻¹ : ℂ) • psiPerp U) := by
  have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
  have h := ampGeneralOp_psiZero_phase (c := 1) hcard hU (selectDecoder_mem_unitaryGroup hU)
    hF0 (by simpa using cor_simplified_dual_encoder U)
    (by simpa using encoder_mul_decoder_plus hU) (selectDecoder_conjTranspose_zero U)
  simp only [ZMod.card, one_smul] at h
  rw [amp, psiZero, psiPerp, h, cos_deltaAngle_eq_sqrt_div (by omega), sin_deltaAngle (by omega)]
  simp

/-- **Lemma S4 (second identity, `main.tex:945-961`)**:
$$\mathcal{A}(U) \ket{\Psi_\perp} = \frac{1}{d} \ket{\Psi_0} +
\frac{\sqrt{d^2 - 1}}{d} \ket{\Psi_\perp}.$$ -/
theorem lem_oracle_d_psiPerp (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    {F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF : F ∈ unitaryGroup (ZMod d × ZMod d) ℂ)
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d)) :
    amp F U * psiPerp U =
      (((d : ℝ)⁻¹ : ℂ) • psiZero U) +
        (((Real.sqrt ((d : ℝ) ^ 2 - 1) / d : ℝ) : ℂ) • psiPerp U) := by
  have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
  have h := ampGeneralOp_psiPerp_phase (c := 1) hcard hU (selectDecoder_mem_unitaryGroup hU)
    hF hF0 (by simpa using cor_simplified_dual_encoder U) (selectDecoder_conjTranspose_zero U)
  simp only [ZMod.card, one_smul] at h
  rw [amp, psiZero, psiPerp, h, cos_deltaAngle_eq_sqrt_div (by omega), sin_deltaAngle (by omega)]
  simp

/-- **Lemma S4 (2×2 rotation form, Eq. (S29), `main.tex:964-975`)**:
$\mathcal{A}(U)$ acts on $(\ket{\Psi_0}, \ket{\Psi_\perp})$ by rotation through $\Delta_d$. -/
theorem lem_oracle_d_rotation (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    {F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF : F ∈ unitaryGroup (ZMod d × ZMod d) ℂ)
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d)) :
    amp F U * psiZero U =
        (Real.cos (deltaAngle d) : ℂ) • psiZero U -
        (Real.sin (deltaAngle d) : ℂ) • psiPerp U ∧
      amp F U * psiPerp U =
        (Real.sin (deltaAngle d) : ℂ) • psiZero U +
        (Real.cos (deltaAngle d) : ℂ) • psiPerp U := by
  rw [lem_oracle_d_psiZero hd hU hF0, lem_oracle_d_psiPerp hd hU hF hF0,
    cos_deltaAngle_eq_sqrt_div (by omega), sin_deltaAngle (by omega)]
  simp

/-- **Corollary S5 (`\label{cor:C^m}`, `main.tex:1035-1040`)**:
For any $d \ge 2$, any $d$-dimensional unitary $U$, and any positive integer $m \ge 1$,
$$\mathcal{A}(U)^{m-1} \cdot (\mathbbm{1} \otimes E(U)) \cdot
(\ket{0} \otimes \ket{0}_{d^2} \otimes \mathbbm{1}) =
\sin(m \Delta_d) \ket{\Psi_0} + \cos(m \Delta_d) \ket{\Psi_\perp}.$$ -/
theorem cor_amp_pow (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    {F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF : F ∈ unitaryGroup (ZMod d × ZMod d) ℂ)
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d))
    {m : ℕ} (hm : 1 ≤ m) :
    (amp F U) ^ (m - 1) *
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
        (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
          ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))) =
      (Real.sin ((m : ℝ) * deltaAngle d) : ℂ) • psiZero U +
      (Real.cos ((m : ℝ) * deltaAngle d) : ℂ) • psiPerp U := by
  have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
  have h := ampGeneralOp_pow_init_phase (c := 1) hcard hU (selectDecoder_mem_unitaryGroup hU)
    hF hF0 (by simpa using cor_simplified_dual_encoder U)
    (by simpa using encoder_mul_decoder_plus hU) (selectDecoder_conjTranspose_zero U) hm
  unfold amp psiZero psiPerp
  simpa only [ZMod.card, one_pow, one_smul] using h

/-- **Lemma S6 (Fixed-point tunable amplifier, `main.tex:1094-1115`, repaired)**:
For any $d \ge 2$, any $d$-dimensional unitary $U$, any $\theta \in \mathbb{R}$, and any
$\alpha \in [0, 1]$,
$$\mathcal{A}_{\alpha,\theta}(U) (\sin\theta \ket{\Psi_0} + \cos\theta \ket{\Psi_\perp}) =
\sin\theta' \ket{\Psi_0} + \cos\theta' \ket{\Psi_\perp},$$
where $\theta' = \arcsin(\alpha \sin\theta) + \Delta_d$. -/
theorem lem_mod (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    {F Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF : F ∈ unitaryGroup (ZMod d × ZMod d) ℂ)
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hFα0 : Fα *ᵥ zeroVec (ZMod d × ZMod d) =
      (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (ZMod d × ZMod d) + (α : ℂ) • zeroPerpVec (ZMod d))
    (θ : ℝ) :
    ampMod F Fα α θ U *
      ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U) =
      (Real.sin (Real.arcsin (α * Real.sin θ) + deltaAngle d) : ℂ) • psiZero U +
      (Real.cos (Real.arcsin (α * Real.sin θ) + deltaAngle d) : ℂ) • psiPerp U := by
  have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
  have h := ampModOp_apply_phase (c := 1) hcard hU (selectDecoder_mem_unitaryGroup hU)
    hF hF0 hα0 hα1 hFα0 (by simpa using cor_simplified_dual_encoder U)
    (by simpa using encoder_mul_decoder_plus hU) (selectDecoder_conjTranspose_zero U) θ
  unfold ampMod psiZero psiPerp
  simpa only [ZMod.card, one_smul] using h

/-- **Lemma S6 with the paper's literal `arctan` angle** on its nonsingular positive-sine domain
`θ ∈ (0, π) \ {π / 2}`, `α ∈ [0, 1)`. -/
theorem lem_mod_paper_arctan (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    {F Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF : F ∈ unitaryGroup (ZMod d × ZMod d) ℂ)
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d))
    {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hθhalf : θ ≠ Real.pi / 2)
    (hFα0 : Fα *ᵥ zeroVec (ZMod d × ZMod d) =
      (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (ZMod d × ZMod d) + (α : ℂ) • zeroPerpVec (ZMod d)) :
    ampModOp F Fα (-2 * Real.arctan (1 / (Real.tan θ * Real.sqrt (1 - α ^ 2))))
        (encoder U) (selectDecoder U) *
      ((Real.sin θ : ℂ) • psiZero U + (Real.cos θ : ℂ) • psiPerp U) =
      (Real.sin (Real.arcsin (α * Real.sin θ) + deltaAngle d) : ℂ) • psiZero U +
      (Real.cos (Real.arcsin (α * Real.sin θ) + deltaAngle d) : ℂ) • psiPerp U := by
  rw [← modAngle_eq_paper_arctan hα0 hα1 hθ0 hθpi hθhalf]
  exact lem_mod hd hU hF hF0 hα0 hα1.le hFα0 θ

/-- **Remark 3 (`main.tex:1158-1160`)**:
When $\alpha = 1$, $F_\alpha = F$, and $\cos\theta > 0$, the tunable gates $G_\alpha'$,
$G_\alpha''$, and $\mathcal{A}_{\alpha,\theta}(U)$ degenerate exactly into $G$, $G^\dagger$,
and $\mathcal{A}(U)$. -/
theorem rem_mod_alpha_one (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
    {θ : ℝ} (hcos : 0 < Real.cos θ) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    gateGPrime F = gateG F ∧
      gateGDoublePrime F (modAngle 1 θ) = (gateG F)ᴴ ∧
      ampMod F F 1 θ U = amp F U := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [modAngle_one hcos, gateGDoublePrime_neg_pi]
  · unfold ampMod amp ampModOp ampGeneralOp
    rw [modAngle_one hcos, gateGDoublePrime_neg_pi]
    rfl

/-- **Theorem S7 (`\label{thm:conclusion}`, `main.tex:1165-1171`)**:
For any $d \ge 2$ and any $d$-dimensional unitary $U$, setting
$m = \lceil \pi / (2 \Delta_d) \rceil - 1$ and $\alpha = \cos\Delta_d / \sin(m\Delta_d)$,
$$\mathcal{A}_{\alpha, m\Delta_d}(U) \cdot \mathcal{A}(U)^{m-1} \cdot (\mathbbm{1} \otimes E(U))
\cdot (\ket{0} \otimes \ket{0}_{d^2} \otimes \mathbbm{1}) =
\ket{0} \otimes \ket{0}_{d^2} \otimes U^\dagger.$$ -/
theorem thm_conclusion (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    {F Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ}
    (hF : F ∈ unitaryGroup (ZMod d × ZMod d) ℂ)
    (hF0 : F *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d))
    (hFα0 : Fα *ᵥ zeroVec (ZMod d × ZMod d) =
      (Real.sqrt (1 - quraAlpha d ^ 2) : ℂ) • zeroVec (ZMod d × ZMod d) +
        (quraAlpha d : ℂ) • zeroPerpVec (ZMod d)) :
    ampMod F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d) U *
      (amp F U) ^ (quraSteps d - 1) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) *
      (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
        ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) =
      ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
        (ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) * Uᴴ) := by
  have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
  have h := thm_conclusion_phase (c := 1) hcard hU (selectDecoder_mem_unitaryGroup hU) hF hF0
    (by simpa [ZMod.card] using hFα0)
    (by simpa using cor_simplified_dual_encoder U)
    (by simpa using encoder_mul_decoder_plus hU) (selectDecoder_conjTranspose_zero U)
  unfold ampMod amp
  simpa only [ZMod.card, one_pow, one_smul] using h

end SingleQuditAmplifier

end Papers.arxiv_2403_04704
