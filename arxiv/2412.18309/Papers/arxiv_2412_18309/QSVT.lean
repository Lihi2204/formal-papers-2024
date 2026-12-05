module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18309.BlockEncoding
public import Papers.arxiv_2412_18309.HalmosDilation
public import Papers.arxiv_2412_18309.QSP
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix

/-!
# Quantum Singular Value Transformation (Gilyén et al. 2019, Theorems 17, 22, 56)

Self-contained, axiom-free formalization of Quantum Singular Value Transformation (QSVT) built on
top of `QSP`, `BlockEncoding`, and `HalmosDilation`:

- `IsOrthProj`, `cPiNot`, `projPhase`, `projPhaseCtrl`: orthogonal projectors, projector-controlled
  NOT gates `C_Π NOT = X ⊗ Π + I ⊗ (I - Π)` (`main.tex:822`), and projector phase rotations
  `exp(i φ (2 Π - I))`.
- `altPhaseMod`, `altPhaseModCtrl`, `realAltPhaseMod`: alternating phase modulation sequence `U_Φ`
  (`main.tex:823`) and its single-ancilla real-part extraction circuit.
- `altPhaseMod_jordan_action`, `realAltPhaseMod_proj_action`: unified 2D Jordan-subspace
  action (covering both singular vectors and Hermitian eigenvectors, including `ς = 0` and
  `|ς| = 1`).
- `topLeftBlock_altPhaseMod_eq_of_same_block`, `qsvt_robustness_definite_parity`: SVD invariance
  and Gilyén et al. (2019) Lemma 22 robustness bound.
- `lemma_theorem56_qsvt`: Gilyén et al. (2019) Theorem 56 (`lemma: qsvt` / `lemma: theorem56`,
  `main.tex:550-561`), constructing a `(1, a+2, 4 d √(ε / α))`-block encoding of `P(A / α)` for
  any Hermitian matrix `A` with `‖A‖ ≤ α` and any real polynomial `P` of degree `≤ d` bounded by
  `1 / 2` on `[-1, 1]`.
- `qsvt_diagonal_exact`, `qsvt_diagonal_definite_parity_exact`: exact diagonal specializations.
-/

public section

namespace Papers.arxiv_2412_18309

open Matrix Polynomial Cslib.Quantum
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

section ProjectorPhaseGates

variable {ι : Type*}

/-- An orthogonal projector is a Hermitian idempotent matrix (`Pᴴ = P` and `P * P = P`). -/
def IsOrthProj [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

theorem IsOrthProj.isHermitian [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    P.IsHermitian :=
  hP.1

theorem IsOrthProj.mul_self [Fintype ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    P * P = P :=
  hP.2

/-- Ancilla subspace projector `|z₀⟩⟨z₀| ⊗ I_ι` on `α × ι`. -/
noncomputable def ancProj {α : Type*} [DecidableEq α] [DecidableEq ι] (z₀ : α) :
    Matrix (α × ι) (α × ι) ℂ :=
  pureState (ket z₀) ⊗ₖ (1 : Matrix ι ι ℂ)

theorem ancProj_apply {α : Type*} [DecidableEq α] [DecidableEq ι] (z₀ : α) (p q : α × ι) :
    ancProj z₀ p q = (if p.1 = z₀ ∧ q.1 = z₀ ∧ p.2 = q.2 then 1 else 0) := by
  simp only [ancProj, Matrix.kroneckerMap_apply, pureState_apply, ket_apply, Matrix.one_apply]
  split_ifs <;> simp_all

private theorem eq_zero_of_dotProduct_star_self [Fintype ι] {u : ι → ℂ}
    (hu : dotProduct (star u) u = 0) : u = 0 := by
  have hre := congrArg Complex.re hu
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.re_sum, Complex.zero_re, neg_mul, sub_neg_eq_add] at hre
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ (u i).re * (u i).re + (u i).im * (u i).im := fun i _ ↦
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
  ext i
  have hi := hall i (Finset.mem_univ i)
  have hre0 : (u i).re * (u i).re = 0 := by
    linarith [mul_self_nonneg (u i).re, mul_self_nonneg (u i).im]
  have him0 : (u i).im * (u i).im = 0 := by
    linarith [mul_self_nonneg (u i).re, mul_self_nonneg (u i).im]
  exact Complex.ext (by simpa using mul_self_eq_zero.mp hre0)
    (by simpa using mul_self_eq_zero.mp him0)

theorem isOrthProj_ancProj {α : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (z₀ : α) : IsOrthProj (ancProj (ι := ι) z₀) := by
  constructor
  · rw [Matrix.IsHermitian, ancProj, kronecker_conjTranspose, Matrix.conjTranspose_one]
    congr 1
    ext a b
    simp [Matrix.conjTranspose_apply, pureState_apply, ket_apply]
    split_ifs <;> simp
  · rw [ancProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, pureState_apply, ket_apply]
    rw [Finset.sum_eq_single z₀]
    · simp
    · intro x _ hx; simp [hx]
    · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim

/-- Projector-controlled NOT gate `C_Π NOT := X ⊗ P + I ⊗ (I - P)`
(`main.tex:822`, GSLW19 Def 2). -/
noncomputable def cPiNot [DecidableEq ι] (P : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  pauliX ⊗ₖ P + (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - P)

/-- Projector phase rotation `exp(i φ (2 P - I)) = e^{iφ} P + e^{-iφ} (I - P)`. -/
noncomputable def projPhase [DecidableEq ι] (P : Matrix ι ι ℂ) (φ : ℝ) : Matrix ι ι ℂ :=
  Complex.exp (φ * Complex.I) • P + Complex.exp (-(φ * Complex.I)) • (1 - P)

/-- Single-ancilla controlled projector phase rotation
`C_Π NOT · (exp(-i φ Z) ⊗ I) · C_Π NOT`, which applies `projPhase P φ` on `|0⟩` and
`projPhase P (-φ)` on `|1⟩`. -/
noncomputable def projPhaseCtrl [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (φ : ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  cPiNot P * (qspZRot (-φ) ⊗ₖ (1 : Matrix ι ι ℂ)) * cPiNot P

theorem IsOrthProj.complement [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) := by
  constructor
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.1.eq]
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hP.2]
    abel

theorem IsOrthProj.mul_one_sub [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    P * (1 - P) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hP.2, sub_self]

theorem IsOrthProj.one_sub_mul [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : IsOrthProj P) :
    (1 - P) * P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hP.2, sub_self]

theorem projPhase_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) (φ : ℝ) :
    projPhase P φ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : star (Complex.exp (φ * Complex.I)) = Complex.exp (-(φ * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have h2 : star (Complex.exp (-(φ * Complex.I))) = Complex.exp (φ * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hadj : star (projPhase P φ) =
      Complex.exp (-(φ * Complex.I)) • P + Complex.exp (φ * Complex.I) • (1 - P) := by
    rw [Matrix.star_eq_conjTranspose, projPhase, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hP.1.eq, hP.complement.1.eq, h1, h2]
  rw [hadj, projPhase]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hP.2, hP.complement.2, hP.mul_one_sub, hP.one_sub_mul, smul_zero, add_zero, zero_add]
  have hexp : Complex.exp (φ * Complex.I) * Complex.exp (-(φ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp' : Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
    rw [mul_comm, hexp]
  rw [hexp, hexp', one_smul, one_smul, add_sub_cancel]

theorem cPiNot_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) :
    cPiNot P ∈ unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hadj : star (cPiNot P) = cPiNot P := by
    rw [Matrix.star_eq_conjTranspose, cPiNot, Matrix.conjTranspose_add,
      kronecker_conjTranspose, kronecker_conjTranspose,
      pauliX_isHermitian.eq, Matrix.conjTranspose_one, hP.1.eq, hP.complement.1.eq]
  rw [hadj, cPiNot]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, pauliX_mul_self,
    Matrix.one_mul, hP.2, hP.complement.2, hP.mul_one_sub, hP.one_sub_mul,
    Matrix.kronecker_zero, add_zero, zero_add]
  rw [← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one]

theorem projPhaseCtrl_eq_blockDiag [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) (φ : ℝ) :
    projPhaseCtrl P φ =
      pureState (ket false) ⊗ₖ projPhase P φ + pureState (ket true) ⊗ₖ projPhase P (-φ) := by
  have hXZX : pauliX * qspZRot (-φ) * pauliX = qspZRot φ := by
    ext b c
    cases b <;> cases c <;>
      simp [Matrix.mul_apply, pauliX_apply, qspZRot_false_false, qspZRot_true_true,
        qspZRot_false_true, qspZRot_true_false]
  have hZdecomp : ∀ ψ : ℝ, qspZRot ψ =
      Complex.exp (ψ * Complex.I) • pureState (ket false) +
        Complex.exp (-(ψ * Complex.I)) • pureState (ket true) := by
    intro ψ
    ext b c
    cases b <;> cases c <;>
      simp [pureState_apply, ket_apply, qspZRot_false_false, qspZRot_true_true,
        qspZRot_false_true, qspZRot_true_false]
  rw [projPhaseCtrl, cPiNot]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, hP.2, hP.complement.2, hP.mul_one_sub, hP.one_sub_mul,
    Matrix.kronecker_zero, add_zero, zero_add, hXZX]
  rw [hZdecomp φ, hZdecomp (-φ)]
  simp only [Matrix.add_kronecker, Matrix.smul_kronecker, projPhase, Matrix.kronecker_add,
    Matrix.kronecker_smul]
  have hneg : ((-φ : ℝ) : ℂ) * Complex.I = -((φ : ℂ) * Complex.I) := by push_cast; ring
  rw [hneg, neg_neg]
  abel

theorem projPhaseCtrl_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthProj P) (φ : ℝ) :
    projPhaseCtrl P φ ∈ unitaryGroup (Bool × ι) ℂ :=
  mul_mem (mul_mem (cPiNot_mem_unitaryGroup hP)
    (kronecker_mem_unitaryGroup (qspZRot_mem_unitaryGroup (-φ)) (one_mem _)))
    (cPiNot_mem_unitaryGroup hP)

theorem projPhase_mulVec_range [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (φ : ℝ)
    {v : ι → ℂ} (hv : P *ᵥ v = v) :
    projPhase P φ *ᵥ v = Complex.exp (φ * Complex.I) • v := by
  rw [projPhase, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, hv, sub_self, smul_zero, add_zero]

theorem projPhase_mulVec_ker [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ} (φ : ℝ)
    {v : ι → ℂ} (hv : P *ᵥ v = 0) :
    projPhase P φ *ᵥ v = Complex.exp (-(φ * Complex.I)) • v := by
  rw [projPhase, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, hv, smul_zero, zero_add, sub_zero]

end ProjectorPhaseGates

section AlternatingPhaseModulation

variable {ι : Type*}

/-- Alternating phase modulation sequence `U_Φ` (`main.tex:823`, GSLW19 Definition 15):
uses `Φ.length` calls to `U` / `Uᴴ` and `Φ.length + 1` projector phase rotations. -/
noncomputable def altPhaseMod [Fintype ι] [DecidableEq ι]
    (U P₁ P₂ : Matrix ι ι ℂ) (φ₀ : ℝ) : List ℝ → Matrix ι ι ℂ
  | [] => projPhase P₁ φ₀
  | φ :: rest => altPhaseMod Uᴴ P₂ P₁ φ₀ rest * U * projPhase P₁ φ

/-- Single-ancilla controlled alternating phase modulation circuit using `C_Π NOT` and
`C_{Π̃} NOT` gates (`main.tex:819-823`). -/
noncomputable def altPhaseModCtrl [Fintype ι] [DecidableEq ι]
    (U P₁ P₂ : Matrix ι ι ℂ) (φ₀ : ℝ) : List ℝ → Matrix (Bool × ι) (Bool × ι) ℂ
  | [] => projPhaseCtrl P₁ φ₀
  | φ :: rest =>
      altPhaseModCtrl Uᴴ P₂ P₁ φ₀ rest * ((1 : Matrix Bool Bool ℂ) ⊗ₖ U) * projPhaseCtrl P₁ φ

/-- Real-part QSVT unitary `(H ⊗ I) · altPhaseModCtrl U P₁ P₂ φ₀ Φ · (H ⊗ I)` using a single
ancilla qubit (`main.tex:817`). -/
noncomputable def realAltPhaseMod [Fintype ι] [DecidableEq ι]
    (U P₁ P₂ : Matrix ι ι ℂ) (φ₀ : ℝ) (Φ : List ℝ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)) * altPhaseModCtrl U P₁ P₂ φ₀ Φ *
    (Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ))

theorem altPhaseMod_mem_unitaryGroup [Fintype ι] [DecidableEq ι]
    {U P₁ P₂ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) (φ₀ : ℝ) (Φ : List ℝ) :
    altPhaseMod U P₁ P₂ φ₀ Φ ∈ unitaryGroup ι ℂ := by
  induction Φ generalizing U P₁ P₂ with
  | nil => exact projPhase_mem_unitaryGroup hP₁ φ₀
  | cons φ rest ih =>
    have hUh : Uᴴ ∈ unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    exact mul_mem (mul_mem (ih hUh hP₂ hP₁) hU) (projPhase_mem_unitaryGroup hP₁ φ)

theorem altPhaseModCtrl_mem_unitaryGroup [Fintype ι] [DecidableEq ι]
    {U P₁ P₂ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) (φ₀ : ℝ) (Φ : List ℝ) :
    altPhaseModCtrl U P₁ P₂ φ₀ Φ ∈ unitaryGroup (Bool × ι) ℂ := by
  induction Φ generalizing U P₁ P₂ with
  | nil => exact projPhaseCtrl_mem_unitaryGroup hP₁ φ₀
  | cons φ rest ih =>
    have hUh : Uᴴ ∈ unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
    exact mul_mem (mul_mem (ih hUh hP₂ hP₁) (kronecker_mem_unitaryGroup (one_mem _) hU))
      (projPhaseCtrl_mem_unitaryGroup hP₁ φ)

theorem realAltPhaseMod_mem_unitaryGroup [Fintype ι] [DecidableEq ι]
    {U P₁ P₂ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) (φ₀ : ℝ) (Φ : List ℝ) :
    realAltPhaseMod U P₁ P₂ φ₀ Φ ∈ unitaryGroup (Bool × ι) ℂ :=
  mul_mem (mul_mem (kronecker_mem_unitaryGroup Gate.hadamardMatrix_mem_unitaryGroup (one_mem _))
    (altPhaseModCtrl_mem_unitaryGroup hU hP₁ hP₂ φ₀ Φ))
    (kronecker_mem_unitaryGroup Gate.hadamardMatrix_mem_unitaryGroup (one_mem _))

theorem altPhaseModCtrl_eq_blockDiag [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {P₁ P₂ : Matrix ι ι ℂ} (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂)
    (φ₀ : ℝ) (Φ : List ℝ) :
    altPhaseModCtrl U P₁ P₂ φ₀ Φ =
      pureState (ket false) ⊗ₖ altPhaseMod U P₁ P₂ φ₀ Φ +
        pureState (ket true) ⊗ₖ altPhaseMod U P₁ P₂ (-φ₀) (Φ.map Neg.neg) := by
  have hP00 : pureState (ket false) * pureState (ket false) = pureState (ket false) := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
  have hP11 : pureState (ket true) * pureState (ket true) = pureState (ket true) := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
  have hP01 : pureState (ket false) * pureState (ket true) = 0 := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
  have hP10 : pureState (ket true) * pureState (ket false) = 0 := by
    ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
  induction Φ generalizing U P₁ P₂ with
  | nil =>
    simpa [altPhaseModCtrl, altPhaseMod] using projPhaseCtrl_eq_blockDiag hP₁ φ₀
  | cons φ rest ih =>
    simp only [altPhaseModCtrl, altPhaseMod, List.map_cons, ih Uᴴ hP₂ hP₁,
      projPhaseCtrl_eq_blockDiag hP₁ φ]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      hP00, hP11, hP01, hP10, Matrix.zero_kronecker, add_zero, zero_add]

theorem topLeftBlock_realAltPhaseMod [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) {P₁ P₂ : Matrix ι ι ℂ} (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂)
    (φ₀ : ℝ) (Φ : List ℝ) :
    topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) =
      ((2 : ℂ)⁻¹) • (altPhaseMod U P₁ P₂ φ₀ Φ + altPhaseMod U P₁ P₂ (-φ₀) (Φ.map Neg.neg)) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_num
  have hH0 : Gate.hadamardMatrix * pureState (ket false) * Gate.hadamardMatrix =
      ((2 : ℂ)⁻¹) • Matrix.of (fun _ _ : Bool ↦ (1 : ℂ)) := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Gate.hadamardMatrix, pureState_apply, ket_apply, hsq]
  have hH1 : Gate.hadamardMatrix * pureState (ket true) * Gate.hadamardMatrix =
      ((2 : ℂ)⁻¹) • Matrix.of (fun a b : Bool ↦ if a = b then (1 : ℂ) else -1) := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Gate.hadamardMatrix, pureState_apply, ket_apply, hsq]
  rw [realAltPhaseMod, altPhaseModCtrl_eq_blockDiag U hP₁ hP₂ φ₀ Φ]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hH0, hH1]
  ext x y
  simp [topLeftBlock_apply, Matrix.kroneckerMap_apply, mul_add]

/-- Telescoping operator-norm continuity of `altPhaseMod` in the unitary `U`. -/
theorem l2_opNorm_altPhaseMod_sub_le [Fintype ι] [DecidableEq ι]
    {U₁ U₂ P₁ P₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) (φ₀ : ℝ) (Φ : List ℝ) :
    ‖altPhaseMod U₁ P₁ P₂ φ₀ Φ - altPhaseMod U₂ P₁ P₂ φ₀ Φ‖ ≤ (Φ.length : ℝ) * ‖U₁ - U₂‖ := by
  induction Φ generalizing U₁ U₂ P₁ P₂ with
  | nil => simp [altPhaseMod]
  | cons φ rest ih =>
    simp only [altPhaseMod, List.length_cons, Nat.cast_add, Nat.cast_one]
    set A₁ := altPhaseMod U₁ᴴ P₂ P₁ φ₀ rest
    set A₂ := altPhaseMod U₂ᴴ P₂ P₁ φ₀ rest
    set Z := projPhase P₁ φ
    have hU₁h : U₁ᴴ ∈ unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU₁
    have hU₂h : U₂ᴴ ∈ unitaryGroup ι ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU₂
    have hA₂ : A₂ ∈ unitaryGroup ι ℂ := altPhaseMod_mem_unitaryGroup hU₂h hP₂ hP₁ φ₀ rest
    have hZ : Z ∈ unitaryGroup ι ℂ := projPhase_mem_unitaryGroup hP₁ φ
    have hsplit : A₁ * U₁ * Z - A₂ * U₂ * Z =
        (A₁ - A₂) * U₁ * Z + A₂ * (U₁ - U₂) * Z := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hterm1 : ‖(A₁ - A₂) * U₁ * Z‖ = ‖A₁ - A₂‖ := by
      rw [l2_opNorm_mul_unitary _ hZ, l2_opNorm_mul_unitary _ hU₁]
    have hterm2 : ‖A₂ * (U₁ - U₂) * Z‖ = ‖U₁ - U₂‖ := by
      rw [l2_opNorm_mul_unitary _ hZ, l2_opNorm_unitary_mul hA₂]
    have hih : ‖A₁ - A₂‖ ≤ (rest.length : ℝ) * ‖U₁ - U₂‖ := by
      have h := ih hU₁h hU₂h hP₂ hP₁
      have hconj : ‖U₁ᴴ - U₂ᴴ‖ = ‖U₁ - U₂‖ := by
        rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
      rwa [hconj] at h
    calc
      ‖A₁ * U₁ * Z - A₂ * U₂ * Z‖
        = ‖(A₁ - A₂) * U₁ * Z + A₂ * (U₁ - U₂) * Z‖ := by rw [hsplit]
      _ ≤ ‖(A₁ - A₂) * U₁ * Z‖ + ‖A₂ * (U₁ - U₂) * Z‖ := norm_add_le _ _
      _ = ‖A₁ - A₂‖ + ‖U₁ - U₂‖ := by rw [hterm1, hterm2]
      _ ≤ (rest.length : ℝ) * ‖U₁ - U₂‖ + ‖U₁ - U₂‖ := by linarith
      _ = ((rest.length : ℝ) + 1) * ‖U₁ - U₂‖ := by ring

/-- Unified 2D Jordan-subspace action of `altPhaseMod`. -/
theorem altPhaseMod_jordan_action [Fintype ι] [DecidableEq ι]
    (U P₁ P₂ : Matrix ι ι ℂ) (φ₀ : ℝ) (Φ : List ℝ) (ς : ℝ)
    (v v' w w' : ι → ℂ)
    (hv : P₁ *ᵥ v = v) (hv' : P₁ *ᵥ v' = 0)
    (hw : P₂ *ᵥ w = w) (hw' : P₂ *ᵥ w' = 0)
    (hUv : U *ᵥ v = (ς : ℂ) • w + (Real.sqrt (1 - ς ^ 2) : ℂ) • w')
    (hUv' : U *ᵥ v' = (Real.sqrt (1 - ς ^ 2) : ℂ) • w - (ς : ℂ) • w')
    (hUhw : Uᴴ *ᵥ w = (ς : ℂ) • v + (Real.sqrt (1 - ς ^ 2) : ℂ) • v')
    (hUhw' : Uᴴ *ᵥ w' = (Real.sqrt (1 - ς ^ 2) : ℂ) • v - (ς : ℂ) • v') :
    ∀ c₀ c₁ : ℂ,
      let M := qspProdR φ₀ Φ ς
      let a₀ := M false false * c₀ + M false true * c₁
      let a₁ := M true false * c₀ + M true true * c₁
      altPhaseMod U P₁ P₂ φ₀ Φ *ᵥ (c₀ • v + c₁ • v') =
        if Φ.length % 2 = 0 then a₀ • v + a₁ • v' else a₀ • w + a₁ • w' := by
  induction Φ generalizing U P₁ P₂ v v' w w' with
  | nil =>
    intro c₀ c₁
    simp only [altPhaseMod, qspProdR_nil, List.length_nil, Nat.zero_mod, ite_true,
      qspZRot_false_false, qspZRot_true_true, qspZRot_false_true, qspZRot_true_false,
      zero_mul, add_zero, zero_add]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      projPhase_mulVec_range φ₀ hv, projPhase_mulVec_ker φ₀ hv', smul_smul, smul_smul,
      mul_comm c₀, mul_comm c₁]
  | cons φ rest ih =>
    intro c₀ c₁
    set d₀ := Complex.exp (φ * Complex.I) * c₀
    set d₁ := Complex.exp (-(φ * Complex.I)) * c₁
    have hstep1 : projPhase P₁ φ *ᵥ (c₀ • v + c₁ • v') = d₀ • v + d₁ • v' := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        projPhase_mulVec_range φ hv, projPhase_mulVec_ker φ hv', smul_smul, smul_smul,
        mul_comm c₀, mul_comm c₁]
    set e₀ := (ς : ℂ) * d₀ + (Real.sqrt (1 - ς ^ 2) : ℂ) * d₁
    set e₁ := (Real.sqrt (1 - ς ^ 2) : ℂ) * d₀ - (ς : ℂ) * d₁
    have hstep2 : U *ᵥ (d₀ • v + d₁ • v') = e₀ • w + e₁ • w' := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hUv, hUv']
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e₀, e₁]
      ring
    have hih := ih Uᴴ P₂ P₁ w w' v v' hw hw' hv hv' hUhw hUhw'
      (by simpa [Matrix.conjTranspose_conjTranspose] using hUv)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hUv') e₀ e₁
    have hmul : altPhaseMod U P₁ P₂ φ₀ (φ :: rest) *ᵥ (c₀ • v + c₁ • v') =
        altPhaseMod Uᴴ P₂ P₁ φ₀ rest *ᵥ (e₀ • w + e₁ • w') := by
      simp only [altPhaseMod, ← Matrix.mulVec_mulVec, hstep1, hstep2]
    rw [hmul, hih]
    have hM0 : qspProdR φ₀ (φ :: rest) ς false false * c₀ +
        qspProdR φ₀ (φ :: rest) ς false true * c₁ =
        qspProdR φ₀ rest ς false false * e₀ + qspProdR φ₀ rest ς false true * e₁ := by
      simp only [qspProdR_cons, Matrix.mul_apply, Fintype.sum_bool, qspR_false_false,
        qspR_false_true, qspR_true_false, qspR_true_true, qspZRot_false_false, qspZRot_true_true,
        qspZRot_false_true, qspZRot_true_false, mul_zero, add_zero, zero_add, e₀, e₁, d₀, d₁]
      ring
    have hM1 : qspProdR φ₀ (φ :: rest) ς true false * c₀ +
        qspProdR φ₀ (φ :: rest) ς true true * c₁ =
        qspProdR φ₀ rest ς true false * e₀ + qspProdR φ₀ rest ς true true * e₁ := by
      simp only [qspProdR_cons, Matrix.mul_apply, Fintype.sum_bool, qspR_false_false,
        qspR_false_true, qspR_true_false, qspR_true_true, qspZRot_false_false, qspZRot_true_true,
        qspZRot_false_true, qspZRot_true_false, mul_zero, add_zero, zero_add, e₀, e₁, d₀, d₁]
      ring
    simp only [List.length_cons]
    by_cases hpar : rest.length % 2 = 0
    · have hpar' : (rest.length + 1) % 2 ≠ 0 := by omega
      simp only [hpar, hpar', ite_true, ite_false, hM0, hM1]
    · have hpar' : (rest.length + 1) % 2 = 0 := by omega
      simp only [hpar, hpar', ite_true, ite_false, hM0, hM1]

/-- Auxiliary construction of the Jordan partner vectors `(v', w')` from a singular vector pair
`(v, w)` (or Hermitian eigenvector `w = v`, or `ς = 0, w = 0`) with `ς ∈ [-1, 1]`. -/
theorem exists_jordan_partners [Fintype ι] [DecidableEq ι]
    {U P₁ P₂ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) {ς : ℝ} (hς : |ς| ≤ 1)
    {v w : ι → ℂ} (hv : P₁ *ᵥ v = v) (hw : P₂ *ᵥ w = w)
    (hUv : P₂ *ᵥ (U *ᵥ v) = (ς : ℂ) • w) (hUhw : P₁ *ᵥ (Uᴴ *ᵥ w) = (ς : ℂ) • v)
    (hnorm_eq : |ς| = 1 → dotProduct (star w) w = dotProduct (star v) v) :
    ∃ v' w' : ι → ℂ,
      P₁ *ᵥ v' = 0 ∧ P₂ *ᵥ w' = 0 ∧
      U *ᵥ v = (ς : ℂ) • w + (Real.sqrt (1 - ς ^ 2) : ℂ) • w' ∧
      U *ᵥ v' = (Real.sqrt (1 - ς ^ 2) : ℂ) • w - (ς : ℂ) • w' ∧
      Uᴴ *ᵥ w = (ς : ℂ) • v + (Real.sqrt (1 - ς ^ 2) : ℂ) • v' ∧
      Uᴴ *ᵥ w' = (Real.sqrt (1 - ς ^ 2) : ℂ) • v - (ς : ℂ) • v' := by
  have _ := hP₁
  have h1 : 0 ≤ 1 - ς ^ 2 := by nlinarith [abs_le.mp hς]
  have hUUh : U * Uᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hUhU : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  by_cases hs : Real.sqrt (1 - ς ^ 2) = 0
  · have hς2 : ς ^ 2 = 1 := by
      have := Real.sq_sqrt h1
      rw [hs] at this
      linarith
    have hςabs : |ς| = 1 := by nlinarith [sq_abs ς, abs_nonneg ς]
    have hnwv := hnorm_eq hςabs
    have hς2c : ((ς : ℂ) * (ς : ℂ)) = 1 := by
      have : ς * ς = 1 := by nlinarith
      exact_mod_cast this
    have hUv_eq : U *ᵥ v = (ς : ℂ) • w := by
      set u : ι → ℂ := U *ᵥ v - (ς : ℂ) • w
      have hu_ker : P₂ *ᵥ u = 0 := by
        simp only [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hUv, hw, sub_self]
      have horth1 : dotProduct (star ((ς : ℂ) • w)) u = 0 := by
        have h1' : dotProduct (star w) u = dotProduct (star (P₂ *ᵥ w)) u := by rw [hw]
        have h2' : dotProduct (star (P₂ *ᵥ w)) u = dotProduct (star w) (P₂ *ᵥ u) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hP₂.1.eq]
        rw [star_smul, smul_dotProduct, h1', h2', hu_ker, dotProduct_zero, smul_zero]
      have horth2 : dotProduct (star u) ((ς : ℂ) • w) = 0 := by
        have h : star (dotProduct (star ((ς : ℂ) • w)) u) =
            dotProduct (star u) ((ς : ℂ) • w) := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [← h, horth1, star_zero]
      have hdecomp : U *ᵥ v = (ς : ℂ) • w + u := by simp [u]
      have hnormU : dotProduct (star (U *ᵥ v)) (U *ᵥ v) = dotProduct (star v) v := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUhU,
          Matrix.vecMul_one]
      have hdot_u : dotProduct (star u) u = 0 := by
        have hexp : dotProduct (star (U *ᵥ v)) (U *ᵥ v) =
            dotProduct (star ((ς : ℂ) • w)) ((ς : ℂ) • w) + dotProduct (star u) u := by
          conv_lhs => rw [hdecomp]
          rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2,
            add_zero, zero_add]
        have hsw : dotProduct (star ((ς : ℂ) • w)) ((ς : ℂ) • w) = dotProduct (star w) w := by
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, Complex.star_def,
            Complex.conj_ofReal, hς2c, one_smul]
        rw [hnormU, hsw, hnwv] at hexp
        exact (add_eq_left.mp hexp.symm)
      exact sub_eq_zero.mp (eq_zero_of_dotProduct_star_self hdot_u)
    have hUhw_eq : Uᴴ *ᵥ w = (ς : ℂ) • v := by
      have h := congrArg (fun x ↦ Uᴴ *ᵥ x) hUv_eq
      rw [Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec, Matrix.mulVec_smul] at h
      have h' := congrArg (fun x ↦ (ς : ℂ) • x) h
      rw [smul_smul, hς2c, one_smul] at h'
      exact h'.symm
    refine ⟨0, 0, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · simp [hs, hUv_eq]
    · simp [hs]
    · simp [hs, hUhw_eq]
    · simp [hs]
  · set s : ℝ := Real.sqrt (1 - ς ^ 2)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hs2 : ((s : ℂ) * (s : ℂ)) = 1 - (ς : ℂ) ^ 2 := by
      have : s * s = 1 - ς ^ 2 := Real.mul_self_sqrt h1
      exact_mod_cast this
    refine ⟨(s : ℂ)⁻¹ • (Uᴴ *ᵥ w - (ς : ℂ) • v), (s : ℂ)⁻¹ • (U *ᵥ v - (ς : ℂ) • w),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hUhw, hv, sub_self, smul_zero]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hUv, hw, sub_self, smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hsc, one_smul, add_sub_cancel]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hUUh, Matrix.one_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hsc]
      linear_combination -w i * hs2
    · rw [smul_smul, mul_inv_cancel₀ hsc, one_smul, add_sub_cancel]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        hUhU, Matrix.one_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hsc]
      linear_combination -v i * hs2

/-- Projected action of `altPhaseMod` on any singular/eigen-vector pair `(v, w)`. -/
theorem altPhaseMod_proj_action [Fintype ι] [DecidableEq ι]
    {U P₁ P₂ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) (φ₀ : ℝ) (Φ : List ℝ)
    {ς : ℝ} (hς : |ς| ≤ 1) {v w : ι → ℂ} (hv : P₁ *ᵥ v = v) (hw : P₂ *ᵥ w = w)
    (hUv : P₂ *ᵥ (U *ᵥ v) = (ς : ℂ) • w) (hUhw : P₁ *ᵥ (Uᴴ *ᵥ w) = (ς : ℂ) • v)
    (hnorm_eq : |ς| = 1 → dotProduct (star w) w = dotProduct (star v) v) :
    (if Φ.length % 2 = 0 then P₁ else P₂) *ᵥ (altPhaseMod U P₁ P₂ φ₀ Φ *ᵥ v) =
      (qspProdR φ₀ Φ ς false false) • (if Φ.length % 2 = 0 then v else w) := by
  rcases exists_jordan_partners hU hP₁ hP₂ hς hv hw hUv hUhw hnorm_eq with
    ⟨v', w', hv', hw', h1, h2, h3, h4⟩
  have hact := altPhaseMod_jordan_action U P₁ P₂ φ₀ Φ ς v v' w w' hv hv' hw hw' h1 h2 h3 h4 1 0
  simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero] at hact
  rw [hact]
  split_ifs with hpar
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv, hv', smul_zero, add_zero]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hw, hw', smul_zero, add_zero]

/-- Projected action of the single-ancilla real-part QSVT unitary `realAltPhaseMod` on any
singular/eigen-vector pair `(v, w)` (GSLW19 Theorem 17 / Corollary 18). -/
theorem realAltPhaseMod_proj_action [Fintype ι] [DecidableEq ι]
    {U P₁ P₂ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) (φ₀ : ℝ) (Φ : List ℝ)
    {ς : ℝ} (hς : |ς| ≤ 1) {v w : ι → ℂ} (hv : P₁ *ᵥ v = v) (hw : P₂ *ᵥ w = w)
    (hUv : P₂ *ᵥ (U *ᵥ v) = (ς : ℂ) • w) (hUhw : P₁ *ᵥ (Uᴴ *ᵥ w) = (ς : ℂ) • v)
    (hnorm_eq : |ς| = 1 → dotProduct (star w) w = dotProduct (star v) v) :
    (if Φ.length % 2 = 0 then P₁ else P₂) *ᵥ
        (topLeftBlock false (realAltPhaseMod U P₁ P₂ φ₀ Φ) *ᵥ v) =
      (((qspProdR φ₀ Φ ς false false).re : ℝ) : ℂ) •
        (if Φ.length % 2 = 0 then v else w) := by
  rw [topLeftBlock_realAltPhaseMod U hP₁ hP₂ φ₀ Φ, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_add]
  have hpos := altPhaseMod_proj_action hU hP₁ hP₂ φ₀ Φ hς hv hw hUv hUhw hnorm_eq
  have hneg := altPhaseMod_proj_action hU hP₁ hP₂ (-φ₀) (Φ.map Neg.neg) hς hv hw hUv hUhw hnorm_eq
  simp only [List.length_map] at hneg
  rw [hpos, hneg, ← add_smul, smul_smul, qspProdR_neg_phases]
  congr 1
  have hre : qspProdR φ₀ Φ ς false false + star (qspProdR φ₀ Φ ς false false) =
      ((2 * (qspProdR φ₀ Φ ς false false).re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [hre]
  push_cast; ring

end AlternatingPhaseModulation

section QSVTTheorem56

variable {ι : Type*}

/-- Polynomial evaluation on a Hermitian matrix equals its continuous functional calculus. -/
theorem aeval_hermitian_eq_cfc [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (P : Polynomial ℝ) :
    Polynomial.aeval A (P.map (algebraMap ℝ ℂ)) = hA.cfc (fun t ↦ P.eval t) := by
  apply mulVec_eq_of_eigenvectorBasis hA
  intro j
  rw [cfc_mulVec_eigenvectorBasis hA (fun t ↦ P.eval t) j]
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, Matrix.add_mulVec, Polynomial.eval_add,
      Complex.ofReal_add, add_smul, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Complex.coe_algebraMap, Complex.ofReal_mul, Complex.ofReal_pow]
    have hpow : ∀ k : ℕ, A ^ k *ᵥ (hA.eigenvectorBasis j).ofLp =
        ((hA.eigenvalues j : ℂ) ^ k) • (hA.eigenvectorBasis j).ofLp := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul]
        have heig : A *ᵥ (hA.eigenvectorBasis j).ofLp =
            ((hA.eigenvalues j : ℝ) : ℂ) • (hA.eigenvectorBasis j).ofLp := by
          have h := hA.mulVec_eigenvectorBasis j
          ext r
          have hr := congr_fun h r
          simpa [Complex.real_smul] using hr
        rw [heig, smul_smul, pow_succ', mul_comm]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      hpow n, smul_smul]

/-- Polynomial evaluation on a real diagonal matrix is diagonal entrywise evaluation. -/
theorem aeval_diagonal_real [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (P : Polynomial ℝ) :
    Polynomial.aeval (Matrix.diagonal (fun i ↦ (x i : ℂ))) (P.map (algebraMap ℝ ℂ)) =
      Matrix.diagonal (fun i ↦ ((P.eval (x i) : ℝ) : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, ihp, ihq]
    ext r c
    by_cases hrc : r = c <;> simp [hrc]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.diagonal_pow]
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp [Polynomial.eval_monomial]
    · simp [hrc]

/-- Helper embedding a vector `v : ι → ℂ` into `α × ι` supported on ancilla `z₀`. -/
private def embedAnc {α : Type*} [DecidableEq α] (z₀ : α) (v : ι → ℂ) : α × ι → ℂ :=
  fun p ↦ if p.1 = z₀ then v p.2 else 0

private theorem ancProj_mulVec_embedAnc {α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (z₀ : α) (v : ι → ℂ) :
    ancProj z₀ *ᵥ embedAnc z₀ v = embedAnc z₀ v := by
  ext ⟨a, i⟩
  simp only [ancProj, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, pureState_apply,
    ket_apply, Matrix.one_apply, embedAnc]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z₀]
  · rw [Finset.sum_eq_single i]
    · by_cases ha : a = z₀ <;> simp [ha]
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hb]
  · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim

private theorem ancProj_mulVec_U_embedAnc {α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (z₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) (v : ι → ℂ) :
    ancProj z₀ *ᵥ (U *ᵥ embedAnc z₀ v) = embedAnc z₀ (topLeftBlock z₀ U *ᵥ v) := by
  ext ⟨a, i⟩
  simp only [ancProj, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, pureState_apply,
    ket_apply, Matrix.one_apply, embedAnc, topLeftBlock_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z₀]
  · rw [Finset.sum_eq_single i]
    · by_cases ha : a = z₀
      · rw [ha]
        simp only [ite_true, star_one, mul_one, one_mul]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single z₀]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
        · intro b _ hb; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hb]
        · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim
      · simp [ha]
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  · intro b _ hb
    refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hb]
  · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim

private theorem dotProduct_embedAnc {α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (z₀ : α) (v : ι → ℂ) :
    dotProduct (star (embedAnc z₀ v)) (embedAnc z₀ v) = dotProduct (star v) v := by
  simp only [dotProduct, Pi.star_apply, embedAnc]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z₀]
  · simp
  · intro a _ ha; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [ha]
  · intro hmem; exact (hmem (Finset.mem_univ z₀)).elim

private theorem topLeftBlock_altPhaseMod_mulVec_of_singular {α : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {z₀ : α} {B : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : U ∈ unitaryGroup (α × ι) ℂ) (hB : topLeftBlock z₀ U = B)
    (φ₀ : ℝ) (Φ : List ℝ) {ς : ℝ} (hς_abs : |ς| ≤ 1) {v w : ι → ℂ}
    (hBw : B *ᵥ v = (ς : ℂ) • w) (hBhw : Bᴴ *ᵥ w = (ς : ℂ) • v)
    (hwnorm : |ς| = 1 → dotProduct (star w) w = dotProduct (star v) v) :
    topLeftBlock z₀ (altPhaseMod U (ancProj z₀) (ancProj z₀) φ₀ Φ) *ᵥ v =
      (qspProdR φ₀ Φ ς false false) • (if Φ.length % 2 = 0 then v else w) := by
  have hUh_block : topLeftBlock z₀ Uᴴ = Bᴴ := by
    rw [← hB]; ext i j; simp [topLeftBlock_apply, Matrix.conjTranspose_apply]
  have hUev : ancProj z₀ *ᵥ (U *ᵥ embedAnc z₀ v) = (ς : ℂ) • embedAnc z₀ w := by
    rw [ancProj_mulVec_U_embedAnc, hB, hBw]
    ext ⟨a, i⟩; by_cases ha : a = z₀ <;> simp [embedAnc, ha]
  have hUhew : ancProj z₀ *ᵥ (Uᴴ *ᵥ embedAnc z₀ w) = (ς : ℂ) • embedAnc z₀ v := by
    rw [ancProj_mulVec_U_embedAnc, hUh_block, hBhw]
    ext ⟨a, i⟩; by_cases ha : a = z₀ <;> simp [embedAnc, ha]
  have hproj := altPhaseMod_proj_action hU (isOrthProj_ancProj z₀) (isOrthProj_ancProj z₀) φ₀ Φ
    hς_abs (ancProj_mulVec_embedAnc z₀ v) (ancProj_mulVec_embedAnc z₀ w) hUev hUhew
    (by intro h1; rw [dotProduct_embedAnc, dotProduct_embedAnc]; exact hwnorm h1)
  simp only [ite_self] at hproj
  rw [ancProj_mulVec_U_embedAnc] at hproj
  ext i
  have hi := congr_fun hproj (z₀, i)
  split_ifs at hi ⊢ <;> simpa [embedAnc] using hi

/-- SVD invariance of QSVT: for any two unitaries `U₁, U₂` sharing the same top-left block `B`,
their alternating phase modulation sequences have identical top-left blocks. -/
theorem topLeftBlock_altPhaseMod_eq_of_same_block {α₁ α₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂] [Fintype ι] [DecidableEq ι]
    {z₁ : α₁} {z₂ : α₂} {B : Matrix ι ι ℂ}
    {U₁ : Matrix (α₁ × ι) (α₁ × ι) ℂ} {U₂ : Matrix (α₂ × ι) (α₂ × ι) ℂ}
    (hU₁ : U₁ ∈ unitaryGroup (α₁ × ι) ℂ) (hU₂ : U₂ ∈ unitaryGroup (α₂ × ι) ℂ)
    (hB₁ : topLeftBlock z₁ U₁ = B) (hB₂ : topLeftBlock z₂ U₂ = B)
    (φ₀ : ℝ) (Φ : List ℝ) :
    topLeftBlock z₁ (altPhaseMod U₁ (ancProj z₁) (ancProj z₁) φ₀ Φ) =
      topLeftBlock z₂ (altPhaseMod U₂ (ancProj z₂) (ancProj z₂) φ₀ Φ) := by
  have hB_le : ‖B‖ ≤ 1 := by
    rw [← hB₁]; exact l2_opNorm_topLeftBlock_le_one z₁ hU₁
  have hBHB_h : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hBHB_psd : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  apply mulVec_eq_of_eigenvectorBasis hBHB_h
  intro k
  set v := (hBHB_h.eigenvectorBasis k).ofLp
  set lam := hBHB_h.eigenvalues k
  have hlam0 : 0 ≤ lam := hBHB_psd.eigenvalues_nonneg k
  have hv_eig : (Bᴴ * B) *ᵥ v = (lam : ℂ) • v := by
    have h := hBHB_h.mulVec_eigenvectorBasis k
    ext r
    have hr := congr_fun h r
    simpa [v, lam, Complex.real_smul] using hr
  have hv_norm : dotProduct (star v) v = 1 := by
    have h1 := hBHB_h.eigenvectorBasis.orthonormal.1 k
    have hre : (star v ⬝ᵥ v).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun x _ ↦ by ring
    apply Complex.ext
    · have hsq : ‖hBHB_h.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h1]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.one_re, v]
      rw [← hsq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    · simp [hre]
  have hlam1 : lam ≤ 1 := by
    have hpsd := posSemidef_one_sub_conjTranspose_mul_self hB_le
    have hre := hpsd.re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub, dotProduct_smul,
      hv_norm] at hre
    simp only [smul_eq_mul, mul_one, RCLike.re_to_complex, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re] at hre
    linarith
  set ς := Real.sqrt lam
  have hς_abs : |ς| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt lam ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hlam1
      _ = 1 := Real.sqrt_one
  have hς_sq : ς ^ 2 = lam := Real.sq_sqrt hlam0
  have hBv_dot : dotProduct (star (B *ᵥ v)) (B *ᵥ v) = (lam : ℂ) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  by_cases hς0 : ς = 0
  · have hlam_zero : lam = 0 := by rw [← hς_sq, hς0]; norm_num
    have hBv0 : B *ᵥ v = 0 := by
      rw [hlam_zero, Complex.ofReal_zero] at hBv_dot
      exact eq_zero_of_dotProduct_star_self hBv_dot
    have h1 := topLeftBlock_altPhaseMod_mulVec_of_singular hU₁ hB₁ φ₀ Φ hς_abs
      (v := v) (w := 0) (by simp [hς0, hBv0]) (by simp [hς0])
      (by intro h; rw [hς0, abs_zero] at h; norm_num at h)
    have h2 := topLeftBlock_altPhaseMod_mulVec_of_singular hU₂ hB₂ φ₀ Φ hς_abs
      (v := v) (w := 0) (by simp [hς0, hBv0]) (by simp [hς0])
      (by intro h; rw [hς0, abs_zero] at h; norm_num at h)
    rw [h1, h2]
  · set w : ι → ℂ := (ς : ℂ)⁻¹ • (B *ᵥ v)
    have hςc : (ς : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hς0
    have hBw : B *ᵥ v = (ς : ℂ) • w := by
      simp [w, smul_smul, mul_inv_cancel₀ hςc]
    have hBhw : Bᴴ *ᵥ w = (ς : ℂ) • v := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv_eig, smul_smul]
      congr 1
      have hlamc : (lam : ℂ) = (ς : ℂ) * (ς : ℂ) := by
        rw [← hς_sq]; push_cast; ring
      rw [hlamc, ← mul_assoc, inv_mul_cancel₀ hςc, one_mul]
    have hwnorm : dotProduct (star w) w = dotProduct (star v) v := by
      rw [hv_norm, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, hBv_dot,
        Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
      have hlamc : (lam : ℂ) = (ς : ℂ) * (ς : ℂ) := by
        rw [← hς_sq]; push_cast; ring
      rw [hlamc, smul_eq_mul]
      field_simp [hςc]
    have h1 := topLeftBlock_altPhaseMod_mulVec_of_singular hU₁ hB₁ φ₀ Φ hς_abs hBw hBhw
      (fun _ ↦ hwnorm)
    have h2 := topLeftBlock_altPhaseMod_mulVec_of_singular hU₂ hB₂ φ₀ Φ hς_abs hBw hBhw
      (fun _ ↦ hwnorm)
    rw [h1, h2]

/-- Single-ancilla definite-parity QSVT circuit reindexed as `((Bool × α) × ι)`. -/
noncomputable def qsvtDefiniteParityUnitary {α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (U : Matrix (α × ι) (α × ι) ℂ) (z₀ : α) (φ₀ : ℝ) (Φ : List ℝ) :
    Matrix ((Bool × α) × ι) ((Bool × α) × ι) ℂ :=
  (realAltPhaseMod U (ancProj z₀) (ancProj z₀) φ₀ Φ).submatrix
    (Equiv.prodAssoc Bool α ι) (Equiv.prodAssoc Bool α ι)

theorem qsvtDefiniteParityUnitary_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : U ∈ unitaryGroup (α × ι) ℂ) (z₀ : α) (φ₀ : ℝ) (Φ : List ℝ) :
    qsvtDefiniteParityUnitary U z₀ φ₀ Φ ∈ unitaryGroup ((Bool × α) × ι) ℂ :=
  submatrix_equiv_mem_unitaryGroup (Equiv.prodAssoc Bool α ι)
    (realAltPhaseMod_mem_unitaryGroup hU (isOrthProj_ancProj z₀) (isOrthProj_ancProj z₀) φ₀ Φ)

theorem topLeftBlock_qsvtDefiniteParityUnitary {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (U : Matrix (α × ι) (α × ι) ℂ) (z₀ : α) (φ₀ : ℝ) (Φ : List ℝ) :
    topLeftBlock (false, z₀) (qsvtDefiniteParityUnitary U z₀ φ₀ Φ) =
      ((2 : ℂ)⁻¹) • (topLeftBlock z₀ (altPhaseMod U (ancProj z₀) (ancProj z₀) φ₀ Φ) +
        topLeftBlock z₀ (altPhaseMod U (ancProj z₀) (ancProj z₀) (-φ₀) (Φ.map Neg.neg))) := by
  have h := topLeftBlock_realAltPhaseMod U (isOrthProj_ancProj z₀) (isOrthProj_ancProj z₀) φ₀ Φ
  ext i j
  have hij := congr_fun (congr_fun h (z₀, i)) (z₀, j)
  simpa [topLeftBlock_apply, qsvtDefiniteParityUnitary] using hij

/-- Exact Hermitian polynomial transformation for a definite-parity real polynomial `P`. -/
theorem qsvt_hermitian_definite_parity_exact {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hA : A.IsHermitian) (hU : IsExactBlockEncoding z₀ A U)
    {φ₀ : ℝ} {Φ : List ℝ} {P : Polynomial ℝ}
    (hP : ∀ x : ℝ, |x| ≤ 1 → (qspProdR φ₀ Φ x false false).re = P.eval x) :
    IsExactBlockEncoding (false, z₀) (Polynomial.aeval A (P.map (algebraMap ℝ ℂ)))
      (qsvtDefiniteParityUnitary U z₀ φ₀ Φ) where
  unitary := qsvtDefiniteParityUnitary_mem_unitaryGroup hU.unitary z₀ φ₀ Φ
  block_eq := by
    rw [aeval_hermitian_eq_cfc hA P]
    apply mulVec_eq_of_eigenvectorBasis hA
    intro j
    set v := (hA.eigenvectorBasis j).ofLp
    set ev := hA.eigenvalues j
    have hv_eig : A *ᵥ v = (ev : ℂ) • v := by
      have h := hA.mulVec_eigenvectorBasis j
      ext r
      have hr := congr_fun h r
      simpa [v, ev, Complex.real_smul] using hr
    have hA_le : ‖A‖ ≤ 1 := by rw [← hU.block_eq]; exact l2_opNorm_topLeftBlock_le_one z₀ hU.unitary
    have hev_le : |ev| ≤ 1 := by
      have hv1 : ‖hA.eigenvectorBasis j‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
      have hAv : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (hA.eigenvectorBasis j) =
          (ev : ℂ) • hA.eigenvectorBasis j := by
        apply WithLp.ofLp_injective 2
        simpa [Matrix.ofLp_toEuclideanCLM] using hv_eig
      have hn : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (hA.eigenvectorBasis j)‖ ≤
          ‖A‖ * ‖hA.eigenvectorBasis j‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (hA.eigenvectorBasis j)
      rw [hAv, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv1, mul_one, mul_one] at hn
      exact hn.trans hA_le
    have hUh_block : topLeftBlock z₀ Uᴴ = A := by
      rw [← hA.eq, ← hU.block_eq]; ext r c; simp [topLeftBlock_apply, Matrix.conjTranspose_apply]
    have hUev : ancProj z₀ *ᵥ (U *ᵥ embedAnc z₀ v) = (ev : ℂ) • embedAnc z₀ v := by
      rw [ancProj_mulVec_U_embedAnc, hU.block_eq, hv_eig]
      ext ⟨a, i⟩; by_cases ha : a = z₀ <;> simp [embedAnc, ha]
    have hUhev : ancProj z₀ *ᵥ (Uᴴ *ᵥ embedAnc z₀ v) = (ev : ℂ) • embedAnc z₀ v := by
      rw [ancProj_mulVec_U_embedAnc, hUh_block, hv_eig]
      ext ⟨a, i⟩; by_cases ha : a = z₀ <;> simp [embedAnc, ha]
    have hproj := realAltPhaseMod_proj_action hU.unitary (isOrthProj_ancProj z₀)
      (isOrthProj_ancProj z₀) φ₀ Φ hev_le (ancProj_mulVec_embedAnc z₀ v)
      (ancProj_mulVec_embedAnc z₀ v) hUev hUhev (fun _ ↦ rfl)
    simp only [ite_self] at hproj
    rw [ancProj_mulVec_U_embedAnc] at hproj
    rw [cfc_mulVec_eigenvectorBasis hA (fun t ↦ P.eval t) j, ← hP ev hev_le]
    have htop_eq : topLeftBlock (false, z₀) (qsvtDefiniteParityUnitary U z₀ φ₀ Φ) =
        topLeftBlock z₀
          (topLeftBlock false (realAltPhaseMod U (ancProj z₀) (ancProj z₀) φ₀ Φ)) := by
      ext r c; simp [topLeftBlock_apply, qsvtDefiniteParityUnitary]
    rw [htop_eq]
    ext i
    have hi := congr_fun hproj (z₀, i)
    simpa [embedAnc] using hi

/-- Robustness of definite-parity QSVT (Gilyén et al. 2019 Lemma 22):
if `U` is an `(α, z₀, ε)`-block encoding of Hermitian `A` with `‖A‖ ≤ α`, then
`qsvtDefiniteParityUnitary U z₀ φ₀ Φ` is a `(1, (false, z₀), 2√2 d √(ε/α))`-block encoding of
`P(A / α)`. -/
theorem qsvt_robustness_definite_parity {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {scale ε : ℝ} (hscale : 0 < scale)
    {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ scale)
    (hU : IsBlockEncoding z₀ scale ε A U)
    {φ₀ : ℝ} {Φ : List ℝ} {P : Polynomial ℝ}
    (hP : ∀ x : ℝ, |x| ≤ 1 → (qspProdR φ₀ Φ x false false).re = P.eval x) :
    IsBlockEncoding (false, z₀) 1
      (2 * Real.sqrt 2 * (Φ.length : ℝ) * Real.sqrt (ε / scale))
      (Polynomial.aeval (((scale⁻¹ : ℝ) : ℂ) • A) (P.map (algebraMap ℝ ℂ)))
      (qsvtDefiniteParityUnitary U z₀ φ₀ Φ) where
  unitary := qsvtDefiniteParityUnitary_mem_unitaryGroup hU.unitary z₀ φ₀ Φ
  approx := by
    set A' : Matrix ι ι ℂ := ((scale⁻¹ : ℝ) : ℂ) • A
    set B : Matrix ι ι ℂ := topLeftBlock z₀ U
    have hA'_herm : A'.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hA.eq]
    have hA'_norm : ‖A'‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
      calc scale⁻¹ * ‖A‖ ≤ scale⁻¹ * scale :=
            mul_le_mul_of_nonneg_left hAnorm (inv_nonneg.mpr hscale.le)
        _ = 1 := inv_mul_cancel₀ hscale.ne'
    have hB_norm : ‖B‖ ≤ 1 := l2_opNorm_topLeftBlock_le_one z₀ hU.unitary
    have hBA_diff : ‖B - A'‖ ≤ ε / scale := by
      have hEq : B - A' = -(((scale⁻¹ : ℝ) : ℂ) • (A - (scale : ℂ) • B)) := by
        simp only [A', smul_sub, smul_smul]
        rw [show ((scale⁻¹ : ℝ) : ℂ) * (scale : ℂ) = 1 by
          norm_cast; exact inv_mul_cancel₀ hscale.ne', one_smul]
        abel
      rw [hEq, norm_neg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hscale.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hU.approx (inv_nonneg.mpr hscale.le)
    let WB := halmosDilation hB_norm
    let WA := halmosDilation hA'_norm
    have hWA_enc : IsExactBlockEncoding false A' WA :=
      ⟨halmosDilation_mem_unitaryGroup hA'_norm, topLeftBlock_halmosDilation hA'_norm⟩
    have hQSVT_A := qsvt_hermitian_definite_parity_exact hA'_herm hWA_enc hP
    have hsame_pos := topLeftBlock_altPhaseMod_eq_of_same_block hU.unitary
      (halmosDilation_mem_unitaryGroup hB_norm) rfl (topLeftBlock_halmosDilation hB_norm) φ₀ Φ
    have hsame_neg := topLeftBlock_altPhaseMod_eq_of_same_block hU.unitary
      (halmosDilation_mem_unitaryGroup hB_norm) rfl (topLeftBlock_halmosDilation hB_norm)
      (-φ₀) (Φ.map Neg.neg)
    have hblock_U : topLeftBlock (false, z₀) (qsvtDefiniteParityUnitary U z₀ φ₀ Φ) =
        topLeftBlock (false, false) (qsvtDefiniteParityUnitary WB false φ₀ Φ) := by
      rw [topLeftBlock_qsvtDefiniteParityUnitary, topLeftBlock_qsvtDefiniteParityUnitary,
        hsame_pos, hsame_neg]
    simp only [Complex.ofReal_one, one_smul]
    rw [hblock_U, ← hQSVT_A.block_eq, topLeftBlock_qsvtDefiniteParityUnitary,
      topLeftBlock_qsvtDefiniteParityUnitary, ← smul_sub, norm_smul, norm_inv, Complex.norm_ofNat]
    have hsub : (topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) φ₀ Φ) +
          topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) (-φ₀)
            (Φ.map Neg.neg))) -
        (topLeftBlock false (altPhaseMod WB (ancProj false) (ancProj false) φ₀ Φ) +
          topLeftBlock false (altPhaseMod WB (ancProj false) (ancProj false) (-φ₀)
            (Φ.map Neg.neg))) =
        topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) φ₀ Φ -
          altPhaseMod WB (ancProj false) (ancProj false) φ₀ Φ) +
        topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) (-φ₀) (Φ.map Neg.neg) -
          altPhaseMod WB (ancProj false) (ancProj false) (-φ₀) (Φ.map Neg.neg)) := by
      ext i j; simp [topLeftBlock_apply]; ring
    rw [hsub]
    have hW_diff : ‖WA - WB‖ ≤ 2 * Real.sqrt 2 * Real.sqrt (ε / scale) := by
      have h1 := l2_opNorm_halmosDilation_sub_le hA'_norm hB_norm
      rw [norm_sub_rev A' B] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBA_diff) (by positivity))
    have ht1 : ‖topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) φ₀ Φ -
        altPhaseMod WB (ancProj false) (ancProj false) φ₀ Φ)‖ ≤
        (Φ.length : ℝ) * ‖WA - WB‖ :=
      (l2_opNorm_topLeftBlock_le false _).trans
        (l2_opNorm_altPhaseMod_sub_le (halmosDilation_mem_unitaryGroup hA'_norm)
          (halmosDilation_mem_unitaryGroup hB_norm) (isOrthProj_ancProj false)
          (isOrthProj_ancProj false) φ₀ Φ)
    have ht2 : ‖topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) (-φ₀)
          (Φ.map Neg.neg) -
        altPhaseMod WB (ancProj false) (ancProj false) (-φ₀) (Φ.map Neg.neg))‖ ≤
        (Φ.length : ℝ) * ‖WA - WB‖ := by
      have h := (l2_opNorm_topLeftBlock_le false _).trans
        (l2_opNorm_altPhaseMod_sub_le (halmosDilation_mem_unitaryGroup hA'_norm)
          (halmosDilation_mem_unitaryGroup hB_norm) (isOrthProj_ancProj false)
          (isOrthProj_ancProj false) (-φ₀) (Φ.map Neg.neg))
      simpa [List.length_map] using h
    calc
      (2 : ℝ)⁻¹ * ‖topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) φ₀ Φ -
            altPhaseMod WB (ancProj false) (ancProj false) φ₀ Φ) +
          topLeftBlock false (altPhaseMod WA (ancProj false) (ancProj false) (-φ₀) (Φ.map Neg.neg) -
            altPhaseMod WB (ancProj false) (ancProj false) (-φ₀) (Φ.map Neg.neg))‖
        ≤ (2 : ℝ)⁻¹ * ((Φ.length : ℝ) * ‖WA - WB‖ + (Φ.length : ℝ) * ‖WA - WB‖) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ht1 ht2)) (by positivity)
      _ = (Φ.length : ℝ) * ‖WA - WB‖ := by ring
      _ ≤ (Φ.length : ℝ) * (2 * Real.sqrt 2 * Real.sqrt (ε / scale)) :=
            mul_le_mul_of_nonneg_left hW_diff (Nat.cast_nonneg _)
      _ = 2 * Real.sqrt 2 * (Φ.length : ℝ) * Real.sqrt (ε / scale) := by ring

/-- One-qubit LCU half-sum of two block encodings on the same ancilla space `β × ι`:
`(H ⊗ I) · (|0⟩⟨0| ⊗ V₀ + |1⟩⟨1| ⊗ V₁) · (H ⊗ I)` reindexed as `(Bool × β) × ι`. -/
noncomputable def halfSumBlockEncoding {β : Type*} [Fintype β] [DecidableEq β] [Fintype ι]
    [DecidableEq ι] (V₀ V₁ : Matrix (β × ι) (β × ι) ℂ) :
    Matrix ((Bool × β) × ι) ((Bool × β) × ι) ℂ :=
  let sel : Matrix (Bool × (β × ι)) (Bool × (β × ι)) ℂ :=
    pureState (ket false) ⊗ₖ V₀ + pureState (ket true) ⊗ₖ V₁
  let H : Matrix (Bool × (β × ι)) (Bool × (β × ι)) ℂ :=
    Gate.hadamardMatrix ⊗ₖ (1 : Matrix (β × ι) (β × ι) ℂ)
  (H * sel * H).submatrix (Equiv.prodAssoc Bool β ι) (Equiv.prodAssoc Bool β ι)

theorem halfSumBlockEncoding_mem_unitaryGroup {β : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] {V₀ V₁ : Matrix (β × ι) (β × ι) ℂ}
    (hV₀ : V₀ ∈ unitaryGroup (β × ι) ℂ) (hV₁ : V₁ ∈ unitaryGroup (β × ι) ℂ) :
    halfSumBlockEncoding V₀ V₁ ∈ unitaryGroup ((Bool × β) × ι) ℂ := by
  have hsel : pureState (ket false) ⊗ₖ V₀ + pureState (ket true) ⊗ₖ V₁ ∈
      unitaryGroup (Bool × (β × ι)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hP00 : pureState (ket false) * pureState (ket false) = pureState (ket false) := by
      ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
    have hP11 : pureState (ket true) * pureState (ket true) = pureState (ket true) := by
      ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
    have hP01 : pureState (ket false) * pureState (ket true) = 0 := by
      ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
    have hP10 : pureState (ket true) * pureState (ket false) = 0 := by
      ext a b; cases a <;> cases b <;> simp [Matrix.mul_apply, pureState_apply, ket_apply]
    have hP0h : (pureState (ket false))ᴴ = pureState (ket false) := by
      ext a b; cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, pureState_apply, ket_apply]
    have hP1h : (pureState (ket true))ᴴ = pureState (ket true) := by
      ext a b; cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, pureState_apply, ket_apply]
    have hV0u : V₀ * V₀ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV₀
    have hV1u : V₁ * V₁ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV₁
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
      kronecker_conjTranspose, kronecker_conjTranspose, hP0h, hP1h]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hP00, hP11, hP01, hP10,
      hV0u, hV1u, Matrix.zero_kronecker, add_zero, zero_add, ← Matrix.add_kronecker]
    have hsum1 : pureState (ket false) + pureState (ket true) = (1 : Matrix Bool Bool ℂ) := by
      ext a b; cases a <;> cases b <;> simp [pureState_apply, ket_apply]
    rw [hsum1, Matrix.one_kronecker_one]
  have hH : Gate.hadamardMatrix ⊗ₖ (1 : Matrix (β × ι) (β × ι) ℂ) ∈
      unitaryGroup (Bool × (β × ι)) ℂ :=
    kronecker_mem_unitaryGroup Gate.hadamardMatrix_mem_unitaryGroup (one_mem _)
  exact submatrix_equiv_mem_unitaryGroup (Equiv.prodAssoc Bool β ι) (mul_mem (mul_mem hH hsel) hH)

theorem topLeftBlock_halfSumBlockEncoding {β : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (z : β) (V₀ V₁ : Matrix (β × ι) (β × ι) ℂ) :
    topLeftBlock (false, z) (halfSumBlockEncoding V₀ V₁) =
      ((2 : ℂ)⁻¹) • (topLeftBlock z V₀ + topLeftBlock z V₁) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_num
  have hH0 : Gate.hadamardMatrix * pureState (ket false) * Gate.hadamardMatrix =
      ((2 : ℂ)⁻¹) • Matrix.of (fun _ _ : Bool ↦ (1 : ℂ)) := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Gate.hadamardMatrix, pureState_apply, ket_apply, hsq]
  have hH1 : Gate.hadamardMatrix * pureState (ket true) * Gate.hadamardMatrix =
      ((2 : ℂ)⁻¹) • Matrix.of (fun a b : Bool ↦ if a = b then (1 : ℂ) else -1) := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Gate.hadamardMatrix, pureState_apply, ket_apply, hsq]
  have hprod : (Gate.hadamardMatrix ⊗ₖ (1 : Matrix (β × ι) (β × ι) ℂ)) *
      (pureState (ket false) ⊗ₖ V₀ + pureState (ket true) ⊗ₖ V₁) *
      (Gate.hadamardMatrix ⊗ₖ (1 : Matrix (β × ι) (β × ι) ℂ)) =
      (Gate.hadamardMatrix * pureState (ket false) * Gate.hadamardMatrix) ⊗ₖ V₀ +
        (Gate.hadamardMatrix * pureState (ket true) * Gate.hadamardMatrix) ⊗ₖ V₁ := by
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
  ext i j
  dsimp only [halfSumBlockEncoding]
  simp only [topLeftBlock_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply]
  rw [hprod]
  simp only [hH0, hH1, topLeftBlock_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ite_true, mul_one, mul_add]

/-- Even/odd decomposition of any real polynomial `P` of degree `≤ d` bounded by `1 / 2` on
`[-1, 1]`. -/
private theorem exists_even_odd_decomp {d : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d)
    (hbdd : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1 / 2) :
    ∃ (de do_ : ℕ) (Pe Po : Polynomial ℝ),
      de ≤ d ∧ do_ ≤ d ∧
      Pe.natDegree ≤ de ∧ Po.natDegree ≤ do_ ∧
      HasParity de Pe ∧ HasParity do_ Po ∧
      (∀ x : ℝ, |x| ≤ 1 → |Pe.eval x| ≤ 1) ∧
      (∀ x : ℝ, |x| ≤ 1 → |Po.eval x| ≤ 1) ∧
      C (2 : ℝ) * P = Pe + Po := by
  let Pe : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), if k % 2 = 0 then C (2 * P.coeff k) * X ^ k else 0
  let Po : Polynomial ℝ :=
    ∑ k ∈ Finset.range (d + 1), if k % 2 = 1 then C (2 * P.coeff k) * X ^ k else 0
  let de : ℕ := 2 * (d / 2)
  let do_ : ℕ := if d = 0 then 0 else if d % 2 = 1 then d else d - 1
  have hsum : C (2 : ℝ) * P = Pe + Po := by
    ext k
    have hcoeff_e : Pe.coeff k = if k < d + 1 ∧ k % 2 = 0 then 2 * P.coeff k else 0 := by
      change (Polynomial.lcoeff ℝ k) Pe = _
      simp only [Pe, map_sum, Polynomial.lcoeff_apply]
      by_cases hk : k < d + 1
      · rw [Finset.sum_eq_single k]
        · by_cases hm : k % 2 = 0
          · simp only [hk, hm, and_self, ite_true, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              mul_one]
          · simp only [hk, hm, and_false, ite_false, Polynomial.coeff_zero]
        · intro j _ hjk
          split_ifs
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk, ite_false,
              mul_zero]
          · exact Polynomial.coeff_zero k
        · intro hmem; exact (hmem (Finset.mem_range.mpr hk)).elim
      · have hnot : ¬ (k < d + 1 ∧ k % 2 = 0) := fun h ↦ hk h.1
        simp only [hnot, ite_false]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : k ≠ j := by
          have := Finset.mem_range.mp hj; omega
        split_ifs
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, ite_false, mul_zero]
        · exact Polynomial.coeff_zero k
    have hcoeff_o : Po.coeff k = if k < d + 1 ∧ k % 2 = 1 then 2 * P.coeff k else 0 := by
      change (Polynomial.lcoeff ℝ k) Po = _
      simp only [Po, map_sum, Polynomial.lcoeff_apply]
      by_cases hk : k < d + 1
      · rw [Finset.sum_eq_single k]
        · by_cases hm : k % 2 = 1
          · simp only [hk, hm, and_self, ite_true, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              mul_one]
          · simp only [hk, hm, and_false, ite_false, Polynomial.coeff_zero]
        · intro j _ hjk
          split_ifs
          · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hjk, ite_false,
              mul_zero]
          · exact Polynomial.coeff_zero k
        · intro hmem; exact (hmem (Finset.mem_range.mpr hk)).elim
      · have hnot : ¬ (k < d + 1 ∧ k % 2 = 1) := fun h ↦ hk h.1
        simp only [hnot, ite_false]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : k ≠ j := by
          have := Finset.mem_range.mp hj; omega
        split_ifs
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne, ite_false, mul_zero]
        · exact Polynomial.coeff_zero k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, hcoeff_e, hcoeff_o]
    by_cases hk : k < d + 1
    · rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hk, hm]
    · have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hk, h0]
  have hPe_neg : ∀ x : ℝ, Pe.eval (-x) = Pe.eval x := by
    intro x
    change (Polynomial.evalRingHom (-x)) Pe = (Polynomial.evalRingHom x) Pe
    simp only [Pe, map_sum, Polynomial.coe_evalRingHom]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hm
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Even.neg_pow (Nat.even_iff.mpr hm)]
    · simp
  have hPo_neg : ∀ x : ℝ, Po.eval (-x) = -Po.eval x := by
    intro x
    change (Polynomial.evalRingHom (-x)) Po = -((Polynomial.evalRingHom x) Po)
    simp only [Po, map_sum, Polynomial.coe_evalRingHom, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hm
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Odd.neg_pow (Nat.odd_iff.mpr hm)]; ring
    · simp
  have heval_sum : ∀ x : ℝ, Pe.eval x + Po.eval x = 2 * P.eval x := by
    intro x
    have := congrArg (Polynomial.eval x) hsum
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using this.symm
  have hPe_eval : ∀ x : ℝ, Pe.eval x = P.eval x + P.eval (-x) := by
    intro x
    have h1 := heval_sum x
    have h2 := heval_sum (-x)
    rw [hPe_neg, hPo_neg] at h2
    linarith
  have hPo_eval : ∀ x : ℝ, Po.eval x = P.eval x - P.eval (-x) := by
    intro x
    have h1 := heval_sum x
    have h2 := heval_sum (-x)
    rw [hPe_neg, hPo_neg] at h2
    linarith
  refine ⟨de, do_, Pe, Po, by omega, by dsimp [do_]; split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_, ?_,
    hsum⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hm
    · calc
        (C (2 * P.coeff k) * X ^ k).natDegree
          ≤ (C (2 * P.coeff k)).natDegree + (X ^ k : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + k := add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le k)
        _ ≤ de := by omega
    · simp
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hm
    · calc
        (C (2 * P.coeff k) * X ^ k).natDegree
          ≤ (C (2 * P.coeff k)).natDegree + (X ^ k : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + k := add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le k)
        _ ≤ do_ := by dsimp [do_]; split_ifs <;> omega
    · simp
  · rw [hasParity_iff]
    intro k hk
    have hcoeff : Pe.coeff k = ∑ j ∈ Finset.range (d + 1),
        (if j % 2 = 0 then C (2 * P.coeff j) * X ^ j else 0).coeff k := by
      change (Polynomial.lcoeff ℝ k) Pe = _; simp only [Pe, map_sum, Polynomial.lcoeff_apply]
    rw [hcoeff] at hk
    have ⟨j, _, hj⟩ : ∃ j ∈ Finset.range (d + 1),
        (if j % 2 = 0 then C (2 * P.coeff j) * X ^ j else 0).coeff k ≠ (0 : ℝ) := by
      by_contra hall; push Not at hall; exact hk (Finset.sum_eq_zero hall)
    split_ifs at hj with hm
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hj
      by_cases hkj : k = j
      · subst hkj; omega
      · simp [hkj] at hj
    · simp at hj
  · rw [hasParity_iff]
    intro k hk
    have hcoeff : Po.coeff k = ∑ j ∈ Finset.range (d + 1),
        (if j % 2 = 1 then C (2 * P.coeff j) * X ^ j else 0).coeff k := by
      change (Polynomial.lcoeff ℝ k) Po = _; simp only [Po, map_sum, Polynomial.lcoeff_apply]
    rw [hcoeff] at hk
    have ⟨j, hjr, hj⟩ : ∃ j ∈ Finset.range (d + 1),
        (if j % 2 = 1 then C (2 * P.coeff j) * X ^ j else 0).coeff k ≠ (0 : ℝ) := by
      by_contra hall; push Not at hall; exact hk (Finset.sum_eq_zero hall)
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
    split_ifs at hj with hm
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hj
      by_cases hkj : k = j
      · subst hkj; dsimp [do_]; split_ifs <;> omega
      · simp [hkj] at hj
    · simp at hj
  · intro x hx
    rw [hPe_eval]
    have h1 := hbdd x hx
    have h2 := hbdd (-x) (by simpa using hx)
    calc |P.eval x + P.eval (-x)| ≤ |P.eval x| + |P.eval (-x)| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
      _ = 1 := by norm_num
  · intro x hx
    rw [hPo_eval]
    have h1 := hbdd x hx
    have h2 := hbdd (-x) (by simpa using hx)
    calc |P.eval x - P.eval (-x)| ≤ |P.eval x| + |P.eval (-x)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
      _ = 1 := by norm_num

/-- Lemma (`lemma: qsvt` / `lemma: theorem56`, `main.tex:550-561`, Gilyén et al. 2019 Theorem 56):
Given an `(α, z₀, ε)`-block encoding `U` of a Hermitian matrix `A` with `‖A‖ ≤ α` (`0 < α`),
and any real polynomial `P` of degree `≤ d` satisfying `|P(x)| ≤ 1 / 2` on `[-1, 1]`,
there exists a unitary `Ũ` on `((Bool × Bool) × α_anc) × ι` (adding `2` ancilla qubits) which is a
`(1, ((false, false), z₀), 4 d √(ε / α))`-block encoding of `P(A / α)`. -/
theorem lemma_theorem56_qsvt {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {scale ε : ℝ} (hscale : 0 < scale)
    {A : Matrix ι ι ℂ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ scale)
    (hU : IsBlockEncoding z₀ scale ε A U)
    {d : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d)
    (hbdd : ∀ x : ℝ, |x| ≤ 1 → |P.eval x| ≤ 1 / 2) :
    ∃ U_tilde : Matrix (((Bool × Bool) × α) × ι) (((Bool × Bool) × α) × ι) ℂ,
      IsBlockEncoding ((false, false), z₀) 1 (4 * (d : ℝ) * Real.sqrt (ε / scale))
        (Polynomial.aeval (((scale⁻¹ : ℝ) : ℂ) • A) (P.map (algebraMap ℝ ℂ)))
        U_tilde := by
  rcases exists_even_odd_decomp P hdeg hbdd with
    ⟨de, do_, Pe, Po, hde_le, hdo_le, hPe_deg, hPo_deg, hPe_par, hPo_par, hPe_bdd, hPo_bdd, hsum⟩
  rcases exists_qsp_phases_real_R Pe hPe_deg hPe_par hPe_bdd with ⟨φe, Φe, hlene, hΦe⟩
  rcases exists_qsp_phases_real_R Po hPo_deg hPo_par hPo_bdd with ⟨φo, Φo, hleno, hΦo⟩
  let Ve := qsvtDefiniteParityUnitary U z₀ φe Φe
  let Vo := qsvtDefiniteParityUnitary U z₀ φo Φo
  have hVe := qsvt_robustness_definite_parity hscale hA hAnorm hU hΦe
  have hVo := qsvt_robustness_definite_parity hscale hA hAnorm hU hΦo
  let V := halfSumBlockEncoding Ve Vo
  let e : ((Bool × (Bool × α)) × ι) ≃ (((Bool × Bool) × α) × ι) :=
    Equiv.prodCongr (Equiv.prodAssoc Bool Bool α).symm (Equiv.refl ι)
  refine ⟨V.submatrix e.symm e.symm, ?_⟩
  constructor
  · exact submatrix_equiv_mem_unitaryGroup e.symm
      (halfSumBlockEncoding_mem_unitaryGroup hVe.unitary hVo.unitary)
  · set A' : Matrix ι ι ℂ := ((scale⁻¹ : ℝ) : ℂ) • A
    have htop : topLeftBlock ((false, false), z₀) (V.submatrix e.symm e.symm) =
        ((2 : ℂ)⁻¹) • (topLeftBlock (false, z₀) Ve + topLeftBlock (false, z₀) Vo) := by
      have h1 : topLeftBlock ((false, false), z₀) (V.submatrix e.symm e.symm) =
          topLeftBlock (false, (false, z₀)) V := by
        ext i j; simp [topLeftBlock_apply, e]
      rw [h1, topLeftBlock_halfSumBlockEncoding]
    have hPA : Polynomial.aeval A' (P.map (algebraMap ℝ ℂ)) =
        ((2 : ℂ)⁻¹) • (Polynomial.aeval A' (Pe.map (algebraMap ℝ ℂ)) +
          Polynomial.aeval A' (Po.map (algebraMap ℝ ℂ))) := by
      have hmap := congrArg (fun q ↦ Polynomial.aeval A' (q.map (algebraMap ℝ ℂ))) hsum
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, map_mul, map_add,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at hmap
      rw [← hmap, smul_smul]
      norm_num
    simp only [Complex.ofReal_one, one_smul]
    rw [htop, hPA, ← smul_sub, norm_smul, norm_inv, Complex.norm_ofNat]
    have hsplit : (Polynomial.aeval A' (Pe.map (algebraMap ℝ ℂ)) +
          Polynomial.aeval A' (Po.map (algebraMap ℝ ℂ))) -
        (topLeftBlock (false, z₀) Ve + topLeftBlock (false, z₀) Vo) =
        (Polynomial.aeval A' (Pe.map (algebraMap ℝ ℂ)) - topLeftBlock (false, z₀) Ve) +
        (Polynomial.aeval A' (Po.map (algebraMap ℝ ℂ)) - topLeftBlock (false, z₀) Vo) := by
      abel
    rw [hsplit]
    have hVe' : ‖Polynomial.aeval A' (Pe.map (algebraMap ℝ ℂ)) - topLeftBlock (false, z₀) Ve‖ ≤
        2 * Real.sqrt 2 * (d : ℝ) * Real.sqrt (ε / scale) := by
      have h1 := hVe.approx
      simp only [Complex.ofReal_one, one_smul, hlene] at h1
      exact h1.trans (by
        have hle : (de : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hde_le
        gcongr)
    have hVo' : ‖Polynomial.aeval A' (Po.map (algebraMap ℝ ℂ)) - topLeftBlock (false, z₀) Vo‖ ≤
        2 * Real.sqrt 2 * (d : ℝ) * Real.sqrt (ε / scale) := by
      have h1 := hVo.approx
      simp only [Complex.ofReal_one, one_smul, hleno] at h1
      exact h1.trans (by
        have hle : (do_ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdo_le
        gcongr)
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 4 := by
      have : Real.sqrt 2 ≤ 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := Real.sqrt_sq (by norm_num)
      linarith
    calc
      (2 : ℝ)⁻¹ * ‖(Polynomial.aeval A' (Pe.map (algebraMap ℝ ℂ)) - topLeftBlock (false, z₀) Ve) +
          (Polynomial.aeval A' (Po.map (algebraMap ℝ ℂ)) - topLeftBlock (false, z₀) Vo)‖
        ≤ (2 : ℝ)⁻¹ * (2 * Real.sqrt 2 * (d : ℝ) * Real.sqrt (ε / scale) +
            2 * Real.sqrt 2 * (d : ℝ) * Real.sqrt (ε / scale)) :=
            mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add hVe' hVo')) (by positivity)
      _ = 2 * Real.sqrt 2 * ((d : ℝ) * Real.sqrt (ε / scale)) := by ring
      _ ≤ 4 * ((d : ℝ) * Real.sqrt (ε / scale)) :=
            mul_le_mul_of_nonneg_right h2sqrt2 (by positivity)
      _ = 4 * (d : ℝ) * Real.sqrt (ε / scale) := by ring

/-- Exact diagonal QSVT specialization (no parity restriction, `|P| ≤ 1 / 2` on `[-1, 1]`):
preserves exact real diagonality without approximation error. -/
theorem qsvt_diagonal_exact {α : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {z₀ : α} {x : ι → ℝ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : IsExactBlockEncoding z₀ (Matrix.diagonal fun i ↦ (x i : ℂ)) U)
    {d : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d)
    (hbdd : ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ 1 / 2) :
    ∃ U_tilde : Matrix (((Bool × Bool) × α) × ι) (((Bool × Bool) × α) × ι) ℂ,
      IsExactBlockEncoding ((false, false), z₀)
        (Matrix.diagonal fun i ↦ ((P.eval (x i) : ℝ) : ℂ)) U_tilde := by
  have hA : (Matrix.diagonal fun i ↦ (x i : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp
  have hAnorm : ‖Matrix.diagonal fun i ↦ (x i : ℂ)‖ ≤ 1 := by
    rw [← hU.block_eq]; exact l2_opNorm_topLeftBlock_le_one z₀ hU.unitary
  rcases lemma_theorem56_qsvt zero_lt_one hA hAnorm (hU.toIsBlockEncoding le_rfl) P hdeg hbdd with
    ⟨U_tilde, hUt⟩
  refine ⟨U_tilde, hUt.unitary, ?_⟩
  have happ := hUt.approx
  simp only [zero_div, Real.sqrt_zero, mul_zero, Complex.ofReal_one, one_smul, inv_one] at happ
  rw [aeval_diagonal_real] at happ
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp happ)).symm

/-- Exact diagonal QSVT specialization for a definite-parity polynomial `P` (`|P| ≤ 1` on
`[-1, 1]`): uses only `1` extra ancilla qubit (`Bool`) and preserves exact real diagonality. -/
theorem qsvt_diagonal_definite_parity_exact {α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {z₀ : α} {x : ι → ℝ} {U : Matrix (α × ι) (α × ι) ℂ}
    (hU : IsExactBlockEncoding z₀ (Matrix.diagonal fun i ↦ (x i : ℂ)) U)
    {d : ℕ} (P : Polynomial ℝ) (hdeg : P.natDegree ≤ d) (hpar : HasParity d P)
    (hbdd : ∀ t : ℝ, |t| ≤ 1 → |P.eval t| ≤ 1) :
    ∃ U_tilde : Matrix ((Bool × α) × ι) ((Bool × α) × ι) ℂ,
      IsExactBlockEncoding (false, z₀)
        (Matrix.diagonal fun i ↦ ((P.eval (x i) : ℝ) : ℂ)) U_tilde := by
  have hA : (Matrix.diagonal fun i ↦ (x i : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp
  rcases exists_qsp_phases_real_R P hdeg hpar hbdd with ⟨φ₀, Φ, _, hΦ⟩
  have h := qsvt_hermitian_definite_parity_exact hA hU hΦ
  rw [aeval_diagonal_real] at h
  exact ⟨qsvtDefiniteParityUnitary U z₀ φ₀ Φ, h⟩

end QSVTTheorem56

end Papers.arxiv_2412_18309
