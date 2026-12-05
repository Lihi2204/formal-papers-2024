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

public import Papers.arxiv_2412_03109.Gates

/-!
# Pauli Gate Channels and Signed Multi-Qubit Pauli CBEs (Appendix A1)

This module formalizes the Pauli-gate portion of Appendix A1 (`main.tex:408-468`) of Zhong-Xia
Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"*
(`arXiv:2412.03109`), together with the general $n$-qubit signed Pauli representation used in
Section 3.1 (`Lindblad.lean`).

## Main definitions

* `pauliXChannelProj`, `pauliYChannelProj`, `pauliZChannelProj`: optimal 2-Kraus $\eta = 1$
  channels for $\{X, Y, Z\}$ with $F_0 = |0\rangle\langle 0|$ (`main.tex:410-446`).
* `SinglePauli`, `SignedPauli`: arbitrary $n$-qubit signed Pauli operators
  $P \in \{\pm 1\} \times \{I, X, Y, Z\}^{\otimes n}$ with their single-Kraus left/right factors
  $P_1, P_2$ and channel `SignedPauli.toChannel`.
* `pauliXChannelId`, `pauliYChannelId`, `pauliZChannelId`: single-Kraus $\eta = 1$ channels with
  $F_0 = I$ (`main.tex:448-468`).

## Main results

* `isPQCOp_pauliXChannelProj`, `isPQCOp_pauliYChannelProj`, `isPQCOp_pauliZChannelProj`.
* `SignedPauli.leftOp_kronecker_entryConj_rightOp`, `SignedPauli.isPQCOp_toChannel`.
* Formalization-note witnesses for Appendix A1 Pauli typos (`main.tex:423-446`):
  `paperPauliYChannelProj_counterexample`, `paperPauliZChannelProj_counterexample`.
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker

/-! ### Appendix A1: Pauli gate channels with $F_0 = |0\rangle\langle 0|$ (`main.tex:408-446`) -/

/-- Optimal 2-Kraus-operator channel for $X$ with $F_0 = |0\rangle\langle 0|$ and $\eta = 1$
(exact match with `main.tex:410-420`). -/
noncomputable def pauliXChannelProj : BlockDiagChannel (Fin 1 → Bool) where
  numKraus := 2
  K := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • 1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliX1
  L := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliX1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • 1
  sum_K_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, conjTranspose_one, pauliX1_isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_one, pauliX1_mul_self, Complex.star_def,
      Complex.conj_ofReal, h2, ← add_smul]
    norm_num
  sum_L_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, conjTranspose_one, pauliX1_isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_one, pauliX1_mul_self, Complex.star_def,
      Complex.conj_ofReal, h2, ← add_smul]
    norm_num

theorem isPQCOp_pauliXChannelProj : IsPQCOp pauliXChannelProj pauliX1 1 := by
  refine isPQCOp_iff.mpr ⟨pureState (ket 0), pureState_ket_zero_fixes_zero 1, by norm_num, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, Matrix.smul_apply, pqcTargetOp_proj0_apply,
    pauliX1_apply]
  change (∑ i : Fin 2,
    pauliXChannelProj.K i ⊗ₖ entryConj (pauliXChannelProj.L i)) (a, b) (c, d) = _
  rw [Fin.sum_univ_two]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1iff (u v : Fin 1 → Bool) : (u = v) ↔ (u 0 = v 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  have hadd0 (u v : Fin 1 → Bool) : (u + v) 0 = (u 0 ^^ v 0) := rfl
  simp only [pauliXChannelProj, Matrix.add_apply, kroneckerMap_apply, entryConj_smul,
    entryConj_one, entryConj_pauliX1, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Matrix.one_apply, pauliX1_apply, h1iff a c, h1iff b d, hadd0 b a,
    hadd0 d c, pow_one]
  push_cast
  cases ha : a 0 <;> cases hb : b 0 <;> cases hc : c 0 <;> cases hd : d 0 <;>
    simp <;> simpa [mul_assoc, Complex.ofReal_inv] using h2

/-- Optimal 2-Kraus-operator channel for $Y$ with $F_0 = |0\rangle\langle 0|$ and $\eta = 1$
(sharp repair of `main.tex:423-433`, replacing $K_0 = I, L_0 = Y$ with $K_0 = Z, L_0 = -Y$). -/
noncomputable def pauliYChannelProj : BlockDiagChannel (Fin 1 → Bool) where
  numKraus := 2
  K := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliZ1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliY1
  L := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (-pauliY1)
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliZ1
  sum_K_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, pauliZ1_isHermitian.eq, pauliY1_isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pauliZ1_mul_self, pauliY1_mul_self, Complex.star_def,
      Complex.conj_ofReal, h2, ← add_smul]
    norm_num
  sum_L_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, conjTranspose_neg, pauliZ1_isHermitian.eq,
      pauliY1_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg,
      pauliZ1_mul_self, pauliY1_mul_self, Complex.star_def, Complex.conj_ofReal, h2, ← add_smul]
    norm_num

theorem isPQCOp_pauliYChannelProj : IsPQCOp pauliYChannelProj pauliY1 1 := by
  refine isPQCOp_iff.mpr ⟨pureState (ket 0), pureState_ket_zero_fixes_zero 1, by norm_num, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, Matrix.smul_apply, pqcTargetOp_proj0_apply,
    pauliY1_apply]
  change (∑ i : Fin 2,
    pauliYChannelProj.K i ⊗ₖ entryConj (pauliYChannelProj.L i)) (a, b) (c, d) = _
  rw [Fin.sum_univ_two]
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hfac (z : ℂ) :
      ((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ * z) = 2⁻¹ * z := by
    rw [← mul_assoc, h2]
  have hfac' (z : ℂ) :
      ((Real.sqrt 2 : ℂ))⁻¹ * z * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ * z := by
    rw [mul_right_comm, h2]
  have hnegY : entryConj (-pauliY1) = pauliY1 := by
    ext u v; simp [entryConj_apply, pauliY1_apply]; split_ifs <;> simp
  have hadd0 (u v : Fin 1 → Bool) : (u + v) 0 = (u 0 ^^ v 0) := rfl
  simp only [pauliYChannelProj, Matrix.add_apply, kroneckerMap_apply, entryConj_smul,
    hnegY, entryConj_pauliZ1, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, pauliY1_apply, pauliZ1_apply, hadd0 b a, hadd0 d c, pow_one]
  push_cast
  cases ha : a 0 <;> cases hb : b 0 <;> cases hc : c 0 <;> cases hd : d 0 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add, neg_zero, mul_neg, neg_mul, neg_neg, hfac, hfac']

/-- Formalization note (`main.tex:423-433`): the literal Kraus operators
$\frac{1}{\sqrt{2}}(I, Y)$ and $\frac{1}{\sqrt{2}}(Y, Z)$ map $I \mapsto \frac{1}{2}(Y + i X) \neq
i X$. -/
theorem paperPauliYChannelProj_counterexample :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) * 1 *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliY1)ᴴ +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliY1) * 1 *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliZ1)ᴴ ≠ Complex.I • pauliX1 := by
  intro h
  have h01 := congrFun (congrFun h (fun _ => false)) (fun _ => true)
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Matrix.add_apply, Matrix.mul_one, conjTranspose_smul, pauliY1_isHermitian.eq,
    pauliZ1_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal, h2, Matrix.mul_apply, fin1_sum_eq,
    pauliY1_apply, pauliZ1_apply, pauliX1_apply] at h01
  norm_num at h01
  exact Complex.I_ne_zero h01.symm

/-- Optimal 2-Kraus-operator channel for $Z$ with $F_0 = |0\rangle\langle 0|$ and $\eta = 1$
(sharp repair of `main.tex:436-446`, replacing $K_0 = I$ with $K_0 = Z$). -/
noncomputable def pauliZChannelProj : BlockDiagChannel (Fin 1 → Bool) where
  numKraus := 2
  K := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliZ1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliY1
  L := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliZ1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliY1
  sum_K_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, pauliZ1_isHermitian.eq, pauliY1_isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pauliZ1_mul_self, pauliY1_mul_self, Complex.star_def,
      Complex.conj_ofReal, h2, ← add_smul]
    norm_num
  sum_L_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, pauliZ1_isHermitian.eq, pauliY1_isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pauliZ1_mul_self, pauliY1_mul_self, Complex.star_def,
      Complex.conj_ofReal, h2, ← add_smul]
    norm_num

theorem isPQCOp_pauliZChannelProj : IsPQCOp pauliZChannelProj pauliZ1 1 := by
  refine isPQCOp_iff.mpr ⟨pureState (ket 0), pureState_ket_zero_fixes_zero 1, by norm_num, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, Matrix.smul_apply, pqcTargetOp_proj0_apply,
    pauliZ1_apply]
  change (∑ i : Fin 2,
    pauliZChannelProj.K i ⊗ₖ entryConj (pauliZChannelProj.L i)) (a, b) (c, d) = _
  rw [Fin.sum_univ_two]
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2I :
      ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I * (((Real.sqrt 2 : ℂ))⁻¹ * Complex.I) = -(2⁻¹ : ℂ) := by
    calc
      ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I * (((Real.sqrt 2 : ℂ))⁻¹ * Complex.I)
        = (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) * (Complex.I * Complex.I) := by ring
      _ = 2⁻¹ * (-1) := by rw [h2, Complex.I_mul_I]
      _ = -(2⁻¹ : ℂ) := by ring
  have hadd0 (u v : Fin 1 → Bool) : (u + v) 0 = (u 0 ^^ v 0) := rfl
  simp only [pauliZChannelProj, Matrix.add_apply, kroneckerMap_apply, entryConj_smul,
    entryConj_pauliZ1, entryConj_pauliY1, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, pauliY1_apply, pauliZ1_apply, hadd0 b a, hadd0 d c,
    pow_one]
  push_cast
  cases ha : a 0 <;> cases hb : b 0 <;> cases hc : c 0 <;> cases hd : d 0 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add, neg_zero, mul_neg, neg_mul, neg_neg, h2, h2I]

/-- Formalization note (`main.tex:436-446`): the literal Kraus operators
$\frac{1}{\sqrt{2}}(I, Z)$ and $\frac{1}{\sqrt{2}}(Y, Y)$ map $I \mapsto \frac{1}{2}(I + Z) \neq
I$. -/
theorem paperPauliZChannelProj_counterexample :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) * 1 *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliZ1)ᴴ +
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliY1) * 1 *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliY1)ᴴ ≠ 1 := by
  intro h
  have h11 := congrFun (congrFun h (fun _ => true)) (fun _ => true)
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Matrix.add_apply, Matrix.mul_one, conjTranspose_smul, pauliY1_isHermitian.eq,
    pauliZ1_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, h2, pauliY1_mul_self,
    Matrix.one_apply_eq, pauliZ1_apply] at h11
  norm_num at h11

/-! ### Multi-qubit signed Pauli operators and $F_0 = I$ channels (`main.tex:448-468`) -/

/-- The four single-qubit Pauli operators $\{I, X, Y, Z\}$. -/
inductive SinglePauli : Type
  | I | X | Y | Z
  deriving DecidableEq

namespace SinglePauli

/-- Matrix representation of a single-qubit Pauli operator on `Bool`. -/
noncomputable def mat : SinglePauli → Matrix Bool Bool ℂ
  | I => 1
  | X => pauliX
  | Y => pauliY
  | Z => pauliZ

/-- Left Kraus factor $P_1$ for the $F_0 = I$ single-Kraus construction (`main.tex:448-468`):
$I \mapsto I$, $X \mapsto I$, $Y \mapsto Z$, $Z \mapsto Z$. -/
noncomputable def leftMat : SinglePauli → Matrix Bool Bool ℂ
  | I => 1
  | X => 1
  | Y => pauliZ
  | Z => pauliZ

/-- Right Kraus factor $P_2$ for the $F_0 = I$ single-Kraus construction (`main.tex:448-468`):
$I \mapsto I$, $X \mapsto X$, $Y \mapsto -Y$, $Z \mapsto Z$. -/
noncomputable def rightMat : SinglePauli → Matrix Bool Bool ℂ
  | I => 1
  | X => pauliX
  | Y => -pauliY
  | Z => pauliZ

theorem mat_isHermitian (p : SinglePauli) : p.mat.IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian
  · exact pauliZ_isHermitian

theorem mat_mul_self (p : SinglePauli) : p.mat * p.mat = 1 := by
  cases p
  · exact Matrix.mul_one 1
  · exact pauliX_mul_self
  · exact pauliY_mul_self
  · exact pauliZ_mul_self

theorem leftMat_isHermitian (p : SinglePauli) : p.leftMat.IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact Matrix.isHermitian_one
  · exact pauliZ_isHermitian
  · exact pauliZ_isHermitian

theorem rightMat_isHermitian (p : SinglePauli) : p.rightMat.IsHermitian := by
  cases p
  · exact Matrix.isHermitian_one
  · exact pauliX_isHermitian
  · exact pauliY_isHermitian.neg
  · exact pauliZ_isHermitian

theorem mat_I : SinglePauli.I.mat = 1 := by rfl

theorem mat_X : SinglePauli.X.mat = pauliX := by rfl

theorem mat_Y : SinglePauli.Y.mat = pauliY := by rfl

theorem mat_Z : SinglePauli.Z.mat = pauliZ := by rfl

theorem leftMat_Y : SinglePauli.Y.leftMat = pauliZ := by rfl

theorem rightMat_Y : SinglePauli.Y.rightMat = -pauliY := by rfl

theorem leftMat_conjTranspose_mul (p : SinglePauli) : p.leftMatᴴ * p.leftMat = 1 := by
  cases p <;> simp [leftMat, pauliZ_isHermitian.eq, pauliZ_mul_self]

theorem rightMat_conjTranspose_mul (p : SinglePauli) : p.rightMatᴴ * p.rightMat = 1 := by
  cases p <;> simp [rightMat, pauliX_isHermitian.eq, pauliY_isHermitian.eq,
    pauliZ_isHermitian.eq, pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self]

/-- Single-qubit $F_0 = I$ CBE identity (`main.tex:448-468`):
$(P_1 \otimes P_2^*)_{(a,b),(c,d)} = \delta_{a, c}\, P_{b \oplus a, d \oplus c}$. -/
theorem leftMat_mul_star_rightMat (p : SinglePauli) (a b c d : Bool) :
    p.leftMat a c * star (p.rightMat b d) = if a = c then p.mat (b ^^ a) (d ^^ c) else 0 := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [mat, leftMat, rightMat]

end SinglePauli

/-- Tensor product of `n` single-qubit matrices on `Fin n → Bool`. -/
noncomputable def tensorProdMatrix {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x => ∏ i : Fin n, A i (y i) (x i)

theorem tensorProdMatrix_apply {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) (y x : Fin n → Bool) :
    tensorProdMatrix A y x = ∏ i : Fin n, A i (y i) (x i) := by
  rfl

theorem tensorProdMatrix_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorProdMatrix A * tensorProdMatrix B = tensorProdMatrix fun i => A i * B i := by
  ext y x
  rw [Matrix.mul_apply, tensorProdMatrix_apply]
  simp_rw [tensorProdMatrix_apply, ← Finset.prod_mul_distrib]
  have h := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => A i (y i) b * B i b (x i))).symm
  simpa [Matrix.mul_apply] using h

theorem tensorProdMatrix_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (tensorProdMatrix A)ᴴ = tensorProdMatrix fun i => (A i)ᴴ := by
  ext y x
  simp only [conjTranspose_apply, tensorProdMatrix_apply, Complex.star_def, map_prod]

theorem tensorProdMatrix_one {n : ℕ} :
    tensorProdMatrix (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y x
  simp only [tensorProdMatrix_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- A signed $n$-qubit Pauli operator $P \in \{\pm 1\} \times \{I, X, Y, Z\}^{\otimes n}$
(`main.tex:197`). -/
@[ext] structure SignedPauli (n : ℕ) where
  /-- Overall sign: `false` denotes $+1$, `true` denotes $-1$. -/
  sign : Bool
  /-- Single-qubit Pauli operator on each wire. -/
  ops : Fin n → SinglePauli

namespace SignedPauli

/-- Negate the sign of a signed $n$-qubit Pauli operator ($P \mapsto -P$). -/
def neg {n : ℕ} (P : SignedPauli n) : SignedPauli n :=
  ⟨!P.sign, P.ops⟩

theorem neg_sign {n : ℕ} (P : SignedPauli n) : P.neg.sign = !P.sign := by rfl

theorem neg_ops {n : ℕ} (P : SignedPauli n) : P.neg.ops = P.ops := by rfl

/-- Matrix representation of a signed $n$-qubit Pauli operator on `Fin n → Bool`. -/
noncomputable def matrix {n : ℕ} (P : SignedPauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (if P.sign then (-1 : ℂ) else 1) • tensorProdMatrix fun i => (P.ops i).mat

/-- Left Kraus operator $P_1 \in \{\pm 1\} \times \{I, Z\}^{\otimes n}$ for the $F_0 = I$
single-Kraus CBE of `P`. -/
noncomputable def leftOp {n : ℕ} (P : SignedPauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (if P.sign then (-1 : ℂ) else 1) • tensorProdMatrix fun i => (P.ops i).leftMat

/-- Right Kraus operator $P_2 \in \{\pm 1\} \times \{I, X, Y, Z\}^{\otimes n}$ for the $F_0 = I$
single-Kraus CBE of `P`. -/
noncomputable def rightOp {n : ℕ} (P : SignedPauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorProdMatrix fun i => (P.ops i).rightMat

theorem matrix_apply {n : ℕ} (P : SignedPauli n) (y x : Fin n → Bool) :
    P.matrix y x = (if P.sign then (-1 : ℂ) else 1) * ∏ i : Fin n, (P.ops i).mat (y i) (x i) := by
  rfl

theorem leftOp_apply {n : ℕ} (P : SignedPauli n) (y x : Fin n → Bool) :
    P.leftOp y x =
      (if P.sign then (-1 : ℂ) else 1) * ∏ i : Fin n, (P.ops i).leftMat (y i) (x i) := by
  rfl

theorem rightOp_apply {n : ℕ} (P : SignedPauli n) (y x : Fin n → Bool) :
    P.rightOp y x = ∏ i : Fin n, (P.ops i).rightMat (y i) (x i) := by
  rfl

theorem matrix_neg {n : ℕ} (P : SignedPauli n) : P.neg.matrix = -P.matrix := by
  ext y x
  cases hs : P.sign <;> simp [neg, matrix_apply, hs]

theorem matrix_isHermitian {n : ℕ} (P : SignedPauli n) : P.matrix.IsHermitian := by
  have hs : star (if P.sign then (-1 : ℂ) else 1) = if P.sign then (-1 : ℂ) else 1 := by
    cases P.sign <;> simp
  rw [IsHermitian, matrix, conjTranspose_smul, hs, tensorProdMatrix_conjTranspose]
  congr 2
  funext i
  exact (P.ops i).mat_isHermitian.eq

theorem matrix_mul_self {n : ℕ} (P : SignedPauli n) : P.matrix * P.matrix = 1 := by
  have hpm : (if P.sign then (-1 : ℂ) else 1) * (if P.sign then (-1 : ℂ) else 1) = 1 := by
    cases P.sign <;> simp
  rw [matrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hpm, one_smul, tensorProdMatrix_mul]
  simp_rw [SinglePauli.mat_mul_self]
  exact tensorProdMatrix_one

theorem leftOp_isHermitian {n : ℕ} (P : SignedPauli n) : P.leftOp.IsHermitian := by
  have hs : star (if P.sign then (-1 : ℂ) else 1) = if P.sign then (-1 : ℂ) else 1 := by
    cases P.sign <;> simp
  rw [IsHermitian, leftOp, conjTranspose_smul, hs, tensorProdMatrix_conjTranspose]
  congr 2
  funext i
  exact (P.ops i).leftMat_isHermitian.eq

theorem rightOp_isHermitian {n : ℕ} (P : SignedPauli n) : P.rightOp.IsHermitian := by
  rw [IsHermitian, rightOp, tensorProdMatrix_conjTranspose]
  congr 1
  funext i
  exact (P.ops i).rightMat_isHermitian.eq

theorem leftOp_conjTranspose_mul {n : ℕ} (P : SignedPauli n) : P.leftOpᴴ * P.leftOp = 1 := by
  have hpm : star (if P.sign then (-1 : ℂ) else 1) * (if P.sign then (-1 : ℂ) else 1) = 1 := by
    cases P.sign <;> simp
  rw [leftOp, conjTranspose_smul, tensorProdMatrix_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hpm, one_smul, tensorProdMatrix_mul]
  simp_rw [SinglePauli.leftMat_conjTranspose_mul]
  exact tensorProdMatrix_one

theorem rightOp_conjTranspose_mul {n : ℕ} (P : SignedPauli n) : P.rightOpᴴ * P.rightOp = 1 := by
  rw [rightOp, tensorProdMatrix_conjTranspose, tensorProdMatrix_mul]
  simp_rw [SinglePauli.rightMat_conjTranspose_mul]
  exact tensorProdMatrix_one

/-- Key CBE identity for an arbitrary $n$-qubit signed Pauli operator (`main.tex:200, 448-468`):
$P_1 \otimes P_2^* = U_B^{\dagger \otimes n}(I_n \otimes P) U_B^{\otimes n}$. -/
theorem leftOp_kronecker_entryConj_rightOp {n : ℕ} (P : SignedPauli n) :
    P.leftOp ⊗ₖ entryConj P.rightOp = pqcTargetOp 1 P.matrix := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [kroneckerMap_apply, entryConj_apply, leftOp_apply, rightOp_apply, pqcTargetOp_one_apply,
    matrix_apply, Complex.star_def, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  have hterm (i : Fin n) :
      (P.ops i).leftMat (a i) (c i) * (starRingEnd ℂ) ((P.ops i).rightMat (b i) (d i)) =
        if a i = c i then (P.ops i).mat (b i ^^ a i) (d i ^^ c i) else 0 := by
    simpa [Complex.star_def] using (P.ops i).leftMat_mul_star_rightMat (a i) (b i) (c i) (d i)
  simp_rw [hterm]
  by_cases hac : a = c
  · subst hac
    simp only [↓reduceIte]
    rfl
  · simp only [hac, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ c i := by
      by_contra hall; push Not at hall; exact hac (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

/-- Single-Kraus $\eta = 1$ block-diagonal channel implementing an arbitrary $n$-qubit signed Pauli
operator `P` with $F_0 = I_n$ (`main.tex:168, 448-468`). -/
noncomputable def toChannel {n : ℕ} (P : SignedPauli n) : BlockDiagChannel (Fin n → Bool) where
  numKraus := 1
  K := fun _ => P.leftOp
  L := fun _ => P.rightOp
  sum_K_mul := by simp [leftOp_conjTranspose_mul]
  sum_L_mul := by simp [rightOp_conjTranspose_mul]

theorem isPQCOp_toChannel {n : ℕ} (P : SignedPauli n) :
    IsPQCOp P.toChannel P.matrix 1 := by
  refine isPQCOp_iff.mpr ⟨1, by simp, by norm_num, ?_⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum]
  change ∑ _ : Fin 1, P.leftOp ⊗ₖ entryConj P.rightOp = (1 : ℂ) • pqcTargetOp 1 P.matrix
  simp [leftOp_kronecker_entryConj_rightOp]

/-- Action of a single-Kraus signed Pauli CBE on an encoded state:
$P_1 S(\psi) P_2^\dagger = S(P \psi)$. -/
theorem leftOp_mul_pauliEncode_mul_rightOp {n : ℕ} (P : SignedPauli n) (ψ : Qubits n) :
    P.leftOp * pauliEncode ψ * P.rightOpᴴ =
      pauliEncode (WithLp.toLp 2 (P.matrix *ᵥ ψ.ofLp)) := by
  have h := P.isPQCOp_toChannel.sum_kraus_pauliEncode ψ
  change ∑ _ : Fin 1, P.leftOp * pauliEncode ψ * P.rightOpᴴ = _ at h
  simpa using h

end SignedPauli

/-- Single-Kraus $F_0 = I$ channel for $X$ (`main.tex:449-454`). -/
noncomputable def pauliXChannelId : BlockDiagChannel (Fin 1 → Bool) :=
  (SignedPauli.mk false (fun _ => SinglePauli.X)).toChannel

/-- Single-Kraus $F_0 = I$ channel for $Y$ (`main.tex:455-460`). -/
noncomputable def pauliYChannelId : BlockDiagChannel (Fin 1 → Bool) :=
  (SignedPauli.mk false (fun _ => SinglePauli.Y)).toChannel

/-- Single-Kraus $F_0 = I$ channel for $Z$ (`main.tex:461-467`). -/
noncomputable def pauliZChannelId : BlockDiagChannel (Fin 1 → Bool) :=
  (SignedPauli.mk false (fun _ => SinglePauli.Z)).toChannel

theorem isPQCOp_pauliXChannelId : IsPQCOp pauliXChannelId pauliX1 1 := by
  have hm : (SignedPauli.mk false (fun _ : Fin 1 => SinglePauli.X)).matrix = pauliX1 := by
    ext y x; simp [SignedPauli.matrix_apply, SinglePauli.mat, pauliX1_apply]
  rw [pauliXChannelId, ← hm]
  exact (SignedPauli.mk false (fun _ => SinglePauli.X)).isPQCOp_toChannel

theorem isPQCOp_pauliYChannelId : IsPQCOp pauliYChannelId pauliY1 1 := by
  have hm : (SignedPauli.mk false (fun _ : Fin 1 => SinglePauli.Y)).matrix = pauliY1 := by
    ext y x; simp [SignedPauli.matrix_apply, SinglePauli.mat, pauliY1_apply]
  rw [pauliYChannelId, ← hm]
  exact (SignedPauli.mk false (fun _ => SinglePauli.Y)).isPQCOp_toChannel

theorem isPQCOp_pauliZChannelId : IsPQCOp pauliZChannelId pauliZ1 1 := by
  have hm : (SignedPauli.mk false (fun _ : Fin 1 => SinglePauli.Z)).matrix = pauliZ1 := by
    ext y x; simp [SignedPauli.matrix_apply, SinglePauli.mat, pauliZ1_apply]
  rw [pauliZChannelId, ← hm]
  exact (SignedPauli.mk false (fun _ => SinglePauli.Z)).isPQCOp_toChannel

end Papers.arxiv_2412_03109
