module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Priyabrata Bag, Azad Rohilla, and Harsh Trivedi, "Quantum $U$-channels on $S$-spaces",
arXiv:2404.18160v1, https://arxiv.org/abs/2404.18160. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18160.ExamplesPauli

/-!
# Two-Dimensional Fundamental Unitaries $U_1$ and $U_2$, $U$-CP Maps, and Quantum $U$-States

Formalization of Section 7 Items 1 and 2 (`\label{sec6}`, lines 618–838) of Bag, Rohilla, and
Trivedi, *Quantum $U$-channels on $S$-spaces* (`arXiv:2404.18160v1`):

1. **Phase gate $U_1 = \mathrm{diag}(1, i)$ on $\mathbb{C}^2$ (Item 1, lines 618–733)**:
   - $U_1$ is unitary and not self-adjoint ($U_1^* \ne U_1$).
   - Exact $U_1$-self-adjointness, $U_1$-positivity (including $0 \le \Im(a)$), and quantum
     $U_1$-state characterizations, plus the $U_1$-CP map `u1CPMap`.
2. **Rotation unitary $U_2 = \frac{1}{\sqrt{2}}\begin{pmatrix}1&-1\\1&1\end{pmatrix}$ on
   $\mathbb{C}^2$ (Item 2, lines 770–838)**:
   - Exact $U_2$-self-adjointness, $U_2$-positivity (including $0 \le \Re(a)$), and quantum
     $U_2$-state characterizations.
   - The one-parameter family $\rho_t$ ($-\sqrt{2} \le t \le \sqrt{2}$) of quantum $U_2$-states
     and product $U_2 \otimes U_2$-separable family $\rho_t \otimes \rho_t$.
   - The $U_2$-CP map of lines 815–838 in the commuting case ($W = \gamma I$, plus the general
     Stinespring $U$-representation `u2CPMapRep`).

## Main declarations

- `Papers.«arxiv-2404.18160».Mat.unitaryU1`,
  `Papers.«arxiv-2404.18160».Mat.isUPositive_u1_iff`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUState_u1_iff`,
  `Papers.«arxiv-2404.18160».Mat.u1CPMap`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyUPositive_u1CPMap`.
- `Papers.«arxiv-2404.18160».Mat.unitaryU2`,
  `Papers.«arxiv-2404.18160».Mat.isUPositive_u2_iff`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUState_u2_iff`,
  `Papers.«arxiv-2404.18160».Mat.isQuantumUState_u2FamilyState`,
  `Papers.«arxiv-2404.18160».Mat.isUSeparable_u2FamilyProd`,
  `Papers.«arxiv-2404.18160».Mat.u2CPMap`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyUPositive_u2CPMap_of_comm`,
  `Papers.«arxiv-2404.18160».Mat.isCompletelyUPositive_u2CPMapRep`.

## Source correspondence

All references are to `main.tex` (`arXiv:2404.18160v1`):
- Section 7 Item 1 ($U_1$, lines 618–733): `unitaryU1`, `unitaryU1_not_selfAdjoint`,
  `isSelfAdjoint_star_unitaryU1_mul_iff`, `u1HermitianMat`, `isUPositive_u1_iff`,
  `isQuantumUState_u1_iff`, `isQuantumUState_u1_diag_one_zero`, `u1CPMap`,
  `isCompletelyUPositive_u1CPMap`, `u1CPMap_of_normSq_eq_one`.
- Section 7 Item 2 ($U_2$, lines 770–838): `unitaryU2`, `unitaryU2_not_selfAdjoint`,
  `isSelfAdjoint_star_unitaryU2_mul_iff`, `u2HermitianMat`, `isUPositive_u2_iff`,
  `isQuantumUState_u2_iff`, `u2FamilyState`, `isQuantumUState_u2FamilyState`, `u2FamilyProd_eq`,
  `isUSeparable_u2FamilyProd`, `u2CPMap`, `isCompletelyUPositive_u2CPMap_of_comm`, `u2CPMapRep`,
  `isCompletelyUPositive_u2CPMapRep`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_18160

namespace Mat

/-! ### Phase gate $U_1$ on $\mathbb{C}^2$ (Section 7 Item 1, lines 618–733) -/

section ExampleU1

/-- Phase gate $U_1 = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}$ ($\phi = \pi/2$, line 618). -/
def unitaryU1 : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  ⟨CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (1 : ℂ)
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => Complex.I),
    by
      rw [Unitary.mem_iff]
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]⟩

/-- Entrywise evaluation of `unitaryU1`. -/
@[simp, grind =]
theorem unitaryU1_apply (i j : Fin 2) :
    (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) i j =
      match i, j with
      | 0, 0 => (1 : ℂ)
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => Complex.I :=
  by rfl

/-- `unitaryU1` equals `phaseGate (Real.pi / 2)` (line 624). -/
theorem unitaryU1_eq_phaseGate : unitaryU1 = phaseGate (Real.pi / 2) := by
  ext i j
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  fin_cases i <;> fin_cases j
  · simp [phaseGate_apply]
  · simp [phaseGate_apply]
  · simp [phaseGate_apply]
  · simp only [unitaryU1_apply, phaseGate_apply]
    exact hexp.symm

/-- $U_1$ is not a Krein symmetry ($U_1^* \ne U_1$, line 617). -/
theorem unitaryU1_not_selfAdjoint :
    ¬ IsSelfAdjoint (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h.star_eq
  simp only [CStarMatrix.star_apply, unitaryU1_apply, Complex.star_def, Complex.conj_I] at h11
  have him := congrArg Complex.im h11
  norm_num at him

/-- Exact $U_1$-self-adjointness characterization in Pauli coordinates
$A = a I + b \sigma_x + c \sigma_y + d \sigma_z$ (line 652):
$U_1^* A$ is self-adjoint iff $a = \overline{d}$, $-i b = \overline{b}$, and
$-i c = \overline{c}$. -/
theorem isSelfAdjoint_star_unitaryU1_mul_iff (a b c d : ℂ) :
    IsSelfAdjoint (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) ↔
      a = star d ∧ -Complex.I * b = star b ∧ -Complex.I * c = star c := by
  have hM : ∀ i j : Fin 2,
      (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) i j =
      match i, j with
      | 0, 0 => a + d
      | 0, 1 => b - Complex.I * c
      | 1, 0 => -Complex.I * b + c
      | 1, 1 => -Complex.I * (a - d) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [unitaryU1_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
        Fin.sum_univ_two]
    all_goals ring_nf
    simp only [Complex.I_sq]
    ring
  constructor
  · intro h
    have h00 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) h.star_eq
    have h11 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 1 1) h.star_eq
    have h10 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) h.star_eq
    simp only [CStarMatrix.star_apply] at h00 h11 h10
    rw [hM 0 0] at h00
    rw [hM 1 1] at h11
    rw [hM 0 1, hM 1 0] at h10
    have ha_eq_d : a = star d := by
      have had1 : a.im + d.im = 0 := by
        have h' := congrArg Complex.im h00
        simp only [Complex.star_def, Complex.conj_im, Complex.add_im] at h'
        linarith
      have had2 : (-Complex.I * (a - d)).im = 0 := by
        have h' := congrArg Complex.im h11
        simp only [Complex.star_def, Complex.conj_im] at h'
        linarith
      have hre : a.re = d.re := by
        simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.sub_re, Complex.sub_im] at had2
        linarith
      apply Complex.ext
      · simp only [Complex.star_def, Complex.conj_re, hre]
      · simp only [Complex.star_def, Complex.conj_im]; linarith
    have hb_eq : -Complex.I * b = star b := by
      have hre := congrArg Complex.re h10
      have him := congrArg Complex.im h10
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im] at hre him
      apply Complex.ext <;> simp <;> linarith
    have hc_eq : -Complex.I * c = star c := by
      have hre := congrArg Complex.re h10
      have him := congrArg Complex.im h10
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im] at hre him
      apply Complex.ext <;> simp <;> linarith
    exact ⟨ha_eq_d, hb_eq, hc_eq⟩
  · rintro ⟨ha, hb, hc⟩
    rw [IsSelfAdjoint]
    ext i j
    have hb' : star b = -Complex.I * b := hb.symm
    have hc' : star c = -Complex.I * c := hc.symm
    have hI_neg : star (-Complex.I) = Complex.I := by simp
    have hI_pos : star Complex.I = -Complex.I := by simp
    fin_cases i <;> fin_cases j <;> simp only [CStarMatrix.star_apply]
    · change star ((star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) 0 0) =
        (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
          (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
            b • pauliX + c • pauliY + d • pauliZ)) 0 0
      rw [hM 0 0, ha, star_add, star_star, add_comm]
    · change star ((star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) 1 0) =
        (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
          (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
            b • pauliX + c • pauliY + d • pauliZ)) 0 1
      rw [hM 1 0, hM 0 1, star_add, star_mul, hb', hc', hI_neg]
      calc
        (-Complex.I * b) * Complex.I + -Complex.I * c =
            -(Complex.I * Complex.I) * b - Complex.I * c := by ring
        _ = b - Complex.I * c := by simp [Complex.I_mul_I]
    · change star ((star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) 0 1) =
        (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
          (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
            b • pauliX + c • pauliY + d • pauliZ)) 1 0
      rw [hM 0 1, hM 1 0, star_sub, star_mul, hb', hc', hI_pos]
      calc
        -Complex.I * b - (-Complex.I * c) * (-Complex.I) =
            -Complex.I * b - (Complex.I * Complex.I) * c := by ring
        _ = -Complex.I * b + c := by simp [Complex.I_mul_I]
    · change star ((star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) 1 1) =
        (star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
          (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
            b • pauliX + c • pauliY + d • pauliZ)) 1 1
      rw [hM 1 1, ha, star_mul, star_sub, star_star, hI_neg]
      ring

/-- Parameterized $U_1$-self-adjoint matrix
$A = \begin{pmatrix} 2\Re(a) & b + \overline{c} \\ b - \overline{c} & 2i\Im(a) \end{pmatrix}$
when $-i b = \overline{b}$ and $-i c = \overline{c}$ (lines 660–663). -/
def u1HermitianMat (a b c : ℂ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => (2 * a.re : ℂ)
    | 0, 1 => b + star c
    | 1, 0 => b - star c
    | 1, 1 => 2 * Complex.I * (a.im : ℂ))

/-- Entrywise evaluation of `u1HermitianMat`. -/
@[simp, grind =]
theorem u1HermitianMat_apply (a b c : ℂ) (i j : Fin 2) :
    u1HermitianMat a b c i j =
      match i, j with
      | 0, 0 => (2 * a.re : ℂ)
      | 0, 1 => b + star c
      | 1, 0 => b - star c
      | 1, 1 => 2 * Complex.I * (a.im : ℂ) :=
  by rfl

/-- Product $U_1^* A$ for $A = \mathrm{u1HermitianMat}\,a\,b\,c$ under $-i b = \overline{b}$ and
$-i c = \overline{c}$ (lines 674–676). -/
theorem star_unitaryU1_mul_u1HermitianMat {a b c : ℂ}
    (hb : -Complex.I * b = star b) (hc : -Complex.I * c = star c) :
    star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) * u1HermitianMat a b c =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (2 * a.re : ℂ)
        | 0, 1 => b + star c
        | 1, 0 => c + star b
        | 1, 1 => (2 * a.im : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, RCLike.star_def, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, unitaryU1_apply, u1HermitianMat_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, Fin.sum_univ_two, map_one, map_zero, Complex.conj_I,
      zero_mul, add_zero, zero_add, one_mul]
  · simp only [Complex.star_def] at hb hc
    rw [← hb, ← hc]; ring_nf; simp [Complex.I_sq]
  · ring_nf; simp [Complex.I_sq]

/-- Repaired $U_1$-positivity characterization for `u1HermitianMat a b c` (line 679, including
$0 \le \Im(a)$; see `README.md#formalization-notes`): $A$ is $U_1$-positive iff $0 \le \Re(a)$,
$0 \le \Im(a)$, and
$(b + \overline{c})(\overline{b} + c) \le 4 \Re(a) \Im(a)$. -/
theorem isUPositive_u1_iff {a b c : ℂ}
    (hb : -Complex.I * b = star b) (hc : -Complex.I * c = star c) :
    IsUPositive unitaryU1 (u1HermitianMat a b c) ↔
      0 ≤ a.re ∧ 0 ≤ a.im ∧ ((b + star c) * (star b + c)).re ≤ 4 * a.re * a.im := by
  rw [isUPositive_iff, star_unitaryU1_mul_u1HermitianMat hb hc, cstarMatrix_fin2_nonneg_iff]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  have hprod : (b + star c) * star (b + star c) =
      ((Complex.normSq (b + star c) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  have hre : ((b + star c) * (star b + c)).re = Complex.normSq (b + star c) := by
    have h1 : star (b + star c) = star b + c := by simp
    rw [← h1, hprod, Complex.ofReal_re]
  rw [hre]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, sub_zero, add_zero]
  constructor
  · rintro ⟨_, _, _, hr0, hr1, hdet⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨ha0, ha1, hdet⟩
    exact ⟨trivial, trivial, by simp [add_comm], by linarith, by linarith, by linarith⟩

/-- Repaired quantum $U_1$-state characterization for `u1HermitianMat a b c` (line 681):
$A$ is a quantum $U_1$-state iff $A$ is $U_1$-positive and $\Re(a) + \Im(a) = 1/2$. -/
theorem isQuantumUState_u1_iff {a b c : ℂ}
    (hb : -Complex.I * b = star b) (hc : -Complex.I * c = star c) :
    IsQuantumUState unitaryU1 (u1HermitianMat a b c) ↔
      (0 ≤ a.re ∧ 0 ≤ a.im ∧ ((b + star c) * (star b + c)).re ≤ 4 * a.re * a.im) ∧
        a.re + a.im = 1 / 2 := by
  rw [isQuantumUState_iff, isQuantumState_iff, ← isUPositive_iff, isUPositive_u1_iff hb hc,
    star_unitaryU1_mul_u1HermitianMat hb hc, cstarTrace_def, Fin.sum_univ_two]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  have htr : (2 : ℂ) * (a.re : ℂ) + 2 * (a.im : ℂ) = 1 ↔ a.re + a.im = 1 / 2 := by
    constructor
    · intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at hre
      linarith
    · intro h
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re]; linarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, Complex.one_im]
  rw [htr]

/-- At $t = 0$, $\rho_0 = \mathrm{diag}(1, 0) = \mathrm{u1HermitianMat}\,(1/2)\,0\,0$ is a
quantum $U_1$-state (line 683; see `README.md#formalization-notes` for $t > 0$). -/
theorem isQuantumUState_u1_diag_one_zero :
    IsQuantumUState unitaryU1 (u1HermitianMat (1 / 2) 0 0) := by
  rw [isQuantumUState_u1_iff (by simp) (by simp)]
  norm_num

/-- The $U_1$-CP map $\phi(A) = V^{\#} (W^* A W) V$ for diagonal $V = \mathrm{diag}(\alpha, \beta)$
and diagonal unitary $W = \mathrm{diag}(\gamma, \delta)$ (lines 702–722). -/
def u1CPMap (α β γ δ : ℂ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun A :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => star α * α * A 0 0
      | 0, 1 => star α * star γ * δ * β * A 0 1
      | 1, 0 => star β * star δ * γ * α * A 1 0
      | 1, 1 => star β * β * A 1 1)
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

/-- Entrywise evaluation of `u1CPMap`. -/
@[simp, grind =]
theorem u1CPMap_apply (α β γ δ : ℂ) (A : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    u1CPMap α β γ δ A i j =
      match i, j with
      | 0, 0 => star α * α * A 0 0
      | 0, 1 => star α * star γ * δ * β * A 0 1
      | 1, 0 => star β * star δ * γ * α * A 1 0
      | 1, 1 => star β * β * A 1 1 :=
  by rfl

/-- `u1CPMap α β γ δ` equals $V^{\#} (W^* A W) V$ with $V^{\#} = U_1 V^* U_1^*$ and unitary
$W = \mathrm{diag}(\gamma, \delta)$ (lines 710–722). -/
theorem u1CPMap_eq_uAdjoint_mul (α β : ℂ) {γ δ : ℂ}
    (hγ : Complex.normSq γ = 1) (hδ : Complex.normSq δ = 1)
    (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    u1CPMap α β γ δ A =
      ((unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        star (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => α | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => β)) *
        star (unitaryU1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) *
        (star (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => γ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => δ)) * A *
        CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => γ | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => δ)) *
        CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
          match i, j with | 0, 0 => α | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => β) := by
  have hγ' : starRingEnd ℂ γ * γ = 1 := by
    rw [mul_comm, Complex.mul_conj, hγ]; simp
  have hδ' : starRingEnd ℂ δ * δ = 1 := by
    rw [mul_comm, Complex.mul_conj, hδ]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u1CPMap_apply, unitaryU1_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
      Fin.sum_univ_two]
  · linear_combination (starRingEnd ℂ α * α * A 0 0) * hγ'.symm
  · ring
  · linear_combination (starRingEnd ℂ β * starRingEnd ℂ δ * γ * α * A 1 0) * Complex.I_mul_I
  · linear_combination (starRingEnd ℂ β * β * A 1 1) * hδ'.symm +
      (starRingEnd ℂ β * β * A 1 1 * (starRingEnd ℂ δ * δ)) * Complex.I_mul_I

/-- For unitary $W = \mathrm{diag}(\gamma, \delta)$ and all $\alpha, \beta \in \mathbb{C}$,
`u1CPMap α β γ δ` is $U_1$-CP (lines 708–722). -/
theorem isCompletelyUPositive_u1CPMap (α β : ℂ) {γ δ : ℂ}
    (hγ : Complex.normSq γ = 1) (hδ : Complex.normSq δ = 1) :
    IsCompletelyUPositive unitaryU1 unitaryU1 (u1CPMap α β γ δ) := by
  have hγ' : starRingEnd ℂ γ * γ = 1 := by
    rw [mul_comm, Complex.mul_conj, hγ]; simp
  have hδ' : starRingEnd ℂ δ * δ = 1 := by
    rw [mul_comm, Complex.mul_conj, hδ]; simp
  let R : Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ := fun _ ↦
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => γ * α
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => δ * β)
  have heq : u1CPMap α β γ δ = krausULinearMap unitaryU1 unitaryU1 R := by
    ext A i j
    fin_cases i <;> fin_cases j <;>
      simp [u1CPMap_apply, krausULinearMap_apply, uAdjointMat_def, R, unitaryU1_apply,
        CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.conjTranspose_apply, Fin.sum_univ_two]
    · linear_combination (starRingEnd ℂ α * α * A 0 0) * hγ'.symm
    · ring
    · linear_combination (starRingEnd ℂ β * starRingEnd ℂ δ * γ * α * A 1 0) * Complex.I_mul_I
    · linear_combination (starRingEnd ℂ β * β * A 1 1) * hδ'.symm +
        (starRingEnd ℂ β * β * A 1 1 * (starRingEnd ℂ δ * δ)) * Complex.I_mul_I
  rw [heq]
  exact isCompletelyUPositive_krausULinearMap unitaryU1 unitaryU1 R

/-- Specialization of `u1CPMap` when $|\alpha| = |\beta| = 1$ (lines 726–733). -/
theorem u1CPMap_of_normSq_eq_one {α β : ℂ}
    (hα : Complex.normSq α = 1) (hβ : Complex.normSq β = 1) (γ δ : ℂ)
    (A : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    u1CPMap α β γ δ A i j =
      match i, j with
      | 0, 0 => A 0 0
      | 0, 1 => star α * star γ * δ * β * A 0 1
      | 1, 0 => star β * star δ * γ * α * A 1 0
      | 1, 1 => A 1 1 := by
  have hα' : star α * α = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hα]; simp
  have hβ' : star β * β = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hβ]; simp
  fin_cases i <;> fin_cases j
  · simp only [u1CPMap_apply, hα', one_mul]
  · simp only [u1CPMap_apply]
  · simp only [u1CPMap_apply]
  · simp only [u1CPMap_apply, hβ', one_mul]

end ExampleU1

/-! ### Rotation unitary $U_2$ on $\mathbb{C}^2$ (Section 7 Item 2, lines 770–838) -/

section ExampleU2

/-- Rotation unitary $U_2 = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$
on $\mathbb{C}^2$ (lines 621–623, 770). -/
def unitaryU2 : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  ⟨((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (1 : ℂ)
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 1),
    by
      have hs : (((Real.sqrt 2 : ℝ) ^ 2)⁻¹ : ℂ) * 2 = 1 := by
        have h2 : (Real.sqrt 2 ^ 2)⁻¹ * 2 = 1 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact_mod_cast h2
      rw [Unitary.mem_iff]
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp [hs]⟩

/-- Entrywise evaluation of `unitaryU2`. -/
@[simp, grind =]
theorem unitaryU2_apply (i j : Fin 2) :
    (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) i j =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        match i, j with
        | 0, 0 => (1 : ℂ)
        | 0, 1 => -1
        | 1, 0 => 1
        | 1, 1 => 1 :=
  by rfl

/-- $U_2$ is not a Krein symmetry ($U_2^* \ne U_2$, line 617). -/
theorem unitaryU2_not_selfAdjoint :
    ¬ IsSelfAdjoint (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h.star_eq
  simp only [CStarMatrix.star_apply, unitaryU2_apply] at h01
  have hs_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  rw [star_mul', hs_star] at h01
  have hs_ne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have h1 := mul_left_cancel₀ hs_ne h01
  norm_num at h1

/-- Exact $U_2$-self-adjointness characterization in Pauli coordinates
$A = a I + b \sigma_x + c \sigma_y + d \sigma_z$ (line 785):
$U_2^* A$ is self-adjoint iff $b = \overline{b}$, $d = \overline{d}$, and
$c = -i \overline{a}$. -/
theorem isSelfAdjoint_star_unitaryU2_mul_iff (a b c d : ℂ) :
    IsSelfAdjoint (star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) ↔
      b = star b ∧ d = star d ∧ c = -Complex.I * star a := by
  have hs_ne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hs_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  have hM : ∀ i j : Fin 2,
      (star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) *
        (a • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
          b • pauliX + c • pauliY + d • pauliZ)) i j =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        match i, j with
        | 0, 0 => a + b + Complex.I * c + d
        | 0, 1 => a + b - Complex.I * c - d
        | 1, 0 => -a + b + Complex.I * c - d
        | 1, 1 => a - b + Complex.I * c - d := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [unitaryU2_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
        Fin.sum_univ_two, hs_star] <;> ring
  constructor
  · intro h
    have h00 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) h.star_eq
    have h11 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 1 1) h.star_eq
    have h10 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) h.star_eq
    simp only [CStarMatrix.star_apply, hM, star_mul', hs_star] at h00 h11 h10
    have e00 := mul_left_cancel₀ hs_ne h00
    have e11 := mul_left_cancel₀ hs_ne h11
    have e10 := mul_left_cancel₀ hs_ne h10
    have im00 := congrArg Complex.im e00
    have im11 := congrArg Complex.im e11
    have re10 := congrArg Complex.re e10
    have im10 := congrArg Complex.im e10
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at im00 im11 re10 im10
    have hb : b = star b := by
      apply Complex.ext
      · simp
      · simp; linarith
    have hd : d = star d := by
      apply Complex.ext
      · simp
      · simp; linarith
    have hc : c = -Complex.I * star a := by apply Complex.ext <;> simp <;> linarith
    exact ⟨hb, hd, hc⟩
  · rintro ⟨hb, hd, hc⟩
    have hI : star Complex.I = -Complex.I := by simp
    rw [IsSelfAdjoint]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [CStarMatrix.star_apply, hM, star_mul', hs_star] <;>
      congr 1 <;>
      simp only [hc, ← hb, ← hd, star_add, star_sub, star_mul, star_neg, star_star, hI]
    all_goals ring_nf
    all_goals simp only [Complex.I_sq]
    all_goals ring

/-- Parameterized $U_2$-self-adjoint matrix
$A = \begin{pmatrix} a + d & -\overline{a} + b \\ \overline{a} + b & a - d \end{pmatrix}$
for $a \in \mathbb{C}$ and $b, d \in \mathbb{R}$ (lines 786–789). -/
def u2HermitianMat (a : ℂ) (b d : ℝ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a + (d : ℂ)
    | 0, 1 => -star a + (b : ℂ)
    | 1, 0 => star a + (b : ℂ)
    | 1, 1 => a - (d : ℂ))

/-- Entrywise evaluation of `u2HermitianMat`. -/
@[simp, grind =]
theorem u2HermitianMat_apply (a : ℂ) (b d : ℝ) (i j : Fin 2) :
    u2HermitianMat a b d i j =
      match i, j with
      | 0, 0 => a + (d : ℂ)
      | 0, 1 => -star a + (b : ℂ)
      | 1, 0 => star a + (b : ℂ)
      | 1, 1 => a - (d : ℂ) :=
  by rfl

/-- Product $U_2^* A$ for $A = \mathrm{u2HermitianMat}\,a\,b\,d$ (lines 786–791). -/
theorem star_unitaryU2_mul_u2HermitianMat (a : ℂ) (b d : ℝ) :
    star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) * u2HermitianMat a b d =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => ((2 * a.re + b + d : ℝ) : ℂ)
        | 0, 1 => ((b - d : ℝ) : ℂ) + 2 * Complex.I * (a.im : ℂ)
        | 1, 0 => ((b - d : ℝ) : ℂ) - 2 * Complex.I * (a.im : ℂ)
        | 1, 1 => ((2 * a.re - b - d : ℝ) : ℂ)) := by
  have hs_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [unitaryU2_apply, u2HermitianMat_apply, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul, star_mul', star_neg, star_one, hs_star] <;>
    apply Complex.ext <;> simp <;> ring

/-- Repaired $U_2$-positivity characterization for `u2HermitianMat a b d` (line 791, including
$0 \le \Re(a)$; see `README.md#formalization-notes`): $A$ is $U_2$-positive iff $0 \le \Re(a)$,
$-(b + d) \le 2\Re(a)$, and $b^2 + d^2 \le 2(\Re(a)^2 - \Im(a)^2)$. -/
theorem isUPositive_u2_iff (a : ℂ) (b d : ℝ) :
    IsUPositive unitaryU2 (u2HermitianMat a b d) ↔
      0 ≤ a.re ∧ -(b + d) ≤ 2 * a.re ∧ b ^ 2 + d ^ 2 ≤ 2 * (a.re ^ 2 - a.im ^ 2) := by
  have hs_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hsqrt : (0 : ℂ) ≤ ((Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr
      ⟨by rw [Complex.ofReal_re]; exact Real.sqrt_nonneg 2, by rw [Complex.ofReal_im]⟩
  have hnonneg : (0 : ℂ) ≤ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) :=
    Complex.nonneg_iff.mpr
      ⟨by rw [← Complex.ofReal_inv, Complex.ofReal_re]; exact hs_pos.le,
       by rw [← Complex.ofReal_inv, Complex.ofReal_im]⟩
  have hsmul : ∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ,
      0 ≤ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • M ↔ 0 ≤ M := fun M ↦ by
    constructor
    · intro h
      have h1 := smul_nonneg hsqrt h
      have hinv : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', Complex.ofReal_one]
      rwa [smul_smul, hinv, one_smul] at h1
    · intro h
      exact smul_nonneg hnonneg h
  rw [isUPositive_iff, star_unitaryU2_mul_u2HermitianMat, hsmul, cstarMatrix_fin2_nonneg_iff]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  have hns : Complex.normSq (((b - d : ℝ) : ℂ) + 2 * Complex.I * (a.im : ℂ)) =
      (b - d) ^ 2 + 4 * a.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_mul, add_zero]
    ring
  rw [hns]
  simp only [Complex.ofReal_im, Complex.ofReal_re]
  constructor
  · rintro ⟨_, _, _, hr0, hr1, hdet⟩
    refine ⟨by linarith, by linarith, by nlinarith⟩
  · rintro ⟨ha0, hbd, hdet⟩
    have hsum_sq : (b + d) ^ 2 ≤ (2 * a.re) ^ 2 := by
      nlinarith [sq_nonneg (b - d), sq_nonneg a.im]
    have hbd2 : b + d ≤ 2 * a.re := by nlinarith
    refine ⟨trivial, trivial, ?_, by linarith, by linarith, by nlinarith⟩
    apply Complex.ext <;> simp

/-- Quantum $U_2$-state characterization for `u2HermitianMat a b d` (line 793):
$A$ is a quantum $U_2$-state iff $\Re(a) = \frac{\sqrt{2}}{4}$,
$-(b + d) \le \frac{\sqrt{2}}{2}$, and $b^2 + d^2 \le \frac{1}{4} - 2\Im(a)^2$. -/
theorem isQuantumUState_u2_iff (a : ℂ) (b d : ℝ) :
    IsQuantumUState unitaryU2 (u2HermitianMat a b d) ↔
      a.re = Real.sqrt 2 / 4 ∧ -(b + d) ≤ Real.sqrt 2 / 2 ∧
        b ^ 2 + d ^ 2 ≤ 1 / 4 - 2 * a.im ^ 2 := by
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [isQuantumUState_iff, isQuantumState_iff, ← isUPositive_iff, isUPositive_u2_iff,
    star_unitaryU2_mul_u2HermitianMat, cstarTrace_def, Fin.sum_univ_two]
  simp only [CStarMatrix.smul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, smul_eq_mul]
  have htr :
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((2 * a.re + b + d : ℝ) : ℂ) +
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((2 * a.re - b - d : ℝ) : ℂ) = 1 ↔
      a.re = Real.sqrt 2 / 4 := by
    have hsimp :
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((2 * a.re + b + d : ℝ) : ℂ) +
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((2 * a.re - b - d : ℝ) : ℂ) =
        (((Real.sqrt 2)⁻¹ * (4 * a.re) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsimp]
    constructor
    · intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      have h1 : 4 * a.re = Real.sqrt 2 := by
        have := congrArg (fun x : ℝ ↦ Real.sqrt 2 * x) hre
        rwa [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, mul_one] at this
      linarith
    · intro h
      apply Complex.ext
      · simp only [Complex.ofReal_re, Complex.one_re, h]
        field_simp [hs_ne]
      · simp only [Complex.ofReal_im, Complex.one_im]
  rw [htr]
  constructor
  · rintro ⟨⟨_, hbd, hdet⟩, hre⟩
    refine ⟨hre, by linarith, ?_⟩
    rw [hre] at hdet
    have h2 : 2 * ((Real.sqrt 2 / 4) ^ 2 - a.im ^ 2) = 1 / 4 - 2 * a.im ^ 2 := by
      calc
        2 * ((Real.sqrt 2 / 4) ^ 2 - a.im ^ 2) =
            Real.sqrt 2 ^ 2 / 8 - 2 * a.im ^ 2 := by ring
        _ = 1 / 4 - 2 * a.im ^ 2 := by rw [hs_sq]; norm_num
    linarith
  · rintro ⟨hre, hbd, hdet⟩
    have ha0 : 0 ≤ a.re := by rw [hre]; positivity
    have h2 : 2 * (a.re ^ 2 - a.im ^ 2) = 1 / 4 - 2 * a.im ^ 2 := by
      rw [hre]
      calc
        2 * ((Real.sqrt 2 / 4) ^ 2 - a.im ^ 2) =
            Real.sqrt 2 ^ 2 / 8 - 2 * a.im ^ 2 := by ring
        _ = 1 / 4 - 2 * a.im ^ 2 := by rw [hs_sq]; norm_num
    exact ⟨⟨ha0, by linarith, by linarith⟩, hre⟩

/-- One-parameter family $\rho_t = \frac{1}{4}\begin{pmatrix} t + \sqrt{2} & t - \sqrt{2} \\
t + \sqrt{2} & -t + \sqrt{2} \end{pmatrix}$ of quantum $U_2$-states (lines 795–798). -/
def u2FamilyState (t : ℝ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  ((4 : ℝ)⁻¹ : ℂ) • CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => ((t + Real.sqrt 2 : ℝ) : ℂ)
    | 0, 1 => ((t - Real.sqrt 2 : ℝ) : ℂ)
    | 1, 0 => ((t + Real.sqrt 2 : ℝ) : ℂ)
    | 1, 1 => ((-t + Real.sqrt 2 : ℝ) : ℂ))

/-- Entrywise evaluation of `u2FamilyState`. -/
@[simp, grind =]
theorem u2FamilyState_apply (t : ℝ) (i j : Fin 2) :
    u2FamilyState t i j =
      ((4 : ℝ)⁻¹ : ℂ) *
        match i, j with
        | 0, 0 => ((t + Real.sqrt 2 : ℝ) : ℂ)
        | 0, 1 => ((t - Real.sqrt 2 : ℝ) : ℂ)
        | 1, 0 => ((t + Real.sqrt 2 : ℝ) : ℂ)
        | 1, 1 => ((-t + Real.sqrt 2 : ℝ) : ℂ) :=
  by rfl

/-- `u2FamilyState t` equals `u2HermitianMat (Real.sqrt 2 / 4) (t / 4) (t / 4)` (line 794). -/
theorem u2FamilyState_eq_u2HermitianMat (t : ℝ) :
    u2FamilyState t = u2HermitianMat ((Real.sqrt 2 / 4 : ℝ) : ℂ) (t / 4) (t / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u2FamilyState_apply, u2HermitianMat_apply] <;>
    ring

/-- For $-\sqrt{2} \le t \le \sqrt{2}$, `u2FamilyState t` is a quantum $U_2$-state
(lines 794–798). -/
theorem isQuantumUState_u2FamilyState {t : ℝ}
    (ht1 : -Real.sqrt 2 ≤ t) (ht2 : t ≤ Real.sqrt 2) :
    IsQuantumUState unitaryU2 (u2FamilyState t) := by
  rw [u2FamilyState_eq_u2HermitianMat, isQuantumUState_u2_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  have htsq : t ^ 2 ≤ 2 := by
    have h1 : |t| ≤ Real.sqrt 2 := abs_le.mpr ⟨ht1, ht2⟩
    have h2 : |t| ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg t) h1 2
    rwa [sq_abs, Real.sq_sqrt (by norm_num)] at h2
  refine ⟨trivial, by linarith, by nlinarith⟩

/-- Explicit $4 \times 4$ matrix formula for $\rho_t \otimes \rho_t$ (lines 800–805). -/
theorem u2FamilyProd_eq (t : ℝ) (p q : Fin 2 × Fin 2) :
    kronCStar (u2FamilyState t) (u2FamilyState t) p q =
      ((16 : ℝ)⁻¹ : ℂ) *
        match p.1, p.2, q.1, q.2 with
        | 0, 0, 0, 0 => ((t ^ 2 + 2 * Real.sqrt 2 * t + 2 : ℝ) : ℂ)
        | 0, 0, 0, 1 => ((t ^ 2 - 2 : ℝ) : ℂ)
        | 0, 0, 1, 0 => ((t ^ 2 - 2 : ℝ) : ℂ)
        | 0, 0, 1, 1 => ((t ^ 2 - 2 * Real.sqrt 2 * t + 2 : ℝ) : ℂ)
        | 0, 1, 0, 0 => ((t ^ 2 + 2 * Real.sqrt 2 * t + 2 : ℝ) : ℂ)
        | 0, 1, 0, 1 => ((-t ^ 2 + 2 : ℝ) : ℂ)
        | 0, 1, 1, 0 => ((t ^ 2 - 2 : ℝ) : ℂ)
        | 0, 1, 1, 1 => ((-t ^ 2 + 2 * Real.sqrt 2 * t - 2 : ℝ) : ℂ)
        | 1, 0, 0, 0 => ((t ^ 2 + 2 * Real.sqrt 2 * t + 2 : ℝ) : ℂ)
        | 1, 0, 0, 1 => ((t ^ 2 - 2 : ℝ) : ℂ)
        | 1, 0, 1, 0 => ((-t ^ 2 + 2 : ℝ) : ℂ)
        | 1, 0, 1, 1 => ((-t ^ 2 + 2 * Real.sqrt 2 * t - 2 : ℝ) : ℂ)
        | 1, 1, 0, 0 => ((t ^ 2 + 2 * Real.sqrt 2 * t + 2 : ℝ) : ℂ)
        | 1, 1, 0, 1 => ((-t ^ 2 + 2 : ℝ) : ℂ)
        | 1, 1, 1, 0 => ((-t ^ 2 + 2 : ℝ) : ℂ)
        | 1, 1, 1, 1 => ((t ^ 2 - 2 * Real.sqrt 2 * t + 2 : ℝ) : ℂ) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    simp only [kronCStar_apply, u2FamilyState_apply] <;> push_cast <;> ring_nf <;>
    simp only [hs2] <;> ring

/-- For $-\sqrt{2} \le t \le \sqrt{2}$, $\rho_t \otimes \rho_t$ is a $(U_2 \otimes U_2)$-separable
quantum $(U_2 \otimes U_2)$-state (lines 799–806). -/
theorem isUSeparable_u2FamilyProd {t : ℝ}
    (ht1 : -Real.sqrt 2 ≤ t) (ht2 : t ≤ Real.sqrt 2) :
    IsUSeparable unitaryU2 unitaryU2 (kronCStar (u2FamilyState t) (u2FamilyState t)) ∧
      IsQuantumUState (unitaryKron unitaryU2 unitaryU2)
        (kronCStar (u2FamilyState t) (u2FamilyState t)) := by
  have hqs := (isQuantumUState_iff unitaryU2 (u2FamilyState t)).mp
    (isQuantumUState_u2FamilyState ht1 ht2)
  have hnonneg : 0 ≤ star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) * u2FamilyState t :=
    ((isQuantumState_iff _).mp hqs).1
  have hst : IsUPositive unitaryU2 (u2FamilyState t) :=
    (isUPositive_iff _ _).mpr hnonneg
  have htr :
      cstarTrace (star (unitaryU2 : CStarMatrix (Fin 2) (Fin 2) ℂ) * u2FamilyState t) = 1 :=
    ((isQuantumState_iff _).mp hqs).2
  rw [isUSeparable_iff, isQuantumUState_iff, isQuantumState_iff, coe_unitaryKron, star_kronCStar,
    kronCStar_mul, cstarTrace_kronCStar, htr, mul_one]
  refine ⟨⟨1, fun _ ↦ 1, fun _ ↦ u2FamilyState t, fun _ ↦ u2FamilyState t,
      fun _ ↦ zero_le_one, by simp, fun _ ↦ hst, fun _ ↦ hst, by simp⟩,
    kronCStar_nonneg hnonneg hnonneg, rfl⟩

/-- The linear map $\phi(A)$ displayed in lines 815–827 for diagonal
$V = \mathrm{diag}(\alpha, \beta)$ and $W = \mathrm{diag}(\gamma, \delta)$ on
$(\mathbb{C}^2, U_2)$. -/
def u2CPMap (α β γ δ : ℂ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun A :=
    ((2 : ℝ)⁻¹ : ℂ) • CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 =>
          (star α + star β) * α * A 0 0 + (star α - star β) * star δ * γ * α * A 1 0
      | 0, 1 =>
          (star α + star β) * star γ * δ * β * A 0 1 + (star α - star β) * β * A 1 1
      | 1, 0 =>
          (star α - star β) * α * A 0 0 + (star α + star β) * star δ * γ * α * A 1 0
      | 1, 1 =>
          (star α - star β) * star γ * δ * β * A 0 1 + (star α + star β) * β * A 1 1)
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add] <;> ring
  map_smul' c A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

/-- Entrywise evaluation of `u2CPMap`. -/
@[simp, grind =]
theorem u2CPMap_apply (α β γ δ : ℂ) (A : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    u2CPMap α β γ δ A i j =
      ((2 : ℝ)⁻¹ : ℂ) *
        match i, j with
        | 0, 0 =>
            (star α + star β) * α * A 0 0 + (star α - star β) * star δ * γ * α * A 1 0
        | 0, 1 =>
            (star α + star β) * star γ * δ * β * A 0 1 + (star α - star β) * β * A 1 1
        | 1, 0 =>
            (star α - star β) * α * A 0 0 + (star α + star β) * star δ * γ * α * A 1 0
        | 1, 1 =>
            (star α - star β) * star γ * δ * β * A 0 1 + (star α + star β) * β * A 1 1 :=
  by rfl

/-- Specialization of `u2CPMap` when $|\alpha| = |\beta| = 1$ (lines 834–837). -/
theorem u2CPMap_of_normSq_eq_one {α β : ℂ}
    (hα : Complex.normSq α = 1) (hβ : Complex.normSq β = 1) (γ δ : ℂ)
    (A : CStarMatrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    u2CPMap α β γ δ A i j =
      ((2 : ℝ)⁻¹ : ℂ) *
        match i, j with
        | 0, 0 =>
            (1 + star β * α) * A 0 0 + (1 - star β * α) * star δ * γ * A 1 0
        | 0, 1 =>
            (star α * β + 1) * star γ * δ * A 0 1 + (star α * β - 1) * A 1 1
        | 1, 0 =>
            (1 - star β * α) * A 0 0 + (1 + star β * α) * star δ * γ * A 1 0
        | 1, 1 =>
            (star α * β - 1) * star γ * δ * A 0 1 + (star α * β + 1) * A 1 1 := by
  have hα' : star α * α = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hα]; simp
  have hβ' : star β * β = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hβ]; simp
  fin_cases i <;> fin_cases j <;> simp only [u2CPMap_apply] <;> congr 1
  · calc
      (star α + star β) * α * A 0 0 + (star α - star β) * star δ * γ * α * A 1 0 =
          (star α * α + star β * α) * A 0 0 + (star α * α - star β * α) * star δ * γ * A 1 0 := by
        ring
      _ = (1 + star β * α) * A 0 0 + (1 - star β * α) * star δ * γ * A 1 0 := by rw [hα']
  · calc
      (star α + star β) * star γ * δ * β * A 0 1 + (star α - star β) * β * A 1 1 =
          (star α * β + star β * β) * star γ * δ * A 0 1 + (star α * β - star β * β) * A 1 1 := by
        ring
      _ = (star α * β + 1) * star γ * δ * A 0 1 + (star α * β - 1) * A 1 1 := by rw [hβ']
  · calc
      (star α - star β) * α * A 0 0 + (star α + star β) * star δ * γ * α * A 1 0 =
          (star α * α - star β * α) * A 0 0 + (star α * α + star β * α) * star δ * γ * A 1 0 := by
        ring
      _ = (1 - star β * α) * A 0 0 + (1 + star β * α) * star δ * γ * A 1 0 := by rw [hα']
  · calc
      (star α - star β) * star γ * δ * β * A 0 1 + (star α + star β) * β * A 1 1 =
          (star α * β - star β * β) * star γ * δ * A 0 1 + (star α * β + star β * β) * A 1 1 := by
        ring
      _ = (star α * β - 1) * star γ * δ * A 0 1 + (star α * β + 1) * A 1 1 := by rw [hβ']

/-- When $W = \gamma I$ ($\gamma = \delta$ with $|\gamma| = 1$, so $W$ commutes with $U_2$),
`u2CPMap α β γ γ` is $U_2$-completely positive (lines 815–827; see `README.md#formalization-notes`
for
$\gamma \ne \delta$). -/
theorem isCompletelyUPositive_u2CPMap_of_comm (α β : ℂ) {γ : ℂ}
    (hγ : Complex.normSq γ = 1) :
    IsCompletelyUPositive unitaryU2 unitaryU2 (u2CPMap α β γ γ) := by
  have hs_star : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  have hs : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hγ' : starRingEnd ℂ γ * γ = 1 := by
    rw [mul_comm, Complex.mul_conj, hγ]; simp
  let R : Fin 1 → CStarMatrix (Fin 2) (Fin 2) ℂ := fun _ ↦
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => α | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => β)
  have heq : u2CPMap α β γ γ = krausULinearMap unitaryU2 unitaryU2 R := by
    ext A i j
    fin_cases i <;> fin_cases j <;>
      simp [u2CPMap_apply, krausULinearMap_apply, uAdjointMat_def, R, unitaryU2_apply,
        CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.conjTranspose_apply, Fin.sum_univ_two, star_mul', hs_star] <;>
      ring_nf <;> simp only [hs, mul_assoc, hγ', mul_one] <;> ring
  rw [heq]
  exact isCompletelyUPositive_krausULinearMap unitaryU2 unitaryU2 R

/-- General Stinespring $U_2$-representation $\phi(A) = V^{\#} (W^* A W) V$ for diagonal
$V = \mathrm{diag}(\alpha, \beta)$ and an arbitrary unitary $W \in \mathcal{U}(M_2(\mathbb{C}))$
(Theorem 2.2 / Theorem 3.1 applied to $(\mathbb{C}^2, U_2)$, lines 813–815). -/
def u2CPMapRep (α β : ℂ) (W : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  let V : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => α | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => β)
  krausULinearMap unitaryU2 unitaryU2 (fun _ : Fin 1 ↦ (W : CStarMatrix (Fin 2) (Fin 2) ℂ) * V)

/-- `u2CPMapRep α β W` equals $V^{\#} (W^* A W) V$ and is $U_2$-completely positive for every
unitary $W \in \mathcal{U}(M_2(\mathbb{C}))$. -/
theorem isCompletelyUPositive_u2CPMapRep (α β : ℂ)
    (W : unitary (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    IsCompletelyUPositive unitaryU2 unitaryU2 (u2CPMapRep α β W) :=
  isCompletelyUPositive_krausULinearMap unitaryU2 unitaryU2 _

end ExampleU2

end Mat

end Papers.arxiv_2404_18160
