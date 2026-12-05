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

public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clock and Shift Operators, Ancilla States, and Transpose Decomposition

This module defines the $d$-dimensional Weyl–Heisenberg clock and shift operators $Z$ and $X$ on
`ZMod d`, the uniform superposition $\ket{+}_{|\iota|}$, the orthogonal complement
$\ket{0^\perp}_{d^2}$, the explicit rotation unitary $F_\alpha$ mapping $\ket{0}_{d^2}$ to
$\sqrt{1-\alpha^2}\ket{0}_{d^2} + \alpha\ket{0^\perp}_{d^2}$, the operator-embedding notation
$\ket{v} \otimes \mathbbm{1}$ (`ketTensorId`), and proves Lemma S1 (`\label{lem:T}`,
`main.tex:804-811`) of `arXiv:2403.04704`.

## Main definitions

* `Papers.arxiv_2403_04704.clockOp`, `clockOpPow`: $d$-dimensional clock operator $Z$ and $Z^j$.
* `Papers.arxiv_2403_04704.shiftOp`, `shiftOpPow`: $d$-dimensional shift operator $X$ and $X^k$.
* `Papers.arxiv_2403_04704.deltaAngle`: the QURA base angle $\Delta_d = \arcsin(1/d)$.
* `Papers.arxiv_2403_04704.zeroVec`, `plusVec`, `zeroPerpVec`: computational basis $\ket{0}$,
  uniform superposition $\ket{+}$, and normalized orthogonal state $\ket{0^\perp}_{d^2}$.
* `Papers.arxiv_2403_04704.ketTensorId`: the matrix $\ket{v} \otimes \mathbbm{1}$.
* `Papers.arxiv_2403_04704.statePrepUnitary`: explicit unitary $F_\alpha$ on $G \times G$
  mapping $\ket{0}_{d^2} \mapsto \sqrt{1 - \alpha^2}\ket{0}_{d^2} + \alpha\ket{0^\perp}_{d^2}$.

## Main results

* `Papers.arxiv_2403_04704.transpose_eq_clock_shift_avg`:
  $U^T = \frac{1}{d}\sum_{j,k} Z^j X^k U Z^{-j} X^k$ (Lemma S1, first identity).
* `Papers.arxiv_2403_04704.conjTranspose_eq_clock_shift_avg`:
  $U^\dagger = \frac{1}{d}\sum_{j,k} Z^j X^k U^* Z^{-j} X^k$ (Lemma S1, second identity).
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix Finset ZMod
open scoped Kronecker

/-! ### Ket-tensor-identity operator embedding (`|v⟩ ⊗ 𝟙`) and bra-ket projectors -/

section KetOps

variable {α β ι : Type*}

/-- The linear embedding `|v⟩ ⊗ 𝟙 : ℂ^ι → ℂ^α ⊗ ℂ^ι`, represented as a matrix of shape
`(α × ι) × ι` with entry `((a, i), j) ↦ v a * δ_{i, j}`. -/
def ketTensorId [DecidableEq ι] (v : α → ℂ) : Matrix (α × ι) ι ℂ :=
  Matrix.of fun p j ↦ v p.1 * (if p.2 = j then 1 else 0)

/-- The outer product `|u⟩⟨v| : Matrix α α ℂ` with entry `(i, j) ↦ u i * star (v j)`. -/
def ketBra (u v : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

/-- The tensor product of two amplitude vectors `u : α → ℂ` and `v : β → ℂ`. -/
def tensorVec (u : α → ℂ) (v : β → ℂ) : α × β → ℂ :=
  fun p ↦ u p.1 * v p.2

@[simp]
theorem ketTensorId_apply [DecidableEq ι] (v : α → ℂ) (a : α) (i j : ι) :
    ketTensorId v (a, i) j = v a * (if i = j then 1 else 0) := by
  rfl

@[simp]
theorem ketBra_apply (u v : α → ℂ) (i j : α) :
    ketBra u v i j = u i * star (v j) := by
  rfl

@[simp]
theorem tensorVec_apply (u : α → ℂ) (v : β → ℂ) (a : α) (b : β) :
    tensorVec u v (a, b) = u a * v b := by
  rfl

theorem ketTensorId_add [DecidableEq ι] (u v : α → ℂ) :
    ketTensorId (ι := ι) (u + v) = ketTensorId u + ketTensorId v := by
  ext ⟨a, i⟩ j
  by_cases h : i = j <;> simp [h]

theorem ketTensorId_smul [DecidableEq ι] (c : ℂ) (v : α → ℂ) :
    ketTensorId (ι := ι) (c • v) = c • ketTensorId v := by
  ext ⟨a, i⟩ j
  by_cases h : i = j <;> simp [h]

theorem ketTensorId_mul_apply [Fintype ι] [DecidableEq ι] (v : α → ℂ) (A : Matrix ι ι ℂ)
    (a : α) (i j : ι) :
    (ketTensorId (ι := ι) v * A) (a, i) j = v a * A i j := by
  simp [Matrix.mul_apply, ketTensorId_apply]

theorem ketTensorId_mul [Fintype ι] [DecidableEq ι] (v : α → ℂ) (A : Matrix ι ι ℂ) :
    ketTensorId (ι := ι) v * A = Matrix.of fun p j ↦ v p.1 * A p.2 j := by
  ext ⟨a, i⟩ j
  exact ketTensorId_mul_apply v A a i j

theorem ketTensorId_mulVec [Fintype ι] [DecidableEq ι] (v : α → ℂ) (φ : ι → ℂ) :
    ketTensorId v *ᵥ φ = tensorVec v φ := by
  ext ⟨a, i⟩
  simp [Matrix.mulVec, dotProduct, ketTensorId_apply]

theorem kronecker_mul_ketTensorId [Fintype α] [Fintype ι] [DecidableEq ι]
    (A : Matrix β α ℂ) (B : Matrix ι ι ℂ) (v : α → ℂ) :
    (A ⊗ₖ B) * ketTensorId v = ketTensorId (A *ᵥ v) * B := by
  ext ⟨b, i⟩ j
  rw [Matrix.mul_apply, ketTensorId_mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, ketTensorId_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

theorem kronecker_one_mul_ketTensorId [Fintype α] [Fintype ι] [DecidableEq ι]
    (A : Matrix β α ℂ) (v : α → ℂ) :
    (A ⊗ₖ (1 : Matrix ι ι ℂ)) * ketTensorId v = ketTensorId (A *ᵥ v) := by
  rw [kronecker_mul_ketTensorId, Matrix.mul_one]

theorem ketBra_mulVec [Fintype α] (u v w : α → ℂ) :
    ketBra u v *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ketBra_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem ketBra_mul_ketBra [Fintype α] (u₁ v₁ u₂ v₂ : α → ℂ) :
    ketBra u₁ v₁ * ketBra u₂ v₂ = (star v₁ ⬝ᵥ u₂) • ketBra u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem ketBra_conjTranspose (u v : α → ℂ) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j
  simp [Matrix.conjTranspose_apply, ketBra_apply, mul_comm]

theorem ketBra_mul_ketTensorId [Fintype α] [Fintype ι] [DecidableEq ι] (u v w : α → ℂ) :
    (ketBra u v ⊗ₖ (1 : Matrix ι ι ℂ)) * ketTensorId w = (star v ⬝ᵥ w) • ketTensorId u := by
  rw [kronecker_one_mul_ketTensorId, ketBra_mulVec, ketTensorId_smul]

theorem ketTensorId_conjTranspose_mul [Fintype α] [Fintype ι] [DecidableEq ι]
    (u v : α → ℂ) :
    (ketTensorId (ι := ι) u)ᴴ * ketTensorId v = (star u ⬝ᵥ v) • (1 : Matrix ι ι ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, ketTensorId_apply, star_mul',
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dotProduct, Pi.star_apply]
  trans ∑ a : α, star (u a) * v a * (if i = j then 1 else 0)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hij, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : k = i
      · subst hik; simp [hij]
      · simp [hik]
  · rw [← Finset.sum_mul]

/-- The matrix Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ unitaryGroup α ℂ) (hB : B ∈ unitaryGroup β ℂ) :
    A ⊗ₖ B ∈ unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  rw [show star (A ⊗ₖ B) = (star A) ⊗ₖ (star B) from Matrix.conjTranspose_kronecker A B,
    ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

/-- The entrywise complex conjugate of a unitary matrix is unitary. -/
theorem map_star_mem_unitaryGroup [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) :
    U.map star ∈ unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  ext i j
  have hij := congr_fun (congr_fun hU i) j
  have hstar : star (∑ k : α, U i k * star U k j) = star ((1 : Matrix α α ℂ) i j) :=
    congr_arg star hij
  rw [star_sum] at hstar
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.star_apply, Matrix.one_apply] at hstar ⊢
  convert hstar using 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [star_mul', mul_comm]
  · by_cases h : i = j <;> simp [h]

end KetOps

/-! ### Standard computational basis, uniform superposition, and `|0^⊥⟩` -/

section BasisStates

/-- The computational basis vector `|0⟩` on a type `ι` with `0 : ι`. -/
def zeroVec (ι : Type*) [Zero ι] [DecidableEq ι] : ι → ℂ :=
  fun i ↦ if i = 0 then 1 else 0

/-- The computational basis vector `|x⟩` on `ι`, equal to `(Cslib.Quantum.ket x).ofLp`. -/
noncomputable def basisVec {ι : Type*} [DecidableEq ι] (x : ι) : ι → ℂ :=
  (Cslib.Quantum.ket x).ofLp

/-- The normalized uniform superposition `|+⟩ = (1 / √|ι|) ∑_j |j⟩`. -/
noncomputable def plusVec (ι : Type*) [Fintype ι] : ι → ℂ :=
  fun _ ↦ (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ)

/-- The base QURA amplification angle `Δ_d = arcsin(1 / d)`. -/
noncomputable def deltaAngle (d : ℕ) : ℝ :=
  Real.arcsin ((d : ℝ)⁻¹)

/-- The unit vector `|0^⊥⟩_{d^2} = (|+⟩_{d^2} - sin Δ_d |0⟩_{d^2}) / cos Δ_d` on `G × G`,
where `d = Fintype.card G`. -/
noncomputable def zeroPerpVec (G : Type*) [Fintype G] [Zero G] [DecidableEq G] : (G × G) → ℂ :=
  (((Real.cos (deltaAngle (Fintype.card G)))⁻¹ : ℝ) : ℂ) •
    (plusVec (G × G) - (Real.sin (deltaAngle (Fintype.card G)) : ℂ) • zeroVec (G × G))

@[simp]
theorem zeroVec_apply {ι : Type*} [Zero ι] [DecidableEq ι] (i : ι) :
    zeroVec ι i = if i = 0 then 1 else 0 := by
  rfl

theorem zeroVec_eq_basisVec {ι : Type*} [Zero ι] [DecidableEq ι] :
    zeroVec ι = basisVec (0 : ι) := by
  ext i
  simp [zeroVec, basisVec, Cslib.Quantum.ket_apply]

@[simp]
theorem basisVec_apply {ι : Type*} [DecidableEq ι] (x y : ι) :
    basisVec x y = if y = x then 1 else 0 :=
  Cslib.Quantum.ket_apply x y

@[simp]
theorem plusVec_apply {ι : Type*} [Fintype ι] (i : ι) :
    plusVec ι i = (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
  rfl

theorem plusVec_prod {α β : Type*} [Fintype α] [Fintype β] :
    plusVec (α × β) = tensorVec (plusVec α) (plusVec β) := by
  ext ⟨a, b⟩
  simp only [plusVec_apply, tensorVec_apply, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, Complex.ofReal_mul]

theorem plusVec_prod_self {G : Type*} [Fintype G] :
    plusVec (G × G) = fun _ ↦ ((Fintype.card G : ℂ)⁻¹) := by
  ext ⟨a, b⟩
  rw [plusVec_prod, tensorVec_apply, plusVec_apply, plusVec_apply,
    Cslib.Quantum.sqrt_inv_mul_sqrt_inv]

theorem zeroVec_prod {α β : Type*} [Zero α] [Zero β] [DecidableEq α] [DecidableEq β] :
    zeroVec (α × β) = tensorVec (zeroVec α) (zeroVec β) := by
  ext ⟨a, b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

theorem sin_deltaAngle {d : ℕ} (hd : 1 ≤ d) :
    Real.sin (deltaAngle d) = (d : ℝ)⁻¹ := by
  apply Real.sin_arcsin
  · have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    linarith [inv_pos.mpr hpos]
  · exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd)

theorem cos_deltaAngle (d : ℕ) :
    Real.cos (deltaAngle d) = Real.sqrt (1 - (d : ℝ)⁻¹ ^ 2) := by
  rw [deltaAngle, Real.cos_arcsin]

theorem cos_deltaAngle_eq_sqrt_div {d : ℕ} (hd : 1 ≤ d) :
    Real.cos (deltaAngle d) = Real.sqrt ((d : ℝ) ^ 2 - 1) / (d : ℝ) := by
  rw [cos_deltaAngle d]
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : (1 : ℝ) - (d : ℝ)⁻¹ ^ 2 = ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 := by
    field_simp
  rw [h1, Real.sqrt_div (by nlinarith), Real.sqrt_sq hd0.le]

theorem deltaAngle_pos {d : ℕ} (hd : 1 ≤ d) : 0 < deltaAngle d := by
  have hpos : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  simpa [deltaAngle] using Real.arcsin_pos.mpr hpos

theorem deltaAngle_two : deltaAngle 2 = Real.pi / 6 := by
  have hhalf : ((2 : ℕ) : ℝ)⁻¹ = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six]; norm_num
  rw [deltaAngle, hhalf, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

theorem deltaAngle_le_pi_div_six {d : ℕ} (hd : 2 ≤ d) :
    deltaAngle d ≤ Real.pi / 6 := by
  have hle : (d : ℝ)⁻¹ ≤ ((2 : ℕ) : ℝ)⁻¹ := by
    gcongr
  calc
    deltaAngle d = Real.arcsin ((d : ℝ)⁻¹) := rfl
    _ ≤ Real.arcsin (((2 : ℕ) : ℝ)⁻¹) := Real.arcsin_le_arcsin hle
    _ = Real.pi / 6 := deltaAngle_two

theorem deltaAngle_lt_pi_div_two {d : ℕ} (hd : 2 ≤ d) :
    deltaAngle d < Real.pi / 2 := by
  linarith [deltaAngle_le_pi_div_six hd, Real.pi_pos]

theorem cos_deltaAngle_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < Real.cos (deltaAngle d) := by
  rw [cos_deltaAngle d]
  apply Real.sqrt_pos.mpr
  have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hinv_pos : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hinv : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith

theorem deltaAngle_one : deltaAngle 1 = Real.pi / 2 := by
  simp [deltaAngle]

theorem plusVec_eq_sin_zero_add_cos_zeroPerp {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) :
    plusVec (G × G) =
      (Real.sin (deltaAngle (Fintype.card G)) : ℂ) • zeroVec (G × G) +
      (Real.cos (deltaAngle (Fintype.card G)) : ℂ) • zeroPerpVec G := by
  unfold zeroPerpVec
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (cos_deltaAngle_pos hG)),
    Complex.ofReal_one, one_smul, add_sub_cancel]

theorem zeroPerpVec_apply_zero {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 1 ≤ Fintype.card G) :
    zeroPerpVec G 0 = 0 := by
  unfold zeroPerpVec
  rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, plusVec_prod_self, zeroVec_apply,
    sin_deltaAngle hG]
  simp

theorem star_zeroVec_dot_zeroVec {ι : Type*} [Fintype ι] [Zero ι] [DecidableEq ι] :
    star (zeroVec ι) ⬝ᵥ zeroVec ι = 1 := by
  simp [dotProduct, zeroVec_apply]

theorem star_zeroVec_dot_zeroPerpVec {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 1 ≤ Fintype.card G) :
    star (zeroVec (G × G)) ⬝ᵥ zeroPerpVec G = 0 := by
  simp [dotProduct, zeroVec_apply, zeroPerpVec_apply_zero hG]

theorem star_zeroPerpVec_dot_zeroVec {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 1 ≤ Fintype.card G) :
    star (zeroPerpVec G) ⬝ᵥ zeroVec (G × G) = 0 := by
  simp [dotProduct, zeroVec_apply, zeroPerpVec_apply_zero hG]

theorem star_plusVec_dot_plusVec {ι : Type*} [Fintype ι] [Nonempty ι] :
    star (plusVec ι) ⬝ᵥ plusVec ι = 1 := by
  have hne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [dotProduct, Pi.star_apply, plusVec_apply, Complex.star_def, Complex.conj_ofReal,
    Cslib.Quantum.sqrt_inv_mul_sqrt_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hne

theorem star_zeroVec_dot_plusVec {G : Type*} [Fintype G] [Zero G] [DecidableEq G] :
    star (zeroVec (G × G)) ⬝ᵥ plusVec (G × G) = (Fintype.card G : ℂ)⁻¹ := by
  rw [dotProduct]
  simp only [Pi.star_apply, zeroVec_apply, plusVec_prod_self]
  simp

theorem star_zeroPerpVec_dot_zeroPerpVec {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) :
    star (zeroPerpVec G) ⬝ᵥ zeroPerpVec G = 1 := by
  have : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have hG1 : 1 ≤ Fintype.card G := by omega
  have hcos_pos : 0 < Real.cos (deltaAngle (Fintype.card G)) := cos_deltaAngle_pos hG
  have hcos_ne : (Real.cos (deltaAngle (Fintype.card G)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos)
  have hplus := plusVec_eq_sin_zero_add_cos_zeroPerp hG
  have hnorm : star (plusVec (G × G)) ⬝ᵥ plusVec (G × G) = 1 := star_plusVec_dot_plusVec
  rw [hplus] at hnorm
  have h00 : star (zeroVec (G × G)) ⬝ᵥ zeroVec (G × G) = 1 := star_zeroVec_dot_zeroVec
  have h0p : star (zeroVec (G × G)) ⬝ᵥ zeroPerpVec G = 0 := star_zeroVec_dot_zeroPerpVec hG1
  have hp0 : star (zeroPerpVec G) ⬝ᵥ zeroVec (G × G) = 0 := star_zeroPerpVec_dot_zeroVec hG1
  have hexp :
      star ((Real.sin (deltaAngle (Fintype.card G)) : ℂ) • zeroVec (G × G) +
          (Real.cos (deltaAngle (Fintype.card G)) : ℂ) • zeroPerpVec G) ⬝ᵥ
        ((Real.sin (deltaAngle (Fintype.card G)) : ℂ) • zeroVec (G × G) +
          (Real.cos (deltaAngle (Fintype.card G)) : ℂ) • zeroPerpVec G) =
      ((Real.sin (deltaAngle (Fintype.card G)) : ℂ) ^ 2) +
      ((Real.cos (deltaAngle (Fintype.card G)) : ℂ) ^ 2) *
        (star (zeroPerpVec G) ⬝ᵥ zeroPerpVec G) := by
    simp only [star_add, star_smul, Complex.star_def, Complex.conj_ofReal, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, h00, h0p, hp0, mul_zero,
      mul_one, add_zero, zero_add]
    ring
  rw [hexp] at hnorm
  have htrig : ((Real.sin (deltaAngle (Fintype.card G)) : ℂ) ^ 2) +
      ((Real.cos (deltaAngle (Fintype.card G)) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (deltaAngle (Fintype.card G))
  have hmul : ((Real.cos (deltaAngle (Fintype.card G)) : ℂ) ^ 2) *
      (star (zeroPerpVec G) ⬝ᵥ zeroPerpVec G - 1) = 0 := by
    linear_combination hnorm - htrig
  have hcos2 : (Real.cos (deltaAngle (Fintype.card G)) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcos2)

/-- Explicit 2D-plane unitary `F_α` on `G × G` acting as a rotation in
`span{|0⟩, |0^⊥⟩}` and the identity on `{|0⟩, |0^⊥⟩}^⊥`, mapping
`|0⟩ ↦ √(1 - α²) |0⟩ + α |0^⊥⟩`. -/
noncomputable def statePrepMatrix (G : Type*) [Fintype G] [Zero G] [DecidableEq G] (α : ℝ) :
    Matrix (G × G) (G × G) ℂ :=
  (1 : Matrix (G × G) (G × G) ℂ) +
    ((Real.sqrt (1 - α ^ 2) - 1 : ℝ) : ℂ) • ketBra (zeroVec (G × G)) (zeroVec (G × G)) +
    (α : ℂ) • ketBra (zeroPerpVec G) (zeroVec (G × G)) -
    (α : ℂ) • ketBra (zeroVec (G × G)) (zeroPerpVec G) +
    ((Real.sqrt (1 - α ^ 2) - 1 : ℝ) : ℂ) • ketBra (zeroPerpVec G) (zeroPerpVec G)

theorem statePrepMatrix_mulVec_zero {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) (α : ℝ) :
    statePrepMatrix G α *ᵥ zeroVec (G × G) =
      (Real.sqrt (1 - α ^ 2) : ℂ) • zeroVec (G × G) + (α : ℂ) • zeroPerpVec G := by
  have hG1 : 1 ≤ Fintype.card G := by omega
  unfold statePrepMatrix
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ketBra_mulVec, star_zeroVec_dot_zeroVec, star_zeroPerpVec_dot_zeroVec hG1,
    one_smul, zero_smul, smul_zero, sub_zero, add_zero]
  ext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem statePrepMatrix_mem_unitaryGroup {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    statePrepMatrix G α ∈ unitaryGroup (G × G) ℂ := by
  have hG1 : 1 ≤ Fintype.card G := by omega
  have h1α : 0 ≤ 1 - α ^ 2 := by nlinarith
  have hcs : ((Real.sqrt (1 - α ^ 2) : ℂ) ^ 2) + (α : ℂ) ^ 2 = 1 := by
    have hsq : Real.sqrt (1 - α ^ 2) ^ 2 + α ^ 2 = 1 := by
      rw [Real.sq_sqrt h1α]; ring
    exact_mod_cast hsq
  set u := zeroVec (G × G)
  set v := zeroPerpVec G
  set c : ℂ := ((Real.sqrt (1 - α ^ 2) - 1 : ℝ) : ℂ)
  set s : ℂ := (α : ℂ)
  have huu : star u ⬝ᵥ u = 1 := star_zeroVec_dot_zeroVec
  have hvv : star v ⬝ᵥ v = 1 := star_zeroPerpVec_dot_zeroPerpVec hG
  have huv : star u ⬝ᵥ v = 0 := star_zeroVec_dot_zeroPerpVec hG1
  have hvu : star v ⬝ᵥ u = 0 := star_zeroPerpVec_dot_zeroVec hG1
  have hcs' : c * c + 2 * c + s * s = 0 := by
    have hc : c = (Real.sqrt (1 - α ^ 2) : ℂ) - 1 := by simp [c]
    rw [hc]
    linear_combination hcs
  rw [Matrix.mem_unitaryGroup_iff]
  have hF : statePrepMatrix G α =
      1 + c • ketBra u u + s • ketBra v u - s • ketBra u v + c • ketBra v v := rfl
  have hFstar : star (statePrepMatrix G α) =
      1 + c • ketBra u u - s • ketBra v u + s • ketBra u v + c • ketBra v v := by
    rw [hF, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, ketBra_conjTranspose, Complex.star_def, Complex.conj_ofReal,
      c, s]
    abel
  rw [hFstar, hF]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    ketBra_mul_ketBra, huu, hvv, huv, hvu, one_smul, zero_smul, smul_zero, add_zero, sub_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination
    (ketBra u u i j) * hcs' + (ketBra v v i j) * hcs'

/-- Bundled unitary `F_α ∈ unitaryGroup (G × G) ℂ` mapping
`|0⟩_{d^2} ↦ √(1 - α²) |0⟩_{d^2} + α |0^⊥⟩_{d^2}`. -/
noncomputable def statePrepUnitary {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    unitaryGroup (G × G) ℂ :=
  ⟨statePrepMatrix G α, statePrepMatrix_mem_unitaryGroup hG hα0 hα1⟩

@[simp]
theorem coe_statePrepUnitary {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (statePrepUnitary hG hα0 hα1 : Matrix (G × G) (G × G) ℂ) = statePrepMatrix G α := by
  rfl

theorem statePrepMatrix_one_mulVec_zero {G : Type*} [Fintype G] [Zero G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) :
    statePrepMatrix G 1 *ᵥ zeroVec (G × G) = zeroPerpVec G := by
  rw [statePrepMatrix_mulVec_zero hG]
  simp

end BasisStates

/-! ### Clock and shift operators on `ZMod d` and Lemma S1 -/

section ClockShift

/-- The $j$-th power $Z^j = \sum_{a} \omega^{ja} \ketbra{a}{a}$ of the $d$-dimensional clock
operator on `ZMod d`, where $\omega = e^{2\pi i / d}$. -/
noncomputable def clockOpPow (d : ℕ) [NeZero d] (j : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun a ↦ (ZMod.stdAddChar (j * a) : ℂ)

/-- The $d$-dimensional clock operator $Z = \sum_{a=0}^{d-1} \omega^a \ketbra{a}{a}$. -/
noncomputable def clockOp (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  clockOpPow d 1

/-- The $k$-th power $X^k = \sum_{a} \ketbra{a+k}{a}$ of the $d$-dimensional shift operator on
`ZMod d`. -/
def shiftOpPow (d : ℕ) (k : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun a b ↦ if a = b + k then 1 else 0

/-- The $d$-dimensional shift operator $X = \sum_{a=0}^{d-1} \ketbra{(a+1)\bmod d}{a}$. -/
def shiftOp (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  shiftOpPow d 1

variable {d : ℕ} [NeZero d]

@[simp]
theorem clockOpPow_apply (j a b : ZMod d) :
    clockOpPow d j a b = if a = b then (ZMod.stdAddChar (j * a) : ℂ) else 0 := by
  simp [clockOpPow, Matrix.diagonal_apply]

omit [NeZero d] in
@[simp]
theorem shiftOpPow_apply (k a b : ZMod d) :
    shiftOpPow d k a b = if a = b + k then 1 else 0 := by
  rfl

@[simp]
theorem clockOpPow_zero : clockOpPow d 0 = 1 := by
  ext a b
  by_cases h : a = b <;> simp [h, Matrix.one_apply]

omit [NeZero d] in
@[simp]
theorem shiftOpPow_zero : shiftOpPow d 0 = 1 := by
  ext a b
  by_cases h : a = b <;> simp [h, Matrix.one_apply]

theorem clockOpPow_add (j₁ j₂ : ZMod d) :
    clockOpPow d (j₁ + j₂) = clockOpPow d j₁ * clockOpPow d j₂ := by
  ext a b
  simp only [clockOpPow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, add_mul,
    AddChar.map_add_eq_mul]

theorem shiftOpPow_add (k₁ k₂ : ZMod d) :
    shiftOpPow d (k₁ + k₂) = shiftOpPow d k₁ * shiftOpPow d k₂ := by
  ext a b
  simp only [Matrix.mul_apply, shiftOpPow_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (b + k₂)]
  · simp [add_assoc, add_comm k₁ k₂]
  · intro c _ hc
    simp [hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem clockOpPow_natCast (n : ℕ) :
    clockOpPow d (n : ZMod d) = clockOp d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, clockOpPow_add, ih, pow_succ, clockOp]

theorem shiftOpPow_natCast (n : ℕ) :
    shiftOpPow d (n : ZMod d) = shiftOp d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, shiftOpPow_add, ih, pow_succ, shiftOp]

theorem clockOpPow_conjTranspose (j : ZMod d) :
    (clockOpPow d j)ᴴ = clockOpPow d (-j) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, clockOpPow_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, Complex.star_def, ← AddChar.map_neg_eq_conj, neg_mul]
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

omit [NeZero d] in
theorem shiftOpPow_conjTranspose (k : ZMod d) :
    (shiftOpPow d k)ᴴ = shiftOpPow d (-k) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, shiftOpPow_apply]
  have hiff : b = a + k ↔ a = b + (-k) := by
    constructor <;> intro h
    · rw [h]; abel
    · rw [h]; abel
  by_cases h : b = a + k
  · have h' : a = b + (-k) := hiff.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn),
      star_one]
  · have h' : a ≠ b + (-k) := mt hiff.mpr h
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'),
      star_zero]

theorem clockOpPow_mem_unitaryGroup (j : ZMod d) :
    clockOpPow d j ∈ unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, clockOpPow_conjTranspose,
    ← clockOpPow_add, add_neg_cancel, clockOpPow_zero]

theorem shiftOpPow_mem_unitaryGroup (k : ZMod d) :
    shiftOpPow d k ∈ unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, shiftOpPow_conjTranspose,
    ← shiftOpPow_add, add_neg_cancel, shiftOpPow_zero]

theorem clockOp_mem_unitaryGroup : clockOp d ∈ unitaryGroup (ZMod d) ℂ :=
  clockOpPow_mem_unitaryGroup 1

theorem shiftOp_mem_unitaryGroup : shiftOp d ∈ unitaryGroup (ZMod d) ℂ :=
  shiftOpPow_mem_unitaryGroup 1

theorem clockOpPow_mul_shiftOpPow_mul_apply (j k : ZMod d) (U : Matrix (ZMod d) (ZMod d) ℂ)
    (m n : ZMod d) :
    (clockOpPow d j * shiftOpPow d k * U * clockOpPow d (-j) * shiftOpPow d k) m n =
      (ZMod.stdAddChar (j * (m - n - k)) : ℂ) * U (m - k) (n + k) := by
  have hL : ∀ a, (clockOpPow d j * shiftOpPow d k) m a =
      if a = m - k then (ZMod.stdAddChar (j * m) : ℂ) else 0 := fun a ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · simp only [clockOpPow_apply, ↓reduceIte, shiftOpPow_apply]
      have hiff : m = a + k ↔ a = m - k := by
        constructor <;> intro h
        · rw [h]; abel
        · rw [h]; abel
      by_cases h : m = a + k
      · have h' : a = m - k := hiff.mp h
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), mul_one]
      · have h' : a ≠ m - k := mt hiff.mpr h
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), mul_zero]
    · intro x _ hx
      simp [clockOpPow_apply, Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : ∀ b, (clockOpPow d (-j) * shiftOpPow d k) b n =
      if b = n + k then (ZMod.stdAddChar ((-j) * (n + k)) : ℂ) else 0 := fun b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp only [clockOpPow_apply, ↓reduceIte, shiftOpPow_apply]
      by_cases h : b = n + k <;> simp [h]
    · intro x _ hx
      simp [clockOpPow_apply, Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hassoc :
      clockOpPow d j * shiftOpPow d k * U * clockOpPow d (-j) * shiftOpPow d k =
      ((clockOpPow d j * shiftOpPow d k) * U) * (clockOpPow d (-j) * shiftOpPow d k) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Finset.sum_eq_single (n + k)]
  · rw [hR (n + k)]
    simp only [↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single (m - k)]
    · rw [hL (m - k)]
      simp only [↓reduceIte]
      rw [mul_right_comm, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    · intro a _ ha
      rw [hL a, ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [hR b, ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Lemma S1 (Transpose decomposition, `main.tex:804-811`)**:
For any $d$-dimensional matrix (in particular, any unitary) $U$,
$$U^T = \frac{1}{d} \sum_{j, k = 0}^{d - 1} Z^j X^k U Z^{-j} X^k.$$ -/
theorem transpose_eq_clock_shift_avg (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Uᵀ = ((d : ℂ)⁻¹) • ∑ j : ZMod d, ∑ k : ZMod d,
      clockOpPow d j * shiftOpPow d k * U * clockOpPow d (-j) * shiftOpPow d k := by
  ext m n
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    clockOpPow_mul_shiftOpPow_mul_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ k : ZMod d,
      (∑ j : ZMod d, (ZMod.stdAddChar (j * (m - n - k)) : ℂ) * U (m - k) (n + k)) =
      if k = m - n then (d : ℂ) * U n m else 0 := fun k ↦ by
    rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
    by_cases hk : k = m - n
    · subst hk
      simp [sub_self]
    · have hne : m - n - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      simp [hk, hne]
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
  simp [inv_mul_cancel_left₀ hd]

/-- **Lemma S1 (Conjugate-transpose decomposition, `main.tex:804-811`)**:
For any $d$-dimensional matrix (in particular, any unitary) $U$,
$$U^\dagger = \frac{1}{d} \sum_{j, k = 0}^{d - 1} Z^j X^k U^* Z^{-j} X^k.$$ -/
theorem conjTranspose_eq_clock_shift_avg (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Uᴴ = ((d : ℂ)⁻¹) • ∑ j : ZMod d, ∑ k : ZMod d,
      clockOpPow d j * shiftOpPow d k * U.map star * clockOpPow d (-j) * shiftOpPow d k := by
  rw [← transpose_eq_clock_shift_avg (U.map star)]
  ext m n
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- Explicit `Finset.range d` form of Lemma S1 using literal matrix powers `Z ^ j`, `X ^ k`, and
`(Z ^ j)ᴴ = Z^{-j}`. -/
theorem transpose_eq_clock_shift_range_avg (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Uᵀ = ((d : ℂ)⁻¹) • ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range d,
      clockOp d ^ j * shiftOp d ^ k * U * (clockOp d ^ j)ᴴ * shiftOp d ^ k := by
  rw [transpose_eq_clock_shift_avg U]
  congr 1
  have hsum : ∀ f : ZMod d → Matrix (ZMod d) (ZMod d) ℂ,
      (∑ x : ZMod d, f x) = ∑ n ∈ Finset.range d, f (n : ZMod d) := fun f ↦ by
    cases d with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      rw [← Fin.sum_univ_eq_sum_range (fun n ↦ f (n : ZMod (m + 1)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      exact (ZMod.natCast_zmod_val i).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← clockOpPow_natCast, ← shiftOpPow_natCast, clockOpPow_conjTranspose]

end ClockShift

/-! ### QFT action on `|0⟩` and `|+⟩` (reusing `Cslib.Quantum.qft`) -/

section QFTStates

variable {d : ℕ} [NeZero d]

/-- The inverse quantum Fourier transform `FT†` maps `|0⟩_d` to `|+⟩_d`. -/
theorem qft_conjTranspose_mulVec_zero :
    (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ *ᵥ zeroVec (ZMod d) =
      plusVec (ZMod d) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, zeroVec_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Cslib.Quantum.qft_apply, zero_mul, AddChar.map_zero_eq_one,
    Complex.star_def, Complex.conj_ofReal, plusVec_apply, ZMod.card]

/-- The quantum Fourier transform `FT` maps `|0⟩_d` to `|+⟩_d`. -/
theorem qft_mulVec_zero :
    (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ) *ᵥ zeroVec (ZMod d) =
      plusVec (ZMod d) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, zeroVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Cslib.Quantum.qft_apply, mul_zero,
    AddChar.map_zero_eq_one, plusVec_apply, ZMod.card]

/-- `(FT† ⊗ FT†)` maps `|0⟩_{d^2}` to `|+⟩_{d^2}`. -/
theorem qft_kronecker_conjTranspose_mulVec_zero :
    ((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
      (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) *ᵥ zeroVec (ZMod d × ZMod d) =
      plusVec (ZMod d × ZMod d) := by
  ext ⟨j, k⟩
  rw [zeroVec_prod, plusVec_prod]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    tensorVec_apply, zeroVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
    Cslib.Quantum.qft_apply, zero_mul, AddChar.map_zero_eq_one,
    Complex.star_def, Complex.conj_ofReal, plusVec_apply, ZMod.card]

/-- `(FT ⊗ FT)` maps `|0⟩_{d^2}` to `|+⟩_{d^2}`. -/
theorem qft_kronecker_mulVec_zero :
    ((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ) ⊗ₖ
      (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)) *ᵥ zeroVec (ZMod d × ZMod d) =
      plusVec (ZMod d × ZMod d) := by
  ext ⟨j, k⟩
  rw [zeroVec_prod, plusVec_prod]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    tensorVec_apply, zeroVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Cslib.Quantum.qft_apply, mul_zero,
    AddChar.map_zero_eq_one, plusVec_apply, ZMod.card]

end QFTStates

end Papers.arxiv_2403_04704
