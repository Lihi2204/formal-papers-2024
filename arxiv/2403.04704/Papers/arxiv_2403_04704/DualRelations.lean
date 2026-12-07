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

public import Papers.arxiv_2403_04704.ClockShift
import Mathlib.Tactic.Ring

/-!
# Dual Relations for the Intrinsic Encoder and Shifted Decoder

This module formalizes the select gates $E_{\mathrm{FT}}(U)$, $D(U)$, and the intrinsic encoder
$E(U)$ of `arXiv:2403.04704`, proving Lemma S2 (Dual Relations,
`main.tex:829-852`), Remark 2 (`main.tex:897-900`), Corollary S3 (Simplified Dual Relations and
initializing equation, `main.tex:906-923`), the Section 2 duality equations
(`main.tex:622-626`), and the decoder identity (`main.tex:940`).

To avoid duplicating proofs for the multi-qudit extension in Appendix C (`main.tex:1208-1246`),
we first establish the dual relations for any finite additive abelian group $G$ equipped with a
nondegenerate symmetric bicharacter $\chi : G \times G \to \mathbb{C}$, then specialize to
$G = \mathrm{ZMod}\, d$ with $\chi(j, k) = \omega^{jk}$ and `Cslib.Quantum.qft d`.

## Main definitions

* `Papers.arxiv_2403_04704.Bicharacter`: nondegenerate symmetric bicharacter on a finite
  abelian group $G$.
* `Papers.arxiv_2403_04704.ctrlBlockDiag`: block-diagonal select gate
  $\sum_a \ketbra{a}{a} \otimes M(a)$.
* `Papers.arxiv_2403_04704.selectEncoderFT`, `selectDecoder`, `encoder`: the single-qudit
  select gates $E_{\mathrm{FT}}(U)$, $D(U)$, and intrinsic encoder $E(U)$.

## Main results

* `Papers.arxiv_2403_04704.lem_dual_relations_encoderFT`,
  `Papers.arxiv_2403_04704.lem_dual_relations_decoder`: Lemma S2.
* `Papers.arxiv_2403_04704.selectEncoderFT_eq_gate_prod`,
  `Papers.arxiv_2403_04704.selectDecoder_eq_gate_prod`: Remark 2 gate decompositions.
* `Papers.arxiv_2403_04704.cor_simplified_dual_encoder`,
  `Papers.arxiv_2403_04704.cor_simplified_dual_decoder`,
  `Papers.arxiv_2403_04704.cor_encoder_init`: Corollary S3.
* `Papers.arxiv_2403_04704.decoder_mul_encoder_zero`,
  `Papers.arxiv_2403_04704.encoder_mul_decoder_plus`: Section 2 duality equations.
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix Finset ZMod
open scoped Kronecker

/-! ### Block-diagonal select gates `∑_a |a⟩⟨a| ⊗ M(a)` -/

section SelectBlock

variable {α ι : Type*}

/-- Block-diagonal controlled / select gate `∑_a |a⟩⟨a| ⊗ M(a)` on `α × ι`. -/
def ctrlBlockDiag [DecidableEq α] (M : α → Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

@[simp]
theorem ctrlBlockDiag_apply [DecidableEq α] (M : α → Matrix ι ι ℂ) (a b : α) (i j : ι) :
    ctrlBlockDiag M (a, i) (b, j) = if a = b then M a i j else 0 := by
  rfl

theorem ctrlBlockDiag_eq_sum_kronecker [Fintype α] [DecidableEq α] (M : α → Matrix ι ι ℂ) :
    ctrlBlockDiag M = ∑ a : α, ketBra (basisVec a) (basisVec a) ⊗ₖ M a := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [ctrlBlockDiag_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, ketBra_apply,
    basisVec_apply]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b <;> simp [hab, eq_comm]
  · intro c _ hc
    simp [Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ctrlBlockDiag_mul [Fintype α] [Fintype ι] [DecidableEq α]
    (M N : α → Matrix ι ι ℂ) :
    ctrlBlockDiag M * ctrlBlockDiag N = ctrlBlockDiag fun a ↦ M a * N a := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ctrlBlockDiag_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single a]
  · by_cases hab : a = b
    · subst hab
      simp [Matrix.mul_apply]
    · simp [hab]
  · intro c _ hc
    simp [Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ctrlBlockDiag_conjTranspose [DecidableEq α] (M : α → Matrix ι ι ℂ) :
    (ctrlBlockDiag M)ᴴ = ctrlBlockDiag fun a ↦ (M a)ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.conjTranspose_apply, ctrlBlockDiag_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

theorem ctrlBlockDiag_one [DecidableEq α] [DecidableEq ι] :
    ctrlBlockDiag (fun _ : α ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij, Matrix.one_apply]

theorem ctrlBlockDiag_const [DecidableEq α] (U : Matrix ι ι ℂ) :
    ctrlBlockDiag (fun _ : α ↦ U) = (1 : Matrix α α ℂ) ⊗ₖ U := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> simp [hab]

theorem ctrlBlockDiag_mem_unitaryGroup [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    {M : α → Matrix ι ι ℂ} (hM : ∀ a, M a ∈ unitaryGroup ι ℂ) :
    ctrlBlockDiag M ∈ unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ctrlBlockDiag_conjTranspose,
    ctrlBlockDiag_mul]
  have h1 : (fun a ↦ M a * (M a)ᴴ) = fun _ ↦ 1 := by
    funext a
    exact Matrix.mem_unitaryGroup_iff.mp (hM a)
  rw [h1, ctrlBlockDiag_one]

theorem ctrlBlockDiag_mul_ketTensorId [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) (v : α → ℂ) (a : α) (i j : ι) :
    (ctrlBlockDiag M * ketTensorId (ι := ι) v) (a, i) j = v a * M a i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp only [ctrlBlockDiag_apply, ↓reduceIte, ketTensorId_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [ctrlBlockDiag_apply, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ctrlBlockDiag_mul_ketTensorId_zero [Fintype α] [Fintype ι] [Zero α]
    [DecidableEq α] [DecidableEq ι] (M : α → Matrix ι ι ℂ) :
    ctrlBlockDiag M * ketTensorId (ι := ι) (zeroVec α) =
      ketTensorId (ι := ι) (zeroVec α) * M 0 := by
  ext ⟨a, i⟩ j
  rw [ctrlBlockDiag_mul_ketTensorId, ketTensorId_mul_apply]
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha]

end SelectBlock

/-! ### General bicharacter dual relations on a finite abelian group -/

/-- A nondegenerate symmetric bicharacter `χ : G → G → ℂ` on a finite additive abelian group `G`.
Instantiated both for `G = ZMod d` (single qudit, Lemma S2 / Corollary S3) and for
`G = ∀ s : Fin n, ZMod (dims s)` (multi-qudit tensor product, Appendix C Lemma S9). -/
@[ext]
structure Bicharacter (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] where
  /-- Evaluation of the bicharacter at `(j, k)`. -/
  eval : G → G → ℂ
  /-- Additivity in the first argument. -/
  map_add_left : ∀ a b c, eval (a + b) c = eval a c * eval b c
  /-- Symmetry in the two arguments. -/
  symm : ∀ a b, eval a b = eval b a
  /-- Negation equals complex conjugation. -/
  map_neg_left : ∀ a b, eval (-a) b = star (eval a b)
  /-- Character orthogonality: `∑ j, χ(j, x) = |G| · δ_{x, 0}`. -/
  sum_eval : ∀ x, (∑ j : G, eval j x) = if x = 0 then (Fintype.card G : ℂ) else 0

namespace Bicharacter

section ShiftOnly

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Generalized shift operator `X^k = ∑_a |a + k⟩⟨a|` on an additive abelian group `G`. -/
def shiftOp (k : G) : Matrix G G ℂ :=
  Matrix.of fun a b ↦ if a = b + k then 1 else 0

@[simp]
theorem shiftOp_apply (k a b : G) :
    shiftOp (G := G) k a b = if a = b + k then 1 else 0 := by
  rfl

theorem shiftOp_conjTranspose (k : G) :
    (shiftOp (G := G) k)ᴴ = shiftOp (G := G) (-k) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, shiftOp, of_apply]
  have hiff : b = a + k ↔ a = b + (-k) := by
    constructor <;> intro h <;> (rw [h]; abel)
  by_cases h : b = a + k
  · have h' : a = b + (-k) := hiff.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn),
      star_one]
  · have h' : a ≠ b + (-k) := mt hiff.mpr h
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'),
      star_zero]

theorem shiftOp_zero : shiftOp (G := G) 0 = 1 := by
  ext a b
  by_cases h : a = b <;> simp [shiftOp, Matrix.one_apply, h]

theorem shiftOp_mul [Fintype G] (k₁ k₂ : G) :
    shiftOp (G := G) k₁ * shiftOp (G := G) k₂ = shiftOp (G := G) (k₁ + k₂) := by
  ext a b
  simp only [Matrix.mul_apply, shiftOp, of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (b + k₂)]
  · simp [add_assoc, add_comm k₁ k₂]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem shiftOp_mem_unitaryGroup [Fintype G] (k : G) :
    shiftOp (G := G) k ∈ unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, shiftOp_conjTranspose,
    shiftOp_mul, add_neg_cancel, shiftOp_zero]

end ShiftOnly

section Main

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (χ : Bicharacter G)

theorem map_add_right (a b c : G) : χ.eval a (b + c) = χ.eval a b * χ.eval a c := by
  rw [χ.symm, χ.map_add_left, χ.symm b a, χ.symm c a]

theorem map_zero_left [Nonempty G] (b : G) : χ.eval 0 b = 1 := by
  have h1 : χ.eval 0 b = χ.eval 0 b * χ.eval 0 b := by
    simpa using χ.map_add_left 0 0 b
  have hne : χ.eval 0 b ≠ 0 := by
    intro h0
    have h00 : χ.eval 0 0 = 0 := by
      calc
        χ.eval 0 0 = χ.eval 0 (b + -b) := by rw [add_neg_cancel]
        _ = χ.eval 0 b * χ.eval 0 (-b) := χ.map_add_right 0 b (-b)
        _ = 0 := by rw [h0, zero_mul]
    have hall : ∀ j, χ.eval j 0 = 0 := fun j ↦ by
      rw [← zero_add j, χ.map_add_left, h00, zero_mul]
    have hsum := χ.sum_eval 0
    simp only [hall, Finset.sum_const_zero, ↓reduceIte] at hsum
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hsum.symm
  have hfac : χ.eval 0 b * (χ.eval 0 b - 1) = 0 := by linear_combination -h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

theorem map_zero_right [Nonempty G] (a : G) : χ.eval a 0 = 1 := by
  rw [χ.symm, χ.map_zero_left]

theorem map_neg_right (a b : G) : χ.eval a (-b) = star (χ.eval a b) := by
  rw [χ.symm, χ.map_neg_left, χ.symm]

/-- Generalized clock operator `Z_χ^j = diagonal(a ↦ χ(j, a))`. -/
def clockOp (j : G) : Matrix G G ℂ :=
  Matrix.diagonal fun a ↦ χ.eval j a

/-- Generalized quantum Fourier transform `FT_χ(j, k) = χ(j, k) / √|G|`. -/
noncomputable def qftMatrix : Matrix G G ℂ :=
  Matrix.of fun j k ↦ (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * χ.eval j k

/-- Generalized select encoder before QFT conjugation:
`E_{FT,χ}(V) = ∑_{j,k} |j,k⟩⟨j,k| ⊗ Z_χ^j X^k V Z_χ^{-j} X^k`. -/
def encoderFT (V : Matrix G G ℂ) : Matrix ((G × G) × G) ((G × G) × G) ℂ :=
  ctrlBlockDiag fun jk ↦
    χ.clockOp jk.1 * shiftOp (G := G) jk.2 * V * χ.clockOp (-jk.1) * shiftOp (G := G) jk.2

/-- Generalized shifted decoder:
`D_χ(U) = ∑_{j,k} |j,k⟩⟨j,k| ⊗ X^{-j} Z_χ^{-k} U X^{-j} Z_χ^k`. -/
def decoder (U : Matrix G G ℂ) : Matrix ((G × G) × G) ((G × G) × G) ℂ :=
  ctrlBlockDiag fun jk ↦
    shiftOp (G := G) (-jk.1) * χ.clockOp (-jk.2) * U * shiftOp (G := G) (-jk.1) * χ.clockOp jk.2

/-- Generalized intrinsic encoder:
`E_χ(U) = (FT_χ† ⊗ FT_χ† ⊗ I) · E_{FT,χ}(U*) · (FT_χ† ⊗ FT_χ† ⊗ I)`. -/
noncomputable def encoder (U : Matrix G G ℂ) : Matrix ((G × G) × G) ((G × G) × G) ℂ :=
  ((χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ)) *
    χ.encoderFT (U.map star) *
    ((χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ))

@[simp]
theorem clockOp_apply (j a b : G) :
    χ.clockOp j a b = if a = b then χ.eval j a else 0 := by
  simp [clockOp, Matrix.diagonal_apply]

@[simp]
theorem qftMatrix_apply (j k : G) :
    χ.qftMatrix j k = (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * χ.eval j k := by
  rfl

theorem encoderFT_eq_ctrlBlockDiag (V : Matrix G G ℂ) :
    χ.encoderFT V = ctrlBlockDiag fun jk ↦
      χ.clockOp jk.1 * shiftOp (G := G) jk.2 * V * χ.clockOp (-jk.1) * shiftOp (G := G) jk.2 := by
  rfl

theorem decoder_eq_ctrlBlockDiag (U : Matrix G G ℂ) :
    χ.decoder U = ctrlBlockDiag fun jk ↦
      shiftOp (G := G) (-jk.1) * χ.clockOp (-jk.2) * U *
        shiftOp (G := G) (-jk.1) * χ.clockOp jk.2 := by
  rfl

theorem encoder_eq_qftMatrix_mul (U : Matrix G G ℂ) :
    χ.encoder U =
      ((χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ)) *
        χ.encoderFT (U.map star) *
        ((χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ)) := by
  rfl

theorem clockOp_conjTranspose (j : G) : (χ.clockOp j)ᴴ = χ.clockOp (-j) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, clockOp, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h; simp [χ.map_neg_left]
  · have h' : b ≠ a := Ne.symm h; simp [h, h']

theorem clockOp_mul (j₁ j₂ : G) :
    χ.clockOp j₁ * χ.clockOp j₂ = χ.clockOp (j₁ + j₂) := by
  ext a b
  simp only [clockOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, χ.map_add_left]

theorem clockOp_zero [Nonempty G] : χ.clockOp 0 = 1 := by
  ext a b
  by_cases h : a = b <;> simp [clockOp, Matrix.one_apply, h, χ.map_zero_left]

theorem clockOp_mem_unitaryGroup [Nonempty G] (j : G) :
    χ.clockOp j ∈ unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, χ.clockOp_conjTranspose,
    χ.clockOp_mul, add_neg_cancel, χ.clockOp_zero]

theorem qftMatrix_mem_unitaryGroup [Nonempty G] :
    χ.qftMatrix ∈ unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext j k
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ l : G,
      χ.qftMatrix j l * star χ.qftMatrix l k =
      ((Fintype.card G : ℂ)⁻¹) * χ.eval l (j - k) := fun l ↦ by
    simp only [Matrix.star_apply, qftMatrix, of_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    rw [mul_mul_mul_comm, Cslib.Quantum.sqrt_inv_mul_sqrt_inv, ← Complex.star_def,
      ← χ.map_neg_left, χ.symm j l, χ.symm (-k) l, ← χ.map_add_right, ← sub_eq_add_neg]
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum,
    χ.sum_eval]
  by_cases hjk : j = k
  · subst hjk; simp [hG]
  · simp [hjk, sub_ne_zero.mpr hjk]

theorem qftMatrix_conjTranspose_mulVec_zero [Nonempty G] :
    χ.qftMatrixᴴ *ᵥ zeroVec G = plusVec G := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, zeroVec_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    qftMatrix, of_apply, χ.map_zero_left, mul_one, Complex.star_def, Complex.conj_ofReal,
    plusVec_apply]

theorem qftMatrix_mulVec_zero [Nonempty G] :
    χ.qftMatrix *ᵥ zeroVec G = plusVec G := by
  ext j
  simp only [Matrix.mulVec, dotProduct, zeroVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qftMatrix, of_apply, χ.map_zero_right,
    mul_one, plusVec_apply]

theorem encoderFT_mem_unitaryGroup [Nonempty G] {V : Matrix G G ℂ}
    (hV : V ∈ unitaryGroup G ℂ) :
    χ.encoderFT V ∈ unitaryGroup ((G × G) × G) ℂ := by
  refine ctrlBlockDiag_mem_unitaryGroup fun jk ↦ ?_
  exact mul_mem (mul_mem (mul_mem (mul_mem (χ.clockOp_mem_unitaryGroup jk.1)
    (shiftOp_mem_unitaryGroup jk.2)) hV) (χ.clockOp_mem_unitaryGroup (-jk.1)))
    (shiftOp_mem_unitaryGroup jk.2)

theorem decoder_mem_unitaryGroup [Nonempty G] {U : Matrix G G ℂ}
    (hU : U ∈ unitaryGroup G ℂ) :
    χ.decoder U ∈ unitaryGroup ((G × G) × G) ℂ := by
  refine ctrlBlockDiag_mem_unitaryGroup fun jk ↦ ?_
  exact mul_mem (mul_mem (mul_mem (mul_mem (shiftOp_mem_unitaryGroup (-jk.1))
    (χ.clockOp_mem_unitaryGroup (-jk.2))) hU) (shiftOp_mem_unitaryGroup (-jk.1)))
    (χ.clockOp_mem_unitaryGroup jk.2)

theorem encoder_mem_unitaryGroup [Nonempty G] {U : Matrix G G ℂ}
    (hU : U ∈ unitaryGroup G ℂ) :
    χ.encoder U ∈ unitaryGroup ((G × G) × G) ℂ := by
  have hQ : χ.qftMatrixᴴ ∈ unitaryGroup G ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff'.mp χ.qftMatrix_mem_unitaryGroup)
  have hQQ : (χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ) ∈
      unitaryGroup ((G × G) × G) ℂ :=
    kronecker_mem_unitaryGroup (kronecker_mem_unitaryGroup hQ hQ) (one_mem _)
  exact mul_mem (mul_mem hQQ (χ.encoderFT_mem_unitaryGroup (map_star_mem_unitaryGroup hU))) hQQ

private theorem clock_shift_block_apply (j k : G) (V : Matrix G G ℂ) (m n : G) :
    (χ.clockOp j * shiftOp (G := G) k * V * χ.clockOp (-j) * shiftOp (G := G) k) m n =
      χ.eval j (m - n - k) * V (m - k) (n + k) := by
  have hL : ∀ a, (χ.clockOp j * shiftOp (G := G) k) m a =
      if a = m - k then χ.eval j m else 0 := fun a ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · simp only [clockOp, Matrix.diagonal_apply, ↓reduceIte, shiftOp, of_apply]
      have hiff : m = a + k ↔ a = m - k := by constructor <;> intro h <;> (rw [h]; abel)
      by_cases h : m = a + k
      · have h' : a = m - k := hiff.mp h
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), mul_one]
      · have h' : a ≠ m - k := mt hiff.mpr h
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), mul_zero]
    · intro x _ hx; simp [clockOp, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∀ b, (χ.clockOp (-j) * shiftOp (G := G) k) b n =
      if b = n + k then χ.eval (-j) (n + k) else 0 := fun b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp only [clockOp, Matrix.diagonal_apply, ↓reduceIte, shiftOp, of_apply]
      by_cases h : b = n + k <;> simp [h]
    · intro x _ hx; simp [clockOp, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hassoc :
      χ.clockOp j * shiftOp (G := G) k * V * χ.clockOp (-j) * shiftOp (G := G) k =
      ((χ.clockOp j * shiftOp (G := G) k) * V) * (χ.clockOp (-j) * shiftOp (G := G) k) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Finset.sum_eq_single (n + k)]
  · rw [hR (n + k)]
    simp only [↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single (m - k)]
    · rw [hL (m - k)]
      simp only [↓reduceIte]
      rw [mul_right_comm, χ.map_neg_left, ← χ.map_neg_right, ← χ.map_add_right]
      congr 2; abel
    · intro a _ ha; rw [hL a, ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; rw [hR b, ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem shift_clock_block_apply (j k : G) (U : Matrix G G ℂ) (m n : G) :
    (shiftOp (G := G) (-j) * χ.clockOp (-k) * U * shiftOp (G := G) (-j) * χ.clockOp k) m n =
      χ.eval k (n - m - j) * U (m + j) (n - j) := by
  have hL : ∀ a, (shiftOp (G := G) (-j) * χ.clockOp (-k)) m a =
      if a = m + j then χ.eval (-k) (m + j) else 0 := fun a ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [clockOp, Matrix.diagonal_apply, ↓reduceIte, shiftOp, of_apply]
      have hiff : m = a + (-j) ↔ a = m + j := by constructor <;> intro h <;> (rw [h]; abel)
      by_cases h : m = a + (-j)
      · have h' : a = m + j := hiff.mp h
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), one_mul, h']
      · have h' : a ≠ m + j := mt hiff.mpr h
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), zero_mul]
    · intro x _ hx; simp [clockOp, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∀ b, (shiftOp (G := G) (-j) * χ.clockOp k) b n =
      if b = n - j then χ.eval k n else 0 := fun b ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single n]
    · simp only [clockOp, Matrix.diagonal_apply, ↓reduceIte, shiftOp, of_apply]
      have hiff : b = n + (-j) ↔ b = n - j := by simp [sub_eq_add_neg]
      by_cases h : b = n + (-j)
      · have h' : b = n - j := hiff.mp h
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn), one_mul]
      · have h' : b ≠ n - j := mt hiff.mpr h
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp h'), zero_mul]
    · intro x _ hx; simp [clockOp, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hassoc :
      shiftOp (G := G) (-j) * χ.clockOp (-k) * U * shiftOp (G := G) (-j) * χ.clockOp k =
      ((shiftOp (G := G) (-j) * χ.clockOp (-k)) * U) * (shiftOp (G := G) (-j) * χ.clockOp k) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Finset.sum_eq_single (n - j)]
  · rw [hR (n - j)]
    simp only [↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single (m + j)]
    · rw [hL (m + j)]
      simp only [↓reduceIte]
      rw [mul_right_comm, χ.map_neg_left, ← χ.map_neg_right, ← χ.map_add_right]
      congr 2; abel
    · intro a _ ha; rw [hL a, ite_eq_right_iff.mpr (fun h ↦ absurd h ha), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; rw [hR b, ite_eq_right_iff.mpr (fun h ↦ absurd h hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Generalized first Dual Relation (Lemma S2 Eq. 1 / Lemma S9):
`(FT_χ† ⊗ FT_χ† ⊗ I) · E_{FT,χ}(U*) · (|+⟩ ⊗ I) = D_χ(U)† · (|+⟩ ⊗ I)`. -/
theorem dual_relation_encoderFT [Nonempty G] (U : Matrix G G ℂ) :
    ((χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ)) *
      χ.encoderFT (U.map star) * ketTensorId (ι := G) (plusVec (G × G)) =
      (χ.decoder U)ᴴ * ketTensorId (ι := G) (plusVec (G × G)) := by
  ext ⟨⟨r, t⟩, m⟩ n
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  have hlhs : ∀ j k : G,
      (χ.qftMatrixᴴ r j * χ.qftMatrixᴴ t k) *
        (χ.encoderFT (U.map star) * ketTensorId (ι := G) (plusVec (G × G))) ((j, k), m) n =
      ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
        (χ.eval (-t) k * star (U (m - k) (n + k))) *
        χ.eval j (m - n - k - r) := fun j k ↦ by
    unfold encoderFT
    rw [ctrlBlockDiag_mul_ketTensorId, plusVec_prod_self, χ.clock_shift_block_apply,
      Matrix.map_apply]
    simp only [Matrix.conjTranspose_apply, qftMatrix, of_apply, star_mul',
      ← χ.map_neg_left, χ.symm j r, χ.symm k t]
    have hsr : star (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) := by
      simp
    rw [hsr]
    have hmul :
        ((((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * χ.eval (-r) j *
          ((((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * χ.eval (-t) k)) *
        (((Fintype.card G : ℂ)⁻¹) * (χ.eval j (m - n - k) * star (U (m - k) (n + k)))) =
        ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
          (χ.eval (-t) k * star (U (m - k) (n + k))) *
          (χ.eval (-r) j * χ.eval j (m - n - k)) := by
      have hsq := Cslib.Quantum.sqrt_inv_mul_sqrt_inv (Fintype.card G)
      linear_combination
        (χ.eval (-r) j * χ.eval (-t) k * ((Fintype.card G : ℂ)⁻¹) *
          χ.eval j (m - n - k) * star (U (m - k) (n + k))) * hsq
    rw [hmul]
    congr 1
    rw [χ.symm (-r) j, ← χ.map_add_right]
    congr 2; abel
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hlhs j k]
  rw [Finset.sum_comm]
  have hinner : ∀ k : G,
      (∑ j : G, ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
        (χ.eval (-t) k * star (U (m - k) (n + k))) * χ.eval j (m - n - k - r)) =
      if k = m - n - r then
        ((Fintype.card G : ℂ)⁻¹) * (χ.eval (-t) (m - n - r) * star (U (n + r) (m - r)))
      else 0 := fun k ↦ by
    rw [← Finset.mul_sum, χ.sum_eval]
    by_cases hk : k = m - n - r
    · subst hk
      have h0 : m - n - (m - n - r) - r = 0 := by abel
      have h1 : m - (m - n - r) = n + r := by abel
      have h2 : n + (m - n - r) = m - r := by abel
      rw [h0, h1, h2]
      simp only [↓reduceIte]
      calc
        _ = ((Fintype.card G : ℂ)⁻¹) *
            (((Fintype.card G : ℂ)⁻¹) * (Fintype.card G : ℂ)) *
            (χ.eval (-t) (m - n - r) * star (U (n + r) (m - r))) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hG, mul_one]
    · have hne : m - n - k - r ≠ 0 := by
        intro h0
        apply hk
        have : m - n - r = k := by
          calc
            m - n - r = (m - n - k - r) + k := by abel
            _ = 0 + k := by rw [h0]
            _ = k := zero_add k
        exact this.symm
      simp [hk, hne]
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold decoder
  rw [ctrlBlockDiag_conjTranspose, ctrlBlockDiag_mul_ketTensorId, plusVec_prod_self,
    Matrix.conjTranspose_apply, χ.shift_clock_block_apply, star_mul']
  congr 1
  rw [← χ.map_neg_left]

/-- Generalized second Dual Relation (Lemma S2 Eq. 2 / Lemma S9):
`(FT_χ† ⊗ FT_χ† ⊗ I) · D_χ(U) · (|+⟩ ⊗ I) = E_{FT,χ}(U*)† · (|+⟩ ⊗ I)`. -/
theorem dual_relation_decoder [Nonempty G] (U : Matrix G G ℂ) :
    ((χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ)) *
      χ.decoder U * ketTensorId (ι := G) (plusVec (G × G)) =
      (χ.encoderFT (U.map star))ᴴ * ketTensorId (ι := G) (plusVec (G × G)) := by
  ext ⟨⟨r, t⟩, m⟩ n
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]
  have hlhs : ∀ j k : G,
      (χ.qftMatrixᴴ r j * χ.qftMatrixᴴ t k) *
        (χ.decoder U * ketTensorId (ι := G) (plusVec (G × G))) ((j, k), m) n =
      ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
        (χ.eval (-r) j * U (m + j) (n - j)) *
        χ.eval k (n - m - j - t) := fun j k ↦ by
    unfold decoder
    rw [ctrlBlockDiag_mul_ketTensorId, plusVec_prod_self, χ.shift_clock_block_apply]
    simp only [Matrix.conjTranspose_apply, qftMatrix, of_apply, star_mul',
      ← χ.map_neg_left, χ.symm j r, χ.symm k t]
    have hsr : star (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) := by
      simp
    rw [hsr]
    have hmul :
        ((((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * χ.eval (-r) j *
          ((((Real.sqrt (Fintype.card G))⁻¹ : ℝ) : ℂ) * χ.eval (-t) k)) *
        (((Fintype.card G : ℂ)⁻¹) * (χ.eval k (n - m - j) * U (m + j) (n - j))) =
        ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
          (χ.eval (-r) j * U (m + j) (n - j)) *
          (χ.eval (-t) k * χ.eval k (n - m - j)) := by
      have hsq := Cslib.Quantum.sqrt_inv_mul_sqrt_inv (Fintype.card G)
      linear_combination
        (χ.eval (-r) j * χ.eval (-t) k * ((Fintype.card G : ℂ)⁻¹) *
          χ.eval k (n - m - j) * U (m + j) (n - j)) * hsq
    rw [hmul]
    congr 1
    rw [χ.symm (-t) k, ← χ.map_add_right]
    congr 2; abel
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ hlhs j k]
  have hinner : ∀ j : G,
      (∑ k : G, ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
        (χ.eval (-r) j * U (m + j) (n - j)) * χ.eval k (n - m - j - t)) =
      if j = n - m - t then
        ((Fintype.card G : ℂ)⁻¹) * (χ.eval (-r) (n - m - t) * U (n - t) (m + t))
      else 0 := fun j ↦ by
    rw [← Finset.mul_sum, χ.sum_eval]
    by_cases hj : j = n - m - t
    · subst hj
      have h0 : n - m - (n - m - t) - t = 0 := by abel
      have h1 : m + (n - m - t) = n - t := by abel
      have h2 : n - (n - m - t) = m + t := by abel
      rw [h0, h1, h2]
      simp only [↓reduceIte]
      calc
        _ = ((Fintype.card G : ℂ)⁻¹) *
            (((Fintype.card G : ℂ)⁻¹) * (Fintype.card G : ℂ)) *
            (χ.eval (-r) (n - m - t) * U (n - t) (m + t)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hG, mul_one]
    · have hne : n - m - j - t ≠ 0 := by
        intro h0
        apply hj
        have : n - m - t = j := by
          calc
            n - m - t = (n - m - j - t) + j := by abel
            _ = 0 + j := by rw [h0]
            _ = j := zero_add j
        exact this.symm
      simp [hj, hne]
  rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold encoderFT
  rw [ctrlBlockDiag_conjTranspose, ctrlBlockDiag_mul_ketTensorId, plusVec_prod_self,
    Matrix.conjTranspose_apply, χ.clock_shift_block_apply, Matrix.map_apply, star_mul', star_star]
  congr 1
  rw [← χ.map_neg_left]

private theorem qft_kronecker_conjTranspose_mulVec_zero [Nonempty G] :
    (χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) *ᵥ zeroVec (G × G) = plusVec (G × G) := by
  ext ⟨j, k⟩
  rw [zeroVec_prod, plusVec_prod]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    tensorVec_apply, zeroVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, qftMatrix,
    of_apply, χ.map_zero_left, Complex.star_def, Complex.conj_ofReal, plusVec_apply]

private theorem qft_kronecker_mulVec_zero [Nonempty G] :
    (χ.qftMatrix ⊗ₖ χ.qftMatrix) *ᵥ zeroVec (G × G) = plusVec (G × G) := by
  ext ⟨j, k⟩
  rw [zeroVec_prod, plusVec_prod]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    tensorVec_apply, zeroVec_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qftMatrix, of_apply, χ.map_zero_right,
    plusVec_apply]

/-- Generalized first Simplified Dual Relation (Corollary S3 Eq. 1 / Lemma S9):
`E_χ(U) · (|0⟩ ⊗ I) = D_χ(U)† · (|+⟩ ⊗ I)`. -/
theorem simplified_dual_relation_encoder [Nonempty G] (U : Matrix G G ℂ) :
    χ.encoder U * ketTensorId (ι := G) (zeroVec (G × G)) =
      (χ.decoder U)ᴴ * ketTensorId (ι := G) (plusVec (G × G)) := by
  rw [encoder, Matrix.mul_assoc, Matrix.mul_assoc, kronecker_one_mul_ketTensorId,
    χ.qft_kronecker_conjTranspose_mulVec_zero, ← Matrix.mul_assoc, χ.dual_relation_encoderFT]

/-- Generalized second Simplified Dual Relation (Corollary S3 Eq. 2 / Lemma S9):
`D_χ(U) · (|+⟩ ⊗ I) = E_χ(U)† · (|0⟩ ⊗ I)`. -/
theorem simplified_dual_relation_decoder [Nonempty G] (U : Matrix G G ℂ) :
    χ.decoder U * ketTensorId (ι := G) (plusVec (G × G)) =
      (χ.encoder U)ᴴ * ketTensorId (ι := G) (zeroVec (G × G)) := by
  have hQ : χ.qftMatrix * χ.qftMatrixᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp χ.qftMatrix_mem_unitaryGroup
  have hQQ : ((χ.qftMatrix ⊗ₖ χ.qftMatrix) ⊗ₖ (1 : Matrix G G ℂ)) *
      ((χ.qftMatrixᴴ ⊗ₖ χ.qftMatrixᴴ) ⊗ₖ (1 : Matrix G G ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hQ, Matrix.one_kronecker_one,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have hEstar : (χ.encoder U)ᴴ =
      ((χ.qftMatrix ⊗ₖ χ.qftMatrix) ⊗ₖ (1 : Matrix G G ℂ)) *
        (χ.encoderFT (U.map star))ᴴ *
        ((χ.qftMatrix ⊗ₖ χ.qftMatrix) ⊗ₖ (1 : Matrix G G ℂ)) := by
    simp only [encoder, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc]
  rw [hEstar, Matrix.mul_assoc, Matrix.mul_assoc, kronecker_one_mul_ketTensorId,
    χ.qft_kronecker_mulVec_zero, ← χ.dual_relation_decoder, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

/-- Generalized decoder identity: `D_χ(U)† · (|0⟩ ⊗ I) = |0⟩ ⊗ U†`. -/
theorem decoder_conjTranspose_zero [Nonempty G] (U : Matrix G G ℂ) :
    (χ.decoder U)ᴴ * ketTensorId (ι := G) (zeroVec (G × G)) =
      ketTensorId (ι := G) (zeroVec (G × G)) * Uᴴ := by
  rw [decoder, ctrlBlockDiag_conjTranspose, ctrlBlockDiag_mul_ketTensorId_zero]
  simp [shiftOp_zero, χ.clockOp_zero]

/-- Generalized initializing equation (Corollary S3, `main.tex:917-921`):
`E_χ(U) · (|0⟩ ⊗ I) = sin Δ_d · D_χ(U)† (|0⟩ ⊗ I) + cos Δ_d · D_χ(U)† (|0^⊥⟩ ⊗ I)`. -/
theorem encoder_init_eq (hG : 2 ≤ Fintype.card G) (U : Matrix G G ℂ) :
    χ.encoder U * ketTensorId (ι := G) (zeroVec (G × G)) =
      (Real.sin (deltaAngle (Fintype.card G)) : ℂ) •
        ((χ.decoder U)ᴴ * ketTensorId (ι := G) (zeroVec (G × G))) +
      (Real.cos (deltaAngle (Fintype.card G)) : ℂ) •
        ((χ.decoder U)ᴴ * ketTensorId (ι := G) (zeroPerpVec G)) := by
  have : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  rw [χ.simplified_dual_relation_encoder, plusVec_eq_sin_zero_add_cos_zeroPerp hG,
    ketTensorId_add, ketTensorId_smul, ketTensorId_smul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul]

end Main

end Bicharacter

/-! ### Single-qudit specialization (`G = ZMod d`) — Lemma S2, Remark 2, and Corollary S3 -/

section SingleQudit

/-- The standard bicharacter `(j, k) ↦ ω^{jk}` on `ZMod d` with `ω = e^{2πi/d}`. -/
noncomputable def stdBichar (d : ℕ) [NeZero d] : Bicharacter (ZMod d) where
  eval j k := (ZMod.stdAddChar (j * k) : ℂ)
  map_add_left a b c := by rw [add_mul, AddChar.map_add_eq_mul]
  symm a b := by rw [mul_comm]
  map_neg_left a b := by rw [neg_mul, AddChar.map_neg_eq_conj, Complex.star_def]
  sum_eval x := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
    by_cases hx : x = 0 <;> simp [hx]

@[simp]
theorem stdBichar_eval (d : ℕ) [NeZero d] (j k : ZMod d) :
    (stdBichar d).eval j k = (ZMod.stdAddChar (j * k) : ℂ) := by
  rfl

/-- Controlled-`Z^j` gate on the first ancilla register: `∑_{j,k} |j,k⟩⟨j,k| ⊗ Z^j`. -/
noncomputable def ctrlClockLeft (d : ℕ) [NeZero d] :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag fun jk : ZMod d × ZMod d ↦ clockOpPow d jk.1

/-- Controlled-`X^k` gate on the second ancilla register: `∑_{j,k} |j,k⟩⟨j,k| ⊗ X^k`. -/
def ctrlShiftRight (d : ℕ) :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag fun jk : ZMod d × ZMod d ↦ shiftOpPow d jk.2

/-- Controlled-`X^{-j}` gate on the first ancilla register: `∑_{j,k} |j,k⟩⟨j,k| ⊗ X^{-j}`. -/
def ctrlShiftLeftInv (d : ℕ) :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag fun jk : ZMod d × ZMod d ↦ shiftOpPow d (-jk.1)

/-- Controlled-`Z^k` gate on the second ancilla register: `∑_{j,k} |j,k⟩⟨j,k| ⊗ Z^k`. -/
noncomputable def ctrlClockRight (d : ℕ) [NeZero d] :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag fun jk : ZMod d × ZMod d ↦ clockOpPow d jk.2

variable {d : ℕ} [NeZero d]

/-- Select gate `E_{FT}(U) = ∑_{j,k} |j,k⟩⟨j,k| ⊗ Z^j X^k U Z^{-j} X^k` (`main.tex:836`). -/
noncomputable def selectEncoderFT (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag fun jk ↦
    clockOpPow d jk.1 * shiftOpPow d jk.2 * U * clockOpPow d (-jk.1) * shiftOpPow d jk.2

/-- Shifted decoder select gate `D(U) = ∑_{j,k} |j,k⟩⟨j,k| ⊗ X^{-j} Z^{-k} U X^{-j} Z^k`
(`main.tex:839`). -/
noncomputable def selectDecoder (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag fun jk ↦
    shiftOpPow d (-jk.1) * clockOpPow d (-jk.2) * U * shiftOpPow d (-jk.1) * clockOpPow d jk.2

/-- Intrinsic encoder `E(U) = (FT† ⊗ FT† ⊗ I) · E_{FT}(U*) · (FT† ⊗ FT† ⊗ I)`
(`main.tex:909`). -/
noncomputable def encoder (U : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
      (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ)) *
    selectEncoderFT (U.map star) *
    (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
      (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ (1 : Matrix (ZMod d) (ZMod d) ℂ))

theorem ctrlClockLeft_mem_unitaryGroup :
    ctrlClockLeft d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag_mem_unitaryGroup fun jk ↦ clockOpPow_mem_unitaryGroup jk.1

theorem ctrlShiftRight_mem_unitaryGroup :
    ctrlShiftRight d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag_mem_unitaryGroup fun jk ↦ shiftOpPow_mem_unitaryGroup jk.2

theorem ctrlShiftLeftInv_mem_unitaryGroup :
    ctrlShiftLeftInv d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag_mem_unitaryGroup fun jk ↦ shiftOpPow_mem_unitaryGroup (-jk.1)

theorem ctrlClockRight_mem_unitaryGroup :
    ctrlClockRight d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlBlockDiag_mem_unitaryGroup fun jk ↦ clockOpPow_mem_unitaryGroup jk.2

/-- **Remark 2 (Encoder gate decomposition, `main.tex:897-900`)**:
`E_{FT}(V)` decomposes into controlled-`Z^j`, controlled-`X^k`, and a single call to `I ⊗ V`. -/
theorem selectEncoderFT_eq_gate_prod (V : Matrix (ZMod d) (ZMod d) ℂ) :
    selectEncoderFT V =
      ctrlClockLeft d * ctrlShiftRight d *
        ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ V) *
        (ctrlClockLeft d)ᴴ * ctrlShiftRight d := by
  rw [← ctrlBlockDiag_const V, ctrlClockLeft, ctrlShiftRight, ctrlBlockDiag_conjTranspose]
  simp only [ctrlBlockDiag_mul, clockOpPow_conjTranspose]
  rfl

/-- Intrinsic encoder factorization `E(U) = (FT† ⊗ FT† ⊗ I) · E_{FT}(U*) · (FT† ⊗ FT† ⊗ I)`. -/
theorem encoder_eq_qft_mul (U : Matrix (ZMod d) (ZMod d) ℂ) :
    encoder U =
      (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
          (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ
          (1 : Matrix (ZMod d) (ZMod d) ℂ)) *
        selectEncoderFT (U.map star) *
        (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
          (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ
          (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
  rfl

/-- **Remark 2 (Decoder gate decomposition, `main.tex:897-900`)**:
`D(U)` decomposes into controlled-`X^{-j}`, controlled-`Z^k`, and a single call to `I ⊗ U`. -/
theorem selectDecoder_eq_gate_prod (U : Matrix (ZMod d) (ZMod d) ℂ) :
    selectDecoder U =
      ctrlShiftLeftInv d * (ctrlClockRight d)ᴴ *
        ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U) *
        ctrlShiftLeftInv d * ctrlClockRight d := by
  rw [← ctrlBlockDiag_const U, ctrlShiftLeftInv, ctrlClockRight, ctrlBlockDiag_conjTranspose]
  simp only [ctrlBlockDiag_mul, clockOpPow_conjTranspose]
  rfl

private theorem stdBichar_clockOp (j : ZMod d) :
    (stdBichar d).clockOp j = clockOpPow d j := by
  ext a b
  by_cases h : a = b <;> simp [Bicharacter.clockOp, stdBichar, h]

omit [NeZero d] in
private theorem stdBichar_shiftOp (k : ZMod d) :
    Bicharacter.shiftOp (G := ZMod d) k = shiftOpPow d k := by
  ext a b
  simp [Bicharacter.shiftOp, shiftOpPow_apply]

private theorem stdBichar_qftMatrix :
    (stdBichar d).qftMatrix = (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ) := by
  ext j k
  simp [Bicharacter.qftMatrix, stdBichar, Cslib.Quantum.qft_apply, ZMod.card]

private theorem stdBichar_encoderFT (V : Matrix (ZMod d) (ZMod d) ℂ) :
    (stdBichar d).encoderFT V = selectEncoderFT V := by
  simp only [Bicharacter.encoderFT, selectEncoderFT, stdBichar_clockOp, stdBichar_shiftOp]

private theorem stdBichar_decoder (U : Matrix (ZMod d) (ZMod d) ℂ) :
    (stdBichar d).decoder U = selectDecoder U := by
  simp only [Bicharacter.decoder, selectDecoder, stdBichar_clockOp, stdBichar_shiftOp]

private theorem stdBichar_encoder (U : Matrix (ZMod d) (ZMod d) ℂ) :
    (stdBichar d).encoder U = encoder U := by
  simp only [Bicharacter.encoder, encoder, stdBichar_qftMatrix, stdBichar_encoderFT]

theorem selectEncoderFT_mem_unitaryGroup {V : Matrix (ZMod d) (ZMod d) ℂ}
    (hV : V ∈ unitaryGroup (ZMod d) ℂ) :
    selectEncoderFT V ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ := by
  rw [← stdBichar_encoderFT]
  exact (stdBichar d).encoderFT_mem_unitaryGroup hV

theorem selectDecoder_mem_unitaryGroup {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    selectDecoder U ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ := by
  rw [← stdBichar_decoder]
  exact (stdBichar d).decoder_mem_unitaryGroup hU

theorem encoder_mem_unitaryGroup {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    encoder U ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ := by
  rw [← stdBichar_encoder]
  exact (stdBichar d).encoder_mem_unitaryGroup hU

/-- **Lemma S2 (Dual Relations, first equation, `main.tex:829-852`)**:
$$(\mathrm{FT}^\dagger \otimes \mathrm{FT}^\dagger \otimes \mathbbm{1}) \cdot
E_{\mathrm{FT}}(U^*) \cdot (\ket{+}_{d^2} \otimes \mathbbm{1}) =
D(U)^\dagger \cdot (\ket{+}_{d^2} \otimes \mathbbm{1}).$$ -/
theorem lem_dual_relations_encoderFT (U : Matrix (ZMod d) (ZMod d) ℂ) :
    (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
        (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ
        (1 : Matrix (ZMod d) (ZMod d) ℂ)) *
      selectEncoderFT (U.map star) * ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) =
      (selectDecoder U)ᴴ * ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) := by
  simpa only [stdBichar_qftMatrix, stdBichar_encoderFT, stdBichar_decoder] using
    (stdBichar d).dual_relation_encoderFT U

/-- **Lemma S2 (Dual Relations, second equation, `main.tex:829-852`)**:
$$(\mathrm{FT}^\dagger \otimes \mathrm{FT}^\dagger \otimes \mathbbm{1}) \cdot
D(U) \cdot (\ket{+}_{d^2} \otimes \mathbbm{1}) =
E_{\mathrm{FT}}(U^*)^\dagger \cdot (\ket{+}_{d^2} \otimes \mathbbm{1}).$$ -/
theorem lem_dual_relations_decoder (U : Matrix (ZMod d) (ZMod d) ℂ) :
    (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
        (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ
        (1 : Matrix (ZMod d) (ZMod d) ℂ)) *
      selectDecoder U * ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) =
      (selectEncoderFT (U.map star))ᴴ * ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) := by
  simpa only [stdBichar_qftMatrix, stdBichar_encoderFT, stdBichar_decoder] using
    (stdBichar d).dual_relation_decoder U

/-- **Corollary S3 (Simplified Dual Relation, first equation,
`main.tex:906-915`)**:
$$E(U) \cdot (\ket{0}_{d^2} \otimes \mathbbm{1}) =
D(U)^\dagger \cdot (\ket{+}_{d^2} \otimes \mathbbm{1}).$$ -/
theorem cor_simplified_dual_encoder (U : Matrix (ZMod d) (ZMod d) ℂ) :
    encoder U * ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) =
      (selectDecoder U)ᴴ * ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) := by
  simpa only [stdBichar_encoder, stdBichar_decoder] using
    (stdBichar d).simplified_dual_relation_encoder U

/-- **Corollary S3 (Simplified Dual Relation, second equation,
`main.tex:906-915`)**:
$$D(U) \cdot (\ket{+}_{d^2} \otimes \mathbbm{1}) =
E(U)^\dagger \cdot (\ket{0}_{d^2} \otimes \mathbbm{1}).$$ -/
theorem cor_simplified_dual_decoder (U : Matrix (ZMod d) (ZMod d) ℂ) :
    selectDecoder U * ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) =
      (encoder U)ᴴ * ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) := by
  simpa only [stdBichar_encoder, stdBichar_decoder] using
    (stdBichar d).simplified_dual_relation_decoder U

/-- **Section 2 Duality Relation (Eq. (4), `main.tex:622-623`)**:
For any unitary $U$, $D(U) \cdot E(U) \cdot (\ket{0}_{d^2} \otimes \mathbbm{1}) =
\ket{+}_{d^2} \otimes \mathbbm{1}$. -/
theorem decoder_mul_encoder_zero {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    selectDecoder U * encoder U * ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) =
      ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) := by
  rw [Matrix.mul_assoc, cor_simplified_dual_encoder, ← Matrix.mul_assoc,
    ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp (selectDecoder_mem_unitaryGroup hU), Matrix.one_mul]

/-- **Section 2 Duality Relation (Eq. (5), `main.tex:625-626`)**:
For any unitary $U$, $E(U) \cdot D(U) \cdot (\ket{+}_{d^2} \otimes \mathbbm{1}) =
\ket{0}_{d^2} \otimes \mathbbm{1}$. -/
theorem encoder_mul_decoder_plus {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    encoder U * selectDecoder U * ketTensorId (ι := ZMod d) (plusVec (ZMod d × ZMod d)) =
      ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) := by
  rw [Matrix.mul_assoc, cor_simplified_dual_decoder, ← Matrix.mul_assoc,
    ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp (encoder_mem_unitaryGroup hU), Matrix.one_mul]

/-- **Corollary S3 (Initializing equation, `main.tex:917-923`)**:
For $d \ge 2$ and any $d$-dimensional matrix (in particular unitary) $U$,
$$E(U) \cdot (\ket{0}_{d^2} \otimes \mathbbm{1}) =
\sin\Delta_d \cdot D(U)^\dagger(\ket{0}_{d^2} \otimes \mathbbm{1}) +
\cos\Delta_d \cdot D(U)^\dagger(\ket{0^\perp}_{d^2} \otimes \mathbbm{1}).$$ -/
theorem cor_encoder_init (hd : 2 ≤ d) (U : Matrix (ZMod d) (ZMod d) ℂ) :
    encoder U * ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) =
      (Real.sin (deltaAngle d) : ℂ) •
        ((selectDecoder U)ᴴ * ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))) +
      (Real.cos (deltaAngle d) : ℂ) •
        ((selectDecoder U)ᴴ * ketTensorId (ι := ZMod d) (zeroPerpVec (ZMod d))) := by
  have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
  simpa only [stdBichar_encoder, stdBichar_decoder, ZMod.card] using
    (stdBichar d).encoder_init_eq hcard U

/-- **Decoder identity (`main.tex:940`)**:
$D(U)^\dagger \cdot (\ket{0}_{d^2} \otimes \mathbbm{1}) = \ket{0}_{d^2} \otimes U^\dagger$. -/
theorem selectDecoder_conjTranspose_zero (U : Matrix (ZMod d) (ZMod d) ℂ) :
    (selectDecoder U)ᴴ * ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) =
      ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) * Uᴴ := by
  simpa only [stdBichar_decoder] using (stdBichar d).decoder_conjTranspose_zero U

end SingleQudit

end Papers.arxiv_2403_04704
