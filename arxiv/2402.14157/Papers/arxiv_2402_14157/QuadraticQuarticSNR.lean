module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Esmaeilbeig, Kumar Vijay Mishra,
   Mojtaba Soltanalian, "Beyond Diagonal RIS: Key to Next-Generation Integrated Sensing and
   Communications?", arXiv:2402.14157 (v2), https://arxiv.org/abs/2402.14157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2402_14157.SystemModel

/-!
# Quadratic and Quartic SNR Representations and Surrogate Problem Equivalence

This module formalizes Section III of `arXiv:2402.14157v2`: the design problem `\mathcal{P}_1`,
the quadratic representation of the communications SNR with respect to `\boldsymbol{\phi} =
\mathrm{vech}(\mathbf{\Phi})` (Lemma 1), the quartic representation of the radar sensing SNR with
respect to `\boldsymbol{\phi}` (Lemma 2), the latent-variable quadratic surrogate objective
`f(\boldsymbol{\phi}, \boldsymbol{\phi}_0)`, and the equivalence between Problem `\mathcal{P}_1`
and the auxiliary-variable Problem `\mathcal{P}_2`.

## Main declarations

* `Papers.arxiv_2402_14157.hatP`, `Papers.arxiv_2402_14157.tildeQ`,
  `Papers.arxiv_2402_14157.qVec`: the matrices `\widehat{\mathbf{P}}`, `\widetilde{\mathbf{Q}}`,
  and vector `\mathbf{q}` for the quadratic form of `\mathrm{SNR}_c`.
* `Papers.arxiv_2402_14157.snrComm_eq_quadratic`: Lemma 1 proving
  `\mathrm{SNR}_c = \boldsymbol{\phi}^{\mathrm{H}}\widetilde{\mathbf{Q}}\boldsymbol{\phi} +
  2\mathrm{Re}(\mathbf{q}^{\mathrm{H}}\boldsymbol{\phi}) +
  \mathbf{f}^{\mathrm{H}}\widehat{\mathbf{P}}\mathbf{f}` for any symmetric scattering matrix
  `\mathbf{\Phi}`.
* `Papers.arxiv_2402_14157.tildeQLiteral`, `Papers.arxiv_2402_14157.qVecLiteral`,
  `Papers.arxiv_2402_14157.snrComm_eq_quadratic_literal_of_conj_eq`,
  `Papers.arxiv_2402_14157.snrComm_ne_quadratic_literal_counterexample`: the literal
  `\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H}` expression in Lemma 1, its validity when `\mathbf{G}`
  has real entries, and a counterexample on complex `\mathbf{G}`.
* `Papers.arxiv_2402_14157.barP`, `Papers.arxiv_2402_14157.barQ`: the matrices
  `\bar{\mathbf{P}}` and `\bar{\mathbf{Q}}(\mathbf{\Phi})` for the quartic form of
  `\mathrm{SNR}_r`.
* `Papers.arxiv_2402_14157.snrRadar_eq_quartic`: Lemma 2 proving
  `\mathrm{SNR}_r = \boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi})\boldsymbol{\phi}`
  for any symmetric scattering matrix `\mathbf{\Phi}`.
* `Papers.arxiv_2402_14157.surrogateObj`, `Papers.arxiv_2402_14157.quarticObj`: the latent
  variable surrogate objective `f(\boldsymbol{\phi}, \boldsymbol{\phi}_0)` (Eq. (14)) and its
  diagonal reduction `f(\boldsymbol{\phi}, \boldsymbol{\phi}) = f(\boldsymbol{\phi})`.
* `Papers.arxiv_2402_14157.IsFeasibleP1Literal`,
  `Papers.arxiv_2402_14157.not_unitary_of_unimodular_entries`,
  `Papers.arxiv_2402_14157.not_isFeasibleP1Literal_of_two_le`,
  `Papers.arxiv_2402_14157.IsFeasibleP1`, `Papers.arxiv_2402_14157.IsFeasibleP2`,
  `Papers.arxiv_2402_14157.isOptimalP1_iff_isOptimalP2`: proof that unscaled unitarity
  `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L` is incompatible with unit-modulus
  entries `\mathbf{\Phi} \in \mathbf{\Omega}_M^{L \times L}` for `L \ge 2`, repaired
  scaled-unitarity design problems `\mathcal{P}_1` (Eq. (7)) and `\mathcal{P}_2` (Eqs. (15)–(17)),
  and their equivalence.

## Source correspondence

* Section III, Eq. (7): `IsFeasibleP1Literal`,
  `not_unitary_of_unimodular_entries`, `not_isFeasibleP1Literal_of_two_le`, `IsFeasibleP1`,
  `IsOptimalP1`.
* Section III, Lemma 1, Eqs. (8)–(9): `hatP`, `tildeQ`,
  `qVec`, `commChannel_vec_eq`, `snrComm_eq_quadratic`, `snrComm_ofReal_eq_quadratic`.
* Section III, Lemma 2, Eqs. (10)–(13): `barP`, `barQ`,
  `radarRespMatrix_vec_eq`, `snrRadar_eq_quartic`, `snrRadar_ofReal_eq_quartic`.
* Section III, Eq. (14): `surrogateObj`, `quarticObj`, `surrogateObj_self`,
  `snrTotal_eq_surrogateObj_add_const`.
* Section III, Eqs. (15)–(17):
  `IsFeasibleP2`, `IsOptimalP2`, `IsFeasibleP1.toIsFeasibleP2`, `IsFeasibleP2.toIsFeasibleP1`,
  `isOptimalP1_iff_isOptimalP2`.

## Formalization Notes

* In Eq. (7) (`main.tex`, lines 134–136) and Eqs. (15)–(17) (`main.tex`, lines 201–206), the
  feasible set simultaneously requires every matrix entry to have unit modulus
  (`\mathbf{\Phi} \in \mathbf{\Omega}_M^{L \times L} \subseteq \mathbf{\Omega}^{L \times L}`) and
  unscaled unitarity `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L`. For `L \ge 2`, any
  matrix with unit-modulus entries has diagonal Gram entries
  `(\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi})_{ll} = \sum_{k=1}^L |\Phi_{kl}|^2 = L \neq 1`, making
  the literal feasible set `IsFeasibleP1Literal` empty (`not_unitary_of_unimodular_entries`,
  `not_isFeasibleP1Literal_of_two_le`). Scaling the unitarity relation for unimodular-entry
  matrices to `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = L \mathbf{I}_L` (so that
  `\frac{1}{\sqrt{L}}\mathbf{\Phi}` is unitary, coinciding with `\mathbf{I}_L` when `L = 1` and
  admitting complex symmetric Hadamard matrices for `L \ge 2`) yields the non-vacuous feasible sets
  `IsFeasibleP1` and `IsFeasibleP2`.
* In Lemma 1 (`main.tex`, lines 144 and 151–154), the Kronecker factor multiplying
  `\mathrm{vec}(\mathbf{\Phi})` in `\mathrm{vec}(\mathbf{H}\mathbf{\Phi}\mathbf{G})` is written as
  `\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H}` instead of `\mathbf{G}^{\top} \otimes \mathbf{H}`
  (contrast Lemma 2, line 182, which uses `\mathbf{G}^{\top}`). When `\mathbf{G}` has non-real
  complex entries, `\mathrm{vec}(\mathbf{H}\mathbf{\Phi}\mathbf{G}) =
  (\mathbf{G}^{\top} \otimes \mathbf{H})\mathrm{vec}(\mathbf{\Phi}) \neq
  (\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H})\mathrm{vec}(\mathbf{\Phi})`. We prove the general
  complex identity using `\mathbf{G}^{\top} \otimes \mathbf{H}` in `snrComm_eq_quadratic`, prove
  the real-`\mathbf{G}` specialization of the literal formula in
  `snrComm_eq_quadratic_literal_of_conj_eq`, and provide a counterexample for complex `\mathbf{G}`
  in `snrComm_ne_quadratic_literal_counterexample`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2402_14157

section QuadraticQuartic

variable {K L N : ℕ}

/-! ### Helper identities for Hermitian forms -/

private theorem star_dotProduct_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by
  simp [dotProduct, mul_comm]

private theorem star_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (u v : ι → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ u)) := by
  calc
    star u ⬝ᵥ (M *ᵥ v) = (star u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec (star u) M v
    _ = (star u ᵥ* Mᴴ) ⬝ᵥ v := by rw [hM.eq]
    _ = star (M *ᵥ u) ⬝ᵥ v := by rw [Matrix.star_mulVec]
    _ = star (star v ⬝ᵥ (M *ᵥ u)) := (star_dotProduct_comm (M *ᵥ u) v).symm

/-- For any Hermitian matrix `M`, the quadratic form `star v ⬝ᵥ (M *ᵥ v)` has zero imaginary
part. -/
theorem IsHermitian.im_star_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have h := congrArg Complex.im (star_dotProduct_mulVec_comm hM v v)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

private theorem star_mulVec_dotProduct_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℂ) (u v : ι₂ → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (M *ᵥ v) = star u ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]

private theorem star_mulVec_dotProduct_mulVec_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℂ) (B : Matrix ι₁ ι₁ ℂ) (u v : ι₂ → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = star u ⬝ᵥ ((Aᴴ * B * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ### Lemma 1: Quadratic representation of the communications SNR -/

/-- Auxiliary precoder Gram matrix `\widehat{\mathbf{P}} = \frac{1}{\sigma_c^2}
(\mathbf{P}^{\top} \otimes \mathbf{I}_K)^{\mathrm{H}}(\mathbf{P}^{\top} \otimes \mathbf{I}_K)`
from Lemma 1. -/
noncomputable def hatP (σcSq : ℝ) (P : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ :=
  ((1 / σcSq : ℝ) : ℂ) •
    ((Pᵀ ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ))ᴴ * (Pᵀ ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)))

theorem hatP_def (σcSq : ℝ) (P : Matrix (Fin N) (Fin K) ℂ) :
    hatP σcSq P = ((1 / σcSq : ℝ) : ℂ) •
      ((Pᵀ ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ))ᴴ * (Pᵀ ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ))) := by
  rfl

/-- The matrix `\widehat{\mathbf{P}}` is Hermitian (`\widehat{\mathbf{P}}^{\mathrm{H}} =
\widehat{\mathbf{P}}`). -/
theorem isHermitian_hatP (σcSq : ℝ) (P : Matrix (Fin N) (Fin K) ℂ) :
    (hatP σcSq P).IsHermitian := by
  rw [Matrix.IsHermitian, hatP]
  simp

/-- Quadratic-form matrix `\widetilde{\mathbf{Q}} = \mathbf{D}_L^{\top}
(\mathbf{G}^{\top} \otimes \mathbf{H})^{\mathrm{H}} \widehat{\mathbf{P}}
(\mathbf{G}^{\top} \otimes \mathbf{H}) \mathbf{D}_L` for the communications SNR in Lemma 1. -/
noncomputable def tildeQ (σcSq : ℝ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ :=
  (duplicationMatrix L ℂ)ᵀ * (Gᵀ ⊗ₖ H)ᴴ * hatP σcSq P * (Gᵀ ⊗ₖ H) * duplicationMatrix L ℂ

theorem tildeQ_def (σcSq : ℝ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    tildeQ σcSq H G P =
      (duplicationMatrix L ℂ)ᵀ * (Gᵀ ⊗ₖ H)ᴴ * hatP σcSq P * (Gᵀ ⊗ₖ H) *
        duplicationMatrix L ℂ := by
  rfl

/-- The matrix `\widetilde{\mathbf{Q}}` is Hermitian (`\widetilde{\mathbf{Q}}^{\mathrm{H}} =
\widetilde{\mathbf{Q}}`). -/
theorem isHermitian_tildeQ (σcSq : ℝ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    (tildeQ σcSq H G P).IsHermitian := by
  rw [Matrix.IsHermitian, tildeQ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_hatP σcSq P).eq, ← conjTranspose_duplicationMatrix, Matrix.mul_assoc]

/-- Linear-term vector `\mathbf{q} = \mathbf{D}_L^{\top}
(\mathbf{G}^{\top} \otimes \mathbf{H})^{\mathrm{H}} \widehat{\mathbf{P}} \mathbf{f}` for the
communications SNR in Lemma 1, where `\mathbf{f} = \mathrm{vec}(\mathbf{F})`. -/
noncomputable def qVec (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) : LowerTriIdx L → ℂ :=
  ((duplicationMatrix L ℂ)ᵀ * (Gᵀ ⊗ₖ H)ᴴ * hatP σcSq P) *ᵥ F.vec

theorem qVec_def (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) :
    qVec σcSq F H G P = ((duplicationMatrix L ℂ)ᵀ * (Gᵀ ⊗ₖ H)ᴴ * hatP σcSq P) *ᵥ F.vec := by
  rfl

/-- For any symmetric scattering matrix `\mathbf{\Phi}`, the vectorized effective communications
channel satisfies `\mathrm{vec}(\mathbf{F} + \mathbf{H}\mathbf{\Phi}\mathbf{G}) =
\mathrm{vec}(\mathbf{F}) +
(\mathbf{G}^{\top} \otimes \mathbf{H})\mathbf{D}_L\mathrm{vech}(\mathbf{\Phi})`. -/
theorem commChannel_vec_eq (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm)
    (G : Matrix (Fin L) (Fin N) ℂ) :
    (commChannel F H Φ G).vec =
      F.vec + ((Gᵀ ⊗ₖ H) * duplicationMatrix L ℂ) *ᵥ vech Φ := by
  rw [commChannel_def, Matrix.vec_add, ← Matrix.mulVec_mulVec,
    duplicationMatrix_mulVec_vech hΦ, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Complex quadratic expansion of the communications SNR: for any
symmetric scattering matrix `\mathbf{\Phi}` with `\boldsymbol{\phi} = \mathrm{vech}(\mathbf{\Phi})`
and `\mathbf{f} = \mathrm{vec}(\mathbf{F})`,
`(\mathrm{SNR}_c : \mathbb{C}) = \boldsymbol{\phi}^{\mathrm{H}}\widetilde{\mathbf{Q}}
\boldsymbol{\phi} + 2\mathrm{Re}(\mathbf{q}^{\mathrm{H}}\boldsymbol{\phi}) +
\mathbf{f}^{\mathrm{H}}\widehat{\mathbf{P}}\mathbf{f}`. -/
theorem snrComm_ofReal_eq_quadratic (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    ((snrComm σcSq F H Φ G P : ℝ) : ℂ) =
      star (vech Φ) ⬝ᵥ (tildeQ σcSq H G P *ᵥ vech Φ) +
        ((2 * (star (qVec σcSq F H G P) ⬝ᵥ vech Φ).re : ℝ) : ℂ) +
        star F.vec ⬝ᵥ (hatP σcSq P *ᵥ F.vec) := by
  let C := commChannel F H Φ G
  have hTrace : (C * P * Pᴴ * Cᴴ).trace = ((C * P * Pᴴ * Cᴴ).trace.re : ℂ) := by
    rw [trace_mul_mul_conjTranspose_eq_star_vec_dotProduct_vec]
    exact Complex.ext rfl (star_dotProduct_self_im_eq_zero (C * P).vec)
  have hSNR : ((snrComm σcSq F H Φ G P : ℝ) : ℂ) =
      ((1 / σcSq : ℝ) : ℂ) * (C * P * Pᴴ * Cᴴ).trace := by
    rw [snrComm_def, Complex.ofReal_mul, ← hTrace]
  rw [hSNR, trace_mul_mul_conjTranspose_eq_star_vec_dotProduct_vec]
  have hCP : (C * P).vec = (Pᵀ ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℂ)) *ᵥ C.vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose]
  have hQuad : ((1 / σcSq : ℝ) : ℂ) * (star (C * P).vec ⬝ᵥ (C * P).vec) =
      star C.vec ⬝ᵥ (hatP σcSq P *ᵥ C.vec) := by
    rw [hCP, star_mulVec_dotProduct_mulVec, hatP, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hQuad]
  dsimp [C]
  rw [commChannel_vec_eq F H hΦ G]
  let A : Matrix (Fin N × Fin K) (LowerTriIdx L) ℂ := (Gᵀ ⊗ₖ H) * duplicationMatrix L ℂ
  let ϕ : LowerTriIdx L → ℂ := vech Φ
  let f : Fin N × Fin K → ℂ := F.vec
  change star (f + A *ᵥ ϕ) ⬝ᵥ (hatP σcSq P *ᵥ (f + A *ᵥ ϕ)) = _
  rw [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have hQ : star (A *ᵥ ϕ) ⬝ᵥ (hatP σcSq P *ᵥ (A *ᵥ ϕ)) =
      star ϕ ⬝ᵥ (tildeQ σcSq H G P *ᵥ ϕ) := by
    rw [star_mulVec_dotProduct_mulVec_mulVec]
    dsimp [A, tildeQ]
    rw [Matrix.conjTranspose_mul, conjTranspose_duplicationMatrix]
    simp only [Matrix.mul_assoc]
  have hq1 : star (qVec σcSq F H G P) ⬝ᵥ ϕ = star f ⬝ᵥ (hatP σcSq P *ᵥ (A *ᵥ ϕ)) := by
    dsimp [qVec, f, ϕ]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    have hAdj : ((duplicationMatrix L ℂ)ᵀ * (Gᵀ ⊗ₖ H)ᴴ * hatP σcSq P)ᴴ =
        hatP σcSq P * A := by
      dsimp [A]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (isHermitian_hatP σcSq P).eq,
        ← conjTranspose_duplicationMatrix, Matrix.conjTranspose_conjTranspose]
    rw [hAdj, Matrix.mulVec_mulVec]
  have hq2 : star (A *ᵥ ϕ) ⬝ᵥ (hatP σcSq P *ᵥ f) =
      star (star (qVec σcSq F H G P) ⬝ᵥ ϕ) := by
    rw [hq1, ← star_dotProduct_mulVec_comm (isHermitian_hatP σcSq P)]
  rw [hQ, ← hq1, hq2]
  have hRe : star (qVec σcSq F H G P) ⬝ᵥ ϕ + star (star (qVec σcSq F H G P) ⬝ᵥ ϕ) =
      ((2 * (star (qVec σcSq F H G P) ⬝ᵥ ϕ).re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination hRe

/-- Real-valued quadratic representation of the communications SNR (Lemma 1, Eq. (8)):
for any symmetric scattering matrix `\mathbf{\Phi}` with `\boldsymbol{\phi} =
\mathrm{vech}(\mathbf{\Phi})` and `\mathbf{f} = \mathrm{vec}(\mathbf{F})`,
`\mathrm{SNR}_c = \mathrm{Re}(\boldsymbol{\phi}^{\mathrm{H}}\widetilde{\mathbf{Q}}\boldsymbol{\phi})
+ 2\mathrm{Re}(\mathbf{q}^{\mathrm{H}}\boldsymbol{\phi}) +
\mathrm{Re}(\mathbf{f}^{\mathrm{H}}\widehat{\mathbf{P}}\mathbf{f})`. -/
theorem snrComm_eq_quadratic (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    snrComm σcSq F H Φ G P =
      (star (vech Φ) ⬝ᵥ (tildeQ σcSq H G P *ᵥ vech Φ)).re +
        2 * (star (qVec σcSq F H G P) ⬝ᵥ vech Φ).re +
        (star F.vec ⬝ᵥ (hatP σcSq P *ᵥ F.vec)).re := by
  have h := congrArg Complex.re (snrComm_ofReal_eq_quadratic σcSq F H hΦ G P)
  simpa using h

/-- The literal matrix `\widetilde{\mathbf{Q}}_{\mathrm{lit}} = \mathbf{D}_L^{\top}
(\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H})^{\mathrm{H}} \widehat{\mathbf{P}}
(\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H}) \mathbf{D}_L` written in Lemma 1 (`main.tex`,
line 144) with `\mathbf{G}^{\mathrm{H}}` in place of `\mathbf{G}^{\top}`. -/
noncomputable def tildeQLiteral (σcSq : ℝ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ :=
  (duplicationMatrix L ℂ)ᵀ * (Gᴴ ⊗ₖ H)ᴴ * hatP σcSq P * (Gᴴ ⊗ₖ H) * duplicationMatrix L ℂ

theorem tildeQLiteral_def (σcSq : ℝ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    tildeQLiteral σcSq H G P =
      (duplicationMatrix L ℂ)ᵀ * (Gᴴ ⊗ₖ H)ᴴ * hatP σcSq P * (Gᴴ ⊗ₖ H) *
        duplicationMatrix L ℂ := by
  rfl

/-- The literal vector `\mathbf{q}_{\mathrm{lit}} = \mathbf{D}_L^{\top}
(\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H})^{\mathrm{H}} \widehat{\mathbf{P}} \mathbf{f}`
written in Lemma 1 (`main.tex`, line 144) with `\mathbf{G}^{\mathrm{H}}` in place of
`\mathbf{G}^{\top}`. -/
noncomputable def qVecLiteral (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) : LowerTriIdx L → ℂ :=
  ((duplicationMatrix L ℂ)ᵀ * (Gᴴ ⊗ₖ H)ᴴ * hatP σcSq P) *ᵥ F.vec

theorem qVecLiteral_def (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) :
    qVecLiteral σcSq F H G P =
      ((duplicationMatrix L ℂ)ᵀ * (Gᴴ ⊗ₖ H)ᴴ * hatP σcSq P) *ᵥ F.vec := by
  rfl

/-- When `\mathbf{G}` has real entries (`G.map star = G`, so `\mathbf{G}^{\mathrm{H}} =
\mathbf{G}^{\top}`), the literal Lemma 1 expression with `\mathbf{G}^{\mathrm{H}} \otimes
\mathbf{H}` coincides with `\mathrm{SNR}_c`. -/
theorem snrComm_eq_quadratic_literal_of_conj_eq (σcSq : ℝ) (F : Matrix (Fin K) (Fin N) ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm)
    {G : Matrix (Fin L) (Fin N) ℂ} (hG : G.map star = G) (P : Matrix (Fin N) (Fin K) ℂ) :
    snrComm σcSq F H Φ G P =
      (star (vech Φ) ⬝ᵥ (tildeQLiteral σcSq H G P *ᵥ vech Φ)).re +
        2 * (star (qVecLiteral σcSq F H G P) ⬝ᵥ vech Φ).re +
        (star F.vec ⬝ᵥ (hatP σcSq P *ᵥ F.vec)).re := by
  have hGH : Gᴴ = Gᵀ := by
    ext i j
    have hij := congrFun (congrFun hG j) i
    simpa using hij
  simp only [tildeQLiteral, qVecLiteral, hGH, ← tildeQ_def, ← qVec_def]
  exact snrComm_eq_quadratic σcSq F H hΦ G P

/-- Counterexample to the literal `\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H}` formula in Lemma 1
for complex `\mathbf{G}`: on `1 × 1` matrices `F = [i]`, `H = [1]`, `Φ = [1]` (which satisfies
all BD-RIS constraints), `G = [i]`, `P = [1]`, and `\sigma_c^2 = 1`, the true communications SNR
is `4`, whereas the literal formula with `\mathbf{G}^{\mathrm{H}} \otimes \mathbf{H}` evaluates
to `0`. -/
theorem snrComm_ne_quadratic_literal_counterexample :
    ∃ (F H Φ G P : Matrix (Fin 1) (Fin 1) ℂ),
      IsBDRISScattering Φ ∧ IsQuantizedVec 4 (vech Φ) ∧
      snrComm 1 F H Φ G P = 4 ∧
      (star (vech Φ) ⬝ᵥ (tildeQLiteral 1 H G P *ᵥ vech Φ)).re +
        2 * (star (qVecLiteral 1 F H G P) ⬝ᵥ vech Φ).re +
        (star F.vec ⬝ᵥ (hatP 1 P *ᵥ F.vec)).re = 0 ∧
      snrComm 1 F H Φ G P ≠
        (star (vech Φ) ⬝ᵥ (tildeQLiteral 1 H G P *ᵥ vech Φ)).re +
          2 * (star (qVecLiteral 1 F H G P) ⬝ᵥ vech Φ).re +
          (star F.vec ⬝ᵥ (hatP 1 P *ᵥ F.vec)).re := by
  let F : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
  let H : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Φ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let G : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
  let P : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hΦSymm : Φ.IsSymm := Matrix.isSymm_one
  have hGH : Gᴴ = (-G)ᵀ := by
    ext i j
    simp [G]
  have hTilde : tildeQLiteral 1 H G P = tildeQ 1 H (-G) P := by
    simp [tildeQLiteral, tildeQ, hGH]
  have hQVec : qVecLiteral 1 F H G P = qVec 1 F H (-G) P := by
    simp [qVecLiteral, qVec, hGH]
  have hSNR_pos : snrComm 1 F H Φ G P = 4 := by
    simp [snrComm_def, commChannel_def, F, H, Φ, G, P, Matrix.trace, Matrix.mul_apply]
    ring
  have hSNR_neg :
      (star (vech Φ) ⬝ᵥ (tildeQLiteral 1 H G P *ᵥ vech Φ)).re +
        2 * (star (qVecLiteral 1 F H G P) ⬝ᵥ vech Φ).re +
        (star F.vec ⬝ᵥ (hatP 1 P *ᵥ F.vec)).re = 0 := by
    rw [hTilde, hQVec, ← snrComm_eq_quadratic 1 F H hΦSymm (-G) P]
    have hChanZero : commChannel F H Φ (-G) = 0 := by
      ext i j
      simp [commChannel_def, F, H, Φ, G]
    simp [snrComm_def, hChanZero]
  refine ⟨F, H, Φ, G, P, ⟨hΦSymm, by simp [Φ]⟩, ?_, hSNR_pos, hSNR_neg, ?_⟩
  · intro q
    have hq : Φ q.1.2 q.1.1 = 1 := by
      rcases q with ⟨⟨j, i⟩, _⟩
      fin_cases j
      fin_cases i
      rfl
    rw [vech_apply, hq]
    exact one_mem_discretePhaseSet (by decide)
  · linarith

/-! ### Lemma 2: Quartic representation of the radar sensing SNR -/

/-- Auxiliary radar precoder Gram matrix `\bar{\mathbf{P}} = \frac{|\alpha_T|^2}{\sigma_r^2}
(\mathbf{P}^{\top} \otimes \mathbf{I}_N)^{\mathrm{H}}(\mathbf{P}^{\top} \otimes \mathbf{I}_N)`. -/
noncomputable def barP (σrSq : ℝ) (αT : ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  ((‖αT‖ ^ 2 / σrSq : ℝ) : ℂ) •
    ((Pᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ * (Pᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)))

theorem barP_def (σrSq : ℝ) (αT : ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    barP σrSq αT P = ((‖αT‖ ^ 2 / σrSq : ℝ) : ℂ) •
      ((Pᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ * (Pᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))) := by
  rfl

/-- The matrix `\bar{\mathbf{P}}` is Hermitian (`\bar{\mathbf{P}}^{\mathrm{H}} =
\bar{\mathbf{P}}`). -/
theorem isHermitian_barP (σrSq : ℝ) (αT : ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    (barP σrSq αT P).IsHermitian := by
  rw [Matrix.IsHermitian, barP]
  simp

/-- Quartic-form kernel matrix `\bar{\mathbf{Q}}(\mathbf{\Phi}) = \mathbf{D}_L^{\top}
(\mathbf{G}^{\top} \otimes \mathbf{G}^{\top}\mathbf{\Phi}\mathbf{a}\mathbf{a}^{\top})^{\mathrm{H}}
\bar{\mathbf{P}}
(\mathbf{G}^{\top} \otimes \mathbf{G}^{\top}\mathbf{\Phi}\mathbf{a}\mathbf{a}^{\top})
\mathbf{D}_L`. -/
noncomputable def barQ (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ :=
  (duplicationMatrix L ℂ)ᵀ *
    (Gᵀ ⊗ₖ (Gᵀ * Φ * steeringOuter a))ᴴ * barP σrSq αT P *
    (Gᵀ ⊗ₖ (Gᵀ * Φ * steeringOuter a)) * duplicationMatrix L ℂ

theorem barQ_def (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    barQ σrSq αT G Φ a P =
      (duplicationMatrix L ℂ)ᵀ *
        (Gᵀ ⊗ₖ (Gᵀ * Φ * steeringOuter a))ᴴ * barP σrSq αT P *
        (Gᵀ ⊗ₖ (Gᵀ * Φ * steeringOuter a)) * duplicationMatrix L ℂ := by
  rfl

/-- The matrix `\bar{\mathbf{Q}}(\mathbf{\Phi})` is Hermitian
(`\bar{\mathbf{Q}}(\mathbf{\Phi})^{\mathrm{H}} = \bar{\mathbf{Q}}(\mathbf{\Phi})`). -/
theorem isHermitian_barQ (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    (barQ σrSq αT G Φ a P).IsHermitian := by
  rw [Matrix.IsHermitian, barQ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_barP σrSq αT P).eq, ← conjTranspose_duplicationMatrix, Matrix.mul_assoc]

/-- For any symmetric scattering matrix `\mathbf{\Phi}`, the vectorized radar response matrix
satisfies `\mathrm{vec}(\mathbf{R}) = \alpha_T (\mathbf{G}^{\top} \otimes
\mathbf{G}^{\top}\mathbf{\Phi}\mathbf{a}\mathbf{a}^{\top})\mathbf{D}_L
\mathrm{vech}(\mathbf{\Phi})`. -/
theorem radarRespMatrix_vec_eq (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm) (a : Fin L → ℂ) :
    (radarRespMatrix αT G Φ a).vec =
      αT • (((Gᵀ ⊗ₖ (Gᵀ * Φ * steeringOuter a)) * duplicationMatrix L ℂ) *ᵥ vech Φ) := by
  rw [radarRespMatrix_def, Matrix.vec_smul, ← Matrix.mulVec_mulVec,
    duplicationMatrix_mulVec_vech hΦ, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

/-- Complex quartic representation of the radar sensing SNR:
for any symmetric scattering matrix `\mathbf{\Phi}` with `\boldsymbol{\phi} =
\mathrm{vech}(\mathbf{\Phi})`,
`(\mathrm{SNR}_r : \mathbb{C}) = \boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi})
\boldsymbol{\phi}`. -/
theorem snrRadar_ofReal_eq_quartic (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm) (a : Fin L → ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) :
    ((snrRadar σrSq αT G Φ a P : ℝ) : ℂ) =
      star (vech Φ) ⬝ᵥ (barQ σrSq αT G Φ a P *ᵥ vech Φ) := by
  let R := radarRespMatrix αT G Φ a
  have hTrace : (R * P * Pᴴ * Rᴴ).trace = ((R * P * Pᴴ * Rᴴ).trace.re : ℂ) := by
    rw [trace_mul_mul_conjTranspose_eq_star_vec_dotProduct_vec]
    exact Complex.ext rfl (star_dotProduct_self_im_eq_zero (R * P).vec)
  have hSNR : ((snrRadar σrSq αT G Φ a P : ℝ) : ℂ) =
      ((1 / σrSq : ℝ) : ℂ) * (R * P * Pᴴ * Rᴴ).trace := by
    rw [snrRadar_def, Complex.ofReal_mul, ← hTrace]
  rw [hSNR, trace_mul_mul_conjTranspose_eq_star_vec_dotProduct_vec]
  have hRP : (R * P).vec = (Pᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ R.vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose]
  rw [hRP]
  dsimp [R]
  rw [radarRespMatrix_vec_eq αT G hΦ a]
  let M : Matrix (Fin K × Fin N) (LowerTriIdx L) ℂ :=
    (Pᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *
      ((Gᵀ ⊗ₖ (Gᵀ * Φ * steeringOuter a)) * duplicationMatrix L ℂ)
  let ϕ : LowerTriIdx L → ℂ := vech Φ
  have hM : (Pᵀ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ
      (αT • (((Gᵀ ⊗ₖ (Gᵀ * Φ * steeringOuter a)) * duplicationMatrix L ℂ) *ᵥ ϕ)) =
      αT • (M *ᵥ ϕ) := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [hM, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  have hα : (star αT * αT : ℂ) = ((‖αT‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hα]
  have hSc : ((1 / σrSq : ℝ) : ℂ) * ((((‖αT‖ ^ 2 : ℝ) : ℂ)) * (star (M *ᵥ ϕ) ⬝ᵥ (M *ᵥ ϕ))) =
      (((‖αT‖ ^ 2 / σrSq : ℝ) : ℂ)) * (star (M *ᵥ ϕ) ⬝ᵥ (M *ᵥ ϕ)) := by
    push_cast
    ring
  rw [hSc, star_mulVec_dotProduct_mulVec]
  dsimp [M, barQ, barP, ϕ]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_duplicationMatrix]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]

/-- Real-valued quartic representation of the radar sensing SNR (Lemma 2, Eq. (10)):
for any symmetric scattering matrix `\mathbf{\Phi}` with `\boldsymbol{\phi} =
\mathrm{vech}(\mathbf{\Phi})`,
`\mathrm{SNR}_r = \mathrm{Re}(\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi})
\boldsymbol{\phi})`. -/
theorem snrRadar_eq_quartic (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm) (a : Fin L → ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) :
    snrRadar σrSq αT G Φ a P =
      (star (vech Φ) ⬝ᵥ (barQ σrSq αT G Φ a P *ᵥ vech Φ)).re := by
  have h := congrArg Complex.re (snrRadar_ofReal_eq_quartic σrSq αT G hΦ a P)
  simpa using h

/-! ### Latent-variable quadratic surrogate objective and `\mathcal{P}_1` / `\mathcal{P}_2` -/

/-- Latent-variable quadratic surrogate objective `f(\boldsymbol{\phi}, \boldsymbol{\phi}_0)`:
`f(\boldsymbol{\phi}, \boldsymbol{\phi}_0) = \beta \mathrm{Re}(\boldsymbol{\phi}^{\mathrm{H}}
\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi}) +
(1 - \beta)\mathrm{Re}(\boldsymbol{\phi}^{\mathrm{H}}\widetilde{\mathbf{Q}}\boldsymbol{\phi}) +
2(1 - \beta)\mathrm{Re}(\mathbf{q}^{\mathrm{H}}\boldsymbol{\phi})`, where
`\mathbf{\Phi}_0 = \mathrm{vec}_{L,L}^{-1}(\mathbf{D}_L\boldsymbol{\phi}_0)`. -/
noncomputable def surrogateObj (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) : ℝ :=
  let Φ₀ : Matrix (Fin L) (Fin L) ℂ := vecInv (duplicationMatrix L ℂ *ᵥ ϕ₀)
  β * (star ϕ ⬝ᵥ (barQ σrSq αT G Φ₀ a P *ᵥ ϕ)).re +
    (1 - β) * (star ϕ ⬝ᵥ (tildeQ σcSq H G P *ᵥ ϕ)).re +
    2 * (1 - β) * (star (qVec σcSq F H G P) ⬝ᵥ ϕ).re

theorem surrogateObj_def (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) :
    surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ =
      β * (star ϕ ⬝ᵥ (barQ σrSq αT G (vecInv (duplicationMatrix L ℂ *ᵥ ϕ₀)) a P *ᵥ ϕ)).re +
        (1 - β) * (star ϕ ⬝ᵥ (tildeQ σcSq H G P *ᵥ ϕ)).re +
        2 * (1 - β) * (star (qVec σcSq F H G P) ⬝ᵥ ϕ).re := by
  rfl

/-- Quartic objective `f(\boldsymbol{\phi}) = f(\boldsymbol{\phi}, \boldsymbol{\phi})` on the
half-vectorized scattering vector `\boldsymbol{\phi}`. -/
noncomputable def quarticObj (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ : LowerTriIdx L → ℂ) : ℝ :=
  surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ

theorem quarticObj_def (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ : LowerTriIdx L → ℂ) :
    quarticObj β σcSq σrSq αT F H G a P ϕ =
      surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ := by
  rfl

/-- Under the equality constraint `\boldsymbol{\phi} = \boldsymbol{\phi}_0`, the surrogate
objective `f(\boldsymbol{\phi}, \boldsymbol{\phi}_0)` reduces to `f(\boldsymbol{\phi})`. -/
@[simp]
theorem surrogateObj_self (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ : LowerTriIdx L → ℂ) :
    surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ =
      quarticObj β σcSq σrSq αT F H G a P ϕ := by
  rfl

/-- For any symmetric scattering matrix `\mathbf{\Phi}` with `\boldsymbol{\phi} =
\mathrm{vech}(\mathbf{\Phi})`, the weighted sum ISAC objective `\mathrm{SNR}_T` equals the
surrogate objective `f(\boldsymbol{\phi}, \boldsymbol{\phi})` plus the `\mathbf{\Phi}`-independent
constant `(1 - \beta)\mathrm{Re}(\mathbf{f}^{\mathrm{H}}\widehat{\mathbf{P}}\mathbf{f})`. -/
theorem snrTotal_eq_surrogateObj_add_const (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    {Φ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    snrTotal β σcSq σrSq αT F H Φ G a P =
      surrogateObj β σcSq σrSq αT F H G a P (vech Φ) (vech Φ) +
        (1 - β) * (star F.vec ⬝ᵥ (hatP σcSq P *ᵥ F.vec)).re := by
  rw [snrTotal_def, snrRadar_eq_quartic σrSq αT G hΦ a P, snrComm_eq_quadratic σcSq F H hΦ G P,
    surrogateObj, vecInv_duplicationMatrix_mulVec_vech hΦ]
  ring

/-- Literal feasibility predicate for Problem `\mathcal{P}_1` as written in Eq. (7) (`main.tex`,
lines 134–136), combining entrywise unimodularity `\mathbf{\Phi} \in \mathbf{\Omega}_M^{L \times L}`
with unscaled unitarity `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L`. -/
@[expose] def IsFeasibleP1Literal (M : ℕ) (Φ : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  (∀ i j, Φ i j ∈ discretePhaseSet M) ∧ Φᴴ * Φ = 1 ∧ Φ.IsSymm

/-- For `L ≥ 2`, no `L × L` complex matrix with unimodular entries (`\Phi_{kl} \in \mathbf{\Omega}`)
can satisfy unscaled unitarity `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L`, because
every diagonal entry of `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi}` equals `L \neq 1`. -/
theorem not_unitary_of_unimodular_entries (hL : 2 ≤ L)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (hUnimod : ∀ i j, Φ i j ∈ unitCirclePhaseSet) :
    Φᴴ * Φ ≠ 1 := by
  intro hUnit
  let i₀ : Fin L := ⟨0, by omega⟩
  have hOne : ((Φᴴ * Φ) i₀ i₀).re = 1 := by
    rw [hUnit, Matrix.one_apply_eq, Complex.one_re]
  have hSum : (Φᴴ * Φ) i₀ i₀ = (L : ℂ) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hTerm : ∀ k : Fin L, (starRingEnd ℂ) (Φ k i₀) * Φ k i₀ = 1 := by
      intro k
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_eq_one_of_mem_unitCirclePhaseSet (hUnimod k i₀), one_pow, Complex.ofReal_one]
    simp [hTerm]
  rw [hSum, Complex.natCast_re] at hOne
  have hL_eq : L = 1 := by exact_mod_cast hOne
  omega

/-- For `L ≥ 2`, the literal Problem `\mathcal{P}_1` feasible set `IsFeasibleP1Literal M` is empty
because unscaled unitarity `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}_L` is incompatible
with unit-modulus entries `\Phi_{kl} \in \mathbf{\Omega}_M \subseteq \mathbf{\Omega}`. -/
theorem not_isFeasibleP1Literal_of_two_le (hL : 2 ≤ L) (M : ℕ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) :
    ¬ IsFeasibleP1Literal M Φ := by
  rintro ⟨hQuant, hUnit, _⟩
  exact not_unitary_of_unimodular_entries hL Φ
    (fun i j ↦ discretePhaseSet_subset_unitCirclePhaseSet M (hQuant i j)) hUnit

/-- Repaired feasibility predicate for the BD-RIS design problem `\mathcal{P}_1` (Eq. (7)):
`\mathbf{\Phi} \in \mathbf{\Omega}_M^{L \times L}`, scaled unitarity
`\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = L \mathbf{I}_L` (so `\frac{1}{\sqrt{L}}\mathbf{\Phi}`
is unitary, coinciding with `\mathbf{\Phi}^{\mathrm{H}}\mathbf{\Phi} = \mathbf{I}` when `L = 1`
and allowing complex symmetric Hadamard matrices for `L \ge 2`), and
`\mathbf{\Phi} = \mathbf{\Phi}^{\top}`. -/
@[expose] def IsFeasibleP1 (M : ℕ) (Φ : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  (∀ i j, Φ i j ∈ discretePhaseSet M) ∧
    Φᴴ * Φ = (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) ∧ Φ.IsSymm

@[simp]
theorem isFeasibleP1_iff (M : ℕ) (Φ : Matrix (Fin L) (Fin L) ℂ) :
    IsFeasibleP1 M Φ ↔
      (∀ i j, Φ i j ∈ discretePhaseSet M) ∧
        Φᴴ * Φ = (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) ∧ Φ.IsSymm :=
  Iff.rfl

/-- Repaired feasibility predicate for the auxiliary-variable reformulation `\mathcal{P}_2`
(Eqs. (15)–(17)): `\boldsymbol{\phi} = \boldsymbol{\phi}_0 = \boldsymbol{\phi}_1 =
\mathrm{vech}(\mathbf{U})`, `\mathbf{U} = \mathrm{vec}_{L,L}^{-1}(\mathbf{D}_L\boldsymbol{\phi})`,
`\mathbf{U}^{\mathrm{H}}\mathbf{U} = L \mathbf{I}_L`, `\boldsymbol{\phi}, \boldsymbol{\phi}_0 \in
\mathbf{\Omega}^{L(L+1)/2}`, and `\boldsymbol{\phi}_1 \in \mathbf{\Omega}_M^{L(L+1)/2}`. -/
@[expose] def IsFeasibleP2 (M : ℕ) (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ)
    (U : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  ϕ = ϕ₀ ∧ ϕ₀ = ϕ₁ ∧ ϕ₁ = vech U ∧ U = vecInv (duplicationMatrix L ℂ *ᵥ ϕ) ∧
    Uᴴ * U = (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) ∧
    IsUnimodularVec ϕ ∧ IsUnimodularVec ϕ₀ ∧ IsQuantizedVec M ϕ₁

/-- Every `\mathcal{P}_1`-feasible scattering matrix `\mathbf{\Phi}` induces a
`\mathcal{P}_2`-feasible tuple `(\mathrm{vech}(\mathbf{\Phi}), \mathrm{vech}(\mathbf{\Phi}),
\mathrm{vech}(\mathbf{\Phi}), \mathbf{\Phi})`. -/
theorem IsFeasibleP1.toIsFeasibleP2 {M : ℕ} {Φ : Matrix (Fin L) (Fin L) ℂ}
    (h : IsFeasibleP1 M Φ) :
    IsFeasibleP2 M (vech Φ) (vech Φ) (vech Φ) Φ := by
  rcases h with ⟨hQuant, hUnit, hSymm⟩
  have hQVec : IsQuantizedVec M (vech Φ) := fun q ↦ by
    rw [vech_apply]
    exact hQuant q.1.2 q.1.1
  refine ⟨rfl, rfl, rfl, (vecInv_duplicationMatrix_mulVec_vech hSymm).symm, hUnit,
    hQVec.isUnimodularVec, hQVec.isUnimodularVec, hQVec⟩

/-- Every `\mathcal{P}_2`-feasible tuple `(\boldsymbol{\phi}, \boldsymbol{\phi}_0,
\boldsymbol{\phi}_1, \mathbf{U})` yields a `\mathcal{P}_1`-feasible scattering matrix
`\mathbf{U} = \mathrm{vec}_{L,L}^{-1}(\mathbf{D}_L\boldsymbol{\phi})` on which
`\mathrm{SNR}_T(\mathbf{U}) = f(\boldsymbol{\phi}, \boldsymbol{\phi}_0) +
(1 - \beta)\mathrm{Re}(\mathbf{f}^{\mathrm{H}}\widehat{\mathbf{P}}\mathbf{f})`. -/
theorem IsFeasibleP2.toIsFeasibleP1 {M : ℕ} {ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ}
    {U : Matrix (Fin L) (Fin L) ℂ} (h : IsFeasibleP2 M ϕ ϕ₀ ϕ₁ U) :
    IsFeasibleP1 M U ∧
      ∀ (β σcSq σrSq : ℝ) (αT : ℂ) (F : Matrix (Fin K) (Fin N) ℂ)
        (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
        (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ),
        snrTotal β σcSq σrSq αT F H U G a P =
          surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
            (1 - β) * (star F.vec ⬝ᵥ (hatP σcSq P *ᵥ F.vec)).re := by
  rcases h with ⟨h0, h1, h2, hU, hUnit, _, _, hQ1⟩
  have hUSymm : U.IsSymm := by
    rw [hU]
    exact isSymm_vecInv_duplicationMatrix_mulVec ϕ
  have hvechU : vech U = ϕ := by
    rw [← h2, ← h1, ← h0]
  have hϕ0 : ϕ₀ = ϕ := h0.symm
  refine ⟨⟨?_, hUnit, hUSymm⟩, ?_⟩
  · intro i j
    have hEntry : U i j = vech U (symmPair (j, i)) := by
      rw [vech_symmPair_of_isSymm hUSymm]
      rfl
    rw [hEntry, hvechU, h0, h1]
    exact hQ1 (symmPair (j, i))
  · intro β σcSq σrSq αT F H G a P
    rw [snrTotal_eq_surrogateObj_add_const β σcSq σrSq αT F H hUSymm G a P, hvechU, hϕ0]

/-- Global optimality predicate for Problem `\mathcal{P}_1` (Eq. (7)). -/
@[expose] def IsOptimalP1 (M : ℕ) (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  IsFeasibleP1 M Φ ∧
    ∀ Φ', IsFeasibleP1 M Φ' →
      snrTotal β σcSq σrSq αT F H Φ' G a P ≤ snrTotal β σcSq σrSq αT F H Φ G a P

/-- Global optimality predicate for Problem `\mathcal{P}_2` (Eqs. (15)–(17)). -/
@[expose] def IsOptimalP2 (M : ℕ) (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  IsFeasibleP2 M ϕ ϕ₀ ϕ₁ U ∧
    ∀ ϕ' ϕ₀' ϕ₁' U', IsFeasibleP2 M ϕ' ϕ₀' ϕ₁' U' →
      surrogateObj β σcSq σrSq αT F H G a P ϕ' ϕ₀' ≤
        surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀

/-- Equivalence between Problem `\mathcal{P}_1` and Problem `\mathcal{P}_2`: `\mathbf{\Phi}` is an
optimal solution of `\mathcal{P}_1` if and only if `(\mathrm{vech}(\mathbf{\Phi}),
\mathrm{vech}(\mathbf{\Phi}), \mathrm{vech}(\mathbf{\Phi}), \mathbf{\Phi})` is an optimal solution
of `\mathcal{P}_2`. -/
theorem isOptimalP1_iff_isOptimalP2 (M : ℕ) (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) :
    IsOptimalP1 M β σcSq σrSq αT F H G a P Φ ↔
      IsOptimalP2 M β σcSq σrSq αT F H G a P (vech Φ) (vech Φ) (vech Φ) Φ := by
  constructor
  · rintro ⟨hFeas, hOpt⟩
    refine ⟨hFeas.toIsFeasibleP2, ?_⟩
    intro ϕ' ϕ₀' ϕ₁' U' hFeas'
    obtain ⟨hFeasU', hEq'⟩ := hFeas'.toIsFeasibleP1
    have hBound := hOpt U' hFeasU'
    rw [hEq' β σcSq σrSq αT F H G a P,
      snrTotal_eq_surrogateObj_add_const β σcSq σrSq αT F H hFeas.2.2 G a P] at hBound
    linarith
  · rintro ⟨hFeas2, hOpt2⟩
    obtain ⟨hFeas1, hEq⟩ := hFeas2.toIsFeasibleP1
    refine ⟨hFeas1, ?_⟩
    intro Φ' hFeas1'
    have hBound := hOpt2 (vech Φ') (vech Φ') (vech Φ') Φ' hFeas1'.toIsFeasibleP2
    rw [hEq β σcSq σrSq αT F H G a P,
      snrTotal_eq_surrogateObj_add_const β σcSq σrSq αT F H hFeas1'.2.2 G a P]
    linarith

/-- Any BD-RIS scattering matrix maximizing `\mathrm{SNR}_T` over `IsBDRISScattering` achieves at
least the weighted sum SNR of every conventional diagonal RIS (`IsDRISScattering`) with the same
number of reflecting elements (Remark 2 and Section V, Fig. 2b). -/
theorem snrTotal_dRIS_le_of_isBDRISOptimal (β σcSq σrSq : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    {Φ_BD Φ_D : Matrix (Fin L) (Fin L) ℂ}
    (hOpt : ∀ Φ', IsBDRISScattering Φ' →
      snrTotal β σcSq σrSq αT F H Φ' G a P ≤ snrTotal β σcSq σrSq αT F H Φ_BD G a P)
    (hD : IsDRISScattering Φ_D) :
    snrTotal β σcSq σrSq αT F H Φ_D G a P ≤ snrTotal β σcSq σrSq αT F H Φ_BD G a P :=
  hOpt Φ_D hD.isBDRISScattering

end QuadraticQuartic

end Papers.arxiv_2402_14157
