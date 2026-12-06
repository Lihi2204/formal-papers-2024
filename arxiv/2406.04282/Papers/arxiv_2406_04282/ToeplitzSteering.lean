module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Böck, Michael Baur, Nurettin
   Turan, Dominik Semmler, Wolfgang Utschick, "A Statistical Characterization of Wireless
   Channels Conditioned on Side Information", arXiv:2406.04282 (v1),
   https://arxiv.org/abs/2406.04282v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.CaratheodoryToeplitz
public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# One-Dimensional Toeplitz Covariance Matrices and MIMO-OFDM Steering Vectors

This module formalizes the one-dimensional Toeplitz covariance matrix cone
$\mathcal{C}_{\mathcal{T}}^{(F)}$ and the frequency, temporal, receive-ULA, and transmit-ULA
steering vectors from Section II-A (, equations
–) of Benedikt Böck, Michael Baur, Nurettin Turan, Dominik
Semmler, and Wolfgang Utschick, *A Statistical Characterization of Wireless Channels Conditioned on
Side Information* (`arXiv:2406.04282v1`):

- Finite Toeplitz matrices (`Matrix.IsToeplitz` and `Matrix.toeplitz` from
  `PaperLib.Analysis.Toeplitz.Basic`, bridged to `TauCeti.toeplitzMatrix`) and $F \times F$
  Toeplitz-structured positive-semidefinite covariance matrices $\mathcal{C}_{\mathcal{T}}^{(F)}$
  (`IsToeplitzCovMatrix`, `toeplitzCovSet`).
- Rank-one complex outer products $\bm{u}\bm{v}^{\mathrm{H}}$ (`vecOuter`) and their Hermitian
  positive-semidefinite structure (`isHermitian_vecOuter_self`, `posSemidef_vecOuter_self`).
- Equidistant frequency, temporal, receive-ULA, and transmit-ULA steering vectors
  (`ulaSteeringVec`, `freqSteeringVec`, `timeSteeringVec`, `rxSteeringVec`, `txSteeringVec`)
  corresponding to equations –, together with proofs that every
  rank-one steering outer product $\bm{a}_{(\cdot)}(\cdot)\bm{a}_{(\cdot)}(\cdot)^{\mathrm{H}}$ is
  a Hermitian positive-semidefinite Toeplitz covariance matrix in $\mathcal{C}_{\mathcal{T}}^{(F)}$.

## Main declarations

- `Papers.arxiv_2406_04282.toeplitzMatrix_eq_toeplitz`,
  `Papers.arxiv_2406_04282.isToeplitz_toeplitzMatrix`,
  `Papers.arxiv_2406_04282.IsToeplitzCovMatrix`, `Papers.arxiv_2406_04282.toeplitzCovSet`
- `Papers.arxiv_2406_04282.vecOuter`, `Papers.arxiv_2406_04282.ulaSteeringVec`,
  `Papers.arxiv_2406_04282.freqSteeringVec`, `Papers.arxiv_2406_04282.timeSteeringVec`,
  `Papers.arxiv_2406_04282.rxSteeringVec`, `Papers.arxiv_2406_04282.txSteeringVec`
- `Papers.arxiv_2406_04282.vecOuter_ulaSteeringVec_self`,
  `Papers.arxiv_2406_04282.isToeplitzCovMatrix_vecOuter_freqSteeringVec_self`,
  `Papers.arxiv_2406_04282.isToeplitzCovMatrix_vecOuter_timeSteeringVec_self`,
  `Papers.arxiv_2406_04282.isToeplitzCovMatrix_vecOuter_rxSteeringVec_self`,
  `Papers.arxiv_2406_04282.isToeplitzCovMatrix_vecOuter_txSteeringVec_self`

## Source correspondence

-  (`letter_arxiv.tex:146-187`):
  -  (`letter_arxiv.tex:177-178`): `freqSteeringVec`,
    `vecOuter_freqSteeringVec_self`, `isToeplitzCovMatrix_vecOuter_freqSteeringVec_self`.
  -  (`letter_arxiv.tex:179-180`): `timeSteeringVec`,
    `vecOuter_timeSteeringVec_self`, `isToeplitzCovMatrix_vecOuter_timeSteeringVec_self`.
  -  (`letter_arxiv.tex:181-182`): `rxSteeringVec`,
    `vecOuter_rxSteeringVec_self`, `isToeplitzCovMatrix_vecOuter_rxSteeringVec_self`.
  -  (`letter_arxiv.tex:183-184`): `txSteeringVec`,
    `vecOuter_txSteeringVec_self`, `isToeplitzCovMatrix_vecOuter_txSteeringVec_self`.
  -  (`letter_arxiv.tex:214`) &
    (`letter_arxiv.tex:290-292`): `Matrix.IsToeplitz`, `IsToeplitzCovMatrix`, `toeplitzCovSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_04282

open Complex ComplexConjugate Finset Matrix
open scoped ComplexOrder Matrix

/-! ### 1. One-Dimensional Toeplitz Matrices and Toeplitz Covariance Matrices -/

section OneDimToeplitz

/-- `TauCeti.toeplitzMatrix F φ` coincides definitionally with `Matrix.toeplitz F φ` from
`PaperLib.Analysis.Toeplitz.Basic`. -/
theorem toeplitzMatrix_eq_toeplitz {R : Type*} (F : ℕ) (φ : ℤ → R) :
    TauCeti.toeplitzMatrix F φ = Matrix.toeplitz F φ := by
  ext i j
  simp [TauCeti.toeplitzMatrix_apply]

/-- Every `TauCeti.toeplitzMatrix F φ` satisfies canonical `Matrix.IsToeplitz`. -/
theorem isToeplitz_toeplitzMatrix {R : Type*} (F : ℕ) (φ : ℤ → R) :
    (TauCeti.toeplitzMatrix F φ).IsToeplitz := by
  rw [toeplitzMatrix_eq_toeplitz]
  exact Matrix.isToeplitz_toeplitz F φ

/-- Every `Matrix.IsToeplitz` matrix has constant diagonal entries. -/
theorem isToeplitz_diag_eq {R : Type*} {F : ℕ} {M : Matrix (Fin F) (Fin F) R}
    (hM : M.IsToeplitz) (i j : Fin F) : M i i = M j j :=
  hM i i j j (by simp)

/-- An $F \times F$ complex matrix $C$ is a Toeplitz-structured covariance matrix
($C \in \mathcal{C}_{\mathcal{T}}^{(F)}$) if $C$ is both canonical `Matrix.IsToeplitz` and
positive semidefinite. -/
def IsToeplitzCovMatrix {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) : Prop :=
  C.IsToeplitz ∧ C.PosSemidef

/-- Definitional expansion of `IsToeplitzCovMatrix`. -/
theorem isToeplitzCovMatrix_def {F : ℕ} (C : Matrix (Fin F) (Fin F) ℂ) :
    IsToeplitzCovMatrix C = (C.IsToeplitz ∧ C.PosSemidef) := rfl

/-- Unfolding characterization of `IsToeplitzCovMatrix`. -/
@[grind =]
theorem isToeplitzCovMatrix_iff {F : ℕ} {C : Matrix (Fin F) (Fin F) ℂ} :
    IsToeplitzCovMatrix C ↔ C.IsToeplitz ∧ C.PosSemidef := .rfl

/-- The set $\mathcal{C}_{\mathcal{T}}^{(F)}$ of $F \times F$ Toeplitz-structured complex covariance
matrices from Theorem 1. -/
def toeplitzCovSet (F : ℕ) : Set (Matrix (Fin F) (Fin F) ℂ) :=
  {C | IsToeplitzCovMatrix C}

/-- Definitional expansion of `toeplitzCovSet`. -/
theorem toeplitzCovSet_def (F : ℕ) :
    toeplitzCovSet F = {C | IsToeplitzCovMatrix C} := rfl

/-- Membership characterization for `toeplitzCovSet`. -/
@[simp, grind =]
theorem mem_toeplitzCovSet_iff {F : ℕ} {C : Matrix (Fin F) (Fin F) ℂ} :
    C ∈ toeplitzCovSet F ↔ IsToeplitzCovMatrix C := .rfl

/-- Every Toeplitz covariance matrix is Hermitian. -/
theorem IsToeplitzCovMatrix.isHermitian {F : ℕ} {C : Matrix (Fin F) (Fin F) ℂ}
    (hC : IsToeplitzCovMatrix C) : C.IsHermitian := hC.2.isHermitian

/-- The zero $F \times F$ matrix is a Toeplitz covariance matrix. -/
@[simp]
theorem isToeplitzCovMatrix_zero (F : ℕ) :
    IsToeplitzCovMatrix (0 : Matrix (Fin F) (Fin F) ℂ) :=
  ⟨Matrix.isToeplitz_zero, Matrix.PosSemidef.zero⟩

/-- The sum of two $F \times F$ Toeplitz covariance matrices is a Toeplitz covariance matrix. -/
theorem IsToeplitzCovMatrix.add {F : ℕ} {C₁ C₂ : Matrix (Fin F) (Fin F) ℂ}
    (h₁ : IsToeplitzCovMatrix C₁) (h₂ : IsToeplitzCovMatrix C₂) :
    IsToeplitzCovMatrix (C₁ + C₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- Nonnegative real scalar multiplication preserves `IsToeplitzCovMatrix`. -/
theorem IsToeplitzCovMatrix.smul_real {F : ℕ} {C : Matrix (Fin F) (Fin F) ℂ}
    {c : ℝ} (hc : 0 ≤ c) (hC : IsToeplitzCovMatrix C) :
    IsToeplitzCovMatrix (c • C) :=
  ⟨hC.1.smul c, hC.2.smul hc⟩

end OneDimToeplitz

/-! ### 2. Rank-One Vector Outer Products and Equidistant / ULA Steering Vectors -/

section SteeringVectors

/-- Rank-one complex outer product $\bm{u}\bm{v}^{\mathrm{H}}$ of vectors
$u : \alpha \to \mathbb{C}$ and $v : \beta \to \mathbb{C}$, with $(i, j)$-entry
$u_i \overline{v_j}$. -/
def vecOuter {α β : Type*} (u : α → ℂ) (v : β → ℂ) : Matrix α β ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

/-- Definitional expansion of `vecOuter`. -/
theorem vecOuter_def {α β : Type*} (u : α → ℂ) (v : β → ℂ) :
    vecOuter u v = Matrix.of fun i j ↦ u i * star (v j) := rfl

/-- Entrywise evaluation of `vecOuter`. -/
@[simp, grind =]
theorem vecOuter_apply {α β : Type*} (u : α → ℂ) (v : β → ℂ) (i : α) (j : β) :
    vecOuter u v i j = u i * star (v j) := rfl

/-- The outer product with the zero vector on the left is zero. -/
@[simp]
theorem vecOuter_zero_left {α β : Type*} (v : β → ℂ) :
    vecOuter (0 : α → ℂ) v = 0 := by ext; simp

/-- The outer product with the zero vector on the right is zero. -/
@[simp]
theorem vecOuter_zero_right {α β : Type*} (u : α → ℂ) :
    vecOuter u (0 : β → ℂ) = 0 := by ext; simp

/-- Left linearity of `vecOuter` over finite sums. -/
theorem vecOuter_sum_left {α β ι : Type*} (s : Finset ι) (u : ι → α → ℂ) (v : β → ℂ) :
    vecOuter (∑ l ∈ s, u l) v = ∑ l ∈ s, vecOuter (u l) v := by
  ext i j
  simp [Finset.sum_apply, Finset.sum_mul, Matrix.sum_apply]

/-- Right conjugate-linearity of `vecOuter` over finite sums. -/
theorem vecOuter_sum_right {α β ι : Type*} (s : Finset ι) (u : α → ℂ) (v : ι → β → ℂ) :
    vecOuter u (∑ l ∈ s, v l) = ∑ l ∈ s, vecOuter u (v l) := by
  ext i j
  simp [Finset.sum_apply, Finset.mul_sum, Matrix.sum_apply]

/-- Scalar extraction in the left and right arguments of `vecOuter`. -/
theorem vecOuter_smul_smul {α β : Type*} (c₁ c₂ : ℂ) (u : α → ℂ) (v : β → ℂ) :
    vecOuter (c₁ • u) (c₂ • v) = (c₁ * star c₂) • vecOuter u v := by
  ext i j
  simp only [vecOuter_apply, Pi.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply]
  ring

/-- Conjugate transpose of `vecOuter u v` is `vecOuter v u`. -/
@[simp]
theorem conjTranspose_vecOuter {α β : Type*} (u : α → ℂ) (v : β → ℂ) :
    (vecOuter u v)ᴴ = vecOuter v u := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- For any vector $u : \alpha \to \mathbb{C}$, the self-outer-product $\bm{u}\bm{u}^{\mathrm{H}}$
is Hermitian. -/
theorem isHermitian_vecOuter_self {α : Type*} (u : α → ℂ) :
    (vecOuter u u).IsHermitian :=
  conjTranspose_vecOuter u u

/-- For any vector $u : \alpha \to \mathbb{C}$ on a finite index type $\alpha$, the rank-one
self-outer-product $\bm{u}\bm{u}^{\mathrm{H}}$ is positive semidefinite. -/
theorem posSemidef_vecOuter_self {α : Type*} [Finite α] (u : α → ℂ) :
    (vecOuter u u).PosSemidef := by
  have hcol : vecOuter u u = Matrix.replicateCol (Fin 1) u * (Matrix.replicateCol (Fin 1) u)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.replicateCol_apply]
  rw [hcol]
  exact Matrix.posSemidef_self_mul_conjTranspose (Matrix.replicateCol (Fin 1) u)

/-- Generic equidistant / uniform linear array (ULA) steering vector of dimension $M$ at normalized
angular frequency $\omega \in \mathbb{R}$, with $m$-th entry $\mathrm{e}^{-j m \omega}$. -/
noncomputable def ulaSteeringVec (M : ℕ) (ω : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ))

/-- Definitional expansion of `ulaSteeringVec`. -/
theorem ulaSteeringVec_def (M : ℕ) (ω : ℝ) :
    ulaSteeringVec M ω = fun m : Fin M ↦ Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := rfl

/-- Evaluation of `ulaSteeringVec M ω` at index $m$. -/
@[simp, grind =]
theorem ulaSteeringVec_apply (M : ℕ) (ω : ℝ) (m : Fin M) :
    ulaSteeringVec M ω m = Complex.exp (-Complex.I * (m : ℂ) * (ω : ℂ)) := rfl

/-- Every coordinate of `ulaSteeringVec M ω` has unit complex modulus. -/
theorem norm_ulaSteeringVec_apply (M : ℕ) (ω : ℝ) (m : Fin M) :
    ‖ulaSteeringVec M ω m‖ = 1 := by
  rw [ulaSteeringVec_apply,
    show -Complex.I * (m : ℂ) * (ω : ℂ) = ((-(m : ℝ) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The self-outer-product $\bm{a}(\omega)\bm{a}(\omega)^{\mathrm{H}}$ of any equidistant steering
vector `ulaSteeringVec M ω` equals the $M \times M$ Toeplitz matrix
`TauCeti.toeplitzMatrix M (fun k : ℤ ↦ Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ)))`. -/
theorem vecOuter_ulaSteeringVec_self (M : ℕ) (ω : ℝ) :
    vecOuter (ulaSteeringVec M ω) (ulaSteeringVec M ω) =
      TauCeti.toeplitzMatrix M (fun k : ℤ ↦ Complex.exp (-Complex.I * (k : ℂ) * (ω : ℂ))) := by
  ext i j
  simp only [vecOuter_apply, ulaSteeringVec_apply, TauCeti.toeplitzMatrix_apply,
    RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal,
    Int.cast_sub, Int.cast_natCast]
  ring

/-- The self-outer-product $\bm{a}(\omega)\bm{a}(\omega)^{\mathrm{H}}$ of any equidistant steering
vector is an $M \times M$ Toeplitz-structured covariance matrix in
$\mathcal{C}_{\mathcal{T}}^{(M)}$. -/
theorem isToeplitzCovMatrix_vecOuter_ulaSteeringVec_self (M : ℕ) (ω : ℝ) :
    IsToeplitzCovMatrix (vecOuter (ulaSteeringVec M ω) (ulaSteeringVec M ω)) := by
  refine ⟨?_, posSemidef_vecOuter_self _⟩
  rw [vecOuter_ulaSteeringVec_self]
  exact isToeplitz_toeplitzMatrix M _

/-- Frequency-domain steering vector $\bm{a}_f(\tau_\ell) \in \mathbb{C}^{M_{\mathrm{SC}}}$ from
equation  (`letter_arxiv.tex:177-178`), with $m$-th entry
$\mathrm{e}^{-j 2\pi \Delta f m \tau_\ell}$. -/
noncomputable def freqSteeringVec (M_SC : ℕ) (Δf τ : ℝ) : Fin M_SC → ℂ :=
  ulaSteeringVec M_SC (2 * Real.pi * Δf * τ)

/-- Definitional expansion of `freqSteeringVec`. -/
theorem freqSteeringVec_def (M_SC : ℕ) (Δf τ : ℝ) :
    freqSteeringVec M_SC Δf τ = ulaSteeringVec M_SC (2 * Real.pi * Δf * τ) := rfl

/-- Entrywise formula for `freqSteeringVec` matching . -/
@[simp, grind =]
theorem freqSteeringVec_apply (M_SC : ℕ) (Δf τ : ℝ) (m : Fin M_SC) :
    freqSteeringVec M_SC Δf τ m =
      Complex.exp (-Complex.I * (m : ℂ) * ((2 * Real.pi * Δf * τ : ℝ) : ℂ)) := rfl

/-- Explicit Toeplitz matrix identity for $\bm{a}_f(\tau)\bm{a}_f(\tau)^{\mathrm{H}}$. -/
theorem vecOuter_freqSteeringVec_self (M_SC : ℕ) (Δf τ : ℝ) :
    vecOuter (freqSteeringVec M_SC Δf τ) (freqSteeringVec M_SC Δf τ) =
      TauCeti.toeplitzMatrix M_SC
        (fun k : ℤ ↦ Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi * Δf * τ : ℝ) : ℂ))) :=
  vecOuter_ulaSteeringVec_self M_SC (2 * Real.pi * Δf * τ)

/-- The frequency-domain steering outer product $\bm{a}_f(\tau)\bm{a}_f(\tau)^{\mathrm{H}}$ is a
Toeplitz covariance matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})}$. -/
theorem isToeplitzCovMatrix_vecOuter_freqSteeringVec_self (M_SC : ℕ) (Δf τ : ℝ) :
    IsToeplitzCovMatrix (vecOuter (freqSteeringVec M_SC Δf τ) (freqSteeringVec M_SC Δf τ)) :=
  isToeplitzCovMatrix_vecOuter_ulaSteeringVec_self M_SC (2 * Real.pi * Δf * τ)

/-- Time-domain (Doppler) steering vector $\bm{a}_t(\nu_\ell) \in \mathbb{C}^{M_{\mathrm{SN}}}$ from
equation  (`letter_arxiv.tex:179-180`), with $m$-th entry
$\mathrm{e}^{-j 2\pi \Delta T m \nu_\ell}$. -/
noncomputable def timeSteeringVec (M_SN : ℕ) (ΔT ν : ℝ) : Fin M_SN → ℂ :=
  ulaSteeringVec M_SN (2 * Real.pi * ΔT * ν)

/-- Definitional expansion of `timeSteeringVec`. -/
theorem timeSteeringVec_def (M_SN : ℕ) (ΔT ν : ℝ) :
    timeSteeringVec M_SN ΔT ν = ulaSteeringVec M_SN (2 * Real.pi * ΔT * ν) := rfl

/-- Entrywise formula for `timeSteeringVec` matching . -/
@[simp, grind =]
theorem timeSteeringVec_apply (M_SN : ℕ) (ΔT ν : ℝ) (m : Fin M_SN) :
    timeSteeringVec M_SN ΔT ν m =
      Complex.exp (-Complex.I * (m : ℂ) * ((2 * Real.pi * ΔT * ν : ℝ) : ℂ)) := rfl

/-- Explicit Toeplitz matrix identity for $\bm{a}_t(\nu)\bm{a}_t(\nu)^{\mathrm{H}}$. -/
theorem vecOuter_timeSteeringVec_self (M_SN : ℕ) (ΔT ν : ℝ) :
    vecOuter (timeSteeringVec M_SN ΔT ν) (timeSteeringVec M_SN ΔT ν) =
      TauCeti.toeplitzMatrix M_SN
        (fun k : ℤ ↦ Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi * ΔT * ν : ℝ) : ℂ))) :=
  vecOuter_ulaSteeringVec_self M_SN (2 * Real.pi * ΔT * ν)

/-- The time-domain steering outer product $\bm{a}_t(\nu)\bm{a}_t(\nu)^{\mathrm{H}}$ is a Toeplitz
covariance matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})}$. -/
theorem isToeplitzCovMatrix_vecOuter_timeSteeringVec_self (M_SN : ℕ) (ΔT ν : ℝ) :
    IsToeplitzCovMatrix (vecOuter (timeSteeringVec M_SN ΔT ν) (timeSteeringVec M_SN ΔT ν)) :=
  isToeplitzCovMatrix_vecOuter_ulaSteeringVec_self M_SN (2 * Real.pi * ΔT * ν)

/-- Spatial receive-ULA steering vector $\bm{a}_{\mathrm{R}}(\theta_{\ell}^{(\mathrm{R})}) \in
\mathbb{C}^{M_{\mathrm{R}}}$ from equation  (`letter_arxiv.tex:181-182`), with
$m$-th entry $\mathrm{e}^{-j \pi m \sin(\theta_{\ell}^{(\mathrm{R})})}$. -/
noncomputable def rxSteeringVec (M_R : ℕ) (θ_R : ℝ) : Fin M_R → ℂ :=
  ulaSteeringVec M_R (Real.pi * Real.sin θ_R)

/-- Definitional expansion of `rxSteeringVec`. -/
theorem rxSteeringVec_def (M_R : ℕ) (θ_R : ℝ) :
    rxSteeringVec M_R θ_R = ulaSteeringVec M_R (Real.pi * Real.sin θ_R) := rfl

/-- Entrywise formula for `rxSteeringVec` matching . -/
@[simp, grind =]
theorem rxSteeringVec_apply (M_R : ℕ) (θ_R : ℝ) (m : Fin M_R) :
    rxSteeringVec M_R θ_R m =
      Complex.exp (-Complex.I * (m : ℂ) * ((Real.pi * Real.sin θ_R : ℝ) : ℂ)) := rfl

/-- Explicit Toeplitz matrix identity for
$\bm{a}_{\mathrm{R}}(\theta_{\mathrm{R}})\bm{a}_{\mathrm{R}}(\theta_{\mathrm{R}})^{\mathrm{H}}$. -/
theorem vecOuter_rxSteeringVec_self (M_R : ℕ) (θ_R : ℝ) :
    vecOuter (rxSteeringVec M_R θ_R) (rxSteeringVec M_R θ_R) =
      TauCeti.toeplitzMatrix M_R
        (fun k : ℤ ↦ Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi * Real.sin θ_R : ℝ) : ℂ))) :=
  vecOuter_ulaSteeringVec_self M_R (Real.pi * Real.sin θ_R)

/-- The receive-domain steering outer product
$\bm{a}_{\mathrm{R}}(\theta_{\mathrm{R}})\bm{a}_{\mathrm{R}}(\theta_{\mathrm{R}})^{\mathrm{H}}$ is
a Toeplitz covariance matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})}$. -/
theorem isToeplitzCovMatrix_vecOuter_rxSteeringVec_self (M_R : ℕ) (θ_R : ℝ) :
    IsToeplitzCovMatrix (vecOuter (rxSteeringVec M_R θ_R) (rxSteeringVec M_R θ_R)) :=
  isToeplitzCovMatrix_vecOuter_ulaSteeringVec_self M_R (Real.pi * Real.sin θ_R)

/-- Spatial transmit-ULA steering vector $\bm{a}_{\mathrm{T}}(\theta_{\ell}^{(\mathrm{T})}) \in
\mathbb{C}^{M_{\mathrm{T}}}$ from equation  (`letter_arxiv.tex:183-184`), with
$m$-th entry $\mathrm{e}^{-j \pi m \sin(\theta_{\ell}^{(\mathrm{T})})}$. -/
noncomputable def txSteeringVec (M_T : ℕ) (θ_T : ℝ) : Fin M_T → ℂ :=
  ulaSteeringVec M_T (Real.pi * Real.sin θ_T)

/-- Definitional expansion of `txSteeringVec`. -/
theorem txSteeringVec_def (M_T : ℕ) (θ_T : ℝ) :
    txSteeringVec M_T θ_T = ulaSteeringVec M_T (Real.pi * Real.sin θ_T) := rfl

/-- Entrywise formula for `txSteeringVec` matching . -/
@[simp, grind =]
theorem txSteeringVec_apply (M_T : ℕ) (θ_T : ℝ) (m : Fin M_T) :
    txSteeringVec M_T θ_T m =
      Complex.exp (-Complex.I * (m : ℂ) * ((Real.pi * Real.sin θ_T : ℝ) : ℂ)) := rfl

/-- Explicit Toeplitz matrix identity for
$\bm{a}_{\mathrm{T}}(\theta_{\mathrm{T}})\bm{a}_{\mathrm{T}}(\theta_{\mathrm{T}})^{\mathrm{H}}$. -/
theorem vecOuter_txSteeringVec_self (M_T : ℕ) (θ_T : ℝ) :
    vecOuter (txSteeringVec M_T θ_T) (txSteeringVec M_T θ_T) =
      TauCeti.toeplitzMatrix M_T
        (fun k : ℤ ↦ Complex.exp (-Complex.I * (k : ℂ) * ((Real.pi * Real.sin θ_T : ℝ) : ℂ))) :=
  vecOuter_ulaSteeringVec_self M_T (Real.pi * Real.sin θ_T)

/-- The transmit-domain steering outer product
$\bm{a}_{\mathrm{T}}(\theta_{\mathrm{T}})\bm{a}_{\mathrm{T}}(\theta_{\mathrm{T}})^{\mathrm{H}}$ is
a Toeplitz covariance matrix in $\mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$. -/
theorem isToeplitzCovMatrix_vecOuter_txSteeringVec_self (M_T : ℕ) (θ_T : ℝ) :
    IsToeplitzCovMatrix (vecOuter (txSteeringVec M_T θ_T) (txSteeringVec M_T θ_T)) :=
  isToeplitzCovMatrix_vecOuter_ulaSteeringVec_self M_T (Real.pi * Real.sin θ_T)

end SteeringVectors

end Papers.arxiv_2406_04282
