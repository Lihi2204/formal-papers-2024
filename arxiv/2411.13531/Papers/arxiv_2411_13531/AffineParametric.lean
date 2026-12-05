module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2411_13531.SparseTriadic

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Affine Parametric Dependence and Online Operator Reconstruction

Formalization of Section 3.3 (`\S 3.3`) of Frame and Towne (arXiv:2411.13531, 2025-10-30):

1. **Affine operator splitting & residual matrices (§3.3)**: `Papers.arxiv_2411_13531.affineLinOp`
for
   $A(\mu) = \sum_{j=1}^{M_\mu} \zeta_j(\mu) A_j$, `Papers.arxiv_2411_13531.affineResidualG` for
   $G_{kj} = (\delta_{1j} i \omega_k I - A_j) \hat{Q}_k$, and
   `Papers.arxiv_2411_13531.sum_smul_affineResidualG_eq_resolventResidualData` under the
   normalization
   $\zeta_1(\mu) = 1$.
2. **Precomputed $N_x$-independent offline matrices (§3.3)**:
`Papers.arxiv_2411_13531.affineGramG`
   ($G^G_{kij}$), `Papers.arxiv_2411_13531.affineBG` ($B^G_{kj}$),
   `Papers.arxiv_2411_13531.affineUG` ($U^G_{kj}$),
   `Papers.arxiv_2411_13531.affineTriadicBG` ($b^G_{kjlmn}$), and
   `Papers.arxiv_2411_13531.affineGalerkinA` ($\tilde{A}_{kj}$),
   together with reduced-dimension online combinations (`Papers.arxiv_2411_13531.affineGramSum`,
   `Papers.arxiv_2411_13531.affineMatComb`,
   `Papers.arxiv_2411_13531.affineVecComb`).
3. **Exact online ROM component reconstruction (§3.3)**: general complex-scalar formulas
   (conjugating $\zeta_j(\mu)$ in $G_k^* W \cdot$) for all eight parameter-dependent operators
   ($G_k^* W G_k$, $E_k$, $J_k$, $N_k$, $M_k$, $n_{klmn}$, $m_{klmn}$, $\tilde{A}_k$, and $H_k$ via
   $\tilde{A}_k$), plus the real-parameter theorem
   `Papers.arxiv_2411_13531.affine_rom_reconstruct_real` matching
   `\eqref{eq:affine:ROMComps}` verbatim.
4. **Nontrivial `Fin 2` witnesses**:
`Papers.arxiv_2411_13531.affineParametric_joint_witness_fin_two` (with real and
   complex parameters, demonstrating complex conjugation sharpness) and
   `Papers.arxiv_2411_13531.affineResidualG_ne_of_zeta0_ne_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Section `\label{sec:nonlinear:parameter}` (lines 558–631):
  - Eq. (3.11) / line 561 (`Papers.arxiv_2411_13531.affineLinOp`).
  - Line 568 (`Papers.arxiv_2411_13531.affineResidualG`,
    `Papers.arxiv_2411_13531.sum_smul_affineResidualG_eq_resolventResidualData`).
  - Precomputed quantities, lines 574–591 (`Papers.arxiv_2411_13531.affineGramG`,
    `Papers.arxiv_2411_13531.affineBG`, `Papers.arxiv_2411_13531.affineUG`,
    `Papers.arxiv_2411_13531.affineTriadicBG`, `Papers.arxiv_2411_13531.affineGalerkinA`).
  - `\eqref{eq:affine:ROMComps}` and $(G_k^* W G_k)^{-1}$, lines 595–630
    (`Papers.arxiv_2411_13531.ssopE_affine_reconstruct`,
    `Papers.arxiv_2411_13531.ssopJ_affine_reconstruct`,
    `Papers.arxiv_2411_13531.ssopDeimN_affine_reconstruct`,
    `Papers.arxiv_2411_13531.ssopDeimM_affine_reconstruct`,
    `Papers.arxiv_2411_13531.triadicVecN_affine_reconstruct`,
    `Papers.arxiv_2411_13531.triadicVecM_affine_reconstruct`,
    `Papers.arxiv_2411_13531.ssopGalerkinA_affine_reconstruct`,
    `Papers.arxiv_2411_13531.ssopH_affine_reconstruct`,
    `Papers.arxiv_2411_13531.affine_rom_reconstruct_complex`,
    `Papers.arxiv_2411_13531.affine_rom_reconstruct_real`).

## Notes on implicit assumptions

- In line 568, $G_{kj} = (\delta_{1j} i\omega_k I - A_j)\hat{Q}_k$ sums to
  $(i\omega_k I - A(\mu))\hat{Q}_k$ precisely under the normalization $\zeta_1(\mu) = 1$
  (`hζ0 : ζ 0 μ = 1`); see `Papers.arxiv_2411_13531.affineResidualG_ne_of_zeta0_ne_one`.
- When $\zeta_j(\mu) \in \mathbb{C}$ is non-real, adjoints $G_k^*$ introduce conjugates
  $\overline{\zeta_j(\mu)}$; for real $\zeta_j(\mu) \in \mathbb{R}$ and real DEIM selection
  matrices $P^n$, `\eqref{eq:affine:ROMComps}` holds verbatim
  (`Papers.arxiv_2411_13531.affine_rom_reconstruct_real`).
-/

@[expose] public section

open PaperLib
open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2411_13531

/-! ### 1. Affine Operator Decomposition and Precomputed Offline Quantities (§3.3) -/

section AffineDefinitions

/-- Affine linear system operator $A(\mu) = \sum_{j=0}^{M_\mu - 1} \zeta_j(\mu) A_j$. -/
def affineLinOp {P : Type*} {Mμ Nx : ℕ} (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (μ : P) : Matrix (Fin Nx) (Fin Nx) ℂ :=
  ∑ j : Fin Mμ, ζ j μ • A j

/-- Definitional formula for `Papers.arxiv_2411_13531.affineLinOp`. -/
theorem affineLinOp_def {P : Type*} {Mμ Nx : ℕ} (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (μ : P) :
    affineLinOp A ζ μ = ∑ j : Fin Mμ, ζ j μ • A j := rfl

@[simp, grind =]
theorem affineLinOp_apply {P : Type*} {Mμ Nx : ℕ} (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (μ : P) (a b : Fin Nx) :
    affineLinOp A ζ μ a b = ∑ j : Fin Mμ, ζ j μ * A j a b := by
  simp [affineLinOp_def, Matrix.sum_apply]

/-- Parameter-independent component residual matrix
$G_{kj} = (\delta_{0j} i\omega_k I - A_j)\hat{Q}_k$ (0-indexed so `j = 0` carries $i\omega_k I$). -/
noncomputable def affineResidualG {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (j : Fin Mμ) : Matrix (Fin Nx) (Fin Nd) ℂ :=
  ((if j = 0 then Complex.I * ωk else 0) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - A j) * Qhatk

/-- Definitional formula for `Papers.arxiv_2411_13531.affineResidualG`. -/
theorem affineResidualG_def {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (j : Fin Mμ) :
    affineResidualG ωk A Qhatk j =
      ((if j = 0 then Complex.I * ωk else 0) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - A j) * Qhatk :=
  rfl

/-- Weighted affine residual identity: whenever $\zeta_0(\mu) = 1$,
$\sum_j \zeta_j(\mu) G_{kj} = (i\omega_k I - A(\mu))\hat{Q}_k$. -/
theorem sum_smul_affineResidualG_eq {P : Type*} {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (ζ : Fin Mμ → P → ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) {μ : P} (hζ0 : ζ 0 μ = 1) :
    ∑ j : Fin Mμ, ζ j μ • affineResidualG ωk A Qhatk j =
      ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk := by
  simp only [affineResidualG_def, Matrix.sub_mul, smul_sub, Finset.sum_sub_distrib,
    Matrix.smul_mul, Matrix.one_mul, affineLinOp_def, Matrix.sum_mul]
  congr 1
  calc ∑ j : Fin Mμ, ζ j μ • ((if j = 0 then Complex.I * ωk else 0) • Qhatk)
      = ∑ j : Fin Mμ, (if j = 0 then (ζ j μ * (Complex.I * ωk)) • Qhatk else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp [smul_smul]
    _ = (ζ 0 μ * (Complex.I * ωk)) • Qhatk := by
          rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    _ = (Complex.I * ωk) • Qhatk := by rw [hζ0, one_mul]

/-- Exact identification of the weighted affine residual sum with
`Papers.arxiv_2411_13531.resolventResidualData`. -/
theorem sum_smul_affineResidualG_eq_resolventResidualData {P : Type*} {Nω Mμ Nx Nd : ℕ}
    [NeZero Mμ] (ω : ZMod Nω → ℝ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) {μ : P}
    (hζ0 : ζ 0 μ = 1) (k : ZMod Nω) :
    ∑ j : Fin Mμ, ζ j μ • affineResidualG (ω k) A (Qhat k) j =
      resolventResidualData (affineLinOp A ζ μ) ω Qhat k :=
  sum_smul_affineResidualG_eq (ω k) A ζ (Qhat k) hζ0

/-- Precomputed $N_d \times N_d$ Gram block $G^G_{kij} = G_{ki}^* W G_{kj}$. -/
noncomputable def affineGramG {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (i j : Fin Mμ) : Matrix (Fin Nd) (Fin Nd) ℂ :=
  (affineResidualG ωk A Qhatk i)ᴴ * W * affineResidualG ωk A Qhatk j

/-- Definitional formula for `Papers.arxiv_2411_13531.affineGramG`. -/
theorem affineGramG_def {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (i j : Fin Mμ) :
    affineGramG ωk W A Qhatk i j =
      (affineResidualG ωk A Qhatk i)ᴴ * W * affineResidualG ωk A Qhatk j := rfl

/-- Precomputed $N_d \times N_f$ forcing inner product block $B^G_{kj} = G_{kj}^* W B$. -/
noncomputable def affineBG {Mμ Nx Nd Nf : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ) (j : Fin Mμ) :
    Matrix (Fin Nd) (Fin Nf) ℂ :=
  (affineResidualG ωk A Qhatk j)ᴴ * W * B

/-- Definitional formula for `Papers.arxiv_2411_13531.affineBG`. -/
theorem affineBG_def {Mμ Nx Nd Nf : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ) (j : Fin Mμ) :
    affineBG ωk W A Qhatk B j = (affineResidualG ωk A Qhatk j)ᴴ * W * B := rfl

/-- Precomputed $N_d \times p_2$ DEIM basis inner product block $U^G_{kj} = G_{kj}^* W U^n$. -/
noncomputable def affineUG {Mμ Nx Nd p2 : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (Un : Matrix (Fin Nx) (Fin p2) ℂ) (j : Fin Mμ) :
    Matrix (Fin Nd) (Fin p2) ℂ :=
  (affineResidualG ωk A Qhatk j)ᴴ * W * Un

/-- Definitional formula for `Papers.arxiv_2411_13531.affineUG`. -/
theorem affineUG_def {Mμ Nx Nd p2 : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (Un : Matrix (Fin Nx) (Fin p2) ℂ) (j : Fin Mμ) :
    affineUG ωk W A Qhatk Un j = (affineResidualG ωk A Qhatk j)ᴴ * W * Un := rfl

/-- Precomputed $N_d$-vector $b^G_{kjlmn} = G_{kj}^* W b(\psi_{lm}, \psi_{in})$ for triadic
nonlinear interactions. -/
noncomputable def affineTriadicBG {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (ψlm ψin : Fin Nx → ℂ) (j : Fin Mμ) : Fin Nd → ℂ :=
  (affineResidualG ωk A Qhatk j)ᴴ *ᵥ (W *ᵥ b ψlm ψin)

/-- Definitional formula for `Papers.arxiv_2411_13531.affineTriadicBG`. -/
theorem affineTriadicBG_def {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (ψlm ψin : Fin Nx → ℂ) (j : Fin Mμ) :
    affineTriadicBG ωk W A Qhatk b ψlm ψin j =
      (affineResidualG ωk A Qhatk j)ᴴ *ᵥ (W *ᵥ b ψlm ψin) := rfl

/-- Precomputed Galerkin matrix block $\tilde{A}_{kj} = \Psi_k^* W A_j \Psi_k$. -/
def affineGalerkinA {Nx m : ℕ} (W A_j : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ssopGalerkinA W A_j Ψk

/-- Definitional formula for `Papers.arxiv_2411_13531.affineGalerkinA`. -/
theorem affineGalerkinA_def {Nx m : ℕ} (W A_j : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Ψk : Matrix (Fin Nx) (Fin m) ℂ) :
    affineGalerkinA W A_j Ψk = Ψkᴴ * W * A_j * Ψk := rfl

/-- Reduced-dimension bilinear combination $\sum_{j,l} \overline{c_j} c_l \, G^G_{kjl}$
reconstructing $G_k^* W G_k$ in complexity independent of $N_x$. -/
def affineGramSum {Mμ Nd : ℕ} (c : Fin Mμ → ℂ)
    (GG : Fin Mμ → Fin Mμ → Matrix (Fin Nd) (Fin Nd) ℂ) : Matrix (Fin Nd) (Fin Nd) ℂ :=
  ∑ j : Fin Mμ, ∑ l : Fin Mμ, (star (c j) * c l) • GG j l

/-- Definitional formula for `Papers.arxiv_2411_13531.affineGramSum`. -/
theorem affineGramSum_def {Mμ Nd : ℕ} (c : Fin Mμ → ℂ)
    (GG : Fin Mμ → Fin Mμ → Matrix (Fin Nd) (Fin Nd) ℂ) :
    affineGramSum c GG = ∑ j : Fin Mμ, ∑ l : Fin Mμ, (star (c j) * c l) • GG j l := rfl

/-- Reduced-dimension matrix combination $\sum_j c_j X_j$ independent of $N_x$. -/
def affineMatComb {Mμ m n : ℕ} (c : Fin Mμ → ℂ) (X : Fin Mμ → Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ :=
  ∑ j : Fin Mμ, c j • X j

/-- Definitional formula for `Papers.arxiv_2411_13531.affineMatComb`. -/
theorem affineMatComb_def {Mμ m n : ℕ} (c : Fin Mμ → ℂ)
    (X : Fin Mμ → Matrix (Fin m) (Fin n) ℂ) :
    affineMatComb c X = ∑ j : Fin Mμ, c j • X j := rfl

/-- Reduced-dimension vector combination $\sum_j c_j x_j$ independent of $N_x$. -/
def affineVecComb {Mμ m : ℕ} (c : Fin Mμ → ℂ) (x : Fin Mμ → (Fin m → ℂ)) : Fin m → ℂ :=
  ∑ j : Fin Mμ, c j • x j

/-- Definitional formula for `Papers.arxiv_2411_13531.affineVecComb`. -/
theorem affineVecComb_def {Mμ m : ℕ} (c : Fin Mμ → ℂ) (x : Fin Mμ → (Fin m → ℂ)) :
    affineVecComb c x = ∑ j : Fin Mμ, c j • x j := rfl

end AffineDefinitions

/-! ### 2. Exact Online Reconstruction of All 8 ROM Components (§3.3) -/

section OnlineReconstruction

private lemma conjTranspose_sum_smul {Mμ m n : ℕ} (c : Fin Mμ → ℂ)
    (X : Fin Mμ → Matrix (Fin m) (Fin n) ℂ) :
    (∑ j : Fin Mμ, c j • X j)ᴴ = ∑ j : Fin Mμ, star (c j) • (X j)ᴴ := by
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul]

/-- Exact reconstruction of the weighted Gram matrix $G_k^* W G_k$ from
`Papers.arxiv_2411_13531.affineGramG`. -/
theorem gramG_affine_reconstruct {P : Type*} {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) {μ : P}
    (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    Gkᴴ * W * Gk = affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk) := by
  intro Gk
  have hGk : Gk = ∑ j : Fin Mμ, ζ j μ • affineResidualG ωk A Qhatk j :=
    (sum_smul_affineResidualG_eq ωk A ζ Qhatk hζ0).symm
  rw [hGk, conjTranspose_sum_smul, Matrix.sum_mul, Matrix.sum_mul, affineGramSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm, affineGramG_def]

/-- Exact reconstruction of $(G_k^* W G_k)^{-1}$ from `Papers.arxiv_2411_13531.affineGramG`. -/
theorem gramG_inv_affine_reconstruct {P : Type*} {Mμ Nx Nd : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) {μ : P}
    (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    (Gkᴴ * W * Gk)⁻¹ = (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ := by
  intro Gk
  rw [gramG_affine_reconstruct ωk W A ζ Qhatk hζ0]

private lemma conjTranspose_G_mul_W_mul_reconstruct {P : Type*} {Mμ Nx Nd m : ℕ} [NeZero Mμ]
    (ωk : ℝ) (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (X : Matrix (Fin Nx) (Fin m) ℂ) {μ : P} (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    Gkᴴ * W * X =
      ∑ j : Fin Mμ, star (ζ j μ) • ((affineResidualG ωk A Qhatk j)ᴴ * W * X) := by
  intro Gk
  have hGk : Gk = ∑ j : Fin Mμ, ζ j μ • affineResidualG ωk A Qhatk j :=
    (sum_smul_affineResidualG_eq ωk A ζ Qhatk hζ0).symm
  rw [hGk, conjTranspose_sum_smul, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mul]

/-- Exact reconstruction of $E_k$ from precomputed `Ψkᴴ * W * Qhatk`, `affineGramG`, and
`affineBG`. -/
theorem ssopE_affine_reconstruct {P : Type*} {Mμ Nx Nf Nd rk : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Ψk : Matrix (Fin Nx) (Fin rk) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ) {μ : P}
    (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    ssopE W Ψk Qhatk Gk B =
      (Ψkᴴ * W * Qhatk) *
        (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ *
        affineMatComb (fun j ↦ star (ζ j μ)) (affineBG ωk W A Qhatk B) := by
  intro Gk
  have h1 : (Gkᴴ * W * Gk)⁻¹ =
      (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ :=
    gramG_inv_affine_reconstruct ωk W A ζ Qhatk hζ0
  have h2 : Gkᴴ * W * B =
      ∑ j : Fin Mμ, star (ζ j μ) • ((affineResidualG ωk A Qhatk j)ᴴ * W * B) :=
    conjTranspose_G_mul_W_mul_reconstruct ωk W A ζ Qhatk B hζ0
  rw [ssopE_def, Matrix.wPinv_def, affineMatComb_def]
  calc Ψkᴴ * W * Qhatk * ((Gkᴴ * W * Gk)⁻¹ * Gkᴴ * W) * B
      = (Ψkᴴ * W * Qhatk) * (Gkᴴ * W * Gk)⁻¹ * (Gkᴴ * W * B) := by
          simp only [Matrix.mul_assoc]
    _ = (Ψkᴴ * W * Qhatk) *
          (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ *
          ∑ j : Fin Mμ, star (ζ j μ) • affineBG ωk W A Qhatk B j := by
          rw [h1, h2]; rfl

/-- Exact reconstruction of $J_k$ from precomputed `Φᴴ * W * Qhatk`, `affineGramG`, and
`affineBG`. -/
theorem ssopJ_affine_reconstruct {P : Type*} {Mμ Nx Nf Nd p1 : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ) {μ : P}
    (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    ssopJ W Φ Qhatk Gk B =
      (Φᴴ * W * Qhatk) *
        (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ *
        affineMatComb (fun j ↦ star (ζ j μ)) (affineBG ωk W A Qhatk B) :=
  ssopE_affine_reconstruct ωk W A ζ Φ Qhatk B hζ0

/-- Exact reconstruction of $N_k$ from precomputed `Ψkᴴ * W * Qhatk`, `affineGramG`,
`affineUG`, and `(Pnᴴ * Un)⁻¹`. -/
theorem ssopDeimN_affine_reconstruct {P : Type*} {Mμ Nx Nd p2 rk : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Ψk : Matrix (Fin Nx) (Fin rk) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) {μ : P}
    (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    ssopDeimN W Ψk Qhatk Gk Un Pn =
      (Ψkᴴ * W * Qhatk) *
        (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ *
        affineMatComb (fun j ↦ star (ζ j μ)) (affineUG ωk W A Qhatk Un) *
        (Pnᴴ * Un)⁻¹ := by
  intro Gk
  have h1 : (Gkᴴ * W * Gk)⁻¹ =
      (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ :=
    gramG_inv_affine_reconstruct ωk W A ζ Qhatk hζ0
  have h2 : Gkᴴ * W * Un =
      ∑ j : Fin Mμ, star (ζ j μ) • ((affineResidualG ωk A Qhatk j)ᴴ * W * Un) :=
    conjTranspose_G_mul_W_mul_reconstruct ωk W A ζ Qhatk Un hζ0
  rw [ssopDeimN_def, deimLift_def, Matrix.wPinv_def, affineMatComb_def]
  calc Ψkᴴ * W * Qhatk * ((Gkᴴ * W * Gk)⁻¹ * Gkᴴ * W) * (Un * (Pnᴴ * Un)⁻¹)
      = (Ψkᴴ * W * Qhatk) * (Gkᴴ * W * Gk)⁻¹ * (Gkᴴ * W * Un) * (Pnᴴ * Un)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Ψkᴴ * W * Qhatk) *
          (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ *
          (∑ j : Fin Mμ, star (ζ j μ) • affineUG ωk W A Qhatk Un j) *
          (Pnᴴ * Un)⁻¹ := by
          rw [h1, h2]; rfl

/-- Exact reconstruction of $M_k$ from precomputed `Φᴴ * W * Qhatk`, `affineGramG`,
`affineUG`, and `(Pnᴴ * Un)⁻¹`. -/
theorem ssopDeimM_affine_reconstruct {P : Type*} {Mμ Nx Nd p1 p2 : ℕ} [NeZero Mμ] (ωk : ℝ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ) {μ : P}
    (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    ssopDeimM W Φ Qhatk Gk Un Pn =
      (Φᴴ * W * Qhatk) *
        (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ *
        affineMatComb (fun j ↦ star (ζ j μ)) (affineUG ωk W A Qhatk Un) *
        (Pnᴴ * Un)⁻¹ :=
  ssopDeimN_affine_reconstruct ωk W A ζ Φ Qhatk Un Pn hζ0

private lemma triadicVec_affine_reconstruct_aux {P : Type*} {Mμ Nx Nd rk : ℕ} [NeZero Mμ]
    (ωk : ℝ) (W : Matrix (Fin Nx) (Fin Nx) ℂ) (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ)
    (ζ : Fin Mμ → P → ℂ) (Ψk : Matrix (Fin Nx) (Fin rk) ℂ)
    (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ) (v : Fin Nx → ℂ) {μ : P} (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ωk) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    (Ψkᴴ * W * Qhatk * Matrix.wPinv W Gk) *ᵥ v =
      ((Ψkᴴ * W * Qhatk) *
        (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹) *ᵥ
        affineVecComb (fun j ↦ star (ζ j μ))
          (fun j ↦ (affineResidualG ωk A Qhatk j)ᴴ *ᵥ (W *ᵥ v)) := by
  intro Gk
  have h1 : (Gkᴴ * W * Gk)⁻¹ =
      (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹ :=
    gramG_inv_affine_reconstruct ωk W A ζ Qhatk hζ0
  have hGk : Gk = ∑ j : Fin Mμ, ζ j μ • affineResidualG ωk A Qhatk j :=
    (sum_smul_affineResidualG_eq ωk A ζ Qhatk hζ0).symm
  have hvec : Gkᴴ *ᵥ (W *ᵥ v) = affineVecComb (fun j ↦ star (ζ j μ))
      (fun j ↦ (affineResidualG ωk A Qhatk j)ᴴ *ᵥ (W *ᵥ v)) := by
    rw [hGk, conjTranspose_sum_smul, affineVecComb_def]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  rw [Matrix.wPinv_def]
  calc (Ψkᴴ * W * Qhatk * ((Gkᴴ * W * Gk)⁻¹ * Gkᴴ * W)) *ᵥ v
      = ((Ψkᴴ * W * Qhatk) * (Gkᴴ * W * Gk)⁻¹) *ᵥ (Gkᴴ *ᵥ (W *ᵥ v)) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = ((Ψkᴴ * W * Qhatk) *
          (affineGramSum (fun j ↦ ζ j μ) (affineGramG ωk W A Qhatk))⁻¹) *ᵥ
          affineVecComb (fun j ↦ star (ζ j μ))
            (fun j ↦ (affineResidualG ωk A Qhatk j)ᴴ *ᵥ (W *ᵥ v)) := by
          rw [h1, hvec]

/-- Exact reconstruction of $n_{klmn}$ from precomputed `Ψkᴴ * W * Qhatk`, `affineGramG`, and
`affineTriadicBG`. -/
theorem triadicVecN_affine_reconstruct {P : Type*} {Nω Mμ Nx Nd : ℕ} [NeZero Mμ]
    (r : ZMod Nω → ℕ) (ω : ZMod Nω → ℝ) (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (ζ : Fin Mμ → P → ℂ) (k l : ZMod Nω)
    (Ψk : Matrix (Fin Nx) (Fin (r k)) ℂ) (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (Ψl : Matrix (Fin Nx) (Fin (r l)) ℂ) (Ψi : Matrix (Fin Nx) (Fin (r (k - l))) ℂ)
    (m : Fin (r l)) (n : Fin (r (k - l))) {μ : P} (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ω k) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    triadicVecN r W k l Ψk Qhatk Gk b Ψl Ψi m n =
      ((Ψkᴴ * W * Qhatk) *
        (affineGramSum (fun j ↦ ζ j μ) (affineGramG (ω k) W A Qhatk))⁻¹) *ᵥ
        affineVecComb (fun j ↦ star (ζ j μ))
          (affineTriadicBG (ω k) W A Qhatk b (Ψl.col m) (Ψi.col n)) :=
  triadicVec_affine_reconstruct_aux (ω k) W A ζ Ψk Qhatk (b (Ψl.col m) (Ψi.col n)) hζ0

/-- Exact reconstruction of $m_{klmn}$ from precomputed `Φᴴ * W * Qhatk`, `affineGramG`, and
`affineTriadicBG`. -/
theorem triadicVecM_affine_reconstruct {P : Type*} {Nω Mμ Nx Nd p1 : ℕ} [NeZero Mμ]
    (r : ZMod Nω → ℕ) (ω : ZMod Nω → ℝ) (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (ζ : Fin Mμ → P → ℂ) (k l : ZMod Nω)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Qhatk : Matrix (Fin Nx) (Fin Nd) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (Ψl : Matrix (Fin Nx) (Fin (r l)) ℂ) (Ψi : Matrix (Fin Nx) (Fin (r (k - l))) ℂ)
    (m : Fin (r l)) (n : Fin (r (k - l))) {μ : P} (hζ0 : ζ 0 μ = 1) :
    let Gk := ((Complex.I * ω k) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhatk
    triadicVecM r W Φ k l Qhatk Gk b Ψl Ψi m n =
      ((Φᴴ * W * Qhatk) *
        (affineGramSum (fun j ↦ ζ j μ) (affineGramG (ω k) W A Qhatk))⁻¹) *ᵥ
        affineVecComb (fun j ↦ star (ζ j μ))
          (affineTriadicBG (ω k) W A Qhatk b (Ψl.col m) (Ψi.col n)) :=
  triadicVec_affine_reconstruct_aux (ω k) W A ζ Φ Qhatk (b (Ψl.col m) (Ψi.col n)) hζ0

/-- Exact reconstruction of $\tilde{A}_k = \Psi_k^* W A(\mu) \Psi_k$ from
`Papers.arxiv_2411_13531.affineGalerkinA`. -/
theorem ssopGalerkinA_affine_reconstruct {P : Type*} {Mμ Nx m : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (ζ : Fin Mμ → P → ℂ)
    (Ψk : Matrix (Fin Nx) (Fin m) ℂ) (μ : P) :
    ssopGalerkinA W (affineLinOp A ζ μ) Ψk =
      affineMatComb (fun j ↦ ζ j μ) (fun j ↦ affineGalerkinA W (A j) Ψk) := by
  rw [ssopGalerkinA_def, affineLinOp_def, Matrix.mul_sum, Matrix.sum_mul, affineMatComb_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, affineGalerkinA_def]

/-- Exact reconstruction of $H_k$ via $\tilde{A}_k(\mu) = \sum_j \zeta_j(\mu) \tilde{A}_{kj}$ and
the precomputed matrix $\Psi_{\mathrm{full}}^* W \Phi$. -/
theorem ssopH_affine_reconstruct {P : Type*} {Mμ Nx Nd p1 : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (ζ : Fin Mμ → P → ℂ)
    (Ψfull : Matrix (Fin Nx) (Fin Nd) ℂ) (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (rk : ℕ)
    (Δt T ωk : ℝ) (μ : P) :
    let Atilde := affineMatComb (fun j ↦ ζ j μ) (fun j ↦ affineGalerkinA W (A j) Ψfull)
    ssopH W (affineLinOp A ζ μ) Ψfull Φ rk Δt T ωk =
      ssopTruncP rk Nd *
        (1 - NormedSpace.exp ((Δt : ℂ) • (Atilde - (Complex.I * ωk) • 1)))⁻¹ *
        (1 - NormedSpace.exp ((T : ℂ) • Atilde)) * (Ψfullᴴ * W * Φ) := by
  intro Atilde
  have hA : ssopGalerkinA W (affineLinOp A ζ μ) Ψfull = Atilde :=
    ssopGalerkinA_affine_reconstruct W A ζ Ψfull μ
  rw [ssopH_def, hA]
  simp only [Matrix.mul_assoc]

/-- **All-8-operator online reconstruction (complex coefficients $\zeta_j(\mu) \in \mathbb{C}$)**:
given precomputed $N_x$-independent offline data and $\zeta_0(\mu) = 1$, all eight parametric
ROM operators reconstruct simultaneously without operations scaling with $N_x$. -/
theorem affine_rom_reconstruct_complex {P : Type*} {Nω Mμ Nx Nf Nd p1 p2 : ℕ} [NeZero Mμ]
    (r : ZMod Nω → ℕ) (ω : ZMod Nω → ℝ) (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (ζ : Fin Mμ → P → ℂ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (Ψfull : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (Un Pn : Matrix (Fin Nx) (Fin p2) ℂ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (k l : ZMod Nω) (m : Fin (r l)) (n : Fin (r (k - l))) {μ : P} (hζ0 : ζ 0 μ = 1) (Δt T : ℝ) :
    let Gk := resolventResidualData (affineLinOp A ζ μ) ω Qhat k
    let c : Fin Mμ → ℂ := fun j ↦ ζ j μ
    let cStar : Fin Mμ → ℂ := fun j ↦ star (ζ j μ)
    let gramInv := (affineGramSum c (affineGramG (ω k) W A (Qhat k)))⁻¹
    let Atilde := affineMatComb c (fun j ↦ affineGalerkinA W (A j) (Ψfull k))
    (Gkᴴ * W * Gk)⁻¹ = gramInv ∧
      ssopE W (Ψ k) (Qhat k) Gk B =
        ((Ψ k)ᴴ * W * Qhat k) * gramInv * affineMatComb cStar (affineBG (ω k) W A (Qhat k) B) ∧
      ssopJ W Φ (Qhat k) Gk B =
        (Φᴴ * W * Qhat k) * gramInv * affineMatComb cStar (affineBG (ω k) W A (Qhat k) B) ∧
      ssopDeimN W (Ψ k) (Qhat k) Gk Un Pn =
        ((Ψ k)ᴴ * W * Qhat k) * gramInv * affineMatComb cStar (affineUG (ω k) W A (Qhat k) Un) *
          (Pnᴴ * Un)⁻¹ ∧
      ssopDeimM W Φ (Qhat k) Gk Un Pn =
        (Φᴴ * W * Qhat k) * gramInv * affineMatComb cStar (affineUG (ω k) W A (Qhat k) Un) *
          (Pnᴴ * Un)⁻¹ ∧
      triadicVecN r W k l (Ψ k) (Qhat k) Gk b (Ψ l) (Ψ (k - l)) m n =
        (((Ψ k)ᴴ * W * Qhat k) * gramInv) *ᵥ
          affineVecComb cStar (affineTriadicBG (ω k) W A (Qhat k) b ((Ψ l).col m)
            ((Ψ (k - l)).col n)) ∧
      triadicVecM r W Φ k l (Qhat k) Gk b (Ψ l) (Ψ (k - l)) m n =
        ((Φᴴ * W * Qhat k) * gramInv) *ᵥ
          affineVecComb cStar (affineTriadicBG (ω k) W A (Qhat k) b ((Ψ l).col m)
            ((Ψ (k - l)).col n)) ∧
      ssopGalerkinA W (affineLinOp A ζ μ) (Ψfull k) = Atilde ∧
      ssopH W (affineLinOp A ζ μ) (Ψfull k) Φ (r k) Δt T (ω k) =
        ssopTruncP (r k) Nd *
          (1 - NormedSpace.exp ((Δt : ℂ) • (Atilde - (Complex.I * ω k) • 1)))⁻¹ *
          (1 - NormedSpace.exp ((T : ℂ) • Atilde)) * ((Ψfull k)ᴴ * W * Φ) := by
  intro Gk c cStar gramInv Atilde
  have hGk : Gk =
      ((Complex.I * ω k) • (1 : Matrix (Fin Nx) (Fin Nx) ℂ) - affineLinOp A ζ μ) * Qhat k :=
    resolventResidualData_def _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGk]; exact gramG_inv_affine_reconstruct (ω k) W A ζ (Qhat k) hζ0
  · rw [hGk]; exact ssopE_affine_reconstruct (ω k) W A ζ (Ψ k) (Qhat k) B hζ0
  · rw [hGk]; exact ssopJ_affine_reconstruct (ω k) W A ζ Φ (Qhat k) B hζ0
  · rw [hGk]; exact ssopDeimN_affine_reconstruct (ω k) W A ζ (Ψ k) (Qhat k) Un Pn hζ0
  · rw [hGk]; exact ssopDeimM_affine_reconstruct (ω k) W A ζ Φ (Qhat k) Un Pn hζ0
  · rw [hGk]; exact triadicVecN_affine_reconstruct r ω W A ζ k l (Ψ k) (Qhat k) b (Ψ l)
      (Ψ (k - l)) m n hζ0
  · rw [hGk]; exact triadicVecM_affine_reconstruct r ω W A ζ k l Φ (Qhat k) b (Ψ l)
      (Ψ (k - l)) m n hζ0
  · exact ssopGalerkinA_affine_reconstruct W A ζ (Ψfull k) μ
  · exact ssopH_affine_reconstruct W A ζ (Ψfull k) Φ (r k) Δt T (ω k) μ

/-- **Verbatim real-coefficient reconstruction**: when $\zeta_j(\mu) \in \mathbb{R}$ (and `Pn` is
real), complex conjugates vanish and all eight parametric ROM components reconstruct directly
without `star`. -/
theorem affine_rom_reconstruct_real {P : Type*} {Nω Mμ Nx Nf Nd p1 p2 : ℕ} [NeZero Mμ]
    (r : ZMod Nω → ℕ) (ω : ZMod Nω → ℝ) (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (A : Fin Mμ → Matrix (Fin Nx) (Fin Nx) ℂ) (ζR : Fin Mμ → P → ℝ)
    (Φ : Matrix (Fin Nx) (Fin p1) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (Ψfull : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ)
    (Qhat : ZMod Nω → Matrix (Fin Nx) (Fin Nd) ℂ) (B : Matrix (Fin Nx) (Fin Nf) ℂ)
    (Un : Matrix (Fin Nx) (Fin p2) ℂ) (PnR : Matrix (Fin Nx) (Fin p2) ℝ)
    (b : (Fin Nx → ℂ) → (Fin Nx → ℂ) → (Fin Nx → ℂ))
    (k l : ZMod Nω) (m : Fin (r l)) (n : Fin (r (k - l))) {μ : P} (hζ0 : ζR 0 μ = 1) (Δt T : ℝ) :
    let ζ : Fin Mμ → P → ℂ := fun j p ↦ (ζR j p : ℂ)
    let Pn : Matrix (Fin Nx) (Fin p2) ℂ := PnR.map Complex.ofReal
    let Gk := resolventResidualData (affineLinOp A ζ μ) ω Qhat k
    let c : Fin Mμ → ℂ := fun j ↦ (ζR j μ : ℂ)
    let gram := ∑ j : Fin Mμ, ∑ l' : Fin Mμ, (c j * c l') • affineGramG (ω k) W A (Qhat k) j l'
    let Atilde := affineMatComb c (fun j ↦ affineGalerkinA W (A j) (Ψfull k))
    (Gkᴴ * W * Gk)⁻¹ = gram⁻¹ ∧
      ssopE W (Ψ k) (Qhat k) Gk B =
        ((Ψ k)ᴴ * W * Qhat k) * gram⁻¹ * affineMatComb c (affineBG (ω k) W A (Qhat k) B) ∧
      ssopJ W Φ (Qhat k) Gk B =
        (Φᴴ * W * Qhat k) * gram⁻¹ * affineMatComb c (affineBG (ω k) W A (Qhat k) B) ∧
      ssopDeimN W (Ψ k) (Qhat k) Gk Un Pn =
        ((Ψ k)ᴴ * W * Qhat k) * gram⁻¹ * affineMatComb c (affineUG (ω k) W A (Qhat k) Un) *
          (PnRᵀ.map Complex.ofReal * Un)⁻¹ ∧
      ssopDeimM W Φ (Qhat k) Gk Un Pn =
        (Φᴴ * W * Qhat k) * gram⁻¹ * affineMatComb c (affineUG (ω k) W A (Qhat k) Un) *
          (PnRᵀ.map Complex.ofReal * Un)⁻¹ ∧
      triadicVecN r W k l (Ψ k) (Qhat k) Gk b (Ψ l) (Ψ (k - l)) m n =
        (((Ψ k)ᴴ * W * Qhat k) * gram⁻¹) *ᵥ
          affineVecComb c (affineTriadicBG (ω k) W A (Qhat k) b ((Ψ l).col m)
            ((Ψ (k - l)).col n)) ∧
      triadicVecM r W Φ k l (Qhat k) Gk b (Ψ l) (Ψ (k - l)) m n =
        ((Φᴴ * W * Qhat k) * gram⁻¹) *ᵥ
          affineVecComb c (affineTriadicBG (ω k) W A (Qhat k) b ((Ψ l).col m)
            ((Ψ (k - l)).col n)) ∧
      ssopGalerkinA W (affineLinOp A ζ μ) (Ψfull k) = Atilde ∧
      ssopH W (affineLinOp A ζ μ) (Ψfull k) Φ (r k) Δt T (ω k) =
        ssopTruncP (r k) Nd *
          (1 - NormedSpace.exp ((Δt : ℂ) • (Atilde - (Complex.I * ω k) • 1)))⁻¹ *
          (1 - NormedSpace.exp ((T : ℂ) • Atilde)) * ((Ψfull k)ᴴ * W * Φ) := by
  intro ζ Pn Gk c gram Atilde
  have hc0 : ζ 0 μ = 1 := by simp [ζ, hζ0]
  have hstar : (fun j : Fin Mμ ↦ star (ζ j μ)) = c := by
    funext j; simp [ζ, c]
  have hgram : affineGramSum (fun j ↦ ζ j μ) (affineGramG (ω k) W A (Qhat k)) = gram := by
    rw [affineGramSum_def]; simp [ζ, c, gram]
  have hPn : Pnᴴ = PnRᵀ.map Complex.ofReal := by
    ext i j; simp [Pn]
  have hmain := affine_rom_reconstruct_complex r ω W A ζ Φ Ψ Ψfull Qhat B Un Pn b k l m n hc0 Δt T
  dsimp only at hmain
  rw [hgram, hstar, hPn] at hmain
  exact hmain

end OnlineReconstruction

/-! ### 3. Nontrivial `Fin 2` Parametric Witness & Sharpness Checks -/

section Witnesses

/-- **Nontrivial joint `Fin 2` affine parametric witness**: on non-diagonal
$W = \mathrm{diag}(1, 4)$, $A_0 = \mathrm{dampedCoupledTwoMatrix}$, $A_1 = \mu$-direction
matrix $\begin{bmatrix} -1 & 1 \\ 0 & -1 \end{bmatrix}$, non-diagonal $W$-orthonormal $\Psi$,
and full-rank $\hat{Q}$, all eight ROM components reconstruct via
`Papers.arxiv_2411_13531.affine_rom_reconstruct_real` at $\mu = 1/2$, while for a complex scalar
$\mu = 1 + i$ the
unconjugated literal Gram formula differs strictly from $G_k^* W G_k$. -/
theorem affineParametric_joint_witness_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![SpectralPod.dampedCoupledTwoMatrix, Matrix.of ![![-1, 1], ![0, -1]]]
    let ζR : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun μ ↦ μ]
    let ζC : Fin 2 → ℂ → ℂ := ![fun _ ↦ 1, fun μ ↦ μ]
    let Φ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1 / 2]
    let Ψfull : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![2 / 5, 3 / 10]]
    let Ψ : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Ψfull
    let ΨfullK : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Ψfull
    let Qhat : ZMod 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![(1 : ℂ), 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![1, 2]]
    let Un : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![4]]
    let PnR : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    let bf : (Fin 2 → ℂ) → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun x y ↦ coupledQuadrBilinearFin2 x y
    let GkReal := resolventResidualData (affineLinOp A (fun j p ↦ (ζR j p : ℂ)) (1 / 2 : ℝ))
      (spodFreq 2 2) Qhat 1
    let GkComplex := resolventResidualData (affineLinOp A ζC (1 + Complex.I : ℂ))
      (spodFreq 2 2) Qhat 0
    IsUnit (GkRealᴴ * W * GkReal) ∧
      IsUnit (PnRᵀ.map Complex.ofReal * Un) ∧
      (ssopE W (Ψ 1) (Qhat 1) GkReal B =
        ((Ψ 1)ᴴ * W * Qhat 1) *
          (∑ j : Fin 2, ∑ l : Fin 2, ((ζR j (1 / 2) : ℂ) * (ζR l (1 / 2) : ℂ)) •
            affineGramG (spodFreq 2 2 1) W A (Qhat 1) j l)⁻¹ *
          affineMatComb (fun j ↦ (ζR j (1 / 2) : ℂ))
            (affineBG (spodFreq 2 2 1) W A (Qhat 1) B)) ∧
      (ssopJ W Φ (Qhat 1) GkReal B =
        (Φᴴ * W * Qhat 1) *
          (∑ j : Fin 2, ∑ l : Fin 2, ((ζR j (1 / 2) : ℂ) * (ζR l (1 / 2) : ℂ)) •
            affineGramG (spodFreq 2 2 1) W A (Qhat 1) j l)⁻¹ *
          affineMatComb (fun j ↦ (ζR j (1 / 2) : ℂ))
            (affineBG (spodFreq 2 2 1) W A (Qhat 1) B)) ∧
      (ssopDeimN W (Ψ 1) (Qhat 1) GkReal Un (PnR.map Complex.ofReal) =
        ((Ψ 1)ᴴ * W * Qhat 1) *
          (∑ j : Fin 2, ∑ l : Fin 2, ((ζR j (1 / 2) : ℂ) * (ζR l (1 / 2) : ℂ)) •
            affineGramG (spodFreq 2 2 1) W A (Qhat 1) j l)⁻¹ *
          affineMatComb (fun j ↦ (ζR j (1 / 2) : ℂ))
            (affineUG (spodFreq 2 2 1) W A (Qhat 1) Un) *
          (PnRᵀ.map Complex.ofReal * Un)⁻¹) ∧
      (triadicVecN (fun _ : ZMod 2 ↦ 2) W 1 0 (Ψ 1) (Qhat 1) GkReal bf (Ψ 0)
          (Ψ ((1 : ZMod 2) - 0)) 0 0 =
        (((Ψ 1)ᴴ * W * Qhat 1) *
          (∑ j : Fin 2, ∑ l : Fin 2, ((ζR j (1 / 2) : ℂ) * (ζR l (1 / 2) : ℂ)) •
            affineGramG (spodFreq 2 2 1) W A (Qhat 1) j l)⁻¹) *ᵥ
          affineVecComb (fun j ↦ (ζR j (1 / 2) : ℂ))
            (affineTriadicBG (spodFreq 2 2 1) W A (Qhat 1) bf ((Ψ 0).col 0)
              ((Ψ ((1 : ZMod 2) - 0)).col 0))) ∧
      (let Atilde := affineMatComb (fun j ↦ (ζR j (1 / 2) : ℂ))
        (fun j ↦ affineGalerkinA W (A j) (ΨfullK 1))
       ssopH W (affineLinOp A (fun j p ↦ (ζR j p : ℂ)) (1 / 2 : ℝ))
          (ΨfullK 1) Φ 2 1 2 (spodFreq 2 2 1) =
        ssopTruncP 2 2 *
          (1 - NormedSpace.exp ((1 : ℂ) • (Atilde - (Complex.I * spodFreq 2 2 1) • 1)))⁻¹ *
          (1 - NormedSpace.exp ((2 : ℂ) • Atilde)) * ((ΨfullK 1)ᴴ * W * Φ)) ∧
      (GkComplexᴴ * W * GkComplex =
        affineGramSum (fun j ↦ ζC j (1 + Complex.I))
          (affineGramG (spodFreq 2 2 0) W A (Qhat 0))) ∧
      (GkComplexᴴ * W * GkComplex ≠
        ∑ j : Fin 2, ∑ l : Fin 2, (ζC j (1 + Complex.I) * ζC l (1 + Complex.I)) •
          affineGramG (spodFreq 2 2 0) W A (Qhat 0) j l) := by
  extract_lets W A ζR ζC Φ Ψfull Ψ ΨfullK Qhat B Un PnR bf GkReal GkComplex
  have hζR0 : ζR 0 (1 / 2 : ℝ) = 1 := rfl
  have hζC0 : ζC 0 (1 + Complex.I) = 1 := rfl
  have hW : W.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hGkUnit : IsUnit GkReal := by
    have hRes : IsUnit ((Complex.I * spodFreq 2 2 1) • 1 -
        affineLinOp A (fun j p ↦ (ζR j p : ℂ)) (1 / 2 : ℝ)) := by
      let L := (Complex.I * spodFreq 2 2 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        affineLinOp A (fun j p ↦ (ζR j p : ℂ)) (1 / 2 : ℝ)
      change IsUnit L
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      have h10 : L 1 0 = 0 := by
        simp [L, affineLinOp_apply, Fin.sum_univ_two, A,
          SpectralPod.dampedCoupledTwoMatrix_apply]
      have h00 : L 0 0 = Complex.I * spodFreq 2 2 1 + 3 / 2 := by
        simp [L, affineLinOp_apply, Fin.sum_univ_two, A, ζR,
          SpectralPod.dampedCoupledTwoMatrix_apply]; norm_num
      have h11 : L 1 1 = Complex.I * spodFreq 2 2 1 + 5 / 2 := by
        simp [L, affineLinOp_apply, Fin.sum_univ_two, A, ζR,
          SpectralPod.dampedCoupledTwoMatrix_apply]; norm_num
      rw [h10, h00, h11, mul_zero, sub_zero]
      exact mul_ne_zero
        (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)
        (fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre)
    have hQunit : IsUnit (Qhat 1) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp [Qhat]
    exact hRes.mul hQunit
  have hGramUnit : IsUnit (GkRealᴴ * W * GkReal) := by
    obtain ⟨u, hu⟩ := hGkUnit
    have hinvL : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * GkReal = 1 := by
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinj : Function.Injective GkReal.mulVec := fun x y hxy ↦ by
      simpa only [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec] using
        congrArg ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ·) hxy
    exact Matrix.isUnit_conjTranspose_mul_mul_of_injective hW hinj
  have hPnUnit : IsUnit (PnRᵀ.map Complex.ofReal * Un) := by
    have heq : PnRᵀ.map Complex.ofReal * Un = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [PnR, Un, Matrix.mul_apply, Fin.sum_univ_two]
    rw [heq]; exact isUnit_one
  have hRecR := affine_rom_reconstruct_real (fun _ ↦ 2) (spodFreq 2 2) W A ζR Φ Ψ ΨfullK Qhat
    B Un PnR bf 1 0 0 0 hζR0 1 2
  have hRecC := gramG_affine_reconstruct (spodFreq 2 2 0) W A ζC (Qhat 0) hζC0
  have hComplexNe : GkComplexᴴ * W * GkComplex ≠
      ∑ j : Fin 2, ∑ l : Fin 2, (ζC j (1 + Complex.I) * ζC l (1 + Complex.I)) •
        affineGramG (spodFreq 2 2 0) W A (Qhat 0) j l := by
    dsimp only at hRecC
    have hLHS : (GkComplexᴴ * W * GkComplex) 0 0 = 5 := by
      simp [GkComplex, resolventResidualData_def, affineLinOp_apply, Fin.sum_univ_two, A, ζC,
        Qhat, W, Matrix.mul_apply, SpectralPod.dampedCoupledTwoMatrix_apply]
      ring_nf; simp [Complex.I_sq]; norm_num
    have hRHS : (∑ j : Fin 2, ∑ l : Fin 2, (ζC j (1 + Complex.I) * ζC l (1 + Complex.I)) •
        affineGramG (spodFreq 2 2 0) W A (Qhat 0) j l) 0 0 = 3 + 4 * Complex.I := by
      simp only [Fin.sum_univ_two, affineGramG_def, affineResidualG_def, ζC,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.sum_apply, spodFreq_zero]
      simp [A, W, Qhat, Matrix.mul_apply, Fin.sum_univ_two,
        SpectralPod.dampedCoupledTwoMatrix_apply]
      ring_nf; simp [Complex.I_sq]; ring
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) heq
    rw [hLHS, hRHS] at h00
    simp at h00
  exact ⟨hGramUnit, hPnUnit, hRecR.2.1, hRecR.2.2.1, hRecR.2.2.2.1,
    hRecR.2.2.2.2.2.1, hRecR.2.2.2.2.2.2.2.2, hRecC, hComplexNe⟩

/-- Sharpness of the normalization $\zeta_0(\mu) = 1$: when $\zeta_0(\mu) = 2 \neq 1$ and
$\omega_k = \pi \neq 0$, the literal weighted sum $\sum_j \zeta_j(\mu) G_{kj}$ differs strictly
from $(i\omega_k I - A(\mu))\hat{Q}_k$. -/
theorem affineResidualG_ne_of_zeta0_ne_one :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let ζ : Fin 1 → ℂ → ℂ := fun _ _ ↦ 2
    let Qhat : Matrix (Fin 1) (Fin 1) ℂ := 1
    ∑ j : Fin 1, ζ j (0 : ℂ) • affineResidualG Real.pi A Qhat j ≠
      ((Complex.I * Real.pi) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - affineLinOp A ζ 0) * Qhat := by
  intro A ζ Qhat heq
  have him := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ (M 0 0).im) heq
  simp [A, ζ, Qhat, affineResidualG_def, affineLinOp_def] at him

end Witnesses

end Papers.arxiv_2411_13531
