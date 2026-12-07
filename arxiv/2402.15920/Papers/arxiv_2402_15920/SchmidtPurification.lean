module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Michael P. Loss, "On an
   inequality of Lin, Kim and Hsieh and Strong Subadditivity", arXiv:2402.15920 (v2),
   https://arxiv.org/abs/2402.15920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Pure States, Schmidt Decomposition, Tripartite Marginals, and Purification

This module formalizes the foundational Section 1 and Section 2 constructions from Eric A. Carlen
and Michael P. Loss, *"On an inequality of Lin, Kim and Hsieh and Strong Subadditivity"*
(`arXiv:2402.15920v2`):

1. **Unit vectors, rank-one pure states, and regularized pure states (`\eqref{LKH4}`)**:
   - `IsUnitVec ψ` (`star ψ ⬝ᵥ ψ = 1`) and `pureState ψ = vecMulVec ψ (star ψ)`
     ($|\psi\rangle\langle\psi|$).
   - Orthogonal complement projection `orthComplProj Φ = 1 - pureState Φ` ($P$) and the regularized
     operator `regPureState Φ ε = pureState Φ + ε • orthComplProj Φ` ($X_{23}(\epsilon) =
     |\Phi\rangle\langle\Phi| + \epsilon P$ in `\eqref{LKH4}`), with positive definiteness for
     $\epsilon > 0$ and exact inverse formula $X_{23}(\epsilon)^{-1} = |\Phi\rangle\langle\Phi| +
     \epsilon^{-1} P$.
2. **Bipartite vector-matrix dictionary, Schmidt decomposition (`\eqref{Schmidt}`, `\eqref{Sc}`),
   marginal rank equality, and marginal entropy equality (`\eqref{EqEnt}`)**:
   - `bipartiteMatrix Φ` identifying a bipartite state vector $\Phi : m \times n \to \mathbb{k}$
     with its coefficient matrix $F \in \mathrm{Matrix}\ m\ n\ \mathbb{k}$, so that
     $\rho_{\mathcal{H}} = \mathrm{tr}_{\mathcal{K}}[|\Phi\rangle\langle\Phi|] = F F^{\mathrm{H}}$
     and $\rho_{\mathcal{K}} = \mathrm{tr}_{\mathcal{H}}[|\Phi\rangle\langle\Phi|] =
     F^{\mathrm{T}} (F^{\mathrm{T}})^{\mathrm{H}} = (F^{\mathrm{H}} F)^{\mathrm{T}}$.
   - Marginal rank equality $\mathrm{rank}(\rho_{\mathcal{H}}) = \mathrm{rank}(\rho_{\mathcal{K}})$
     and the dimension bound $|d_3| \le |d_2|$ whenever $\sigma_3$ is invertible (Remark after
     Lemma 2.1, `main.tex` line 635).
   - Marginal von Neumann entropy equality $S(\rho_{\mathcal{H}}) = S(\rho_{\mathcal{K}})$
     (`\eqref{EqEnt}`, `main.tex` line 563).
   - Schrödinger's theorem / Schmidt decomposition (`\eqref{Schmidt}` and `\eqref{Sc}`,
     `main.tex` lines 548–560).
3. **Tripartite partial traces, purification (`\eqref{IDENT}`), and Araki–Lieb equivalence
   (`\eqref{SSA}` $\leftrightarrow$ `\eqref{LKH3}`)**:
   - Tripartite marginals $\rho_{12} = \mathrm{tr}_3[\rho_{123}]$ (`partialTrace3`),
     $\rho_{23} = \mathrm{tr}_1[\rho_{123}]$ (`partialTrace1`), $\rho_1$ (`marginal1`),
     $\rho_2$ (`marginal2`), and $\rho_3$ (`marginal3`) with partial-trace consistency identities.
   - Canonical purification $\Psi$ of any density matrix $\rho$ (`purifyVec`), tripartite
     purification entropy identities $S(\rho_{123}) = S(\rho_4)$ and $S(\rho_{23}) = S(\rho_{14})$
     (`\eqref{IDENT}`, `main.tex` line 572), and the Araki–Lieb equivalence between Strong
     Subadditivity `\eqref{SSA}` and `\eqref{LKH3}` (`\eqref{SSAV}`, `main.tex` lines 536–578).

## Main declarations

- `Papers.«arxiv-2402.15920».IsUnitVec`, `Papers.«arxiv-2402.15920».pureState`,
  `Papers.«arxiv-2402.15920».orthComplProj`, `Papers.«arxiv-2402.15920».regPureState`
- `Papers.«arxiv-2402.15920».bipartiteMatrix`, `Papers.«arxiv-2402.15920».vecTensor`,
  `Papers.«arxiv-2402.15920».rank_partialTraceRight_pureState_eq_rank_partialTraceLeft`,
  `Papers.«arxiv-2402.15920».card_le_card_of_isUnit_partialTraceLeft_pureState`,
  `Papers.«arxiv-2402.15920».vonNeumannEntropy_partialTraceRight_pureState_eq_partialTraceLeft`,
  `Papers.«arxiv-2402.15920».exists_schmidt_decomposition`
- `Papers.«arxiv-2402.15920».triAssoc`, `Papers.«arxiv-2402.15920».partialTrace3`,
  `Papers.«arxiv-2402.15920».partialTrace1`, `Papers.«arxiv-2402.15920».marginal1`,
  `Papers.«arxiv-2402.15920».marginal2`, `Papers.«arxiv-2402.15920».marginal3`,
  `Papers.«arxiv-2402.15920».purifyVec`, `Papers.«arxiv-2402.15920».purification_identities`,
  `Papers.«arxiv-2402.15920».forall_strongSubadditivity_iff_forall_arakiLieb`

## Source correspondence

- `\label{Schmidt}` (`main.tex` lines 548–555) & `\label{Sc}` (`main.tex` lines 556–560):
  `exists_schmidt_decomposition`, `partialTraceRight_pureState`, `partialTraceLeft_pureState`.
- `\label{EqEnt}` (`main.tex` lines 561–564):
  `vonNeumannEntropy_partialTraceRight_pureState_eq_partialTraceLeft`.
- `\label{IDENT}` & `\label{SSAV}` (`main.tex` lines 536–540, 566–578):
  `purifyVec`, `partialTraceRight_pureState_purifyVec`, `purification_identities`,
  `forall_strongSubadditivity_iff_forall_arakiLieb`.
- `\label{LKH4}` (`main.tex` lines 625–628) & Remark after Lemma 2.1 (`main.tex` lines 635–636):
  `orthComplProj`, `regPureState`, `IsUnitVec.inv_regPureState`,
  `rank_partialTraceRight_pureState_eq_rank_partialTraceLeft`,
  `card_le_card_of_isUnit_partialTraceLeft_pureState`.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Papers.arxiv_2402_15920

/-! ### 1. Unit vectors, rank-one pure states, and regularized pure states (`\eqref{LKH4}`) -/

section PureStates

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- A vector `ψ : n → 𝕜` is a unit vector if `star ψ ⬝ᵥ ψ = 1`. -/
def IsUnitVec [Fintype n] (ψ : n → 𝕜) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- Definitional expansion of `IsUnitVec`. -/
theorem isUnitVec_def [Fintype n] (ψ : n → 𝕜) :
    IsUnitVec ψ = (star ψ ⬝ᵥ ψ = 1) := by rfl

@[simp, grind =]
theorem isUnitVec_iff [Fintype n] {ψ : n → 𝕜} :
    IsUnitVec ψ ↔ star ψ ⬝ᵥ ψ = 1 := by rfl

/-- A unit vector has unit Hermitian inner product with itself (`star ψ ⬝ᵥ ψ = 1`). -/
theorem IsUnitVec.star_dotProduct_self [Fintype n] {ψ : n → 𝕜} (hψ : IsUnitVec ψ) :
    star ψ ⬝ᵥ ψ = 1 := hψ

/-- Every unit vector is nonzero. -/
theorem IsUnitVec.ne_zero [Fintype n] {ψ : n → 𝕜} (hψ : IsUnitVec ψ) : ψ ≠ 0 := by
  rintro rfl
  have h := hψ.star_dotProduct_self
  simp at h

/-- Existence of a unit vector on a finite index type implies that the index type is nonempty. -/
theorem IsUnitVec.nonempty [Fintype n] {ψ : n → 𝕜} (hψ : IsUnitVec ψ) : Nonempty n := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := hψ.star_dotProduct_self
  simp [dotProduct] at h1

/-- The rank-one operator $|\psi\rangle\langle\psi| =
\mathrm{vecMulVec}\ \psi\ (\mathrm{star}\ \psi)$ associated with a state vector `ψ : n → 𝕜`. -/
def pureState (ψ : n → 𝕜) : Matrix n n 𝕜 :=
  vecMulVec ψ (star ψ)

/-- Definitional expansion of `pureState`. -/
theorem pureState_def (ψ : n → 𝕜) :
    pureState ψ = vecMulVec ψ (star ψ) := by rfl

@[simp, grind =]
theorem pureState_apply (ψ : n → 𝕜) (i j : n) :
    pureState ψ i j = ψ i * star (ψ j) := by rfl

@[simp]
theorem pureState_zero : pureState (0 : n → 𝕜) = 0 := by
  ext; simp

@[simp]
theorem conjTranspose_pureState (ψ : n → 𝕜) :
    (pureState ψ)ᴴ = pureState ψ := by
  ext i j
  simp [mul_comm]

/-- Every rank-one operator `pureState ψ` is Hermitian. -/
theorem isHermitian_pureState (ψ : n → 𝕜) :
    (pureState ψ).IsHermitian :=
  conjTranspose_pureState ψ

/-- Every rank-one operator `pureState ψ` is positive semidefinite. -/
theorem posSemidef_pureState [Finite n] (ψ : n → 𝕜) :
    (pureState ψ).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have h : pureState ψ = replicateCol (Fin 1) ψ * (replicateCol (Fin 1) ψ)ᴴ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h]
  exact posSemidef_self_mul_conjTranspose (replicateCol (Fin 1) ψ)

@[simp]
theorem trace_pureState [Fintype n] (ψ : n → 𝕜) :
    (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  simp [Matrix.trace, dotProduct, mul_comm]

/-- Action of the rank-one operator $|\psi\rangle\langle\psi|$ on a vector $\varphi$:
$|\psi\rangle\langle\psi|\varphi = \langle\psi, \varphi\rangle \psi$. -/
theorem pureState_mulVec [Fintype n] (ψ φ : n → 𝕜) :
    pureState ψ *ᵥ φ = (star ψ ⬝ᵥ φ) • ψ := by
  ext i
  simp only [mulVec, dotProduct, pureState_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Product of two rank-one operators:
$|\psi\rangle\langle\psi| \, |\varphi\rangle\langle\varphi| =
\langle\psi, \varphi\rangle |\psi\rangle\langle\varphi|$. -/
theorem pureState_mul_pureState [Fintype n] (ψ φ : n → 𝕜) :
    pureState ψ * pureState φ = (star ψ ⬝ᵥ φ) • vecMulVec ψ (star φ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [pureState_apply, Pi.star_apply]
  ring

/-- For a unit vector `ψ`, `pureState ψ` is idempotent. -/
theorem IsUnitVec.pureState_mul_self [Fintype n] {ψ : n → 𝕜} (hψ : IsUnitVec ψ) :
    pureState ψ * pureState ψ = pureState ψ := by
  rw [pureState_mul_pureState, hψ.star_dotProduct_self, one_smul]; rfl

/-- For a unit vector `ψ`, `pureState ψ` is a density matrix. -/
theorem IsUnitVec.isDensityMatrix_pureState [Fintype n] {ψ : n → 𝕜} (hψ : IsUnitVec ψ) :
    (pureState ψ).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨posSemidef_pureState ψ, (trace_pureState ψ).trans hψ.star_dotProduct_self⟩

/-- The projection $P = 1 - |\Phi\rangle\langle\Phi|$ onto the orthogonal complement of a unit
vector $\Phi$. -/
def orthComplProj [DecidableEq n] (Φ : n → 𝕜) : Matrix n n 𝕜 :=
  1 - pureState Φ

/-- Definitional expansion of `orthComplProj`. -/
theorem orthComplProj_def [DecidableEq n] (Φ : n → 𝕜) :
    orthComplProj Φ = 1 - pureState Φ := by rfl

@[simp]
theorem conjTranspose_orthComplProj [DecidableEq n] (Φ : n → 𝕜) :
    (orthComplProj Φ)ᴴ = orthComplProj Φ := by
  simp [orthComplProj_def]

/-- The orthogonal-complement projection `orthComplProj Φ` is Hermitian. -/
theorem isHermitian_orthComplProj [DecidableEq n] (Φ : n → 𝕜) :
    (orthComplProj Φ).IsHermitian :=
  conjTranspose_orthComplProj Φ

/-- For a unit vector `Φ`, `pureState Φ` and `orthComplProj Φ` have zero left product. -/
theorem IsUnitVec.pureState_mul_orthComplProj [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) :
    pureState Φ * orthComplProj Φ = 0 := by
  rw [orthComplProj_def, mul_sub, mul_one, hΦ.pureState_mul_self, sub_self]

/-- For a unit vector `Φ`, `orthComplProj Φ` and `pureState Φ` have zero right product. -/
theorem IsUnitVec.orthComplProj_mul_pureState [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) :
    orthComplProj Φ * pureState Φ = 0 := by
  rw [orthComplProj_def, sub_mul, one_mul, hΦ.pureState_mul_self, sub_self]

/-- For a unit vector `Φ`, `orthComplProj Φ` is idempotent. -/
theorem IsUnitVec.orthComplProj_mul_self [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) :
    orthComplProj Φ * orthComplProj Φ = orthComplProj Φ := by
  calc
    orthComplProj Φ * orthComplProj Φ
        = orthComplProj Φ * (1 - pureState Φ) := by rfl
    _ = orthComplProj Φ - orthComplProj Φ * pureState Φ := by rw [mul_sub, mul_one]
    _ = orthComplProj Φ := by rw [hΦ.orthComplProj_mul_pureState, sub_zero]

/-- For a unit vector `Φ`, `orthComplProj Φ` is positive semidefinite. -/
theorem IsUnitVec.posSemidef_orthComplProj [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) :
    (orthComplProj Φ).PosSemidef := by
  rw [← hΦ.orthComplProj_mul_self]
  nth_rw 1 [← conjTranspose_orthComplProj Φ]
  exact posSemidef_conjTranspose_mul_self (orthComplProj Φ)

@[simp]
theorem pureState_add_orthComplProj [DecidableEq n] (Φ : n → 𝕜) :
    pureState Φ + orthComplProj Φ = 1 :=
  add_sub_cancel (pureState Φ) 1

/-- The regularized pure-state operator $|\Phi\rangle\langle\Phi| + \epsilon P$, where
$P = 1 - |\Phi\rangle\langle\Phi|$ is the orthogonal projection onto $\Phi^\perp$. -/
def regPureState [DecidableEq n] (Φ : n → 𝕜) (ε : ℝ) : Matrix n n 𝕜 :=
  pureState Φ + ε • orthComplProj Φ

/-- Definitional expansion of `regPureState`. -/
theorem regPureState_def [DecidableEq n] (Φ : n → 𝕜) (ε : ℝ) :
    regPureState Φ ε = pureState Φ + ε • orthComplProj Φ := by rfl

@[simp]
theorem regPureState_zero [DecidableEq n] (Φ : n → 𝕜) :
    regPureState Φ 0 = pureState Φ := by
  simp [regPureState_def]

@[simp]
theorem regPureState_one [DecidableEq n] (Φ : n → 𝕜) :
    regPureState Φ 1 = 1 := by
  simp [regPureState_def]

@[simp]
theorem conjTranspose_regPureState [DecidableEq n] (Φ : n → 𝕜) (ε : ℝ) :
    (regPureState Φ ε)ᴴ = regPureState Φ ε := by
  rw [regPureState_def, RCLike.real_smul_eq_coe_smul (K := 𝕜), conjTranspose_add,
    conjTranspose_pureState, conjTranspose_smul, RCLike.star_def, RCLike.conj_ofReal,
    conjTranspose_orthComplProj, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- The regularized operator `regPureState Φ ε` is Hermitian for every real `ε`. -/
theorem isHermitian_regPureState [DecidableEq n] (Φ : n → 𝕜) (ε : ℝ) :
    (regPureState Φ ε).IsHermitian :=
  conjTranspose_regPureState Φ ε

/-- Multiplicative law for `regPureState`: since $|\Phi\rangle\langle\Phi|$ and $P$ are orthogonal
idempotents, $X_{23}(\epsilon_1) X_{23}(\epsilon_2) = |\Phi\rangle\langle\Phi| +
(\epsilon_1 \epsilon_2) P$. -/
theorem IsUnitVec.regPureState_mul_regPureState [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) (ε₁ ε₂ : ℝ) :
    regPureState Φ ε₁ * regPureState Φ ε₂ = regPureState Φ (ε₁ * ε₂) := by
  simp only [regPureState_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    hΦ.pureState_mul_self, hΦ.pureState_mul_orthComplProj, hΦ.orthComplProj_mul_pureState,
    hΦ.orthComplProj_mul_self, smul_zero, add_zero, zero_add, smul_smul, mul_comm ε₂ ε₁]

/-- For a unit vector `Φ` and `0 ≤ ε`, `regPureState Φ ε` is positive semidefinite. -/
theorem IsUnitVec.posSemidef_regPureState [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) {ε : ℝ} (hε : 0 ≤ ε) :
    (regPureState Φ ε).PosSemidef :=
  (posSemidef_pureState Φ).add (hΦ.posSemidef_orthComplProj.smul hε)

/-- For a unit vector `Φ` and `ε ≠ 0`, `regPureState Φ ε` is invertible. -/
theorem IsUnitVec.isUnit_regPureState [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (regPureState Φ ε) := by
  refine ⟨⟨regPureState Φ ε, regPureState Φ ε⁻¹, ?_, ?_⟩, rfl⟩
  · rw [hΦ.regPureState_mul_regPureState, mul_inv_cancel₀ hε, regPureState_one]
  · rw [hΦ.regPureState_mul_regPureState, inv_mul_cancel₀ hε, regPureState_one]

/-- For a unit vector `Φ` and `0 < ε`, `regPureState Φ ε` is positive definite. -/
theorem IsUnitVec.posDef_regPureState [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) {ε : ℝ} (hε : 0 < ε) :
    (regPureState Φ ε).PosDef := by
  set M := regPureState Φ (Real.sqrt ε)
  have hsq : Mᴴ * M = regPureState Φ ε := by
    rw [conjTranspose_regPureState, hΦ.regPureState_mul_regPureState, Real.mul_self_sqrt hε.le]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_regPureState Φ ε, fun x hx ↦ ?_⟩
  have hMx : M *ᵥ x ≠ 0 := by
    intro h0
    have hinv : regPureState Φ (Real.sqrt ε)⁻¹ *ᵥ (M *ᵥ x) = x := by
      rw [mulVec_mulVec, hΦ.regPureState_mul_regPureState,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', regPureState_one, one_mulVec]
    rw [h0, mulVec_zero] at hinv
    exact hx hinv.symm
  rw [← hsq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  have h1 := (posDef_iff_dotProduct_mulVec.mp (PosDef.one (n := n) (R := 𝕜))).2 hMx
  simpa only [one_mulVec] using h1

/-- For a unit vector `Φ` and $\epsilon \ne 0$, the inverse of
$|\Phi\rangle\langle\Phi| + \epsilon P$ is $|\Phi\rangle\langle\Phi| + \epsilon^{-1} P$. -/
theorem IsUnitVec.inv_regPureState [Fintype n] [DecidableEq n] {Φ : n → 𝕜}
    (hΦ : IsUnitVec Φ) {ε : ℝ} (hε : ε ≠ 0) :
    (regPureState Φ ε)⁻¹ = regPureState Φ ε⁻¹ := by
  apply inv_eq_right_inv
  rw [hΦ.regPureState_mul_regPureState, mul_inv_cancel₀ hε, regPureState_one]

end PureStates

/-! ### 2. Bipartite vector-matrix dictionary, Schmidt decomposition (`\eqref{Schmidt}`,
`\eqref{Sc}`), marginal rank equality, and marginal entropy equality (`\eqref{EqEnt}`) -/

section BipartiteMatrixDefs

variable {𝕜 m n : Type*}

/-- The `m × n` coefficient matrix associated with a bipartite state vector `Φ : m × n → 𝕜`. -/
def bipartiteMatrix (Φ : m × n → 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦ Φ (i, j)

/-- Definitional expansion of `bipartiteMatrix`. -/
theorem bipartiteMatrix_def (Φ : m × n → 𝕜) :
    bipartiteMatrix Φ = Matrix.of fun i j ↦ Φ (i, j) := by rfl

@[simp, grind =]
theorem bipartiteMatrix_apply (Φ : m × n → 𝕜) (i : m) (j : n) :
    bipartiteMatrix Φ i j = Φ (i, j) := by rfl

end BipartiteMatrixDefs

section BipartiteSchmidt

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- The tensor product of two vectors `u : m → 𝕜` and `v : n → 𝕜` viewed as a vector on `m × n`. -/
def vecTensor (u : m → 𝕜) (v : n → 𝕜) : m × n → 𝕜 :=
  fun ij ↦ u ij.1 * v ij.2

/-- Definitional expansion of `vecTensor`. -/
theorem vecTensor_def (u : m → 𝕜) (v : n → 𝕜) :
    vecTensor u v = fun ij ↦ u ij.1 * v ij.2 := by rfl

@[simp, grind =]
theorem vecTensor_apply (u : m → 𝕜) (v : n → 𝕜) (i : m) (j : n) :
    vecTensor u v (i, j) = u i * v j := by rfl

@[simp]
theorem pureState_vecTensor (u : m → 𝕜) (v : n → 𝕜) :
    pureState (vecTensor u v) = pureState u ⊗ₖ pureState v := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [pureState_apply, vecTensor_apply, kronecker_apply, star_mul']
  ring

@[simp]
theorem star_vecTensor_dotProduct_vecTensor [Fintype m] [Fintype n]
    (u₁ u₂ : m → 𝕜) (v₁ v₂ : n → 𝕜) :
    star (vecTensor u₁ v₁) ⬝ᵥ vecTensor u₂ v₂ = (star u₁ ⬝ᵥ u₂) * (star v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, vecTensor_apply, star_mul']
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The first reduced matrix $\rho_{\mathcal{H}} =
\mathrm{tr}_{\mathcal{K}}[|\Phi\rangle\langle\Phi|]$ of a pure bipartite state is
$F F^{\mathrm{H}}$, where $F = \mathrm{bipartiteMatrix}\ \Phi$. -/
theorem partialTraceRight_pureState [Fintype n] (Φ : m × n → 𝕜) :
    (pureState Φ).partialTraceRight = bipartiteMatrix Φ * (bipartiteMatrix Φ)ᴴ := by
  ext i₁ i₂
  simp [Matrix.mul_apply]

/-- The second reduced matrix $\rho_{\mathcal{K}} =
\mathrm{tr}_{\mathcal{H}}[|\Phi\rangle\langle\Phi|]$ of a pure bipartite state is
$F^{\mathrm{T}} (F^{\mathrm{T}})^{\mathrm{H}} = (F^{\mathrm{H}} F)^{\mathrm{T}}$, where
$F = \mathrm{bipartiteMatrix}\ \Phi$. -/
theorem partialTraceLeft_pureState [Fintype m] (Φ : m × n → 𝕜) :
    (pureState Φ).partialTraceLeft = ((bipartiteMatrix Φ)ᴴ * bipartiteMatrix Φ)ᵀ := by
  ext j₁ j₂
  simp [Matrix.mul_apply, mul_comm]

/-- The two partial traces $\rho_{\mathcal{H}}$ and $\rho_{\mathcal{K}}$ of any rank-one bipartite
operator $|\Phi\rangle\langle\Phi|$ have the same rank. -/
theorem rank_partialTraceRight_pureState_eq_rank_partialTraceLeft [Fintype m] [Fintype n]
    (Φ : m × n → 𝕜) :
    (pureState Φ).partialTraceRight.rank = (pureState Φ).partialTraceLeft.rank := by
  rw [partialTraceRight_pureState, partialTraceLeft_pureState, rank_transpose,
    rank_self_mul_conjTranspose, rank_conjTranspose_mul_self]

/-- Since the two partial traces of a bipartite rank-one operator $|\Phi\rangle\langle\Phi|$ have
equal rank, invertibility of the second partial trace $\mathrm{tr}_1[|\Phi\rangle\langle\Phi|]$
forces $|n| \le |m|$. -/
theorem card_le_card_of_isUnit_partialTraceLeft_pureState [Fintype m] [Fintype n] [DecidableEq n]
    (Φ : m × n → 𝕜) (h : IsUnit (pureState Φ).partialTraceLeft) :
    Fintype.card n ≤ Fintype.card m := by
  calc
    Fintype.card n = (pureState Φ).partialTraceLeft.rank := (Matrix.rank_of_isUnit _ h).symm
    _ = (pureState Φ).partialTraceRight.rank :=
      (rank_partialTraceRight_pureState_eq_rank_partialTraceLeft Φ).symm
    _ ≤ Fintype.card m := Matrix.rank_le_card_height _

private lemma transpose_pow_self [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) (k : ℕ) :
    (A ^ k)ᵀ = (Aᵀ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', transpose_mul, ih, ← pow_succ]

private lemma transpose_aeval_self [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) (p : 𝕜[X]) :
    (aeval A p)ᵀ = aeval (Aᵀ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      transpose_smul, transpose_pow_self]

private lemma cfc_transpose [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (Aᵀ) = (cfc f A)ᵀ := by
  classical
  have hAT : Aᵀ.IsHermitian := hA.transpose
  set s : Finset ℝ := A.finite_real_spectrum.toFinset ∪ Aᵀ.finite_real_spectrum.toFinset
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hA' : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have hAT' : cfc f (Aᵀ) = aeval (Aᵀ) (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q (Aᵀ) hAT.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  rw [hA', hAT', transpose_aeval_self]

/-- Transposing a Hermitian matrix preserves its von Neumann entropy. -/
theorem vonNeumannEntropy_transpose [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    (Aᵀ).vonNeumannEntropy = A.vonNeumannEntropy := by
  rw [vonNeumannEntropy_def, vonNeumannEntropy_def, cfc_transpose hA, trace_transpose]

/-- For any rectangular matrix `F : Matrix m n 𝕜`, the Gram matrices `F * Fᴴ` and `Fᴴ * F` have
equal von Neumann entropy. -/
theorem vonNeumannEntropy_mul_conjTranspose_eq_conjTranspose_mul [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m n 𝕜) :
    (F * Fᴴ).vonNeumannEntropy = (Fᴴ * F).vonNeumannEntropy := by
  set B : Matrix m m 𝕜 := F * Fᴴ
  set C : Matrix n n 𝕜 := Fᴴ * F
  have hB : B.IsHermitian := (posSemidef_self_mul_conjTranspose F).isHermitian
  have hC : C.IsHermitian := (posSemidef_conjTranspose_mul_self F).isHermitian
  have hBF : B * F = F * C := Matrix.mul_assoc F Fᴴ F
  have hcfc : cfc (fun x : ℝ ↦ -Real.log x) B * F = F * cfc (fun x : ℝ ↦ -Real.log x) C :=
    hB.cfc_mul_eq_mul_cfc hC hBF (fun x : ℝ ↦ -Real.log x)
  have htr : (cfc (fun x : ℝ ↦ -Real.log x) B * B).trace =
      (cfc (fun x : ℝ ↦ -Real.log x) C * C).trace := by
    calc
      (cfc (fun x : ℝ ↦ -Real.log x) B * B).trace
          = (cfc (fun x : ℝ ↦ -Real.log x) B * F * Fᴴ).trace := by
            simp only [B, Matrix.mul_assoc]
      _ = (F * cfc (fun x : ℝ ↦ -Real.log x) C * Fᴴ).trace := by rw [hcfc]
      _ = (C * cfc (fun x : ℝ ↦ -Real.log x) C).trace := by
        rw [trace_mul_cycle]
      _ = (cfc (fun x : ℝ ↦ -Real.log x) C * C).trace :=
        trace_mul_comm C (cfc (fun x : ℝ ↦ -Real.log x) C)
  have hfun : (fun x : ℝ ↦ -Real.log x * x) = Real.negMulLog := by
    ext x
    simp [Real.negMulLog, mul_comm]
  rw [vonNeumannEntropy_def, vonNeumannEntropy_def, ← hfun, ← hB.cfc_mul, ← hC.cfc_mul, htr]

/-- For any bipartite vector $\Phi : m \times n \to \mathbb{k}$, the two reduced matrices
$\rho_{\mathcal{H}} = \mathrm{tr}_{\mathcal{K}}[|\Phi\rangle\langle\Phi|]$ and
$\rho_{\mathcal{K}} = \mathrm{tr}_{\mathcal{H}}[|\Phi\rangle\langle\Phi|]$ have equal von Neumann
entropy $S(\rho_{\mathcal{H}}) = S(\rho_{\mathcal{K}})$. -/
theorem vonNeumannEntropy_partialTraceRight_pureState_eq_partialTraceLeft
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (Φ : m × n → 𝕜) :
    (pureState Φ).partialTraceRight.vonNeumannEntropy =
      (pureState Φ).partialTraceLeft.vonNeumannEntropy := by
  rw [partialTraceRight_pureState, partialTraceLeft_pureState,
    vonNeumannEntropy_transpose (posSemidef_conjTranspose_mul_self (bipartiteMatrix Φ)).isHermitian,
    vonNeumannEntropy_mul_conjTranspose_eq_conjTranspose_mul]

/-- **Schmidt decomposition**: for any unit vector $\Phi : m \times n \to \mathbb{k}$
(`IsUnitVec Φ`), let $\rho_{\mathcal{H}} = \mathrm{tr}_{\mathcal{K}}[|\Phi\rangle\langle\Phi|]$
and $\rho_{\mathcal{K}} = \mathrm{tr}_{\mathcal{H}}[|\Phi\rangle\langle\Phi|]$. On the
positive-eigenvalue support subtype
`S = {j : m // 0 < (posSemidef_pureState Φ).partialTraceRight.isHermitian.eigenvalues j}`, there
exist positive weights $\lambda : S \to \mathbb{R}$ summing to $1$ and orthonormal families
$u : S \to \mathrm{EuclideanSpace}\ \mathbb{k}\ m$ and
$v : S \to \mathrm{EuclideanSpace}\ \mathbb{k}\ n$ such that
$\Phi = \sum_{j : S} (\sqrt{\lambda_j} : \mathbb{k}) \bullet (u_j \otimes v_j)$,
$\rho_{\mathcal{H}} = \sum_{j : S} \lambda_j \bullet |u_j\rangle\langle u_j|$, and
$\rho_{\mathcal{K}} = \sum_{j : S} \lambda_j \bullet |v_j\rangle\langle v_j|$. -/
theorem exists_schmidt_decomposition [Fintype m] [DecidableEq m] [Fintype n]
    {Φ : m × n → 𝕜} (hΦ : IsUnitVec Φ) :
    let hρ : (pureState Φ).partialTraceRight.PosSemidef :=
      (posSemidef_pureState Φ).partialTraceRight
    let S := {j : m // 0 < hρ.isHermitian.eigenvalues j}
    ∃ (lam : S → ℝ) (u : S → EuclideanSpace 𝕜 m) (v : S → EuclideanSpace 𝕜 n),
      (∀ j : S, 0 < lam j) ∧
      (∑ j : S, lam j = 1) ∧
      Orthonormal 𝕜 u ∧
      Orthonormal 𝕜 v ∧
      Φ = ∑ j : S, ((Real.sqrt (lam j) : ℝ) : 𝕜) • vecTensor (u j).ofLp (v j).ofLp ∧
      (pureState Φ).partialTraceRight = ∑ j : S, lam j • pureState (u j).ofLp ∧
      (pureState Φ).partialTraceLeft = ∑ j : S, lam j • pureState (v j).ofLp := by
  classical
  intro hρ S
  set b := hρ.isHermitian.eigenvectorBasis
  set ev := hρ.isHermitian.eigenvalues
  set F := bipartiteMatrix Φ
  let lam : S → ℝ := fun j ↦ ev j.1
  let u : S → EuclideanSpace 𝕜 m := fun j ↦ b j.1
  let w : m → (n → 𝕜) := fun j i₃ ↦ (Fᴴ *ᵥ (b j).ofLp) i₃
  let v : S → EuclideanSpace 𝕜 n := fun j ↦
    WithLp.toLp 2 (fun i₃ ↦ (((Real.sqrt (lam j))⁻¹ : ℝ) : 𝕜) * star (w j.1 i₃))
  have hw_inner (j₁ j₂ : m) :
      star (w j₁) ⬝ᵥ w j₂ = if j₁ = j₂ then (ev j₁ : 𝕜) else 0 := by
    have hmul : star (w j₁) ⬝ᵥ w j₂ = star (b j₁).ofLp ⬝ᵥ ((F * Fᴴ) *ᵥ (b j₂).ofLp) := by
      calc
        star (w j₁) ⬝ᵥ w j₂ = (star (b j₁).ofLp ᵥ* F) ⬝ᵥ (Fᴴ *ᵥ (b j₂).ofLp) := by
          simp only [w, star_mulVec, conjTranspose_conjTranspose]
        _ = star (b j₁).ofLp ⬝ᵥ (F *ᵥ (Fᴴ *ᵥ (b j₂).ofLp)) := (dotProduct_mulVec _ _ _).symm
        _ = star (b j₁).ofLp ⬝ᵥ ((F * Fᴴ) *ᵥ (b j₂).ofLp) := by rw [mulVec_mulVec]
    have hbasis_inner : star (b j₁).ofLp ⬝ᵥ (b j₂).ofLp = if j₁ = j₂ then 1 else 0 := by
      have horth := orthonormal_iff_ite.mp b.orthonormal j₁ j₂
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at horth
    rw [hmul, ← partialTraceRight_pureState, hρ.isHermitian.mulVec_eigenvectorBasis j₂,
      dotProduct_smul, hbasis_inner]
    split_ifs with h
    · subst h; simp [ev, RCLike.real_smul_eq_coe_mul]
    · simp
  have hw_zero (j : m) (hj : ¬ 0 < ev j) : w j = 0 := by
    have hj0 : ev j = 0 := le_antisymm (not_lt.mp hj) (hρ.eigenvalues_nonneg j)
    have hnorm : star (w j) ⬝ᵥ w j = 0 := by simp [hw_inner j j, hj0]
    exact dotProduct_star_self_eq_zero.mp hnorm
  have hbasis : (∑ j : m, pureState (b j).ofLp) = 1 := by
    have hU : (hρ.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) *
        star (hρ.isHermitian.eigenvectorUnitary : Matrix m m 𝕜) = 1 :=
      Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
    ext r s
    have hrs := congr_fun₂ hU r s
    rw [Matrix.mul_apply] at hrs
    rw [Matrix.sum_apply, ← hrs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pureState_apply, b, IsHermitian.eigenvectorUnitary_apply, RCLike.star_def]
  refine ⟨lam, u, v, fun j ↦ j.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      ∑ j : S, lam j = ∑ j ∈ Finset.univ.filter (fun j : m ↦ 0 < ev j), ev j :=
        (Finset.sum_subtype (Finset.univ.filter (fun j : m ↦ 0 < ev j))
          (fun _ ↦ by simp [ev]) ev).symm
      _ = ∑ j : m, ev j := by
        refine Finset.sum_filter_of_ne fun j _ hj ↦ ?_
        by_contra hlt
        exact hj (le_antisymm (not_lt.mp hlt) (hρ.eigenvalues_nonneg j))
      _ = RCLike.re (pureState Φ).partialTraceRight.trace := by
        have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
        simpa [ev, RCLike.ofReal_re] using htr.symm
      _ = 1 := by
        rw [trace_partialTraceRight, trace_pureState, hΦ.star_dotProduct_self, RCLike.one_re]
  · exact b.orthonormal.comp Subtype.val Subtype.val_injective
  · rw [orthonormal_iff_ite]
    intro j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hdot : star (v j₁).ofLp ⬝ᵥ (v j₂).ofLp =
        (((Real.sqrt (lam j₁))⁻¹ : ℝ) : 𝕜) * (((Real.sqrt (lam j₂))⁻¹ : ℝ) : 𝕜) *
          (star (w j₂.1) ⬝ᵥ w j₁.1) := by
      simp only [v, dotProduct, Pi.star_apply, star_mul', RCLike.star_def]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
      rw [RCLike.conj_ofReal, starRingEnd_self_apply]
      ring
    rw [hdot, hw_inner j₂.1 j₁.1]
    by_cases h : j₁ = j₂
    · subst h
      have hpos : 0 < lam j₁ := j₁.2
      have hsqrt : (Real.sqrt (lam j₁) : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      simp only [↓reduceIte, RCLike.ofReal_inv]
      calc
        (Real.sqrt (lam j₁) : 𝕜)⁻¹ * (Real.sqrt (lam j₁) : 𝕜)⁻¹ * (lam j₁ : 𝕜)
            = (Real.sqrt (lam j₁) : 𝕜)⁻¹ * (Real.sqrt (lam j₁) : 𝕜)⁻¹ *
                ((Real.sqrt (lam j₁) : 𝕜) * (Real.sqrt (lam j₁) : 𝕜)) := by
              rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hpos.le]
        _ = 1 := by
          field_simp [hsqrt]
    · have hval : j₂.1 ≠ j₁.1 := fun h' ↦ h (Subtype.ext h'.symm)
      simp [h, hval]
  · ext ⟨i₂, i₃⟩
    simp only [Finset.sum_apply, Pi.smul_apply, vecTensor_apply, smul_eq_mul, u, v]
    have hterm (j : S) :
        ((Real.sqrt (lam j) : ℝ) : 𝕜) * ((b j.1).ofLp i₂ *
          ((((Real.sqrt (lam j))⁻¹ : ℝ) : 𝕜) * star (w j.1 i₃))) =
        (b j.1).ofLp i₂ * star (w j.1 i₃) := by
      have hsqrt : ((Real.sqrt (lam j) : ℝ) : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr j.2).ne'
      rw [RCLike.ofReal_inv]
      calc
        ((Real.sqrt (lam j) : ℝ) : 𝕜) * ((b j.1).ofLp i₂ *
            (((Real.sqrt (lam j) : ℝ) : 𝕜)⁻¹ * star (w j.1 i₃)))
            = (((Real.sqrt (lam j) : ℝ) : 𝕜) * ((Real.sqrt (lam j) : ℝ) : 𝕜)⁻¹) *
                ((b j.1).ofLp i₂ * star (w j.1 i₃)) := by ring
        _ = (b j.1).ofLp i₂ * star (w j.1 i₃) := by
          rw [mul_inv_cancel₀ hsqrt, one_mul]
    simp_rw [hterm]
    have hsum_S :
        ∑ j : S, (b j.1).ofLp i₂ * star (w j.1 i₃) =
          ∑ j : m, (b j).ofLp i₂ * star (w j i₃) := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun j : m ↦ 0 < ev j))
        (fun _ ↦ by simp [ev]) (fun j : m ↦ (b j).ofLp i₂ * star (w j i₃))]
      refine Finset.sum_filter_of_ne fun j _ hj ↦ ?_
      by_contra hlt
      exact hj (by simp [hw_zero j hlt])
    rw [hsum_S]
    have hF : ((∑ j : m, pureState (b j).ofLp) * F) i₂ i₃ = Φ (i₂, i₃) := by
      rw [hbasis, Matrix.one_mul]; rfl
    rw [← hF, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, F, Matrix.mul_apply, pureState_apply, mulVec, dotProduct, conjTranspose_apply,
      star_sum, star_mul', star_star, bipartiteMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · have hspec := hρ.isHermitian.spectral_theorem
    have hsum_all : (pureState Φ).partialTraceRight = ∑ j : m, ev j • pureState (b j).ofLp := by
      ext r s
      have hrs := congr_fun₂ hspec r s
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
        IsHermitian.eigenvectorUnitary_apply, star_apply, RCLike.star_def,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Function.comp_apply] at hrs
      rw [hrs, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_apply, pureState_apply, RCLike.real_smul_eq_coe_mul, RCLike.star_def]
      ring
    conv_lhs => rw [hsum_all]
    symm
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j : m ↦ 0 < ev j))
      (fun _ ↦ by simp [ev]) (fun j : m ↦ ev j • pureState (b j).ofLp)]
    refine Finset.sum_filter_of_ne fun j _ hj ↦ ?_
    by_contra hlt
    have hj0 : ev j = 0 := le_antisymm (not_lt.mp hlt) (hρ.eigenvalues_nonneg j)
    exact hj (by simp [hj0])
  · ext i₃ j₃
    simp only [Matrix.sum_apply, v]
    have hterm (j : S) :
        (lam j • pureState (WithLp.toLp 2 (fun i ↦ (((Real.sqrt (lam j))⁻¹ : ℝ) : 𝕜) *
          star (w j.1 i))).ofLp) i₃ j₃ =
        star (w j.1 i₃) * w j.1 j₃ := by
      have hpos : 0 < lam j := j.2
      have hsqrt : ((Real.sqrt (lam j) : ℝ) : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
      rw [Matrix.smul_apply, pureState_apply, RCLike.real_smul_eq_coe_mul, WithLp.ofLp_toLp,
        star_mul', star_star, RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_inv]
      calc
        ((lam j : ℝ) : 𝕜) * (((Real.sqrt (lam j) : 𝕜)⁻¹ * (starRingEnd 𝕜) (w j.1 i₃)) *
            ((Real.sqrt (lam j) : 𝕜)⁻¹ * w j.1 j₃))
            = (((Real.sqrt (lam j) : 𝕜) * (Real.sqrt (lam j) : 𝕜)) *
                ((Real.sqrt (lam j) : 𝕜)⁻¹ * (Real.sqrt (lam j) : 𝕜)⁻¹)) *
                ((starRingEnd 𝕜) (w j.1 i₃) * w j.1 j₃) := by
              rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hpos.le]
              ring
        _ = star (w j.1 i₃) * w j.1 j₃ := by
          rw [RCLike.star_def]
          field_simp [hsqrt]
    simp_rw [hterm]
    have hsum_S :
        ∑ j : S, star (w j.1 i₃) * w j.1 j₃ = ∑ j : m, star (w j i₃) * w j j₃ := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun j : m ↦ 0 < ev j))
        (fun _ ↦ by simp [ev]) (fun j : m ↦ star (w j i₃) * w j j₃)]
      refine Finset.sum_filter_of_ne fun j _ hj ↦ ?_
      by_contra hlt
      exact hj (by simp [hw_zero j hlt])
    rw [hsum_S]
    have hL : (pureState Φ).partialTraceLeft i₃ j₃ = (Fᴴ * F) j₃ i₃ := by
      rw [partialTraceLeft_pureState, transpose_apply]
    have hFF : (Fᴴ * F) j₃ i₃ = (∑ j : m, Fᴴ * pureState (b j).ofLp * F) j₃ i₃ := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hbasis, Matrix.mul_one]
    rw [hL, hFF, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', star_star,
      Matrix.mul_apply, pureState_apply]
    trans ∑ x : m, ∑ k : m,
        star (F k j₃) * ((b j).ofLp k * star ((b j).ofLp x)) * F x i₃
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring

end BipartiteSchmidt

/-! ### 3. Tripartite partial traces, purification (`\eqref{IDENT}`), and Araki–Lieb equivalence
(`\eqref{SSA}` $\leftrightarrow$ `\eqref{LKH3}`) -/

section TripartiteTraceDefs

variable {R d₁ d₂ d₃ : Type*}

/-- Canonical associativity equivalence `(d₁ × d₂) × d₃ ≃ d₁ × d₂ × d₃` (`Equiv.prodAssoc`). -/
def triAssoc (d₁ d₂ d₃ : Type*) : (d₁ × d₂) × d₃ ≃ d₁ × d₂ × d₃ :=
  Equiv.prodAssoc d₁ d₂ d₃

/-- Definitional expansion of `triAssoc`. -/
theorem triAssoc_def (d₁ d₂ d₃ : Type*) :
    triAssoc d₁ d₂ d₃ = Equiv.prodAssoc d₁ d₂ d₃ := by rfl

@[simp, grind =]
theorem triAssoc_apply (p : (d₁ × d₂) × d₃) :
    triAssoc d₁ d₂ d₃ p = (p.1.1, (p.1.2, p.2)) := by rfl

@[simp, grind =]
theorem triAssoc_symm_apply (p : d₁ × d₂ × d₃) :
    (triAssoc d₁ d₂ d₃).symm p = ((p.1, p.2.1), p.2.2) := by rfl

variable [AddCommMonoid R]

/-- The partial trace $\rho_{12} = \mathrm{tr}_3[\rho_{123}]$ over the third subsystem
$\mathcal{H}_3$ of a tripartite matrix on $d_1 \times d_2 \times d_3$. -/
def partialTrace3 [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) : Matrix (d₁ × d₂) (d₁ × d₂) R :=
  (ρ₁₂₃.submatrix (triAssoc d₁ d₂ d₃) (triAssoc d₁ d₂ d₃)).partialTraceRight

/-- Definitional expansion of `partialTrace3`. -/
theorem partialTrace3_def [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    partialTrace3 ρ₁₂₃ =
      (ρ₁₂₃.submatrix (triAssoc d₁ d₂ d₃) (triAssoc d₁ d₂ d₃)).partialTraceRight := by rfl

@[simp, grind =]
theorem partialTrace3_apply [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) (i j : d₁ × d₂) :
    partialTrace3 ρ₁₂₃ i j = ∑ k₃ : d₃, ρ₁₂₃ (i.1, (i.2, k₃)) (j.1, (j.2, k₃)) := by
  simp [partialTrace3_def]

/-- The partial trace $\rho_{23} = \mathrm{tr}_1[\rho_{123}]$ over the first subsystem
$\mathcal{H}_1$ of a tripartite matrix on $d_1 \times d_2 \times d_3$. -/
def partialTrace1 [Fintype d₁]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) : Matrix (d₂ × d₃) (d₂ × d₃) R :=
  ρ₁₂₃.partialTraceLeft

/-- Definitional expansion of `partialTrace1`. -/
theorem partialTrace1_def [Fintype d₁]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    partialTrace1 ρ₁₂₃ = ρ₁₂₃.partialTraceLeft := by rfl

@[simp, grind =]
theorem partialTrace1_apply [Fintype d₁]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) (i j : d₂ × d₃) :
    partialTrace1 ρ₁₂₃ i j = ∑ k₁ : d₁, ρ₁₂₃ (k₁, i) (k₁, j) := by
  simp [partialTrace1_def]

/-- The first single-site marginal $\rho_1 = \mathrm{tr}_2[\rho_{12}] =
\mathrm{tr}_{23}[\rho_{123}]$. -/
def marginal1 [Fintype d₂] [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) : Matrix d₁ d₁ R :=
  (partialTrace3 ρ₁₂₃).partialTraceRight

/-- Definitional expansion of `marginal1`. -/
theorem marginal1_def [Fintype d₂] [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    marginal1 ρ₁₂₃ = (partialTrace3 ρ₁₂₃).partialTraceRight := by rfl

/-- Consistency identity $\mathrm{tr}_2[\mathrm{tr}_3[\rho_{123}]] =
\mathrm{tr}_{23}[\rho_{123}]$. -/
@[simp, grind =]
theorem marginal1_eq_partialTraceRight [Fintype d₂] [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    marginal1 ρ₁₂₃ = ρ₁₂₃.partialTraceRight := by
  ext i₁ j₁
  simp [marginal1_def, Fintype.sum_prod_type]

/-- The second single-site marginal $\rho_2 = \mathrm{tr}_1[\rho_{12}] =
\mathrm{tr}_3[\rho_{23}]$. -/
def marginal2 [Fintype d₁] [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) : Matrix d₂ d₂ R :=
  (partialTrace3 ρ₁₂₃).partialTraceLeft

/-- Definitional expansion of `marginal2`. -/
theorem marginal2_def [Fintype d₁] [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    marginal2 ρ₁₂₃ = (partialTrace3 ρ₁₂₃).partialTraceLeft := by rfl

/-- Consistency identity $\mathrm{tr}_1[\mathrm{tr}_3[\rho_{123}]] =
\mathrm{tr}_3[\mathrm{tr}_1[\rho_{123}]]$. -/
@[simp, grind =]
theorem marginal2_eq_partialTraceRight_partialTrace1 [Fintype d₁] [Fintype d₃]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    marginal2 ρ₁₂₃ = (partialTrace1 ρ₁₂₃).partialTraceRight := by
  ext i₂ j₂
  simp only [marginal2_def, partialTraceLeft_apply, partialTrace3_apply,
    partialTraceRight_apply, partialTrace1_apply]
  exact Finset.sum_comm

/-- The third single-site marginal $\rho_3 = \mathrm{tr}_2[\rho_{23}] =
\mathrm{tr}_{12}[\rho_{123}]$. -/
def marginal3 [Fintype d₁] [Fintype d₂]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) : Matrix d₃ d₃ R :=
  (partialTrace1 ρ₁₂₃).partialTraceLeft

/-- Definitional expansion of `marginal3`. -/
theorem marginal3_def [Fintype d₁] [Fintype d₂]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    marginal3 ρ₁₂₃ = (partialTrace1 ρ₁₂₃).partialTraceLeft := by rfl

/-- Consistency identity $\mathrm{tr}_2[\mathrm{tr}_1[\rho_{123}]] =
\mathrm{tr}_{12}[\rho_{123}]$. -/
@[simp, grind =]
theorem marginal3_eq_partialTraceLeft_submatrix [Fintype d₁] [Fintype d₂]
    (ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) R) :
    marginal3 ρ₁₂₃ =
      (ρ₁₂₃.submatrix (triAssoc d₁ d₂ d₃) (triAssoc d₁ d₂ d₃)).partialTraceLeft := by
  ext i₃ j₃
  simp only [marginal3_def, partialTrace1_def, partialTraceLeft_apply, submatrix_apply,
    triAssoc_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

end TripartiteTraceDefs

section TripartiteAndPurification

variable {𝕜 d₁ d₂ d₃ : Type*} [RCLike 𝕜]

/-- Partial trace over the third subsystem preserves positive semidefiniteness. -/
theorem posSemidef_partialTrace3 [Fintype d₃]
    {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.PosSemidef) : (partialTrace3 ρ₁₂₃).PosSemidef :=
  (hρ.submatrix (triAssoc d₁ d₂ d₃)).partialTraceRight

/-- Partial trace over the first subsystem preserves positive semidefiniteness. -/
theorem posSemidef_partialTrace1 [Fintype d₁]
    {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.PosSemidef) : (partialTrace1 ρ₁₂₃).PosSemidef :=
  hρ.partialTraceLeft

variable [Fintype d₁] [Fintype d₂] [Fintype d₃]

/-- Partial trace over the third subsystem maps tripartite density matrices to bipartite density
matrices. -/
theorem isDensityMatrix_partialTrace3 {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.IsDensityMatrix) : (partialTrace3 ρ₁₂₃).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posSemidef_partialTrace3 hρ.posSemidef, ?_⟩
  rw [partialTrace3_def, trace_partialTraceRight]
  exact ((isDensityMatrix_submatrix_equiv (triAssoc d₁ d₂ d₃)).mpr hρ).trace

/-- Partial trace over the first subsystem maps tripartite density matrices to bipartite density
matrices. -/
theorem isDensityMatrix_partialTrace1 {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.IsDensityMatrix) : (partialTrace1 ρ₁₂₃).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨hρ.posSemidef.partialTraceLeft, (trace_partialTraceLeft ρ₁₂₃).trans hρ.trace⟩

/-- The first single-site marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginal1 {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.IsDensityMatrix) : (marginal1 ρ₁₂₃).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨(isDensityMatrix_partialTrace3 hρ).posSemidef.partialTraceRight,
      (trace_partialTraceRight _).trans (isDensityMatrix_partialTrace3 hρ).trace⟩

/-- The second single-site marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginal2 {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.IsDensityMatrix) : (marginal2 ρ₁₂₃).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨(isDensityMatrix_partialTrace3 hρ).posSemidef.partialTraceLeft,
      (trace_partialTraceLeft _).trans (isDensityMatrix_partialTrace3 hρ).trace⟩

/-- The third single-site marginal of a tripartite density matrix is a density matrix. -/
theorem isDensityMatrix_marginal3 {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜}
    (hρ : ρ₁₂₃.IsDensityMatrix) : (marginal3 ρ₁₂₃).IsDensityMatrix :=
  isDensityMatrix_iff.mpr
    ⟨(isDensityMatrix_partialTrace1 hρ).posSemidef.partialTraceLeft,
      (trace_partialTraceLeft _).trans (isDensityMatrix_partialTrace1 hρ).trace⟩

/-- Canonical purification vector $\Psi \in \mathcal{H} \otimes \mathcal{H}$ of a matrix $\rho$ on
$\mathcal{H}$, defined by $\Psi(i, j) = (\sqrt{\rho})_{i, j}$. -/
def purifyVec {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m 𝕜) : m × m → 𝕜 :=
  fun ij ↦ CFC.sqrt ρ ij.1 ij.2

/-- Definitional expansion of `purifyVec`. -/
theorem purifyVec_def {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m 𝕜) :
    purifyVec ρ = fun ij ↦ CFC.sqrt ρ ij.1 ij.2 := by rfl

@[simp, grind =]
theorem bipartiteMatrix_purifyVec {m : Type*} [Fintype m] [DecidableEq m] (ρ : Matrix m m 𝕜) :
    bipartiteMatrix (purifyVec ρ) = CFC.sqrt ρ := by rfl

/-- For any positive semidefinite matrix $\rho$, tracing out the purifying copy of
$|\Psi\rangle\langle\Psi|$ recovers $\rho$: $\mathrm{tr}_2[|\Psi\rangle\langle\Psi|] = \rho$. -/
@[simp, grind =]
theorem partialTraceRight_pureState_purifyVec {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    (pureState (purifyVec ρ)).partialTraceRight = ρ := by
  have hsqrt : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  rw [partialTraceRight_pureState, bipartiteMatrix_purifyVec, hsqrt.eq,
    CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

/-- For any density matrix $\rho$, `purifyVec ρ` is a unit vector. -/
theorem isUnitVec_purifyVec {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    IsUnitVec (purifyVec ρ) := by
  rw [isUnitVec_iff, ← trace_pureState, ← trace_partialTraceRight,
    partialTraceRight_pureState_purifyVec hρ.posSemidef, hρ.trace]

/-- Tripartite purification entropy identities: for a tripartite density matrix $\rho_{123}$
purified by $\Psi = \mathrm{purifyVec}\ \rho_{123}$ on $(d_1 \times d_2 \times d_3) \times d_4$
(with $d_4 = d_1 \times d_2 \times d_3$), let $\rho_{214}$ be the tripartite marginal of
$|\Psi\rangle\langle\Psi|$ on $d_2 \times d_1 \times d_4$ obtained by tracing out $d_3$. Then
$\Psi$ is a unit vector with $\mathrm{tr}_4[|\Psi\rangle\langle\Psi|] = \rho_{123}$, $\rho_{214}$
is a density matrix, and the marginal von Neumann entropies satisfy
$S(\rho_{123}) = S(\rho_4)$, $S(\rho_{23}) = S(\rho_{14})$, $S(\rho_{12}) = S(\rho_{21})$,
$S(\rho_2) = S(\mathrm{marginal}_1(\rho_{214}))$, $S(\rho_{214}) = S(\rho_3)$, and
$S(\mathrm{marginal}_2(\rho_{214})) = S(\rho_1)$. -/
theorem purification_identities [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
    {ρ₁₂₃ : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜} (hρ : ρ₁₂₃.IsDensityMatrix) :
    let d₄ := d₁ × d₂ × d₃
    let Ψ : (d₁ × d₂ × d₃) × d₄ → 𝕜 := purifyVec ρ₁₂₃
    let e : (d₂ × d₁ × d₄) × d₃ ≃ (d₁ × d₂ × d₃) × d₄ :=
      { toFun := fun ⟨⟨i₂, i₁, i₄⟩, i₃⟩ ↦ ⟨⟨i₁, i₂, i₃⟩, i₄⟩
        invFun := fun ⟨⟨i₁, i₂, i₃⟩, i₄⟩ ↦ ⟨⟨i₂, i₁, i₄⟩, i₃⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
    let ρ₂₁₄ : Matrix (d₂ × d₁ × d₄) (d₂ × d₁ × d₄) 𝕜 :=
      ((pureState Ψ).submatrix e e).partialTraceRight
    IsUnitVec Ψ ∧
      (pureState Ψ).partialTraceRight = ρ₁₂₃ ∧
      ρ₂₁₄.IsDensityMatrix ∧
      ρ₁₂₃.vonNeumannEntropy = (marginal3 ρ₂₁₄).vonNeumannEntropy ∧
      (partialTrace1 ρ₁₂₃).vonNeumannEntropy = (partialTrace1 ρ₂₁₄).vonNeumannEntropy ∧
      (partialTrace3 ρ₁₂₃).vonNeumannEntropy = (partialTrace3 ρ₂₁₄).vonNeumannEntropy ∧
      (marginal2 ρ₁₂₃).vonNeumannEntropy = (marginal1 ρ₂₁₄).vonNeumannEntropy ∧
      ρ₂₁₄.vonNeumannEntropy = (marginal3 ρ₁₂₃).vonNeumannEntropy ∧
      (marginal2 ρ₂₁₄).vonNeumannEntropy = (marginal1 ρ₁₂₃).vonNeumannEntropy := by
  intro d₄ Ψ e ρ₂₁₄
  have hΨ : IsUnitVec Ψ := isUnitVec_purifyVec hρ
  have htr4 : (pureState Ψ).partialTraceRight = ρ₁₂₃ :=
    partialTraceRight_pureState_purifyVec hρ.posSemidef
  have hρ₂₁₄_dens : ρ₂₁₄.IsDensityMatrix := by
    have hsub : ((pureState Ψ).submatrix e e).IsDensityMatrix :=
      (isDensityMatrix_submatrix_equiv e).mpr hΨ.isDensityMatrix_pureState
    exact isDensityMatrix_iff.mpr
      ⟨hsub.posSemidef.partialTraceRight, (trace_partialTraceRight _).trans hsub.trace⟩
  have hm3 : marginal3 ρ₂₁₄ = (pureState Ψ).partialTraceLeft := by
    ext i₄ j₄
    simp only [marginal3_def, partialTrace1_def, partialTraceLeft_apply, ρ₂₁₄,
      partialTraceRight_apply, submatrix_apply, Fintype.sum_prod_type]
    have he (k₁ : d₁) (k₂ : d₂) (k₃ : d₃) (i : d₄) :
        e ((k₂, k₁, i), k₃) = ((k₁, k₂, k₃), i) := rfl
    simp_rw [he]
  have hid1 : ρ₁₂₃.vonNeumannEntropy = (marginal3 ρ₂₁₄).vonNeumannEntropy := by
    rw [hm3, ← htr4, vonNeumannEntropy_partialTraceRight_pureState_eq_partialTraceLeft]
  let e_bip : (d₂ × d₃) × (d₁ × d₄) ≃ (d₁ × d₂ × d₃) × d₄ :=
    { toFun := fun ⟨⟨i₂, i₃⟩, ⟨i₁, i₄⟩⟩ ↦ ⟨⟨i₁, i₂, i₃⟩, i₄⟩
      invFun := fun ⟨⟨i₁, i₂, i₃⟩, i₄⟩ ↦ ⟨⟨i₂, i₃⟩, ⟨i₁, i₄⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  let Φ_bip : (d₂ × d₃) × (d₁ × d₄) → 𝕜 := Ψ ∘ e_bip
  have hpure_bip : (pureState Ψ).submatrix e_bip e_bip = pureState Φ_bip := by
    ext p q; rfl
  have h_left23 : (pureState Φ_bip).partialTraceRight = partialTrace1 ρ₁₂₃ := by
    ext ⟨i₂, i₃⟩ ⟨j₂, j₃⟩
    rw [← hpure_bip, partialTraceRight_apply, partialTrace1_apply, ← htr4]
    simp only [submatrix_apply, partialTraceRight_apply, Fintype.sum_prod_type]
    have hebip (k₁ : d₁) (k₄ : d₄) (i₂ : d₂) (i₃ : d₃) :
        e_bip ((i₂, i₃), (k₁, k₄)) = ((k₁, i₂, i₃), k₄) := rfl
    simp_rw [hebip]
  have h_right14 : (pureState Φ_bip).partialTraceLeft = partialTrace1 ρ₂₁₄ := by
    ext ⟨i₁, i₄⟩ ⟨j₁, j₄⟩
    rw [← hpure_bip, partialTraceLeft_apply, partialTrace1_apply]
    simp only [ρ₂₁₄, partialTraceRight_apply, submatrix_apply, Fintype.sum_prod_type]
    have hebip (k₂ : d₂) (k₃ : d₃) (i₁ : d₁) (i₄ : d₄) :
        e_bip ((k₂, k₃), (i₁, i₄)) = ((i₁, k₂, k₃), i₄) := rfl
    have he (k₁ : d₁) (k₂ : d₂) (k₃ : d₃) (i₄ : d₄) :
        e ((k₂, k₁, i₄), k₃) = ((k₁, k₂, k₃), i₄) := rfl
    simp_rw [hebip, he]
  have hid2 : (partialTrace1 ρ₁₂₃).vonNeumannEntropy = (partialTrace1 ρ₂₁₄).vonNeumannEntropy := by
    rw [← h_left23, ← h_right14,
      vonNeumannEntropy_partialTraceRight_pureState_eq_partialTraceLeft]
  have h_swap12 : partialTrace3 ρ₂₁₄ =
      (partialTrace3 ρ₁₂₃).submatrix (Equiv.prodComm d₂ d₁) (Equiv.prodComm d₂ d₁) := by
    ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩
    simp only [partialTrace3_apply, ρ₂₁₄, partialTraceRight_apply, submatrix_apply,
      Equiv.prodComm_apply, ← htr4, Prod.swap_prod_mk, e]
    exact Finset.sum_comm
  have hid3 : (partialTrace3 ρ₁₂₃).vonNeumannEntropy = (partialTrace3 ρ₂₁₄).vonNeumannEntropy := by
    rw [h_swap12, vonNeumannEntropy_submatrix_equiv]
  have h_m2 : marginal1 ρ₂₁₄ = marginal2 ρ₁₂₃ := by
    ext i₂ j₂
    simp only [marginal1_def, marginal2_def, h_swap12, partialTraceRight_apply,
      partialTraceLeft_apply, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  have h_m1 : marginal2 ρ₂₁₄ = marginal1 ρ₁₂₃ := by
    ext i₁ j₁
    simp only [marginal2_def, marginal1_def, h_swap12, partialTraceLeft_apply,
      partialTraceRight_apply, submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  let Φ_e : (d₂ × d₁ × d₄) × d₃ → 𝕜 := Ψ ∘ e
  have hpure_e : (pureState Ψ).submatrix e e = pureState Φ_e := by
    ext p q; rfl
  have h_left3 : (pureState Φ_e).partialTraceLeft = marginal3 ρ₁₂₃ := by
    ext i₃ j₃
    change ((pureState Ψ).submatrix e e).partialTraceLeft i₃ j₃ = marginal3 ρ₁₂₃ i₃ j₃
    simp only [partialTraceLeft_apply, submatrix_apply, marginal3_def, partialTrace1_def,
      ← htr4, partialTraceRight_apply, Fintype.sum_prod_type]
    have he (k₁ : d₁) (k₂ : d₂) (k₃ : d₃) (k₄ : d₄) :
        e ((k₂, k₁, k₄), k₃) = ((k₁, k₂, k₃), k₄) := rfl
    simp_rw [he]
  have hid5 : ρ₂₁₄.vonNeumannEntropy = (marginal3 ρ₁₂₃).vonNeumannEntropy := by
    change ((pureState Ψ).submatrix e e).partialTraceRight.vonNeumannEntropy = _
    rw [hpure_e, vonNeumannEntropy_partialTraceRight_pureState_eq_partialTraceLeft, h_left3]
  refine ⟨hΨ, htr4, hρ₂₁₄_dens, hid1, hid2, hid3, by rw [h_m2], hid5, by rw [h_m1]⟩

universe u in
/-- **Araki–Lieb purification equivalence**: for any universe `u` of finite index types, Strong
Subadditivity $S(\rho_{123}) + S(\rho_2) \le S(\rho_{12}) + S(\rho_{23})$ holds for all tripartite
density matrices $\rho_{123}$ if and only if the Araki–Lieb inequality
$0 \le S(\rho_{12}) + S(\rho_{23}) - S(\rho_1) - S(\rho_3)$ holds for all tripartite density
matrices $\rho_{123}$. -/
theorem forall_strongSubadditivity_iff_forall_arakiLieb :
    (∀ (α₁ α₂ α₃ : Type u) [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
        [Fintype α₃] [DecidableEq α₃] (ρ : Matrix (α₁ × α₂ × α₃) (α₁ × α₂ × α₃) 𝕜),
        ρ.IsDensityMatrix →
        ρ.vonNeumannEntropy + (marginal2 ρ).vonNeumannEntropy ≤
          (partialTrace3 ρ).vonNeumannEntropy + (partialTrace1 ρ).vonNeumannEntropy) ↔
    (∀ (α₁ α₂ α₃ : Type u) [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
        [Fintype α₃] [DecidableEq α₃] (ρ : Matrix (α₁ × α₂ × α₃) (α₁ × α₂ × α₃) 𝕜),
        ρ.IsDensityMatrix →
        0 ≤ (partialTrace3 ρ).vonNeumannEntropy + (partialTrace1 ρ).vonNeumannEntropy -
          (marginal1 ρ).vonNeumannEntropy - (marginal3 ρ).vonNeumannEntropy) := by
  constructor
  · intro hSSA α₁ α₂ α₃ _ _ _ _ _ _ ρ hρ
    obtain ⟨_, _, hρ₂₁₄, _, hid2, hid3, _, hid5, hid6⟩ := purification_identities hρ
    have hstep := hSSA α₂ α₁ (α₁ × α₂ × α₃) _ hρ₂₁₄
    linarith
  · intro hAL α₁ α₂ α₃ _ _ _ _ _ _ ρ hρ
    obtain ⟨_, _, hρ₂₁₄, hid1, hid2, hid3, hid4, _, _⟩ := purification_identities hρ
    have hstep := hAL α₂ α₁ (α₁ × α₂ × α₃) _ hρ₂₁₄
    linarith

end TripartiteAndPurification

end Papers.arxiv_2402_15920
