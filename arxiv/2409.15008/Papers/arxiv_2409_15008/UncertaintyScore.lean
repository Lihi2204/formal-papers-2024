module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Miani, Lorenzo Beretta, Søren
   Hauberg, "Sketched Lanczos uncertainty score: a low-memory summary of the Fisher
   information", arXiv:2409.15008 (v2), https://arxiv.org/abs/2409.15008. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Papers.arxiv_2409_15008.GaussNewton
public import Papers.arxiv_2409_15008.SketchingLemmas

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Streaming Sketched Lanczos, Spectral Deflation, and the SLU Uncertainty Score

Formalization of Section 3.1 and Section 3.2 of Marco Miani, Lorenzo Beretta, and Søren
Hauberg, *"Sketched Lanczos uncertainty score: a low-memory summary of the Fisher information"*
(`arXiv:2409.15008v2`), under standard Lean axioms.

## Main declarations

- Streaming Sketched Lanczos (Algorithm 1): `streamingSketchMatrix`,
  `streamingSketchMatrix_eq_mul`, `sketchedLanczosSketch`,
  `sketchedLanczosSketch_eq_mul_lanczosQ`, `IsSketchedLanczosOutput`,
  `isSketchedLanczosOutput_of_lanczos`, `exists_isSketchedLanczosOutput`,
  `IsSketchedLanczosOutput.isUnit_right`, `IsSketchedLanczosOutput.proj_eq`.
- Spectral deflation & basis concatenation (on `Matrix.concatCols`): `deflatedMatrix`,
  `deflatedMatrix_mulVec`, `deflatedMatrix_mulVec_of_orth`, `isSymm_deflatedMatrix`,
  `deflatedMatrix_mul_basis_eq_zero`, `deflatedMatrix_eq_proj_conj`, `posSemidef_deflatedMatrix`,
  `mul_concatCols`, `transpose_concatCols_mul_self_eq_one_iff`,
  `transpose_concatCols_sketched_eq_one`, `l2_opNorm_transpose_concatCols_sketched_sub_one_le`.
- Low-rank & `SLU` scores, end-to-end SRFT guarantees (standard, constructive 3-term Lanczos, and
  preconditioned), memory, and witness: `frobenius_norm_sq_eq_sum_jvp`,
  `lowRankUncertaintyScore`, `lowRankUncertaintyScore_eq_frobenius_sub`,
  `lowRankUncertaintyScore_eq_frobenius_proj_sq`, `lowRankUncertaintyScore_bounds`,
  `mul_transpose_eq_rangeProjector_of_range_eq`,
  `lowRankUncertaintyScore_eq_uncertaintyScore_covNoEig`, `sketchedLanczosScore`,
  `abs_sketchedLanczosScore_sub_lowRankUncertaintyScore`, `probReal_sketchedLanczosScore_approx`,
  `probReal_sketchedLanczosScore_approx_of_poly_delta`, `probReal_sketchedLanczos_endToEnd`,
  `frob_sq_transpose_concatCols_mul`, `abs_sketchedLanczosScore_concatCols_sub_le`,
  `probReal_precond_sketchedLanczosScore_approx`, `sluPreprocMemory`, `sluQueryMemory`,
  `precondSluPreprocMemory`, `sluPreprocMemory_lt_mul`, `exists_slu_neural_witness_fin_three`.

## Source correspondence

- `sections/03method.tex:51-66`: §1 streaming sketched Lanczos.
- `sections/03method.tex:69-76`: §2 preconditioned deflation $\bar{G}$ and
  `Matrix.concatCols (S * U₀) U_S : Matrix (Fin s) (Fin (k₀ + k₁)) ℝ`.
- `sections/03method.tex:78-126` &
  `sections/appendix/dimensionality_reduction.tex:83`: §3 low-rank and `SLU` scores, $t$-JVP norm
  evaluation, and high-probability end-to-end approximation guarantees (formalizing Lemma A.1 eq.
  `(13)`: $(1 \pm \varepsilon)\|J_x\|_F^2 - \|U^\top J_x^\top\|_F^2$, i.e. additive error
  $\varepsilon \|J_x\|_F^2$, as referred to by the `"up to a factor 1 ± ε"` prose in
  `sections/03method.tex:117`).
- `sections/03method.tex:76, 165-185`: §4 memory footprint identities and neural-predictor witness.

## Formalization notes

- `sections/03method.tex:117-123` (`arXiv:2409.15008v2`): the `SLU` approximation guarantee holds
  obliviously per fixed full-rank $V$ and query Jacobian $J_x \in \mathbb{R}^{t \times p}$ with
  additive error $\varepsilon \|J_x\|_F^2$ matching eq. `(13)` of Lemma A.1, using
  $\log(4 p t / \delta)$ for general $\delta \in (0, 1/2)$ or $\log p$ under
  $\delta \ge p^{-\gamma}$; see `README.md` (`## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2409_15008

open WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Streaming Sketched Lanczos (Algorithm 1) -/

section StreamingSketch

variable {p s k : ℕ}

/-- Sketched matrix $[S v_1, \dots, S v_k] \in \mathbb{R}^{s \times k}$ from columns $v_j$. -/
def streamingSketchMatrix (S : Matrix (Fin s) (Fin p) ℝ) (vCol : Fin k → Fin p → ℝ) :
    Matrix (Fin s) (Fin k) ℝ :=
  Matrix.of fun r j ↦ (S *ᵥ vCol j) r

theorem streamingSketchMatrix_def (S : Matrix (Fin s) (Fin p) ℝ) (vCol : Fin k → Fin p → ℝ) :
    streamingSketchMatrix S vCol = Matrix.of fun r j ↦ (S *ᵥ vCol j) r := by
  rfl

@[simp] theorem streamingSketchMatrix_apply (S : Matrix (Fin s) (Fin p) ℝ)
    (vCol : Fin k → Fin p → ℝ) (r : Fin s) (j : Fin k) :
    streamingSketchMatrix S vCol r j = (S *ᵥ vCol j) r := by
  rfl

/-- Assembling on-the-fly sketched columns $S v_j$ for $v_j = V_{\cdot, j}$ equals $S V$. -/
theorem streamingSketchMatrix_eq_mul (S : Matrix (Fin s) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) : streamingSketchMatrix S (fun j i ↦ V i j) = S * V := by
  ext r j
  simp [streamingSketchMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Constructive on-the-fly sketched Lanczos matrix $V_S = [S q_0, \dots, S q_{k-1}]$ produced by
Algorithm 1 (`sections/03method.tex:58-63`) from the 3-term Lanczos iterates `G.lanczosVec v₀`. -/
def sketchedLanczosSketch (S : Matrix (Fin s) (Fin p) ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) : Matrix (Fin s) (Fin k) ℝ :=
  streamingSketchMatrix S (fun j : Fin k ↦ (G.lanczosVec v₀ j).ofLp)

theorem sketchedLanczosSketch_def (S : Matrix (Fin s) (Fin p) ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    sketchedLanczosSketch S G v₀ k =
      streamingSketchMatrix S (fun j : Fin k ↦ (G.lanczosVec v₀ j).ofLp) := by
  rfl

/-- Streaming column-by-column sketching of the 3-term Lanczos iterates equals $S \cdot Q_k$. -/
theorem sketchedLanczosSketch_eq_mul_lanczosQ (S : Matrix (Fin s) (Fin p) ℝ)
    (G : Matrix (Fin p) (Fin p) ℝ) (v₀ : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    sketchedLanczosSketch S G v₀ k = S * G.lanczosQ v₀ k := by
  rw [sketchedLanczosSketch_def, ← streamingSketchMatrix_eq_mul]
  congr 1
  ext j i
  exact (Matrix.lanczosQ_apply G v₀ k i j).symm

/-- Output relation of $k$-step Sketched Lanczos: $(G, V, T)$ is a Lanczos tridiagonal
decomposition and $S V = U_S R_S$ is column-orthonormal ($U_S^\top U_S = I_k$). -/
def IsSketchedLanczosOutput (G : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin s) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ)
    (U_S : Matrix (Fin s) (Fin k) ℝ) (R_S : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  IsLanczosTridiagDecomp G V T ∧ IsOrthonormalFactorization (S * V) U_S R_S

theorem isSketchedLanczosOutput_def (G : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin s) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ) (U_S : Matrix (Fin s) (Fin k) ℝ)
    (R_S : Matrix (Fin k) (Fin k) ℝ) : IsSketchedLanczosOutput G S V T U_S R_S ↔
      IsLanczosTridiagDecomp G V T ∧ IsOrthonormalFactorization (S * V) U_S R_S := by
  rfl

variable {G : Matrix (Fin p) (Fin p) ℝ} {S : Matrix (Fin s) (Fin p) ℝ}
  {V : Matrix (Fin p) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ}

@[simp] theorem isSketchedLanczosOutput_iff {U_S : Matrix (Fin s) (Fin k) ℝ}
    {R_S : Matrix (Fin k) (Fin k) ℝ} : IsSketchedLanczosOutput G S V T U_S R_S ↔
      IsLanczosTridiagDecomp G V T ∧ IsOrthonormalFactorization (S * V) U_S R_S := by
  rfl

/-- Under symmetric $G$ and Krylov non-breakdown $\dim \mathcal{K}_k(G, v_0) = k$, orthonormalizing
the streaming sketch `sketchedLanczosSketch S G v₀ k` yields `IsSketchedLanczosOutput`. -/
theorem isSketchedLanczosOutput_of_lanczos (hG : G.IsSymm) {v₀ : EuclideanSpace ℝ (Fin p)}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace G.toEuclideanLin v₀ k) = k)
    {U_S : Matrix (Fin s) (Fin k) ℝ} {R_S : Matrix (Fin k) (Fin k) ℝ}
    (hQR : IsOrthonormalFactorization (sketchedLanczosSketch S G v₀ k) U_S R_S) :
    IsSketchedLanczosOutput G S (G.lanczosQ v₀ k) (G.lanczosT v₀ k) U_S R_S := by
  rw [sketchedLanczosSketch_eq_mul_lanczosQ] at hQR
  exact ⟨isLanczosTridiagDecomp_lanczos hG hdim, hQR⟩

private lemma conjTranspose_mul_self_of_lanczos (hLan : IsLanczosTridiagDecomp G V T) :
    Vᴴ * V = 1 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isLanczosTridiagDecomp_iff.mp hLan).2.1

/-- Existence of $(U_S, R_S)$ when $(G, V, T)$ is Lanczos and $S$ embeds $\mathrm{range}(V)$. -/
theorem exists_isSketchedLanczosOutput {ε₀ : ℝ} (hLan : IsLanczosTridiagDecomp G V T)
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε₀) :
    ∃ (U_S : Matrix (Fin s) (Fin k) ℝ) (R_S : Matrix (Fin k) (Fin k) ℝ),
      IsSketchedLanczosOutput G S V T U_S R_S := by
  obtain ⟨U_S, R_S, hQR⟩ := exists_orthonormalFactorization_of_mulVec_injective
    (hS.mulVec_injective_mul (conjTranspose_mul_self_of_lanczos hLan))
  exact ⟨U_S, R_S, hLan, hQR⟩

/-- Under a subspace embedding $S$ for $\mathrm{range}(V)$, $R_S$ is nonsingular. -/
theorem IsSketchedLanczosOutput.isUnit_right {U_S : Matrix (Fin s) (Fin k) ℝ}
    {R_S : Matrix (Fin k) (Fin k) ℝ} {ε₀ : ℝ} (hOut : IsSketchedLanczosOutput G S V T U_S R_S)
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε₀) : IsUnit R_S :=
  hOut.2.isUnit_right (hS.mulVec_injective_mul (conjTranspose_mul_self_of_lanczos hOut.1))

/-- Any two outputs under a subspace embedding $S$ share $U_1 U_1^\top$ and transpose norms. -/
theorem IsSketchedLanczosOutput.proj_eq {U₁ U₂ : Matrix (Fin s) (Fin k) ℝ}
    {R₁ R₂ : Matrix (Fin k) (Fin k) ℝ} {ε₀ : ℝ} (hOut₁ : IsSketchedLanczosOutput G S V T U₁ R₁)
    (hOut₂ : IsSketchedLanczosOutput G S V T U₂ R₂)
    (hS : S.IsSubspaceEmbedding (LinearMap.range V.toEuclideanLin) ε₀) :
    U₁ * U₁ᵀ = U₂ * U₂ᵀ ∧
      ∀ y : EuclideanSpace ℝ (Fin s), ‖U₁ᵀ.toEuclideanLin y‖ = ‖U₂ᵀ.toEuclideanLin y‖ :=
  hOut₁.2.proj_eq (hS.mulVec_injective_mul (conjTranspose_mul_self_of_lanczos hOut₁.1)) hOut₂.2

end StreamingSketch

/-! ### 2. Preconditioned Sketched Lanczos, Spectral Deflation, and Concatenated Bases -/

section Deflation

variable {p k₀ : ℕ}

/-- Rank-$k_0$ spectrally deflated matrix $\bar{G} = G - U_0 \Lambda_0 U_0^\top$. -/
def deflatedMatrix (G : Matrix (Fin p) (Fin p) ℝ) (U₀ : Matrix (Fin p) (Fin k₀) ℝ)
    (Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  G - U₀ * Λ₀ * U₀ᵀ

theorem deflatedMatrix_def (G : Matrix (Fin p) (Fin p) ℝ) (U₀ : Matrix (Fin p) (Fin k₀) ℝ)
    (Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ) : deflatedMatrix G U₀ Λ₀ = G - U₀ * Λ₀ * U₀ᵀ := by
  rfl

/-- Matrix-free evaluation of `deflatedMatrix G U₀ Λ₀ *ᵥ v` via rank-$k_0$ products. -/
theorem deflatedMatrix_mulVec (G : Matrix (Fin p) (Fin p) ℝ) (U₀ : Matrix (Fin p) (Fin k₀) ℝ)
    (Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ) (v : Fin p → ℝ) :
    deflatedMatrix G U₀ Λ₀ *ᵥ v = G *ᵥ v - U₀ *ᵥ (Λ₀ *ᵥ (U₀ᵀ *ᵥ v)) := by
  rw [deflatedMatrix_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Vectors $w$ with $U_0^\top w = 0$ satisfy `deflatedMatrix G U₀ Λ₀ *ᵥ w = G *ᵥ w`. -/
theorem deflatedMatrix_mulVec_of_orth (G : Matrix (Fin p) (Fin p) ℝ)
    (U₀ : Matrix (Fin p) (Fin k₀) ℝ) (Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ) {w : Fin p → ℝ}
    (horth : U₀ᵀ *ᵥ w = 0) : deflatedMatrix G U₀ Λ₀ *ᵥ w = G *ᵥ w := by
  rw [deflatedMatrix_mulVec, horth, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]

variable {G : Matrix (Fin p) (Fin p) ℝ} {U₀ : Matrix (Fin p) (Fin k₀) ℝ}
  {Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ}

/-- `deflatedMatrix G U₀ Λ₀` is symmetric whenever $G$ and $\Lambda_0$ are symmetric. -/
theorem isSymm_deflatedMatrix (hG : G.IsSymm) (hΛ₀ : Λ₀.IsSymm) :
    (deflatedMatrix G U₀ Λ₀).IsSymm := by
  rw [Matrix.IsSymm, deflatedMatrix_def, Matrix.transpose_sub, hG.eq]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΛ₀.eq, Matrix.mul_assoc]

/-- Under $U_0^\top U_0 = I_{k_0}$ and $G U_0 = U_0 \Lambda_0$, `deflatedMatrix` kills $U_0$. -/
theorem deflatedMatrix_mul_basis_eq_zero (hU₀ : U₀ᵀ * U₀ = 1) (heig : G * U₀ = U₀ * Λ₀) :
    deflatedMatrix G U₀ Λ₀ * U₀ = 0 := by
  rw [deflatedMatrix_def, Matrix.sub_mul, Matrix.mul_assoc (U₀ * Λ₀), hU₀, Matrix.mul_one, heig,
    sub_self]

/-- Congruence identity `deflatedMatrix G U₀ Λ₀ = (1 - U₀ * U₀ᵀ)ᵀ * G * (1 - U₀ * U₀ᵀ)`. -/
theorem deflatedMatrix_eq_proj_conj (hG : G.IsSymm) (hU₀ : U₀ᵀ * U₀ = 1)
    (heig : G * U₀ = U₀ * Λ₀) :
    deflatedMatrix G U₀ Λ₀ = (1 - U₀ * U₀ᵀ)ᵀ * G * (1 - U₀ * U₀ᵀ) := by
  have hΛ_symm : Λ₀ᵀ = Λ₀ := by
    have hΛ_eq : U₀ᵀ * G * U₀ = Λ₀ := by
      rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, hU₀, Matrix.one_mul]
    rw [← hΛ_eq]
    simp [Matrix.mul_assoc, hG.eq]
  have hGP : G * (U₀ * U₀ᵀ) = U₀ * Λ₀ * U₀ᵀ := by
    rw [← Matrix.mul_assoc, heig]
  have hPG : U₀ * U₀ᵀ * G = U₀ * Λ₀ * U₀ᵀ := by
    simpa [Matrix.mul_assoc, hG.eq, hΛ_symm] using congrArg Matrix.transpose hGP
  have hPGP : U₀ * U₀ᵀ * G * (U₀ * U₀ᵀ) = U₀ * Λ₀ * U₀ᵀ := by
    rw [hPG, Matrix.mul_assoc (U₀ * Λ₀), ← Matrix.mul_assoc U₀ᵀ, hU₀, Matrix.one_mul]
  have hP_symm : (1 - U₀ * U₀ᵀ)ᵀ = 1 - U₀ * U₀ᵀ := by
    simp
  rw [hP_symm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    hPGP, hGP, hPG, sub_self, sub_zero, deflatedMatrix_def]

/-- Exact spectral deflation preserves positive semidefiniteness. -/
theorem posSemidef_deflatedMatrix (hG : G.PosSemidef) (hU₀ : U₀ᵀ * U₀ = 1)
    (heig : G * U₀ = U₀ * Λ₀) : (deflatedMatrix G U₀ Λ₀).PosSemidef := by
  have hGsymm : G.IsSymm := by
    simpa [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  rw [deflatedMatrix_eq_proj_conj hGsymm hU₀ heig, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hG.conjTranspose_mul_mul_same (1 - U₀ * U₀ᵀ)

end Deflation

section ConcatCols

variable {s p m k₀ k₁ : ℕ}

private lemma concatCols_castAdd (A : Matrix (Fin m) (Fin k₀) ℝ) (B : Matrix (Fin m) (Fin k₁) ℝ)
    (i : Fin m) (j₀ : Fin k₀) : Matrix.concatCols A B i (Fin.castAdd k₁ j₀) = A i j₀ := by
  simp

private lemma concatCols_natAdd (A : Matrix (Fin m) (Fin k₀) ℝ) (B : Matrix (Fin m) (Fin k₁) ℝ)
    (i : Fin m) (j₁ : Fin k₁) : Matrix.concatCols A B i (Fin.natAdd k₀ j₁) = B i j₁ := by
  simp

/-- Left matrix multiplication distributes columnwise across `Matrix.concatCols`. -/
theorem mul_concatCols (S : Matrix (Fin s) (Fin m) ℝ) (A : Matrix (Fin m) (Fin k₀) ℝ)
    (B : Matrix (Fin m) (Fin k₁) ℝ) :
    S * Matrix.concatCols A B = Matrix.concatCols (S * A) (S * B) := by
  ext r j
  refine Fin.addCases (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]

/-- Column-orthonormality characterization `[A | B]ᵀ * [A | B] = 1` for `Matrix.concatCols`. -/
theorem transpose_concatCols_mul_self_eq_one_iff {A : Matrix (Fin m) (Fin k₀) ℝ}
    {B : Matrix (Fin m) (Fin k₁) ℝ} :
    (Matrix.concatCols A B)ᵀ * Matrix.concatCols A B = 1 ↔
      Aᵀ * A = 1 ∧ Aᵀ * B = 0 ∧ Bᵀ * B = 1 := by
  have hcn (a : Fin k₀) (b : Fin k₁) : Fin.castAdd k₁ a ≠ Fin.natAdd k₀ b := fun h ↦ by
    have hv := congrArg Fin.val h
    simp at hv
    omega
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hAA, hAB, hBB⟩ ↦ ?_⟩
  · ext a b
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_inj, concatCols_castAdd] using
      congrArg (fun M ↦ M (Fin.castAdd k₁ a) (Fin.castAdd k₁ b)) h
  · ext a b
    simpa [Matrix.mul_apply, Matrix.one_apply, hcn a b, concatCols_castAdd,
      concatCols_natAdd] using congrArg (fun M ↦ M (Fin.castAdd k₁ a) (Fin.natAdd k₀ b)) h
  · ext a b
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_inj, concatCols_natAdd] using
      congrArg (fun M ↦ M (Fin.natAdd k₀ a) (Fin.natAdd k₀ b)) h
  · ext i j
    refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i
    · refine Fin.addCases (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j
      · simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_inj, concatCols_castAdd] using
          congrArg (· i₀ j₀) hAA
      · simpa [Matrix.mul_apply, Matrix.one_apply, hcn i₀ j₁, concatCols_castAdd,
          concatCols_natAdd] using congrArg (· i₀ j₁) hAB
    · refine Fin.addCases (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j
      · simpa [Matrix.mul_apply, Matrix.one_apply, (hcn j₀ i₁).symm, concatCols_castAdd,
          concatCols_natAdd, mul_comm] using congrArg (fun M ↦ Mᵀ i₁ j₀) hAB
      · simpa [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_inj, concatCols_natAdd] using
          congrArg (· i₁ j₁) hBB

/-- Isometric case: if $S^\top S = I_p$, $U_0^\top U_0 = I_{k_0}$, $U_S^\top U_S = I_{k_1}$, and
$(S U_0)^\top U_S = 0$, then `Matrix.concatCols (S * U₀) U_S` has exact orthonormal columns. -/
theorem transpose_concatCols_sketched_eq_one {S : Matrix (Fin s) (Fin p) ℝ}
    {U₀ : Matrix (Fin p) (Fin k₀) ℝ} {U_S : Matrix (Fin s) (Fin k₁) ℝ} (hS : Sᵀ * S = 1)
    (hU₀ : U₀ᵀ * U₀ = 1) (hU_S : U_Sᵀ * U_S = 1) (horth : (S * U₀)ᵀ * U_S = 0) :
    (Matrix.concatCols (S * U₀) U_S)ᵀ * Matrix.concatCols (S * U₀) U_S = 1 := by
  refine transpose_concatCols_mul_self_eq_one_iff.mpr ⟨?_, horth, hU_S⟩
  calc (S * U₀)ᵀ * (S * U₀) = U₀ᵀ * (Sᵀ * S) * U₀ := by
        simp [Matrix.mul_assoc]
    _ = 1 := by
        rw [hS, Matrix.mul_one, hU₀]

private def splitLeft (z : EuclideanSpace ℝ (Fin (k₀ + k₁))) : EuclideanSpace ℝ (Fin k₀) :=
  WithLp.toLp 2 fun j₀ ↦ z (Fin.castAdd k₁ j₀)

private def splitRight (z : EuclideanSpace ℝ (Fin (k₀ + k₁))) : EuclideanSpace ℝ (Fin k₁) :=
  WithLp.toLp 2 fun j₁ ↦ z (Fin.natAdd k₀ j₁)

private lemma inner_eq_split (w z : EuclideanSpace ℝ (Fin (k₀ + k₁))) :
    ⟪w, z⟫ = ⟪splitLeft w, splitLeft z⟫ + ⟪splitRight w, splitRight z⟫ := by
  simp [PiLp.inner_apply, splitLeft, splitRight, Fin.sum_univ_add]

private lemma norm_sq_eq_split (z : EuclideanSpace ℝ (Fin (k₀ + k₁))) :
    ‖z‖ ^ 2 = ‖splitLeft z‖ ^ 2 + ‖splitRight z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_split]
  simp

private lemma toLin_concat (A : Matrix (Fin m) (Fin k₀) ℝ) (B : Matrix (Fin m) (Fin k₁) ℝ)
    (z : EuclideanSpace ℝ (Fin (k₀ + k₁))) : (Matrix.concatCols A B).toEuclideanLin z =
      A.toEuclideanLin (splitLeft z) + B.toEuclideanLin (splitRight z) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, splitLeft, splitRight]

private lemma mem_left (A : Matrix (Fin m) (Fin k₀) ℝ) (B : Matrix (Fin m) (Fin k₁) ℝ)
    (x : EuclideanSpace ℝ (Fin k₀)) :
    A.toEuclideanLin x ∈ LinearMap.range (Matrix.concatCols A B).toEuclideanLin :=
  ⟨WithLp.toLp 2 (Fin.addCases x.ofLp 0), by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]⟩

private lemma mem_right (A : Matrix (Fin m) (Fin k₀) ℝ) (B : Matrix (Fin m) (Fin k₁) ℝ)
    (y : EuclideanSpace ℝ (Fin k₁)) :
    B.toEuclideanLin y ∈ LinearMap.range (Matrix.concatCols A B).toEuclideanLin :=
  ⟨WithLp.toLp 2 (Fin.addCases 0 y.ofLp), by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]⟩

private lemma inner_eq_tr_mul (A : Matrix (Fin m) (Fin k₀) ℝ) (B : Matrix (Fin m) (Fin k₁) ℝ)
    (x : EuclideanSpace ℝ (Fin k₀)) (y : EuclideanSpace ℝ (Fin k₁)) :
    ⟪A.toEuclideanLin x, B.toEuclideanLin y⟫ = ⟪x, (Aᵀ * B).toEuclideanLin y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_of_orth {U : Matrix (Fin m) (Fin k₀) ℝ} (hU : Uᵀ * U = 1)
    (x y : EuclideanSpace ℝ (Fin k₀)) : ⟪U.toEuclideanLin x, U.toEuclideanLin y⟫ = ⟪x, y⟫ := by
  rw [inner_eq_tr_mul, hU]
  simp [Matrix.toEuclideanLin]

private lemma norm_of_orth {U : Matrix (Fin m) (Fin k₀) ℝ} (hU : Uᵀ * U = 1)
    (x : EuclideanSpace ℝ (Fin k₀)) : ‖U.toEuclideanLin x‖ = ‖x‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_of_orth hU])

open scoped Matrix.Norms.L2Operator in
/-- Approximate Gram closeness for preconditioned Sketched Lanczos: under orthonormal
`Matrix.concatCols U₀ U₁`, full-column-rank $V_1 = U_1 R_1$, column-orthonormal $S V_1 = U_S R_S$,
and an $\varepsilon_0$-subspace embedding $S$ ($\varepsilon_0 \le 1 / 2$),
$\|[S U_0 \mid U_S]^\top [S U_0 \mid U_S] - I_{k_0 + k_1}\|_2 \le 3 \varepsilon_0$. -/
theorem l2_opNorm_transpose_concatCols_sketched_sub_one_le {S : Matrix (Fin s) (Fin p) ℝ}
    {U₀ : Matrix (Fin p) (Fin k₀) ℝ} {V₁ U₁ : Matrix (Fin p) (Fin k₁) ℝ}
    {R₁ R_S : Matrix (Fin k₁) (Fin k₁) ℝ} {U_S : Matrix (Fin s) (Fin k₁) ℝ} {ε₀ : ℝ}
    (hU : (Matrix.concatCols U₀ U₁)ᵀ * Matrix.concatCols U₀ U₁ = 1)
    (hV₁ : Function.Injective V₁.mulVec) (hF₁ : IsOrthonormalFactorization V₁ U₁ R₁)
    (hFS : IsOrthonormalFactorization (S * V₁) U_S R_S)
    (hS : S.IsSubspaceEmbedding (LinearMap.range (Matrix.concatCols U₀ U₁).toEuclideanLin) ε₀)
    (hε₀ : ε₀ ≤ 1 / 2) :
    ‖(Matrix.concatCols (S * U₀) U_S)ᵀ * Matrix.concatCols (S * U₀) U_S - 1‖ ≤ 3 * ε₀ := by
  obtain ⟨hU₀, hU₀₁, hU₁⟩ := transpose_concatCols_mul_self_eq_one_iff.mp hU
  obtain ⟨hV₁_eq, -⟩ := isOrthonormalFactorization_iff_transpose.mp hF₁
  obtain ⟨hSV₁_eq, hU_S⟩ := isOrthonormalFactorization_iff_transpose.mp hFS
  have hS₁ : S.IsSubspaceEmbedding (LinearMap.range U₁.toEuclideanLin) ε₀ :=
    hS.mono (by
      rintro _ ⟨y, rfl⟩
      exact mem_right U₀ U₁ y)
  have hU₁H : U₁ᴴ * U₁ = 1 := by
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hR₁_det : IsUnit R₁.det := (Matrix.isUnit_iff_isUnit_det R₁).mp (hF₁.isUnit_right hV₁)
  have hSV₁_inj : Function.Injective (S * V₁).mulVec := fun x y hxy ↦ by
    have hmul : (S * U₁) *ᵥ (R₁ *ᵥ x) = (S * U₁) *ᵥ (R₁ *ᵥ y) := by
      simpa only [hV₁_eq, ← Matrix.mul_assoc, Matrix.mulVec_mulVec] using hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R₁ hR₁_det] using
      congrArg R₁⁻¹.mulVec ((hS₁.mulVec_injective_mul hU₁H) hmul)
  have hRS_det := (Matrix.isUnit_iff_isUnit_det R_S).mp (hFS.isUnit_right hSV₁_inj)
  have hUS_eq : U_S = S * U₁ * (R₁ * R_S⁻¹) := by
    rw [← Matrix.mul_one U_S, ← Matrix.mul_nonsing_inv _ hRS_det, ← Matrix.mul_assoc, ← hSV₁_eq,
      hV₁_eq]
    simp only [Matrix.mul_assoc]
  let W := Matrix.concatCols (S * U₀) U_S
  let E := Wᵀ * W - 1
  change ‖E‖ ≤ 3 * ε₀
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [hS.nonneg]) fun z ↦ ?_
  set w : EuclideanSpace ℝ (Fin (k₀ + k₁)) := E.toEuclideanLin z
  by_cases hw0 : w = 0
  · change ‖w‖ ≤ _
    rw [hw0, norm_zero]
    exact mul_nonneg (by linarith [hS.nonneg]) (norm_nonneg z)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let Sₗ := S.toEuclideanLin
  let U₀ₗ := U₀.toEuclideanLin
  let U₁ₗ := U₁.toEuclideanLin
  let w₀ := splitLeft w
  let w₁ := splitRight w
  let z₀ := splitLeft z
  let z₁ := splitRight z
  let qw := (R₁ * R_S⁻¹).toEuclideanLin w₁
  let qz := (R₁ * R_S⁻¹).toEuclideanLin z₁
  have hUS_app (y : EuclideanSpace ℝ (Fin k₁)) :
      U_S.toEuclideanLin y = Sₗ (U₁ₗ ((R₁ * R_S⁻¹).toEuclideanLin y)) := by
    rw [hUS_eq]
    simp [Sₗ, U₁ₗ, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hq_norm (y : EuclideanSpace ℝ (Fin k₁)) :
      ‖U₁ₗ ((R₁ * R_S⁻¹).toEuclideanLin y)‖ ≤ 2 * ‖y‖ := by
    have hlo := hS.le_norm_sq (mem_right U₀ U₁ ((R₁ * R_S⁻¹).toEuclideanLin y))
    change (1 - ε₀) * ‖U₁ₗ _‖ ^ 2 ≤ ‖Sₗ (U₁ₗ _)‖ ^ 2 at hlo
    rw [← hUS_app y, norm_of_orth hU_S y] at hlo
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith [sq_nonneg ‖U₁ₗ ((R₁ * R_S⁻¹).toEuclideanLin y)‖])
  have hWu (u : EuclideanSpace ℝ (Fin (k₀ + k₁))) :
      W.toEuclideanLin u = Sₗ (U₀ₗ (splitLeft u)) + U_S.toEuclideanLin (splitRight u) := by
    dsimp [W]
    rw [toLin_concat]
    simp [Sₗ, U₀ₗ, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  let d1 := ⟪Sₗ (U₀ₗ w₀), Sₗ (U₀ₗ z₀)⟫ - ⟪U₀ₗ w₀, U₀ₗ z₀⟫
  let d2 := ⟪Sₗ (U₀ₗ w₀), Sₗ (U₁ₗ qz)⟫ - ⟪U₀ₗ w₀, U₁ₗ qz⟫
  let d3 := ⟪Sₗ (U₁ₗ qw), Sₗ (U₀ₗ z₀)⟫ - ⟪U₁ₗ qw, U₀ₗ z₀⟫
  have hinner_E : ⟪w, E.toEuclideanLin z⟫ = d1 + d2 + d3 := by
    have hE_sub : E.toEuclideanLin z = (Wᵀ * W).toEuclideanLin z - z := by
      simp [E, Matrix.toEuclideanLin]
    have ho₁ : ⟪U₀ₗ w₀, U₁ₗ qz⟫ = 0 := by
      rw [inner_eq_tr_mul, hU₀₁]
      simp [Matrix.toEuclideanLin]
    have ho₂ : ⟪U₁ₗ qw, U₀ₗ z₀⟫ = 0 := by
      rw [real_inner_comm, inner_eq_tr_mul, hU₀₁]
      simp [Matrix.toEuclideanLin]
    have hU₀_in := inner_of_orth hU₀ w₀ z₀
    have hUS_in := inner_of_orth hU_S w₁ z₁
    rw [hE_sub, inner_sub_right, ← inner_eq_tr_mul W W w z, hWu w, hWu z, inner_add_left,
      inner_add_right, inner_add_right, inner_eq_split w z]
    dsimp only [d1, d2, d3, Sₗ, U₀ₗ, U₁ₗ, w₀, w₁, z₀, z₁, qw, qz] at hUS_in hU₀_in ho₁ ho₂ ⊢
    rw [hUS_in, hUS_app (splitRight z), hUS_app (splitRight w)]
    linarith
  have ht1 : |d1| ≤ ε₀ * ‖w₀‖ * ‖z₀‖ := by
    dsimp only [d1, Sₗ, U₀ₗ]
    rw [abs_sub_comm]
    simpa [norm_of_orth hU₀] using hS.abs_inner_sub_le (mem_left U₀ U₁ w₀) (mem_left U₀ U₁ z₀)
  have ht2 : |d2| ≤ ε₀ * ‖w₀‖ * (2 * ‖z₁‖) := by
    dsimp only [d2, Sₗ, U₀ₗ, U₁ₗ]
    rw [abs_sub_comm]
    refine (hS.abs_inner_sub_le (mem_left U₀ U₁ w₀) (mem_right U₀ U₁ qz)).trans ?_
    rw [norm_of_orth hU₀]
    exact mul_le_mul_of_nonneg_left (hq_norm z₁) (mul_nonneg hS.nonneg (norm_nonneg w₀))
  have ht3 : |d3| ≤ ε₀ * (2 * ‖w₁‖) * ‖z₀‖ := by
    dsimp only [d3, Sₗ, U₀ₗ, U₁ₗ]
    rw [abs_sub_comm]
    refine (hS.abs_inner_sub_le (mem_right U₀ U₁ qw) (mem_left U₀ U₁ z₀)).trans ?_
    rw [norm_of_orth hU₀]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hq_norm w₁) hS.nonneg) (norm_nonneg z₀)
  have hquad_le : ‖w‖ ^ 2 ≤ ε₀ * (‖w₀‖ * ‖z₀‖ + 2 * ‖w₀‖ * ‖z₁‖ + 2 * ‖w₁‖ * ‖z₀‖) := by
    rw [(real_inner_self_eq_norm_sq w).symm, hinner_E]
    linarith [le_abs_self (d1 + d2 + d3), abs_add_le (d1 + d2) d3, abs_add_le d1 d2]
  have hcs : ‖w₀‖ * ‖z₀‖ + 2 * ‖w₀‖ * ‖z₁‖ + 2 * ‖w₁‖ * ‖z₀‖ ≤ 3 * ‖w‖ * ‖z‖ := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have hw_sp := norm_sq_eq_split w
    have hz_sp := norm_sq_eq_split z
    nlinarith [sq_nonneg (‖w₀‖ * ‖z₀‖ - 2 * ‖w₁‖ * ‖z₁‖),
      sq_nonneg (‖w₀‖ * ‖z₀‖ - 2 * ‖w₀‖ * ‖z₁‖), sq_nonneg (‖w₀‖ * ‖z₀‖ - 2 * ‖w₁‖ * ‖z₀‖),
      sq_nonneg ‖w₀‖, sq_nonneg ‖w₁‖, sq_nonneg ‖z₀‖, sq_nonneg ‖z₁‖]
  change ‖w‖ ≤ 3 * ε₀ * ‖z‖
  nlinarith [mul_le_mul_of_nonneg_left hcs hS.nonneg]

end ConcatCols

/-! ### 3. Exact Low-Rank Uncertainty Score and Sketched Lanczos Uncertainty (`SLU`) Score -/

section UncertaintyScores

open scoped Matrix.Norms.Frobenius

variable {p t s k k₀ k₁ : ℕ}

private lemma frob_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]

private lemma frob_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frob_sq_eq_trace, frob_sq_eq_trace, Matrix.transpose_transpose, Matrix.trace_mul_comm])

private lemma mul_transpose_idem {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  rw [Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

/-- Exact $t$-vector-product evaluation of $\|J_x\|_F^2$ (`sections/03method.tex:90`):
$\|J_x\|_F^2 = \sum_{i=1}^t \|J_x^\top e_i\|_2^2$. -/
theorem frobenius_norm_sq_eq_sum_jvp (Jx : Matrix (Fin t) (Fin p) ℝ) :
    ‖Jx‖ ^ 2 = ∑ i : Fin t, ‖Jxᵀ.toEuclideanLin (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [← frob_transpose Jx, frobenius_norm_sq_eq_sum_colVec]
  simp_rw [colVec_def]

/-- Low-rank eigenvalue-free uncertainty score $\mathrm{Tr}(J_x (I_p - U U^\top) J_x^\top)$. -/
def lowRankUncertaintyScore (Jx : Matrix (Fin t) (Fin p) ℝ) (U : Matrix (Fin p) (Fin k) ℝ) : ℝ :=
  uncertaintyScore Jx (1 - U * Uᵀ)

theorem lowRankUncertaintyScore_def (Jx : Matrix (Fin t) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin k) ℝ) :
    lowRankUncertaintyScore Jx U = uncertaintyScore Jx (1 - U * Uᵀ) := by
  rfl

/-- Frobenius difference identity `lowRankUncertaintyScore Jx U = ‖Jx‖ ^ 2 - ‖Jx * U‖ ^ 2`. -/
theorem lowRankUncertaintyScore_eq_frobenius_sub (Jx : Matrix (Fin t) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin k) ℝ) : lowRankUncertaintyScore Jx U = ‖Jx‖ ^ 2 - ‖Jx * U‖ ^ 2 := by
  rw [lowRankUncertaintyScore_def, uncertaintyScore_def, frob_sq_eq_trace, frob_sq_eq_trace]
  have hmul : Jx * (1 - U * Uᵀ) * Jxᵀ = Jx * Jxᵀ - (Jx * U) * (Jx * U)ᵀ := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_sub]

/-- Transposed Frobenius difference `lowRankUncertaintyScore Jx U = ‖Jx‖ ^ 2 - ‖Uᵀ * Jxᵀ‖ ^ 2`. -/
theorem lowRankUncertaintyScore_eq_frobenius_sub_transpose (Jx : Matrix (Fin t) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin k) ℝ) :
    lowRankUncertaintyScore Jx U = ‖Jx‖ ^ 2 - ‖Uᵀ * Jxᵀ‖ ^ 2 := by
  rw [lowRankUncertaintyScore_eq_frobenius_sub, ← frob_transpose (Jx * U), Matrix.transpose_mul]

/-- When $U^\top U = I_k$, `lowRankUncertaintyScore Jx U = ‖Jx * (1 - U * Uᵀ)‖ ^ 2`. -/
theorem lowRankUncertaintyScore_eq_frobenius_proj_sq (Jx : Matrix (Fin t) (Fin p) ℝ)
    {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    lowRankUncertaintyScore Jx U = ‖Jx * (1 - U * Uᵀ)‖ ^ 2 := by
  have hidem : (1 - U * Uᵀ) * (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
    have hsymm : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by
      simp
    rw [hsymm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      mul_transpose_idem hU, sub_self, sub_zero]
  rw [frob_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Jx (1 - U * Uᵀ),
    ← Matrix.mul_assoc (1 - U * Uᵀ), hidem, ← Matrix.mul_assoc, ← uncertaintyScore_def,
    ← lowRankUncertaintyScore_def]

/-- For orthonormal $U$, $0 \le \mathrm{lowRankUncertaintyScore}(J_x, U) \le \|J_x\|_F^2$. -/
theorem lowRankUncertaintyScore_bounds (Jx : Matrix (Fin t) (Fin p) ℝ)
    {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    0 ≤ lowRankUncertaintyScore Jx U ∧ lowRankUncertaintyScore Jx U ≤ ‖Jx‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [lowRankUncertaintyScore_eq_frobenius_proj_sq Jx hU]
    exact sq_nonneg _
  · rw [lowRankUncertaintyScore_eq_frobenius_sub]
    linarith [sq_nonneg ‖Jx * U‖]

private lemma idem_mul_eq_right {P Q : Matrix (Fin p) (Fin p) ℝ} (hP : P * P = P)
    (hr : LinearMap.range Q.toEuclideanLin ≤ LinearMap.range P.toEuclideanLin) : P * Q = Q := by
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  obtain ⟨w, hw⟩ := hr ⟨x, rfl⟩
  calc (P * Q).toEuclideanLin x = (P * P).toEuclideanLin w := by
          rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hw]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = Q.toEuclideanLin x := by
          rw [hP, hw]

/-- Orthonormal $U$ with $\mathrm{range}(U) = \mathrm{range}(G)$ gives `rangeProjector G`. -/
theorem mul_transpose_eq_rangeProjector_of_range_eq {U : Matrix (Fin p) (Fin k) ℝ}
    {G : Matrix (Fin p) (Fin p) ℝ} (hU : Uᵀ * U = 1)
    (hrange : LinearMap.range U.toEuclideanLin = LinearMap.range G.toEuclideanLin) :
    U * Uᵀ = rangeProjector G := by
  have hsymm : (U * Uᵀ)ᵀ = U * Uᵀ := by
    simp
  have hrange_eq : LinearMap.range (U * Uᵀ).toEuclideanLin =
      LinearMap.range (rangeProjector G).toEuclideanLin := by
    rw [range_toEuclideanLin_rangeProjector, ← hrange]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨Uᵀ.toEuclideanLin y, ?_⟩
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    · rintro _ ⟨y, rfl⟩
      refine ⟨U.toEuclideanLin y, ?_⟩
      have hUUU : (U * Uᵀ * U).toEuclideanLin y = U.toEuclideanLin y := by
        rw [Matrix.mul_assoc, hU, Matrix.mul_one]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hUUU
  calc U * Uᵀ = (rangeProjector G * (U * Uᵀ))ᵀ := by
          rw [idem_mul_eq_right (rangeProjector_mul_self G) hrange_eq.le, hsymm]
    _ = (U * Uᵀ) * rangeProjector G := by
          rw [Matrix.transpose_mul, hsymm, (isSymm_rangeProjector G).eq]
    _ = rangeProjector G := idem_mul_eq_right (mul_transpose_idem hU) hrange_eq.ge

/-- Under $U^\top U = I_k$ and $\mathrm{range}(U) = \mathrm{range}(G)$, `lowRankUncertaintyScore`
equals `uncertaintyScore Jx (covNoEig G)`. -/
theorem lowRankUncertaintyScore_eq_uncertaintyScore_covNoEig (Jx : Matrix (Fin t) (Fin p) ℝ)
    {U : Matrix (Fin p) (Fin k) ℝ} {G : Matrix (Fin p) (Fin p) ℝ} (hU : Uᵀ * U = 1)
    (hrange : LinearMap.range U.toEuclideanLin = LinearMap.range G.toEuclideanLin) :
    lowRankUncertaintyScore Jx U = uncertaintyScore Jx (covNoEig G) := by
  rw [lowRankUncertaintyScore_def, covNoEig_def,
    mul_transpose_eq_rangeProjector_of_range_eq hU hrange]

/-- Sketched Lanczos Uncertainty (`SLU`) score $\|J_x\|_F^2 - \|U_S^\top (S J_x^\top)\|_F^2$. -/
def sketchedLanczosScore (Jx : Matrix (Fin t) (Fin p) ℝ) (S : Matrix (Fin s) (Fin p) ℝ)
    (U_S : Matrix (Fin s) (Fin k) ℝ) : ℝ :=
  ‖Jx‖ ^ 2 - ‖U_Sᵀ * (S * Jxᵀ)‖ ^ 2

theorem sketchedLanczosScore_def (Jx : Matrix (Fin t) (Fin p) ℝ) (S : Matrix (Fin s) (Fin p) ℝ)
    (U_S : Matrix (Fin s) (Fin k) ℝ) :
    sketchedLanczosScore Jx S U_S = ‖Jx‖ ^ 2 - ‖U_Sᵀ * (S * Jxᵀ)‖ ^ 2 := by
  rfl

/-- Exact algebraic bridge between `sketchedLanczosScore` and `lowRankUncertaintyScore`. -/
theorem abs_sketchedLanczosScore_sub_lowRankUncertaintyScore (Jx : Matrix (Fin t) (Fin p) ℝ)
    (S : Matrix (Fin s) (Fin p) ℝ) (U : Matrix (Fin p) (Fin k) ℝ)
    (U_S : Matrix (Fin s) (Fin k) ℝ) :
    |sketchedLanczosScore Jx S U_S - lowRankUncertaintyScore Jx U| =
      |‖U_Sᵀ * (S * Jxᵀ)‖ ^ 2 - ‖Uᵀ * Jxᵀ‖ ^ 2| := by
  rw [sketchedLanczosScore_def, lowRankUncertaintyScore_eq_frobenius_sub_transpose,
    sub_sub_sub_cancel_left, abs_sub_comm]

/-- End-to-end high-probability `SLU` approximation guarantee (`0 < ε, δ < 1 / 2`): for any
full-column-rank Lanczos basis $V \in \mathbb{R}^{p \times k}$ and query Jacobian
$J_x \in \mathbb{R}^{t \times p}$, drawing $S \sim \mathrm{SRFT}(p, s)$ yields with probability
$> 1 - \delta$ that $S V$ has full column rank (hence admits an orthonormal factorization) and for
every post-hoc orthonormalization $V = U R$ and sketched orthonormalization $S V = U_S R_S$,
$|\mathrm{sketchedLanczosScore}(J_x, S, U_S) - \mathrm{lowRankUncertaintyScore}(J_x, U)| \le
\varepsilon \|J_x\|_F^2$ (matching eq. `(13)` of Lemma A.1, $(1 \pm \varepsilon)\|J_x\|_F^2 -
\|U^\top J_x^\top\|_F^2$, i.e. the `"up to a factor 1 ± ε"` prose in `sections/03method.tex:117`).
-/
theorem probReal_sketchedLanczosScore_approx [NeZero p] (hk : 1 ≤ k) (ht : 1 ≤ t)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : Function.Injective V.mulVec)
    (Jx : Matrix (Fin t) (Fin p) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs : 7776 * ε⁻¹ ^ 2 * (2 * (k : ℝ) + Real.log (4 * (p : ℝ) * (t : ℝ) / δ)) *
      Real.log (16 * (t : ℝ) * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | Function.Injective (Matrix.realSRFT p s ω * V).mulVec ∧
        (∃ U_S R_S, IsOrthonormalFactorization (Matrix.realSRFT p s ω * V) U_S R_S) ∧
        ∀ U R U_S R_S, IsOrthonormalFactorization V U R →
          IsOrthonormalFactorization (Matrix.realSRFT p s ω * V) U_S R_S →
          |sketchedLanczosScore Jx (Matrix.realSRFT p s ω) U_S -
            lowRankUncertaintyScore Jx U| ≤ ε * ‖Jx‖ ^ 2} := by
  refine (probReal_realSRFT_orthonormalize_sketch_matrix hk ht hV Jxᵀ hε0 hε1 hδ0 hδ1 hs).trans_le
    (MeasureTheory.measureReal_mono fun ω hω ↦
      ⟨hω.1, exists_orthonormalFactorization_of_mulVec_injective hω.1,
        fun U R U_S R_S hFV hFSV ↦ ?_⟩)
  rw [abs_sketchedLanczosScore_sub_lowRankUncertaintyScore, ← frob_transpose Jx]
  exact (hω.2 U R U_S R_S hFV hFSV).1

/-- Polynomial-failure-probability ($\delta \ge p^{-\gamma}$) end-to-end `SLU` approximation
guarantee with sample complexity $s = \Omega(t k \varepsilon^{-2} \log p \log(t k / \delta))$ and
additive error $\varepsilon \|J_x\|_F^2$ matching eq. `(13)` of Lemma A.1. -/
theorem probReal_sketchedLanczosScore_approx_of_poly_delta (hp : 2 ≤ p) (hk : 1 ≤ k) (ht : 1 ≤ t)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : Function.Injective V.mulVec)
    (Jx : Matrix (Fin t) (Fin p) ℝ) {ε δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ)
    (hs : 7776 * (γ + 9) * (t : ℝ) * (k : ℝ) * ε⁻¹ ^ 2 * Real.log (p : ℝ) *
      Real.log (16 * (t : ℝ) * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | Function.Injective (Matrix.realSRFT p s ω * V).mulVec ∧
        (∃ U_S R_S, IsOrthonormalFactorization (Matrix.realSRFT p s ω * V) U_S R_S) ∧
        ∀ U R U_S R_S, IsOrthonormalFactorization V U R →
          IsOrthonormalFactorization (Matrix.realSRFT p s ω * V) U_S R_S →
          |sketchedLanczosScore Jx (Matrix.realSRFT p s ω) U_S -
            lowRankUncertaintyScore Jx U| ≤ ε * ‖Jx‖ ^ 2} := by
  have : NeZero p := ⟨by omega⟩
  refine (probReal_realSRFT_orthonormalize_sketch_matrix_of_poly_delta hp hk ht hV Jxᵀ hε0 hε1
    hδ0 hδ1 hγ hδ_poly hs).trans_le (MeasureTheory.measureReal_mono fun ω hω ↦
      ⟨hω.1, exists_orthonormalFactorization_of_mulVec_injective hω.1,
        fun U R U_S R_S hFV hFSV ↦ ?_⟩)
  rw [abs_sketchedLanczosScore_sub_lowRankUncertaintyScore, ← frob_transpose Jx]
  exact (hω.2 U R U_S R_S hFV hFSV).1

/-- End-to-end constructive Algorithm 1 + Algorithm 2 guarantee (`sections/03method.tex:51-66,
103-123`): for symmetric $G$, initial vector $v_0$ with Krylov non-breakdown
$\dim \mathcal{K}_k(G, v_0) = k$, and query Jacobian $J_x$, running 3-term Lanczos with streaming
`Matrix.realSRFT` sketching (`sketchedLanczosSketch`) produces with probability $> 1 - \delta$ a
full-column-rank sketch whose orthonormalization $U_S$ satisfies `IsSketchedLanczosOutput` and
approximates `lowRankUncertaintyScore Jx (G.lanczosQ v₀ k)` within $\varepsilon \|J_x\|_F^2$. -/
theorem probReal_sketchedLanczos_endToEnd [NeZero p] (hk : 1 ≤ k) (ht : 1 ≤ t)
    {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm) {v₀ : EuclideanSpace ℝ (Fin p)}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace G.toEuclideanLin v₀ k) = k)
    (Jx : Matrix (Fin t) (Fin p) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs : 7776 * ε⁻¹ ^ 2 * (2 * (k : ℝ) + Real.log (4 * (p : ℝ) * (t : ℝ) / δ)) *
      Real.log (16 * (t : ℝ) * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | Function.Injective (sketchedLanczosSketch (Matrix.realSRFT p s ω) G v₀ k).mulVec ∧
        (∃ U_S R_S, IsOrthonormalFactorization
          (sketchedLanczosSketch (Matrix.realSRFT p s ω) G v₀ k) U_S R_S) ∧
        ∀ U_S R_S, IsOrthonormalFactorization
          (sketchedLanczosSketch (Matrix.realSRFT p s ω) G v₀ k) U_S R_S →
          IsSketchedLanczosOutput G (Matrix.realSRFT p s ω)
            (G.lanczosQ v₀ k) (G.lanczosT v₀ k) U_S R_S ∧
          |sketchedLanczosScore Jx (Matrix.realSRFT p s ω) U_S -
            lowRankUncertaintyScore Jx (G.lanczosQ v₀ k)| ≤ ε * ‖Jx‖ ^ 2} := by
  have hLan := isLanczosTridiagDecomp_lanczos hG hdim
  have hQ_orth : (G.lanczosQ v₀ k)ᵀ * G.lanczosQ v₀ k = 1 :=
    (isLanczosTridiagDecomp_iff.mp hLan).2.1
  have hQ_inj : Function.Injective (G.lanczosQ v₀ k).mulVec := fun x y hxy ↦ by
    calc x = (G.lanczosQ v₀ k)ᵀ *ᵥ ((G.lanczosQ v₀ k) *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec]
      _ = y := by
          rw [hxy, Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec]
  have hFQ : IsOrthonormalFactorization (G.lanczosQ v₀ k) (G.lanczosQ v₀ k) 1 :=
    isOrthonormalFactorization_iff_transpose.mpr ⟨(Matrix.mul_one _).symm, hQ_orth⟩
  refine (probReal_sketchedLanczosScore_approx hk ht hQ_inj Jx hε0 hε1 hδ0 hδ1 hs).trans_le
    (MeasureTheory.measureReal_mono fun ω hω ↦ ?_)
  simp_rw [sketchedLanczosSketch_eq_mul_lanczosQ]
  exact ⟨hω.1, hω.2.1, fun U_S R_S hFSV ↦
    ⟨⟨hLan, hFSV⟩, hω.2.2 (G.lanczosQ v₀ k) 1 U_S R_S hFQ hFSV⟩⟩

/-- Block Frobenius-square splitting for `[A | B]ᵀ * M`:
$\|[A \mid B]^\top M\|_F^2 = \|A^\top M\|_F^2 + \|B^\top M\|_F^2$. -/
theorem frob_sq_transpose_concatCols_mul {m n : ℕ} (A : Matrix (Fin m) (Fin k₀) ℝ)
    (B : Matrix (Fin m) (Fin k₁) ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖(Matrix.concatCols A B)ᵀ * M‖ ^ 2 = ‖Aᵀ * M‖ ^ 2 + ‖Bᵀ * M‖ ^ 2 := by
  have hsq ( r c : ℕ ) (X : Matrix (Fin r) (Fin c) ℝ) :
      ‖X‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin c, X i j ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hsq _ _ ((Matrix.concatCols A B)ᵀ * M), hsq _ _ (Aᵀ * M), hsq _ _ (Bᵀ * M), Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mul_apply]
  · refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mul_apply]

/-- Deterministic error decomposition for Preconditioned Sketched Lanczos
(`sections/03method.tex:76`): using `[S U₀ | U_S]` bounds the `SLU` score error by the sum of the
top-$k_0$ block error and the deflated-$k_1$ block error. -/
theorem abs_sketchedLanczosScore_concatCols_sub_le (Jx : Matrix (Fin t) (Fin p) ℝ)
    (S : Matrix (Fin s) (Fin p) ℝ) (U₀ : Matrix (Fin p) (Fin k₀) ℝ)
    (U₁ : Matrix (Fin p) (Fin k₁) ℝ) (U_S : Matrix (Fin s) (Fin k₁) ℝ) :
    |sketchedLanczosScore Jx S (Matrix.concatCols (S * U₀) U_S) -
        lowRankUncertaintyScore Jx (Matrix.concatCols U₀ U₁)| ≤
      |‖(S * U₀)ᵀ * (S * Jxᵀ)‖ ^ 2 - ‖U₀ᵀ * Jxᵀ‖ ^ 2| +
        |‖U_Sᵀ * (S * Jxᵀ)‖ ^ 2 - ‖U₁ᵀ * Jxᵀ‖ ^ 2| := by
  rw [abs_sketchedLanczosScore_sub_lowRankUncertaintyScore,
    frob_sq_transpose_concatCols_mul (S * U₀) U_S (S * Jxᵀ),
    frob_sq_transpose_concatCols_mul U₀ U₁ Jxᵀ]
  have hsplit : (‖(S * U₀)ᵀ * (S * Jxᵀ)‖ ^ 2 + ‖U_Sᵀ * (S * Jxᵀ)‖ ^ 2) -
      (‖U₀ᵀ * Jxᵀ‖ ^ 2 + ‖U₁ᵀ * Jxᵀ‖ ^ 2) =
      (‖(S * U₀)ᵀ * (S * Jxᵀ)‖ ^ 2 - ‖U₀ᵀ * Jxᵀ‖ ^ 2) +
        (‖U_Sᵀ * (S * Jxᵀ)‖ ^ 2 - ‖U₁ᵀ * Jxᵀ‖ ^ 2) := by
    ring
  rw [hsplit]
  exact abs_add_le _ _

/-- End-to-end high-probability SRFT approximation guarantee for Preconditioned Sketched Lanczos
(`sections/03method.tex:69-76`): for orthonormal $U_0 \in \mathbb{R}^{p \times k_0}$ and
full-column-rank $V_1 \in \mathbb{R}^{p \times k_1}$, the concatenated basis
`Matrix.concatCols (S * U₀) U_S` approximates `lowRankUncertaintyScore Jx (Matrix.concatCols U₀ U₁)`
within $\varepsilon \|J_x\|_F^2$ with probability $> 1 - \delta$. -/
theorem probReal_precond_sketchedLanczosScore_approx [NeZero p]
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (ht : 1 ≤ t)
    {U₀ : Matrix (Fin p) (Fin k₀) ℝ} (hU₀ : U₀ᵀ * U₀ = 1)
    {V₁ : Matrix (Fin p) (Fin k₁) ℝ} (hV₁ : Function.Injective V₁.mulVec)
    (Jx : Matrix (Fin t) (Fin p) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hs₀ : 3456 * (k₀ : ℝ) * ε⁻¹ ^ 2 * (2 + Real.log (8 * p * t * k₀ / δ)) *
      Real.log (32 * t * k₀ / δ) ≤ s)
    (hs₁ : 31104 * ε⁻¹ ^ 2 * (2 * k₁ + Real.log (8 * p * t / δ)) *
      Real.log (32 * t * k₁ / δ) ≤ s) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | Function.Injective (Matrix.realSRFT p s ω * V₁).mulVec ∧
        (∃ U_S R_S, IsOrthonormalFactorization (Matrix.realSRFT p s ω * V₁) U_S R_S) ∧
        ∀ U₁ R₁ U_S R_S, IsOrthonormalFactorization V₁ U₁ R₁ →
          IsOrthonormalFactorization (Matrix.realSRFT p s ω * V₁) U_S R_S →
          |sketchedLanczosScore Jx (Matrix.realSRFT p s ω)
              (Matrix.concatCols (Matrix.realSRFT p s ω * U₀) U_S) -
            lowRankUncertaintyScore Jx (Matrix.concatCols U₀ U₁)| ≤ ε * ‖Jx‖ ^ 2} := by
  refine (probReal_realSRFT_precond_sketch_matrix hk₀ hk₁ ht hU₀ hV₁ Jxᵀ hε0 hε1 hδ0 hδ1
    hs₀ hs₁).trans_le (MeasureTheory.measureReal_mono fun ω ⟨h₀, hinj, h₁⟩ ↦
      ⟨hinj, exists_orthonormalFactorization_of_mulVec_injective hinj,
        fun U₁ R₁ U_S R_S hFV hFSV ↦ ?_⟩)
  have h1 := h₁ U₁ R₁ U_S R_S hFV hFSV
  rw [← frob_transpose Jx]
  exact (abs_sketchedLanczosScore_concatCols_sub_le Jx (Matrix.realSRFT p s ω) U₀ U₁ U_S).trans
    (by linarith)

end UncertaintyScores

/-! ### 4. Memory Footprint Identities and Differentiable Neural Predictor Witness -/

/-- Preprocessing floating-point memory `(p + s) + 3 * p + s * k` of Sketched Lanczos. -/
def sluPreprocMemory (p s k : ℕ) : ℕ :=
  (p + s) + 3 * p + s * k

theorem sluPreprocMemory_def (p s k : ℕ) : sluPreprocMemory p s k = (p + s) + 3 * p + s * k := by
  rfl

/-- Query-time floating-point memory `(p + s) + s * k` of `SLU`. -/
def sluQueryMemory (p s k : ℕ) : ℕ :=
  (p + s) + s * k

theorem sluQueryMemory_def (p s k : ℕ) : sluQueryMemory p s k = (p + s) + s * k := by
  rfl

/-- Preconditioned Sketched Lanczos preprocessing memory adding $k_0 \cdot p$ floats for storing the
exact top-$k_0$ eigenvectors $U_0$ (`sections/03method.tex:76`). -/
def precondSluPreprocMemory (p s k₀ k₁ : ℕ) : ℕ :=
  k₀ * p + sluPreprocMemory p s (k₀ + k₁)

theorem precondSluPreprocMemory_def (p s k₀ k₁ : ℕ) :
    precondSluPreprocMemory p s k₀ k₁ = k₀ * p + sluPreprocMemory p s (k₀ + k₁) := by
  rfl

/-- Closed-form preprocessing memory identity `sluPreprocMemory p s k = 4 * p + s * (k + 1)`. -/
theorem sluPreprocMemory_eq (p s k : ℕ) : sluPreprocMemory p s k = 4 * p + s * (k + 1) := by
  rw [sluPreprocMemory_def]
  ring

/-- Closed-form query memory identity `sluQueryMemory p s k = p + s * (k + 1)`. -/
theorem sluQueryMemory_eq (p s k : ℕ) : sluQueryMemory p s k = p + s * (k + 1) := by
  rw [sluQueryMemory_def]
  ring

/-- Closed-form preconditioned preprocessing memory `(k₀ + 4) * p + s * (k₀ + k₁ + 1)`. -/
theorem precondSluPreprocMemory_eq (p s k₀ k₁ : ℕ) :
    precondSluPreprocMemory p s k₀ k₁ = (k₀ + 4) * p + s * (k₀ + k₁ + 1) := by
  rw [precondSluPreprocMemory_def, sluPreprocMemory_eq]
  ring

/-- Query-time memory is bounded above by preprocessing memory. -/
theorem sluQueryMemory_le_sluPreprocMemory (p s k : ℕ) :
    sluQueryMemory p s k ≤ sluPreprocMemory p s k := by
  rw [sluQueryMemory_def, sluPreprocMemory_def]
  omega

/-- Preprocessing and query memory strictly beat `p * k` when `4 * p + s * (k + 1) < p * k`. -/
theorem sluPreprocMemory_lt_mul {p s k : ℕ} (h : 4 * p + s * (k + 1) < p * k) :
    sluPreprocMemory p s k < p * k ∧ sluQueryMemory p s k < p * k := by
  rw [sluPreprocMemory_eq]
  exact ⟨h, (sluQueryMemory_le_sluPreprocMemory p s k).trans_lt (by rwa [sluPreprocMemory_eq])⟩

open scoped Matrix.Norms.Frobenius in
/-- Concrete non-degenerate differentiable predictor `f : EuclideanSpace ℝ (Fin 3) → ℝ →
EuclideanSpace ℝ (Fin 2)` (`p = 3`, `t = 2`, `n = 1`, `k = 1`, `s = 2`) jointly inhabiting
`datasetGGN`, `IsSketchedLanczosOutput`, `deflatedMatrix`, positive `lowRankUncertaintyScore`,
and positive `sketchedLanczosScore`. -/
theorem exists_slu_neural_witness_fin_three :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 2))
      (θStar : EuclideanSpace ℝ (Fin 3)) (xData : Fin 1 → ℝ)
      (H : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 2) (Fin 3) ℝ)
      (V : Matrix (Fin 3) (Fin 1) ℝ) (T : Matrix (Fin 1) (Fin 1) ℝ)
      (U_S : Matrix (Fin 2) (Fin 1) ℝ) (R_S : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ x, Differentiable ℝ fun θ ↦ f θ x) ∧
        (datasetGGN f θStar xData H).PosSemidef ∧ datasetGGN f θStar xData H ≠ 0 ∧
        IsSketchedLanczosOutput (datasetGGN f θStar xData H) S V T U_S R_S ∧
        (deflatedMatrix (datasetGGN f θStar xData H) V T).PosSemidef ∧
        deflatedMatrix (datasetGGN f θStar xData H) V T ≠ 0 ∧
        deflatedMatrix (datasetGGN f θStar xData H) V T * V = 0 ∧
        0 < lowRankUncertaintyScore (paramJacobian f θStar 1) V ∧
        0 < sketchedLanczosScore (paramJacobian f θStar 1) S U_S := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  let L (x : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (p0 + x • p2).smulRight (EuclideanSpace.single 0 1) +
      (p1 + x • p2).smulRight (EuclideanSpace.single 1 1)
  let f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 2) := fun θ x ↦ L x θ
  let θStar : EuclideanSpace ℝ (Fin 3) := 0
  let xData : Fin 1 → ℝ := fun _ ↦ 0
  let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![2, 1]
  let S : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun r i ↦ if (r : ℕ) = (i : ℕ) then 1 else 0
  let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let R_S : Matrix (Fin 1) (Fin 1) ℝ := 1
  set G := datasetGGN f θStar xData H with hG_def
  let U_S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  have hJ (x : ℝ) : paramJacobian f θStar x = Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      if i = 0 then (if j = 0 then 1 else if j = 2 then x else 0)
      else (if j = 1 then 1 else if j = 2 then x else 0) := by
    ext i j
    rw [paramJacobian_apply, (L x).fderiv]
    fin_cases i
    · fin_cases j
      · simp [L, p0, p1, p2]
      · simp [L, p0, p1, p2]
      · simp [L, p0, p1, p2]
    · fin_cases j
      · simp [L, p0, p1, p2]
      · simp [L, p0, p1, p2]
      · simp [L, p0, p1, p2]
  have hG_eq : G = Matrix.diagonal ![2, 1, 0] := by
    ext i j
    rw [hG_def, datasetGGN_def, ggnMatrix_def]
    fin_cases i
    · fin_cases j
      · simp [xData, H, hJ, Matrix.mul_apply]
      · simp [xData, H, hJ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [xData, H, hJ, Matrix.mul_apply]
    · fin_cases j
      · simp [xData, H, hJ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [xData, H, hJ, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [xData, H, hJ, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases j
      · simp [xData, H, hJ, Matrix.mul_apply]
      · simp [xData, H, hJ, Matrix.mul_apply]
      · simp [xData, H, hJ, Matrix.mul_apply]
  have hG_psd : G.PosSemidef := by
    rw [hG_def, datasetGGN_def]
    refine posSemidef_ggnMatrix _ fun _ ↦ Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · norm_num
    · norm_num
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (· 0 0) (hG_eq.symm.trans h0)
    simp at h00
  have hVTV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [V, Matrix.mul_apply]
  have heig : G * V = V * T := by
    rw [hG_eq]
    ext i j
    fin_cases j
    fin_cases i
    · simp [V, T, Matrix.mul_apply]
    · simp [V, T, Matrix.mul_apply]
    · simp [V, T, Matrix.mul_apply]
  have hLan : IsLanczosTridiagDecomp G V T := by
    rw [isLanczosTridiagDecomp_iff]
    refine ⟨?_, hVTV, ?_, ?_, ?_⟩
    · rw [hG_eq]
      exact Matrix.isSymm_diagonal _
    · ext i j
      fin_cases i
      fin_cases j
      rfl
    · refine Matrix.isTridiagonal_iff.mpr fun i j hij ↦ ?_
      fin_cases i
      fin_cases j
      omega
    · rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, hVTV, Matrix.one_mul]
  have hOut : IsSketchedLanczosOutput G S V T U_S R_S := by
    rw [isSketchedLanczosOutput_iff, isOrthonormalFactorization_iff_transpose]
    refine ⟨hLan, ?_, ?_⟩
    · ext r j
      fin_cases j
      fin_cases r
      · simp [S, V, U_S, R_S, Matrix.mul_apply]
      · simp [S, V, U_S, R_S, Matrix.mul_apply]
    · ext i j
      fin_cases i
      fin_cases j
      simp [U_S, Matrix.mul_apply]
  have hDef_ne : deflatedMatrix G V T ≠ 0 := fun h0 ↦ by
    have h11 := congrArg (· 1 1) h0
    rw [deflatedMatrix_def, hG_eq] at h11
    simp [V, T, Matrix.mul_apply] at h11
  have hLow : lowRankUncertaintyScore (paramJacobian f θStar 1) V = 3 := by
    rw [lowRankUncertaintyScore_def, uncertaintyScore_def, hJ 1, Matrix.trace]
    simp [V, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hSLU : sketchedLanczosScore (paramJacobian f θStar 1) S U_S = 3 := by
    rw [sketchedLanczosScore_def, frob_sq_eq_trace, frob_sq_eq_trace, hJ 1]
    simp [S, U_S, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  exact ⟨f, θStar, xData, H, S, V, T, U_S, R_S, fun x ↦ (L x).differentiable, hG_psd, hG_ne,
    hOut, posSemidef_deflatedMatrix hG_psd hVTV heig, hDef_ne,
    deflatedMatrix_mul_basis_eq_zero hVTV heig, by linarith, by linarith⟩

end Papers.arxiv_2409_15008
