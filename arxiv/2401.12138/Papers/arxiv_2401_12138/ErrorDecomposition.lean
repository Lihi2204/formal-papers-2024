/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.LogLipschitz
public import Papers.arxiv_2401_12138.GPOpInfFramework

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Error Decomposition, Lipschitz Bridges, and Pointwise Differential Estimates

Formalization of the Euclidean Lipschitz bridges, error decomposition (`e = ρ + θ`),
Gronwall amplification coefficients, and division-free pointwise derivative inequalities in
Section 4 (`\label{sec:err}`, lines 760–864 and 918–926) of Yuwei Geng, Jasdeep Singh, Lili Ju,
Boris Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order
Models for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`). Integrated Grönwall bounds and Section 4
witnesses live in `Papers.«arxiv-2401.12138».ErrorEstimate` and
`Papers.«arxiv-2401.12138».ErrorEstimateWitnesses`.

## Main declarations

- **Euclidean norms & Lipschitz bridges**:
  `Papers.«arxiv-2401.12138».qNorm_one_eq_norm`,
  `Papers.«arxiv-2401.12138».qNorm_one_eq_sqrt_dotProduct`,
  `Papers.«arxiv-2401.12138».qOpNorm_one_eq_l2OpNorm`,
  `Papers.«arxiv-2401.12138».isQLipschitzWith_one_iff_lipschitzWith`,
  `Papers.«arxiv-2401.12138».isQLipschitz_one_iff_exists_lipschitzWith`,
  `Papers.«arxiv-2401.12138».continuous_of_isQLipschitz_one`,
  `Papers.«arxiv-2401.12138».qLipschitzConst_one_eq_sSup`,
  `Papers.«arxiv-2401.12138».qLogLipschitzConst_one_eq`.
- **Error decomposition & pointwise bounds**:
  `Papers.«arxiv-2401.12138».romApproxError`, `Papers.«arxiv-2401.12138».projErrorRho`,
  `Papers.«arxiv-2401.12138».reducedErrorTheta`, `Papers.«arxiv-2401.12138».dataErrorZeta`,
  `Papers.«arxiv-2401.12138».optErrorEta`, `Papers.«arxiv-2401.12138».optErrorEtaProj`,
  `Papers.«arxiv-2401.12138».romApproxError_eq_add`,
  `Papers.«arxiv-2401.12138».dotProduct_projErrorRho_reducedErrorTheta`,
  `Papers.«arxiv-2401.12138».qNormSq_one_romApproxError`,
  `Papers.«arxiv-2401.12138».errorConstC1`, `Papers.«arxiv-2401.12138».errorConstC2`,
  `Papers.«arxiv-2401.12138».errorBoundAlpha`, `Papers.«arxiv-2401.12138».errorBoundCoeff`,
  `Papers.«arxiv-2401.12138».hasDerivAt_reducedErrorTheta`,
  `Papers.«arxiv-2401.12138».reducedErrorTheta_deriv_decomp`,
  `Papers.«arxiv-2401.12138».reducedErrorTheta_deriv_decomp_proj`,
  `Papers.«arxiv-2401.12138».dotProduct_mulVec_proj_dataErrorZeta_le`,
  `Papers.«arxiv-2401.12138».dotProduct_mulVec_optErrorEta_le`,
  `Papers.«arxiv-2401.12138».dotProduct_mulVec_gradH_sub_proj_le`,
  `Papers.«arxiv-2401.12138».dotProduct_mulVec_gradH_proj_sub_rom_le`,
  `Papers.«arxiv-2401.12138».dotProduct_reducedErrorTheta_deriv_le`,
  `Papers.«arxiv-2401.12138».dotProduct_reducedErrorTheta_deriv_le_proj`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{sec:err}` (lines 760–926),
  strictly before `\end{document}`:
  - Lipschitz constants (L766–773): `Matrix.IsQLipschitz`, `Matrix.qLipschitzConst`,
    `Matrix.qLogLipschitzConst`, `Papers.«arxiv-2401.12138».qLipschitzConst_one_eq_sSup`,
    `Papers.«arxiv-2401.12138».qLogLipschitzConst_one_eq`.
  - Error decomposition (L800–809, L897): `Papers.«arxiv-2401.12138».romApproxError`,
    `Papers.«arxiv-2401.12138».projErrorRho`, `Papers.«arxiv-2401.12138».reducedErrorTheta`,
    `Papers.«arxiv-2401.12138».dataErrorZeta`, `Papers.«arxiv-2401.12138».optErrorEta`,
    `Papers.«arxiv-2401.12138».romApproxError_eq_add`,
    `Papers.«arxiv-2401.12138».dotProduct_projErrorRho_reducedErrorTheta`,
    `Papers.«arxiv-2401.12138».qNormSq_one_romApproxError`.
  - Derivative splitting & termwise bounds `\eqref{eq:d_theta00}`,
    `\eqref{eq:err_projH0}`–`\eqref{eq:err_MF}` (L810–859):
    `Papers.«arxiv-2401.12138».hasDerivAt_reducedErrorTheta`,
    `Papers.«arxiv-2401.12138».reducedErrorTheta_deriv_decomp`,
    `Papers.«arxiv-2401.12138».dotProduct_mulVec_proj_dataErrorZeta_le`,
    `Papers.«arxiv-2401.12138».dotProduct_mulVec_optErrorEta_le`,
    `Papers.«arxiv-2401.12138».dotProduct_mulVec_gradH_sub_proj_le`,
    `Papers.«arxiv-2401.12138».dotProduct_mulVec_gradH_proj_sub_rom_le`,
    `Papers.«arxiv-2401.12138».dotProduct_reducedErrorTheta_deriv_le`.
  - Projected-snapshot remark `\eqref{eq:F2}` (L918–925):
    `Papers.«arxiv-2401.12138».optErrorEtaProj`,
    `Papers.«arxiv-2401.12138».reducedErrorTheta_deriv_decomp_proj`,
    `Papers.«arxiv-2401.12138».dotProduct_reducedErrorTheta_deriv_le_proj`.

## Formalization notes

- **Division by `‖θ‖` in `\eqref{eq:d_theta}` (`manuscript_R1.tex`, L826–828)**:
  Avoided via `Papers.«arxiv-2401.12138».dotProduct_reducedErrorTheta_deriv_le` and
  `Matrix.qNorm_one_le_gronwall_of_dotProduct_deriv_le`.
- **Leading coefficient in Theorem `\label{thm:1}` (`manuscript_R1.tex`, L788)**:
  See `Papers.«arxiv-2401.12138».ErrorEstimate` and
  `Papers.«arxiv-2401.12138».ErrorEstimateWitnesses`.
-/

public section

open Matrix MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2401_12138

/-! ### 1. Euclidean Norms, Operator Norms, and Lipschitz Bridges -/

section EuclideanLipschitzBridges

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Euclidean `Matrix.qNorm 1` equals the `EuclideanSpace ℝ n` norm `‖WithLp.toLp 2 x‖`. -/
theorem qNorm_one_eq_norm (x : n → ℝ) :
    Matrix.qNorm (1 : Matrix n n ℝ) x = ‖WithLp.toLp 2 x‖ := by
  rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one]

/-- Euclidean `Matrix.qNorm 1` equals `Real.sqrt (x ⬝ᵥ x)`. -/
theorem qNorm_one_eq_sqrt_dotProduct (x : n → ℝ) :
    Matrix.qNorm (1 : Matrix n n ℝ) x = Real.sqrt (x ⬝ᵥ x) := by
  rw [Matrix.qNorm_def, Matrix.qNormSq_one]

/-- Euclidean `Matrix.qOpNorm 1 A` coincides with Mathlib's $\ell_2$ matrix operator norm `‖A‖`. -/
theorem qOpNorm_one_eq_l2OpNorm (A : Matrix n n ℝ) :
    Matrix.qOpNorm (1 : Matrix n n ℝ) A = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine Matrix.qOpNorm_le_of_forall_le (norm_nonneg A) fun x ↦ ?_
    have hact : WithLp.toLp 2 (A *ᵥ x) = A.toEuclideanLin (WithLp.toLp 2 x) := by
      apply WithLp.ofLp_injective 2; simp only [Matrix.toLpLin_apply]
    rw [qNorm_one_eq_norm, qNorm_one_eq_norm, hact]
    exact Matrix.norm_toEuclideanLin_le A (WithLp.toLp 2 x)
  · refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Matrix.qOpNorm_nonneg 1 A)
        fun x ↦ ?_
    have hact : A.toEuclideanLin x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
      apply WithLp.ofLp_injective 2; simp only [Matrix.toLpLin_apply]
    have hx : WithLp.toLp 2 x.ofLp = x := rfl
    rw [hact, ← qNorm_one_eq_norm, ← hx, ← qNorm_one_eq_norm]
    exact Matrix.qNorm_mulVec_le_qOpNorm Matrix.PosDef.one A x.ofLp

/-- Equivalence between `Matrix.IsQLipschitzWith 1 K F` and `LipschitzWith K` on
`EuclideanSpace ℝ n`. -/
theorem isQLipschitzWith_one_iff_lipschitzWith (K : NNReal) (F : (n → ℝ) → (n → ℝ)) :
    Matrix.IsQLipschitzWith (1 : Matrix n n ℝ) K F ↔
      LipschitzWith K (fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (F x.ofLp)) := by
  rw [Matrix.isQLipschitzWith_iff, lipschitzWith_iff_dist_le_mul]
  have hd : ∀ u v : n → ℝ, dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) =
      Matrix.qNorm (1 : Matrix n n ℝ) (u - v) := fun u v ↦ by
    rw [dist_eq_norm, qNorm_one_eq_norm]; rfl
  refine ⟨fun h x y ↦ ?_, fun h ↦ ⟨K.coe_nonneg, fun u v ↦ ?_⟩⟩
  · simpa only [hd] using h.2 x.ofLp y.ofLp
  · simpa only [← hd] using h (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Equivalence between `Matrix.IsQLipschitz 1 F` and existence of `LipschitzWith K`. -/
theorem isQLipschitz_one_iff_exists_lipschitzWith (F : (n → ℝ) → (n → ℝ)) :
    Matrix.IsQLipschitz (1 : Matrix n n ℝ) F ↔
      ∃ K : NNReal, LipschitzWith K (fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (F x.ofLp)) := by
  rw [Matrix.isQLipschitz_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun ⟨K, hK⟩ ↦ ?_⟩
  · obtain ⟨hL0, hL2⟩ := (Matrix.isQLipschitzWith_iff).mp hL
    exact ⟨⟨L, hL0⟩, (isQLipschitzWith_one_iff_lipschitzWith ⟨L, hL0⟩ F).mp
      ((Matrix.isQLipschitzWith_iff).mpr ⟨hL0, hL2⟩)⟩
  · exact ⟨K, (isQLipschitzWith_one_iff_lipschitzWith K F).mpr hK⟩

/-- Every Euclidean `Matrix.IsQLipschitz 1` map `F : (n → ℝ) → (n → ℝ)` is continuous. -/
theorem continuous_of_isQLipschitz_one {F : (n → ℝ) → (n → ℝ)}
    (hF : Matrix.IsQLipschitz (1 : Matrix n n ℝ) F) : Continuous F := by
  obtain ⟨K, hK⟩ := (isQLipschitz_one_iff_exists_lipschitzWith F).mp hF
  exact (PiLp.continuous_ofLp 2 (fun _ : n ↦ ℝ)).comp
    (hK.continuous.comp (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)))

/-- On a nonempty finite state space, `Matrix.qLipschitzConst 1 F` equals the supremum over
`u ≠ v` of `‖F u - F v‖ / ‖u - v‖` whenever `Matrix.IsQLipschitz 1 F`. -/
theorem qLipschitzConst_one_eq_sSup [Nonempty n] {F : (n → ℝ) → (n → ℝ)}
    (hF : Matrix.IsQLipschitz (1 : Matrix n n ℝ) F) :
    Matrix.qLipschitzConst (1 : Matrix n n ℝ) F =
      sSup {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧
        c = Matrix.qNorm (1 : Matrix n n ℝ) (F u - F v) /
          Matrix.qNorm (1 : Matrix n n ℝ) (u - v)} := by
  rw [Matrix.qLipschitzConst_def]
  set S : Set ℝ := {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧
    c = Matrix.qNorm (1 : Matrix n n ℝ) (F u - F v) / Matrix.qNorm (1 : Matrix n n ℝ) (u - v)}
  obtain ⟨i⟩ := ‹Nonempty n›
  let u₀ : n → ℝ := Pi.single i (1 : ℝ)
  have hu₀ : u₀ ≠ (0 : n → ℝ) := fun h ↦
    (one_ne_zero (α := ℝ)) (by simpa [u₀] using congr_fun h i)
  have hS_ne : S.Nonempty := ⟨_, u₀, 0, hu₀, rfl⟩
  have hS_bdd : BddAbove S := hF.bddAbove_qLipschitzSet.mono fun _ hc ↦ Or.inr hc
  refine le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ fun c hc ↦ ?_)
    (csSup_le hS_ne fun c hc ↦ le_csSup hF.bddAbove_qLipschitzSet (Or.inr hc))
  rcases hc with rfl | hc
  · exact (div_nonneg (Matrix.qNorm_nonneg _ _) (Matrix.qNorm_nonneg _ _)).trans
      (le_csSup hS_bdd ⟨u₀, 0, hu₀, rfl⟩)
  · exact le_csSup hS_bdd hc

/-- Euclidean `Matrix.qLogLipschitzConst 1 F` equals the supremum of
`dotProduct (u - v) (F u - F v) / dotProduct (u - v) (u - v)` over `u ≠ v`. -/
theorem qLogLipschitzConst_one_eq (F : (n → ℝ) → (n → ℝ)) :
    Matrix.qLogLipschitzConst (1 : Matrix n n ℝ) F =
      sSup {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧
        c = dotProduct (u - v) (F u - F v) / dotProduct (u - v) (u - v)} := by
  rw [Matrix.qLogLipschitzConst_def]; simp only [Matrix.qInner_one, Matrix.qNormSq_one]

end EuclideanLipschitzBridges

/-! ### 2. Error Decomposition, Constants, and Pointwise Differential Estimates -/

section ErrorDefs

variable {n r : Type*}

/-- Approximate ROM solution error `e = y - Φ *ᵥ y_r`. -/
def romApproxError [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ) (yr : r → ℝ) : n → ℝ :=
  y - Phi *ᵥ yr

/-- Definitional expansion of `Papers.«arxiv-2401.12138».romApproxError`. -/
theorem romApproxError_def [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ) (yr : r → ℝ) :
    romApproxError Phi y yr = y - Phi *ᵥ yr := by rfl

@[simp, grind =] theorem romApproxError_apply [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ)
    (yr : r → ℝ) (i : n) : romApproxError Phi y yr i = y i - (Phi *ᵥ yr) i := by rfl

/-- Orthogonal subspace projection error `ρ = y - (Φ * Φᵀ) *ᵥ y`. -/
def projErrorRho [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ) : n → ℝ :=
  y - (Phi * Phiᵀ) *ᵥ y

/-- Definitional expansion of `Papers.«arxiv-2401.12138».projErrorRho`. -/
theorem projErrorRho_def [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ) :
    projErrorRho Phi y = y - (Phi * Phiᵀ) *ᵥ y := by rfl

@[simp, grind =] theorem projErrorRho_apply [Fintype n] [Fintype r] (Phi : Matrix n r ℝ)
    (y : n → ℝ) (i : n) : projErrorRho Phi y i = y i - ((Phi * Phiᵀ) *ᵥ y) i := by rfl

/-- Identification of `projErrorRho` using `Matrix.qOrthProj 1 Phi`. -/
theorem projErrorRho_eq_sub_qOrthProj [Fintype n] [Fintype r] [DecidableEq n]
    (Phi : Matrix n r ℝ) (y : n → ℝ) :
    projErrorRho Phi y = y - Matrix.qOrthProj (1 : Matrix n n ℝ) Phi *ᵥ y := by
  rw [projErrorRho_def, Matrix.qOrthProj_def, Matrix.mul_one]

/-- Reduced-subspace tracking error `θ = (Φ * Φᵀ) *ᵥ y - Φ *ᵥ y_r`. -/
def reducedErrorTheta [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ) (yr : r → ℝ) :
    n → ℝ := (Phi * Phiᵀ) *ᵥ y - Phi *ᵥ yr

/-- Definitional expansion of `Papers.«arxiv-2401.12138».reducedErrorTheta`. -/
theorem reducedErrorTheta_def [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ)
    (yr : r → ℝ) : reducedErrorTheta Phi y yr = (Phi * Phiᵀ) *ᵥ y - Phi *ᵥ yr := by rfl

@[simp, grind =] theorem reducedErrorTheta_apply [Fintype n] [Fintype r] (Phi : Matrix n r ℝ)
    (y : n → ℝ) (yr : r → ℝ) (i : n) :
    reducedErrorTheta Phi y yr i = ((Phi * Phiᵀ) *ᵥ y) i - (Phi *ᵥ yr) i := by rfl

/-- Representation `θ = Φ *ᵥ (Φᵀ *ᵥ y - y_r)`. -/
theorem reducedErrorTheta_eq_mulVec [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (y : n → ℝ)
    (yr : r → ℝ) : reducedErrorTheta Phi y yr = Phi *ᵥ (Phiᵀ *ᵥ y - yr) := by
  rw [reducedErrorTheta_def, mulVec_sub, mulVec_mulVec]

/-- Identification of `reducedErrorTheta` using `Matrix.qOrthProj 1 Phi`. -/
theorem reducedErrorTheta_eq_qOrthProj_sub [Fintype n] [Fintype r] [DecidableEq n]
    (Phi : Matrix n r ℝ) (y : n → ℝ) (yr : r → ℝ) :
    reducedErrorTheta Phi y yr = Matrix.qOrthProj (1 : Matrix n n ℝ) Phi *ᵥ y - Phi *ᵥ yr := by
  rw [reducedErrorTheta_def, Matrix.qOrthProj_def, Matrix.mul_one]

/-- Under `yr = Φᵀ *ᵥ y`, `reducedErrorTheta` vanishes. -/
@[simp, grind =] theorem reducedErrorTheta_proj_initial [Fintype n] [Fintype r]
    (Phi : Matrix n r ℝ) (y : n → ℝ) : reducedErrorTheta Phi y (Phiᵀ *ᵥ y) = 0 := by
  rw [reducedErrorTheta_def, mulVec_mulVec, sub_self]

/-- Time-derivative data approximation error `ζ = ẏ - D_t[y]`. -/
def dataErrorZeta (ydot Dt_y : n → ℝ) : n → ℝ := ydot - Dt_y

/-- Definitional expansion of `Papers.«arxiv-2401.12138».dataErrorZeta`. -/
theorem dataErrorZeta_def (ydot Dt_y : n → ℝ) : dataErrorZeta ydot Dt_y = ydot - Dt_y := by rfl

@[simp, grind =] theorem dataErrorZeta_apply (ydot Dt_y : n → ℝ) (i : n) :
    dataErrorZeta ydot Dt_y i = ydot i - Dt_y i := by rfl

/-- Operator-inference optimization residual `η = Φᵀ *ᵥ D_t[y] - D_r *ᵥ (Φᵀ *ᵥ ∇H(y))`. -/
def optErrorEta [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Dt_y y : n → ℝ) : r → ℝ :=
  Phiᵀ *ᵥ Dt_y - Dr *ᵥ (Phiᵀ *ᵥ gradH y)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».optErrorEta`. -/
theorem optErrorEta_def [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Dt_y y : n → ℝ) :
    optErrorEta Phi Dr gradH Dt_y y = Phiᵀ *ᵥ Dt_y - Dr *ᵥ (Phiᵀ *ᵥ gradH y) := by rfl

@[simp, grind =] theorem optErrorEta_apply [Fintype n] [Fintype r] (Phi : Matrix n r ℝ)
    (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Dt_y y : n → ℝ) (i : r) :
    optErrorEta Phi Dr gradH Dt_y y i = (Phiᵀ *ᵥ Dt_y) i - (Dr *ᵥ (Phiᵀ *ᵥ gradH y)) i := by rfl

/-- Projected-snapshot optimization residual:
`η_proj = Φᵀ *ᵥ D_t[y] - D_r *ᵥ (Φᵀ *ᵥ ∇H((Φ * Φᵀ) *ᵥ y))`. -/
def optErrorEtaProj [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Dt_y y : n → ℝ) : r → ℝ :=
  Phiᵀ *ᵥ Dt_y - Dr *ᵥ (Phiᵀ *ᵥ gradH ((Phi * Phiᵀ) *ᵥ y))

/-- Definitional expansion of `Papers.«arxiv-2401.12138».optErrorEtaProj`. -/
theorem optErrorEtaProj_def [Fintype n] [Fintype r] (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (Dt_y y : n → ℝ) :
    optErrorEtaProj Phi Dr gradH Dt_y y =
      Phiᵀ *ᵥ Dt_y - Dr *ᵥ (Phiᵀ *ᵥ gradH ((Phi * Phiᵀ) *ᵥ y)) := by rfl

@[simp, grind =] theorem optErrorEtaProj_apply [Fintype n] [Fintype r] (Phi : Matrix n r ℝ)
    (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Dt_y y : n → ℝ) (i : r) :
    optErrorEtaProj Phi Dr gradH Dt_y y i =
      (Phiᵀ *ᵥ Dt_y) i - (Dr *ᵥ (Phiᵀ *ᵥ gradH ((Phi * Phiᵀ) *ᵥ y))) i := by rfl

/-- Identification of `optErrorEtaProj` as `optErrorEta` evaluated at `(Φ * Φᵀ) *ᵥ y`. -/
theorem optErrorEtaProj_eq_optErrorEta [Fintype n] [Fintype r] (Phi : Matrix n r ℝ)
    (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) (Dt_y y : n → ℝ) :
    optErrorEtaProj Phi Dr gradH Dt_y y = optErrorEta Phi Dr gradH Dt_y ((Phi * Phiᵀ) *ᵥ y) := by
  rfl

end ErrorDefs

section ErrorOrthogonality

variable {n r : Type*} [Fintype n] [Fintype r]

/-- Fundamental error splitting `e = ρ + θ`. -/
theorem romApproxError_eq_add (Phi : Matrix n r ℝ) (y : n → ℝ) (yr : r → ℝ) :
    romApproxError Phi y yr = projErrorRho Phi y + reducedErrorTheta Phi y yr := by
  rw [romApproxError_def, projErrorRho_def, reducedErrorTheta_def]; abel

/-- Orthogonality `ρ ⬝ᵥ θ = 0` when `Matrix.IsQOrthonormal 1 Phi`. -/
theorem dotProduct_projErrorRho_reducedErrorTheta [DecidableEq n] [DecidableEq r]
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi)
    (y : n → ℝ) (yr : r → ℝ) :
    dotProduct (projErrorRho Phi y) (reducedErrorTheta Phi y yr) = 0 := by
  rw [projErrorRho_eq_sub_qOrthProj, reducedErrorTheta_eq_mulVec, dotProduct_comm]
  simpa only [Matrix.qInner_one] using hPhi.qInner_qOrthProj_sub y (Phiᵀ *ᵥ y - yr)

/-- Pythagorean decomposition `‖e‖₂² = ‖ρ‖₂² + ‖θ‖₂²` when `Matrix.IsQOrthonormal 1 Phi`. -/
theorem qNormSq_one_romApproxError [DecidableEq n] [DecidableEq r] {Phi : Matrix n r ℝ}
    (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) (y : n → ℝ) (yr : r → ℝ) :
    Matrix.qNormSq (1 : Matrix n n ℝ) (romApproxError Phi y yr) =
      Matrix.qNormSq (1 : Matrix n n ℝ) (projErrorRho Phi y) +
        Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi y yr) := by
  rw [romApproxError_def, projErrorRho_eq_sub_qOrthProj, reducedErrorTheta_eq_qOrthProj_sub]
  exact hPhi.qNormSq_pythagorean Matrix.isSymm_one y yr

end ErrorOrthogonality

section Constants

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]

/-- Logarithmic Lipschitz constant `C₁ = C_{log-Lip}[Φ D_r Φᵀ ∇H]`. -/
noncomputable def errorConstC1 (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) : ℝ :=
  Matrix.qLogLipschitzConst (1 : Matrix n n ℝ) (fun x ↦ (Phi * Dr * Phiᵀ) *ᵥ gradH x)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».errorConstC1`. -/
theorem errorConstC1_def (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) :
    errorConstC1 Phi Dr gradH =
      Matrix.qLogLipschitzConst (1 : Matrix n n ℝ) (fun x ↦ (Phi * Dr * Phiᵀ) *ᵥ gradH x) := by
  rfl

/-- Lipschitz amplification constant `C₂ = ‖Φ D_r Φᵀ‖₂ · C_{Lip}[∇H]`. -/
noncomputable def errorConstC2 (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) : ℝ :=
  Matrix.qOpNorm (1 : Matrix n n ℝ) (Phi * Dr * Phiᵀ) *
    Matrix.qLipschitzConst (1 : Matrix n n ℝ) gradH

/-- Definitional expansion of `Papers.«arxiv-2401.12138».errorConstC2`. -/
theorem errorConstC2_def (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ) (gradH : (n → ℝ) → (n → ℝ)) :
    errorConstC2 Phi Dr gradH = Matrix.qOpNorm (1 : Matrix n n ℝ) (Phi * Dr * Phiᵀ) *
      Matrix.qLipschitzConst (1 : Matrix n n ℝ) gradH := by rfl

/-- Reformulation of `errorConstC2` using Mathlib's $\ell_2$ matrix operator norm. -/
theorem errorConstC2_eq_l2OpNorm (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) :
    errorConstC2 Phi Dr gradH =
      ‖Phi * Dr * Phiᵀ‖ * Matrix.qLipschitzConst (1 : Matrix n n ℝ) gradH := by
  rw [errorConstC2_def, qOpNorm_one_eq_l2OpNorm]

/-- Nonnegativity of `Papers.«arxiv-2401.12138».errorConstC2`. -/
theorem errorConstC2_nonneg (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) : 0 ≤ errorConstC2 Phi Dr gradH :=
  mul_nonneg (Matrix.qOpNorm_nonneg _ _) (Matrix.qLipschitzConst_nonneg _ _)

/-- One-sided upper bound `C₁ ≤ C₂` whenever `Matrix.IsQLipschitz 1 gradH`. -/
theorem errorConstC1_le_errorConstC2 (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    {gradH : (n → ℝ) → (n → ℝ)} (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH) :
    errorConstC1 Phi Dr gradH ≤ errorConstC2 Phi Dr gradH := by
  have hcomp : Matrix.IsQLipschitz (1 : Matrix n n ℝ) ((Phi * Dr * Phiᵀ).mulVec ∘ gradH) :=
    hgrad.mulVec_comp Matrix.PosDef.one (Phi * Dr * Phiᵀ)
  have hfun : ((Phi * Dr * Phiᵀ).mulVec ∘ gradH) = fun x ↦ (Phi * Dr * Phiᵀ) *ᵥ gradH x := rfl
  rw [errorConstC1_def, errorConstC2_def, ← hfun]
  exact (hcomp.qLogLipschitzConst_le_qLipschitzConst Matrix.PosDef.one).trans
    (hgrad.qLipschitzConst_mulVec_comp_le Matrix.PosDef.one (Phi * Dr * Phiᵀ))

end Constants

section GronwallCoefficients

/-- Gronwall amplification factor `α(t) = 2 * gronwallCAlpha C₁ t = 2 ∫₀ᵗ e^{2 C₁ (t - τ)} dτ`. -/
noncomputable def errorBoundAlpha (C1 t : ℝ) : ℝ := 2 * Matrix.gronwallCAlpha C1 t

/-- Definitional expansion of `Papers.«arxiv-2401.12138».errorBoundAlpha`. -/
theorem errorBoundAlpha_def (C1 t : ℝ) :
    errorBoundAlpha C1 t = 2 * Matrix.gronwallCAlpha C1 t := by rfl

@[simp, grind =] theorem errorBoundAlpha_zero_right (C1 : ℝ) : errorBoundAlpha C1 0 = 0 := by
  rw [errorBoundAlpha_def, Matrix.gronwallCAlpha_zero_right, mul_zero]

@[simp, grind =] theorem errorBoundAlpha_zero_left (t : ℝ) : errorBoundAlpha 0 t = 2 * t := by
  rw [errorBoundAlpha_def, Matrix.gronwallCAlpha_zero_left]

/-- Convolution-integral formula `α(t) = 2 * ∫ τ in 0..t, Real.exp (2 * C₁ * (t - τ))`. -/
theorem errorBoundAlpha_eq_two_mul_integral (C1 t : ℝ) :
    errorBoundAlpha C1 t = 2 * ∫ τ in (0 : ℝ)..t, Real.exp (2 * C1 * (t - τ)) := by
  rw [errorBoundAlpha_def, Matrix.gronwallCAlpha_eq_gronwallExpInt,
    Matrix.gronwallExpInt_eq_integral_sub]

/-- Nonnegativity of `errorBoundAlpha C₁ t` for `0 ≤ t`. -/
theorem errorBoundAlpha_nonneg (C1 : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ errorBoundAlpha C1 t :=
  mul_nonneg (by norm_num) (Matrix.gronwallCAlpha_nonneg C1 ht)

/-- Monotonicity of `errorBoundAlpha C₁` on `ℝ` for every `C₁ : ℝ`. -/
theorem errorBoundAlpha_mono (C1 : ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    errorBoundAlpha C1 t₁ ≤ errorBoundAlpha C1 t₂ := by
  rw [errorBoundAlpha_def, errorBoundAlpha_def, Matrix.gronwallCAlpha_def,
    Matrix.gronwallCAlpha_def]
  have hint : Continuous (fun τ : ℝ ↦ Real.exp (2 * C1 * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hint.intervalIntegrable 0 t₁) (hint.intervalIntegrable t₁ t₂)
  have htail : 0 ≤ ∫ τ in t₁..t₂, Real.exp (2 * C1 * τ) :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le
  linarith

/-- Corrected a priori error constant `C(T) = max (1 + C₂² T α(T)) (2 T α(T))`. -/
noncomputable def errorBoundCoeff (C1 C2 T : ℝ) : ℝ :=
  max (1 + C2 ^ 2 * T * errorBoundAlpha C1 T) (2 * T * errorBoundAlpha C1 T)

/-- Definitional expansion of `Papers.«arxiv-2401.12138».errorBoundCoeff`. -/
theorem errorBoundCoeff_def (C1 C2 T : ℝ) : errorBoundCoeff C1 C2 T =
    max (1 + C2 ^ 2 * T * errorBoundAlpha C1 T) (2 * T * errorBoundAlpha C1 T) := by rfl

@[simp, grind =] theorem errorBoundCoeff_zero_right (C1 C2 : ℝ) :
    errorBoundCoeff C1 C2 0 = 1 := by
  rw [errorBoundCoeff_def, errorBoundAlpha_zero_right]; norm_num

/-- Lower bound `1 ≤ errorBoundCoeff C₁ C₂ T` whenever `0 ≤ T`. -/
theorem one_le_errorBoundCoeff (C1 C2 : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ errorBoundCoeff C1 C2 T := by
  rw [errorBoundCoeff_def]
  exact (show 1 ≤ 1 + C2 ^ 2 * T * errorBoundAlpha C1 T by
    nlinarith [sq_nonneg C2, mul_nonneg hT (errorBoundAlpha_nonneg C1 hT)]).trans (le_max_left _ _)

/-- Nonnegativity of `errorBoundCoeff C₁ C₂ T` for `0 ≤ T`. -/
theorem errorBoundCoeff_nonneg (C1 C2 : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ errorBoundCoeff C1 C2 T := zero_le_one.trans (one_le_errorBoundCoeff C1 C2 hT)

/-- Left branch dominance `1 + C₂² T α(T) ≤ errorBoundCoeff C₁ C₂ T`. -/
theorem one_add_le_errorBoundCoeff (C1 C2 T : ℝ) :
    1 + C2 ^ 2 * T * errorBoundAlpha C1 T ≤ errorBoundCoeff C1 C2 T := le_max_left _ _

/-- Right branch dominance `2 T α(T) ≤ errorBoundCoeff C₁ C₂ T`. -/
theorem two_mul_le_errorBoundCoeff (C1 C2 T : ℝ) :
    2 * T * errorBoundAlpha C1 T ≤ errorBoundCoeff C1 C2 T := le_max_right _ _

/-- Comparison bound showing `errorBoundCoeff C₁ C₂ T ≤ max (1 + C₂²) 2 * T * α(T)` when
`1 ≤ T α(T)`. -/
theorem errorBoundCoeff_le_paper_literal (C1 C2 : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hTA : 1 ≤ T * errorBoundAlpha C1 T) :
    errorBoundCoeff C1 C2 T ≤ max (1 + C2 ^ 2) 2 * T * errorBoundAlpha C1 T := by
  rw [errorBoundCoeff_def]
  have hTA_nn : 0 ≤ T * errorBoundAlpha C1 T := mul_nonneg hT (errorBoundAlpha_nonneg C1 hT)
  refine max_le ?_ ?_
  · have h1 : 1 + C2 ^ 2 * T * errorBoundAlpha C1 T ≤ (1 + C2 ^ 2) * (T * errorBoundAlpha C1 T) :=
      by nlinarith [sq_nonneg C2]
    exact h1.trans (by nlinarith [le_max_left (1 + C2 ^ 2) 2])
  · have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 + C2 ^ 2) 2) hTA_nn
    linarith

end GronwallCoefficients

section PointwiseEstimates

variable {n r : Type*} [Fintype n] [Fintype r]

private lemma dotProduct_le_qNorm_one_mul [DecidableEq n] (u v : n → ℝ) :
    dotProduct u v ≤ Matrix.qNorm (1 : Matrix n n ℝ) u * Matrix.qNorm (1 : Matrix n n ℝ) v := by
  rw [← Matrix.qInner_one]
  exact (le_abs_self _).trans
    (Matrix.abs_qInner_le_qNorm_mul_qNorm Matrix.PosDef.one.posSemidef _ _)

/-- Time derivative of `t ↦ reducedErrorTheta Phi (y t) (yr t)` along differentiable trajectories
`y` and a GP-OpInf ROM trajectory `yr`. -/
theorem hasDerivAt_reducedErrorTheta (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) {y : ℝ → n → ℝ} {yr : ℝ → r → ℝ} {ydot : n → ℝ} {t : ℝ}
    (hy : HasDerivAt y ydot t) (hyr : HasDerivAt yr (Dr *ᵥ reducedGradH gradH Phi (yr t)) t) :
    HasDerivAt (fun τ ↦ reducedErrorTheta Phi (y τ) (yr τ))
      ((Phi * Phiᵀ) *ᵥ ydot - Phi *ᵥ (Dr *ᵥ reducedGradH gradH Phi (yr t))) t := by
  have hyP : HasDerivAt (fun τ ↦ (Phi * Phiᵀ) *ᵥ y τ) ((Phi * Phiᵀ) *ᵥ ydot) t := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
      (Dynamics.mulVecCLM (Phi * Phiᵀ)).hasFDerivAt.comp_hasDerivAt t hy
  have hyrP : HasDerivAt (fun τ ↦ Phi *ᵥ yr τ)
      (Phi *ᵥ (Dr *ᵥ reducedGradH gradH Phi (yr t))) t := by
    simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
      (Dynamics.mulVecCLM Phi).hasFDerivAt.comp_hasDerivAt t hyr
  have hsub : (fun τ ↦ reducedErrorTheta Phi (y τ) (yr τ)) =
      (fun τ ↦ (Phi * Phiᵀ) *ᵥ y τ) - fun τ ↦ Phi *ᵥ yr τ := by
    ext τ i; simp [reducedErrorTheta_apply]
  rw [hsub]; exact hyP.sub hyrP

/-- Algebraic four-term splitting of the `θ`-derivative. -/
theorem reducedErrorTheta_deriv_decomp (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (ydot Dt_y y_t : n → ℝ) (yr_t : r → ℝ) :
    (Phi * Phiᵀ) *ᵥ ydot - Phi *ᵥ (Dr *ᵥ reducedGradH gradH Phi yr_t) =
      (Phi * Phiᵀ) *ᵥ dataErrorZeta ydot Dt_y + Phi *ᵥ optErrorEta Phi Dr gradH Dt_y y_t +
        (Phi * Dr * Phiᵀ) *ᵥ (gradH y_t - gradH ((Phi * Phiᵀ) *ᵥ y_t)) +
        (Phi * Dr * Phiᵀ) *ᵥ (gradH ((Phi * Phiᵀ) *ᵥ y_t) - gradH (Phi *ᵥ yr_t)) := by
  rw [dataErrorZeta_def, optErrorEta_def, reducedGradH_def]
  simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]; abel

/-- Three-term splitting of the `θ`-derivative for projected-snapshot gradient data. -/
theorem reducedErrorTheta_deriv_decomp_proj (Phi : Matrix n r ℝ) (Dr : Matrix r r ℝ)
    (gradH : (n → ℝ) → (n → ℝ)) (ydot Dt_y y_t : n → ℝ) (yr_t : r → ℝ) :
    (Phi * Phiᵀ) *ᵥ ydot - Phi *ᵥ (Dr *ᵥ reducedGradH gradH Phi yr_t) =
      (Phi * Phiᵀ) *ᵥ dataErrorZeta ydot Dt_y + Phi *ᵥ optErrorEtaProj Phi Dr gradH Dt_y y_t +
        (Phi * Dr * Phiᵀ) *ᵥ (gradH ((Phi * Phiᵀ) *ᵥ y_t) - gradH (Phi *ᵥ yr_t)) := by
  rw [dataErrorZeta_def, optErrorEtaProj_def, reducedGradH_def]
  simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]; abel

/-- Termwise projection bound: `v ⬝ᵥ (Φ Φᵀ *ᵥ ζ) ≤ ‖v‖₂ ‖ζ‖₂` when `Φ` is orthonormal. -/
theorem dotProduct_mulVec_proj_dataErrorZeta_le [DecidableEq n] [DecidableEq r]
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi) (v ζ : n → ℝ) :
    dotProduct v ((Phi * Phiᵀ) *ᵥ ζ) ≤
      Matrix.qNorm (1 : Matrix n n ℝ) v * Matrix.qNorm (1 : Matrix n n ℝ) ζ := by
  have hproj : Matrix.qNorm (1 : Matrix n n ℝ) ((Phi * Phiᵀ) *ᵥ ζ) ≤
      Matrix.qNorm (1 : Matrix n n ℝ) ζ := by
    rw [show Phi * Phiᵀ = Matrix.qOrthProj (1 : Matrix n n ℝ) Phi by
      rw [Matrix.qOrthProj_def, Matrix.mul_one]]
    calc Matrix.qNorm (1 : Matrix n n ℝ) (Matrix.qOrthProj (1 : Matrix n n ℝ) Phi *ᵥ ζ)
        ≤ Matrix.qOpNorm (1 : Matrix n n ℝ) (Matrix.qOrthProj (1 : Matrix n n ℝ) Phi) *
            Matrix.qNorm (1 : Matrix n n ℝ) ζ :=
          Matrix.qNorm_mulVec_le_qOpNorm Matrix.PosDef.one _ _
      _ ≤ 1 * Matrix.qNorm (1 : Matrix n n ℝ) ζ := mul_le_mul_of_nonneg_right
          (hPhi.qOpNorm_qOrthProj_le_one Matrix.PosDef.one.posSemidef) (Matrix.qNorm_nonneg _ _)
      _ = Matrix.qNorm (1 : Matrix n n ℝ) ζ := one_mul _
  exact (dotProduct_le_qNorm_one_mul v _).trans
    (mul_le_mul_of_nonneg_left hproj (Matrix.qNorm_nonneg _ _))

/-- Termwise isometry bound: `v ⬝ᵥ (Φ *ᵥ η) ≤ ‖v‖₂ ‖η‖₂` when `Φ` is orthonormal. -/
theorem dotProduct_mulVec_optErrorEta_le [DecidableEq n] [DecidableEq r]
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi)
    (v : n → ℝ) (η : r → ℝ) :
    dotProduct v (Phi *ᵥ η) ≤
      Matrix.qNorm (1 : Matrix n n ℝ) v * Matrix.qNorm (1 : Matrix r r ℝ) η := by
  have hiso : Matrix.qNorm (1 : Matrix n n ℝ) (Phi *ᵥ η) = Matrix.qNorm (1 : Matrix r r ℝ) η := by
    rw [hPhi.qNorm_mulVec, Matrix.qNorm_def, Matrix.qNormSq_one]
  simpa only [hiso] using dotProduct_le_qNorm_one_mul v (Phi *ᵥ η)

/-- Termwise Lipschitz bound:
`v ⬝ᵥ ((Φ D_r Φᵀ) *ᵥ (∇H(y) - ∇H(Φ Φᵀ y))) ≤ ‖v‖₂ · C₂ · ‖ρ‖₂`. -/
theorem dotProduct_mulVec_gradH_sub_proj_le [DecidableEq n] (Phi : Matrix n r ℝ)
    (Dr : Matrix r r ℝ) {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH) (v y : n → ℝ) :
    dotProduct v ((Phi * Dr * Phiᵀ) *ᵥ (gradH y - gradH ((Phi * Phiᵀ) *ᵥ y))) ≤
      Matrix.qNorm (1 : Matrix n n ℝ) v *
        (errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi y)) := by
  have hop : Matrix.qNorm (1 : Matrix n n ℝ)
      ((Phi * Dr * Phiᵀ) *ᵥ (gradH y - gradH ((Phi * Phiᵀ) *ᵥ y))) ≤
      errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi y) := by
    calc Matrix.qNorm (1 : Matrix n n ℝ)
            ((Phi * Dr * Phiᵀ) *ᵥ (gradH y - gradH ((Phi * Phiᵀ) *ᵥ y)))
        ≤ Matrix.qOpNorm (1 : Matrix n n ℝ) (Phi * Dr * Phiᵀ) *
            Matrix.qNorm (1 : Matrix n n ℝ) (gradH y - gradH ((Phi * Phiᵀ) *ᵥ y)) :=
          Matrix.qNorm_mulVec_le_qOpNorm Matrix.PosDef.one _ _
      _ ≤ Matrix.qOpNorm (1 : Matrix n n ℝ) (Phi * Dr * Phiᵀ) *
            (Matrix.qLipschitzConst (1 : Matrix n n ℝ) gradH *
              Matrix.qNorm (1 : Matrix n n ℝ) (y - (Phi * Phiᵀ) *ᵥ y)) :=
          mul_le_mul_of_nonneg_left
            (hgrad.qNorm_sub_le_qLipschitzConst Matrix.PosDef.one y ((Phi * Phiᵀ) *ᵥ y))
            (Matrix.qOpNorm_nonneg _ _)
      _ = errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi y) := by
          rw [errorConstC2_def, projErrorRho_def, mul_assoc]
  exact (dotProduct_le_qNorm_one_mul v _).trans
    (mul_le_mul_of_nonneg_left hop (Matrix.qNorm_nonneg _ _))

/-- Termwise one-sided logarithmic Lipschitz bound:
`θ ⬝ᵥ ((Φ D_r Φᵀ) *ᵥ (∇H(Φ Φᵀ y) - ∇H(Φ y_r))) ≤ C₁ ‖θ‖₂²`. -/
theorem dotProduct_mulVec_gradH_proj_sub_rom_le [DecidableEq n] (Phi : Matrix n r ℝ)
    (Dr : Matrix r r ℝ) {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH) (y : n → ℝ) (yr : r → ℝ) :
    dotProduct (reducedErrorTheta Phi y yr)
        ((Phi * Dr * Phiᵀ) *ᵥ (gradH ((Phi * Phiᵀ) *ᵥ y) - gradH (Phi *ᵥ yr))) ≤
      errorConstC1 Phi Dr gradH *
        Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi y yr) := by
  have hcomp : Matrix.IsQLipschitz (1 : Matrix n n ℝ) ((Phi * Dr * Phiᵀ).mulVec ∘ gradH) :=
    hgrad.mulVec_comp Matrix.PosDef.one (Phi * Dr * Phiᵀ)
  have hfun : ((Phi * Dr * Phiᵀ).mulVec ∘ gradH) = fun x ↦ (Phi * Dr * Phiᵀ) *ᵥ gradH x := rfl
  have hlog := hcomp.qInner_sub_le_qLogLipschitzConst Matrix.PosDef.one
    ((Phi * Phiᵀ) *ᵥ y) (Phi *ᵥ yr)
  rw [hfun, ← errorConstC1_def, Matrix.qInner_one, ← reducedErrorTheta_def] at hlog
  simpa only [Function.comp_apply, ← mulVec_sub] using hlog

/-- Division-free differential inner-product inequality for `θ`:
`θ ⬝ᵥ θ' ≤ C₁ ‖θ‖₂² + ‖θ‖₂ (C₂ ‖ρ‖₂ + ‖ζ‖₂ + ‖η‖₂)`. -/
theorem dotProduct_reducedErrorTheta_deriv_le [DecidableEq n] [DecidableEq r]
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi)
    (Dr : Matrix r r ℝ) {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    (ydot Dt_y y_t : n → ℝ) (yr_t : r → ℝ) :
    dotProduct (reducedErrorTheta Phi y_t yr_t)
        ((Phi * Phiᵀ) *ᵥ ydot - Phi *ᵥ (Dr *ᵥ reducedGradH gradH Phi yr_t)) ≤
      errorConstC1 Phi Dr gradH *
          Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi y_t yr_t) +
        Matrix.qNorm (1 : Matrix n n ℝ) (reducedErrorTheta Phi y_t yr_t) *
          (errorConstC2 Phi Dr gradH * Matrix.qNorm (1 : Matrix n n ℝ) (projErrorRho Phi y_t) +
            Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta ydot Dt_y) +
            Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEta Phi Dr gradH Dt_y y_t)) := by
  rw [reducedErrorTheta_deriv_decomp Phi Dr gradH ydot Dt_y y_t yr_t,
    dotProduct_add, dotProduct_add, dotProduct_add]
  have h1 := dotProduct_mulVec_proj_dataErrorZeta_le hPhi
    (reducedErrorTheta Phi y_t yr_t) (dataErrorZeta ydot Dt_y)
  have h2 := dotProduct_mulVec_optErrorEta_le hPhi
    (reducedErrorTheta Phi y_t yr_t) (optErrorEta Phi Dr gradH Dt_y y_t)
  have h3 := dotProduct_mulVec_gradH_sub_proj_le Phi Dr hgrad (reducedErrorTheta Phi y_t yr_t) y_t
  have h4 := dotProduct_mulVec_gradH_proj_sub_rom_le Phi Dr hgrad y_t yr_t
  linarith

/-- Division-free differential inner-product inequality for `θ` using projected-snapshot
optimization residuals. -/
theorem dotProduct_reducedErrorTheta_deriv_le_proj [DecidableEq n] [DecidableEq r]
    {Phi : Matrix n r ℝ} (hPhi : Matrix.IsQOrthonormal (1 : Matrix n n ℝ) Phi)
    (Dr : Matrix r r ℝ) {gradH : (n → ℝ) → (n → ℝ)}
    (hgrad : Matrix.IsQLipschitz (1 : Matrix n n ℝ) gradH)
    (ydot Dt_y y_t : n → ℝ) (yr_t : r → ℝ) :
    dotProduct (reducedErrorTheta Phi y_t yr_t)
        ((Phi * Phiᵀ) *ᵥ ydot - Phi *ᵥ (Dr *ᵥ reducedGradH gradH Phi yr_t)) ≤
      errorConstC1 Phi Dr gradH *
          Matrix.qNormSq (1 : Matrix n n ℝ) (reducedErrorTheta Phi y_t yr_t) +
        Matrix.qNorm (1 : Matrix n n ℝ) (reducedErrorTheta Phi y_t yr_t) *
          (Matrix.qNorm (1 : Matrix n n ℝ) (dataErrorZeta ydot Dt_y) +
            Matrix.qNorm (1 : Matrix r r ℝ) (optErrorEtaProj Phi Dr gradH Dt_y y_t)) := by
  rw [reducedErrorTheta_deriv_decomp_proj Phi Dr gradH ydot Dt_y y_t yr_t,
    dotProduct_add, dotProduct_add]
  have h1 := dotProduct_mulVec_proj_dataErrorZeta_le hPhi
    (reducedErrorTheta Phi y_t yr_t) (dataErrorZeta ydot Dt_y)
  have h2 := dotProduct_mulVec_optErrorEta_le hPhi
    (reducedErrorTheta Phi y_t yr_t) (optErrorEtaProj Phi Dr gradH Dt_y y_t)
  have h4 := dotProduct_mulVec_gradH_proj_sub_rom_le Phi Dr hgrad y_t yr_t
  linarith

end PointwiseEstimates

end Papers.arxiv_2401_12138
