module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Discrete Linear
   Canonical Transform on Graphs: Uncertainty Principle and Sampling", arXiv:2403.19660 (v1),
   https://arxiv.org/abs/2403.19660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2403_19660.GLCT

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos

/-!
# Uncertainty Principle of the Graph Linear Canonical Transform

Joint vertex-spectral localization, spherical angular distance, four-corner `Real.arccos`
uncertainty region, boundary-curve attainability, and spectral-dissipation sampling bounds in the
discrete graph linear canonical transform (GLCT) domain on `EuclideanSpace ℂ ι` under standard
Lean axioms.

## Main declarations

- **Joint localization**: `IsVertexLocalized`, `IsSpectrallyLocalized`, `IsPerfectlyLocalized`,
  `localizationOp`, `localizationMaxEig`, `isPerfectlyLocalized_iff_localizationOp_eq`,
  `exists_nonzero_isPerfectlyLocalized_iff_localizationMaxEig_eq_one`, and
  `exists_nonzero_isPerfectlyLocalized_iff_opNorm_eq_one`.
- **Spreads and angular distance**: `vertexSpread`, `spectralSpread`, `angularDist`, and
  `angularDist_triangle`.
- **Uncertainty principle**: `arccos_add_arccos_ge_arccos_sqrt_localizationMaxEig`,
  `spectralSpread_le_upperRightCurve`, `admissibleRegion`, `mem_admissibleRegion_of_unit_signal`,
  `exists_unit_signal_eq_upperRightCurve`, and
  `exists_unit_signal_upperRightCorner_of_localizationMaxEig_eq_one`.
- **Sampling connection**: `localizationMaxEig_compl_eq_sq_singularValues_zero`,
  `vertexSpread_sq_pos_of_one_sub_localizationMaxEig_gt`, and
  `vertexProj_ne_zero_of_isSpectrallyLocalized`.

## Source correspondence

Corresponds to `elsarticle-template.tex` (`arXiv:2403.19660v1`):
- Section `\label{3}`, Subsection 3.1 (Eqs. (14)–(17), Lemma 1
  `\label{lem1}`) and Appendix A.
- Subsection 3.2 (Eqs. (18)–(22), Lemma 2 `\label{lem2}`, Theorem 1 `\label{thm1}`, Figure 2
  `\label{fig2}`)
  and Appendix B (`\label{AB}`, Eqs. (35)–(37)).
- Subsection 3.3 (`elsarticle-template.tex:393–402`).

## Formalization Notes

- Subsection 3.3 (`elsarticle-template.tex:396–399`, display `1 - λ_max(B^M D̄ B^M) > (η^M)²` for
  `ζ² ≠ 0`): omits `1 -` on the right-hand side; comparing `1 - localizationMaxEig O Sᶜ F` against
  `1 - (η^M)²` guarantees `0 < ζ²` (`vertexSpread_sq_pos_of_one_sub_localizationMaxEig_gt`); see
  `Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section
noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2403_19660

/-! ### 1. Joint Vertex-Spectral Localization and Maximal Eigenvalue -/

section LocalizationDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul 2 2 2]; rfl

private lemma inner_toEuclideanLin_left (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ := by
  rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply]

private lemma norm_toEuclideanLin_le (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa only [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM] using
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm x

private lemma vertexProj_add_compl_apply (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    (vertexProj S).toEuclideanLin x + (vertexProj Sᶜ).toEuclideanLin x = x := by
  rw [← LinearMap.add_apply, ← map_add, vertexProj_add_compl]; simp [Matrix.toEuclideanLin]

private lemma opNorm_vertexProj_mul_spectralProj_le_one (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    ‖vertexProj S * spectralProj O F‖ ≤ 1 := by
  have hS : ‖vertexProj S‖ ≤ 1 := by rw [l2_opNorm_vertexProj]; split_ifs <;> norm_num
  have hF : ‖spectralProj O F‖ ≤ 1 := by rw [l2_opNorm_spectralProj]; split_ifs <;> norm_num
  exact (Matrix.l2_opNorm_mul _ _).trans (by nlinarith [norm_nonneg (vertexProj S)])

private lemma opNorm_spectralProj_mul_vertexProj (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    ‖spectralProj O F * vertexProj S‖ = ‖vertexProj S * spectralProj O F‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (vertexProj S * spectralProj O F),
    Matrix.conjTranspose_mul, (isHermitian_spectralProj O F).eq, (isHermitian_vertexProj S).eq]

/-- A graph signal `x` is perfectly localized on a vertex subset `S` if `(vertexProj S) x = x`. -/
def IsVertexLocalized (S : Finset ι) (x : EuclideanSpace ℂ ι) : Prop :=
  (vertexProj S).toEuclideanLin x = x

/-- Definitional formula for `IsVertexLocalized`. -/
theorem isVertexLocalized_def (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    IsVertexLocalized S x = ((vertexProj S).toEuclideanLin x = x) := by rfl

@[simp] theorem isVertexLocalized_iff (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    IsVertexLocalized S x ↔ (vertexProj S).toEuclideanLin x = x := by rfl

/-- A graph signal `x` is perfectly localized on a GLCT spectral subset `F` if
`(spectralProj O F) x = x`. -/
def IsSpectrallyLocalized (O : unitaryGroup ι ℂ) (F : Finset ι) (x : EuclideanSpace ℂ ι) : Prop :=
  (spectralProj O F).toEuclideanLin x = x

/-- Definitional formula for `IsSpectrallyLocalized`. -/
theorem isSpectrallyLocalized_def (O : unitaryGroup ι ℂ) (F : Finset ι) (x : EuclideanSpace ℂ ι) :
    IsSpectrallyLocalized O F x = ((spectralProj O F).toEuclideanLin x = x) := by rfl

@[simp] theorem isSpectrallyLocalized_iff (O : unitaryGroup ι ℂ) (F : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    IsSpectrallyLocalized O F x ↔ (spectralProj O F).toEuclideanLin x = x := by rfl

/-- Joint perfect localization of `x` on both vertex subset `S` and GLCT spectral subset `F`. -/
def IsPerfectlyLocalized (O : unitaryGroup ι ℂ) (S F : Finset ι)
    (x : EuclideanSpace ℂ ι) : Prop :=
  IsVertexLocalized S x ∧ IsSpectrallyLocalized O F x

/-- Definitional formula for `IsPerfectlyLocalized`. -/
theorem isPerfectlyLocalized_def (O : unitaryGroup ι ℂ) (S F : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    IsPerfectlyLocalized O S F x = (IsVertexLocalized S x ∧ IsSpectrallyLocalized O F x) := by rfl

@[simp] theorem isPerfectlyLocalized_iff (O : unitaryGroup ι ℂ) (S F : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    IsPerfectlyLocalized O S F x ↔ IsVertexLocalized S x ∧ IsSpectrallyLocalized O F x := by rfl

/-- Sandwich localization operator `B^M_F * D_S * B^M_F` on subsets `S` and `F`. -/
def localizationOp (O : unitaryGroup ι ℂ) (S F : Finset ι) : Matrix ι ι ℂ :=
  spectralProj O F * vertexProj S * spectralProj O F

/-- Definitional formula for `localizationOp`. -/
theorem localizationOp_def (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    localizationOp O S F = spectralProj O F * vertexProj S * spectralProj O F := by rfl

/-- Gram factorization `(D_S * B^M_F)ᴴ * (D_S * B^M_F) = localizationOp O S F`. -/
theorem localizationOp_eq_conjTranspose_mul_self (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (vertexProj S * spectralProj O F)ᴴ * (vertexProj S * spectralProj O F) =
      localizationOp O S F := by
  rw [Matrix.conjTranspose_mul, (isHermitian_spectralProj O F).eq, (isHermitian_vertexProj S).eq,
    localizationOp_def, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (vertexProj S) (vertexProj S), vertexProj_mul_self]

/-- The sandwich localization operator `localizationOp O S F` is Hermitian. -/
theorem isHermitian_localizationOp (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (localizationOp O S F).IsHermitian := by
  rw [← localizationOp_eq_conjTranspose_mul_self]
  exact Matrix.isHermitian_conjTranspose_mul_self _

/-- The sandwich localization operator `localizationOp O S F` is positive semidefinite. -/
theorem posSemidef_localizationOp (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (localizationOp O S F).PosSemidef := by
  rw [← localizationOp_eq_conjTranspose_mul_self]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Vector-level characterization of joint perfect localization: `x` is localized on both `S` and
`F` if and only if `x` is fixed by `localizationOp O S F`. -/
theorem isPerfectlyLocalized_iff_localizationOp_eq (O : unitaryGroup ι ℂ) (S F : Finset ι)
    (x : EuclideanSpace ℂ ι) :
    IsPerfectlyLocalized O S F x ↔ (localizationOp O S F).toEuclideanLin x = x := by
  refine ⟨fun ⟨hS, hF⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [isVertexLocalized_iff] at hS; rw [isSpectrallyLocalized_iff] at hF
    rw [localizationOp_def, toEuclideanLin_mul_apply, hF, toEuclideanLin_mul_apply, hS, hF]
  · have hB_mul : spectralProj O F * localizationOp O S F = localizationOp O S F := by
      rw [localizationOp_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, spectralProj_mul_self]
    have hF : (spectralProj O F).toEuclideanLin x = x :=
      (congrArg (spectralProj O F).toEuclideanLin h.symm).trans
        (by rw [← toEuclideanLin_mul_apply, hB_mul, h])
    have hinner : ⟪(vertexProj S).toEuclideanLin x, (vertexProj S).toEuclideanLin x⟫_ℂ =
        ⟪x, x⟫_ℂ := by
      have hDB : (vertexProj S * spectralProj O F).toEuclideanLin x =
          (vertexProj S).toEuclideanLin x := by rw [toEuclideanLin_mul_apply, hF]
      rw [← hDB, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
        localizationOp_eq_conjTranspose_mul_self, h]
    have hnorm_sq : ‖(vertexProj S).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner
    have hcompl : (vertexProj Sᶜ).toEuclideanLin x = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [norm_sq_vertexProj_add_compl S x]))
    exact ⟨by simpa [hcompl] using vertexProj_add_compl_apply S x, hF⟩

end LocalizationDefs

section LocalizationMaxEig

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Largest eigenvalue of the positive semidefinite operator `localizationOp O S F`. -/
def localizationMaxEig (O : unitaryGroup ι ℂ) (S F : Finset ι) : ℝ :=
  (posSemidef_localizationOp O S F).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional formula for `localizationMaxEig`. -/
theorem localizationMaxEig_def (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    localizationMaxEig O S F =
      (posSemidef_localizationOp O S F).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

/-- `localizationMaxEig O S F` equals the `L2Operator` norm `‖localizationOp O S F‖`. -/
theorem localizationMaxEig_eq_opNorm (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    localizationMaxEig O S F = ‖localizationOp O S F‖ := by
  rw [localizationMaxEig_def, ← (posSemidef_localizationOp O S F).l2_opNorm_eq_eigenvalues₀_zero]

/-- `localizationMaxEig O S F` equals both `‖D_S * B^M_F‖ ^ 2` and `‖B^M_F * D_S‖ ^ 2`. -/
theorem localizationMaxEig_eq_sq_opNorm_mul (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    localizationMaxEig O S F = ‖vertexProj S * spectralProj O F‖ ^ 2 ∧
      localizationMaxEig O S F = ‖spectralProj O F * vertexProj S‖ ^ 2 := by
  have h1 : localizationMaxEig O S F = ‖vertexProj S * spectralProj O F‖ ^ 2 := by
    rw [localizationMaxEig_eq_opNorm, ← localizationOp_eq_conjTranspose_mul_self,
      Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  exact ⟨h1, by rw [opNorm_spectralProj_mul_vertexProj, h1]⟩

/-- The maximal localization eigenvalue `localizationMaxEig O S F` is nonnegative. -/
theorem localizationMaxEig_nonneg (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    0 ≤ localizationMaxEig O S F := by rw [localizationMaxEig_eq_opNorm]; exact norm_nonneg _

/-- The maximal localization eigenvalue `localizationMaxEig O S F` is at most `1`. -/
theorem localizationMaxEig_le_one (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    localizationMaxEig O S F ≤ 1 := by
  rw [(localizationMaxEig_eq_sq_opNorm_mul O S F).1]
  nlinarith [opNorm_vertexProj_mul_spectralProj_le_one O S F,
    norm_nonneg (vertexProj S * spectralProj O F)]

private lemma exists_unit_isPerfectlyLocalized_iff (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ IsPerfectlyLocalized O S F x) ↔
      localizationMaxEig O S F = 1 := by
  refine ⟨fun ⟨x, hx, hperf⟩ ↦ ?_, fun hmax ↦ ?_⟩
  · have hle := norm_toEuclideanLin_le (localizationOp O S F) x
    rw [(isPerfectlyLocalized_iff_localizationOp_eq O S F x).mp hperf, hx, mul_one,
      ← localizationMaxEig_eq_opNorm] at hle
    exact le_antisymm (localizationMaxEig_le_one O S F) hle
  · obtain ⟨v, hv_norm, hv_eig, _⟩ :=
      Matrix.exists_unit_eigenvector_conjTranspose_mul_self (vertexProj S * spectralProj O F)
    rw [localizationOp_eq_conjTranspose_mul_self, ← (localizationMaxEig_eq_sq_opNorm_mul O S F).1,
      hmax, RCLike.ofReal_one, one_smul] at hv_eig
    exact ⟨v, hv_norm, (isPerfectlyLocalized_iff_localizationOp_eq O S F v).mpr hv_eig⟩

/-- A nonzero graph signal perfectly localized on both `S` and `F` exists if and only if
`localizationMaxEig O S F = 1`. -/
theorem exists_nonzero_isPerfectlyLocalized_iff_localizationMaxEig_eq_one
    (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧ IsPerfectlyLocalized O S F x) ↔
      localizationMaxEig O S F = 1 := by
  rw [← exists_unit_isPerfectlyLocalized_iff]
  refine ⟨?_, fun ⟨x, hx1, hperf⟩ ↦ ⟨x, fun h0 ↦ by simp [h0] at hx1, hperf⟩⟩
  rintro ⟨x, hx0, hS, hF⟩
  rw [isVertexLocalized_iff] at hS; rw [isSpectrallyLocalized_iff] at hF
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖ : ℂ)⁻¹) • x, ?_, by rw [isVertexLocalized_iff, map_smul, hS],
    by rw [isSpectrallyLocalized_iff, map_smul, hF]⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

/-- Equivalence between `localizationMaxEig O S F = 1` and unit operator norm of the projector
products. -/
theorem localizationMaxEig_eq_one_iff_opNorm_eq_one (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (localizationMaxEig O S F = 1 ↔ ‖spectralProj O F * vertexProj S‖ = 1) ∧
      (localizationMaxEig O S F = 1 ↔ ‖vertexProj S * spectralProj O F‖ = 1) := by
  have hiff : localizationMaxEig O S F = 1 ↔ ‖spectralProj O F * vertexProj S‖ = 1 := by
    rw [(localizationMaxEig_eq_sq_opNorm_mul O S F).2]
    refine ⟨fun h ↦ (sq_eq_one_iff.mp h).resolve_right ?_, fun h ↦ by rw [h, one_pow]⟩
    linarith [norm_nonneg (spectralProj O F * vertexProj S)]
  exact ⟨hiff, by rw [hiff, opNorm_spectralProj_mul_vertexProj]⟩

/-- Joint perfect localization of a nonzero signal is equivalent to unit operator norm of both
`spectralProj O F * vertexProj S` and `vertexProj S * spectralProj O F`. -/
theorem exists_nonzero_isPerfectlyLocalized_iff_opNorm_eq_one
    (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    (∃ x : EuclideanSpace ℂ ι, x ≠ 0 ∧ IsPerfectlyLocalized O S F x) ↔
      ‖spectralProj O F * vertexProj S‖ = 1 ∧ ‖vertexProj S * spectralProj O F‖ = 1 := by
  rw [exists_nonzero_isPerfectlyLocalized_iff_localizationMaxEig_eq_one,
    (localizationMaxEig_eq_one_iff_opNorm_eq_one O S F).1, opNorm_spectralProj_mul_vertexProj,
    and_self]

end LocalizationMaxEig

/-! ### 2. Spreads, Spherical Angular Distance, and the GLCT Uncertainty Principle -/

section Spreads

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vertex concentration amplitude `‖(vertexProj S) x‖` of a graph signal `x` on `S`. -/
def vertexSpread (S : Finset ι) (x : EuclideanSpace ℂ ι) : ℝ := ‖(vertexProj S).toEuclideanLin x‖

/-- Definitional formula for `vertexSpread`. -/
theorem vertexSpread_def (S : Finset ι) (x : EuclideanSpace ℂ ι) :
    vertexSpread S x = ‖(vertexProj S).toEuclideanLin x‖ := by rfl

/-- GLCT spectral concentration amplitude `‖(spectralProj O F) x‖` of a signal `x` on `F`. -/
def spectralSpread (O : unitaryGroup ι ℂ) (F : Finset ι) (x : EuclideanSpace ℂ ι) : ℝ :=
  ‖(spectralProj O F).toEuclideanLin x‖

/-- Definitional formula for `spectralSpread`. -/
theorem spectralSpread_def (O : unitaryGroup ι ℂ) (F : Finset ι) (x : EuclideanSpace ℂ ι) :
    spectralSpread O F x = ‖(spectralProj O F).toEuclideanLin x‖ := by rfl

/-- Normalized vertex and spectral energy ratios for unit signals `‖x‖ = 1`. -/
theorem spread_sq_eq_div_norm_sq_of_norm_eq_one (O : unitaryGroup ι ℂ) (S F : Finset ι)
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    ‖(vertexProj S).toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2 = vertexSpread S x ^ 2 ∧
      ‖(spectralProj O F).toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2 = spectralSpread O F x ^ 2 := by
  rw [hx, one_pow, div_one, div_one, vertexSpread_def, spectralSpread_def]; exact ⟨rfl, rfl⟩

/-- Normalized vertex and spectral energy ratios for arbitrary nonzero signals `x ≠ 0`. -/
theorem spread_sq_eq_div_norm_sq (O : unitaryGroup ι ℂ) (S F : Finset ι)
    {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    ‖(vertexProj S).toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2 = vertexSpread S (((‖x‖ : ℂ)⁻¹) • x) ^ 2 ∧
      ‖(spectralProj O F).toEuclideanLin x‖ ^ 2 / ‖x‖ ^ 2 =
        spectralSpread O F (((‖x‖ : ℂ)⁻¹) • x) ^ 2 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [vertexSpread_def, spectralSpread_def, map_smul, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, div_eq_inv_mul, mul_pow, inv_pow, and_self]

private lemma pyth_le_one_and_compl {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 + b ^ 2 = 1) :
    a ≤ 1 ∧ b = Real.sqrt (1 - a ^ 2) :=
  ⟨by nlinarith [sq_nonneg b], by rw [← Real.sqrt_sq hb]; exact congrArg Real.sqrt (by linarith)⟩

private lemma vertexProj_unit_bounds (S : Finset ι) {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    ‖(vertexProj S).toEuclideanLin x‖ ≤ 1 ∧ ‖(vertexProj Sᶜ).toEuclideanLin x‖ =
      Real.sqrt (1 - ‖(vertexProj S).toEuclideanLin x‖ ^ 2) :=
  pyth_le_one_and_compl (norm_nonneg _) (by simpa [hx] using norm_sq_vertexProj_add_compl S x)

private lemma spectralProj_unit_bounds (O : unitaryGroup ι ℂ) (F : Finset ι)
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    ‖(spectralProj O F).toEuclideanLin x‖ ≤ 1 ∧ ‖(spectralProj O Fᶜ).toEuclideanLin x‖ =
      Real.sqrt (1 - ‖(spectralProj O F).toEuclideanLin x‖ ^ 2) :=
  pyth_le_one_and_compl (norm_nonneg _) (by simpa [hx] using norm_sq_spectralProj_add_compl O F x)

private lemma unit_proj_norm_and_re_inner {P : Matrix ι ι ℂ} (hH : P.IsHermitian)
    (hId : P * P = P) (x : EuclideanSpace ℂ ι) (hpos : 0 < ‖P.toEuclideanLin x‖) :
    ‖((‖P.toEuclideanLin x‖ : ℂ)⁻¹) • P.toEuclideanLin x‖ = 1 ∧
      RCLike.re ⟪((‖P.toEuclideanLin x‖ : ℂ)⁻¹) • P.toEuclideanLin x, x⟫_ℂ =
        ‖P.toEuclideanLin x‖ := by
  set t : ℝ := ‖P.toEuclideanLin x‖
  refine ⟨by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne'], ?_⟩
  have hinner : ⟪(t : ℂ)⁻¹ • P.toEuclideanLin x, x⟫_ℂ = (t : ℂ) := by
    rw [inner_smul_left, inner_toEuclideanLin_self_eq_norm_sq hH hId x, map_inv₀,
      Complex.conj_ofReal]
    change ((t : ℂ)⁻¹) * ((t ^ 2 : ℝ) : ℂ) = (t : ℂ); push_cast; field_simp [hpos.ne']
  rw [hinner]; exact Complex.ofReal_re t

end Spreads

section AngularDist

variable {ι : Type*} [Fintype ι]

/-- Spherical angular distance `arccos (re ⟪y, z⟫_ℂ)` between vectors in `EuclideanSpace ℂ ι`. -/
def angularDist (y z : EuclideanSpace ℂ ι) : ℝ := Real.arccos (RCLike.re ⟪y, z⟫_ℂ)

/-- Definitional formula for `angularDist`. -/
theorem angularDist_def (y z : EuclideanSpace ℂ ι) :
    angularDist y z = Real.arccos (RCLike.re ⟪y, z⟫_ℂ) := by rfl

private lemma abs_re_inner_le_one {y z : EuclideanSpace ℂ ι} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    |RCLike.re ⟪y, z⟫_ℂ| ≤ 1 := by
  refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm y z).trans ?_); rw [hy, hz, mul_one]

private lemma re_inner_sub_smul {x y z : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (a b : ℝ) :
    RCLike.re ⟪y - (a : ℂ) • x, z - (b : ℂ) • x⟫_ℂ =
      RCLike.re ⟪y, z⟫_ℂ - b * RCLike.re ⟪y, x⟫_ℂ - a * RCLike.re ⟪z, x⟫_ℂ + a * b := by
  have hexp : ⟪y - (a : ℂ) • x, z - (b : ℂ) • x⟫_ℂ =
      ⟪y, z⟫_ℂ - b • ⟪y, x⟫_ℂ - a • ⟪x, z⟫_ℂ + (a * b) • ⟪x, x⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_mul]; ring
  have hre := congrArg RCLike.re hexp
  have hxz : RCLike.re ⟪x, z⟫_ℂ = RCLike.re ⟪z, x⟫_ℂ := by
    rw [← inner_conj_symm]; exact RCLike.conj_re _
  simp only [map_add, map_sub] at hre
  rwa [RCLike.smul_re, RCLike.smul_re, RCLike.smul_re, inner_self_eq_norm_sq, hx, one_pow,
    mul_one, hxz] at hre

/-- Spherical triangle inequality for `angularDist` on unit vectors in `EuclideanSpace ℂ ι`. -/
theorem angularDist_triangle {x y z : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    angularDist y x + angularDist z x ≥ angularDist y z := by
  set a : ℝ := RCLike.re ⟪y, x⟫_ℂ
  set b : ℝ := RCLike.re ⟪z, x⟫_ℂ
  set c : ℝ := RCLike.re ⟪y, z⟫_ℂ
  have ha := abs_le.mp (abs_re_inner_le_one hy hx)
  have hb := abs_le.mp (abs_re_inner_le_one hz hx)
  have hc := abs_le.mp (abs_re_inner_le_one hy hz)
  let u : EuclideanSpace ℂ ι := y - (a : ℂ) • x
  let v : EuclideanSpace ℂ ι := z - (b : ℂ) • x
  have hu_norm : ‖u‖ = Real.sqrt (1 - a ^ 2) := by
    have h := re_inner_sub_smul (y := y) (z := y) hx a a
    simp only [inner_self_eq_norm_sq, hy, one_pow] at h
    rw [← Real.sqrt_sq (norm_nonneg u)]; exact congrArg Real.sqrt (by linarith)
  have hv_norm : ‖v‖ = Real.sqrt (1 - b ^ 2) := by
    have h := re_inner_sub_smul (y := z) (z := z) hx b b
    simp only [inner_self_eq_norm_sq, hz, one_pow] at h
    rw [← Real.sqrt_sq (norm_nonneg v)]; exact congrArg Real.sqrt (by linarith)
  have huv_re : RCLike.re ⟪u, v⟫_ℂ = c - a * b := by
    linarith [re_inner_sub_smul (y := y) (z := z) hx a b]
  have hcs : -(‖u‖ * ‖v‖) ≤ RCLike.re ⟪u, v⟫_ℂ :=
    (abs_le.mp ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm u v))).1
  have hcos_le : Real.cos (Real.arccos a + Real.arccos b) ≤ c := by
    rw [Real.cos_add, Real.cos_arccos ha.1 ha.2, Real.cos_arccos hb.1 hb.2, Real.sin_arccos,
      Real.sin_arccos, ← hu_norm, ← hv_norm]; linarith
  rw [angularDist_def, angularDist_def, angularDist_def]
  by_cases hsum : Real.arccos a + Real.arccos b ≤ π
  · exact (Real.arccos_le_iff_cos_le hc.1
      ⟨add_nonneg (Real.arccos_nonneg a) (Real.arccos_nonneg b), hsum⟩).mpr hcos_le
  · linarith [Real.arccos_le_pi c]

end AngularDist

section UncertaintyPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma arccos_sqrt_localizationMaxEig_le_pi_div_two
    (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    Real.arccos (Real.sqrt (localizationMaxEig O S F)) ≤ π / 2 := by
  rw [← Real.arccos_zero]
  exact Real.strictAntiOn_arccos.antitoneOn (by constructor <;> norm_num)
    ⟨by linarith [Real.sqrt_nonneg (localizationMaxEig O S F)],
      Real.sqrt_le_one.mpr (localizationMaxEig_le_one O S F)⟩ (Real.sqrt_nonneg _)

/-- Unconditional `Real.arccos` uncertainty inequality bounding the sum of vertex and GLCT
spectral spread angles from below by `arccos √(localizationMaxEig O S F)` for unit signals. -/
theorem arccos_add_arccos_ge_arccos_sqrt_localizationMaxEig
    (O : unitaryGroup ι ℂ) (S F : Finset ι) {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    Real.arccos ‖(vertexProj S).toEuclideanLin x‖ +
      Real.arccos ‖(spectralProj O F).toEuclideanLin x‖ ≥
      Real.arccos (Real.sqrt (localizationMaxEig O S F)) := by
  set ζ : ℝ := ‖(vertexProj S).toEuclideanLin x‖
  set η : ℝ := ‖(spectralProj O F).toEuclideanLin x‖
  by_cases hζ : ζ = 0
  · rw [hζ, Real.arccos_zero]
    linarith [arccos_sqrt_localizationMaxEig_le_pi_div_two O S F, Real.arccos_nonneg η]
  · by_cases hη : η = 0
    · rw [hη, Real.arccos_zero]
      linarith [arccos_sqrt_localizationMaxEig_le_pi_div_two O S F, Real.arccos_nonneg ζ]
    · have hζ_pos : 0 < ζ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hζ)
      have hη_pos : 0 < η := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hη)
      obtain ⟨hy, hyx⟩ := unit_proj_norm_and_re_inner (isHermitian_vertexProj S)
        (vertexProj_mul_self S) x hζ_pos
      obtain ⟨hz, hzx⟩ := unit_proj_norm_and_re_inner (isHermitian_spectralProj O F)
        (spectralProj_mul_self O F) x hη_pos
      let y : EuclideanSpace ℂ ι := (ζ : ℂ)⁻¹ • (vertexProj S).toEuclideanLin x
      let z : EuclideanSpace ℂ ι := (η : ℂ)⁻¹ • (spectralProj O F).toEuclideanLin x
      have hDB_inner : ⟪(vertexProj S).toEuclideanLin x, (spectralProj O F).toEuclideanLin x⟫_ℂ =
          ⟪(vertexProj S).toEuclideanLin x, (vertexProj S * spectralProj O F).toEuclideanLin
            ((spectralProj O F).toEuclideanLin x)⟫_ℂ := by
        nth_rw 1 [← vertexProj_mul_self S, ← spectralProj_mul_self O F]
        rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, inner_toEuclideanLin_left,
          (isHermitian_vertexProj S).eq, ← toEuclideanLin_mul_apply]
      have hnorm_inner :
          ‖⟪(vertexProj S).toEuclideanLin x, (spectralProj O F).toEuclideanLin x⟫_ℂ‖ ≤
            ζ * (Real.sqrt (localizationMaxEig O S F) * η) := by
        rw [hDB_inner, (localizationMaxEig_eq_sq_opNorm_mul O S F).1,
          Real.sqrt_sq (norm_nonneg _)]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (norm_toEuclideanLin_le (vertexProj S * spectralProj O F) _) hζ_pos.le)
      have hyz_le : RCLike.re ⟪y, z⟫_ℂ ≤ Real.sqrt (localizationMaxEig O S F) := by
        have hyz_norm : ‖⟪y, z⟫_ℂ‖ = ζ⁻¹ * η⁻¹ *
            ‖⟪(vertexProj S).toEuclideanLin x, (spectralProj O F).toEuclideanLin x⟫_ℂ‖ := by
          simp only [y, z, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
            norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hζ_pos.le,
            Real.norm_of_nonneg hη_pos.le]; ring
        calc RCLike.re ⟪y, z⟫_ℂ
          _ ≤ ‖⟪y, z⟫_ℂ‖ := RCLike.re_le_norm _
          _ = ζ⁻¹ * η⁻¹ * ‖⟪(vertexProj S).toEuclideanLin x,
                (spectralProj O F).toEuclideanLin x⟫_ℂ‖ := hyz_norm
          _ ≤ ζ⁻¹ * η⁻¹ * (ζ * (Real.sqrt (localizationMaxEig O S F) * η)) :=
                mul_le_mul_of_nonneg_left hnorm_inner (by positivity)
          _ = Real.sqrt (localizationMaxEig O S F) := by field_simp [hζ_pos.ne', hη_pos.ne']
      have harccos_yz :
          Real.arccos (Real.sqrt (localizationMaxEig O S F)) ≤ angularDist y z :=
        Real.strictAntiOn_arccos.antitoneOn (abs_le.mp (abs_re_inner_le_one hy hz))
          ⟨by linarith [Real.sqrt_nonneg (localizationMaxEig O S F)],
            Real.sqrt_le_one.mpr (localizationMaxEig_le_one O S F)⟩ hyz_le
      have htri := angularDist_triangle hx hy hz
      rw [angularDist_def, hyx, angularDist_def, hzx] at htri
      exact harccos_yz.trans htri

/-- Upper-right boundary curve inequality on `spectralSpread O F x` whenever `‖x‖ = 1` and
`localizationMaxEig O S F ≤ vertexSpread S x ^ 2`. -/
theorem spectralSpread_le_upperRightCurve_of_le_sq
    (O : unitaryGroup ι ℂ) (S F : Finset ι) {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1)
    (hlam : localizationMaxEig O S F ≤ vertexSpread S x ^ 2) :
    spectralSpread O F x ≤
      vertexSpread S x * Real.sqrt (localizationMaxEig O S F) +
        Real.sqrt ((1 - vertexSpread S x ^ 2) * (1 - localizationMaxEig O S F)) := by
  rw [vertexSpread_def, spectralSpread_def] at *
  set ζ : ℝ := ‖(vertexProj S).toEuclideanLin x‖
  set η : ℝ := ‖(spectralProj O F).toEuclideanLin x‖
  set c : ℝ := Real.sqrt (localizationMaxEig O S F)
  have hζ1 : ζ ≤ 1 := (vertexProj_unit_bounds S hx).1
  have hη1 : η ≤ 1 := (spectralProj_unit_bounds O F hx).1
  have hc1 : c ≤ 1 := Real.sqrt_le_one.mpr (localizationMaxEig_le_one O S F)
  have harccos_le : Real.arccos ζ ≤ Real.arccos c :=
    Real.strictAntiOn_arccos.antitoneOn
      ⟨by linarith [Real.sqrt_nonneg (localizationMaxEig O S F)], hc1⟩
      ⟨by linarith [norm_nonneg ((vertexProj S).toEuclideanLin x)], hζ1⟩
      ((Real.sqrt_le_sqrt hlam).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  have hsum := arccos_add_arccos_ge_arccos_sqrt_localizationMaxEig O S F hx
  have hcos_le : Real.cos (Real.arccos η) ≤ Real.cos (Real.arccos c - Real.arccos ζ) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith [Real.arccos_le_pi c, Real.arccos_nonneg ζ]⟩
      ⟨Real.arccos_nonneg η, Real.arccos_le_pi η⟩ (by linarith)
  rw [Real.cos_arccos (by linarith [norm_nonneg ((spectralProj O F).toEuclideanLin x)]) hη1,
    Real.cos_sub, Real.cos_arccos (by linarith [Real.sqrt_nonneg (localizationMaxEig O S F)]) hc1,
    Real.cos_arccos (by linarith [norm_nonneg ((vertexProj S).toEuclideanLin x)]) hζ1,
    Real.sin_arccos, Real.sin_arccos, Real.sq_sqrt (localizationMaxEig_nonneg O S F)] at hcos_le
  have h1ζ : 0 ≤ 1 - ζ ^ 2 := by nlinarith [norm_nonneg ((vertexProj S).toEuclideanLin x)]
  calc η ≤ c * ζ + Real.sqrt (1 - localizationMaxEig O S F) * Real.sqrt (1 - ζ ^ 2) := hcos_le
    _ = ζ * c + Real.sqrt ((1 - ζ ^ 2) * (1 - localizationMaxEig O S F)) := by
      rw [Real.sqrt_mul h1ζ]; ring

/-- Upper-right boundary curve inequality under the product condition
`localizationMaxEig O S F ≤ vertexSpread S x ^ 2 * spectralSpread O F x ^ 2`. -/
theorem spectralSpread_le_upperRightCurve
    (O : unitaryGroup ι ℂ) (S F : Finset ι) {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1)
    (hlam : localizationMaxEig O S F ≤ vertexSpread S x ^ 2 * spectralSpread O F x ^ 2) :
    spectralSpread O F x ≤
      vertexSpread S x * Real.sqrt (localizationMaxEig O S F) +
        Real.sqrt ((1 - vertexSpread S x ^ 2) * (1 - localizationMaxEig O S F)) := by
  refine spectralSpread_le_upperRightCurve_of_le_sq O S F hx (hlam.trans ?_)
  have hη0 : 0 ≤ spectralSpread O F x := by rw [spectralSpread_def]; exact norm_nonneg _
  have hη1 : spectralSpread O F x ≤ 1 := by
    rw [spectralSpread_def]; exact (spectralProj_unit_bounds O F hx).1
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)

/-- Four-corner `Real.arccos` uncertainty region `Γ ⊆ [0, 1] × [0, 1]` bounding joint vertex and
GLCT spectral concentration pairs across `(S, F)`, `(Sᶜ, F)`, `(S, Fᶜ)`, and `(Sᶜ, Fᶜ)`. -/
def admissibleRegion (O : unitaryGroup ι ℂ) (S F : Finset ι) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    Real.arccos p.1 + Real.arccos p.2 ≥ Real.arccos (Real.sqrt (localizationMaxEig O S F)) ∧
    Real.arccos (Real.sqrt (1 - p.1 ^ 2)) + Real.arccos p.2 ≥
      Real.arccos (Real.sqrt (localizationMaxEig O Sᶜ F)) ∧
    Real.arccos p.1 + Real.arccos (Real.sqrt (1 - p.2 ^ 2)) ≥
      Real.arccos (Real.sqrt (localizationMaxEig O S Fᶜ)) ∧
    Real.arccos (Real.sqrt (1 - p.1 ^ 2)) + Real.arccos (Real.sqrt (1 - p.2 ^ 2)) ≥
      Real.arccos (Real.sqrt (localizationMaxEig O Sᶜ Fᶜ))}

@[simp] theorem mem_admissibleRegion_iff (O : unitaryGroup ι ℂ) (S F : Finset ι) (p : ℝ × ℝ) :
    p ∈ admissibleRegion O S F ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
      Real.arccos p.1 + Real.arccos p.2 ≥ Real.arccos (Real.sqrt (localizationMaxEig O S F)) ∧
      Real.arccos (Real.sqrt (1 - p.1 ^ 2)) + Real.arccos p.2 ≥
        Real.arccos (Real.sqrt (localizationMaxEig O Sᶜ F)) ∧
      Real.arccos p.1 + Real.arccos (Real.sqrt (1 - p.2 ^ 2)) ≥
        Real.arccos (Real.sqrt (localizationMaxEig O S Fᶜ)) ∧
      Real.arccos (Real.sqrt (1 - p.1 ^ 2)) + Real.arccos (Real.sqrt (1 - p.2 ^ 2)) ≥
        Real.arccos (Real.sqrt (localizationMaxEig O Sᶜ Fᶜ)) := by rfl

/-- Every unit graph signal `x` produces a vertex-spectral concentration pair in
`admissibleRegion O S F`. -/
theorem mem_admissibleRegion_of_unit_signal (O : unitaryGroup ι ℂ) (S F : Finset ι)
    {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) :
    (‖(vertexProj S).toEuclideanLin x‖, ‖(spectralProj O F).toEuclideanLin x‖) ∈
      admissibleRegion O S F := by
  obtain ⟨hS1, hSc⟩ := vertexProj_unit_bounds S hx
  obtain ⟨hF1, hFc⟩ := spectralProj_unit_bounds O F hx
  refine ⟨norm_nonneg _, hS1, norm_nonneg _, hF1,
    arccos_add_arccos_ge_arccos_sqrt_localizationMaxEig O S F hx, ?_, ?_, ?_⟩
  · rw [← hSc]; exact arccos_add_arccos_ge_arccos_sqrt_localizationMaxEig O Sᶜ F hx
  · rw [← hFc]; exact arccos_add_arccos_ge_arccos_sqrt_localizationMaxEig O S Fᶜ hx
  · rw [← hSc, ← hFc]; exact arccos_add_arccos_ge_arccos_sqrt_localizationMaxEig O Sᶜ Fᶜ hx

/-- Attainability of the upper-right boundary curve: when `0 < localizationMaxEig O S F < 1`,
every `ζ ∈ [0, 1]` is realized by a unit graph signal `x` with `‖(vertexProj S) x‖ = ζ` and
`‖(spectralProj O F) x‖ = √λ_max * ζ + √(1 - λ_max) * √(1 - ζ²)`. -/
theorem exists_unit_signal_eq_upperRightCurve (O : unitaryGroup ι ℂ) (S F : Finset ι)
    (hpos : 0 < localizationMaxEig O S F) (hlt : localizationMaxEig O S F < 1)
    {ζ : ℝ} (hζ : ζ ∈ Set.Icc 0 1) :
    ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ ‖(vertexProj S).toEuclideanLin x‖ = ζ ∧
      ‖(spectralProj O F).toEuclideanLin x‖ =
        Real.sqrt (localizationMaxEig O S F) * ζ +
          Real.sqrt (1 - localizationMaxEig O S F) * Real.sqrt (1 - ζ ^ 2) := by
  obtain ⟨v, hv_norm, hv_eig, hv_DB⟩ :=
    Matrix.exists_unit_eigenvector_conjTranspose_mul_self (vertexProj S * spectralProj O F)
  rw [localizationOp_eq_conjTranspose_mul_self, ← (localizationMaxEig_eq_sq_opNorm_mul O S F).1,
    RCLike.ofReal_eq_complex_ofReal] at hv_eig
  set lam : ℝ := localizationMaxEig O S F
  set c : ℝ := Real.sqrt lam
  set s : ℝ := Real.sqrt (1 - lam)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = lam := Real.sq_sqrt hpos.le
  have hs_sq : s ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hBv : (spectralProj O F).toEuclideanLin v = v := by
    have hB_mul : spectralProj O F * localizationOp O S F = localizationOp O S F := by
      rw [localizationOp_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, spectralProj_mul_self]
    refine smul_right_injective _ (Complex.ofReal_ne_zero.mpr hpos.ne') ?_
    calc (lam : ℂ) • (spectralProj O F).toEuclideanLin v
      _ = (spectralProj O F).toEuclideanLin ((localizationOp O S F).toEuclideanLin v) := by
          rw [← map_smul, hv_eig]
      _ = (lam : ℂ) • v := by rw [← toEuclideanLin_mul_apply, hB_mul, hv_eig]
  have hDv_norm : ‖(vertexProj S).toEuclideanLin v‖ = c := by
    have hc_op : ‖vertexProj S * spectralProj O F‖ = c := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← (localizationMaxEig_eq_sq_opNorm_mul O S F).1]
    rwa [toEuclideanLin_mul_apply, hBv, hc_op] at hv_DB
  have hDcv_norm : ‖(vertexProj Sᶜ).toEuclideanLin v‖ = s := by
    rw [(vertexProj_unit_bounds S hv_norm).2, hDv_norm, hc_sq]
  set u₁ : EuclideanSpace ℂ ι := (c : ℂ)⁻¹ • (vertexProj S).toEuclideanLin v
  set u₂ : EuclideanSpace ℂ ι := (s : ℂ)⁻¹ • (vertexProj Sᶜ).toEuclideanLin v
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hDv_norm,
      inv_mul_cancel₀ hc_pos.ne']
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hDcv_norm,
      inv_mul_cancel₀ hs_pos.ne']
  have hDu₁ : (vertexProj S).toEuclideanLin u₁ = u₁ := by
    simp only [u₁, map_smul, ← toEuclideanLin_mul_apply, vertexProj_mul_self]
  have hDu₂ : (vertexProj S).toEuclideanLin u₂ = 0 := by
    simp only [u₂, map_smul, ← toEuclideanLin_mul_apply, vertexProj_mul_compl, map_zero,
      LinearMap.zero_apply, smul_zero]
  have horth : ⟪u₁, u₂⟫_ℂ = 0 := by
    rw [← hDu₁, inner_toEuclideanLin_left, (isHermitian_vertexProj S).eq, hDu₂, inner_zero_right]
  have hv_decomp : (c : ℂ) • u₁ + (s : ℂ) • u₂ = v := by
    simpa [u₁, u₂, smul_smul, mul_inv_cancel₀ hc0, mul_inv_cancel₀ hs0] using
      vertexProj_add_compl_apply S v
  have hBu₁ : (spectralProj O F).toEuclideanLin u₁ = (c : ℂ) • v := by
    calc (spectralProj O F).toEuclideanLin u₁
      _ = (c : ℂ)⁻¹ • (localizationOp O S F).toEuclideanLin v := by
          simp only [u₁, map_smul, localizationOp_def, toEuclideanLin_mul_apply, hBv]
      _ = ((c : ℂ)⁻¹ * ((c ^ 2 : ℝ) : ℂ)) • v := by rw [hv_eig, ← hc_sq, smul_smul]
      _ = (c : ℂ) • v := by congr 1; push_cast; field_simp [hc0]
  have hBu₂ : (spectralProj O F).toEuclideanLin u₂ = (s : ℂ) • v := by
    have hB_decomp : (lam : ℂ) • v + (s : ℂ) • (spectralProj O F).toEuclideanLin u₂ = v := by
      calc (lam : ℂ) • v + (s : ℂ) • (spectralProj O F).toEuclideanLin u₂
        _ = (c : ℂ) • (spectralProj O F).toEuclideanLin u₁ +
              (s : ℂ) • (spectralProj O F).toEuclideanLin u₂ := by
            rw [hBu₁, smul_smul, ← Complex.ofReal_mul, ← sq, hc_sq]
        _ = v := by rw [← map_smul, ← map_smul, ← map_add, hv_decomp, hBv]
    refine smul_right_injective _ hs0 ?_
    calc (s : ℂ) • (spectralProj O F).toEuclideanLin u₂
      _ = ((lam : ℂ) • v + (s : ℂ) • (spectralProj O F).toEuclideanLin u₂) - (lam : ℂ) • v := by
          abel
      _ = (1 : ℂ) • v - (lam : ℂ) • v := by rw [hB_decomp, one_smul]
      _ = ((s ^ 2 : ℝ) : ℂ) • v := by rw [hs_sq, ← sub_smul]; push_cast; rfl
      _ = (s : ℂ) • ((s : ℂ) • v) := by rw [smul_smul]; congr 1; push_cast; ring
  set β : ℝ := Real.sqrt (1 - ζ ^ 2)
  have hβ_nonneg : 0 ≤ β := Real.sqrt_nonneg _
  have hβ_sq : β ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt (by nlinarith [hζ.1, hζ.2])
  set x : EuclideanSpace ℂ ι := (ζ : ℂ) • u₁ + (β : ℂ) • u₂
  refine ⟨x, ?_, ?_, ?_⟩
  · have horth_x : ⟪(ζ : ℂ) • u₁, (β : ℂ) • u₂⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_x
    simp only [← sq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hζ.1,
      Real.norm_of_nonneg hβ_nonneg, hu₁_norm, hu₂_norm, mul_one] at hpyth
    have hx_sq : ‖x‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg x]
  · have hDx : (vertexProj S).toEuclideanLin x = (ζ : ℂ) • u₁ := by
      simp only [x, map_add, map_smul, hDu₁, hDu₂, smul_zero, add_zero]
    rw [hDx, norm_smul, Complex.norm_real, Real.norm_of_nonneg hζ.1, hu₁_norm, mul_one]
  · have hBx : (spectralProj O F).toEuclideanLin x = ((c * ζ + s * β : ℝ) : ℂ) • v := by
      simp only [x, map_add, map_smul, hBu₁, hBu₂, smul_smul, ← add_smul]
      congr 1; push_cast; ring
    have hcomb : 0 ≤ c * ζ + s * β :=
      add_nonneg (mul_nonneg hc_pos.le hζ.1) (mul_nonneg hs_pos.le hβ_nonneg)
    rw [hBx, norm_smul, Complex.norm_real, Real.norm_of_nonneg hcomb, hv_norm, mul_one]

/-- Corner collapse at `localizationMaxEig O S F = 1`: a perfectly localized unit eigenvector
attains the upper-right corner `(ζ, η^M) = (1, 1)`. -/
theorem exists_unit_signal_upperRightCorner_of_localizationMaxEig_eq_one
    (O : unitaryGroup ι ℂ) (S F : Finset ι) (hmax : localizationMaxEig O S F = 1) :
    ∃ x : EuclideanSpace ℂ ι, ‖x‖ = 1 ∧ ‖(vertexProj S).toEuclideanLin x‖ = 1 ∧
      ‖(spectralProj O F).toEuclideanLin x‖ = 1 := by
  obtain ⟨x, hx, hS, hF⟩ := (exists_unit_isPerfectlyLocalized_iff O S F).mpr hmax
  rw [isVertexLocalized_iff] at hS; rw [isSpectrallyLocalized_iff] at hF
  exact ⟨x, hx, by rw [hS, hx], by rw [hF, hx]⟩

end UncertaintyPrinciple

/-! ### 3. Connection with Sampling and Spectral Dissipation -/

section SamplingConnection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_eq_singularValues_zero (A : Matrix ι ι ℂ) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  have hclm : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A =
      LinearMap.toContinuousLinearMap A.toEuclideanLin := by
    ext x; simp [Matrix.toEuclideanCLM_apply]
  rw [← Matrix.l2_opNorm_toEuclideanCLM, hclm,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- On the complement vertex subset `Sᶜ`, `localizationMaxEig O Sᶜ F` equals both the squared top
singular value `((vertexProj Sᶜ * spectralProj O F).toEuclideanLin.singularValues 0) ^ 2` and the
squared operator norm `‖vertexProj Sᶜ * spectralProj O F‖ ^ 2`. -/
theorem localizationMaxEig_compl_eq_sq_singularValues_zero [Nonempty ι]
    (O : unitaryGroup ι ℂ) (S F : Finset ι) :
    localizationMaxEig O Sᶜ F =
        ((vertexProj Sᶜ * spectralProj O F).toEuclideanLin.singularValues 0) ^ 2 ∧
      localizationMaxEig O Sᶜ F = ‖vertexProj Sᶜ * spectralProj O F‖ ^ 2 := by
  refine ⟨?_, (localizationMaxEig_eq_sq_opNorm_mul O Sᶜ F).1⟩
  rw [(localizationMaxEig_eq_sq_opNorm_mul O Sᶜ F).1, l2_opNorm_eq_singularValues_zero]

/-- Spectral-dissipation non-vanishing condition: if `‖x‖ = 1` and the spectral energy dissipation
`1 - ‖(spectralProj O F) x‖ ^ 2` is strictly smaller than `1 - localizationMaxEig O Sᶜ F`, then
`0 < ‖(vertexProj S) x‖ ^ 2`. -/
theorem vertexSpread_sq_pos_of_one_sub_localizationMaxEig_gt [Nonempty ι]
    (O : unitaryGroup ι ℂ) (S F : Finset ι) {x : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1)
    (hdiss : 1 - localizationMaxEig O Sᶜ F > 1 - ‖(spectralProj O F).toEuclideanLin x‖ ^ 2) :
    0 < ‖(vertexProj S).toEuclideanLin x‖ ^ 2 := by
  by_contra hle; push Not at hle
  have hDx : (vertexProj S).toEuclideanLin x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  have hDcx : (vertexProj Sᶜ).toEuclideanLin x = x := by
    simpa [hDx] using vertexProj_add_compl_apply S x
  have hnorm_le : ‖(spectralProj O F).toEuclideanLin x‖ ≤ ‖vertexProj Sᶜ * spectralProj O F‖ := by
    calc ‖(spectralProj O F).toEuclideanLin x‖
      _ = ‖(spectralProj O F * vertexProj Sᶜ).toEuclideanLin x‖ := by
          rw [toEuclideanLin_mul_apply, hDcx]
      _ ≤ ‖spectralProj O F * vertexProj Sᶜ‖ * ‖x‖ := norm_toEuclideanLin_le _ _
      _ = ‖vertexProj Sᶜ * spectralProj O F‖ := by
          rw [hx, mul_one, opNorm_spectralProj_mul_vertexProj]
  have hsq_le : ‖(spectralProj O F).toEuclideanLin x‖ ^ 2 ≤ localizationMaxEig O Sᶜ F := by
    rw [(localizationMaxEig_eq_sq_opNorm_mul O Sᶜ F).1]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  linarith

/-- If a nonzero signal `x` is perfectly localized on the GLCT spectral set `F` and
`‖vertexProj Sᶜ * spectralProj O F‖ < 1`, then `(vertexProj S) x ≠ 0`. -/
theorem vertexProj_ne_zero_of_isSpectrallyLocalized
    (O : unitaryGroup ι ℂ) (S F : Finset ι) {x : EuclideanSpace ℂ ι}
    (hF : IsSpectrallyLocalized O F x) (hx : x ≠ 0)
    (hnorm : ‖vertexProj Sᶜ * spectralProj O F‖ < 1) :
    (vertexProj S).toEuclideanLin x ≠ 0 := by
  intro hDx; rw [isSpectrallyLocalized_iff] at hF
  have hDcx : (vertexProj Sᶜ).toEuclideanLin x = x := by
    simpa [hDx] using vertexProj_add_compl_apply S x
  have hfix : (vertexProj Sᶜ * spectralProj O F).toEuclideanLin x = x := by
    rw [toEuclideanLin_mul_apply, hF, hDcx]
  have hle : ‖x‖ ≤ ‖vertexProj Sᶜ * spectralProj O F‖ * ‖x‖ := by
    simpa only [hfix] using norm_toEuclideanLin_le (vertexProj Sᶜ * spectralProj O F) x
  linarith [mul_lt_mul_of_pos_right hnorm (norm_pos_iff.mpr hx)]

end SamplingConnection

end Papers.arxiv_2403_19660
