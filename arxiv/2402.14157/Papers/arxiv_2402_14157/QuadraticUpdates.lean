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

public import Mathlib.Analysis.Complex.Arg
public import Papers.arxiv_2402_14157.QuadraticQuarticSNR

/-!
# Penalized Lagrangian and Unimodular Quadratic Updates

This module formalizes the first part of Section IV of `arXiv:2402.14157v2`:
the penalty-based Lagrangian `\mathcal{L}(\boldsymbol{\phi}, \boldsymbol{\phi}_0,
\boldsymbol{\phi}_1, \mathbf{U})` (Eq. (18)), the reduction of the `\boldsymbol{\phi}`-update
to a unimodular quadratic program (Eq. (19)) and its homogenized form (Eq. (20)),
the monotonic descent property of the diagonally loaded power-like iteration (Eq. (21)),
the role-reversal quadratic identity
`\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi} =
\boldsymbol{\phi}_0^{\mathrm{H}}\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})\boldsymbol{\phi}_0`
(Eq. (22)), and the corresponding `\boldsymbol{\phi}_0`-update (Eqs. (23)–(24)).

## Main declarations

* `Papers.arxiv_2402_14157.vecDistSq`: squared Euclidean distance `‖u - v‖₂²` on
  finite-dimensional complex vectors.
* `Papers.arxiv_2402_14157.lagrangianP2`, `Papers.arxiv_2402_14157.lagrangianP2FullVec`:
  the penalized Lagrangian `\mathcal{L}` of Problem `\mathcal{P}_2` (Eq. (18)) with
  half-vectorized and full-matrix unitary penalty terms.
* `Papers.arxiv_2402_14157.phiUpdateR`, `Papers.arxiv_2402_14157.phiUpdateC`,
  `Papers.arxiv_2402_14157.lagrangianP2_eq_phiUpdateObj_add_const`,
  `Papers.arxiv_2402_14157.lagrangianP2FullVec_eq_phiUpdateObj_add_const`: reduction of minimizing
  `\mathcal{L}` over unimodular `\boldsymbol{\phi}` to Eq. (19).
* `Papers.arxiv_2402_14157.homogenizedMatrix`, `Papers.arxiv_2402_14157.augmentedVec`,
  `Papers.arxiv_2402_14157.homogenized_quadratic_eq`: equivalence between the inhomogeneous
  quadratic objective (Eq. (19)) and the homogenized quadratic form (Eq. (20)).
* `Papers.arxiv_2402_14157.diagLoadedMatrix`, `Papers.arxiv_2402_14157.unimodularPhaseProj`,
  `Papers.arxiv_2402_14157.powerMethodStep`,
  `Papers.arxiv_2402_14157.powerMethodStep_quadratic_le`: monotonic non-increasing objective
  guarantee for the diagonally loaded unimodular power-method iterations (Eqs. (21) and (24)).
* `Papers.arxiv_2402_14157.doubleBarQ`,
  `Papers.arxiv_2402_14157.star_dotProduct_barQ_eq_doubleBarQ`:
  the role-reversed matrix `\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})` (repaired Eq. (22)) and the
  identity `\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi} =
  \boldsymbol{\phi}_0^{\mathrm{H}}\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})\boldsymbol{\phi}_0`.
* `Papers.arxiv_2402_14157.doubleBarQLiteral`,
  `Papers.arxiv_2402_14157.doubleBarQLiteral_counterexample`: the literal Eq. (22) with
  duplicated `|\alpha_T|^2 / \sigma_r^2` factor and a counterexample when
  `|\alpha_T|^2 / \sigma_r^2 \neq 1`.
* `Papers.arxiv_2402_14157.phi0UpdateR`, `Papers.arxiv_2402_14157.phi0UpdateC`,
  `Papers.arxiv_2402_14157.lagrangianP2_eq_phi0UpdateObj_add_const`,
  `Papers.arxiv_2402_14157.lagrangianP2FullVec_eq_phi0UpdateObj_add_const`: reduction of minimizing
  `\mathcal{L}` over unimodular `\boldsymbol{\phi}_0` to Eq. (23).

## Source correspondence

* Section IV, Eq. (18): `lagrangianP2`, `lagrangianP2FullVec`.
* Section IV, Eqs. (19)–(20): `phiUpdateR`, `phiUpdateC`, `phiUpdateCFullVec`,
  `phiUpdateObj`, `lagrangianP2_eq_phiUpdateObj_add_const`,
  `lagrangianP2FullVec_eq_phiUpdateObj_add_const`, `homogenizedMatrix`, `augmentedVec`,
  `homogenized_quadratic_eq`.
* Section IV, Eq. (21): `diagLoadedMatrix`, `unimodularPhaseProj`,
  `powerMethodStep`, `isUnimodularVec_powerMethodStep`, `powerMethodStep_quadratic_le`.
* Section IV, Eqs. (22)–(24):
  `doubleBarQ`, `star_dotProduct_barQ_eq_doubleBarQ`, `phi0UpdateR`, `phi0UpdateC`,
  `phiUpdateObj`, `lagrangianP2_eq_phi0UpdateObj_add_const`,
  `lagrangianP2FullVec_eq_phi0UpdateObj_add_const`.

## Formalization Notes

* In Eq. (18) (`main.tex`, line 214) and line 224, `\mathrm{vec}(\mathbf{U}) - \boldsymbol{\phi}`
  is written where `\mathrm{vec}(\mathbf{U}) \in \mathbb{C}^{L^2}` and
  `\boldsymbol{\phi} \in \mathbb{C}^{L(L+1)/2}`; we formalize both the half-vectorized penalty
  `vecDistSq (vech U) ϕ` matching Eq. (15) (`\boldsymbol{\phi} = \mathrm{vech}(\mathbf{U})`) and
  the full-vectorized penalty `vecDistSq U.vec (D_L *ᵥ ϕ)` matching Eq. (28).
* In Eq. (22) (`main.tex`, line 246),
  `\bar{\bar{\mathbf{Q}}}(\boldsymbol{\phi}^{(r)})` multiplies `\bar{\mathbf{P}}` by
  `|\alpha_T|^2 / \sigma_r^2` a second time (although `\bar{\mathbf{P}}` in Eq. (12) already
  includes `|\alpha_T|^2 / \sigma_r^2`) and omits the outer duplication matrices
  `\mathbf{D}_L^{\top}` and `\mathbf{D}_L`. We prove the exact identity with `doubleBarQ` in
  `star_dotProduct_barQ_eq_doubleBarQ` and provide a counterexample to the duplicated scalar
  factor in `doubleBarQLiteral_counterexample`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2402_14157

section QuadraticUpdates

variable {K L N : ℕ}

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

private theorem star_mulVec_dotProduct_mulVec_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₂ ℂ) (B : Matrix ι₁ ι₁ ℂ) (u v : ι₂ → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (B *ᵥ (A *ᵥ v)) = star u ⬝ᵥ ((Aᴴ * B * A) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ### Squared Euclidean distance on complex vectors -/

/-- Squared Euclidean (`ℓ₂`) distance `‖u - v‖₂² = \mathrm{Re}((u - v)^{\mathrm{H}}(u - v))` between
two complex vectors indexed by a finite type `ι`. -/
noncomputable def vecDistSq {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℝ :=
  (star (u - v) ⬝ᵥ (u - v)).re

theorem vecDistSq_def {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecDistSq u v = (star (u - v) ⬝ᵥ (u - v)).re := by
  rfl

/-- The squared Euclidean distance `vecDistSq u v` is nonnegative. -/
theorem vecDistSq_nonneg {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    0 ≤ vecDistSq u v :=
  star_dotProduct_self_re_nonneg (u - v)

@[simp]
theorem vecDistSq_self {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    vecDistSq u u = 0 := by
  simp [vecDistSq]

theorem vecDistSq_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecDistSq u v = vecDistSq v u := by
  have h : u - v = -(v - u) := by abel
  rw [vecDistSq, vecDistSq, h, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Expansion of the squared Euclidean distance:
`‖u - v‖₂² = ‖u‖₂² + ‖v‖₂² - 2 \mathrm{Re}(u^{\mathrm{H}} v)`. -/
theorem vecDistSq_eq {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecDistSq u v = (star u ⬝ᵥ u).re + (star v ⬝ᵥ v).re - 2 * (star u ⬝ᵥ v).re := by
  have hExpand : star (u - v) ⬝ᵥ (u - v) =
      star u ⬝ᵥ u + star v ⬝ᵥ v - (star u ⬝ᵥ v + star (star u ⬝ᵥ v)) := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hComm : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
      simp [dotProduct, mul_comm]
    rw [hComm]
    ring
  have hRe := congrArg Complex.re hExpand
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at hRe
  rw [vecDistSq, hRe]
  ring

/-- For a unimodular vector `v : ι → ℂ`,
`‖u - v‖₂² = ‖u‖₂² + |ι| - 2 \mathrm{Re}(u^{\mathrm{H}} v)`. -/
theorem vecDistSq_of_isUnimodularVec {ι : Type*} [Fintype ι] (u : ι → ℂ)
    {v : ι → ℂ} (hv : IsUnimodularVec v) :
    vecDistSq u v = (star u ⬝ᵥ u).re + (Fintype.card ι : ℝ) - 2 * (star u ⬝ᵥ v).re := by
  rw [vecDistSq_eq, hv.star_dotProduct_self, Complex.natCast_re]

/-! ### Penalized Lagrangian `\mathcal{L}` and reduction of the `\boldsymbol{\phi}` subproblem -/

/-- Penalized Lagrangian `\mathcal{L}(\boldsymbol{\phi}, \boldsymbol{\phi}_0, \boldsymbol{\phi}_1,
\mathbf{U})` of Problem `\mathcal{P}_2` with half-vectorized unitary penalty
`(\rho_2 / 2)\|\mathrm{vech}(\mathbf{U}) - \boldsymbol{\phi}\|_2^2`. -/
noncomputable def lagrangianP2 (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  -surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
    (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
    (ρ₁ / 2) * vecDistSq ϕ₁ ϕ +
    (ρ₂ / 2) * vecDistSq (vech U) ϕ

theorem lagrangianP2_def (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2 β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      -surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
        (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
        (ρ₁ / 2) * vecDistSq ϕ₁ ϕ +
        (ρ₂ / 2) * vecDistSq (vech U) ϕ := by
  rfl

/-- Penalized Lagrangian `\mathcal{L}_{\mathrm{full}}(\boldsymbol{\phi}, \boldsymbol{\phi}_0,
\boldsymbol{\phi}_1, \mathbf{U})` of Problem `\mathcal{P}_2` with full-matrix
vectorized unitary penalty
`(\rho_2 / 2)\|\mathrm{vec}(\mathbf{U}) - \mathbf{D}_L\boldsymbol{\phi}\|_2^2`. -/
noncomputable def lagrangianP2FullVec (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  -surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
    (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
    (ρ₁ / 2) * vecDistSq ϕ₁ ϕ +
    (ρ₂ / 2) * vecDistSq U.vec (duplicationMatrix L ℂ *ᵥ ϕ)

theorem lagrangianP2FullVec_def (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      -surrogateObj β σcSq σrSq αT F H G a P ϕ ϕ₀ +
        (ρ₀ / 2) * vecDistSq ϕ₀ ϕ +
        (ρ₁ / 2) * vecDistSq ϕ₁ ϕ +
        (ρ₂ / 2) * vecDistSq U.vec (duplicationMatrix L ℂ *ᵥ ϕ) := by
  rfl

/-- Quadratic matrix `\mathbf{R}^{(r)} = -\beta \bar{\mathbf{Q}}(\mathbf{\Phi}_0^{(r)}) +
(\beta - 1)\widetilde{\mathbf{Q}}` for the `\boldsymbol{\phi}` subproblem. -/
noncomputable def phiUpdateR (β σcSq σrSq : ℝ) (αT : ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) (ϕ₀ : LowerTriIdx L → ℂ) :
    Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ :=
  let Φ₀ : Matrix (Fin L) (Fin L) ℂ := vecInv (duplicationMatrix L ℂ *ᵥ ϕ₀)
  ((-β : ℝ) : ℂ) • barQ σrSq αT G Φ₀ a P + ((β - 1 : ℝ) : ℂ) • tildeQ σcSq H G P

theorem phiUpdateR_def (β σcSq σrSq : ℝ) (αT : ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) (ϕ₀ : LowerTriIdx L → ℂ) :
    phiUpdateR β σcSq σrSq αT H G a P ϕ₀ =
      ((-β : ℝ) : ℂ) • barQ σrSq αT G (vecInv (duplicationMatrix L ℂ *ᵥ ϕ₀)) a P +
        ((β - 1 : ℝ) : ℂ) • tildeQ σcSq H G P := by
  rfl

/-- The matrix `\mathbf{R}^{(r)}` is Hermitian. -/
theorem isHermitian_phiUpdateR (β σcSq σrSq : ℝ) (αT : ℂ)
    (H : Matrix (Fin K) (Fin L) ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) (ϕ₀ : LowerTriIdx L → ℂ) :
    (phiUpdateR β σcSq σrSq αT H G a P ϕ₀).IsHermitian := by
  rw [Matrix.IsHermitian, phiUpdateR]
  simp [(isHermitian_barQ σrSq αT G _ a P).eq, (isHermitian_tildeQ σcSq H G P).eq]

/-- Linear coefficient vector `\mathbf{c}^{(r)} = 2(\beta - 1)\mathbf{q} -
\rho_0 \boldsymbol{\phi}_0 - \rho_1 \boldsymbol{\phi}_1 - \rho_2 \mathrm{vech}(\mathbf{U})` for
the `\boldsymbol{\phi}` subproblem. -/
noncomputable def phiUpdateC (β σcSq ρ₀ ρ₁ ρ₂ : ℝ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) : LowerTriIdx L → ℂ :=
  ((2 * (β - 1) : ℝ) : ℂ) • qVec σcSq F H G P -
    (ρ₀ : ℂ) • ϕ₀ - (ρ₁ : ℂ) • ϕ₁ - (ρ₂ : ℂ) • vech U

theorem phiUpdateC_def (β σcSq ρ₀ ρ₁ ρ₂ : ℝ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    phiUpdateC β σcSq ρ₀ ρ₁ ρ₂ F H G P ϕ₀ ϕ₁ U =
      ((2 * (β - 1) : ℝ) : ℂ) • qVec σcSq F H G P -
        (ρ₀ : ℂ) • ϕ₀ - (ρ₁ : ℂ) • ϕ₁ - (ρ₂ : ℂ) • vech U := by
  rfl

/-- Linear coefficient vector `\mathbf{c}_{\mathrm{full}}^{(r)} = 2(\beta - 1)\mathbf{q} -
\rho_0 \boldsymbol{\phi}_0 - \rho_1 \boldsymbol{\phi}_1 -
\rho_2 \mathbf{D}_L^{\top}\mathrm{vec}(\mathbf{U})` for `lagrangianP2FullVec`. -/
noncomputable def phiUpdateCFullVec (β σcSq ρ₀ ρ₁ ρ₂ : ℝ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) : LowerTriIdx L → ℂ :=
  ((2 * (β - 1) : ℝ) : ℂ) • qVec σcSq F H G P -
    (ρ₀ : ℂ) • ϕ₀ - (ρ₁ : ℂ) • ϕ₁ - (ρ₂ : ℂ) • ((duplicationMatrix L ℂ)ᵀ *ᵥ U.vec)

theorem phiUpdateCFullVec_def (β σcSq ρ₀ ρ₁ ρ₂ : ℝ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    phiUpdateCFullVec β σcSq ρ₀ ρ₁ ρ₂ F H G P ϕ₀ ϕ₁ U =
      ((2 * (β - 1) : ℝ) : ℂ) • qVec σcSq F H G P -
        (ρ₀ : ℂ) • ϕ₀ - (ρ₁ : ℂ) • ϕ₁ - (ρ₂ : ℂ) • ((duplicationMatrix L ℂ)ᵀ *ᵥ U.vec) := by
  rfl

/-- Objective function `\mathrm{Re}(\boldsymbol{\phi}^{\mathrm{H}}\mathbf{R}^{(r)}\boldsymbol{\phi})
+ \mathrm{Re}(\mathbf{c}^{(r)\mathrm{H}}\boldsymbol{\phi})` of the `\boldsymbol{\phi}`-update
subproblem. -/
noncomputable def phiUpdateObj (R : Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ)
    (c ϕ : LowerTriIdx L → ℂ) : ℝ :=
  (star ϕ ⬝ᵥ (R *ᵥ ϕ)).re + (star c ⬝ᵥ ϕ).re

theorem phiUpdateObj_def (R : Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ)
    (c ϕ : LowerTriIdx L → ℂ) :
    phiUpdateObj R c ϕ = (star ϕ ⬝ᵥ (R *ᵥ ϕ)).re + (star c ⬝ᵥ ϕ).re := by
  rfl

/-- On the unimodular feasible set `\boldsymbol{\phi} \in \mathbf{\Omega}^{L(L+1)/2}`, the
Lagrangian `lagrangianP2` equals the quadratic objective `phiUpdateObj` plus a
constant independent of `\boldsymbol{\phi}`. -/
theorem lagrangianP2_eq_phiUpdateObj_add_const (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    {ϕ : LowerTriIdx L → ℂ} (hϕ : IsUnimodularVec ϕ)
    (ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2 β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      phiUpdateObj (phiUpdateR β σcSq σrSq αT H G a P ϕ₀)
        (phiUpdateC β σcSq ρ₀ ρ₁ ρ₂ F H G P ϕ₀ ϕ₁ U) ϕ +
      ((ρ₀ / 2) * ((star ϕ₀ ⬝ᵥ ϕ₀).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₁ / 2) * ((star ϕ₁ ⬝ᵥ ϕ₁).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₂ / 2) * ((star (vech U) ⬝ᵥ vech U).re + (Fintype.card (LowerTriIdx L) : ℝ))) := by
  rw [lagrangianP2, vecDistSq_of_isUnimodularVec ϕ₀ hϕ, vecDistSq_of_isUnimodularVec ϕ₁ hϕ,
    vecDistSq_of_isUnimodularVec (vech U) hϕ, surrogateObj_def, phiUpdateObj, phiUpdateR,
    phiUpdateC]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    RCLike.star_def, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- On the unimodular feasible set `\boldsymbol{\phi} \in \mathbf{\Omega}^{L(L+1)/2}`, the
full-matrix penalty Lagrangian `lagrangianP2FullVec` also equals `phiUpdateObj` with linear vector
`phiUpdateCFullVec` plus a constant independent of `\boldsymbol{\phi}`. -/
theorem lagrangianP2FullVec_eq_phiUpdateObj_add_const (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    {ϕ : LowerTriIdx L → ℂ} (hϕ : IsUnimodularVec ϕ)
    (ϕ₀ ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      phiUpdateObj (phiUpdateR β σcSq σrSq αT H G a P ϕ₀)
        (phiUpdateCFullVec β σcSq ρ₀ ρ₁ ρ₂ F H G P ϕ₀ ϕ₁ U) ϕ +
      ((ρ₀ / 2) * ((star ϕ₀ ⬝ᵥ ϕ₀).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₁ / 2) * ((star ϕ₁ ⬝ᵥ ϕ₁).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₂ / 2) * ((star U.vec ⬝ᵥ U.vec).re + (Fintype.card (Fin L × Fin L) : ℝ))) := by
  have hDϕ : IsUnimodularVec (duplicationMatrix L ℂ *ᵥ ϕ) := hϕ.duplicationMatrix_mulVec
  have hAdj : star ((duplicationMatrix L ℂ)ᵀ *ᵥ U.vec) ⬝ᵥ ϕ =
      star U.vec ⬝ᵥ (duplicationMatrix L ℂ *ᵥ ϕ) := by
    rw [← conjTranspose_duplicationMatrix, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
      Matrix.dotProduct_mulVec]
  rw [lagrangianP2FullVec, vecDistSq_of_isUnimodularVec ϕ₀ hϕ,
    vecDistSq_of_isUnimodularVec ϕ₁ hϕ, vecDistSq_of_isUnimodularVec U.vec hDϕ,
    surrogateObj_def, phiUpdateObj, phiUpdateR, phiUpdateCFullVec]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    star_sub, star_smul, sub_dotProduct, smul_dotProduct, hAdj, smul_eq_mul,
    RCLike.star_def, Complex.conj_ofReal, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Homogenization (Eq. (19) ↔ Eq. (20)) and diagonal loading power iteration (Eq. (21)) -/

/-- Homogenized `(n+1) × (n+1)` block matrix
`\mathbf{A} = \begin{bmatrix} \mathbf{R} & \mathbf{c}/2 \\ \mathbf{c}^{\mathrm{H}}/2 & 0
\end{bmatrix}` indexed by `ι ⊕ Unit` (Eq. (20)). -/
noncomputable def homogenizedMatrix {ι : Type*} (R : Matrix ι ι ℂ) (c : ι → ℂ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.fromBlocks R (Matrix.of fun i _ ↦ (1 / 2 : ℂ) * c i)
    (Matrix.of fun _ j ↦ (1 / 2 : ℂ) * star (c j)) 0

theorem homogenizedMatrix_def {ι : Type*} (R : Matrix ι ι ℂ) (c : ι → ℂ) :
    homogenizedMatrix R c =
      Matrix.fromBlocks R (Matrix.of fun i _ ↦ (1 / 2 : ℂ) * c i)
        (Matrix.of fun _ j ↦ (1 / 2 : ℂ) * star (c j)) 0 := by
  rfl

/-- Augmented vector `\bar{\boldsymbol{\phi}} = [\boldsymbol{\phi}^{\top} \; 1]^{\top}` indexed by
`ι ⊕ Unit`. -/
def augmentedVec {ι : Type*} (ϕ : ι → ℂ) : ι ⊕ Unit → ℂ :=
  Sum.elim ϕ (fun _ ↦ 1)

theorem augmentedVec_def {ι : Type*} (ϕ : ι → ℂ) :
    augmentedVec ϕ = Sum.elim ϕ (fun _ ↦ 1) := by
  rfl

@[simp]
theorem augmentedVec_inl {ι : Type*} (ϕ : ι → ℂ) (i : ι) :
    augmentedVec ϕ (Sum.inl i) = ϕ i := by
  rfl

@[simp]
theorem augmentedVec_inr {ι : Type*} (ϕ : ι → ℂ) (u : Unit) :
    augmentedVec ϕ (Sum.inr u) = 1 := by
  rfl

/-- The augmented vector `\bar{\boldsymbol{\phi}} = [\boldsymbol{\phi}^{\top} \; 1]^{\top}` is
unimodular if and only if `\boldsymbol{\phi}` is unimodular. -/
theorem isUnimodularVec_augmentedVec_iff {ι : Type*} (ϕ : ι → ℂ) :
    IsUnimodularVec (augmentedVec ϕ) ↔ IsUnimodularVec ϕ := by
  constructor
  · intro h i
    exact h (Sum.inl i)
  · intro h x
    rcases x with i | ⟨⟩
    · exact h i
    · simpa [augmentedVec] using exp_I_mul_ofReal_mem_unitCirclePhaseSet 0

/-- Extraction map `[\mathbf{I}_{L(L+1)/2} \; \mathbf{0}]\bar{\boldsymbol{\phi}}` from Step 2 of
Algorithm 1. -/
def extractVec {ι : Type*} (barϕ : ι ⊕ Unit → ℂ) : ι → ℂ :=
  fun i ↦ barϕ (Sum.inl i)

theorem extractVec_def {ι : Type*} (barϕ : ι ⊕ Unit → ℂ) :
    extractVec barϕ = fun i ↦ barϕ (Sum.inl i) := by
  rfl

@[simp]
theorem extractVec_augmentedVec {ι : Type*} (ϕ : ι → ℂ) :
    extractVec (augmentedVec ϕ) = ϕ := by
  rfl

/-- If `\mathbf{R}` is Hermitian, then the homogenized block matrix
`\mathbf{A} = \begin{bmatrix} \mathbf{R} & \mathbf{c}/2 \\ \mathbf{c}^{\mathrm{H}}/2 & 0
\end{bmatrix}` is Hermitian. -/
theorem isHermitian_homogenizedMatrix {ι : Type*} {R : Matrix ι ι ℂ}
    (hR : R.IsHermitian) (c : ι → ℂ) :
    (homogenizedMatrix R c).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simpa [homogenizedMatrix] using hR.apply i j
  · simp [homogenizedMatrix]
  · simp [homogenizedMatrix]
  · simp [homogenizedMatrix]

/-- Homogenization identity (Eq. (19) ↔ Eq. (20)): for any matrix `\mathbf{R} \in
\mathbb{C}^{n \times n}` and vectors `\mathbf{c}, \boldsymbol{\phi} \in \mathbb{C}^n`,
`\mathrm{Re}(\bar{\boldsymbol{\phi}}^{\mathrm{H}}\mathbf{A}\bar{\boldsymbol{\phi}}) =
\mathrm{Re}(\boldsymbol{\phi}^{\mathrm{H}}\mathbf{R}\boldsymbol{\phi}) +
\mathrm{Re}(\mathbf{c}^{\mathrm{H}}\boldsymbol{\phi})`. -/
theorem homogenized_quadratic_eq {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (c ϕ : ι → ℂ) :
    (star (augmentedVec ϕ) ⬝ᵥ (homogenizedMatrix R c *ᵥ augmentedVec ϕ)).re =
      (star ϕ ⬝ᵥ (R *ᵥ ϕ)).re + (star c ⬝ᵥ ϕ).re := by
  have hComplex :
      star (augmentedVec ϕ) ⬝ᵥ (homogenizedMatrix R c *ᵥ augmentedVec ϕ) =
        star ϕ ⬝ᵥ (R *ᵥ ϕ) + (1 / 2 : ℂ) * (star (star c ⬝ᵥ ϕ) + star c ⬝ᵥ ϕ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, augmentedVec, homogenizedMatrix, Sum.elim_inl, Sum.elim_inr,
      Pi.star_apply, mul_one, star_one, one_mul, Finset.mul_sum, mul_add]
    dsimp [Matrix.fromBlocks]
    simp only [add_zero]
    rw [Finset.sum_add_distrib, add_assoc]
    congr 1
    rw [map_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have hRe := congrArg Complex.re hComplex
  have hHalf : ((1 / 2 : ℂ) * (star (star c ⬝ᵥ ϕ) + star c ⬝ᵥ ϕ)).re = (star c ⬝ᵥ ϕ).re := by
    rw [Complex.star_def, add_comm, Complex.add_conj]
    have hCancel : (1 / 2 : ℂ) * (((2 * (star c ⬝ᵥ ϕ).re : ℝ) : ℂ)) =
        ((star c ⬝ᵥ ϕ).re : ℂ) := by
      push_cast
      ring
    rw [hCancel, Complex.ofReal_re]
  rw [hRe, Complex.add_re, hHalf]

/-- Diagonally loaded matrix `\bar{\mathbf{A}} = \lambda_m \mathbf{I} - \mathbf{A}`
(Section IV, lines 236 and 258). -/
noncomputable def diagLoadedMatrix {ι : Type*} [DecidableEq ι] (lam : ℝ) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ((lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A

theorem diagLoadedMatrix_def {ι : Type*} [DecidableEq ι] (lam : ℝ) (A : Matrix ι ι ℂ) :
    diagLoadedMatrix lam A = ((lam : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - A := by
  rfl

/-- If `\mathbf{A}` is Hermitian, then `\bar{\mathbf{A}} = \lambda_m \mathbf{I} - \mathbf{A}` is
Hermitian. -/
theorem isHermitian_diagLoadedMatrix {ι : Type*} [DecidableEq ι] (lam : ℝ)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (diagLoadedMatrix lam A).IsHermitian := by
  rw [Matrix.IsHermitian, diagLoadedMatrix]
  simp [hA.eq]

/-- For any unimodular vector `x : ι → ℂ`, the quadratic form of the diagonally loaded matrix
satisfies `\mathrm{Re}(x^{\mathrm{H}}(\lambda_m \mathbf{I} - \mathbf{A})x) =
\lambda_m |ι| - \mathrm{Re}(x^{\mathrm{H}}\mathbf{A}x)`. -/
theorem diagLoadedMatrix_quadratic_of_isUnimodularVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (A : Matrix ι ι ℂ) {x : ι → ℂ} (hx : IsUnimodularVec x) :
    (star x ⬝ᵥ (diagLoadedMatrix lam A *ᵥ x)).re =
      lam * (Fintype.card ι : ℝ) - (star x ⬝ᵥ (A *ᵥ x)).re := by
  simp only [diagLoadedMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, hx.star_dotProduct_self, Complex.sub_re,
    smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Entrywise unimodular phase projection `v_i \mapsto e^{\mathrm{j}\arg(v_i)}` used in the
power-method updates Eqs. (21) and (24). -/
noncomputable def unimodularPhaseProj {ι : Type*} (v : ι → ℂ) : ι → ℂ :=
  fun i ↦ Complex.exp (Complex.I * (Complex.arg (v i) : ℂ))

theorem unimodularPhaseProj_def {ι : Type*} (v : ι → ℂ) :
    unimodularPhaseProj v = fun i ↦ Complex.exp (Complex.I * (Complex.arg (v i) : ℂ)) := by
  rfl

/-- Every vector produced by `unimodularPhaseProj` lies in `\mathbf{\Omega}^{|ι|}`. -/
theorem isUnimodularVec_unimodularPhaseProj {ι : Type*} (v : ι → ℂ) :
    IsUnimodularVec (unimodularPhaseProj v) :=
  fun i ↦ exp_I_mul_ofReal_mem_unitCirclePhaseSet (Complex.arg (v i))

/-- One iteration of the diagonally loaded unimodular power method (Eqs. (21) and (24)):
`x^{(s+1)} = e^{\mathrm{j}\arg(\bar{\mathbf{A}} x^{(s)})}`. -/
noncomputable def powerMethodStep {ι : Type*} [Fintype ι] (barA : Matrix ι ι ℂ)
    (x : ι → ℂ) : ι → ℂ :=
  unimodularPhaseProj (barA *ᵥ x)

theorem powerMethodStep_def {ι : Type*} [Fintype ι] (barA : Matrix ι ι ℂ) (x : ι → ℂ) :
    powerMethodStep barA x = unimodularPhaseProj (barA *ᵥ x) := by
  rfl

/-- Every iterate of `powerMethodStep` is unimodular. -/
theorem isUnimodularVec_powerMethodStep {ι : Type*} [Fintype ι] (barA : Matrix ι ι ℂ)
    (x : ι → ℂ) :
    IsUnimodularVec (powerMethodStep barA x) :=
  isUnimodularVec_unimodularPhaseProj (barA *ᵥ x)

private theorem star_exp_I_mul_arg_mul_self (z : ℂ) :
    star (Complex.exp (Complex.I * (Complex.arg z : ℂ))) * z = (‖z‖ : ℂ) := by
  let u : ℂ := Complex.exp (Complex.I * (Complex.arg z : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hu_unit : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm,
      one_pow, Complex.ofReal_one]
  have hz : (‖z‖ : ℂ) * u = z := by
    dsimp [u]
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I z
  calc
    star u * z = star u * ((‖z‖ : ℂ) * u) := by nth_rw 1 [← hz]
    _ = (‖z‖ : ℂ) * (star u * u) := by ring
    _ = (‖z‖ : ℂ) := by rw [hu_unit, mul_one]

/-- For any vector `y : ι → ℂ`, `unimodularPhaseProj y` maximizes `\mathrm{Re}(w^{\mathrm{H}} y)`
over all unimodular vectors `w \in \mathbf{\Omega}^{|ι|}`. -/
theorem re_star_dotProduct_le_unimodularPhaseProj {ι : Type*} [Fintype ι]
    (y : ι → ℂ) {w : ι → ℂ} (hw : IsUnimodularVec w) :
    (star w ⬝ᵥ y).re ≤ (star (unimodularPhaseProj y) ⬝ᵥ y).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, unimodularPhaseProj]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [star_exp_I_mul_arg_mul_self (y i), Complex.ofReal_re]
  calc
    (star (w i) * y i).re ≤ ‖star (w i) * y i‖ := Complex.re_le_norm _
    _ = ‖w i‖ * ‖y i‖ := by rw [norm_mul, norm_star]
    _ = ‖y i‖ := by rw [norm_eq_one_of_mem_unitCirclePhaseSet (hw i), one_mul]

/-- When `\bar{\mathbf{A}}` is Hermitian positive semidefinite, a step of `powerMethodStep`
monotonically increases `\mathrm{Re}(x^{\mathrm{H}}\bar{\mathbf{A}}x)` from any unimodular iterate
`x`. -/
theorem powerMethodStep_barA_quadratic_ge {ι : Type*} [Fintype ι]
    {barA : Matrix ι ι ℂ} (hHerm : barA.IsHermitian)
    (hPSD : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ (barA *ᵥ v)).re)
    {x : ι → ℂ} (hx : IsUnimodularVec x) :
    (star x ⬝ᵥ (barA *ᵥ x)).re ≤
      (star (powerMethodStep barA x) ⬝ᵥ (barA *ᵥ powerMethodStep barA x)).re := by
  let x' := powerMethodStep barA x
  have hLinear : (star x ⬝ᵥ (barA *ᵥ x)).re ≤ (star x' ⬝ᵥ (barA *ᵥ x)).re :=
    re_star_dotProduct_le_unimodularPhaseProj (barA *ᵥ x) hx
  have hDiffNonneg : 0 ≤ (star (x' - x) ⬝ᵥ (barA *ᵥ (x' - x))).re := hPSD (x' - x)
  have hDiffExpand :
      star (x' - x) ⬝ᵥ (barA *ᵥ (x' - x)) =
        star x' ⬝ᵥ (barA *ᵥ x') + star x ⬝ᵥ (barA *ᵥ x) -
          (star x' ⬝ᵥ (barA *ᵥ x) + star (star x' ⬝ᵥ (barA *ᵥ x))) := by
    rw [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      star_dotProduct_mulVec_comm hHerm x x']
    ring
  have hRe := congrArg Complex.re hDiffExpand
  simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re] at hRe
  linarith

/-- Monotonic non-increasing objective guarantee for the diagonally loaded unimodular power method
(Eqs. (21) and (24), Section IV, lines 232–237 and 254–259): if `\mathbf{A}` is Hermitian and the
loading parameter `\lambda_m` satisfies
`\bar{\mathbf{A}} = \lambda_m \mathbf{I} - \mathbf{A} \succeq 0`
(i.e. `\lambda_m \ge \lambda_{\max}(\mathbf{A})`), then for every unimodular iterate `x`,
`x^{(s+1)} = e^{\mathrm{j}\arg(\bar{\mathbf{A}} x^{(s)})}` satisfies
`\mathrm{Re}((x^{(s+1)})^{\mathrm{H}}\mathbf{A}x^{(s+1)}) \le
\mathrm{Re}((x^{(s)})^{\mathrm{H}}\mathbf{A}x^{(s)})`. -/
theorem powerMethodStep_quadratic_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hLoad : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ (diagLoadedMatrix lam A *ᵥ v)).re)
    {x : ι → ℂ} (hx : IsUnimodularVec x) :
    (star (powerMethodStep (diagLoadedMatrix lam A) x) ⬝ᵥ
        (A *ᵥ powerMethodStep (diagLoadedMatrix lam A) x)).re ≤
      (star x ⬝ᵥ (A *ᵥ x)).re := by
  let barA := diagLoadedMatrix lam A
  let x' := powerMethodStep barA x
  have hx' : IsUnimodularVec x' := isUnimodularVec_powerMethodStep barA x
  have hGe := powerMethodStep_barA_quadratic_ge (isHermitian_diagLoadedMatrix lam hA) hLoad hx
  have h1 := diagLoadedMatrix_quadratic_of_isUnimodularVec lam A hx
  have h2 := diagLoadedMatrix_quadratic_of_isUnimodularVec lam A hx'
  linarith

/-! ### Update of `\boldsymbol{\phi}_0` and the role-reversal matrix `\bar{\bar{\mathbf{Q}}}` -/

/-- Role-reversed radar kernel matrix `\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi}) = \mathbf{D}_L^{\top}
(\mathbf{G}^{\top}\mathbf{\Phi}^{\top}\mathbf{a}\mathbf{a}^{\top} \otimes
\mathbf{G}^{\top})^{\mathrm{H}} \bar{\mathbf{P}}
(\mathbf{G}^{\top}\mathbf{\Phi}^{\top}\mathbf{a}\mathbf{a}^{\top} \otimes \mathbf{G}^{\top})
\mathbf{D}_L` for the `\boldsymbol{\phi}_0` subproblem (repaired Eq. (22)). -/
noncomputable def doubleBarQ (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ :=
  (duplicationMatrix L ℂ)ᵀ *
    ((Gᵀ * Φᵀ * steeringOuter a) ⊗ₖ Gᵀ)ᴴ * barP σrSq αT P *
    ((Gᵀ * Φᵀ * steeringOuter a) ⊗ₖ Gᵀ) * duplicationMatrix L ℂ

theorem doubleBarQ_def (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    doubleBarQ σrSq αT G Φ a P =
      (duplicationMatrix L ℂ)ᵀ *
        ((Gᵀ * Φᵀ * steeringOuter a) ⊗ₖ Gᵀ)ᴴ * barP σrSq αT P *
        ((Gᵀ * Φᵀ * steeringOuter a) ⊗ₖ Gᵀ) * duplicationMatrix L ℂ := by
  rfl

/-- The matrix `\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})` is Hermitian. -/
theorem isHermitian_doubleBarQ (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    (doubleBarQ σrSq αT G Φ a P).IsHermitian := by
  rw [Matrix.IsHermitian, doubleBarQ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (isHermitian_barP σrSq αT P).eq, ← conjTranspose_duplicationMatrix, Matrix.mul_assoc]

/-- Role-reversal vectorization identity: for any symmetric `L × L` matrices `\mathbf{\Phi}` and
`\mathbf{\Phi}_0`,
`(\mathbf{G}^{\top} \otimes \mathbf{G}^{\top}\mathbf{\Phi}_0\mathbf{a}\mathbf{a}^{\top})
\mathbf{D}_L\mathrm{vech}(\mathbf{\Phi}) =
(\mathbf{G}^{\top}\mathbf{\Phi}^{\top}\mathbf{a}\mathbf{a}^{\top} \otimes \mathbf{G}^{\top})
\mathbf{D}_L\mathrm{vech}(\mathbf{\Phi}_0)`. -/
theorem kronecker_duplicationMatrix_vech_comm (G : Matrix (Fin L) (Fin N) ℂ)
    {Φ Φ₀ : Matrix (Fin L) (Fin L) ℂ} (hΦ : Φ.IsSymm) (hΦ₀ : Φ₀.IsSymm)
    (a : Fin L → ℂ) :
    ((Gᵀ ⊗ₖ (Gᵀ * Φ₀ * steeringOuter a)) * duplicationMatrix L ℂ) *ᵥ vech Φ =
      (((Gᵀ * Φᵀ * steeringOuter a) ⊗ₖ Gᵀ) * duplicationMatrix L ℂ) *ᵥ vech Φ₀ := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    duplicationMatrix_mulVec_vech hΦ, duplicationMatrix_mulVec_vech hΦ₀,
    Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose, (isSymm_steeringOuter a).eq]
  simp only [Matrix.mul_assoc]

/-- Quadratic role-reversal identity (Section IV, line 242 and repaired Eq. (22)): for any
symmetric matrices `\mathbf{\Phi}` and `\mathbf{\Phi}_0` with `\boldsymbol{\phi} =
\mathrm{vech}(\mathbf{\Phi})` and `\boldsymbol{\phi}_0 = \mathrm{vech}(\mathbf{\Phi}_0)`,
`\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi} =
\boldsymbol{\phi}_0^{\mathrm{H}}\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})\boldsymbol{\phi}_0`. -/
theorem star_dotProduct_barQ_eq_doubleBarQ (σrSq : ℝ) (αT : ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) {Φ Φ₀ : Matrix (Fin L) (Fin L) ℂ}
    (hΦ : Φ.IsSymm) (hΦ₀ : Φ₀.IsSymm) (a : Fin L → ℂ)
    (P : Matrix (Fin N) (Fin K) ℂ) :
    star (vech Φ) ⬝ᵥ (barQ σrSq αT G Φ₀ a P *ᵥ vech Φ) =
      star (vech Φ₀) ⬝ᵥ (doubleBarQ σrSq αT G Φ a P *ᵥ vech Φ₀) := by
  let A₀ : Matrix (Fin N × Fin N) (LowerTriIdx L) ℂ :=
    (Gᵀ ⊗ₖ (Gᵀ * Φ₀ * steeringOuter a)) * duplicationMatrix L ℂ
  let A : Matrix (Fin N × Fin N) (LowerTriIdx L) ℂ :=
    ((Gᵀ * Φᵀ * steeringOuter a) ⊗ₖ Gᵀ) * duplicationMatrix L ℂ
  have hEq : A₀ *ᵥ vech Φ = A *ᵥ vech Φ₀ :=
    kronecker_duplicationMatrix_vech_comm G hΦ hΦ₀ a
  have hLHS : star (vech Φ) ⬝ᵥ (barQ σrSq αT G Φ₀ a P *ᵥ vech Φ) =
      star (A₀ *ᵥ vech Φ) ⬝ᵥ (barP σrSq αT P *ᵥ (A₀ *ᵥ vech Φ)) := by
    rw [star_mulVec_dotProduct_mulVec_mulVec]
    dsimp [A₀]
    rw [barQ_def, Matrix.conjTranspose_mul, conjTranspose_duplicationMatrix]
    simp only [Matrix.mul_assoc]
  have hRHS : star (vech Φ₀) ⬝ᵥ (doubleBarQ σrSq αT G Φ a P *ᵥ vech Φ₀) =
      star (A *ᵥ vech Φ₀) ⬝ᵥ (barP σrSq αT P *ᵥ (A *ᵥ vech Φ₀)) := by
    rw [star_mulVec_dotProduct_mulVec_mulVec]
    dsimp [A, doubleBarQ]
    rw [Matrix.conjTranspose_mul, conjTranspose_duplicationMatrix]
    simp only [Matrix.mul_assoc]
  rw [hLHS, hRHS, hEq]

/-- Corollary of `star_dotProduct_barQ_eq_doubleBarQ` for arbitrary half-vectorized vectors
`\boldsymbol{\phi}, \boldsymbol{\phi}_0 \in \mathbb{C}^{L(L+1)/2}`. -/
theorem star_dotProduct_barQ_vecInv_eq_doubleBarQ (σrSq : ℝ) (αT : ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ ϕ₀ : LowerTriIdx L → ℂ) :
    star ϕ ⬝ᵥ (barQ σrSq αT G (vecInv (duplicationMatrix L ℂ *ᵥ ϕ₀)) a P *ᵥ ϕ) =
      star ϕ₀ ⬝ᵥ (doubleBarQ σrSq αT G (vecInv (duplicationMatrix L ℂ *ᵥ ϕ)) a P *ᵥ ϕ₀) := by
  have h := star_dotProduct_barQ_eq_doubleBarQ σrSq αT G
    (isSymm_vecInv_duplicationMatrix_mulVec ϕ) (isSymm_vecInv_duplicationMatrix_mulVec ϕ₀) a P
  simpa only [vech_vecInv_duplicationMatrix_mulVec] using h

/-- Matrix `\bar{\bar{\mathbf{Q}}}_{\mathrm{lit}}` with the duplicated
scalar factor `|\alpha_T|^2 / \sigma_r^2` multiplying `\bar{\mathbf{P}}`. -/
noncomputable def doubleBarQLiteral (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ :=
  ((‖αT‖ ^ 2 / σrSq : ℝ) : ℂ) • doubleBarQ σrSq αT G Φ a P

theorem doubleBarQLiteral_def (σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (Φ : Matrix (Fin L) (Fin L) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) :
    doubleBarQLiteral σrSq αT G Φ a P =
      ((‖αT‖ ^ 2 / σrSq : ℝ) : ℂ) • doubleBarQ σrSq αT G Φ a P := by
  rfl

/-- Counterexample showing that the duplicated `|\alpha_T|^2 / \sigma_r^2` factor in
`doubleBarQLiteral` breaks the identity
`\boldsymbol{\phi}^{\mathrm{H}}\bar{\mathbf{Q}}(\mathbf{\Phi}_0)\boldsymbol{\phi} =
\boldsymbol{\phi}_0^{\mathrm{H}}\bar{\bar{\mathbf{Q}}}(\mathbf{\Phi})\boldsymbol{\phi}_0`
whenever `|\alpha_T|^2 / \sigma_r^2 \neq 1`: on `1 × 1` matrices `G = Φ = Φ₀ = P = 1`, `a = [1]`,
`\sigma_r^2 = 1`, and `\alpha_T = 2`, the LHS is `4` while the literal RHS is `16`. -/
theorem doubleBarQLiteral_counterexample :
    ∃ (G Φ Φ₀ P : Matrix (Fin 1) (Fin 1) ℂ) (a : Fin 1 → ℂ),
      IsBDRISScattering Φ ∧ IsBDRISScattering Φ₀ ∧
      (star (vech Φ) ⬝ᵥ (barQ 1 2 G Φ₀ a P *ᵥ vech Φ)).re = 4 ∧
      (star (vech Φ₀) ⬝ᵥ (doubleBarQLiteral 1 2 G Φ a P *ᵥ vech Φ₀)).re = 16 ∧
      (star (vech Φ) ⬝ᵥ (barQ 1 2 G Φ₀ a P *ᵥ vech Φ)).re ≠
        (star (vech Φ₀) ⬝ᵥ (doubleBarQLiteral 1 2 G Φ a P *ᵥ vech Φ₀)).re := by
  let G : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Φ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let Φ₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let P : Matrix (Fin 1) (Fin 1) ℂ := 1
  let a : Fin 1 → ℂ := fun _ ↦ 1
  have hSymm : Φ.IsSymm := Matrix.isSymm_one
  have hLHS : (star (vech Φ) ⬝ᵥ (barQ 1 2 G Φ₀ a P *ᵥ vech Φ)).re = 4 := by
    rw [← snrRadar_eq_quartic 1 2 G hSymm a P]
    simp [snrRadar_def, radarRespMatrix_def, steeringOuter_def, Matrix.vecMulVec, G, Φ, P, a,
      Matrix.trace, Matrix.mul_apply]
    norm_num
  have hRHS : (star (vech Φ₀) ⬝ᵥ (doubleBarQLiteral 1 2 G Φ a P *ᵥ vech Φ₀)).re = 16 := by
    rw [doubleBarQLiteral, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← star_dotProduct_barQ_eq_doubleBarQ 1 2 G hSymm hSymm a P]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hLHS]
    norm_num
  refine ⟨G, Φ, Φ₀, P, a, ⟨hSymm, by simp [Φ]⟩, ⟨hSymm, by simp [Φ₀]⟩, hLHS, hRHS, ?_⟩
  linarith

/-- Quadratic matrix `\bar{\mathbf{R}}^{(r)} = -\beta \bar{\bar{\mathbf{Q}}}(\mathbf{\Phi}^{(r)})`
for the `\boldsymbol{\phi}_0` subproblem. -/
noncomputable def phi0UpdateR (β σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) (ϕ : LowerTriIdx L → ℂ) :
    Matrix (LowerTriIdx L) (LowerTriIdx L) ℂ :=
  let Φ : Matrix (Fin L) (Fin L) ℂ := vecInv (duplicationMatrix L ℂ *ᵥ ϕ)
  ((-β : ℝ) : ℂ) • doubleBarQ σrSq αT G Φ a P

theorem phi0UpdateR_def (β σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) (ϕ : LowerTriIdx L → ℂ) :
    phi0UpdateR β σrSq αT G a P ϕ =
      ((-β : ℝ) : ℂ) • doubleBarQ σrSq αT G (vecInv (duplicationMatrix L ℂ *ᵥ ϕ)) a P := by
  rfl

/-- The matrix `\bar{\mathbf{R}}^{(r)}` is Hermitian. -/
theorem isHermitian_phi0UpdateR (β σrSq : ℝ) (αT : ℂ) (G : Matrix (Fin L) (Fin N) ℂ)
    (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ) (ϕ : LowerTriIdx L → ℂ) :
    (phi0UpdateR β σrSq αT G a P ϕ).IsHermitian := by
  rw [Matrix.IsHermitian, phi0UpdateR]
  simp [(isHermitian_doubleBarQ σrSq αT G _ a P).eq]

/-- Linear coefficient vector `\bar{\mathbf{c}}^{(r)} = -\rho_0 \boldsymbol{\phi}^{(r)}` for the
`\boldsymbol{\phi}_0` subproblem. -/
noncomputable def phi0UpdateC (ρ₀ : ℝ) (ϕ : LowerTriIdx L → ℂ) : LowerTriIdx L → ℂ :=
  ((-ρ₀ : ℝ) : ℂ) • ϕ

theorem phi0UpdateC_def (ρ₀ : ℝ) (ϕ : LowerTriIdx L → ℂ) :
    phi0UpdateC ρ₀ ϕ = ((-ρ₀ : ℝ) : ℂ) • ϕ := by
  rfl

/-- On the unimodular feasible set `\boldsymbol{\phi}_0 \in \mathbf{\Omega}^{L(L+1)/2}`, the
Lagrangian `lagrangianP2` equals the quadratic objective `phiUpdateObj`
(`\mathrm{Re}(\boldsymbol{\phi}_0^{\mathrm{H}}\bar{\mathbf{R}}^{(r)}\boldsymbol{\phi}_0) +
\mathrm{Re}(\bar{\mathbf{c}}^{(r)\mathrm{H}}\boldsymbol{\phi}_0)`) plus a constant independent of
`\boldsymbol{\phi}_0`. -/
theorem lagrangianP2_eq_phi0UpdateObj_add_const (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ : LowerTriIdx L → ℂ) {ϕ₀ : LowerTriIdx L → ℂ} (hϕ₀ : IsUnimodularVec ϕ₀)
    (ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2 β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      phiUpdateObj (phi0UpdateR β σrSq αT G a P ϕ) (phi0UpdateC ρ₀ ϕ) ϕ₀ +
      (-(1 - β) * (star ϕ ⬝ᵥ (tildeQ σcSq H G P *ᵥ ϕ)).re -
        2 * (1 - β) * (star (qVec σcSq F H G P) ⬝ᵥ ϕ).re +
        (ρ₀ / 2) * ((star ϕ ⬝ᵥ ϕ).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₁ / 2) * vecDistSq ϕ₁ ϕ +
        (ρ₂ / 2) * vecDistSq (vech U) ϕ) := by
  rw [lagrangianP2, vecDistSq_comm ϕ₀ ϕ, vecDistSq_of_isUnimodularVec ϕ hϕ₀,
    surrogateObj_def, star_dotProduct_barQ_vecInv_eq_doubleBarQ,
    phiUpdateObj, phi0UpdateR, phi0UpdateC]
  simp only [Matrix.smul_mulVec, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
    RCLike.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- On the unimodular feasible set `\boldsymbol{\phi}_0 \in \mathbf{\Omega}^{L(L+1)/2}`, the
full-matrix penalty Lagrangian `lagrangianP2FullVec` also equals `phiUpdateObj`
(`\mathrm{Re}(\boldsymbol{\phi}_0^{\mathrm{H}}\bar{\mathbf{R}}^{(r)}\boldsymbol{\phi}_0) +
\mathrm{Re}(\bar{\mathbf{c}}^{(r)\mathrm{H}}\boldsymbol{\phi}_0)`) plus a constant independent of
`\boldsymbol{\phi}_0`. -/
theorem lagrangianP2FullVec_eq_phi0UpdateObj_add_const (β σcSq σrSq ρ₀ ρ₁ ρ₂ : ℝ) (αT : ℂ)
    (F : Matrix (Fin K) (Fin N) ℂ) (H : Matrix (Fin K) (Fin L) ℂ)
    (G : Matrix (Fin L) (Fin N) ℂ) (a : Fin L → ℂ) (P : Matrix (Fin N) (Fin K) ℂ)
    (ϕ : LowerTriIdx L → ℂ) {ϕ₀ : LowerTriIdx L → ℂ} (hϕ₀ : IsUnimodularVec ϕ₀)
    (ϕ₁ : LowerTriIdx L → ℂ) (U : Matrix (Fin L) (Fin L) ℂ) :
    lagrangianP2FullVec β σcSq σrSq ρ₀ ρ₁ ρ₂ αT F H G a P ϕ ϕ₀ ϕ₁ U =
      phiUpdateObj (phi0UpdateR β σrSq αT G a P ϕ) (phi0UpdateC ρ₀ ϕ) ϕ₀ +
      (-(1 - β) * (star ϕ ⬝ᵥ (tildeQ σcSq H G P *ᵥ ϕ)).re -
        2 * (1 - β) * (star (qVec σcSq F H G P) ⬝ᵥ ϕ).re +
        (ρ₀ / 2) * ((star ϕ ⬝ᵥ ϕ).re + (Fintype.card (LowerTriIdx L) : ℝ)) +
        (ρ₁ / 2) * vecDistSq ϕ₁ ϕ +
        (ρ₂ / 2) * vecDistSq U.vec (duplicationMatrix L ℂ *ᵥ ϕ)) := by
  rw [lagrangianP2FullVec, vecDistSq_comm ϕ₀ ϕ, vecDistSq_of_isUnimodularVec ϕ hϕ₀,
    surrogateObj_def, star_dotProduct_barQ_vecInv_eq_doubleBarQ,
    phiUpdateObj, phi0UpdateR, phi0UpdateC]
  simp only [Matrix.smul_mulVec, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
    RCLike.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

end QuadraticUpdates

end Papers.arxiv_2402_14157
