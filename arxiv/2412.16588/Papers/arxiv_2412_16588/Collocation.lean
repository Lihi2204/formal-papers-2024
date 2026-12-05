module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Boumediene Hamzi, Boya Hou,
   Houman Owhadi, Gabriele Santin, Umesh Vaidya, "Kernel Methods for the Approximation of the
   Eigenfunctions of the Koopman Operator", arXiv:2412.16588, https://arxiv.org/abs/2412.16588,
   DOI: https://doi.org/10.1016/j.physd.2025.134662. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2412_16588.Defs

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Papers.arxiv_2412_16588.GaussianRecovery

/-!
# Section 3.2: Solving the Linear PDE from Data

Formalizes Section 3.2 ("Solving the linear PDE from data", `\eqref{optproblem}` and
`\eqref{eq:h_represenation}`) of `main_122024.tex`
(`arXiv:2412.16588`) under standard Lean axioms:

1. **Derivative and PDE collocation functionals (`\eqref{optproblem}`)**: proves via
   Banach--Steinhaus (`banach_steinhaus`) that pointwise differentiability in a complete RKHS
   automatically implies continuity of directional-derivative evaluation functionals, and builds
   the `1 + d + N` continuous linear functionals `evalZeroCLM`, `partialZeroCLM`, `pdeCollocCLM`,
   and `collocFunctionals` over `Fin 1 ⊕ Fin d ⊕ Fin N` together with `collocTarget` and the
   feasibility equivalence `collocFeasible_iff`.
2. **Collocation Gram matrix and cross vector (`\eqref{eq:h_represenation}`)**: defines
   `collocGramMatrix` (`K(\tilde{\phi}, \tilde{\phi})`) and `collocCrossVec` (`K(z, \tilde{\phi})`),
   proves `collocCrossVec_eq_eval_kerFun`, symmetry and positive semidefiniteness
   (`collocGramMatrix_posSemidef`), and strict positive definiteness of
   `K(\tilde{\phi}, \tilde{\phi}) + η I` for `0 < η` (`collocGramMatrix_add_eta_posDef`).
3. **Exact (`η = 0`) and regularized (`η > 0`) representer theorems**: proves unique existence and
   the representer formula `\eqref{eq:h_represenation}` at `η = 0` when `collocGramMatrix.PosDef`
   (`collocExact_existsUnique`, `collocExact_apply`), and defines `collocRegSolution` for `0 < η`
   without assuming `collocGramMatrix.PosDef`, proving `\eqref{eq:h_represenation}`
   (`collocRegSolution_apply`) and unique global minimization of the Tikhonov objective
   (`collocRegSolution_isUniqueMin`).
4. **Concrete smooth RKHS non-vacuity witness (`colloc_nonvacuous_witness`)**: builds the 1D
   cubic polynomial-feature RKHS `CubicPolyRKHS (EuclideanSpace ℝ (Fin 1))` (isometric to
   `EuclideanSpace ℝ (Fin 4)` with feature map `x ↦ !₂[1, x, x^2, x^3]`), proves
   differentiability and continuity of derivative evaluations, and verifies
   `collocGramMatrix.PosDef` and nontrivial exact (`η = 0`) and regularized (`η > 0`) solutions
   for `f(x) = x + x^2`, `λ = 1`, `w = 1`, `z = ![1]`.

## Main declarations

* `Papers.arxiv_2412_16588.continuous_dirDeriv_of_differentiableAt`,
  `Papers.arxiv_2412_16588.dirDerivCLM`,
  `Papers.arxiv_2412_16588.evalZeroCLM`, `Papers.arxiv_2412_16588.partialZeroCLM`,
  `Papers.arxiv_2412_16588.pdeCollocCLM`, `Papers.arxiv_2412_16588.collocFunctionals`,
  `Papers.arxiv_2412_16588.collocTarget`, `Papers.arxiv_2412_16588.collocFeasible_iff`.
* `Papers.arxiv_2412_16588.collocGramMatrix`, `Papers.arxiv_2412_16588.collocCrossVec`,
  `Papers.arxiv_2412_16588.collocCrossVec_eq_eval_kerFun`,
  `Papers.arxiv_2412_16588.collocGramMatrix_posSemidef`,
  `Papers.arxiv_2412_16588.collocGramMatrix_add_eta_posDef`.
* `Papers.arxiv_2412_16588.collocExact_existsUnique`,
  `Papers.arxiv_2412_16588.collocExact_apply`,
  `Papers.arxiv_2412_16588.collocRegObjective`,
  `Papers.arxiv_2412_16588.collocRegSolution`,
  `Papers.arxiv_2412_16588.collocRegSolution_apply`,
  `Papers.arxiv_2412_16588.collocRegSolution_isUniqueMin`.
* `Papers.arxiv_2412_16588.polyFeatureReal`, `Papers.arxiv_2412_16588.CubicPolyRKHS`,
  `Papers.arxiv_2412_16588.cubicPolyReal_continuous_deriv`,
  `Papers.arxiv_2412_16588.cubicPoly1D_differentiable_and_continuous`,
  `Papers.arxiv_2412_16588.colloc_nonvacuous_witness`.

## Source correspondence

* `main_122024.tex` (`arXiv:2412.16588`):
  * §3.2 Optimization problem (`\eqref{optproblem}`), `L544-568`
  * §3.2 Representer formula (`\eqref{eq:h_represenation}`), `L570-585`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16588

open Filter Finset InnerProductSpace Matrix TopologicalSpace
open scoped BigOperators Matrix RealInnerProductSpace Topology

/-! ### 1. Derivative functionals and collocation constraints (`\eqref{optproblem}`) -/

section CollocationFunctionals

private def dirDerivLinearMap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H E ℝ]
    (x v : E) (hdiff : ∀ h : H, DifferentiableAt ℝ (⇑h) x) : H →ₗ[ℝ] ℝ where
  toFun h := fderiv ℝ (⇑h) x v
  map_add' h₁ h₂ := by
    rw [RKHS.coe_add, fderiv_add (hdiff h₁) (hdiff h₂), add_apply]
  map_smul' c h := by
    rw [RKHS.coe_smul, fderiv_const_smul (hdiff h), smul_apply, RingHom.id_apply]

private lemma dirDeriv_tendsto_approx {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H E ℝ]
    (x v : E) (hdiff : ∀ h : H, DifferentiableAt ℝ (⇑h) x) (h : H) :
    let T : ℕ → H →L[ℝ] ℝ := fun n ↦
      ((n : ℝ) + 1) • (RKHS.eval H (x + ((n : ℝ) + 1)⁻¹ • v) - RKHS.eval H x)
    Tendsto (fun n ↦ T n h) atTop (𝓝 (fderiv ℝ (⇑h) x v)) := by
  intro T
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hdiff' : HasFDerivAt (⇑h) (fderiv ℝ (⇑h) x) (x + (0 : ℝ) • v) := by
    simpa using (hdiff h).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ h (x + t • v)) (fderiv ℝ (⇑h) x v) 0 :=
    hdiff'.comp_hasDerivAt 0 hline
  have hslope := hcomp.tendsto_slope_zero_right
  have ht_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity))
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine (hslope.comp ht_tend).congr fun n ↦ ?_
  dsimp [T, Function.comp_def]
  simp only [smul_apply, sub_apply, RKHS.eval_apply, smul_eq_mul, inv_inv, zero_add, zero_smul,
    add_zero]

/-- In any complete real RKHS `H`, if every element `h : H` is differentiable at `x : E`, then
the directional derivative evaluation `h ↦ fderiv ℝ (⇑h) x v` is bounded and continuous on `H`
(by the Banach--Steinhaus uniform boundedness principle). -/
theorem continuous_dirDeriv_of_differentiableAt {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H E ℝ] (x v : E) (hdiff : ∀ h : H, DifferentiableAt ℝ (⇑h) x) :
    Continuous (fun h : H ↦ fderiv ℝ (⇑h) x v) := by
  let T : ℕ → H →L[ℝ] ℝ := fun n ↦
    ((n : ℝ) + 1) • (RKHS.eval H (x + ((n : ℝ) + 1)⁻¹ • v) - RKHS.eval H x)
  have hpt : ∀ h : H, ∃ C : ℝ, ∀ n : ℕ, ‖T n h‖ ≤ C := fun h ↦ by
    have htend : Tendsto (fun n : ℕ ↦ ‖T n h‖) atTop (𝓝 ‖fderiv ℝ (⇑h) x v‖) :=
      (continuous_norm.tendsto _).comp (dirDeriv_tendsto_approx x v hdiff h)
    obtain ⟨C, hC⟩ := htend.bddAbove_range
    exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  have hbound : ∀ h : H, ‖dirDerivLinearMap x v hdiff h‖ ≤ C' * ‖h‖ := fun h ↦ by
    have htend : Tendsto (fun n : ℕ ↦ ‖T n h‖) atTop (𝓝 ‖fderiv ℝ (⇑h) x v‖) :=
      (continuous_norm.tendsto _).comp (dirDeriv_tendsto_approx x v hdiff h)
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm (T n) h).trans
      (mul_le_mul_of_nonneg_right (hC' n) (norm_nonneg h))
  exact ((dirDerivLinearMap x v hdiff).mkContinuous C' hbound).continuous

/-- Directional derivative evaluation `h ↦ fderiv ℝ (⇑h) x v` as a `StrongDual ℝ H` on any
complete RKHS whose elements are differentiable at `x`. -/
def dirDerivCLM {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (x v : E) (hdiff : ∀ h : H, DifferentiableAt ℝ (⇑h) x) : StrongDual ℝ H where
  toLinearMap := dirDerivLinearMap x v hdiff
  cont := continuous_dirDeriv_of_differentiableAt x v hdiff

/-- Unfolding lemma for `dirDerivCLM`. -/
theorem dirDerivCLM_def {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (x v : E) (hdiff : ∀ h : H, DifferentiableAt ℝ (⇑h) x) :
    ⇑(dirDerivCLM x v hdiff) = fun h : H ↦ fderiv ℝ (⇑h) x v := by
  rfl

/-- Evaluation of `dirDerivCLM`. -/
@[simp, grind =]
theorem dirDerivCLM_apply {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (x v : E) (hdiff : ∀ h : H, DifferentiableAt ℝ (⇑h) x) (h : H) :
    dirDerivCLM x v hdiff h = fderiv ℝ (⇑h) x v := by
  rfl

/-- Point-evaluation functional `\tilde{\phi}_1 = \delta_0` at `0 : EuclideanSpace ℝ (Fin d)`
(`\eqref{optproblem}`). -/
def evalZeroCLM {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ] : StrongDual ℝ H :=
  RKHS.eval H 0

/-- Unfolding lemma for `evalZeroCLM`. -/
theorem evalZeroCLM_def {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ] :
    (evalZeroCLM (d := d) (H := H)) = RKHS.eval H 0 := by
  rfl

/-- Evaluation of `evalZeroCLM`. -/
@[simp, grind =]
theorem evalZeroCLM_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ] (h : H) :
    evalZeroCLM (d := d) h = h 0 := by
  rw [evalZeroCLM_def, RKHS.eval_apply]

/-- Coordinate partial derivative functional `\tilde{\phi}_{1+j} = \delta_0 \cdot \partial_{z_j}`
at the origin `0 : EuclideanSpace ℝ (Fin d)` (`\eqref{optproblem}`). -/
def partialZeroCLM {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0) (j : Fin d) : StrongDual ℝ H :=
  dirDerivCLM (0 : EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single j 1) hdiff₀

/-- Unfolding lemma for `partialZeroCLM`. -/
theorem partialZeroCLM_def {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0) (j : Fin d) :
    partialZeroCLM hdiff₀ j =
      dirDerivCLM (0 : EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single j 1) hdiff₀ := by
  rfl

/-- Evaluation of `partialZeroCLM`. -/
@[simp, grind =]
theorem partialZeroCLM_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0) (j : Fin d) (h : H) :
    partialZeroCLM hdiff₀ j h = fderiv ℝ (⇑h) 0 (EuclideanSpace.single j 1) := by
  rw [partialZeroCLM_def, dirDerivCLM_apply]

/-- PDE collocation functional `\tilde{\phi}_{1+d+i}(h) = (D h)(z_i)` at a point `x`
(`\eqref{optproblem}`). -/
def pdeCollocCLM {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hdiff_x : ∀ h : H, DifferentiableAt ℝ (⇑h) x) :
    StrongDual ℝ H :=
  dirDerivCLM x (f x) hdiff_x - lam • RKHS.eval H x

/-- Unfolding lemma for `pdeCollocCLM`. -/
theorem pdeCollocCLM_def {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hdiff_x : ∀ h : H, DifferentiableAt ℝ (⇑h) x) :
    pdeCollocCLM f lam x hdiff_x = dirDerivCLM x (f x) hdiff_x - lam • RKHS.eval H x := by
  rfl

/-- Evaluation of `pdeCollocCLM`. -/
@[simp, grind =]
theorem pdeCollocCLM_apply {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hdiff_x : ∀ h : H, DifferentiableAt ℝ (⇑h) x) (h : H) :
    pdeCollocCLM f lam x hdiff_x h = koopmanDiffOp f lam (⇑h) x := by
  rw [pdeCollocCLM_def]
  simp [koopmanDiffOp_apply]

/-- The bundled `1 + d + N` continuous linear collocation functionals
`Fin 1 ⊕ Fin d ⊕ Fin N → StrongDual ℝ H` (`\eqref{optproblem}`, `L560-566`). -/
def collocFunctionals {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) :
    Fin 1 ⊕ Fin d ⊕ Fin N → StrongDual ℝ H :=
  Sum.elim (fun _ ↦ evalZeroCLM)
    (Sum.elim (partialZeroCLM hdiff₀) fun i ↦ pdeCollocCLM f lam (z i) (hdiff_z i))

/-- Unfolding lemma for `collocFunctionals`. -/
theorem collocFunctionals_def {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) :
    collocFunctionals f lam z hdiff₀ hdiff_z =
      Sum.elim (fun _ ↦ evalZeroCLM)
        (Sum.elim (partialZeroCLM hdiff₀) fun i ↦ pdeCollocCLM f lam (z i) (hdiff_z i)) := by
  rfl

/-- Value of `collocFunctionals` on the `0`-evaluation component `Sum.inl k`. -/
@[simp, grind =]
theorem collocFunctionals_inl {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) (k : Fin 1) :
    collocFunctionals f lam z hdiff₀ hdiff_z (Sum.inl k) = evalZeroCLM := by
  rw [collocFunctionals_def, Sum.elim_inl]

/-- Value of `collocFunctionals` on the partial-derivative component `Sum.inr (Sum.inl j)`. -/
@[simp, grind =]
theorem collocFunctionals_inr_inl {d N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) (j : Fin d) :
    collocFunctionals f lam z hdiff₀ hdiff_z (Sum.inr (Sum.inl j)) = partialZeroCLM hdiff₀ j := by
  rw [collocFunctionals_def, Sum.elim_inr, Sum.elim_inl]

/-- Value of `collocFunctionals` on the PDE collocation component `Sum.inr (Sum.inr i)`. -/
@[simp, grind =]
theorem collocFunctionals_inr_inr {d N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) (i : Fin N) :
    collocFunctionals f lam z hdiff₀ hdiff_z (Sum.inr (Sum.inr i)) =
      pdeCollocCLM f lam (z i) (hdiff_z i) := by
  rw [collocFunctionals_def, Sum.elim_inr, Sum.elim_inr]

/-- Right-hand side vector `Y : Fin 1 ⊕ Fin d ⊕ Fin N → ℝ` (`Y_1 = ... = Y_{d+1} = 0` and
`Y_{1+d+i} = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ`, `L584`). -/
def collocTarget {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    Fin 1 ⊕ Fin d ⊕ Fin N → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) fun i ↦ -⟪w, nonlinearPart f 0 (z i)⟫_ℝ)

/-- Unfolding lemma for `collocTarget`. -/
theorem collocTarget_def {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) :
    collocTarget f w z =
      Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) fun i ↦ -⟪w, nonlinearPart f 0 (z i)⟫_ℝ) := by
  rfl

/-- Value of `collocTarget` on `Sum.inl k`. -/
@[simp, grind =]
theorem collocTarget_inl {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin 1) :
    collocTarget f w z (Sum.inl k) = 0 := by
  rw [collocTarget_def, Sum.elim_inl]

/-- Value of `collocTarget` on `Sum.inr (Sum.inl j)`. -/
@[simp, grind =]
theorem collocTarget_inr_inl {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    collocTarget f w z (Sum.inr (Sum.inl j)) = 0 := by
  rw [collocTarget_def, Sum.elim_inr, Sum.elim_inl]

/-- Value of `collocTarget` on `Sum.inr (Sum.inr i)`. -/
@[simp, grind =]
theorem collocTarget_inr_inr {d N : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d))
    (z : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    collocTarget f w z (Sum.inr (Sum.inr i)) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ := by
  rw [collocTarget_def, Sum.elim_inr, Sum.elim_inr]

/-- Directional derivative along the `j`-th standard basis vector equals the `j`-th coordinate of
`gradient g x`. -/
theorem fderiv_single_eq_gradient_apply {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    fderiv ℝ g x (EuclideanSpace.single j 1) = gradient g x j := by
  rw [← toDual_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin d)) (f := g) (x := x),
    toDual_apply_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

/-- The gradient of `g : EuclideanSpace ℝ (Fin d) → ℝ` vanishes at `x` if and only if all `d`
coordinate directional derivatives `fderiv ℝ g x (EuclideanSpace.single j 1)` vanish. -/
theorem gradient_eq_zero_iff_fderiv_single {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient g x = 0 ↔ ∀ j : Fin d, fderiv ℝ g x (EuclideanSpace.single j 1) = 0 := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [fderiv_single_eq_gradient_apply, PiLp.zero_apply]

/-- Feasibility equivalence for `\eqref{optproblem}`: `h : H` satisfies
`∀ a, collocFunctionals ... a h = collocTarget ... a` if and only if `h 0 = 0`,
`gradient (⇑h) 0 = 0`, and `koopmanDiffOp f lam (⇑h) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ`
for all `i`. -/
theorem collocFeasible_iff {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) (h : H) :
    (∀ a, collocFunctionals f lam z hdiff₀ hdiff_z a h = collocTarget f w z a) ↔
      h 0 = 0 ∧ gradient (⇑h) 0 = 0 ∧
        ∀ i, koopmanDiffOp f lam (⇑h) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ := by
  rw [Sum.forall, Sum.forall, Fin.forall_fin_one]
  simp only [collocFunctionals_inl, evalZeroCLM_apply, collocTarget_inl,
    collocFunctionals_inr_inl, partialZeroCLM_apply, collocTarget_inr_inl,
    collocFunctionals_inr_inr, pdeCollocCLM_apply, collocTarget_inr_inr,
    gradient_eq_zero_iff_fderiv_single]

end CollocationFunctionals

/-! ### 2. Collocation Gram matrix, cross vector, and positivity (`\eqref{eq:h_represenation}`) -/

section GramAndCrossVec

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]

/-- Collocation Gram matrix `K(\tilde{\phi}, \tilde{\phi})` with `(a, b)`-entry equal to the
RKHS inner product `⟪(toDual ℝ H).symm (Φ a), (toDual ℝ H).symm (Φ b)⟫_ℝ`
(`\eqref{eq:h_represenation}`, `L582`). -/
def collocGramMatrix
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) :
    Matrix (Fin 1 ⊕ Fin d ⊕ Fin N) (Fin 1 ⊕ Fin d ⊕ Fin N) ℝ :=
  let Φ := collocFunctionals f lam z hdiff₀ hdiff_z
  Matrix.of fun a b ↦ ⟪(toDual ℝ H).symm (Φ a), (toDual ℝ H).symm (Φ b)⟫_ℝ

/-- Unfolding lemma for `collocGramMatrix`. -/
theorem collocGramMatrix_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) :
    collocGramMatrix f lam z hdiff₀ hdiff_z =
      Matrix.of fun a b ↦
        ⟪(toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a),
         (toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z b)⟫_ℝ := by
  rfl

/-- Entrywise evaluation of `collocGramMatrix`. -/
@[simp, grind =]
theorem collocGramMatrix_apply
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (a b : Fin 1 ⊕ Fin d ⊕ Fin N) :
    collocGramMatrix f lam z hdiff₀ hdiff_z a b =
      ⟪(toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a),
       (toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z b)⟫_ℝ := by
  rw [collocGramMatrix_def, Matrix.of_apply]

/-- Collocation Gram matrix entry in dual-pairing form
`K(\tilde{\phi}_a, \tilde{\phi}_b) = \tilde{\phi}_a((toDual ℝ H).symm (\tilde{\phi}_b))`. -/
theorem collocGramMatrix_eq_pairing
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (a b : Fin 1 ⊕ Fin d ⊕ Fin N) :
    collocGramMatrix f lam z hdiff₀ hdiff_z a b =
      collocFunctionals f lam z hdiff₀ hdiff_z a
        ((toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z b)) := by
  rw [collocGramMatrix_apply, toDual_symm_apply]

/-- Symmetry of `collocGramMatrix`. -/
theorem collocGramMatrix_isSymm
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) :
    (collocGramMatrix f lam z hdiff₀ hdiff_z).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, collocGramMatrix_apply, collocGramMatrix_apply, real_inner_comm]

/-- Cross-evaluation vector `K(zEval, \tilde{\phi})` whose `a`-th entry is the evaluation at
`zEval` of the Riesz representer of `collocFunctionals ... a` (`\eqref{eq:h_represenation}`,
`L577-578`). -/
def collocCrossVec
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (zEval : EuclideanSpace ℝ (Fin d)) :
    Fin 1 ⊕ Fin d ⊕ Fin N → ℝ :=
  fun a ↦ ((toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a)) zEval

/-- Unfolding lemma for `collocCrossVec`. -/
theorem collocCrossVec_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (zEval : EuclideanSpace ℝ (Fin d)) :
    collocCrossVec f lam z hdiff₀ hdiff_z zEval =
      fun a ↦ ((toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a)) zEval := by
  rfl

/-- Coordinatewise evaluation of `collocCrossVec`. -/
@[simp, grind =]
theorem collocCrossVec_apply
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (zEval : EuclideanSpace ℝ (Fin d)) (a : Fin 1 ⊕ Fin d ⊕ Fin N) :
    collocCrossVec f lam z hdiff₀ hdiff_z zEval a =
      ((toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a)) zEval := by
  rw [collocCrossVec_def]

/-- Identification `K(zEval, \tilde{\phi})_a = \tilde{\phi}_a(K(zEval, \cdot))` matching `L577`. -/
theorem collocCrossVec_eq_eval_kerFun
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (zEval : EuclideanSpace ℝ (Fin d)) (a : Fin 1 ⊕ Fin d ⊕ Fin N) :
    collocCrossVec f lam z hdiff₀ hdiff_z zEval a =
      collocFunctionals f lam z hdiff₀ hdiff_z a (RKHS.kerFun H zEval 1) := by
  rw [collocCrossVec_apply, ← toDual_symm_apply]
  have h1 : ((toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a)) zEval =
      ⟪(toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a),
        RKHS.kerFun H zEval 1⟫_ℝ := by
    rw [RKHS.inner_kerFun]
    simp
  exact h1

/-- Positive semidefiniteness of `collocGramMatrix`. -/
theorem collocGramMatrix_posSemidef
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i)) :
    (collocGramMatrix f lam z hdiff₀ hdiff_z).PosSemidef := by
  let Φ := collocFunctionals f lam z hdiff₀ hdiff_z
  let v : Fin 1 ⊕ Fin d ⊕ Fin N → H := fun a ↦ (toDual ℝ H).symm (Φ a)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨collocGramMatrix_isSymm f lam z hdiff₀ hdiff_z, fun α ↦ ?_⟩
  have hsq : star α ⬝ᵥ collocGramMatrix f lam z hdiff₀ hdiff_z *ᵥ α =
      ‖∑ a, α a • v a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [dotProduct, Matrix.mulVec, star_trivial, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [collocGramMatrix_apply]
    dsimp [v, Φ]
    ring
  rw [hsq]
  exact sq_nonneg _

/-- Strict positive definiteness of `collocGramMatrix + η • 1` for every `0 < η`, without
requiring `collocGramMatrix` itself to be positive definite
(`\eqref{eq:h_represenation}`, `L584`). -/
theorem collocGramMatrix_add_eta_posDef
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    {η : ℝ} (hη : 0 < η) :
    (collocGramMatrix f lam z hdiff₀ hdiff_z + η • (1 : Matrix _ _ ℝ)).PosDef := by
  have hpsd := collocGramMatrix_posSemidef f lam z hdiff₀ hdiff_z
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all η)), fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have h1 : 0 ≤ star x ⬝ᵥ collocGramMatrix f lam z hdiff₀ hdiff_z *ᵥ x :=
    hpsd.dotProduct_mulVec_nonneg x
  have h2 : 0 < star x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hsum : 0 < ∑ j, x j * x j :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simpa [dotProduct, star_trivial] using hsum
  nlinarith

end GramAndCrossVec

/-! ### 3. Exact (`η = 0`) and regularized (`η > 0`) representer theorems -/

section ExactAndRegularizedRepresenter

variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]

private lemma sum_mul_symm_dotProduct_colloc {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (c y : ι → ℝ) :
    ∑ i, ∑ j, (y i * A i j) * c j = c ⬝ᵥ (A *ᵥ y) := by
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hA.apply j i]
  ring

/-- **Exact (`η = 0`) minimum-norm existence and uniqueness (`\eqref{optproblem}`)**: when the
collocation Gram matrix `collocGramMatrix` is positive definite, there exists a unique element
`hStar : H` minimizing `‖h‖` subject to the origin, gradient, and PDE collocation constraints. -/
theorem collocExact_existsUnique
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (hG : (collocGramMatrix f lam z hdiff₀ hdiff_z).PosDef) :
    ∃! hStar : H,
      (hStar 0 = 0 ∧ gradient (⇑hStar) 0 = 0 ∧
        ∀ i, koopmanDiffOp f lam (⇑hStar) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ) ∧
      ∀ h : H,
        (h 0 = 0 ∧ gradient (⇑h) 0 = 0 ∧
          ∀ i, koopmanDiffOp f lam (⇑h) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ) →
        ‖hStar‖ ≤ ‖h‖ := by
  let Φ := collocFunctionals f lam z hdiff₀ hdiff_z
  let Y := collocTarget f w z
  have hΦ : (Matrix.of fun a b ↦
      ⟪(toDual ℝ H).symm (Φ a), (toDual ℝ H).symm (Φ b)⟫_ℝ).PosDef := by
    simpa only [Φ, ← collocGramMatrix_def] using hG
  have huniq := existsUnique_minNorm_of_linearFunctionals Φ Y hΦ
  simpa only [Φ, Y, collocFeasible_iff] using huniq

/-- **Exact (`η = 0`) representer formula (`\eqref{eq:h_represenation}`)**: any feasible
minimum-norm solution `hStar : H` of `\eqref{optproblem}` satisfies
`hStar zEval = K(zEval, \tilde{\phi}) ⬝ᵥ (K(\tilde{\phi}, \tilde{\phi})⁻¹ *ᵥ Y)`. -/
theorem collocExact_apply
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (hG : (collocGramMatrix f lam z hdiff₀ hdiff_z).PosDef)
    {hStar : H}
    (hfeas : hStar 0 = 0 ∧ gradient (⇑hStar) 0 = 0 ∧
      ∀ i, koopmanDiffOp f lam (⇑hStar) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ)
    (hmin : ∀ h : H,
      (h 0 = 0 ∧ gradient (⇑h) 0 = 0 ∧
        ∀ i, koopmanDiffOp f lam (⇑h) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ) →
      ‖hStar‖ ≤ ‖h‖)
    (zEval : EuclideanSpace ℝ (Fin d)) :
    hStar zEval =
      collocCrossVec f lam z hdiff₀ hdiff_z zEval ⬝ᵥ
        ((collocGramMatrix f lam z hdiff₀ hdiff_z)⁻¹ *ᵥ collocTarget f w z) := by
  let Φ := collocFunctionals f lam z hdiff₀ hdiff_z
  let Y := collocTarget f w z
  have hΦ : (Matrix.of fun a b ↦
      ⟪(toDual ℝ H).symm (Φ a), (toDual ℝ H).symm (Φ b)⟫_ℝ).PosDef := by
    simpa only [Φ, ← collocGramMatrix_def] using hG
  have hfeas' : ∀ a, Φ a hStar = Y a :=
    (collocFeasible_iff f lam w z hdiff₀ hdiff_z hStar).mpr hfeas
  have hmin' : ∀ h : H, (∀ a, Φ a h = Y a) → ‖hStar‖ ≤ ‖h‖ := fun h hh ↦
    hmin h ((collocFeasible_iff f lam w z hdiff₀ hdiff_z h).mp hh)
  have heq := eq_minNorm_of_linearFunctionals Φ Y hΦ hfeas' hmin'
  dsimp only [Φ, Y] at heq
  rw [← collocGramMatrix_def] at heq
  rw [heq, ← RKHS.eval_apply zEval]
  simp only [map_sum, map_smul, smul_eq_mul, RKHS.eval_apply]
  exact sum_mul_symm_dotProduct_colloc hG.inv.isHermitian
    (collocCrossVec f lam z hdiff₀ hdiff_z zEval) (collocTarget f w z)

/-- Tikhonov-regularized collocation objective
`∑ a, (Φ_a h - Y_a)^2 + η * ‖h‖^2` associated with `\eqref{optproblem}` and
`\eqref{eq:h_represenation}` for `η > 0`. -/
def collocRegObjective
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (η : ℝ) (h : H) : ℝ :=
  ∑ a, (collocFunctionals f lam z hdiff₀ hdiff_z a h - collocTarget f w z a) ^ 2 +
    η * ‖h‖ ^ 2

/-- Unfolding lemma for `collocRegObjective`. -/
theorem collocRegObjective_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (η : ℝ) :
    collocRegObjective f lam w z hdiff₀ hdiff_z η = fun h : H ↦
      ∑ a, (collocFunctionals f lam z hdiff₀ hdiff_z a h - collocTarget f w z a) ^ 2 +
        η * ‖h‖ ^ 2 := by
  rfl

/-- Evaluation of `collocRegObjective`. -/
@[simp, grind =]
theorem collocRegObjective_apply
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (η : ℝ) (h : H) :
    collocRegObjective f lam w z hdiff₀ hdiff_z η h =
      ∑ a, (collocFunctionals f lam z hdiff₀ hdiff_z a h - collocTarget f w z a) ^ 2 +
        η * ‖h‖ ^ 2 := by
  rfl

/-- Explicit regularized collocation representer `h^*_reg = ∑ a, α_a • v_a` where
`α = (K(\tilde{\phi}, \tilde{\phi}) + η I)⁻¹ Y` (`\eqref{eq:h_represenation}`). -/
def collocRegSolution
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (η : ℝ) : H :=
  let Φ := collocFunctionals f lam z hdiff₀ hdiff_z
  let G := collocGramMatrix f lam z hdiff₀ hdiff_z
  let Y := collocTarget f w z
  let α := (G + η • (1 : Matrix _ _ ℝ))⁻¹ *ᵥ Y
  ∑ a, α a • (toDual ℝ H).symm (Φ a)

/-- Unfolding lemma for `collocRegSolution`. -/
theorem collocRegSolution_def
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (η : ℝ) :
    collocRegSolution f lam w z hdiff₀ hdiff_z η =
      ∑ a, ((collocGramMatrix f lam z hdiff₀ hdiff_z + η • (1 : Matrix _ _ ℝ))⁻¹ *ᵥ
        collocTarget f w z) a •
        (toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a) := by
  rfl

/-- **Regularized representer formula (`\eqref{eq:h_represenation}`)**: for any `η : ℝ`,
evaluating `collocRegSolution` at `zEval` yields
`K(zEval, \tilde{\phi}) ⬝ᵥ ((K(\tilde{\phi}, \tilde{\phi}) + η I)⁻¹ *ᵥ Y)`. -/
theorem collocRegSolution_apply
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    (η : ℝ) (zEval : EuclideanSpace ℝ (Fin d)) :
    collocRegSolution f lam w z hdiff₀ hdiff_z η zEval =
      collocCrossVec f lam z hdiff₀ hdiff_z zEval ⬝ᵥ
        ((collocGramMatrix f lam z hdiff₀ hdiff_z + η • (1 : Matrix _ _ ℝ))⁻¹ *ᵥ
          collocTarget f w z) := by
  rw [collocRegSolution_def, ← RKHS.eval_apply zEval]
  simp only [map_sum, map_smul, smul_eq_mul, RKHS.eval_apply, ← collocCrossVec_apply,
    dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

private lemma hilbertTikhonov_eq_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : ι → StrongDual ℝ H) (Y : ι → ℝ) {η : ℝ} (hM :
      ((Matrix.of fun a b ↦ ⟪(toDual ℝ H).symm (Φ a), (toDual ℝ H).symm (Φ b)⟫_ℝ) +
        η • (1 : Matrix ι ι ℝ)).PosDef) (h hStar : H)
    (hhStar : hStar = ∑ a, (((Matrix.of fun i j ↦
      ⟪(toDual ℝ H).symm (Φ i), (toDual ℝ H).symm (Φ j)⟫_ℝ) +
      η • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ Y) a • (toDual ℝ H).symm (Φ a)) :
    (∑ a, (Φ a h - Y a) ^ 2 + η * ‖h‖ ^ 2) =
      (∑ a, (Φ a hStar - Y a) ^ 2 + η * ‖hStar‖ ^ 2) +
        (∑ a, (Φ a (h - hStar)) ^ 2 + η * ‖h - hStar‖ ^ 2) := by
  let v : ι → H := fun a ↦ (toDual ℝ H).symm (Φ a)
  let G : Matrix ι ι ℝ := Matrix.of fun a b ↦ ⟪v a, v b⟫_ℝ
  let α : ι → ℝ := (G + η • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ Y
  have hhStar' : hStar = ∑ a, α a • v a := hhStar
  have hdet : IsUnit (G + η • (1 : Matrix ι ι ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hnormal : (G + η • (1 : Matrix ι ι ℝ)) *ᵥ α = Y := by
    dsimp [α]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hres : ∀ a, Φ a hStar - Y a = -(η * α a) := fun a ↦ by
    have hΦ : Φ a hStar = (G *ᵥ α) a := by
      rw [← toDual_symm_apply, hhStar']
      change ⟪v a, ∑ b, α b • v b⟫_ℝ = ∑ b, G a b * α b
      simp only [inner_sum, real_inner_smul_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp [G]
      ring
    have hrow := congrFun hnormal a
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, ← hΦ] at hrow
    linarith
  set δ : H := h - hStar
  have hh : h = hStar + δ := by simp [δ]
  have hinner : ⟪hStar, δ⟫_ℝ = ∑ a, α a * Φ a δ := by
    rw [hhStar']
    simp only [v, sum_inner, real_inner_smul_left, toDual_symm_apply]
  have hnorm : ‖h‖ ^ 2 = ‖hStar‖ ^ 2 + 2 * ⟪hStar, δ⟫_ℝ + ‖δ‖ ^ 2 := by
    rw [hh]
    exact norm_add_sq_real hStar δ
  have hfit : ∑ a, (Φ a h - Y a) ^ 2 =
      ∑ a, (Φ a hStar - Y a) ^ 2 + 2 * ∑ a, (Φ a hStar - Y a) * Φ a δ +
        ∑ a, (Φ a δ) ^ 2 := by
    have hterm : ∀ a, (Φ a h - Y a) ^ 2 =
        (Φ a hStar - Y a) ^ 2 + 2 * ((Φ a hStar - Y a) * Φ a δ) + (Φ a δ) ^ 2 := fun a ↦ by
      have hlin : Φ a h - Y a = (Φ a hStar - Y a) + Φ a δ := by
        rw [hh, map_add]
        ring
      rw [hlin]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross : 2 * ∑ a, (Φ a hStar - Y a) * Φ a δ + η * (2 * ⟪hStar, δ⟫_ℝ) = 0 := by
    simp_rw [hres, hinner, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    ring
  rw [hfit, hnorm]
  linarith

/-- Exact quadratic-excess identity for `collocRegObjective` around `collocRegSolution` when
`0 < η`. -/
theorem collocRegObjective_eq_add
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    {η : ℝ} (hη : 0 < η) (h : H) :
    let hStar := collocRegSolution f lam w z hdiff₀ hdiff_z η
    collocRegObjective f lam w z hdiff₀ hdiff_z η h =
      collocRegObjective f lam w z hdiff₀ hdiff_z η hStar +
        ∑ a, (collocFunctionals f lam z hdiff₀ hdiff_z a (h - hStar)) ^ 2 +
        η * ‖h - hStar‖ ^ 2 := by
  intro hStar
  have hM := collocGramMatrix_add_eta_posDef f lam z hdiff₀ hdiff_z hη
  rw [collocGramMatrix_def] at hM
  have hhStar : hStar = ∑ a, (((Matrix.of fun i j ↦
      ⟪(toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z i),
       (toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z j)⟫_ℝ) +
      η • (1 : Matrix _ _ ℝ))⁻¹ *ᵥ collocTarget f w z) a •
      (toDual ℝ H).symm (collocFunctionals f lam z hdiff₀ hdiff_z a) := by
    dsimp only [hStar]
    rw [collocRegSolution_def, collocGramMatrix_def]
  simp only [collocRegObjective_apply]
  linarith [hilbertTikhonov_eq_add (collocFunctionals f lam z hdiff₀ hdiff_z)
    (collocTarget f w z) hM h hStar hhStar]

/-- **Unique global Tikhonov minimizer (`\eqref{eq:h_represenation}`)**: for every `0 < η` (without
assuming `collocGramMatrix.PosDef`), `collocRegSolution` is the unique global minimizer of
`collocRegObjective` over `H`. -/
theorem collocRegSolution_isUniqueMin
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (hdiff₀ : ∀ h : H, DifferentiableAt ℝ (⇑h) 0)
    (hdiff_z : ∀ i : Fin N, ∀ h : H, DifferentiableAt ℝ (⇑h) (z i))
    {η : ℝ} (hη : 0 < η) :
    let hStar := collocRegSolution f lam w z hdiff₀ hdiff_z η
    (∀ h : H,
      collocRegObjective f lam w z hdiff₀ hdiff_z η hStar ≤
        collocRegObjective f lam w z hdiff₀ hdiff_z η h) ∧
      ∀ h : H,
        (∀ g : H,
          collocRegObjective f lam w z hdiff₀ hdiff_z η h ≤
            collocRegObjective f lam w z hdiff₀ hdiff_z η g) →
        h = hStar := by
  intro hStar
  refine ⟨fun h ↦ ?_, fun h hh ↦ ?_⟩
  · have hid := collocRegObjective_eq_add f lam w z hdiff₀ hdiff_z hη h
    have hsum : 0 ≤ ∑ a, (collocFunctionals f lam z hdiff₀ hdiff_z a (h - hStar)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm : 0 ≤ η * ‖h - hStar‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
    linarith
  · have hle : collocRegObjective f lam w z hdiff₀ hdiff_z η h ≤
        collocRegObjective f lam w z hdiff₀ hdiff_z η hStar := hh hStar
    have hid := collocRegObjective_eq_add f lam w z hdiff₀ hdiff_z hη h
    have hsum : 0 ≤ ∑ a, (collocFunctionals f lam z hdiff₀ hdiff_z a (h - hStar)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_le : η * ‖h - hStar‖ ^ 2 ≤ 0 := by linarith
    have hsq_le : ‖h - hStar‖ ^ 2 ≤ 0 :=
      le_of_mul_le_mul_left (by simpa only [mul_zero] using hnorm_le) hη
    have hzero : ‖h - hStar‖ = 0 := by
      nlinarith [sq_nonneg ‖h - hStar‖, norm_nonneg (h - hStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end ExactAndRegularizedRepresenter

/-! ### 4. Concrete smooth 1D polynomial-feature RKHS witness -/

section ConcreteWitness

/-- Cubic polynomial feature map `x ↦ !₂[1, x, x^2, x^3]` into `EuclideanSpace ℝ (Fin 4)`. -/
def polyFeatureReal (x : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, x, x ^ 2, x ^ 3]

private lemma inner_polyFeatureReal (c : EuclideanSpace ℝ (Fin 4)) (x : ℝ) :
    ⟪polyFeatureReal x, c⟫_ℝ = c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * x ^ 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [polyFeatureReal, RCLike.inner_apply, mul_comm]

/-- Hilbert space of cubic polynomials `c₀ + c₁ x + c₂ x^2 + c₃ x^3` with `ℓ²` coefficient
norm, indexed by domain type `X` (`ℝ` or `EuclideanSpace ℝ (Fin 1)`). -/
@[ext]
structure CubicPolyRKHS (X : Type*) where
  /-- Coefficient vector `(c₀, c₁, c₂, c₃)` in `EuclideanSpace ℝ (Fin 4)`. -/
  coeffs : EuclideanSpace ℝ (Fin 4)

instance (X : Type*) : NormedAddCommGroup (CubicPolyRKHS X) where
  zero := ⟨0⟩
  add a b := ⟨a.coeffs + b.coeffs⟩
  neg a := ⟨-a.coeffs⟩
  sub a b := ⟨a.coeffs - b.coeffs⟩
  nsmul n a := ⟨n • a.coeffs⟩
  zsmul n a := ⟨n • a.coeffs⟩
  norm a := ‖a.coeffs‖
  dist a b := dist a.coeffs b.coeffs
  edist a b := edist a.coeffs b.coeffs
  add_assoc a b c := by ext1; exact add_assoc _ _ _
  zero_add a := by ext1; exact zero_add _
  add_zero a := by ext1; exact add_zero _
  nsmul_zero a := by ext1; exact zero_nsmul _
  nsmul_succ n a := by ext1; exact succ_nsmul _ _
  sub_eq_add_neg a b := by ext1; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext1; exact zero_zsmul _
  zsmul_succ' n a := by ext1; exact SubNegMonoid.zsmul_succ' n a.coeffs
  zsmul_neg' n a := by ext1; exact SubNegMonoid.zsmul_neg' n a.coeffs
  neg_add_cancel a := by ext1; exact neg_add_cancel _
  add_comm a b := by ext1; exact add_comm _ _
  dist_self a := dist_self _
  dist_comm a b := dist_comm _ _
  dist_triangle a b c := dist_triangle _ _ _
  edist_dist a b := edist_dist _ _
  eq_of_dist_eq_zero h := by ext1; exact eq_of_dist_eq_zero h
  dist_eq a b := dist_eq_norm_neg_add a.coeffs b.coeffs

instance (X : Type*) : InnerProductSpace ℝ (CubicPolyRKHS X) where
  smul c a := ⟨c • a.coeffs⟩
  inner a b := ⟪a.coeffs, b.coeffs⟫_ℝ
  one_smul a := by ext1; exact one_smul _ _
  mul_smul c₁ c₂ a := by ext1; exact mul_smul _ _ _
  smul_zero c := by ext1; exact smul_zero _
  smul_add c a b := by ext1; exact smul_add _ _ _
  add_smul c₁ c₂ a := by ext1; exact add_smul _ _ _
  zero_smul a := by ext1; exact zero_smul _ _
  norm_smul_le c a := by
    change ‖c • a.coeffs‖ ≤ ‖c‖ * ‖a.coeffs‖
    exact (norm_smul c a.coeffs).le
  norm_sq_eq_re_inner a := by
    change ‖a.coeffs‖ ^ 2 = RCLike.re ⟪a.coeffs, a.coeffs⟫_ℝ
    exact norm_sq_eq_re_inner a.coeffs
  conj_inner_symm a b := inner_conj_symm a.coeffs b.coeffs
  add_left a b c := inner_add_left a.coeffs b.coeffs c.coeffs
  smul_left a b c := inner_smul_left a.coeffs b.coeffs c

@[simp]
theorem CubicPolyRKHS.coeffs_zero (X : Type*) : (0 : CubicPolyRKHS X).coeffs = 0 := by rfl

@[simp]
theorem CubicPolyRKHS.coeffs_add {X : Type*} (a b : CubicPolyRKHS X) :
    (a + b).coeffs = a.coeffs + b.coeffs := by rfl

@[simp]
theorem CubicPolyRKHS.coeffs_neg {X : Type*} (a : CubicPolyRKHS X) :
    (-a).coeffs = -a.coeffs := by rfl

@[simp]
theorem CubicPolyRKHS.coeffs_sub {X : Type*} (a b : CubicPolyRKHS X) :
    (a - b).coeffs = a.coeffs - b.coeffs := by rfl

@[simp]
theorem CubicPolyRKHS.coeffs_smul {X : Type*} (c : ℝ) (a : CubicPolyRKHS X) :
    (c • a).coeffs = c • a.coeffs := by rfl

/-- Linear equivalence identifying `CubicPolyRKHS X` with `EuclideanSpace ℝ (Fin 4)`. -/
def cubicPolyLinearEquiv (X : Type*) :
    CubicPolyRKHS X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := CubicPolyRKHS.coeffs
  invFun := CubicPolyRKHS.mk
  left_inv h := by cases h; rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

instance (X : Type*) : FiniteDimensional ℝ (CubicPolyRKHS X) :=
  (cubicPolyLinearEquiv X).symm.finiteDimensional

instance (X : Type*) : CompleteSpace (CubicPolyRKHS X) :=
  FiniteDimensional.completeSpace ℝ (CubicPolyRKHS X)

private lemma cubicPoly_coeffs_eq_of_poly_eq {c₁ c₂ : EuclideanSpace ℝ (Fin 4)}
    (hpt : ∀ x : ℝ, c₁ 0 + c₁ 1 * x + c₁ 2 * x ^ 2 + c₁ 3 * x ^ 3 =
      c₂ 0 + c₂ 1 * x + c₂ 2 * x ^ 2 + c₂ 3 * x ^ 3) :
    c₁ = c₂ := by
  have h0 := hpt 0
  have h1 := hpt 1
  have hm1 := hpt (-1)
  have h2 := hpt 2
  norm_num at h0 h1 hm1 h2
  ext i
  fin_cases i
  · exact h0
  · change c₁ 1 = c₂ 1; linarith
  · change c₁ 2 = c₂ 2; linarith
  · change c₁ 3 = c₂ 3; linarith

/-- Continuous linear map projecting `CubicPolyRKHS X` onto its coefficient vector. -/
def cubicPolyToEuclideanCLM (X : Type*) :
    CubicPolyRKHS X →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (cubicPolyLinearEquiv X).toLinearMap.mkContinuous 1 fun h ↦ by
    change ‖h.coeffs‖ ≤ 1 * ‖h.coeffs‖
    rw [one_mul]

/-- Concrete 1D polynomial-feature `RKHS ℝ (CubicPolyRKHS ℝ) ℝ ℝ` with feature map
`x ↦ !₂[1, x, x^2, x^3]`. -/
instance instRKHSCubicPolyReal : RKHS ℝ (CubicPolyRKHS ℝ) ℝ ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    (innerSL ℝ (polyFeatureReal x)).comp (cubicPolyToEuclideanCLM ℝ)
  coeCLM_injective h₁ h₂ heq := by
    ext1
    refine cubicPoly_coeffs_eq_of_poly_eq fun x ↦ ?_
    have hx := congrFun heq x
    change (innerSL ℝ (polyFeatureReal x)) (cubicPolyToEuclideanCLM ℝ h₁) =
      (innerSL ℝ (polyFeatureReal x)) (cubicPolyToEuclideanCLM ℝ h₂) at hx
    simpa [cubicPolyToEuclideanCLM, cubicPolyLinearEquiv, innerSL_apply_apply,
      inner_polyFeatureReal] using hx

/-- Pointwise evaluation under `instRKHSCubicPolyReal`. -/
@[simp, grind =]
theorem cubicPolyReal_apply (h : CubicPolyRKHS ℝ) (x : ℝ) :
    h x = h.coeffs 0 + h.coeffs 1 * x + h.coeffs 2 * x ^ 2 + h.coeffs 3 * x ^ 3 := by
  change (innerSL ℝ (polyFeatureReal x)) (cubicPolyToEuclideanCLM ℝ h) = _
  simpa [cubicPolyToEuclideanCLM, cubicPolyLinearEquiv, innerSL_apply_apply] using
    inner_polyFeatureReal h.coeffs x

/-- Every element of `CubicPolyRKHS ℝ` is differentiable everywhere on `ℝ`. -/
theorem cubicPolyReal_differentiable (h : CubicPolyRKHS ℝ) : Differentiable ℝ (⇑h) := by
  have hfun : (⇑h : ℝ → ℝ) = fun x ↦
      h.coeffs 0 + h.coeffs 1 * x + h.coeffs 2 * x ^ 2 + h.coeffs 3 * x ^ 3 :=
    funext (cubicPolyReal_apply h)
  rw [hfun]
  fun_prop

/-- Derivative evaluations `h ↦ deriv (⇑h) x` and `h ↦ fderiv ℝ (⇑h) x 1` are continuous on
`CubicPolyRKHS ℝ`. -/
theorem cubicPolyReal_continuous_deriv (x : ℝ) :
    Continuous (fun h : CubicPolyRKHS ℝ ↦ deriv (⇑h) x) ∧
      Continuous (fun h : CubicPolyRKHS ℝ ↦ fderiv ℝ (⇑h) x 1) := by
  have hcont1 : Continuous (fun h : CubicPolyRKHS ℝ ↦ fderiv ℝ (⇑h) x 1) :=
    continuous_dirDeriv_of_differentiableAt x 1 fun h ↦ cubicPolyReal_differentiable h x
  have hderiv : (fun h : CubicPolyRKHS ℝ ↦ deriv (⇑h) x) =
      fun h : CubicPolyRKHS ℝ ↦ fderiv ℝ (⇑h) x 1 := by
    ext h
    rw [fderiv_eq_smul_deriv, one_smul]
  exact ⟨hderiv ▸ hcont1, hcont1⟩

/-- Concrete 1D polynomial-feature `RKHS ℝ (CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)))
(EuclideanSpace ℝ (Fin 1)) ℝ` lifting `polyFeatureReal` via `v ↦ v 0`. -/
instance instRKHSCubicPoly1D :
    RKHS ℝ (CubicPolyRKHS (EuclideanSpace ℝ (Fin 1))) (EuclideanSpace ℝ (Fin 1)) ℝ where
  coeCLM := ContinuousLinearMap.pi fun v ↦
    (innerSL ℝ (polyFeatureReal (v 0))).comp (cubicPolyToEuclideanCLM (EuclideanSpace ℝ (Fin 1)))
  coeCLM_injective h₁ h₂ heq := by
    ext1
    refine cubicPoly_coeffs_eq_of_poly_eq fun x ↦ ?_
    have hx := congrFun heq (WithLp.toLp 2 ![x])
    change (innerSL ℝ (polyFeatureReal ((WithLp.toLp 2 ![x]) 0)))
        (cubicPolyToEuclideanCLM (EuclideanSpace ℝ (Fin 1)) h₁) =
      (innerSL ℝ (polyFeatureReal ((WithLp.toLp 2 ![x]) 0)))
        (cubicPolyToEuclideanCLM (EuclideanSpace ℝ (Fin 1)) h₂) at hx
    simpa [cubicPolyToEuclideanCLM, cubicPolyLinearEquiv, innerSL_apply_apply,
      inner_polyFeatureReal, WithLp.ofLp_toLp, Matrix.cons_val_zero] using hx

/-- Pointwise evaluation under `instRKHSCubicPoly1D`. -/
@[simp, grind =]
theorem cubicPoly1D_apply (h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)))
    (v : EuclideanSpace ℝ (Fin 1)) :
    h v = h.coeffs 0 + h.coeffs 1 * v 0 + h.coeffs 2 * (v 0) ^ 2 + h.coeffs 3 * (v 0) ^ 3 := by
  change (innerSL ℝ (polyFeatureReal (v 0)))
    (cubicPolyToEuclideanCLM (EuclideanSpace ℝ (Fin 1)) h) = _
  simpa [cubicPolyToEuclideanCLM, cubicPolyLinearEquiv, innerSL_apply_apply] using
    inner_polyFeatureReal h.coeffs (v 0)

/-- Explicit Fréchet derivative formula on `CubicPolyRKHS (EuclideanSpace ℝ (Fin 1))`. -/
theorem cubicPoly1D_hasFDerivAt (h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)))
    (v : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (⇑h) ((h.coeffs 1 + 2 * h.coeffs 2 * v 0 + 3 * h.coeffs 3 * (v 0) ^ 2) •
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) v := by
  let g : ℝ → ℝ := fun x ↦ h.coeffs 0 + h.coeffs 1 * x + h.coeffs 2 * x ^ 2 + h.coeffs 3 * x ^ 3
  have hfun : (⇑h : EuclideanSpace ℝ (Fin 1) → ℝ) = g ∘ EuclideanSpace.proj (𝕜 := ℝ) 0 := by
    ext u
    exact cubicPoly1D_apply h u
  rw [hfun]
  have hg : HasDerivAt g (h.coeffs 1 + 2 * h.coeffs 2 * v 0 + 3 * h.coeffs 3 * (v 0) ^ 2) (v 0) :=
    by
    have hd0 : HasDerivAt (fun _ : ℝ ↦ h.coeffs 0) 0 (v 0) := hasDerivAt_const (v 0) (h.coeffs 0)
    have hd1 : HasDerivAt (fun x : ℝ ↦ h.coeffs 1 * x) (h.coeffs 1) (v 0) := by
      simpa using (hasDerivAt_id (v 0)).const_mul (h.coeffs 1)
    have hd2 : HasDerivAt (fun x : ℝ ↦ h.coeffs 2 * x ^ 2) (2 * h.coeffs 2 * v 0) (v 0) := by
      convert ((hasDerivAt_pow 2 (v 0)).const_mul (h.coeffs 2)) using 1
      ring
    have hd3 :
        HasDerivAt (fun x : ℝ ↦ h.coeffs 3 * x ^ 3) (3 * h.coeffs 3 * (v 0) ^ 2) (v 0) := by
      convert ((hasDerivAt_pow 3 (v 0)).const_mul (h.coeffs 3)) using 1
      ring
    convert ((hd0.add hd1).add hd2).add hd3 using 1
    ring
  exact hg.comp_hasFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

/-- Differentiability and derivative-evaluation continuity on
`CubicPolyRKHS (EuclideanSpace ℝ (Fin 1))`. -/
theorem cubicPoly1D_differentiable_and_continuous (v u : EuclideanSpace ℝ (Fin 1)) :
    (∀ h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)), DifferentiableAt ℝ (⇑h) v) ∧
      Continuous (fun h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)) ↦ fderiv ℝ (⇑h) v u) := by
  have hdiff : ∀ h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)), DifferentiableAt ℝ (⇑h) v :=
    fun h ↦ (cubicPoly1D_hasFDerivAt h v).differentiableAt
  exact ⟨hdiff, continuous_dirDeriv_of_differentiableAt v u hdiff⟩

/-- **Concrete non-degenerate smooth RKHS witness (`colloc_nonvacuous_witness`)**:
on `CubicPolyRKHS (EuclideanSpace ℝ (Fin 1))` (isometrically `EuclideanSpace ℝ (Fin 4)` with
cubic polynomial feature map), with nonlinear vector field `f(x) = x + x^2`, `λ = 1`, `w = 1`,
and `z = ![1]`:
1. `collocGramMatrix` is strictly positive definite (`PosDef`);
2. the exact (`η = 0`) problem `\eqref{optproblem}` admits a unique minimum-norm solution
   `hStar ≠ 0` satisfying `\eqref{eq:h_represenation}`;
3. for every `η > 0`, `collocRegSolution` is nonzero, uniquely minimizes the Tikhonov objective,
   and satisfies `\eqref{eq:h_represenation}`. -/
theorem colloc_nonvacuous_witness :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun v ↦
      WithLp.toLp 2 ![v 0 + (v 0) ^ 2]
    let lam : ℝ := 1
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let z : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    let hdiff₀ : ∀ h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)), DifferentiableAt ℝ (⇑h) 0 :=
      fun h ↦ (cubicPoly1D_hasFDerivAt h 0).differentiableAt
    let hdiff_z : ∀ i : Fin 1, ∀ h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)),
        DifferentiableAt ℝ (⇑h) (z i) :=
      fun i h ↦ (cubicPoly1D_hasFDerivAt h (z i)).differentiableAt
    (collocGramMatrix f lam z hdiff₀ hdiff_z).PosDef ∧
      (∃! hStar : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)),
        (hStar 0 = 0 ∧ gradient (⇑hStar) 0 = 0 ∧
          ∀ i, koopmanDiffOp f lam (⇑hStar) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ) ∧
        (∀ h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)),
          (h 0 = 0 ∧ gradient (⇑h) 0 = 0 ∧
            ∀ i, koopmanDiffOp f lam (⇑h) (z i) = -⟪w, nonlinearPart f 0 (z i)⟫_ℝ) →
          ‖hStar‖ ≤ ‖h‖) ∧
        hStar ≠ 0 ∧
        ∀ zEval, hStar zEval =
          collocCrossVec f lam z hdiff₀ hdiff_z zEval ⬝ᵥ
            ((collocGramMatrix f lam z hdiff₀ hdiff_z)⁻¹ *ᵥ collocTarget f w z)) ∧
      (∀ {η : ℝ}, 0 < η →
        let hReg := collocRegSolution f lam w z hdiff₀ hdiff_z η
        hReg ≠ 0 ∧
          (∀ h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)),
            collocRegObjective f lam w z hdiff₀ hdiff_z η hReg ≤
              collocRegObjective f lam w z hdiff₀ hdiff_z η h) ∧
          (∀ h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)),
            (∀ g : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)),
              collocRegObjective f lam w z hdiff₀ hdiff_z η h ≤
                collocRegObjective f lam w z hdiff₀ hdiff_z η g) →
            h = hReg) ∧
          ∀ zEval, hReg zEval =
            collocCrossVec f lam z hdiff₀ hdiff_z zEval ⬝ᵥ
              ((collocGramMatrix f lam z hdiff₀ hdiff_z + η • (1 : Matrix _ _ ℝ))⁻¹ *ᵥ
                collocTarget f w z)) := by
  intro f lam w z hdiff₀ hdiff_z
  let Φ := collocFunctionals f lam z hdiff₀ hdiff_z
  let v : Fin 1 ⊕ Fin 1 ⊕ Fin 1 → CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)) :=
    fun a ↦ (toDual ℝ (CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)))).symm (Φ a)
  have hfderiv_h (h : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1)))
      (pt u : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (⇑h) pt u =
        (h.coeffs 1 + 2 * h.coeffs 2 * pt 0 + 3 * h.coeffs 3 * (pt 0) ^ 2) * u 0 := by
    rw [(cubicPoly1D_hasFDerivAt h pt).fderiv]
    simp [smul_apply, smul_eq_mul]
  have hinner_eq (a b : CubicPolyRKHS (EuclideanSpace ℝ (Fin 1))) :
      ⟪a, b⟫_ℝ = ⟪a.coeffs, b.coeffs⟫_ℝ := by rfl
  have hv0 : v (Sum.inl 0) = ⟨WithLp.toLp 2 ![1, 0, 0, 0]⟩ := by
    refine ext_inner_right ℝ fun h ↦ ?_
    dsimp [v, Φ]
    rw [toDual_symm_apply, collocFunctionals_inl, evalZeroCLM_apply, cubicPoly1D_apply,
      hinner_eq, PiLp.inner_apply, Fin.sum_univ_four]
    simp [RCLike.inner_apply]
  have hv1 : v (Sum.inr (Sum.inl 0)) = ⟨WithLp.toLp 2 ![0, 1, 0, 0]⟩ := by
    refine ext_inner_right ℝ fun h ↦ ?_
    dsimp [v, Φ]
    rw [toDual_symm_apply, collocFunctionals_inr_inl, partialZeroCLM_apply, hfderiv_h,
      hinner_eq, PiLp.inner_apply, Fin.sum_univ_four]
    simp [RCLike.inner_apply]
  have hv2 : v (Sum.inr (Sum.inr 0)) = ⟨WithLp.toLp 2 ![-1, 1, 3, 5]⟩ := by
    refine ext_inner_right ℝ fun h ↦ ?_
    dsimp [v, Φ]
    rw [toDual_symm_apply, collocFunctionals_inr_inr, pdeCollocCLM_apply, koopmanDiffOp_apply,
      hfderiv_h, cubicPoly1D_apply, hinner_eq, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [z, f, lam, Matrix.cons_val_zero, WithLp.ofLp_toLp, RCLike.inner_apply,
      conj_trivial, Fin.isValue]
    norm_num
    ring
  have hG : (collocGramMatrix f lam z hdiff₀ hdiff_z).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨collocGramMatrix_isSymm f lam z hdiff₀ hdiff_z, fun α hα ↦ ?_⟩
    have hsq : star α ⬝ᵥ collocGramMatrix f lam z hdiff₀ hdiff_z *ᵥ α =
        ‖∑ a, α a • v a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [dotProduct, Matrix.mulVec, star_trivial, inner_sum, real_inner_smul_left,
        real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [collocGramMatrix_apply]
      dsimp [v, Φ]
      ring
    rw [hsq]
    have hne : ∑ a, α a • v a ≠ 0 := by
      intro hzero
      have hzero_c : (∑ a, α a • v a).coeffs = 0 := by
        simpa [CubicPolyRKHS.coeffs_zero] using congrArg CubicPolyRKHS.coeffs hzero
      have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 0) hzero_c
      have hc1 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 1) hzero_c
      have hc2 := congrArg (fun u : EuclideanSpace ℝ (Fin 4) ↦ u 2) hzero_c
      simp only [Fin.sum_univ_one, Fintype.sum_sum_type, CubicPolyRKHS.coeffs_add,
        CubicPolyRKHS.coeffs_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0, hv1, hv2,
        PiLp.zero_apply] at hc0 hc1 hc2
      norm_num at hc0 hc1 hc2
      have hα2 : α (Sum.inr (Sum.inr 0)) = 0 := by linarith
      have hα1 : α (Sum.inr (Sum.inl 0)) = 0 := by linarith
      have hα0 : α (Sum.inl 0) = 0 := by linarith
      apply hα
      ext (k | (j | i))
      · fin_cases k; exact hα0
      · fin_cases j; exact hα1
      · fin_cases i; exact hα2
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hf_fderiv0 : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    refine HasFDerivAt.fderiv ?_
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbound : ∀ u : EuclideanSpace ℝ (Fin 1),
        ‖f (0 + u) - f 0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) u‖ =
          ‖u‖ ^ 2 := by
      intro u
      have hsub : f (0 + u) - f 0 - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) u =
          WithLp.toLp 2 ![u 0 ^ 2] := by
        ext i
        fin_cases i
        simp [f]
      rw [hsub, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      simp [Real.sqrt_sq (sq_nonneg _), Real.sq_sqrt (sq_nonneg _)]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    refine Metric.eventually_nhds_iff.mpr ⟨c, hc, fun {u} hu ↦ ?_⟩
    rw [dist_zero_right] at hu
    rw [hbound, sq]
    exact mul_le_mul_of_nonneg_right hu.le (norm_nonneg u)
  have hY2 : collocTarget f w z (Sum.inr (Sum.inr 0)) = -1 := by
    rw [collocTarget_inr_inr, nonlinearPart_apply, hf_fderiv0]
    simp only [sub_zero, ContinuousLinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_one,
      f, w, z, Matrix.cons_val_zero, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
      Fin.isValue]
    norm_num
  refine ⟨hG, ?_, ?_⟩
  · obtain ⟨hStar, ⟨hfeas, hmin⟩, huniq⟩ :=
      collocExact_existsUnique f lam w z hdiff₀ hdiff_z hG
    have hStar_ne : hStar ≠ 0 := by
      intro h0
      have hk := hfeas.2.2 0
      have hval : koopmanDiffOp f lam (⇑hStar) (z 0) = 0 := by
        rw [h0]
        simp [koopmanDiffOp_apply]
      have hy : -⟪w, nonlinearPart f 0 (z 0)⟫_ℝ = -1 := by
        simpa only [collocTarget_inr_inr] using hY2
      linarith
    refine ⟨hStar, ⟨hfeas, hmin, hStar_ne, ?_⟩, ?_⟩
    · exact collocExact_apply f lam w z hdiff₀ hdiff_z hG hfeas hmin
    · rintro h ⟨hfeas', hmin', -, -⟩
      exact huniq h ⟨hfeas', hmin'⟩
  · intro η hη
    let hReg := collocRegSolution f lam w z hdiff₀ hdiff_z η
    have hReg_ne : hReg ≠ 0 := by
      intro h0
      let G := collocGramMatrix f lam z hdiff₀ hdiff_z
      let Y := collocTarget f w z
      let α := (G + η • (1 : Matrix _ _ ℝ))⁻¹ *ᵥ Y
      have hsum0 : ∑ a, α a • v a = 0 := by
        simpa only [hReg, collocRegSolution_def, v, Φ, G, Y] using h0
      have hquad0 : star α ⬝ᵥ G *ᵥ α = 0 := by
        have hsq : star α ⬝ᵥ G *ᵥ α = ‖∑ a, α a • v a‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          simp only [dotProduct, Matrix.mulVec, star_trivial, inner_sum, real_inner_smul_left,
            real_inner_smul_right, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp [G, v, Φ]
          rw [collocGramMatrix_apply]
          ring
        rw [hsq, hsum0, norm_zero, sq, mul_zero]
      have hα0 : α = 0 := by
        by_contra hα_ne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hα_ne
        linarith
      have hdet : IsUnit (G + η • (1 : Matrix _ _ ℝ)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          (collocGramMatrix_add_eta_posDef f lam z hdiff₀ hdiff_z hη).isUnit
      have hY_eq : Y = 0 := by
        have h1 : (G + η • (1 : Matrix _ _ ℝ)) *ᵥ α = Y := by
          dsimp [α]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        rw [hα0, Matrix.mulVec_zero] at h1
        exact h1.symm
      have hY2_zero := congrFun hY_eq (Sum.inr (Sum.inr 0))
      rw [show Y (Sum.inr (Sum.inr 0)) = -1 from hY2] at hY2_zero
      norm_num at hY2_zero
    obtain ⟨h1, h2⟩ := collocRegSolution_isUniqueMin f lam w z hdiff₀ hdiff_z hη
    exact ⟨hReg_ne, h1, h2, collocRegSolution_apply f lam w z hdiff₀ hdiff_z η⟩

end ConcreteWitness

end Papers.arxiv_2412_16588
