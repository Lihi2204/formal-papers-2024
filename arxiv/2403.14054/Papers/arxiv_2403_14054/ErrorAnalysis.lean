module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Wei Li, Alberto F. Martín,
   "Adaptive Finite Element Interpolated Neural Networks", arXiv:2403.14054 (v1),
   https://arxiv.org/abs/2403.14054v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14054.NeuralSpaces

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discrete Minimal Residual Well-Posedness and FEINN A Priori Error Analysis

This module formalizes Section 3.1 of Badia, Li, and Martín
(`arXiv:2403.14054v1`), establishing the well-posedness and a priori error estimates of discrete
Riesz-projected residual minimisation on trial/test finite element pairs `W_h × V_h` under the
discrete inf–sup condition, equivalence with Petrov–Galerkin discretisation when
`finrank U_h = finrank V_h`, two-sided discrete residual difference bounds, subspace
quasiminimiser error control, equivalence of global FEINN minimisation with last-layer subspace
solutions, closure attainment, subsequential iterate convergence, and the global a priori error
bound for FEINN `ε`-quasiminimisers.

## Main declarations

- `Papers.arxiv_2403_14054.satisfiesInfSupWith_subspace`: inheritance of discrete inf–sup
  stability on `W_h × V_h` for any trial subspace `W_h ≤ U_h`.
- `Papers.arxiv_2403_14054.IsFEMinVariationalSol`, `Papers.arxiv_2403_14054.feMinSol`,
  `Papers.arxiv_2403_14054.feMinResidual`,
  `Papers.arxiv_2403_14054.existsUnique_feMinVariationalSol`,
  `Papers.arxiv_2403_14054.forall_norm_rieszResidual_le_iff_eq_feMinSol`,
  `Papers.arxiv_2403_14054.norm_rieszResidual_feMinSol_le_sInf`,
  `Papers.arxiv_2403_14054.norm_sub_feMinSol_le_sInf`: Theorem 3.1 variational well-posedness,
  Pythagorean orthogonality, minimisation equivalence, Babuška–Brezzi stability, and a priori
  error estimates (plus sharp Hilbert-projection and Strang-lifted variants).
- `Papers.arxiv_2403_14054.feMinSol_eq_petrovGalerkin_of_finrank_eq`: Remark 3.2 reduction to
  the Petrov–Galerkin solution with zero discrete residual when `finrank U_h = finrank V_h`.
- `Papers.arxiv_2403_14054.rieszResidual_sub_bounds`: Proposition 3.3 (Eq. `(25)`) two-sided
  discrete residual difference bounds on `U_h`.
- `Papers.arxiv_2403_14054.feinnRho`,
  `Papers.arxiv_2403_14054.subspace_quasiminimiser_error`,
  `Papers.arxiv_2403_14054.subspace_quasiminimiser_error_sharp`: Proposition 3.4 (Eq. `(27)`)
  a priori error estimate relative to an arbitrary complete subspace `W_h ≤ U_h`.
- `Papers.arxiv_2403_14054.lastLayerSolSet`,
  `Papers.arxiv_2403_14054.sInf_rieszResidual_nnManifold_eq_interpManifold`,
  `Papers.arxiv_2403_14054.sInf_rieszResidual_interpManifold_eq_lastLayerSolSet`:
  Proposition 3.5 (Eq. `(28)`) and Remark 3.6 infimum equalities across `N`, `N_h`, and the
  last-layer linear-solve solution set `M_h`.
- `Papers.arxiv_2403_14054.exists_mem_closure_interpManifold_eq_feinnInfLoss`,
  `Papers.arxiv_2403_14054.exists_subseq_tendsto_closure_of_quasiminimiser_seq`,
  `Papers.arxiv_2403_14054.exists_mem_closure_lastLayerSolSet_eq_feinnInfLoss`,
  `Papers.arxiv_2403_14054.feinn_quasiminimiser_error`,
  `Papers.arxiv_2403_14054.feinn_quasiminimiser_error_sharp`: closure attainment, Remark 2.1
  subsequential iterate convergence on `closure N_h`, and Theorem 3.7 (Eq. `(29)`) a priori error
  bound for FEINN `ε`-quasiminimisers.

## Source correspondence

- `method.tex` & `analysis.tex`
  (`arXiv:2403.14054v1`):
  - Remark 2.1 (`method.tex:82-84`): `exists_subseq_tendsto_closure_of_quasiminimiser_seq`.
  - `\label{sec:error_analysis}` (`analysis.tex:50`): `satisfiesInfSupWith_subspace`.
  - Theorem 3.1 (`\label{th:fe-well-posed}`, `analysis.tex:12-45`): `IsFEMinVariationalSol`,
    `feMinSol`,
    `feMinResidual`, `isFEMinVariationalSol_feMinSol`, `existsUnique_feMinVariationalSol`,
    `rieszResidual_norm_sq_eq_add_sub_sq`, `forall_norm_rieszResidual_le_iff_eq_feMinSol`,
    `forall_norm_rieszResidual_le_iff_isFEMinVariationalSol`,
    `exists_test_norm_eq_and_mul_sq_le`, `rieszResidual_add_mul_norm_feMinSol_le`,
    `rieszResidual_add_sub_feMinSol_le`, `norm_rieszResidual_feMinSol_le_sInf`,
    `norm_sub_feMinSol_le_sInf`, `norm_rieszResidual_feMinSol_le_sharp`,
    `norm_sub_feMinSol_le_sharp`, `rieszResidual_add_sub_feMinSol_le_lifted`,
    `norm_sub_feMinSol_le_sInf_lifted`.
  - Remark 3.2 (`analysis.tex:46-48`): `feMinSol_eq_petrovGalerkin_of_finrank_eq`.
  - Proposition 3.3 (`\label{prop:aux-r-u-bound}`, Eq. `(25)` / `\label{eq:restricted}`,
    `analysis.tex:52-70`): `rieszResidual_sub_bounds`,
    `not_forall_inv_beta_le_rieszResidual_sub`.
  - Proposition 3.4 (`\label{prop:aux-two-spaces}`, Eq. `(27)`, `analysis.tex:72-88`):
    `feinnRho`, `one_add_three_mul_div_le_feinnRho`, `subspace_quasiminimiser_error_sharp`,
    `subspace_quasiminimiser_error`.
  - Proposition 3.5 (`\label{prop:eq-min}`, Eq. `(28)`, `analysis.tex:91-103`) and Remark 3.6
    (`analysis.tex:104-106`): `completeSpace_of_le_finiteDimensional`, `lastLayerSolSet`,
    `sInf_rieszResidual_nnManifold_eq_interpManifold`,
    `sInf_rieszResidual_interpManifold_eq_lastLayerSolSet`.
  - Theorem 3.7 (`\label{eq:feinn-error}`, Eq. `(29)`, `analysis.tex:109-124`):
    `exists_mem_closure_interpManifold_eq_feinnInfLoss`,
    `exists_mem_closure_lastLayerSolSet_eq_feinnInfLoss`, `feinn_quasiminimiser_error_sharp`,
    `feinn_quasiminimiser_error`.

## Formalization Notes

1. In Proposition 3.3 (`\label{prop:aux-r-u-bound}`, Eq. `(25)` / `\label{eq:restricted}`,
   `analysis.tex:55-57`), the lower bound is written
   `(1 / β) * ‖u_{h,1} - u_{h,2}‖_U ≤ ‖r(u_{h,1}) - r(u_{h,2})‖_U` instead of
   `β * ‖u_{h,1} - u_{h,2}‖_U ≤ ‖r(u_{h,1}) - r(u_{h,2})‖_U` (`rieszResidual_sub_bounds`;
   counterexample for `0 < β < 1` in `not_forall_inv_beta_le_rieszResidual_sub`).
2. In Proposition 3.4 (`\label{prop:aux-two-spaces}`, Eq. `(27)`, `analysis.tex:75-77`) and
   Theorem 3.7 (`\label{eq:feinn-error}`, Eq. `(29)`, `analysis.tex:113-116`), the
   quasiminimisation tolerance term is written `+ β * ε` (and `+ ε` in `analysis.tex:86`) instead
   of `+ ε / β`, propagated from the inverted factor in Proposition 3.3
   (`subspace_quasiminimiser_error`, `feinn_quasiminimiser_error`; ReLU counterexample in
   `GeneralisationError.lean`).
3. In Theorem 3.1 (`\label{th:fe-well-posed}`, `analysis.tex:24-26`), the
   stated a priori estimates implicitly use exact discrete Dirichlet lifting
   `∀ v_h ∈ V_h, ℓbar v_h = B u v_h` (`ubar_h = ubar`), introduced explicitly in the proof on
   `analysis.tex:40`; both the exact-lifting estimates and the Strang-lifted generalizations
   (`rieszResidual_add_sub_feMinSol_le_lifted`, `norm_sub_feMinSol_le_sInf_lifted`) are proved.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_14054

open scoped InnerProductSpace

/-! ### 1. Subspace Inf–Sup Inheritance and Residual Minimisation (Theorem 3.1 & Remark 3.2) -/

section WellPosedness

/-- If `B` satisfies the discrete trial inf–sup condition with constant `β` on `U_h × V_h`, then it
inherits the same discrete inf–sup constant `β` on `W_h × V_h` for every subspace `W_h ≤ U_h`. -/
theorem satisfiesInfSupWith_subspace {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : U →L[ℝ] V →L[ℝ] ℝ} {W_h U_h : Submodule ℝ U} {V_h : Submodule ℝ V} {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hWU : W_h ≤ U_h) :
    (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hβ.pos, fun w ↦ ?_⟩
  let u_sub : U_h := ⟨w.1, hWU w.2⟩
  have heq : (B.bilinearComp W_h.subtypeL V_h.subtypeL) w =
      (B.bilinearComp U_h.subtypeL V_h.subtypeL) u_sub := by
    ext v_h; rfl
  rw [heq]
  exact hβ.mul_norm_le u_sub

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Mixed variational optimality system for discrete residual minimisation on `W_h × V_h`:
`u_h ∈ W_h` and `r_h ∈ V_h` satisfy `(r_h, v_h)_U + B u_h v_h = ℓbar v_h` for all `v_h ∈ V_h` and
`B w_h r_h = 0` for all `w_h ∈ W_h`. -/
def IsFEMinVariationalSol (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) (u_h r_h : U) : Prop :=
  u_h ∈ W_h ∧ r_h ∈ V_h ∧
    (∀ v_h ∈ V_h, ⟪r_h, v_h⟫_ℝ + B u_h v_h = ℓbar v_h) ∧
    (∀ w_h ∈ W_h, B w_h r_h = 0)

lemma isFEMinVariationalSol_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) (u_h r_h : U) :
    IsFEMinVariationalSol B ℓbar W_h V_h u_h r_h =
      (u_h ∈ W_h ∧ r_h ∈ V_h ∧
        (∀ v_h ∈ V_h, ⟪r_h, v_h⟫_ℝ + B u_h v_h = ℓbar v_h) ∧
        (∀ w_h ∈ W_h, B w_h r_h = 0)) := by rfl

@[simp]
lemma isFEMinVariationalSol_iff {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} {u_h r_h : U} :
    IsFEMinVariationalSol B ℓbar W_h V_h u_h r_h ↔
      u_h ∈ W_h ∧ r_h ∈ V_h ∧
        (∀ v_h ∈ V_h, ⟪r_h, v_h⟫_ℝ + B u_h v_h = ℓbar v_h) ∧
        (∀ w_h ∈ W_h, B w_h r_h = 0) := by rfl

/-- Any pair `(u_h, r_h)` solving `IsFEMinVariationalSol` necessarily has
`r_h = rieszResidual B ℓbar V_h u_h`. -/
theorem IsFEMinVariationalSol.eq_rieszResidual {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace V_h] {u_h r_h : U}
    (h : IsFEMinVariationalSol B ℓbar W_h V_h u_h r_h) :
    r_h = rieszResidual B ℓbar V_h u_h := by
  rw [isFEMinVariationalSol_iff] at h
  exact eq_rieszResidual_of_inner B ℓbar V_h h.2.1 fun v_h hv_h ↦ by linarith [h.2.2.1 v_h hv_h]

private def rieszBilinOp (B : U →L[ℝ] U →L[ℝ] ℝ) (W_h V_h : Submodule ℝ U)
    [CompleteSpace V_h] : W_h →L[ℝ] V_h :=
  (InnerProductSpace.toDual ℝ V_h).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.bilinearComp W_h.subtypeL V_h.subtypeL)

private lemma inner_rieszBilinOp (B : U →L[ℝ] U →L[ℝ] ℝ) (W_h V_h : Submodule ℝ U)
    [CompleteSpace V_h] (w : W_h) (v : V_h) :
    ⟪rieszBilinOp B W_h V_h w, v⟫_ℝ = B w.1 v.1 := by
  change ⟪(InnerProductSpace.toDual ℝ V_h).symm
    ((B.bilinearComp W_h.subtypeL V_h.subtypeL) w), v⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

private lemma norm_rieszBilinOp (B : U →L[ℝ] U →L[ℝ] ℝ) (W_h V_h : Submodule ℝ U)
    [CompleteSpace V_h] (w : W_h) :
    ‖rieszBilinOp B W_h V_h w‖ = ‖(B.bilinearComp W_h.subtypeL V_h.subtypeL) w‖ :=
  (InnerProductSpace.toDual ℝ V_h).symm.norm_map _

private def normalForm (B : U →L[ℝ] U →L[ℝ] ℝ) (W_h V_h : Submodule ℝ U)
    [CompleteSpace V_h] : W_h →L[ℝ] W_h →L[ℝ] ℝ :=
  (ContinuousLinearMap.realInnerForm V_h).bilinearComp
    (rieszBilinOp B W_h V_h) (rieszBilinOp B W_h V_h)

private lemma normalForm_apply (B : U →L[ℝ] U →L[ℝ] ℝ) (W_h V_h : Submodule ℝ U)
    [CompleteSpace V_h] (w₁ w₂ : W_h) :
    normalForm B W_h V_h w₁ w₂ = ⟪rieszBilinOp B W_h V_h w₁, rieszBilinOp B W_h V_h w₂⟫_ℝ := by
  simp only [normalForm, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.realInnerForm_apply]

private lemma isCoercive_normalForm (B : U →L[ℝ] U →L[ℝ] ℝ) (W_h V_h : Submodule ℝ U)
    [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    IsCoercive (normalForm B W_h V_h) := by
  refine ⟨β ^ 2, sq_pos_of_pos hβ.pos, fun w ↦ ?_⟩
  rw [normalForm_apply, real_inner_self_eq_norm_sq, norm_rieszBilinOp]
  have hle := hβ.mul_norm_le w
  have hnn : 0 ≤ β * ‖w‖ := mul_nonneg hβ.pos.le (norm_nonneg w)
  nlinarith

private lemma apply_rieszResidual_eq_sub_normalForm (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (W_h V_h : Submodule ℝ U) [CompleteSpace V_h] (u_sub w : W_h) :
    B w.1 (rieszResidual B ℓbar V_h u_sub.1) =
      ℓbar (rieszBilinOp B W_h V_h w).1 - normalForm B W_h V_h u_sub w := by
  let r_sub : V_h := ⟨rieszResidual B ℓbar V_h u_sub.1, rieszResidual_mem B ℓbar V_h u_sub.1⟩
  have h1 : B w.1 (rieszResidual B ℓbar V_h u_sub.1) = ⟪rieszBilinOp B W_h V_h w, r_sub⟫_ℝ :=
    (inner_rieszBilinOp B W_h V_h w r_sub).symm
  have h2 : ⟪rieszBilinOp B W_h V_h w, r_sub⟫_ℝ =
      ⟪rieszResidual B ℓbar V_h u_sub.1, (rieszBilinOp B W_h V_h w).1⟫_ℝ := by
    rw [Submodule.coe_inner]
    exact real_inner_comm (rieszResidual B ℓbar V_h u_sub.1) (rieszBilinOp B W_h V_h w).1
  have h3 := inner_rieszResidual B ℓbar V_h u_sub.1 (rieszBilinOp B W_h V_h w).2
  have h4 : B u_sub.1 (rieszBilinOp B W_h V_h w).1 = normalForm B W_h V_h u_sub w :=
    (inner_rieszBilinOp B W_h V_h u_sub (rieszBilinOp B W_h V_h w)).symm.trans
      (normalForm_apply B W_h V_h u_sub w).symm
  linarith

/-- Unique discrete residual minimiser `u(W_h) ∈ W_h` solving the mixed variational residual
system on `W_h × V_h`. -/
def feMinSol (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) : U :=
  W_h.subtypeL ((isCoercive_normalForm B W_h V_h hβ).solutionOfFunctional
    ((ℓbar.comp V_h.subtypeL).comp (rieszBilinOp B W_h V_h)))

/-- Discrete Riesz residual `r(W_h) = r_h(u(W_h)) ∈ V_h` associated with `feMinSol`. -/
def feMinResidual (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) : U :=
  rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)

lemma feMinResidual_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    feMinResidual B ℓbar W_h V_h hβ =
      rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ) := by rfl

/-- `feMinSol` belongs to the trial subspace `W_h`. -/
@[simp]
theorem feMinSol_mem (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    feMinSol B ℓbar W_h V_h hβ ∈ W_h :=
  Subtype.prop _

/-- `feMinResidual` belongs to the test subspace `V_h`. -/
@[simp]
theorem feMinResidual_mem (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    feMinResidual B ℓbar W_h V_h hβ ∈ V_h :=
  rieszResidual_mem B ℓbar V_h _

/-- Variational orthogonality `B w_h r_h(u(W_h)) = 0` for all `w_h ∈ W_h`. -/
theorem apply_rieszResidual_feMinSol_eq_zero (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {w_h : U} (hw_h : w_h ∈ W_h) :
    B w_h (rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)) = 0 := by
  let hA := isCoercive_normalForm B W_h V_h hβ
  let F : StrongDual ℝ W_h := (ℓbar.comp V_h.subtypeL).comp (rieszBilinOp B W_h V_h)
  let u_sub : W_h := hA.solutionOfFunctional F
  have hid := apply_rieszResidual_eq_sub_normalForm B ℓbar W_h V_h u_sub ⟨w_h, hw_h⟩
  have hsol : normalForm B W_h V_h u_sub ⟨w_h, hw_h⟩ = F ⟨w_h, hw_h⟩ :=
    hA.apply_solutionOfFunctional_eq F ⟨w_h, hw_h⟩
  change B (⟨w_h, hw_h⟩ : W_h).1 (rieszResidual B ℓbar V_h u_sub.1) = 0
  rw [hid, hsol]
  simp only [F, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    sub_self]

/-- `(feMinSol, rieszResidual ... feMinSol)` solves the mixed variational system
`IsFEMinVariationalSol`. -/
theorem isFEMinVariationalSol_feMinSol (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    IsFEMinVariationalSol B ℓbar W_h V_h (feMinSol B ℓbar W_h V_h hβ)
      (rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)) := by
  refine ⟨feMinSol_mem B ℓbar W_h V_h hβ, rieszResidual_mem B ℓbar V_h _,
    fun v_h hv_h ↦ ?_, fun _ hw_h ↦ apply_rieszResidual_feMinSol_eq_zero B ℓbar W_h V_h hβ hw_h⟩
  have hinner := inner_rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ) hv_h
  linarith

/-- Uniqueness characterization of `feMinSol` and its Riesz residual from
`IsFEMinVariationalSol`. -/
theorem eq_feMinSol_of_isFEMinVariationalSol {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) {u_h r_h : U}
    (hsol : IsFEMinVariationalSol B ℓbar W_h V_h u_h r_h) :
    u_h = feMinSol B ℓbar W_h V_h hβ ∧
      r_h = rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ) := by
  have hr : r_h = rieszResidual B ℓbar V_h u_h := hsol.eq_rieszResidual
  rw [isFEMinVariationalSol_iff] at hsol
  rcases hsol with ⟨hu_h, -, -, horth⟩
  let hA := isCoercive_normalForm B W_h V_h hβ
  let F : StrongDual ℝ W_h := (ℓbar.comp V_h.subtypeL).comp (rieszBilinOp B W_h V_h)
  have hu_eq : (⟨u_h, hu_h⟩ : W_h) = hA.solutionOfFunctional F := by
    refine hA.eq_solutionOfFunctional fun w ↦ ?_
    have hid := apply_rieszResidual_eq_sub_normalForm B ℓbar W_h V_h ⟨u_h, hu_h⟩ w
    have hw0 : B w.1 (rieszResidual B ℓbar V_h u_h) = 0 := hr ▸ horth w.1 w.2
    change normalForm B W_h V_h ⟨u_h, hu_h⟩ w = ℓbar (rieszBilinOp B W_h V_h w).1
    linarith
  have hu_val : u_h = feMinSol B ℓbar W_h V_h hβ := congrArg Subtype.val hu_eq
  exact ⟨hu_val, hr.trans (congrArg (rieszResidual B ℓbar V_h) hu_val)⟩

/-- Under the discrete inf–sup condition on `W_h × V_h`, there exists a unique pair
`(u_h, r_h) : U × U` solving `IsFEMinVariationalSol B ℓbar W_h V_h`. -/
theorem existsUnique_feMinVariationalSol (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    ∃! p : U × U, IsFEMinVariationalSol B ℓbar W_h V_h p.1 p.2 := by
  refine ⟨(feMinSol B ℓbar W_h V_h hβ, rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)),
    isFEMinVariationalSol_feMinSol B ℓbar W_h V_h hβ, ?_⟩
  rintro ⟨u_h, r_h⟩ hsol
  obtain ⟨hu, hr⟩ := eq_feMinSol_of_isFEMinVariationalSol hβ hsol
  exact Prod.ext hu hr

/-- Pythagorean identity for discrete Riesz residuals: for every `w_h ∈ W_h`,
`‖r_h(w_h)‖ ^ 2 = ‖r_h(u(W_h))‖ ^ 2 + ‖r_h(u(W_h)) - r_h(w_h)‖ ^ 2`. -/
theorem rieszResidual_norm_sq_eq_add_sub_sq (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {w_h : U} (hw_h : w_h ∈ W_h) :
    ‖rieszResidual B ℓbar V_h w_h‖ ^ 2 =
      ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ ^ 2 +
        ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ) -
          rieszResidual B ℓbar V_h w_h‖ ^ 2 := by
  set u_h := feMinSol B ℓbar W_h V_h hβ
  set r_h := rieszResidual B ℓbar V_h u_h
  set r_w := rieszResidual B ℓbar V_h w_h
  have hdecomp : r_w = r_h - (r_h - r_w) := by abel
  have horth : ⟪r_h, r_h - r_w⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_rieszResidual_sub B ℓbar V_h u_h w_h
      (rieszResidual_mem B ℓbar V_h u_h)]
    have hmem : u_h - w_h ∈ W_h := W_h.sub_mem (feMinSol_mem B ℓbar W_h V_h hβ) hw_h
    rw [apply_rieszResidual_feMinSol_eq_zero B ℓbar W_h V_h hβ hmem, neg_zero]
  have hsq := norm_sub_sq_real r_h (r_h - r_w)
  rw [← hdecomp, horth] at hsq
  linarith

/-- `feMinSol` minimises `w_h ↦ ‖rieszResidual B ℓbar V_h w_h‖` over `W_h`. -/
theorem norm_rieszResidual_feMinSol_le (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {w_h : U} (hw_h : w_h ∈ W_h) :
    ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ ≤
      ‖rieszResidual B ℓbar V_h w_h‖ := by
  have hpyth := rieszResidual_norm_sq_eq_add_sub_sq B ℓbar W_h V_h hβ hw_h
  have hle_sq : ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ ^ 2 ≤
      ‖rieszResidual B ℓbar V_h w_h‖ ^ 2 := by
    nlinarith [sq_nonneg
      ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ) - rieszResidual B ℓbar V_h w_h‖]
  exact le_of_sq_le_sq hle_sq (norm_nonneg _)

/-- An element `u_h ∈ W_h` minimises `w_h ↦ ‖rieszResidual B ℓbar V_h w_h‖` on `W_h` if and only
if `u_h = feMinSol B ℓbar W_h V_h hβ`. -/
theorem forall_norm_rieszResidual_le_iff_eq_feMinSol {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h]
    {β : ℝ} (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {u_h : U} (hu_h : u_h ∈ W_h) :
    (∀ w_h ∈ W_h, ‖rieszResidual B ℓbar V_h u_h‖ ≤ ‖rieszResidual B ℓbar V_h w_h‖) ↔
      u_h = feMinSol B ℓbar W_h V_h hβ := by
  constructor
  · intro hmin
    set u_opt := feMinSol B ℓbar W_h V_h hβ
    have hle := hmin u_opt (feMinSol_mem B ℓbar W_h V_h hβ)
    have hle_sq : ‖rieszResidual B ℓbar V_h u_h‖ ^ 2 ≤ ‖rieszResidual B ℓbar V_h u_opt‖ ^ 2 := by
      nlinarith [norm_nonneg (rieszResidual B ℓbar V_h u_h)]
    have hpyth := rieszResidual_norm_sq_eq_add_sub_sq B ℓbar W_h V_h hβ hu_h
    have hdiff_sq : ‖rieszResidual B ℓbar V_h u_opt - rieszResidual B ℓbar V_h u_h‖ ^ 2 ≤ 0 := by
      linarith
    have hdiff_zero : rieszResidual B ℓbar V_h u_opt - rieszResidual B ℓbar V_h u_h = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg _)))
    let δ : W_h := ⟨u_opt - u_h, W_h.sub_mem (feMinSol_mem B ℓbar W_h V_h hβ) hu_h⟩
    have hBδ : (B.bilinearComp W_h.subtypeL V_h.subtypeL) δ = 0 := by
      ext v_h
      have hsub := inner_rieszResidual_sub B ℓbar V_h u_opt u_h v_h.2
      rw [hdiff_zero, inner_zero_left] at hsub
      change B (u_opt - u_h) v_h.1 = 0
      linarith
    have hnorm0 : ‖u_opt - u_h‖ = 0 := by
      have h0 : β * ‖δ‖ ≤ 0 := by simpa [hBδ] using hβ.mul_norm_le δ
      exact le_antisymm (nonpos_of_mul_nonpos_right h0 hβ.pos) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  · rintro rfl _ hw_h
    exact norm_rieszResidual_feMinSol_le B ℓbar W_h V_h hβ hw_h

/-- Variational equivalence between discrete residual norm minimisation over `W_h` and the mixed
optimality system `IsFEMinVariationalSol`. -/
theorem forall_norm_rieszResidual_le_iff_isFEMinVariationalSol {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h]
    {β : ℝ} (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {u_h : U} (hu_h : u_h ∈ W_h) :
    (∀ w_h ∈ W_h, ‖rieszResidual B ℓbar V_h u_h‖ ≤ ‖rieszResidual B ℓbar V_h w_h‖) ↔
      IsFEMinVariationalSol B ℓbar W_h V_h u_h (rieszResidual B ℓbar V_h u_h) := by
  rw [forall_norm_rieszResidual_le_iff_eq_feMinSol hβ hu_h]
  exact ⟨fun h ↦ h ▸ isFEMinVariationalSol_feMinSol B ℓbar W_h V_h hβ,
    fun h ↦ (eq_feMinSol_of_isFEMinVariationalSol hβ h).1⟩

/-- The infimum of `‖rieszResidual B ℓbar V_h w_h‖` over `W_h` equals the residual norm at
`feMinSol B ℓbar W_h V_h hβ`. -/
theorem sInf_rieszResidual_subspace_eq (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' (W_h : Set U)) =
      ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ := by
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
      ⟨feMinSol B ℓbar W_h V_h hβ, feMinSol_mem B ℓbar W_h V_h hβ, rfl⟩
  · refine le_csInf ⟨_, ⟨0, W_h.zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨w_h, hw_h, rfl⟩
    exact norm_rieszResidual_feMinSol_le B ℓbar W_h V_h hβ hw_h

/-- Discrete inf–sup test witness: for any `u_h ∈ W_h`, there exists `k_h ∈ V_h` with
`‖k_h‖ = ‖u_h‖` and `β * ‖u_h‖ ^ 2 ≤ B u_h k_h`. -/
theorem exists_test_norm_eq_and_mul_sq_le {B : U →L[ℝ] U →L[ℝ] ℝ} {W_h V_h : Submodule ℝ U}
    [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {u_h : U} (hu_h : u_h ∈ W_h) :
    ∃ k_h ∈ V_h, ‖k_h‖ = ‖u_h‖ ∧ β * ‖u_h‖ ^ 2 ≤ B u_h k_h := by
  by_cases hu0 : u_h = 0
  · refine ⟨0, V_h.zero_mem, ?_, ?_⟩ <;> simp [hu0]
  · let u_sub : W_h := ⟨u_h, hu_h⟩
    let z : V_h := rieszBilinOp B W_h V_h u_sub
    have hu_pos : 0 < ‖u_h‖ := norm_pos_iff.mpr hu0
    have hz_ge : β * ‖u_h‖ ≤ ‖z‖ := by
      rw [norm_rieszBilinOp]
      exact hβ.mul_norm_le u_sub
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos hβ.pos hu_pos) hz_ge
    refine ⟨(‖u_h‖ / ‖z‖) • z.1, V_h.smul_mem _ z.2, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu_pos.le hz_pos.le), Submodule.norm_coe,
        div_mul_cancel₀ _ hz_pos.ne']
    · have hBz : B u_h z.1 = ‖z‖ ^ 2 := by
        have h := inner_rieszBilinOp B W_h V_h u_sub z
        rw [real_inner_self_eq_norm_sq] at h
        exact h.symm
      rw [map_smul, smul_eq_mul, hBz]
      have hprod : (‖u_h‖ / ‖z‖) * ‖z‖ ^ 2 = ‖u_h‖ * ‖z‖ := by
        field_simp [hz_pos.ne']
      rw [hprod]
      nlinarith

/-- Babuška–Brezzi a priori stability bound on `W_h × V_h`:
`‖r_h(u(W_h))‖ + β * ‖u(W_h)‖ ≤ 4 * ‖ℓbar.comp V_h.subtypeL‖`. -/
theorem rieszResidual_add_mul_norm_feMinSol_le (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ +
        β * ‖feMinSol B ℓbar W_h V_h hβ‖ ≤
      4 * ‖ℓbar.comp V_h.subtypeL‖ := by
  set u_h := feMinSol B ℓbar W_h V_h hβ
  set r_h := rieszResidual B ℓbar V_h u_h
  obtain ⟨k_h, hk_mem, hk_norm, hk_coer⟩ :=
    exists_test_norm_eq_and_mul_sq_le hβ (feMinSol_mem B ℓbar W_h V_h hβ)
  let v_h : U := r_h + β • k_h
  have hv_mem : v_h ∈ V_h :=
    V_h.add_mem (rieszResidual_mem B ℓbar V_h u_h) (V_h.smul_mem β hk_mem)
  have hweak1 : ⟪r_h, v_h⟫_ℝ + B u_h v_h = ℓbar v_h := by
    have h := inner_rieszResidual B ℓbar V_h u_h hv_mem
    linarith
  have hBu_rh : B u_h r_h = 0 :=
    apply_rieszResidual_feMinSol_eq_zero B ℓbar W_h V_h hβ (feMinSol_mem B ℓbar W_h V_h hβ)
  have hexp : ℓbar v_h = ‖r_h‖ ^ 2 + β * B u_h k_h + β * ⟪r_h, k_h⟫_ℝ := by
    rw [← hweak1]
    simp only [v_h, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, map_add,
      map_smul, smul_eq_mul, hBu_rh]
    ring
  have hcs : -⟪r_h, k_h⟫_ℝ ≤ ‖r_h‖ * ‖u_h‖ := by
    calc -⟪r_h, k_h⟫_ℝ = ⟪-r_h, k_h⟫_ℝ := (inner_neg_left r_h k_h).symm
      _ ≤ ‖-r_h‖ * ‖k_h‖ := real_inner_le_norm (-r_h) k_h
      _ = ‖r_h‖ * ‖u_h‖ := by rw [norm_neg, hk_norm]
  have hlow : (1 / 4 : ℝ) * (‖r_h‖ + β * ‖u_h‖) ^ 2 ≤ ℓbar v_h := by
    have hβ_pos := hβ.pos
    have h1 : β ^ 2 * ‖u_h‖ ^ 2 ≤ β * B u_h k_h := by nlinarith
    have h2 : -(β * (‖r_h‖ * ‖u_h‖)) ≤ β * ⟪r_h, k_h⟫_ℝ := by nlinarith
    nlinarith [sq_nonneg (‖r_h‖ - β * ‖u_h‖), hexp]
  have hv_norm : ‖v_h‖ ≤ ‖r_h‖ + β * ‖u_h‖ := by
    calc ‖r_h + β • k_h‖ ≤ ‖r_h‖ + ‖β • k_h‖ := norm_add_le _ _
      _ = ‖r_h‖ + β * ‖u_h‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβ.pos.le, hk_norm]
  have hupp : ℓbar v_h ≤ ‖ℓbar.comp V_h.subtypeL‖ * (‖r_h‖ + β * ‖u_h‖) := by
    calc ℓbar v_h = (ℓbar.comp V_h.subtypeL) ⟨v_h, hv_mem⟩ := rfl
      _ ≤ ‖(ℓbar.comp V_h.subtypeL) ⟨v_h, hv_mem⟩‖ :=
          (Real.norm_eq_abs _).symm ▸ le_abs_self _
      _ ≤ ‖ℓbar.comp V_h.subtypeL‖ * ‖(⟨v_h, hv_mem⟩ : V_h)‖ :=
          (ℓbar.comp V_h.subtypeL).le_opNorm _
      _ ≤ ‖ℓbar.comp V_h.subtypeL‖ * (‖r_h‖ + β * ‖u_h‖) :=
          mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
  have hsum_nn : 0 ≤ ‖r_h‖ + β * ‖u_h‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg hβ.pos.le (norm_nonneg _))
  nlinarith [norm_nonneg (ℓbar.comp V_h.subtypeL)]

/-- Ambient dual-norm form of Babuška–Brezzi stability:
`‖r_h(u(W_h))‖ + β * ‖u(W_h)‖ ≤ 4 * ‖ℓbar‖`. -/
theorem rieszResidual_add_mul_norm_feMinSol_le_norm (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (W_h V_h : Submodule ℝ U) [CompleteSpace W_h] [CompleteSpace V_h]
    {β : ℝ} (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β) :
    ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ +
        β * ‖feMinSol B ℓbar W_h V_h hβ‖ ≤
      4 * ‖ℓbar‖ := by
  have hcomp : ‖ℓbar.comp V_h.subtypeL‖ ≤ ‖ℓbar‖ :=
    (ℓbar.comp V_h.subtypeL).opNorm_le_bound (norm_nonneg ℓbar) fun v_h ↦ ℓbar.le_opNorm v_h.1
  linarith [rieszResidual_add_mul_norm_feMinSol_le B ℓbar W_h V_h hβ]

private lemma feMinSol_sub_eq {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {w_h : U} (hw_h : w_h ∈ W_h) :
    feMinSol B ℓbar W_h V_h hβ - w_h = feMinSol B (ℓbar - B w_h) W_h V_h hβ ∧
      rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ) =
        rieszResidual B (ℓbar - B w_h) V_h (feMinSol B (ℓbar - B w_h) W_h V_h hβ) := by
  apply eq_feMinSol_of_isFEMinVariationalSol hβ
  rw [isFEMinVariationalSol_iff]
  refine ⟨W_h.sub_mem (feMinSol_mem B ℓbar W_h V_h hβ) hw_h,
    rieszResidual_mem B ℓbar V_h _, fun v_h hv_h ↦ ?_,
    fun _ hz_h ↦ apply_rieszResidual_feMinSol_eq_zero B ℓbar W_h V_h hβ hz_h⟩
  have hinner := inner_rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ) hv_h
  simp only [map_sub, sub_apply]
  linarith

/-- Shifted residual and trial error bound: under continuity `0 ≤ γ`, `B x y ≤ γ * ‖x‖ * ‖y‖`, and
exact discrete Dirichlet lifting `∀ v_h ∈ V_h, ℓbar v_h = B u v_h`, every `w_h ∈ W_h` satisfies
`‖r_h(u(W_h))‖ + β * ‖u(W_h) - w_h‖ ≤ 4 * γ * ‖u - w_h‖`. -/
theorem rieszResidual_add_sub_feMinSol_le {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h) {w_h : U} (hw_h : w_h ∈ W_h) :
    ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ +
        β * ‖feMinSol B ℓbar W_h V_h hβ - w_h‖ ≤
      4 * γ * ‖u - w_h‖ := by
  obtain ⟨hu_shift, hr_shift⟩ := feMinSol_sub_eq hβ hw_h
  rw [hu_shift, hr_shift]
  have hstab := rieszResidual_add_mul_norm_feMinSol_le B (ℓbar - B w_h) W_h V_h hβ
  have hdual : ‖(ℓbar - B w_h).comp V_h.subtypeL‖ ≤ γ * ‖u - w_h‖ := by
    refine ((ℓbar - B w_h).comp V_h.subtypeL).opNorm_le_bound
      (mul_nonneg hγ (norm_nonneg _)) fun v_h ↦ ?_
    change ‖ℓbar v_h.1 - B w_h v_h.1‖ ≤ γ * ‖u - w_h‖ * ‖v_h‖
    rw [hlift v_h.1 v_h.2, ← sub_apply, ← map_sub, Real.norm_eq_abs, ← Submodule.norm_coe]
    exact abs_apply_le_of_apply_le B hB (u - w_h) v_h.1
  linarith

/-- A priori bound on the minimal discrete Riesz residual under exact discrete Dirichlet lifting:
`‖r_h(u(W_h))‖ ≤ inf_{w_h ∈ W_h} 4 * γ * ‖u - w_h‖`. -/
theorem norm_rieszResidual_feMinSol_le_sInf {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h) :
    ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ ≤
      sInf ((fun w_h : U ↦ 4 * γ * ‖u - w_h‖) '' (W_h : Set U)) := by
  refine le_csInf ⟨_, ⟨0, W_h.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨w_h, hw_h, rfl⟩
  have hshift := rieszResidual_add_sub_feMinSol_le hβ hγ hB hlift hw_h
  have hnn : 0 ≤ β * ‖feMinSol B ℓbar W_h V_h hβ - w_h‖ :=
    mul_nonneg hβ.pos.le (norm_nonneg _)
  linarith

/-- Quasi-optimal trial a priori error bound under exact discrete Dirichlet lifting:
`‖u - u(W_h)‖ ≤ (1 + 4 * γ / β) * inf_{w_h ∈ W_h} ‖u - w_h‖`. -/
theorem norm_sub_feMinSol_le_sInf {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h) :
    ‖u - feMinSol B ℓbar W_h V_h hβ‖ ≤
      (1 + 4 * γ / β) * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (W_h : Set U)) := by
  have hC : 0 < 1 + 4 * γ / β := by
    have : 0 ≤ 4 * γ / β := div_nonneg (by linarith) hβ.pos.le
    linarith
  rw [← div_le_iff₀' hC]
  refine le_csInf ⟨_, ⟨0, W_h.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨w_h, hw_h, rfl⟩
  rw [div_le_iff₀' hC]
  set u_h := feMinSol B ℓbar W_h V_h hβ
  have hshift := rieszResidual_add_sub_feMinSol_le hβ hγ hB hlift hw_h
  have hsub : ‖u_h - w_h‖ ≤ (4 * γ / β) * ‖u - w_h‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ.pos, mul_comm]
    linarith [norm_nonneg (rieszResidual B ℓbar V_h u_h)]
  calc ‖u - u_h‖ = ‖(u - w_h) - (u_h - w_h)‖ := by congr 1; abel
    _ ≤ ‖u - w_h‖ + ‖u_h - w_h‖ := norm_sub_le _ _
    _ ≤ ‖u - w_h‖ + (4 * γ / β) * ‖u - w_h‖ := by linarith
    _ = (1 + 4 * γ / β) * ‖u - w_h‖ := by ring

/-- Strang-lifted shifted error estimate: when the discrete Dirichlet lifting `ubar_h` differs
from `ubar` (`∀ v_h ∈ V_h, ℓbar v_h = B u v_h + B (ubar - ubar_h) v_h`), every `w_h ∈ W_h` satisfies
`‖r_h(u(W_h))‖ + β * ‖u(W_h) - w_h‖ ≤ 4 * γ * (‖u - w_h‖ + ‖ubar - ubar_h‖)`. -/
theorem rieszResidual_add_sub_feMinSol_le_lifted {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖) {u ubar ubar_h : U}
    (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h + B (ubar - ubar_h) v_h)
    {w_h : U} (hw_h : w_h ∈ W_h) :
    ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ +
        β * ‖feMinSol B ℓbar W_h V_h hβ - w_h‖ ≤
      4 * γ * (‖u - w_h‖ + ‖ubar - ubar_h‖) := by
  obtain ⟨hu_shift, hr_shift⟩ := feMinSol_sub_eq hβ hw_h
  rw [hu_shift, hr_shift]
  have hstab := rieszResidual_add_mul_norm_feMinSol_le B (ℓbar - B w_h) W_h V_h hβ
  have hdual : ‖(ℓbar - B w_h).comp V_h.subtypeL‖ ≤ γ * (‖u - w_h‖ + ‖ubar - ubar_h‖) := by
    refine ((ℓbar - B w_h).comp V_h.subtypeL).opNorm_le_bound
      (mul_nonneg hγ (add_nonneg (norm_nonneg _) (norm_nonneg _))) fun v_h ↦ ?_
    change ‖ℓbar v_h.1 - B w_h v_h.1‖ ≤ γ * (‖u - w_h‖ + ‖ubar - ubar_h‖) * ‖v_h‖
    have hval : ℓbar v_h.1 - B w_h v_h.1 = B ((u - w_h) + (ubar - ubar_h)) v_h.1 := by
      simp only [hlift v_h.1 v_h.2, map_add, map_sub, add_apply, sub_apply]
      ring
    rw [hval, Real.norm_eq_abs, ← Submodule.norm_coe]
    calc |B ((u - w_h) + (ubar - ubar_h)) v_h.1|
        ≤ γ * ‖(u - w_h) + (ubar - ubar_h)‖ * ‖v_h.1‖ :=
          abs_apply_le_of_apply_le B hB _ _
      _ ≤ γ * (‖u - w_h‖ + ‖ubar - ubar_h‖) * ‖v_h.1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) hγ) (norm_nonneg _)
  linarith

/-- Strang-lifted trial error estimate under non-exact discrete Dirichlet lifting:
`‖u - u(W_h)‖ ≤ (1 + 4 * γ / β) * inf_{w_h ∈ W_h} ‖u - w_h‖ + (4 * γ / β) * ‖ubar - ubar_h‖`. -/
theorem norm_sub_feMinSol_le_sInf_lifted {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖) {u ubar ubar_h : U}
    (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h + B (ubar - ubar_h) v_h) :
    ‖u - feMinSol B ℓbar W_h V_h hβ‖ ≤
      (1 + 4 * γ / β) * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (W_h : Set U)) +
        (4 * γ / β) * ‖ubar - ubar_h‖ := by
  have hC : 0 < 1 + 4 * γ / β := by
    have : 0 ≤ 4 * γ / β := div_nonneg (by linarith) hβ.pos.le
    linarith
  suffices h : (‖u - feMinSol B ℓbar W_h V_h hβ‖ - (4 * γ / β) * ‖ubar - ubar_h‖) /
      (1 + 4 * γ / β) ≤ sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (W_h : Set U)) by
    rw [div_le_iff₀' hC] at h
    linarith
  refine le_csInf ⟨_, ⟨0, W_h.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨w_h, hw_h, rfl⟩
  rw [div_le_iff₀' hC]
  set u_h := feMinSol B ℓbar W_h V_h hβ
  have hshift := rieszResidual_add_sub_feMinSol_le_lifted hβ hγ hB hlift hw_h
  have hsub : ‖u_h - w_h‖ ≤ (4 * γ / β) * (‖u - w_h‖ + ‖ubar - ubar_h‖) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ.pos, mul_comm]
    linarith [norm_nonneg (rieszResidual B ℓbar V_h u_h)]
  calc ‖u - u_h‖ - (4 * γ / β) * ‖ubar - ubar_h‖
      ≤ ‖(u - w_h) - (u_h - w_h)‖ - (4 * γ / β) * ‖ubar - ubar_h‖ := by
        have heq : u - u_h = (u - w_h) - (u_h - w_h) := by abel
        rw [heq]
    _ ≤ ‖u - w_h‖ + ‖u_h - w_h‖ - (4 * γ / β) * ‖ubar - ubar_h‖ := by
        linarith [norm_sub_le (u - w_h) (u_h - w_h)]
    _ ≤ (1 + 4 * γ / β) * ‖u - w_h‖ := by linarith

/-- When `finrank ℝ U_h = finrank ℝ V_h`, the discrete minimal residual solution on `U_h × V_h` has
zero discrete Riesz residual and coincides with the Petrov–Galerkin finite element solution. -/
theorem feMinSol_eq_petrovGalerkin_of_finrank_eq (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hdim : Module.finrank ℝ U_h = Module.finrank ℝ V_h) :
    rieszResidual B ℓbar V_h (feMinSol B ℓbar U_h V_h hβ) = 0 ∧
      IsPetrovGalerkinSol B ℓbar U_h V_h (feMinSol B ℓbar U_h V_h hβ) := by
  let B_h := B.bilinearComp U_h.subtypeL V_h.subtypeL
  have hnd : B_h.IsAdjointNondegenerate := B_h.isAdjointNondegenerate_of_finrank_eq hβ hdim
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff] at hnd
  set r_h := rieszResidual B ℓbar V_h (feMinSol B ℓbar U_h V_h hβ)
  have hr_sub : (⟨r_h, rieszResidual_mem B ℓbar V_h _⟩ : V_h) = 0 :=
    hnd ⟨r_h, rieszResidual_mem B ℓbar V_h _⟩ fun w ↦
      apply_rieszResidual_feMinSol_eq_zero B ℓbar U_h V_h hβ w.2
  have hr0 : r_h = 0 := congrArg Subtype.val hr_sub
  exact ⟨hr0, (rieszResidual_eq_zero_iff (feMinSol_mem B ℓbar U_h V_h hβ)).mp hr0⟩

end WellPosedness

/-! ### 2. Residual Difference Bounds, Sharp Bounds, and Subspace Quasiminimisers (Props 3.3–3.4) -/

section SubspaceQuasiminimiser

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private lemma norm_rieszResidual_sub_eq_norm_feResidual_sub (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U) [CompleteSpace V_h] (u₁ u₂ : U) :
    ‖rieszResidual B ℓbar V_h u₁ - rieszResidual B ℓbar V_h u₂‖ =
      ‖feResidual B ℓbar V_h u₁ - feResidual B ℓbar V_h u₂‖ := by
  rw [rieszResidual_def, rieszResidual_def, ← map_sub, ← map_sub, Submodule.coe_subtypeL,
    Submodule.coe_subtype, Submodule.norm_coe, LinearIsometryEquiv.norm_map]

/-- Two-sided discrete Riesz residual difference bounds on `U_h`: for any `u₁, u₂ ∈ U_h`,
`β * ‖u₁ - u₂‖ ≤ ‖r_h(u₁) - r_h(u₂)‖ ≤ γ * ‖u₁ - u₂‖`. -/
theorem rieszResidual_sub_bounds {B : U →L[ℝ] U →L[ℝ] ℝ} (ℓbar : StrongDual ℝ U)
    {U_h V_h : Submodule ℝ U} [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u₁ u₂ : U} (hu₁ : u₁ ∈ U_h) (hu₂ : u₂ ∈ U_h) :
    β * ‖u₁ - u₂‖ ≤ ‖rieszResidual B ℓbar V_h u₁ - rieszResidual B ℓbar V_h u₂‖ ∧
      ‖rieszResidual B ℓbar V_h u₁ - rieszResidual B ℓbar V_h u₂‖ ≤ γ * ‖u₁ - u₂‖ := by
  rw [norm_rieszResidual_sub_eq_norm_feResidual_sub, feResidual_sub]
  let δ : U_h := ⟨u₂ - u₁, U_h.sub_mem hu₂ hu₁⟩
  have hBδ : (B (u₂ - u₁)).comp V_h.subtypeL = (B.bilinearComp U_h.subtypeL V_h.subtypeL) δ := by
    ext v_h; rfl
  refine ⟨?_, ?_⟩
  · rw [hBδ, norm_sub_rev u₁ u₂]
    exact hβ.mul_norm_le δ
  · refine ((B (u₂ - u₁)).comp V_h.subtypeL).opNorm_le_bound
      (mul_nonneg hγ (norm_nonneg _)) fun v_h ↦ ?_
    change ‖B (u₂ - u₁) v_h.1‖ ≤ γ * ‖u₁ - u₂‖ * ‖v_h‖
    rw [Real.norm_eq_abs, ← Submodule.norm_coe, norm_sub_rev u₁ u₂]
    exact abs_apply_le_of_apply_le B hB (u₂ - u₁) v_h.1

/-- Sharp Hilbert-projection residual bound: under exact discrete Dirichlet lifting,
`‖r_h(u(W_h))‖ ≤ γ * ‖u - w_h‖` for every `w_h ∈ W_h`. -/
theorem norm_rieszResidual_feMinSol_le_sharp {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h) {w_h : U} (hw_h : w_h ∈ W_h) :
    ‖rieszResidual B ℓbar V_h (feMinSol B ℓbar W_h V_h hβ)‖ ≤ γ * ‖u - w_h‖ := by
  refine (norm_rieszResidual_feMinSol_le B ℓbar W_h V_h hβ hw_h).trans ?_
  rw [norm_rieszResidual_eq_norm_feResidual]
  refine (feResidual B ℓbar V_h w_h).opNorm_le_bound
    (mul_nonneg hγ (norm_nonneg _)) fun v_h ↦ ?_
  rw [feResidual_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, hlift v_h.1 v_h.2,
    ← sub_apply, ← map_sub, Real.norm_eq_abs, ← Submodule.norm_coe]
  exact abs_apply_le_of_apply_le B hB (u - w_h) v_h.1

/-- Sharp Hilbert-projection trial error bound: under exact discrete Dirichlet lifting,
`‖u - u(W_h)‖ ≤ (1 + γ / β) * ‖u - w_h‖` for every `w_h ∈ W_h`. -/
theorem norm_sub_feMinSol_le_sharp {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ : ℝ}
    (hβ : (B.bilinearComp W_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h) {w_h : U} (hw_h : w_h ∈ W_h) :
    ‖u - feMinSol B ℓbar W_h V_h hβ‖ ≤ (1 + γ / β) * ‖u - w_h‖ := by
  set u_h := feMinSol B ℓbar W_h V_h hβ
  have hrw : ‖rieszResidual B ℓbar V_h w_h‖ ≤ γ * ‖u - w_h‖ := by
    rw [norm_rieszResidual_eq_norm_feResidual]
    refine (feResidual B ℓbar V_h w_h).opNorm_le_bound
      (mul_nonneg hγ (norm_nonneg _)) fun v_h ↦ ?_
    rw [feResidual_apply, Submodule.coe_subtypeL, Submodule.coe_subtype, hlift v_h.1 v_h.2,
      ← sub_apply, ← map_sub, Real.norm_eq_abs, ← Submodule.norm_coe]
    exact abs_apply_le_of_apply_le B hB (u - w_h) v_h.1
  have hpyth := rieszResidual_norm_sq_eq_add_sub_sq B ℓbar W_h V_h hβ hw_h
  have hdiff_le : ‖rieszResidual B ℓbar V_h u_h - rieszResidual B ℓbar V_h w_h‖ ≤
      ‖rieszResidual B ℓbar V_h w_h‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg ‖rieszResidual B ℓbar V_h u_h‖]
  have hlow := (rieszResidual_sub_bounds ℓbar hβ hγ hB
    (feMinSol_mem B ℓbar W_h V_h hβ) hw_h).1
  have hsub : ‖u_h - w_h‖ ≤ (γ / β) * ‖u - w_h‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ.pos, mul_comm]
    exact hlow.trans (hdiff_le.trans hrw)
  calc ‖u - u_h‖ = ‖(u - w_h) - (u_h - w_h)‖ := by congr 1; abel
    _ ≤ ‖u - w_h‖ + ‖u_h - w_h‖ := norm_sub_le _ _
    _ ≤ ‖u - w_h‖ + (γ / β) * ‖u - w_h‖ := by linarith
    _ = (1 + γ / β) * ‖u - w_h‖ := by ring

/-- Subspace quasiminimiser approximation factor `ρ = 1 + 4 * γ / β + 8 * γ * β`. -/
def feinnRho (γ β : ℝ) : ℝ :=
  1 + 4 * γ / β + 8 * γ * β

lemma feinnRho_def (γ β : ℝ) :
    feinnRho γ β = 1 + 4 * γ / β + 8 * γ * β := by rfl

/-- For `0 ≤ γ` and `0 < β`, the sharp subspace constant `1 + 3 * γ / β` is bounded above by
`feinnRho γ β`. -/
theorem one_add_three_mul_div_le_feinnRho {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β) :
    1 + 3 * γ / β ≤ feinnRho γ β := by
  rw [feinnRho_def]
  have hdiv : 3 * γ / β ≤ 4 * γ / β :=
    div_le_div_of_nonneg_right (by linarith) hβ.le
  have hprod : 0 ≤ 8 * γ * β := by positivity
  linarith

/-- Sharp subspace quasiminimiser error bound with constant `1 + 3 * γ / β`: for `y_h ∈ U_h` and
any complete subspace `W_h ≤ U_h` with `‖r_h(y_h)‖ ≤ ‖r_h(u(W_h))‖ + ε`, exact discrete Dirichlet
lifting yields `‖u - y_h‖ ≤ (1 + 3 * γ / β) * inf_{w_h ∈ W_h} ‖u - w_h‖ + ε / β`. -/
theorem subspace_quasiminimiser_error_sharp {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ ε : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hWU : W_h ≤ U_h) {y_h : U} (hy_h : y_h ∈ U_h)
    (hres : ‖rieszResidual B ℓbar V_h y_h‖ ≤
      ‖rieszResidual B ℓbar V_h
        (feMinSol B ℓbar W_h V_h (satisfiesInfSupWith_subspace hβ hWU))‖ + ε)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h) :
    ‖u - y_h‖ ≤
      (1 + 3 * γ / β) * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (W_h : Set U)) + ε / β := by
  let hβW := satisfiesInfSupWith_subspace hβ hWU
  set u_W := feMinSol B ℓbar W_h V_h hβW
  have hu_W_mem : u_W ∈ U_h := hWU (feMinSol_mem B ℓbar W_h V_h hβW)
  have hK : 0 < 1 + 3 * γ / β := by
    have : 0 ≤ 3 * γ / β := div_nonneg (by linarith) hβ.pos.le
    linarith
  suffices h : (‖u - y_h‖ - ε / β) / (1 + 3 * γ / β) ≤
      sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (W_h : Set U)) by
    rw [div_le_iff₀' hK] at h
    linarith
  refine le_csInf ⟨_, ⟨0, W_h.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨w_h, hw_h, rfl⟩
  dsimp only
  rw [div_le_iff₀' hK]
  have hy_sub : β * ‖y_h - u_W‖ ≤ 2 * γ * ‖u - w_h‖ + ε := by
    have hlow := (rieszResidual_sub_bounds ℓbar hβ hγ hB hy_h hu_W_mem).1
    have htri := norm_sub_le (rieszResidual B ℓbar V_h y_h) (rieszResidual B ℓbar V_h u_W)
    have hrW := norm_rieszResidual_feMinSol_le_sharp hβW hγ hB hlift hw_h
    linarith
  have hy_div : ‖y_h - u_W‖ ≤ (2 * γ / β) * ‖u - w_h‖ + ε / β := by
    have h1 : ‖y_h - u_W‖ ≤ (2 * γ * ‖u - w_h‖ + ε) / β :=
      (le_div_iff₀ hβ.pos).mpr (by linarith)
    have h2 : (2 * γ * ‖u - w_h‖ + ε) / β = (2 * γ / β) * ‖u - w_h‖ + ε / β := by ring
    linarith
  have huW_err : ‖u - u_W‖ ≤ (1 + γ / β) * ‖u - w_h‖ :=
    norm_sub_feMinSol_le_sharp hβW hγ hB hlift hw_h
  have htri_u : ‖u - y_h‖ ≤ ‖u - u_W‖ + ‖y_h - u_W‖ := by
    calc ‖u - y_h‖ = ‖(u - u_W) - (y_h - u_W)‖ := by congr 1; abel
      _ ≤ ‖u - u_W‖ + ‖y_h - u_W‖ := norm_sub_le _ _
  have hcomb : (1 + γ / β) * ‖u - w_h‖ + (2 * γ / β) * ‖u - w_h‖ =
      (1 + 3 * γ / β) * ‖u - w_h‖ := by ring
  linarith

/-- Subspace quasiminimiser error bound with approximation factor `feinnRho γ β`: for `y_h ∈ U_h`
and any complete subspace `W_h ≤ U_h` satisfying `‖r_h(y_h)‖ ≤ ‖r_h(u(W_h))‖ + ε` (holding for all
`ε : ℝ`, and in particular for `0 ≤ ε`), exact discrete Dirichlet lifting gives
`‖u - y_h‖ ≤ feinnRho γ β * inf_{w_h ∈ W_h} ‖u - w_h‖ + ε / β`. -/
theorem subspace_quasiminimiser_error {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h W_h V_h : Submodule ℝ U} [CompleteSpace W_h] [CompleteSpace V_h] {β γ ε : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    (hWU : W_h ≤ U_h) {y_h : U} (hy_h : y_h ∈ U_h)
    (hres : ‖rieszResidual B ℓbar V_h y_h‖ ≤
      ‖rieszResidual B ℓbar V_h
        (feMinSol B ℓbar W_h V_h (satisfiesInfSupWith_subspace hβ hWU))‖ + ε)
    (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h) :
    ‖u - y_h‖ ≤
      feinnRho γ β * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (W_h : Set U)) + ε / β := by
  have hsharp := subspace_quasiminimiser_error_sharp hβ hWU hy_h hres hγ hB hlift
  have hinf_nn : 0 ≤ sInf ((fun w_h : U ↦ ‖u - w_h‖) '' (W_h : Set U)) := by
    apply Real.sInf_nonneg
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  have hle := mul_le_mul_of_nonneg_right (one_add_three_mul_div_le_feinnRho hγ hβ.pos) hinf_nn
  linarith

end SubspaceQuasiminimiser

/-! ### 3. Last-Layer Solutions, Closure Attainment, and Theorem 3.7 -/

section FEINNError

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Any submodule `W_h ≤ U_h` of a finite-dimensional real subspace `U_h` is complete. -/
theorem completeSpace_of_le_finiteDimensional {W_h U_h : Submodule ℝ U}
    [FiniteDimensional ℝ U_h] (hWU : W_h ≤ U_h) : CompleteSpace W_h := by
  have : FiniteDimensional ℝ W_h :=
    Module.Finite.of_injective (Submodule.inclusion hWU) (Submodule.inclusion_injective hWU)
  infer_instance

/-- Set `M_h = { u_h(S_h(θ_{hl})) : θ_{hl} }` of minimal residual solutions over all interpolated
last-layer subspaces `S_h(θ_{hl}) ≤ U_h`. -/
def lastLayerSolSet (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} (ws : List ℕ) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h) : Set U :=
  Set.range fun θ_hl : HiddenParams d ws ↦
    let _ : CompleteSpace (interpLastLayerSpace θ_hl ρ π_h) :=
      completeSpace_of_le_finiteDimensional (interpLastLayerSpace_le θ_hl ρ hπ)
    feMinSol B ℓbar (interpLastLayerSpace θ_hl ρ π_h) V_h
      (satisfiesInfSupWith_subspace hβ (interpLastLayerSpace_le θ_hl ρ hπ))

lemma lastLayerSolSet_def (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} (ws : List ℕ) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h) :
    lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ =
      Set.range fun θ_hl : HiddenParams d ws ↦
        let _ : CompleteSpace (interpLastLayerSpace θ_hl ρ π_h) :=
          completeSpace_of_le_finiteDimensional (interpLastLayerSpace_le θ_hl ρ hπ)
        feMinSol B ℓbar (interpLastLayerSpace θ_hl ρ π_h) V_h
          (satisfiesInfSupWith_subspace hβ (interpLastLayerSpace_le θ_hl ρ hπ)) := by rfl

@[simp]
lemma mem_lastLayerSolSet_iff {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    {hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β}
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} {hπ : ∀ f, π_h f ∈ U_h} {u_h : U} :
    u_h ∈ lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ ↔
      ∃ θ_hl : HiddenParams d ws,
        (let _ : CompleteSpace (interpLastLayerSpace θ_hl ρ π_h) :=
          completeSpace_of_le_finiteDimensional (interpLastLayerSpace_le θ_hl ρ hπ)
        feMinSol B ℓbar (interpLastLayerSpace θ_hl ρ π_h) V_h
          (satisfiesInfSupWith_subspace hβ (interpLastLayerSpace_le θ_hl ρ hπ))) = u_h := by rfl

/-- Every last-layer minimal residual solution lies in `interpManifold d ws ρ π_h`. -/
theorem lastLayerSolSet_subset_interpManifold (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} (ws : List ℕ) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h) :
    lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ ⊆ interpManifold d ws ρ π_h := by
  rintro _ ⟨θ_hl, rfl⟩
  rw [interpManifold_eq_iUnion_interpLastLayerSpace]
  let : CompleteSpace (interpLastLayerSpace θ_hl ρ π_h) :=
    completeSpace_of_le_finiteDimensional (interpLastLayerSpace_le θ_hl ρ hπ)
  exact Set.mem_iUnion.mpr ⟨θ_hl, feMinSol_mem B ℓbar (interpLastLayerSpace θ_hl ρ π_h) V_h _⟩

/-- `lastLayerSolSet` is nonempty for every architecture `(d, ws)`. -/
theorem lastLayerSolSet_nonempty (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (U_h V_h : Submodule ℝ U) [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} (ws : List ℕ) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h) :
    (lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ).Nonempty :=
  ⟨_, ⟨default, rfl⟩⟩

/-- Equality of discrete Riesz residual infima over the neural network manifold `N` and its
interpolated image `N_h`:
`inf_{w_N ∈ N} ‖r_h(π_h(w_N))‖ = inf_{w_h ∈ N_h} ‖r_h(w_h)‖`. -/
theorem sInf_rieszResidual_nnManifold_eq_interpManifold (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (V_h : Submodule ℝ U) [CompleteSpace V_h]
    (d : ℕ) (ws : List ℕ) (ρ : ℝ → ℝ) (π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U) :
    sInf ((fun w_N ↦ ‖rieszResidual B ℓbar V_h (π_h w_N)‖) '' nnManifold d ws ρ) =
      sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' interpManifold d ws ρ π_h) := by
  rw [interpManifold_def, Set.image_image]

/-- Equality of discrete Riesz residual infima over the interpolated manifold `N_h` and the set
`M_h` of last-layer subspace minimal residual solutions:
`inf_{w_h ∈ N_h} ‖r_h(w_h)‖ = inf_{u_h ∈ M_h} ‖r_h(u_h)‖`. -/
theorem sInf_rieszResidual_interpManifold_eq_lastLayerSolSet (B : U →L[ℝ] U →L[ℝ] ℝ)
    (ℓbar : StrongDual ℝ U) (U_h V_h : Submodule ℝ U) [FiniteDimensional ℝ U_h]
    [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} (ws : List ℕ) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h) :
    sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' interpManifold d ws ρ π_h) =
      sInf ((fun u_h : U ↦ ‖rieszResidual B ℓbar V_h u_h‖) ''
        lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ) := by
  let g : U → ℝ := fun w_h ↦ ‖rieszResidual B ℓbar V_h w_h‖
  have hbdd_N : BddBelow (g '' interpManifold d ws ρ π_h) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  have hbdd_M : BddBelow (g '' lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · exact csInf_le_csInf hbdd_N
      ((lastLayerSolSet_nonempty B ℓbar U_h V_h hβ ws ρ hπ).image g)
      (Set.image_mono (lastLayerSolSet_subset_interpManifold B ℓbar U_h V_h hβ ws ρ hπ))
  · refine le_csInf ((interpManifold_nonempty d ws ρ π_h).image g) ?_
    rintro _ ⟨w_h, hw_h, rfl⟩
    rw [interpManifold_eq_iUnion_interpLastLayerSpace] at hw_h
    rcases Set.mem_iUnion.mp hw_h with ⟨θ_hl, hw_mem⟩
    let : CompleteSpace (interpLastLayerSpace θ_hl ρ π_h) :=
      completeSpace_of_le_finiteDimensional (interpLastLayerSpace_le θ_hl ρ hπ)
    let hβθ := satisfiesInfSupWith_subspace hβ (interpLastLayerSpace_le θ_hl ρ hπ)
    let u_θ := feMinSol B ℓbar (interpLastLayerSpace θ_hl ρ π_h) V_h hβθ
    have hu_mem : u_θ ∈ lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ := ⟨θ_hl, rfl⟩
    exact (csInf_le hbdd_M ⟨u_θ, hu_mem, rfl⟩).trans
      (norm_rieszResidual_feMinSol_le B ℓbar (interpLastLayerSpace θ_hl ρ π_h) V_h hβθ hw_mem)

private lemma sInf_rieszResidual_closure_eq (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U)
    (V_h : Submodule ℝ U) [CompleteSpace V_h] {S : Set U} (hne : S.Nonempty) :
    sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' closure S) =
      sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' S) := by
  let g : U → ℝ := fun w_h ↦ ‖rieszResidual B ℓbar V_h w_h‖
  have hcont : Continuous g := continuous_norm.comp (continuous_rieszResidual B ℓbar V_h)
  have hbdd_cl : BddBelow (g '' closure S) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  have hbdd_S : BddBelow (g '' S) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · exact csInf_le_csInf hbdd_cl (hne.image g) (Set.image_mono subset_closure)
  · refine le_csInf (hne.closure.image g) ?_
    rintro _ ⟨w_h, hw_h, rfl⟩
    have hmem : g w_h ∈ closure (g '' S) :=
      image_closure_subset_closure_image hcont ⟨w_h, hw_h, rfl⟩
    exact mem_closure_iff_seq_limit.mp hmem |>.elim fun seq ⟨hseq, hlim⟩ ↦
      ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ csInf_le hbdd_S (hseq n))

private lemma exists_mem_closure_eq_sInf_rieszResidual {B : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓbar : StrongDual ℝ U) {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h]
    [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {S : Set U} (hne : S.Nonempty) (hSU : S ⊆ (U_h : Set U)) :
    ∃ u_h ∈ closure S,
      ‖rieszResidual B ℓbar V_h u_h‖ =
        sInf ((fun w_h : U ↦ ‖rieszResidual B ℓbar V_h w_h‖) '' closure S) := by
  have hclosed_U : IsClosed (U_h : Set U) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace U_h)).isClosed
  have hcl_sub : closure S ⊆ (U_h : Set U) := closure_minimal hSU hclosed_U
  obtain ⟨s₀, hs₀⟩ := hne
  let z₀ : U_h := ⟨s₀, hSU hs₀⟩
  let C : Set U_h := (Subtype.val : U_h → U) ⁻¹' closure S
  let f : U_h → ℝ := fun z ↦ ‖rieszResidual B ℓbar V_h z.1‖
  have hf_cont : Continuous f :=
    continuous_norm.comp ((continuous_rieszResidual B ℓbar V_h).comp continuous_subtype_val)
  let K : Set U_h := C ∩ {z : U_h | f z ≤ f z₀}
  have hz₀_C : z₀ ∈ C := subset_closure hs₀
  have hfz₀ : z₀ ∈ {z : U_h | f z ≤ f z₀} := show f z₀ ≤ f z₀ from le_rfl
  have hK_ne : K.Nonempty := ⟨z₀, hz₀_C, hfz₀⟩
  have hK_closed : IsClosed K :=
    (isClosed_closure.preimage continuous_subtype_val).inter (isClosed_le hf_cont continuous_const)
  have hK_ball : K ⊆ Metric.closedBall z₀ ((2 * f z₀) / β) := by
    rintro z ⟨-, hfz⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlow : β * ‖z - z₀‖ ≤ ‖rieszResidual B ℓbar V_h z.1 - rieszResidual B ℓbar V_h z₀.1‖ := by
      rw [norm_rieszResidual_sub_eq_norm_feResidual_sub, feResidual_sub]
      have heq : (B (z₀.1 - z.1)).comp V_h.subtypeL =
          (B.bilinearComp U_h.subtypeL V_h.subtypeL) (z₀ - z) := by
        ext v_h; rfl
      rw [heq, norm_sub_rev z z₀]
      exact hβ.mul_norm_le (z₀ - z)
    have htri : ‖rieszResidual B ℓbar V_h z.1 - rieszResidual B ℓbar V_h z₀.1‖ ≤ 2 * f z₀ := by
      have h := norm_sub_le (rieszResidual B ℓbar V_h z.1) (rieszResidual B ℓbar V_h z₀.1)
      change ‖rieszResidual B ℓbar V_h z.1‖ ≤ ‖rieszResidual B ℓbar V_h z₀.1‖ at hfz
      change _ ≤ 2 * ‖rieszResidual B ℓbar V_h z₀.1‖
      linarith
    exact (le_div_iff₀ hβ.pos).mpr (by linarith)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall z₀ ((2 * f z₀) / β)).of_isClosed_subset hK_closed hK_ball
  obtain ⟨z_min, hz_min_K, hz_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
  refine ⟨z_min.1, hz_min_K.1, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, z_min.1, hz_min_K.1, rfl⟩ ?_
    rintro _ ⟨w_h, hw_h, rfl⟩
    let z : U_h := ⟨w_h, hcl_sub hw_h⟩
    by_cases hle : f z ≤ f z₀
    · exact hz_min ⟨hw_h, hle⟩
    · exact (hz_min ⟨hz₀_C, hfz₀⟩).trans (le_of_not_ge hle)
  · exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨z_min.1, hz_min_K.1, rfl⟩

/-- Attainment of `feinnInfLoss` on `closure (interpManifold d ws ρ π_h)` inside a
finite-dimensional inf–sup stable trial space `U_h`. -/
theorem exists_mem_closure_interpManifold_eq_feinnInfLoss {B : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓbar : StrongDual ℝ U) {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h]
    [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} (ws : List ℕ) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h) :
    ∃ u_h ∈ closure (interpManifold d ws ρ π_h),
      ‖rieszResidual B ℓbar V_h u_h‖ = feinnInfLoss B ℓbar V_h d ws ρ π_h := by
  have hsub : interpManifold d ws ρ π_h ⊆ (U_h : Set U) := by
    intro w_h hw_h
    rw [mem_interpManifold_iff] at hw_h
    rcases hw_h with ⟨w, -, rfl⟩
    exact hπ w
  rw [feinnInfLoss_def]
  exact exists_mem_closure_eq_sInf_rieszResidual ℓbar hβ (interpManifold_nonempty d ws ρ π_h) hsub

/-- Subsequential iterate convergence in `U_h`: for any finite-dimensional inf–sup stable trial
subspace `U_h ≤ U` and any sequence of `ε_k`-quasiminimisers `u_seq k` with `ε_k → 0`, the
interpolated iterates `π_h (u_seq k)` admit a strictly monotone subsequence converging in `U` to an
element `u_star ∈ closure (interpManifold d ws ρ π_h)` attaining `feinnInfLoss`. -/
theorem exists_subseq_tendsto_closure_of_quasiminimiser_seq {B : U →L[ℝ] U →L[ℝ] ℝ}
    {ℓbar : StrongDual ℝ U} {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h]
    [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {ε : ℕ → ℝ} {u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ k, IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h (ε k) (u_seq k))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∃ u_star ∈ closure (interpManifold d ws ρ π_h), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      ‖rieszResidual B ℓbar V_h u_star‖ = feinnInfLoss B ℓbar V_h d ws ρ π_h ∧
      Filter.Tendsto (fun k ↦ π_h (u_seq (φ k))) Filter.atTop (nhds u_star) := by
  let z : ℕ → U_h := fun k ↦ ⟨π_h (u_seq k), hπ (u_seq k)⟩
  set L_star := feinnInfLoss B ℓbar V_h d ws ρ π_h
  have hloss_lim : Filter.Tendsto (fun k ↦ feinnLoss B ℓbar V_h π_h (u_seq k)) Filter.atTop
      (nhds L_star) :=
    tendsto_feinnLoss_of_quasiminimiser_seq B ℓbar V_h d ws ρ π_h hq hε
  have hev : ∀ᶠ k in Filter.atTop, feinnLoss B ℓbar V_h π_h (u_seq k) < L_star + 1 :=
    hloss_lim.eventually (Iio_mem_nhds (lt_add_one L_star))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let R : ℝ := (L_star + 1 + feinnLoss B ℓbar V_h π_h (u_seq 0)) / β
  have hmem_ball : ∀ k : ℕ, z (k + N₀) ∈ Metric.closedBall (z 0) R := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hlow : β * ‖z (k + N₀) - z 0‖ ≤
        ‖rieszResidual B ℓbar V_h (z (k + N₀)).1 - rieszResidual B ℓbar V_h (z 0).1‖ := by
      rw [norm_rieszResidual_sub_eq_norm_feResidual_sub, feResidual_sub]
      have heq : (B ((z 0).1 - (z (k + N₀)).1)).comp V_h.subtypeL =
          (B.bilinearComp U_h.subtypeL V_h.subtypeL) (z 0 - z (k + N₀)) := by
        ext v_h; rfl
      rw [heq, norm_sub_rev (z (k + N₀)) (z 0)]
      exact hβ.mul_norm_le (z 0 - z (k + N₀))
    have htri := norm_sub_le
      (rieszResidual B ℓbar V_h (z (k + N₀)).1) (rieszResidual B ℓbar V_h (z 0).1)
    have hlk : ‖rieszResidual B ℓbar V_h (z (k + N₀)).1‖ ≤ L_star + 1 := by
      have hlt := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
      rw [feinnLoss_def] at hlt
      exact hlt.le
    have hl0 : ‖rieszResidual B ℓbar V_h (z 0).1‖ = feinnLoss B ℓbar V_h π_h (u_seq 0) :=
      (feinnLoss_def B ℓbar V_h π_h (u_seq 0)).symm
    exact (le_div_iff₀ hβ.pos).mpr (by linarith)
  obtain ⟨z_star, -, ψ, hψ, hz_lim⟩ :=
    (isCompact_closedBall (z 0) R).tendsto_subseq hmem_ball
  let φ : ℕ → ℕ := fun k ↦ ψ k + N₀
  have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N₀
  have hu_lim : Filter.Tendsto (fun k ↦ π_h (u_seq (φ k))) Filter.atTop (nhds z_star.1) :=
    (continuous_subtype_val.tendsto z_star).comp hz_lim
  have hu_cl : z_star.1 ∈ closure (interpManifold d ws ρ π_h) :=
    mem_closure_of_tendsto hu_lim
      (Filter.Eventually.of_forall fun k ↦
        mem_interpManifold_iff.mpr ⟨u_seq (φ k), (isFEINNQuasiminimiser_iff.mp (hq (φ k))).1, rfl⟩)
  have hres_lim1 : Filter.Tendsto
      (fun k ↦ ‖rieszResidual B ℓbar V_h (π_h (u_seq (φ k)))‖) Filter.atTop
      (nhds ‖rieszResidual B ℓbar V_h z_star.1‖) :=
    ((continuous_norm.comp (continuous_rieszResidual B ℓbar V_h)).tendsto z_star.1).comp hu_lim
  have hres_lim2 : Filter.Tendsto
      (fun k ↦ ‖rieszResidual B ℓbar V_h (π_h (u_seq (φ k)))‖) Filter.atTop
      (nhds L_star) := by
    simpa [feinnLoss_def, Function.comp_def] using hloss_lim.comp hφ.tendsto_atTop
  exact ⟨z_star.1, hu_cl, φ, hφ, tendsto_nhds_unique hres_lim1 hres_lim2, hu_lim⟩

/-- Attainment of `feinnInfLoss` on `closure (lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ)`. -/
theorem exists_mem_closure_lastLayerSolSet_eq_feinnInfLoss {B : U →L[ℝ] U →L[ℝ] ℝ}
    (ℓbar : StrongDual ℝ U) {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h]
    [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} (ws : List ℕ) (ρ : ℝ → ℝ)
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h) :
    ∃ u_h ∈ closure (lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ),
      ‖rieszResidual B ℓbar V_h u_h‖ = feinnInfLoss B ℓbar V_h d ws ρ π_h := by
  have hsub : lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ ⊆ (U_h : Set U) := by
    refine (lastLayerSolSet_subset_interpManifold B ℓbar U_h V_h hβ ws ρ hπ).trans ?_
    intro w_h hw_h
    rw [mem_interpManifold_iff] at hw_h
    rcases hw_h with ⟨w, -, rfl⟩
    exact hπ w
  have hne := lastLayerSolSet_nonempty B ℓbar U_h V_h hβ ws ρ hπ
  obtain ⟨u_h, hu_h, heq⟩ := exists_mem_closure_eq_sInf_rieszResidual ℓbar hβ hne hsub
  refine ⟨u_h, hu_h, ?_⟩
  rw [heq, sInf_rieszResidual_closure_eq B ℓbar V_h hne,
    ← sInf_rieszResidual_interpManifold_eq_lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ,
    ← feinnInfLoss_eq_sInf_interpManifold]

/-- Sharp a priori error bound with constant `1 + 3 * γ / β` for FEINN `ε`-quasiminimisers: under
exact discrete Dirichlet lifting, any `ε`-quasiminimiser `u_N` satisfies
`‖u - π_h u_N‖ ≤ (1 + 3 * γ / β) * inf_{w_h ∈ N_h} ‖u - w_h‖ + ε / β`. -/
theorem feinn_quasiminimiser_error_sharp {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {γ : ℝ} (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h)
    {ε : ℝ} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N) :
    ‖u - π_h u_N‖ ≤
      (1 + 3 * γ / β) * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' interpManifold d ws ρ π_h) + ε / β := by
  have hK : 0 < 1 + 3 * γ / β := by
    have : 0 ≤ 3 * γ / β := div_nonneg (by linarith) hβ.pos.le
    linarith
  suffices h : (‖u - π_h u_N‖ - ε / β) / (1 + 3 * γ / β) ≤
      sInf ((fun w_h : U ↦ ‖u - w_h‖) '' interpManifold d ws ρ π_h) by
    rw [div_le_iff₀' hK] at h
    linarith
  obtain ⟨u_cl, -, hu_cl_eq⟩ := exists_mem_closure_lastLayerSolSet_eq_feinnInfLoss ℓbar hβ ws ρ hπ
  rw [isFEINNQuasiminimiser_iff, feinnLoss_def, ← hu_cl_eq] at hq
  refine le_csInf ((interpManifold_nonempty d ws ρ π_h).image _) ?_
  rintro _ ⟨w_h, hw_h, rfl⟩
  rw [div_le_iff₀' hK]
  rw [interpManifold_eq_iUnion_interpLastLayerSpace] at hw_h
  rcases Set.mem_iUnion.mp hw_h with ⟨θ_hl, hw_mem⟩
  let S_h := interpLastLayerSpace θ_hl ρ π_h
  have hS_le : S_h ≤ U_h := interpLastLayerSpace_le θ_hl ρ hπ
  let : CompleteSpace S_h := completeSpace_of_le_finiteDimensional hS_le
  let v_h := feMinSol B ℓbar S_h V_h (satisfiesInfSupWith_subspace hβ hS_le)
  have hv_mem : v_h ∈ lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ := ⟨θ_hl, rfl⟩
  have hcl_le : ‖rieszResidual B ℓbar V_h u_cl‖ ≤ ‖rieszResidual B ℓbar V_h v_h‖ := by
    rw [hu_cl_eq, feinnInfLoss_eq_sInf_interpManifold,
      sInf_rieszResidual_interpManifold_eq_lastLayerSolSet B ℓbar U_h V_h hβ ws ρ hπ]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨v_h, hv_mem, rfl⟩
  have hres : ‖rieszResidual B ℓbar V_h (π_h u_N)‖ ≤ ‖rieszResidual B ℓbar V_h v_h‖ + ε := by
    linarith [hq.2]
  have hsub := subspace_quasiminimiser_error_sharp hβ hS_le (hπ u_N) hres hγ hB hlift
  have hinf_le : sInf ((fun z : U ↦ ‖u - z‖) '' (S_h : Set U)) ≤ ‖u - w_h‖ :=
    csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨w_h, hw_mem, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hinf_le hK.le
  linarith

/-- Global a priori error bound for FEINN `ε`-quasiminimisers with approximation factor
`feinnRho γ β`: for any `ε` (in particular every `ε > 0`) and any `ε`-quasiminimiser `u_N` of the
FEINN loss, exact discrete Dirichlet lifting gives
`‖u - π_h u_N‖ ≤ feinnRho γ β * inf_{w_h ∈ N_h} ‖u - w_h‖ + ε / β`. -/
theorem feinn_quasiminimiser_error {B : U →L[ℝ] U →L[ℝ] ℝ} {ℓbar : StrongDual ℝ U}
    {U_h V_h : Submodule ℝ U} [FiniteDimensional ℝ U_h] [CompleteSpace V_h] {β : ℝ}
    (hβ : (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β)
    {d : ℕ} {ws : List ℕ} {ρ : ℝ → ℝ}
    {π_h : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] U} (hπ : ∀ f, π_h f ∈ U_h)
    {γ : ℝ} (hγ : 0 ≤ γ) (hB : ∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖)
    {u : U} (hlift : ∀ v_h ∈ V_h, ℓbar v_h = B u v_h)
    {ε : ℝ} {u_N : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : IsFEINNQuasiminimiser B ℓbar V_h d ws ρ π_h ε u_N) :
    ‖u - π_h u_N‖ ≤
      feinnRho γ β * sInf ((fun w_h : U ↦ ‖u - w_h‖) '' interpManifold d ws ρ π_h) + ε / β := by
  have hsharp := feinn_quasiminimiser_error_sharp hβ hπ hγ hB hlift hq
  have hinf_nn : 0 ≤ sInf ((fun w_h : U ↦ ‖u - w_h‖) '' interpManifold d ws ρ π_h) := by
    apply Real.sInf_nonneg
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  have hle := mul_le_mul_of_nonneg_right (one_add_three_mul_div_le_feinnRho hγ hβ.pos) hinf_nn
  linarith

end FEINNError

/-! ### 4. Counterexample to the Unrepaired `1 / β` Residual Scaling -/

section Counterexamples

private abbrev Euclid1D := EuclideanSpace ℝ (Fin 1)

private def halfInner1D : Euclid1D →L[ℝ] Euclid1D →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.realInnerForm Euclid1D

private lemma norm_single_zero_1D : ‖(EuclideanSpace.single 0 (1 : ℝ) : Euclid1D)‖ = 1 := by
  let e₀ : Euclid1D := EuclideanSpace.single 0 1
  have hsq : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e₀]
  nlinarith [norm_nonneg e₀, sq_nonneg (‖e₀‖ - 1)]

private lemma halfInner1D_continuousInfSup :
    halfInner1D.SatisfiesInfSupWith (1 / 2) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by norm_num, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hself : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ‖halfInner1D u‖ * ‖u‖ := by
      have happ : halfInner1D u u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        simp [halfInner1D]
      calc (1 / 2 : ℝ) * ‖u‖ ^ 2 = |halfInner1D u u| := by rw [happ, abs_of_nonneg (by positivity)]
        _ = ‖halfInner1D u u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖halfInner1D u‖ * ‖u‖ := (halfInner1D u).le_opNorm u
    nlinarith

private lemma halfInner1D_isAdjointNondegenerate :
    halfInner1D.IsAdjointNondegenerate :=
  halfInner1D.isAdjointNondegenerate_of_finrank_eq halfInner1D_continuousInfSup rfl

private lemma halfInner1D_infSup :
    (halfInner1D.bilinearComp (⊤ : Submodule ℝ Euclid1D).subtypeL
      (⊤ : Submodule ℝ Euclid1D).subtypeL).SatisfiesInfSupWith (1 / 2) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by norm_num, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let B_top := halfInner1D.bilinearComp (⊤ : Submodule ℝ Euclid1D).subtypeL
      (⊤ : Submodule ℝ Euclid1D).subtypeL
    have hself : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ‖B_top u‖ * ‖u‖ := by
      have happ : B_top u u = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
        simp only [B_top, halfInner1D, ContinuousLinearMap.bilinearComp_apply, smul_apply,
          ContinuousLinearMap.realInnerForm_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
          Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.norm_coe]
      calc (1 / 2 : ℝ) * ‖u‖ ^ 2 = |B_top u u| := by rw [happ, abs_of_nonneg (by positivity)]
        _ = ‖B_top u u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖B_top u‖ * ‖u‖ := (B_top u).le_opNorm u
    nlinarith

private lemma halfInner1D_bound (x y : Euclid1D) :
    halfInner1D x y ≤ (1 / 2 : ℝ) * ‖x‖ * ‖y‖ := by
  simp only [halfInner1D, smul_apply, ContinuousLinearMap.realInnerForm_apply, smul_eq_mul]
  linarith [real_inner_le_norm x y]

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` (`B = (1 / 2) • inner`,
`β₀ = β = γ = 1 / 2`, `U_h = V_h = ⊤`) refuting the inverted lower factor
`(1 / β) * ‖u₁ - u₂‖ ≤ ‖r_h(u₁) - r_h(u₂)‖` under continuous and discrete inf–sup stability,
adjoint nondegeneracy, and positive continuity constant `0 < γ`. -/
theorem not_forall_inv_beta_le_rieszResidual_sub :
    ¬ (∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        (B : U →L[ℝ] U →L[ℝ] ℝ) (ℓbar : StrongDual ℝ U) (U_h V_h : Submodule ℝ U)
        [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ V_h] (β₀ β γ : ℝ),
        B.SatisfiesInfSupWith β₀ → B.IsAdjointNondegenerate →
        (B.bilinearComp U_h.subtypeL V_h.subtypeL).SatisfiesInfSupWith β →
        0 < γ → (∀ x y : U, B x y ≤ γ * ‖x‖ * ‖y‖) →
        ∀ u₁ ∈ U_h, ∀ u₂ ∈ U_h,
          (1 / β) * ‖u₁ - u₂‖ ≤ ‖rieszResidual B ℓbar V_h u₁ - rieszResidual B ℓbar V_h u₂‖) := by
  intro hall
  let e₀ : Euclid1D := EuclideanSpace.single 0 1
  have hbad := hall Euclid1D halfInner1D 0 ⊤ ⊤ (1 / 2) (1 / 2) (1 / 2)
    halfInner1D_continuousInfSup halfInner1D_isAdjointNondegenerate halfInner1D_infSup
    (by norm_num) halfInner1D_bound e₀ trivial 0 trivial
  have hupp := (rieszResidual_sub_bounds 0 halfInner1D_infSup (by norm_num) halfInner1D_bound
    (show e₀ ∈ (⊤ : Submodule ℝ Euclid1D) from trivial)
    (show 0 ∈ (⊤ : Submodule ℝ Euclid1D) from trivial)).2
  rw [sub_zero, norm_single_zero_1D] at hbad hupp
  linarith

end Counterexamples

end Papers.arxiv_2403_14054
