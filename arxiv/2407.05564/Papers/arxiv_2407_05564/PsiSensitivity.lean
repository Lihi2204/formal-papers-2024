module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Mo Liu, Yining Wang, Yuan Zhou, "A
   Re-solving Heuristic for Dynamic Assortment Optimization with Knapsack Constraints",
   arXiv:2407.05564, https://arxiv.org/abs/2407.05564. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2407_05564.Defs

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Parametric Sensitivity and Second-Order Stability of the Denominator-Budgeted LP

Sensitivity, monotonicity, and second-order stability analysis for the denominator-budgeted
linear program `Ψ(γ, s)` under standing Assumptions (A1)–(A3) (`arXiv:2407.05564`).

## Main declarations

- `Papers.arxiv_2407_05564.psiObjVec`, `psiBasisMatrix`, `psiBasisRhs`, `psiDualBasisVec`:
  objective vector, active-basis submatrix, active right-hand side, and basis dual multipliers.
- `Papers.arxiv_2407_05564.psiOptSol_unique_and_optVal_eq`, `exists_psiDualMultiplier`:
  parametric closed-form representation `Ψ(γ, s) = c ⬝ᵥ (B(γ)⁻¹ *ᵥ b_B(γ, s))` and nonnegative
  LP dual multipliers supported on the invariant basis `Set.range B`.
- `Papers.arxiv_2407_05564.PsiParam`, `paramGamma`, `paramS`, `mkPsiParam`, `psiParamFn`:
  Euclidean parameter carrier `(γ, s) ∈ ℝ^M × ℝ` and lifted optimal-value functional.
- `Papers.arxiv_2407_05564.psiParamFn_hessian_norm_le`,
  `psiParamFn_hessian_norm_le_paper_of_one_le`: twice Fréchet differentiability of `Ψ` on the
  open `ρ₀`-cube and repaired Hessian operator-norm bound `2 N B₀² (1 + B₀ K) / χ₀²` (implying
  `8 M² K N B₀³ / χ₀²` when `1 ≤ M` and `1 ≤ B₀`).
- `Papers.arxiv_2407_05564.psiOptVal_mono`, `psiOptVal_stability_lower_bound`:
  monotonicity and repaired quadratic lower bound for `Ψ(γ̃, s̃)` on the closed `ρ₀`-cube with
  explicit nonnegative multipliers `η_γ, η_s, η_h` and `L²` norm bounds.

## Source correspondence

- Quadratic stability of `Ψ`: `arxiv.tex`.
- Second-order stability and Hessian bound: `arxiv.tex`.

## Formalization notes

In `arXiv:2407.05564`, `\label{lem:hessian}` and `\label{lem:psi-stability}` state the Hessian
and quadratic-remainder upper bound `8 M² K N B₀³ / χ₀²` without assuming `1 ≤ B₀` (or `1 ≤ M`),
and `\label{lem:psi-stability}` omits the `ρ₀`-neighborhood hypothesis from its statement while
using it in the proof. Because `(A1)` permits arbitrarily small `B₀ > 0`, the true scaling for
small `B₀` is `O(N B₀² (1 + B₀ K) / χ₀²)`: at `N = 2, M = 1, K = 2, B₀ = 1/1000`,
`lem_hessian_counterexample` and `lem_psi_stability_counterexample` exhibit a genuine model
satisfying `(A1)–(A3)` with `‖∂²Ψ‖_op = 1/2` and any valid quadratic coefficient `η_h ≥ 1/4`,
exceeding `8 M² K N B₀³ / χ₀² = 1/5`. Both results hold unconditionally with the sharp bound
`2 N B₀² (1 + B₀ K) / χ₀²`, and recover `8 M² K N B₀³ / χ₀²` whenever `1 ≤ M` and `1 ≤ B₀`.
-/

namespace Papers.arxiv_2407_05564

public section

open Finset Matrix

section ActiveBasisDefs

variable {N M : ℕ}

/-- Linear objective coefficient vector `c_i = r_i v_i` of `Ψ(γ, s)`. -/
def psiObjVec (model : MNLAssortmentModel N M) : Fin N → ℝ := fun i ↦ model.r i * model.v i

lemma psiObjVec_def (model : MNLAssortmentModel N M) :
    psiObjVec model = fun i ↦ model.r i * model.v i := by rfl

@[simp] lemma psiObjVec_apply (model : MNLAssortmentModel N M) (i : Fin N) :
    psiObjVec model i = model.r i * model.v i := by rfl

lemma psiObj_eq_dotProduct (model : MNLAssortmentModel N M) (x : Fin N → ℝ) :
    psiObj model x = psiObjVec model ⬝ᵥ x := by simp [psiObj_def, dotProduct, psiObjVec_apply]

/-- Active-basis `N × N` submatrix `B(γ)` extracted from `psiStdMatrix model γ` along `B`. -/
def psiBasisMatrix (model : MNLAssortmentModel N M) (B : Fin N → PsiConstraintIdx N M)
    (γ : Fin M → ℝ) : Matrix (Fin N) (Fin N) ℝ := (psiStdMatrix model γ).submatrix B id

lemma psiBasisMatrix_def (model : MNLAssortmentModel N M) (B : Fin N → PsiConstraintIdx N M)
    (γ : Fin M → ℝ) : psiBasisMatrix model B γ = (psiStdMatrix model γ).submatrix B id := by rfl

@[simp] lemma psiBasisMatrix_apply (model : MNLAssortmentModel N M)
    (B : Fin N → PsiConstraintIdx N M) (γ : Fin M → ℝ) (r i : Fin N) :
    psiBasisMatrix model B γ r i = psiStdMatrix model γ (B r) i := by rfl

/-- Active-basis right-hand side vector `b_B(γ, s)` extracted from `psiStdRhs K γ s` along `B`. -/
def psiBasisRhs (K : ℕ) (B : Fin N → PsiConstraintIdx N M) (γ : Fin M → ℝ) (s : ℝ) : Fin N → ℝ :=
  psiStdRhs K γ s ∘ B

lemma psiBasisRhs_def (K : ℕ) (B : Fin N → PsiConstraintIdx N M) (γ : Fin M → ℝ) (s : ℝ) :
    psiBasisRhs K B γ s = psiStdRhs K γ s ∘ B := by rfl

@[simp] lemma psiBasisRhs_apply (K : ℕ) (B : Fin N → PsiConstraintIdx N M) (γ : Fin M → ℝ) (s : ℝ)
    (r : Fin N) : psiBasisRhs K B γ s r = psiStdRhs K γ s (B r) := by rfl

/-- Active-basis dual multiplier vector `λ_B(γ) = (B(γ)⁻¹)ᵀ c` solving `B(γ)ᵀ λ_B(γ) = c`. -/
noncomputable def psiDualBasisVec (model : MNLAssortmentModel N M)
    (B : Fin N → PsiConstraintIdx N M) (γ : Fin M → ℝ) : Fin N → ℝ :=
  (psiBasisMatrix model B γ)⁻¹ᵀ *ᵥ psiObjVec model

lemma psiDualBasisVec_def (model : MNLAssortmentModel N M) (B : Fin N → PsiConstraintIdx N M)
    (γ : Fin M → ℝ) :
    psiDualBasisVec model B γ = (psiBasisMatrix model B γ)⁻¹ᵀ *ᵥ psiObjVec model := by rfl

/-- Euclidean parameter space `ℝ^M × ℝ` carrying `(γ, s)` with the `L²` norm. -/
abbrev PsiParam (M : ℕ) : Type := EuclideanSpace ℝ (Fin M ⊕ Unit)

/-- Inventory-vector projection `γ : Fin M → ℝ` from `p : PsiParam M`. -/
def paramGamma (p : PsiParam M) : Fin M → ℝ := fun j ↦ p.ofLp (.inl j)

lemma paramGamma_def (p : PsiParam M) : paramGamma p = fun j ↦ p.ofLp (.inl j) := by rfl

@[simp] lemma paramGamma_apply (p : PsiParam M) (j : Fin M) : paramGamma p j = p.ofLp (.inl j) := by
  rfl

/-- Denominator-budget projection `s : ℝ` from `p : PsiParam M`. -/
def paramS (p : PsiParam M) : ℝ := p.ofLp (.inr ())

lemma paramS_def (p : PsiParam M) : paramS p = p.ofLp (.inr ()) := by rfl

/-- Canonical constructor embedding `(γ, s)` into `PsiParam M`. -/
noncomputable def mkPsiParam (γ : Fin M → ℝ) (s : ℝ) : PsiParam M :=
  WithLp.toLp 2 (Sum.elim γ fun _ ↦ s)

lemma mkPsiParam_def (γ : Fin M → ℝ) (s : ℝ) :
    mkPsiParam γ s = WithLp.toLp 2 (Sum.elim γ fun _ ↦ s) := by rfl

@[simp] lemma paramGamma_mkPsiParam (γ : Fin M → ℝ) (s : ℝ) : paramGamma (mkPsiParam γ s) = γ := by
  rfl

@[simp] lemma paramS_mkPsiParam (γ : Fin M → ℝ) (s : ℝ) : paramS (mkPsiParam γ s) = s := by rfl

@[simp] lemma mkPsiParam_eta (p : PsiParam M) : mkPsiParam (paramGamma p) (paramS p) = p := by
  ext (j | u); · rfl
  · cases u; rfl

/-- Euclidean squared-norm decomposition `‖p‖² = (∑ j, γ_j²) + s²` on `PsiParam M`. -/
theorem norm_psiParam_sq (p : PsiParam M) :
    ‖p‖ ^ 2 = (∑ j : Fin M, (paramGamma p j) ^ 2) + (paramS p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  simp [paramGamma_apply, paramS_def, Real.norm_eq_abs, sq_abs]

/-- Optimal value functional `p ↦ Ψ(paramGamma p, paramS p)` on `PsiParam M`. -/
noncomputable def psiParamFn (model : MNLAssortmentModel N M) (K : ℕ) (p : PsiParam M) : ℝ :=
  psiOptVal model K (paramGamma p) (paramS p)

lemma psiParamFn_def (model : MNLAssortmentModel N M) (K : ℕ) (p : PsiParam M) :
    psiParamFn model K p = psiOptVal model K (paramGamma p) (paramS p) := by rfl

@[simp] lemma psiParamFn_mkPsiParam (model : MNLAssortmentModel N M) (K : ℕ) (γ : Fin M → ℝ)
    (s : ℝ) : psiParamFn model K (mkPsiParam γ s) = psiOptVal model K γ s := by rfl

/-- Envelope first-order inventory sensitivity vector `η_γ` at `(γ₀, mnlDenom model xF)`. -/
noncomputable def psiEtaGamma (model : MNLAssortmentModel N M)
    (B : Fin N → PsiConstraintIdx N M) (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) (j : Fin M) : ℝ :=
  (∑ r : Fin N, if B r = .resource j then psiDualBasisVec model B γ₀ r else 0) * mnlDenom model xF

lemma psiEtaGamma_def (model : MNLAssortmentModel N M) (B : Fin N → PsiConstraintIdx N M)
    (γ₀ : Fin M → ℝ) (xF : Fin N → ℝ) :
    psiEtaGamma model B γ₀ xF = fun j ↦
      (∑ r : Fin N, if B r = .resource j then psiDualBasisVec model B γ₀ r else 0) *
        mnlDenom model xF := by rfl

/-- Envelope first-order denominator sensitivity scalar `η_s` at `(γ₀, mnlDenom model xF)`. -/
noncomputable def psiEtaS (model : MNLAssortmentModel N M)
    (B : Fin N → PsiConstraintIdx N M) (γ₀ : Fin M → ℝ) : ℝ :=
  ∑ r : Fin N, if B r = .denom then psiDualBasisVec model B γ₀ r else 0

lemma psiEtaS_def (model : MNLAssortmentModel N M) (B : Fin N → PsiConstraintIdx N M)
    (γ₀ : Fin M → ℝ) :
    psiEtaS model B γ₀ =
      ∑ r : Fin N, if B r = .denom then psiDualBasisVec model B γ₀ r else 0 := by rfl

end ActiveBasisDefs

section SensitivityAndHessian

variable {N M : ℕ} {model : MNLAssortmentModel N M} {K : ℕ}
  {γ₀ : Fin M → ℝ} {A₀ B₀ γmin ρ₀ χ₀ : ℝ} {xF : Fin N → ℝ}
  {B : Fin N → PsiConstraintIdx N M}

private lemma mulVec_inv_eq_of_isUnit {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnit G)
    {x b : Fin N → ℝ} (hGx : G *ᵥ x = b) : x = G⁻¹ *ᵥ b := by
  rw [← hGx, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.one_mulVec]

private lemma mulVec_mulVec_inv_of_isUnit {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnit G)
    (b : Fin N → ℝ) : G *ᵥ (G⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.one_mulVec]

private lemma transpose_mulVec_inv_transpose_of_isUnit {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : IsUnit G) (c : Fin N → ℝ) : Gᵀ *ᵥ (G⁻¹ᵀ *ᵥ c) = c := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG),
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma eq_inv_transpose_mulVec_of_isUnit {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnit G)
    {y c : Fin N → ℝ} (hGy : Gᵀ *ᵥ y = c) : y = G⁻¹ᵀ *ᵥ c := by
  rw [← hGy, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG),
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma dotProduct_inv_mulVec_eq {γ : Fin M → ℝ} (w : Fin N → ℝ) :
    psiObjVec model ⬝ᵥ ((psiBasisMatrix model B γ)⁻¹ *ᵥ w) = psiDualBasisVec model B γ ⬝ᵥ w := by
  rw [psiDualBasisVec_def, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma norm_toLp_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : ι, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma abs_dotProduct_le_norm_toLp {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) x y
  rw [← norm_toLp_sq, ← norm_toLp_sq, show ∑ i : ι, x i * y i = x ⬝ᵥ y from rfl,
    ← sq_abs, ← mul_pow] at hcs
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcs

private lemma norm_toLp_le_sqrt_mul {f : Fin N → ℝ} (hB₀ : 0 ≤ B₀)
    (hf0 : ∀ i, 0 ≤ f i) (hfB : ∀ i, f i ≤ B₀) : ‖WithLp.toLp 2 f‖ ≤ Real.sqrt N * B₀ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB₀)).mp ?_
  rw [norm_toLp_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ pow_le_pow_left₀ (hf0 i) (hfB i) 2

private lemma norm_sol_le_div_singularValue {G : Matrix (Fin N) (Fin N) ℝ} {z w : Fin N → ℝ}
    (hN : 1 ≤ N) (hχ₀ : 0 < χ₀) (hσ : χ₀ ≤ G.singularValue (N - 1)) (hGz : G *ᵥ z = w) :
    ‖WithLp.toLp 2 z‖ ≤ ‖WithLp.toLp 2 w‖ / χ₀ := by
  have hlin : G.toEuclideanLin (WithLp.toLp 2 z) = WithLp.toLp 2 w := by
    ext i; exact congrFun hGz i
  have hst := Matrix.singularValue_min_mul_norm_le_norm_apply hN G (WithLp.toLp 2 z)
  rw [hlin] at hst
  exact (le_div_iff₀' hχ₀).mpr ((mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans hst)

private lemma sum_ite_basis_eq_le (hB : Function.Injective B) (c : PsiConstraintIdx N M)
    {val : ℝ} (hval : 0 ≤ val) : (∑ r : Fin N, if B r = c then val else 0) ≤ val := by
  by_cases hex : ∃ r₀, B r₀ = c
  · obtain ⟨r₀, rfl⟩ := hex
    simp [show ∀ r, (B r = B r₀) ↔ r = r₀ from fun r ↦ ⟨fun h ↦ hB h, (· ▸ rfl)⟩]
  · push Not at hex; simp [hex, hval]

private def resBasisVec (B : Fin N → PsiConstraintIdx N M) (u : PsiParam M) : Fin N → ℝ :=
  fun r ↦ match B r with | .resource j => paramGamma u j | _ => 0

private lemma norm_resBasisVec_le (hB : Function.Injective B) (u : PsiParam M) :
    ‖WithLp.toLp 2 (resBasisVec B u)‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp ?_
  rw [norm_toLp_sq, norm_psiParam_sq]
  have hrew : ∀ r : Fin N, (resBasisVec B u r) ^ 2 =
      ∑ j : Fin M, if B r = .resource j then (paramGamma u j) ^ 2 else 0 := fun r ↦ by
    cases h : B r <;> simp [resBasisVec, h]
  rw [Finset.sum_congr rfl fun r _ ↦ hrew r, Finset.sum_comm]
  have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    sum_ite_basis_eq_le hB (.resource j) (sq_nonneg (paramGamma u j))
  linarith [sq_nonneg (paramS u)]

/-- Under Assumptions (A1)–(A3), the number of products satisfies `1 ≤ N`. -/
theorem AssumptionsA1A2A3.one_le_N
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) : 1 ≤ N := by
  by_contra hN; obtain rfl : N = 0 := by omega
  have hsum : (∑ i : Fin 0, model.v i * xF i) = 0 := by simp
  linarith [hA.ρ₀_pos, hA.denom_slack_gt_ρ₀]

/-- Under Assumptions (A1)–(A3), the assortment capacity satisfies `1 ≤ K`. -/
theorem AssumptionsA1A2A3.one_le_K
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) : 1 ≤ K := by
  by_contra hK; have hK0 : K = 0 := by omega
  have hfeas := (fluidFeasible_iff model K γ₀ xF).mp
    (((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1)
  have hnn : ∀ i' ∈ (Finset.univ : Finset (Fin N)), 0 ≤ xF i' := fun i' _ ↦ (hfeas.1 i').1
  have hsum0 : ∑ i' : Fin N, xF i' = 0 :=
    le_antisymm (by simpa [hK0] using hfeas.2.1) (Finset.sum_nonneg hnn)
  have hx0 : ∀ i, xF i = 0 :=
    fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i)
  have hvx0 : ∑ i : Fin N, model.v i * xF i = 0 := by simp [hx0]
  linarith [hA.ρ₀_pos, hA.denom_slack_gt_ρ₀]

/-- Under Assumptions (A1)–(A3), the fluid optimum `xF` is optimal for
`Ψ(γ₀, mnlDenom model xF)`. -/
theorem AssumptionsA1A2A3.isPsiOptimal_xF
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    IsPsiOptimal model K γ₀ (mnlDenom model xF) xF := by
  have hxF := (isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt
  have hxF0 : ∀ i, 0 ≤ xF i := fun i ↦ ((fluidFeasible_iff model K γ₀ xF).mp hxF.1).1 i |>.1
  rw [isPsiOptimal_iff]
  refine ⟨(psiFeasible_iff model K γ₀ (mnlDenom model xF) xF).mpr ⟨hxF.1, le_rfl⟩, fun y hy ↦ ?_⟩
  rw [psiFeasible_iff] at hy
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ ((fluidFeasible_iff model K γ₀ y).mp hy.1).1 i |>.1
  rw [psiObj_eq_fluidRevenue_mul model (mnlDenom_pos model hy0).ne',
    psiObj_eq_fluidRevenue_mul model (mnlDenom_pos model hxF0).ne']
  exact (mul_le_mul_of_nonneg_right (hxF.2 y hy.1) (mnlDenom_pos model hy0).le).trans
    (mul_le_mul_of_nonneg_left hy.2 (fluidRevenue_nonneg model hxF0))

private lemma local_stability_of_mem_cube
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ : Fin M → ℝ} {s : ℝ} (hγ : ∀ j, |γ j - γ₀ j| ≤ ρ₀) (hs : |s - mnlDenom model xF| ≤ ρ₀) :
    (∃ x', IsPsiOptimal model K γ s x') ∧
    (∀ x', IsPsiOptimal model K γ s x' →
      {c | (psiStdMatrix model γ *ᵥ x') c = psiStdRhs K γ s c} = Set.range B) ∧
    IsUnit (psiBasisMatrix model B γ) ∧
    χ₀ ≤ (psiBasisMatrix model B γ).singularValue (N - 1) := by
  have h := hA.local_stability (γ - γ₀) (s - mnlDenom model xF) (fun j ↦ by simpa using hγ j) hs
  rw [add_sub_cancel γ₀ γ, add_sub_cancel (mnlDenom model xF) s] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 hA.one_le_N⟩

/-- On the closed `ρ₀`-cube around `γ₀`, `psiBasisMatrix model B γ` is invertible with smallest
singular value at least `χ₀`. -/
theorem psiBasisMatrix_isUnit_and_singularValue_ge
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ : Fin M → ℝ} (hγ : ∀ j, |γ j - γ₀ j| ≤ ρ₀) :
    IsUnit (psiBasisMatrix model B γ) ∧
      χ₀ ≤ (psiBasisMatrix model B γ).singularValue (N - 1) := by
  have h := local_stability_of_mem_cube hA hγ (s := mnlDenom model xF)
    (by simpa using hA.ρ₀_pos.le)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Parametric closed-form representation of the unique optimal primal solution and optimal
value of `Ψ(γ, s)` on the closed `ρ₀`-cube. -/
theorem psiOptSol_unique_and_optVal_eq
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ : Fin M → ℝ} {s : ℝ} (hγ : ∀ j, |γ j - γ₀ j| ≤ ρ₀) (hs : |s - mnlDenom model xF| ≤ ρ₀) :
    IsPsiOptimal model K γ s ((psiBasisMatrix model B γ)⁻¹ *ᵥ psiBasisRhs K B γ s) ∧
    (∀ x', IsPsiOptimal model K γ s x' →
      x' = (psiBasisMatrix model B γ)⁻¹ *ᵥ psiBasisRhs K B γ s) ∧
    psiOptVal model K γ s =
      psiObjVec model ⬝ᵥ ((psiBasisMatrix model B γ)⁻¹ *ᵥ psiBasisRhs K B γ s) := by
  obtain ⟨⟨x₀, hx₀⟩, hbind, hunit, _⟩ := local_stability_of_mem_cube hA hγ hs
  have huniq : ∀ x', IsPsiOptimal model K γ s x' →
      x' = (psiBasisMatrix model B γ)⁻¹ *ᵥ psiBasisRhs K B γ s := fun x' hx' ↦ by
    refine mulVec_inv_eq_of_isUnit hunit (funext fun r ↦ ?_)
    have hmem : B r ∈ {c | (psiStdMatrix model γ *ᵥ x') c = psiStdRhs K γ s c} := by
      rw [hbind x' hx']; exact ⟨r, rfl⟩
    simpa [psiBasisMatrix_def, Matrix.mulVec, dotProduct] using hmem
  have hopt_closed := huniq x₀ hx₀ ▸ hx₀
  exact ⟨hopt_closed, huniq,
    (isPsiOptimal_eq_psiOptVal model hopt_closed).symm.trans (psiObj_eq_dotProduct model _)⟩

/-- At `(γ₀, mnlDenom model xF)`, the active-basis formula recovers `xF` and `psiObj model xF`. -/
theorem psiOptSol_at_base (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    (psiBasisMatrix model B γ₀)⁻¹ *ᵥ psiBasisRhs K B γ₀ (mnlDenom model xF) = xF ∧
    psiOptVal model K γ₀ (mnlDenom model xF) = psiObjVec model ⬝ᵥ xF := by
  obtain ⟨_, huniq, hval⟩ := psiOptSol_unique_and_optVal_eq hA (γ := γ₀) (s := mnlDenom model xF)
    (fun _ ↦ by simpa using hA.ρ₀_pos.le) (by simpa using hA.ρ₀_pos.le)
  have hxF := (huniq xF hA.isPsiOptimal_xF).symm
  exact ⟨hxF, hval.trans (by rw [hxF])⟩

/-- Existence of a nonnegative LP dual multiplier vector `λ` supported on `Set.range B`
satisfying `(psiStdMatrix model γ)ᵀ *ᵥ λ = psiObjVec model` and `λ ∘ B = psiDualBasisVec`
at every parameter `(γ, s)` in the closed `ρ₀`-cube. -/
theorem exists_psiDualMultiplier (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ : Fin M → ℝ} {s : ℝ} (hγ : ∀ j, |γ j - γ₀ j| ≤ ρ₀) (hs : |s - mnlDenom model xF| ≤ ρ₀) :
    ∃ lam : PsiConstraintIdx N M → ℝ,
      (∀ c, 0 ≤ lam c) ∧ (∀ c, c ∉ Set.range B → lam c = 0) ∧
      (psiStdMatrix model γ)ᵀ *ᵥ lam = psiObjVec model ∧ lam ∘ B = psiDualBasisVec model B γ := by
  obtain ⟨⟨xStar, hxStar⟩, hbind, hunit, _⟩ := local_stability_of_mem_cube hA hγ hs
  let Alp := -psiStdMatrix model γ
  let blp := -psiStdRhs (N := N) K γ s
  let clp := -psiObjVec model
  have hfeas_iff : ∀ x : Fin N → ℝ,
      LinearProgramming.IsIneqPrimalFeasible Alp blp x ↔ PsiFeasible model K γ s x := fun x ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, psiFeasible_iff_std]
    refine ⟨fun hx c ↦ ?_, fun hx ↦ ⟨fun c ↦ ?_, fun i ↦ ?_⟩⟩
    · have h := hx.1 c; simp only [Alp, blp, Pi.neg_apply, Matrix.neg_mulVec] at h; linarith
    · have h := hx c; simp only [Alp, blp, Pi.neg_apply, Matrix.neg_mulVec]; linarith
    · have h := hx (.lower i)
      rw [(psiStdMatrix_mulVec_eq model γ x).2.2.2.2 i, psiStdRhs_apply] at h; dsimp only at h
      linarith
  have hxStar_lp : LinearProgramming.IsIneqPrimalOptimal Alp blp clp xStar :=
    (LinearProgramming.isIneqPrimalOptimal_iff).mpr
      ⟨(hfeas_iff xStar).mpr ((isPsiOptimal_iff model K γ s xStar).mp hxStar).1, fun x' hx' ↦ by
        have hle := ((isPsiOptimal_iff model K γ s xStar).mp hxStar).2 x' ((hfeas_iff x').mp hx')
        rw [psiObj_eq_dotProduct, psiObj_eq_dotProduct] at hle
        simp only [clp, neg_dotProduct]; linarith⟩
  obtain ⟨y, hy_feas, hy_eq⟩ :=
    LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hxStar_lp
  obtain ⟨hcs_x, hcs_y⟩ := (LinearProgramming.ineq_complementary_slackness_iff
    hxStar_lp.isIneqPrimalFeasible hy_feas).mp hy_eq.symm
  let slack := LinearProgramming.dualSlack Alp clp y
  let lam : PsiConstraintIdx N M → ℝ := fun c ↦
    match c with | .lower i => y (.lower i) + slack i | other => y other
  have hlam_nn : ∀ c, 0 ≤ lam c := fun c ↦ by
    cases c with
    | lower i =>
      exact add_nonneg (hy_feas.nonneg (.lower i)) (hy_feas.to_isDualFeasible.dualSlack_nonneg i)
    | _ => exact hy_feas.nonneg _
  have hlam_cs : ∀ c, (psiStdRhs K γ s c - (psiStdMatrix model γ *ᵥ xStar) c) * lam c = 0 :=
    fun c ↦ by
      have hyc : (psiStdRhs K γ s c - (psiStdMatrix model γ *ᵥ xStar) c) * y c = 0 := by
        have h := hcs_y c
        rwa [show (Alp *ᵥ xStar) c - blp c =
          psiStdRhs K γ s c - (psiStdMatrix model γ *ᵥ xStar) c by
            simp only [Alp, blp, Pi.neg_apply, Matrix.neg_mulVec]; ring] at h
      cases c with
      | lower i =>
        have hxs : psiStdRhs K γ s (.lower i) - (psiStdMatrix model γ *ᵥ xStar) (.lower i) =
            xStar i := by
          rw [(psiStdMatrix_mulVec_eq model γ xStar).2.2.2.2 i, psiStdRhs_apply]; dsimp only; ring
        rw [hxs] at hyc ⊢; dsimp only [lam]; rw [mul_add, hyc, zero_add, mul_comm]; exact hcs_x i
      | _ => exact hyc
  have hlam_supp : ∀ c, c ∉ Set.range B → lam c = 0 := fun c hc ↦
    (mul_eq_zero.mp (hlam_cs c)).resolve_left (sub_ne_zero.mpr fun heq ↦
      hc (by rw [← hbind xStar hxStar]; exact heq.symm))
  have hlam_stat : (psiStdMatrix model γ)ᵀ *ᵥ lam = psiObjVec model := by
    ext i
    have hdiff : ∀ c : PsiConstraintIdx N M, psiStdMatrix model γ c i * lam c =
        psiStdMatrix model γ c i * y c + if c = .lower i then -slack i else 0 := fun c ↦ by
      cases c with
      | lower i' =>
        simp only [psiStdMatrix_apply, lam, PsiConstraintIdx.lower.injEq]
        by_cases hii : i = i'
        · subst hii; simp; ring
        · simp [hii, Ne.symm hii]
      | _ => simp [lam]
    have hsum : ((psiStdMatrix model γ)ᵀ *ᵥ lam) i =
        ((psiStdMatrix model γ)ᵀ *ᵥ y) i - slack i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_congr rfl fun c _ ↦ hdiff c, Finset.sum_add_distrib]; simp [sub_eq_add_neg]
    have hslack_eq : slack i = ((psiStdMatrix model γ)ᵀ *ᵥ y) i - psiObjVec model i := by
      simp [slack, LinearProgramming.dualSlack_apply, Alp, clp, Matrix.transpose_neg,
        Matrix.neg_mulVec, sub_eq_add_neg, add_comm]
    linarith
  have hlam_B_stat : (psiBasisMatrix model B γ)ᵀ *ᵥ (lam ∘ B) = psiObjVec model := by
    ext i; rw [← hlam_stat]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, psiBasisMatrix_apply,
      Function.comp_apply]
    rw [← Finset.sum_image (f := fun c ↦ psiStdMatrix model γ c i * lam c)
      (fun r _ r' _ hrr' ↦ hA.basis_injective hrr')]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    simp [hlam_supp c fun ⟨r, hr⟩ ↦ hc (hr ▸ Finset.mem_image_of_mem B (mem_univ r))]
  exact ⟨lam, hlam_nn, hlam_supp, hlam_stat, eq_inv_transpose_mulVec_of_isUnit hunit hlam_B_stat⟩

/-- Nonnegativity of the active-basis dual multiplier vector `psiDualBasisVec model B γ` on the
closed `ρ₀`-cube. -/
theorem psiDualBasisVec_nonneg_of_mem_cube
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ : Fin M → ℝ} (hγ : ∀ j, |γ j - γ₀ j| ≤ ρ₀) (r : Fin N) :
    0 ≤ psiDualBasisVec model B γ r := by
  obtain ⟨lam, hnn, _, _, hB⟩ :=
    exists_psiDualMultiplier hA hγ (s := mnlDenom model xF) (by simpa using hA.ρ₀_pos.le)
  exact hB ▸ hnn (B r)

/-- Euclidean `L²` norm bound `‖λ_B(γ)‖₂ ≤ √N B₀ / χ₀` on the closed `ρ₀`-cube. -/
theorem norm_psiDualBasisVec_le (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ : Fin M → ℝ} (hγ : ∀ j, |γ j - γ₀ j| ≤ ρ₀) :
    ‖WithLp.toLp 2 (psiDualBasisVec model B γ)‖ ≤ Real.sqrt N * B₀ / χ₀ := by
  obtain ⟨hunit, hσ⟩ := psiBasisMatrix_isUnit_and_singularValue_ge hA hγ
  have hσT : χ₀ ≤ (psiBasisMatrix model B γ)ᵀ.singularValue (N - 1) := by
    rwa [Matrix.singularValue_transpose]
  have hc_le : ‖WithLp.toLp 2 (psiObjVec model)‖ ≤ Real.sqrt N * B₀ :=
    norm_toLp_le_sqrt_mul hA.B₀_pos.le (fun i ↦ mul_nonneg (model.r_nonneg i) (model.v_pos i).le)
      fun i ↦ (mul_le_of_le_one_left (model.v_pos i).le (model.r_le_one i)).trans (hA.v_le_B₀ i)
  exact (norm_sol_le_div_singularValue hA.one_le_N hA.χ₀_pos hσT
    (transpose_mulVec_inv_transpose_of_isUnit hunit _)).trans
    (div_le_div_of_nonneg_right hc_le hA.χ₀_pos.le)

private lemma mnlDenom_le_of_fluidFeasible (hB₀ : 0 ≤ B₀) (hv : ∀ i, model.v i ≤ B₀)
    {γ : Fin M → ℝ} {x : Fin N → ℝ} (hx : FluidFeasible model K γ x) :
    mnlDenom model x ≤ 1 + B₀ * (K : ℝ) := by
  rw [fluidFeasible_iff] at hx; rw [mnlDenom_def]
  have h1 : ∑ i : Fin N, model.v i * x i ≤ B₀ * ∑ i : Fin N, x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv i) (hx.1 i).1
  linarith [mul_le_mul_of_nonneg_left hx.2.1 hB₀]

/-- Nonnegativity and `L²` norm bounds for the envelope sensitivity multipliers `psiEtaGamma`
and `psiEtaS`. -/
theorem psiEta_nonneg_and_norm_le (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    (∀ j, 0 ≤ psiEtaGamma model B γ₀ xF j) ∧ 0 ≤ psiEtaS model B γ₀ ∧
    ‖WithLp.toLp 2 (psiEtaGamma model B γ₀ xF)‖ ≤
      Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀ ∧
    psiEtaS model B γ₀ ≤ Real.sqrt N * B₀ / χ₀ := by
  have hB₀_pos := hA.B₀_pos; have hχ₀_pos := hA.χ₀_pos
  have hxF := ((isFluidOptimal_iff model K γ₀ xF).mp hA.xF_opt).1
  have hxF0 : ∀ i, 0 ≤ xF i := fun i ↦ ((fluidFeasible_iff model K γ₀ xF).mp hxF).1 i |>.1
  have hs₀_pos : 0 ≤ mnlDenom model xF := (mnlDenom_pos model hxF0).le
  have hs₀_le := mnlDenom_le_of_fluidFeasible hB₀_pos.le hA.v_le_B₀ hxF
  have hγ₀_cube : ∀ j, |γ₀ j - γ₀ j| ≤ ρ₀ := fun _ ↦ by simpa using hA.ρ₀_pos.le
  have hlam_nn := psiDualBasisVec_nonneg_of_mem_cube hA hγ₀_cube
  have hlam_norm := norm_psiDualBasisVec_le hA hγ₀_cube
  have hsq_ite : ∀ c : PsiConstraintIdx N M,
      (∑ r : Fin N, if B r = c then psiDualBasisVec model B γ₀ r else 0) ^ 2 =
        ∑ r : Fin N, if B r = c then (psiDualBasisVec model B γ₀ r) ^ 2 else 0 := fun c ↦ by
    by_cases hex : ∃ r₀, B r₀ = c
    · obtain ⟨r₀, rfl⟩ := hex
      have hinj : ∀ r, (B r = B r₀) ↔ r = r₀ := fun r ↦ ⟨fun h ↦ hA.basis_injective h, (· ▸ rfl)⟩
      simp [hinj]
    · push Not at hex; simp [hex]
  have hsum_nn : ∀ c : PsiConstraintIdx N M,
      0 ≤ ∑ r : Fin N, if B r = c then psiDualBasisVec model B γ₀ r else 0 := fun c ↦
    Finset.sum_nonneg fun r _ ↦ by by_cases h : B r = c <;> simp [h, hlam_nn r]
  have hγ_nn : ∀ j, 0 ≤ psiEtaGamma model B γ₀ xF j := fun j ↦ by
    rw [psiEtaGamma_def]; exact mul_nonneg (hsum_nn (.resource j)) hs₀_pos
  have hs_nn : 0 ≤ psiEtaS model B γ₀ := by rw [psiEtaS_def]; exact hsum_nn .denom
  refine ⟨hγ_nn, hs_nn, ?_, ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_toLp_sq]
    have hsum_res : ∑ j : Fin M,
        (∑ r : Fin N, if B r = .resource j then psiDualBasisVec model B γ₀ r else 0) ^ 2 ≤
          ‖WithLp.toLp 2 (psiDualBasisVec model B γ₀)‖ ^ 2 := by
      rw [norm_toLp_sq, Finset.sum_congr rfl fun j _ ↦ hsq_ite (.resource j), Finset.sum_comm]
      exact Finset.sum_le_sum fun r _ ↦ by cases B r <;> simp [sq_nonneg]
    have h1 : ∑ j : Fin M, (psiEtaGamma model B γ₀ xF j) ^ 2 =
        (∑ j : Fin M, (∑ r : Fin N,
          if B r = .resource j then psiDualBasisVec model B γ₀ r else 0) ^ 2) *
          (mnlDenom model xF) ^ 2 := by simp only [psiEtaGamma_def, mul_pow, ← Finset.sum_mul]
    rw [h1]
    exact (mul_le_mul (hsum_res.trans (pow_le_pow_left₀ (norm_nonneg _) hlam_norm 2))
      (pow_le_pow_left₀ hs₀_pos hs₀_le 2) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  · refine (sq_le_sq₀ hs_nn (by positivity)).mp ?_
    rw [psiEtaS_def, hsq_ite .denom]
    have hle : (∑ r : Fin N, if B r = .denom then (psiDualBasisVec model B γ₀ r) ^ 2 else 0) ≤
        ‖WithLp.toLp 2 (psiDualBasisVec model B γ₀)‖ ^ 2 := by
      rw [norm_toLp_sq]; refine Finset.sum_le_sum fun r _ ↦ ?_; split_ifs <;> simp [sq_nonneg]
    exact hle.trans (pow_le_pow_left₀ (norm_nonneg _) hlam_norm 2)

private lemma proj_inl_apply (j : Fin M) (w : PsiParam M) :
    (EuclideanSpace.proj (.inl j) : PsiParam M →L[ℝ] ℝ) w = paramGamma w j := rfl

private lemma proj_inr_apply (w : PsiParam M) :
    (EuclideanSpace.proj (.inr ()) : PsiParam M →L[ℝ] ℝ) w = paramS w := rfl

private noncomputable def psiFirstRowCLM (model : MNLAssortmentModel N M)
    (B : Fin N → PsiConstraintIdx N M) (x : Fin N → ℝ) (r : Fin N) : PsiParam M →L[ℝ] ℝ :=
  match B r with
  | .resource j => mnlDenom model x • EuclideanSpace.proj (.inl j)
  | .denom => EuclideanSpace.proj (.inr ())
  | _ => 0

private lemma basis_perturbation_identities (p q : PsiParam M) (x z y : Fin N → ℝ) :
    (psiBasisRhs K B (paramGamma q) (paramS q) - psiBasisRhs K B (paramGamma p) (paramS p) -
      (psiBasisMatrix model B (paramGamma q) - psiBasisMatrix model B (paramGamma p)) *ᵥ x =
        fun r ↦ psiFirstRowCLM model B x r (q - p)) ∧
    ((psiBasisMatrix model B (paramGamma q) - psiBasisMatrix model B (paramGamma p)) *ᵥ z =
      -(model.v ⬝ᵥ z) • resBasisVec B (q - p)) ∧
    ((psiBasisMatrix model B (paramGamma q) - psiBasisMatrix model B (paramGamma p))ᵀ *ᵥ y =
      -(y ⬝ᵥ resBasisVec B (q - p)) • model.v) := by
  have hγ : ∀ j, paramGamma (q - p) j = paramGamma q j - paramGamma p j := fun _ ↦ rfl
  have hs : paramS (q - p) = paramS q - paramS p := rfl
  have hmat : ∀ w : Fin N → ℝ,
      (psiBasisMatrix model B (paramGamma q) - psiBasisMatrix model B (paramGamma p)) *ᵥ w =
        -(model.v ⬝ᵥ w) • resBasisVec B (q - p) := fun w ↦ by
    rw [Matrix.sub_mulVec]; ext r
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, psiBasisMatrix_apply, psiStdMatrix_apply,
      Pi.smul_apply, smul_eq_mul, resBasisVec, neg_mul]
    rw [← Finset.sum_sub_distrib]
    cases B r with
    | resource j =>
      dsimp only; rw [hγ j, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    | _ => simp
  refine ⟨?_, hmat z, ?_⟩
  · rw [hmat x, neg_smul, sub_neg_eq_add]; ext r
    simp only [Pi.add_apply, Pi.sub_apply, psiBasisRhs_apply, psiStdRhs_apply, Pi.smul_apply,
      smul_eq_mul, resBasisVec, psiFirstRowCLM]
    cases B r with
    | resource j =>
      dsimp only; rw [smul_apply, proj_inl_apply, smul_eq_mul, hγ j, mnlDenom_def, dotProduct]
      ring
    | denom => dsimp only; rw [proj_inr_apply, hs]; ring
    | _ => simp
  · rw [Matrix.transpose_sub, Matrix.sub_mulVec]; ext i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      psiBasisMatrix_apply, psiStdMatrix_apply, Pi.smul_apply, smul_eq_mul, resBasisVec, neg_mul]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases B r with
    | resource j => dsimp only; rw [hγ j]; ring
    | _ => simp

private noncomputable def psiL1CLM (model : MNLAssortmentModel N M)
    (B : Fin N → PsiConstraintIdx N M) (p : PsiParam M) : PsiParam M →L[ℝ] ℝ :=
  ∑ r : Fin N, psiDualBasisVec model B (paramGamma p) r •
    match B r with | .resource j => EuclideanSpace.proj (.inl j) | _ => 0

private noncomputable def psiL2CLM (model : MNLAssortmentModel N M) (K : ℕ)
    (B : Fin N → PsiConstraintIdx N M) (p : PsiParam M) : PsiParam M →L[ℝ] ℝ :=
  let xp := (psiBasisMatrix model B (paramGamma p))⁻¹ *ᵥ
    psiBasisRhs K B (paramGamma p) (paramS p)
  ∑ r : Fin N, ((psiBasisMatrix model B (paramGamma p))⁻¹ᵀ *ᵥ model.v) r •
    psiFirstRowCLM model B xp r

private noncomputable def psiFirstDeriv (model : MNLAssortmentModel N M) (K : ℕ)
    (B : Fin N → PsiConstraintIdx N M) (p : PsiParam M) : PsiParam M →L[ℝ] ℝ :=
  let xp := (psiBasisMatrix model B (paramGamma p))⁻¹ *ᵥ
    psiBasisRhs K B (paramGamma p) (paramS p)
  ∑ r : Fin N, psiDualBasisVec model B (paramGamma p) r • psiFirstRowCLM model B xp r

private noncomputable def psiSecondDeriv (model : MNLAssortmentModel N M) (K : ℕ)
    (B : Fin N → PsiConstraintIdx N M) (p : PsiParam M) :
    PsiParam M →L[ℝ] (PsiParam M →L[ℝ] ℝ) :=
  (psiL1CLM model B p).smulRight (psiL2CLM model K B p) +
    (psiL2CLM model K B p).smulRight (psiL1CLM model B p)

private lemma psiL1CLM_eq_dot (p w : PsiParam M) :
    psiL1CLM model B p w = psiDualBasisVec model B (paramGamma p) ⬝ᵥ resBasisVec B w := by
  simp only [psiL1CLM, sum_apply, smul_apply, smul_eq_mul, dotProduct, resBasisVec]
  exact Finset.sum_congr rfl fun r _ ↦ by cases B r <;> rfl

private lemma psiL2CLM_apply_eq (p u : PsiParam M) :
    psiL2CLM model K B p u =
      model.v ⬝ᵥ ((psiBasisMatrix model B (paramGamma p))⁻¹ *ᵥ fun r ↦
        psiFirstRowCLM model B ((psiBasisMatrix model B (paramGamma p))⁻¹ *ᵥ
          psiBasisRhs K B (paramGamma p) (paramS p)) r u) := by
  simp only [psiL2CLM, sum_apply, smul_apply, smul_eq_mul]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl

private lemma psiL1CLM_bound (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {p : PsiParam M} (hγ : ∀ j, |paramGamma p j - γ₀ j| ≤ ρ₀) (w : PsiParam M) :
    |psiL1CLM model B p w| ≤ (Real.sqrt N * B₀ / χ₀) * ‖w‖ := by
  have hB₀_pos := hA.B₀_pos; have hχ₀_pos := hA.χ₀_pos
  rw [psiL1CLM_eq_dot]
  exact (abs_dotProduct_le_norm_toLp _ _).trans (mul_le_mul (norm_psiDualBasisVec_le hA hγ)
    (norm_resBasisVec_le hA.basis_injective w) (norm_nonneg _) (by positivity))

private lemma psiL2CLM_bound (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {p : PsiParam M} (hγ : ∀ j, |paramGamma p j - γ₀ j| ≤ ρ₀)
    (hs : |paramS p - mnlDenom model xF| ≤ ρ₀) (u : PsiParam M) :
    |psiL2CLM model K B p u| ≤ (Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀) * ‖u‖ := by
  have hB₀_pos := hA.B₀_pos; have hχ₀_pos := hA.χ₀_pos
  obtain ⟨hopt, _, _⟩ := psiOptSol_unique_and_optVal_eq hA hγ hs
  let Bp := psiBasisMatrix model B (paramGamma p)
  let xp := Bp⁻¹ *ᵥ psiBasisRhs K B (paramGamma p) (paramS p)
  have hxp_fl : FluidFeasible model K (paramGamma p) xp :=
    ((psiFeasible_iff _ _ _ _ _).mp ((isPsiOptimal_iff _ _ _ _ _).mp hopt).1).1
  obtain ⟨hunit, hσ⟩ := psiBasisMatrix_isUnit_and_singularValue_ge hA hγ
  have hrhs_norm : ‖WithLp.toLp 2 (fun r ↦ psiFirstRowCLM model B xp r u)‖ ≤
      (1 + B₀ * (K : ℝ)) * ‖u‖ := by
    have hx0 : ∀ i, 0 ≤ xp i := fun i ↦ ((fluidFeasible_iff _ _ _ _).mp hxp_fl).1 i |>.1
    have hd_nn : 0 ≤ mnlDenom model xp := (mnlDenom_pos model hx0).le
    have hd_le := mnlDenom_le_of_fluidFeasible hB₀_pos.le hA.v_le_B₀ hxp_fl
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg u))).mp ?_
    rw [norm_toLp_sq, mul_pow, norm_psiParam_sq, mul_add, Finset.mul_sum]
    have hterm : ∀ r : Fin N, (psiFirstRowCLM model B xp r u) ^ 2 ≤
        (∑ j : Fin M, if B r = .resource j then
          (1 + B₀ * (K : ℝ)) ^ 2 * (paramGamma u j) ^ 2 else 0) +
        (if B r = .denom then (1 + B₀ * (K : ℝ)) ^ 2 * (paramS u) ^ 2 else 0) := fun r ↦ by
      simp only [psiFirstRowCLM]
      cases B r with
      | resource j =>
        dsimp only; rw [smul_apply, proj_inl_apply, smul_eq_mul, mul_pow]
        have hj : (∑ j' : Fin M, if (PsiConstraintIdx.resource j : PsiConstraintIdx N M) =
            .resource j' then (1 + B₀ * (K : ℝ)) ^ 2 * (paramGamma u j') ^ 2 else 0) =
            (1 + B₀ * (K : ℝ)) ^ 2 * (paramGamma u j) ^ 2 := by simp
        rw [hj]; simp only [reduceCtorEq, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd_nn hd_le 2) (sq_nonneg _)
      | denom =>
        dsimp only; rw [proj_inr_apply]
        simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, zero_add]
        have h1 : 1 ^ 2 ≤ (1 + B₀ * (K : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le_one
          (by linarith [mul_nonneg hB₀_pos.le (Nat.cast_nonneg K)]) 2
        nlinarith [sq_nonneg (paramS u)]
      | _ => simp
    refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    exact add_le_add (Finset.sum_le_sum fun j _ ↦
      sum_ite_basis_eq_le hA.basis_injective (.resource j) (by positivity))
      (sum_ite_basis_eq_le hA.basis_injective .denom (by positivity))
  have hz : ‖WithLp.toLp 2 (Bp⁻¹ *ᵥ fun r ↦ psiFirstRowCLM model B xp r u)‖ ≤
      ((1 + B₀ * (K : ℝ)) / χ₀) * ‖u‖ :=
    (norm_sol_le_div_singularValue hA.one_le_N hχ₀_pos hσ
      (mulVec_mulVec_inv_of_isUnit hunit _)).trans
      ((div_le_div_of_nonneg_right hrhs_norm hχ₀_pos.le).trans_eq (by ring))
  have hv := norm_toLp_le_sqrt_mul hB₀_pos.le (fun i ↦ (model.v_pos i).le) hA.v_le_B₀
  rw [psiL2CLM_apply_eq]
  exact (abs_dotProduct_le_norm_toLp _ _).trans
    ((mul_le_mul hv hz (norm_nonneg _) (by positivity)).trans_eq (by ring))

private lemma psiParamFn_sub_firstDeriv_eq
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) {p q : PsiParam M}
    (hpγ : ∀ j, |paramGamma p j - γ₀ j| ≤ ρ₀) (hps : |paramS p - mnlDenom model xF| ≤ ρ₀)
    (hqγ : ∀ j, |paramGamma q j - γ₀ j| ≤ ρ₀) (hqs : |paramS q - mnlDenom model xF| ≤ ρ₀) :
    let xp := (psiBasisMatrix model B (paramGamma p))⁻¹ *ᵥ
      psiBasisRhs K B (paramGamma p) (paramS p)
    let xq := (psiBasisMatrix model B (paramGamma q))⁻¹ *ᵥ
      psiBasisRhs K B (paramGamma q) (paramS q)
    let zw := (psiBasisMatrix model B (paramGamma p))⁻¹ *ᵥ
      fun r ↦ psiFirstRowCLM model B xp r (q - p)
    xq - xp = zw + psiL2CLM model K B p (q - p) •
      ((psiBasisMatrix model B (paramGamma q))⁻¹ *ᵥ resBasisVec B (q - p)) ∧
    psiParamFn model K q - psiParamFn model K p - psiFirstDeriv model K B p (q - p) =
      psiL1CLM model B q (q - p) * psiL2CLM model K B p (q - p) := by
  obtain ⟨hunit_p, _⟩ := psiBasisMatrix_isUnit_and_singularValue_ge hA hpγ
  obtain ⟨hunit_q, _⟩ := psiBasisMatrix_isUnit_and_singularValue_ge hA hqγ
  let Bp := psiBasisMatrix model B (paramGamma p); let Bq := psiBasisMatrix model B (paramGamma q)
  let bp := psiBasisRhs K B (paramGamma p) (paramS p)
  let bq := psiBasisRhs K B (paramGamma q) (paramS q)
  let xp := Bp⁻¹ *ᵥ bp; let xq := Bq⁻¹ *ᵥ bq
  let rhs_diff : Fin N → ℝ := fun r ↦ psiFirstRowCLM model B xp r (q - p)
  let zw := Bp⁻¹ *ᵥ rhs_diff
  obtain ⟨hpert_rhs, hpert_mat, _⟩ := basis_perturbation_identities (K := K) p q xp zw 0
  have hBq_diff : Bq *ᵥ (xq - xp - zw) =
      psiL2CLM model K B p (q - p) • resBasisVec B (q - p) := by
    have h1 : Bq *ᵥ xq = bq := mulVec_mulVec_inv_of_isUnit hunit_q bq
    have h2 : Bq *ᵥ xp = bp + (Bq - Bp) *ᵥ xp := by
      conv_lhs => rw [show Bq = Bp + (Bq - Bp) from (add_sub_cancel Bp Bq).symm]
      rw [Matrix.add_mulVec, mulVec_mulVec_inv_of_isUnit hunit_p bp]
    have h3 : Bq *ᵥ zw = rhs_diff + (Bq - Bp) *ᵥ zw := by
      conv_lhs => rw [show Bq = Bp + (Bq - Bp) from (add_sub_cancel Bp Bq).symm]
      rw [Matrix.add_mulVec, mulVec_mulVec_inv_of_isUnit hunit_p rhs_diff]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, h1, h2, h3]
    have hr : bq - (bp + (Bq - Bp) *ᵥ xp) - (rhs_diff + (Bq - Bp) *ᵥ zw) =
        -((Bq - Bp) *ᵥ zw) := by
      have : bq - bp - (Bq - Bp) *ᵥ xp = rhs_diff := hpert_rhs
      rw [← this]; abel
    rw [hr, hpert_mat, neg_smul, neg_neg, psiL2CLM_apply_eq]
  have hxq_sub : xq - xp =
      zw + psiL2CLM model K B p (q - p) • (Bq⁻¹ *ᵥ resBasisVec B (q - p)) := by
    have h := mulVec_inv_eq_of_isUnit hunit_q hBq_diff; rw [Matrix.mulVec_smul] at h
    ext i; have hi := congrFun h i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
  refine ⟨hxq_sub, ?_⟩
  rw [psiParamFn_def, psiParamFn_def, (psiOptSol_unique_and_optVal_eq hA hqγ hqs).2.2,
    (psiOptSol_unique_and_optVal_eq hA hpγ hps).2.2]
  change psiObjVec model ⬝ᵥ xq - psiObjVec model ⬝ᵥ xp - psiFirstDeriv model K B p (q - p) = _
  rw [← dotProduct_sub, hxq_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : psiObjVec model ⬝ᵥ zw = psiFirstDeriv model K B p (q - p) := by
    dsimp only [zw, Bp]; rw [dotProduct_inv_mulVec_eq]
    simp [psiFirstDeriv, sum_apply, smul_apply, dotProduct, rhs_diff, xp, Bp, bp]
  have h2 : psiObjVec model ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B (q - p)) = psiL1CLM model B q (q - p) := by
    dsimp only [Bq]; rw [dotProduct_inv_mulVec_eq, psiL1CLM_eq_dot]
  rw [h1, h2]; ring

private lemma abs_psiParamFn_sub_firstDeriv_le
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) {p q : PsiParam M}
    (hpγ : ∀ j, |paramGamma p j - γ₀ j| ≤ ρ₀) (hps : |paramS p - mnlDenom model xF| ≤ ρ₀)
    (hqγ : ∀ j, |paramGamma q j - γ₀ j| ≤ ρ₀) (hqs : |paramS q - mnlDenom model xF| ≤ ρ₀) :
    |psiParamFn model K q - psiParamFn model K p - psiFirstDeriv model K B p (q - p)| ≤
      ((N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) * ‖q - p‖ ^ 2 := by
  have hB₀_pos := hA.B₀_pos; have hχ₀_pos := hA.χ₀_pos
  rw [(psiParamFn_sub_firstDeriv_eq hA hpγ hps hqγ hqs).2, abs_mul]
  have hmul := mul_le_mul (psiL1CLM_bound hA hqγ (q - p))
    (psiL2CLM_bound hA hpγ hps (q - p)) (abs_nonneg _) (by positivity)
  have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  exact hmul.trans_eq (by
    calc ((Real.sqrt N * B₀ / χ₀) * ‖q - p‖) *
          ((Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀) * ‖q - p‖)
        = (Real.sqrt N ^ 2 * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) * ‖q - p‖ ^ 2 := by ring
      _ = _ := by rw [hsqN])

/-- Exact quadratic Taylor remainder bound for `Ψ(γ, s)` on the entire closed `ρ₀`-cube. -/
theorem psiOptVal_quad_approx_on_cube
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ : Fin M → ℝ} {s : ℝ} (hγ : ∀ j, |γ j - γ₀ j| ≤ ρ₀) (hs : |s - mnlDenom model xF| ≤ ρ₀) :
    |psiOptVal model K γ s -
        (psiOptVal model K γ₀ (mnlDenom model xF) +
          (∑ j : Fin M, psiEtaGamma model B γ₀ xF j * (γ j - γ₀ j)) +
          psiEtaS model B γ₀ * (s - mnlDenom model xF))| ≤
      ((N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
        ((∑ j : Fin M, (γ j - γ₀ j) ^ 2) + (s - mnlDenom model xF) ^ 2) := by
  let p₀ := mkPsiParam γ₀ (mnlDenom model xF); let q := mkPsiParam γ s
  have hp₀γ : ∀ j, |paramGamma p₀ j - γ₀ j| ≤ ρ₀ := fun _ ↦ by
    dsimp only [p₀]; rw [paramGamma_mkPsiParam, sub_self, abs_zero]; exact hA.ρ₀_pos.le
  have hp₀s : |paramS p₀ - mnlDenom model xF| ≤ ρ₀ := by
    dsimp only [p₀]; rw [paramS_mkPsiParam, sub_self, abs_zero]; exact hA.ρ₀_pos.le
  have hbase : psiFirstDeriv model K B p₀ (q - p₀) =
      (∑ j : Fin M, psiEtaGamma model B γ₀ xF j * (γ j - γ₀ j)) +
        psiEtaS model B γ₀ * (s - mnlDenom model xF) := by
    simp only [psiFirstDeriv, sum_apply, smul_apply, smul_eq_mul, p₀, paramGamma_mkPsiParam,
      paramS_mkPsiParam, (psiOptSol_at_base hA).1, psiEtaGamma_def, psiEtaS_def, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [psiFirstRowCLM]
    cases B r with
    | resource j₀ =>
      dsimp only; rw [smul_apply, proj_inl_apply, smul_eq_mul]
      have hsub : paramGamma (q - mkPsiParam γ₀ (mnlDenom model xF)) j₀ = γ j₀ - γ₀ j₀ := rfl
      have hj : (∑ j : Fin M, (if (PsiConstraintIdx.resource j₀ : PsiConstraintIdx N M) =
          .resource j then psiDualBasisVec model B γ₀ r else 0) *
          mnlDenom model xF * (γ j - γ₀ j)) =
          psiDualBasisVec model B γ₀ r * mnlDenom model xF * (γ j₀ - γ₀ j₀) := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hjne; simp [hjne.symm]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [hsub, hj]; simp only [reduceCtorEq, ↓reduceIte, zero_mul, add_zero]; ring
    | denom =>
      dsimp only; rw [proj_inr_apply]
      have hsub : paramS (q - mkPsiParam γ₀ (mnlDenom model xF)) = s - mnlDenom model xF := rfl
      rw [hsub]; simp [mul_comm]
    | _ => simp
  have hrew : psiOptVal model K γ s - (psiOptVal model K γ₀ (mnlDenom model xF) +
      (∑ j : Fin M, psiEtaGamma model B γ₀ xF j * (γ j - γ₀ j)) +
      psiEtaS model B γ₀ * (s - mnlDenom model xF)) =
      psiParamFn model K q - psiParamFn model K p₀ - psiFirstDeriv model K B p₀ (q - p₀) := by
    rw [hbase]; simp only [p₀, q, psiParamFn_mkPsiParam]; ring
  rw [hrew]
  exact (abs_psiParamFn_sub_firstDeriv_le hA hp₀γ hp₀s
    (fun j ↦ by dsimp only [q]; rw [paramGamma_mkPsiParam]; exact hγ j)
    (by dsimp only [q]; rw [paramS_mkPsiParam]; exact hs)).trans_eq
    (by rw [norm_psiParam_sq]; rfl)

lemma hasFDerivAt_of_quad_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {p : E}
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hbound : ∀ w : E, ‖w‖ < r → ‖f (p + w) - f p - f' w‖ ≤ C * ‖w‖ ^ 2) :
    HasFDerivAt f f' p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨min r (c / (C + 1)), lt_min hr (div_pos hc (by linarith)), fun w hw ↦ ?_⟩
  rw [dist_zero_right] at hw
  have h1 : ‖f (p + w) - f p - f' w‖ ≤ (C * ‖w‖) * ‖w‖ := by
    simpa [sq, mul_assoc] using hbound w (hw.trans_le (min_le_left _ _))
  have hCw : C * ‖w‖ ≤ (C + 1) * (c / (C + 1)) :=
    mul_le_mul (by linarith) (hw.le.trans (min_le_right _ _)) (norm_nonneg w) (by linarith)
  rw [mul_div_cancel₀ _ (by linarith)] at hCw
  exact h1.trans (mul_le_mul_of_nonneg_right hCw (norm_nonneg w))

lemma exists_radius_in_open_cube {s₀ : ℝ} {p : PsiParam M}
    (hpγ : ∀ j, |paramGamma p j - γ₀ j| < ρ₀) (hps : |paramS p - s₀| < ρ₀) :
    ∃ r > 0, ∀ w : PsiParam M, ‖w‖ < r →
      (∀ j, |paramGamma (p + w) j - γ₀ j| < ρ₀) ∧ |paramS (p + w) - s₀| < ρ₀ := by
  let S : Finset ℝ :=
    insert (ρ₀ - |paramS p - s₀|) (Finset.univ.image fun j ↦ ρ₀ - |paramGamma p j - γ₀ j|)
  let r := S.min' (Finset.insert_nonempty _ _)
  have hr_pos : 0 < r := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · linarith
    · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩; linarith [hpγ j]
  refine ⟨r, hr_pos, fun w hw ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · have hr_le := Finset.min'_le S _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have hw_sq : |paramGamma w j| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_abs, norm_psiParam_sq]
      linarith [Finset.single_le_sum (fun j' _ ↦ sq_nonneg (paramGamma w j')) (Finset.mem_univ j),
        sq_nonneg (paramS w)]
    have hw_j := ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg w)).mp hw_sq).trans_lt hw
    rw [show paramGamma (p + w) j - γ₀ j = (paramGamma p j - γ₀ j) + paramGamma w j from by
      change paramGamma p j + paramGamma w j - γ₀ j = _; ring]
    linarith [abs_add_le (paramGamma p j - γ₀ j) (paramGamma w j)]
  · have hr_le := Finset.min'_le S _ (Finset.mem_insert_self _ _)
    have hw_sq : |paramS w| ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [sq_abs, norm_psiParam_sq]
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (paramGamma w j)]
    have hw_s := ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg w)).mp hw_sq).trans_lt hw
    rw [show paramS (p + w) - s₀ = (paramS p - s₀) + paramS w from by
      change paramS p + paramS w - s₀ = _; ring]
    linarith [abs_add_le (paramS p - s₀) (paramS w)]

private lemma hasFDerivAt_psiParamFn (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {p : PsiParam M} (hpγ : ∀ j, |paramGamma p j - γ₀ j| < ρ₀)
    (hps : |paramS p - mnlDenom model xF| < ρ₀) :
    HasFDerivAt (psiParamFn model K) (psiFirstDeriv model K B p) p := by
  have hB₀_pos := hA.B₀_pos
  obtain ⟨r, hr, hball⟩ := exists_radius_in_open_cube hpγ hps
  refine hasFDerivAt_of_quad_bound hr
    (show 0 ≤ (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 by positivity) fun w hw ↦ ?_
  obtain ⟨hqγ, hqs⟩ := hball w hw; rw [Real.norm_eq_abs]
  simpa [add_sub_cancel_left] using abs_psiParamFn_sub_firstDeriv_le hA
    (fun j ↦ (hpγ j).le) hps.le (fun j ↦ (hqγ j).le) hqs.le

private lemma hasFDerivAt_psiSecondDeriv
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {p : PsiParam M} (hpγ : ∀ j, |paramGamma p j - γ₀ j| < ρ₀)
    (hps : |paramS p - mnlDenom model xF| < ρ₀) :
    HasFDerivAt (fderiv ℝ (psiParamFn model K)) (psiSecondDeriv model K B p) p ∧
    ‖psiSecondDeriv model K B p‖ ≤
      2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 := by
  have hB₀_pos := hA.B₀_pos; have hχ₀_pos := hA.χ₀_pos
  have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  let L1c := Real.sqrt N * B₀ / χ₀; let L2c := Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀
  have hL12 : L1c * L2c = (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 := by
    calc L1c * L2c = Real.sqrt N ^ 2 * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 := by
          dsimp only [L1c, L2c]; ring
      _ = _ := by rw [hsqN]
  have hnorm_sec : ‖psiSecondDeriv model K B p‖ ≤
      2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    change |psiL1CLM model B p w * psiL2CLM model K B p u +
        psiL2CLM model K B p w * psiL1CLM model B p u| ≤ _
    have h1 := mul_le_mul (psiL1CLM_bound hA (fun j ↦ (hpγ j).le) w)
      (psiL2CLM_bound hA (fun j ↦ (hpγ j).le) hps.le u) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (psiL2CLM_bound hA (fun j ↦ (hpγ j).le) hps.le w)
      (psiL1CLM_bound hA (fun j ↦ (hpγ j).le) u) (abs_nonneg _) (by positivity)
    calc |psiL1CLM model B p w * psiL2CLM model K B p u +
            psiL2CLM model K B p w * psiL1CLM model B p u|
        ≤ |psiL1CLM model B p w * psiL2CLM model K B p u| +
            |psiL2CLM model K B p w * psiL1CLM model B p u| := abs_add_le _ _
      _ = |psiL1CLM model B p w| * |psiL2CLM model K B p u| +
            |psiL2CLM model K B p w| * |psiL1CLM model B p u| := by rw [abs_mul, abs_mul]
      _ ≤ (L1c * ‖w‖) * (L2c * ‖u‖) + (L2c * ‖w‖) * (L1c * ‖u‖) := add_le_add h1 h2
      _ = 2 * (L1c * L2c) * ‖w‖ * ‖u‖ := by ring
      _ = 2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 * ‖w‖ * ‖u‖ := by
          rw [hL12]; ring
  obtain ⟨r, hr, hball⟩ := exists_radius_in_open_cube hpγ hps
  let Ctot := 3 * (L1c * L1c) * L2c
  have hCtot : 0 ≤ Ctot := by dsimp only [Ctot, L1c, L2c]; positivity
  refine ⟨hasFDerivAt_of_quad_bound hr hCtot fun w hw ↦ ?_, hnorm_sec⟩
  obtain ⟨hqγ, hqs⟩ := hball w hw
  rw [(hasFDerivAt_psiParamFn hA hqγ hqs).fderiv, (hasFDerivAt_psiParamFn hA hpγ hps).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCtot (sq_nonneg _)) fun u ↦ ?_
  change |(psiFirstDeriv model K B (p + w) u - psiFirstDeriv model K B p u) -
      (psiL1CLM model B p w * psiL2CLM model K B p u +
        psiL2CLM model K B p w * psiL1CLM model B p u)| ≤ _
  obtain ⟨hunit_p, hσ_p⟩ := psiBasisMatrix_isUnit_and_singularValue_ge hA (fun j ↦ (hpγ j).le)
  obtain ⟨hunit_q, hσ_q⟩ := psiBasisMatrix_isUnit_and_singularValue_ge hA (fun j ↦ (hqγ j).le)
  have hxp_sub := (psiParamFn_sub_firstDeriv_eq hA (fun j ↦ (hpγ j).le) hps.le
    (fun j ↦ (hqγ j).le) hqs.le).1
  rw [add_sub_cancel_left p w] at hxp_sub
  let Bp := psiBasisMatrix model B (paramGamma p)
  let Bq := psiBasisMatrix model B (paramGamma (p + w))
  let xp := Bp⁻¹ *ᵥ psiBasisRhs K B (paramGamma p) (paramS p)
  let xq := Bq⁻¹ *ᵥ psiBasisRhs K B (paramGamma (p + w)) (paramS (p + w))
  have hlam_sub : psiDualBasisVec model B (paramGamma (p + w)) -
      psiDualBasisVec model B (paramGamma p) =
      psiL1CLM model B (p + w) w • (Bp⁻¹ᵀ *ᵥ model.v) := by
    obtain ⟨_, _, hpert_T⟩ := basis_perturbation_identities (model := model) (K := K) (B := B)
      p (p + w) 0 0 (psiDualBasisVec model B (paramGamma (p + w)))
    rw [add_sub_cancel_left] at hpert_T
    have hBp_diff : Bpᵀ *ᵥ (psiDualBasisVec model B (paramGamma (p + w)) -
        psiDualBasisVec model B (paramGamma p)) = psiL1CLM model B (p + w) w • model.v := by
      have hstat_p : Bpᵀ *ᵥ psiDualBasisVec model B (paramGamma p) = psiObjVec model :=
        transpose_mulVec_inv_transpose_of_isUnit hunit_p (psiObjVec model)
      have hstat_q : Bqᵀ *ᵥ psiDualBasisVec model B (paramGamma (p + w)) = psiObjVec model :=
        transpose_mulVec_inv_transpose_of_isUnit hunit_q (psiObjVec model)
      have h1 : Bpᵀ *ᵥ (psiDualBasisVec model B (paramGamma (p + w)) -
          psiDualBasisVec model B (paramGamma p)) =
          -((Bq - Bp)ᵀ *ᵥ psiDualBasisVec model B (paramGamma (p + w))) := by
        rw [Matrix.mulVec_sub, hstat_p, show Bpᵀ = Bqᵀ - (Bq - Bp)ᵀ by
          rw [Matrix.transpose_sub, sub_sub_cancel], Matrix.sub_mulVec, hstat_q]; abel
      rw [h1, hpert_T, neg_smul, neg_neg, psiL1CLM_eq_dot]
    have heq := eq_inv_transpose_mulVec_of_isUnit hunit_p hBp_diff
    rwa [Matrix.mulVec_smul] at heq
  have hdiff_first : psiFirstDeriv model K B (p + w) u - psiFirstDeriv model K B p u =
      psiL1CLM model B (p + w) w * psiL2CLM model K B p u +
        psiL1CLM model B (p + w) u * (model.v ⬝ᵥ (xq - xp)) := by
    have happly : ∀ q : PsiParam M, psiFirstDeriv model K B q u =
        psiDualBasisVec model B (paramGamma q) ⬝ᵥ fun r ↦ psiFirstRowCLM model B
          ((psiBasisMatrix model B (paramGamma q))⁻¹ *ᵥ
            psiBasisRhs K B (paramGamma q) (paramS q)) r u := fun q ↦ by
      simp [psiFirstDeriv, sum_apply, smul_apply, dotProduct]
    rw [happly, happly]
    have hrow_diff : (fun r ↦ psiFirstRowCLM model B xq r u) =
        (fun r ↦ psiFirstRowCLM model B xp r u) + (model.v ⬝ᵥ (xq - xp)) • resBasisVec B u := by
      ext r; simp only [psiFirstRowCLM, Pi.add_apply, Pi.smul_apply, smul_eq_mul, resBasisVec]
      cases B r with
      | resource j =>
        dsimp only; rw [smul_apply, smul_apply, proj_inl_apply, smul_eq_mul, smul_eq_mul]
        rw [mnlDenom_def, mnlDenom_def, dotProduct]
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
      | _ => simp
    change psiDualBasisVec model B (paramGamma (p + w)) ⬝ᵥ
          (fun r ↦ psiFirstRowCLM model B xq r u) -
        psiDualBasisVec model B (paramGamma p) ⬝ᵥ (fun r ↦ psiFirstRowCLM model B xp r u) = _
    have hL2_eq : (Bp⁻¹ᵀ *ᵥ model.v) ⬝ᵥ (fun r ↦ psiFirstRowCLM model B xp r u) =
        psiL2CLM model K B p u := by
      rw [psiL2CLM_apply_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hrow_diff, dotProduct_add, dotProduct_smul, smul_eq_mul, add_sub_right_comm,
      ← sub_dotProduct, hlam_sub, smul_dotProduct, smul_eq_mul, hL2_eq, ← psiL1CLM_eq_dot]; ring
  have hv_dx : model.v ⬝ᵥ (xq - xp) = psiL2CLM model K B p w *
      (1 + model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w)) := by
    rw [hxp_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, ← psiL2CLM_apply_eq]; ring
  rw [hdiff_first, hv_dx, show (psiL1CLM model B (p + w) w * psiL2CLM model K B p u +
        psiL1CLM model B (p + w) u *
          (psiL2CLM model K B p w * (1 + model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w)))) -
      (psiL1CLM model B p w * psiL2CLM model K B p u +
        psiL2CLM model K B p w * psiL1CLM model B p u) =
      (psiL1CLM model B (p + w) w - psiL1CLM model B p w) * psiL2CLM model K B p u +
        (psiL1CLM model B (p + w) u - psiL1CLM model B p u) * psiL2CLM model K B p w +
        psiL1CLM model B (p + w) u * psiL2CLM model K B p w *
          (model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w)) by ring]
  have hv_norm := norm_toLp_le_sqrt_mul hB₀_pos.le (fun i ↦ (model.v_pos i).le) hA.v_le_B₀
  have hσ_pT : χ₀ ≤ Bpᵀ.singularValue (N - 1) := by rwa [Matrix.singularValue_transpose]
  have hBp_v : ‖WithLp.toLp 2 (Bp⁻¹ᵀ *ᵥ model.v)‖ ≤ L1c :=
    (norm_sol_le_div_singularValue hA.one_le_N hχ₀_pos hσ_pT
      (transpose_mulVec_inv_transpose_of_isUnit hunit_p _)).trans
      (div_le_div_of_nonneg_right hv_norm hχ₀_pos.le)
  have hL1_diff : ∀ v : PsiParam M,
      |psiL1CLM model B (p + w) v - psiL1CLM model B p v| ≤ (L1c * L1c) * ‖w‖ * ‖v‖ := fun v ↦ by
    rw [psiL1CLM_eq_dot, psiL1CLM_eq_dot, ← sub_dotProduct, hlam_sub, smul_dotProduct,
      smul_eq_mul, abs_mul]
    have hb2 := (abs_dotProduct_le_norm_toLp _ _).trans (mul_le_mul hBp_v
      (norm_resBasisVec_le hA.basis_injective v) (norm_nonneg _)
      (by dsimp only [L1c]; positivity))
    exact (mul_le_mul (psiL1CLM_bound hA (fun j ↦ (hqγ j).le) w) hb2
      (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [L1c]; ring)
  have ht12 : ∀ v₁ v₂ : PsiParam M,
      |(psiL1CLM model B (p + w) v₁ - psiL1CLM model B p v₁) * psiL2CLM model K B p v₂| ≤
        (L1c * L1c) * L2c * ‖w‖ * ‖v₁‖ * ‖v₂‖ := fun v₁ v₂ ↦ by
    rw [abs_mul]
    exact (mul_le_mul (hL1_diff v₁) (psiL2CLM_bound hA (fun j ↦ (hpγ j).le) hps.le v₂)
      (abs_nonneg _) (by dsimp only [L1c]; positivity)).trans_eq (by dsimp only [L2c]; ring)
  have ht3 : |psiL1CLM model B (p + w) u * psiL2CLM model K B p w *
      (model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w))| ≤ (L1c * L1c) * L2c * ‖w‖ ^ 2 * ‖u‖ := by
    have hBq_w : ‖WithLp.toLp 2 (Bq⁻¹ *ᵥ resBasisVec B w)‖ ≤ ‖w‖ / χ₀ :=
      (norm_sol_le_div_singularValue hA.one_le_N hχ₀_pos hσ_q
        (mulVec_mulVec_inv_of_isUnit hunit_q _)).trans
        (div_le_div_of_nonneg_right (norm_resBasisVec_le hA.basis_injective w) hχ₀_pos.le)
    have hb3 : |model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w)| ≤ L1c * ‖w‖ :=
      (abs_dotProduct_le_norm_toLp _ _).trans ((mul_le_mul hv_norm hBq_w (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp only [L1c]; ring))
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (psiL1CLM_bound hA (fun j ↦ (hqγ j).le) u)
      (psiL2CLM_bound hA (fun j ↦ (hpγ j).le) hps.le w) (abs_nonneg _) (by positivity))
      hb3 (by positivity) (by positivity)).trans_eq (by dsimp only [L1c, L2c]; ring)
  have ht1 : |((psiL1CLM model B (p + w) w - psiL1CLM model B p w) * psiL2CLM model K B p u)| ≤
      (L1c * L1c) * L2c * ‖w‖ ^ 2 * ‖u‖ :=
    (ht12 w u).trans_eq (by ring)
  have ht2 : |((psiL1CLM model B (p + w) u - psiL1CLM model B p u) * psiL2CLM model K B p w)| ≤
      (L1c * L1c) * L2c * ‖w‖ ^ 2 * ‖u‖ :=
    (ht12 u w).trans_eq (by ring)
  have hsum_le : |((psiL1CLM model B (p + w) w - psiL1CLM model B p w) * psiL2CLM model K B p u +
      (psiL1CLM model B (p + w) u - psiL1CLM model B p u) * psiL2CLM model K B p w) +
      psiL1CLM model B (p + w) u * psiL2CLM model K B p w *
        (model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w))| ≤
      3 * ((L1c * L1c) * L2c) * ‖w‖ ^ 2 * ‖u‖ := by
    calc |((psiL1CLM model B (p + w) w - psiL1CLM model B p w) * psiL2CLM model K B p u +
            (psiL1CLM model B (p + w) u - psiL1CLM model B p u) * psiL2CLM model K B p w) +
            psiL1CLM model B (p + w) u * psiL2CLM model K B p w *
              (model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w))|
        ≤ |(psiL1CLM model B (p + w) w - psiL1CLM model B p w) * psiL2CLM model K B p u +
            (psiL1CLM model B (p + w) u - psiL1CLM model B p u) * psiL2CLM model K B p w| +
            |psiL1CLM model B (p + w) u * psiL2CLM model K B p w *
              (model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w))| := abs_add_le _ _
      _ ≤ |(psiL1CLM model B (p + w) w - psiL1CLM model B p w) * psiL2CLM model K B p u| +
            |(psiL1CLM model B (p + w) u - psiL1CLM model B p u) * psiL2CLM model K B p w| +
            |psiL1CLM model B (p + w) u * psiL2CLM model K B p w *
              (model.v ⬝ᵥ (Bq⁻¹ *ᵥ resBasisVec B w))| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (L1c * L1c) * L2c * ‖w‖ ^ 2 * ‖u‖ + (L1c * L1c) * L2c * ‖w‖ ^ 2 * ‖u‖ +
            (L1c * L1c) * L2c * ‖w‖ ^ 2 * ‖u‖ := add_le_add (add_le_add ht1 ht2) ht3
      _ = _ := by ring
  simpa only [add_assoc] using hsum_le.trans_eq (by dsimp only [Ctot]; ring)

/-- Twice Fréchet differentiability and repaired Hessian operator-norm bound
`‖∂²Ψ(p)‖_op ≤ 2 N B₀² (1 + B₀ K) / χ₀²` on the open `ρ₀`-neighborhood of
`(γ₀, mnlDenom model xF)`. -/
theorem psiParamFn_hessian_norm_le (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {p : PsiParam M} (hpγ : ∀ j, |paramGamma p j - γ₀ j| < ρ₀)
    (hps : |paramS p - mnlDenom model xF| < ρ₀) :
    DifferentiableAt ℝ (psiParamFn model K) p ∧
    DifferentiableAt ℝ (fderiv ℝ (psiParamFn model K)) p ∧
    ‖fderiv ℝ (fderiv ℝ (psiParamFn model K)) p‖ ≤
      2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 := by
  have hf1 := hasFDerivAt_psiParamFn hA hpγ hps
  obtain ⟨hf2, hnorm⟩ := hasFDerivAt_psiSecondDeriv hA hpγ hps
  exact ⟨hf1.differentiableAt, hf2.differentiableAt, hf2.fderiv.symm ▸ hnorm⟩

private lemma two_mul_hessian_const_le_paper
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (hM : 1 ≤ M) (hB₀ : 1 ≤ B₀) :
    2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 ≤
      8 * (M : ℝ) ^ 2 * (K : ℝ) * (N : ℝ) * B₀ ^ 3 / χ₀ ^ 2 := by
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hK : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hA.one_le_K
  have hMr : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM; nlinarith
  have h1 : 1 + B₀ * (K : ℝ) ≤ 2 * (K : ℝ) * B₀ := by nlinarith
  have h2 : 2 * (N : ℝ) * B₀ ^ 2 * (2 * (K : ℝ) * B₀) = 4 * (K : ℝ) * (N : ℝ) * B₀ ^ 3 := by ring
  exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h2).trans
    (by nlinarith [show 0 ≤ (K : ℝ) * (N : ℝ) * B₀ ^ 3 by positivity])

/-- Polynomial relaxation `‖∂²Ψ(p)‖_op ≤ 8 (M + 1)² K N B₀² (B₀ + 1) / χ₀²` on the open
`ρ₀`-neighborhood, valid for all `M : ℕ` and `B₀ > 0`. -/
theorem psiParamFn_hessian_norm_le_poly
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {p : PsiParam M} (hpγ : ∀ j, |paramGamma p j - γ₀ j| < ρ₀)
    (hps : |paramS p - mnlDenom model xF| < ρ₀) :
    ‖fderiv ℝ (fderiv ℝ (psiParamFn model K)) p‖ ≤
      8 * (M + 1 : ℝ) ^ 2 * (K : ℝ) * (N : ℝ) * B₀ ^ 2 * (B₀ + 1) / χ₀ ^ 2 := by
  have hB₀_pos := hA.B₀_pos
  refine (psiParamFn_hessian_norm_le hA hpγ hps).2.2.trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have hK : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hA.one_le_K
  have hM : (1 : ℝ) ≤ (M + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have h1 : 1 + B₀ * (K : ℝ) ≤ (K : ℝ) * (B₀ + 1) := by nlinarith
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
    (by nlinarith [show 0 ≤ (K : ℝ) * (N : ℝ) * B₀ ^ 2 * (B₀ + 1) by positivity])

/-- Under the additional normalization `1 ≤ M` and `1 ≤ B₀`, the Hessian operator norm satisfies
`‖∂²Ψ(p)‖_op ≤ 8 M² K N B₀³ / χ₀²` on the open `ρ₀`-neighborhood. -/
theorem psiParamFn_hessian_norm_le_paper_of_one_le
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (hM : 1 ≤ M) (hB₀ : 1 ≤ B₀)
    {p : PsiParam M} (hpγ : ∀ j, |paramGamma p j - γ₀ j| < ρ₀)
    (hps : |paramS p - mnlDenom model xF| < ρ₀) :
    ‖fderiv ℝ (fderiv ℝ (psiParamFn model K)) p‖ ≤
      8 * (M : ℝ) ^ 2 * (K : ℝ) * (N : ℝ) * B₀ ^ 3 / χ₀ ^ 2 :=
  (psiParamFn_hessian_norm_le hA hpγ hps).2.2.trans (two_mul_hessian_const_le_paper hA hM hB₀)

/-- Monotonicity of `psiOptVal` in `(γ, s)` when the smaller parameter is feasible. -/
theorem psiOptVal_mono_of_nonempty
    {γ₁ γ₂ : Fin M → ℝ} {s₁ s₂ : ℝ} (hfeas : ∃ x, PsiFeasible model K γ₁ s₁ x)
    (hγ : ∀ j, γ₁ j ≤ γ₂ j) (hs : s₁ ≤ s₂) :
    psiOptVal model K γ₁ s₁ ≤ psiOptVal model K γ₂ s₂ := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hsub : ∀ x, PsiFeasible model K γ₁ s₁ x → PsiFeasible model K γ₂ s₂ x := fun x hx ↦ by
    rw [psiFeasible_iff, fluidFeasible_iff] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.1, fun j ↦ (hx.1.2.2 j).trans (hγ j)⟩, hx.2.trans hs⟩
  have hbdd : BddAbove (psiObj model '' {x | PsiFeasible model K γ₂ s₂ x}) := by
    refine ⟨∑ i : Fin N, model.v i, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change PsiFeasible model K γ₂ s₂ y at hy
    rw [psiFeasible_iff, fluidFeasible_iff] at hy; rw [psiObj_def]
    exact Finset.sum_le_sum fun i _ ↦ by
      have h1 := mul_le_of_le_one_left (model.v_pos i).le (model.r_le_one i)
      have h2 := mul_le_mul_of_nonneg_left (hy.1.1 i).2
        (mul_nonneg (model.r_nonneg i) (model.v_pos i).le)
      linarith
  rw [psiOptVal_def, psiOptVal_def]
  refine csSup_le ⟨psiObj model x₀, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩; exact le_csSup hbdd ⟨y, hsub y hy, rfl⟩

/-- Monotonicity of `psiOptVal` for `0 ≤ γ₁ ≤ γ₂` and `1 ≤ s₁ ≤ s₂`. -/
theorem psiOptVal_mono (model : MNLAssortmentModel N M) (K : ℕ)
    {γ₁ γ₂ : Fin M → ℝ} {s₁ s₂ : ℝ} (hγ₀ : ∀ j, 0 ≤ γ₁ j) (hs₁ : 1 ≤ s₁)
    (hγ : ∀ j, γ₁ j ≤ γ₂ j) (hs : s₁ ≤ s₂) :
    psiOptVal model K γ₁ s₁ ≤ psiOptVal model K γ₂ s₂ :=
  psiOptVal_mono_of_nonempty ⟨0, psiFeasible_zero model hγ₀ hs₁⟩ hγ hs

/-- Explicit monotonicity and quadratic stability lower bound for `Ψ` on the closed `ρ₀`-cube in
terms of `psiEtaGamma` and `psiEtaS`. -/
theorem psiOptVal_stability_of_mem_cube
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B)
    {γ γTilde : Fin M → ℝ} {s sTilde : ℝ}
    (hγ_le : ∀ j, γTilde j ≤ γ j) (hs_le : sTilde ≤ s)
    (hγ_cube : ∀ j, |γTilde j - γ₀ j| ≤ ρ₀) (hs_cube : |sTilde - mnlDenom model xF| ≤ ρ₀) :
    psiOptVal model K γTilde sTilde ≤ psiOptVal model K γ s ∧
    psiOptVal model K γ₀ (mnlDenom model xF) -
        (∑ j : Fin M, psiEtaGamma model B γ₀ xF j * (γ₀ j - γTilde j)) -
        psiEtaS model B γ₀ * (mnlDenom model xF - sTilde) -
        ((N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2) *
          ((∑ j : Fin M, (γ₀ j - γTilde j) ^ 2) + (mnlDenom model xF - sTilde) ^ 2) ≤
      psiOptVal model K γTilde sTilde := by
  have hγ_nn : ∀ j, 0 ≤ γTilde j := fun j ↦ by
    linarith [(abs_le.mp (hγ_cube j)).1, hA.γmin_le_γ₀ j, hA.ρ₀_lt_γmin]
  have hs_one : 1 ≤ sTilde := by
    linarith [(abs_le.mp hs_cube).1, hA.denom_slack_gt_ρ₀, mnlDenom_def model xF]
  refine ⟨psiOptVal_mono model K hγ_nn hs_one hγ_le hs_le, ?_⟩
  have hquad := (abs_le.mp (psiOptVal_quad_approx_on_cube hA hγ_cube hs_cube)).1
  have hneg_sum : ∑ j : Fin M, psiEtaGamma model B γ₀ xF j * (γTilde j - γ₀ j) =
      -(∑ j : Fin M, psiEtaGamma model B γ₀ xF j * (γ₀ j - γTilde j)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq_sum : (∑ j : Fin M, (γTilde j - γ₀ j) ^ 2) + (sTilde - mnlDenom model xF) ^ 2 =
      (∑ j : Fin M, (γ₀ j - γTilde j) ^ 2) + (mnlDenom model xF - sTilde) ^ 2 := by
    congr 1; · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  rw [hneg_sum, hsq_sum] at hquad; linarith

/-- Repaired quadratic stability lower bound for `Ψ`: there exist nonnegative sensitivity
multipliers `η_γ, η_s, η_h` with `η_h ≤ 2 N B₀² (1 + B₀ K) / χ₀²`,
`‖η_γ‖₂ ≤ √N B₀ (1 + B₀ K) / χ₀`, and `η_s ≤ √N B₀ / χ₀` certifying monotonicity and the
second-order lower bound on the closed `ρ₀`-cube. -/
theorem psiOptVal_stability_lower_bound
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) :
    ∃ (η_γ : Fin M → ℝ) (η_s η_h : ℝ),
      (∀ j, 0 ≤ η_γ j) ∧ 0 ≤ η_s ∧ 0 ≤ η_h ∧
      η_h ≤ 2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 ∧
      ‖WithLp.toLp 2 η_γ‖ ≤ Real.sqrt N * B₀ * (1 + B₀ * (K : ℝ)) / χ₀ ∧
      η_s ≤ Real.sqrt N * B₀ / χ₀ ∧
      ∀ (γ γTilde : Fin M → ℝ) (s sTilde : ℝ),
        (∀ j, γTilde j ≤ γ j) → sTilde ≤ s →
        (∀ j, |γTilde j - γ₀ j| ≤ ρ₀) → |sTilde - mnlDenom model xF| ≤ ρ₀ →
        psiOptVal model K γTilde sTilde ≤ psiOptVal model K γ s ∧
        psiOptVal model K γ₀ (mnlDenom model xF) -
            (∑ j : Fin M, η_γ j * (γ₀ j - γTilde j)) -
            η_s * (mnlDenom model xF - sTilde) -
            η_h * ((∑ j : Fin M, (γ₀ j - γTilde j) ^ 2) + (mnlDenom model xF - sTilde) ^ 2) ≤
          psiOptVal model K γTilde sTilde := by
  have hB₀_pos := hA.B₀_pos
  obtain ⟨hγ_nn, hs_nn, hγ_norm, hs_le⟩ := psiEta_nonneg_and_norm_le hA
  have hnum : 0 ≤ (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) := by positivity
  have hηh_le : (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 ≤
      2 * (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg χ₀)
  exact ⟨psiEtaGamma model B γ₀ xF, psiEtaS model B γ₀,
    (N : ℝ) * B₀ ^ 2 * (1 + B₀ * (K : ℝ)) / χ₀ ^ 2, hγ_nn, hs_nn,
    div_nonneg hnum (sq_nonneg χ₀), hηh_le, hγ_norm, hs_le,
    fun _ _ _ _ hγ_le hs_le hγ_c hs_c ↦ psiOptVal_stability_of_mem_cube hA hγ_le hs_le hγ_c hs_c⟩

/-- Under `1 ≤ M` and `1 ≤ B₀`, the quadratic stability bound holds on the closed `ρ₀`-cube with
`η_h ≤ 8 M² K N B₀³ / χ₀²`. -/
theorem psiOptVal_stability_lower_bound_of_one_le
    (hA : AssumptionsA1A2A3 model K γ₀ A₀ B₀ γmin ρ₀ χ₀ xF B) (hM : 1 ≤ M) (hB₀ : 1 ≤ B₀) :
    ∃ (η_γ : Fin M → ℝ) (η_s η_h : ℝ),
      (∀ j, 0 ≤ η_γ j) ∧ 0 ≤ η_s ∧ 0 ≤ η_h ∧
      η_h ≤ 8 * (M : ℝ) ^ 2 * (K : ℝ) * (N : ℝ) * B₀ ^ 3 / χ₀ ^ 2 ∧
      ∀ (γ γTilde : Fin M → ℝ) (s sTilde : ℝ),
        (∀ j, γTilde j ≤ γ j) → sTilde ≤ s →
        (∀ j, |γTilde j - γ₀ j| ≤ ρ₀) → |sTilde - mnlDenom model xF| ≤ ρ₀ →
        psiOptVal model K γTilde sTilde ≤ psiOptVal model K γ s ∧
        psiOptVal model K γ₀ (mnlDenom model xF) -
            (∑ j : Fin M, η_γ j * (γ₀ j - γTilde j)) -
            η_s * (mnlDenom model xF - sTilde) -
            η_h * ((∑ j : Fin M, (γ₀ j - γTilde j) ^ 2) + (mnlDenom model xF - sTilde) ^ 2) ≤
          psiOptVal model K γTilde sTilde := by
  obtain ⟨η_γ, η_s, η_h, h1, h2, h3, h4, _, _, hmain⟩ := psiOptVal_stability_lower_bound hA
  exact ⟨η_γ, η_s, η_h, h1, h2, h3, h4.trans (two_mul_hessian_const_le_paper hA hM hB₀), hmain⟩

end SensitivityAndHessian

end

end Papers.arxiv_2407_05564
