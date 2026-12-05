module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10884.DataEnabledLQ
public import Papers.arxiv_2409_10884.MatrixAlgebra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Vanilla Direct Data-Driven Inverse Optimal Control

This module formalizes, under standard Lean axioms, the model-free Karush-Kuhn-Tucker (KKT)
optimality theory for data-enabled linear-quadratic control, the costate-eliminated consistency
equation, scalar ambiguity, Kronecker and duplication-matrix vectorization, null-space
identifiability up to positive scaling, condition-number LMI recovery, and a concrete $n = 1$
identifiable minimal-realization witness.

## Main declarations

- `Papers.arxiv_2409_10884.vanillaCostate`, `Papers.arxiv_2409_10884.dataEnabledLagrangian`,
  `Papers.arxiv_2409_10884.IsDataEnabledKKT`,
  `Papers.arxiv_2409_10884.exists_dataEnabledKKT_of_optimal`,
  `Papers.arxiv_2409_10884.dataEnabledLQOptimal_of_kkt`.
- `Papers.arxiv_2409_10884.IsVanillaKKTConsistent`,
  `Papers.arxiv_2409_10884.exists_vanillaKKTConsistent_of_forwardLQOptimal`,
  `Papers.arxiv_2409_10884.vanillaKKTConsistent_smul`.
- `Papers.arxiv_2409_10884.vanillaUfKronecker`, `Papers.arxiv_2409_10884.vanillaYfKronecker`,
  `Papers.arxiv_2409_10884.vanillaScaledDataTranspose`, `Papers.arxiv_2409_10884.vanillaRawPsi`,
  `Papers.arxiv_2409_10884.vanillaPsiMatrix`, `Papers.arxiv_2409_10884.vanillaParamVec`,
  `Papers.arxiv_2409_10884.finrank_ker_vanillaPsiMatrix_eq_one_iff_rank`,
  `Papers.arxiv_2409_10884.vanilla_identifiability`.
- `Papers.arxiv_2409_10884.vanillaBlockDiagQR`, `Papers.arxiv_2409_10884.IsVanillaIOCFeasible`,
  `Papers.arxiv_2409_10884.IsVanillaIOCOptimal`,
  `Papers.arxiv_2409_10884.existsUnique_vanillaIOCOptimal`,
  `Papers.arxiv_2409_10884.exists_minimal_vanillaIOC_identifiable_witness`.

## Source correspondence

Corresponds to `arXiv:2409.10884` (`main.tex`, lines 352-440 and
1057-1132): `\label{kkt_lem}`, `\eqref{kkt_cons}`, scalar ambiguity (lines 396-398),
`\eqref{id-cons}`, `\eqref{psi-eq}`, and `\label{deioc}`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2409_10884

/-! ### 1. Model-Free KKT Lagrangian, Stationarity, and Reduced Consistency -/

/-- Stacked costate $\lambda = \mathrm{col}(\lambda_{\mathrm{ini}}, \lambda_u, \lambda_y)$. -/
def vanillaCostate {Tini N m p : ℕ} (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p) → ℝ :=
  Sum.elim (Sum.elim lam_ini lam_u) lam_y

/-- Definitional unfolding of `vanillaCostate`. -/
theorem vanillaCostate_def {Tini N m p : ℕ} (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    vanillaCostate lam_ini lam_u lam_y = Sum.elim (Sum.elim lam_ini lam_u) lam_y := by rfl

/-- Coordinate evaluation of `vanillaCostate`. -/
@[simp, grind =]
theorem vanillaCostate_apply {Tini N m p : ℕ}
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ)
    (r : (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p)) :
    vanillaCostate lam_ini lam_u lam_y r = Sum.elim (Sum.elim lam_ini lam_u) lam_y r := by rfl

/-- Model-free Lagrangian $L(g, u, y, \lambda)$ for data-enabled finite-horizon LQ control. -/
def dataEnabledLagrangian {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ) (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) : ℝ :=
  dataEnabledLQCost Q R u y + dotProduct (vanillaCostate lam_ini lam_u lam_y)
    (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g -
      splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y))

/-- Definitional unfolding of `dataEnabledLagrangian`. -/
theorem dataEnabledLagrangian_def {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ) (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini g u y lam_ini lam_u lam_y =
      dataEnabledLQCost Q R u y + dotProduct (vanillaCostate lam_ini lam_u lam_y)
        (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g -
          splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y)) := by rfl

private lemma splitStack_unstackSeq_eq {Tini N m p : ℕ} (u_ini : Fin Tini × Fin m → ℝ)
    (y_ini : Fin Tini × Fin p → ℝ) (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ) :
    splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y) =
      vanillaCostate (Sum.elim u_ini y_ini) u y := by
  rw [splitStack_def, vanillaCostate_def, stackSeq_unstackSeq, stackSeq_unstackSeq,
    stackSeq_unstackSeq, stackSeq_unstackSeq]

private lemma dotProduct_vanillaCostate {Tini N m p : ℕ}
    (a_ini b_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (a_u b_u : Fin N × Fin m → ℝ) (a_y b_y : Fin N × Fin p → ℝ) :
    dotProduct (vanillaCostate a_ini a_u a_y) (vanillaCostate b_ini b_u b_y) =
      dotProduct a_ini b_ini + dotProduct a_u b_u + dotProduct a_y b_y := by
  simp only [dotProduct, Fintype.sum_sum_type, vanillaCostate_apply, Sum.elim_inl, Sum.elim_inr,
    add_assoc]

private lemma offlineDataMatrix_transpose_mulVec_vanillaCostate {Tini N T m p : ℕ}
    (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    (offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ vanillaCostate lam_ini lam_u lam_y =
      (hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_ini +
        (hankelUf Tini N T hLT u_d)ᵀ *ᵥ lam_u + (hankelYf Tini N T hLT y_d)ᵀ *ᵥ lam_y := by
  ext j; simp only [offlineDataMatrix_def, hankelPastFutureInput_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, vanillaCostate_apply, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    add_assoc]

private lemma offlineDataMatrix_mulVec_eq_blocks {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (g : Fin (T - (Tini + N) + 1) → ℝ) :
    offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g =
      vanillaCostate (hankelWp Tini N T hLT u_d y_d *ᵥ g)
        (hankelUf Tini N T hLT u_d *ᵥ g) (hankelYf Tini N T hLT y_d *ᵥ g) := by
  ext r; rcases r with ((q | q) | q) <;>
    simp [offlineDataMatrix_def, hankelPastFutureInput_def, Matrix.mulVec, dotProduct]

private lemma hasDerivAt_linear_quad (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁ + t ^ 2 * c₂) c₁ 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add c₀).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂)
  convert h using 1 <;> first | rfl | norm_num

private lemma quad_perturb_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x δ : ι → ℝ) (t : ℝ) :
    dotProduct (x + t • δ) (M *ᵥ (x + t • δ)) = dotProduct x (M *ᵥ x) +
      t * dotProduct ((2 : ℝ) • (M *ᵥ x)) δ + t ^ 2 * dotProduct δ (M *ᵥ δ) := by
  have hcross : dotProduct x (M *ᵥ δ) = dotProduct (M *ᵥ x) δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross, dotProduct_comm δ (M *ᵥ x)]; ring

/-- Directional derivative of `dataEnabledLagrangian` in $g$, matching $\lambda^T H(w^d)$. -/
theorem hasDerivAt_dataEnabledLagrangian_g {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g δg : Fin (T - (Tini + N) + 1) → ℝ) (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
        (g + t • δg) u y lam_ini lam_u lam_y)
      (dotProduct ((offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ
        vanillaCostate lam_ini lam_u lam_y) δg) 0 := by
  have hexp : (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
      (g + t • δg) u y lam_ini lam_u lam_y) =
      fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini g u y lam_ini lam_u lam_y +
        t * dotProduct ((offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ
          vanillaCostate lam_ini lam_u lam_y) δg + t ^ 2 * 0 := by
    ext t; simp only [dataEnabledLagrangian_def, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hsub : offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g +
        t • (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ δg) -
        splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y) =
        (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g -
          splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y)) +
          t • (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ δg) := by abel
    rw [hsub, dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]; ring
  rw [hexp]; exact hasDerivAt_linear_quad _ _ _

/-- Directional derivative of `dataEnabledLagrangian` in $u$, matching $2 \mathcal{R} u -
\lambda_u$. -/
theorem hasDerivAt_dataEnabledLagrangian_u {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsSymm) (u_ini : Fin Tini × Fin m → ℝ)
    (y_ini : Fin Tini × Fin p → ℝ) (g : Fin (T - (Tini + N) + 1) → ℝ)
    (u δu : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
        g (u + t • δu) y lam_ini lam_u lam_y)
      (dotProduct ((2 : ℝ) • (blockDiagWeight N R *ᵥ u) - lam_u) δu) 0 := by
  have hexp : (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
      g (u + t • δu) y lam_ini lam_u lam_y) =
      fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini g u y lam_ini lam_u lam_y +
        t * dotProduct ((2 : ℝ) • (blockDiagWeight N R *ᵥ u) - lam_u) δu +
        t ^ 2 * dotProduct δu (blockDiagWeight N R *ᵥ δu) := by
    ext t; rw [dataEnabledLagrangian_def, dataEnabledLagrangian_def, dataEnabledLQCost_def,
      dataEnabledLQCost_def, quad_perturb_symm (isSymm_blockDiagWeight N hR) u δu t,
      splitStack_unstackSeq_eq, splitStack_unstackSeq_eq]
    have hsplit : vanillaCostate (Sum.elim u_ini y_ini) (u + t • δu) y =
        vanillaCostate (Sum.elim u_ini y_ini) u y + t • vanillaCostate 0 δu 0 := by
      ext r; rcases r with ((q | q) | q) <;> simp
    rw [hsplit, sub_add_eq_sub_sub, dotProduct_sub, dotProduct_smul, dotProduct_vanillaCostate,
      sub_dotProduct]; simp only [dotProduct_zero, smul_eq_mul]; ring
  rw [hexp]; exact hasDerivAt_linear_quad _ _ _

/-- Directional derivative of `dataEnabledLagrangian` in $y$, matching $2 \mathcal{Q} y -
\lambda_y$. -/
theorem hasDerivAt_dataEnabledLagrangian_y {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin m) (Fin m) ℝ) (u_ini : Fin Tini × Fin m → ℝ)
    (y_ini : Fin Tini × Fin p → ℝ) (g : Fin (T - (Tini + N) + 1) → ℝ)
    (u : Fin N × Fin m → ℝ) (y δy : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
        g u (y + t • δy) lam_ini lam_u lam_y)
      (dotProduct ((2 : ℝ) • (blockDiagWeight N Q *ᵥ y) - lam_y) δy) 0 := by
  have hexp : (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
      g u (y + t • δy) lam_ini lam_u lam_y) =
      fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini g u y lam_ini lam_u lam_y +
        t * dotProduct ((2 : ℝ) • (blockDiagWeight N Q *ᵥ y) - lam_y) δy +
        t ^ 2 * dotProduct δy (blockDiagWeight N Q *ᵥ δy) := by
    ext t; rw [dataEnabledLagrangian_def, dataEnabledLagrangian_def, dataEnabledLQCost_def,
      dataEnabledLQCost_def, quad_perturb_symm (isSymm_blockDiagWeight N hQ) y δy t,
      splitStack_unstackSeq_eq, splitStack_unstackSeq_eq]
    have hsplit : vanillaCostate (Sum.elim u_ini y_ini) u (y + t • δy) =
        vanillaCostate (Sum.elim u_ini y_ini) u y + t • vanillaCostate 0 0 δy := by
      ext r; rcases r with ((q | q) | q) <;> simp
    rw [hsplit, sub_add_eq_sub_sub, dotProduct_sub, dotProduct_smul, dotProduct_vanillaCostate,
      sub_dotProduct]; simp only [dotProduct_zero, smul_eq_mul]; ring
  rw [hexp]; exact hasDerivAt_linear_quad _ _ _

/-- Directional derivative of `dataEnabledLagrangian` in the costate $\lambda$. -/
theorem hasDerivAt_dataEnabledLagrangian_costate {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g : Fin (T - (Tini + N) + 1) → ℝ) (u : Fin N × Fin m → ℝ) (y : Fin N × Fin p → ℝ)
    (lam_ini dlam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u dlam_u : Fin N × Fin m → ℝ) (lam_y dlam_y : Fin N × Fin p → ℝ) :
    HasDerivAt (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
        g u y (lam_ini + t • dlam_ini) (lam_u + t • dlam_u) (lam_y + t • dlam_y))
      (dotProduct (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g -
          splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y))
        (vanillaCostate dlam_ini dlam_u dlam_y)) 0 := by
  have hexp : (fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini
      g u y (lam_ini + t • dlam_ini) (lam_u + t • dlam_u) (lam_y + t • dlam_y)) =
      fun t : ℝ ↦ dataEnabledLagrangian hLT u_d y_d Q R u_ini y_ini g u y lam_ini lam_u lam_y +
        t * dotProduct (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g -
          splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u) (unstackSeq y))
          (vanillaCostate dlam_ini dlam_u dlam_y) + t ^ 2 * 0 := by
    ext t; rw [dataEnabledLagrangian_def, dataEnabledLagrangian_def]
    have hlam : vanillaCostate (lam_ini + t • dlam_ini) (lam_u + t • dlam_u) (lam_y + t • dlam_y) =
        vanillaCostate lam_ini lam_u lam_y + t • vanillaCostate dlam_ini dlam_u dlam_y := by
      ext r; rcases r with ((q | q) | q) <;> simp
    rw [hlam, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (vanillaCostate dlam_ini _ _)]; ring
  rw [hexp]; exact hasDerivAt_linear_quad _ _ _

/-- Model-free KKT stationarity and primal-feasibility system for the data-enabled LQ problem. -/
def IsDataEnabledKKT {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g_star : Fin (T - (Tini + N) + 1) → ℝ) (u_star : Fin N × Fin m → ℝ)
    (y_star : Fin N × Fin p → ℝ) (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) : Prop :=
  (offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ vanillaCostate lam_ini lam_u lam_y = 0 ∧
    (2 : ℝ) • (blockDiagWeight N R *ᵥ u_star) - lam_u = 0 ∧
    (2 : ℝ) • (blockDiagWeight N Q *ᵥ y_star) - lam_y = 0 ∧
    offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g_star -
      splitStack (unstackSeq u_ini) (unstackSeq y_ini) (unstackSeq u_star) (unstackSeq y_star) = 0

/-- Definitional unfolding of `IsDataEnabledKKT`. -/
theorem isDataEnabledKKT_def {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (u_ini : Fin Tini × Fin m → ℝ) (y_ini : Fin Tini × Fin p → ℝ)
    (g_star : Fin (T - (Tini + N) + 1) → ℝ) (u_star : Fin N × Fin m → ℝ)
    (y_star : Fin N × Fin p → ℝ) (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ) :
    IsDataEnabledKKT hLT u_d y_d Q R u_ini y_ini g_star u_star y_star lam_ini lam_u lam_y =
      ((offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ vanillaCostate lam_ini lam_u lam_y = 0 ∧
        (2 : ℝ) • (blockDiagWeight N R *ᵥ u_star) - lam_u = 0 ∧
        (2 : ℝ) • (blockDiagWeight N Q *ᵥ y_star) - lam_y = 0 ∧
        offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g_star - splitStack (unstackSeq u_ini)
          (unstackSeq y_ini) (unstackSeq u_star) (unstackSeq y_star) = 0) := by rfl

/-- Logical characterization of `IsDataEnabledKKT`. -/
@[simp, grind =]
theorem isDataEnabledKKT_iff {Tini N T m p : ℕ} {hLT : Tini + N ≤ T} {u_d : Fin T → Fin m → ℝ}
    {y_d : Fin T → Fin p → ℝ} {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {u_ini : Fin Tini × Fin m → ℝ} {y_ini : Fin Tini × Fin p → ℝ}
    {g_star : Fin (T - (Tini + N) + 1) → ℝ} {u_star : Fin N × Fin m → ℝ}
    {y_star : Fin N × Fin p → ℝ} {lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ}
    {lam_u : Fin N × Fin m → ℝ} {lam_y : Fin N × Fin p → ℝ} :
    IsDataEnabledKKT hLT u_d y_d Q R u_ini y_ini g_star u_star y_star lam_ini lam_u lam_y ↔
      (offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ vanillaCostate lam_ini lam_u lam_y = 0 ∧
        (2 : ℝ) • (blockDiagWeight N R *ᵥ u_star) - lam_u = 0 ∧
        (2 : ℝ) • (blockDiagWeight N Q *ᵥ y_star) - lam_y = 0 ∧
        offlineDataMatrix Tini N T hLT u_d y_d *ᵥ g_star - splitStack (unstackSeq u_ini)
          (unstackSeq y_ini) (unstackSeq u_star) (unstackSeq y_star) = 0 := by rfl

private lemma eq_zero_of_forall_quad_nonneg {c₁ c₂ : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t * c₁ + t ^ 2 * c₂) : c₁ = 0 := by
  have hc₂ : 0 ≤ c₂ := by linarith [h 1, h (-1)]
  rcases eq_or_lt_of_le hc₂ with rfl | hc₂_pos
  · nlinarith [h (-c₁)]
  · have hmul : 0 ≤ (4 * c₂) * ((-c₁ / (2 * c₂)) * c₁ + (-c₁ / (2 * c₂)) ^ 2 * c₂) :=
      mul_nonneg (by positivity) (h (-c₁ / (2 * c₂)))
    have hid : (4 * c₂) * ((-c₁ / (2 * c₂)) * c₁ + (-c₁ / (2 * c₂)) ^ 2 * c₂) = -c₁ ^ 2 := by
      field_simp; ring
    rw [hid] at hmul; nlinarith

/-- **Model-free KKT necessity**: for symmetric $Q$ and $R$, every optimal solution
$(g^*, u^*, y^*)$ of the data-enabled LQ problem admits costates satisfying `IsDataEnabledKKT`. -/
theorem exists_dataEnabledKKT_of_optimal {Tini N T m p : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    {u_ini : Fin Tini × Fin m → ℝ} {y_ini : Fin Tini × Fin p → ℝ}
    {g_star : Fin (T - (Tini + N) + 1) → ℝ}
    {u_star : Fin N × Fin m → ℝ} {y_star : Fin N × Fin p → ℝ}
    (hOpt : IsDataEnabledLQOptimal hLT u_d y_d Q R u_ini y_ini g_star u_star y_star) :
    ∃ (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
      (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ),
      IsDataEnabledKKT hLT u_d y_d Q R u_ini y_ini g_star u_star y_star lam_ini lam_u lam_y := by
  rw [isDataEnabledLQOptimal_def] at hOpt
  rcases hOpt with ⟨hfeas, hmin⟩
  let Wp := hankelWp Tini N T hLT u_d y_d
  let Uf := hankelUf Tini N T hLT u_d
  let Yf := hankelYf Tini N T hLT y_d
  let lam_u : Fin N × Fin m → ℝ := (2 : ℝ) • (blockDiagWeight N R *ᵥ u_star)
  let lam_y : Fin N × Fin p → ℝ := (2 : ℝ) • (blockDiagWeight N Q *ᵥ y_star)
  let w : Fin (T - (Tini + N) + 1) → ℝ := -(Ufᵀ *ᵥ lam_u + Yfᵀ *ᵥ lam_y)
  have horth : WithLp.toLp 2 w ∈ (LinearMap.ker Wp.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx; rw [LinearMap.mem_ker] at hx
    let δg : Fin (T - (Tini + N) + 1) → ℝ := x.ofLp
    have hWp_δg : hankelWp Tini N T hLT u_d y_d *ᵥ δg = 0 := congrArg WithLp.ofLp hx
    have hquad : ∀ t : ℝ, 0 ≤ t * dotProduct (Ufᵀ *ᵥ lam_u + Yfᵀ *ᵥ lam_y) δg +
        t ^ 2 * (dotProduct (Yf *ᵥ δg) (blockDiagWeight N Q *ᵥ (Yf *ᵥ δg)) +
          dotProduct (Uf *ᵥ δg) (blockDiagWeight N R *ᵥ (Uf *ᵥ δg))) := by
      intro t
      have hft : offlineDataMatrix Tini N T hLT u_d y_d *ᵥ (g_star + t • δg) =
          splitStack (unstackSeq u_ini) (unstackSeq y_ini)
            (unstackSeq (u_star + t • (Uf *ᵥ δg))) (unstackSeq (y_star + t • (Yf *ᵥ δg))) := by
        rw [splitStack_unstackSeq_eq, offlineDataMatrix_mulVec_eq_blocks]
        have hf0 := hfeas
        rw [splitStack_unstackSeq_eq, offlineDataMatrix_mulVec_eq_blocks] at hf0
        have h1 : hankelWp Tini N T hLT u_d y_d *ᵥ g_star = Sum.elim u_ini y_ini :=
          funext fun q ↦ congrFun hf0 (Sum.inl (Sum.inl q))
        have h2 : hankelUf Tini N T hLT u_d *ᵥ g_star = u_star :=
          funext fun q ↦ congrFun hf0 (Sum.inl (Sum.inr q))
        have h3 : hankelYf Tini N T hLT y_d *ᵥ g_star = y_star :=
          funext fun q ↦ congrFun hf0 (Sum.inr q)
        ext r; rcases r with ((q | q) | q) <;>
          simp [Uf, Yf, Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2, h3, hWp_δg]
      have hineq := hmin _ _ _ hft
      rw [dataEnabledLQCost_def, dataEnabledLQCost_def,
        quad_perturb_symm (isSymm_blockDiagWeight N hQ) y_star (Yf *ᵥ δg) t,
        quad_perturb_symm (isSymm_blockDiagWeight N hR) u_star (Uf *ᵥ δg) t] at hineq
      have hc1 : dotProduct lam_u (Uf *ᵥ δg) = dotProduct (Ufᵀ *ᵥ lam_u) δg := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hc2 : dotProduct lam_y (Yf *ᵥ δg) = dotProduct (Yfᵀ *ᵥ lam_y) δg := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change _ ≤ (dotProduct y_star (blockDiagWeight N Q *ᵥ y_star) +
        t * dotProduct lam_y (Yf *ᵥ δg) + _) +
        (dotProduct u_star (blockDiagWeight N R *ᵥ u_star) +
        t * dotProduct lam_u (Uf *ᵥ δg) + _) at hineq
      rw [hc1, hc2] at hineq
      have htadd : t * dotProduct (Ufᵀ *ᵥ lam_u) δg + t * dotProduct (Yfᵀ *ᵥ lam_y) δg =
          t * dotProduct (Ufᵀ *ᵥ lam_u + Yfᵀ *ᵥ lam_y) δg := by
        rw [← mul_add, add_dotProduct]
      linarith
    have hc0 := eq_zero_of_forall_quad_nonneg hquad
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [w, dotProduct_neg, neg_eq_zero]; rwa [dotProduct_comm]
  rw [LinearMap.orthogonal_ker, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, LinearMap.mem_range] at horth
  rcases horth with ⟨lam_iniE, hlam_iniE⟩
  refine ⟨lam_iniE.ofLp, lam_u, lam_y, ?_⟩
  rw [isDataEnabledKKT_iff]
  refine ⟨?_, sub_self _, sub_self _, sub_eq_zero.mpr hfeas⟩
  have hWp_eq : (hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_iniE.ofLp = w :=
    congrArg WithLp.ofLp hlam_iniE
  rw [offlineDataMatrix_transpose_mulVec_vanillaCostate, hWp_eq]
  dsimp only [w, Uf, Yf]; abel

/-- **Model-free KKT sufficiency**: when $Q \succeq 0$ and $R \succeq 0$, any primal-dual tuple
satisfying `IsDataEnabledKKT` is globally optimal for the data-enabled LQ problem. -/
theorem dataEnabledLQOptimal_of_kkt {Tini N T m p : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {u_ini : Fin Tini × Fin m → ℝ} {y_ini : Fin Tini × Fin p → ℝ}
    {g_star : Fin (T - (Tini + N) + 1) → ℝ}
    {u_star : Fin N × Fin m → ℝ} {y_star : Fin N × Fin p → ℝ}
    {lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ}
    {lam_u : Fin N × Fin m → ℝ} {lam_y : Fin N × Fin p → ℝ}
    (hKKT : IsDataEnabledKKT hLT u_d y_d Q R u_ini y_ini g_star u_star y_star
      lam_ini lam_u lam_y) :
    IsDataEnabledLQOptimal hLT u_d y_d Q R u_ini y_ini g_star u_star y_star := by
  rw [isDataEnabledKKT_iff] at hKKT
  rcases hKKT with ⟨hg_stat, hu_stat, hy_stat, hfeas_sub⟩
  have hfeas := sub_eq_zero.mp hfeas_sub
  have hlam_u : lam_u = (2 : ℝ) • (blockDiagWeight N R *ᵥ u_star) := (sub_eq_zero.mp hu_stat).symm
  have hlam_y : lam_y = (2 : ℝ) • (blockDiagWeight N Q *ᵥ y_star) := (sub_eq_zero.mp hy_stat).symm
  rw [isDataEnabledLQOptimal_def]
  refine ⟨hfeas, fun g' u' y' hfeas' ↦ ?_⟩
  let δg := g' - g_star; let δu := u' - u_star; let δy := y' - y_star
  have hdiff : offlineDataMatrix Tini N T hLT u_d y_d *ᵥ δg = vanillaCostate 0 δu δy := by
    change offlineDataMatrix Tini N T hLT u_d y_d *ᵥ (g' - g_star) = _
    rw [Matrix.mulVec_sub, hfeas', hfeas, splitStack_unstackSeq_eq, splitStack_unstackSeq_eq]
    ext r; rcases r with ((q | q) | q) <;> simp [δu, δy]
  have horth : dotProduct lam_u δu + dotProduct lam_y δy = 0 := by
    have h0 : dotProduct (vanillaCostate lam_ini lam_u lam_y)
        (offlineDataMatrix Tini N T hLT u_d y_d *ᵥ δg) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hg_stat, zero_dotProduct]
    rw [hdiff, dotProduct_vanillaCostate, dotProduct_zero, zero_add] at h0; exact h0
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.1
  have hu' : u' = u_star + (1 : ℝ) • δu := by simp [δu]
  have hy' : y' = y_star + (1 : ℝ) • δy := by simp [δy]
  rw [hu', hy', dataEnabledLQCost_def, dataEnabledLQCost_def,
    quad_perturb_symm (isSymm_blockDiagWeight N hQ_symm) y_star δy 1,
    quad_perturb_symm (isSymm_blockDiagWeight N hR_symm) u_star δu 1, ← hlam_y, ← hlam_u]
  have hnnQ := (posSemidef_blockDiagWeight N hQ).dotProduct_mulVec_nonneg δy
  have hnnR := (posSemidef_blockDiagWeight N hR).dotProduct_mulVec_nonneg δu
  simp only [star_trivial] at hnnQ hnnR; linarith

/-- Reduced KKT consistency equation
$w_p^T \lambda_{\mathrm{ini}} + 2 U_f^T \mathcal{R} \tilde{u} +
2 Y_f^T \mathcal{Q} \tilde{y} = 0$. -/
def IsVanillaKKTConsistent {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_ini +
    (2 : ℝ) • ((hankelUf Tini N T hLT u_d)ᵀ *ᵥ (blockDiagWeight N R *ᵥ u_tilde)) +
    (2 : ℝ) • ((hankelYf Tini N T hLT y_d)ᵀ *ᵥ (blockDiagWeight N Q *ᵥ y_tilde)) = 0

/-- Definitional unfolding of `IsVanillaKKTConsistent`. -/
theorem isVanillaKKTConsistent_def {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R =
      ((hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_ini +
        (2 : ℝ) • ((hankelUf Tini N T hLT u_d)ᵀ *ᵥ (blockDiagWeight N R *ᵥ u_tilde)) +
        (2 : ℝ) • ((hankelYf Tini N T hLT y_d)ᵀ *ᵥ (blockDiagWeight N Q *ᵥ y_tilde)) = 0) := by
  rfl

/-- Logical characterization of `IsVanillaKKTConsistent`. -/
@[simp, grind =]
theorem isVanillaKKTConsistent_iff {Tini N T m p : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {u_tilde : Fin N × Fin m → ℝ} {y_tilde : Fin N × Fin p → ℝ}
    {lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} :
    IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R ↔
      (hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_ini +
        (2 : ℝ) • ((hankelUf Tini N T hLT u_d)ᵀ *ᵥ (blockDiagWeight N R *ᵥ u_tilde)) +
        (2 : ℝ) • ((hankelYf Tini N T hLT y_d)ᵀ *ᵥ (blockDiagWeight N Q *ᵥ y_tilde)) = 0 := by
  rfl

/-- Equivalence between `IsVanillaKKTConsistent` and the dual stationarity equations of
`IsDataEnabledKKT`. -/
theorem isVanillaKKTConsistent_iff_exists_costate {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R ↔
      ∃ (lam_u : Fin N × Fin m → ℝ) (lam_y : Fin N × Fin p → ℝ),
        (offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ vanillaCostate lam_ini lam_u lam_y = 0 ∧
          (2 : ℝ) • (blockDiagWeight N R *ᵥ u_tilde) - lam_u = 0 ∧
          (2 : ℝ) • (blockDiagWeight N Q *ᵥ y_tilde) - lam_y = 0 := by
  rw [isVanillaKKTConsistent_iff]
  refine ⟨fun h ↦ ⟨(2 : ℝ) • (blockDiagWeight N R *ᵥ u_tilde),
    (2 : ℝ) • (blockDiagWeight N Q *ᵥ y_tilde), ?_, sub_self _, sub_self _⟩, ?_⟩
  · rw [offlineDataMatrix_transpose_mulVec_vanillaCostate, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact h
  · rintro ⟨lam_u, lam_y, hg, hu, hy⟩
    rw [offlineDataMatrix_transpose_mulVec_vanillaCostate, ← sub_eq_zero.mp hu,
      ← sub_eq_zero.mp hy, Matrix.mulVec_smul, Matrix.mulVec_smul] at hg; exact hg

/-- Forward-LQ optimal trajectories satisfy `IsVanillaKKTConsistent` on their length-$N$ suffix. -/
theorem exists_vanillaKKTConsistent_of_forwardLQOptimal {n m p Tini N T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {D : Matrix (Fin p) (Fin m) ℝ}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hObs : Matrix.IsObservable A C) (hTraj : IsLTITrajectory A B C D T u_d y_d)
    (hLag : systemLag A C ≤ Tini) (hLT : Tini + N ≤ T)
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n)
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    {x_bar : Fin n → ℝ} {u_o : Fin (Tini + N) → Fin m → ℝ} {y_o : Fin (Tini + N) → Fin p → ℝ}
    (hOpt : IsForwardLQOptimal A B C D Q R x_bar u_o y_o) :
    ∃ lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ,
      IsVanillaKKTConsistent hLT u_d y_d
        (stackSeq (suffixSeq u_o)) (stackSeq (suffixSeq y_o)) lam_ini Q R := by
  obtain ⟨g_star, hOpt1⟩ := dataEnabledLQOptimal_of_forwardLQOptimal hObs hTraj hLag hLT hPE hOpt
  obtain ⟨lam_ini, lam_u, lam_y, hKKT⟩ := exists_dataEnabledKKT_of_optimal hQ hR hOpt1
  rw [isDataEnabledKKT_iff] at hKKT
  exact ⟨lam_ini, (isVanillaKKTConsistent_iff_exists_costate hLT u_d y_d _ _ lam_ini Q R).mpr
    ⟨lam_u, lam_y, hKKT.1, hKKT.2.1, hKKT.2.2.1⟩⟩

/-! ### 2. Scalar Ambiguity and Scaling-Invariant Parameter Set -/

private lemma blockDiagWeight_smul (N : ℕ) {k : ℕ} (α : ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    blockDiagWeight N (α • M) = α • blockDiagWeight N M := by
  ext q₁ q₂; simp only [blockDiagWeight_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Scaling $(\lambda_{\mathrm{ini}}, Q, R)$ by any $\alpha \in \mathbb{R}$ preserves
`IsVanillaKKTConsistent`. -/
theorem vanillaKKTConsistent_smul {Tini N T m p : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {u_tilde : Fin N × Fin m → ℝ} {y_tilde : Fin N × Fin p → ℝ}
    {lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hCons : IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R) (α : ℝ) :
    IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde (α • lam_ini) (α • Q) (α • R) := by
  rw [isVanillaKKTConsistent_iff] at hCons ⊢
  rw [blockDiagWeight_smul, blockDiagWeight_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm (2 : ℝ) α,
    smul_comm (2 : ℝ) α, ← smul_add, ← smul_add, hCons, smul_zero]

/-- Positive scaling $(\alpha Q, \alpha R)$ preserves `IsVanillaKKTConsistent`, positive
definiteness, and membership in `scalingInvariantSet Q R`. -/
theorem vanillaKKTConsistent_smul_mem_scalingInvariantSet {Tini N T m p : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {u_tilde : Fin N × Fin m → ℝ} {y_tilde : Fin N × Fin p → ℝ}
    {lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ}
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hCons : IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R) {α : ℝ} (hα : 0 < α) :
    IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde (α • lam_ini) (α • Q) (α • R) ∧
      (α • Q, α • R) ∈ scalingInvariantSet Q R ∧ (α • Q).PosDef ∧ (α • R).PosDef :=
  ⟨vanillaKKTConsistent_smul hCons α, ⟨α, hα, rfl⟩, hQ.smul hα, hR.smul hα⟩

/-! ### 3. Kronecker Vectorization, Duplication Matrix Reduction, and Identifiability -/

/-- Step-$i$ input slice $U_{f,i}$ of `hankelUf`. -/
def vanillaUfSlice {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (i : Fin N) : Matrix (Fin m) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.of fun a j ↦ hankelUf Tini N T hLT u_d (i, a) j

/-- Definitional unfolding of `vanillaUfSlice`. -/
theorem vanillaUfSlice_def {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (i : Fin N) :
    vanillaUfSlice Tini N T hLT u_d i =
      Matrix.of fun a j ↦ hankelUf Tini N T hLT u_d (i, a) j := by rfl

/-- Entrywise evaluation of `vanillaUfSlice`. -/
@[simp, grind =]
theorem vanillaUfSlice_apply {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (i : Fin N) (a : Fin m) (j : Fin (T - (Tini + N) + 1)) :
    vanillaUfSlice Tini N T hLT u_d i a j = u_d ⟨Tini + i.1 + j.1, by omega⟩ a := by rfl

/-- Step-$i$ output slice $Y_{f,i}$ of `hankelYf`. -/
def vanillaYfSlice {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin T → Fin p → ℝ) (i : Fin N) : Matrix (Fin p) (Fin (T - (Tini + N) + 1)) ℝ :=
  Matrix.of fun b j ↦ hankelYf Tini N T hLT y_d (i, b) j

/-- Definitional unfolding of `vanillaYfSlice`. -/
theorem vanillaYfSlice_def {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin T → Fin p → ℝ) (i : Fin N) :
    vanillaYfSlice Tini N T hLT y_d i =
      Matrix.of fun b j ↦ hankelYf Tini N T hLT y_d (i, b) j := by rfl

/-- Entrywise evaluation of `vanillaYfSlice`. -/
@[simp, grind =]
theorem vanillaYfSlice_apply {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin T → Fin p → ℝ) (i : Fin N) (b : Fin p) (j : Fin (T - (Tini + N) + 1)) :
    vanillaYfSlice Tini N T hLT y_d i b j = y_d ⟨Tini + i.1 + j.1, by omega⟩ b := by rfl

/-- Future-input Kronecker sum
$\tilde{U}_f = \sum_{i=0}^{N-1} \tilde{u}_i^T \otimes 2 U_{f,i}^T$. -/
def vanillaUfKronecker {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    Matrix (Fin (T - (Tini + N) + 1)) (Fin m × Fin m) ℝ :=
  ∑ i : Fin N,
    rowVecKronecker (unstackSeq u_tilde i) ((2 : ℝ) • (vanillaUfSlice Tini N T hLT u_d i)ᵀ)

/-- Definitional unfolding of `vanillaUfKronecker`. -/
theorem vanillaUfKronecker_def {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    vanillaUfKronecker Tini N T hLT u_d u_tilde = ∑ i : Fin N, rowVecKronecker
      (unstackSeq u_tilde i) ((2 : ℝ) • (vanillaUfSlice Tini N T hLT u_d i)ᵀ) := by rfl

/-- Entrywise evaluation of `vanillaUfKronecker`. -/
@[simp, grind =]
theorem vanillaUfKronecker_apply {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (j : Fin (T - (Tini + N) + 1)) (ab : Fin m × Fin m) :
    vanillaUfKronecker Tini N T hLT u_d u_tilde j ab =
      ∑ i : Fin N, u_tilde (i, ab.1) * (2 * u_d ⟨Tini + i.1 + j.1, by omega⟩ ab.2) := by
  simp [vanillaUfKronecker_def, Matrix.sum_apply]

/-- Future-output Kronecker sum
$\tilde{Y}_f = \sum_{i=0}^{N-1} \tilde{y}_i^T \otimes 2 Y_{f,i}^T$. -/
def vanillaYfKronecker {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin T → Fin p → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    Matrix (Fin (T - (Tini + N) + 1)) (Fin p × Fin p) ℝ :=
  ∑ i : Fin N,
    rowVecKronecker (unstackSeq y_tilde i) ((2 : ℝ) • (vanillaYfSlice Tini N T hLT y_d i)ᵀ)

/-- Definitional unfolding of `vanillaYfKronecker`. -/
theorem vanillaYfKronecker_def {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin T → Fin p → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    vanillaYfKronecker Tini N T hLT y_d y_tilde = ∑ i : Fin N, rowVecKronecker
      (unstackSeq y_tilde i) ((2 : ℝ) • (vanillaYfSlice Tini N T hLT y_d i)ᵀ) := by rfl

/-- Entrywise evaluation of `vanillaYfKronecker`. -/
@[simp, grind =]
theorem vanillaYfKronecker_apply {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin T → Fin p → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (j : Fin (T - (Tini + N) + 1)) (bc : Fin p × Fin p) :
    vanillaYfKronecker Tini N T hLT y_d y_tilde j bc =
      ∑ i : Fin N, y_tilde (i, bc.1) * (2 * y_d ⟨Tini + i.1 + j.1, by omega⟩ bc.2) := by
  simp [vanillaYfKronecker_def, Matrix.sum_apply]

private lemma blockDiagWeight_mulVec_eq (N : ℕ) {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin N × Fin k → ℝ) :
    blockDiagWeight N M *ᵥ v = fun q ↦ (M *ᵥ unstackSeq v q.1) q.2 := by
  ext ⟨i, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagWeight_apply,
    unstackSeq_apply]
  have hx : ∀ x : Fin N, (∑ y : Fin k, (if i = x then M a y else 0) * v (x, y)) =
      if i = x then ∑ y : Fin k, M a y * v (x, y) else 0 := fun x ↦ by split_ifs <;> simp
  simp_rw [hx]; simp

/-- Contraction identity $\tilde{U}_f \mathrm{vec}(R) = 2 U_f^T \mathcal{R} \tilde{u}$. -/
theorem vanillaUfKronecker_mulVec_matVec {m : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (u_tilde : Fin N × Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    vanillaUfKronecker Tini N T hLT u_d u_tilde *ᵥ matVec R =
      (2 : ℝ) • ((hankelUf Tini N T hLT u_d)ᵀ *ᵥ (blockDiagWeight N R *ᵥ u_tilde)) := by
  rw [vanillaUfKronecker_def, sum_rowVecKronecker_mulVec_matVec, blockDiagWeight_mulVec_eq]
  ext j; simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply, vanillaUfSlice_apply,
    hankelUf_apply, unstackSeq_apply, Finset.mul_sum]

/-- Contraction identity $\tilde{Y}_f \mathrm{vec}(Q) = 2 Y_f^T \mathcal{Q} \tilde{y}$. -/
theorem vanillaYfKronecker_mulVec_matVec {p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (y_d : Fin T → Fin p → ℝ) (y_tilde : Fin N × Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    vanillaYfKronecker Tini N T hLT y_d y_tilde *ᵥ matVec Q =
      (2 : ℝ) • ((hankelYf Tini N T hLT y_d)ᵀ *ᵥ (blockDiagWeight N Q *ᵥ y_tilde)) := by
  rw [vanillaYfKronecker_def, sum_rowVecKronecker_mulVec_matVec, blockDiagWeight_mulVec_eq]
  ext j; simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply, vanillaYfSlice_apply,
    hankelYf_apply, unstackSeq_apply, Finset.mul_sum]

/-- Scaled transposed offline data matrix
$\begin{pmatrix} w_p^T & 2 U_f^T & 2 Y_f^T \end{pmatrix}$. -/
def vanillaScaledDataTranspose {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    Matrix (Fin (T - (Tini + N) + 1))
      ((((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p)) ℝ :=
  Matrix.fromCols
    (Matrix.fromCols (hankelWp Tini N T hLT u_d y_d)ᵀ ((2 : ℝ) • (hankelUf Tini N T hLT u_d)ᵀ))
    ((2 : ℝ) • (hankelYf Tini N T hLT y_d)ᵀ)

/-- Definitional unfolding of `vanillaScaledDataTranspose`. -/
theorem vanillaScaledDataTranspose_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    vanillaScaledDataTranspose Tini N T hLT u_d y_d = Matrix.fromCols
      (Matrix.fromCols (hankelWp Tini N T hLT u_d y_d)ᵀ ((2 : ℝ) • (hankelUf Tini N T hLT u_d)ᵀ))
      ((2 : ℝ) • (hankelYf Tini N T hLT y_d)ᵀ) := by rfl

/-- Entrywise evaluation of `vanillaScaledDataTranspose`. -/
@[simp, grind =]
theorem vanillaScaledDataTranspose_apply {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) (j : Fin (T - (Tini + N) + 1))
    (r : (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p)) :
    vanillaScaledDataTranspose Tini N T hLT u_d y_d j r = Matrix.fromCols
      (Matrix.fromCols (hankelWp Tini N T hLT u_d y_d)ᵀ ((2 : ℝ) • (hankelUf Tini N T hLT u_d)ᵀ))
      ((2 : ℝ) • (hankelYf Tini N T hLT y_d)ᵀ) j r := by rfl

private lemma vanillaScaledDataTranspose_mulVec_costate {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (a_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (a_u : Fin N × Fin m → ℝ) (a_y : Fin N × Fin p → ℝ) :
    vanillaScaledDataTranspose Tini N T hLT u_d y_d *ᵥ vanillaCostate a_ini a_u a_y =
      (offlineDataMatrix Tini N T hLT u_d y_d)ᵀ *ᵥ
        vanillaCostate a_ini ((2 : ℝ) • a_u) ((2 : ℝ) • a_y) := by
  ext j; simp only [offlineDataMatrix_def, hankelPastFutureInput_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, vanillaScaledDataTranspose_apply, vanillaCostate_apply, Sum.elim_inl,
    Sum.elim_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.transpose_apply, Matrix.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_ <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Rank preservation $\mathrm{rank}\begin{pmatrix} w_p^T & 2 U_f^T & 2 Y_f^T \end{pmatrix} =
\mathrm{rank}(H_{T_{\mathrm{ini}} + N}(w^d))$. -/
theorem rank_vanillaScaledDataTranspose {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ) :
    (vanillaScaledDataTranspose Tini N T hLT u_d y_d).rank =
      (offlineDataMatrix Tini N T hLT u_d y_d).rank := by
  have hrange : LinearMap.range (vanillaScaledDataTranspose Tini N T hLT u_d y_d).mulVecLin =
      LinearMap.range (offlineDataMatrix Tini N T hLT u_d y_d)ᵀ.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨vanillaCostate (v ∘ Sum.inl ∘ Sum.inl)
      ((2 : ℝ) • (v ∘ Sum.inl ∘ Sum.inr)) ((2 : ℝ) • (v ∘ Sum.inr)), ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨vanillaCostate (w ∘ Sum.inl ∘ Sum.inl)
        ((2⁻¹ : ℝ) • (w ∘ Sum.inl ∘ Sum.inr)) ((2⁻¹ : ℝ) • (w ∘ Sum.inr)), ?_⟩⟩
    · have hv' : v = vanillaCostate (v ∘ Sum.inl ∘ Sum.inl) (v ∘ Sum.inl ∘ Sum.inr)
          (v ∘ Sum.inr) := by ext ((q | q) | q) <;> rfl
      rw [← hv, hv', vanillaScaledDataTranspose_mulVec_costate]; rfl
    · have hw' : w = vanillaCostate (w ∘ Sum.inl ∘ Sum.inl)
          ((2 : ℝ) • (2⁻¹ : ℝ) • (w ∘ Sum.inl ∘ Sum.inr))
          ((2 : ℝ) • (2⁻¹ : ℝ) • (w ∘ Sum.inr)) := by
        rw [smul_smul, smul_smul]; norm_num; ext ((q | q) | q) <;> rfl
      rw [← hw, vanillaScaledDataTranspose_mulVec_costate, ← hw']
  rw [Matrix.rank, hrange, ← Matrix.rank, Matrix.rank_transpose]

/-- Under generalized persistency of excitation, `vanillaScaledDataTranspose` has rank
$m (T_{\mathrm{ini}} + N) + n$. -/
theorem rank_vanillaScaledDataTranspose_eq_of_pe {n m p Tini N T : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    (hPE : (offlineDataMatrix Tini N T hLT u_d y_d).rank = m * (Tini + N) + n) :
    (vanillaScaledDataTranspose Tini N T hLT u_d y_d).rank = m * (Tini + N) + n := by
  rw [rank_vanillaScaledDataTranspose, hPE]

/-- Index equivalence flattening the row partition of `offlineDataMatrix` to
`Fin ((Tini + N) * (m + p))`. -/
def vanillaRowFinEquiv (Tini N m p : ℕ) :
    ((((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p)) ≃
      Fin ((Tini + N) * (m + p)) :=
  (offlineDataRowEquiv Tini N m p).trans
    ((Equiv.prodCongrRight fun _ ↦ finSumFinEquiv).trans finProdFinEquiv)

/-- Definitional unfolding of `vanillaRowFinEquiv`. -/
theorem vanillaRowFinEquiv_def (Tini N m p : ℕ) :
    vanillaRowFinEquiv Tini N m p = (offlineDataRowEquiv Tini N m p).trans
      ((Equiv.prodCongrRight fun _ ↦ finSumFinEquiv).trans finProdFinEquiv) := by rfl

/-- Evaluation of `vanillaRowFinEquiv`. -/
@[simp, grind =]
theorem vanillaRowFinEquiv_apply (Tini N m p : ℕ)
    (r : (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕ (Fin N × Fin m)) ⊕ (Fin N × Fin p)) :
    vanillaRowFinEquiv Tini N m p r = finProdFinEquiv ((offlineDataRowEquiv Tini N m p r).1,
      finSumFinEquiv (offlineDataRowEquiv Tini N m p r).2) := by rfl

/-- Raw Kronecker matrix $\Psi = \begin{pmatrix} \mathbf{1}^T & \tilde{u}^T & \tilde{y}^T
\end{pmatrix} \otimes \begin{pmatrix} w_p^T & 2 U_f^T & 2 Y_f^T \end{pmatrix}$. -/
def vanillaRawPsi {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    Matrix (Fin (T - (Tini + N) + 1))
      (Fin ((Tini + N) * (m + p)) × Fin ((Tini + N) * (m + p))) ℝ :=
  rowVecKronecker
    (vanillaCostate (fun _ ↦ 1) u_tilde y_tilde ∘ (vanillaRowFinEquiv Tini N m p).symm)
    ((vanillaScaledDataTranspose Tini N T hLT u_d y_d).submatrix id
      (vanillaRowFinEquiv Tini N m p).symm)

/-- Definitional unfolding of `vanillaRawPsi`. -/
theorem vanillaRawPsi_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    vanillaRawPsi Tini N T hLT u_d y_d u_tilde y_tilde = rowVecKronecker
      (vanillaCostate (fun _ ↦ 1) u_tilde y_tilde ∘ (vanillaRowFinEquiv Tini N m p).symm)
      ((vanillaScaledDataTranspose Tini N T hLT u_d y_d).submatrix id
        (vanillaRowFinEquiv Tini N m p).symm) := by rfl

/-- Entrywise evaluation of `vanillaRawPsi`. -/
@[simp, grind =]
theorem vanillaRawPsi_apply {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (j : Fin (T - (Tini + N) + 1))
    (ab : Fin ((Tini + N) * (m + p)) × Fin ((Tini + N) * (m + p))) :
    vanillaRawPsi Tini N T hLT u_d y_d u_tilde y_tilde j ab =
      vanillaCostate (fun _ ↦ 1) u_tilde y_tilde ((vanillaRowFinEquiv Tini N m p).symm ab.1) *
        vanillaScaledDataTranspose Tini N T hLT u_d y_d j
          ((vanillaRowFinEquiv Tini N m p).symm ab.2) := by rfl

/-- Vectorized block-diagonal parameter vector $\mathcal{M}(\lambda_{\mathrm{ini}}, R, Q)$. -/
def vanillaRawParamVec {Tini N m p : ℕ}
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    Fin ((Tini + N) * (m + p)) × Fin ((Tini + N) * (m + p)) → ℝ :=
  matVec ((Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.diagonal lam_ini) 0 0 (blockDiagWeight N R))
      0 0 (blockDiagWeight N Q)).submatrix
    (vanillaRowFinEquiv Tini N m p).symm (vanillaRowFinEquiv Tini N m p).symm)

/-- Definitional unfolding of `vanillaRawParamVec`. -/
theorem vanillaRawParamVec_def {Tini N m p : ℕ}
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    vanillaRawParamVec (N := N) lam_ini R Q = matVec ((Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.diagonal lam_ini) 0 0 (blockDiagWeight N R))
      0 0 (blockDiagWeight N Q)).submatrix
      (vanillaRowFinEquiv Tini N m p).symm (vanillaRowFinEquiv Tini N m p).symm) := by rfl

/-- Entrywise evaluation of `vanillaRawParamVec`. -/
@[simp, grind =]
theorem vanillaRawParamVec_apply {Tini N m p : ℕ}
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (ab : Fin ((Tini + N) * (m + p)) × Fin ((Tini + N) * (m + p))) :
    vanillaRawParamVec (N := N) lam_ini R Q ab = Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.diagonal lam_ini) 0 0 (blockDiagWeight N R))
      0 0 (blockDiagWeight N Q)
      ((vanillaRowFinEquiv Tini N m p).symm ab.2)
      ((vanillaRowFinEquiv Tini N m p).symm ab.1) := by rfl

/-- Raw Kronecker contraction identity $\Psi \cdot \mathcal{M}(\lambda_{\mathrm{ini}}, R, Q) =
w_p^T \lambda_{\mathrm{ini}} + 2 U_f^T \mathcal{R} \tilde{u} + 2 Y_f^T \mathcal{Q} \tilde{y}$. -/
theorem vanillaRawPsi_mulVec_vanillaRawParamVec {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    vanillaRawPsi Tini N T hLT u_d y_d u_tilde y_tilde *ᵥ
        vanillaRawParamVec (N := N) lam_ini R Q =
      (hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_ini +
        (2 : ℝ) • ((hankelUf Tini N T hLT u_d)ᵀ *ᵥ (blockDiagWeight N R *ᵥ u_tilde)) +
        (2 : ℝ) • ((hankelYf Tini N T hLT y_d)ᵀ *ᵥ (blockDiagWeight N Q *ᵥ y_tilde)) := by
  rw [vanillaRawPsi_def, vanillaRawParamVec_def, rowVecKronecker_mulVec_matVec]
  let e := vanillaRowFinEquiv Tini N m p
  let D := Matrix.fromBlocks
    (Matrix.fromBlocks (Matrix.diagonal lam_ini) 0 0 (blockDiagWeight N R))
    0 0 (blockDiagWeight N Q)
  have hDv : D.submatrix e.symm e.symm *ᵥ (vanillaCostate (fun _ ↦ 1) u_tilde y_tilde ∘ e.symm) =
      vanillaCostate lam_ini (blockDiagWeight N R *ᵥ u_tilde)
        (blockDiagWeight N Q *ᵥ y_tilde) ∘ e.symm := by
    ext k
    have hk := Equiv.sum_comp e.symm fun r ↦
      D (e.symm k) r * vanillaCostate (fun _ ↦ 1) u_tilde y_tilde r
    change ∑ l, D (e.symm k) (e.symm l) *
      vanillaCostate (fun _ ↦ 1) u_tilde y_tilde (e.symm l) = _
    rw [hk, Fintype.sum_sum_type, Fintype.sum_sum_type, Function.comp_apply]
    rcases hr : e.symm k with ((q | q) | q)
    · simp only [D, vanillaCostate_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        mul_one]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'; exact Matrix.diagonal_apply_ne _ (Ne.symm hq')
      · intro hmem; exact False.elim (hmem (Finset.mem_univ q))
    · simp [D, Matrix.mulVec, dotProduct]
    · simp [D, Matrix.mulVec, dotProduct]
  change (vanillaScaledDataTranspose Tini N T hLT u_d y_d).submatrix id e.symm *ᵥ
      (D.submatrix e.symm e.symm *ᵥ (vanillaCostate (fun _ ↦ 1) u_tilde y_tilde ∘ e.symm)) = _
  rw [hDv]; ext j
  have hj := Equiv.sum_comp e.symm fun r ↦
    vanillaScaledDataTranspose Tini N T hLT u_d y_d j r *
      vanillaCostate lam_ini (blockDiagWeight N R *ᵥ u_tilde)
        (blockDiagWeight N Q *ᵥ y_tilde) r
  change ∑ k, vanillaScaledDataTranspose Tini N T hLT u_d y_d j (e.symm k) *
    vanillaCostate lam_ini (blockDiagWeight N R *ᵥ u_tilde)
      (blockDiagWeight N Q *ᵥ y_tilde) (e.symm k) = _
  rw [hj]
  simp only [Fintype.sum_sum_type, vanillaScaledDataTranspose_apply, vanillaCostate_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, mul_assoc, add_assoc]

private lemma rank_rowVecKronecker_eq {ι : Type*} {K : ℕ} {v : Fin K → ℝ}
    (hv : v ≠ 0) (A : Matrix ι (Fin K) ℝ) : (rowVecKronecker v A).rank = A.rank := by
  have hex : ∃ j₀ : Fin K, v j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hrange : LinearMap.range (rowVecKronecker v A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨fun k ↦ ∑ j : Fin K, v j * z (j, k), ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨fun jk ↦ if jk.1 = j₀ then (v j₀)⁻¹ * x jk.2 else 0, ?_⟩⟩
    · rw [← hz]; ext r
      simp only [Matrix.mulVec, dotProduct, rowVecKronecker_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [← hx]; ext r
      simp only [Matrix.mulVec, dotProduct, rowVecKronecker_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j₀]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [↓reduceIte]
        calc v j₀ * A r k * ((v j₀)⁻¹ * x k)
            = (v j₀ * (v j₀)⁻¹) * (A r k * x k) := by ring
          _ = A r k * x k := by rw [mul_inv_cancel₀ hj₀, one_mul]
      · intro j _ hj; simp [hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  rw [Matrix.rank, hrange, ← Matrix.rank]

/-- Rank equality $\mathrm{rank}(\Psi) = \mathrm{rank}(H_{T_{\mathrm{ini}} + N}(w^d))$ whenever
$0 < T_{\mathrm{ini}}$ and $0 < m + p$. -/
theorem vanillaRawPsi_rank_eq {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (hTini : 0 < Tini) (hmp : 0 < m + p)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    (vanillaRawPsi Tini N T hLT u_d y_d u_tilde y_tilde).rank =
      (offlineDataMatrix Tini N T hLT u_d y_d).rank := by
  let e := vanillaRowFinEquiv Tini N m p
  have hv_ne : (vanillaCostate (fun _ ↦ 1) u_tilde y_tilde ∘ e.symm) ≠ 0 := by
    intro h0
    rcases (by omega : 0 < m ∨ 0 < p) with hm | hp
    · have h1 := congrFun h0 (e (Sum.inl (Sum.inl (Sum.inl (⟨0, hTini⟩, ⟨0, hm⟩)))))
      simp [Function.comp_apply] at h1
    · have h1 := congrFun h0 (e (Sum.inl (Sum.inl (Sum.inr (⟨0, hTini⟩, ⟨0, hp⟩)))))
      simp [Function.comp_apply] at h1
  rw [vanillaRawPsi_def, rank_rowVecKronecker_eq hv_ne]
  let S := vanillaScaledDataTranspose Tini N T hLT u_d y_d
  have hrange :
      LinearMap.range (S.submatrix id e.symm).mulVecLin = LinearMap.range S.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ e, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z ∘ e.symm, ?_⟩⟩
    · rw [← hx]; ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp e fun k ↦ S j (e.symm k) * x k
    · rw [← hz]; ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      exact Equiv.sum_comp e.symm fun r ↦ S j r * z r
  rw [Matrix.rank, hrange, ← Matrix.rank, rank_vanillaScaledDataTranspose]

/-- Reduced identification matrix
$\tilde{\Psi} = \begin{pmatrix} w_p^T & \tilde{U}_f D_m & \tilde{Y}_f D_p \end{pmatrix}$. -/
def vanillaPsiMatrix {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    Matrix (Fin (T - (Tini + N) + 1))
      (((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕
        (TauCeti.upperTriangle m ⊕ TauCeti.upperTriangle p)) ℝ :=
  Matrix.fromCols (hankelWp Tini N T hLT u_d y_d)ᵀ
    (Matrix.fromCols (vanillaUfKronecker Tini N T hLT u_d u_tilde * duplicationMatrix m)
      (vanillaYfKronecker Tini N T hLT y_d y_tilde * duplicationMatrix p))

/-- Definitional unfolding of `vanillaPsiMatrix`. -/
theorem vanillaPsiMatrix_def {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde =
      Matrix.fromCols (hankelWp Tini N T hLT u_d y_d)ᵀ
        (Matrix.fromCols (vanillaUfKronecker Tini N T hLT u_d u_tilde * duplicationMatrix m)
          (vanillaYfKronecker Tini N T hLT y_d y_tilde * duplicationMatrix p)) := by rfl

/-- Entrywise evaluation of `vanillaPsiMatrix`. -/
@[simp, grind =]
theorem vanillaPsiMatrix_apply {m p : ℕ} (Tini N T : ℕ) (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ) (j : Fin (T - (Tini + N) + 1))
    (c : ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕
      (TauCeti.upperTriangle m ⊕ TauCeti.upperTriangle p)) :
    vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde j c =
      Matrix.fromCols (hankelWp Tini N T hLT u_d y_d)ᵀ
        (Matrix.fromCols (vanillaUfKronecker Tini N T hLT u_d u_tilde * duplicationMatrix m)
          (vanillaYfKronecker Tini N T hLT y_d y_tilde * duplicationMatrix p)) j c := by rfl

/-- Half-vectorized parameter vector
$\mathrm{col}(\lambda_{\mathrm{ini}}, \mathrm{vech}(R), \mathrm{vech}(Q))$. -/
def vanillaParamVec {Tini m p : ℕ} (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕
      (TauCeti.upperTriangle m ⊕ TauCeti.upperTriangle p) → ℝ :=
  Sum.elim lam_ini (Sum.elim (matVech R) (matVech Q))

/-- Definitional unfolding of `vanillaParamVec`. -/
theorem vanillaParamVec_def {Tini m p : ℕ}
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ) :
    vanillaParamVec lam_ini R Q = Sum.elim lam_ini (Sum.elim (matVech R) (matVech Q)) := by rfl

/-- Coordinate evaluation of `vanillaParamVec`. -/
@[simp, grind =]
theorem vanillaParamVec_apply {Tini m p : ℕ}
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (c : ((Fin Tini × Fin m) ⊕ (Fin Tini × Fin p)) ⊕
      (TauCeti.upperTriangle m ⊕ TauCeti.upperTriangle p)) :
    vanillaParamVec lam_ini R Q c = Sum.elim lam_ini (Sum.elim (matVech R) (matVech Q)) c := by
  rfl

/-- Duplication-reduced linear operator identity for symmetric $Q$ and $R$. -/
theorem vanillaPsiMatrix_mulVec_vanillaParamVec {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) :
    vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde *ᵥ vanillaParamVec lam_ini R Q =
      (hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_ini +
        (2 : ℝ) • ((hankelUf Tini N T hLT u_d)ᵀ *ᵥ (blockDiagWeight N R *ᵥ u_tilde)) +
        (2 : ℝ) • ((hankelYf Tini N T hLT y_d)ᵀ *ᵥ (blockDiagWeight N Q *ᵥ y_tilde)) := by
  have hsplit : vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde *ᵥ
      vanillaParamVec lam_ini R Q = (hankelWp Tini N T hLT u_d y_d)ᵀ *ᵥ lam_ini +
        ((vanillaUfKronecker Tini N T hLT u_d u_tilde * duplicationMatrix m) *ᵥ matVech R +
          (vanillaYfKronecker Tini N T hLT y_d y_tilde * duplicationMatrix p) *ᵥ matVech Q) := by
    ext j; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
  rw [hsplit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    duplicationMatrix_mulVec_matVech hR, duplicationMatrix_mulVec_matVech hQ,
    vanillaUfKronecker_mulVec_matVec, vanillaYfKronecker_mulVec_matVec, add_assoc]

/-- Null-space characterization of `IsVanillaKKTConsistent` for symmetric $Q$ and $R$. -/
theorem isVanillaKKTConsistent_iff_vanillaPsiMatrix_mulVec_eq_zero {Tini N T m p : ℕ}
    (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
    {Q : Matrix (Fin p) (Fin p) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) :
    IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R ↔
      vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde *ᵥ
        vanillaParamVec lam_ini R Q = 0 := by
  rw [isVanillaKKTConsistent_iff, vanillaPsiMatrix_mulVec_vanillaParamVec hLT u_d y_d
    u_tilde y_tilde lam_ini hQ hR]

/-- Rank-nullity equivalence between $\dim \ker(\tilde{\Psi}) = 1$ and
$\mathrm{rank}(\tilde{\Psi}) = (m + p) T_{\mathrm{ini}} + \frac{1}{2}(m(m+1) + p(p+1)) - 1$. -/
theorem finrank_ker_vanillaPsiMatrix_eq_one_iff_rank {Tini N T m p : ℕ} (hLT : Tini + N ≤ T)
    (hmp : 0 < m + p) (u_d : Fin T → Fin m → ℝ) (y_d : Fin T → Fin p → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ) :
    Module.finrank ℝ
        (LinearMap.ker (vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde).mulVecLin) = 1 ↔
      (vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde).rank =
        (m + p) * Tini + (m * (m + 1) / 2 + p * (p + 1) / 2) - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde).mulVecLin
  rw [← Matrix.rank, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    card_upperTriangle_eq, card_upperTriangle_eq] at hrn
  have hcol : Tini * m + Tini * p = (m + p) * Tini := by ring
  rw [hcol] at hrn
  have hpos : 0 < (m + p) * Tini + (m * (m + 1) / 2 + p * (p + 1) / 2) := by
    rcases (by omega : 1 ≤ m ∨ 1 ≤ p) with hm | hp
    · have h2 : 2 ≤ m * (m + 1) := Nat.mul_le_mul hm (show 2 ≤ m + 1 by omega)
      omega
    · have h2 : 2 ≤ p * (p + 1) := Nat.mul_le_mul hp (show 2 ≤ p + 1 by omega)
      omega
  omega

/-- **Null-space identifiability up to positive scaling**: if $(Q, R)$ and $(Q', R')$ are
positive-definite pairs satisfying `IsVanillaKKTConsistent` and $\dim \ker(\tilde{\Psi}) = 1$,
then $(Q, R) = (\alpha Q', \alpha R')$ and $\lambda_{\mathrm{ini}} = \alpha \lambda'_{\mathrm{ini}}$
for some $\alpha > 0$. -/
theorem vanilla_identifiability {Tini N T m p : ℕ} {hLT : Tini + N ≤ T}
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {u_tilde : Fin N × Fin m → ℝ} {y_tilde : Fin N × Fin p → ℝ}
    {lam_ini lam_ini' : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ}
    {Q Q' : Matrix (Fin p) (Fin p) ℝ} {R R' : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hQ' : Q'.PosDef) (hR' : R'.PosDef)
    (hCons : IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R)
    (hCons' : IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini' Q' R')
    (hKer : Module.finrank ℝ
      (LinearMap.ker (vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde).mulVecLin) = 1) :
    ∃ α : ℝ, 0 < α ∧ Q = α • Q' ∧ R = α • R' ∧ lam_ini = α • lam_ini' := by
  by_cases hmp : m = 0 ∧ p = 0
  · rcases hmp with ⟨rfl, rfl⟩
    refine ⟨1, one_pos, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i, ?_⟩
    ext q; rcases q with ⟨_, i⟩ | ⟨_, j⟩ <;> exact Fin.elim0 ‹_›
  · have hmp_pos : 0 < m ∨ 0 < p := by omega
    have hQs : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
    have hRs : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.1
    have hQs' : Q'.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ'.1
    have hRs' : R'.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR'.1
    let K := LinearMap.ker (vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde).mulVecLin
    let z := vanillaParamVec lam_ini R Q; let z' := vanillaParamVec lam_ini' R' Q'
    have hz : z ∈ K := (isVanillaKKTConsistent_iff_vanillaPsiMatrix_mulVec_eq_zero
      hLT u_d y_d u_tilde y_tilde lam_ini hQs hRs).mp hCons
    have hz' : z' ∈ K := (isVanillaKKTConsistent_iff_vanillaPsiMatrix_mulVec_eq_zero
      hLT u_d y_d u_tilde y_tilde lam_ini' hQs' hRs').mp hCons'
    have hz'_ne : (⟨z', hz'⟩ : K) ≠ 0 := by
      intro h0; have h0' : z' = 0 := congrArg Subtype.val h0
      rcases hmp_pos with hm | hp
      · let i₀ : Fin m := ⟨0, hm⟩
        have hd := congrFun h0' (Sum.inr (Sum.inl ⟨(i₀, i₀), le_rfl⟩))
        simp only [z', vanillaParamVec_apply, Sum.elim_inr, Sum.elim_inl, matVech_apply,
          Pi.zero_apply] at hd
        exact (hR'.diag_pos (i := i₀)).ne' hd
      · let j₀ : Fin p := ⟨0, hp⟩
        have hd := congrFun h0' (Sum.inr (Sum.inr ⟨(j₀, j₀), le_rfl⟩))
        simp only [z', vanillaParamVec_apply, Sum.elim_inr, matVech_apply, Pi.zero_apply] at hd
        exact (hQ'.diag_pos (i := j₀)).ne' hd
    have hspan : Submodule.span ℝ ({(⟨z', hz'⟩ : K)} : Set K) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_singleton hz'_ne, hKer]
    have hmem : (⟨z, hz⟩ : K) ∈ Submodule.span ℝ ({(⟨z', hz'⟩ : K)} : Set K) := by
      rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα_eq⟩
    have hz_eq : z = α • z' := (congrArg Subtype.val hα_eq).symm
    have hlam_eq : lam_ini = α • lam_ini' := funext fun q ↦ congrFun hz_eq (Sum.inl q)
    have hR_eq : R = α • R' := by
      have hv : matVech R = matVech (α • R') :=
        funext fun ij ↦ congrFun hz_eq (Sum.inr (Sum.inl ij))
      have hRs_smul : (α • R').IsSymm := by ext i j; simp [hRs'.apply i j]
      rw [← symmOfVech_matVech hRs, hv, symmOfVech_matVech hRs_smul]
    have hQ_eq : Q = α • Q' := by
      have hv : matVech Q = matVech (α • Q') :=
        funext fun ij ↦ congrFun hz_eq (Sum.inr (Sum.inr ij))
      have hQs_smul : (α • Q').IsSymm := by ext i j; simp [hQs'.apply i j]
      rw [← symmOfVech_matVech hQs, hv, symmOfVech_matVech hQs_smul]
    have hα_pos : 0 < α := by
      rcases hmp_pos with hm | hp
      · let i₀ : Fin m := ⟨0, hm⟩
        have hpos1 : 0 < R i₀ i₀ := hR.diag_pos; have hpos2 : 0 < R' i₀ i₀ := hR'.diag_pos
        rw [hR_eq, Matrix.smul_apply, smul_eq_mul] at hpos1; nlinarith
      · let j₀ : Fin p := ⟨0, hp⟩
        have hpos1 : 0 < Q j₀ j₀ := hQ.diag_pos; have hpos2 : 0 < Q' j₀ j₀ := hQ'.diag_pos
        rw [hQ_eq, Matrix.smul_apply, smul_eq_mul] at hpos1; nlinarith
    exact ⟨α, hα_pos, hQ_eq, hR_eq, hlam_eq⟩

/-! ### 4. Condition-Number LMI Formulation and Concrete Identifiable Witness -/

/-- Block-diagonal weighting matrix $\mathrm{diag}(Q, R)$ on `Fin p ⊕ Fin m`. -/
def vanillaBlockDiagQR {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ := Matrix.fromBlocks Q 0 0 R

/-- Definitional unfolding of `vanillaBlockDiagQR`. -/
theorem vanillaBlockDiagQR_def {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : vanillaBlockDiagQR Q R = Matrix.fromBlocks Q 0 0 R := by rfl

/-- Entrywise evaluation of `vanillaBlockDiagQR`. -/
@[simp, grind =]
theorem vanillaBlockDiagQR_apply {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (r c : Fin p ⊕ Fin m) :
    vanillaBlockDiagQR Q R r c = Matrix.fromBlocks Q 0 0 R r c := by rfl

private lemma vanillaBlockDiagQR_smul {p m : ℕ} (α : ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    vanillaBlockDiagQR (α • Q) (α • R) = α • vanillaBlockDiagQR Q R := by
  ext (i | i) (j | j) <;> simp

private lemma dotProduct_vanillaBlockDiagQR_mulVec {p m : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (v : Fin p ⊕ Fin m → ℝ) :
    dotProduct v (vanillaBlockDiagQR Q R *ᵥ v) = dotProduct (v ∘ Sum.inl) (Q *ᵥ (v ∘ Sum.inl)) +
      dotProduct (v ∘ Sum.inr) (R *ᵥ (v ∘ Sum.inr)) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

/-- `vanillaBlockDiagQR Q R` is positive definite iff both $Q$ and $R$ are positive definite. -/
theorem posDef_vanillaBlockDiagQR_iff {p m : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} :
    (vanillaBlockDiagQR Q R).PosDef ↔ Q.PosDef ∧ R.PosDef := by
  constructor
  · intro hQR
    have hsymm : (vanillaBlockDiagQR Q R).IsSymm := Matrix.isHermitian_iff_isSymm.mp hQR.1
    have hQ_herm : Q.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
      ext i j; exact congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hsymm
    have hR_herm : R.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
      ext i j; exact congrArg (fun M ↦ M (Sum.inr i) (Sum.inr j)) hsymm
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos hQ_herm fun x hx ↦ ?_,
      Matrix.PosDef.of_dotProduct_mulVec_pos hR_herm fun y hy ↦ ?_⟩
    · have hne : (Sum.elim x 0 : Fin p ⊕ Fin m → ℝ) ≠ 0 := fun h0 ↦
        hx (funext fun i ↦ congrFun h0 (Sum.inl i))
      have hpos := hQR.dotProduct_mulVec_pos hne; simp only [star_trivial] at hpos ⊢
      rw [dotProduct_vanillaBlockDiagQR_mulVec] at hpos; simpa using hpos
    · have hne : (Sum.elim 0 y : Fin p ⊕ Fin m → ℝ) ≠ 0 := fun h0 ↦
        hy (funext fun j ↦ congrFun h0 (Sum.inr j))
      have hpos := hQR.dotProduct_mulVec_pos hne; simp only [star_trivial] at hpos ⊢
      rw [dotProduct_vanillaBlockDiagQR_mulVec] at hpos; simpa using hpos
  · rintro ⟨hQ, hR⟩
    have hQR_herm : (vanillaBlockDiagQR Q R).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
      have hQs := Matrix.isHermitian_iff_isSymm.mp hQ.1
      have hRs := Matrix.isHermitian_iff_isSymm.mp hR.1
      ext (i | i) (j | j) <;> simp [hQs.apply, hRs.apply]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQR_herm fun v hv ↦ ?_
    simp only [star_trivial]; rw [dotProduct_vanillaBlockDiagQR_mulVec]
    by_cases hv1 : v ∘ Sum.inl = 0
    · have hv2 : v ∘ Sum.inr ≠ 0 := fun h2 ↦ hv <| by
        ext (i | j); · exact congrFun hv1 i
        · exact congrFun h2 j
      have hp1 := hQ.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
      have hp2 := hR.dotProduct_mulVec_pos hv2; simp only [star_trivial] at hp1 hp2; linarith
    · have hp1 := hQ.dotProduct_mulVec_pos hv1
      have hp2 := hR.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
      simp only [star_trivial] at hp1 hp2; linarith

/-- Feasibility predicate for the vanilla data-driven IOC condition-number LMI problem. -/
def IsVanillaIOCFeasible {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) : Prop :=
  Q.IsSymm ∧ R.IsSymm ∧ IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R ∧
    (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ vanillaBlockDiagQR Q R ∧
    vanillaBlockDiagQR Q R ≤ κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)

/-- Definitional unfolding of `IsVanillaIOCFeasible`. -/
theorem isVanillaIOCFeasible_def {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (κ : ℝ) :
    IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam_ini Q R κ =
      (Q.IsSymm ∧ R.IsSymm ∧ IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R ∧
        (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ vanillaBlockDiagQR Q R ∧
        vanillaBlockDiagQR Q R ≤ κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)) := by rfl

/-- Logical characterization of `IsVanillaIOCFeasible`. -/
@[simp, grind =]
theorem isVanillaIOCFeasible_iff {Tini N T m p : ℕ} {hLT : Tini + N ≤ T} {u_d : Fin T → Fin m → ℝ}
    {y_d : Fin T → Fin p → ℝ} {u_tilde : Fin N × Fin m → ℝ} {y_tilde : Fin N × Fin p → ℝ}
    {lam_ini : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {κ : ℝ} :
    IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam_ini Q R κ ↔
      Q.IsSymm ∧ R.IsSymm ∧ IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_ini Q R ∧
        (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ vanillaBlockDiagQR Q R ∧
        vanillaBlockDiagQR Q R ≤ κ • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) := by rfl

/-- Optimality predicate minimizing $\kappa^2$ over `IsVanillaIOCFeasible`. -/
def IsVanillaIOCOptimal {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_hat : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ) (Q_hat : Matrix (Fin p) (Fin p) ℝ)
    (R_hat : Matrix (Fin m) (Fin m) ℝ) (κ_hat : ℝ) : Prop :=
  IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam_hat Q_hat R_hat κ_hat ∧
    ∀ lam' Q' R' κ',
      IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam' Q' R' κ' → κ_hat ^ 2 ≤ κ' ^ 2

/-- Definitional unfolding of `IsVanillaIOCOptimal`. -/
theorem isVanillaIOCOptimal_def {Tini N T m p : ℕ} (hLT : Tini + N ≤ T) (u_d : Fin T → Fin m → ℝ)
    (y_d : Fin T → Fin p → ℝ) (u_tilde : Fin N × Fin m → ℝ) (y_tilde : Fin N × Fin p → ℝ)
    (lam_hat : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ) (Q_hat : Matrix (Fin p) (Fin p) ℝ)
    (R_hat : Matrix (Fin m) (Fin m) ℝ) (κ_hat : ℝ) :
    IsVanillaIOCOptimal hLT u_d y_d u_tilde y_tilde lam_hat Q_hat R_hat κ_hat =
      (IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam_hat Q_hat R_hat κ_hat ∧
        ∀ lam' Q' R' κ', IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam' Q' R' κ' →
          κ_hat ^ 2 ≤ κ' ^ 2) := by rfl

/-- Logical characterization of `IsVanillaIOCOptimal`. -/
@[simp, grind =]
theorem isVanillaIOCOptimal_iff {Tini N T m p : ℕ} {hLT : Tini + N ≤ T} {u_d : Fin T → Fin m → ℝ}
    {y_d : Fin T → Fin p → ℝ} {u_tilde : Fin N × Fin m → ℝ} {y_tilde : Fin N × Fin p → ℝ}
    {lam_hat : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ} {Q_hat : Matrix (Fin p) (Fin p) ℝ}
    {R_hat : Matrix (Fin m) (Fin m) ℝ} {κ_hat : ℝ} :
    IsVanillaIOCOptimal hLT u_d y_d u_tilde y_tilde lam_hat Q_hat R_hat κ_hat ↔
      IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam_hat Q_hat R_hat κ_hat ∧
        ∀ lam' Q' R' κ', IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam' Q' R' κ' →
          κ_hat ^ 2 ≤ κ' ^ 2 := by rfl

private lemma posDef_of_one_le {ι : Type*} [Finite ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM_symm : M.IsSymm) (h1 : (1 : Matrix ι ι ℝ) ≤ M) : M.PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hM_symm)
    fun v hv ↦ ?_
  rw [Matrix.le_iff] at h1; have hsub := h1.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hsub ⊢
  have hex : ∃ i : ι, v i ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hv_pos : 0 < dotProduct v v := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  linarith

/-- **Existence, uniqueness, and exact ray recovery for vanilla data-driven IOC**. -/
theorem existsUnique_vanillaIOCOptimal {Tini N T m p : ℕ} {hLT : Tini + N ≤ T} (hmp : 0 < m + p)
    {u_d : Fin T → Fin m → ℝ} {y_d : Fin T → Fin p → ℝ}
    {u_tilde : Fin N × Fin m → ℝ} {y_tilde : Fin N × Fin p → ℝ}
    {lam_true : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ}
    {Q_true : Matrix (Fin p) (Fin p) ℝ} {R_true : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q_true.PosDef) (hR : R_true.PosDef)
    (hCons : IsVanillaKKTConsistent hLT u_d y_d u_tilde y_tilde lam_true Q_true R_true)
    (hKer : Module.finrank ℝ
      (LinearMap.ker (vanillaPsiMatrix Tini N T hLT u_d y_d u_tilde y_tilde).mulVecLin) = 1) :
    ∃ (lam_hat : (Fin Tini × Fin m) ⊕ (Fin Tini × Fin p) → ℝ)
      (Q_hat : Matrix (Fin p) (Fin p) ℝ) (R_hat : Matrix (Fin m) (Fin m) ℝ) (κ_hat : ℝ),
      IsVanillaIOCOptimal hLT u_d y_d u_tilde y_tilde lam_hat Q_hat R_hat κ_hat ∧
        (Q_hat, R_hat) ∈ scalingInvariantSet Q_true R_true ∧
        ∀ lam' Q' R' κ', IsVanillaIOCOptimal hLT u_d y_d u_tilde y_tilde lam' Q' R' κ' →
          lam' = lam_hat ∧ Q' = Q_hat ∧ R' = R_hat ∧ κ' = κ_hat := by
  have hne : Nonempty (Fin p ⊕ Fin m) := by
    rcases (by omega : 0 < p ∨ 0 < m) with hp | hm
    · exact ⟨Sum.inl ⟨0, hp⟩⟩
    · exact ⟨Sum.inr ⟨0, hm⟩⟩
  let M₀ := vanillaBlockDiagQR Q_true R_true
  have hM₀ : M₀.PosDef := posDef_vanillaBlockDiagQR_iff.mpr ⟨hQ, hR⟩
  obtain ⟨h1_star, h2_star, hα_pos, _, hray⟩ := posDef_ray_condNumber_lmi_unique hM₀
  let αStar := (minPosDefEigenvalue hM₀)⁻¹
  let κStar := maxPosDefEigenvalue hM₀ / minPosDefEigenvalue hM₀
  have hQs : Q_true.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hRs : R_true.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.1
  have hfeas_hat : IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde
      (αStar • lam_true) (αStar • Q_true) (αStar • R_true) κStar := by
    rw [isVanillaIOCFeasible_iff]
    refine ⟨by ext i j; simp [hQs.apply i j], by ext i j; simp [hRs.apply i j],
      vanillaKKTConsistent_smul hCons αStar, ?_, ?_⟩ <;> rw [vanillaBlockDiagQR_smul]
    · exact h1_star
    · exact h2_star
  have hfeas_ray : ∀ lam' Q' R' κ',
      IsVanillaIOCFeasible hLT u_d y_d u_tilde y_tilde lam' Q' R' κ' →
        ∃ α : ℝ, 0 < α ∧ Q' = α • Q_true ∧ R' = α • R_true ∧ lam' = α • lam_true ∧
          (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) ≤ α • M₀ ∧
          α • M₀ ≤ κ' • (1 : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ) := by
    intro lam' Q' R' κ' hf; rw [isVanillaIOCFeasible_iff] at hf
    rcases hf with ⟨hQs', hRs', hCons', h1', h2'⟩
    have hM'_symm : (vanillaBlockDiagQR Q' R').IsSymm := by
      ext (i | i) (j | j) <;> simp [hQs'.apply, hRs'.apply]
    obtain ⟨hQ'_pd, hR'_pd⟩ := posDef_vanillaBlockDiagQR_iff.mp (posDef_of_one_le hM'_symm h1')
    obtain ⟨α, hα, rfl, rfl, rfl⟩ := vanilla_identifiability hQ'_pd hR'_pd hQ hR hCons' hCons hKer
    rw [vanillaBlockDiagQR_smul] at h1' h2'
    exact ⟨α, hα, rfl, rfl, rfl, h1', h2'⟩
  have hopt_hat : IsVanillaIOCOptimal hLT u_d y_d u_tilde y_tilde
      (αStar • lam_true) (αStar • Q_true) (αStar • R_true) κStar := by
    rw [isVanillaIOCOptimal_iff]; refine ⟨hfeas_hat, fun lam' Q' R' κ' hf ↦ ?_⟩
    obtain ⟨α, _, _, _, _, h1', h2'⟩ := hfeas_ray lam' Q' R' κ' hf
    exact (hray α κ' h1' h2').1
  refine ⟨αStar • lam_true, αStar • Q_true, αStar • R_true, κStar, hopt_hat,
    ⟨αStar, hα_pos, rfl⟩, fun lam' Q' R' κ' hopt' ↦ ?_⟩
  rw [isVanillaIOCOptimal_iff] at hopt'
  obtain ⟨α, _, rfl, rfl, rfl, h1', h2'⟩ := hfeas_ray _ _ _ _ hopt'.1
  have hsq_eq : κ' ^ 2 = κStar ^ 2 :=
    le_antisymm (hopt'.2 _ _ _ _ hfeas_hat) (hray α κ' h1' h2').1
  obtain ⟨rfl, rfl⟩ := (hray α κ' h1' h2').2.mp hsq_eq
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete $n = 1, m = 1, p = 1, T_{\mathrm{ini}} = 1, N = 2, T = 7$ minimal-realization witness
satisfying generalized persistency of excitation, forward-LQ optimality, and
$\mathrm{rank}(\tilde{\Psi}) = 3$ ($\dim \ker(\tilde{\Psi}) = 1$). -/
theorem exists_minimal_vanillaIOC_identifiable_witness :
    ∃ (A B C D : Matrix (Fin 1) (Fin 1) ℝ) (u_d y_d : Fin 7 → Fin 1 → ℝ)
      (Q_true R_true : Matrix (Fin 1) (Fin 1) ℝ) (x_bar : Fin 1 → ℝ)
      (u_o y_o : Fin (1 + 2) → Fin 1 → ℝ),
      IsMinimalRealization A B C ∧ systemLag A C = 1 ∧ IsLTITrajectory A B C D 7 u_d y_d ∧
        (offlineDataMatrix 1 2 7 (by omega) u_d y_d).rank = 4 ∧ Q_true.PosDef ∧ R_true.PosDef ∧
        IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o ∧
        (vanillaPsiMatrix 1 2 7 (by omega) u_d y_d
          (stackSeq (suffixSeq u_o)) (stackSeq (suffixSeq y_o))).rank = 3 ∧
        Module.finrank ℝ (LinearMap.ker (vanillaPsiMatrix 1 2 7 (by omega) u_d y_d
          (stackSeq (suffixSeq u_o)) (stackSeq (suffixSeq y_o))).mulVecLin) = 1 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1; let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1; let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u_d : Fin 7 → Fin 1 → ℝ := fun t _ ↦ if (t : ℕ) = 3 then 1 else 0
  let y_d : Fin 7 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D 0 (extendFinSeq u_d) k
  let Q_true : Matrix (Fin 1) (Fin 1) ℝ := 1; let R_true : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x_bar : Fin 1 → ℝ := fun _ ↦ 1
  let u_o : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ -(3 / 5 : ℝ), fun _ ↦ -(1 / 5 : ℝ), fun _ ↦ 0]
  let y_o : Fin 3 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k
  have hCtrl : Matrix.IsControllable A B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank, Matrix.rank_eq_card_iff_vecMul_injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0)
    ext i; fin_cases i; simpa [A, B, Matrix.vecMul, dotProduct] using hv0
  have hObs : Matrix.IsObservable A C := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0)
    ext i; fin_cases i; simpa [A, C, Matrix.mulVec, dotProduct] using hv0
  have hLag : systemLag A C = 1 :=
    le_antisymm (systemLag_le_dim hObs (by omega)) (one_le_systemLag hObs)
  have hTraj : IsLTITrajectory A B C D 7 u_d y_d := ⟨0, fun _ ↦ rfl⟩
  have hPE4 : IsPersistentlyExciting 4 7 (by omega) (by omega) u_d := by
    rw [isPersistentlyExciting_iff_vecMul_injective]
    intro v₁ v₂ hv
    have hc0 := congrFun hv 0; have hc1 := congrFun hv 1
    have hc2 := congrFun hv 2; have hc3 := congrFun hv 3
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Fin.sum_univ_one, inputHankel_apply, u_d] at hc0 hc1 hc2 hc3
    ext ⟨t, i⟩; fin_cases i; fin_cases t
    · simpa using hc3
    · simpa using hc2
    · simpa using hc1
    · simpa using hc0
  have hRank_off : (offlineDataMatrix 1 2 7 (by omega) u_d y_d).rank = 4 := by
    rw [rank_offlineDataMatrix]
    exact (generalized_fundamental_lemma hObs hTraj (by omega) (by omega)).mp
      (willems_fundamental_lemma hCtrl hTraj (L := 3) (by omega) (by omega) hPE4)
  have hy_d_val : ∀ k : Fin 7, y_d k 0 = if 4 ≤ (k : ℕ) then 1 else 0 := by
    intro k; fin_cases k <;> simp [y_d, ltiOutput_def, A, B, C, D, u_d, extendFinSeq_def]
  have hy_o_val : y_o 0 0 = 1 ∧ y_o 1 0 = 2 / 5 ∧ y_o 2 0 = 1 / 5 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [y_o, ltiOutput_def, A, B, C, D, u_o, x_bar, extendFinSeq_def]
    · simp [y_o, ltiOutput_def, A, B, C, D, u_o, x_bar, extendFinSeq_def]; norm_num
    · simp [y_o, ltiOutput_def, A, B, C, D, u_o, x_bar, extendFinSeq_def]; norm_num
  have hOpt : IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o := by
    rw [isForwardLQOptimal_def]
    refine ⟨fun _ ↦ rfl, fun u ↦ ?_⟩
    have hu0 : ltiOutput A B C D x_bar (extendFinSeq u) (0 : Fin 3) 0 = 1 := by
      simp [ltiOutput_def, A, B, C, D, x_bar, extendFinSeq_def]
    have hu1 : ltiOutput A B C D x_bar (extendFinSeq u) (1 : Fin 3) 0 = 1 + u 0 0 := by
      simp [ltiOutput_def, A, B, C, D, x_bar, extendFinSeq_def]
    have hu2 : ltiOutput A B C D x_bar (extendFinSeq u) (2 : Fin 3) 0 = 1 + u 0 0 + u 1 0 := by
      simp [ltiOutput_def, A, B, C, D, x_bar, extendFinSeq_def]
    have huo2 : u_o 2 0 = 0 := rfl
    simp only [forwardLQCost_def, Fin.sum_univ_three, dotProduct, Fin.sum_univ_one,
      Matrix.mulVec, Q_true, R_true, Matrix.one_apply_eq, one_mul, hy_o_val.1, hy_o_val.2.1,
      hy_o_val.2.2, hu0, hu1, hu2, huo2]
    have huo0 : u_o 0 0 = -(3 / 5 : ℝ) := rfl; have huo1 : u_o 1 0 = -(1 / 5 : ℝ) := rfl
    rw [huo0, huo1]
    nlinarith [sq_nonneg (u 0 0 + 3 / 5), sq_nonneg (u 1 0 + (1 / 2) * u 0 0 + 1 / 2),
      sq_nonneg (u 2 0)]
  let Psi := vanillaPsiMatrix 1 2 7 (by omega) u_d y_d
    (stackSeq (suffixSeq u_o)) (stackSeq (suffixSeq y_o))
  let v₀ := vanillaParamVec (Tini := 1) (Sum.elim (fun _ ↦ -(6 / 5 : ℝ)) (fun _ ↦ -(6 / 5 : ℝ)))
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hPsi_mul : ∀ z, Psi *ᵥ z =
      ![0, 0,
        -(2 / 5) * z (Sum.inr (Sum.inl ⟨(0, 0), le_rfl⟩)) +
          (2 / 5) * z (Sum.inr (Sum.inr ⟨(0, 0), le_rfl⟩)),
        z (Sum.inl (Sum.inl (0, 0))) + (6 / 5) * z (Sum.inr (Sum.inr ⟨(0, 0), le_rfl⟩)),
        z (Sum.inl (Sum.inr (0, 0))) + (6 / 5) * z (Sum.inr (Sum.inr ⟨(0, 0), le_rfl⟩))] := by
    intro z
    let rz := z (Sum.inr (Sum.inl ⟨(0, 0), le_rfl⟩))
    let qz := z (Sum.inr (Sum.inr ⟨(0, 0), le_rfl⟩))
    have hz_eq : z = vanillaParamVec (Tini := 1) (z ∘ Sum.inl)
        (rz • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (qz • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      ext ((⟨t, i⟩ | ⟨t, i⟩) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩))
      · fin_cases t; fin_cases i; rfl
      · fin_cases t; fin_cases i; rfl
      · fin_cases a; fin_cases b; simp [rz]
      · fin_cases a; fin_cases b; simp [qz]
    have hQs : (qz • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
      ext i j; fin_cases i; fin_cases j; simp
    have hRs : (rz • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hz_eq, vanillaPsiMatrix_mulVec_vanillaParamVec _ _ _ _ _ _ hQs hRs]
    (ext j; fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.transpose_apply,
      hankelWp_def, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, hankelUp_apply,
      hankelYp_apply, hankelUf_apply, hankelYf_apply, blockDiagWeight_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      stackSeq_apply, suffixSeq_def, Fin.natAdd, u_d, u_o, hy_d_val]) <;>
      norm_num [rz, qz, hy_o_val.2.1, hy_o_val.2.2] <;> ring
  have hv₀_ker : v₀ ∈ LinearMap.ker Psi.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hPsi_mul]
    ext j; fin_cases j <;> norm_num [v₀]
  have hv₀_ne : (⟨v₀, hv₀_ker⟩ : LinearMap.ker Psi.mulVecLin) ≠ 0 := by
    intro h0
    have hc := congrFun (congrArg Subtype.val h0) (Sum.inr (Sum.inr ⟨(0, 0), le_rfl⟩))
    simp [v₀] at hc
  have hspan : Submodule.span ℝ ({(⟨v₀, hv₀_ker⟩ : LinearMap.ker Psi.mulVecLin)} : Set _) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨z, hz⟩ _
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hPsi_mul] at hz
    have hz2 := congrFun hz 2; have hz3 := congrFun hz 3; have hz4 := congrFun hz 4
    simp only [Matrix.cons_val, Pi.zero_apply] at hz2 hz3 hz4
    rw [Submodule.mem_span_singleton]
    refine ⟨z (Sum.inr (Sum.inr ⟨(0, 0), le_rfl⟩)), ?_⟩
    ext x; rcases x with (⟨t, i⟩ | ⟨t, i⟩) | (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)
    · fin_cases t; fin_cases i; simp [v₀]; linarith
    · fin_cases t; fin_cases i; simp [v₀]; linarith
    · fin_cases a; fin_cases b; simp [v₀]; linarith
    · fin_cases a; fin_cases b; simp [v₀]
  have hKer : Module.finrank ℝ (LinearMap.ker Psi.mulVecLin) = 1 := by
    rw [← finrank_top, ← hspan, finrank_span_singleton hv₀_ne]
  have hRank_psi : Psi.rank = 3 := by
    have hr := (finrank_ker_vanillaPsiMatrix_eq_one_iff_rank (Tini := 1) (N := 2) (T := 7)
      (m := 1) (p := 1) (by omega) (by omega) u_d y_d _ _).mp hKer
    simpa using hr
  exact ⟨A, B, C, D, u_d, y_d, Q_true, R_true, x_bar, u_o, y_o, ⟨hCtrl, hObs⟩, hLag, hTraj,
    hRank_off, Matrix.PosDef.one, Matrix.PosDef.one, hOpt, hRank_psi, hKer⟩

end Papers.arxiv_2409_10884
