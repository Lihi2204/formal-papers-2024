module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "Symmetries in the linear
   theory of the deformation of thin shells", arXiv:2406.05997 (v2),
   https://arxiv.org/abs/2406.05997. Original paper copyright (c) 2024 Yoshiki Jikumaru, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05997.GoldenweizerCompatibility

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Papers.arxiv_2406_05997.SymmetryTheory

/-!
# Zero-Shear Zero-Twist Symmetries and Theorem 7.1

This module formalizes the zero-shear, zero-twist ($\omega = \tau = 0$) symmetry theory of thin
shells from Section 7 of Yoshiki Jikumaru, *Symmetries in the linear theory of the deformation of
thin shells*, `arXiv:2406.05997v2`, in Lean with standard Lean axioms:

1. **Zero-shear zero-twist reduction and Fréchet linearization of GMC**: reduces $L', M'$ at
   $\omega = \tau = 0$ to `connMatL P H0'` and `connMatM Q K0'`, proves that the Fréchet
   (directional) derivative of the matrix and scalar Gauss–Mainardi–Codazzi operators yields the
   linearized GMC system (`IsLinearizedGMCSystemOn`), identifies it with Gol'denweizer's system at
   $\omega = \tau = 0$, and lifts symmetries to fundamental-form data $(A_1, A_2, \kappa_1,
   \kappa_2)$ (`ffSymP`, `ffSymQ`, `ffSymH0`, `ffSymK0`, `IsFundamentalFormSymmetryOn`).
2. **Theorem 7.1 (strains from fundamental-form symmetries)**: proves that every symmetry
   $(S_{A_1}, S_{A_2}, S_{\kappa_1}, S_{\kappa_2})$ of $(A_1, A_2, \kappa_1, \kappa_2)$ yields
   compatible zero-shear zero-twist strains $(\varepsilon_1, \varepsilon_2, k_1, k_2)$ via
   $\varepsilon_i = S_{A_i} / A_i$, $k_i = S_{\kappa_i} + (S_{A_i} / A_i) \kappa_i$, together with
   the exact converse equivalence and infinite-family criterion
   (`HasInfinitelyManyZeroShearCompatibleStrainsOn`).

Examples 7.2–7.4 are formalized in `Papers.arxiv_2406_05997.SolitonExamples`.

## Main declarations

- Part 1: `strainMatL'_zero_shear_twist`, `strainMatM'_zero_shear_twist`, `gmcGaussOp`,
  `gmcMC1Op`, `gmcMC2Op`, `gmcMatOp`, `IsLinearizedGMCSystemOn`, `hasDerivAt_gmcMatOp`,
  `hasDerivAt_gmcScalars_zero_iff_isLinearizedGMCSystemOn`,
  `isGoldenweizerSystemOn_zero_shear_twist_iff`, `ffSymP`, `ffSymQ`, `ffSymH0`, `ffSymK0`,
  `hasDerivAt_ffP_perturb`, `hasDerivAt_ffQ_perturb`, `hasDerivAt_ffH0_perturb`,
  `hasDerivAt_ffK0_perturb`, `IsFundamentalFormSymmetryOn`,
  `hasDerivAt_gmcFundamentalForm_zero_iff`.
- Part 2: `strainP_zero_of_symmetry`, `strainQ_zero_of_symmetry`, `goldenweizerH0'_of_symmetry`,
  `goldenweizerK0'_of_symmetry`, `theorem_7_1_strain_symmetry`,
  `theorem_7_1_strain_symmetry_converse`, `theorem_7_1_strain_symmetry_iff`,
  `HasInfinitelyManyZeroShearCompatibleStrainsOn`, `isGoldenweizerStrainsOn_zero_congr`.

## Source correspondence

Corresponds to Section 7 (*The symmetry properties in the case $\omega = \tau = 0$*, eqs.
(44)–(52), Theorem 7.1) of `arXiv:2406.05997v2`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2406_05997

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Private calculus helpers -/

section PrivateHelpers

private lemma hasDerivAt_affine_zero' (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
  simpa only [zero_add, one_mul] using
    (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const b)

private lemma hasDerivAt_quad_zero (a b c : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a + ε * b + ε ^ 2 * c) b 0 := by
  have hq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c) 0 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c).congr_deriv (by norm_num)
  simpa only [add_zero] using (hasDerivAt_affine_zero' a b).fun_add hq

end PrivateHelpers

/-! ### 1. Zero-shear zero-twist reduction and Fréchet linearization of GMC -/

section LinearizedGMC

/-- Under $\omega = \tau = 0$ (and $\omega_\alpha = 0$), the strain perturbation matrix
`strainMatL'` reduces to `connMatL P H0'`. -/
theorem strainMatL'_zero_shear_twist (A₁ p H0 P H0' : ℝ) :
    strainMatL' A₁ p H0 P 0 0 H0' 0 = connMatL P H0' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      strainMatL'_00, strainMatL'_01, strainMatL'_02,
      strainMatL'_10, strainMatL'_11, strainMatL'_12,
      strainMatL'_20, strainMatL'_21, strainMatL'_22,
      connMatL_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Under $\omega = \tau = 0$ (and $\omega_\beta = 0$), the strain perturbation matrix
`strainMatM'` reduces to `connMatM Q K0'`. -/
theorem strainMatM'_zero_shear_twist (A₂ q K0 Q K0' : ℝ) :
    strainMatM' A₂ q K0 Q 0 0 K0' 0 = connMatM Q K0' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      strainMatM'_00, strainMatM'_01, strainMatM'_02,
      strainMatM'_10, strainMatM'_11, strainMatM'_12,
      strainMatM'_20, strainMatM'_21, strainMatM'_22,
      connMatM_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Scalar Gauss residual $p_\beta + q_\alpha + H_\circ K_\circ$ of the GMC system. -/
def gmcGaussOp (p q H0 K0 : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x

/-- First scalar Mainardi–Codazzi residual $(H_\circ)_\beta - p K_\circ$ of the GMC system. -/
def gmcMC1Op (p H0 K0 : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialY H0 x - p x * K0 x

/-- Second scalar Mainardi–Codazzi residual $(K_\circ)_\alpha - q H_\circ$ of the GMC system. -/
def gmcMC2Op (q H0 K0 : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.partialX K0 x - q x * H0 x

/-- Matrix zero-curvature GMC residual $L_\beta - M_\alpha - [L, M]$ for $L = \mathrm{connMatL}(p,
H_\circ)$ and $M = \mathrm{connMatM}(q, K_\circ)$. -/
def gmcMatOp (p q H0 K0 : ℝ² → ℝ) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  matPartialY (fun y ↦ connMatL (p y) (H0 y)) x -
    matPartialX (fun y ↦ connMatM (q y) (K0 y)) x -
    matComm (connMatL (p x) (H0 x)) (connMatM (q x) (K0 x))

theorem gmcGaussOp_def (p q H0 K0 : ℝ² → ℝ) :
    gmcGaussOp p q H0 K0 = fun x ↦
      MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x := by rfl
@[simp, grind =] theorem gmcGaussOp_apply (p q H0 K0 : ℝ² → ℝ) (x : ℝ²) :
    gmcGaussOp p q H0 K0 x =
      MinimalSurface.partialY p x + MinimalSurface.partialX q x + H0 x * K0 x := by rfl

theorem gmcMC1Op_def (p H0 K0 : ℝ² → ℝ) :
    gmcMC1Op p H0 K0 = fun x ↦ MinimalSurface.partialY H0 x - p x * K0 x := by rfl
@[simp, grind =] theorem gmcMC1Op_apply (p H0 K0 : ℝ² → ℝ) (x : ℝ²) :
    gmcMC1Op p H0 K0 x = MinimalSurface.partialY H0 x - p x * K0 x := by rfl

theorem gmcMC2Op_def (q H0 K0 : ℝ² → ℝ) :
    gmcMC2Op q H0 K0 = fun x ↦ MinimalSurface.partialX K0 x - q x * H0 x := by rfl
@[simp, grind =] theorem gmcMC2Op_apply (q H0 K0 : ℝ² → ℝ) (x : ℝ²) :
    gmcMC2Op q H0 K0 x = MinimalSurface.partialX K0 x - q x * H0 x := by rfl

theorem gmcMatOp_def (p q H0 K0 : ℝ² → ℝ) :
    gmcMatOp p q H0 K0 = fun x ↦
      matPartialY (fun y ↦ connMatL (p y) (H0 y)) x -
        matPartialX (fun y ↦ connMatM (q y) (K0 y)) x -
        matComm (connMatL (p x) (H0 x)) (connMatM (q x) (K0 x)) := by rfl
@[simp, grind =] theorem gmcMatOp_apply (p q H0 K0 : ℝ² → ℝ) (x : ℝ²) :
    gmcMatOp p q H0 K0 x =
      matPartialY (fun y ↦ connMatL (p y) (H0 y)) x -
        matPartialX (fun y ↦ connMatM (q y) (K0 y)) x -
        matComm (connMatL (p x) (H0 x)) (connMatM (q x) (K0 x)) := by rfl

/-- Linearized Gauss–Mainardi–Codazzi system on `U` for a background solution `(p, q, H0, K0)`
and infinitesimal variation `(Sp, Sq, SH0, SK0)`. -/
def IsLinearizedGMCSystemOn (p q H0 K0 Sp Sq SH0 SK0 : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  (∀ x ∈ U, MinimalSurface.partialY Sp x + MinimalSurface.partialX Sq x +
      SH0 x * K0 x + H0 x * SK0 x = 0) ∧
    (∀ x ∈ U, MinimalSurface.partialY SH0 x = Sp x * K0 x + p x * SK0 x) ∧
    (∀ x ∈ U, MinimalSurface.partialX SK0 x = Sq x * H0 x + q x * SH0 x)

theorem isLinearizedGMCSystemOn_def (p q H0 K0 Sp Sq SH0 SK0 : ℝ² → ℝ) (U : Set ℝ²) :
    IsLinearizedGMCSystemOn p q H0 K0 Sp Sq SH0 SK0 U ↔
      (∀ x ∈ U, MinimalSurface.partialY Sp x + MinimalSurface.partialX Sq x +
          SH0 x * K0 x + H0 x * SK0 x = 0) ∧
        (∀ x ∈ U, MinimalSurface.partialY SH0 x = Sp x * K0 x + p x * SK0 x) ∧
        (∀ x ∈ U, MinimalSurface.partialX SK0 x = Sq x * H0 x + q x * SH0 x) := by rfl

@[simp, grind =] theorem isLinearizedGMCSystemOn_iff (p q H0 K0 Sp Sq SH0 SK0 : ℝ² → ℝ)
    (U : Set ℝ²) :
    IsLinearizedGMCSystemOn p q H0 K0 Sp Sq SH0 SK0 U ↔
      (∀ x ∈ U, MinimalSurface.partialY Sp x + MinimalSurface.partialX Sq x +
          SH0 x * K0 x + H0 x * SK0 x = 0) ∧
        (∀ x ∈ U, MinimalSurface.partialY SH0 x = Sp x * K0 x + p x * SK0 x) ∧
        (∀ x ∈ U, MinimalSurface.partialX SK0 x = Sq x * H0 x + q x * SH0 x) := by rfl

private lemma connMatL_add_smul (p H0 Sp SH0 ε : ℝ) :
    connMatL (p + ε * Sp) (H0 + ε * SH0) = connMatL p H0 + ε • connMatL Sp SH0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [connMatL_def, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

private lemma connMatM_add_smul (q K0 Sq SK0 ε : ℝ) :
    connMatM (q + ε * Sq) (K0 + ε * SK0) = connMatM q K0 + ε • connMatM Sq SK0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [connMatM_def, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

private lemma diffAt_connMatL {p H0 : ℝ² → ℝ} {x : ℝ²}
    (hp : DifferentiableAt ℝ p x) (hH0 : DifferentiableAt ℝ H0 x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ connMatL (p y) (H0 y) i j) x := by
  fin_cases i <;> fin_cases j <;>
    simp only [connMatL_def, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact differentiableAt_const _
  · exact hp
  · exact hH0
  · exact hp.neg
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact hH0.neg
  · exact differentiableAt_const _
  · exact differentiableAt_const _

private lemma diffAt_connMatM {q K0 : ℝ² → ℝ} {x : ℝ²}
    (hq : DifferentiableAt ℝ q x) (hK0 : DifferentiableAt ℝ K0 x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ connMatM (q y) (K0 y) i j) x := by
  fin_cases i <;> fin_cases j <;>
    simp only [connMatM_def, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact differentiableAt_const _
  · exact hq.neg
  · exact differentiableAt_const _
  · exact hq
  · exact differentiableAt_const _
  · exact hK0
  · exact differentiableAt_const _
  · exact hK0.neg
  · exact differentiableAt_const _

/-- Exact Fréchet (directional) derivative of the matrix zero-curvature GMC operator `gmcMatOp`
at `(p, q, H0, K0)` along `(Sp, Sq, SH0, SK0)`: yields
$L'_\beta - M'_\alpha - ([L', M] + [L, M'])$ with $L' = \mathrm{connMatL}(S_p, S_{H_\circ})$ and
$M' = \mathrm{connMatM}(S_q, S_{K_\circ})$. -/
theorem hasDerivAt_gmcMatOp {p q H0 K0 Sp Sq SH0 SK0 : ℝ² → ℝ} {x : ℝ²}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hH0 : DifferentiableAt ℝ H0 x) (hK0 : DifferentiableAt ℝ K0 x)
    (hSp : DifferentiableAt ℝ Sp x) (hSq : DifferentiableAt ℝ Sq x)
    (hSH0 : DifferentiableAt ℝ SH0 x) (hSK0 : DifferentiableAt ℝ SK0 x) :
    HasDerivAt
      (fun ε : ℝ ↦ gmcMatOp (p + ε • Sp) (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x)
      (matPartialY (fun y ↦ connMatL (Sp y) (SH0 y)) x -
          matPartialX (fun y ↦ connMatM (Sq y) (SK0 y)) x -
          (matComm (connMatL (Sp x) (SH0 x)) (connMatM (q x) (K0 x)) +
            matComm (connMatL (p x) (H0 x)) (connMatM (Sq x) (SK0 x)))) 0 := by
  have hexp : ∀ ε : ℝ,
      gmcMatOp (p + ε • Sp) (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x =
        gmcMatOp p q H0 K0 x +
          ε • (matPartialY (fun y ↦ connMatL (Sp y) (SH0 y)) x -
                matPartialX (fun y ↦ connMatM (Sq y) (SK0 y)) x -
                (matComm (connMatL (Sp x) (SH0 x)) (connMatM (q x) (K0 x)) +
                  matComm (connMatL (p x) (H0 x)) (connMatM (Sq x) (SK0 x)))) +
          (ε ^ 2) • (-matComm (connMatL (Sp x) (SH0 x)) (connMatM (Sq x) (SK0 x))) := fun ε ↦ by
    have hLfun : (fun y ↦ connMatL ((p + ε • Sp) y) ((H0 + ε • SH0) y)) =
        fun y ↦ connMatL (p y) (H0 y) + ε • connMatL (Sp y) (SH0 y) :=
      funext fun y ↦ connMatL_add_smul (p y) (H0 y) (Sp y) (SH0 y) ε
    have hMfun : (fun y ↦ connMatM ((q + ε • Sq) y) ((K0 + ε • SK0) y)) =
        fun y ↦ connMatM (q y) (K0 y) + ε • connMatM (Sq y) (SK0 y) :=
      funext fun y ↦ connMatM_add_smul (q y) (K0 y) (Sq y) (SK0 y) ε
    have hLY : matPartialY (fun y ↦ connMatL ((p + ε • Sp) y) ((H0 + ε • SH0) y)) x =
        matPartialY (fun y ↦ connMatL (p y) (H0 y)) x +
          ε • matPartialY (fun y ↦ connMatL (Sp y) (SH0 y)) x := by
      rw [hLfun]
      ext i j
      simp only [matPartialY_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [MinimalSurface.partialY_add (diffAt_connMatL hp hH0 i j)
        ((diffAt_connMatL hSp hSH0 i j).const_mul ε), MinimalSurface.partialY_const_mul]
    have hMX : matPartialX (fun y ↦ connMatM ((q + ε • Sq) y) ((K0 + ε • SK0) y)) x =
        matPartialX (fun y ↦ connMatM (q y) (K0 y)) x +
          ε • matPartialX (fun y ↦ connMatM (Sq y) (SK0 y)) x := by
      rw [hMfun]
      ext i j
      simp only [matPartialX_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [MinimalSurface.partialX_add (diffAt_connMatM hq hK0 i j)
        ((diffAt_connMatM hSq hSK0 i j).const_mul ε), MinimalSurface.partialX_const_mul]
    rw [gmcMatOp_apply, gmcMatOp_apply, hLY, hMX]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [connMatL_add_smul (p x) (H0 x) (Sp x) (SH0 x) ε,
      connMatM_add_smul (q x) (K0 x) (Sq x) (SK0 x) ε,
      matComm_add_left, matComm_add_right, matComm_add_right,
      matComm_smul_left, matComm_smul_right, matComm_smul_left, matComm_smul_right]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [show (fun ε : ℝ ↦ gmcMatOp (p + ε • Sp) (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x) = _
    from funext hexp]
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    hasDerivAt_quad_zero (gmcMatOp p q H0 K0 x i j)
      ((matPartialY (fun y ↦ connMatL (Sp y) (SH0 y)) x -
          matPartialX (fun y ↦ connMatM (Sq y) (SK0 y)) x -
          (matComm (connMatL (Sp x) (SH0 x)) (connMatM (q x) (K0 x)) +
            matComm (connMatL (p x) (H0 x)) (connMatM (Sq x) (SK0 x)))) i j)
      ((-matComm (connMatL (Sp x) (SH0 x)) (connMatM (Sq x) (SK0 x))) i j)

/-- Exact directional derivative of `gmcGaussOp` at `(p, q, H0, K0)` along `(Sp, Sq, SH0, SK0)`. -/
theorem hasDerivAt_gmcGaussOp {p q H0 K0 Sp Sq SH0 SK0 : ℝ² → ℝ} {x : ℝ²}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hSp : DifferentiableAt ℝ Sp x) (hSq : DifferentiableAt ℝ Sq x) :
    HasDerivAt
      (fun ε : ℝ ↦ gmcGaussOp (p + ε • Sp) (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x)
      (MinimalSurface.partialY Sp x + MinimalSurface.partialX Sq x +
        SH0 x * K0 x + H0 x * SK0 x) 0 := by
  have hfun : (fun ε : ℝ ↦ gmcGaussOp (p + ε • Sp) (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x) =
      fun ε ↦ gmcGaussOp p q H0 K0 x +
        ε * (MinimalSurface.partialY Sp x + MinimalSurface.partialX Sq x +
          SH0 x * K0 x + H0 x * SK0 x) +
        ε ^ 2 * (SH0 x * SK0 x) := funext fun ε ↦ by
    rw [gmcGaussOp_apply, gmcGaussOp_apply, partialY_add_smul hp hSp ε, partialX_add_smul hq hSq ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- Exact directional derivative of `gmcMC1Op` at `(p, H0, K0)` along `(Sp, SH0, SK0)`. -/
theorem hasDerivAt_gmcMC1Op {p H0 K0 Sp SH0 SK0 : ℝ² → ℝ} {x : ℝ²}
    (hH0 : DifferentiableAt ℝ H0 x) (hSH0 : DifferentiableAt ℝ SH0 x) :
    HasDerivAt
      (fun ε : ℝ ↦ gmcMC1Op (p + ε • Sp) (H0 + ε • SH0) (K0 + ε • SK0) x)
      (MinimalSurface.partialY SH0 x - (Sp x * K0 x + p x * SK0 x)) 0 := by
  have hfun : (fun ε : ℝ ↦ gmcMC1Op (p + ε • Sp) (H0 + ε • SH0) (K0 + ε • SK0) x) =
      fun ε ↦ gmcMC1Op p H0 K0 x +
        ε * (MinimalSurface.partialY SH0 x - (Sp x * K0 x + p x * SK0 x)) +
        ε ^ 2 * (-(Sp x * SK0 x)) := funext fun ε ↦ by
    rw [gmcMC1Op_apply, gmcMC1Op_apply, partialY_add_smul hH0 hSH0 ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- Exact directional derivative of `gmcMC2Op` at `(q, H0, K0)` along `(Sq, SH0, SK0)`. -/
theorem hasDerivAt_gmcMC2Op {q H0 K0 Sq SH0 SK0 : ℝ² → ℝ} {x : ℝ²}
    (hK0 : DifferentiableAt ℝ K0 x) (hSK0 : DifferentiableAt ℝ SK0 x) :
    HasDerivAt
      (fun ε : ℝ ↦ gmcMC2Op (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x)
      (MinimalSurface.partialX SK0 x - (Sq x * H0 x + q x * SH0 x)) 0 := by
  have hfun : (fun ε : ℝ ↦ gmcMC2Op (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x) =
      fun ε ↦ gmcMC2Op q H0 K0 x +
        ε * (MinimalSurface.partialX SK0 x - (Sq x * H0 x + q x * SH0 x)) +
        ε ^ 2 * (-(Sq x * SH0 x)) := funext fun ε ↦ by
    rw [gmcMC2Op_apply, gmcMC2Op_apply, partialX_add_smul hK0 hSK0 ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- The directional derivatives at $\varepsilon = 0$ of the three scalar GMC residuals vanish on
`U` if and only if `IsLinearizedGMCSystemOn p q H0 K0 Sp Sq SH0 SK0 U`. -/
theorem hasDerivAt_gmcScalars_zero_iff_isLinearizedGMCSystemOn
    {p q H0 K0 Sp Sq SH0 SK0 : ℝ² → ℝ} {U : Set ℝ²}
    (hp : ∀ x ∈ U, DifferentiableAt ℝ p x) (hq : ∀ x ∈ U, DifferentiableAt ℝ q x)
    (hH0 : ∀ x ∈ U, DifferentiableAt ℝ H0 x) (hK0 : ∀ x ∈ U, DifferentiableAt ℝ K0 x)
    (hSp : ∀ x ∈ U, DifferentiableAt ℝ Sp x) (hSq : ∀ x ∈ U, DifferentiableAt ℝ Sq x)
    (hSH0 : ∀ x ∈ U, DifferentiableAt ℝ SH0 x) (hSK0 : ∀ x ∈ U, DifferentiableAt ℝ SK0 x) :
    ((∀ x ∈ U, HasDerivAt
        (fun ε : ℝ ↦ gmcGaussOp (p + ε • Sp) (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x) 0 0) ∧
      (∀ x ∈ U, HasDerivAt
        (fun ε : ℝ ↦ gmcMC1Op (p + ε • Sp) (H0 + ε • SH0) (K0 + ε • SK0) x) 0 0) ∧
      (∀ x ∈ U, HasDerivAt
        (fun ε : ℝ ↦ gmcMC2Op (q + ε • Sq) (H0 + ε • SH0) (K0 + ε • SK0) x) 0 0)) ↔
      IsLinearizedGMCSystemOn p q H0 K0 Sp Sq SH0 SK0 U := by
  rw [isLinearizedGMCSystemOn_iff]
  refine and_congr (forall₂_congr fun x hx ↦ ?_)
    (and_congr (forall₂_congr fun x hx ↦ ?_) (forall₂_congr fun x hx ↦ ?_))
  · have hd := hasDerivAt_gmcGaussOp (hp x hx) (hq x hx) (hSp x hx) (hSq x hx) (H0 := H0)
      (K0 := K0) (SH0 := SH0) (SK0 := SK0)
    exact ⟨fun h0 ↦ hd.unique h0, fun heq ↦ heq ▸ hd⟩
  · have hd := hasDerivAt_gmcMC1Op (hH0 x hx) (hSH0 x hx) (p := p) (K0 := K0) (Sp := Sp)
      (SK0 := SK0)
    exact ⟨fun h0 ↦ sub_eq_zero.mp (hd.unique h0), fun heq ↦ by
      rw [sub_eq_zero.mpr heq] at hd; exact hd⟩
  · have hd := hasDerivAt_gmcMC2Op (hK0 x hx) (hSK0 x hx) (q := q) (H0 := H0) (Sq := Sq)
      (SH0 := SH0)
    exact ⟨fun h0 ↦ sub_eq_zero.mp (hd.unique h0), fun heq ↦ by
      rw [sub_eq_zero.mpr heq] at hd; exact hd⟩

/-- **Zero-shear zero-twist Gol'denweizer = linearized GMC**: setting $\omega = 0$ and $\tau = 0$
in `IsGoldenweizerSystemOn` yields `IsLinearizedGMCSystemOn p q H0 K0 P Q H0' K0' U`. -/
theorem isGoldenweizerSystemOn_zero_shear_twist_iff
    (A₁ A₂ p q H0 K0 P Q H0' K0' : ℝ² → ℝ) (U : Set ℝ²) :
    IsGoldenweizerSystemOn A₁ A₂ p q H0 K0 P Q 0 H0' K0' 0 U ↔
      IsLinearizedGMCSystemOn p q H0 K0 P Q H0' K0' U := by
  have hxy0 : ∀ x : ℝ², MinimalSurface.partialXY (0 : ℝ² → ℝ) x = 0 := fun x ↦ by
    rw [MinimalSurface.partialXY_def]
    have hpx : MinimalSurface.partialX (0 : ℝ² → ℝ) = fun _ ↦ 0 :=
      funext fun y ↦ MinimalSurface.partialX_const 0 y
    rw [hpx, MinimalSurface.partialY_const]
  rw [isGoldenweizerSystemOn_iff, isLinearizedGMCSystemOn_iff]
  refine and_congr (forall₂_congr fun x _ ↦ ?_)
    (and_congr (forall₂_congr fun x _ ↦ ?_) (forall₂_congr fun x _ ↦ ?_))
  · simp only [hxy0, add_zero]
  · simp only [Pi.zero_apply, zero_mul, MinimalSurface.partialX_const, add_zero, sub_zero,
      sub_eq_zero]
  · simp only [Pi.zero_apply, zero_mul, MinimalSurface.partialY_const, add_zero, sub_zero,
      sub_eq_zero]

/-- Fréchet-induced variation $S_p = ((S_{A_1})_\beta A_2 - (A_1)_\beta S_{A_2}) / A_2^2$ of
$p = (A_1)_\beta / A_2$. -/
def ffSymP (A₁ A₂ SA₁ SA₂ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (MinimalSurface.partialY SA₁ x * A₂ x - MinimalSurface.partialY A₁ x * SA₂ x) / (A₂ x) ^ 2

/-- Fréchet-induced variation $S_q = ((S_{A_2})_\alpha A_1 - (A_2)_\alpha S_{A_1}) / A_1^2$ of
$q = (A_2)_\alpha / A_1$. -/
def ffSymQ (A₁ A₂ SA₁ SA₂ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  (MinimalSurface.partialX SA₂ x * A₁ x - MinimalSurface.partialX A₂ x * SA₁ x) / (A₁ x) ^ 2

/-- Fréchet-induced variation $S_{H_\circ} = -(S_{\kappa_1} A_1 + \kappa_1 S_{A_1})$ of
$H_\circ = -\kappa_1 A_1$. -/
def ffSymH0 (A₁ κ₁ SA₁ Sκ₁ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -(Sκ₁ x * A₁ x + κ₁ x * SA₁ x)

/-- Fréchet-induced variation $S_{K_\circ} = -(S_{\kappa_2} A_2 + \kappa_2 S_{A_2})$ of
$K_\circ = -\kappa_2 A_2$. -/
def ffSymK0 (A₂ κ₂ SA₂ Sκ₂ : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  -(Sκ₂ x * A₂ x + κ₂ x * SA₂ x)

theorem ffSymP_def (A₁ A₂ SA₁ SA₂ : ℝ² → ℝ) :
    ffSymP A₁ A₂ SA₁ SA₂ = fun x ↦
      (MinimalSurface.partialY SA₁ x * A₂ x - MinimalSurface.partialY A₁ x * SA₂ x) /
        (A₂ x) ^ 2 := by rfl
@[simp, grind =] theorem ffSymP_apply (A₁ A₂ SA₁ SA₂ : ℝ² → ℝ) (x : ℝ²) :
    ffSymP A₁ A₂ SA₁ SA₂ x =
      (MinimalSurface.partialY SA₁ x * A₂ x - MinimalSurface.partialY A₁ x * SA₂ x) /
        (A₂ x) ^ 2 := by rfl

theorem ffSymQ_def (A₁ A₂ SA₁ SA₂ : ℝ² → ℝ) :
    ffSymQ A₁ A₂ SA₁ SA₂ = fun x ↦
      (MinimalSurface.partialX SA₂ x * A₁ x - MinimalSurface.partialX A₂ x * SA₁ x) /
        (A₁ x) ^ 2 := by rfl
@[simp, grind =] theorem ffSymQ_apply (A₁ A₂ SA₁ SA₂ : ℝ² → ℝ) (x : ℝ²) :
    ffSymQ A₁ A₂ SA₁ SA₂ x =
      (MinimalSurface.partialX SA₂ x * A₁ x - MinimalSurface.partialX A₂ x * SA₁ x) /
        (A₁ x) ^ 2 := by rfl

theorem ffSymH0_def (A₁ κ₁ SA₁ Sκ₁ : ℝ² → ℝ) :
    ffSymH0 A₁ κ₁ SA₁ Sκ₁ = fun x ↦ -(Sκ₁ x * A₁ x + κ₁ x * SA₁ x) := by rfl
@[simp, grind =] theorem ffSymH0_apply (A₁ κ₁ SA₁ Sκ₁ : ℝ² → ℝ) (x : ℝ²) :
    ffSymH0 A₁ κ₁ SA₁ Sκ₁ x = -(Sκ₁ x * A₁ x + κ₁ x * SA₁ x) := by rfl

theorem ffSymK0_def (A₂ κ₂ SA₂ Sκ₂ : ℝ² → ℝ) :
    ffSymK0 A₂ κ₂ SA₂ Sκ₂ = fun x ↦ -(Sκ₂ x * A₂ x + κ₂ x * SA₂ x) := by rfl
@[simp, grind =] theorem ffSymK0_apply (A₂ κ₂ SA₂ Sκ₂ : ℝ² → ℝ) (x : ℝ²) :
    ffSymK0 A₂ κ₂ SA₂ Sκ₂ x = -(Sκ₂ x * A₂ x + κ₂ x * SA₂ x) := by rfl

/-- `ffSymP` is the genuine directional Fréchet derivative of `ffP` at `(A₁, A₂)` along
`(SA₁, SA₂)`. -/
theorem hasDerivAt_ffP_perturb {A₁ A₂ SA₁ SA₂ : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hSA₁ : DifferentiableAt ℝ SA₁ x) (hA₂0 : A₂ x ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂) x) (ffSymP A₁ A₂ SA₁ SA₂ x) 0 := by
  have hfun : (fun ε : ℝ ↦ ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂) x) =
      fun ε ↦ (MinimalSurface.partialY A₁ x + ε * MinimalSurface.partialY SA₁ x) /
        (A₂ x + ε * SA₂ x) := funext fun ε ↦ by
    rw [ffP_def, partialY_add_smul hA₁ hSA₁ ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hd := (hasDerivAt_affine_zero' (MinimalSurface.partialY A₁ x)
    (MinimalSurface.partialY SA₁ x)).div (hasDerivAt_affine_zero' (A₂ x) (SA₂ x))
    (by simpa only [zero_mul, add_zero] using hA₂0)
  exact hd.congr_deriv (by rw [ffSymP_apply]; simp only [zero_mul, add_zero])

/-- `ffSymQ` is the genuine directional Fréchet derivative of `ffQ` at `(A₁, A₂)` along
`(SA₁, SA₂)`. -/
theorem hasDerivAt_ffQ_perturb {A₁ A₂ SA₁ SA₂ : ℝ² → ℝ} {x : ℝ²}
    (hA₂ : DifferentiableAt ℝ A₂ x) (hSA₂ : DifferentiableAt ℝ SA₂ x) (hA₁0 : A₁ x ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂) x) (ffSymQ A₁ A₂ SA₁ SA₂ x) 0 := by
  have hfun : (fun ε : ℝ ↦ ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂) x) =
      fun ε ↦ (MinimalSurface.partialX A₂ x + ε * MinimalSurface.partialX SA₂ x) /
        (A₁ x + ε * SA₁ x) := funext fun ε ↦ by
    rw [ffQ_def, partialX_add_smul hA₂ hSA₂ ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hd := (hasDerivAt_affine_zero' (MinimalSurface.partialX A₂ x)
    (MinimalSurface.partialX SA₂ x)).div (hasDerivAt_affine_zero' (A₁ x) (SA₁ x))
    (by simpa only [zero_mul, add_zero] using hA₁0)
  exact hd.congr_deriv (by rw [ffSymQ_apply]; simp only [zero_mul, add_zero])

/-- `ffSymH0` is the genuine directional Fréchet derivative of `ffH0` at `(A₁, κ₁)` along
`(SA₁, Sκ₁)`. -/
theorem hasDerivAt_ffH0_perturb (A₁ κ₁ SA₁ Sκ₁ : ℝ² → ℝ) (x : ℝ²) :
    HasDerivAt (fun ε : ℝ ↦ ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁) x) (ffSymH0 A₁ κ₁ SA₁ Sκ₁ x) 0 := by
  have hfun : (fun ε : ℝ ↦ ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁) x) =
      fun ε ↦ ffH0 A₁ κ₁ x + ε * ffSymH0 A₁ κ₁ SA₁ Sκ₁ x + ε ^ 2 * (-(Sκ₁ x * SA₁ x)) :=
    funext fun ε ↦ by
      rw [ffH0_def, ffH0_def, ffSymH0_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- `ffSymK0` is the genuine directional Fréchet derivative of `ffK0` at `(A₂, κ₂)` along
`(SA₂, Sκ₂)`. -/
theorem hasDerivAt_ffK0_perturb (A₂ κ₂ SA₂ Sκ₂ : ℝ² → ℝ) (x : ℝ²) :
    HasDerivAt (fun ε : ℝ ↦ ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂) x) (ffSymK0 A₂ κ₂ SA₂ Sκ₂ x) 0 := by
  have hfun : (fun ε : ℝ ↦ ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂) x) =
      fun ε ↦ ffK0 A₂ κ₂ x + ε * ffSymK0 A₂ κ₂ SA₂ Sκ₂ x + ε ^ 2 * (-(Sκ₂ x * SA₂ x)) :=
    funext fun ε ↦ by
      rw [ffK0_def, ffK0_def, ffSymK0_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- Symmetry predicate for fundamental-form data `(A₁, A₂, κ₁, κ₂)` along `(SA₁, SA₂, Sκ₁, Sκ₂)`
on `U`: the induced variations `(ffSymP, ffSymQ, ffSymH0, ffSymK0)` satisfy the linearized GMC
system around `(ffP, ffQ, ffH0, ffK0)` on `U`. -/
def IsFundamentalFormSymmetryOn (A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  IsLinearizedGMCSystemOn (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂)
    (ffSymP A₁ A₂ SA₁ SA₂) (ffSymQ A₁ A₂ SA₁ SA₂) (ffSymH0 A₁ κ₁ SA₁ Sκ₁) (ffSymK0 A₂ κ₂ SA₂ Sκ₂) U

theorem isFundamentalFormSymmetryOn_def (A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ : ℝ² → ℝ) (U : Set ℝ²) :
    IsFundamentalFormSymmetryOn A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ U ↔
      IsLinearizedGMCSystemOn (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂)
        (ffSymP A₁ A₂ SA₁ SA₂) (ffSymQ A₁ A₂ SA₁ SA₂)
        (ffSymH0 A₁ κ₁ SA₁ Sκ₁) (ffSymK0 A₂ κ₂ SA₂ Sκ₂) U := by rfl

@[simp, grind =] theorem isFundamentalFormSymmetryOn_iff
    (A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ : ℝ² → ℝ) (U : Set ℝ²) :
    IsFundamentalFormSymmetryOn A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ U ↔
      IsLinearizedGMCSystemOn (ffP A₁ A₂) (ffQ A₁ A₂) (ffH0 A₁ κ₁) (ffK0 A₂ κ₂)
        (ffSymP A₁ A₂ SA₁ SA₂) (ffSymQ A₁ A₂ SA₁ SA₂)
        (ffSymH0 A₁ κ₁ SA₁ Sκ₁) (ffSymK0 A₂ κ₂ SA₂ Sκ₂) U := by rfl

private lemma hasDerivAt_partialY_ffP_perturb {A₁ A₂ SA₁ SA₂ : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : ContDiffAt ℝ 2 A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x)
    (hSA₁ : ContDiffAt ℝ 2 SA₁ x) (hSA₂ : DifferentiableAt ℝ SA₂ x) (hA₂0 : A₂ x ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialY (ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂)) x)
      (MinimalSurface.partialY (ffSymP A₁ A₂ SA₁ SA₂) x) 0 := by
  have hA₁d := hA₁.differentiableAt (by norm_num)
  have hSA₁d := hSA₁.differentiableAt (by norm_num)
  have hA₁Y := (MinimalSurface.differentiableAt_partials_of_contDiffAt hA₁).2
  have hSA₁Y := (MinimalSurface.differentiableAt_partials_of_contDiffAt hSA₁).2
  have hcont : ContinuousAt (fun ε : ℝ ↦ A₂ x + ε * SA₂ x) 0 :=
    (hasDerivAt_affine_zero' (A₂ x) (SA₂ x)).continuousAt
  have hev_ne : ∀ᶠ ε : ℝ in 𝓝 0, A₂ x + ε * SA₂ x ≠ 0 :=
    hcont.eventually_ne (by simpa only [zero_mul, add_zero] using hA₂0)
  have hev : (fun ε : ℝ ↦ MinimalSurface.partialY (ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂)) x) =ᶠ[𝓝 0]
      fun ε ↦ ((MinimalSurface.partialYY A₁ x + ε * MinimalSurface.partialYY SA₁ x) *
          (A₂ x + ε * SA₂ x) -
        (MinimalSurface.partialY A₁ x + ε * MinimalSurface.partialY SA₁ x) *
          (MinimalSurface.partialY A₂ x + ε * MinimalSurface.partialY SA₂ x)) /
        (A₂ x + ε * SA₂ x) ^ 2 := by
    filter_upwards [hev_ne] with ε hε
    have hnum : DifferentiableAt ℝ (MinimalSurface.partialY (A₁ + ε • SA₁)) x :=
      (MinimalSurface.differentiableAt_partials_of_contDiffAt
        (hA₁.add (hSA₁.const_smul ε))).2
    have hden : DifferentiableAt ℝ (A₂ + ε • SA₂) x := hA₂.fun_add (hSA₂.const_mul ε)
    have hden0 : (A₂ + ε • SA₂) x ≠ 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hε
    have hff : ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂) =
        fun y ↦ MinimalSurface.partialY (A₁ + ε • SA₁) y / (A₂ + ε • SA₂) y := rfl
    rw [hff, partialY_div hnum hden hden0, ← MinimalSurface.partialYY_def,
      partialYY_add_smul hA₁ hSA₁ ε, partialY_add_smul hA₁d hSA₁d ε, partialY_add_smul hA₂ hSA₂ ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrhs : MinimalSurface.partialY (ffSymP A₁ A₂ SA₁ SA₂) x =
      (((MinimalSurface.partialYY SA₁ x * A₂ x + MinimalSurface.partialY SA₁ x *
          MinimalSurface.partialY A₂ x) -
        (MinimalSurface.partialYY A₁ x * SA₂ x + MinimalSurface.partialY A₁ x *
          MinimalSurface.partialY SA₂ x)) * (A₂ x) ^ 2 -
        (MinimalSurface.partialY SA₁ x * A₂ x - MinimalSurface.partialY A₁ x * SA₂ x) *
          (2 * A₂ x * MinimalSurface.partialY A₂ x)) / ((A₂ x) ^ 2) ^ 2 := by
    have hnum : DifferentiableAt ℝ
        (fun y ↦ MinimalSurface.partialY SA₁ y * A₂ y - MinimalSurface.partialY A₁ y * SA₂ y) x :=
      (hSA₁Y.fun_mul hA₂).fun_sub (hA₁Y.fun_mul hSA₂)
    have hden : DifferentiableAt ℝ (fun y ↦ (A₂ y) ^ 2) x := hA₂.fun_pow 2
    have hden_Y : MinimalSurface.partialY (fun y ↦ (A₂ y) ^ 2) x =
        2 * A₂ x * MinimalSurface.partialY A₂ x := by
      have hsq : (fun y ↦ (A₂ y) ^ 2) = fun y ↦ A₂ y * A₂ y := funext fun y ↦ sq (A₂ y)
      rw [hsq, partialY_mul hA₂ hA₂]; ring
    rw [ffSymP_def, partialY_div hnum hden (pow_ne_zero 2 hA₂0),
      MinimalSurface.partialY_sub (hSA₁Y.fun_mul hA₂) (hA₁Y.fun_mul hSA₂),
      partialY_mul hSA₁Y hA₂, partialY_mul hA₁Y hSA₂,
      ← MinimalSurface.partialYY_def, ← MinimalSurface.partialYY_def, hden_Y]
  have hd_num : HasDerivAt (fun ε : ℝ ↦
      (MinimalSurface.partialYY A₁ x + ε * MinimalSurface.partialYY SA₁ x) * (A₂ x + ε * SA₂ x) -
      (MinimalSurface.partialY A₁ x + ε * MinimalSurface.partialY SA₁ x) *
        (MinimalSurface.partialY A₂ x + ε * MinimalSurface.partialY SA₂ x))
      (MinimalSurface.partialYY SA₁ x * A₂ x + MinimalSurface.partialYY A₁ x * SA₂ x -
        (MinimalSurface.partialY SA₁ x * MinimalSurface.partialY A₂ x +
          MinimalSurface.partialY A₁ x * MinimalSurface.partialY SA₂ x)) 0 := by
    have h1 := (hasDerivAt_affine_zero' (MinimalSurface.partialYY A₁ x)
      (MinimalSurface.partialYY SA₁ x)).mul (hasDerivAt_affine_zero' (A₂ x) (SA₂ x))
    have h2 := (hasDerivAt_affine_zero' (MinimalSurface.partialY A₁ x)
      (MinimalSurface.partialY SA₁ x)).mul
      (hasDerivAt_affine_zero' (MinimalSurface.partialY A₂ x) (MinimalSurface.partialY SA₂ x))
    exact (h1.fun_sub h2).congr_deriv (by simp only [zero_mul, add_zero])
  have hd_den : HasDerivAt (fun ε : ℝ ↦ (A₂ x + ε * SA₂ x) ^ 2) (2 * A₂ x * SA₂ x) 0 := by
    exact ((hasDerivAt_affine_zero' (A₂ x) (SA₂ x)).fun_pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, zero_mul, add_zero]; ring)
  have hd := hd_num.div hd_den (by simpa only [zero_mul, add_zero] using pow_ne_zero 2 hA₂0)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hrhs]
  simp only [zero_mul, add_zero]
  field_simp [hA₂0]; ring

private lemma hasDerivAt_partialX_ffQ_perturb {A₁ A₂ SA₁ SA₂ : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : ContDiffAt ℝ 2 A₂ x)
    (hSA₁ : DifferentiableAt ℝ SA₁ x) (hSA₂ : ContDiffAt ℝ 2 SA₂ x) (hA₁0 : A₁ x ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialX (ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂)) x)
      (MinimalSurface.partialX (ffSymQ A₁ A₂ SA₁ SA₂) x) 0 := by
  have hA₂d := hA₂.differentiableAt (by norm_num)
  have hSA₂d := hSA₂.differentiableAt (by norm_num)
  have hA₂X := (MinimalSurface.differentiableAt_partials_of_contDiffAt hA₂).1
  have hSA₂X := (MinimalSurface.differentiableAt_partials_of_contDiffAt hSA₂).1
  have hcont : ContinuousAt (fun ε : ℝ ↦ A₁ x + ε * SA₁ x) 0 :=
    (hasDerivAt_affine_zero' (A₁ x) (SA₁ x)).continuousAt
  have hev_ne : ∀ᶠ ε : ℝ in 𝓝 0, A₁ x + ε * SA₁ x ≠ 0 :=
    hcont.eventually_ne (by simpa only [zero_mul, add_zero] using hA₁0)
  have hev : (fun ε : ℝ ↦ MinimalSurface.partialX (ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂)) x) =ᶠ[𝓝 0]
      fun ε ↦ ((MinimalSurface.partialXX A₂ x + ε * MinimalSurface.partialXX SA₂ x) *
          (A₁ x + ε * SA₁ x) -
        (MinimalSurface.partialX A₂ x + ε * MinimalSurface.partialX SA₂ x) *
          (MinimalSurface.partialX A₁ x + ε * MinimalSurface.partialX SA₁ x)) /
        (A₁ x + ε * SA₁ x) ^ 2 := by
    filter_upwards [hev_ne] with ε hε
    have hnum : DifferentiableAt ℝ (MinimalSurface.partialX (A₂ + ε • SA₂)) x :=
      (MinimalSurface.differentiableAt_partials_of_contDiffAt
        (hA₂.add (hSA₂.const_smul ε))).1
    have hden : DifferentiableAt ℝ (A₁ + ε • SA₁) x := hA₁.fun_add (hSA₁.const_mul ε)
    have hden0 : (A₁ + ε • SA₁) x ≠ 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hε
    have hff : ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂) =
        fun y ↦ MinimalSurface.partialX (A₂ + ε • SA₂) y / (A₁ + ε • SA₁) y := rfl
    rw [hff, partialX_div hnum hden hden0, ← MinimalSurface.partialXX_def,
      partialXX_add_smul hA₂ hSA₂ ε, partialX_add_smul hA₂d hSA₂d ε, partialX_add_smul hA₁ hSA₁ ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hrhs : MinimalSurface.partialX (ffSymQ A₁ A₂ SA₁ SA₂) x =
      (((MinimalSurface.partialXX SA₂ x * A₁ x + MinimalSurface.partialX SA₂ x *
          MinimalSurface.partialX A₁ x) -
        (MinimalSurface.partialXX A₂ x * SA₁ x + MinimalSurface.partialX A₂ x *
          MinimalSurface.partialX SA₁ x)) * (A₁ x) ^ 2 -
        (MinimalSurface.partialX SA₂ x * A₁ x - MinimalSurface.partialX A₂ x * SA₁ x) *
          (2 * A₁ x * MinimalSurface.partialX A₁ x)) / ((A₁ x) ^ 2) ^ 2 := by
    have hnum : DifferentiableAt ℝ
        (fun y ↦ MinimalSurface.partialX SA₂ y * A₁ y - MinimalSurface.partialX A₂ y * SA₁ y) x :=
      (hSA₂X.fun_mul hA₁).fun_sub (hA₂X.fun_mul hSA₁)
    have hden : DifferentiableAt ℝ (fun y ↦ (A₁ y) ^ 2) x := hA₁.fun_pow 2
    have hden_X : MinimalSurface.partialX (fun y ↦ (A₁ y) ^ 2) x =
        2 * A₁ x * MinimalSurface.partialX A₁ x := by
      have hsq : (fun y ↦ (A₁ y) ^ 2) = fun y ↦ A₁ y * A₁ y := funext fun y ↦ sq (A₁ y)
      rw [hsq, partialX_mul hA₁ hA₁]; ring
    rw [ffSymQ_def, partialX_div hnum hden (pow_ne_zero 2 hA₁0),
      MinimalSurface.partialX_sub (hSA₂X.fun_mul hA₁) (hA₂X.fun_mul hSA₁),
      partialX_mul hSA₂X hA₁, partialX_mul hA₂X hSA₁,
      ← MinimalSurface.partialXX_def, ← MinimalSurface.partialXX_def, hden_X]
  have hd_num : HasDerivAt (fun ε : ℝ ↦
      (MinimalSurface.partialXX A₂ x + ε * MinimalSurface.partialXX SA₂ x) * (A₁ x + ε * SA₁ x) -
      (MinimalSurface.partialX A₂ x + ε * MinimalSurface.partialX SA₂ x) *
        (MinimalSurface.partialX A₁ x + ε * MinimalSurface.partialX SA₁ x))
      (MinimalSurface.partialXX SA₂ x * A₁ x + MinimalSurface.partialXX A₂ x * SA₁ x -
        (MinimalSurface.partialX SA₂ x * MinimalSurface.partialX A₁ x +
          MinimalSurface.partialX A₂ x * MinimalSurface.partialX SA₁ x)) 0 := by
    have h1 := (hasDerivAt_affine_zero' (MinimalSurface.partialXX A₂ x)
      (MinimalSurface.partialXX SA₂ x)).mul (hasDerivAt_affine_zero' (A₁ x) (SA₁ x))
    have h2 := (hasDerivAt_affine_zero' (MinimalSurface.partialX A₂ x)
      (MinimalSurface.partialX SA₂ x)).mul
      (hasDerivAt_affine_zero' (MinimalSurface.partialX A₁ x) (MinimalSurface.partialX SA₁ x))
    exact (h1.fun_sub h2).congr_deriv (by simp only [zero_mul, add_zero])
  have hd_den : HasDerivAt (fun ε : ℝ ↦ (A₁ x + ε * SA₁ x) ^ 2) (2 * A₁ x * SA₁ x) 0 := by
    exact ((hasDerivAt_affine_zero' (A₁ x) (SA₁ x)).fun_pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat, zero_mul, add_zero]; ring)
  have hd := hd_num.div hd_den (by simpa only [zero_mul, add_zero] using pow_ne_zero 2 hA₁0)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hrhs]
  simp only [zero_mul, add_zero]
  field_simp [hA₁0]; ring

private lemma hasDerivAt_partialY_ffH0_perturb {A₁ κ₁ SA₁ Sκ₁ : ℝ² → ℝ} {x : ℝ²}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hκ₁ : DifferentiableAt ℝ κ₁ x)
    (hSA₁ : DifferentiableAt ℝ SA₁ x) (hSκ₁ : DifferentiableAt ℝ Sκ₁ x) :
    HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialY (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁)) x)
      (MinimalSurface.partialY (ffSymH0 A₁ κ₁ SA₁ Sκ₁) x) 0 := by
  have hfun : (fun ε : ℝ ↦ MinimalSurface.partialY (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁)) x) =
      fun ε ↦ MinimalSurface.partialY (ffH0 A₁ κ₁) x +
        ε * MinimalSurface.partialY (ffSymH0 A₁ κ₁ SA₁ Sκ₁) x +
        ε ^ 2 * (-(MinimalSurface.partialY Sκ₁ x * SA₁ x +
          Sκ₁ x * MinimalSurface.partialY SA₁ x)) := funext fun ε ↦ by
    have hAε : DifferentiableAt ℝ (A₁ + ε • SA₁) x := hA₁.fun_add (hSA₁.const_mul ε)
    have hκε : DifferentiableAt ℝ (κ₁ + ε • Sκ₁) x := hκ₁.fun_add (hSκ₁.const_mul ε)
    have hffε : ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁) =
        -(fun y ↦ (κ₁ + ε • Sκ₁) y * (A₁ + ε • SA₁) y) := funext fun y ↦ by
      rw [ffH0_def, Pi.neg_apply]; ring
    have hff0 : ffH0 A₁ κ₁ = -(fun y ↦ κ₁ y * A₁ y) := funext fun y ↦ by
      rw [ffH0_def, Pi.neg_apply]; ring
    have hsym : ffSymH0 A₁ κ₁ SA₁ Sκ₁ = -(fun y ↦ Sκ₁ y * A₁ y + κ₁ y * SA₁ y) := rfl
    rw [hffε, hff0, hsym, MinimalSurface.partialY_neg, MinimalSurface.partialY_neg,
      MinimalSurface.partialY_neg, partialY_mul hκε hAε, partialY_mul hκ₁ hA₁,
      MinimalSurface.partialY_add (hSκ₁.fun_mul hA₁) (hκ₁.fun_mul hSA₁),
      partialY_mul hSκ₁ hA₁, partialY_mul hκ₁ hSA₁,
      partialY_add_smul hκ₁ hSκ₁ ε, partialY_add_smul hA₁ hSA₁ ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

private lemma hasDerivAt_partialX_ffK0_perturb {A₂ κ₂ SA₂ Sκ₂ : ℝ² → ℝ} {x : ℝ²}
    (hA₂ : DifferentiableAt ℝ A₂ x) (hκ₂ : DifferentiableAt ℝ κ₂ x)
    (hSA₂ : DifferentiableAt ℝ SA₂ x) (hSκ₂ : DifferentiableAt ℝ Sκ₂ x) :
    HasDerivAt (fun ε : ℝ ↦ MinimalSurface.partialX (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x)
      (MinimalSurface.partialX (ffSymK0 A₂ κ₂ SA₂ Sκ₂) x) 0 := by
  have hfun : (fun ε : ℝ ↦ MinimalSurface.partialX (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x) =
      fun ε ↦ MinimalSurface.partialX (ffK0 A₂ κ₂) x +
        ε * MinimalSurface.partialX (ffSymK0 A₂ κ₂ SA₂ Sκ₂) x +
        ε ^ 2 * (-(MinimalSurface.partialX Sκ₂ x * SA₂ x +
          Sκ₂ x * MinimalSurface.partialX SA₂ x)) := funext fun ε ↦ by
    have hAε : DifferentiableAt ℝ (A₂ + ε • SA₂) x := hA₂.fun_add (hSA₂.const_mul ε)
    have hκε : DifferentiableAt ℝ (κ₂ + ε • Sκ₂) x := hκ₂.fun_add (hSκ₂.const_mul ε)
    have hffε : ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂) =
        -(fun y ↦ (κ₂ + ε • Sκ₂) y * (A₂ + ε • SA₂) y) := funext fun y ↦ by
      rw [ffK0_def, Pi.neg_apply]; ring
    have hff0 : ffK0 A₂ κ₂ = -(fun y ↦ κ₂ y * A₂ y) := funext fun y ↦ by
      rw [ffK0_def, Pi.neg_apply]; ring
    have hsym : ffSymK0 A₂ κ₂ SA₂ Sκ₂ = -(fun y ↦ Sκ₂ y * A₂ y + κ₂ y * SA₂ y) := rfl
    rw [hffε, hff0, hsym, MinimalSurface.partialX_neg, MinimalSurface.partialX_neg,
      MinimalSurface.partialX_neg, partialX_mul hκε hAε, partialX_mul hκ₂ hA₂,
      MinimalSurface.partialX_add (hSκ₂.fun_mul hA₂) (hκ₂.fun_mul hSA₂),
      partialX_mul hSκ₂ hA₂, partialX_mul hκ₂ hSA₂,
      partialX_add_smul hκ₂ hSκ₂ ε, partialX_add_smul hA₂ hSA₂ ε]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- **Fréchet-derivative characterization of `IsFundamentalFormSymmetryOn`**: for $C^2$ metric
functions and perturbations $(A_1, A_2, S_{A_1}, S_{A_2})$ (with $A_1, A_2 \neq 0$) and $C^1$
curvatures and perturbations $(\kappa_1, \kappa_2, S_{\kappa_1}, S_{\kappa_2})$ on an open set
`U`, the directional derivatives at $\varepsilon = 0$ of the three GMC residuals evaluated on
$(A_1 + \varepsilon S_{A_1}, A_2 + \varepsilon S_{A_2}, \kappa_1 + \varepsilon S_{\kappa_1},
\kappa_2 + \varepsilon S_{\kappa_2})$ vanish on `U` if and only if
`IsFundamentalFormSymmetryOn A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ U`. -/
theorem hasDerivAt_gmcFundamentalForm_zero_iff {A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ : ℝ² → ℝ}
    {U : Set ℝ²} (hU : IsOpen U)
    (hA₁ : ContDiffOn ℝ 2 A₁ U) (hA₂ : ContDiffOn ℝ 2 A₂ U)
    (hκ₁ : ContDiffOn ℝ 1 κ₁ U) (hκ₂ : ContDiffOn ℝ 1 κ₂ U)
    (hSA₁ : ContDiffOn ℝ 2 SA₁ U) (hSA₂ : ContDiffOn ℝ 2 SA₂ U)
    (hSκ₁ : ContDiffOn ℝ 1 Sκ₁ U) (hSκ₂ : ContDiffOn ℝ 1 Sκ₂ U)
    (hA₁0 : ∀ x ∈ U, A₁ x ≠ 0) (hA₂0 : ∀ x ∈ U, A₂ x ≠ 0) :
    ((∀ x ∈ U, HasDerivAt
        (fun ε : ℝ ↦ gmcGaussOp (ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁))
          (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x) 0 0) ∧
      (∀ x ∈ U, HasDerivAt
        (fun ε : ℝ ↦ gmcMC1Op (ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁))
          (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x) 0 0) ∧
      (∀ x ∈ U, HasDerivAt
        (fun ε : ℝ ↦ gmcMC2Op (ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁))
          (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x) 0 0)) ↔
      IsFundamentalFormSymmetryOn A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ U := by
  rw [isFundamentalFormSymmetryOn_iff, isLinearizedGMCSystemOn_iff]
  refine and_congr (forall₂_congr fun x hx ↦ ?_)
    (and_congr (forall₂_congr fun x hx ↦ ?_) (forall₂_congr fun x hx ↦ ?_))
  · have cA₁ := hA₁.contDiffAt (hU.mem_nhds hx)
    have cA₂ := hA₂.contDiffAt (hU.mem_nhds hx)
    have cSA₁ := hSA₁.contDiffAt (hU.mem_nhds hx)
    have cSA₂ := hSA₂.contDiffAt (hU.mem_nhds hx)
    have hdP := hasDerivAt_partialY_ffP_perturb cA₁ (cA₂.differentiableAt (by norm_num))
      cSA₁ (cSA₂.differentiableAt (by norm_num)) (hA₂0 x hx)
    have hdQ := hasDerivAt_partialX_ffQ_perturb (cA₁.differentiableAt (by norm_num)) cA₂
      (cSA₁.differentiableAt (by norm_num)) cSA₂ (hA₁0 x hx)
    have hdHK := (hasDerivAt_ffH0_perturb A₁ κ₁ SA₁ Sκ₁ x).mul
      (hasDerivAt_ffK0_perturb A₂ κ₂ SA₂ Sκ₂ x)
    have hd : HasDerivAt
        (fun ε : ℝ ↦ gmcGaussOp (ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁))
          (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x)
        (MinimalSurface.partialY (ffSymP A₁ A₂ SA₁ SA₂) x +
          MinimalSurface.partialX (ffSymQ A₁ A₂ SA₁ SA₂) x +
          ffSymH0 A₁ κ₁ SA₁ Sκ₁ x * ffK0 A₂ κ₂ x +
          ffH0 A₁ κ₁ x * ffSymK0 A₂ κ₂ SA₂ Sκ₂ x) 0 := by
      refine ((hdP.fun_add hdQ).fun_add hdHK).congr_deriv ?_
      simp only [zero_smul, add_zero]; ring
    exact ⟨fun h0 ↦ hd.unique h0, fun heq ↦ heq ▸ hd⟩
  · have dA₁ := (hA₁.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have dκ₁ := (hκ₁.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have dSA₁ := (hSA₁.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have dSκ₁ := (hSκ₁.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hdH := hasDerivAt_partialY_ffH0_perturb dA₁ dκ₁ dSA₁ dSκ₁
    have hdPK := (hasDerivAt_ffP_perturb (SA₂ := SA₂) dA₁ dSA₁ (hA₂0 x hx)).mul
      (hasDerivAt_ffK0_perturb A₂ κ₂ SA₂ Sκ₂ x)
    have hd : HasDerivAt
        (fun ε : ℝ ↦ gmcMC1Op (ffP (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁))
          (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x)
        (MinimalSurface.partialY (ffSymH0 A₁ κ₁ SA₁ Sκ₁) x -
          (ffSymP A₁ A₂ SA₁ SA₂ x * ffK0 A₂ κ₂ x +
            ffP A₁ A₂ x * ffSymK0 A₂ κ₂ SA₂ Sκ₂ x)) 0 := by
      refine (hdH.fun_sub hdPK).congr_deriv ?_
      simp only [zero_smul, add_zero]
    exact ⟨fun h0 ↦ sub_eq_zero.mp (hd.unique h0), fun heq ↦ by
      rw [sub_eq_zero.mpr heq] at hd; exact hd⟩
  · have dA₂ := (hA₂.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have dκ₂ := (hκ₂.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have dSA₂ := (hSA₂.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
    have dSκ₂ := (hSκ₂.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hdK := hasDerivAt_partialX_ffK0_perturb dA₂ dκ₂ dSA₂ dSκ₂
    have hdQH := (hasDerivAt_ffQ_perturb (SA₁ := SA₁) dA₂ dSA₂ (hA₁0 x hx)).mul
      (hasDerivAt_ffH0_perturb A₁ κ₁ SA₁ Sκ₁ x)
    have hd : HasDerivAt
        (fun ε : ℝ ↦ gmcMC2Op (ffQ (A₁ + ε • SA₁) (A₂ + ε • SA₂))
          (ffH0 (A₁ + ε • SA₁) (κ₁ + ε • Sκ₁))
          (ffK0 (A₂ + ε • SA₂) (κ₂ + ε • Sκ₂)) x)
        (MinimalSurface.partialX (ffSymK0 A₂ κ₂ SA₂ Sκ₂) x -
          (ffSymQ A₁ A₂ SA₁ SA₂ x * ffH0 A₁ κ₁ x +
            ffQ A₁ A₂ x * ffSymH0 A₁ κ₁ SA₁ Sκ₁ x)) 0 := by
      refine (hdK.fun_sub hdQH).congr_deriv ?_
      simp only [zero_smul, add_zero]
    exact ⟨fun h0 ↦ sub_eq_zero.mp (hd.unique h0), fun heq ↦ by
      rw [sub_eq_zero.mpr heq] at hd; exact hd⟩

end LinearizedGMC

/-! ### 2. Theorem 7.1: Zero-shear zero-twist compatible strains from symmetries -/

section Theorem71

/-- Under $\varepsilon_1 = S_{A_1} / A_1$, $\varepsilon_2 = S_{A_2} / A_2$, $\omega = 0$, the
strain auxiliary function `strainP` equals `ffSymP` on an open set `U` where $A_1, A_2 \neq 0$. -/
theorem strainP_zero_of_symmetry {A₁ A₂ SA₁ SA₂ : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hA₁ : ∀ x ∈ U, A₁ x ≠ 0) (hA₂ : ∀ x ∈ U, A₂ x ≠ 0) {x : ℝ²} (hx : x ∈ U) :
    strainP A₁ A₂ (fun y ↦ SA₁ y / A₁ y) (fun y ↦ SA₂ y / A₂ y) 0 x =
      ffSymP A₁ A₂ SA₁ SA₂ x := by
  have hev : (fun y ↦ A₁ y * (SA₁ y / A₁ y)) =ᶠ[𝓝 x] SA₁ :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ mul_div_cancel₀ (SA₁ y) (hA₁ y hy)
  have h0 : (fun y ↦ A₂ y * (0 : ℝ² → ℝ) y) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
  rw [strainP_apply, MinimalSurface.partialY_congr_nhds hev, h0, MinimalSurface.partialX_const,
    ffSymP_apply]
  field_simp [hA₂ x hx]; ring

/-- Under $\varepsilon_1 = S_{A_1} / A_1$, $\varepsilon_2 = S_{A_2} / A_2$, $\omega = 0$, the
strain auxiliary function `strainQ` equals `ffSymQ` on an open set `U` where $A_1, A_2 \neq 0$. -/
theorem strainQ_zero_of_symmetry {A₁ A₂ SA₁ SA₂ : ℝ² → ℝ} {U : Set ℝ²} (hU : IsOpen U)
    (hA₁ : ∀ x ∈ U, A₁ x ≠ 0) (hA₂ : ∀ x ∈ U, A₂ x ≠ 0) {x : ℝ²} (hx : x ∈ U) :
    strainQ A₁ A₂ (fun y ↦ SA₁ y / A₁ y) (fun y ↦ SA₂ y / A₂ y) 0 x =
      ffSymQ A₁ A₂ SA₁ SA₂ x := by
  have hev : (fun y ↦ A₂ y * (SA₂ y / A₂ y)) =ᶠ[𝓝 x] SA₂ :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ mul_div_cancel₀ (SA₂ y) (hA₂ y hy)
  have h0 : (fun y ↦ A₁ y * (0 : ℝ² → ℝ) y) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
  rw [strainQ_apply, MinimalSurface.partialX_congr_nhds hev, h0, MinimalSurface.partialY_const,
    ffSymQ_apply]
  field_simp [hA₁ x hx]; ring

/-- Under $k_1 = S_{\kappa_1} + (S_{A_1} / A_1)\kappa_1$, `goldenweizerH0'` equals `ffSymH0`. -/
theorem goldenweizerH0'_of_symmetry {A₁ κ₁ SA₁ Sκ₁ : ℝ² → ℝ} {x : ℝ²} (hA₁ : A₁ x ≠ 0) :
    goldenweizerH0' A₁ (fun y ↦ Sκ₁ y + (SA₁ y / A₁ y) * κ₁ y) x =
      ffSymH0 A₁ κ₁ SA₁ Sκ₁ x := by
  rw [goldenweizerH0'_apply, ffSymH0_apply]
  field_simp [hA₁]

/-- Under $k_2 = S_{\kappa_2} + (S_{A_2} / A_2)\kappa_2$, `goldenweizerK0'` equals `ffSymK0`. -/
theorem goldenweizerK0'_of_symmetry {A₂ κ₂ SA₂ Sκ₂ : ℝ² → ℝ} {x : ℝ²} (hA₂ : A₂ x ≠ 0) :
    goldenweizerK0' A₂ (fun y ↦ Sκ₂ y + (SA₂ y / A₂ y) * κ₂ y) x =
      ffSymK0 A₂ κ₂ SA₂ Sκ₂ x := by
  rw [goldenweizerK0'_apply, ffSymK0_apply]
  field_simp [hA₂]

/-- **Theorem 7.1 (strains from fundamental-form symmetries)**: if $(S_{A_1}, S_{A_2},
S_{\kappa_1}, S_{\kappa_2})$ is a symmetry of $(A_1, A_2, \kappa_1, \kappa_2)$ on an open set `U`
with $A_1, A_2 \neq 0$, then the zero-shear zero-twist strains
$\varepsilon_1 = S_{A_1}/A_1$, $\varepsilon_2 = S_{A_2}/A_2$,
$k_1 = S_{\kappa_1} + (S_{A_1}/A_1)\kappa_1$, $k_2 = S_{\kappa_2} + (S_{A_2}/A_2)\kappa_2$
satisfy Gol'denweizer's compatibility condition on `U`. -/
theorem theorem_7_1_strain_symmetry {A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hA₁ : ∀ x ∈ U, A₁ x ≠ 0) (hA₂ : ∀ x ∈ U, A₂ x ≠ 0)
    (hsym : IsFundamentalFormSymmetryOn A₁ A₂ κ₁ κ₂ SA₁ SA₂ Sκ₁ Sκ₂ U) :
    IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂
      (fun x ↦ SA₁ x / A₁ x) (fun x ↦ SA₂ x / A₂ x) 0
      (fun x ↦ Sκ₁ x + (SA₁ x / A₁ x) * κ₁ x)
      (fun x ↦ Sκ₂ x + (SA₂ x / A₂ x) * κ₂ x) 0 U := by
  rw [isGoldenweizerStrainsOn_iff, isGoldenweizerSystemOn_zero_shear_twist_iff,
    isLinearizedGMCSystemOn_iff]
  rw [isFundamentalFormSymmetryOn_iff, isLinearizedGMCSystemOn_iff] at hsym
  rcases hsym with ⟨hs1, hs2, hs3⟩
  have hP_eq : ∀ y ∈ U, strainP A₁ A₂ (fun z ↦ SA₁ z / A₁ z) (fun z ↦ SA₂ z / A₂ z) 0 y =
      ffSymP A₁ A₂ SA₁ SA₂ y := fun _ hy ↦ strainP_zero_of_symmetry hU hA₁ hA₂ hy
  have hQ_eq : ∀ y ∈ U, strainQ A₁ A₂ (fun z ↦ SA₁ z / A₁ z) (fun z ↦ SA₂ z / A₂ z) 0 y =
      ffSymQ A₁ A₂ SA₁ SA₂ y := fun _ hy ↦ strainQ_zero_of_symmetry hU hA₁ hA₂ hy
  have hH_eq : ∀ y ∈ U, goldenweizerH0' A₁ (fun z ↦ Sκ₁ z + (SA₁ z / A₁ z) * κ₁ z) y =
      ffSymH0 A₁ κ₁ SA₁ Sκ₁ y := fun y hy ↦ goldenweizerH0'_of_symmetry (hA₁ y hy)
  have hK_eq : ∀ y ∈ U, goldenweizerK0' A₂ (fun z ↦ Sκ₂ z + (SA₂ z / A₂ z) * κ₂ z) y =
      ffSymK0 A₂ κ₂ SA₂ Sκ₂ y := fun y hy ↦ goldenweizerK0'_of_symmetry (hA₂ y hy)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hP_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hQ_eq),
      hH_eq x hx, hK_eq x hx]
    exact hs1 x hx
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hH_eq),
      hP_eq x hx, hK_eq x hx]
    exact hs2 x hx
  · rw [MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hK_eq),
      hQ_eq x hx, hH_eq x hx]
    exact hs3 x hx

/-- **Converse of Theorem 7.1**: every zero-shear zero-twist compatible strain quadruple
$(\varepsilon_1, \varepsilon_2, k_1, k_2)$ induces a fundamental-form symmetry
$S_{A_i} = A_i \varepsilon_i$, $S_{\kappa_i} = k_i - \varepsilon_i \kappa_i$. -/
theorem theorem_7_1_strain_symmetry_converse {A₁ A₂ κ₁ κ₂ ε₁ ε₂ k₁ k₂ : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hA₁ : ∀ x ∈ U, A₁ x ≠ 0) (hA₂ : ∀ x ∈ U, A₂ x ≠ 0)
    (hcompat : IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ ε₁ ε₂ 0 k₁ k₂ 0 U) :
    IsFundamentalFormSymmetryOn A₁ A₂ κ₁ κ₂
      (fun x ↦ A₁ x * ε₁ x) (fun x ↦ A₂ x * ε₂ x)
      (fun x ↦ k₁ x - ε₁ x * κ₁ x) (fun x ↦ k₂ x - ε₂ x * κ₂ x) U := by
  rw [isFundamentalFormSymmetryOn_iff, isLinearizedGMCSystemOn_iff]
  rw [isGoldenweizerStrainsOn_iff, isGoldenweizerSystemOn_zero_shear_twist_iff,
    isLinearizedGMCSystemOn_iff] at hcompat
  rcases hcompat with ⟨hc1, hc2, hc3⟩
  have hP_eq : ∀ y ∈ U, ffSymP A₁ A₂ (fun z ↦ A₁ z * ε₁ z) (fun z ↦ A₂ z * ε₂ z) y =
      strainP A₁ A₂ ε₁ ε₂ 0 y := fun y hy ↦ by
    have h0 : (fun z ↦ A₂ z * (0 : ℝ² → ℝ) z) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
    rw [ffSymP_apply, strainP_apply, h0, MinimalSurface.partialX_const]
    field_simp [hA₂ y hy]; ring
  have hQ_eq : ∀ y ∈ U, ffSymQ A₁ A₂ (fun z ↦ A₁ z * ε₁ z) (fun z ↦ A₂ z * ε₂ z) y =
      strainQ A₁ A₂ ε₁ ε₂ 0 y := fun y hy ↦ by
    have h0 : (fun z ↦ A₁ z * (0 : ℝ² → ℝ) z) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
    rw [ffSymQ_apply, strainQ_apply, h0, MinimalSurface.partialY_const]
    field_simp [hA₁ y hy]; ring
  have hH_eq : ∀ y ∈ U, ffSymH0 A₁ κ₁ (fun z ↦ A₁ z * ε₁ z) (fun z ↦ k₁ z - ε₁ z * κ₁ z) y =
      goldenweizerH0' A₁ k₁ y := fun y _ ↦ by
    rw [ffSymH0_apply, goldenweizerH0'_apply]; ring
  have hK_eq : ∀ y ∈ U, ffSymK0 A₂ κ₂ (fun z ↦ A₂ z * ε₂ z) (fun z ↦ k₂ z - ε₂ z * κ₂ z) y =
      goldenweizerK0' A₂ k₂ y := fun y _ ↦ by
    rw [ffSymK0_apply, goldenweizerK0'_apply]; ring
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hP_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hQ_eq),
      hH_eq x hx, hK_eq x hx]
    exact hc1 x hx
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hH_eq),
      hP_eq x hx, hK_eq x hx]
    exact hc2 x hx
  · rw [MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hK_eq),
      hQ_eq x hx, hH_eq x hx]
    exact hc3 x hx

/-- **Full equivalence for Theorem 7.1**: on an open set `U` with $A_1, A_2 \neq 0$, zero-shear
zero-twist strains $(\varepsilon_1, \varepsilon_2, k_1, k_2)$ satisfy Gol'denweizer's compatibility
condition if and only if $(A_1 \varepsilon_1, A_2 \varepsilon_2, k_1 - \varepsilon_1 \kappa_1,
k_2 - \varepsilon_2 \kappa_2)$ is a fundamental-form symmetry. -/
theorem theorem_7_1_strain_symmetry_iff {A₁ A₂ κ₁ κ₂ ε₁ ε₂ k₁ k₂ : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U) (hA₁ : ∀ x ∈ U, A₁ x ≠ 0) (hA₂ : ∀ x ∈ U, A₂ x ≠ 0) :
    IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ ε₁ ε₂ 0 k₁ k₂ 0 U ↔
      IsFundamentalFormSymmetryOn A₁ A₂ κ₁ κ₂
        (fun x ↦ A₁ x * ε₁ x) (fun x ↦ A₂ x * ε₂ x)
        (fun x ↦ k₁ x - ε₁ x * κ₁ x) (fun x ↦ k₂ x - ε₂ x * κ₂ x) U := by
  refine ⟨theorem_7_1_strain_symmetry_converse hU hA₁ hA₂, fun hsym ↦ ?_⟩
  have h := theorem_7_1_strain_symmetry hU hA₁ hA₂ hsym
  rw [isGoldenweizerStrainsOn_iff, isGoldenweizerSystemOn_zero_shear_twist_iff,
    isLinearizedGMCSystemOn_iff] at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  have he1 : ∀ y ∈ U, A₁ y * ε₁ y / A₁ y = ε₁ y := fun y hy ↦ mul_div_cancel_left₀ _ (hA₁ y hy)
  have he2 : ∀ y ∈ U, A₂ y * ε₂ y / A₂ y = ε₂ y := fun y hy ↦ mul_div_cancel_left₀ _ (hA₂ y hy)
  have hk1 : ∀ y ∈ U, k₁ y - ε₁ y * κ₁ y + A₁ y * ε₁ y / A₁ y * κ₁ y = k₁ y := fun y hy ↦ by
    rw [he1 y hy]; ring
  have hk2 : ∀ y ∈ U, k₂ y - ε₂ y * κ₂ y + A₂ y * ε₂ y / A₂ y * κ₂ y = k₂ y := fun y hy ↦ by
    rw [he2 y hy]; ring
  have hP_eq : ∀ y ∈ U, strainP A₁ A₂ ε₁ ε₂ 0 y =
      strainP A₁ A₂ (fun z ↦ A₁ z * ε₁ z / A₁ z) (fun z ↦ A₂ z * ε₂ z / A₂ z) 0 y := fun y hy ↦ by
    have hev : (fun z ↦ A₁ z * ε₁ z) =ᶠ[𝓝 y] fun z ↦ A₁ z * (A₁ z * ε₁ z / A₁ z) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by dsimp only; rw [he1 z hz]
    rw [strainP_apply, strainP_apply, MinimalSurface.partialY_congr_nhds hev, he2 y hy]
  have hQ_eq : ∀ y ∈ U, strainQ A₁ A₂ ε₁ ε₂ 0 y =
      strainQ A₁ A₂ (fun z ↦ A₁ z * ε₁ z / A₁ z) (fun z ↦ A₂ z * ε₂ z / A₂ z) 0 y := fun y hy ↦ by
    have hev : (fun z ↦ A₂ z * ε₂ z) =ᶠ[𝓝 y] fun z ↦ A₂ z * (A₂ z * ε₂ z / A₂ z) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by dsimp only; rw [he2 z hz]
    rw [strainQ_apply, strainQ_apply, MinimalSurface.partialX_congr_nhds hev, he1 y hy]
  have hH_eq : ∀ y ∈ U, goldenweizerH0' A₁ k₁ y =
      goldenweizerH0' A₁ (fun z ↦ k₁ z - ε₁ z * κ₁ z + A₁ z * ε₁ z / A₁ z * κ₁ z) y :=
    fun y hy ↦ by rw [goldenweizerH0'_apply, goldenweizerH0'_apply, hk1 y hy]
  have hK_eq : ∀ y ∈ U, goldenweizerK0' A₂ k₂ y =
      goldenweizerK0' A₂ (fun z ↦ k₂ z - ε₂ z * κ₂ z + A₂ z * ε₂ z / A₂ z * κ₂ z) y :=
    fun y hy ↦ by rw [goldenweizerK0'_apply, goldenweizerK0'_apply, hk2 y hy]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hP_eq),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hQ_eq),
      hH_eq x hx, hK_eq x hx]
    exact h1 x hx
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hH_eq),
      hP_eq x hx, hK_eq x hx]
    exact h2 x hx
  · rw [MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hK_eq),
      hQ_eq x hx, hH_eq x hx]
    exact h3 x hx

end Theorem71

/-! ### 3. Examples 7.2, 7.3, and 7.4: Solitonic surfaces and infinite strain families -/

section InfiniteStrainFamily

/-- Existence of an infinite `ℝ`-linearly independent family of $C^2$ zero-shear zero-twist
compatible strain quadruples $(\varepsilon_1, \varepsilon_2, k_1, k_2)$ (restricted to `U`) for the
fundamental-form data $(A_1, A_2, \kappa_1, \kappa_2)$ on `U`. -/
def HasInfinitelyManyZeroShearCompatibleStrainsOn
    (A₁ A₂ κ₁ κ₂ : ℝ² → ℝ) (U : Set ℝ²) : Prop :=
  ∃ ε₁ ε₂ k₁ k₂ : ℕ → ℝ² → ℝ,
    (∀ n, ContDiffOn ℝ 2 (ε₁ n) U ∧ ContDiffOn ℝ 2 (ε₂ n) U ∧
      ContDiffOn ℝ 2 (k₁ n) U ∧ ContDiffOn ℝ 2 (k₂ n) U ∧
      IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ (ε₁ n) (ε₂ n) 0 (k₁ n) (k₂ n) 0 U) ∧
    LinearIndependent ℝ (fun n (x : U) ↦ (ε₁ n x.1, ε₂ n x.1, k₁ n x.1, k₂ n x.1))

theorem hasInfinitelyManyZeroShearCompatibleStrainsOn_def (A₁ A₂ κ₁ κ₂ : ℝ² → ℝ) (U : Set ℝ²) :
    HasInfinitelyManyZeroShearCompatibleStrainsOn A₁ A₂ κ₁ κ₂ U ↔
      ∃ ε₁ ε₂ k₁ k₂ : ℕ → ℝ² → ℝ,
        (∀ n, ContDiffOn ℝ 2 (ε₁ n) U ∧ ContDiffOn ℝ 2 (ε₂ n) U ∧
          ContDiffOn ℝ 2 (k₁ n) U ∧ ContDiffOn ℝ 2 (k₂ n) U ∧
          IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ (ε₁ n) (ε₂ n) 0 (k₁ n) (k₂ n) 0 U) ∧
        LinearIndependent ℝ (fun n (x : U) ↦ (ε₁ n x.1, ε₂ n x.1, k₁ n x.1, k₂ n x.1)) := by rfl

@[simp, grind =] theorem hasInfinitelyManyZeroShearCompatibleStrainsOn_iff
    (A₁ A₂ κ₁ κ₂ : ℝ² → ℝ) (U : Set ℝ²) :
    HasInfinitelyManyZeroShearCompatibleStrainsOn A₁ A₂ κ₁ κ₂ U ↔
      ∃ ε₁ ε₂ k₁ k₂ : ℕ → ℝ² → ℝ,
        (∀ n, ContDiffOn ℝ 2 (ε₁ n) U ∧ ContDiffOn ℝ 2 (ε₂ n) U ∧
          ContDiffOn ℝ 2 (k₁ n) U ∧ ContDiffOn ℝ 2 (k₂ n) U ∧
          IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ (ε₁ n) (ε₂ n) 0 (k₁ n) (k₂ n) 0 U) ∧
        LinearIndependent ℝ (fun n (x : U) ↦ (ε₁ n x.1, ε₂ n x.1, k₁ n x.1, k₂ n x.1)) := by rfl

/-- Criterion for `HasInfinitelyManyZeroShearCompatibleStrainsOn` from an infinite family of $C^2$
compatible zero-shear zero-twist strains whose first component $\varepsilon_1$ is `ℝ`-linearly
independent on `U`. -/
theorem hasInfinitelyManyZeroShearCompatibleStrainsOn_of_family {ι : Type*} [Infinite ι]
    {A₁ A₂ κ₁ κ₂ : ℝ² → ℝ} {U : Set ℝ²} (ε₁ ε₂ k₁ k₂ : ι → ℝ² → ℝ)
    (hε₁ : ∀ i, ContDiffOn ℝ 2 (ε₁ i) U) (hε₂ : ∀ i, ContDiffOn ℝ 2 (ε₂ i) U)
    (hk₁ : ∀ i, ContDiffOn ℝ 2 (k₁ i) U) (hk₂ : ∀ i, ContDiffOn ℝ 2 (k₂ i) U)
    (hcompat : ∀ i, IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ (ε₁ i) (ε₂ i) 0 (k₁ i) (k₂ i) 0 U)
    (hli : LinearIndependent ℝ (fun i (x : U) ↦ ε₁ i x.1)) :
    HasInfinitelyManyZeroShearCompatibleStrainsOn A₁ A₂ κ₁ κ₂ U := by
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  refine ⟨fun n ↦ ε₁ (e n), fun n ↦ ε₂ (e n), fun n ↦ k₁ (e n), fun n ↦ k₂ (e n),
    fun n ↦ ⟨hε₁ (e n), hε₂ (e n), hk₁ (e n), hk₂ (e n), hcompat (e n)⟩, ?_⟩
  rw [linearIndependent_iff']
  intro s c hc
  refine (linearIndependent_iff'.mp (hli.comp e e.injective)) s c ?_
  ext x
  have hx := congrArg Prod.fst (congr_fun hc x)
  simpa only [Finset.sum_apply, Pi.smul_apply, Prod.smul_mk, smul_eq_mul, Prod.fst_sum,
    Pi.zero_apply, Prod.fst_zero, Function.comp_apply] using hx

/-- Congruence of `IsGoldenweizerStrainsOn` (with $\omega = \tau = 0$) when two sets of
fundamental-form data and strains agree pointwise on an open set `U`. -/
theorem isGoldenweizerStrainsOn_zero_congr
    {A₁ A₂ κ₁ κ₂ ε₁ ε₂ k₁ k₂ A₁' A₂' κ₁' κ₂' ε₁' ε₂' k₁' k₂' : ℝ² → ℝ} {U : Set ℝ²}
    (hU : IsOpen U)
    (hA₁ : ∀ x ∈ U, A₁ x = A₁' x) (hA₂ : ∀ x ∈ U, A₂ x = A₂' x)
    (hκ₁ : ∀ x ∈ U, κ₁ x = κ₁' x) (hκ₂ : ∀ x ∈ U, κ₂ x = κ₂' x)
    (hε₁ : ∀ x ∈ U, ε₁ x = ε₁' x) (hε₂ : ∀ x ∈ U, ε₂ x = ε₂' x)
    (hk₁ : ∀ x ∈ U, k₁ x = k₁' x) (hk₂ : ∀ x ∈ U, k₂ x = k₂' x) :
    IsGoldenweizerStrainsOn A₁ A₂ κ₁ κ₂ ε₁ ε₂ 0 k₁ k₂ 0 U ↔
      IsGoldenweizerStrainsOn A₁' A₂' κ₁' κ₂' ε₁' ε₂' 0 k₁' k₂' 0 U := by
  rw [isGoldenweizerStrainsOn_iff, isGoldenweizerSystemOn_zero_shear_twist_iff,
    isLinearizedGMCSystemOn_iff, isGoldenweizerStrainsOn_iff,
    isGoldenweizerSystemOn_zero_shear_twist_iff, isLinearizedGMCSystemOn_iff]
  have hP : ∀ y ∈ U, strainP A₁ A₂ ε₁ ε₂ 0 y = strainP A₁' A₂' ε₁' ε₂' 0 y := fun y hy ↦ by
    have h0a : (fun z ↦ A₂ z * (0 : ℝ² → ℝ) z) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
    have h0b : (fun z ↦ A₂' z * (0 : ℝ² → ℝ) z) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
    have hev1 : (fun z ↦ A₁ z * ε₁ z) =ᶠ[𝓝 y] fun z ↦ A₁' z * ε₁' z :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by dsimp only; rw [hA₁ z hz, hε₁ z hz]
    have hev2 : A₁ =ᶠ[𝓝 y] A₁' := Filter.eventually_of_mem (hU.mem_nhds hy) hA₁
    rw [strainP_apply, strainP_apply, h0a, h0b, MinimalSurface.partialX_const,
      MinimalSurface.partialY_congr_nhds hev1, MinimalSurface.partialY_congr_nhds hev2,
      hA₂ y hy, hε₂ y hy]
  have hQ : ∀ y ∈ U, strainQ A₁ A₂ ε₁ ε₂ 0 y = strainQ A₁' A₂' ε₁' ε₂' 0 y := fun y hy ↦ by
    have h0a : (fun z ↦ A₁ z * (0 : ℝ² → ℝ) z) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
    have h0b : (fun z ↦ A₁' z * (0 : ℝ² → ℝ) z) = fun _ ↦ 0 := funext fun _ ↦ mul_zero _
    have hev1 : (fun z ↦ A₂ z * ε₂ z) =ᶠ[𝓝 y] fun z ↦ A₂' z * ε₂' z :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦ by dsimp only; rw [hA₂ z hz, hε₂ z hz]
    have hev2 : A₂ =ᶠ[𝓝 y] A₂' := Filter.eventually_of_mem (hU.mem_nhds hy) hA₂
    rw [strainQ_apply, strainQ_apply, h0a, h0b, MinimalSurface.partialY_const,
      MinimalSurface.partialX_congr_nhds hev1, MinimalSurface.partialX_congr_nhds hev2,
      hA₁ y hy, hε₁ y hy]
  have hp : ∀ y ∈ U, ffP A₁ A₂ y = ffP A₁' A₂' y := fun y hy ↦ by
    rw [ffP_def, ffP_def,
      MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hy) hA₁),
      hA₂ y hy]
  have hq : ∀ y ∈ U, ffQ A₁ A₂ y = ffQ A₁' A₂' y := fun y hy ↦ by
    rw [ffQ_def, ffQ_def,
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hy) hA₂),
      hA₁ y hy]
  have hH0 : ∀ y ∈ U, ffH0 A₁ κ₁ y = ffH0 A₁' κ₁' y := fun y hy ↦ by
    rw [ffH0_def, ffH0_def, hA₁ y hy, hκ₁ y hy]
  have hK0 : ∀ y ∈ U, ffK0 A₂ κ₂ y = ffK0 A₂' κ₂' y := fun y hy ↦ by
    rw [ffK0_def, ffK0_def, hA₂ y hy, hκ₂ y hy]
  have hH0' : ∀ y ∈ U, goldenweizerH0' A₁ k₁ y = goldenweizerH0' A₁' k₁' y := fun y hy ↦ by
    rw [goldenweizerH0'_apply, goldenweizerH0'_apply, hA₁ y hy, hk₁ y hy]
  have hK0' : ∀ y ∈ U, goldenweizerK0' A₂ k₂ y = goldenweizerK0' A₂' k₂' y := fun y hy ↦ by
    rw [goldenweizerK0'_apply, goldenweizerK0'_apply, hA₂ y hy, hk₂ y hy]
  refine and_congr (forall₂_congr fun x hx ↦ ?_)
    (and_congr (forall₂_congr fun x hx ↦ ?_) (forall₂_congr fun x hx ↦ ?_))
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hP),
      MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hQ),
      hH0' x hx, hK0 x hx, hH0 x hx, hK0' x hx]
  · rw [MinimalSurface.partialY_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hH0'),
      hP x hx, hK0 x hx, hp x hx, hK0' x hx]
  · rw [MinimalSurface.partialX_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) hK0'),
      hQ x hx, hH0 x hx, hq x hx, hH0' x hx]

end InfiniteStrainFamily


end Papers.arxiv_2406_05997
