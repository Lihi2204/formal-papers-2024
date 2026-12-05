module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Equations of motion
   for general nonholonomic systems from the d'Alembert principle via an algebraic method",
   arXiv:2405.13029 (v1), https://arxiv.org/abs/2405.13029. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized Lagrangian Coordinates and the Commutation Equivalence

This module formalizes Section 2.4 (`main.tex:429–642`) of Federico Talamucci's paper *Equations of
motion for general nonholonomic systems from the d'Alembert principle via an algebraic method*
(`arXiv:2405.13029v1`), transforming the physical-coordinate d'Alembert equations and
non-commutation relations into arbitrary generalized coordinates `q = (q₁, …, q_n)`.

## Main declarations

- `Papers.arxiv_2405_13029.coordJac` and `Papers.arxiv_2405_13029.coordTimeDeriv`:
  Spatial Jacobian `∂r / ∂q` (`m × n`) and explicit time derivative `∂r / ∂t` of a coordinate
  transformation `r(q, t)`.
- `Papers.arxiv_2405_13029.inducedVel`: Induced physical velocity
  `ṙ(q, q̇, t) = (∂r / ∂q) *ᵥ q̇ + ∂r / ∂t` (Eq. (21), `main.tex:435–436`).
- `Papers.arxiv_2405_13029.virtualDispCartesian` and
  `Papers.arxiv_2405_13029.virtualVelVarCartesian`: Virtual displacement `δr` (Eq. (22)) and
  virtual velocity variation `δṙ` (Eq. (23), `main.tex:456–463`).
- `Papers.arxiv_2405_13029.deriv_coordJac_eq_partial_inducedVel`: Symmetry of mixed second
  derivatives `d/dt (∂r_i / ∂q_j) = ∂ṙ_i / ∂q_j` along a differentiable trajectory `q(t)` for
  `C²` coordinate transformations (`main.tex:546–554`).
- `Papers.arxiv_2405_13029.delta_vel_sub_deriv_disp_eq` and
  `Papers.arxiv_2405_13029.property1_commutation_iff_lagrangian`: Expansion Eq. (29) and
  Property 1 (Section 2.4, Eq. (28), `main.tex:533–555`), proving `δṙ = d/dt (δr)` holds if and
  only if `δq̇_j = d/dt (δq_j)` for every `j = 1, …, n`.
- `Papers.arxiv_2405_13029.noncomm_matrix_relation_womega`: Matrix similarity relation
  `W * (∂r / ∂q) = (∂r / ∂q) * Ω` (Eq. (31), `main.tex:558–572`).
- `Papers.arxiv_2405_13029.alphaCoeff`, `Papers.arxiv_2405_13029.betaCoeff`,
  `Papers.arxiv_2405_13029.gammaCoeff`, `Papers.arxiv_2405_13029.caseA_lagrangian_equations`,
  `Papers.arxiv_2405_13029.beta_sub_deriv_gamma_cancellation`,
  `Papers.arxiv_2405_13029.caseB_lagrangian_equations`, and
  `Papers.arxiv_2405_13029.caseB_lagrangian_y_zero_of_alpha_eq_gamma`: Lagrangian equations
  Eqs. (27) and (32), coefficient cancellation (`main.tex:609–613`), and elimination
  of `y_j` when `α_{ν,j} = γ_{ν,j}` (`main.tex:632–641`).

## Source correspondence

- `main.tex:434–464` (Eqs. (21)–(23)): `coordJac`,
  `coordTimeDeriv`, `inducedVel`, `virtualDispCartesian`, `virtualVelVarCartesian`.
- `main.tex:489–529` (Eqs. (25)–(27)):
  `lagrangianComponent`, `alphaCoeff`, `betaCoeff`, `gammaCoeff`, `caseA_lagrangian_equations`,
  `alpha_full_rank_of_invertible_jac`.
- `main.tex:533–555` (Property 1, Eqs. (28)–(29)):
  `deriv_coordJac_eq_partial_inducedVel`, `delta_vel_sub_deriv_disp_eq`,
  `property1_commutation_iff_lagrangian`.
- `main.tex:558–613` (Eqs. (30)–(33)):
  `noncomm_matrix_relation_womega`, `beta_sub_deriv_gamma_cancellation`,
  `caseB_lagrangian_equations`.
- `main.tex:632–641` (Eq. (35)): `caseB_lagrangian_y_zero_of_alpha_eq_gamma`.
-/

public section

namespace Papers.arxiv_2405_13029

open Matrix

section CoordinateMaps

variable {m n : ℕ}

/-- Spatial Jacobian matrix `(∂r / ∂q)_{i,j} = ∂r_i / ∂q_j` (`m × n`) of a coordinate map
`r : (Fin n → ℝ) → ℝ → Fin m → ℝ`. -/
noncomputable def coordJac (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun q' ↦ r q' t i) q (Pi.single j 1)

@[simp]
theorem coordJac_apply (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q : Fin n → ℝ) (t : ℝ)
    (i : Fin m) (j : Fin n) :
    coordJac r q t i j = fderiv ℝ (fun q' ↦ r q' t i) q (Pi.single j 1) := by
  unfold coordJac
  rfl

/-- Explicit partial time derivative `(∂r / ∂t)_i = ∂r_i / ∂t` of `r(q, t)`. -/
noncomputable def coordTimeDeriv (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q : Fin n → ℝ) (t : ℝ) :
    Fin m → ℝ :=
  fun i ↦ deriv (fun s ↦ r q s i) t

@[simp]
theorem coordTimeDeriv_apply (r : (Fin n → ℝ) → ℝ → Fin m → ℝ) (q : Fin n → ℝ) (t : ℝ)
    (i : Fin m) :
    coordTimeDeriv r q t i = deriv (fun s ↦ r q s i) t := by
  unfold coordTimeDeriv
  rfl

/-- Induced physical velocity `ṙ(q, q̇, t) = (∂r / ∂q) *ᵥ q̇ + ∂r / ∂t` (`(rq)`,
`main.tex:435–436`). -/
noncomputable def inducedVel (r : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (q qdot : Fin n → ℝ) (t : ℝ) : Fin m → ℝ :=
  coordJac r q t *ᵥ qdot + coordTimeDeriv r q t

@[simp]
theorem inducedVel_apply (r : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (q qdot : Fin n → ℝ) (t : ℝ) :
    inducedVel r q qdot t = coordJac r q t *ᵥ qdot + coordTimeDeriv r q t := by
  unfold inducedVel
  rfl

/-- Virtual physical displacement `δr = (∂r / ∂q) *ᵥ δq` (`(deltar)`, `main.tex:456–457`). -/
def virtualDispCartesian (jacR : Matrix (Fin m) (Fin n) ℝ) (δq : Fin n → ℝ) : Fin m → ℝ :=
  jacR *ᵥ δq

@[simp]
theorem virtualDispCartesian_apply (jacR : Matrix (Fin m) (Fin n) ℝ) (δq : Fin n → ℝ) :
    virtualDispCartesian jacR δq = jacR *ᵥ δq := by
  unfold virtualDispCartesian
  rfl

/-- Virtual physical velocity variation `δṙ = (∂ṙ / ∂q) *ᵥ δq + (∂r / ∂q) *ᵥ δq̇`
(`(deltadotr)`, `main.tex:459–463`). -/
def virtualVelVarCartesian (dVelDq jacR : Matrix (Fin m) (Fin n) ℝ)
    (δq δqdot : Fin n → ℝ) : Fin m → ℝ :=
  dVelDq *ᵥ δq + jacR *ᵥ δqdot

@[simp]
theorem virtualVelVarCartesian_apply (dVelDq jacR : Matrix (Fin m) (Fin n) ℝ)
    (δq δqdot : Fin n → ℝ) :
    virtualVelVarCartesian dVelDq jacR δq δqdot = dVelDq *ᵥ δq + jacR *ᵥ δqdot := by
  unfold virtualVelVarCartesian
  rfl

/-- Partial derivative `∂ṙ_i / ∂q̇_j` of the induced velocity equals `∂r_i / ∂q_j`
(`main.tex:461–463`). -/
theorem partial_inducedVel_qdot_eq_coordJac (r : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (q qdot : Fin n → ℝ) (t : ℝ) (i : Fin m) (j : Fin n) :
    fderiv ℝ (fun v ↦ inducedVel r q v t i) qdot (Pi.single j 1) = coordJac r q t i j := by
  have hlin : (fun v : Fin n → ℝ ↦ inducedVel r q v t i) =
      fun v ↦ (∑ k : Fin n, coordJac r q t i k * v k) + coordTimeDeriv r q t i := by
    ext v
    simp [inducedVel, Matrix.mulVec, dotProduct]
  rw [hlin]
  have hterm : ∀ k : Fin n,
      HasFDerivAt (fun v : Fin n → ℝ ↦ coordJac r q t i k * v k)
        (coordJac r q t i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) qdot :=
    fun k ↦ HasFDerivAt.const_mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt)
      (coordJac r q t i k)
  have hhas : HasFDerivAt
      (fun v : Fin n → ℝ ↦ (∑ k : Fin n, coordJac r q t i k * v k) + coordTimeDeriv r q t i)
      (∑ k : Fin n, coordJac r q t i k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) qdot :=
    (HasFDerivAt.fun_sum fun k _ ↦ hterm k).add_const _
  rw [hhas.fderiv]
  simp [Pi.single_apply]

private lemma prod_vec_one_decomp (v : Fin n → ℝ) :
    (v, (1 : ℝ)) =
      (∑ j : Fin n, v j • ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ (Pi.single j 1)) +
        ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ 1 := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j 1 := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    (v, (1 : ℝ)) = ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ v +
        ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ 1 := by
      ext <;> simp
    _ = (∑ j : Fin n, v j • ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ (Pi.single j 1)) +
          ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ 1 := by
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [map_smul]

private lemma fderiv_slice_fst_apply (g : (Fin n → ℝ) × ℝ → ℝ) (q₀ : Fin n → ℝ) (t₀ : ℝ)
    (hg : DifferentiableAt ℝ g (q₀, t₀)) (v : Fin n → ℝ) :
    fderiv ℝ (fun x : Fin n → ℝ ↦ g (x, t₀)) q₀ v = fderiv ℝ g (q₀, t₀) (v, 0) := by
  have hcomp : HasFDerivAt (fun x : Fin n → ℝ ↦ g (x, t₀))
      ((fderiv ℝ g (q₀, t₀)).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod 0)) q₀ :=
    HasFDerivAt.comp (g := g) (f := fun x : Fin n → ℝ ↦ (x, t₀)) q₀
      hg.hasFDerivAt ((hasFDerivAt_id q₀).prodMk (hasFDerivAt_const t₀ q₀))
  rw [hcomp.fderiv]
  rfl

private lemma deriv_slice_snd_eq (g : (Fin n → ℝ) × ℝ → ℝ) (q₀ : Fin n → ℝ) (t₀ : ℝ)
    (hg : DifferentiableAt ℝ g (q₀, t₀)) :
    deriv (fun s : ℝ ↦ g (q₀, s)) t₀ = fderiv ℝ g (q₀, t₀) (0, 1) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (q₀, s)) ((0 : Fin n → ℝ), (1 : ℝ)) t₀ :=
    HasDerivAt.prodMk (hasDerivAt_const t₀ q₀) (hasDerivAt_id t₀)
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (q₀, s)) (fderiv ℝ g (q₀, t₀) (0, 1)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (q₀, s)) t₀ hg.hasFDerivAt hpath
  exact hcomp.deriv

/-- Chain rule along a trajectory `q(t)`: `d/dt (r(q(t), t)) = ṙ(q(t), q̇(t), t)`. -/
theorem hasDerivAt_comp_trajectory (r : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (q : ℝ → Fin n → ℝ) (qdot : Fin n → ℝ) (t : ℝ)
    (hr : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ r p.1 p.2) (q t, t))
    (hq : HasDerivAt q qdot t) :
    ∀ i : Fin m, HasDerivAt (fun s ↦ r (q s) s i) (inducedVel r (q t) qdot t i) t := by
  intro i
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ r p.1 p.2 i
  have hri : DifferentiableAt ℝ g (q t, t) := (differentiableAt_pi.mp hr) i
  have hpath : HasDerivAt (fun s : ℝ ↦ (q s, s)) (qdot, (1 : ℝ)) t :=
    HasDerivAt.prodMk hq (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ g (q s, s)) (fderiv ℝ g (q t, t) (qdot, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (q s, s)) t hri.hasFDerivAt hpath
  convert hcomp using 1
  rw [prod_vec_one_decomp qdot, map_add, map_sum]
  simp only [inducedVel, Pi.add_apply, Matrix.mulVec, dotProduct, coordJac, Matrix.of_apply,
    coordTimeDeriv, map_smul, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
    congr 1
    exact fderiv_slice_fst_apply g (q t) t hri (Pi.single j 1)
  · exact deriv_slice_snd_eq g (q t) t hri

/-- **Symmetry of mixed second derivatives along `q(t)` (`main.tex:546–554`)**:
For a `C²` coordinate map `r(q, t)` and differentiable trajectory `q(t)` with derivative `q̇`,
`d/dt (∂r_i / ∂q_j (q(t), t)) = ∂ṙ_i / ∂q_j (q(t), q̇, t)`. -/
theorem deriv_coordJac_eq_partial_inducedVel (r : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (q : ℝ → Fin n → ℝ) (qdot : Fin n → ℝ) (t : ℝ)
    (hr : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ r p.1 p.2))
    (hq : HasDerivAt q qdot t) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s ↦ coordJac r (q s) s i j)
      (fderiv ℝ (fun q' ↦ inducedVel r q' qdot t i) (q t) (Pi.single j 1)) t := by
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ r p.1 p.2 i
  have hg : ContDiff ℝ 2 g := (contDiff_pi.mp hr) i
  let ej : (Fin n → ℝ) × ℝ := (Pi.single j 1, 0)
  have hjac_eq : ∀ (q' : Fin n → ℝ) (s : ℝ),
      coordJac r q' s i j = fderiv ℝ g (q', s) ej := by
    intro q' s
    have hdiff : DifferentiableAt ℝ g (q', s) := hg.differentiable (by decide) (q', s)
    exact fderiv_slice_fst_apply g q' s hdiff (Pi.single j 1)
  have hjac_fun : (fun s ↦ coordJac r (q s) s i j) = fun s ↦ fderiv ℝ g (q s, s) ej := by
    ext s
    exact hjac_eq (q s) s
  rw [hjac_fun]
  have h1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p) :=
    hg.fderiv_right (by decide)
  have hfderiv_diff : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p ej) (q t, t) :=
    ((h1.differentiable (by decide)).clm_apply (differentiable_const ej)) (q t, t)
  have hpath : HasDerivAt (fun s : ℝ ↦ (q s, s)) (qdot, (1 : ℝ)) t :=
    HasDerivAt.prodMk hq (hasDerivAt_id t)
  have hlhs : HasDerivAt (fun s ↦ fderiv ℝ g (q s, s) ej)
      (fderiv ℝ (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p ej) (q t, t) (qdot, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (q s, s)) t hfderiv_diff.hasFDerivAt hpath
  have hvel_eq : (fun q' : Fin n → ℝ ↦ inducedVel r q' qdot t i) =
      fun q' ↦ fderiv ℝ g (q', t) (qdot, 1) := by
    ext q'
    have hdiff : DifferentiableAt ℝ g (q', t) := hg.differentiable (by decide) (q', t)
    have hsnd : coordTimeDeriv r q' t i = fderiv ℝ g (q', t) (0, 1) :=
      deriv_slice_snd_eq g q' t hdiff
    simp only [inducedVel, Pi.add_apply, Matrix.mulVec, dotProduct, hsnd]
    rw [prod_vec_one_decomp qdot, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coordJac, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]
    rw [fderiv_slice_fst_apply g q' t hdiff (Pi.single k 1)]
    rfl
  rw [hvel_eq]
  have hvel_diff : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p (qdot, 1)) (q t, t) :=
    ((h1.differentiable (by decide)).clm_apply (differentiable_const (qdot, (1 : ℝ)))) (q t, t)
  rw [fderiv_slice_fst_apply (fun p ↦ fderiv ℝ g p (qdot, 1)) (q t) t hvel_diff (Pi.single j 1)]
  have hsymm : IsSymmSndFDerivAt ℝ g (q t, t) :=
    (hg.contDiffAt).isSymmSndFDerivAt (by simp)
  have hhd : HasFDerivAt (fun p ↦ fderiv ℝ g p) (fderiv ℝ (fderiv ℝ g) (q t, t)) (q t, t) :=
    (h1.differentiable (by decide) (q t, t)).hasFDerivAt
  have hclm1 : fderiv ℝ (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p ej) (q t, t) (qdot, 1) =
      fderiv ℝ (fderiv ℝ g) (q t, t) (qdot, 1) ej := by
    rw [(hhd.clm_apply (hasFDerivAt_const ej (q t, t))).fderiv]
    simp
  have hclm2 : fderiv ℝ (fun p : (Fin n → ℝ) × ℝ ↦ fderiv ℝ g p (qdot, 1)) (q t, t) ej =
      fderiv ℝ (fderiv ℝ g) (q t, t) ej (qdot, 1) := by
    rw [(hhd.clm_apply (hasFDerivAt_const (qdot, (1 : ℝ)) (q t, t))).fderiv]
    simp
  convert hlhs using 1
  rw [hclm1, hclm2, hsymm.eq]

end CoordinateMaps

section Property1AndMatrixRelation

variable {m n : ℕ}

/-- **Expansion `(deltaqj)` (`main.tex:546–554`)**:
When `d/dt (∂r / ∂q) = ∂ṙ / ∂q` along `q(t)`, the difference between `δṙ` and `d/dt (δr)` is
`δṙ - d/dt (δr) = (∂r / ∂q) *ᵥ (δq̇ - d/dt (δq))`. -/
theorem delta_vel_sub_deriv_disp_eq
    (jacR : ℝ → Matrix (Fin m) (Fin n) ℝ) (dVelDq : Matrix (Fin m) (Fin n) ℝ)
    (δq : ℝ → Fin n → ℝ) (dδq δqdot : Fin n → ℝ) (t : ℝ)
    (hjac : ∀ (i : Fin m) (j : Fin n),
      HasDerivAt (fun s ↦ jacR s i j) (dVelDq i j) t)
    (hδq : ∀ j : Fin n, HasDerivAt (fun s ↦ δq s j) (dδq j) t) :
    virtualVelVarCartesian dVelDq (jacR t) (δq t) δqdot -
        (fun i : Fin m ↦ deriv (fun s ↦ virtualDispCartesian (jacR s) (δq s) i) t) =
      jacR t *ᵥ (δqdot - dδq) := by
  have hprod (i : Fin m) : HasDerivAt (fun s ↦ virtualDispCartesian (jacR s) (δq s) i)
      ((dVelDq *ᵥ δq t + jacR t *ᵥ dδq) i) t := by
    simp only [virtualDispCartesian, Matrix.mulVec, dotProduct, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun j _ ↦ (hjac i j).mul (hδq j)
  ext i
  simp only [virtualVelVarCartesian, Pi.sub_apply, Pi.add_apply, (hprod i).deriv,
    Matrix.mulVec_sub]
  ring

/-- **Property 1 (`main.tex:533–555`)**:
Assuming the columns `∂r / ∂q_j` (`j = 1, …, n`) of the Jacobian `∂r / ∂q` are linearly
independent, the commutation property `δṙ = d/dt (δr)` holds if and only if
`δq̇_j = d/dt (δq_j)` for all `j = 1, …, n`. -/
theorem property1_commutation_iff_lagrangian
    (jacR : ℝ → Matrix (Fin m) (Fin n) ℝ) (dVelDq : Matrix (Fin m) (Fin n) ℝ)
    (δq : ℝ → Fin n → ℝ) (dδq δqdot : Fin n → ℝ) (t : ℝ)
    (hjac : ∀ (i : Fin m) (j : Fin n),
      HasDerivAt (fun s ↦ jacR s i j) (dVelDq i j) t)
    (hδq : ∀ j : Fin n, HasDerivAt (fun s ↦ δq s j) (dδq j) t)
    (hindep : LinearIndependent ℝ (fun j : Fin n ↦ (jacR t)ᵀ j)) :
    (virtualVelVarCartesian dVelDq (jacR t) (δq t) δqdot =
        fun i : Fin m ↦ deriv (fun s ↦ virtualDispCartesian (jacR s) (δq s) i) t) ↔
      ∀ j : Fin n, δqdot j = dδq j := by
  rw [← sub_eq_zero, delta_vel_sub_deriv_disp_eq jacR dVelDq δq dδq δqdot t hjac hδq]
  have hlin : (jacR t *ᵥ (δqdot - dδq) = 0) ↔ δqdot - dδq = 0 := by
    rw [Fintype.linearIndependent_iff] at hindep
    constructor
    · intro h
      ext j
      refine hindep (δqdot - dδq) ?_ j
      ext i
      have hi := congr_fun h i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      simpa [mul_comm] using hi
    · intro h
      rw [h, Matrix.mulVec_zero]
  rw [hlin]
  constructor
  · intro h j
    exact sub_eq_zero.mp (congr_fun h j)
  · intro h
    ext j
    exact sub_eq_zero.mpr (h j)

/-- **Matrix transformation `(womega)` (`main.tex:558–572`)**:
If `δṙ - d/dt (δr) = W *ᵥ δr` and `δq̇ - d/dt (δq) = Ω *ᵥ δq` for every generalized variation
`δq : Fin n → ℝ`, then `W * (∂r / ∂q) = (∂r / ∂q) * Ω`. -/
theorem noncomm_matrix_relation_womega
    (jacR : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (hrel : ∀ δq : Fin n → ℝ, W *ᵥ (jacR *ᵥ δq) = jacR *ᵥ (Ω *ᵥ δq)) :
    W * jacR = jacR * Ω := by
  ext i j
  have hj := congr_fun (hrel (Pi.single j 1)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hj

end Property1AndMatrixRelation

section LagrangianEquations

variable {κ m n : ℕ}

/-- `j`-th Lagrangian component `v^{(j)} = v · (∂r / ∂q_j)` (`main.tex:489–490`). -/
def lagrangianComponent (jacR : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) (j : Fin n) : ℝ :=
  dotProduct v (jacRᵀ j)

@[simp]
theorem lagrangianComponent_apply (jacR : Matrix (Fin m) (Fin n) ℝ) (v : Fin m → ℝ) (j : Fin n) :
    lagrangianComponent jacR v j = dotProduct v (jacRᵀ j) := by
  unfold lagrangianComponent
  rfl

/-- Coefficient `α_{ν,j} = A_ν · (∂r / ∂q_j)` (`(alphabetagamma)`, `main.tex:509`). -/
def alphaCoeff (A : Matrix (Fin κ) (Fin m) ℝ) (jacR : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin κ) (Fin n) ℝ :=
  A * jacR

@[simp]
theorem alphaCoeff_apply (A : Matrix (Fin κ) (Fin m) ℝ) (jacR : Matrix (Fin m) (Fin n) ℝ) :
    alphaCoeff A jacR = A * jacR := by
  unfold alphaCoeff
  rfl

/-- Coefficient `β_{ν,j} = B_ν · (∂r / ∂q_j) + C_ν · (∂ṙ / ∂q_j)` (`(alphabetagamma)`,
`main.tex:510`). -/
def betaCoeff (B C : Matrix (Fin κ) (Fin m) ℝ) (jacR dVelDq : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin κ) (Fin n) ℝ :=
  B * jacR + C * dVelDq

@[simp]
theorem betaCoeff_apply (B C : Matrix (Fin κ) (Fin m) ℝ) (jacR dVelDq : Matrix (Fin m) (Fin n) ℝ) :
    betaCoeff B C jacR dVelDq = B * jacR + C * dVelDq := by
  unfold betaCoeff
  rfl

/-- Coefficient `γ_{ν,j} = C_ν · (∂r / ∂q_j)` (`(alphabetagamma)`, `main.tex:511`). -/
def gammaCoeff (C : Matrix (Fin κ) (Fin m) ℝ) (jacR : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin κ) (Fin n) ℝ :=
  C * jacR

@[simp]
theorem gammaCoeff_apply (C : Matrix (Fin κ) (Fin m) ℝ) (jacR : Matrix (Fin m) (Fin n) ℝ) :
    gammaCoeff C jacR = C * jacR := by
  unfold gammaCoeff
  rfl

/-- **Full row rank of `α = A * (∂r / ∂q)` (`main.tex:529`)**:
When `n = m` and `∂r / ∂q` is invertible (`IsUnit (Matrix.det jacR)`), linear independence of the
rows of `A` implies linear independence of the rows of `α = A * (∂r / ∂q)`. -/
theorem alpha_full_rank_of_invertible_jac
    (A : Matrix (Fin κ) (Fin m) ℝ) (jacR : Matrix (Fin m) (Fin m) ℝ)
    (hjac : IsUnit (Matrix.det jacR))
    (hA : LinearIndependent ℝ (fun ν : Fin κ ↦ A ν)) :
    LinearIndependent ℝ (fun ν : Fin κ ↦ alphaCoeff A jacR ν) := by
  rw [Fintype.linearIndependent_iff] at hA ⊢
  intro g hg
  apply hA g
  let row : Matrix (Fin 1) (Fin m) ℝ := Matrix.of (fun (_ : Fin 1) ↦ ∑ ν : Fin κ, g ν • A ν)
  have hmul : row * jacR = 0 := by
    ext _ j
    have hj := congr_fun hg j
    simp only [row, alphaCoeff, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.zero_apply] at hj ⊢
    rw [← hj]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hzero : row = 0 := by
    calc
      row = row * 1 := (Matrix.mul_one row).symm
      _ = row * (jacR * jacR⁻¹) := by rw [Matrix.mul_nonsing_inv jacR hjac]
      _ = (row * jacR) * jacR⁻¹ := (Matrix.mul_assoc row jacR jacR⁻¹).symm
      _ = (0 : Matrix (Fin 1) (Fin m) ℝ) * jacR⁻¹ := by rw [hmul]
      _ = 0 := Matrix.zero_mul _
  exact congr_fun hzero 0

/-- **Case `(A)` in Lagrangian coordinates (`main.tex:523–529`, `(eq1lagr)`)**:
Projecting `(eq1)` (`Q̇ - F = ∑ ν, λ_ν • A_ν`) onto `∂r / ∂q_j` yields
`𝒟^{(q_j)} ℒ - F^{(j)}_{NP} = ∑ ν, λ_ν * α_{ν,j}`. -/
theorem caseA_lagrangian_equations
    (A : Matrix (Fin κ) (Fin m) ℝ) (jacR : Matrix (Fin m) (Fin n) ℝ)
    (Qdot F : Fin m → ℝ) (dL_j Fnp_j : Fin n → ℝ) (l : Fin κ → ℝ)
    (hEL : ∀ j : Fin n, lagrangianComponent jacR (Qdot - F) j = dL_j j - Fnp_j j)
    (heq1 : Qdot = F + ∑ ν : Fin κ, l ν • A ν) (j : Fin n) :
    dL_j j - Fnp_j j = ∑ ν : Fin κ, l ν * alphaCoeff A jacR ν j := by
  rw [← hEL j, lagrangianComponent, heq1, add_sub_cancel_left, sum_dotProduct]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [alphaCoeff, Matrix.mul_apply, dotProduct, Matrix.transpose_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Cancellation identity (`main.tex:609–613`)**:
Because `d/dt (∂r / ∂q_j) = ∂ṙ / ∂q_j`, the extra `C_ν · (∂ṙ / ∂q_j)` term in `β_{ν,j}` cancels
against `C_ν · d/dt (∂r / ∂q_j)` in `d/dt (γ_{ν,j})`, giving
`β_{ν,j} - d/dt (γ_{ν,j}) = (B_ν - Cdot_ν) · (∂r / ∂q_j)`. -/
theorem beta_sub_deriv_gamma_cancellation
    (B : Matrix (Fin κ) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin κ) (Fin m) ℝ) (Cdot : Matrix (Fin κ) (Fin m) ℝ)
    (jacR : ℝ → Matrix (Fin m) (Fin n) ℝ) (dVelDq : Matrix (Fin m) (Fin n) ℝ) (t : ℝ)
    (hC : ∀ (ν : Fin κ) (i : Fin m), HasDerivAt (fun s ↦ C s ν i) (Cdot ν i) t)
    (hjac : ∀ (i : Fin m) (j : Fin n), HasDerivAt (fun s ↦ jacR s i j) (dVelDq i j) t)
    (ν : Fin κ) (j : Fin n) :
    betaCoeff B (C t) (jacR t) dVelDq ν j -
        deriv (fun s ↦ gammaCoeff (C s) (jacR s) ν j) t =
      dotProduct (B ν - Cdot ν) ((jacR t)ᵀ j) := by
  have hγ : HasDerivAt (fun s ↦ gammaCoeff (C s) (jacR s) ν j)
      (∑ i : Fin m, (Cdot ν i * jacR t i j + C t ν i * dVelDq i j)) t := by
    simp only [gammaCoeff, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun i _ ↦ (hC ν i).mul (hjac i j)
  rw [hγ.deriv]
  simp only [betaCoeff, Matrix.add_apply, Matrix.mul_apply, dotProduct, Pi.sub_apply,
    Matrix.transpose_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Case `(B)` in Lagrangian coordinates (`main.tex:575–607`, `(eq2lagr)` and `(yj)`)**:
Projecting `(eq2)` onto `∂r / ∂q_j` with `W * (∂r / ∂q) = (∂r / ∂q) * Ω` and
`y_j = y₁ · (∂r / ∂q_j)` yields `(eq2lagr)`. -/
theorem caseB_lagrangian_equations
    (B : Matrix (Fin κ) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin κ) (Fin m) ℝ) (Cdot : Matrix (Fin κ) (Fin m) ℝ)
    (jacR : ℝ → Matrix (Fin m) (Fin n) ℝ) (dVelDq : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (Qdot F y₁ : Fin m → ℝ) (dL_j Fnp_j : Fin n → ℝ)
    (μ μdot : Fin κ → ℝ) (t : ℝ)
    (hC : ∀ (ν : Fin κ) (i : Fin m), HasDerivAt (fun s ↦ C s ν i) (Cdot ν i) t)
    (hjac : ∀ (i : Fin m) (j : Fin n), HasDerivAt (fun s ↦ jacR s i j) (dVelDq i j) t)
    (hwomega : W * jacR t = jacR t * Ω)
    (hEL : ∀ j : Fin n, lagrangianComponent (jacR t) (Qdot - F) j = dL_j j - Fnp_j j)
    (heq2 : Qdot - F =
      (∑ ν : Fin κ, μ ν • (B ν - Cdot ν + Wᵀ *ᵥ C t ν)) -
        (∑ ν : Fin κ, μdot ν • C t ν) + y₁)
    (j : Fin n) :
    dL_j j - Fnp_j j =
      (∑ ν : Fin κ,
        μ ν * (betaCoeff B (C t) (jacR t) dVelDq ν j -
          deriv (fun s ↦ gammaCoeff (C s) (jacR s) ν j) t +
          ∑ h : Fin n, gammaCoeff (C t) (jacR t) ν h * Ω h j)) -
      (∑ ν : Fin κ, μdot ν * gammaCoeff (C t) (jacR t) ν j) +
      lagrangianComponent (jacR t) y₁ j := by
  rw [← hEL j, lagrangianComponent, heq2, add_dotProduct, sub_dotProduct, sum_dotProduct,
    sum_dotProduct]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      congr 1
      rw [add_dotProduct, ← beta_sub_deriv_gamma_cancellation B C Cdot jacR dVelDq t hC hjac ν j]
      congr 1
      have hW_entry : dotProduct (Wᵀ *ᵥ C t ν) ((jacR t)ᵀ j) =
          ∑ h : Fin n, gammaCoeff (C t) (jacR t) ν h * Ω h j := by
        have h1 : dotProduct (Wᵀ *ᵥ C t ν) ((jacR t)ᵀ j) =
            ((C t) * (W * jacR t)) ν j := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, hwomega, ← Matrix.mul_assoc]
        rfl
      exact hW_entry
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      rfl

/-- **Elimination of `y_j` when `α_{ν,j} = γ_{ν,j}` (`main.tex:632–641`)**:
When `α_{ν,j}(s) = γ_{ν,j}(s)` and `∑ j, α_{ν,j}(s) * δq_j(s) = 0` identically in `s`, choosing
`y_j = 0` satisfies `∑ j, y_j * δq_j(t) = d/dt (∑ ν, ∑ j, μ_ν(s) * γ_{ν,j}(s) * δq_j(s))`. -/
theorem caseB_lagrangian_y_zero_of_alpha_eq_gamma
    (α γ : ℝ → Matrix (Fin κ) (Fin n) ℝ) (μ : ℝ → Fin κ → ℝ) (δq : ℝ → Fin n → ℝ)
    (hαγ : ∀ s, α s = γ s)
    (hdelta1 : ∀ s ν, ∑ j : Fin n, α s ν j * δq s j = 0) (t : ℝ) :
    (∑ j : Fin n, (0 : ℝ) * δq t j) =
      deriv (fun s ↦ ∑ ν : Fin κ, ∑ j : Fin n, μ s ν * γ s ν j * δq s j) t := by
  have hzero : (fun s ↦ ∑ ν : Fin κ, ∑ j : Fin n, μ s ν * γ s ν j * δq s j) = fun _ ↦ 0 := by
    ext s
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    have hν : ∑ j : Fin n, μ s ν * (α s ν j * δq s j) = 0 := by
      rw [← Finset.mul_sum, hdelta1 s ν, mul_zero]
    simpa [hαγ s, mul_assoc] using hν
  simp [hzero]

end LagrangianEquations

end Papers.arxiv_2405_13029
