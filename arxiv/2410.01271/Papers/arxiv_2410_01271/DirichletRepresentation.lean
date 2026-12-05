module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2410_01271.HypergeometricGreen
public import Papers.arxiv_2410_01271.MobiusTransformations
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity

import Papers.arxiv_2410_01271.MobiusCovariance
import Papers.arxiv_2410_01271.OriginRepresentation

/-!
# General Dirichlet Representation Formula for the $T_\alpha$-Laplacian

This module formalizes under standard Lean axioms the two-point Green kernel $G_\alpha(x, y)$,
scalar and vector-valued $T_\alpha$-Poisson and $T_\alpha$-Green potentials $P_\alpha[\phi]$ and
$G_\alpha[\psi]$, the scalar and vector-valued Dirichlet representation theorems on the unit ball
$\mathbb{B}^n$ ($n \ge 3$, $\alpha > -1$), a counterexample certifying the conformal-weight erratum
in the printed formula for $G_\alpha(x, y)$, and a non-vacuity witness from M. Mateljević,
N. Mutavdžić, and B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher dimensions"*
(`arXiv:2410.01271v1`).

## Main declarations

* `Papers.arxiv_2410_01271.tAlphaGreenKernel`: two-point $T_\alpha$ Green kernel
  $G_\alpha(x, y) = [x, y]^{-(n - 2 - \alpha)} G_\alpha(\varphi_x(y))$, with
  `tAlphaGreenKernel_zero_left` certifying $G_\alpha(0, y) = G_\alpha(y)$.
* `Papers.arxiv_2410_01271.tAlphaDirichletPoisson`,
  `Papers.arxiv_2410_01271.tAlphaVecDirichletPoisson`,
  `Papers.arxiv_2410_01271.tAlphaGreenIntegral`,
  `Papers.arxiv_2410_01271.tAlphaVecGreenIntegral`: scalar and vector-valued $T_\alpha$-Poisson
  and $T_\alpha$-Green potentials.
* `Papers.arxiv_2410_01271.tAlpha_dirichlet_representation_scalar`: scalar Dirichlet
  representation formula $u(x) = P_\alpha[u](x) + G_\alpha[T_\alpha u](x)$ on $\mathbb{B}^n$.
* `Papers.arxiv_2410_01271.tAlpha_dirichlet_representation`: vector-valued Dirichlet
  representation theorem $u(x) = P_\alpha[\phi](x) + G_\alpha[\psi](x)$ on $\mathbb{B}^n$.
* `Papers.arxiv_2410_01271.printed_tAlphaGreenKernel_counterexample`: counterexample certifying
  that the printed factor $|\varphi_x'(y)|^{(n - 2 - \alpha)/2}$ differs from
  $[x, y]^{-(n - 2 - \alpha)}$ by $(1 - \|x\|^2)^{(n - 2 - \alpha)/2} \neq 1$.
* `Papers.arxiv_2410_01271.tAlpha_dirichlet_representation_witness`: non-degenerate inhabitation
  of all hypotheses of `tAlpha_dirichlet_representation`.

## Source correspondence

* Two-point Green kernel (`main.tex` line 796): `tAlphaGreenKernel`, `tAlphaGreenKernel_zero_left`.
* Scalar general representation (`\label{DirRes}`, `main.tex` lines 790–794):
  `tAlpha_dirichlet_representation_scalar`.
* Potential operators and vector-valued Dirichlet representation (`\label{DirOpsti}`,
  `\label{RepHyp}`, `main.tex` lines 826–851): `tAlphaDirichletPoisson`,
  `tAlphaVecDirichletPoisson`, `tAlphaGreenIntegral`, `tAlphaVecGreenIntegral`,
  `tAlpha_dirichlet_representation`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Two-Point $T_\alpha$ Green Kernel and Potential Operators -/

section Definitions

/-- Two-point $T_\alpha$ Green kernel on $\mathbb{B}^n$:
$G_\alpha(x, y) = [x, y]^{-(n - 2 - \alpha)} G_\alpha(\varphi_x(y))$. -/
def tAlphaGreenKernel (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  mobiusBracket x y ^ (-((n : ℝ) - 2 - α)) * tAlphaFundSol n α (mobiusMap x y)

/-- Definitional unfolding of `tAlphaGreenKernel` as a function of the second variable. -/
theorem tAlphaGreenKernel_def (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaGreenKernel n α x = fun y ↦
      mobiusBracket x y ^ (-((n : ℝ) - 2 - α)) * tAlphaFundSol n α (mobiusMap x y) := by
  ext y; rw [tAlphaGreenKernel]

/-- Pointwise evaluation of `tAlphaGreenKernel`. -/
@[simp] theorem tAlphaGreenKernel_apply (n : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    tAlphaGreenKernel n α x y =
      mobiusBracket x y ^ (-((n : ℝ) - 2 - α)) * tAlphaFundSol n α (mobiusMap x y) := by
  rw [tAlphaGreenKernel]

/-- At the origin $x = 0$, the two-point Green kernel reduces to the radial fundamental solution:
$G_\alpha(0, y) = G_\alpha(y)$. -/
theorem tAlphaGreenKernel_zero_left (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    tAlphaGreenKernel n α 0 y = tAlphaFundSol n α y := by
  simp [tAlphaGreenKernel_apply, tAlphaFundSol_apply]

/-- Scalar $T_\alpha$-Poisson potential on $\mathbb{B}^n$:
$$P_\alpha[\phi](x) = c_{\alpha, n} \int_{\mathbb{S}^{n-1}}
  \phi(\zeta) \frac{(1 - \|x\|^2)^{1 + \alpha}}{\|x - \zeta\|^{n + \alpha}}\,d\sigma(\zeta).$$ -/
def tAlphaDirichletPoisson (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tAlphaPoissonConst n α *
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      φ ζ.1 * ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `tAlphaDirichletPoisson` as a function. -/
theorem tAlphaDirichletPoisson_def (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    tAlphaDirichletPoisson n α φ = fun x ↦
      tAlphaPoissonConst n α *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          φ ζ.1 * ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  ext x; rw [tAlphaDirichletPoisson]

/-- Pointwise evaluation of `tAlphaDirichletPoisson`. -/
@[simp] theorem tAlphaDirichletPoisson_apply (n : ℕ) (α : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaDirichletPoisson n α φ x =
      tAlphaPoissonConst n α *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          φ ζ.1 * ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [tAlphaDirichletPoisson]

/-- Vector-valued $T_\alpha$-Poisson potential on $\mathbb{B}^n$:
$$P_\alpha[\phi](x) = c_{\alpha, n} \int_{\mathbb{S}^{n-1}}
  \frac{(1 - \|x\|^2)^{1 + \alpha}}{\|x - \zeta\|^{n + \alpha}}\,\phi(\zeta)\,d\sigma(\zeta).$$ -/
def tAlphaVecDirichletPoisson (n m : ℕ) (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  tAlphaPoissonConst n α •
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) • φ ζ.1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `tAlphaVecDirichletPoisson` as a function. -/
theorem tAlphaVecDirichletPoisson_def (n m : ℕ) (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    tAlphaVecDirichletPoisson n m α φ = fun x ↦
      tAlphaPoissonConst n α •
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) • φ ζ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  ext x; rw [tAlphaVecDirichletPoisson]

/-- Pointwise evaluation of `tAlphaVecDirichletPoisson`. -/
@[simp] theorem tAlphaVecDirichletPoisson_apply (n m : ℕ) (α : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaVecDirichletPoisson n m α φ x =
      tAlphaPoissonConst n α •
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) • φ ζ.1
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [tAlphaVecDirichletPoisson]

/-- Scalar $T_\alpha$-Green potential on $\mathbb{B}^n$:
$$G_\alpha[\psi](x) = \int_{\mathbb{B}^n}
  \psi(y)\,G_\alpha(x, y)\,(1 - \|y\|^2)^{-\alpha - 1}\,dy.$$ -/
def tAlphaGreenIntegral (n : ℕ) (α : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    ψ y * tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1)

/-- Definitional unfolding of `tAlphaGreenIntegral` as a function. -/
theorem tAlphaGreenIntegral_def (n : ℕ) (α : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    tAlphaGreenIntegral n α ψ = fun x ↦
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ψ y * tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1) := by
  ext x; rw [tAlphaGreenIntegral]

/-- Pointwise evaluation of `tAlphaGreenIntegral`. -/
@[simp] theorem tAlphaGreenIntegral_apply (n : ℕ) (α : ℝ) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaGreenIntegral n α ψ x =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ψ y * tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1) := by
  rw [tAlphaGreenIntegral]

/-- Vector-valued $T_\alpha$-Green potential on $\mathbb{B}^n$:
$$G_\alpha[\psi](x) = \int_{\mathbb{B}^n}
  G_\alpha(x, y)\,(1 - \|y\|^2)^{-\alpha - 1}\,\psi(y)\,dy.$$ -/
def tAlphaVecGreenIntegral (n m : ℕ) (α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    (tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1)) • ψ y

/-- Definitional unfolding of `tAlphaVecGreenIntegral` as a function. -/
theorem tAlphaVecGreenIntegral_def (n m : ℕ) (α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    tAlphaVecGreenIntegral n m α ψ = fun x ↦
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1)) • ψ y := by
  ext x; rw [tAlphaVecGreenIntegral]

/-- Pointwise evaluation of `tAlphaVecGreenIntegral`. -/
@[simp] theorem tAlphaVecGreenIntegral_apply (n m : ℕ) (α : ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaVecGreenIntegral n m α ψ x =
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1)) • ψ y := by
  rw [tAlphaVecGreenIntegral]

end Definitions

/-! ### 2. Pullback Regularity, Integrability, and Scalar Representation -/

section ScalarRepresentation

private lemma continuousOn_mobiusBracket_rpow_closedBall {n : ℕ} (p : ℝ)
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    ContinuousOn (fun y : Euc n ↦ mobiusBracket x y ^ p) (closedBall 0 1) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hbr : ContinuousOn (mobiusBracket x) (closedBall 0 1) := by
    rw [show mobiusBracket x = fun y ↦ Real.sqrt (mobiusBracketSq x y) from
      funext fun y ↦ mobiusBracket_def x y]
    exact (contDiff_mobiusBracketSq (k := 0) x).continuous.sqrt.continuousOn
  exact hbr.rpow_const fun y hy ↦
    Or.inl (mobiusBracket_pos_of_lt_of_le hx' (mem_closedBall_zero_iff.mp hy)).ne'

private lemma contDiffOn_mobiusBracketPullback_ball {n : ℕ} (p : ℝ)
    {u : Euc n → ℝ} (hu_cd : ContDiffOn ℝ 2 u (ball 0 1))
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    ContDiffOn ℝ 2 (fun y : Euc n ↦ mobiusBracket x y ^ p * u (mobiusMap x y)) (ball 0 1) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  intro y hy
  have hB : mobiusBracketSq x y ≠ 0 :=
    (mobiusBracketSq_pos_of_lt_of_le hx' (mem_ball_zero_iff.mp hy).le).ne'
  have hu_at : ContDiffAt ℝ 2 u (mobiusMap x y) :=
    hu_cd.contDiffAt (isOpen_ball.mem_nhds (mapsTo_ball_mobiusMap hx hy))
  exact (contDiffAt_mobiusBracketPullback p hB hu_at).contDiffWithinAt

private lemma continuousOn_mobiusBracketPullback_closedBall {n : ℕ} (p : ℝ)
    {u : Euc n → ℝ} (hu_cont : ContinuousOn u (closedBall 0 1))
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    ContinuousOn (fun y : Euc n ↦ mobiusBracket x y ^ p * u (mobiusMap x y)) (closedBall 0 1) :=
  (continuousOn_mobiusBracket_rpow_closedBall p hx).mul
    (hu_cont.comp (continuousOn_mobiusMap_closedBall hx) (mapsTo_closedBall_mobiusMap hx))

private lemma tAlphaOp_mobiusBracketPullback_ball {n : ℕ} (α : ℝ)
    {u : Euc n → ℝ} (hu_cd : ContDiffOn ℝ 2 u (ball 0 1))
    {x y : Euc n} (hx : x ∈ ball (0 : Euc n) 1) (hy : y ∈ ball (0 : Euc n) 1) :
    tAlphaOp α (fun w ↦ mobiusBracket x w ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap x w)) y =
      ((1 - ‖x‖ ^ 2) / mobiusBracket x y ^ ((n : ℝ) - α)) * tAlphaOp α u (mobiusMap x y) := by
  have hu_at : ContDiffAt ℝ 2 u (mobiusMap x y) :=
    hu_cd.contDiffAt (isOpen_ball.mem_nhds (mapsTo_ball_mobiusMap hx hy))
  rw [tAlphaOp_apply, tAlphaOp_apply, radialDeriv_apply, radialDeriv_apply]
  exact tAlpha_mobiusBracketPullback_ball α hx hy hu_at

private lemma integrableOn_tAlphaOp_mobiusBracketPullback {n : ℕ} (α : ℝ)
    {u : Euc n → ℝ} (hu_cd : ContDiffOn ℝ 2 u (ball 0 1))
    (hTu_int : IntegrableOn (tAlphaOp α u) (ball 0 1) volume)
    {x : Euc n} (hx : x ∈ ball (0 : Euc n) 1) :
    IntegrableOn
      (tAlphaOp α (fun w ↦ mobiusBracket x w ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap x w)))
      (ball (0 : Euc n) 1) volume := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hpull : IntegrableOn
      (fun y : Euc n ↦ ((1 - ‖x‖ ^ 2) / mobiusBracketSq x y) ^ n * tAlphaOp α u (mobiusMap x y))
      (ball (0 : Euc n) 1) volume :=
    (integrableOn_ball_comp_mobiusMap_iff hx).mpr hTu_int
  let ratio : Euc n → ℝ := fun y ↦
    ((1 - ‖x‖ ^ 2) / mobiusBracket x y ^ ((n : ℝ) - α)) *
      (mobiusBracketSq x y / (1 - ‖x‖ ^ 2)) ^ n
  have hratio_cont : ContinuousOn ratio (closedBall 0 1) := by
    have hbr_pow : ContinuousOn (fun y : Euc n ↦ mobiusBracket x y ^ ((n : ℝ) - α))
        (closedBall 0 1) := continuousOn_mobiusBracket_rpow_closedBall _ hx
    have hden_ne : ∀ y ∈ closedBall (0 : Euc n) 1, mobiusBracket x y ^ ((n : ℝ) - α) ≠ 0 :=
      fun y hy ↦ (Real.rpow_pos_of_pos
        (mobiusBracket_pos_of_lt_of_le hx' (mem_closedBall_zero_iff.mp hy)) _).ne'
    have h1 : ContinuousOn (fun y : Euc n ↦ (1 - ‖x‖ ^ 2) / mobiusBracket x y ^ ((n : ℝ) - α))
        (closedBall 0 1) := continuousOn_const.div hbr_pow hden_ne
    have h2 : ContinuousOn (fun y : Euc n ↦ (mobiusBracketSq x y / (1 - ‖x‖ ^ 2)) ^ n)
        (closedBall 0 1) :=
      (((contDiff_mobiusBracketSq (k := 0) x).continuous.div_const
        (1 - ‖x‖ ^ 2)).pow n).continuousOn
    exact h1.mul h2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc n) 1).exists_bound_of_continuousOn hratio_cont
  have hratio_meas : AEStronglyMeasurable ratio (volume.restrict (ball (0 : Euc n) 1)) :=
    (hratio_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hprod : IntegrableOn
      (fun y : Euc n ↦
        ratio y * (((1 - ‖x‖ ^ 2) / mobiusBracketSq x y) ^ n * tAlphaOp α u (mobiusMap x y)))
      (ball (0 : Euc n) 1) volume := by
    refine hpull.bdd_mul (c := C) hratio_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hC y (ball_subset_closedBall hy)
  refine hprod.congr_fun (fun y hy ↦ ?_) measurableSet_ball
  have hB : mobiusBracketSq x y ≠ 0 :=
    (mobiusBracketSq_pos_of_lt_of_le hx' (mem_ball_zero_iff.mp hy).le).ne'
  rw [tAlphaOp_mobiusBracketPullback_ball α hu_cd hx hy]
  dsimp only [ratio]
  have hcancel : (mobiusBracketSq x y / (1 - ‖x‖ ^ 2)) ^ n *
      ((1 - ‖x‖ ^ 2) / mobiusBracketSq x y) ^ n = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ h1x.ne', div_self hB, one_pow]
  calc
    ((1 - ‖x‖ ^ 2) / mobiusBracket x y ^ ((n : ℝ) - α)) *
        (mobiusBracketSq x y / (1 - ‖x‖ ^ 2)) ^ n *
        (((1 - ‖x‖ ^ 2) / mobiusBracketSq x y) ^ n * tAlphaOp α u (mobiusMap x y))
      = ((1 - ‖x‖ ^ 2) / mobiusBracket x y ^ ((n : ℝ) - α)) *
          ((mobiusBracketSq x y / (1 - ‖x‖ ^ 2)) ^ n *
            ((1 - ‖x‖ ^ 2) / mobiusBracketSq x y) ^ n) * tAlphaOp α u (mobiusMap x y) := by ring
    _ = ((1 - ‖x‖ ^ 2) / mobiusBracket x y ^ ((n : ℝ) - α)) * tAlphaOp α u (mobiusMap x y) := by
      rw [hcancel, mul_one]

/-- Integrability of the two-point Green integrand
$y \mapsto T_\alpha u(y)\,G_\alpha(x, y)\,(1 - \|y\|^2)^{-\alpha - 1}$ on $\mathbb{B}^n$ for
$n \ge 3$, $\alpha > -1$, $u \in C^2(\mathbb{B}^n)$ with $T_\alpha u \in L^1(\mathbb{B}^n)$, and
$x \in \mathbb{B}^n$. -/
theorem integrableOn_tAlphaGreenKernel_mul_tAlphaOp {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u (ball 0 1))
    (hTu_int : IntegrableOn (tAlphaOp α u) (ball 0 1) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        tAlphaOp α u y * tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1))
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let v : Euc n → ℝ := fun y ↦ mobiusBracket x y ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap x y)
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) :=
    contDiffOn_mobiusBracketPullback_ball _ hu_cd hx
  have hv_int : IntegrableOn (tAlphaOp α v) (ball 0 1) volume :=
    integrableOn_tAlphaOp_mobiusBracketPullback α hu_cd hTu_int hx
  have h0_int := integrableOn_tAlphaFundSol_weighted_mul hn hα hv_cd hv_int
  have hpull := (integrableOn_ball_comp_mobiusMap_iff hx).mpr h0_int
  refine hpull.congr_fun (fun z hz ↦ ?_) measurableSet_ball
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφz : mobiusMap x z ∈ ball (0 : Euc n) 1 := mapsTo_ball_mobiusMap hx hz
  have hTv : tAlphaOp α v (mobiusMap x z) =
      ((1 - ‖x‖ ^ 2) / mobiusBracket x (mobiusMap x z) ^ ((n : ℝ) - α)) * tAlphaOp α u z := by
    rw [tAlphaOp_mobiusBracketPullback_ball α hu_cd hx hφz, mobiusMap_involutive hx' hz'.le]
  have hw := mobius_greenWeight_identity α hx hz
  dsimp only
  rw [hTv, tAlphaGreenKernel_apply]
  calc
    ((1 - ‖x‖ ^ 2) / mobiusBracketSq x z) ^ n *
        (((1 - ‖x‖ ^ 2) / mobiusBracket x (mobiusMap x z) ^ ((n : ℝ) - α)) * tAlphaOp α u z *
          tAlphaFundSol n α (mobiusMap x z) * (1 - ‖mobiusMap x z‖ ^ 2) ^ (-α - 1))
      = tAlphaOp α u z * tAlphaFundSol n α (mobiusMap x z) *
          (((1 - ‖x‖ ^ 2) / mobiusBracket x (mobiusMap x z) ^ ((n : ℝ) - α)) *
            (1 - ‖mobiusMap x z‖ ^ 2) ^ (-α - 1) * ((1 - ‖x‖ ^ 2) / mobiusBracketSq x z) ^ n) := by
          ring
    _ = tAlphaOp α u z * tAlphaFundSol n α (mobiusMap x z) *
          (mobiusBracket x z ^ (-((n : ℝ) - 2 - α)) * (1 - ‖z‖ ^ 2) ^ (-α - 1)) := by rw [hw]
    _ = tAlphaOp α u z *
          (mobiusBracket x z ^ (-((n : ℝ) - 2 - α)) * tAlphaFundSol n α (mobiusMap x z)) *
          (1 - ‖z‖ ^ 2) ^ (-α - 1) := by ring

/-- **Scalar Dirichlet Representation Formula for $T_\alpha$**: for $n \ge 3$, $\alpha > -1$,
$u \in C^2(\mathbb{B}^n) \cap C(\overline{\mathbb{B}^n})$ with $T_\alpha u \in L^1(\mathbb{B}^n)$,
and every $x \in \mathbb{B}^n$,
$$u(x) = P_\alpha[u](x) + G_\alpha[T_\alpha u](x).$$ -/
theorem tAlpha_dirichlet_representation_scalar {n : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (ball 0 1))
    (hu_cont : ContinuousOn u (closedBall 0 1))
    (hTu_int : IntegrableOn (tAlphaOp α u) (ball 0 1) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u x = tAlphaDirichletPoisson n α u x + tAlphaGreenIntegral n α (tAlphaOp α u) x := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let v : Euc n → ℝ := fun y ↦ mobiusBracket x y ^ (-((n : ℝ) - 2 - α)) * u (mobiusMap x y)
  have hv0 : v 0 = u x := by simp [v]
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) :=
    contDiffOn_mobiusBracketPullback_ball _ hu_cd hx
  have hv_cont : ContinuousOn v (closedBall 0 1) :=
    continuousOn_mobiusBracketPullback_closedBall _ hu_cont hx
  have hv_int : IntegrableOn (tAlphaOp α v) (ball 0 1) volume :=
    integrableOn_tAlphaOp_mobiusBracketPullback α hu_cd hTu_int hx
  have h0 := tAlpha_origin_representation hn hα hv_cd hv_cont hv_int
  have hP : tAlphaPoissonConst n α *
        (∫ ζ : sphere (0 : Euc n) 1, v ζ.1 ∂(volume : Measure (Euc n)).toSphere) =
      tAlphaDirichletPoisson n α u x := by
    rw [tAlphaDirichletPoisson_apply]
    congr 1
    dsimp only [v]
    rw [integral_sphere_mobiusPullback (by omega : 1 ≤ n) α hx u]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    ring
  have hG : (∫ y in ball (0 : Euc n) 1,
        tAlphaOp α v y * tAlphaFundSol n α y * (1 - ‖y‖ ^ 2) ^ (-α - 1)) =
      tAlphaGreenIntegral n α (tAlphaOp α u) x := by
    rw [setIntegral_ball_comp_mobiusMap hx
      (fun y ↦ tAlphaOp α v y * tAlphaFundSol n α y * (1 - ‖y‖ ^ 2) ^ (-α - 1)),
      tAlphaGreenIntegral_apply]
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hφz : mobiusMap x z ∈ ball (0 : Euc n) 1 := mapsTo_ball_mobiusMap hx hz
    have hTv : tAlphaOp α v (mobiusMap x z) =
        ((1 - ‖x‖ ^ 2) / mobiusBracket x (mobiusMap x z) ^ ((n : ℝ) - α)) * tAlphaOp α u z := by
      rw [tAlphaOp_mobiusBracketPullback_ball α hu_cd hx hφz, mobiusMap_involutive hx' hz'.le]
    have hw := mobius_greenWeight_identity α hx hz
    rw [hTv, tAlphaGreenKernel_apply]
    calc
      ((1 - ‖x‖ ^ 2) / mobiusBracketSq x z) ^ n *
          (((1 - ‖x‖ ^ 2) / mobiusBracket x (mobiusMap x z) ^ ((n : ℝ) - α)) * tAlphaOp α u z *
            tAlphaFundSol n α (mobiusMap x z) * (1 - ‖mobiusMap x z‖ ^ 2) ^ (-α - 1))
        = tAlphaOp α u z * tAlphaFundSol n α (mobiusMap x z) *
            (((1 - ‖x‖ ^ 2) / mobiusBracket x (mobiusMap x z) ^ ((n : ℝ) - α)) *
              (1 - ‖mobiusMap x z‖ ^ 2) ^ (-α - 1) *
              ((1 - ‖x‖ ^ 2) / mobiusBracketSq x z) ^ n) := by ring
      _ = tAlphaOp α u z * tAlphaFundSol n α (mobiusMap x z) *
            (mobiusBracket x z ^ (-((n : ℝ) - 2 - α)) * (1 - ‖z‖ ^ 2) ^ (-α - 1)) := by rw [hw]
      _ = tAlphaOp α u z *
            (mobiusBracket x z ^ (-((n : ℝ) - 2 - α)) * tAlphaFundSol n α (mobiusMap x z)) *
            (1 - ‖z‖ ^ 2) ^ (-α - 1) := by ring
  rw [hv0, hP, hG] at h0
  exact h0

end ScalarRepresentation

/-! ### 3. Vector-Valued Dirichlet Representation Theorem -/

section VectorRepresentation

private lemma integrable_toSphere_of_continuous {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : Euc n) 1 → F} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ζ ↦ hC ζ (mem_univ ζ))

private lemma integrableOn_euclideanSpace_of_coord {n m : ℕ} {s : Set (Euc n)}
    {F : Euc n → Euc m} (hF : ∀ i : Fin m, IntegrableOn (fun y ↦ F y i) s volume) :
    IntegrableOn F s volume := by
  have hsum : F = fun y ↦ ∑ i : Fin m, F y i • EuclideanSpace.single i (1 : ℝ) := by
    ext y j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  suffices ∀ t : Finset (Fin m),
      IntegrableOn (fun y ↦ ∑ i ∈ t, F y i • EuclideanSpace.single i (1 : ℝ)) s volume from
    this Finset.univ
  intro t
  refine Finset.induction_on t ?_ ?_
  · simp
  · intro a t' ha ht'
    simp_rw [Finset.sum_insert ha]
    exact ((hF a).smul_const (EuclideanSpace.single a (1 : ℝ))).add ht'

/-- **Vector-Valued Dirichlet Representation Theorem for $T_\alpha$**: for $n \ge 3$, $\alpha > -1$,
and $u \in C^2(\mathbb{B}^n, \mathbb{R}^m) \cap C(\overline{\mathbb{B}^n}, \mathbb{R}^m)$
solving $u|_{\mathbb{S}^{n-1}} = \phi$ and $T_\alpha u = \psi$ on $\mathbb{B}^n$ with
$\int_{\mathbb{B}^n} \|\psi(y)\|\,dy < \infty$,
$$u(x) = P_\alpha[\phi](x) + G_\alpha[\psi](x) \quad \text{for all } x \in \mathbb{B}^n.$$ -/
theorem tAlpha_dirichlet_representation {n m : ℕ} (hn : 3 ≤ n) {α : ℝ} (hα : -1 < α)
    {u φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hu_cd : ContDiffOn ℝ 2 u (ball 0 1))
    (hu_cont : ContinuousOn u (closedBall 0 1))
    (hbdy : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u ζ = φ ζ)
    (hpde : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, tAlphaVecOp α u y = ψ y)
    (hψ_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖ψ y‖) (ball 0 1) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    u x = tAlphaVecDirichletPoisson n m α φ x + tAlphaVecGreenIntegral n m α ψ x := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hcoord_cd : ∀ i : Fin m, ContDiffOn ℝ 2 (fun y ↦ u y i) (ball 0 1) := fun i ↦ by
    let πᵢ : Euc m →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    exact πᵢ.contDiff.comp_contDiffOn hu_cd
  have hcoord_cont : ∀ i : Fin m, ContinuousOn (fun y ↦ u y i) (closedBall 0 1) := fun i ↦ by
    let πᵢ : Euc m →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
    exact πᵢ.continuous.comp_continuousOn hu_cont
  have hcoord_pde : ∀ (i : Fin m) (y : Euc n), y ∈ ball (0 : Euc n) 1 →
      tAlphaOp α (fun w ↦ u w i) y = ψ y i := fun i y hy ↦ by
    rw [← hpde y hy, tAlphaVecOp_apply]
  have hcoord_int : ∀ i : Fin m, IntegrableOn (tAlphaOp α (fun w ↦ u w i)) (ball 0 1) volume :=
    fun i ↦ by
      refine hψ_int.mono'
        ((continuousOn_tAlphaOp α (hcoord_cd i) isOpen_ball).aestronglyMeasurable
          measurableSet_ball) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [hcoord_pde i y hy]
      exact PiLp.norm_apply_le (ψ y) i
  have hP_int : Integrable (fun ζ : sphere (0 : Euc n) 1 ↦
      ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) • φ ζ.1)
      (volume : Measure (Euc n)).toSphere := by
    have hK_cont : Continuous (fun ζ : sphere (0 : Euc n) 1 ↦
        (1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) := by
      have hdist_ne : ∀ ζ : sphere (0 : Euc n) 1, ‖x - ζ.1‖ ≠ 0 := fun ζ ↦
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ by
          have := mem_sphere_zero_iff_norm.mp ζ.2
          rw [← h] at this; linarith)
      have hden : Continuous (fun ζ : sphere (0 : Euc n) 1 ↦ ‖x - ζ.1‖ ^ ((n : ℝ) + α)) :=
        (continuous_const.sub continuous_subtype_val).norm.rpow_const fun ζ ↦ Or.inl (hdist_ne ζ)
      exact continuous_const.div hden fun ζ ↦
        (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (hdist_ne ζ).symm) _).ne'
    have hcont : Continuous (fun ζ : sphere (0 : Euc n) 1 ↦
        ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) • u ζ.1) :=
      hK_cont.smul (hu_cont.comp_continuous continuous_subtype_val fun ζ ↦
        sphere_subset_closedBall ζ.2)
    exact (integrable_toSphere_of_continuous hcont).congr (ae_of_all _ fun ζ ↦ by
      dsimp only; rw [hbdy ζ.1 ζ.2])
  have hG_int : IntegrableOn (fun y : Euc n ↦
      (tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1)) • ψ y) (ball 0 1) volume := by
    refine integrableOn_euclideanSpace_of_coord fun i ↦ ?_
    refine (integrableOn_tAlphaGreenKernel_mul_tAlphaOp hn hα (hcoord_cd i) (hcoord_int i)
      hx).congr_fun (fun y hy ↦ ?_) measurableSet_ball
    dsimp only
    rw [hcoord_pde i y hy, PiLp.smul_apply, smul_eq_mul]
    ring
  ext i
  let πᵢ : Euc m →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  have hpi_P : tAlphaVecDirichletPoisson n m α φ x i =
      tAlphaDirichletPoisson n α (fun ζ ↦ u ζ i) x := by
    rw [tAlphaVecDirichletPoisson_apply, tAlphaDirichletPoisson_apply]
    change πᵢ (tAlphaPoissonConst n α • _) = _
    rw [map_smul, smul_eq_mul, ← πᵢ.integral_comp_comm hP_int]
    refine congrArg (tAlphaPoissonConst n α * ·) (integral_congr_ae (ae_of_all _ fun ζ ↦ ?_))
    change πᵢ (((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) • φ ζ.1) = _
    rw [map_smul, smul_eq_mul, ← hbdy ζ.1 ζ.2]
    change ((1 - ‖x‖ ^ 2) ^ (1 + α) / ‖x - ζ.1‖ ^ ((n : ℝ) + α)) * u ζ.1 i = _
    ring
  have hpi_G : tAlphaVecGreenIntegral n m α ψ x i =
      tAlphaGreenIntegral n α (tAlphaOp α (fun w ↦ u w i)) x := by
    rw [tAlphaVecGreenIntegral_apply, tAlphaGreenIntegral_apply]
    change πᵢ (∫ y in ball (0 : Euc n) 1, _) = _
    rw [← πᵢ.integral_comp_comm hG_int]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    change πᵢ ((tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1)) • ψ y) = _
    rw [map_smul, smul_eq_mul, hcoord_pde i y hy]
    change (tAlphaGreenKernel n α x y * (1 - ‖y‖ ^ 2) ^ (-α - 1)) * ψ y i = _
    ring
  rw [PiLp.add_apply, hpi_P, hpi_G]
  exact tAlpha_dirichlet_representation_scalar hn hα (hcoord_cd i) (hcoord_cont i)
    (hcoord_int i) hx

end VectorRepresentation

/-! ### 4. Conformal-Weight Counterexample and Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma tAlphaOp_norm_sq {n : ℕ} (α : ℝ) (y : Euc n) :
    tAlphaOp α (fun w : Euc n ↦ ‖w‖ ^ 2) y =
      2 * (n : ℝ) * (1 - ‖y‖ ^ 2) + (4 * α + ((n : ℝ) - 2 - α) * α) * ‖y‖ ^ 2 := by
  have h := tAlphaOp_comp_norm_sq (n := n) α (f := id) (x := y) contDiffAt_id
  have hd1 : deriv (id : ℝ → ℝ) (‖y‖ ^ 2) = 1 := by simp
  have hd2 : deriv (deriv (id : ℝ → ℝ)) (‖y‖ ^ 2) = 0 := by
    have : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := by ext t; simp
    rw [this]; simp
  rw [hd1, hd2] at h
  dsimp only [id_eq] at h
  linarith

/-- Counterexample refuting the printed conformal-weight kernel
$G_\alpha^{\mathrm{printed}}(x, y) = \|\varphi_x'(y)\|^{(n - 2 - \alpha)/2} G_\alpha(\varphi_x(y))$
in the Dirichlet representation formula: on $n = 3$, $\alpha = 0$, $u(y) = \|y\|^2$, and
$x = \frac{1}{2} e_0$, the printed Green integral is scaled by
$(1 - \|x\|^2)^{1/2} = \sqrt{3}/2 \neq 1$, violating the representation identity. -/
theorem printed_tAlphaGreenKernel_counterexample :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    ContDiffOn ℝ 2 u (ball 0 1) ∧
      ContinuousOn u (closedBall 0 1) ∧
      IntegrableOn (tAlphaOp 0 u) (ball 0 1) volume ∧
      x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      u x ≠ tAlphaDirichletPoisson 3 0 u x +
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          tAlphaOp 0 u y *
            (‖fderiv ℝ (mobiusMap x) y‖ ^ (((3 : ℝ) - 2 - 0) / 2) *
              tAlphaFundSol 3 0 (mobiusMap x y)) *
            (1 - ‖y‖ ^ 2) ^ (-(0 : ℝ) - 1) := by
  dsimp only
  let u : Euc 3 → ℝ := fun y ↦ ‖y‖ ^ 2
  let x : Euc 3 := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hx_norm : ‖x‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hx : x ∈ ball (0 : Euc 3) 1 := by
    rw [mem_ball_zero_iff, hx_norm]; norm_num
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hu_cd : ContDiffOn ℝ 2 u (ball 0 1) := (contDiff_norm_sq ℝ).contDiffOn
  have hu_cont : ContinuousOn u (closedBall 0 1) :=
    (continuous_norm.pow 2).continuousOn
  have hTu_eq : tAlphaOp 0 u = fun y ↦ 6 * (1 - ‖y‖ ^ 2) := by
    ext y
    have h := tAlphaOp_norm_sq (n := 3) (0 : ℝ) y
    dsimp only [u]
    norm_num at h ⊢
    linarith
  have hTu_int : IntegrableOn (tAlphaOp 0 u) (ball 0 1) volume := by
    rw [hTu_eq]
    have hcont : ContinuousOn (fun y : Euc 3 ↦ 6 * (1 - ‖y‖ ^ 2)) (closedBall 0 1) :=
      (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  refine ⟨hu_cd, hu_cont, hTu_int, hx, ?_⟩
  have hrep := tAlpha_dirichlet_representation_scalar (n := 3) (by decide)
    (α := (0 : ℝ)) (by norm_num) hu_cd hu_cont hTu_int hx
  have h1_rep : (1 : ℝ) = tAlphaDirichletPoisson 3 0 (fun _ ↦ 1) x := by
    have hconst_op : tAlphaOp 0 (fun _ : Euc 3 ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext y; simp
    have h1 := tAlpha_dirichlet_representation_scalar (n := 3) (by decide)
      (α := (0 : ℝ)) (by norm_num) (u := fun _ : Euc 3 ↦ (1 : ℝ)) contDiffOn_const
      continuousOn_const (by rw [hconst_op]; exact integrableOn_zero) hx
    rw [hconst_op, tAlphaGreenIntegral_apply] at h1
    simpa using h1
  have hP_eq : tAlphaDirichletPoisson 3 0 u x = 1 := by
    rw [h1_rep, tAlphaDirichletPoisson_apply, tAlphaDirichletPoisson_apply]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    have hζ : ‖ζ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
    simp [u, hζ]
  have hux : u x = 1 / 4 := by
    simp [u, hx_norm]; norm_num
  have hG_eq : tAlphaGreenIntegral 3 0 (tAlphaOp 0 u) x = -3 / 4 := by
    linarith [hrep, hP_eq, hux]
  have h1x_pos : 0 < 1 - ‖x‖ ^ 2 := by rw [hx_norm]; norm_num
  have hprinted_int :
      (∫ y in ball (0 : Euc 3) 1,
        tAlphaOp 0 u y *
          (‖fderiv ℝ (mobiusMap x) y‖ ^ (((3 : ℝ) - 2 - 0) / 2) *
            tAlphaFundSol 3 0 (mobiusMap x y)) *
          (1 - ‖y‖ ^ 2) ^ (-(0 : ℝ) - 1)) =
      (1 - ‖x‖ ^ 2) ^ ((1 : ℝ) / 2) * tAlphaGreenIntegral 3 0 (tAlphaOp 0 u) x := by
    rw [tAlphaGreenIntegral_apply, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    have hB_pos : 0 < mobiusBracketSq x y :=
      mobiusBracketSq_pos_of_lt_of_le hx' (mem_ball_zero_iff.mp hy).le
    have hbr_pos : 0 < mobiusBracket x y :=
      mobiusBracket_pos_of_lt_of_le hx' (mem_ball_zero_iff.mp hy).le
    rw [opNorm_fderiv_mobiusMap (by decide : 1 ≤ 3) hx' hB_pos.ne',
      show ((3 : ℝ) - 2 - 0) / 2 = (1 : ℝ) / 2 by norm_num,
      Real.div_rpow h1x_pos.le hB_pos.le,
      ← sq_mobiusBracket x y, ← Real.rpow_natCast (mobiusBracket x y) 2,
      ← Real.rpow_mul hbr_pos.le, Nat.cast_ofNat,
      show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one,
      tAlphaGreenKernel_apply, show -(((3 : ℕ) : ℝ) - 2 - 0) = -1 by norm_num,
      Real.rpow_neg_one, div_eq_mul_inv]
    ring
  intro heq
  change u x = _ at heq
  rw [hprinted_int, hP_eq, hux, hG_eq, hx_norm] at heq
  have hrpow_eq : (1 - (1 / 2 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = 1 := by linarith
  have hrpow_lt : (1 - (1 / 2 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) < 1 := by
    calc (1 - (1 / 2 : ℝ) ^ 2) ^ ((1 : ℝ) / 2)
        < (1 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := Real.one_rpow _
  linarith

/-- Non-vacuity witness jointly inhabiting all hypotheses of `tAlpha_dirichlet_representation` on
$n = 3$, $m = 3$, $\alpha = 1/2$, $u(y) = \|y\|^2 e_0$, and $x = \frac{1}{2} e_0$, with nontrivial
boundary data and nontrivial source term $T_{1/2} u(x) \neq 0$. -/
theorem tAlpha_dirichlet_representation_witness :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ (‖y‖ ^ 2) • e0
    let x : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • e0
    ContDiffOn ℝ 2 u (ball 0 1) ∧
      ContinuousOn u (closedBall 0 1) ∧
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖tAlphaVecOp (1 / 2) u y‖)
        (ball 0 1) volume ∧
      x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      e0 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      u e0 ≠ 0 ∧
      tAlphaVecOp (1 / 2) u x ≠ 0 ∧
      u x = tAlphaVecDirichletPoisson 3 3 (1 / 2) u x +
        tAlphaVecGreenIntegral 3 3 (1 / 2) (tAlphaVecOp (1 / 2) u) x := by
  dsimp only
  let e0 : Euc 3 := EuclideanSpace.single 0 (1 : ℝ)
  let u : Euc 3 → Euc 3 := fun y ↦ (‖y‖ ^ 2) • e0
  let x : Euc 3 := (1 / 2 : ℝ) • e0
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0]
  have he0_sph : e0 ∈ sphere (0 : Euc 3) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact he0_norm
  have hx_norm : ‖x‖ = 1 / 2 := by
    simp [x, norm_smul, he0_norm]
  have hx : x ∈ ball (0 : Euc 3) 1 := by
    rw [mem_ball_zero_iff, hx_norm]; norm_num
  have hu_cd : ContDiffOn ℝ 2 u (ball 0 1) :=
    ((contDiff_norm_sq ℝ).smul contDiff_const).contDiffOn
  have hu_cont : ContinuousOn u (closedBall 0 1) :=
    ((continuous_norm.pow 2).smul continuous_const).continuousOn
  have hu_coord0 : (fun y : Euc 3 ↦ u y 0) = fun y ↦ ‖y‖ ^ 2 := by
    ext y; simp [u, e0]
  have hTu_eq : tAlphaVecOp (1 / 2) u = fun y ↦ (6 - (15 / 4 : ℝ) * ‖y‖ ^ 2) • e0 := by
    ext y i
    rw [tAlphaVecOp_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      have he00 : e0 0 = 1 := by simp [e0]
      rw [he00, mul_one, hu_coord0, tAlphaOp_norm_sq]
      norm_num; ring
    · have h0 : (fun w : Euc 3 ↦ u w 1) = fun _ ↦ 0 := by ext w; simp [u, e0]
      simp [h0, e0]
    · have h0 : (fun w : Euc 3 ↦ u w 2) = fun _ ↦ 0 := by ext w; simp [u, e0]
      simp [h0, e0]
  have hTu_int : IntegrableOn (fun y : Euc 3 ↦ ‖tAlphaVecOp (1 / 2) u y‖) (ball 0 1) volume := by
    rw [hTu_eq]
    have hcont : ContinuousOn (fun y : Euc 3 ↦ ‖(6 - (15 / 4 : ℝ) * ‖y‖ ^ 2) • e0‖)
        (closedBall 0 1) :=
      (((continuous_const.sub (continuous_const.mul (continuous_norm.pow 2))).smul
        continuous_const).norm).continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hu_e0_ne : u e0 ≠ 0 := by
    intro h
    have h0 := congrArg (· (0 : Fin 3)) h
    simp [u, e0, he0_norm] at h0
  have hTu_x_ne : tAlphaVecOp (1 / 2) u x ≠ 0 := by
    rw [hTu_eq]
    intro h
    have h0 := congrArg (· (0 : Fin 3)) h
    simp [e0, hx_norm] at h0
    norm_num at h0
  have hrep := tAlpha_dirichlet_representation (n := 3) (m := 3) (by decide)
    (α := (1 / 2 : ℝ)) (by norm_num) hu_cd hu_cont (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hTu_int hx
  exact ⟨hu_cd, hu_cont, hTu_int, hx, he0_sph, hu_e0_ne, hTu_x_ne, hrep⟩

end CounterexampleAndWitness

end Papers.arxiv_2410_01271
