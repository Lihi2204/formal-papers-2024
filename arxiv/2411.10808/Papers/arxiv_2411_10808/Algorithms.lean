module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N. Chaudhury, "FISTA
   Iterates Converge Linearly for Denoiser-Driven Regularization", arXiv:2411.10808,
   https://arxiv.org/abs/2411.10808. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2411_10808.SpectralOperators

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear-Inverse Loss, FISTA, PnP-FISTA, RED-APG, and Global Linear Convergence

This module formalizes under standard Lean axioms the quadratic data-fidelity loss for linear
inverse problems together with its exact Hilbert-space gradient and Moreau–Yosida proximal operator,
the Beck–Teboulle momentum schedule, the classical `FISTA`, `α`-`PnP-FISTA`, `PnP-FISTA`,
`α`-`RED-APG`, and `RED-APG` iterative schemes, the `2n`-dimensional companion-matrix state-space
orbit representations, and global linear convergence of `α`-`PnP-FISTA` and `α`-`RED-APG` from
Sinha and Chaudhury (`arXiv:2411.10808v1`).

## Main declarations

* `Papers.arxiv_2411_10808.quadLoss`, `Papers.arxiv_2411_10808.hasGradientAt_quadLoss`,
  `Papers.arxiv_2411_10808.gradient_quadLoss`,
  `Papers.arxiv_2411_10808.moreauYosidaResolvent_quadLoss`,
  `Papers.arxiv_2411_10808.proximalOp_quadLoss`: quadratic linear-inverse-problem loss, its
  Hilbert-space gradient `Aᵀ (A x - b)`, and its closed-form proximal operator
  `(I + τ Aᵀ A)⁻¹ y + τ (I + τ Aᵀ A)⁻¹ Aᵀ b`.
* `Papers.arxiv_2411_10808.fistaT`, `Papers.arxiv_2411_10808.fistaAlpha`,
  `Papers.arxiv_2411_10808.tendsto_fistaAlpha_one`: Beck–Teboulle inertia sequence `t_k` and
  momentum schedule `α_k = (t_k - 1) / t_{k+1}` converging to `1`.
* `Papers.arxiv_2411_10808.fistaState`, `Papers.arxiv_2411_10808.fistaX`,
  `Papers.arxiv_2411_10808.fistaY`: classical `FISTA` iterates using `gradient` and
  `VariationalAnalysis.proximalOp`.
* `Papers.arxiv_2411_10808.alphaPnpFistaState`, `Papers.arxiv_2411_10808.alphaPnpFistaX`,
  `Papers.arxiv_2411_10808.alphaPnpFistaY`, `Papers.arxiv_2411_10808.pnpFistaX`,
  `Papers.arxiv_2411_10808.pnpFistaY`: generalized `α`-`PnP-FISTA` and classical `PnP-FISTA`
  iterates.
* `Papers.arxiv_2411_10808.alphaRedApgState`, `Papers.arxiv_2411_10808.alphaRedApgX`,
  `Papers.arxiv_2411_10808.alphaRedApgY`, `Papers.arxiv_2411_10808.alphaRedApgV`,
  `Papers.arxiv_2411_10808.redApgX`, `Papers.arxiv_2411_10808.redApgY`,
  `Papers.arxiv_2411_10808.redApgV`,
  `Papers.arxiv_2411_10808.alphaRedApgX_fistaAlpha_eq_redApgX`: generalized `α`-`RED-APG` and
  classical `RED-APG` iterates.
* `Papers.arxiv_2411_10808.pairBlockVec_alphaPnpFistaX_eq_affineOrbit`,
  `Papers.arxiv_2411_10808.pairBlockVec_alphaRedApgX_eq_affineOrbit`: exact `2n`-dimensional
  affine companion-orbit representations for quadratic loss.
* `Papers.arxiv_2411_10808.convergesLinearlyTo_alphaPnpFista`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_alphaPnpFista`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_alphaPnpFista_of_mem_Ioo`,
  `Papers.arxiv_2411_10808.convergesLinearlyTo_alphaRedApg`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_alphaRedApg`: global linear
  convergence of `α`-`PnP-FISTA` and `α`-`RED-APG` (and their classical `fistaAlpha` instances).

## Source correspondence

* Section 1.1 (`\label{xupdate}`, lines 228–256):
  `fistaT`, `fistaAlpha`, `fistaState`, `fistaX`, `fistaY`, `pnpFistaX`, `pnpFistaY`, `redApgX`,
  `redApgY`, `redApgV`.
* Section 2 (`\label{qloss}`, lines 287–290): `quadLoss`, `hasGradientAt_quadLoss`,
  `gradient_quadLoss`.
* Section 3 (`\label{alg:alpha-pnp-fista}`, lines 344–370):
  `alphaPnpFistaState`, `alphaPnpFistaX`, `alphaPnpFistaY`, `alphaRedApgState`, `alphaRedApgX`,
  `alphaRedApgY`, `alphaRedApgV`.
* Section 3.2 (`\label{thm:linconvg}`, lines 517–605):
  `proximalOp_quadLoss`, `tendsto_fistaAlpha_one`,
  `pairBlockVec_alphaPnpFistaX_eq_affineOrbit`, `pairBlockVec_alphaRedApgX_eq_affineOrbit`,
  `convergesLinearlyTo_alphaPnpFista`, `existsUnique_convergesLinearlyTo_alphaPnpFista`,
  `existsUnique_convergesLinearlyTo_alphaPnpFista_of_mem_Ioo`,
  `convergesLinearlyTo_alphaRedApg`, `existsUnique_convergesLinearlyTo_alphaRedApg`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2411_10808

/-! ### Quadratic Linear-Inverse-Problem Loss, Gradient, and Proximal Operator -/

/-- The quadratic linear-inverse-problem loss `x ↦ (1 / 2) * ‖A x - b‖²`. -/
noncomputable def quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A x - b‖ ^ 2

/-- Definitional characterization of `quadLoss`. -/
theorem quadLoss_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    quadLoss A b x = (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A x - b‖ ^ 2 := rfl

/-- The quadratic linear-inverse-problem loss is always nonnegative. -/
theorem quadLoss_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadLoss A b x := by
  rw [quadLoss_def]
  positivity

private theorem toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v = v := by
  rw [Matrix.toLpLin_one]; rfl

private theorem toEuclideanLin_mul_apply {k m n : ℕ} (X : Matrix (Fin k) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (X * Y) v =
      Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y v) := by
  rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]; rfl

private theorem toEuclideanLin_add_apply {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (X + Y) v =
      Matrix.toEuclideanLin X v + Matrix.toEuclideanLin Y v := by
  rw [Matrix.toEuclideanLin.map_add, LinearMap.add_apply]

private theorem toEuclideanLin_smul_apply {m n : ℕ} (c : ℝ) (X : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (c • X) v = c • Matrix.toEuclideanLin X v := by
  rw [Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply]

private theorem inner_toEuclideanLin_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Aᵀ u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin A v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change (v.ofLp ⬝ᵥ (Aᵀ *ᵥ u.ofLp)) = (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- Fréchet/Hilbert gradient of `quadLoss A b` at `x`:
`HasGradientAt (quadLoss A b) (Aᵀ (A x - b)) x`. -/
theorem hasGradientAt_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadLoss A b)
      (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b)) x := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL : HasFDerivAt (fun y ↦ Matrix.toEuclideanLin A y - b) L x := by
    change HasFDerivAt (fun y ↦ L y - b) L x
    exact L.hasFDerivAt.sub_const b
  have hsq : HasFDerivAt (fun y ↦ ‖Matrix.toEuclideanLin A y - b‖ ^ 2)
      (2 • (innerSL ℝ (Matrix.toEuclideanLin A x - b)).comp L) x := hL.norm_sq
  have hloss : HasFDerivAt (quadLoss A b)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (Matrix.toEuclideanLin A x - b)).comp L)) x :=
    hsq.const_mul (1 / 2 : ℝ)
  have hderiv : (1 / 2 : ℝ) • (2 • (innerSL ℝ (Matrix.toEuclideanLin A x - b)).comp L) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b)) := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, L]
    rw [LinearMap.coe_toContinuousLinearMap', ← inner_toEuclideanLin_transpose]
    ring
  rw [hderiv] at hloss
  exact hasGradientAt_iff_hasFDerivAt.mpr hloss

/-- Closed-form Hilbert-space gradient `gradient (quadLoss A b) x = Aᵀ (A x - b)`. -/
@[simp, grind =]
theorem gradient_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadLoss A b) x =
      Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A x - b) :=
  (hasGradientAt_quadLoss A b x).gradient

/-- For `τ > 0`, the Moreau–Yosida resolvent of `quadLoss A b` at `y` is the singleton
`{(1 + τ Aᵀ A)⁻¹ y + τ (1 + τ Aᵀ A)⁻¹ Aᵀ b}`. -/
theorem moreauYosidaResolvent_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.moreauYosidaResolvent (fun x ↦ ((quadLoss A b x : ℝ) : EReal)) τ y =
      {Matrix.toEuclideanLin (1 + (τ : ℝ) • (Aᵀ * A))⁻¹ y +
        (τ : ℝ) • Matrix.toEuclideanLin ((1 + (τ : ℝ) • (Aᵀ * A))⁻¹ * Aᵀ) b} := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + (τ : ℝ) • (Aᵀ * A)
  let p : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin M⁻¹ y + (τ : ℝ) • Matrix.toEuclideanLin (M⁻¹ * Aᵀ) b
  have hMinv : M * M⁻¹ = 1 := mul_inv_one_add_smul_transpose_mul_self A hτ_pos.le
  have hMp_eq : Matrix.toEuclideanLin M p = y + (τ : ℝ) • Matrix.toEuclideanLin Aᵀ b := by
    dsimp [p]
    rw [map_add, map_smul, ← toEuclideanLin_mul_apply, hMinv, toEuclideanLin_one_apply,
      ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hMinv, Matrix.one_mul]
  have hMp_expand : Matrix.toEuclideanLin M p =
      p + (τ : ℝ) • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A p) := by
    dsimp [M]
    rw [toEuclideanLin_add_apply, toEuclideanLin_one_apply, toEuclideanLin_smul_apply,
      toEuclideanLin_mul_apply]
  have hopt : p - y + (τ : ℝ) • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A p - b) = 0 := by
    have hsub : (p + (τ : ℝ) • Matrix.toEuclideanLin Aᵀ (Matrix.toEuclideanLin A p)) -
        (y + (τ : ℝ) • Matrix.toEuclideanLin Aᵀ b) = 0 :=
      sub_eq_zero.mpr (hMp_expand.symm.trans hMp_eq)
    rw [map_sub, smul_sub]
    abel_nf at hsub ⊢
    exact hsub
  have hcomp_sq : ∀ x : EuclideanSpace ℝ (Fin n),
      (quadLoss A b x + ‖x - y‖ ^ 2 / (2 * (τ : ℝ))) -
        (quadLoss A b p + ‖p - y‖ ^ 2 / (2 * (τ : ℝ))) =
        (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (x - p)‖ ^ 2 +
          (1 / (2 * (τ : ℝ))) * ‖x - p‖ ^ 2 := by
    intro x
    have hinner0 : ⟪p - y, x - p⟫_ℝ +
        (τ : ℝ) * ⟪Matrix.toEuclideanLin A p - b, Matrix.toEuclideanLin A (x - p)⟫_ℝ = 0 := by
      have h0 := congrArg (fun v ↦ ⟪v, x - p⟫_ℝ) hopt
      rw [inner_add_left, inner_smul_left, inner_zero_left, conj_trivial,
        inner_toEuclideanLin_transpose] at h0
      exact h0
    have hA_diff : Matrix.toEuclideanLin A x - b =
        (Matrix.toEuclideanLin A p - b) + Matrix.toEuclideanLin A (x - p) := by
      rw [map_sub]; abel
    have hy_diff : x - y = (p - y) + (x - p) := by abel
    rw [quadLoss_def, quadLoss_def, hA_diff, hy_diff, norm_add_sq_real, norm_add_sq_real]
    have hclear : (τ : ℝ) ≠ 0 := hτ_pos.ne'
    field_simp [hclear]
    linear_combination 2 * hinner0
  have hmin : ∀ x : EuclideanSpace ℝ (Fin n),
      quadLoss A b p + ‖p - y‖ ^ 2 / (2 * (τ : ℝ)) ≤
        quadLoss A b x + ‖x - y‖ ^ 2 / (2 * (τ : ℝ)) := by
    intro x
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (x - p)‖ ^ 2 +
        (1 / (2 * (τ : ℝ))) * ‖x - p‖ ^ 2 := by positivity
    linarith [hcomp_sq x]
  ext x
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hle := hx p
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ y x,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ y p, dist_comm y x, dist_comm y p,
      dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hsq := hcomp_sq x
    have hA_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin A (x - p)‖ ^ 2 := by positivity
    have hcoeff_pos : 0 < 1 / (2 * (τ : ℝ)) := by positivity
    have hxp_le : (1 / (2 * (τ : ℝ))) * ‖x - p‖ ^ 2 ≤ 0 := by linarith
    have hxp_sq_le : ‖x - p‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - p)]))
  · rintro rfl z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ y p,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ y z, dist_comm y p, dist_comm y z,
      dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hmin z

/-- Closed-form proximal operator of `quadLoss A b` for `τ > 0`:
`prox_{τ quadLoss(A, b)}(y) = (1 + τ Aᵀ A)⁻¹ y + τ (1 + τ Aᵀ A)⁻¹ Aᵀ b`. -/
theorem proximalOp_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {τ : ℝ≥0} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.proximalOp (fun x ↦ ((quadLoss A b x : ℝ) : EReal)) τ y =
      Matrix.toEuclideanLin (1 + (τ : ℝ) • (Aᵀ * A))⁻¹ y +
        (τ : ℝ) • Matrix.toEuclideanLin ((1 + (τ : ℝ) • (Aᵀ * A))⁻¹ * Aᵀ) b :=
  VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
    (moreauYosidaResolvent_quadLoss A b hτ y)

/-! ### Beck–Teboulle Momentum Sequence -/

/-- Beck–Teboulle inertial parameter sequence `t_k`, shifted to `0`-based indexing (`fistaT 0 = 1`,
representing `t_1 = 1` in `FISTA` and `t_0 = 1` in `RED-APG`). -/
noncomputable def fistaT : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * fistaT k ^ 2)) / 2

/-- Characterization of `fistaT` at every step `k`. -/
theorem fistaT_def (k : ℕ) :
    fistaT k =
      match k with
      | 0 => 1
      | j + 1 => (1 + Real.sqrt (1 + 4 * fistaT j ^ 2)) / 2 := by
  cases k <;> rfl

/-- Base value `fistaT 0 = 1`. -/
@[simp, grind =]
theorem fistaT_zero : fistaT 0 = 1 := rfl

/-- Recursive step `fistaT (k + 1) = (1 + √(1 + 4 (fistaT k)²)) / 2`. -/
@[simp, grind =]
theorem fistaT_succ (k : ℕ) :
    fistaT (k + 1) = (1 + Real.sqrt (1 + 4 * fistaT k ^ 2)) / 2 := rfl

/-- Every term of `fistaT` satisfies `1 ≤ fistaT k`. -/
theorem one_le_fistaT (k : ℕ) : 1 ≤ fistaT k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fistaT_succ]
    have hsq : 1 ≤ Real.sqrt (1 + 4 * fistaT k ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg (fistaT k)])
    linarith

/-- Every term of `fistaT` is strictly positive. -/
theorem fistaT_pos (k : ℕ) : 0 < fistaT k :=
  lt_of_lt_of_le zero_lt_one (one_le_fistaT k)

/-- Beck–Teboulle quadratic identity `fistaT (k + 1) ^ 2 - fistaT (k + 1) = fistaT k ^ 2`. -/
theorem fistaT_succ_sq_sub (k : ℕ) : fistaT (k + 1) ^ 2 - fistaT (k + 1) = fistaT k ^ 2 := by
  have hsqrt : 2 * fistaT (k + 1) - 1 = Real.sqrt (1 + 4 * fistaT k ^ 2) := by
    rw [fistaT_succ]
    ring
  have hsq : (2 * fistaT (k + 1) - 1) ^ 2 = 1 + 4 * fistaT k ^ 2 := by
    rw [hsqrt, Real.sq_sqrt (by positivity)]
  linarith

/-- Strict monotonicity of `fistaT`: `fistaT k < fistaT (k + 1)`. -/
theorem fistaT_lt_succ (k : ℕ) : fistaT k < fistaT (k + 1) := by
  have ht : 0 < fistaT k := fistaT_pos k
  have hlt : 2 * fistaT k < Real.sqrt (1 + 4 * fistaT k ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg (fistaT k)])
  rw [fistaT_succ]
  linarith

/-- Unit-step upper bound `fistaT (k + 1) < fistaT k + 1`. -/
theorem fistaT_succ_lt_add_one (k : ℕ) : fistaT (k + 1) < fistaT k + 1 := by
  have ht : 0 < fistaT k := fistaT_pos k
  have hlt : Real.sqrt (1 + 4 * fistaT k ^ 2) < 2 * fistaT k + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  rw [fistaT_succ]
  linarith

/-- Linear lower bound `(k + 1) / 2 ≤ fistaT k`. -/
theorem half_add_one_le_fistaT (k : ℕ) : ((k : ℝ) + 1) / 2 ≤ fistaT k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hle : 2 * fistaT k ≤ Real.sqrt (1 + 4 * fistaT k ^ 2) :=
      (Real.lt_sqrt_of_sq_lt (by linarith [sq_nonneg (fistaT k)])).le
    rw [fistaT_succ, Nat.cast_succ]
    linarith

/-- Beck–Teboulle momentum parameter `fistaAlpha k = (fistaT k - 1) / fistaT (k + 1)`. -/
noncomputable def fistaAlpha (k : ℕ) : ℝ :=
  (fistaT k - 1) / fistaT (k + 1)

/-- Definitional characterization of `fistaAlpha`. -/
theorem fistaAlpha_def (k : ℕ) : fistaAlpha k = (fistaT k - 1) / fistaT (k + 1) := rfl

/-- Initial momentum parameter `fistaAlpha 0 = 0`. -/
@[simp, grind =]
theorem fistaAlpha_zero : fistaAlpha 0 = 0 := by
  simp [fistaAlpha_def]

/-- Every Beck–Teboulle momentum parameter is nonnegative. -/
theorem fistaAlpha_nonneg (k : ℕ) : 0 ≤ fistaAlpha k :=
  div_nonneg (sub_nonneg.mpr (one_le_fistaT k)) (fistaT_pos (k + 1)).le

/-- Every Beck–Teboulle momentum parameter is strictly less than `1`. -/
theorem fistaAlpha_lt_one (k : ℕ) : fistaAlpha k < 1 := by
  rw [fistaAlpha_def, div_lt_one (fistaT_pos (k + 1))]
  linarith [fistaT_lt_succ k]

/-- Asymptotic convergence `fistaAlpha k → 1` as `k → ∞`. -/
theorem tendsto_fistaAlpha_one : Filter.Tendsto fistaAlpha Filter.atTop (𝓝 1) := by
  have hlower : ∀ k : ℕ, 1 - 4 / ((k : ℝ) + 2) ≤ fistaAlpha k := fun k ↦ by
    have ht1 : 0 < fistaT (k + 1) := fistaT_pos (k + 1)
    have hhalf : ((k : ℝ) + 2) / 2 ≤ fistaT (k + 1) := by
      have h := half_add_one_le_fistaT (k + 1)
      push_cast at h
      linarith
    have hdiv : 2 / fistaT (k + 1) ≤ 4 / ((k : ℝ) + 2) := by
      rw [div_le_div_iff₀ ht1 (by positivity)]
      linarith
    have halpha : 1 - 2 / fistaT (k + 1) ≤ fistaAlpha k := by
      have hlt : fistaT (k + 1) - 2 ≤ fistaT k - 1 := by
        linarith [fistaT_succ_lt_add_one k]
      have hdiv2 : (fistaT (k + 1) - 2) / fistaT (k + 1) ≤ (fistaT k - 1) / fistaT (k + 1) :=
        div_le_div_of_nonneg_right hlt ht1.le
      have h1 : 1 - 2 / fistaT (k + 1) = (fistaT (k + 1) - 2) / fistaT (k + 1) := by
        field_simp [ht1.ne']
      rw [h1, fistaAlpha_def]
      exact hdiv2
    linarith
  have hupper : ∀ k : ℕ, fistaAlpha k ≤ 1 := fun k ↦ (fistaAlpha_lt_one k).le
  have hdiv0 : Filter.Tendsto (fun k : ℕ ↦ 4 / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have htend_low : Filter.Tendsto (fun k : ℕ ↦ 1 - 4 / ((k : ℝ) + 2)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hdiv0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le htend_low tendsto_const_nhds hlower hupper

/-! ### Classical FISTA, α-PnP-FISTA, PnP-FISTA, α-RED-APG, and RED-APG -/

/-- State sequence `(x_k, y_{k+1})` of classical `FISTA` for smooth loss `f`, regularizer `g`,
step size `γ`, and initialization `x₀` (`y_1 = x₀`). -/
noncomputable def fistaState {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | k + 1 =>
    let s := fistaState f g γ x₀ k
    let xNext := VariationalAnalysis.proximalOp g γ (s.2 - (γ : ℝ) • gradient f s.2)
    let yNext := xNext + fistaAlpha k • (xNext - s.1)
    (xNext, yNext)

/-- Characterization of `fistaState` at every step `k`. -/
theorem fistaState_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fistaState f g γ x₀ k =
      match k with
      | 0 => (x₀, x₀)
      | j + 1 =>
        let s := fistaState f g γ x₀ j
        let xNext := VariationalAnalysis.proximalOp g γ (s.2 - (γ : ℝ) • gradient f s.2)
        let yNext := xNext + fistaAlpha j • (xNext - s.1)
        (xNext, yNext) := by
  cases k <;> rfl

/-- Primary iterate sequence `x_k` of classical `FISTA`. -/
noncomputable def fistaX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (fistaState f g γ x₀ k).1

/-- Definitional characterization of `fistaX`. -/
theorem fistaX_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fistaX f g γ x₀ k = (fistaState f g γ x₀ k).1 := rfl

/-- Extrapolated iterate sequence `y_{k+1}` of classical `FISTA` (`fistaY ... 0 = y_1 = x₀`). -/
noncomputable def fistaY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (fistaState f g γ x₀ k).2

/-- Definitional characterization of `fistaY`. -/
theorem fistaY_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fistaY f g γ x₀ k = (fistaState f g γ x₀ k).2 := rfl

/-- Initial primary iterate `fistaX f g γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem fistaX_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fistaX f g γ x₀ 0 = x₀ := rfl

/-- Initial extrapolated iterate `fistaY f g γ x₀ 0 = x₀` (`y_1 = x₀`). -/
@[simp, grind =]
theorem fistaY_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fistaY f g γ x₀ 0 = x₀ := rfl

/-- Proximal-gradient update for `fistaX` at step `k + 1`. -/
@[simp, grind =]
theorem fistaX_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fistaX f g γ x₀ (k + 1) =
      VariationalAnalysis.proximalOp g γ
        (fistaY f g γ x₀ k - (γ : ℝ) • gradient f (fistaY f g γ x₀ k)) := rfl

/-- Momentum update for `fistaY` at step `k + 1`. -/
@[simp, grind =]
theorem fistaY_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EReal) (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    fistaY f g γ x₀ (k + 1) =
      fistaX f g γ x₀ (k + 1) +
        fistaAlpha k • (fistaX f g γ x₀ (k + 1) - fistaX f g γ x₀ k) := rfl

/-- State sequence `(x_k, y_{k+1})` of `α`-`PnP-FISTA` for loss `f`, denoiser `W`, step size
`γ`, momentum sequence `α`, and initialization `x₀`. -/
noncomputable def alphaPnpFistaState {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | k + 1 =>
    let s := alphaPnpFistaState f W γ α x₀ k
    let xNext := Matrix.toEuclideanLin W (s.2 - γ • gradient f s.2)
    let yNext := xNext + α k • (xNext - s.1)
    (xNext, yNext)

/-- Characterization of `alphaPnpFistaState` at every step `k`. -/
theorem alphaPnpFistaState_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaPnpFistaState f W γ α x₀ k =
      match k with
      | 0 => (x₀, x₀)
      | j + 1 =>
        let s := alphaPnpFistaState f W γ α x₀ j
        let xNext := Matrix.toEuclideanLin W (s.2 - γ • gradient f s.2)
        let yNext := xNext + α j • (xNext - s.1)
        (xNext, yNext) := by
  cases k <;> rfl

/-- Primary iterate sequence `x_k` of `α`-`PnP-FISTA`. -/
noncomputable def alphaPnpFistaX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (alphaPnpFistaState f W γ α x₀ k).1

/-- Definitional characterization of `alphaPnpFistaX`. -/
theorem alphaPnpFistaX_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaPnpFistaX f W γ α x₀ k = (alphaPnpFistaState f W γ α x₀ k).1 := rfl

/-- Extrapolated iterate sequence `y_{k+1}` of `α`-`PnP-FISTA` (`alphaPnpFistaY ... 0 = x₀`). -/
noncomputable def alphaPnpFistaY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (alphaPnpFistaState f W γ α x₀ k).2

/-- Definitional characterization of `alphaPnpFistaY`. -/
theorem alphaPnpFistaY_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaPnpFistaY f W γ α x₀ k = (alphaPnpFistaState f W γ α x₀ k).2 := rfl

/-- Initial iterate `alphaPnpFistaX f W γ α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem alphaPnpFistaX_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    alphaPnpFistaX f W γ α x₀ 0 = x₀ := rfl

/-- Initial extrapolated iterate `alphaPnpFistaY f W γ α x₀ 0 = x₀` (`y_1 = x₀`). -/
@[simp, grind =]
theorem alphaPnpFistaY_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    alphaPnpFistaY f W γ α x₀ 0 = x₀ := rfl

/-- Denoiser-gradient update for `alphaPnpFistaX` at step `k + 1`. -/
@[simp, grind =]
theorem alphaPnpFistaX_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaPnpFistaX f W γ α x₀ (k + 1) =
      Matrix.toEuclideanLin W
        (alphaPnpFistaY f W γ α x₀ k - γ • gradient f (alphaPnpFistaY f W γ α x₀ k)) := rfl

/-- Momentum extrapolation update for `alphaPnpFistaY` at step `k + 1`. -/
@[simp, grind =]
theorem alphaPnpFistaY_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaPnpFistaY f W γ α x₀ (k + 1) =
      alphaPnpFistaX f W γ α x₀ (k + 1) +
        α k • (alphaPnpFistaX f W γ α x₀ (k + 1) - alphaPnpFistaX f W γ α x₀ k) := rfl

/-- Primary iterate sequence `x_k` of classical `PnP-FISTA` (`α = fistaAlpha`). -/
noncomputable def pnpFistaX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alphaPnpFistaX f W γ fistaAlpha x₀ k

/-- Definitional characterization of `pnpFistaX`. -/
theorem pnpFistaX_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnpFistaX f W γ x₀ = alphaPnpFistaX f W γ fistaAlpha x₀ := rfl

/-- Extrapolated iterate sequence `y_{k+1}` of classical `PnP-FISTA` (`α = fistaAlpha`). -/
noncomputable def pnpFistaY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alphaPnpFistaY f W γ fistaAlpha x₀ k

/-- Definitional characterization of `pnpFistaY`. -/
theorem pnpFistaY_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnpFistaY f W γ x₀ = alphaPnpFistaY f W γ fistaAlpha x₀ := rfl

/-- Initial iterate `pnpFistaX f W γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem pnpFistaX_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnpFistaX f W γ x₀ 0 = x₀ := rfl

/-- Initial extrapolated iterate `pnpFistaY f W γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem pnpFistaY_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    pnpFistaY f W γ x₀ 0 = x₀ := rfl

/-- Denoiser-gradient update for `pnpFistaX` at step `k + 1`. -/
@[simp, grind =]
theorem pnpFistaX_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaX f W γ x₀ (k + 1) =
      Matrix.toEuclideanLin W
        (pnpFistaY f W γ x₀ k - γ • gradient f (pnpFistaY f W γ x₀ k)) := rfl

/-- Momentum update for `pnpFistaY` at step `k + 1`. -/
@[simp, grind =]
theorem pnpFistaY_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaY f W γ x₀ (k + 1) =
      pnpFistaX f W γ x₀ (k + 1) +
        fistaAlpha k • (pnpFistaX f W γ x₀ (k + 1) - pnpFistaX f W γ x₀ k) := rfl

/-- State sequence `(x_k, v_k)` of `α`-`RED-APG` for loss `f`, denoiser `W`, parameters `lam`
and `L`, momentum sequence `α`, and initial states `v₀, x₀`. -/
noncomputable def alphaRedApgState {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, v₀)
  | k + 1 =>
    let s := alphaRedApgState f W lam L α v₀ x₀ k
    let xNext := VariationalAnalysis.proximalOp
      (fun x ↦ ((f x : ℝ) : EReal)) ((lam * L)⁻¹).toNNReal s.2
    let yCur := xNext + α k • (xNext - s.1)
    let vNext := (1 / L) • Matrix.toEuclideanLin W yCur + (1 - 1 / L) • yCur
    (xNext, vNext)

/-- Characterization of `alphaRedApgState` at every step `k`. -/
theorem alphaRedApgState_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgState f W lam L α v₀ x₀ k =
      match k with
      | 0 => (x₀, v₀)
      | j + 1 =>
        let s := alphaRedApgState f W lam L α v₀ x₀ j
        let xNext := VariationalAnalysis.proximalOp
          (fun x ↦ ((f x : ℝ) : EReal)) ((lam * L)⁻¹).toNNReal s.2
        let yCur := xNext + α j • (xNext - s.1)
        let vNext := (1 / L) • Matrix.toEuclideanLin W yCur + (1 - 1 / L) • yCur
        (xNext, vNext) := by
  cases k <;> rfl

/-- Primary iterate sequence `x_k` of `α`-`RED-APG`. -/
noncomputable def alphaRedApgX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (alphaRedApgState f W lam L α v₀ x₀ k).1

/-- Definitional characterization of `alphaRedApgX`. -/
theorem alphaRedApgX_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgX f W lam L α v₀ x₀ k = (alphaRedApgState f W lam L α v₀ x₀ k).1 := rfl

/-- Auxiliary denoised sequence `v_k` of `α`-`RED-APG`. -/
noncomputable def alphaRedApgV {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (alphaRedApgState f W lam L α v₀ x₀ k).2

/-- Definitional characterization of `alphaRedApgV`. -/
theorem alphaRedApgV_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgV f W lam L α v₀ x₀ k = (alphaRedApgState f W lam L α v₀ x₀ k).2 := rfl

/-- Extrapolated sequence `y_{k+1}` of `α`-`RED-APG` (`alphaRedApgY ... k = y_{k+1}`). -/
noncomputable def alphaRedApgY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  alphaRedApgX f W lam L α v₀ x₀ (k + 1) +
    α k • (alphaRedApgX f W lam L α v₀ x₀ (k + 1) - alphaRedApgX f W lam L α v₀ x₀ k)

/-- Definitional characterization of `alphaRedApgY`. -/
theorem alphaRedApgY_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgY f W lam L α v₀ x₀ k =
      alphaRedApgX f W lam L α v₀ x₀ (k + 1) +
        α k • (alphaRedApgX f W lam L α v₀ x₀ (k + 1) - alphaRedApgX f W lam L α v₀ x₀ k) :=
  rfl

/-- Initial primary value `alphaRedApgX f W lam L α v₀ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem alphaRedApgX_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) :
    alphaRedApgX f W lam L α v₀ x₀ 0 = x₀ := rfl

/-- Initial auxiliary value `alphaRedApgV f W lam L α v₀ x₀ 0 = v₀`. -/
@[simp, grind =]
theorem alphaRedApgV_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) :
    alphaRedApgV f W lam L α v₀ x₀ 0 = v₀ := rfl

/-- Proximal step for `alphaRedApgX` at step `k + 1`. -/
@[simp, grind =]
theorem alphaRedApgX_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgX f W lam L α v₀ x₀ (k + 1) =
      VariationalAnalysis.proximalOp (fun x ↦ ((f x : ℝ) : EReal)) ((lam * L)⁻¹).toNNReal
        (alphaRedApgV f W lam L α v₀ x₀ k) := rfl

/-- Relaxed denoiser step for `alphaRedApgV` at step `k + 1`. -/
@[simp, grind =]
theorem alphaRedApgV_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgV f W lam L α v₀ x₀ (k + 1) =
      (1 / L) • Matrix.toEuclideanLin W (alphaRedApgY f W lam L α v₀ x₀ k) +
        (1 - 1 / L) • alphaRedApgY f W lam L α v₀ x₀ k := rfl

/-- Primary iterate sequence `x_k` of classical `RED-APG` (`α = fistaAlpha`, `x₀ = 0`). -/
noncomputable def redApgX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alphaRedApgX f W lam L fistaAlpha v₀ 0 k

/-- Definitional characterization of `redApgX`. -/
theorem redApgX_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    redApgX f W lam L v₀ = alphaRedApgX f W lam L fistaAlpha v₀ 0 := rfl

/-- Extrapolated sequence `y_{k+1}` of classical `RED-APG`. -/
noncomputable def redApgY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alphaRedApgY f W lam L fistaAlpha v₀ 0 k

/-- Definitional characterization of `redApgY`. -/
theorem redApgY_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    redApgY f W lam L v₀ = alphaRedApgY f W lam L fistaAlpha v₀ 0 := rfl

/-- Auxiliary sequence `v_k` of classical `RED-APG`. -/
noncomputable def redApgV {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alphaRedApgV f W lam L fistaAlpha v₀ 0 k

/-- Definitional characterization of `redApgV`. -/
theorem redApgV_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    redApgV f W lam L v₀ = alphaRedApgV f W lam L fistaAlpha v₀ 0 := rfl

/-- Initial auxiliary iterate `redApgV f W lam L v₀ 0 = v₀`. -/
@[simp, grind =]
theorem redApgV_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    redApgV f W lam L v₀ 0 = v₀ := rfl

/-- Proximal step for `redApgX` at step `k + 1`. -/
@[simp, grind =]
theorem redApgX_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    redApgX f W lam L v₀ (k + 1) =
      VariationalAnalysis.proximalOp (fun x ↦ ((f x : ℝ) : EReal)) ((lam * L)⁻¹).toNNReal
        (redApgV f W lam L v₀ k) := rfl

/-- First extrapolated iterate `redApgY f W lam L v₀ 0 = redApgX f W lam L v₀ 1` (since
`fistaAlpha 0 = 0`). -/
@[simp, grind =]
theorem redApgY_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    redApgY f W lam L v₀ 0 = redApgX f W lam L v₀ 1 := by
  simp [redApgY, alphaRedApgY_def, redApgX]

/-- Momentum extrapolation step for `redApgY` at step `k + 1`. -/
@[simp, grind =]
theorem redApgY_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    redApgY f W lam L v₀ (k + 1) =
      redApgX f W lam L v₀ (k + 2) +
        fistaAlpha (k + 1) • (redApgX f W lam L v₀ (k + 2) - redApgX f W lam L v₀ (k + 1)) :=
  rfl

/-- Relaxed denoiser step for `redApgV` at step `k + 1`. -/
@[simp, grind =]
theorem redApgV_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    redApgV f W lam L v₀ (k + 1) =
      (1 / L) • Matrix.toEuclideanLin W (redApgY f W lam L v₀ k) +
        (1 - 1 / L) • redApgY f W lam L v₀ k := rfl

private theorem alphaRedApgV_and_Y_fistaAlpha_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ x₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ,
      alphaRedApgV f W lam L fistaAlpha v₀ x₀ k = redApgV f W lam L v₀ k ∧
      alphaRedApgY f W lam L fistaAlpha v₀ x₀ k = redApgY f W lam L v₀ k := by
  intro k
  induction k with
  | zero =>
    have hV : alphaRedApgV f W lam L fistaAlpha v₀ x₀ 0 = redApgV f W lam L v₀ 0 := rfl
    have hY : alphaRedApgY f W lam L fistaAlpha v₀ x₀ 0 = redApgY f W lam L v₀ 0 := by
      simp [alphaRedApgY_def, redApgY]
    exact ⟨hV, hY⟩
  | succ k ih =>
    have hV : alphaRedApgV f W lam L fistaAlpha v₀ x₀ (k + 1) = redApgV f W lam L v₀ (k + 1) := by
      rw [alphaRedApgV_succ, redApgV_succ, ih.2]
    have hX1 :
        alphaRedApgX f W lam L fistaAlpha v₀ x₀ (k + 1) = redApgX f W lam L v₀ (k + 1) := by
      rw [alphaRedApgX_succ, redApgX_succ, ih.1]
    have hX2 :
        alphaRedApgX f W lam L fistaAlpha v₀ x₀ (k + 2) = redApgX f W lam L v₀ (k + 2) := by
      rw [alphaRedApgX_succ, redApgX_succ, hV]
    have hY : alphaRedApgY f W lam L fistaAlpha v₀ x₀ (k + 1) = redApgY f W lam L v₀ (k + 1) := by
      change alphaRedApgX f W lam L fistaAlpha v₀ x₀ (k + 2) +
          fistaAlpha (k + 1) • (alphaRedApgX f W lam L fistaAlpha v₀ x₀ (k + 2) -
            alphaRedApgX f W lam L fistaAlpha v₀ x₀ (k + 1)) =
        redApgX f W lam L v₀ (k + 2) +
          fistaAlpha (k + 1) • (redApgX f W lam L v₀ (k + 2) - redApgX f W lam L v₀ (k + 1))
      rw [hX1, hX2]
    exact ⟨hV, hY⟩

/-- For classical `RED-APG` (`α = fistaAlpha`), every auxiliary iterate `v_k` is independent of
`x₀`. -/
theorem alphaRedApgV_fistaAlpha_eq_redApgV {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ x₀ k, alphaRedApgV f W lam L fistaAlpha v₀ x₀ k = redApgV f W lam L v₀ k :=
  fun x₀ k ↦ (alphaRedApgV_and_Y_fistaAlpha_eq f W lam L v₀ x₀ k).1

/-- For classical `RED-APG` (`α = fistaAlpha`), every extrapolated iterate `y_{k+1}` is independent
of `x₀`. -/
theorem alphaRedApgY_fistaAlpha_eq_redApgY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ x₀ k, alphaRedApgY f W lam L fistaAlpha v₀ x₀ k = redApgY f W lam L v₀ k :=
  fun x₀ k ↦ (alphaRedApgV_and_Y_fistaAlpha_eq f W lam L v₀ x₀ k).2

/-- For classical `RED-APG` (`α = fistaAlpha`), all iterates `x_k` with `1 ≤ k` are independent of
the dummy initialization `x₀`. -/
theorem alphaRedApgX_fistaAlpha_eq_redApgX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (lam L : ℝ) (v₀ : EuclideanSpace ℝ (Fin n)) :
    ∀ x₀ k, 1 ≤ k → alphaRedApgX f W lam L fistaAlpha v₀ x₀ k = redApgX f W lam L v₀ k := by
  intro x₀ k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [alphaRedApgX_succ, redApgX_succ, alphaRedApgV_fistaAlpha_eq_redApgV]

/-! ### Companion-Matrix State-Space Orbits and Theorem 3.5 Linear Convergence -/

/-- One-step affine representation of `alphaPnpFistaX` for quadratic loss:
`x_{k+1} = P_γ y_k + γ W Aᵀ b`. -/
theorem alphaPnpFistaX_succ_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 1) =
      Matrix.toEuclideanLin (pnpOperator W A γ) (alphaPnpFistaY (quadLoss A b) W γ α x₀ k) +
        γ • Matrix.toEuclideanLin (W * Aᵀ) b := by
  rw [alphaPnpFistaX_succ, gradient_quadLoss, toEuclideanLin_pnpOperator]
  simp only [map_sub, map_smul, toEuclideanLin_mul_apply]
  module

/-- Two-step affine recurrence for `alphaPnpFistaX` on quadratic loss:
`x_{k+2} = (1 + α_k) P_γ x_{k+1} - α_k P_γ x_k + γ W Aᵀ b`. -/
theorem alphaPnpFistaX_succ_succ_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 2) =
      (1 + α k) • Matrix.toEuclideanLin (pnpOperator W A γ)
          (alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 1)) -
        α k • Matrix.toEuclideanLin (pnpOperator W A γ)
          (alphaPnpFistaX (quadLoss A b) W γ α x₀ k) +
        γ • Matrix.toEuclideanLin (W * Aᵀ) b := by
  rw [alphaPnpFistaX_succ_quadLoss, alphaPnpFistaY_succ, map_add, map_smul, map_sub]
  have hlin : Matrix.toEuclideanLin (pnpOperator W A γ)
        (alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 1)) +
      α k • (Matrix.toEuclideanLin (pnpOperator W A γ)
          (alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 1)) -
        Matrix.toEuclideanLin (pnpOperator W A γ)
          (alphaPnpFistaX (quadLoss A b) W γ α x₀ k)) =
      (1 + α k) • Matrix.toEuclideanLin (pnpOperator W A γ)
          (alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 1)) -
        α k • Matrix.toEuclideanLin (pnpOperator W A γ)
          (alphaPnpFistaX (quadLoss A b) W γ α x₀ k) := by
    module
  rw [hlin]

/-- Exact `2n`-dimensional affine companion-orbit identity for `α`-`PnP-FISTA` on quadratic loss. -/
theorem pairBlockVec_alphaPnpFistaX_eq_affineOrbit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pairBlockVec (alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 1))
        (alphaPnpFistaX (quadLoss A b) W γ α x₀ k) =
      affineOrbit (fun j ↦ alphaCompanionMatrix (α j) (pnpOperator W A γ))
        (pairBlockVec (γ • Matrix.toEuclideanLin (W * Aᵀ) b) 0)
        (pairBlockVec (alphaPnpFistaX (quadLoss A b) W γ α x₀ 1) x₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [affineOrbit_succ, ← ih, toEuclideanLin_alphaCompanionMatrix_pairBlockVec,
      ← pairBlockVec_add, add_zero, alphaPnpFistaX_succ_succ_quadLoss]

/-- One-step affine representation of `alphaRedApgX` for quadratic loss:
`x_{k+1} = H_μ v_k + μ H_μ Aᵀ b`. -/
theorem alphaRedApgX_succ_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) {lam L : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 1) =
      Matrix.toEuclideanLin (1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹
          (alphaRedApgV (quadLoss A b) W lam L α v₀ x₀ k) +
        (lam * L)⁻¹ •
          Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b := by
  have hμ_pos : 0 < (lam * L)⁻¹ := inv_pos.mpr (mul_pos hlam hL)
  let μ : ℝ≥0 := ((lam * L)⁻¹).toNNReal
  have hμ_nn : 0 < μ := Real.toNNReal_pos.mpr hμ_pos
  have hμ_coe : (μ : ℝ) = (lam * L)⁻¹ := Real.coe_toNNReal _ hμ_pos.le
  rw [alphaRedApgX_succ]
  change VariationalAnalysis.proximalOp (fun x ↦ ((quadLoss A b x : ℝ) : EReal)) μ
      (alphaRedApgV (quadLoss A b) W lam L α v₀ x₀ k) = _
  rw [proximalOp_quadLoss A b hμ_nn, hμ_coe]

/-- Two-step affine recurrence for `alphaRedApgX` on quadratic loss:
`x_{k+2} = (1 + α_k) P_{μ,θ} x_{k+1} - α_k P_{μ,θ} x_k + μ H_μ Aᵀ b`. -/
theorem alphaRedApgX_succ_succ_quadLoss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) {lam L : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 2) =
      (1 + α k) • Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
          (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 1)) -
        α k • Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
          (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ k) +
        (lam * L)⁻¹ •
          Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b := by
  rw [alphaRedApgX_succ_quadLoss A b W hlam hL, alphaRedApgV_succ]
  have hV_lin :
      (1 / L) • Matrix.toEuclideanLin W (alphaRedApgY (quadLoss A b) W lam L α v₀ x₀ k) +
        (1 - 1 / L) • alphaRedApgY (quadLoss A b) W lam L α v₀ x₀ k =
      Matrix.toEuclideanLin ((1 / L) • W + (1 - 1 / L) • 1)
        (alphaRedApgY (quadLoss A b) W lam L α v₀ x₀ k) := by
    rw [toEuclideanLin_add_apply, toEuclideanLin_smul_apply, toEuclideanLin_smul_apply,
      toEuclideanLin_one_apply]
  have hcomp :
      Matrix.toEuclideanLin (1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹
          (Matrix.toEuclideanLin ((1 / L) • W + (1 - 1 / L) • 1)
            (alphaRedApgY (quadLoss A b) W lam L α v₀ x₀ k)) =
        Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
          (alphaRedApgY (quadLoss A b) W lam L α v₀ x₀ k) := by
    rw [← toEuclideanLin_mul_apply, redOperator_def]
  rw [hV_lin, hcomp, alphaRedApgY_def, map_add, map_smul, map_sub]
  have hlin :
      Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
          (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 1)) +
        α k • (Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
            (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 1)) -
          Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
            (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ k)) =
      (1 + α k) • Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
          (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 1)) -
        α k • Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))
          (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ k) := by
    module
  rw [hlin]

/-- Exact `2n`-dimensional affine companion-orbit identity for `α`-`RED-APG` on quadratic loss. -/
theorem pairBlockVec_alphaRedApgX_eq_affineOrbit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) {lam L : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (α : ℕ → ℝ)
    (v₀ x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pairBlockVec (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 1))
        (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ k) =
      affineOrbit
        (fun j ↦ alphaCompanionMatrix (α j) (redOperator W A (lam * L)⁻¹ (1 / L)))
        (pairBlockVec ((lam * L)⁻¹ •
          Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b) 0)
        (pairBlockVec (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ 1) x₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [affineOrbit_succ, ← ih, toEuclideanLin_alphaCompanionMatrix_pairBlockVec,
      ← pairBlockVec_add, add_zero, alphaRedApgX_succ_succ_quadLoss A b W hlam hL]

private theorem existsUnique_fixed_of_complexSpectrum_subset_Ico {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : complexSpectrum P ⊆ Complex.ofReal '' Set.Ico 0 1)
    (q : EuclideanSpace ℝ (Fin n)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), (1 - Matrix.toEuclideanLin P) xStar = q := by
  have hρ : realSpectralRadius P < 1 := realSpectralRadius_lt_one_of_complexSpectrum_subset_Ico hP
  obtain ⟨u, hu⟩ := isUnit_one_sub_toEuclideanLin_of_realSpectralRadius_lt_one hρ
  let xStar : EuclideanSpace ℝ (Fin n) := (↑u⁻¹ : Module.End ℝ (EuclideanSpace ℝ (Fin n))) q
  have hxStar : (1 - Matrix.toEuclideanLin P) xStar = q := by
    rw [← hu]
    change (↑(u * u⁻¹) : Module.End ℝ (EuclideanSpace ℝ (Fin n))) q = q
    rw [mul_inv_cancel u]
    rfl
  refine ⟨xStar, hxStar, fun y hy ↦ ?_⟩
  rw [← hu] at hy
  calc y = (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) y := rfl
    _ = (↑(u⁻¹ * u) : Module.End ℝ (EuclideanSpace ℝ (Fin n))) y := by rw [inv_mul_cancel u]; rfl
    _ = (↑u⁻¹ : Module.End ℝ (EuclideanSpace ℝ (Fin n))) ((↑u : Module.End ℝ _) y) := rfl
    _ = xStar := by rw [hy]

private theorem common_fixed_pairBlockVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {q xStar : EuclideanSpace ℝ (Fin n)} (α : ℕ → ℝ)
    (hx : (1 - Matrix.toEuclideanLin P) xStar = q) (k : ℕ) :
    Matrix.toEuclideanLin (alphaCompanionMatrix (α k) P) (pairBlockVec xStar xStar) +
        pairBlockVec q 0 =
      pairBlockVec xStar xStar := by
  have hPx : Matrix.toEuclideanLin P xStar + q = xStar := by
    have h1 : (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) xStar = xStar := rfl
    rw [← hx, LinearMap.sub_apply, h1]
    abel
  rw [toEuclideanLin_alphaCompanionMatrix_pairBlockVec, ← pairBlockVec_add, add_zero]
  have hfst : ((1 + α k) • Matrix.toEuclideanLin P xStar -
      α k • Matrix.toEuclideanLin P xStar) + q = xStar := by
    calc ((1 + α k) • Matrix.toEuclideanLin P xStar -
          α k • Matrix.toEuclideanLin P xStar) + q
        = Matrix.toEuclideanLin P xStar + q := by module
      _ = xStar := hPx
  rw [hfst]

/-- Explicit limit characterization and global linear convergence of `α`-`PnP-FISTA` for quadratic
loss: when `W` is symmetric, `(W, A)` is admissible, `α k → 1`, and `0 < γ`,
`γ * gramMaxEigenvalue A < 1`, the iterates converge linearly from every initialization `x₀` to
the unique solution `xStar` of `(1 - P_γ) xStar = γ W Aᵀ b`. -/
theorem convergesLinearlyTo_alphaPnpFista {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} {α : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hγ₀ : 0 < γ) (hγ₁ : γ * gramMaxEigenvalue A < 1)
    (hxStar : (1 - Matrix.toEuclideanLin (pnpOperator W A γ)) xStar =
      γ • Matrix.toEuclideanLin (W * Aᵀ) b) :
    ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (alphaPnpFistaX (quadLoss A b) W γ α x₀) xStar := by
  have hP := complexSpectrum_pnpOperator_subset_Ico hW hWA hγ₀ hγ₁
  have hρ : realSpectralRadius (fistaCompanionMatrix (pnpOperator W A γ)) < 1 :=
    realSpectralRadius_fistaCompanionMatrix_lt_one hP
  have hlim := tendsto_alphaCompanionMatrix (pnpOperator W A γ) hα
  have hconv_orbit := (convergesLinearlyTo_affineOrbit_of_forall_fixed hρ hlim
    (common_fixed_pairBlockVec α hxStar)).2
  intro x₀
  let z₀ := pairBlockVec (alphaPnpFistaX (quadLoss A b) W γ α x₀ 1) x₀
  have hfst := (hconv_orbit z₀).fstBlockVec
  have hshift : (fun k ↦ alphaPnpFistaX (quadLoss A b) W γ α x₀ (k + 1)) =
      fun k ↦ fstBlockVec (affineOrbit (fun j ↦ alphaCompanionMatrix (α j) (pnpOperator W A γ))
        (pairBlockVec (γ • Matrix.toEuclideanLin (W * Aᵀ) b) 0) z₀ k) := by
    funext k
    rw [← pairBlockVec_alphaPnpFistaX_eq_affineOrbit A b W γ α x₀ k, fstBlockVec_pairBlockVec]
  rw [← hshift] at hfst
  exact (convergesLinearlyTo_shift_iff 1).mp hfst

/-- Combined existence, fixed-point characterization, and global linear convergence for
`α`-`PnP-FISTA` on quadratic loss. -/
theorem existsUnique_eq_and_convergesLinearlyTo_alphaPnpFista {m n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} {α : ℕ → ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hγ₀ : 0 < γ) (hγ₁ : γ * gramMaxEigenvalue A < 1) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      (1 - Matrix.toEuclideanLin (pnpOperator W A γ)) xStar =
          γ • Matrix.toEuclideanLin (W * Aᵀ) b ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ConvergesLinearlyTo (alphaPnpFistaX (quadLoss A b) W γ α x₀) xStar := by
  have hP := complexSpectrum_pnpOperator_subset_Ico hW hWA hγ₀ hγ₁
  obtain ⟨xStar, hxStar, _⟩ :=
    existsUnique_fixed_of_complexSpectrum_subset_Ico hP (γ • Matrix.toEuclideanLin (W * Aᵀ) b)
  have hconv := convergesLinearlyTo_alphaPnpFista b hW hWA hα hγ₀ hγ₁ hxStar
  exact ⟨xStar, ⟨hxStar, hconv⟩, fun _ hy ↦ (hy.2 0).unique (hconv 0)⟩

/-- Global linear convergence of `α`-`PnP-FISTA` for quadratic loss: when `W` is symmetric,
`(W, A)` is admissible, `α k → 1`, and `0 < γ`, `γ * gramMaxEigenvalue A < 1`, there exists a
unique limit `xStar` to which `alphaPnpFistaX (quadLoss A b) W γ α x₀` converges linearly for
every initialization `x₀`. -/
theorem existsUnique_convergesLinearlyTo_alphaPnpFista {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} {α : ℕ → ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hγ₀ : 0 < γ) (hγ₁ : γ * gramMaxEigenvalue A < 1) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (alphaPnpFistaX (quadLoss A b) W γ α x₀) xStar := by
  obtain ⟨xStar, ⟨_, hconv⟩, _⟩ :=
    existsUnique_eq_and_convergesLinearlyTo_alphaPnpFista b hW hWA hα hγ₀ hγ₁
  exact ⟨xStar, hconv, fun _ hy ↦ (hy 0).unique (hconv 0)⟩

private theorem step_bounds_of_mem_Ioo {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue A)) :
    0 < γ ∧ γ * gramMaxEigenvalue A < 1 := by
  have hL_pos : 0 < gramMaxEigenvalue A := by
    by_contra! hL0
    have hzero : gramMaxEigenvalue A = 0 := le_antisymm hL0 (gramMaxEigenvalue_nonneg A)
    have hlt := hγ.1.trans hγ.2
    simp [hzero] at hlt
  exact ⟨hγ.1, (lt_div_iff₀ hL_pos).mp hγ.2⟩

/-- Interval form of global linear convergence of `α`-`PnP-FISTA` for
`γ ∈ (0, 1 / gramMaxEigenvalue A)`. -/
theorem existsUnique_convergesLinearlyTo_alphaPnpFista_of_mem_Ioo {m n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} {α : ℕ → ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hγ : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (alphaPnpFistaX (quadLoss A b) W γ α x₀) xStar := by
  obtain ⟨hγ₀, hγ₁⟩ := step_bounds_of_mem_Ioo hγ
  exact existsUnique_convergesLinearlyTo_alphaPnpFista b hW hWA hα hγ₀ hγ₁

/-- Global linear convergence of classical `PnP-FISTA` for quadratic loss. -/
theorem existsUnique_convergesLinearlyTo_pnpFista {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hγ₀ : 0 < γ) (hγ₁ : γ * gramMaxEigenvalue A < 1) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (pnpFistaX (quadLoss A b) W γ x₀) xStar := by
  simpa only [pnpFistaX_def] using
    existsUnique_convergesLinearlyTo_alphaPnpFista b hW hWA tendsto_fistaAlpha_one hγ₀ hγ₁

/-- Interval form of global linear convergence of classical `PnP-FISTA` for
`γ ∈ (0, 1 / gramMaxEigenvalue A)`. -/
theorem existsUnique_convergesLinearlyTo_pnpFista_of_mem_Ioo {m n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hγ : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (pnpFistaX (quadLoss A b) W γ x₀) xStar := by
  obtain ⟨hγ₀, hγ₁⟩ := step_bounds_of_mem_Ioo hγ
  exact existsUnique_convergesLinearlyTo_pnpFista b hW hWA hγ₀ hγ₁

/-- Explicit limit characterization and global linear convergence of `α`-`RED-APG` for quadratic
loss: when `W` is symmetric, `(W, A)` is admissible, `α k → 1`, `0 < lam`, and `1 ≤ L`, the
iterates converge linearly from every pair `(v₀, x₀)` to the unique solution `xStar` of
`(1 - P_{μ,θ}) xStar = μ H_μ Aᵀ b` with `μ = (lam * L)⁻¹` and `θ = 1 / L`. -/
theorem convergesLinearlyTo_alphaRedApg {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {lam L : ℝ} {α : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hlam : 0 < lam) (hL : 1 ≤ L)
    (hxStar : (1 - Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))) xStar =
      (lam * L)⁻¹ • Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b) :
    ∀ v₀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀) xStar := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hμ_pos : 0 < (lam * L)⁻¹ := inv_pos.mpr (mul_pos hlam hL_pos)
  have hθ : (1 / L) ∈ Set.Ioc 0 1 := ⟨one_div_pos.mpr hL_pos, (div_le_one hL_pos).mpr hL⟩
  have hP := complexSpectrum_redOperator_subset_Ico hW hWA hθ hμ_pos
  have hρ :
      realSpectralRadius (fistaCompanionMatrix (redOperator W A (lam * L)⁻¹ (1 / L))) < 1 :=
    realSpectralRadius_fistaCompanionMatrix_lt_one hP
  have hlim := tendsto_alphaCompanionMatrix (redOperator W A (lam * L)⁻¹ (1 / L)) hα
  have hconv_orbit := (convergesLinearlyTo_affineOrbit_of_forall_fixed hρ hlim
    (common_fixed_pairBlockVec α hxStar)).2
  intro v₀ x₀
  let z₀ := pairBlockVec (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ 1) x₀
  have hfst := (hconv_orbit z₀).fstBlockVec
  have hshift : (fun k ↦ alphaRedApgX (quadLoss A b) W lam L α v₀ x₀ (k + 1)) =
      fun k ↦ fstBlockVec
        (affineOrbit
          (fun j ↦ alphaCompanionMatrix (α j) (redOperator W A (lam * L)⁻¹ (1 / L)))
          (pairBlockVec ((lam * L)⁻¹ •
            Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b) 0) z₀ k) := by
    funext k
    rw [← pairBlockVec_alphaRedApgX_eq_affineOrbit A b W hlam hL_pos α v₀ x₀ k,
      fstBlockVec_pairBlockVec]
  rw [← hshift] at hfst
  exact (convergesLinearlyTo_shift_iff 1).mp hfst

/-- Combined existence, fixed-point characterization, and global linear convergence for
`α`-`RED-APG` on quadratic loss. -/
theorem existsUnique_eq_and_convergesLinearlyTo_alphaRedApg {m n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {lam L : ℝ} {α : ℕ → ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hlam : 0 < lam) (hL : 1 ≤ L) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      (1 - Matrix.toEuclideanLin (redOperator W A (lam * L)⁻¹ (1 / L))) xStar =
          (lam * L)⁻¹ • Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b ∧
        ∀ v₀ x₀ : EuclideanSpace ℝ (Fin n),
          ConvergesLinearlyTo (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀) xStar := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hμ_pos : 0 < (lam * L)⁻¹ := inv_pos.mpr (mul_pos hlam hL_pos)
  have hθ : (1 / L) ∈ Set.Ioc 0 1 := ⟨one_div_pos.mpr hL_pos, (div_le_one hL_pos).mpr hL⟩
  have hP := complexSpectrum_redOperator_subset_Ico hW hWA hθ hμ_pos
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_fixed_of_complexSpectrum_subset_Ico hP
    ((lam * L)⁻¹ • Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b)
  have hconv := convergesLinearlyTo_alphaRedApg b hW hWA hα hlam hL hxStar
  exact ⟨xStar, ⟨hxStar, hconv⟩, fun _ hy ↦ (hy.2 0 0).unique (hconv 0 0)⟩

/-- Global linear convergence of `α`-`RED-APG` for quadratic loss: when `W` is symmetric, `(W, A)`
is admissible, `α k → 1`, `0 < lam`, and `1 ≤ L`, there exists a unique limit `xStar` to which
`alphaRedApgX (quadLoss A b) W lam L α v₀ x₀` converges linearly for all `v₀, x₀`. -/
theorem existsUnique_convergesLinearlyTo_alphaRedApg {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {lam L : ℝ} {α : ℕ → ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hlam : 0 < lam) (hL : 1 ≤ L) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ v₀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (alphaRedApgX (quadLoss A b) W lam L α v₀ x₀) xStar := by
  obtain ⟨xStar, ⟨_, hconv⟩, _⟩ :=
    existsUnique_eq_and_convergesLinearlyTo_alphaRedApg b hW hWA hα hlam hL
  exact ⟨xStar, hconv, fun _ hy ↦ (hy 0 0).unique (hconv 0 0)⟩

/-- Global linear convergence of classical `RED-APG` for quadratic loss. -/
theorem existsUnique_convergesLinearlyTo_redApg {m n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {lam L : ℝ}
    (hW : W.IsSymm) (hWA : IsAdmissibleDenoiser W A)
    (hlam : 0 < lam) (hL : 1 ≤ L) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ v₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (redApgX (quadLoss A b) W lam L v₀) xStar := by
  obtain ⟨xStar, hconv, huniq⟩ :=
    existsUnique_convergesLinearlyTo_alphaRedApg b hW hWA tendsto_fistaAlpha_one hlam hL
  refine ⟨xStar, fun v₀ ↦ hconv v₀ 0, fun y hy ↦ ?_⟩
  exact huniq y fun v₀ x₀ ↦ by
    have hshift :
        (fun k ↦ alphaRedApgX (quadLoss A b) W lam L fistaAlpha v₀ x₀ (k + 1)) =
          fun k ↦ redApgX (quadLoss A b) W lam L v₀ (k + 1) := by
      funext k
      exact alphaRedApgX_fistaAlpha_eq_redApgX (quadLoss A b) W lam L v₀ x₀ (k + 1) (by omega)
    rw [← convergesLinearlyTo_shift_iff 1, hshift, convergesLinearlyTo_shift_iff 1]
    exact hy v₀

end Papers.arxiv_2411_10808
