module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas P. Nurre, Saeid Tafazzol, Ehsan
   Taheri, "Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust
   Trajectory Optimization", arXiv:2408.14412 (v1), https://arxiv.org/abs/2408.14412v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2408_14412.OrbitalMechanics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Control-Lyapunov Functions and Pointwise Optimal Low-Thrust Steering Law

This module formalizes under standard Lean axioms the general $N$-dimensional quadratic
Control-Lyapunov Function (CLF) $V = \frac{1}{2}\bm{w}^\top \bm{K} \bm{w}$, its spectral
Rayleigh--Ritz eigenvalue bounds and $\ell^\infty$ orbit-insertion sublevel guarantee, the five
benchmark transfer CLFs $V_{\mathrm{A}}, \dots, V_{\mathrm{E}}$, the total time derivative along
the continuous-thrust spacecraft equations of motion, the pointwise optimal thrust steering unit
vector $\hat{\bm{\alpha}}^* = -(\partial V / \partial \bm{v})^\top /
\|\partial V / \partial \bm{v}\|$ together with global optimality and strict uniqueness on the unit
sphere, and the exact partial and joint Fréchet derivatives and closed-loop Lyapunov decrease
$\dot{V}_{\mathrm{E}} \le 0$ (strictly negative whenever $\nabla_{\bm{v}} V_{\mathrm{E}} \neq
\bm{0}$) for arbitrary symmetric weighting matrices $\bm{K}$ (covering both diagonal $\bm{K}_1$ and
full $\bm{K}_2$) from Nicholas P. Nurre, Saeid Tafazzol, and Ehsan Taheri, *Expanding the Class of
Quadratic Control-Lyapunov Functions for Low-Thrust Trajectory Optimization* (`arXiv:2408.14412v1`).

## Main declarations

* `Papers.arxiv_2408_14412.quadraticCLF`: general quadratic CLF
  $V(\bm{w}) = \frac{1}{2}\bm{w}^\top \bm{K} \bm{w}$, positive-definiteness and equilibrium
  vanishing equivalences, Rayleigh--Ritz bounds (`le_quadraticCLF_of_forall_le_eigenvalues`,
  `quadraticCLF_le_of_eigenvalues_le`), $\ell^\infty$ bounds (`norm_le_of_quadraticCLF_le`),
  and time-derivative chain rule (`hasDerivAt_quadraticCLF_comp`).
* `Papers.arxiv_2408_14412.transferCLFA`, `transferCLFB`, `transferCLFC`, `transferCLFD`,
  `transferCLFE`: benchmark transfer CLFs with target-orbit vanishing characterizations.
* `Papers.arxiv_2408_14412.clfTimeDerivExpr`, `hasDerivAt_stateCLF_along_eom`,
  `hasDerivAt_spacecraftStateTimeCLF_along_eom`, and `optimalSteeringVec`: total time derivative
  along `SatisfiesEOM`, vanishing of mass and explicit-time partial terms, pointwise optimal unit
  steering vector, global minimization (`clfTimeDerivExpr_optimalSteeringVec_le`), and strict
  uniqueness (`clfTimeDerivExpr_eq_min_iff_eq_optimalSteeringVec`).
* `Papers.arxiv_2408_14412.transferCLFEVelocityGrad`, `transferCLFEPositionGrad`,
  `hasFDerivAt_transferCLFE_vel`, `hasFDerivAt_transferCLFE_pos`, `hasFDerivAt_transferCLFE`,
  `keplerianDrift_transferCLFE_eq_zero`, `hasDerivAt_transferCLFE_along_eom`,
  `hasDerivAt_transferCLFE_optimalSteering`, `deriv_transferCLFE_optimalSteering_nonpos`, and
  `deriv_transferCLFE_optimalSteering_neg`: exact partial and joint Fréchet derivatives of
  $V_{\mathrm{E}}$, Keplerian drift cancellation, and closed-loop decrease.

## Source correspondence

* Section "Introduction" (`main.tex` lines 69--78, Eq. 1 `\label{eq:lyap}`): `quadraticCLF`,
  `quadraticCLF_pos_of_ne_zero`, `quadraticCLF_eq_zero_iff`, `hasDerivAt_quadraticCLF_comp`.
* Section "Derivation of the control law and definition of error terms" (`main.tex` lines
  177--191): Eq. (10): `transferCLFA`--`transferCLFE`; Eq. (11):
  `clfTimeDerivExpr`, `hasDerivAt_spacecraftStateTimeCLF_along_eom`, `hasFDerivAt_transferCLFE`,
  `hasFDerivAt_transferCLFE_pos`, `hasFDerivAt_transferCLFE_vel`; Eq. (12):
  `optimalSteeringVec`, `clfTimeDerivExpr_optimalSteeringVec_le`,
  `clfTimeDerivExpr_eq_min_iff_eq_optimalSteeringVec`, `deriv_transferCLFE_optimalSteering_neg`.
* Section "Results" (`main.tex` line 215): `norm_le_of_quadraticCLF_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14412

open scoped Matrix

/-! ### General $N$-Dimensional Quadratic Control-Lyapunov Function -/

/-- General $N$-dimensional quadratic Control-Lyapunov Function
$V(\bm{w}) = \frac{1}{2}\bm{w}^\top \bm{K} \bm{w}$ parameterized by an $N \times N$ real weighting
matrix $\bm{K}$ and error vector $\bm{w} \in \mathbb{R}^N$. -/
noncomputable def quadraticCLF {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (w ⬝ᵥ K *ᵥ w)

theorem quadraticCLF_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    quadraticCLF K w = (1 / 2 : ℝ) * (w ⬝ᵥ K *ᵥ w) := by rfl

/-- Zero-equilibrium vanishing, even symmetry, scalar homogeneity, and transpose invariance of
`quadraticCLF`. -/
@[simp, grind =]
theorem quadraticCLF_zero {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) : quadraticCLF K 0 = 0 := by
  simp [quadraticCLF]

theorem quadraticCLF_neg {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    quadraticCLF K (-w) = quadraticCLF K w := by simp [quadraticCLF, Matrix.mulVec_neg]

theorem quadraticCLF_smul {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (w : Fin N → ℝ) :
    quadraticCLF K (c • w) = c ^ 2 * quadraticCLF K w := by
  rw [quadraticCLF_def, quadraticCLF_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]; ring

theorem quadraticCLF_transpose {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    quadraticCLF Kᵀ w = quadraticCLF K w := by
  rw [quadraticCLF_def, quadraticCLF_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm]

/-- Explicit sum-of-squares expansion of `quadraticCLF` for a diagonal weighting matrix
$\bm{K}_1 = \mathrm{diag}(d_1, \dots, d_N)$. -/
theorem quadraticCLF_diagonal {N : ℕ} (d : Fin N → ℝ) (w : Fin N → ℝ) :
    quadraticCLF (Matrix.diagonal d) w = (1 / 2 : ℝ) * ∑ i : Fin N, d i * w i ^ 2 := by
  rw [quadraticCLF_def, dotProduct]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mulVec_diagonal]; ring

/-- Nonnegativity and strict positivity of `quadraticCLF` under `PosSemidef` and `PosDef`. -/
theorem quadraticCLF_nonneg_of_posSemidef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (w : Fin N → ℝ) : 0 ≤ quadraticCLF K w := by
  rw [quadraticCLF_def]
  have hw : 0 ≤ w ⬝ᵥ K *ᵥ w := by simpa using hK.dotProduct_mulVec_nonneg w
  positivity

/-- Strict positivity $V(\bm{w}) > 0$ of `quadraticCLF` at every nonzero error $\bm{w} \neq \bm{0}$
for positive-definite $\bm{K}$. -/
theorem quadraticCLF_pos_of_ne_zero {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {w : Fin N → ℝ} (hw : w ≠ 0) : 0 < quadraticCLF K w := by
  rw [quadraticCLF_def]
  have hpos : 0 < w ⬝ᵥ K *ᵥ w := by simpa using hK.dotProduct_mulVec_pos hw
  positivity

theorem quadraticCLF_nonneg {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) (w : Fin N → ℝ) : 0 ≤ quadraticCLF K w :=
  quadraticCLF_nonneg_of_posSemidef hK.posSemidef w

/-- For positive-definite $\bm{K}$, `quadraticCLF K w = 0` holds if and only if $\bm{w} = \bm{0}$.
-/
@[simp, grind =]
theorem quadraticCLF_eq_zero_iff {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {w : Fin N → ℝ} : quadraticCLF K w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ by simp [hw]⟩
  by_contra hw; exact (quadraticCLF_pos_of_ne_zero hK hw).ne' h0

theorem quadraticCLF_pos_iff_ne_zero {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {w : Fin N → ℝ} : 0 < quadraticCLF K w ↔ w ≠ 0 :=
  ⟨fun hpos hw ↦ by simp [hw] at hpos, quadraticCLF_pos_of_ne_zero hK⟩

/-! ### Spectral Rayleigh--Ritz Eigenvalue Bounds and $\ell^\infty$ Sublevel Guarantee -/

/-- Spectral diagonalization identity for real symmetric quadratic forms: under the orthogonal
eigenvector change of coordinates $\bm{y} = \bm{U}^\top \bm{w}$, we have
$\bm{w}^\top \bm{K} \bm{w} = \sum_j \lambda_j y_j^2$ and $\bm{y}^\top \bm{y} =
\bm{w}^\top \bm{w}$. -/
theorem dotProduct_mulVec_eq_sum_eigenvalues {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsHermitian) (w : Fin N → ℝ) :
    let U : Matrix (Fin N) (Fin N) ℝ := hK.eigenvectorUnitary
    w ⬝ᵥ K *ᵥ w = ∑ j : Fin N, hK.eigenvalues j * ((Uᵀ *ᵥ w) j) ^ 2 ∧
      (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) = w ⬝ᵥ w := by
  intro U
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU_mul : U * Uᵀ = 1 := by rw [← hstar]; exact Unitary.coe_mul_star_self hK.eigenvectorUnitary
  have hspec : K = U * Matrix.diagonal hK.eigenvalues * Uᵀ := by
    have hs := hK.spectral_theorem; rw [Unitary.conjStarAlgAut_apply, hstar] at hs; simpa using hs
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; ring
  · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hU_mul,
      Matrix.one_mulVec]

/-- Lower Rayleigh--Ritz bound: if every eigenvalue of a positive-definite matrix $\bm{K}$ is at
least $c$, then $\frac{1}{2} c (\bm{w}^\top \bm{w}) \le V(\bm{w})$ for all $\bm{w} \in
\mathbb{R}^N$. -/
theorem le_quadraticCLF_of_forall_le_eigenvalues {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {c : ℝ} (hc : ∀ i : Fin N, c ≤ hK.isHermitian.eigenvalues i)
    (w : Fin N → ℝ) : (1 / 2 : ℝ) * c * (w ⬝ᵥ w) ≤ quadraticCLF K w := by
  obtain ⟨hquad, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues hK.isHermitian w
  set y := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ w
  have hsum : c * (w ⬝ᵥ w) ≤ w ⬝ᵥ K *ᵥ w := by
    rw [hquad, ← hnorm, dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq (y j)]; exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg (y j))
  rw [quadraticCLF_def, mul_assoc]; linarith

/-- Upper Rayleigh--Ritz bound: if every eigenvalue of a positive-definite matrix $\bm{K}$ is at
most $C$, then $V(\bm{w}) \le \frac{1}{2} C (\bm{w}^\top \bm{w})$ for all $\bm{w} \in
\mathbb{R}^N$. -/
theorem quadraticCLF_le_of_eigenvalues_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {C : ℝ} (hC : ∀ i : Fin N, hK.isHermitian.eigenvalues i ≤ C)
    (w : Fin N → ℝ) : quadraticCLF K w ≤ (1 / 2 : ℝ) * C * (w ⬝ᵥ w) := by
  obtain ⟨hquad, hnorm⟩ := dotProduct_mulVec_eq_sum_eigenvalues hK.isHermitian w
  set y := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ w
  have hsum : w ⬝ᵥ K *ᵥ w ≤ C * (w ⬝ᵥ w) := by
    rw [hquad, ← hnorm, dotProduct, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq (y j)]; exact mul_le_mul_of_nonneg_right (hC j) (sq_nonneg (y j))
  rw [quadraticCLF_def, mul_assoc]; linarith

/-- Two-sided spectral sandwiching of `quadraticCLF` between the minimum and maximum eigenvalues of
$\bm{K}$ in any positive dimension $N \ge 1$, together with strict positivity of the minimum
eigenvalue. -/
theorem quadraticCLF_mem_Icc_extremal_eigenvalues {N : ℕ} [NeZero N]
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) (w : Fin N → ℝ) :
    let eigMin := Finset.univ.inf' Finset.univ_nonempty hK.isHermitian.eigenvalues
    let eigMax := Finset.univ.sup' Finset.univ_nonempty hK.isHermitian.eigenvalues
    0 < eigMin ∧ (1 / 2 : ℝ) * eigMin * (w ⬝ᵥ w) ≤ quadraticCLF K w ∧
      quadraticCLF K w ≤ (1 / 2 : ℝ) * eigMax * (w ⬝ᵥ w) := by
  intro eigMin eigMax
  refine ⟨?_, le_quadraticCLF_of_forall_le_eigenvalues hK
      (fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)) w,
    quadraticCLF_le_of_eigenvalues_le hK (fun i ↦ Finset.le_sup' _ (Finset.mem_univ i)) w⟩
  rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hK.eigenvalues_pos i

/-- Coordinate and $\ell^\infty$ sublevel bounds for orbit insertion: if $0 < c \le
\lambda_j(\bm{K})$ for all $j$, $\epsilon \ge 0$, and $V(\bm{w}) \le \frac{1}{2} c \epsilon^2$,
then $|w_{\mathrm{idx}}| \le \epsilon$ and $\|\bm{w}\|_\infty \le \epsilon$. -/
theorem abs_apply_le_of_quadraticCLF_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ j : Fin N, c ≤ hK.isHermitian.eigenvalues j) {ε : ℝ} (hε : 0 ≤ ε) {w : Fin N → ℝ}
    (hV : quadraticCLF K w ≤ (1 / 2 : ℝ) * c * ε ^ 2) (idx : Fin N) : |w idx| ≤ ε := by
  have hlow := le_quadraticCLF_of_forall_le_eigenvalues hK hc w
  have half_c_pos : 0 < (1 / 2 : ℝ) * c := by positivity
  have hdot_le : w ⬝ᵥ w ≤ ε ^ 2 := le_of_mul_le_mul_left (hlow.trans hV) half_c_pos
  have hcoord_sq : w idx ^ 2 ≤ w ⬝ᵥ w := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ idx)
  rw [← Real.sqrt_sq_eq_abs (w idx), ← Real.sqrt_sq hε]
  exact Real.sqrt_le_sqrt (hcoord_sq.trans hdot_le)

/-- Sup-norm ($\ell^\infty$) sublevel bound: if $0 < c \le \lambda_j(\bm{K})$ for all $j$,
$\epsilon \ge 0$, and $V(\bm{w}) \le \frac{1}{2} c \epsilon^2$, then $\|\bm{w}\|_\infty \le
\epsilon$. -/
theorem norm_le_of_quadraticCLF_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) {c : ℝ} (hc_pos : 0 < c)
    (hc : ∀ j : Fin N, c ≤ hK.isHermitian.eigenvalues j) {ε : ℝ} (hε : 0 ≤ ε) {w : Fin N → ℝ}
    (hV : quadraticCLF K w ≤ (1 / 2 : ℝ) * c * ε ^ 2) : ‖w‖ ≤ ε :=
  (pi_norm_le_iff_of_nonneg hε).mpr fun idx ↦ by
    simpa only [Real.norm_eq_abs] using abs_apply_le_of_quadraticCLF_le hK hc_pos hc hε hV idx

/-! ### Fréchet and Time Derivatives of `quadraticCLF` -/

private lemma hasFDerivAt_quadraticCLF_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm)
    {g : E → Fin N → ℝ} {L : Fin N → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i : Fin N, HasFDerivAt (fun y ↦ g y i) (L i) x) :
    HasFDerivAt (fun y ↦ quadraticCLF K (g y)) (∑ i : Fin N, (K *ᵥ g x) i • L i) x := by
  have hmulVec : ∀ i : Fin N,
      HasFDerivAt (fun y ↦ (K *ᵥ g y) i) (∑ j : Fin N, K i j • L j) x := fun i ↦ by
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ (hg j).const_mul (K i j)
    have hfn : (∑ j : Fin N, fun y ↦ K i j * g y j) = fun y ↦ (K *ᵥ g y) i := by
      ext y; simp [Matrix.mulVec, dotProduct]
    rwa [hfn] at hsum
  have hdot : HasFDerivAt (fun y ↦ g y ⬝ᵥ K *ᵥ g y)
      (∑ i : Fin N, (g x i • ∑ j : Fin N, K i j • L j + (K *ᵥ g x) i • L i)) x := by
    have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (hg i).mul (hmulVec i)
    have hfn : (∑ i : Fin N, (fun y ↦ g y i) * fun y ↦ (K *ᵥ g y) i) =
        fun y ↦ g y ⬝ᵥ K *ᵥ g y := by ext y; simp [dotProduct]
    rwa [hfn] at hsum
  have hscaled : HasFDerivAt (fun y ↦ quadraticCLF K (g y))
      ((1 / 2 : ℝ) • ∑ i : Fin N, (g x i • ∑ j : Fin N, K i j • L j + (K *ᵥ g x) i • L i)) x :=
    hdot.const_mul (1 / 2 : ℝ)
  refine hscaled.congr_fderiv ?_
  ext v; simp only [smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  have hswap : ∑ i : Fin N, g x i * ∑ j : Fin N, K i j * (L j) v =
      ∑ j : Fin N, (K *ᵥ g x) j * (L j) v := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : K i j = K j i := by
      have ht := congrFun (congrFun hK i) j; simpa only [Matrix.transpose_apply] using ht.symm
    rw [hsym]; ring
  rw [Finset.sum_add_distrib, hswap]; linarith

/-- Time derivative of $s \mapsto \frac{1}{2}\bm{w}(s)^\top \bm{K} \bm{w}(s)$ for a symmetric
matrix $\bm{K}$: $\frac{d}{dt} V(\bm{w}(t)) = (\bm{K}\bm{w}(t))^\top \dot{\bm{w}}(t)$. -/
theorem hasDerivAt_quadraticCLF_comp {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.IsSymm)
    {w : ℝ → Fin N → ℝ} {w' : Fin N → ℝ} {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ quadraticCLF K (w s)) ((K *ᵥ w t) ⬝ᵥ w') t := by
  have hcoord : ∀ i : Fin N,
      HasFDerivAt (fun s ↦ w s i) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (w' i)) t :=
    fun i ↦ (hasDerivAt_pi.mp hw i).hasFDerivAt
  exact (hasFDerivAt_quadraticCLF_coord hK hcoord).hasDerivAt.congr_deriv (by simp [dotProduct])

/-! ### Transfer Control-Lyapunov Functions for Benchmark Cases A--E -/

/-- Quadratic Control-Lyapunov Function $V_{\mathrm{A}}$ for Case A targeting $(h, e)$. -/
noncomputable def transferCLFA (K : Matrix (Fin 2) (Fin 2) ℝ) (hT eT mu : ℝ) (r v : Vec3) : ℝ :=
  quadraticCLF K (errorVecA hT eT mu r v)

/-- Quadratic Control-Lyapunov Function $V_{\mathrm{B}}$ for Case B targeting $(h, e, i)$. -/
noncomputable def transferCLFB (K : Matrix (Fin 3) (Fin 3) ℝ) (hT eT iT mu : ℝ)
    (r v : Vec3) : ℝ := quadraticCLF K (errorVecB hT eT iT mu r v)

/-- Quadratic Control-Lyapunov Function $V_{\mathrm{C}}$ for Case C targeting $(h, e)$. -/
noncomputable def transferCLFC (K : Matrix (Fin 2) (Fin 2) ℝ) (hT eT mu : ℝ) (r v : Vec3) : ℝ :=
  quadraticCLF K (errorVecC hT eT mu r v)

/-- Quadratic Control-Lyapunov Function $V_{\mathrm{D}}$ for Case D targeting
$(h, e, i, \Omega)$. -/
noncomputable def transferCLFD (K : Matrix (Fin 4) (Fin 4) ℝ) (hT eT iT ΩT mu : ℝ)
    (r v : Vec3) : ℝ := quadraticCLF K (errorVecD hT eT iT ΩT mu r v)

/-- Quadratic Control-Lyapunov Function $V_{\mathrm{E}}$ for Case E targeting $(\bm{h}, \bm{e})$. -/
noncomputable def transferCLFE (K : Matrix (Fin 6) (Fin 6) ℝ) (hT eT : Vec3) (mu : ℝ)
    (r v : Vec3) : ℝ := quadraticCLF K (errorVecE hT eT mu r v)

theorem transferCLFA_def (K : Matrix (Fin 2) (Fin 2) ℝ) (hT eT mu : ℝ) (r v : Vec3) :
    transferCLFA K hT eT mu r v = quadraticCLF K (errorVecA hT eT mu r v) := by rfl
theorem transferCLFB_def (K : Matrix (Fin 3) (Fin 3) ℝ) (hT eT iT mu : ℝ) (r v : Vec3) :
    transferCLFB K hT eT iT mu r v = quadraticCLF K (errorVecB hT eT iT mu r v) := by rfl
theorem transferCLFC_def (K : Matrix (Fin 2) (Fin 2) ℝ) (hT eT mu : ℝ) (r v : Vec3) :
    transferCLFC K hT eT mu r v = quadraticCLF K (errorVecC hT eT mu r v) := by rfl
theorem transferCLFC_eq_transferCLFA (K : Matrix (Fin 2) (Fin 2) ℝ) (hT eT mu : ℝ) (r v : Vec3) :
    transferCLFC K hT eT mu r v = transferCLFA K hT eT mu r v := by
  rw [transferCLFC_def, transferCLFA_def, errorVecC_eq_errorVecA]
theorem transferCLFD_def (K : Matrix (Fin 4) (Fin 4) ℝ) (hT eT iT ΩT mu : ℝ) (r v : Vec3) :
    transferCLFD K hT eT iT ΩT mu r v = quadraticCLF K (errorVecD hT eT iT ΩT mu r v) := by rfl
theorem transferCLFE_def (K : Matrix (Fin 6) (Fin 6) ℝ) (hT eT : Vec3) (mu : ℝ) (r v : Vec3) :
    transferCLFE K hT eT mu r v = quadraticCLF K (errorVecE hT eT mu r v) := by rfl

/-- Nonnegativity of $V_{\mathrm{A}}, \dots, V_{\mathrm{E}}$ for positive-definite $\bm{K}$. -/
theorem transferCLFA_nonneg {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hT eT mu : ℝ) (r v : Vec3) : 0 ≤ transferCLFA K hT eT mu r v := quadraticCLF_nonneg hK _
theorem transferCLFB_nonneg {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.PosDef)
    (hT eT iT mu : ℝ) (r v : Vec3) : 0 ≤ transferCLFB K hT eT iT mu r v := quadraticCLF_nonneg hK _
theorem transferCLFC_nonneg {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    (hT eT mu : ℝ) (r v : Vec3) : 0 ≤ transferCLFC K hT eT mu r v := quadraticCLF_nonneg hK _
theorem transferCLFD_nonneg {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : K.PosDef)
    (hT eT iT ΩT mu : ℝ) (r v : Vec3) : 0 ≤ transferCLFD K hT eT iT ΩT mu r v :=
  quadraticCLF_nonneg hK _
theorem transferCLFE_nonneg {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.PosDef)
    (hT eT : Vec3) (mu : ℝ) (r v : Vec3) : 0 ≤ transferCLFE K hT eT mu r v :=
  quadraticCLF_nonneg hK _

/-- Target-orbit vanishing characterizations for Cases A--E when $\bm{K}$ is positive definite. -/
@[simp, grind =]
theorem transferCLFA_eq_zero_iff {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    {hT eT mu : ℝ} {r v : Vec3} : transferCLFA K hT eT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧ eccentricityMag mu r v = eT := by
  rw [transferCLFA_def, quadraticCLF_eq_zero_iff hK, errorVecA_eq_zero_iff]

@[simp, grind =]
theorem transferCLFB_eq_zero_iff {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : K.PosDef)
    {hT eT iT mu : ℝ} {r v : Vec3} : transferCLFB K hT eT iT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧
        eccentricityMag mu r v = eT ∧ inclination r v = iT := by
  rw [transferCLFB_def, quadraticCLF_eq_zero_iff hK, errorVecB_eq_zero_iff]

@[simp, grind =]
theorem transferCLFC_eq_zero_iff {K : Matrix (Fin 2) (Fin 2) ℝ} (hK : K.PosDef)
    {hT eT mu : ℝ} {r v : Vec3} : transferCLFC K hT eT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧ eccentricityMag mu r v = eT := by
  rw [transferCLFC_def, quadraticCLF_eq_zero_iff hK, errorVecC_eq_zero_iff]

@[simp, grind =]
theorem transferCLFD_eq_zero_iff {K : Matrix (Fin 4) (Fin 4) ℝ} (hK : K.PosDef)
    {hT eT iT ΩT mu : ℝ} {r v : Vec3} : transferCLFD K hT eT iT ΩT mu r v = 0 ↔
      specificAngularMomentumMag r v = hT ∧ eccentricityMag mu r v = eT ∧
        inclination r v = iT ∧ raan r v = ΩT := by
  rw [transferCLFD_def, quadraticCLF_eq_zero_iff hK, errorVecD_eq_zero_iff]

@[simp, grind =]
theorem transferCLFE_eq_zero_iff {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.PosDef)
    {hT eT : Vec3} {mu : ℝ} {r v : Vec3} : transferCLFE K hT eT mu r v = 0 ↔
      specificAngularMomentumVec r v = hT ∧ eccentricityVec mu r v = eT := by
  rw [transferCLFE_def, quadraticCLF_eq_zero_iff hK, errorVecE_eq_zero_iff]

/-! ### Total Time Derivative Along EOM and Pointwise Optimal Thrust Steering Law -/

/-- Instantaneous total time derivative expression
$\dot{V} = \langle \nabla_{\bm{r}} V, \bm{v} \rangle + \langle \nabla_{\bm{v}} V,
-\frac{\mu}{\|\bm{r}\|^3}\bm{r} + \frac{T_{\max}}{m}\hat{\bm{\alpha}} \rangle$ of an autonomous
mass-independent Control-Lyapunov Function along the continuous-thrust equations of motion. -/
noncomputable def clfTimeDerivExpr (p : SpacecraftParams) (r v : Vec3) (m : ℝ)
    (gr gv α : Vec3) : ℝ := inner ℝ gr v + inner ℝ gv (velocityAccel p r m α)

theorem clfTimeDerivExpr_def (p : SpacecraftParams) (r v : Vec3) (m : ℝ) (gr gv α : Vec3) :
    clfTimeDerivExpr p r v m gr gv α = inner ℝ gr v + inner ℝ gv (velocityAccel p r m α) := by rfl

/-- Affine decomposition of $\dot{V}$ into its two-body Keplerian drift part and its control-linear
thrust part $\frac{T_{\max}}{m}\langle \nabla_{\bm{v}} V, \hat{\bm{\alpha}} \rangle$. -/
theorem clfTimeDerivExpr_eq_drift_add_control (p : SpacecraftParams) (r v : Vec3) (m : ℝ)
    (gr gv α : Vec3) : clfTimeDerivExpr p r v m gr gv α =
      (inner ℝ gr v - (p.mu / ‖r‖ ^ 3) * inner ℝ gv r) + (p.tMax / m) * inner ℝ gv α := by
  rw [clfTimeDerivExpr_def, velocityAccel_def, inner_add_right, inner_smul_right, inner_smul_right]
  ring

@[simp, grind =]
theorem clfTimeDerivExpr_of_tMax_eq_zero {p : SpacecraftParams} (ht : p.tMax = 0)
    (r v : Vec3) (m : ℝ) (gr gv α : Vec3) :
    clfTimeDerivExpr p r v m gr gv α = inner ℝ gr v - (p.mu / ‖r‖ ^ 3) * inner ℝ gv r := by
  rw [clfTimeDerivExpr_eq_drift_add_control, ht, zero_div, zero_mul, add_zero]

/-- Chain rule for any autonomous mass-independent state function $V : \mathbb{R}^3 \times
\mathbb{R}^3 \to \mathbb{R}$ along a trajectory satisfying `SatisfiesEOM`. -/
theorem hasDerivAt_stateCLF_along_eom {V : Vec3 × Vec3 → ℝ} {p : SpacecraftParams}
    {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3} {gr gv : Vec3} {t : ℝ}
    (heom : SatisfiesEOM p r v m α t)
    (hV : HasFDerivAt V
      ((innerSL ℝ gr).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        (innerSL ℝ gv).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (r t, v t)) :
    HasDerivAt (fun s ↦ V (r s, v s)) (clfTimeDerivExpr p (r t) (v t) (m t) gr gv (α t)) t := by
  rw [satisfiesEOM_iff] at heom
  exact (HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (r s, v s)) t hV
    (heom.1.prodMk heom.2.1)).congr_deriv (by simp [clfTimeDerivExpr_def])

/-- Full four-term chain rule $\dot{W} = \frac{\partial W}{\partial \bm{r}}\dot{\bm{r}} +
\frac{\partial W}{\partial \bm{v}}\dot{\bm{v}} + \frac{\partial W}{\partial m}\dot{m} +
\frac{\partial W}{\partial t}$ for a general state-and-time function $W((\bm{r}, \bm{v}, m), t)$
along `SatisfiesEOM`. -/
theorem hasDerivAt_fullStateTimeCLF_along_eom {W : (Vec3 × Vec3 × ℝ) × ℝ → ℝ}
    {p : SpacecraftParams} {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3}
    {gr gv : Vec3} {gm gt : ℝ} {t : ℝ} (heom : SatisfiesEOM p r v m α t)
    (hW : HasFDerivAt W
      ((innerSL ℝ gr).comp ((ContinuousLinearMap.fst ℝ Vec3 (Vec3 × ℝ)).comp
          (ContinuousLinearMap.fst ℝ (Vec3 × Vec3 × ℝ) ℝ)) +
        (innerSL ℝ gv).comp ((ContinuousLinearMap.fst ℝ Vec3 ℝ).comp
          ((ContinuousLinearMap.snd ℝ Vec3 (Vec3 × ℝ)).comp
            (ContinuousLinearMap.fst ℝ (Vec3 × Vec3 × ℝ) ℝ))) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) gm).comp
          ((ContinuousLinearMap.snd ℝ Vec3 ℝ).comp
            ((ContinuousLinearMap.snd ℝ Vec3 (Vec3 × ℝ)).comp
              (ContinuousLinearMap.fst ℝ (Vec3 × Vec3 × ℝ) ℝ))) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) gt).comp
          (ContinuousLinearMap.snd ℝ (Vec3 × Vec3 × ℝ) ℝ)) ((r t, v t, m t), t)) :
    HasDerivAt (fun s ↦ W ((r s, v s, m s), s))
      (clfTimeDerivExpr p (r t) (v t) (m t) gr gv (α t) + gm * massRate p + gt) t := by
  rw [satisfiesEOM_iff] at heom; rcases heom with ⟨hr_d, hv_d, hm_d⟩
  have hcurve : HasDerivAt (fun s ↦ ((r s, v s, m s), s))
      ((v t, velocityAccel p (r t) (m t) (α t), massRate p), 1) t :=
    (hr_d.prodMk (hv_d.prodMk hm_d)).prodMk (hasDerivAt_id' t)
  refine (HasFDerivAt.comp_hasDerivAt (f := fun s ↦ ((r s, v s, m s), s)) t hW
    hcurve).congr_deriv ?_
  simp only [clfTimeDerivExpr_def, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]; ring

/-- Specialization to a full `(SpacecraftState × ℝ) → ℝ` function that factors solely through the
autonomous translational state $(\bm{x}.\bm{r}, \bm{x}.\bm{v})$: the mass-rate contribution
$\frac{\partial V}{\partial m}\dot{m}$ and explicit-time contribution $\frac{\partial V}{\partial
t}$ vanish identically, yielding `clfTimeDerivExpr`. -/
theorem hasDerivAt_spacecraftStateTimeCLF_along_eom {W : SpacecraftState × ℝ → ℝ}
    {V : Vec3 × Vec3 → ℝ} (hfactor : ∀ x s, W (x, s) = V (x.r, x.v))
    {p : SpacecraftParams} {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3}
    {gr gv : Vec3} {t : ℝ} (heom : SatisfiesEOM p r v m α t)
    (hV : HasFDerivAt V
      ((innerSL ℝ gr).comp (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        (innerSL ℝ gv).comp (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (r t, v t)) :
    HasDerivAt (fun s ↦ W ({ r := r s, v := v s, m := m s }, s))
      (clfTimeDerivExpr p (r t) (v t) (m t) gr gv (α t)) t := by
  have heq : (fun s ↦ W ({ r := r s, v := v s, m := m s }, s)) = fun s ↦ V (r s, v s) := by
    ext s; exact hfactor _ s
  rw [heq]; exact hasDerivAt_stateCLF_along_eom heom hV

/-- Pointwise optimal thrust steering unit vector
$\hat{\bm{\alpha}}^* = -(\partial V / \partial \bm{v})^\top / \|\partial V / \partial \bm{v}\|$
minimizing the instantaneous time derivative $\dot{V}$ over $S^2 \subset \mathbb{R}^3$. -/
noncomputable def optimalSteeringVec (gv : Vec3) : Vec3 := -(‖gv‖⁻¹ • gv)
theorem optimalSteeringVec_def (gv : Vec3) : optimalSteeringVec gv = -(‖gv‖⁻¹ • gv) := by rfl

@[simp, grind =]
theorem optimalSteeringVec_zero : optimalSteeringVec 0 = 0 := by simp [optimalSteeringVec]

@[simp, grind =]
theorem norm_optimalSteeringVec {gv : Vec3} (hgv : gv ≠ 0) : ‖optimalSteeringVec gv‖ = 1 := by
  rw [optimalSteeringVec_def, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgv)]

/-- Whenever $\nabla_{\bm{v}} V \neq \bm{0}$, `optimalSteeringVec gv` satisfies `IsUnitSteering`
with unit self inner product. -/
theorem isUnitSteering_optimalSteeringVec {gv : Vec3} (hgv : gv ≠ 0) :
    IsUnitSteering (optimalSteeringVec gv) := by
  rw [isUnitSteering_iff]; exact norm_optimalSteeringVec hgv

theorem inner_self_optimalSteeringVec {gv : Vec3} (hgv : gv ≠ 0) :
    inner ℝ (optimalSteeringVec gv) (optimalSteeringVec gv) = 1 :=
  isUnitSteering_iff_inner_self_eq_one.mp (isUnitSteering_optimalSteeringVec hgv)

/-- Exact directional projection $\langle \nabla_{\bm{v}} V, \hat{\bm{\alpha}}^* \rangle =
-\|\nabla_{\bm{v}} V\|$, valid unconditionally for all `gv : Vec3` (including `gv = 0`). -/
@[simp, grind =]
theorem inner_optimalSteeringVec (gv : Vec3) : inner ℝ gv (optimalSteeringVec gv) = -‖gv‖ := by
  by_cases hgv : gv = 0
  · simp [hgv]
  · rw [optimalSteeringVec_def, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgv), one_mul]

/-- Closed-loop value of `clfTimeDerivExpr` under the optimal steering law `optimalSteeringVec`:
the thrust term becomes $-\frac{T_{\max}}{m}\|\nabla_{\bm{v}} V\|$. -/
theorem clfTimeDerivExpr_optimalSteeringVec (p : SpacecraftParams) (r v : Vec3) (m : ℝ)
    (gr gv : Vec3) : clfTimeDerivExpr p r v m gr gv (optimalSteeringVec gv) =
      (inner ℝ gr v - (p.mu / ‖r‖ ^ 3) * inner ℝ gv r) - (p.tMax / m) * ‖gv‖ := by
  rw [clfTimeDerivExpr_eq_drift_add_control, inner_optimalSteeringVec]; ring

/-- Cauchy--Schwarz lower bound $-\|\bm{g}_v\| \le \langle \bm{g}_v, \hat{\bm{\alpha}} \rangle$ and
equality characterization on the unit sphere $S^2$. -/
theorem neg_norm_le_inner_of_isUnitSteering (gv : Vec3) {α : Vec3} (hα : IsUnitSteering α) :
    -‖gv‖ ≤ inner ℝ gv α := by
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm gv α)
  rwa [(isUnitSteering_iff α).mp hα, mul_one] at hcs

theorem inner_eq_neg_norm_iff_eq_optimalSteeringVec {gv : Vec3} (hgv : gv ≠ 0)
    {α : Vec3} (hα : IsUnitSteering α) :
    inner ℝ gv α = -‖gv‖ ↔ α = optimalSteeringVec gv := by
  refine ⟨fun hinner ↦ ?_, fun h ↦ by rw [h, inner_optimalSteeringVec]⟩
  have hgv_norm : ‖gv‖ ≠ 0 := norm_ne_zero_iff.mpr hgv
  have hinner_opt : inner ℝ α (optimalSteeringVec gv) = 1 := by
    rw [optimalSteeringVec_def, inner_neg_right, inner_smul_right, real_inner_comm gv α, hinner]
    field_simp [hgv_norm]
  have hpol := real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two
    α (optimalSteeringVec gv)
  rw [hinner_opt, (isUnitSteering_iff α).mp hα, norm_optimalSteeringVec hgv] at hpol
  have hmul_zero : ‖α - optimalSteeringVec gv‖ * ‖α - optimalSteeringVec gv‖ = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hmul_zero))

/-- Global pointwise optimality of `optimalSteeringVec` over all unit steering vectors
`IsUnitSteering α` whenever $T_{\max} \ge 0$ and $m > 0$. -/
theorem clfTimeDerivExpr_optimalSteeringVec_le {p : SpacecraftParams} (htMax : 0 ≤ p.tMax)
    {m : ℝ} (hm : 0 < m) (r v gr gv : Vec3) {α : Vec3} (hα : IsUnitSteering α) :
    clfTimeDerivExpr p r v m gr gv (optimalSteeringVec gv) ≤
      clfTimeDerivExpr p r v m gr gv α := by
  rw [clfTimeDerivExpr_optimalSteeringVec, clfTimeDerivExpr_eq_drift_add_control]
  have hmul := mul_le_mul_of_nonneg_left (neg_norm_le_inner_of_isUnitSteering gv hα)
    (div_nonneg htMax hm.le)
  linarith

/-- Strict uniqueness of the pointwise optimal thrust steering vector: when $T_{\max} > 0$, $m > 0$,
and $\nabla_{\bm{v}} V \neq \bm{0}$, a unit steering vector $\hat{\bm{\alpha}}$ achieves the
minimum instantaneous rate $\dot{V}$ if and only if $\hat{\bm{\alpha}} =
\mathrm{optimalSteeringVec}(\nabla_{\bm{v}} V)$. -/
theorem clfTimeDerivExpr_eq_min_iff_eq_optimalSteeringVec {p : SpacecraftParams}
    (htMax : 0 < p.tMax) {m : ℝ} (hm : 0 < m) (r v gr : Vec3) {gv : Vec3} (hgv : gv ≠ 0)
    {α : Vec3} (hα : IsUnitSteering α) :
    clfTimeDerivExpr p r v m gr gv α =
      clfTimeDerivExpr p r v m gr gv (optimalSteeringVec gv) ↔ α = optimalSteeringVec gv := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [clfTimeDerivExpr_eq_drift_add_control, clfTimeDerivExpr_optimalSteeringVec] at heq
  have hmul : (p.tMax / m) * inner ℝ gv α = (p.tMax / m) * (-‖gv‖) := by linarith
  exact (inner_eq_neg_norm_iff_eq_optimalSteeringVec hgv hα).mp
    (mul_left_cancel₀ (div_pos htMax hm).ne' hmul)

/-! ### Exact Partial Gradients and Closed-Loop Lyapunov Decrease for Case E -/

/-- Analytical velocity gradient $(\partial V_{\mathrm{E}} / \partial \bm{v})^\top$ of the Case E
Control-Lyapunov Function $V_{\mathrm{E}}(\bm{r}, \bm{v}) = \frac{1}{2}\bm{w}_{\mathrm{E}}^\top
\bm{K} \bm{w}_{\mathrm{E}}$ for any symmetric $6 \times 6$ weighting matrix $\bm{K}$. -/
noncomputable def transferCLFEVelocityGrad (K : Matrix (Fin 6) (Fin 6) ℝ) (hT eT : Vec3)
    (mu : ℝ) (r v : Vec3) : Vec3 :=
  let z := K *ᵥ errorVecE hT eT mu r v
  let zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
  let ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
  euclidCross zh r + (1 / mu) • ((2 * inner ℝ ze r) • v - inner ℝ ze v • r - inner ℝ r v • ze)

theorem transferCLFEVelocityGrad_def (K : Matrix (Fin 6) (Fin 6) ℝ) (hT eT : Vec3)
    (mu : ℝ) (r v : Vec3) : transferCLFEVelocityGrad K hT eT mu r v =
      let z := K *ᵥ errorVecE hT eT mu r v
      let zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
      let ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
      euclidCross zh r +
        (1 / mu) • ((2 * inner ℝ ze r) • v - inner ℝ ze v • r - inner ℝ r v • ze) := by rfl

/-- Analytical position gradient $(\partial V_{\mathrm{E}} / \partial \bm{r})^\top$ of the Case E
Control-Lyapunov Function $V_{\mathrm{E}}(\bm{r}, \bm{v})$ at any non-collision position
$\bm{r} \neq \bm{0}$. -/
noncomputable def transferCLFEPositionGrad (K : Matrix (Fin 6) (Fin 6) ℝ) (hT eT : Vec3)
    (mu : ℝ) (r v : Vec3) : Vec3 :=
  let z := K *ᵥ errorVecE hT eT mu r v
  let zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
  let ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
  euclidCross v zh +
    (1 / mu) • (((mu / ‖r‖ ^ 3) * inner ℝ ze r) • r + (‖v‖ ^ 2 - mu / ‖r‖) • ze -
      inner ℝ ze v • v)

theorem transferCLFEPositionGrad_def (K : Matrix (Fin 6) (Fin 6) ℝ) (hT eT : Vec3)
    (mu : ℝ) (r v : Vec3) : transferCLFEPositionGrad K hT eT mu r v =
      let z := K *ᵥ errorVecE hT eT mu r v
      let zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
      let ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
      euclidCross v zh + (1 / mu) • (((mu / ‖r‖ ^ 3) * inner ℝ ze r) • r +
        (‖v‖ ^ 2 - mu / ‖r‖) • ze - inner ℝ ze v • v) := by rfl

/-- Exact partial Fréchet derivative of $V_{\mathrm{E}}(\bm{r}, \bm{v}')$ with respect to velocity
$\bm{v}'$ for any symmetric $6 \times 6$ matrix $\bm{K}$, confirming that
`transferCLFEVelocityGrad` is literally $(\partial V_{\mathrm{E}} / \partial \bm{v})^\top$. -/
theorem hasFDerivAt_transferCLFE_vel {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm)
    (hT eT : Vec3) (mu : ℝ) (r v : Vec3) :
    HasFDerivAt (fun v' ↦ transferCLFE K hT eT mu r v')
      (innerSL ℝ (transferCLFEVelocityGrad K hT eT mu r v)) v := by
  have hproj : ∀ m : Fin 3,
      HasFDerivAt (fun v' : Vec3 ↦ v' m) (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) m) v :=
    fun m ↦ PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 3 ↦ ℝ) 2 v m
  have hnorm_sq : HasFDerivAt (fun v' : Vec3 ↦ ‖v'‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hinner_rv : HasFDerivAt (fun v' : Vec3 ↦ inner ℝ r v') (innerSL ℝ r) v :=
    (innerSL ℝ r).hasFDerivAt
  let u : Fin 6 → Vec3 := Fin.append
    (fun k ↦ euclidCross (EuclideanSpace.single k 1) r)
    (fun k ↦ (1 / mu) • ((2 * r k) • v - v k • r - inner ℝ r v • EuclideanSpace.single k 1))
  have hcoord : ∀ j : Fin 6,
      HasFDerivAt (fun v' ↦ errorVecE hT eT mu r v' j) (innerSL ℝ (u j)) v := by
    intro j; refine Fin.addCases (m := 3) (n := 3) (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp_rw [errorVecE_castAdd, PiLp.sub_apply, specificAngularMomentumVec_def]
      rw [show u (Fin.castAdd 3 k) = euclidCross (EuclideanSpace.single k 1) r by
        dsimp [u]; rw [Fin.append_left]]
      fin_cases k
      · simp only [Fin.zero_eta, euclidCross_apply_zero]
        refine (((hproj 2).const_mul (r 1)).sub ((hproj 1).const_mul (r 2))
          |>.sub_const (hT 0)).congr_fderiv (by
          ext w; rw [innerSL_apply_apply, inner_vec3_eq]; simp [unitX_def.symm]; ring)
      · simp only [Fin.mk_one, euclidCross_apply_one]
        refine (((hproj 0).const_mul (r 2)).sub ((hproj 2).const_mul (r 0))
          |>.sub_const (hT 1)).congr_fderiv (by
          ext w; rw [innerSL_apply_apply, inner_vec3_eq]; simp [unitY_def.symm]; ring)
      · simp only [Fin.reduceFinMk, euclidCross_apply_two]
        refine (((hproj 1).const_mul (r 0)).sub ((hproj 0).const_mul (r 1))
          |>.sub_const (hT 2)).congr_fderiv (by
          ext w; rw [innerSL_apply_apply, inner_vec3_eq]; simp [unitZ_def.symm]; ring)
    · simp_rw [errorVecE_natAdd, PiLp.sub_apply, eccentricityVec_def, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      rw [show u (Fin.natAdd 3 k) = (1 / mu) • ((2 * r k) • v - v k • r -
          inner ℝ r v • EuclideanSpace.single k 1) by dsimp [u]; rw [Fin.append_right]]
      refine ((((hnorm_sq.sub_const (mu / ‖r‖)).mul_const (r k)).sub
        (hinner_rv.mul (hproj k))).const_mul (1 / mu) |>.sub_const (eT k)).congr_fderiv ?_
      ext w; simp only [smul_apply, sub_apply, add_apply, PiLp.proj_apply, innerSL_apply_apply,
        smul_eq_mul, inner_smul_left, inner_sub_left, RCLike.conj_to_real,
        EuclideanSpace.inner_single_left, one_mul]; ring
  have htotal : HasFDerivAt (fun v' ↦ transferCLFE K hT eT mu r v')
      (∑ j : Fin 6, (K *ᵥ errorVecE hT eT mu r v) j • innerSL ℝ (u j)) v :=
    hasFDerivAt_quadraticCLF_coord hK hcoord
  refine htotal.congr_fderiv ?_
  ext w; simp only [FunLike.coe_sum, smul_apply, Finset.sum_apply, innerSL_apply_apply, smul_eq_mul]
  rw [Fin.sum_univ_six]
  set z := K *ᵥ errorVecE hT eT mu r v
  set zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
  set ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
  have huL : ∀ k : Fin 3, u (Fin.castAdd 3 k) = euclidCross (EuclideanSpace.single k 1) r :=
    fun k ↦ Fin.append_left _ _ k
  have huR : ∀ k : Fin 3, u (Fin.natAdd 3 k) =
      (1 / mu) • ((2 * r k) • v - v k • r - inner ℝ r v • EuclideanSpace.single k 1) :=
    fun k ↦ Fin.append_right _ _ k
  rw [show u 0 = _ from huL 0, show u 1 = _ from huL 1, show u 2 = _ from huL 2,
    show u 3 = _ from huR 0, show u 4 = _ from huR 1, show u 5 = _ from huR 2,
    ← unitX_def, ← unitY_def, ← unitZ_def, transferCLFEVelocityGrad_def]
  change _ = inner ℝ (euclidCross zh r +
      (1 / mu) • ((2 * inner ℝ ze r) • v - inner ℝ ze v • r - inner ℝ r v • ze)) w
  rw [eq_smul_unitX_add_unitY_add_unitZ zh, eq_smul_unitX_add_unitY_add_unitZ ze]
  have hzh0 : zh 0 = z 0 := rfl; have hzh1 : zh 1 = z 1 := rfl; have hzh2 : zh 2 = z 2 := rfl
  have hze0 : ze 0 = z 3 := rfl; have hze1 : ze 1 = z 4 := rfl; have hze2 : ze 2 = z 5 := rfl
  simp only [euclidCross_add_left, euclidCross_smul_left, inner_add_left, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real, inner_unitX_left, inner_unitY_left, inner_unitZ_left,
    hzh0, hzh1, hzh2, hze0, hze1, hze2]; ring

private lemma hasFDerivAt_div_norm (mu : ℝ) {r : Vec3} (hr : r ≠ 0) :
    HasFDerivAt (fun r' : Vec3 ↦ mu / ‖r'‖) ((-(mu / ‖r‖ ^ 3)) • innerSL ℝ r) r := by
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hr_ne : ‖r‖ ≠ 0 := hr_pos.ne'
  have hsqrt := ((hasStrictFDerivAt_norm_sq r).hasFDerivAt).sqrt (pow_ne_zero 2 hr_ne)
  have hfn : (fun r' : Vec3 ↦ √(‖r'‖ ^ 2)) = fun r' : Vec3 ↦ ‖r'‖ :=
    funext fun r' ↦ Real.sqrt_sq (norm_nonneg r')
  rw [hfn, Real.sqrt_sq hr_pos.le] at hsqrt
  have hinv : HasDerivAt (fun s : ℝ ↦ mu / s) (-(mu / ‖r‖ ^ 2)) ‖r‖ := by
    simpa only [div_eq_mul_inv, mul_neg, ← neg_div] using (hasDerivAt_inv hr_ne).const_mul mu
  have hcomp := hinv.comp_hasFDerivAt r hsqrt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [hr_ne]; ring

/-- Joint Fréchet derivative of $V_{\mathrm{E}}(\bm{r}, \bm{v})$ on $\mathbb{R}^3 \times
\mathbb{R}^3$ at any non-collision state $\bm{r} \neq \bm{0}$ for any symmetric $6 \times 6$
weighting matrix $\bm{K}$, directly instantiating `hasDerivAt_stateCLF_along_eom`. -/
theorem hasFDerivAt_transferCLFE {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm)
    (hT eT : Vec3) (mu : ℝ) {r : Vec3} (hr : r ≠ 0) (v : Vec3) :
    HasFDerivAt (fun p : Vec3 × Vec3 ↦ transferCLFE K hT eT mu p.1 p.2)
      ((innerSL ℝ (transferCLFEPositionGrad K hT eT mu r v)).comp
          (ContinuousLinearMap.fst ℝ Vec3 Vec3) +
        (innerSL ℝ (transferCLFEVelocityGrad K hT eT mu r v)).comp
          (ContinuousLinearMap.snd ℝ Vec3 Vec3)) (r, v) := by
  let fstL := ContinuousLinearMap.fst ℝ Vec3 Vec3
  let sndL := ContinuousLinearMap.snd ℝ Vec3 Vec3
  have hfst : HasFDerivAt (fun p : Vec3 × Vec3 ↦ p.1) fstL (r, v) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : Vec3 × Vec3 ↦ p.2) sndL (r, v) := hasFDerivAt_snd
  have hproj1 : ∀ m : Fin 3, HasFDerivAt (fun p : Vec3 × Vec3 ↦ p.1 m)
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) m).comp fstL) (r, v) := fun m ↦ by
    have hp := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 3 ↦ ℝ) 2 r m).comp (r, v) hfst
    exact hp
  have hproj2 : ∀ m : Fin 3, HasFDerivAt (fun p : Vec3 × Vec3 ↦ p.2 m)
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) m).comp sndL) (r, v) := fun m ↦ by
    have hp := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (E := fun _ : Fin 3 ↦ ℝ) 2 v m).comp (r, v) hsnd
    exact hp
  have hnorm_sq2 : HasFDerivAt (fun p : Vec3 × Vec3 ↦ ‖p.2‖ ^ 2)
      (2 • (innerSL ℝ v).comp sndL) (r, v) := hsnd.norm_sq
  have hdiv_norm1 : HasFDerivAt (fun p : Vec3 × Vec3 ↦ mu / ‖p.1‖)
      (((-(mu / ‖r‖ ^ 3)) • innerSL ℝ r).comp fstL) (r, v) := by
    have hd := (hasFDerivAt_div_norm mu hr).comp (r, v) hfst
    exact hd
  have hinner12 : HasFDerivAt (fun p : Vec3 × Vec3 ↦ inner ℝ p.1 p.2)
      ((fderivInnerCLM ℝ (r, v)).comp (fstL.prod sndL)) (r, v) := hfst.inner ℝ hsnd
  let uPos : Fin 6 → Vec3 := Fin.append
    (fun k ↦ euclidCross v (EuclideanSpace.single k 1))
    (fun k ↦ (1 / mu) • (((mu / ‖r‖ ^ 3) * r k) • r +
      (‖v‖ ^ 2 - mu / ‖r‖) • EuclideanSpace.single k 1 - v k • v))
  let uVel : Fin 6 → Vec3 := Fin.append
    (fun k ↦ euclidCross (EuclideanSpace.single k 1) r)
    (fun k ↦ (1 / mu) • ((2 * r k) • v - v k • r - inner ℝ r v • EuclideanSpace.single k 1))
  have hcoord : ∀ j : Fin 6, HasFDerivAt (fun p : Vec3 × Vec3 ↦ errorVecE hT eT mu p.1 p.2 j)
      ((innerSL ℝ (uPos j)).comp fstL + (innerSL ℝ (uVel j)).comp sndL) (r, v) := by
    intro j; refine Fin.addCases (m := 3) (n := 3) (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp_rw [errorVecE_castAdd, PiLp.sub_apply, specificAngularMomentumVec_def]
      rw [show uPos (Fin.castAdd 3 k) = euclidCross v (EuclideanSpace.single k 1) by
          dsimp [uPos]; rw [Fin.append_left],
        show uVel (Fin.castAdd 3 k) = euclidCross (EuclideanSpace.single k 1) r by
          dsimp [uVel]; rw [Fin.append_left]]
      fin_cases k
      · simp only [Fin.zero_eta, euclidCross_apply_zero]
        refine (((hproj1 1).mul (hproj2 2)).sub ((hproj1 2).mul (hproj2 1))
          |>.sub_const (hT 0)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            PiLp.proj_apply, smul_eq_mul, innerSL_apply_apply, inner_vec3_eq, ← unitX_def]
          simp; ring)
      · simp only [Fin.mk_one, euclidCross_apply_one]
        refine (((hproj1 2).mul (hproj2 0)).sub ((hproj1 0).mul (hproj2 2))
          |>.sub_const (hT 1)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            PiLp.proj_apply, smul_eq_mul, innerSL_apply_apply, inner_vec3_eq, ← unitY_def]
          simp; ring)
      · simp only [Fin.reduceFinMk, euclidCross_apply_two]
        refine (((hproj1 0).mul (hproj2 1)).sub ((hproj1 1).mul (hproj2 0))
          |>.sub_const (hT 2)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
          simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            PiLp.proj_apply, smul_eq_mul, innerSL_apply_apply, inner_vec3_eq, ← unitZ_def]
          simp; ring)
    · simp_rw [errorVecE_natAdd, PiLp.sub_apply, eccentricityVec_def, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      rw [show uPos (Fin.natAdd 3 k) = (1 / mu) • (((mu / ‖r‖ ^ 3) * r k) • r +
            (‖v‖ ^ 2 - mu / ‖r‖) • EuclideanSpace.single k 1 - v k • v) by
          dsimp [uPos]; rw [Fin.append_right],
        show uVel (Fin.natAdd 3 k) = (1 / mu) • ((2 * r k) • v - v k • r -
            inner ℝ r v • EuclideanSpace.single k 1) by
          dsimp [uVel]; rw [Fin.append_right]]
      refine ((((hnorm_sq2.sub hdiv_norm1).mul (hproj1 k)).sub
        (hinner12.mul (hproj2 k))).const_mul (1 / mu) |>.sub_const (eT k)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, sub_apply, add_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        fstL, sndL, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, PiLp.proj_apply,
        innerSL_apply_apply, smul_eq_mul, inner_smul_left, inner_add_left, inner_sub_left,
        RCLike.conj_to_real, EuclideanSpace.inner_single_left, one_mul, real_inner_comm w.1 v]
      ring
  have htotal : HasFDerivAt (fun p : Vec3 × Vec3 ↦ transferCLFE K hT eT mu p.1 p.2)
      (∑ j : Fin 6, (K *ᵥ errorVecE hT eT mu r v) j •
        ((innerSL ℝ (uPos j)).comp fstL + (innerSL ℝ (uVel j)).comp sndL)) (r, v) :=
    hasFDerivAt_quadraticCLF_coord hK hcoord
  refine htotal.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [FunLike.coe_sum, smul_apply, add_apply, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, fstL, sndL, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  rw [Fin.sum_univ_six]
  set z := K *ᵥ errorVecE hT eT mu r v
  set zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
  set ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
  have hpL : ∀ k : Fin 3, uPos (Fin.castAdd 3 k) = euclidCross v (EuclideanSpace.single k 1) :=
    fun k ↦ Fin.append_left _ _ k
  have hpR : ∀ k : Fin 3, uPos (Fin.natAdd 3 k) = (1 / mu) • (((mu / ‖r‖ ^ 3) * r k) • r +
      (‖v‖ ^ 2 - mu / ‖r‖) • EuclideanSpace.single k 1 - v k • v) :=
    fun k ↦ Fin.append_right _ _ k
  have hvL : ∀ k : Fin 3, uVel (Fin.castAdd 3 k) = euclidCross (EuclideanSpace.single k 1) r :=
    fun k ↦ Fin.append_left _ _ k
  have hvR : ∀ k : Fin 3, uVel (Fin.natAdd 3 k) =
      (1 / mu) • ((2 * r k) • v - v k • r - inner ℝ r v • EuclideanSpace.single k 1) :=
    fun k ↦ Fin.append_right _ _ k
  rw [show uPos 0 = _ from hpL 0, show uPos 1 = _ from hpL 1, show uPos 2 = _ from hpL 2,
    show uPos 3 = _ from hpR 0, show uPos 4 = _ from hpR 1, show uPos 5 = _ from hpR 2,
    show uVel 0 = _ from hvL 0, show uVel 1 = _ from hvL 1, show uVel 2 = _ from hvL 2,
    show uVel 3 = _ from hvR 0, show uVel 4 = _ from hvR 1, show uVel 5 = _ from hvR 2,
    ← unitX_def, ← unitY_def, ← unitZ_def, transferCLFEPositionGrad_def,
    transferCLFEVelocityGrad_def]
  change _ = inner ℝ (euclidCross v zh + (1 / mu) • (((mu / ‖r‖ ^ 3) * inner ℝ ze r) • r +
      (‖v‖ ^ 2 - mu / ‖r‖) • ze - inner ℝ ze v • v)) w.1 +
    inner ℝ (euclidCross zh r +
      (1 / mu) • ((2 * inner ℝ ze r) • v - inner ℝ ze v • r - inner ℝ r v • ze)) w.2
  rw [eq_smul_unitX_add_unitY_add_unitZ zh, eq_smul_unitX_add_unitY_add_unitZ ze]
  have hzh0 : zh 0 = z 0 := rfl; have hzh1 : zh 1 = z 1 := rfl; have hzh2 : zh 2 = z 2 := rfl
  have hze0 : ze 0 = z 3 := rfl; have hze1 : ze 1 = z 4 := rfl; have hze2 : ze 2 = z 5 := rfl
  simp only [euclidCross_add_left, euclidCross_add_right, euclidCross_smul_left,
    euclidCross_smul_right, inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    inner_unitX_left, inner_unitY_left, inner_unitZ_left, hzh0, hzh1, hzh2, hze0, hze1, hze2]
  ring

/-- Exact partial Fréchet derivative of $V_{\mathrm{E}}(\bm{r}', \bm{v})$ with respect to
position $\bm{r}'$ at any non-collision position $\bm{r} \neq \bm{0}$ for any symmetric
$6 \times 6$ matrix $\bm{K}$, certifying that `transferCLFEPositionGrad` is literally
$(\partial V_{\mathrm{E}} / \partial \bm{r})^\top$. -/
theorem hasFDerivAt_transferCLFE_pos {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm)
    (hT eT : Vec3) (mu : ℝ) {r : Vec3} (hr : r ≠ 0) (v : Vec3) :
    HasFDerivAt (fun r' ↦ transferCLFE K hT eT mu r' v)
      (innerSL ℝ (transferCLFEPositionGrad K hT eT mu r v)) r := by
  have hslice : HasFDerivAt (fun r' : Vec3 ↦ (r', v))
      ((ContinuousLinearMap.id ℝ Vec3).prod (0 : Vec3 →L[ℝ] Vec3)) r :=
    (hasFDerivAt_id r).prodMk (hasFDerivAt_const v r)
  refine ((hasFDerivAt_transferCLFE hK hT eT mu hr v).comp r hslice).congr_fderiv ?_
  ext dr; simp

/-- Identical cancellation of the two-body Keplerian drift
$\langle \nabla_{\bm{r}} V_{\mathrm{E}}, \bm{v} \rangle -
\frac{\mu}{\|\bm{r}\|^3}\langle \nabla_{\bm{v}} V_{\mathrm{E}}, \bm{r} \rangle = 0$ for every
matrix $\bm{K}$, reflecting that $\bm{h}$ and $\bm{e}$ are exact integrals of unperturbed two-body
motion. -/
theorem keplerianDrift_transferCLFE_eq_zero (K : Matrix (Fin 6) (Fin 6) ℝ) (hT eT : Vec3)
    {mu : ℝ} (hmu : mu ≠ 0) {r : Vec3} (hr : r ≠ 0) (v : Vec3) :
    inner ℝ (transferCLFEPositionGrad K hT eT mu r v) v -
      (mu / ‖r‖ ^ 3) * inner ℝ (transferCLFEVelocityGrad K hT eT mu r v) r = 0 := by
  have hr_norm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [transferCLFEPositionGrad_def, transferCLFEVelocityGrad_def]; dsimp only
  set z := K *ᵥ errorVecE hT eT mu r v
  set zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
  set ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
  have hcross_v : inner ℝ (euclidCross v zh) v = 0 := by
    rw [real_inner_comm, inner_euclidCross_left]
  have hcross_r : inner ℝ (euclidCross zh r) r = 0 := by
    rw [real_inner_comm, inner_euclidCross_right]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    hcross_v, hcross_r, zero_add, real_inner_self_eq_norm_sq, real_inner_comm r v]
  field_simp [hmu, hr_norm]; ring

/-- Exact time derivative of $V_{\mathrm{E}}(\bm{r}(s), \bm{v}(s))$ along any non-collision
trajectory ($\bm{r}(t) \neq \bm{0}$, $\mu \neq 0$) satisfying `SatisfiesEOM` for any symmetric
$6 \times 6$ weighting matrix $\bm{K}$: all Keplerian gravity terms cancel identically, leaving
$\dot{V}_{\mathrm{E}}(t) = \frac{T_{\max}}{m(t)} \langle \nabla_{\bm{v}} V_{\mathrm{E}},
\hat{\bm{\alpha}}(t) \rangle$. -/
theorem hasDerivAt_transferCLFE_along_eom {p : SpacecraftParams}
    {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm) {hT eT : Vec3}
    {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3} {t : ℝ}
    (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hmu : p.mu ≠ 0) :
    HasDerivAt (fun s ↦ transferCLFE K hT eT p.mu (r s) (v s))
      ((p.tMax / m t) * inner ℝ (transferCLFEVelocityGrad K hT eT p.mu (r t) (v t)) (α t)) t := by
  have hw_d := hasDerivAt_errorVecE_along_eom (hT := hT) (eT := eT) heom hr hmu
  have hV_d : HasDerivAt (fun s ↦ transferCLFE K hT eT p.mu (r s) (v s)) _ t :=
    hasDerivAt_quadraticCLF_comp hK hw_d
  refine hV_d.congr_deriv ?_
  set z := K *ᵥ errorVecE hT eT p.mu (r t) (v t)
  set zh : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.castAdd 3 k))
  set ze : Vec3 := WithLp.toLp 2 (fun k ↦ z (Fin.natAdd 3 k))
  let dh : Vec3 := (p.tMax / m t) • euclidCross (r t) (α t)
  let de : Vec3 := (p.tMax / (p.mu * m t)) • ((2 * inner ℝ (v t) (α t)) • r t -
    inner ℝ (r t) (α t) • v t - inner ℝ (r t) (v t) • α t)
  change z ⬝ᵥ Fin.append (fun k ↦ dh k) (fun k ↦ de k) = _; rw [dotProduct, Fin.sum_univ_six]
  have haL : ∀ k : Fin 3, Fin.append (fun i ↦ dh i) (fun i ↦ de i) (Fin.castAdd 3 k) = dh k :=
    Fin.append_left _ _
  have haR : ∀ k : Fin 3, Fin.append (fun i ↦ dh i) (fun i ↦ de i) (Fin.natAdd 3 k) = de k :=
    Fin.append_right _ _
  have hzh0 : zh 0 = z 0 := rfl; have hzh1 : zh 1 = z 1 := rfl; have hzh2 : zh 2 = z 2 := rfl
  have hze0 : ze 0 = z 3 := rfl; have hze1 : ze 1 = z 4 := rfl; have hze2 : ze 2 = z 5 := rfl
  rw [show Fin.append _ _ 0 = _ from haL 0, show Fin.append _ _ 1 = _ from haL 1,
    show Fin.append _ _ 2 = _ from haL 2, show Fin.append _ _ 3 = _ from haR 0,
    show Fin.append _ _ 4 = _ from haR 1, show Fin.append _ _ 5 = _ from haR 2,
    transferCLFEVelocityGrad_def]
  change _ = (p.tMax / m t) * inner ℝ (euclidCross zh (r t) + (1 / p.mu) •
    ((2 * inner ℝ ze (r t)) • v t - inner ℝ ze (v t) • r t - inner ℝ (r t) (v t) • ze)) (α t)
  simp only [dh, de, inner_vec3_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two,
    hzh0, hzh1, hzh2, hze0, hze1, hze2]
  field_simp [hmu]; ring

/-- Conservation of the Case E Control-Lyapunov Function $\dot{V}_{\mathrm{E}} = 0$ along any
unperturbed Keplerian trajectory ($T_{\max} = 0$). -/
theorem hasDerivAt_transferCLFE_keplerian {p : SpacecraftParams}
    {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm) {hT eT : Vec3}
    {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3} {t : ℝ}
    (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hmu : p.mu ≠ 0) (htMax : p.tMax = 0) :
    HasDerivAt (fun s ↦ transferCLFE K hT eT p.mu (r s) (v s)) 0 t := by
  simpa [htMax] using hasDerivAt_transferCLFE_along_eom (hT := hT) (eT := eT) hK heom hr hmu

/-- Closed-loop time derivative of $V_{\mathrm{E}}$ under the pointwise optimal thrust steering law
$\hat{\bm{\alpha}}(t) = \mathrm{optimalSteeringVec}(\nabla_{\bm{v}} V_{\mathrm{E}})$:
$\dot{V}_{\mathrm{E}}(t) = -\frac{T_{\max}}{m(t)}\|\nabla_{\bm{v}} V_{\mathrm{E}}\|$, valid for
every symmetric weighting matrix $\bm{K}$ (both diagonal $\bm{K}_1$ and full $\bm{K}_2$). -/
theorem hasDerivAt_transferCLFE_optimalSteering {p : SpacecraftParams}
    {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm) {hT eT : Vec3}
    {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3} {t : ℝ}
    (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hmu : p.mu ≠ 0)
    (hα : α t = optimalSteeringVec (transferCLFEVelocityGrad K hT eT p.mu (r t) (v t))) :
    HasDerivAt (fun s ↦ transferCLFE K hT eT p.mu (r s) (v s))
      (-(p.tMax / m t) * ‖transferCLFEVelocityGrad K hT eT p.mu (r t) (v t)‖) t := by
  have hd := hasDerivAt_transferCLFE_along_eom (hT := hT) (eT := eT) hK heom hr hmu
  rw [hα, inner_optimalSteeringVec] at hd; exact hd.congr_deriv (by ring)

/-- Closed-loop Lyapunov nonpositivity $\dot{V}_{\mathrm{E}}(t) \le 0$ and strict decrease
$\dot{V}_{\mathrm{E}}(t) < 0$ under optimal thrust steering. -/
theorem deriv_transferCLFE_optimalSteering_nonpos {p : SpacecraftParams}
    {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm) {hT eT : Vec3}
    {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3} {t : ℝ}
    (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hmu : p.mu ≠ 0)
    (htMax : 0 ≤ p.tMax) (hm : 0 < m t)
    (hα : α t = optimalSteeringVec (transferCLFEVelocityGrad K hT eT p.mu (r t) (v t))) :
    deriv (fun s ↦ transferCLFE K hT eT p.mu (r s) (v s)) t ≤ 0 := by
  rw [(hasDerivAt_transferCLFE_optimalSteering hK heom hr hmu hα).deriv]
  have hnonneg := mul_nonneg (div_nonneg htMax hm.le)
    (norm_nonneg (transferCLFEVelocityGrad K hT eT p.mu (r t) (v t)))
  linarith

/-- Strict closed-loop Lyapunov decrease $\dot{V}_{\mathrm{E}}(t) < 0$ along any physical
non-collision trajectory under the optimal unit steering law whenever
$\nabla_{\bm{v}} V_{\mathrm{E}}(\bm{r}(t), \bm{v}(t)) \neq \bm{0}$. -/
theorem deriv_transferCLFE_optimalSteering_neg {p : SpacecraftParams} (hp : p.IsPhysical)
    {K : Matrix (Fin 6) (Fin 6) ℝ} (hK : K.IsSymm) {hT eT : Vec3}
    {r v : ℝ → Vec3} {m : ℝ → ℝ} {α : ℝ → Vec3} {t : ℝ}
    (heom : SatisfiesEOM p r v m α t) (hr : r t ≠ 0) (hm : 0 < m t)
    (hgv : transferCLFEVelocityGrad K hT eT p.mu (r t) (v t) ≠ 0)
    (hα : α t = optimalSteeringVec (transferCLFEVelocityGrad K hT eT p.mu (r t) (v t))) :
    deriv (fun s ↦ transferCLFE K hT eT p.mu (r s) (v s)) t < 0 := by
  rw [(hasDerivAt_transferCLFE_optimalSteering hK heom hr hp.mu_ne_zero hα).deriv]
  have hpos := mul_pos (div_pos hp.tMax_pos hm) (norm_pos_iff.mpr hgv)
  linarith

end Papers.arxiv_2408_14412
